# compiler: layer B4, the proofs of the small routines of routines/spec.bend
# ==========================================================================
#
# One def per law (alloc, make, release, inc, push, pop, swap, one (tot.wp and
# the rewrite kit), and the heap lemmas h.node and h.arg).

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

def pr.u32_lt_inc_of_le_cap(+a: U32, +h: {U32.is_le(a, 268435456) == True{} : Bool}) ->
  {U32.is_lt(a, U32.inc(a)) == True{} : Bool}:
  pr.u32_lt_inc_of_le_lt(a, 268435456, 268435457, h, {==})

def pr.u32_inc_nat_cap(+a: U32, +h: {U32.is_le(a, 268435456) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  pr.u32_inc_nat_of_le_lt(a, 268435456, 268435457, h, {==})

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

def pr.put_alloc_cells(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) ->
  {Lg.St.cells(R.Make.st(st, r, v)) == Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), v) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{regs, cells, +free, +next, first, image, pages, limit, input, out, outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free),
        {Lg.St.cells(R.Make.st.of(U32.is_zero(free), s, r, v)) ==
          Cr.Cir.Cells.set(cells, Bool.pick(U32, U32.is_zero(free), next, free), v) : Cr.Cir.Cells},
        ht => (
          %Equal.sym(Bool, U32.is_zero(free), True{}, ht) :
            {Lg.St.cells(R.Make.st.of(_, s, r, v)) == Cr.Cir.Cells.set(cells, Bool.pick(U32, _, next, free), v) : Cr.Cir.Cells}
          {==}),
        hf => (
          %Equal.sym(Bool, U32.is_zero(free), False{}, hf) :
            {Lg.St.cells(R.Make.st.of(_, s, r, v)) == Cr.Cir.Cells.set(cells, Bool.pick(U32, _, next, free), v) : Cr.Cir.Cells}
          {==}))

# =============================================================================
# Section 2: make.regs, make.cell, release.spec
# =============================================================================

def R.make.regs(st, r, v, q, hr):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free),
        {Lg.Reg(R.Make.st.of(U32.is_zero(free), s, r, v), q) ==
          Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{Bool.pick(U32, U32.is_zero(free), next, free)}, Lg.Reg(s, q)) : Maybe<&2, U32>},
        ht => (
          %Equal.sym(Bool, U32.is_zero(free), True{}, ht) :
            {Lg.Reg(R.Make.st.of(_, s, r, v), q) ==
              Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{Bool.pick(U32, _, next, free)}, Lg.Reg(s, q)) : Maybe<&2, U32>}
          Lg.reg.set(s, r, next, q, hr)),
        hf => (
          %Equal.sym(Bool, U32.is_zero(free), False{}, hf) :
            {Lg.Reg(R.Make.st.of(_, s, r, v), q) ==
              Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{Bool.pick(U32, _, next, free)}, Lg.Reg(s, q)) : Maybe<&2, U32>}
          Lg.reg.set(s, r, free, q, hr)))

# Unpacking Fix(x, st)
# --------------------

def pr.fix_free(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_zero(Lg.St.free(st)) ||
    Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.free(st)) ||
      Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), hf)

def pr.fix_9(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.free(st)) ||
      Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), hf)

def pr.fix_8(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)),
    Hp.V.no_out(Lg.St.out(st)), pr.fix_9(x, st, hf))

def pr.fix_no_out(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.V.no_out(Lg.St.out(st)) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)),
    Hp.V.no_out(Lg.St.out(st)), pr.fix_9(x, st, hf))

def pr.fix_7(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()),
    U32.is_zero(Lg.St.outn(st)), pr.fix_8(x, st, hf))

def pr.fix_outn(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Lg.St.outn(st) == 0 : U32}:
  K.u32.is_zero_t(Lg.St.outn(st),
    K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
      U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
      U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
      Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()),
      U32.is_zero(Lg.St.outn(st)), pr.fix_8(x, st, hf)))

def pr.fix_6(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456),
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), pr.fix_7(x, st, hf))

def pr.fix_nregs(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}:
  K.nat.is_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(),
    K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
      U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
      U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456),
      Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), pr.fix_7(x, st, hf)))

def pr.fix_5(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)),
    U32.is_le(Lg.St.next(st), 268435456), pr.fix_6(x, st, hf))

def pr.fix_cap(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_le(Lg.St.next(st), 268435456) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)),
    U32.is_le(Lg.St.next(st), 268435456), pr.fix_6(x, st, hf))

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

def pr.u32_nonzero_of_pos(+a: U32, h: N.Le(1n, U32.to_nat(a))) -> {U32.is_zero(a) == False{} : Bool}:
  K.bool.case(U32.is_zero(a), {U32.is_zero(a) == False{} : Bool},
    hz => (
      +ea = K.u32.is_zero_t(a, hz)
      +h0 = N.le_rw_r(1n, U32.to_nat(a), 0n, Equal.cong(U32, Nat, z => U32.to_nat(z), a, 0, ea), h)
      Empty.absurd({U32.is_zero(a) == False{} : Bool}, h0)),
    hf => hf)

def pr.fix_next_nz(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_zero(Lg.St.next(st)) == False{} : Bool}:
  +h1 = pr.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), pr.fix_im_lt_fi(x, st, hf))
  +h2 = pr.u32_le_nat(Hp.Cx.fi(x), Lg.St.next(st), pr.fix_fi_le_next(x, st, hf))
  +hpos = N.le_trans(1n, 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Lg.St.next(st)),
    N.le_zero(U32.to_nat(Hp.Cx.im(x))),
    N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)), h1, h2))
  pr.u32_nonzero_of_pos(Lg.St.next(st), hpos)

def pr.st_is_cell_alloc(st: Cr.Cir.State, +r: Nat, +p: U32, +i: U32) ->
  {Lg.St.is_cell(Lg.St.alloc(st, r, p), i) == Cr.Cir.is_cell(i, Lg.St.image(st), Lg.St.first(st), U32.inc(Lg.St.next(st))) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_is_cell_set(st: Cr.Cir.State, +r: Nat, +v: U32, +i: U32) ->
  {Lg.St.is_cell(Lg.St.set(st, r, v), i) == Lg.St.is_cell(st, i) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_is_cell_store(st: Cr.Cir.State, +k: Nat, +c: U32, +v: U32, +i: U32) ->
  {Lg.St.is_cell(Lg.St.store(st, k, c, v), i) == Lg.St.is_cell(st, i) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_is_cell_bump(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell, +p: U32, +i: U32) ->
  {Lg.St.is_cell(Lg.St.make.bump(st, r, v, p), i) == Cr.Cir.is_cell(i, Lg.St.image(st), Lg.St.first(st), U32.inc(Lg.St.next(st))) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_is_cell_pop(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell, +i: U32) ->
  {Lg.St.is_cell(Lg.St.make.pop(st, r, v), i) == Lg.St.is_cell(st, i) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def R.make.cell(x, st, L, r, v, hs, hr):
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  K.bool.case(U32.is_zero(Lg.St.free(st)),
    {Lg.St.is_cell(R.Make.st(st, r, v), R.Alloc.cell(st)) == True{} : Bool},
    ht => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.free(st)), True{}, ht) :
        {Lg.St.is_cell(R.Make.st.of(_, st, r, v), Bool.pick(U32, _, Lg.St.next(st), Lg.St.free(st))) == True{} : Bool}
      +e1 = pr.st_is_cell_bump(st, r, v, R.Alloc.pages(st), Lg.St.next(st))
      +hfi = Equal.trans(Bool, U32.is_le(Lg.St.first(st), Lg.St.next(st)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), True{},
        Equal.cong(U32, Bool, z => U32.is_le(z, Lg.St.next(st)), Lg.St.first(st), Hp.Cx.fi(x),
          Equal.sym(U32, Hp.Cx.fi(x), Lg.St.first(st), pr.fix_fi_eq(x, st, hfix))),
        pr.fix_fi_le_next(x, st, hfix))
      +hlt = pr.u32_lt_inc_of_le_cap(Lg.St.next(st), pr.fix_cap(x, st, hfix))
      Equal.trans(Bool, Lg.St.is_cell(Lg.St.make.bump(st, r, v, R.Alloc.pages(st)), Lg.St.next(st)),
        Cr.Cir.is_cell(Lg.St.next(st), Lg.St.image(st), Lg.St.first(st), U32.inc(Lg.St.next(st))), True{}, e1,
        K.bool.or_r(Bool.not(U32.is_zero(Lg.St.next(st))) && U32.is_le(Lg.St.next(st), Lg.St.image(st)),
          U32.is_le(Lg.St.first(st), Lg.St.next(st)) && U32.is_lt(Lg.St.next(st), U32.inc(Lg.St.next(st))),
          K.bool.and_i(U32.is_le(Lg.St.first(st), Lg.St.next(st)), U32.is_lt(Lg.St.next(st), U32.inc(Lg.St.next(st))), hfi, hlt)))),
    hf => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.free(st)), False{}, hf) :
        {Lg.St.is_cell(R.Make.st.of(_, st, r, v), Bool.pick(U32, _, Lg.St.next(st), Lg.St.free(st))) == True{} : Bool}
      +f = Lg.St.free(st)
      +hfc = pr.or_elim(U32.is_zero(f), Lg.St.is_cell(st, f), {Lg.St.is_cell(st, f) == True{} : Bool},
        pr.fix_free(x, st, hfix), hzt => K.bool.tf2({Lg.St.is_cell(st, f) == True{} : Bool}, U32.is_zero(f), hzt, hf), h => h)
      Equal.trans(Bool, Lg.St.is_cell(Lg.St.make.pop(st, r, v), f), Lg.St.is_cell(st, f), True{},
        pr.st_is_cell_pop(st, r, v, f), hfc)))

# Helper: eval of M.f(k, M.g(r)) and M.release
# --------------------------------------------

def pr.eval_field_g(+k: Nat, +r: Nat, st: Cr.Cir.State, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.f(k, Mc.M.g(r)), st) == Some{Hp.Fd(k, Lg.St.cells(st), c)} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      %Equal.sym(Maybe<&2, U32>, List.get(&2, U32, regs, r), Some{c}, hr) :
        {Cr.Cir.eval.field(k, _, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) == Some{Hp.Fd(k, cells, c)} : Maybe<&2, U32>}
      %Equal.sym(Bool, Cr.Cir.is_cell(c, image, first, next), True{}, hc) :
        {Cr.Cir.eval.field.if(_, k, cells, c) == Some{Hp.Fd(k, cells, c)} : Maybe<&2, U32>}
      {==}

def R.release.spec(funcs, st, r, c, hr, hc):
  +hnz = K.bool.not_t(U32.is_zero(c), K.bool.and_l(Bool.not(U32.is_zero(c)), Lg.St.is_cell(st, c), hc))
  +hcell = K.bool.and_r(Bool.not(U32.is_zero(c)), Lg.St.is_cell(st, c), hc)
  Lg.tot.of_wp.go(funcs, False{}, Mc.M.release(r), st, 0n,
    h => st2 => {st2 == R.Release.st(st, c) : Cr.Cir.State}, Lg.No,
    Lg.wp.release(funcs, False{}, Mc.M.g(r), st, 0n,
      h => st2 => {st2 == R.Release.st(st, c) : Cr.Cir.State}, Lg.No,
      c, hr, hnz, hcell, {==}))

# =============================================================================
# Section 3: make4.spec and make.spec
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
  +hz: {U32.is_zero(Lg.St.free(st)) == True{} : Bool}) ->
  {Nat.add(U32.to_nat(Lg.St.next(st)), 1n) == Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)) : Nat}:
  +hp = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  +ez = K.u32.is_zero_t(Lg.St.free(st), hz)
  +efree = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.free(st),
    Hp.Free.list(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), 0), Some{[]},
    Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), z),
      Lg.St.free(st), 0, ez),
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
  {Nat.is_lt(Lg.Lim(st), Nat.mul(16n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n))) == True{} : Bool}:
  match t:
    case Tuple{+p, en}:
      pr.oom_ne_next({Nat.is_lt(Lg.Lim(st), Nat.mul(16n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n))) == True{} : Bool},
        Lg.St.alloc(st, r, p), Equal.trans(Cr.Cir.Out, Cr.Cir.Out.out_of_memory{}, Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, st),
          Cr.Cir.Out.next{Lg.St.alloc(st, r, p)}, Equal.sym(Cr.Cir.Out, Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, st), Cr.Cir.Out.out_of_memory{}, eoom), en))

def pr.exec_alloc_oom_r(+r: Nat, +st: Cr.Cir.State,
  t: {Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(Lg.Lim(st), Nat.mul(16n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n))) == True{} : Bool}) ->
  {Nat.is_lt(Lg.Lim(st), Nat.mul(16n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n))) == True{} : Bool}:
  match t:
    case Tuple{_, hl}:
      hl

def pr.exec_alloc_oom(+r: Nat, +st: Cr.Cir.State,
  +eoom: {Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out},
  h: Or(pr.Alloc.ok(r, st),
    {Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(Lg.Lim(st), Nat.mul(16n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n))) == True{} : Bool})) ->
  {Nat.is_lt(Lg.Lim(st), Nat.mul(16n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n))) == True{} : Bool}:
  match h:
    case Inl{t}:
      pr.exec_alloc_oom_next(r, st, eoom, t)
    case Inr{t}:
      pr.exec_alloc_oom_r(r, st, t)

def pr.alloc_oom_lim(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.free(st)) == True{} : Bool},
  +hrlt: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +eoom: {Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out}) ->
  {Nat.is_lt(Lg.Lim(st), I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L))) == True{} : Bool}:
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  +hlim = pr.exec_alloc_oom(r, st, eoom, Lg.exec.alloc(0n, r, st, hrlt,
    K.u32.is_zero_t(Lg.St.free(st), hz), pr.fix_next_nz(x, st, hfix), pr.fix_outn(x, st, hfix)))
  %pr.room_zero_next(x, st, L, hs, hz) :
    {Nat.is_lt(Lg.Lim(st), Nat.mul(16n, _)) == True{} : Bool}
  hlim

# Ev evaluation helpers
# ---------------------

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

def pr.eval_op_elim(o: Cr.Cir.Op, a: Maybe<&2, U32>, b: Maybe<&2, U32>, +v: U32, -G: Type,
  +h: {Cr.Cir.eval.op(o, a, b) == Some{v} : Maybe<&2, U32>},
  cont: @+va: U32 -> @+vb: U32 -> @+ea: {a == Some{va} : Maybe<&2, U32>} -> @+eb: {b == Some{vb} : Maybe<&2, U32>} ->
    @+eop: {Cr.Cir.op.eval(o, va, vb) == v : U32} -> G) -> G:
  match a b:
    case Some{+va} Some{+vb}:
      cont(va, vb, {==}, {==}, pr.some_eq(U32, Cr.Cir.op.eval(o, va, vb), v, h))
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
    case Cr.Cir.State{_, cells, _, next, first, image, _, _, _, _, _}:
      %Equal.sym(Bool, Cr.Cir.is_cell(c, image, first, next), True{}, hc) :
        {Cr.Cir.eval.field.if(_, k, cells, c) == Some{Hp.Fd(k, cells, c)} : Maybe<&2, U32>}
      {==}

def pr.eval_input_eq(st: Cr.Cir.State) -> {Cr.Cir.eval.input(st) == Lg.St.input(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.eval_size_eq(st1: Cr.Cir.State, st2: Cr.Cir.State, +hi: {Lg.St.input(st1) == Lg.St.input(st2) : List<&2, Word(8n)>}) ->
  {Cr.Cir.eval.size(st1) == Cr.Cir.eval.size(st2) : Maybe<&2, U32>}:
  match st1 st2:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, inp1, _, _} Cr.Cir.State{_, _, _, _, _, _, _, _, inp2, _, _}:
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
      K.bool.case(U32.is_zero(Lg.St.free(st)),
        {K.Mem(L, R.Alloc.cell(st)) == False{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_zero(Lg.St.free(st)), True{}, ht) :
            {K.Mem(L, Bool.pick(U32, _, Lg.St.next(st), Lg.St.free(st))) == False{} : Bool}
          K.bool.case(K.Mem(L, Lg.St.next(st)), {K.Mem(L, Lg.St.next(st)) == False{} : Bool},
            hm => (
              +ho = pr.all_own_mem(List.append(&2, U32, L, F), x, st, Lg.St.next(st), hown, pr.mem_app_l(L, F, Lg.St.next(st), hm))
              +hlt = K.bool.and_r(U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_lt(Lg.St.next(st), Lg.St.next(st)), ho)
              K.bool.tf2({K.Mem(L, Lg.St.next(st)) == False{} : Bool}, U32.is_eq(Lg.St.next(st), Lg.St.next(st)),
                pr.u32_eq_refl(Lg.St.next(st)), pr.u32_ne_of_lt(Lg.St.next(st), Lg.St.next(st), hlt))),
            hf => hf)),
        hf => (
          %Equal.sym(Bool, U32.is_zero(Lg.St.free(st)), False{}, hf) :
            {K.Mem(L, Bool.pick(U32, _, Lg.St.next(st), Lg.St.free(st))) == False{} : Bool}
          +f = Lg.St.free(st)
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
  K.bool.case(U32.is_zero(Lg.St.free(st)),
    {U32.is_lt(Hp.Cx.im(x), R.Alloc.cell(st)) == True{} : Bool},
    ht => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.free(st)), True{}, ht) :
        {U32.is_lt(Hp.Cx.im(x), Bool.pick(U32, _, Lg.St.next(st), Lg.St.free(st))) == True{} : Bool}
      pr.u32_lt_le_trans(Hp.Cx.im(x), Hp.Cx.fi(x), Lg.St.next(st), himfi, pr.fix_fi_le_next(x, st, hfix))),
    hf => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.free(st)), False{}, hf) :
        {U32.is_lt(Hp.Cx.im(x), Bool.pick(U32, _, Lg.St.next(st), Lg.St.free(st))) == True{} : Bool}
      +f = Lg.St.free(st)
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

def pr.st_alloc_input(st: Cr.Cir.State, +r: Nat, +p: U32) -> {Lg.St.input(Lg.St.alloc(st, r, p)) == Lg.St.input(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_set_input(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.input(Lg.St.set(st, r, v)) == Lg.St.input(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.ev_to_eval(e: Cr.Cir.Expr, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +ws: List<&2, Nat>, +v: U32,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +he: {R.Ev(e, x, st, L, ws) == Some{v} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>}:
  match e:
    case Cr.Cir.Expr.const{_}:
      he
    case Cr.Cir.Expr.get{+q}:
      K.bool.case(K.Has(ws, q), {Lg.Reg(st, q) == Some{v} : Maybe<&2, U32>},
        ht => (
          +en = Equal.trans(Maybe<&2, U32>, None{}, Bool.pick(Maybe<&2, U32>, K.Has(ws, q), None{}, Lg.Reg(st, q)), Some{v},
            Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, None{}, Lg.Reg(st, q)), True{}, K.Has(ws, q),
              Equal.sym(Bool, K.Has(ws, q), True{}, ht)), he)
          pr.none_ne_some(U32, {Lg.Reg(st, q) == Some{v} : Maybe<&2, U32>}, v, en)),
        hf =>
          Equal.trans(Maybe<&2, U32>, Lg.Reg(st, q), Bool.pick(Maybe<&2, U32>, K.Has(ws, q), None{}, Lg.Reg(st, q)), Some{v},
            Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, None{}, Lg.Reg(st, q)), False{}, K.Has(ws, q),
              Equal.sym(Bool, K.Has(ws, q), False{}, hf)), he))
    case Cr.Cir.Expr.op{+o, +a, +b}:
      pr.eval_op_elim(o, R.Ev(a, x, st, L, ws), R.Ev(b, x, st, L, ws), v,
        {Cr.Cir.eval.op(o, Cr.Cir.eval(a, st), Cr.Cir.eval(b, st)) == Some{v} : Maybe<&2, U32>}, he,
        va => vb => ea => eb => eop => (
          +ia = pr.ev_to_eval(a, x, st, L, ws, va, hs, ea)
          +ib = pr.ev_to_eval(b, x, st, L, ws, vb, hs, eb)
          %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(a, st), Some{va}, ia) : {Cr.Cir.eval.op(o, _, Cr.Cir.eval(b, st)) == Some{v} : Maybe<&2, U32>}
          %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(b, st), Some{vb}, ib) : {Cr.Cir.eval.op(o, Some{va}, _) == Some{v} : Maybe<&2, U32>}
          Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Cr.Cir.op.eval(o, va, vb), v, eop)))
    case Cr.Cir.Expr.eqz{+a}:
      pr.eval_eqz_elim(R.Ev(a, x, st, L, ws), v, {Cr.Cir.eval.eqz(Cr.Cir.eval(a, st)) == Some{v} : Maybe<&2, U32>}, he,
        va => ea => eez => (
          +ia = pr.ev_to_eval(a, x, st, L, ws, va, hs, ea)
          %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(a, st), Some{va}, ia) : {Cr.Cir.eval.eqz(_) == Some{v} : Maybe<&2, U32>}
          Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Bool.to_u32(U32.is_zero(va)), v, eez)))
    case Cr.Cir.Expr.field{+k, +ce}:
      pr.ev_field_elim(k, R.Ev(ce, x, st, L, ws), x, st, L, v, {Cr.Cir.eval.field(k, Cr.Cir.eval(ce, st), st) == Some{v} : Maybe<&2, U32>}, he,
        c => ec => hin => efd => (
          +ic = pr.ev_to_eval(ce, x, st, L, ws, c, hs, ec)
          +his = pr.in_is_cell(x, st, L, c, hs, hin)
          %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(ce, st), Some{c}, ic) : {Cr.Cir.eval.field(k, _, st) == Some{v} : Maybe<&2, U32>}
          Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.field(k, Some{c}, st), Some{Hp.Fd(k, Lg.St.cells(st), c)}, Some{v},
            pr.eval_field_cell(k, c, st, his), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(k, Lg.St.cells(st), c), v, efd))))
    case Cr.Cir.Expr.byte{+ie}:
      pr.eval_byte_elim(R.Ev(ie, x, st, L, ws), Lg.St.input(st), v,
        {Cr.Cir.eval.byte(Cr.Cir.eval(ie, st), Cr.Cir.eval.input(st)) == Some{v} : Maybe<&2, U32>}, he,
        i => ei => eb => (
          +ii = pr.ev_to_eval(ie, x, st, L, ws, i, hs, ei)
          %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(ie, st), Some{i}, ii) :
            {Cr.Cir.eval.byte(_, Cr.Cir.eval.input(st)) == Some{v} : Maybe<&2, U32>}
          %Equal.sym(List<&2, Word(8n)>, Cr.Cir.eval.input(st), Lg.St.input(st), pr.eval_input_eq(st)) :
            {Cr.Cir.eval.byte(Some{i}, _) == Some{v} : Maybe<&2, U32>}
          eb))
    case Cr.Cir.Expr.size{}:
      he

def pr.make_reg_self(+st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Lg.Reg(R.Make.st(st, r, v), r) == Some{R.Alloc.cell(st)} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Make.st(st, r, v), r),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, r), Some{R.Alloc.cell(st)}, Lg.Reg(st, r)),
    Some{R.Alloc.cell(st)}, R.make.regs(st, r, v, r, hr),
    Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{R.Alloc.cell(st)}, Lg.Reg(st, r)),
      Nat.is_eq(r, r), True{}, K.nat.is_eq_refl(r)))

def pr.make_is_cell_self(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool}) ->
  {Lg.St.is_cell(R.Make.st(st, r, v), R.Alloc.cell(st)) == True{} : Bool}:
  R.make.cell(x, st, L, r, v, hs, hr)

def pr.make4_bump_room(rm: Maybe<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +cell: Cr.Cir.Cell,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.free(st)) == True{} : Bool},
  +hrlt: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hlt: {U32.is_lt(Lg.St.next(st), 268435456) == True{} : Bool},
  +eex: {Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, st) == Cr.Cir.exec.bump.of(r, Cr.Cir.Cell.zero(), Lg.St.next(st), st, rm) : Cr.Cir.Out}) ->
  Lg.WP.ok(Cr.Cir.exec.bump.of(r, cell, Lg.St.next(st), st, rm), Lg.Lim(st), I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    h => st2 => {st2 == Lg.St.make.bump(st, r, cell, R.Alloc.or(rm, Lg.St.pages(st))) : Cr.Cir.State} &
      {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No):
  match rm:
    case Some{+p}:
      match st:
        case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
          %Equal.sym(Bool, Nat.is_lt(r, List.length(&2, U32, regs)), True{}, hrlt) :
            Lg.WP.ok(Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, regs, r, next),
              Cr.Cir.State{regs, Cr.Cir.Cells.set(cells, next, cell), 0, U32.inc(next), first, image, p, limit, input, out, outn}),
              Lg.Lim(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}),
              I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
              h => st2 => {st2 == Lg.St.make.bump(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, r, cell, p) : Cr.Cir.State} &
                {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)
          ({==}, pr.u32_inc_le_bound(next, 268435456, hlt))
    case None{}:
      pr.alloc_oom_lim(x, st, L, r, hs, hz, hrlt, eex)

def pr.make4_bump(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat,
  +f0: Cr.Cir.Expr, +f1: Cr.Cir.Expr, +f2: Cr.Cir.Expr, +f3: Cr.Cir.Expr,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.free(st)) == True{} : Bool},
  +hrlt: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +e0: {Cr.Cir.eval(f0, st) == Some{v0} : Maybe<&2, U32>},
  +e1: {Cr.Cir.eval(f1, st) == Some{v1} : Maybe<&2, U32>},
  +e2: {Cr.Cir.eval(f2, st) == Some{v2} : Maybe<&2, U32>},
  +e3: {Cr.Cir.eval(f3, st) == Some{v3} : Maybe<&2, U32>}) ->
  Lg.WP.go(funcs, False{}, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    h => st2 => {st2 == Lg.St.make.bump(st, r, Cr.Cir.Cell{v0, v1, v2, v3}, R.Alloc.pages(st)) : Cr.Cir.State} &
      {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No, st):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +cell = {Cr.Cir.Cell{v0, v1, v2, v3} : Cr.Cir.Cell}
      +bd = I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L))
      +hfix = K.bool.and_r(Hp.Part(x, s, L), Hp.Fix(x, s), hs)
      +hzo = Equal.cong(U32, Bool, z => U32.is_zero(z), outn, 0, pr.fix_outn(x, s, hfix))
      +hnzn = Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_zero(next), False{}, pr.fix_next_nz(x, s, hfix))
      +hok = K.bool.and_i(U32.is_zero(outn), Bool.not(U32.is_zero(next)), hzo, hnzn)
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(f0, s), Some{v0}, e0) :
        Lg.WP.ok(Cr.Cir.exec.make(r, _, Cr.Cir.eval(f1, s), Cr.Cir.eval(f2, s), Cr.Cir.eval(f3, s), s), Lg.Lim(s), bd,
          h => st2 => {st2 == Lg.St.make.bump(s, r, cell, R.Alloc.pages(s)) : Cr.Cir.State} &
            {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(f1, s), Some{v1}, e1) :
        Lg.WP.ok(Cr.Cir.exec.make(r, Some{v0}, _, Cr.Cir.eval(f2, s), Cr.Cir.eval(f3, s), s), Lg.Lim(s), bd,
          h => st2 => {st2 == Lg.St.make.bump(s, r, cell, R.Alloc.pages(s)) : Cr.Cir.State} &
            {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(f2, s), Some{v2}, e2) :
        Lg.WP.ok(Cr.Cir.exec.make(r, Some{v0}, Some{v1}, _, Cr.Cir.eval(f3, s), s), Lg.Lim(s), bd,
          h => st2 => {st2 == Lg.St.make.bump(s, r, cell, R.Alloc.pages(s)) : Cr.Cir.State} &
            {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(f3, s), Some{v3}, e3) :
        Lg.WP.ok(Cr.Cir.exec.make(r, Some{v0}, Some{v1}, Some{v2}, _, s), Lg.Lim(s), bd,
          h => st2 => {st2 == Lg.St.make.bump(s, r, cell, R.Alloc.pages(s)) : Cr.Cir.State} &
            {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)
      %Equal.sym(Bool, U32.is_zero(free), True{}, hz) :
        Lg.WP.ok(Cr.Cir.exec.take(_, r, cell, Some{cell}, s), Lg.Lim(s), bd,
          h => st2 => {st2 == Lg.St.make.bump(s, r, cell, R.Alloc.pages(s)) : Cr.Cir.State} &
            {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)
      %Equal.sym(Bool, U32.is_zero(outn) && Bool.not(U32.is_zero(next)), True{}, hok) :
        Lg.WP.ok(Cr.Cir.exec.bump(_, r, cell, s), Lg.Lim(s), bd,
          h => st2 => {st2 == Lg.St.make.bump(s, r, cell, R.Alloc.pages(s)) : Cr.Cir.State} &
            {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)
      +ealloc0 = Equal.trans(Cr.Cir.Out, Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, s),
        Cr.Cir.exec.bump(U32.is_zero(outn) && Bool.not(U32.is_zero(next)), r, Cr.Cir.Cell.zero(), s),
        Cr.Cir.exec.bump.if(U32.is_lt(next, 268435456), r, Cr.Cir.Cell.zero(), next, pages, limit, s),
        Equal.cong(Bool, Cr.Cir.Out, z => Cr.Cir.exec.take(z, r, Cr.Cir.Cell.zero(), None{}, s), U32.is_zero(free), True{}, hz),
        Equal.cong(Bool, Cr.Cir.Out, z => Cr.Cir.exec.bump(z, r, Cr.Cir.Cell.zero(), s), U32.is_zero(outn) && Bool.not(U32.is_zero(next)), True{}, hok))
      K.bool.case(U32.is_lt(next, 268435456),
        Lg.WP.ok(Cr.Cir.exec.bump.if(U32.is_lt(next, 268435456), r, cell, next, pages, limit, s), Lg.Lim(s), bd,
          h => st2 => {st2 == Lg.St.make.bump(s, r, cell, R.Alloc.pages(s)) : Cr.Cir.State} &
            {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No),
        hlt => (
          %Equal.sym(Bool, U32.is_lt(next, 268435456), True{}, hlt) :
            Lg.WP.ok(Cr.Cir.exec.bump.if(_, r, cell, next, pages, limit, s), Lg.Lim(s), bd,
              h => st2 => {st2 == Lg.St.make.bump(s, r, cell, R.Alloc.pages(s)) : Cr.Cir.State} &
                {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)
          +eex = Equal.trans(Cr.Cir.Out, Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, s),
            Cr.Cir.exec.bump.if(U32.is_lt(next, 268435456), r, Cr.Cir.Cell.zero(), next, pages, limit, s),
            Cr.Cir.exec.bump.of(r, Cr.Cir.Cell.zero(), next, s, Cr.Cir.room(U32.add(Cr.Cir.at(next), 15), pages, limit)),
            ealloc0,
            Equal.cong(Bool, Cr.Cir.Out, z => Cr.Cir.exec.bump.if(z, r, Cr.Cir.Cell.zero(), next, pages, limit, s), U32.is_lt(next, 268435456), True{}, hlt))
          pr.make4_bump_room(Cr.Cir.room(U32.add(Cr.Cir.at(next), 15), pages, limit), x, s, L, r, cell, hs, hz, hrlt, hlt, eex)),
        hlf => (
          %Equal.sym(Bool, U32.is_lt(next, 268435456), False{}, hlf) :
            Lg.WP.ok(Cr.Cir.exec.bump.if(_, r, cell, next, pages, limit, s), Lg.Lim(s), bd,
              h => st2 => {st2 == Lg.St.make.bump(s, r, cell, R.Alloc.pages(s)) : Cr.Cir.State} &
                {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)
          +eoom = Equal.trans(Cr.Cir.Out, Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, s),
            Cr.Cir.exec.bump.if(U32.is_lt(next, 268435456), r, Cr.Cir.Cell.zero(), next, pages, limit, s), Cr.Cir.Out.out_of_memory{},
            ealloc0,
            Equal.cong(Bool, Cr.Cir.Out, z => Cr.Cir.exec.bump.if(z, r, Cr.Cir.Cell.zero(), next, pages, limit, s), U32.is_lt(next, 268435456), False{}, hlf))
          pr.alloc_oom_lim(x, s, L, r, hs, hz, hrlt, eoom)))

def pr.st_pop_next(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) ->
  {Lg.St.next(Lg.St.make.pop(st, r, v)) == Lg.St.next(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def R.make4.spec(funcs, x, st, L, r, f0, f1, f2, f3, v0, v1, v2, v3, hs, hr, he):
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  +enr = pr.fix_nregs(x, st, hfix)
  +hrlt = Equal.trans(Bool, Nat.is_lt(r, Lg.St.nregs(st)), Nat.is_lt(r, Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(r, z), Lg.St.nregs(st), Mc.Mach.regs(), enr), hr)
  +ev0 = pr.evs_con_l(R.Ev(f0, x, st, L, []), R.Evs([f1, f2, f3], x, st, L, []), v0, [v1, v2, v3], he)
  +hr1 = pr.evs_con_r(R.Ev(f0, x, st, L, []), R.Evs([f1, f2, f3], x, st, L, []), v0, [v1, v2, v3], he)
  +ev1 = pr.evs_con_l(R.Ev(f1, x, st, L, []), R.Evs([f2, f3], x, st, L, []), v1, [v2, v3], hr1)
  +hr2 = pr.evs_con_r(R.Ev(f1, x, st, L, []), R.Evs([f2, f3], x, st, L, []), v1, [v2, v3], hr1)
  +ev2 = pr.evs_con_l(R.Ev(f2, x, st, L, []), R.Evs([f3], x, st, L, []), v2, [v3], hr2)
  +hr3 = pr.evs_con_r(R.Ev(f2, x, st, L, []), R.Evs([f3], x, st, L, []), v2, [v3], hr2)
  +ev3 = pr.evs_con_l(R.Ev(f3, x, st, L, []), Some{[]}, v3, [], hr3)
  +e0 = pr.ev_to_eval(f0, x, st, L, [], v0, hs, ev0)
  +e1 = pr.ev_to_eval(f1, x, st, L, [], v1, hs, ev1)
  +e2 = pr.ev_to_eval(f2, x, st, L, [], v2, hs, ev2)
  +e3 = pr.ev_to_eval(f3, x, st, L, [], v3, hs, ev3)
  +cell = {Cr.Cir.Cell{v0, v1, v2, v3} : Cr.Cir.Cell}
  +bd = I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L))
  Lg.tot.of_wp.go(funcs, False{}, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, st, bd,
    h => st2 => {st2 == R.Make.st(st, r, cell) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No,
    K.bool.case(U32.is_zero(Lg.St.free(st)),
      Lg.WP.go(funcs, False{}, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, bd,
        h => st2 => {st2 == R.Make.st(st, r, cell) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No, st),
      ht => (
        %Equal.sym(Bool, U32.is_zero(Lg.St.free(st)), True{}, ht) :
          Lg.WP.go(funcs, False{}, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, bd,
            h => st2 => {st2 == R.Make.st.of(_, st, r, cell) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No, st)
        pr.make4_bump(funcs, x, st, L, r, f0, f1, f2, f3, v0, v1, v2, v3, hs, ht, hrlt, e0, e1, e2, e3)),
      hf => (
        %Equal.sym(Bool, U32.is_zero(Lg.St.free(st)), False{}, hf) :
          Lg.WP.go(funcs, False{}, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, bd,
            h => st2 => {st2 == R.Make.st.of(_, st, r, cell) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No, st)
        +f = Lg.St.free(st)
        +hfc = pr.or_elim(U32.is_zero(f), Lg.St.is_cell(st, f), {Lg.St.is_cell(st, f) == True{} : Bool},
          pr.fix_free(x, st, hfix), hzt => K.bool.tf2({Lg.St.is_cell(st, f) == True{} : Bool}, U32.is_zero(f), hzt, hf), h => h)
        +hcap = Equal.trans(Bool, U32.is_le(Lg.St.next(Lg.St.make.pop(st, r, cell)), 268435456), U32.is_le(Lg.St.next(st), 268435456), True{},
          Equal.cong(U32, Bool, z => U32.is_le(z, 268435456), Lg.St.next(Lg.St.make.pop(st, r, cell)), Lg.St.next(st),
            pr.st_pop_next(st, r, cell)), pr.fix_cap(x, st, hfix))
        Lg.wp.make.pop(funcs, False{}, r, f0, f1, f2, f3, st, bd,
          h => st2 => {st2 == Lg.St.make.pop(st, r, cell) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No,
          v0, v1, v2, v3, e0, e1, e2, e3, hrlt, hf, hfc, ({==}, hcap)))))

def R.make.spec(funcs, x, st, L, r, h, a, b, hv, av, bv, hs, hr, he):
  +eh = pr.evs_con_l(R.Ev(h, x, st, L, []), R.Evs([a, b], x, st, L, []), hv, [av, bv], he)
  +hr1 = pr.evs_con_r(R.Ev(h, x, st, L, []), R.Evs([a, b], x, st, L, []), hv, [av, bv], he)
  +he4 = {(
    %Equal.sym(Maybe<&2, U32>, R.Ev(h, x, st, L, []), Some{hv}, eh) :
      {R.Evs.con(_, R.Evs.con(Some{1}, R.Evs([a, b], x, st, L, []))) == Some{[hv, 1, av, bv]} : Maybe<&2, List<&2, U32>>}
    Equal.cong(Maybe<&2, List<&2, U32>>, Maybe<&2, List<&2, U32>>, z => R.Evs.con(Some{hv}, R.Evs.con(Some{1}, z)),
      R.Evs([a, b], x, st, L, []), Some{[av, bv]}, hr1)) :
    {R.Evs([h, Mc.M.c(1), a, b], x, st, L, []) == Some{[hv, 1, av, bv]} : Maybe<&2, List<&2, U32>>}}
  R.make4.spec(funcs, x, st, L, r, h, Mc.M.c(1), a, b, hv, 1, av, bv, hs, hr, he4)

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

def pr.free_list_add(+n: Nat, +k: Nat, +m: Cr.Cir.Cells, +c: U32, +F: List<&2, U32>,
  +h: {Hp.Free.list(n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}) ->
  {Hp.Free.list(Nat.add(n, k), m, c) == Some{F} : Maybe<&2, List<&2, U32>>}:
  match k:
    case 0n:
      Equal.trans(Maybe<&2, List<&2, U32>>, Hp.Free.list(Nat.add(n, 0n), m, c), Hp.Free.list(n, m, c), Some{F},
        Equal.cong(Nat, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(z, m, c), Nat.add(n, 0n), n, N.add_zero(n)), h)
    case 1n++p:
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

# State-field preservation for Make.st, St.set, St.alloc
def pr.st_set_image(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.image(Lg.St.set(st, r, v)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_set_first(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.first(Lg.St.set(st, r, v)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_set_next(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.next(Lg.St.set(st, r, v)) == Lg.St.next(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_set_outn(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.outn(Lg.St.set(st, r, v)) == Lg.St.outn(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_set_out(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.out(Lg.St.set(st, r, v)) == Lg.St.out(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_set_limit(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.limit(Lg.St.set(st, r, v)) == Lg.St.limit(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_alloc_image(st: Cr.Cir.State, +r: Nat, +p: U32) -> {Lg.St.image(Lg.St.alloc(st, r, p)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_alloc_first(st: Cr.Cir.State, +r: Nat, +p: U32) -> {Lg.St.first(Lg.St.alloc(st, r, p)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_alloc_next(st: Cr.Cir.State, +r: Nat, +p: U32) -> {Lg.St.next(Lg.St.alloc(st, r, p)) == U32.inc(Lg.St.next(st)) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_alloc_outn(st: Cr.Cir.State, +r: Nat, +p: U32) -> {Lg.St.outn(Lg.St.alloc(st, r, p)) == Lg.St.outn(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_alloc_out(st: Cr.Cir.State, +r: Nat, +p: U32) -> {Lg.St.out(Lg.St.alloc(st, r, p)) == Lg.St.out(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_alloc_limit(st: Cr.Cir.State, +r: Nat, +p: U32) -> {Lg.St.limit(Lg.St.alloc(st, r, p)) == Lg.St.limit(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.make_image(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) -> {Lg.St.image(R.Make.st(st, r, v)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{regs, cells, +free, next, first, +image, pages, limit, input, out, outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free), {Lg.St.image(R.Make.st.of(U32.is_zero(free), s, r, v)) == image : U32},
        ht => (%Equal.sym(Bool, U32.is_zero(free), True{}, ht) : {Lg.St.image(R.Make.st.of(_, s, r, v)) == image : U32}; {==}),
        hf => (%Equal.sym(Bool, U32.is_zero(free), False{}, hf) : {Lg.St.image(R.Make.st.of(_, s, r, v)) == image : U32}; {==}))

def pr.make_first(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) -> {Lg.St.first(R.Make.st(st, r, v)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{regs, cells, +free, next, +first, image, pages, limit, input, out, outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free), {Lg.St.first(R.Make.st.of(U32.is_zero(free), s, r, v)) == first : U32},
        ht => (%Equal.sym(Bool, U32.is_zero(free), True{}, ht) : {Lg.St.first(R.Make.st.of(_, s, r, v)) == first : U32}; {==}),
        hf => (%Equal.sym(Bool, U32.is_zero(free), False{}, hf) : {Lg.St.first(R.Make.st.of(_, s, r, v)) == first : U32}; {==}))

def pr.make_nregs(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) -> {Lg.St.nregs(R.Make.st(st, r, v)) == Lg.St.nregs(st) : Nat}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free), {Lg.St.nregs(R.Make.st.of(U32.is_zero(free), s, r, v)) == Lg.St.nregs(s) : Nat},
        ht => (%Equal.sym(Bool, U32.is_zero(free), True{}, ht) : {Lg.St.nregs(R.Make.st.of(_, s, r, v)) == Lg.St.nregs(s) : Nat}; Lg.nregs.set(s, r, next)),
        hf => (%Equal.sym(Bool, U32.is_zero(free), False{}, hf) : {Lg.St.nregs(R.Make.st.of(_, s, r, v)) == Lg.St.nregs(s) : Nat}; Lg.nregs.set(s, r, free)))

def pr.make_outn(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) -> {Lg.St.outn(R.Make.st(st, r, v)) == Lg.St.outn(st) : U32}:
  match st:
    case Cr.Cir.State{regs, cells, +free, next, first, image, pages, limit, input, out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free), {Lg.St.outn(R.Make.st.of(U32.is_zero(free), s, r, v)) == outn : U32},
        ht => (%Equal.sym(Bool, U32.is_zero(free), True{}, ht) : {Lg.St.outn(R.Make.st.of(_, s, r, v)) == outn : U32}; {==}),
        hf => (%Equal.sym(Bool, U32.is_zero(free), False{}, hf) : {Lg.St.outn(R.Make.st.of(_, s, r, v)) == outn : U32}; {==}))

def pr.make_out(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) -> {Lg.St.out(R.Make.st(st, r, v)) == Lg.St.out(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{regs, cells, +free, next, first, image, pages, limit, input, +out, outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free), {Lg.St.out(R.Make.st.of(U32.is_zero(free), s, r, v)) == out : List<&2, Word(8n)>},
        ht => (%Equal.sym(Bool, U32.is_zero(free), True{}, ht) : {Lg.St.out(R.Make.st.of(_, s, r, v)) == out : List<&2, Word(8n)>}; {==}),
        hf => (%Equal.sym(Bool, U32.is_zero(free), False{}, hf) : {Lg.St.out(R.Make.st.of(_, s, r, v)) == out : List<&2, Word(8n)>}; {==}))

def pr.make_limit(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) -> {Lg.St.limit(R.Make.st(st, r, v)) == Lg.St.limit(st) : U32}:
  match st:
    case Cr.Cir.State{regs, cells, +free, next, first, image, pages, +limit, input, out, outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free), {Lg.St.limit(R.Make.st.of(U32.is_zero(free), s, r, v)) == limit : U32},
        ht => (%Equal.sym(Bool, U32.is_zero(free), True{}, ht) : {Lg.St.limit(R.Make.st.of(_, s, r, v)) == limit : U32}; {==}),
        hf => (%Equal.sym(Bool, U32.is_zero(free), False{}, hf) : {Lg.St.limit(R.Make.st.of(_, s, r, v)) == limit : U32}; {==}))

def pr.make_next(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) ->
  {Lg.St.next(R.Make.st(st, r, v)) == Bool.pick(U32, U32.is_zero(Lg.St.free(st)), U32.inc(Lg.St.next(st)), Lg.St.next(st)) : U32}:
  match st:
    case Cr.Cir.State{regs, cells, +free, +next, first, image, pages, limit, input, out, outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free),
        {Lg.St.next(R.Make.st.of(U32.is_zero(free), s, r, v)) == Bool.pick(U32, U32.is_zero(free), U32.inc(next), next) : U32},
        ht => (%Equal.sym(Bool, U32.is_zero(free), True{}, ht) : {Lg.St.next(R.Make.st.of(_, s, r, v)) == Bool.pick(U32, _, U32.inc(next), next) : U32}; {==}),
        hf => (%Equal.sym(Bool, U32.is_zero(free), False{}, hf) : {Lg.St.next(R.Make.st.of(_, s, r, v)) == Bool.pick(U32, _, U32.inc(next), next) : U32}; {==}))

def pr.make_free(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) ->
  {Lg.St.free(R.Make.st(st, r, v)) == R.Alloc.free(st) : U32}:
  match st:
    case Cr.Cir.State{regs, cells, +free, next, first, image, pages, limit, input, out, outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free),
        {Lg.St.free(R.Make.st.of(U32.is_zero(free), s, r, v)) == Bool.pick(U32, U32.is_zero(free), 0, Hp.Fd(1n, cells, free)) : U32},
        ht => (%Equal.sym(Bool, U32.is_zero(free), True{}, ht) : {Lg.St.free(R.Make.st.of(_, s, r, v)) == Bool.pick(U32, _, 0, Hp.Fd(1n, cells, free)) : U32}; {==}),
        hf => (%Equal.sym(Bool, U32.is_zero(free), False{}, hf) : {Lg.St.free(R.Make.st.of(_, s, r, v)) == Bool.pick(U32, _, 0, Hp.Fd(1n, cells, free)) : U32}; {==}))

def pr.make_sp_reg(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.sp())) == True{} : Bool}) ->
  {Lg.St.reg(R.Make.st(st, r, v), Mc.R.sp()) == Lg.St.reg(st, Mc.R.sp()) : U32}:
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  +enr = pr.fix_nregs(x, st, hfix)
  +hrlt0 = K.bool.and_l(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.sp())), hr)
  +hnsp = K.bool.not_t(Nat.is_eq(r, Mc.R.sp()), K.bool.and_r(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.sp())), hr))
  +hrlt = Equal.trans(Bool, Nat.is_lt(r, Lg.St.nregs(st)), Nat.is_lt(r, Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(r, z), Lg.St.nregs(st), Mc.Mach.regs(), enr), hrlt0)
  +ereg = Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Make.st(st, r, v), Mc.R.sp()),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, Mc.R.sp()), Some{R.Alloc.cell(st)}, Lg.Reg(st, Mc.R.sp())),
    Lg.Reg(st, Mc.R.sp()), R.make.regs(st, r, v, Mc.R.sp(), hrlt),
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
  +h6: {U32.is_le(Lg.St.next(st), 268435456) == True{} : Bool},
  +h7: {Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) == True{} : Bool},
  +h8: {U32.is_zero(Lg.St.outn(st)) == True{} : Bool},
  +h9: {Hp.V.no_out(Lg.St.out(st)) == True{} : Bool},
  +h10: {U32.is_zero(Lg.St.free(st)) ||
    Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) == True{} : Bool}) ->
  {Hp.Fix(x, st) == True{} : Bool}:
  +a2 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), h1, h2)
  +a3 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), a2, h3)
  +a4 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)),
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), a3, h4)
  +a5 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), a4, h5)
  +a6 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 268435456), a5, h6)
  +a7 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456),
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), a6, h7)
  +a8 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), a7, h8)
  +a9 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)), Hp.V.no_out(Lg.St.out(st)), a8, h9)
  K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.free(st)) ||
      Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), a9, h10)

# V.same, Ptrs, V.cells frame, and ImgOK preservation
def pr.u32_le_trans(+a: U32, +b: U32, +c: U32, +h1: {U32.is_le(a, b) == True{} : Bool},
  +h2: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_le(a, c) == True{} : Bool}:
  pr.u32_le_of_nat(a, c, N.le_trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c),
    pr.u32_le_nat(a, b, h1), pr.u32_le_nat(b, c, h2)))

def pr.v_same_refl(+m: Cr.Cir.Cells, +c: U32) -> {Hp.V.same(m, m, c) == True{} : Bool}:
  K.bool.and_l(Hp.V.same(m, m, c), True{}, Hp.agree.refl([c], m))

def pr.v_same_f0(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m, c) : U32}:
  +h2 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), h)
  pr.u32_eq_ok(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c),
    K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), h2))

def pr.v_same_f2(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32}:
  +h2 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), h)
  pr.u32_eq_ok(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c),
    K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), h2))

def pr.v_same_f3(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32}:
  pr.u32_eq_ok(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c),
    K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
      U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), h))

def pr.v_same_mask(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.V.mask(m2, c) == Hp.V.mask(m, c) : U32}:
  Equal.cong(U32, U32, f0 => Bool.pick(U32, U32.is_ne(U32.and(f0, Mc.F.build()), 0),
    U32.and(Hs.Tbl.mask(U32.and(f0, 63)), U32.not(U32.shrn(U32.and(f0, 24576), 13n))), Hs.Tbl.mask(U32.and(f0, 63))),
    Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), pr.v_same_f0(m, m2, c, h))

def pr.v_same_ptrs(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Ptrs(m2, c) == Hp.Ptrs(m, c) : List<&2, U32>}:
  +em = pr.v_same_mask(m, m2, c, h)
  +e2 = pr.v_same_f2(m, m2, c, h)
  +e3 = pr.v_same_f3(m, m2, c, h)
  %Equal.sym(U32, Hp.V.mask(m2, c), Hp.V.mask(m, c), em) :
    {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m2, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m2, c), [])) ==
      Hp.Ptrs(m, c) : List<&2, U32>}
  %Equal.sym(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), e2) :
    {Hp.V.opt(U32.and(Hp.V.mask(m, c), 1), _, Hp.V.opt(U32.and(Hp.V.mask(m, c), 2), Hp.Fd(3n, m2, c), [])) ==
      Hp.Ptrs(m, c) : List<&2, U32>}
  %Equal.sym(U32, Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), e3) :
    {Hp.V.opt(U32.and(Hp.V.mask(m, c), 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(Hp.V.mask(m, c), 2), _, [])) ==
      Hp.Ptrs(m, c) : List<&2, U32>}
  {==}

def pr.agree_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.Agree(List.append(&2, U32, xs, ys), m, m2) == True{} : Bool}) -> {Hp.Agree(xs, m, m2) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2),
        K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(List.append(&2, U32, rest, ys), m, m2), h),
        pr.agree_app_l(rest, ys, m, m2, K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(List.append(&2, U32, rest, ys), m, m2), h)))

def pr.agree_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.Agree(List.append(&2, U32, xs, ys), m, m2) == True{} : Bool}) -> {Hp.Agree(ys, m, m2) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      pr.agree_app_r(rest, ys, m, m2, K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(List.append(&2, U32, rest, ys), m, m2), h))

def pr.agree_app_i(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +hx: {Hp.Agree(xs, m, m2) == True{} : Bool}, +hy: {Hp.Agree(ys, m, m2) == True{} : Bool}) ->
  {Hp.Agree(List.append(&2, U32, xs, ys), m, m2) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.same(m, m2, c), Hp.Agree(List.append(&2, U32, rest, ys), m, m2),
        K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2), hx),
        pr.agree_app_i(rest, ys, m, m2, K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2), hx), hy))

def pr.vcells_app_eq.go(zb: Bool, +b: U32, +xs1: List<&2, U32>, +xs2: List<&2, U32>, +r1: List<&2, U32>, +r2: List<&2, U32>,
  +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +ez: {U32.is_zero(b) == zb : Bool},
  +ha: {Hp.Agree(Hp.V.app(b, xs1, r1), m, m2) == True{} : Bool},
  fx: @+hx: {Hp.Agree(xs1, m, m2) == True{} : Bool} -> {xs2 == xs1 : List<&2, U32>},
  fr: @+hr: {Hp.Agree(r1, m, m2) == True{} : Bool} -> {r2 == r1 : List<&2, U32>}) ->
  {Hp.V.app(b, xs2, r2) == Hp.V.app(b, xs1, r1) : List<&2, U32>}:
  match zb:
    case True{}:
      +hr = Equal.trans(Bool, Hp.Agree(r1, m, m2), Hp.Agree(Hp.V.app(b, xs1, r1), m, m2), True{},
        Equal.cong(Bool, Bool, z => Hp.Agree(Bool.pick(List<&2, U32>, z, r1, List.append(&2, U32, xs1, r1)), m, m2),
          True{}, U32.is_zero(b), Equal.sym(Bool, U32.is_zero(b), True{}, ez)), ha)
      %Equal.sym(Bool, U32.is_zero(b), True{}, ez) :
        {Bool.pick(List<&2, U32>, _, r2, List.append(&2, U32, xs2, r2)) == Bool.pick(List<&2, U32>, _, r1, List.append(&2, U32, xs1, r1)) : List<&2, U32>}
      fr(hr)
    case False{}:
      +happ = Equal.trans(Bool, Hp.Agree(List.append(&2, U32, xs1, r1), m, m2), Hp.Agree(Hp.V.app(b, xs1, r1), m, m2), True{},
        Equal.cong(Bool, Bool, z => Hp.Agree(Bool.pick(List<&2, U32>, z, r1, List.append(&2, U32, xs1, r1)), m, m2),
          False{}, U32.is_zero(b), Equal.sym(Bool, U32.is_zero(b), False{}, ez)), ha)
      +ex = fx(pr.agree_app_l(xs1, r1, m, m2, happ))
      +er = fr(pr.agree_app_r(xs1, r1, m, m2, happ))
      %Equal.sym(Bool, U32.is_zero(b), False{}, ez) :
        {Bool.pick(List<&2, U32>, _, r2, List.append(&2, U32, xs2, r2)) == Bool.pick(List<&2, U32>, _, r1, List.append(&2, U32, xs1, r1)) : List<&2, U32>}
      %Equal.sym(List<&2, U32>, xs2, xs1, ex) : {List.append(&2, U32, _, r2) == List.append(&2, U32, xs1, r1) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, xs1, z), r2, r1, er)

def pr.vcells_app_eq(+b: U32, +xs1: List<&2, U32>, +xs2: List<&2, U32>, +r1: List<&2, U32>, +r2: List<&2, U32>,
  +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +ha: {Hp.Agree(Hp.V.app(b, xs1, r1), m, m2) == True{} : Bool},
  fx: @+hx: {Hp.Agree(xs1, m, m2) == True{} : Bool} -> {xs2 == xs1 : List<&2, U32>},
  fr: @+hr: {Hp.Agree(r1, m, m2) == True{} : Bool} -> {r2 == r1 : List<&2, U32>}) ->
  {Hp.V.app(b, xs2, r2) == Hp.V.app(b, xs1, r1) : List<&2, U32>}:
  pr.vcells_app_eq.go(U32.is_zero(b), b, xs1, xs2, r1, r2, m, m2, {==}, ha, fx, fr)

def pr.vcells_frame(g: Nat, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {Hp.Agree(Hp.V.cells(g, m, c), m, m2) == True{} : Bool}) ->
  {Hp.V.cells(g, m2, c) == Hp.V.cells(g, m, c) : List<&2, U32>}:
  match g:
    case 0n:
      {==}
    case 1n++f:
      +mk = Hp.V.mask(m, c)
      +t3 = Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])
      +t2 = Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), t3)
      +hc = K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(t2, m, m2), ha)
      +hr = K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(t2, m, m2), ha)
      +em = pr.v_same_mask(m, m2, c, hc)
      +e2 = pr.v_same_f2(m, m2, c, hc)
      +e3 = pr.v_same_f3(m, m2, c, hc)
      %Equal.sym(U32, Hp.V.mask(m2, c), mk, em) :
        {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m2, c)),
          Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)), []))} == Con{c, t2} : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), e2) :
        {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, _),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)), []))} == Con{c, t2} : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), e3) :
        {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, _), []))} == Con{c, t2} : List<&2, U32>}
      +s3 = Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), [])
      +s2 = Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)), s3)
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z}, s2, t2,
        pr.vcells_app_eq(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)),
          t3, s3, m, m2, hr,
          hx2 => pr.vcells_frame(f, m, m2, Hp.Fd(2n, m, c), hx2),
          hr3 => pr.vcells_app_eq(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)),
            [], [], m, m2, hr3,
            hx3 => pr.vcells_frame(f, m, m2, Hp.Fd(3n, m, c), hx3),
            _ => {==})))

def pr.img_ok_put_gt(+x: Hp.Cx, +m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell,
  +hlt: {U32.is_lt(Hp.Cx.im(x), o) == True{} : Bool},
  +himg: {Hp.ImgOK(x, m) == True{} : Bool}) -> {Hp.ImgOK(x, Cr.Cir.Cells.set(m, o, v)) == True{} : Bool}:
  I.img.frame(x, m, Cr.Cir.Cells.set(m, o, v), himg, I.img.put(x, m, o, v, hlt))

def pr.fresh_room(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool},
  +hn: {U32.is_le(Lg.St.next(R.Make.st(st, r, v)), 268435456) == True{} : Bool}) ->
  {Hp.Room(x, R.Make.st(st, r, v), Con{R.Alloc.cell(st), L}) == True{} : Bool}:
  +st2 = R.Make.st(st, r, v)
  +n = R.Alloc.cell(st)
  +hp = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  +ecells = pr.put_alloc_cells(st, r, v)
  +efree_reg = pr.make_free(st, r, v)
  +enext = pr.make_next(st, r, v)
  +himg = Equal.trans(Bool, Hp.ImgOK(x, Lg.St.cells(st2)), Hp.ImgOK(x, Cr.Cir.Cells.set(Lg.St.cells(st), n, v)), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.ImgOK(x, z), Lg.St.cells(st2), Cr.Cir.Cells.set(Lg.St.cells(st), n, v), ecells),
    pr.img_ok_put_gt(x, Lg.St.cells(st), n, v, pr.fresh_gt_im(x, st, L, hs), pr.fix_img(x, st, hfix)))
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
      K.bool.case(U32.is_zero(Lg.St.free(st)),
        {Hp.Room(x, st2, Con{n, L}) == True{} : Bool},
        hz => (
          +en_eq = Equal.cong(Bool, U32, z => Bool.pick(U32, z, Lg.St.next(st), Lg.St.free(st)),
            U32.is_zero(Lg.St.free(st)), True{}, hz)
          +enext2 = Equal.trans(U32, Lg.St.next(st2),
            Bool.pick(U32, U32.is_zero(Lg.St.free(st)), U32.inc(Lg.St.next(st)), Lg.St.next(st)),
            U32.inc(Lg.St.next(st)), enext,
            Equal.cong(Bool, U32, z => Bool.pick(U32, z, U32.inc(Lg.St.next(st)), Lg.St.next(st)),
              U32.is_zero(Lg.St.free(st)), True{}, hz))
          +efr2 = Equal.trans(U32, Lg.St.free(st2), R.Alloc.free(st), 0, efree_reg,
            Equal.cong(Bool, U32, z => Bool.pick(U32, z, 0, Hp.Fd(1n, Lg.St.cells(st), Lg.St.free(st))),
              U32.is_zero(Lg.St.free(st)), True{}, hz))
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
            K.bool.or_l(U32.is_zero(Lg.St.free(st2)),
              Cr.Cir.is_cell(Lg.St.free(st2), Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)),
              Equal.cong(U32, Bool, z => U32.is_zero(z), Lg.St.free(st2), 0, efr2)))
          +efz = pr.some_eq(List<&2, U32>, F, [],
            Equal.trans(Maybe<&2, List<&2, U32>>, Some{F}, Hp.V.free(st), Some{[]},
              Equal.sym(Maybe<&2, List<&2, U32>>, Hp.V.free(st), Some{F}, efree),
              Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.free(st), Hp.Free.list(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), 0), Some{[]},
                Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), z),
                  Lg.St.free(st), 0, K.u32.is_zero_t(Lg.St.free(st), hz)),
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
              Lg.St.free(st2), 0, efr2),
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
          +f = Lg.St.free(st)
          +en_eq = Equal.cong(Bool, U32, z => Bool.pick(U32, z, Lg.St.next(st), f),
            U32.is_zero(f), False{}, hnz)
          +enext2 = Equal.trans(U32, Lg.St.next(st2),
            Bool.pick(U32, U32.is_zero(f), U32.inc(Lg.St.next(st)), Lg.St.next(st)), Lg.St.next(st), enext,
            Equal.cong(Bool, U32, z => Bool.pick(U32, z, U32.inc(Lg.St.next(st)), Lg.St.next(st)), U32.is_zero(f), False{}, hnz))
          +f2 = Hp.Fd(1n, Lg.St.cells(st), f)
          +efr2 = Equal.trans(U32, Lg.St.free(st2), R.Alloc.free(st), f2, efree_reg,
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
                  Hp.Free.list(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Lg.St.free(st2)),
                  Hp.Free.list(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st2), Lg.St.free(st2)),
                  Hp.Free.list(1n+k, Cr.Cir.Cells.set(Lg.St.cells(st), f, v), f2),
                  Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(U32.to_nat(z), Lg.St.cells(st2), Lg.St.free(st2)),
                    Lg.St.next(st2), Lg.St.next(st), enext2),
                  Equal.trans(Maybe<&2, List<&2, U32>>,
                    Hp.Free.list(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st2), Lg.St.free(st2)),
                    Hp.Free.list(1n+k, Lg.St.cells(st2), Lg.St.free(st2)),
                    Hp.Free.list(1n+k, Cr.Cir.Cells.set(Lg.St.cells(st), f, v), f2),
                    Equal.cong(Nat, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(z, Lg.St.cells(st2), Lg.St.free(st2)),
                      U32.to_nat(Lg.St.next(st)), 1n+k, ek),
                    Equal.trans(Maybe<&2, List<&2, U32>>,
                      Hp.Free.list(1n+k, Lg.St.cells(st2), Lg.St.free(st2)),
                      Hp.Free.list(1n+k, Cr.Cir.Cells.set(Lg.St.cells(st), f, v), Lg.St.free(st2)),
                      Hp.Free.list(1n+k, Cr.Cir.Cells.set(Lg.St.cells(st), f, v), f2),
                      Equal.cong(Cr.Cir.Cells, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(1n+k, z, Lg.St.free(st2)),
                        Lg.St.cells(st2), Cr.Cir.Cells.set(Lg.St.cells(st), f, v), ecells_f),
                      Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(1n+k, Cr.Cir.Cells.set(Lg.St.cells(st), f, v), z),
                        Lg.St.free(st2), f2, efr2)))), hfl2_1k)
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
                {U32.is_zero(Lg.St.free(st2)) ||
                  Cr.Cir.is_cell(Lg.St.free(st2), Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)) == True{} : Bool},
                hf2z => K.bool.or_l(U32.is_zero(Lg.St.free(st2)),
                  Cr.Cir.is_cell(Lg.St.free(st2), Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)),
                  Equal.trans(Bool, U32.is_zero(Lg.St.free(st2)), U32.is_zero(f2), True{},
                    Equal.cong(U32, Bool, z => U32.is_zero(z), Lg.St.free(st2), f2, efr2), hf2z)),
                hf2nz =>
                  pr.free_list_head_elim(k, Lg.St.cells(st), f2, F2,
                    {U32.is_zero(Lg.St.free(st2)) ||
                      Cr.Cir.is_cell(Lg.St.free(st2), Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)) == True{} : Bool},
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
                      K.bool.or_r(U32.is_zero(Lg.St.free(st2)),
                        Cr.Cir.is_cell(Lg.St.free(st2), Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)),
                        Equal.trans(Bool, Cr.Cir.is_cell(Lg.St.free(st2), Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)),
                          Cr.Cir.is_cell(f2, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)), True{},
                          Equal.cong(U32, Bool, z => Cr.Cir.is_cell(z, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)),
                            Lg.St.free(st2), f2, efr2), hicf2)))))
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
# Section 4C: Shared V.cells, Header, and Fresh-Cell Preservation Helpers
# =============================================================================

def pr.vtm_not_build(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +he: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}:
  +hchk = Hp.view.chk(g, x, m, c, d, t, he)
  +p1 = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +p2 = Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t))
  +p3 = Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +p4 = Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())
  +p5 = Hp.V.q.ok(Hp.Qn(m, c), t)
  +p6 = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t)
  +h7 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6 && Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c), hchk)
  +h6 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6, Hp.V.fv.ok(m, c), h7)
  +h5 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, p6, h6)
  +h4 = K.bool.and_l(p1 && p2 && p3 && p4, p5, h5)
  +h3 = K.bool.and_l(p1 && p2 && p3, p4, h4)
  +h2 = K.bool.and_l(p1 && p2, p3, h3)
  K.bool.not_t(Hp.Fl(m, c, Mc.F.build()), K.bool.and_l(p1, p2, h2))

def pr.cmp_eq_of_nat(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), +e: {x == y : Nat}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case EQ{}:
      {==}
    case LT{}:
      Empty.absurd({False{} == True{} : Bool},
        N.not_succ_le(x, N.le_rw_r(1n+x, y, x, Equal.sym(Nat, x, y, e), h)))
    case GT{}:
      Empty.absurd({False{} == True{} : Bool},
        N.not_succ_le(y, N.le_rw_r(1n+y, x, y, e, h)))

def pr.u32_to_nat_inj(+a: U32, +b: U32, +e: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  pr.u32_eq_ok(a, b, pr.cmp_eq_of_nat(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e))

def pr.nat_in_3(r: Nat, -G: Type, hle: N.Le(r, 3n),
  f0: @+e: {r == 0n : Nat} -> G, f1: @+e: {r == 1n : Nat} -> G,
  f2: @+e: {r == 2n : Nat} -> G, f3: @+e: {r == 3n : Nat} -> G) -> G:
  match r:
    case 0n:
      f0({==})
    case 1n:
      f1({==})
    case 2n:
      f2({==})
    case 3n:
      f3({==})
    case 4n+_:
      Empty.absurd(G, hle)

def pr.u32_in_19_22(+tg: U32, -G: Type,
  +h19: {U32.is_le(19, tg) == True{} : Bool}, +h22: {U32.is_le(tg, 22) == True{} : Bool},
  f19: @+e: {tg == 19 : U32} -> G, f20: @+e: {tg == 20 : U32} -> G,
  f21: @+e: {tg == 21 : U32} -> G, f22: @+e: {tg == 22 : U32} -> G) -> G:
  +n = U32.to_nat(tg)
  +h19n = pr.u32_le_nat(19, tg, h19)
  +h22n = pr.u32_le_nat(tg, 22, h22)
  +r = Nat.sub(n, 19n)
  +es = pr.nat_sub_add(19n, n, h19n)
  +hr = N.le_rw_l(n, Nat.add(19n, r), 22n, Equal.sym(Nat, Nat.add(19n, r), n, es), h22n)
  pr.nat_in_3(r, G, hr,
    er => f19(pr.u32_to_nat_inj(tg, 19, Equal.trans(Nat, n, Nat.add(19n, r), 19n, Equal.sym(Nat, Nat.add(19n, r), n, es), Equal.cong(Nat, Nat, z => Nat.add(19n, z), r, 0n, er)))),
    er => f20(pr.u32_to_nat_inj(tg, 20, Equal.trans(Nat, n, Nat.add(19n, r), 20n, Equal.sym(Nat, Nat.add(19n, r), n, es), Equal.cong(Nat, Nat, z => Nat.add(19n, z), r, 1n, er)))),
    er => f21(pr.u32_to_nat_inj(tg, 21, Equal.trans(Nat, n, Nat.add(19n, r), 21n, Equal.sym(Nat, Nat.add(19n, r), n, es), Equal.cong(Nat, Nat, z => Nat.add(19n, z), r, 2n, er)))),
    er => f22(pr.u32_to_nat_inj(tg, 22, Equal.trans(Nat, n, Nat.add(19n, r), 22n, Equal.sym(Nat, Nat.add(19n, r), n, es), Equal.cong(Nat, Nat, z => Nat.add(19n, z), r, 3n, er)))))

def pr.u32_and_zero_l(+b: U32) -> {U32.is_zero(U32.and(0, b)) == True{} : Bool}:
  Equal.cong(U32, Bool, z => U32.is_zero(z), U32.and(0, b), 0, Hs.mask.zero_and(b))

def pr.vtag_of_eq_of_mask_nz(+tg: U32, +bit: U32,
  +hne22: {U32.is_eq(tg, Mc.T.con()) == False{} : Bool},
  +hnz: {U32.is_zero(U32.and(Hs.Tbl.mask(tg), bit)) == False{} : Bool}) ->
  {Hp.V.tag.of(tg) == tg : U32}:
  K.bool.case(U32.is_le(19, tg) && U32.is_le(tg, 22), {Hp.V.tag.of(tg) == tg : U32},
    ht => (
      +h19 = K.bool.and_l(U32.is_le(19, tg), U32.is_le(tg, 22), ht)
      +h22 = K.bool.and_r(U32.is_le(19, tg), U32.is_le(tg, 22), ht)
      pr.u32_in_19_22(tg, {Hp.V.tag.of(tg) == tg : U32}, h19, h22,
        e => K.bool.tf({Hp.V.tag.of(tg) == tg : U32}, Equal.trans(Bool, True{}, U32.is_zero(U32.and(Hs.Tbl.mask(tg), bit)), False{},
          Equal.trans(Bool, True{}, U32.is_zero(U32.and(0, bit)), U32.is_zero(U32.and(Hs.Tbl.mask(tg), bit)),
            Equal.sym(Bool, U32.is_zero(U32.and(0, bit)), True{}, pr.u32_and_zero_l(bit)),
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), bit)), 19, tg, Equal.sym(U32, tg, 19, e))), hnz)),
        e => K.bool.tf({Hp.V.tag.of(tg) == tg : U32}, Equal.trans(Bool, True{}, U32.is_zero(U32.and(Hs.Tbl.mask(tg), bit)), False{},
          Equal.trans(Bool, True{}, U32.is_zero(U32.and(0, bit)), U32.is_zero(U32.and(Hs.Tbl.mask(tg), bit)),
            Equal.sym(Bool, U32.is_zero(U32.and(0, bit)), True{}, pr.u32_and_zero_l(bit)),
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), bit)), 20, tg, Equal.sym(U32, tg, 20, e))), hnz)),
        e => K.bool.tf({Hp.V.tag.of(tg) == tg : U32}, Equal.trans(Bool, True{}, U32.is_zero(U32.and(Hs.Tbl.mask(tg), bit)), False{},
          Equal.trans(Bool, True{}, U32.is_zero(U32.and(0, bit)), U32.is_zero(U32.and(Hs.Tbl.mask(tg), bit)),
            Equal.sym(Bool, U32.is_zero(U32.and(0, bit)), True{}, pr.u32_and_zero_l(bit)),
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), bit)), 21, tg, Equal.sym(U32, tg, 21, e))), hnz)),
        e => K.bool.tf({Hp.V.tag.of(tg) == tg : U32}, Equal.trans(Bool, True{}, U32.is_eq(tg, Mc.T.con()), False{},
          Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.T.con()), 22, tg, Equal.sym(U32, tg, 22, e)), hne22)))),
    hf => (
      %Equal.sym(Bool, U32.is_le(19, tg) && U32.is_le(tg, 22), False{}, hf) : {Bool.pick(U32, _, 10, tg) == tg : U32}
      {==}))

def pr.vtag_lt25(t: Bk.Term) -> {U32.is_lt(Hp.V.tag(t), 25) == True{} : Bool}:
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

def pr.vtm_tag_lt25(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +he: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {U32.is_lt(Hp.Tg(m, c), 25) == True{} : Bool}:
  +tg = Hp.Tg(m, c)
  K.bool.case(U32.is_le(19, tg) && U32.is_le(tg, 22), {U32.is_lt(tg, 25) == True{} : Bool},
    ht => (
      +h22 = pr.u32_le_nat(tg, 22, K.bool.and_r(U32.is_le(19, tg), U32.is_le(tg, 22), ht))
      pr.u32_lt_of_nat(tg, 25, N.le_trans(1n+U32.to_nat(tg), 23n, 25n, h22, Unit{}))),
    hf => (
      +eof = Equal.cong(Bool, U32, z => Bool.pick(U32, z, 10, tg), U32.is_le(19, tg) && U32.is_le(tg, 22), False{}, hf)
      +etg = Equal.trans(U32, tg, Hp.V.tag.of(tg), Hp.V.tag(t),
        Equal.sym(U32, Hp.V.tag.of(tg), tg, eof), Hp.view.tag(g, x, m, c, d, t, he))
      Equal.trans(Bool, U32.is_lt(tg, 25), U32.is_lt(Hp.V.tag(t), 25), True{},
        Equal.cong(U32, Bool, z => U32.is_lt(z, 25), tg, Hp.V.tag(t), etg), pr.vtag_lt25(t))))

def pr.vtm_nonzero(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +he: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {U32.is_zero(c) == False{} : Bool}:
  match g:
    case 0n:
      pr.none_ne_some(Bk.Term, {U32.is_zero(c) == False{} : Bool}, t, he)
    case 1n:
      K.bool.case(U32.is_zero(c), {U32.is_zero(c) == False{} : Bool},
        hz => (
          +r = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
            e => None{}, e => None{}, tg => d1 => d2 => k => None{})
          +en = Equal.trans(Maybe<&2, Bk.Term>, None{}, Hp.V.keep(U32.is_zero(c), r, x, m, c, d), Some{t},
            Equal.cong(Bool, Maybe<&2, Bk.Term>, z => Hp.V.keep(z, r, x, m, c, d), True{}, U32.is_zero(c),
              Equal.sym(Bool, U32.is_zero(c), True{}, hz)), he)
          pr.none_ne_some(Bk.Term, {U32.is_zero(c) == False{} : Bool}, t, en)),
        hf => hf)
    case 2n++f2:
      K.bool.case(U32.is_zero(c), {U32.is_zero(c) == False{} : Bool},
        hz => (
          +p = Hp.Fd(3n, m, c)
          +r = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
            e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f2, x, m, p, e),
            tg => d1 => d2 => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), k))
          +en = Equal.trans(Maybe<&2, Bk.Term>, None{}, Hp.V.keep(U32.is_zero(c), r, x, m, c, d), Some{t},
            Equal.cong(Bool, Maybe<&2, Bk.Term>, z => Hp.V.keep(z, r, x, m, c, d), True{}, U32.is_zero(c),
              Equal.sym(Bool, U32.is_zero(c), True{}, hz)), he)
          pr.none_ne_some(Bk.Term, {U32.is_zero(c) == False{} : Bool}, t, en)),
        hf => hf)

def pr.vis_elim(r: Maybe<&2, Bk.Term>, +t: Bk.Term, -G: Type,
  +h: {Hp.V.is(r, t) == True{} : Bool},
  cont: @+e: {r == Some{t} : Maybe<&2, Bk.Term>} -> G) -> G:
  match r:
    case None{}:
      K.bool.ff(G, h)
    case Some{+u}:
      cont(Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, u, t, C.term.is_eq_ok(u, t, h)))

def pr.vis_some(+t: Bk.Term) -> {Hp.V.is(Some{t}, t) == True{} : Bool}:
  C.term.is_eq_refl(t)

def pr.ex_elim(-A: Data, -B: A -> Type, -G: Type, q: &a:A -> B(a), k: @+a: A -> B(a) -> G) -> G:
  match q:
    case Tuple{+a, b}:
      k(a, b)

def pr.vkid_some(k: Nat, t: Bk.Term,
  +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), Hp.V.bit(k))) == False{} : Bool},
  +hna: {Bool.not(Nat.is_eq(k, 3n) && Hp.V.has_aux(Hp.V.tag(t))) == True{} : Bool}) ->
  (&u:Bk.Term -> {Hp.V.kid(t, k) == Some{u} : Maybe<&2, Bk.Term>}):
  match k:
    case 0n:
      K.bool.tf(&u:Bk.Term -> {Hp.V.kid(t, 0n) == Some{u} : Maybe<&2, Bk.Term>},
        Equal.trans(Bool, True{}, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 0)), False{},
          Equal.sym(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 0)), True{},
            Equal.cong(U32, Bool, z => U32.is_zero(z), U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 0), 0, Hs.mask.and_zero(Hs.Tbl.mask(Hp.V.tag(t))))), hk))
    case 1n:
      K.bool.tf(&u:Bk.Term -> {Hp.V.kid(t, 1n) == Some{u} : Maybe<&2, Bk.Term>},
        Equal.trans(Bool, True{}, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 0)), False{},
          Equal.sym(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 0)), True{},
            Equal.cong(U32, Bool, z => U32.is_zero(z), U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 0), 0, Hs.mask.and_zero(Hs.Tbl.mask(Hp.V.tag(t))))), hk))
    case 2n:
      match t:
        case Bk.Term.Var{_}:
          K.bool.tf(&u:Bk.Term -> {None{} == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Ref{_}:
          K.bool.tf(&u:Bk.Term -> {None{} == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Ann{+a, _}:
          Tuple{a, {==}}
        case Bk.Term.Let{_, +a, _}:
          Tuple{a, {==}}
        case Bk.Term.Typ{+a}:
          Tuple{a, {==}}
        case Bk.Term.Min{+a, _}:
          Tuple{a, {==}}
        case Bk.Term.All{_, +a, _}:
          Tuple{a, {==}}
        case Bk.Term.Lam{_, +a}:
          Tuple{a, {==}}
        case Bk.Term.App{_, +a, _}:
          Tuple{a, {==}}
        case Bk.Term.Sig{_, +a, _}:
          Tuple{a, {==}}
        case Bk.Term.Tup{_, +a, _}:
          Tuple{a, {==}}
        case Bk.Term.Prj{+a}:
          Tuple{a, {==}}
        case Bk.Term.Enu{_}:
          K.bool.tf(&u:Bk.Term -> {None{} == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Lab{_}:
          K.bool.tf(&u:Bk.Term -> {None{} == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Mat{_, _, _}:
          K.bool.tf(&u:Bk.Term -> {None{} == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Efq{}:
          K.bool.tf(&u:Bk.Term -> {None{} == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Eql{+a, _, _}:
          Tuple{a, {==}}
        case Bk.Term.Rfl{}:
          K.bool.tf(&u:Bk.Term -> {None{} == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Rwt{+a, _, _}:
          Tuple{a, {==}}
    case 3n:
      match t:
        case Bk.Term.Var{_}:
          K.bool.tf(&u:Bk.Term -> {None{} == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Ref{_}:
          K.bool.tf(&u:Bk.Term -> {None{} == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Ann{_, +b}:
          Tuple{b, {==}}
        case Bk.Term.Let{_, _, +b}:
          Tuple{b, {==}}
        case Bk.Term.Typ{_}:
          K.bool.tf(&u:Bk.Term -> {None{} == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Min{_, +b}:
          Tuple{b, {==}}
        case Bk.Term.All{_, _, +b}:
          Tuple{b, {==}}
        case Bk.Term.Lam{_, _}:
          K.bool.tf(&u:Bk.Term -> {None{} == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.App{_, _, +b}:
          Tuple{b, {==}}
        case Bk.Term.Sig{_, _, +b}:
          Tuple{b, {==}}
        case Bk.Term.Tup{_, _, +b}:
          Tuple{b, {==}}
        case Bk.Term.Prj{_}:
          K.bool.tf(&u:Bk.Term -> {None{} == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Enu{_}:
          K.bool.tf(&u:Bk.Term -> {None{} == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Lab{_}:
          K.bool.tf(&u:Bk.Term -> {None{} == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Mat{_, _, _}:
          K.bool.ff(&u:Bk.Term -> {None{} == Some{u} : Maybe<&2, Bk.Term>}, hna)
        case Bk.Term.Efq{}:
          K.bool.tf(&u:Bk.Term -> {None{} == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Eql{_, _, _}:
          K.bool.ff(&u:Bk.Term -> {None{} == Some{u} : Maybe<&2, Bk.Term>}, hna)
        case Bk.Term.Rfl{}:
          K.bool.tf(&u:Bk.Term -> {None{} == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Rwt{_, _, _}:
          K.bool.ff(&u:Bk.Term -> {None{} == Some{u} : Maybe<&2, Bk.Term>}, hna)
    case 4n+p:
      K.bool.tf(&u:Bk.Term -> {Hp.V.kid(t, 4n+p) == Some{u} : Maybe<&2, Bk.Term>},
        Equal.trans(Bool, True{}, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 0)), False{},
          Equal.sym(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 0)), True{},
            Equal.cong(U32, Bool, z => U32.is_zero(z), U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 0), 0, Hs.mask.and_zero(Hs.Tbl.mask(Hp.V.tag(t))))), hk))

def pr.aux_ab_elim(t: Bk.Term, -G: Type, +haux: {Hp.V.has_aux(Hp.V.tag(t)) == True{} : Bool},
  cont: @+a: Bk.Term -> @+b: Bk.Term ->
    @+ea: {Hp.V.aux.a(t) == Some{a} : Maybe<&2, Bk.Term>} ->
    @+eb: {Hp.V.aux.b(t) == Some{b} : Maybe<&2, Bk.Term>} -> G) -> G:
  match t:
    case Bk.Term.Mat{_, +h, +ml}:
      cont(h, ml, {==}, {==})
    case Bk.Term.Eql{_, +b, +u}:
      cont(b, u, {==}, {==})
    case Bk.Term.Rwt{_, +P, +f}:
      cont(P, f, {==}, {==})
    case Bk.Term.Var{_}:
      K.bool.ff(G, haux)
    case Bk.Term.Ref{_}:
      K.bool.ff(G, haux)
    case Bk.Term.Ann{_, _}:
      K.bool.ff(G, haux)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff(G, haux)
    case Bk.Term.Typ{_}:
      K.bool.ff(G, haux)
    case Bk.Term.Min{_, _}:
      K.bool.ff(G, haux)
    case Bk.Term.All{_, _, _}:
      K.bool.ff(G, haux)
    case Bk.Term.Lam{_, _}:
      K.bool.ff(G, haux)
    case Bk.Term.App{_, _, _}:
      K.bool.ff(G, haux)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff(G, haux)
    case Bk.Term.Tup{_, _, _}:
      K.bool.ff(G, haux)
    case Bk.Term.Prj{_}:
      K.bool.ff(G, haux)
    case Bk.Term.Enu{_}:
      K.bool.ff(G, haux)
    case Bk.Term.Lab{_}:
      K.bool.ff(G, haux)
    case Bk.Term.Efq{}:
      K.bool.ff(G, haux)
    case Bk.Term.Rfl{}:
      K.bool.ff(G, haux)

def pr.aux_tag_cases(t: Bk.Term, -G: Type,
  f23: @+e: {Hp.V.aux.tag(t) == 23 : U32} -> G,
  f24: @+e: {Hp.V.aux.tag(t) == 24 : U32} -> G) -> G:
  match t:
    case Bk.Term.Var{_}:
      f23({==})
    case Bk.Term.Ref{_}:
      f23({==})
    case Bk.Term.Ann{_, _}:
      f23({==})
    case Bk.Term.Let{_, _, _}:
      f23({==})
    case Bk.Term.Typ{_}:
      f23({==})
    case Bk.Term.Min{_, _}:
      f23({==})
    case Bk.Term.All{_, _, _}:
      f23({==})
    case Bk.Term.Lam{_, _}:
      f23({==})
    case Bk.Term.App{_, _, _}:
      f23({==})
    case Bk.Term.Sig{_, _, _}:
      f23({==})
    case Bk.Term.Tup{_, _, _}:
      f23({==})
    case Bk.Term.Prj{_}:
      f23({==})
    case Bk.Term.Enu{_}:
      f23({==})
    case Bk.Term.Lab{_}:
      f23({==})
    case Bk.Term.Mat{_, _, _}:
      f23({==})
    case Bk.Term.Efq{}:
      f23({==})
    case Bk.Term.Eql{_, _, _}:
      f23({==})
    case Bk.Term.Rfl{}:
      f23({==})
    case Bk.Term.Rwt{_, _, _}:
      f24({==})

def pr.aux_tag_mask(+t: Bk.Term) -> {Hs.Tbl.mask(Hp.V.aux.tag(t)) == 3 : U32}:
  pr.aux_tag_cases(t, {Hs.Tbl.mask(Hp.V.aux.tag(t)) == 3 : U32},
    e => Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.V.aux.tag(t), 23, e),
    e => Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.V.aux.tag(t), 24, e))

def pr.aux_tag_lt25(+t: Bk.Term) -> {U32.is_lt(Hp.V.aux.tag(t), 25) == True{} : Bool}:
  pr.aux_tag_cases(t, {U32.is_lt(Hp.V.aux.tag(t), 25) == True{} : Bool},
    e => Equal.cong(U32, Bool, z => U32.is_lt(z, 25), Hp.V.aux.tag(t), 23, e),
    e => Equal.cong(U32, Bool, z => U32.is_lt(z, 25), Hp.V.aux.tag(t), 24, e))

def pr.has_aux_not_con(+tg: U32, +haux: {Hp.V.has_aux(tg) == True{} : Bool}) ->
  {Hp.V.tag.of(tg) == tg : U32}:
  pr.or_elim(U32.is_eq(tg, 14) || U32.is_eq(tg, 16), U32.is_eq(tg, 18), {Hp.V.tag.of(tg) == tg : U32}, haux,
    h1416 => pr.or_elim(U32.is_eq(tg, 14), U32.is_eq(tg, 16), {Hp.V.tag.of(tg) == tg : U32}, h1416,
      h14 => (
        +e = pr.u32_eq_ok(tg, 14, h14)
        %Equal.sym(U32, tg, 14, e) : {Hp.V.tag.of(_) == _ : U32}
        {==}),
      h16 => (
        +e = pr.u32_eq_ok(tg, 16, h16)
        %Equal.sym(U32, tg, 16, e) : {Hp.V.tag.of(_) == _ : U32}
        {==})),
    h18 => (
      +e = pr.u32_eq_ok(tg, 18, h18)
      %Equal.sym(U32, tg, 18, e) : {Hp.V.tag.of(_) == _ : U32}
      {==}))

def pr.vaux_chk_parts(+m: Cr.Cir.Cells, +p: U32, +atg: U32, -G: Type,
  +hachk: {Hp.V.aux.chk(m, p, atg) == True{} : Bool},
  cont: @+etg: {Hp.Tg(m, p) == atg : U32} -> @+hnb: {Hp.Fl(m, p, Mc.F.build()) == False{} : Bool} -> G) -> G:
  +h4 = K.bool.and_l(Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), atg) && Bool.not(Hp.Fl(m, p, Mc.F.build())) && Hp.V.fv.ok(m, p),
    Hp.V.st.ok(m, p), hachk)
  +h3 = K.bool.and_l(Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), atg) && Bool.not(Hp.Fl(m, p, Mc.F.build())),
    Hp.V.fv.ok(m, p), h4)
  +h2 = K.bool.and_l(Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), atg), Bool.not(Hp.Fl(m, p, Mc.F.build())), h3)
  +hnb = K.bool.not_t(Hp.Fl(m, p, Mc.F.build()), K.bool.and_r(Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), atg), Bool.not(Hp.Fl(m, p, Mc.F.build())), h3))
  +etg = pr.u32_eq_ok(Hp.Tg(m, p), atg, K.bool.and_r(Bool.not(U32.is_zero(p)), U32.is_eq(Hp.Tg(m, p), atg), h2))
  cont(etg, hnb)

def pr.vaux_mask_3(+m: Cr.Cir.Cells, +p: U32, +t: Bk.Term,
  +hachk: {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool}) -> {Hp.V.mask(m, p) == 3 : U32}:
  pr.vaux_chk_parts(m, p, Hp.V.aux.tag(t), {Hp.V.mask(m, p) == 3 : U32}, hachk, etg => hnb =>
    Equal.trans(U32, Hp.V.mask(m, p), Hs.Tbl.mask(Hp.Tg(m, p)), 3,
      Equal.cong(Bool, U32, z => Bool.pick(U32, z,
        U32.and(Hs.Tbl.mask(Hp.Tg(m, p)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, p), 24576), 13n))),
        Hs.Tbl.mask(Hp.Tg(m, p))), Hp.Fl(m, p, Mc.F.build()), False{}, hnb),
      Equal.trans(U32, Hs.Tbl.mask(Hp.Tg(m, p)), Hs.Tbl.mask(Hp.V.aux.tag(t)), 3,
        Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, p), Hp.V.aux.tag(t), etg), pr.aux_tag_mask(t))))

def pr.p_eq_elim(-T: Type, -a: T, -b: T, -B: Type, -G: Type, p: Pair({a == b : T}, B),
  k: @+e: {a == b : T} -> B -> G) -> G:
  match p:
    case Tuple{+e, x}:
      k(e, x)

def pr.vaux_elim_go(+f2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, -G: Type,
  +hauxt: {Hp.V.has_aux(Hp.V.tag(t)) == True{} : Bool},
  p: Pair({Hp.V.aux.chk(m, Hp.Fd(3n, m, c), Hp.V.aux.tag(t)) == True{} : Bool},
    Pair({Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.aux.a(t) : Maybe<&2, Bk.Term>},
     {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Hp.V.aux.b(t) : Maybe<&2, Bk.Term>})),
  cont: @+ta: Bk.Term -> @+tb: Bk.Term ->
    @+hachk: {Hp.V.aux.chk(m, Hp.Fd(3n, m, c), Hp.V.aux.tag(t)) == True{} : Bool} ->
    @+ea: {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Some{ta} : Maybe<&2, Bk.Term>} ->
    @+eb: {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Some{tb} : Maybe<&2, Bk.Term>} -> G) -> G:
  pr.p_eq_elim(Bool, Hp.V.aux.chk(m, Hp.Fd(3n, m, c), Hp.V.aux.tag(t)), True{},
    Pair({Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.aux.a(t) : Maybe<&2, Bk.Term>},
      {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Hp.V.aux.b(t) : Maybe<&2, Bk.Term>}), G, p,
    hachk => p2 =>
      pr.p_eq_elim(Maybe<&2, Bk.Term>,
        Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))), Hp.V.aux.a(t),
        {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Hp.V.aux.b(t) : Maybe<&2, Bk.Term>}, G, p2,
        ea0 => eb0 =>
          pr.aux_ab_elim(t, G, hauxt, ta => tb => eaa => ebb =>
            cont(ta, tb, hachk,
              Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))),
                Hp.V.aux.a(t), Some{ta}, ea0, eaa),
              Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d),
                Hp.V.aux.b(t), Some{tb}, eb0, ebb)))))

def pr.vaux_elim(+f2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, -G: Type,
  +he: {Hp.V.tm(2n+f2, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +haux: {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
  cont: @+ta: Bk.Term -> @+tb: Bk.Term ->
    @+hachk: {Hp.V.aux.chk(m, Hp.Fd(3n, m, c), Hp.V.aux.tag(t)) == True{} : Bool} ->
    @+ea: {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Some{ta} : Maybe<&2, Bk.Term>} ->
    @+eb: {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Some{tb} : Maybe<&2, Bk.Term>} -> G) -> G:
  +etg = Equal.trans(U32, Hp.Tg(m, c), Hp.V.tag.of(Hp.Tg(m, c)), Hp.V.tag(t),
    Equal.sym(U32, Hp.V.tag.of(Hp.Tg(m, c)), Hp.Tg(m, c), pr.has_aux_not_con(Hp.Tg(m, c), haux)),
    Hp.view.tag(2n+f2, x, m, c, d, t, he))
  +hauxt = Equal.trans(Bool, Hp.V.has_aux(Hp.V.tag(t)), Hp.V.has_aux(Hp.Tg(m, c)), True{},
    Equal.cong(U32, Bool, z => Hp.V.has_aux(z), Hp.V.tag(t), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg)), haux)
  pr.vaux_elim_go(f2, x, m, c, d, t, G, hauxt, Hp.view.aux(f2, x, m, c, d, t, he, haux), cont)

def pr.vcon_elim_go(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, -G: Type,
  p: &hd:Bk.Term -> &tl:Bk.Term ->
    Pair({t == Hp.V.con(hd, tl) : Bk.Term},
      Pair({Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d) == Some{hd} : Maybe<&2, Bk.Term>},
        {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d) == Some{tl} : Maybe<&2, Bk.Term>})),
  cont: @+hd: Bk.Term -> @+tl: Bk.Term ->
    @+eh: {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d) == Some{hd} : Maybe<&2, Bk.Term>} ->
    @+etl: {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d) == Some{tl} : Maybe<&2, Bk.Term>} -> G) -> G:
  pr.ex_elim(Bk.Term, hd => &tl:Bk.Term -> Pair({t == Hp.V.con(hd, tl) : Bk.Term},
    Pair({Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d) == Some{hd} : Maybe<&2, Bk.Term>},
      {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d) == Some{tl} : Maybe<&2, Bk.Term>})), G, p,
    hd => p1 =>
      pr.ex_elim(Bk.Term, tl => Pair({t == Hp.V.con(hd, tl) : Bk.Term},
        Pair({Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d) == Some{hd} : Maybe<&2, Bk.Term>},
          {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d) == Some{tl} : Maybe<&2, Bk.Term>})), G, p1,
        tl => p2 =>
          pr.p_eq_elim(Bk.Term, t, Hp.V.con(hd, tl),
            Pair({Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d) == Some{hd} : Maybe<&2, Bk.Term>},
              {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d) == Some{tl} : Maybe<&2, Bk.Term>}), G, p2,
            _ => p3 =>
              pr.p_eq_elim(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Some{hd},
                {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d) == Some{tl} : Maybe<&2, Bk.Term>}, G, p3,
                eh => etl => cont(hd, tl, eh, etl)))))

def pr.vcon_elim(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, -G: Type,
  +he: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +htg: {Hp.Tg(m, c) == Mc.T.con() : U32},
  cont: @+hd: Bk.Term -> @+tl: Bk.Term ->
    @+eh: {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d) == Some{hd} : Maybe<&2, Bk.Term>} ->
    @+etl: {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d) == Some{tl} : Maybe<&2, Bk.Term>} -> G) -> G:
  pr.vcon_elim_go(f, x, m, c, d, t, G, Hp.view.con(f, x, m, c, d, t, he, htg), cont)

def pr.vcells_kid_use(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: Nat, +t: Bk.Term, -G: Type,
  +ekid: {Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == Hp.V.kid(t, k) : Maybe<&2, Bk.Term>},
  p: &u:Bk.Term -> {Hp.V.kid(t, k) == Some{u} : Maybe<&2, Bk.Term>},
  cont: @+u: Bk.Term -> @+eu: {Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == Some{u} : Maybe<&2, Bk.Term>} -> G) -> G:
  pr.ex_elim(Bk.Term, u => {Hp.V.kid(t, k) == Some{u} : Maybe<&2, Bk.Term>}, G, p, u => eu =>
    cont(u, Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))),
      Hp.V.kid(t, k), Some{u}, ekid, eu)))

def pr.vcells_kid_elim(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: Nat, +t: Bk.Term, -G: Type,
  +he: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), Hp.V.bit(k))) == False{} : Bool},
  +hd: {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(Nat.is_eq(k, 3n) && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool},
  cont: @+u: Bk.Term -> @+eu: {Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == Some{u} : Maybe<&2, Bk.Term>} -> G) -> G:
  +hne22 = K.bool.not_t(U32.is_eq(Hp.Tg(m, c), Mc.T.con()),
    K.bool.and_l(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), Bool.not(Nat.is_eq(k, 3n) && Hp.V.has_aux(Hp.Tg(m, c))), hd))
  +hna = K.bool.and_r(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), Bool.not(Nat.is_eq(k, 3n) && Hp.V.has_aux(Hp.Tg(m, c))), hd)
  +etg = Equal.trans(U32, Hp.Tg(m, c), Hp.V.tag.of(Hp.Tg(m, c)), Hp.V.tag(t),
    Equal.sym(U32, Hp.V.tag.of(Hp.Tg(m, c)), Hp.Tg(m, c), pr.vtag_of_eq_of_mask_nz(Hp.Tg(m, c), Hp.V.bit(k), hne22, hk)),
    Hp.view.tag(1n+f, x, m, c, d, t, he))
  +hkt = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), Hp.V.bit(k))),
    U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), Hp.V.bit(k))), False{},
    Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), Hp.V.bit(k))), Hp.V.tag(t), Hp.Tg(m, c),
      Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg)), hk)
  +hnat = Equal.trans(Bool, Bool.not(Nat.is_eq(k, 3n) && Hp.V.has_aux(Hp.V.tag(t))),
    Bool.not(Nat.is_eq(k, 3n) && Hp.V.has_aux(Hp.Tg(m, c))), True{},
    Equal.cong(U32, Bool, z => Bool.not(Nat.is_eq(k, 3n) && Hp.V.has_aux(z)), Hp.V.tag(t), Hp.Tg(m, c),
      Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg)), hna)
  pr.vcells_kid_use(f, x, m, c, d, k, t, G, Hp.view.kid(f, x, m, c, d, k, t, he, hk, hd), pr.vkid_some(k, t, hkt, hnat), cont)

def pr.vcells_more_app(+b: U32, +xs1: List<&2, U32>, +xs2: List<&2, U32>, +r1: List<&2, U32>, +r2: List<&2, U32>,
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

def pr.vcells_more_step(+f: Nat, +h: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +he: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  r2c: @+c2: U32 -> @+d2: Nat -> @+t2: Bk.Term ->
       @+he2: {Hp.V.tm(f, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} ->
       {Hp.V.cells(Nat.add(f, h), m, c2) == Hp.V.cells(f, m, c2) : List<&2, U32>},
  r2k: @+c2: U32 -> @+d2: Nat -> @+t2: Bk.Term ->
       @+he2: {Hp.V.tm(f, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} ->
       {Hp.V.cells(Nat.add(f, h), m, c2) == Hp.V.cells(f, m, c2) : List<&2, U32>},
  r3c: @+c2: U32 -> @+d2: Nat -> @+t2: Bk.Term ->
       @+he2: {Hp.V.tm(f, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} ->
       {Hp.V.cells(Nat.add(f, h), m, c2) == Hp.V.cells(f, m, c2) : List<&2, U32>},
  r3k: @+c2: U32 -> @+d2: Nat -> @+t2: Bk.Term ->
       @+he2: {Hp.V.tm(f, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} ->
       {Hp.V.cells(Nat.add(f, h), m, c2) == Hp.V.cells(f, m, c2) : List<&2, U32>},
  on_aux: @+haux: {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool} ->
          {Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)) == Hp.V.cells(f, m, Hp.Fd(3n, m, c)) : List<&2, U32>}) ->
  {Hp.V.cells(1n+Nat.add(f, h), m, c) == Hp.V.cells(1n+f, m, c) : List<&2, U32>}:
  +hnb = pr.vtm_not_build(1n+f, x, m, c, d, t, he)
  +emk = Equal.cong(Bool, U32, z => Bool.pick(U32, z,
    U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))),
    Hs.Tbl.mask(Hp.Tg(m, c))), Hp.Fl(m, c, Mc.F.build()), False{}, hnb)
  +mk = Hs.Tbl.mask(Hp.Tg(m, c))
  %Equal.sym(U32, Hp.V.mask(m, c), mk, emk) :
    {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)),
      Hp.V.app(U32.and(_, 2), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)), []))} ==
      Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))} : List<&2, U32>}
  +e3 = pr.vcells_more_app(U32.and(mk, 2), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [], [],
    hnz =>
      K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()),
        {Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)) == Hp.V.cells(f, m, Hp.Fd(3n, m, c)) : List<&2, U32>},
        hcon => pr.vcon_elim(f, x, m, c, d, t,
          {Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)) == Hp.V.cells(f, m, Hp.Fd(3n, m, c)) : List<&2, U32>},
          he, pr.u32_eq_ok(Hp.Tg(m, c), Mc.T.con(), hcon),
          _ => tl => _ => etl => r3c(Hp.Fd(3n, m, c), d, tl, etl)),
        hncon =>
          K.bool.case(Hp.V.has_aux(Hp.Tg(m, c)),
            {Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)) == Hp.V.cells(f, m, Hp.Fd(3n, m, c)) : List<&2, U32>},
            haux => on_aux(haux),
            hnaux => (
              +hd = K.bool.and_i(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), Bool.not(Hp.V.has_aux(Hp.Tg(m, c))),
                Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_eq(Hp.Tg(m, c), Mc.T.con()), False{}, hncon),
                Equal.cong(Bool, Bool, z => Bool.not(z), Hp.V.has_aux(Hp.Tg(m, c)), False{}, hnaux))
              pr.vcells_kid_elim(f, x, m, c, d, 3n, t,
                {Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)) == Hp.V.cells(f, m, Hp.Fd(3n, m, c)) : List<&2, U32>},
                he, hnz, hd, u => eu => r3k(Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), u, eu))))),
    {==})
  +e2 = pr.vcells_more_app(U32.and(mk, 1), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
    Hp.V.app(U32.and(mk, 2), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)), []),
    Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []),
    hnz =>
      K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()),
        {Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)) == Hp.V.cells(f, m, Hp.Fd(2n, m, c)) : List<&2, U32>},
        hcon => pr.vcon_elim(f, x, m, c, d, t,
          {Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)) == Hp.V.cells(f, m, Hp.Fd(2n, m, c)) : List<&2, U32>},
          he, pr.u32_eq_ok(Hp.Tg(m, c), Mc.T.con(), hcon),
          hd => _ => ehd => _ => r2c(Hp.Fd(2n, m, c), d, hd, ehd)),
        hncon => (
          +hd = K.bool.and_i(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), True{},
            Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_eq(Hp.Tg(m, c), Mc.T.con()), False{}, hncon), {==})
          pr.vcells_kid_elim(f, x, m, c, d, 2n, t,
            {Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)) == Hp.V.cells(f, m, Hp.Fd(2n, m, c)) : List<&2, U32>},
            he, hnz, hd, u => eu => r2k(Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), u, eu)))),
    e3)
  Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
    Hp.V.app(U32.and(mk, 1), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)),
      Hp.V.app(U32.and(mk, 2), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)), [])),
    Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
      Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), e2)

def pr.vcells_more(g: Nat, +h: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +he: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.cells(Nat.add(g, h), m, c) == Hp.V.cells(g, m, c) : List<&2, U32>}:
  match g:
    case 0n:
      pr.none_ne_some(Bk.Term, {Hp.V.cells(h, m, c) == [] : List<&2, U32>}, t, he)
    case 1n:
      pr.vcells_more_step(0n, h, x, m, c, d, t, he,
        c2 => d2 => t2 => he2 => pr.none_ne_some(Bk.Term, {Hp.V.cells(h, m, c2) == [] : List<&2, U32>}, t2, he2),
        c2 => d2 => t2 => he2 => pr.none_ne_some(Bk.Term, {Hp.V.cells(h, m, c2) == [] : List<&2, U32>}, t2, he2),
        c2 => d2 => t2 => he2 => pr.none_ne_some(Bk.Term, {Hp.V.cells(h, m, c2) == [] : List<&2, U32>}, t2, he2),
        c2 => d2 => t2 => he2 => pr.none_ne_some(Bk.Term, {Hp.V.cells(h, m, c2) == [] : List<&2, U32>}, t2, he2),
        haux => Empty.absurd({Hp.V.cells(h, m, Hp.Fd(3n, m, c)) == [] : List<&2, U32>}, Hp.view.aux_deep(x, m, c, d, t, he, haux)))
    case 2n++f2:
      pr.vcells_more_step(1n+f2, h, x, m, c, d, t, he,
        c2 => d2 => t2 => he2 => pr.vcells_more(1n+f2, h, x, m, c2, d2, t2, he2),
        c2 => d2 => t2 => he2 => pr.vcells_more(1n+f2, h, x, m, c2, d2, t2, he2),
        c2 => d2 => t2 => he2 => pr.vcells_more(1n+f2, h, x, m, c2, d2, t2, he2),
        c2 => d2 => t2 => he2 => pr.vcells_more(1n+f2, h, x, m, c2, d2, t2, he2),
        haux => (
          +p = Hp.Fd(3n, m, c)
          pr.vaux_elim(f2, x, m, c, d, t,
            {Hp.V.cells(1n+Nat.add(f2, h), m, p) == Hp.V.cells(1n+f2, m, p) : List<&2, U32>},
            he, haux,
            ta => tb => hachk => ea => eb => (
              +emkp = pr.vaux_mask_3(m, p, t, hachk)
              +ih1 = pr.vcells_more(f2, h, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n)), ta, ea)
              +ih2 = pr.vcells_more(f2, h, x, m, Hp.Fd(3n, m, p), d, tb, eb)
              %Equal.sym(U32, Hp.V.mask(m, p), 3, emkp) :
                {Con{p, Hp.V.app(U32.and(_, 1), Hp.V.cells(Nat.add(f2, h), m, Hp.Fd(2n, m, p)),
                  Hp.V.app(U32.and(_, 2), Hp.V.cells(Nat.add(f2, h), m, Hp.Fd(3n, m, p)), []))} ==
                  Con{p, Hp.V.app(U32.and(_, 1), Hp.V.cells(f2, m, Hp.Fd(2n, m, p)),
                    Hp.V.app(U32.and(_, 2), Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), []))} : List<&2, U32>}
              %Equal.sym(List<&2, U32>, Hp.V.cells(Nat.add(f2, h), m, Hp.Fd(2n, m, p)), Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), ih1) :
                {Con{p, List.append(&2, U32, _, List.append(&2, U32, Hp.V.cells(Nat.add(f2, h), m, Hp.Fd(3n, m, p)), []))} ==
                  Con{p, List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), []))} : List<&2, U32>}
              Equal.cong(List<&2, U32>, List<&2, U32>,
                z => Con{p, List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), List.append(&2, U32, z, []))},
                Hp.V.cells(Nat.add(f2, h), m, Hp.Fd(3n, m, p)), Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), ih2)))))

def pr.vcells_le(+g1: Nat, +g2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  hle: N.Le(g1, g2), +he: {Hp.V.tm(g1, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.cells(g2, m, c) == Hp.V.cells(g1, m, c) : List<&2, U32>}:
  +es = pr.nat_sub_add(g1, g2, hle)
  Equal.trans(List<&2, U32>, Hp.V.cells(g2, m, c), Hp.V.cells(Nat.add(g1, Nat.sub(g2, g1)), m, c), Hp.V.cells(g1, m, c),
    Equal.cong(Nat, List<&2, U32>, z => Hp.V.cells(z, m, c), g2, Nat.add(g1, Nat.sub(g2, g1)),
      Equal.sym(Nat, Nat.add(g1, Nat.sub(g2, g1)), g2, es)),
    pr.vcells_more(g1, Nat.sub(g2, g1), x, m, c, d, t, he))

def pr.vcells_opt_ptrs(+b: U32, +p: U32, +ps: List<&2, U32>, +st: Cr.Cir.State, +f: Nat, +r1: List<&2, U32>,
  +en: {U32.to_nat(Lg.St.next(st)) == 1n+f : Nat},
  fp: @+hnz: {U32.is_zero(b) == False{} : Bool} -> {Hp.V.cells(f, Lg.St.cells(st), p) == Hp.V.cells(1n+f, Lg.St.cells(st), p) : List<&2, U32>},
  +er: {r1 == Hp.V.cells.ptrs(ps, st) : List<&2, U32>}) ->
  {Hp.V.app(b, Hp.V.cells(f, Lg.St.cells(st), p), r1) == Hp.V.cells.ptrs(Hp.V.opt(b, p, ps), st) : List<&2, U32>}:
  K.bool.case(U32.is_zero(b),
    {Hp.V.app(b, Hp.V.cells(f, Lg.St.cells(st), p), r1) == Hp.V.cells.ptrs(Hp.V.opt(b, p, ps), st) : List<&2, U32>},
    hz => (
      %Equal.sym(Bool, U32.is_zero(b), True{}, hz) :
        {Bool.pick(List<&2, U32>, _, r1, List.append(&2, U32, Hp.V.cells(f, Lg.St.cells(st), p), r1)) ==
          Hp.V.cells.ptrs(Bool.pick(List<&2, U32>, _, ps, Con{p, ps}), st) : List<&2, U32>}
      er),
    hnz => (
      +ep = Equal.trans(List<&2, U32>, Hp.V.cells(f, Lg.St.cells(st), p), Hp.V.cells(1n+f, Lg.St.cells(st), p),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), fp(hnz),
        Equal.cong(Nat, List<&2, U32>, z => Hp.V.cells(z, Lg.St.cells(st), p), 1n+f, U32.to_nat(Lg.St.next(st)),
          Equal.sym(Nat, U32.to_nat(Lg.St.next(st)), 1n+f, en)))
      %Equal.sym(Bool, U32.is_zero(b), False{}, hnz) :
        {Bool.pick(List<&2, U32>, _, r1, List.append(&2, U32, Hp.V.cells(f, Lg.St.cells(st), p), r1)) ==
          Hp.V.cells.ptrs(Bool.pick(List<&2, U32>, _, ps, Con{p, ps}), st) : List<&2, U32>}
      %Equal.sym(List<&2, U32>, Hp.V.cells(f, Lg.St.cells(st), p), Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), ep) :
        {List.append(&2, U32, _, r1) == List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), Hp.V.cells.ptrs(ps, st)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), z),
        r1, Hp.V.cells.ptrs(ps, st), er)))

def pr.vcells_of_node_aux(f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +he: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +haux: {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool}) ->
  {Hp.V.cells(f, m, Hp.Fd(3n, m, c)) == Hp.V.cells(1n+f, m, Hp.Fd(3n, m, c)) : List<&2, U32>}:
  match f:
    case 0n:
      Empty.absurd({[] == Hp.V.cells(1n, m, Hp.Fd(3n, m, c)) : List<&2, U32>},
        Hp.view.aux_deep(x, m, c, d, t, he, haux))
    case 1n++f2:
      +p = Hp.Fd(3n, m, c)
      pr.vaux_elim(f2, x, m, c, d, t,
        {Hp.V.cells(1n+f2, m, p) == Hp.V.cells(2n+f2, m, p) : List<&2, U32>},
        he, haux,
        ta => tb => hachk => ea => eb => (
          +emkp = pr.vaux_mask_3(m, p, t, hachk)
          +ih1 = Equal.sym(List<&2, U32>, Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, p)), Hp.V.cells(f2, m, Hp.Fd(2n, m, p)),
            pr.vcells_le(f2, 1n+f2, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n)), ta, N.le_succ(f2, f2, N.le_refl(f2)), ea))
          +ih2 = Equal.sym(List<&2, U32>, Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, p)), Hp.V.cells(f2, m, Hp.Fd(3n, m, p)),
            pr.vcells_le(f2, 1n+f2, x, m, Hp.Fd(3n, m, p), d, tb, N.le_succ(f2, f2, N.le_refl(f2)), eb))
          %Equal.sym(U32, Hp.V.mask(m, p), 3, emkp) :
            {Con{p, Hp.V.app(U32.and(_, 1), Hp.V.cells(f2, m, Hp.Fd(2n, m, p)),
              Hp.V.app(U32.and(_, 2), Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), []))} ==
              Con{p, Hp.V.app(U32.and(_, 1), Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, p)),
                Hp.V.app(U32.and(_, 2), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, p)), []))} : List<&2, U32>}
          %Equal.sym(List<&2, U32>, Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, p)), ih1) :
            {Con{p, List.append(&2, U32, _, List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), []))} ==
              Con{p, List.append(&2, U32, Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, p)), List.append(&2, U32, Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, p)), []))} : List<&2, U32>}
          Equal.cong(List<&2, U32>, List<&2, U32>,
            z => Con{p, List.append(&2, U32, Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, p)), List.append(&2, U32, z, []))},
            Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, p)), ih2)))

def pr.vcells_of_node(+f: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term,
  +en: {U32.to_nat(Lg.St.next(st)) == 1n+f : Nat},
  +he: {Hp.V.tm(1n+f, x, Lg.St.cells(st), c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c) == Con{c, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st)} : List<&2, U32>}:
  +m = Lg.St.cells(st)
  +hnb = pr.vtm_not_build(1n+f, x, m, c, d, t, he)
  +emk = Equal.cong(Bool, U32, z => Bool.pick(U32, z,
    U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))),
    Hs.Tbl.mask(Hp.Tg(m, c))), Hp.Fl(m, c, Mc.F.build()), False{}, hnb)
  +mk = Hs.Tbl.mask(Hp.Tg(m, c))
  %Equal.sym(Nat, U32.to_nat(Lg.St.next(st)), 1n+f, en) :
    {Hp.V.cells(_, m, c) == Con{c, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st)} : List<&2, U32>}
  %Equal.sym(U32, Hp.V.mask(m, c), mk, emk) :
    {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
      Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))} ==
      Con{c, Hp.V.cells.ptrs(Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c),
        Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, c), [])), st)} : List<&2, U32>}
  +p3 = Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), [])
  +p2 = Hp.V.opt(U32.and(mk, 1), Hp.Fd(2n, m, c), p3)
  +e3 = pr.vcells_opt_ptrs(U32.and(mk, 2), Hp.Fd(3n, m, c), [], st, f, [], en,
    hnz =>
      K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()),
        {Hp.V.cells(f, m, Hp.Fd(3n, m, c)) == Hp.V.cells(1n+f, m, Hp.Fd(3n, m, c)) : List<&2, U32>},
        hcon => pr.vcon_elim(f, x, m, c, d, t,
          {Hp.V.cells(f, m, Hp.Fd(3n, m, c)) == Hp.V.cells(1n+f, m, Hp.Fd(3n, m, c)) : List<&2, U32>},
          he, pr.u32_eq_ok(Hp.Tg(m, c), Mc.T.con(), hcon),
          _ => tl => _ => etl => Equal.sym(List<&2, U32>, Hp.V.cells(1n+f, m, Hp.Fd(3n, m, c)), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
            pr.vcells_le(f, 1n+f, x, m, Hp.Fd(3n, m, c), d, tl, N.le_succ(f, f, N.le_refl(f)), etl))),
        hncon =>
          K.bool.case(Hp.V.has_aux(Hp.Tg(m, c)),
            {Hp.V.cells(f, m, Hp.Fd(3n, m, c)) == Hp.V.cells(1n+f, m, Hp.Fd(3n, m, c)) : List<&2, U32>},
            haux => pr.vcells_of_node_aux(f, x, m, c, d, t, he, haux),
            hnaux => (
              +hd = K.bool.and_i(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), Bool.not(Hp.V.has_aux(Hp.Tg(m, c))),
                Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_eq(Hp.Tg(m, c), Mc.T.con()), False{}, hncon),
                Equal.cong(Bool, Bool, z => Bool.not(z), Hp.V.has_aux(Hp.Tg(m, c)), False{}, hnaux))
              pr.vcells_kid_elim(f, x, m, c, d, 3n, t,
                {Hp.V.cells(f, m, Hp.Fd(3n, m, c)) == Hp.V.cells(1n+f, m, Hp.Fd(3n, m, c)) : List<&2, U32>},
                he, hnz, hd, u => eu => Equal.sym(List<&2, U32>, Hp.V.cells(1n+f, m, Hp.Fd(3n, m, c)), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
                  pr.vcells_le(f, 1n+f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), u, N.le_succ(f, f, N.le_refl(f)), eu)))))),
    {==})
  +e2 = pr.vcells_opt_ptrs(U32.and(mk, 1), Hp.Fd(2n, m, c), p3, st, f,
    Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []), en,
    hnz =>
      K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()),
        {Hp.V.cells(f, m, Hp.Fd(2n, m, c)) == Hp.V.cells(1n+f, m, Hp.Fd(2n, m, c)) : List<&2, U32>},
        hcon => pr.vcon_elim(f, x, m, c, d, t,
          {Hp.V.cells(f, m, Hp.Fd(2n, m, c)) == Hp.V.cells(1n+f, m, Hp.Fd(2n, m, c)) : List<&2, U32>},
          he, pr.u32_eq_ok(Hp.Tg(m, c), Mc.T.con(), hcon),
          hd => _ => ehd => _ => Equal.sym(List<&2, U32>, Hp.V.cells(1n+f, m, Hp.Fd(2n, m, c)), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
            pr.vcells_le(f, 1n+f, x, m, Hp.Fd(2n, m, c), d, hd, N.le_succ(f, f, N.le_refl(f)), ehd))),
        hncon => (
          +hd = K.bool.and_i(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), True{},
            Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_eq(Hp.Tg(m, c), Mc.T.con()), False{}, hncon), {==})
          pr.vcells_kid_elim(f, x, m, c, d, 2n, t,
            {Hp.V.cells(f, m, Hp.Fd(2n, m, c)) == Hp.V.cells(1n+f, m, Hp.Fd(2n, m, c)) : List<&2, U32>},
            he, hnz, hd, u => eu => Equal.sym(List<&2, U32>, Hp.V.cells(1n+f, m, Hp.Fd(2n, m, c)), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
              pr.vcells_le(f, 1n+f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), u, N.le_succ(f, f, N.le_refl(f)), eu))))),
    e3)
  Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
    Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
      Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])),
    Hp.V.cells.ptrs(p2, st), e2)

def pr.rts_cells_eq_ptrs(ps: List<&2, Hp.Rt>, +st: Cr.Cir.State) ->
  {Hp.Rts.cells(ps, st) == Hp.V.cells.ptrs(R.Rts.cs(ps), st) : List<&2, U32>}:
  match ps:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, _, _}, +rest}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), z),
        Hp.Rts.cells(rest, st), Hp.V.cells.ptrs(R.Rts.cs(rest), st), pr.rts_cells_eq_ptrs(rest, st))

def pr.list_app_assoc(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +zs: List<&2, A>) ->
  {List.append(&2, A, List.append(&2, A, xs, ys), zs) == List.append(&2, A, xs, List.append(&2, A, ys, zs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{a, z},
        List.append(&2, A, List.append(&2, A, rest, ys), zs),
        List.append(&2, A, rest, List.append(&2, A, ys, zs)), pr.list_app_assoc(A, rest, ys, zs))

def pr.rts_cells_app(ps: List<&2, Hp.Rt>, +rs: List<&2, Hp.Rt>, +st: Cr.Cir.State) ->
  {Hp.Rts.cells(List.append(&2, Hp.Rt, ps, rs), st) == List.append(&2, U32, Hp.Rts.cells(ps, st), Hp.Rts.cells(rs, st)) : List<&2, U32>}:
  match ps:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, _, _}, +rest}:
      +vc = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c)
      Equal.trans(List<&2, U32>, List.append(&2, U32, vc, Hp.Rts.cells(List.append(&2, Hp.Rt, rest, rs), st)),
        List.append(&2, U32, vc, List.append(&2, U32, Hp.Rts.cells(rest, st), Hp.Rts.cells(rs, st))),
        List.append(&2, U32, List.append(&2, U32, vc, Hp.Rts.cells(rest, st)), Hp.Rts.cells(rs, st)),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, vc, z),
          Hp.Rts.cells(List.append(&2, Hp.Rt, rest, rs), st), List.append(&2, U32, Hp.Rts.cells(rest, st), Hp.Rts.cells(rs, st)),
          pr.rts_cells_app(rest, rs, st)),
        Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, vc, Hp.Rts.cells(rest, st)), Hp.Rts.cells(rs, st)),
          List.append(&2, U32, vc, List.append(&2, U32, Hp.Rts.cells(rest, st), Hp.Rts.cells(rs, st))),
          pr.list_app_assoc(U32, vc, Hp.Rts.cells(rest, st), Hp.Rts.cells(rs, st))))

def pr.next_pos(+x: Hp.Cx, +st: Cr.Cir.State, +hfix: {Hp.Fix(x, st) == True{} : Bool}) ->
  N.Le(1n, U32.to_nat(Lg.St.next(st))):
  +himg = pr.fix_img(x, st, hfix)
  +h4 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st)) &&
    Hp.ImgOK.bytes(256n, 0, Lg.St.cells(st)) && Hp.ImgOK.table(Mc.Img.table([]), Lg.St.cells(st), Mc.I.table()),
    Hp.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st), Mc.I.book()), Hp.ImgOK.unf(x, Lg.St.cells(st), himg))
  +h3 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st)) &&
    Hp.ImgOK.bytes(256n, 0, Lg.St.cells(st)),
    Hp.ImgOK.table(Mc.Img.table([]), Lg.St.cells(st), Mc.I.table()), h4)
  +h2 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st)),
    Hp.ImgOK.bytes(256n, 0, Lg.St.cells(st)), h3)
  +h307 = pr.u32_le_nat(307, Hp.Cx.im(x), K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)),
    Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st)), h2))
  +himfi = N.weaken(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), pr.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), pr.fix_im_lt_fi(x, st, hfix)))
  +hfin = pr.u32_le_nat(Hp.Cx.fi(x), Lg.St.next(st), pr.fix_fi_le_next(x, st, hfix))
  N.le_trans(1n, 307n, U32.to_nat(Lg.St.next(st)), Unit{},
    N.le_trans(307n, U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Lg.St.next(st)), h307,
      N.le_trans(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)), himfi, hfin)))

def pr.nat_pos_elim(n: Nat, -G: Type, h: N.Le(1n, n), cont: @+f: Nat -> @+e: {n == 1n+f : Nat} -> G) -> G:
  match n:
    case 0n:
      Empty.absurd(G, h)
    case 1n+f:
      cont(f, {==})

def pr.vcells_head_mem(+n: Nat, +m: Cr.Cir.Cells, +c: U32, h: N.Le(1n, n)) ->
  {K.Mem(Hp.V.cells(n, m, c), c) == True{} : Bool}:
  pr.nat_pos_elim(n, {K.Mem(Hp.V.cells(n, m, c), c) == True{} : Bool}, h, f => e => (
    %Equal.sym(Nat, n, 1n+f, e) : {K.Mem(Hp.V.cells(_, m, c), c) == True{} : Bool}
    K.bool.or_l(U32.is_eq(c, c),
      K.Mem(Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), c),
      pr.u32_eq_refl(c))))

def pr.own_in_L(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hfix: {Hp.Fix(x, st) == True{} : Bool}, +hown: {Hp.V.own(x, st, c) == True{} : Bool},
  +hin: {Hp.V.in(x, st, L, c) == True{} : Bool}) -> {K.Mem(L, c) == True{} : Bool}:
  pr.or_elim(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c), {K.Mem(L, c) == True{} : Bool}, hin,
    hm => hm,
    himg => (
      +hle = K.bool.and_r(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)),
        K.bool.and_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), himg))
      +hfic = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hown)
      +h1 = pr.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), pr.fix_im_lt_fi(x, st, hfix))
      +h2 = N.le_trans(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(c), U32.to_nat(Hp.Cx.im(x)),
        pr.u32_le_nat(Hp.Cx.fi(x), c, hfic), pr.u32_le_nat(c, Hp.Cx.im(x), hle))
      Empty.absurd({K.Mem(L, c) == True{} : Bool},
        N.not_succ_le(U32.to_nat(Hp.Cx.im(x)), N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Hp.Cx.im(x)), h1, h2)))))

def pr.cov_go_not_build(cs: List<&2, U32>, +m: Cr.Cir.Cells, +hs: List<&2, U32>, +c: U32,
  +hgo: {Hp.Cov.go(cs, m, hs) == True{} : Bool}, +hm: {K.Mem(cs, c) == True{} : Bool}) ->
  {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}, hm)
    case Con{+a, +rest}:
      +h3 = K.bool.and_l(Bool.not(Hp.Fl(m, a, Mc.F.build())) && (Hp.Fl(m, a, Mc.F.static()) || K.Mem(hs, a)) && Hp.V.st.ok(m, a),
        Hp.Cov.go(rest, m, hs), hgo)
      +h2 = K.bool.and_l(Bool.not(Hp.Fl(m, a, Mc.F.build())) && (Hp.Fl(m, a, Mc.F.static()) || K.Mem(hs, a)), Hp.V.st.ok(m, a), h3)
      +hnb = K.bool.not_t(Hp.Fl(m, a, Mc.F.build()), K.bool.and_l(Bool.not(Hp.Fl(m, a, Mc.F.build())),
        Hp.Fl(m, a, Mc.F.static()) || K.Mem(hs, a), h2))
      +hr = K.bool.and_r(Bool.not(Hp.Fl(m, a, Mc.F.build())) && (Hp.Fl(m, a, Mc.F.static()) || K.Mem(hs, a)) && Hp.V.st.ok(m, a),
        Hp.Cov.go(rest, m, hs), hgo)
      pr.or_elim(U32.is_eq(a, c), K.Mem(rest, c), {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}, hm,
        heq => Equal.trans(Bool, Hp.Fl(m, c, Mc.F.build()), Hp.Fl(m, a, Mc.F.build()), False{},
          Equal.cong(U32, Bool, z => Hp.Fl(m, z, Mc.F.build()), c, a, Equal.sym(U32, a, c, pr.u32_eq_ok(a, c, heq))), hnb),
        hmr => pr.cov_go_not_build(rest, m, hs, c, hr, hmr))

def pr.fk_ptrs(k: A.FK, +m: Cr.Cir.Cells, +c: U32) -> List<&2, U32>:
  match k:
    case A.FK.rwt{}:
      [Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)]
    case A.FK.arg{}:
      [Hp.Fd(2n, m, c)]
    case A.FK.val{}:
      [Hp.Fd(2n, m, c)]
    case A.FK.fun{}:
      [Hp.Fd(2n, m, c)]
    case A.FK.let{}:
      [Hp.Fd(2n, m, c)]
    case A.FK.tupb{}:
      [Hp.Fd(2n, m, c)]
    case A.FK.tupa{}:
      [Hp.Fd(2n, m, c)]
    case A.FK.minb{}:
      [Hp.Fd(2n, m, c)]
    case A.FK.mina{}:
      [Hp.Fd(2n, m, c)]

def pr.frame_ptrs_one(+m: Cr.Cir.Cells, +c: U32, +tg: U32,
  +hnb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
  +htg: {Hp.Tg(m, c) == tg : U32},
  +hmk: {Hs.Tbl.mask(tg) == 1 : U32}) ->
  {Hp.Ptrs(m, c) == [Hp.Fd(2n, m, c)] : List<&2, U32>}:
  +emk = Equal.trans(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), 1,
    Equal.cong(Bool, U32, z => Bool.pick(U32, z,
      U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))),
      Hs.Tbl.mask(Hp.Tg(m, c))), Hp.Fl(m, c, Mc.F.build()), False{}, hnb),
    Equal.trans(U32, Hs.Tbl.mask(Hp.Tg(m, c)), Hs.Tbl.mask(tg), 1,
      Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), tg, htg), hmk))
  %Equal.sym(U32, Hp.V.mask(m, c), 1, emk) : {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, c), [])) == [Hp.Fd(2n, m, c)] : List<&2, U32>}
  {==}

def pr.frame_ptrs_rwt(+m: Cr.Cir.Cells, +c: U32,
  +hnb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
  +htg: {Hp.Tg(m, c) == A.FK.tag(A.FK.rwt{}) : U32}) ->
  {Hp.Ptrs(m, c) == [Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)] : List<&2, U32>}:
  +emk = Equal.trans(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), 3,
    Equal.cong(Bool, U32, z => Bool.pick(U32, z,
      U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))),
      Hs.Tbl.mask(Hp.Tg(m, c))), Hp.Fl(m, c, Mc.F.build()), False{}, hnb),
    Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), A.FK.tag(A.FK.rwt{}), htg))
  %Equal.sym(U32, Hp.V.mask(m, c), 3, emk) : {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, c), [])) == [Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)] : List<&2, U32>}
  {==}

def pr.frame_ptrs(k: A.FK, +m: Cr.Cir.Cells, +c: U32,
  +hnb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
  +htg: {Hp.Tg(m, c) == A.FK.tag(k) : U32}) ->
  {Hp.Ptrs(m, c) == pr.fk_ptrs(k, m, c) : List<&2, U32>}:
  match k:
    case A.FK.arg{}:
      pr.frame_ptrs_one(m, c, A.FK.tag(A.FK.arg{}), hnb, htg, {==})
    case A.FK.val{}:
      pr.frame_ptrs_one(m, c, A.FK.tag(A.FK.val{}), hnb, htg, {==})
    case A.FK.fun{}:
      pr.frame_ptrs_one(m, c, A.FK.tag(A.FK.fun{}), hnb, htg, {==})
    case A.FK.let{}:
      pr.frame_ptrs_one(m, c, A.FK.tag(A.FK.let{}), hnb, htg, {==})
    case A.FK.tupb{}:
      pr.frame_ptrs_one(m, c, A.FK.tag(A.FK.tupb{}), hnb, htg, {==})
    case A.FK.tupa{}:
      pr.frame_ptrs_one(m, c, A.FK.tag(A.FK.tupa{}), hnb, htg, {==})
    case A.FK.rwt{}:
      pr.frame_ptrs_rwt(m, c, hnb, htg)
    case A.FK.minb{}:
      pr.frame_ptrs_one(m, c, A.FK.tag(A.FK.minb{}), hnb, htg, {==})
    case A.FK.mina{}:
      pr.frame_ptrs_one(m, c, A.FK.tag(A.FK.mina{}), hnb, htg, {==})

def pr.arg_ptrs(+m: Cr.Cir.Cells, +c: U32,
  +hnb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
  +htg: {Hp.Tg(m, c) == Mc.K.arg() : U32}) ->
  {Hp.Ptrs(m, c) == [Hp.Fd(2n, m, c)] : List<&2, U32>}:
  +emk = Equal.trans(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), 1,
    Equal.cong(Bool, U32, z => Bool.pick(U32, z,
      U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))),
      Hs.Tbl.mask(Hp.Tg(m, c))), Hp.Fl(m, c, Mc.F.build()), False{}, hnb),
    Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), Mc.K.arg(), htg))
  %Equal.sym(U32, Hp.V.mask(m, c), 1, emk) :
    {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, c), [])) == [Hp.Fd(2n, m, c)] : List<&2, U32>}
  {==}

# Header helpers for Fr.header and Arg.header
def pr.hdr_eq_img(+t: U32, +q: U32, +fl: U32) ->
  {U32.or(U32.or(t, U32.shln(q, 6n)), fl) == Mc.Img.header(t, q, fl, 0) : U32}:
  Equal.sym(U32, U32.or(U32.or(U32.or(t, U32.shln(q, 6n)), fl), 0), U32.or(U32.or(t, U32.shln(q, 6n)), fl),
    Hs.mask.or_zero(U32.or(U32.or(t, U32.shln(q, 6n)), fl)))

def pr.quan_lt4(q: Bk.Quan) -> {U32.is_lt(Mc.Img.quan(q), 4) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def pr.fk_lt64(k: A.FK) -> {U32.is_lt(A.FK.tag(k), 64) == True{} : Bool}:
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

def pr.fk_not_lt25(k: A.FK) -> {U32.is_lt(A.FK.tag(k), 25) == False{} : Bool}:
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

def pr.known_fl_ok(k: Bool) -> {U32.is_eq(U32.and(Bool.pick(U32, k, Mc.F.known(), 0), 4294959359), 0) == True{} : Bool}:
  match k:
    case True{}:
      {==}
    case False{}:
      {==}

def pr.known_fl_has(k: Bool) -> {Hs.Hd.has(Bool.pick(U32, k, Mc.F.known(), 0), Mc.F.known()) == k : Bool}:
  match k:
    case True{}:
      {==}
    case False{}:
      {==}

def pr.known_fl_not_static(k: Bool) -> {Hs.Hd.has(Bool.pick(U32, k, Mc.F.known(), 0), Mc.F.static()) == False{} : Bool}:
  match k:
    case True{}:
      {==}
    case False{}:
      {==}

def pr.known_fl_not_build(k: Bool) -> {Hs.Hd.has(Bool.pick(U32, k, Mc.F.known(), 0), Mc.F.build()) == False{} : Bool}:
  match k:
    case True{}:
      {==}
    case False{}:
      {==}

def pr.hdr_fits(+t: U32, +q: Bk.Quan, +k: Bool, +ht: {U32.is_lt(t, 64) == True{} : Bool}) ->
  {Hs.Hd.fits(t, Mc.Img.quan(q), Bool.pick(U32, k, Mc.F.known(), 0), 0) == True{} : Bool}:
  +fl = Bool.pick(U32, k, Mc.F.known(), 0)
  +h2 = K.bool.and_i(U32.is_lt(t, 64), U32.is_lt(Mc.Img.quan(q), 4), ht, pr.quan_lt4(q))
  +h3 = K.bool.and_i(U32.is_lt(t, 64) && U32.is_lt(Mc.Img.quan(q), 4), U32.is_eq(U32.and(fl, 4294959359), 0), h2, pr.known_fl_ok(k))
  K.bool.and_i(U32.is_lt(t, 64) && U32.is_lt(Mc.Img.quan(q), 4) && U32.is_eq(U32.and(fl, 4294959359), 0),
    U32.is_lt(0, 524288), h3, {==})

def pr.hdr_tag(+t: U32, +q: Bk.Quan, +k: Bool, +ht: {U32.is_lt(t, 64) == True{} : Bool}) ->
  {Hs.Hd.tag(U32.or(U32.or(t, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, Mc.F.known(), 0))) == t : U32}:
  +fl = Bool.pick(U32, k, Mc.F.known(), 0)
  Equal.trans(U32, Hs.Hd.tag(U32.or(U32.or(t, U32.shln(Mc.Img.quan(q), 6n)), fl)),
    Hs.Hd.tag(Mc.Img.header(t, Mc.Img.quan(q), fl, 0)), t,
    Equal.cong(U32, U32, z => Hs.Hd.tag(z), U32.or(U32.or(t, U32.shln(Mc.Img.quan(q), 6n)), fl),
      Mc.Img.header(t, Mc.Img.quan(q), fl, 0), pr.hdr_eq_img(t, Mc.Img.quan(q), fl)),
    Hs.hd.tag_of(t, Mc.Img.quan(q), fl, 0, pr.hdr_fits(t, q, k, ht)))

def pr.hdr_q(+t: U32, +q: Bk.Quan, +k: Bool, +ht: {U32.is_lt(t, 64) == True{} : Bool}) ->
  {Hs.Hd.q(U32.or(U32.or(t, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, Mc.F.known(), 0))) == Mc.Img.quan(q) : U32}:
  +fl = Bool.pick(U32, k, Mc.F.known(), 0)
  Equal.trans(U32, Hs.Hd.q(U32.or(U32.or(t, U32.shln(Mc.Img.quan(q), 6n)), fl)),
    Hs.Hd.q(Mc.Img.header(t, Mc.Img.quan(q), fl, 0)), Mc.Img.quan(q),
    Equal.cong(U32, U32, z => Hs.Hd.q(z), U32.or(U32.or(t, U32.shln(Mc.Img.quan(q), 6n)), fl),
      Mc.Img.header(t, Mc.Img.quan(q), fl, 0), pr.hdr_eq_img(t, Mc.Img.quan(q), fl)),
    Hs.hd.q_of(t, Mc.Img.quan(q), fl, 0, pr.hdr_fits(t, q, k, ht)))

def pr.hdr_known(+t: U32, +q: Bk.Quan, +k: Bool, +ht: {U32.is_lt(t, 64) == True{} : Bool}) ->
  {Hs.Hd.has(U32.or(U32.or(t, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, Mc.F.known(), 0)), Mc.F.known()) == k : Bool}:
  +fl = Bool.pick(U32, k, Mc.F.known(), 0)
  Equal.trans(Bool, Hs.Hd.has(U32.or(U32.or(t, U32.shln(Mc.Img.quan(q), 6n)), fl), Mc.F.known()),
    Hs.Hd.has(Mc.Img.header(t, Mc.Img.quan(q), fl, 0), Mc.F.known()), k,
    Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.known()), U32.or(U32.or(t, U32.shln(Mc.Img.quan(q), 6n)), fl),
      Mc.Img.header(t, Mc.Img.quan(q), fl, 0), pr.hdr_eq_img(t, Mc.Img.quan(q), fl)),
    Equal.trans(Bool, Hs.Hd.has(Mc.Img.header(t, Mc.Img.quan(q), fl, 0), Mc.F.known()), Hs.Hd.has(fl, Mc.F.known()), k,
      Hs.hd.has_of(t, Mc.Img.quan(q), fl, 0, Mc.F.known(), pr.hdr_fits(t, q, k, ht), {==}), pr.known_fl_has(k)))

def pr.hdr_not_static(+t: U32, +q: Bk.Quan, +k: Bool, +ht: {U32.is_lt(t, 64) == True{} : Bool}) ->
  {Hs.Hd.has(U32.or(U32.or(t, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, Mc.F.known(), 0)), Mc.F.static()) == False{} : Bool}:
  +fl = Bool.pick(U32, k, Mc.F.known(), 0)
  Equal.trans(Bool, Hs.Hd.has(U32.or(U32.or(t, U32.shln(Mc.Img.quan(q), 6n)), fl), Mc.F.static()),
    Hs.Hd.has(Mc.Img.header(t, Mc.Img.quan(q), fl, 0), Mc.F.static()), False{},
    Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.static()), U32.or(U32.or(t, U32.shln(Mc.Img.quan(q), 6n)), fl),
      Mc.Img.header(t, Mc.Img.quan(q), fl, 0), pr.hdr_eq_img(t, Mc.Img.quan(q), fl)),
    Equal.trans(Bool, Hs.Hd.has(Mc.Img.header(t, Mc.Img.quan(q), fl, 0), Mc.F.static()), Hs.Hd.has(fl, Mc.F.static()), False{},
      Hs.hd.has_of(t, Mc.Img.quan(q), fl, 0, Mc.F.static(), pr.hdr_fits(t, q, k, ht), {==}), pr.known_fl_not_static(k)))

def pr.hdr_not_build(+t: U32, +q: Bk.Quan, +k: Bool, +ht: {U32.is_lt(t, 64) == True{} : Bool}) ->
  {Hs.Hd.has(U32.or(U32.or(t, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, Mc.F.known(), 0)), Mc.F.build()) == False{} : Bool}:
  +fl = Bool.pick(U32, k, Mc.F.known(), 0)
  Equal.trans(Bool, Hs.Hd.has(U32.or(U32.or(t, U32.shln(Mc.Img.quan(q), 6n)), fl), Mc.F.build()),
    Hs.Hd.has(Mc.Img.header(t, Mc.Img.quan(q), fl, 0), Mc.F.build()), False{},
    Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.build()), U32.or(U32.or(t, U32.shln(Mc.Img.quan(q), 6n)), fl),
      Mc.Img.header(t, Mc.Img.quan(q), fl, 0), pr.hdr_eq_img(t, Mc.Img.quan(q), fl)),
    Equal.trans(Bool, Hs.Hd.has(Mc.Img.header(t, Mc.Img.quan(q), fl, 0), Mc.F.build()), Hs.Hd.has(fl, Mc.F.build()), False{},
      Hs.hd.has_of(t, Mc.Img.quan(q), fl, 0, Mc.F.build(), pr.hdr_fits(t, q, k, ht), {==}), pr.known_fl_not_build(k)))

def pr.beq_refl(a: Bool) -> {Hp.V.beq(a, a) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# Fresh-cell preservation helpers for st2 = R.Make.st(st, r, v)
def pr.fresh_next_le(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hs: {Hp.Room(x, st, L) == True{} : Bool}) ->
  {U32.is_le(Lg.St.next(st), Lg.St.next(R.Make.st(st, r, v))) == True{} : Bool}:
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  +enext = pr.make_next(st, r, v)
  K.bool.case(U32.is_zero(Lg.St.free(st)),
    {U32.is_le(Lg.St.next(st), Lg.St.next(R.Make.st(st, r, v))) == True{} : Bool},
    hz => (
      +en2 = Equal.trans(U32, Lg.St.next(R.Make.st(st, r, v)),
        Bool.pick(U32, U32.is_zero(Lg.St.free(st)), U32.inc(Lg.St.next(st)), Lg.St.next(st)),
        U32.inc(Lg.St.next(st)), enext,
        Equal.cong(Bool, U32, z => Bool.pick(U32, z, U32.inc(Lg.St.next(st)), Lg.St.next(st)),
          U32.is_zero(Lg.St.free(st)), True{}, hz))
      +hlt = pr.u32_lt_inc_of_le_cap(Lg.St.next(st), pr.fix_cap(x, st, hfix))
      Equal.trans(Bool, U32.is_le(Lg.St.next(st), Lg.St.next(R.Make.st(st, r, v))),
        U32.is_le(Lg.St.next(st), U32.inc(Lg.St.next(st))), True{},
        Equal.cong(U32, Bool, z => U32.is_le(Lg.St.next(st), z), Lg.St.next(R.Make.st(st, r, v)), U32.inc(Lg.St.next(st)), en2),
        pr.u32_le_of_nat(Lg.St.next(st), U32.inc(Lg.St.next(st)),
          N.weaken(U32.to_nat(Lg.St.next(st)), U32.to_nat(U32.inc(Lg.St.next(st))), pr.u32_lt_nat(Lg.St.next(st), U32.inc(Lg.St.next(st)), hlt))))),
    hnz => (
      +en2 = Equal.trans(U32, Lg.St.next(R.Make.st(st, r, v)),
        Bool.pick(U32, U32.is_zero(Lg.St.free(st)), U32.inc(Lg.St.next(st)), Lg.St.next(st)),
        Lg.St.next(st), enext,
        Equal.cong(Bool, U32, z => Bool.pick(U32, z, U32.inc(Lg.St.next(st)), Lg.St.next(st)),
          U32.is_zero(Lg.St.free(st)), False{}, hnz))
      Equal.trans(Bool, U32.is_le(Lg.St.next(st), Lg.St.next(R.Make.st(st, r, v))),
        U32.is_le(Lg.St.next(st), Lg.St.next(st)), True{},
        Equal.cong(U32, Bool, z => U32.is_le(Lg.St.next(st), z), Lg.St.next(R.Make.st(st, r, v)), Lg.St.next(st), en2),
        pr.u32_le_of_nat(Lg.St.next(st), Lg.St.next(st), N.le_refl(U32.to_nat(Lg.St.next(st)))))))

def pr.fresh_is_cell_mono(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell, +c: U32,
  +hs: {Hp.Room(x, st, L) == True{} : Bool}, +hic: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Lg.St.is_cell(R.Make.st(st, r, v), c) == True{} : Bool}:
  +st2 = R.Make.st(st, r, v)
  +eim = pr.make_image(st, r, v)
  +efi = pr.make_first(st, r, v)
  +hle = pr.fresh_next_le(x, st, L, r, v, hs)
  pr.or_elim(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)),
    U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)),
    {Lg.St.is_cell(st2, c) == True{} : Bool}, hic,
    himg => K.bool.or_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st2)),
      U32.is_le(Lg.St.first(st2), c) && U32.is_lt(c, Lg.St.next(st2)),
      Equal.trans(Bool, Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st2)),
        Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)), True{},
        Equal.cong(U32, Bool, z => Bool.not(U32.is_zero(c)) && U32.is_le(c, z), Lg.St.image(st2), Lg.St.image(st), eim), himg)),
    hown => K.bool.or_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st2)),
      U32.is_le(Lg.St.first(st2), c) && U32.is_lt(c, Lg.St.next(st2)),
      K.bool.and_i(U32.is_le(Lg.St.first(st2), c), U32.is_lt(c, Lg.St.next(st2)),
        Equal.trans(Bool, U32.is_le(Lg.St.first(st2), c), U32.is_le(Lg.St.first(st), c), True{},
          Equal.cong(U32, Bool, z => U32.is_le(z, c), Lg.St.first(st2), Lg.St.first(st), efi),
          K.bool.and_l(U32.is_le(Lg.St.first(st), c), U32.is_lt(c, Lg.St.next(st)), hown)),
        pr.u32_lt_le_trans(c, Lg.St.next(st), Lg.St.next(st2),
          K.bool.and_r(U32.is_le(Lg.St.first(st), c), U32.is_lt(c, Lg.St.next(st)), hown), hle))))

def pr.fresh_get_ne(+st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell, +q: U32,
  +hne: {U32.is_eq(R.Alloc.cell(st), q) == False{} : Bool}) ->
  {Cr.Cir.Cells.get(Lg.St.cells(R.Make.st(st, r, v)), q) == Cr.Cir.Cells.get(Lg.St.cells(st), q) : Cr.Cir.Cell}:
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Lg.St.cells(R.Make.st(st, r, v)), q),
    Cr.Cir.Cells.get(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), v), q), Cr.Cir.Cells.get(Lg.St.cells(st), q),
    Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, q), Lg.St.cells(R.Make.st(st, r, v)),
      Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), v), pr.put_alloc_cells(st, r, v)),
    pr.cells_get_set_ne(Lg.St.cells(st), R.Alloc.cell(st), v, q, hne))

def pr.fresh_get_self(+st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) ->
  {Cr.Cir.Cells.get(Lg.St.cells(R.Make.st(st, r, v)), R.Alloc.cell(st)) == v : Cr.Cir.Cell}:
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Lg.St.cells(R.Make.st(st, r, v)), R.Alloc.cell(st)),
    Cr.Cir.Cells.get(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), v), R.Alloc.cell(st)), v,
    Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, R.Alloc.cell(st)), Lg.St.cells(R.Make.st(st, r, v)),
      Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), v), pr.put_alloc_cells(st, r, v)),
    pr.cells_get_set_same(Lg.St.cells(st), R.Alloc.cell(st), v))

def pr.fresh_v_img(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell, +c: U32,
  +hs: {Hp.Room(x, st, L) == True{} : Bool}, +himg: {Hp.V.img(x, Lg.St.cells(st), c) == True{} : Bool}) ->
  {Hp.V.img(x, Lg.St.cells(R.Make.st(st, r, v)), c) == True{} : Bool}:
  +hne = pr.in_ne_fresh(x, st, L, c, hs, K.bool.or_r(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c), himg))
  +eg = pr.fresh_get_ne(st, r, v, c, hne)
  Equal.trans(Bool, Hp.V.img(x, Lg.St.cells(R.Make.st(st, r, v)), c), Hp.V.img(x, Lg.St.cells(st), c), True{},
    Equal.cong(Cr.Cir.Cell, Bool, z => Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)) && U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0),
      Cr.Cir.Cells.get(Lg.St.cells(R.Make.st(st, r, v)), c), Cr.Cir.Cells.get(Lg.St.cells(st), c), eg), himg)

def pr.fresh_in_mono(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell, +c: U32,
  +hs: {Hp.Room(x, st, L) == True{} : Bool}, +hin: {Hp.V.in(x, st, L, c) == True{} : Bool}) ->
  {Hp.V.in(x, R.Make.st(st, r, v), Con{R.Alloc.cell(st), L}, c) == True{} : Bool}:
  +st2 = R.Make.st(st, r, v)
  +n = R.Alloc.cell(st)
  pr.or_elim(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c), {Hp.V.in(x, st2, Con{n, L}, c) == True{} : Bool}, hin,
    hm => K.bool.or_l(K.Mem(Con{n, L}, c), Hp.V.img(x, Lg.St.cells(st2), c), K.bool.or_r(U32.is_eq(n, c), K.Mem(L, c), hm)),
    himg => K.bool.or_r(K.Mem(Con{n, L}, c), Hp.V.img(x, Lg.St.cells(st2), c), pr.fresh_v_img(x, st, L, r, v, c, hs, himg)))

def pr.fresh_all_in_mono(xs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hs: {Hp.Room(x, st, L) == True{} : Bool}, +h: {Hp.V.all.in(xs, x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(xs, x, R.Make.st(st, r, v), Con{R.Alloc.cell(st), L}) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.in(x, R.Make.st(st, r, v), Con{R.Alloc.cell(st), L}, c),
        Hp.V.all.in(rest, x, R.Make.st(st, r, v), Con{R.Alloc.cell(st), L}),
        pr.fresh_in_mono(x, st, L, r, v, c, hs, K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L), h)),
        pr.fresh_all_in_mono(rest, x, st, L, r, v, hs, K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L), h)))

def pr.fresh_agree(+xs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hs: {Hp.Room(x, st, L) == True{} : Bool}, +hin: {Hp.V.all.in(xs, x, st, L) == True{} : Bool}) ->
  {Hp.Agree(xs, Lg.St.cells(st), Lg.St.cells(R.Make.st(st, r, v))) == True{} : Bool}:
  +n = R.Alloc.cell(st)
  +hnm = pr.all_in_not_mem_fresh(xs, x, st, L, hs, hin)
  Equal.trans(Bool, Hp.Agree(xs, Lg.St.cells(st), Lg.St.cells(R.Make.st(st, r, v))),
    Hp.Agree(xs, Lg.St.cells(st), Cr.Cir.Cells.set(Lg.St.cells(st), n, v)), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(xs, Lg.St.cells(st), z), Lg.St.cells(R.Make.st(st, r, v)),
      Cr.Cir.Cells.set(Lg.St.cells(st), n, v), pr.put_alloc_cells(st, r, v)),
    Hp.agree.put(xs, Lg.St.cells(st), n, v, hnm))

def pr.fresh_held_at(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +c: U32, +d: Nat, +t: Bk.Term,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hh: {Hp.V.held.at(x, st, c, d, t) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  {Hp.V.held.at(x, R.Make.st(st, r, v), c, d, t) == True{} : Bool}:
  +st2 = R.Make.st(st, r, v)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  +g1 = U32.to_nat(Lg.St.next(st))
  +g2 = U32.to_nat(Lg.St.next(st2))
  +hle = pr.u32_le_nat(Lg.St.next(st), Lg.St.next(st2), pr.fresh_next_le(x, st, L, r, v, hs))
  +es = pr.nat_sub_add(g1, g2, hle)
  +ha = pr.fresh_agree(Hp.V.cells(g1, m, c), x, st, L, r, v, hs, hin)
  +hvis = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(g1, m, c, d), hh)
  +hrc = K.bool.and_r(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(g1, m, c, d), hh)
  +hrc2_1 = Equal.trans(Bool, Hp.V.rc(g1, m2, c, d), Hp.V.rc(g1, m, c, d), True{},
    Hp.view.rc_frame(g1, m, m2, c, d, ha), hrc)
  +hrc2 = Equal.trans(Bool, Hp.V.rc(g2, m2, c, d), Hp.V.rc(Nat.add(g1, Nat.sub(g2, g1)), m2, c, d), True{},
    Equal.cong(Nat, Bool, z => Hp.V.rc(z, m2, c, d), g2, Nat.add(g1, Nat.sub(g2, g1)),
      Equal.sym(Nat, Nat.add(g1, Nat.sub(g2, g1)), g2, es)),
    Hp.view.rc_more(g1, Nat.sub(g2, g1), m2, c, d, hrc2_1))
  pr.vis_elim(Hp.V.tm(g1, x, m, c, d), t, {Hp.V.held.at(x, st2, c, d, t) == True{} : Bool}, hvis,
    etm => (
      +etm2_1 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g1, x, m2, c, d), Hp.V.tm(g1, x, m, c, d), Some{t},
        Hp.view.frame(g1, x, m, m2, c, d, ha), etm)
      +etm2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g2, x, m2, c, d), Hp.V.tm(Nat.add(g1, Nat.sub(g2, g1)), x, m2, c, d), Some{t},
        Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m2, c, d), g2, Nat.add(g1, Nat.sub(g2, g1)),
          Equal.sym(Nat, Nat.add(g1, Nat.sub(g2, g1)), g2, es)),
        Hp.view.more(g1, Nat.sub(g2, g1), x, m2, c, d, t, etm2_1))
      +hvis2 = Equal.trans(Bool, Hp.V.is(Hp.V.at(x, st2, c, d), t), Hp.V.is(Some{t}, t), True{},
        Equal.cong(Maybe<&2, Bk.Term>, Bool, z => Hp.V.is(z, t), Hp.V.at(x, st2, c, d), Some{t}, etm2), pr.vis_some(t))
      K.bool.and_i(Hp.V.is(Hp.V.at(x, st2, c, d), t), Hp.V.rc(g2, m2, c, d), hvis2, hrc2)))

def pr.fresh_vcells_eq(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +c: U32, +d: Nat, +t: Bk.Term,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hvis: {Hp.V.is(Hp.V.at(x, st, c, d), t) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  {Hp.V.cells(U32.to_nat(Lg.St.next(R.Make.st(st, r, v))), Lg.St.cells(R.Make.st(st, r, v)), c) ==
    Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c) : List<&2, U32>}:
  +st2 = R.Make.st(st, r, v)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  +g1 = U32.to_nat(Lg.St.next(st))
  +g2 = U32.to_nat(Lg.St.next(st2))
  +hle = pr.u32_le_nat(Lg.St.next(st), Lg.St.next(st2), pr.fresh_next_le(x, st, L, r, v, hs))
  +ha = pr.fresh_agree(Hp.V.cells(g1, m, c), x, st, L, r, v, hs, hin)
  pr.vis_elim(Hp.V.tm(g1, x, m, c, d), t, {Hp.V.cells(g2, m2, c) == Hp.V.cells(g1, m, c) : List<&2, U32>}, hvis,
    etm => (
      +etm2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g1, x, m2, c, d), Hp.V.tm(g1, x, m, c, d), Some{t},
        Hp.view.frame(g1, x, m, m2, c, d, ha), etm)
      Equal.trans(List<&2, U32>, Hp.V.cells(g2, m2, c), Hp.V.cells(g1, m2, c), Hp.V.cells(g1, m, c),
        pr.vcells_le(g1, g2, x, m2, c, d, t, hle, etm2), pr.vcells_frame(g1, m, m2, c, ha))))

def pr.fresh_rts(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hrts: {Hp.Rts(rs, x, st) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L) == True{} : Bool}) ->
  {Hp.Rts(rs, x, R.Make.st(st, r, v)) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, +d, +t}, +rest}:
      +st2 = R.Make.st(st, r, v)
      +h3 = K.bool.and_l((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, d, t),
        Hp.Rts(rest, x, st), hrts)
      +h2 = K.bool.and_l((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Lg.St.is_cell(st, c), Hp.V.held.at(x, st, c, d, t), h3)
      +ho = K.bool.and_l(Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c), Lg.St.is_cell(st, c), h2)
      +hic = K.bool.and_r(Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c), Lg.St.is_cell(st, c), h2)
      +hh = K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Lg.St.is_cell(st, c), Hp.V.held.at(x, st, c, d, t), h3)
      +hrest = K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, d, t),
        Hp.Rts(rest, x, st), hrts)
      +hinc = pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.Rts.cells(rest, st), x, st, L, hin)
      +hinr = pr.all_in_app_r(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.Rts.cells(rest, st), x, st, L, hin)
      +ho2 = pr.or_elim(Hp.V.own(x, st, c), Hp.V.img(x, Lg.St.cells(st), c),
        {Hp.V.own(x, st2, c) || Hp.V.img(x, Lg.St.cells(st2), c) == True{} : Bool}, ho,
        hown => K.bool.or_l(Hp.V.own(x, st2, c), Hp.V.img(x, Lg.St.cells(st2), c),
          K.bool.and_i(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st2)),
            K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hown),
            pr.u32_lt_le_trans(c, Lg.St.next(st), Lg.St.next(st2),
              K.bool.and_r(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hown), pr.fresh_next_le(x, st, L, r, v, hs)))),
        himg => K.bool.or_r(Hp.V.own(x, st2, c), Hp.V.img(x, Lg.St.cells(st2), c), pr.fresh_v_img(x, st, L, r, v, c, hs, himg)))
      +hic2 = pr.fresh_is_cell_mono(x, st, L, r, v, c, hs, hic)
      K.bool.and_i((Hp.V.own(x, st2, c) || Hp.V.img(x, Lg.St.cells(st2), c)) && Lg.St.is_cell(st2, c) && Hp.V.held.at(x, st2, c, d, t),
        Hp.Rts(rest, x, st2),
        K.bool.and_i((Hp.V.own(x, st2, c) || Hp.V.img(x, Lg.St.cells(st2), c)) && Lg.St.is_cell(st2, c), Hp.V.held.at(x, st2, c, d, t),
          K.bool.and_i(Hp.V.own(x, st2, c) || Hp.V.img(x, Lg.St.cells(st2), c), Lg.St.is_cell(st2, c), ho2, hic2),
          pr.fresh_held_at(x, st, L, r, v, c, d, t, hs, hh, hinc)),
        pr.fresh_rts(rest, x, st, L, r, v, hs, hrest, hinr))

def pr.fresh_rts_cells(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hrts: {Hp.Rts(rs, x, st) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L) == True{} : Bool}) ->
  {Hp.Rts.cells(rs, R.Make.st(st, r, v)) == Hp.Rts.cells(rs, st) : List<&2, U32>}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, +d, +t}, +rest}:
      +st2 = R.Make.st(st, r, v)
      +h3 = K.bool.and_l((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, d, t),
        Hp.Rts(rest, x, st), hrts)
      +hh = K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Lg.St.is_cell(st, c), Hp.V.held.at(x, st, c, d, t), h3)
      +hvis = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d), hh)
      +hrest = K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, d, t),
        Hp.Rts(rest, x, st), hrts)
      +hinc = pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.Rts.cells(rest, st), x, st, L, hin)
      +hinr = pr.all_in_app_r(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.Rts.cells(rest, st), x, st, L, hin)
      +ec = pr.fresh_vcells_eq(x, st, L, r, v, c, d, t, hs, hvis, hinc)
      +er = pr.fresh_rts_cells(rest, x, st, L, r, v, hs, hrest, hinr)
      %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), c),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), ec) :
        {List.append(&2, U32, _, Hp.Rts.cells(rest, st2)) == List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.Rts.cells(rest, st)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), z),
        Hp.Rts.cells(rest, st2), Hp.Rts.cells(rest, st), er)

def pr.rts_app_l(ps: List<&2, Hp.Rt>, +rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st: Cr.Cir.State,
  +h: {Hp.Rts(List.append(&2, Hp.Rt, ps, rs), x, st) == True{} : Bool}) -> {Hp.Rts(ps, x, st) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, +d, +t}, +rest}:
      K.bool.and_i((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, d, t),
        Hp.Rts(rest, x, st),
        K.bool.and_l((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, d, t),
          Hp.Rts(List.append(&2, Hp.Rt, rest, rs), x, st), h),
        pr.rts_app_l(rest, rs, x, st,
          K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, d, t),
            Hp.Rts(List.append(&2, Hp.Rt, rest, rs), x, st), h)))

def pr.rts_app_r(ps: List<&2, Hp.Rt>, +rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st: Cr.Cir.State,
  +h: {Hp.Rts(List.append(&2, Hp.Rt, ps, rs), x, st) == True{} : Bool}) -> {Hp.Rts(rs, x, st) == True{} : Bool}:
  match ps:
    case Nil{}:
      h
    case Con{Hp.Rt{+c, +d, +t}, +rest}:
      pr.rts_app_r(rest, rs, x, st,
        K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, d, t),
          Hp.Rts(List.append(&2, Hp.Rt, rest, rs), x, st), h))

def pr.fresh_frame_b(kind: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +c: U32, +b: Bk.Term,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hb: {Hp.V.frame.b(kind, x, st, Hp.Fd(3n, Lg.St.cells(st), c), b) == True{} : Bool},
  +hnb: {Hp.Fl(Lg.St.cells(st), c, Mc.F.build()) == False{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), c) == A.FK.tag(kind) : U32},
  +hinp: {Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), x, st, L) == True{} : Bool}) ->
  {Hp.V.frame.b(kind, x, R.Make.st(st, r, v), Hp.Fd(3n, Lg.St.cells(st), c), b) == True{} : Bool}:
  match kind:
    case A.FK.rwt{}:
      +ep = pr.frame_ptrs(A.FK.rwt{}, Lg.St.cells(st), c, hnb, htg)
      +hin23 = Equal.trans(Bool,
        Hp.V.all.in(Hp.V.cells.ptrs([Hp.Fd(2n, Lg.St.cells(st), c), Hp.Fd(3n, Lg.St.cells(st), c)], st), x, st, L),
        Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), x, st, L), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(Hp.V.cells.ptrs(z, st), x, st, L),
          [Hp.Fd(2n, Lg.St.cells(st), c), Hp.Fd(3n, Lg.St.cells(st), c)], Hp.Ptrs(Lg.St.cells(st), c),
          Equal.sym(List<&2, U32>, Hp.Ptrs(Lg.St.cells(st), c), [Hp.Fd(2n, Lg.St.cells(st), c), Hp.Fd(3n, Lg.St.cells(st), c)], ep)), hinp)
      +hin30 = pr.all_in_app_r(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)),
        List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), []), x, st, L, hin23)
      +hin3 = pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), [], x, st, L, hin30)
      pr.fresh_held_at(x, st, L, r, v, Hp.Fd(3n, Lg.St.cells(st), c), 0n, b, hs, hb, hin3)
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

def pr.fresh_frame_in2_one(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +ep: {Hp.Ptrs(Lg.St.cells(st), c) == [Hp.Fd(2n, Lg.St.cells(st), c)] : List<&2, U32>},
  +hinp: {Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}:
  +hin20 = Equal.trans(Bool,
    Hp.V.all.in(Hp.V.cells.ptrs([Hp.Fd(2n, Lg.St.cells(st), c)], st), x, st, L),
    Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), x, st, L), True{},
    Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(Hp.V.cells.ptrs(z, st), x, st, L),
      [Hp.Fd(2n, Lg.St.cells(st), c)], Hp.Ptrs(Lg.St.cells(st), c),
      Equal.sym(List<&2, U32>, Hp.Ptrs(Lg.St.cells(st), c), [Hp.Fd(2n, Lg.St.cells(st), c)], ep)), hinp)
  pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)), [], x, st, L, hin20)

def pr.fresh_frame_in2(kind: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hnb: {Hp.Fl(Lg.St.cells(st), c, Mc.F.build()) == False{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), c) == A.FK.tag(kind) : U32},
  +hinp: {Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}:
  match kind:
    case A.FK.rwt{}:
      +ep = pr.frame_ptrs(A.FK.rwt{}, Lg.St.cells(st), c, hnb, htg)
      +hin23 = Equal.trans(Bool,
        Hp.V.all.in(Hp.V.cells.ptrs([Hp.Fd(2n, Lg.St.cells(st), c), Hp.Fd(3n, Lg.St.cells(st), c)], st), x, st, L),
        Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), x, st, L), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(Hp.V.cells.ptrs(z, st), x, st, L),
          [Hp.Fd(2n, Lg.St.cells(st), c), Hp.Fd(3n, Lg.St.cells(st), c)], Hp.Ptrs(Lg.St.cells(st), c),
          Equal.sym(List<&2, U32>, Hp.Ptrs(Lg.St.cells(st), c), [Hp.Fd(2n, Lg.St.cells(st), c), Hp.Fd(3n, Lg.St.cells(st), c)], ep)), hinp)
      pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)),
        List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), []), x, st, L, hin23)
    case A.FK.arg{}:
      pr.fresh_frame_in2_one(x, st, L, c, pr.frame_ptrs(A.FK.arg{}, Lg.St.cells(st), c, hnb, htg), hinp)
    case A.FK.val{}:
      pr.fresh_frame_in2_one(x, st, L, c, pr.frame_ptrs(A.FK.val{}, Lg.St.cells(st), c, hnb, htg), hinp)
    case A.FK.fun{}:
      pr.fresh_frame_in2_one(x, st, L, c, pr.frame_ptrs(A.FK.fun{}, Lg.St.cells(st), c, hnb, htg), hinp)
    case A.FK.let{}:
      pr.fresh_frame_in2_one(x, st, L, c, pr.frame_ptrs(A.FK.let{}, Lg.St.cells(st), c, hnb, htg), hinp)
    case A.FK.tupb{}:
      pr.fresh_frame_in2_one(x, st, L, c, pr.frame_ptrs(A.FK.tupb{}, Lg.St.cells(st), c, hnb, htg), hinp)
    case A.FK.tupa{}:
      pr.fresh_frame_in2_one(x, st, L, c, pr.frame_ptrs(A.FK.tupa{}, Lg.St.cells(st), c, hnb, htg), hinp)
    case A.FK.minb{}:
      pr.fresh_frame_in2_one(x, st, L, c, pr.frame_ptrs(A.FK.minb{}, Lg.St.cells(st), c, hnb, htg), hinp)
    case A.FK.mina{}:
      pr.fresh_frame_in2_one(x, st, L, c, pr.frame_ptrs(A.FK.mina{}, Lg.St.cells(st), c, hnb, htg), hinp)

def pr.cell_ptrs(+z: Cr.Cir.Cell) -> List<&2, U32>:
  +mk = Bool.pick(U32, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.build()), 0),
    U32.and(Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, z), 63)), U32.not(U32.shrn(U32.and(Cr.Cir.Cell.get(0n, z), 24576), 13n))),
    Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, z), 63)))
  Hp.V.opt(U32.and(mk, 1), Cr.Cir.Cell.get(2n, z), Hp.V.opt(U32.and(mk, 2), Cr.Cir.Cell.get(3n, z), []))

def pr.fresh_frame_cells_ptrs_one(+st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell, +c: U32,
  +ep: {Hp.Ptrs(Lg.St.cells(st), c) == [Hp.Fd(2n, Lg.St.cells(st), c)] : List<&2, U32>},
  +ec2: {Hp.V.cells(U32.to_nat(Lg.St.next(R.Make.st(st, r, v))), Lg.St.cells(R.Make.st(st, r, v)), Hp.Fd(2n, Lg.St.cells(st), c)) ==
    Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)) : List<&2, U32>}) ->
  {Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), R.Make.st(st, r, v)) ==
    Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st) : List<&2, U32>}:
  +st2 = R.Make.st(st, r, v)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  %Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), [Hp.Fd(2n, m, c)], ep) :
    {Hp.V.cells.ptrs(_, st2) == Hp.V.cells.ptrs(_, st) : List<&2, U32>}
  Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, []),
    Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, Hp.Fd(2n, m, c)),
    Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c)), ec2)

def pr.fresh_frame_cells_ptrs_k(kind: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +c: U32, +b: Bk.Term,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hb: {Hp.V.frame.b(kind, x, st, Hp.Fd(3n, Lg.St.cells(st), c), b) == True{} : Bool},
  +hnb: {Hp.Fl(Lg.St.cells(st), c, Mc.F.build()) == False{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), c) == A.FK.tag(kind) : U32},
  +hinp: {Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), x, st, L) == True{} : Bool},
  +ec2: {Hp.V.cells(U32.to_nat(Lg.St.next(R.Make.st(st, r, v))), Lg.St.cells(R.Make.st(st, r, v)), Hp.Fd(2n, Lg.St.cells(st), c)) ==
    Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)) : List<&2, U32>}) ->
  {Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), R.Make.st(st, r, v)) ==
    Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st) : List<&2, U32>}:
  match kind:
    case A.FK.rwt{}:
      +st2 = R.Make.st(st, r, v)
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +ep = pr.frame_ptrs(A.FK.rwt{}, m, c, hnb, htg)
      %Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), [Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)], ep) :
        {Hp.V.cells.ptrs(_, st2) == Hp.V.cells.ptrs(_, st) : List<&2, U32>}
      +hin23 = Equal.trans(Bool, Hp.V.all.in(Hp.V.cells.ptrs([Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)], st), x, st, L),
        Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), x, st, L), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(Hp.V.cells.ptrs(z, st), x, st, L),
          [Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)], Hp.Ptrs(m, c),
          Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), [Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)], ep)), hinp)
      +hin30 = pr.all_in_app_r(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c)),
        List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(3n, m, c)), []), x, st, L, hin23)
      +hin3 = pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(3n, m, c)), [], x, st, L, hin30)
      +hvisb = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, Hp.Fd(3n, m, c), 0n), b),
        Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(3n, m, c), 0n), hb)
      +ec3 = pr.fresh_vcells_eq(x, st, L, r, v, Hp.Fd(3n, m, c), 0n, b, hs, hvisb, hin3)
      %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, Hp.Fd(2n, m, c)),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c)), ec2) :
        {List.append(&2, U32, _, List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, Hp.Fd(3n, m, c)), [])) ==
          List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c)),
            List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(3n, m, c)), [])) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>,
        z => List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c)), List.append(&2, U32, z, [])),
        Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, Hp.Fd(3n, m, c)),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(3n, m, c)), ec3)
    case A.FK.arg{}:
      pr.fresh_frame_cells_ptrs_one(st, r, v, c, pr.frame_ptrs(A.FK.arg{}, Lg.St.cells(st), c, hnb, htg), ec2)
    case A.FK.val{}:
      pr.fresh_frame_cells_ptrs_one(st, r, v, c, pr.frame_ptrs(A.FK.val{}, Lg.St.cells(st), c, hnb, htg), ec2)
    case A.FK.fun{}:
      pr.fresh_frame_cells_ptrs_one(st, r, v, c, pr.frame_ptrs(A.FK.fun{}, Lg.St.cells(st), c, hnb, htg), ec2)
    case A.FK.let{}:
      pr.fresh_frame_cells_ptrs_one(st, r, v, c, pr.frame_ptrs(A.FK.let{}, Lg.St.cells(st), c, hnb, htg), ec2)
    case A.FK.tupb{}:
      pr.fresh_frame_cells_ptrs_one(st, r, v, c, pr.frame_ptrs(A.FK.tupb{}, Lg.St.cells(st), c, hnb, htg), ec2)
    case A.FK.tupa{}:
      pr.fresh_frame_cells_ptrs_one(st, r, v, c, pr.frame_ptrs(A.FK.tupa{}, Lg.St.cells(st), c, hnb, htg), ec2)
    case A.FK.minb{}:
      pr.fresh_frame_cells_ptrs_one(st, r, v, c, pr.frame_ptrs(A.FK.minb{}, Lg.St.cells(st), c, hnb, htg), ec2)
    case A.FK.mina{}:
      pr.fresh_frame_cells_ptrs_one(st, r, v, c, pr.frame_ptrs(A.FK.mina{}, Lg.St.cells(st), c, hnb, htg), ec2)

def pr.fresh_frame_cells_ptrs(fr: A.AF, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell, +c: U32,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hfr: {Hp.V.frame(x, st, c, fr) == True{} : Bool},
  +hnb: {Hp.Fl(Lg.St.cells(st), c, Mc.F.build()) == False{} : Bool},
  +egc: {Cr.Cir.Cells.get(Lg.St.cells(R.Make.st(st, r, v)), c) == Cr.Cir.Cells.get(Lg.St.cells(st), c) : Cr.Cir.Cell},
  +hinp: {Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), x, st, L) == True{} : Bool}) ->
  {Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(R.Make.st(st, r, v)), c), R.Make.st(st, r, v)) ==
    Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st) : List<&2, U32>}:
  match fr:
    case A.AF{+kind, +q, +k, +a, +b}:
      +st2 = R.Make.st(st, r, v)
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +eptrs = Equal.cong(Cr.Cir.Cell, List<&2, U32>, z => pr.cell_ptrs(z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), egc)
      %Equal.sym(List<&2, U32>, Hp.Ptrs(m2, c), Hp.Ptrs(m, c), eptrs) :
        {Hp.V.cells.ptrs(_, st2) == Hp.V.cells.ptrs(Hp.Ptrs(m, c), st) : List<&2, U32>}
      +h5 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k) &&
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, c), b), hfr)
      +hb = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k) &&
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, c), b), hfr)
      +h4 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), h5)
      +ha = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), h5)
      +h3 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k), h4)
      +h2 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)),
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)), h3)
      +htg = pr.u32_eq_ok(Hp.Tg(m, c), A.FK.tag(kind),
        K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)), h2))
      +hin2 = pr.fresh_frame_in2(kind, x, st, L, c, hnb, htg, hinp)
      +hvisa = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind)), a),
        Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind)), ha)
      +ec2 = pr.fresh_vcells_eq(x, st, L, r, v, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a, hs, hvisa, hin2)
      pr.fresh_frame_cells_ptrs_k(kind, x, st, L, r, v, c, b, hs, hb, hnb, htg, hinp, ec2)

def pr.fresh_vframe(fr: A.AF, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell, +c: U32,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hfr: {Hp.V.frame(x, st, c, fr) == True{} : Bool},
  +hnb: {Hp.Fl(Lg.St.cells(st), c, Mc.F.build()) == False{} : Bool},
  +egc: {Cr.Cir.Cells.get(Lg.St.cells(R.Make.st(st, r, v)), c) == Cr.Cir.Cells.get(Lg.St.cells(st), c) : Cr.Cir.Cell},
  +hinp: {Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), x, st, L) == True{} : Bool}) ->
  {Hp.V.frame(x, R.Make.st(st, r, v), c, fr) == True{} : Bool}:
  match fr:
    case A.AF{+kind, +q, +k, +a, +b}:
      +st2 = R.Make.st(st, r, v)
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +h5 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k) &&
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, c), b), hfr)
      +hb = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k) &&
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, c), b), hfr)
      +h4 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), h5)
      +ha = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), h5)
      +h3 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k), h4)
      +h2 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)),
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)), h3)
      +htg = pr.u32_eq_ok(Hp.Tg(m, c), A.FK.tag(kind),
        K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)), h2))
      +hin2 = pr.fresh_frame_in2(kind, x, st, L, c, hnb, htg, hinp)
      +ha2 = pr.fresh_held_at(x, st, L, r, v, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a, hs, ha, hin2)
      +hb2 = pr.fresh_frame_b(kind, x, st, L, r, v, c, b, hs, hb, hnb, htg, hinp)
      %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), egc) :
        {Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.static()), 0)) &&
          U32.is_eq(U32.and(Cr.Cir.Cell.get(0n, _), 63), A.FK.tag(kind)) &&
          U32.is_eq(U32.and(U32.shrn(Cr.Cir.Cell.get(0n, _), 6n), 3), Mc.Img.quan(q)) &&
          Hp.V.beq(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.known()), 0), k) &&
          Hp.V.held.at(x, st2, Cr.Cir.Cell.get(2n, _), Hp.V.FK.depth(kind), a) &&
          Hp.V.frame.b(kind, x, st2, Cr.Cir.Cell.get(3n, _), b) == True{} : Bool}
      K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k) &&
        Hp.V.held.at(x, st2, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a),
        Hp.V.frame.b(kind, x, st2, Hp.Fd(3n, m, c), b),
        K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
          U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k),
          Hp.V.held.at(x, st2, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), h4, ha2), hb2)

def pr.fresh_frs_go(fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +c: U32, +hs0: List<&2, U32>,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), hs0) == True{} : Bool},
  +hfrs: {Hp.Frs.go(fs, x, st, c) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Frs.cells(fs, st, c), x, st, L) == True{} : Bool}) ->
  {Hp.Frs.go(fs, x, R.Make.st(st, r, v), c) == True{} : Bool}:
  match fs:
    case Nil{}:
      hfrs
    case Con{+fr, +rest}:
      +st2 = R.Make.st(st, r, v)
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
      +h3 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Hp.V.frame(x, st, c, fr),
        Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)), hfrs)
      +h2 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c), Hp.V.frame(x, st, c, fr), h3)
      +hown = K.bool.and_l(Hp.V.own(x, st, c), Lg.St.is_cell(st, c), h2)
      +hic = K.bool.and_r(Hp.V.own(x, st, c), Lg.St.is_cell(st, c), h2)
      +hfr = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c), Hp.V.frame(x, st, c, fr), h3)
      +hrest = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Hp.V.frame(x, st, c, fr),
        Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)), hfrs)
      +hinc = K.bool.and_l(Hp.V.in(x, st, L, c),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
      +hinrest = K.bool.and_r(Hp.V.in(x, st, L, c),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
      +hinp = pr.all_in_app_l(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c)), x, st, L, hinrest)
      +hinf = pr.all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c)), x, st, L, hinrest)
      +hnb = pr.cov_go_not_build(L, m, hs0, c, hgo, pr.own_in_L(x, st, L, c, hfix, hown, hinc))
      +egc = pr.fresh_get_ne(st, r, v, c, pr.in_ne_fresh(x, st, L, c, hs, hinc))
      +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), egc)
      +hown2 = K.bool.and_i(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st2)),
        K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hown),
        pr.u32_lt_le_trans(c, Lg.St.next(st), Lg.St.next(st2),
          K.bool.and_r(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hown), pr.fresh_next_le(x, st, L, r, v, hs)))
      +hic2 = pr.fresh_is_cell_mono(x, st, L, r, v, c, hs, hic)
      +hfr2 = pr.fresh_vframe(fr, x, st, L, r, v, c, hs, hfr, hnb, egc, hinp)
      +ih = Equal.trans(Bool, Hp.Frs.go(rest, x, st2, Hp.Fd(1n, m2, c)), Hp.Frs.go(rest, x, st2, Hp.Fd(1n, m, c)), True{},
        Equal.cong(U32, Bool, z => Hp.Frs.go(rest, x, st2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), ef1),
        pr.fresh_frs_go(rest, x, st, L, r, v, Hp.Fd(1n, m, c), hs0, hs, hgo, hrest, hinf))
      K.bool.and_i(Hp.V.own(x, st2, c) && Lg.St.is_cell(st2, c) && Hp.V.frame(x, st2, c, fr),
        Hp.Frs.go(rest, x, st2, Hp.Fd(1n, m2, c)),
        K.bool.and_i(Hp.V.own(x, st2, c) && Lg.St.is_cell(st2, c), Hp.V.frame(x, st2, c, fr),
          K.bool.and_i(Hp.V.own(x, st2, c), Lg.St.is_cell(st2, c), hown2, hic2), hfr2), ih)

def pr.fresh_frs_nodes(fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell, +c: U32,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Frs.cells(fs, st, c), x, st, L) == True{} : Bool}) ->
  {Hp.Frs.nodes(fs, Lg.St.cells(R.Make.st(st, r, v)), c) == Hp.Frs.nodes(fs, Lg.St.cells(st), c) : List<&2, U32>}:
  match fs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(R.Make.st(st, r, v))
      +hinc = K.bool.and_l(Hp.V.in(x, st, L, c),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
      +hinrest = K.bool.and_r(Hp.V.in(x, st, L, c),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
      +hinf = pr.all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c)), x, st, L, hinrest)
      +egc = pr.fresh_get_ne(st, r, v, c, pr.in_ne_fresh(x, st, L, c, hs, hinc))
      +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), egc)
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.Frs.nodes(rest, m2, Hp.Fd(1n, m2, c)), Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)),
        Equal.trans(List<&2, U32>, Hp.Frs.nodes(rest, m2, Hp.Fd(1n, m2, c)), Hp.Frs.nodes(rest, m2, Hp.Fd(1n, m, c)),
          Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)),
          Equal.cong(U32, List<&2, U32>, z => Hp.Frs.nodes(rest, m2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), ef1),
          pr.fresh_frs_nodes(rest, x, st, L, r, v, Hp.Fd(1n, m, c), hs, hinf)))

def pr.fresh_frs_cells(fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +c: U32, +hs0: List<&2, U32>,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), hs0) == True{} : Bool},
  +hfrs: {Hp.Frs.go(fs, x, st, c) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Frs.cells(fs, st, c), x, st, L) == True{} : Bool}) ->
  {Hp.Frs.cells(fs, R.Make.st(st, r, v), c) == Hp.Frs.cells(fs, st, c) : List<&2, U32>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+fr, +rest}:
      +st2 = R.Make.st(st, r, v)
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
      +h3 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Hp.V.frame(x, st, c, fr),
        Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)), hfrs)
      +h2 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c), Hp.V.frame(x, st, c, fr), h3)
      +hown = K.bool.and_l(Hp.V.own(x, st, c), Lg.St.is_cell(st, c), h2)
      +hfr = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c), Hp.V.frame(x, st, c, fr), h3)
      +hrest = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Hp.V.frame(x, st, c, fr),
        Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)), hfrs)
      +hinc = K.bool.and_l(Hp.V.in(x, st, L, c),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
      +hinrest = K.bool.and_r(Hp.V.in(x, st, L, c),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
      +hinp = pr.all_in_app_l(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c)), x, st, L, hinrest)
      +hinf = pr.all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c)), x, st, L, hinrest)
      +hnb = pr.cov_go_not_build(L, m, hs0, c, hgo, pr.own_in_L(x, st, L, c, hfix, hown, hinc))
      +egc = pr.fresh_get_ne(st, r, v, c, pr.in_ne_fresh(x, st, L, c, hs, hinc))
      +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), egc)
      +ep = pr.fresh_frame_cells_ptrs(fr, x, st, L, r, v, c, hs, hfr, hnb, egc, hinp)
      +er = Equal.trans(List<&2, U32>, Hp.Frs.cells(rest, st2, Hp.Fd(1n, m2, c)), Hp.Frs.cells(rest, st2, Hp.Fd(1n, m, c)),
        Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c)),
        Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(rest, st2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), ef1),
        pr.fresh_frs_cells(rest, x, st, L, r, v, Hp.Fd(1n, m, c), hs0, hs, hgo, hrest, hinf))
      %Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m2, c), st2), Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), ep) :
        {Con{c, List.append(&2, U32, _, Hp.Frs.cells(rest, st2, Hp.Fd(1n, m2, c)))} ==
          Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c)))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), z)},
        Hp.Frs.cells(rest, st2, Hp.Fd(1n, m2, c)), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c)), er)

def pr.fresh_chs_go(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +c: U32, +hs0: List<&2, U32>,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), hs0) == True{} : Bool},
  +hch: {Hp.Chs.go(as, x, st, c) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(as, st, c), x, st, L) == True{} : Bool}) ->
  {Hp.Chs.go(as, x, R.Make.st(st, r, v), c) == True{} : Bool}:
  match as:
    case Nil{}:
      hch
    case Con{+ag, +rest}:
      +st2 = R.Make.st(st, r, v)
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
      +h7 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)) && Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)),
        Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hch)
      +hrest = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)) && Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)),
        Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hch)
      +h6 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), h7)
      +hheld = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), h7)
      +h5 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))),
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), h6)
      +hkn = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))),
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), h6)
      +h4 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), h5)
      +hqn = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), h5)
      +h3 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())),
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), h4)
      +htgb = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())),
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), h4)
      +h2 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c), Bool.not(Hp.Fl(m, c, Mc.F.static())), h3)
      +hns = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c), Bool.not(Hp.Fl(m, c, Mc.F.static())), h3)
      +hown = K.bool.and_l(Hp.V.own(x, st, c), Lg.St.is_cell(st, c), h2)
      +hic = K.bool.and_r(Hp.V.own(x, st, c), Lg.St.is_cell(st, c), h2)
      +hinc = K.bool.and_l(Hp.V.in(x, st, L, c),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
      +hinrest = K.bool.and_r(Hp.V.in(x, st, L, c),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
      +hinp = pr.all_in_app_l(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L, hinrest)
      +hinr = pr.all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L, hinrest)
      +hnb = pr.cov_go_not_build(L, m, hs0, c, hgo, pr.own_in_L(x, st, L, c, hfix, hown, hinc))
      +ep = pr.arg_ptrs(m, c, hnb, pr.u32_eq_ok(Hp.Tg(m, c), Mc.K.arg(), htgb))
      +hin20 = Equal.trans(Bool, Hp.V.all.in(Hp.V.cells.ptrs([Hp.Fd(2n, m, c)], st), x, st, L),
        Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), x, st, L), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(Hp.V.cells.ptrs(z, st), x, st, L), [Hp.Fd(2n, m, c)], Hp.Ptrs(m, c),
          Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), [Hp.Fd(2n, m, c)], ep)), hinp)
      +hin2 = pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c)), [], x, st, L, hin20)
      +egc = pr.fresh_get_ne(st, r, v, c, pr.in_ne_fresh(x, st, L, c, hs, hinc))
      +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), egc)
      +hown2 = K.bool.and_i(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st2)),
        K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hown),
        pr.u32_lt_le_trans(c, Lg.St.next(st), Lg.St.next(st2),
          K.bool.and_r(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hown), pr.fresh_next_le(x, st, L, r, v, hs)))
      +hic2 = pr.fresh_is_cell_mono(x, st, L, r, v, c, hs, hic)
      +hheld2 = pr.fresh_held_at(x, st, L, r, v, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag), hs, hheld, hin2)
      +ih = Equal.trans(Bool, Hp.Chs.go(rest, x, st2, Hp.Fd(1n, m2, c)), Hp.Chs.go(rest, x, st2, Hp.Fd(1n, m, c)), True{},
        Equal.cong(U32, Bool, z => Hp.Chs.go(rest, x, st2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), ef1),
        pr.fresh_chs_go(rest, x, st, L, r, v, Hp.Fd(1n, m, c), hs0, hs, hgo, hrest, hinr))
      %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), egc) :
        {Hp.V.own(x, st2, c) && Lg.St.is_cell(st2, c) && Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.static()), 0)) &&
          U32.is_eq(U32.and(Cr.Cir.Cell.get(0n, _), 63), Mc.K.arg()) &&
          U32.is_eq(U32.and(U32.shrn(Cr.Cir.Cell.get(0n, _), 6n), 3), Mc.Img.quan(Hp.V.ag.q(ag))) &&
          Hp.V.beq(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.known()), 0), Hp.V.ag.k(ag)) &&
          Hp.V.held.at(x, st2, Cr.Cir.Cell.get(2n, _), 0n, Hp.V.ag.t(ag)) &&
          Hp.Chs.go(rest, x, st2, Hp.Fd(1n, m2, c)) == True{} : Bool}
      +a2 = K.bool.and_i(Hp.V.own(x, st2, c), Lg.St.is_cell(st2, c), hown2, hic2)
      +a3 = K.bool.and_i(Hp.V.own(x, st2, c) && Lg.St.is_cell(st2, c), Bool.not(Hp.Fl(m, c, Mc.F.static())), a2, hns)
      +a4 = K.bool.and_i(Hp.V.own(x, st2, c) && Lg.St.is_cell(st2, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), a3, htgb)
      +a5 = K.bool.and_i(Hp.V.own(x, st2, c) && Lg.St.is_cell(st2, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()),
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), a4, hqn)
      +a6 = K.bool.and_i(Hp.V.own(x, st2, c) && Lg.St.is_cell(st2, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), a5, hkn)
      +a7 = K.bool.and_i(Hp.V.own(x, st2, c) && Lg.St.is_cell(st2, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.held.at(x, st2, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), a6, hheld2)
      K.bool.and_i(Hp.V.own(x, st2, c) && Lg.St.is_cell(st2, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
        Hp.V.held.at(x, st2, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st2, Hp.Fd(1n, m2, c)), a7, ih)

def pr.fresh_chs_nodes_go(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell, +c: U32,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(as, st, c), x, st, L) == True{} : Bool}) ->
  {Hp.Chs.nodes.go(as, Lg.St.cells(R.Make.st(st, r, v)), c) == Hp.Chs.nodes.go(as, Lg.St.cells(st), c) : List<&2, U32>}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(R.Make.st(st, r, v))
      +hinc = K.bool.and_l(Hp.V.in(x, st, L, c),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
      +hinrest = K.bool.and_r(Hp.V.in(x, st, L, c),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
      +hinr = pr.all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L, hinrest)
      +egc = pr.fresh_get_ne(st, r, v, c, pr.in_ne_fresh(x, st, L, c, hs, hinc))
      +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), egc)
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.Chs.nodes.go(rest, m2, Hp.Fd(1n, m2, c)), Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)),
        Equal.trans(List<&2, U32>, Hp.Chs.nodes.go(rest, m2, Hp.Fd(1n, m2, c)), Hp.Chs.nodes.go(rest, m2, Hp.Fd(1n, m, c)),
          Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)),
          Equal.cong(U32, List<&2, U32>, z => Hp.Chs.nodes.go(rest, m2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), ef1),
          pr.fresh_chs_nodes_go(rest, x, st, L, r, v, Hp.Fd(1n, m, c), hs, hinr)))

def pr.fresh_chs_cells_go(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +c: U32, +hs0: List<&2, U32>,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), hs0) == True{} : Bool},
  +hch: {Hp.Chs.go(as, x, st, c) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(as, st, c), x, st, L) == True{} : Bool}) ->
  {Hp.Chs.cells.go(as, R.Make.st(st, r, v), c) == Hp.Chs.cells.go(as, st, c) : List<&2, U32>}:
  match as:
    case Nil{}:
      {==}
    case Con{+ag, +rest}:
      +st2 = R.Make.st(st, r, v)
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
      +h7 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)) && Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)),
        Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hch)
      +hrest = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)) && Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)),
        Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hch)
      +h6 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), h7)
      +hheld = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), h7)
      +h5 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))),
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), h6)
      +h4 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), h5)
      +htgb = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())),
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), h4)
      +h3 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())),
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), h4)
      +h2 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c), Bool.not(Hp.Fl(m, c, Mc.F.static())), h3)
      +hown = K.bool.and_l(Hp.V.own(x, st, c), Lg.St.is_cell(st, c), h2)
      +hinc = K.bool.and_l(Hp.V.in(x, st, L, c),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
      +hinrest = K.bool.and_r(Hp.V.in(x, st, L, c),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
      +hinp = pr.all_in_app_l(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L, hinrest)
      +hinr = pr.all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L, hinrest)
      +hnb = pr.cov_go_not_build(L, m, hs0, c, hgo, pr.own_in_L(x, st, L, c, hfix, hown, hinc))
      +ep = pr.arg_ptrs(m, c, hnb, pr.u32_eq_ok(Hp.Tg(m, c), Mc.K.arg(), htgb))
      +hin20 = Equal.trans(Bool, Hp.V.all.in(Hp.V.cells.ptrs([Hp.Fd(2n, m, c)], st), x, st, L),
        Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), x, st, L), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(Hp.V.cells.ptrs(z, st), x, st, L), [Hp.Fd(2n, m, c)], Hp.Ptrs(m, c),
          Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), [Hp.Fd(2n, m, c)], ep)), hinp)
      +hin2 = pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c)), [], x, st, L, hin20)
      +egc = pr.fresh_get_ne(st, r, v, c, pr.in_ne_fresh(x, st, L, c, hs, hinc))
      +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), egc)
      +eptrs = Equal.cong(Cr.Cir.Cell, List<&2, U32>, z => pr.cell_ptrs(z),
        Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), egc)
      +hvis = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, Hp.Fd(2n, m, c), 0n), Hp.V.ag.t(ag)),
        Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c), 0n), hheld)
      +ec2 = pr.fresh_vcells_eq(x, st, L, r, v, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag), hs, hvis, hin2)
      +epcells = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m2, c), st2), Hp.V.cells.ptrs([Hp.Fd(2n, m, c)], st2),
        Hp.V.cells.ptrs(Hp.Ptrs(m, c), st),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st2), Hp.Ptrs(m2, c), [Hp.Fd(2n, m, c)],
          Equal.trans(List<&2, U32>, Hp.Ptrs(m2, c), Hp.Ptrs(m, c), [Hp.Fd(2n, m, c)], eptrs, ep)),
        Equal.trans(List<&2, U32>, Hp.V.cells.ptrs([Hp.Fd(2n, m, c)], st2), Hp.V.cells.ptrs([Hp.Fd(2n, m, c)], st),
          Hp.V.cells.ptrs(Hp.Ptrs(m, c), st),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, []),
            Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, Hp.Fd(2n, m, c)), Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c)), ec2),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st), [Hp.Fd(2n, m, c)], Hp.Ptrs(m, c),
            Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), [Hp.Fd(2n, m, c)], ep))))
      +er = Equal.trans(List<&2, U32>, Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m2, c)), Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m, c)),
        Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)),
        Equal.cong(U32, List<&2, U32>, z => Hp.Chs.cells.go(rest, st2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), ef1),
        pr.fresh_chs_cells_go(rest, x, st, L, r, v, Hp.Fd(1n, m, c), hs0, hs, hgo, hrest, hinr))
      %Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m2, c), st2), Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), epcells) :
        {Con{c, List.append(&2, U32, _, Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m2, c)))} ==
          Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), z)},
        Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m2, c)), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), er)

def pr.fresh_chs_all(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell, +hs0: List<&2, U32>,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), hs0) == True{} : Bool},
  +hchs: {Hp.Chs.all(chs, x, st) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L) == True{} : Bool}) ->
  {Hp.Chs.all(chs, x, R.Make.st(st, r, v)) == True{} : Bool}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      +h1 = K.bool.and_l(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hchs)
      +h2 = K.bool.and_r(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hchs)
      +hin1 = pr.all_in_app_l(Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st), x, st, L, hin)
      +hin2 = pr.all_in_app_r(Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st), x, st, L, hin)
      K.bool.and_i(Hp.Chs.go(as, x, R.Make.st(st, r, v), c), Hp.Chs.all(rest, x, R.Make.st(st, r, v)),
        pr.fresh_chs_go(as, x, st, L, r, v, c, hs0, hs, hgo, h1, hin1),
        pr.fresh_chs_all(rest, x, st, L, r, v, hs0, hs, hgo, h2, hin2))

def pr.fresh_chs_nodes(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L) == True{} : Bool}) ->
  {Hp.Chs.nodes(chs, Lg.St.cells(R.Make.st(st, r, v))) == Hp.Chs.nodes(chs, Lg.St.cells(st)) : List<&2, U32>}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(R.Make.st(st, r, v))
      +hin1 = pr.all_in_app_l(Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st), x, st, L, hin)
      +hin2 = pr.all_in_app_r(Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st), x, st, L, hin)
      +e1 = pr.fresh_chs_nodes_go(as, x, st, L, r, v, c, hs, hin1)
      +e2 = pr.fresh_chs_nodes(rest, x, st, L, r, v, hs, hin2)
      %Equal.sym(List<&2, U32>, Hp.Chs.nodes.go(as, m2, c), Hp.Chs.nodes.go(as, m, c), e1) :
        {List.append(&2, U32, _, Hp.Chs.nodes(rest, m2)) == List.append(&2, U32, Hp.Chs.nodes.go(as, m, c), Hp.Chs.nodes(rest, m)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.nodes.go(as, m, c), z),
        Hp.Chs.nodes(rest, m2), Hp.Chs.nodes(rest, m), e2)

def pr.fresh_chs_cells(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell, +hs0: List<&2, U32>,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), hs0) == True{} : Bool},
  +hchs: {Hp.Chs.all(chs, x, st) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L) == True{} : Bool}) ->
  {Hp.Chs.cells(chs, R.Make.st(st, r, v)) == Hp.Chs.cells(chs, st) : List<&2, U32>}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      +st2 = R.Make.st(st, r, v)
      +h1 = K.bool.and_l(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hchs)
      +h2 = K.bool.and_r(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hchs)
      +hin1 = pr.all_in_app_l(Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st), x, st, L, hin)
      +hin2 = pr.all_in_app_r(Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st), x, st, L, hin)
      +e1 = pr.fresh_chs_cells_go(as, x, st, L, r, v, c, hs0, hs, hgo, h1, hin1)
      +e2 = pr.fresh_chs_cells(rest, x, st, L, r, v, hs0, hs, hgo, h2, hin2)
      %Equal.sym(List<&2, U32>, Hp.Chs.cells.go(as, st2, c), Hp.Chs.cells.go(as, st, c), e1) :
        {List.append(&2, U32, _, Hp.Chs.cells(rest, st2)) == List.append(&2, U32, Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.cells.go(as, st, c), z),
        Hp.Chs.cells(rest, st2), Hp.Chs.cells(rest, st), e2)

def pr.fresh_clo_go(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hsub: {R.Live.sub(cs, L) == True{} : Bool},
  +hclo: {Hp.Clo.go(cs, x, st, L) == True{} : Bool}) ->
  {Hp.Clo.go(cs, x, R.Make.st(st, r, v), Con{R.Alloc.cell(st), L}) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +st2 = R.Make.st(st, r, v)
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +hmc = K.bool.and_l(K.Mem(L, c), R.Live.sub(rest, L), hsub)
      +hsr = K.bool.and_r(K.Mem(L, c), R.Live.sub(rest, L), hsub)
      +hp = K.bool.and_l(Hp.V.all.in(Hp.Ptrs(m, c), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      +hr = K.bool.and_r(Hp.V.all.in(Hp.Ptrs(m, c), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      +hne = pr.in_ne_fresh(x, st, L, c, hs, K.bool.or_l(K.Mem(L, c), Hp.V.img(x, m, c), hmc))
      +egc = pr.fresh_get_ne(st, r, v, c, hne)
      +eptrs = Equal.cong(Cr.Cir.Cell, List<&2, U32>, z => pr.cell_ptrs(z),
        Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), egc)
      +hp2 = Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(m2, c), x, st2, Con{R.Alloc.cell(st), L}),
        Hp.V.all.in(Hp.Ptrs(m, c), x, st2, Con{R.Alloc.cell(st), L}), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st2, Con{R.Alloc.cell(st), L}), Hp.Ptrs(m2, c), Hp.Ptrs(m, c), eptrs),
        pr.fresh_all_in_mono(Hp.Ptrs(m, c), x, st, L, r, v, hs, hp))
      K.bool.and_i(Hp.V.all.in(Hp.Ptrs(m2, c), x, st2, Con{R.Alloc.cell(st), L}), Hp.Clo.go(rest, x, st2, Con{R.Alloc.cell(st), L}),
        hp2, pr.fresh_clo_go(rest, x, st, L, r, v, hs, hsr, hr))

def pr.fresh_refs_go(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell, +q: U32,
  +hs: {Hp.Room(x, st, L) == True{} : Bool}, +hsub: {R.Live.sub(cs, L) == True{} : Bool}) ->
  {Hp.V.refs(cs, Lg.St.cells(R.Make.st(st, r, v)), q) == Hp.V.refs(cs, Lg.St.cells(st), q) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(R.Make.st(st, r, v))
      +hmc = K.bool.and_l(K.Mem(L, c), R.Live.sub(rest, L), hsub)
      +hsr = K.bool.and_r(K.Mem(L, c), R.Live.sub(rest, L), hsub)
      +egc = pr.fresh_get_ne(st, r, v, c, pr.in_ne_fresh(x, st, L, c, hs, K.bool.or_l(K.Mem(L, c), Hp.V.img(x, m, c), hmc)))
      +eptrs = Equal.cong(Cr.Cir.Cell, List<&2, U32>, z => pr.cell_ptrs(z),
        Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), egc)
      %Equal.sym(List<&2, U32>, Hp.Ptrs(m2, c), Hp.Ptrs(m, c), eptrs) :
        {Nat.add(Hp.V.occ(_, q), Hp.V.refs(rest, m2, q)) == Nat.add(Hp.V.occ(Hp.Ptrs(m, c), q), Hp.V.refs(rest, m, q)) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Hp.V.occ(Hp.Ptrs(m, c), q), z),
        Hp.V.refs(rest, m2, q), Hp.V.refs(rest, m, q), pr.fresh_refs_go(rest, x, st, L, r, v, q, hs, hsr))

def pr.fresh_refs_zero(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hs: {Hp.Room(x, st, L) == True{} : Bool}, +hclo: {Hp.Clo.go(cs, x, st, L) == True{} : Bool}) ->
  {Hp.V.refs(cs, Lg.St.cells(st), R.Alloc.cell(st)) == 0n : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +hp = K.bool.and_l(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      +hr = K.bool.and_r(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      +eo = pr.occ_zero_of_not_mem(Hp.Ptrs(Lg.St.cells(st), c), R.Alloc.cell(st),
        pr.all_in_not_mem_fresh(Hp.Ptrs(Lg.St.cells(st), c), x, st, L, hs, hp))
      %Equal.sym(Nat, Hp.V.occ(Hp.Ptrs(Lg.St.cells(st), c), R.Alloc.cell(st)), 0n, eo) :
        {Nat.add(_, Hp.V.refs(rest, Lg.St.cells(st), R.Alloc.cell(st))) == 0n : Nat}
      pr.fresh_refs_zero(rest, x, st, L, hs, hr)

def pr.fresh_rt_count_zero(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L) == True{} : Bool}) ->
  {Hp.Rt.count(rs, R.Alloc.cell(st)) == 0n : Nat}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, _, _}, +rest}:
      +hinc = pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.Rts.cells(rest, st), x, st, L, hin)
      +hinr = pr.all_in_app_r(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.Rts.cells(rest, st), x, st, L, hin)
      +hmemc = pr.vcells_head_mem(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, pr.next_pos(x, st, hfix))
      +hne = pr.u32_ne_sym(R.Alloc.cell(st), c, pr.in_ne_fresh(x, st, L, c, hs, pr.all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L, c, hinc, hmemc)))
      %Equal.sym(Bool, U32.is_eq(c, R.Alloc.cell(st)), False{}, hne) :
        {Nat.add(Bool.pick(Nat, _, 1n, 0n), Hp.Rt.count(rest, R.Alloc.cell(st))) == 0n : Nat}
      pr.fresh_rt_count_zero(rest, x, st, L, hs, hfix, hinr)

def pr.fresh_all_static(ps: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hin: {Hp.V.all.in(ps, x, st, L) == True{} : Bool},
  +hst: {Hp.V.all.static(ps, Lg.St.cells(st)) == True{} : Bool}) ->
  {Hp.V.all.static(ps, Lg.St.cells(R.Make.st(st, r, v))) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(R.Make.st(st, r, v))
      +hp = K.bool.and_l(Hp.V.in(x, st, L, p), Hp.V.all.in(rest, x, st, L), hin)
      +hr = K.bool.and_r(Hp.V.in(x, st, L, p), Hp.V.all.in(rest, x, st, L), hin)
      +hfl = K.bool.and_l(Hp.Fl(m, p, Mc.F.static()), Hp.V.all.static(rest, m), hst)
      +hstr = K.bool.and_r(Hp.Fl(m, p, Mc.F.static()), Hp.V.all.static(rest, m), hst)
      +eg = pr.fresh_get_ne(st, r, v, p, pr.in_ne_fresh(x, st, L, p, hs, hp))
      +hfl2 = Equal.trans(Bool, Hp.Fl(m2, p, Mc.F.static()), Hp.Fl(m, p, Mc.F.static()), True{},
        Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0),
          Cr.Cir.Cells.get(m2, p), Cr.Cir.Cells.get(m, p), eg), hfl)
      K.bool.and_i(Hp.Fl(m2, p, Mc.F.static()), Hp.V.all.static(rest, m2), hfl2, pr.fresh_all_static(rest, x, st, L, r, v, hs, hr, hstr))

def pr.mem_of_sub(xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32,
  +hsub: {R.Live.sub(xs, ys) == True{} : Bool}, +hm: {K.Mem(xs, c) == True{} : Bool}) ->
  {K.Mem(ys, c) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({K.Mem(ys, c) == True{} : Bool}, hm)
    case Con{+a, +rest}:
      +ha = K.bool.and_l(K.Mem(ys, a), R.Live.sub(rest, ys), hsub)
      +hr = K.bool.and_r(K.Mem(ys, a), R.Live.sub(rest, ys), hsub)
      pr.or_elim(U32.is_eq(a, c), K.Mem(rest, c), {K.Mem(ys, c) == True{} : Bool}, hm,
        heq => Equal.trans(Bool, K.Mem(ys, c), K.Mem(ys, a), True{},
          Equal.cong(U32, Bool, z => K.Mem(ys, z), c, a, Equal.sym(U32, a, c, pr.u32_eq_ok(a, c, heq))), ha),
        hmr => pr.mem_of_sub(rest, ys, c, hr, hmr))

def pr.fresh_cov_go(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hs1: List<&2, U32>, +hs2: List<&2, U32>,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hsubL: {R.Live.sub(cs, L) == True{} : Bool},
  +hclo: {Hp.Clo.go(cs, x, st, L) == True{} : Bool},
  +hsubh: {R.Live.sub(hs1, hs2) == True{} : Bool},
  +hgo: {Hp.Cov.go(cs, Lg.St.cells(st), hs1) == True{} : Bool}) ->
  {Hp.Cov.go(cs, Lg.St.cells(R.Make.st(st, r, v)), hs2) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(R.Make.st(st, r, v))
      +hmc = K.bool.and_l(K.Mem(L, c), R.Live.sub(rest, L), hsubL)
      +hsr = K.bool.and_r(K.Mem(L, c), R.Live.sub(rest, L), hsubL)
      +hpc = K.bool.and_l(Hp.V.all.in(Hp.Ptrs(m, c), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      +hcr = K.bool.and_r(Hp.V.all.in(Hp.Ptrs(m, c), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      +h3 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs1, c)) && Hp.V.st.ok(m, c),
        Hp.Cov.go(rest, m, hs1), hgo)
      +hgor = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs1, c)) && Hp.V.st.ok(m, c),
        Hp.Cov.go(rest, m, hs1), hgo)
      +h2 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs1, c)), Hp.V.st.ok(m, c), h3)
      +hstok = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs1, c)), Hp.V.st.ok(m, c), h3)
      +hnb = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs1, c), h2)
      +hor = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs1, c), h2)
      +eg = pr.fresh_get_ne(st, r, v, c, pr.in_ne_fresh(x, st, L, c, hs, K.bool.or_l(K.Mem(L, c), Hp.V.img(x, m, c), hmc)))
      +eptrs = Equal.cong(Cr.Cir.Cell, List<&2, U32>, z => pr.cell_ptrs(z),
        Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg)
      +hnb2 = Equal.trans(Bool, Bool.not(Hp.Fl(m2, c, Mc.F.build())), Bool.not(Hp.Fl(m, c, Mc.F.build())), True{},
        Equal.cong(Cr.Cir.Cell, Bool, z => Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.build()), 0)),
          Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg), hnb)
      +hor2 = pr.or_elim(Hp.Fl(m, c, Mc.F.static()), K.Mem(hs1, c), {Hp.Fl(m2, c, Mc.F.static()) || K.Mem(hs2, c) == True{} : Bool}, hor,
        hfl => K.bool.or_l(Hp.Fl(m2, c, Mc.F.static()), K.Mem(hs2, c),
          Equal.trans(Bool, Hp.Fl(m2, c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), True{},
            Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0),
              Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg), hfl)),
        hm1 => K.bool.or_r(Hp.Fl(m2, c, Mc.F.static()), K.Mem(hs2, c), pr.mem_of_sub(hs1, hs2, c, hsubh, hm1)))
      +hstok2 = pr.or_elim(Bool.not(Hp.Fl(m, c, Mc.F.static())),
        Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c)))),
        {Hp.V.st.ok(m2, c) == True{} : Bool}, hstok,
        hns => K.bool.or_l(Bool.not(Hp.Fl(m2, c, Mc.F.static())),
          Hp.V.all.static(Hp.Ptrs(m2, c), m2) && (Bool.not(U32.is_zero(Hp.Tg(m2, c))) || Bool.not(U32.is_zero(Hp.Fv(m2, c)))),
          Equal.trans(Bool, Bool.not(Hp.Fl(m2, c, Mc.F.static())), Bool.not(Hp.Fl(m, c, Mc.F.static())), True{},
            Equal.cong(Cr.Cir.Cell, Bool, z => Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0)),
              Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg), hns)),
        hsp => (
          +hast = K.bool.and_l(Hp.V.all.static(Hp.Ptrs(m, c), m),
            Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))), hsp)
          +hnp = K.bool.and_r(Hp.V.all.static(Hp.Ptrs(m, c), m),
            Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))), hsp)
          +hast2 = Equal.trans(Bool, Hp.V.all.static(Hp.Ptrs(m2, c), m2), Hp.V.all.static(Hp.Ptrs(m, c), m2), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.static(z, m2), Hp.Ptrs(m2, c), Hp.Ptrs(m, c), eptrs),
            pr.fresh_all_static(Hp.Ptrs(m, c), x, st, L, r, v, hs, hpc, hast))
          +hnp2 = Equal.trans(Bool, Bool.not(U32.is_zero(Hp.Tg(m2, c))) || Bool.not(U32.is_zero(Hp.Fv(m2, c))),
            Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))), True{},
            Equal.cong(Cr.Cir.Cell, Bool, z => Bool.not(U32.is_zero(U32.and(Cr.Cir.Cell.get(0n, z), 63))) ||
              Bool.not(U32.is_zero(U32.shrn(Cr.Cir.Cell.get(0n, z), 13n))), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg), hnp)
          K.bool.or_r(Bool.not(Hp.Fl(m2, c, Mc.F.static())),
            Hp.V.all.static(Hp.Ptrs(m2, c), m2) && (Bool.not(U32.is_zero(Hp.Tg(m2, c))) || Bool.not(U32.is_zero(Hp.Fv(m2, c)))),
            K.bool.and_i(Hp.V.all.static(Hp.Ptrs(m2, c), m2),
              Bool.not(U32.is_zero(Hp.Tg(m2, c))) || Bool.not(U32.is_zero(Hp.Fv(m2, c))), hast2, hnp2))))
      K.bool.and_i(Bool.not(Hp.Fl(m2, c, Mc.F.build())) && (Hp.Fl(m2, c, Mc.F.static()) || K.Mem(hs2, c)) && Hp.V.st.ok(m2, c),
        Hp.Cov.go(rest, m2, hs2),
        K.bool.and_i(Bool.not(Hp.Fl(m2, c, Mc.F.build())) && (Hp.Fl(m2, c, Mc.F.static()) || K.Mem(hs2, c)), Hp.V.st.ok(m2, c),
          K.bool.and_i(Bool.not(Hp.Fl(m2, c, Mc.F.build())), Hp.Fl(m2, c, Mc.F.static()) || K.Mem(hs2, c), hnb2, hor2), hstok2),
        pr.fresh_cov_go(rest, x, st, L, r, v, hs1, hs2, hs, hsr, hcr, hsubh, hgor))

def pr.fresh_stat_go(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hs: {Hp.Room(x, st, L) == True{} : Bool}, +hsub: {R.Live.sub(cs, L) == True{} : Bool}) ->
  {Hp.V.stat(cs, Lg.St.cells(R.Make.st(st, r, v))) == Hp.V.stat(cs, Lg.St.cells(st)) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(R.Make.st(st, r, v))
      +hmc = K.bool.and_l(K.Mem(L, c), R.Live.sub(rest, L), hsub)
      +hsr = K.bool.and_r(K.Mem(L, c), R.Live.sub(rest, L), hsub)
      +eg = pr.fresh_get_ne(st, r, v, c, pr.in_ne_fresh(x, st, L, c, hs, K.bool.or_l(K.Mem(L, c), Hp.V.img(x, m, c), hmc)))
      +efl = Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0),
        Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg)
      %Equal.sym(Bool, Hp.Fl(m2, c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), efl) :
        {Nat.add(Bool.pick(Nat, _, 1n, 0n), Hp.V.stat(rest, m2)) == Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m)) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), z),
        Hp.V.stat(rest, m2), Hp.V.stat(rest, m), pr.fresh_stat_go(rest, x, st, L, r, v, hs, hsr))

def pr.fresh_own_n(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hroom2: {Hp.Room(x, R.Make.st(st, r, v), Con{R.Alloc.cell(st), L}) == True{} : Bool}) ->
  {Hp.V.own(x, R.Make.st(st, r, v), R.Alloc.cell(st)) == True{} : Bool}:
  +st2 = R.Make.st(st, r, v)
  +n = R.Alloc.cell(st)
  +hp = K.bool.and_l(Hp.Part(x, st2, Con{n, L}), Hp.Fix(x, st2), hroom2)
  pr.part_elim(Hp.V.free(st2), x, st2, Con{n, L}, {Hp.V.own(x, st2, n) == True{} : Bool}, hp,
    F => efree => hnd => hown => hlen =>
      K.bool.and_l(Hp.V.own(x, st2, n), Hp.V.all.own(List.append(&2, U32, L, F), x, st2), hown))

def pr.live_sub_app_i(xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>,
  +hx: {R.Live.sub(xs, zs) == True{} : Bool}, +hy: {R.Live.sub(ys, zs) == True{} : Bool}) ->
  {R.Live.sub(List.append(&2, U32, xs, ys), zs) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+a, +rest}:
      K.bool.and_i(K.Mem(zs, a), R.Live.sub(List.append(&2, U32, rest, ys), zs),
        K.bool.and_l(K.Mem(zs, a), R.Live.sub(rest, zs), hx),
        pr.live_sub_app_i(rest, ys, zs, K.bool.and_r(K.Mem(zs, a), R.Live.sub(rest, zs), hx), hy))

def pr.live_sub_to_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>,
  +h: {R.Live.sub(xs, ys) == True{} : Bool}) -> {R.Live.sub(xs, List.append(&2, U32, ys, zs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.bool.and_i(K.Mem(List.append(&2, U32, ys, zs), a), R.Live.sub(rest, List.append(&2, U32, ys, zs)),
        pr.mem_app_l(ys, zs, a, K.bool.and_l(K.Mem(ys, a), R.Live.sub(rest, ys), h)),
        pr.live_sub_to_app_l(rest, ys, zs, K.bool.and_r(K.Mem(ys, a), R.Live.sub(rest, ys), h)))

def pr.live_sub_to_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>,
  +h: {R.Live.sub(xs, zs) == True{} : Bool}) -> {R.Live.sub(xs, List.append(&2, U32, ys, zs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.bool.and_i(K.Mem(List.append(&2, U32, ys, zs), a), R.Live.sub(rest, List.append(&2, U32, ys, zs)),
        pr.mem_app_r(ys, zs, a, K.bool.and_l(K.Mem(zs, a), R.Live.sub(rest, zs), h)),
        pr.live_sub_to_app_r(rest, ys, zs, K.bool.and_r(K.Mem(zs, a), R.Live.sub(rest, zs), h)))


# =============================================================================
# Section 5: Proofs of h.node and h.arg
# =============================================================================

def pr.rts_cs_all_in(ps: List<&2, Hp.Rt>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Rts.cells(ps, st), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(R.Rts.cs(ps), x, st, L) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, _, _}, +rest}:
      +hinc = pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.Rts.cells(rest, st), x, st, L, hin)
      +hinr = pr.all_in_app_r(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.Rts.cells(rest, st), x, st, L, hin)
      +hmem = pr.vcells_head_mem(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, pr.next_pos(x, st, hfix))
      K.bool.and_i(Hp.V.in(x, st, L, c), Hp.V.all.in(R.Rts.cs(rest), x, st, L),
        pr.all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L, c, hinc, hmem),
        pr.rts_cs_all_in(rest, x, st, L, hfix, hinr))

def pr.cnt_go_node(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +ps: List<&2, Hp.Rt>, +rs: List<&2, Hp.Rt>,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hsub: {R.Live.sub(cs, L) == True{} : Bool},
  +hcnt: {Hp.Cnt.go(cs, Lg.St.cells(st), L, List.append(&2, Hp.Rt, ps, rs)) == True{} : Bool},
  +eptrs: {R.Rts.cs(ps) == Hp.Ptrs(Lg.St.cells(R.Make.st(st, r, v)), R.Alloc.cell(st)) : List<&2, U32>},
  +t: Bk.Term) ->
  {Hp.Cnt.go(cs, Lg.St.cells(R.Make.st(st, r, v)), Con{R.Alloc.cell(st), L}, Con{Hp.Rt{R.Alloc.cell(st), 0n, t}, rs}) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      +st2 = R.Make.st(st, r, v)
      +n = R.Alloc.cell(st)
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +rs1 = List.append(&2, Hp.Rt, ps, rs)
      +rs2 = {Con{Hp.Rt{n, 0n, t}, rs} : List<&2, Hp.Rt>}
      +hmq = K.bool.and_l(K.Mem(L, q), R.Live.sub(rest, L), hsub)
      +hsr = K.bool.and_r(K.Mem(L, q), R.Live.sub(rest, L), hsub)
      +hq = K.bool.and_l(Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs1, q))),
        Hp.Cnt.go(rest, m, L, rs1), hcnt)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs1, q))),
        Hp.Cnt.go(rest, m, L, rs1), hcnt)
      +hne = pr.in_ne_fresh(x, st, L, q, hs, K.bool.or_l(K.Mem(L, q), Hp.V.img(x, m, q), hmq))
      +eg = pr.fresh_get_ne(st, r, v, q, hne)
      +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, q), Cr.Cir.Cells.get(m, q), eg)
      +ecnt = Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_lt(U32.and(Cr.Cir.Cell.get(0n, z), 63), 25) &&
        Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0)) &&
        Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.build()), 0)),
        Cr.Cir.Cells.get(m2, q), Cr.Cir.Cells.get(m, q), eg)
      +eref = pr.fresh_refs_go(L, x, st, L, r, v, q, hs, pr.live_sub_refl(L))
      +eocc = Equal.trans(Nat, Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.V.occ(R.Rts.cs(ps), q), Hp.Rt.count(ps, q),
        Equal.cong(List<&2, U32>, Nat, z => Hp.V.occ(z, q), Hp.Ptrs(m2, n), R.Rts.cs(ps), Equal.sym(List<&2, U32>, R.Rts.cs(ps), Hp.Ptrs(m2, n), eptrs)),
        Equal.sym(Nat, Hp.Rt.count(ps, q), Hp.V.occ(R.Rts.cs(ps), q), pr.rt_count_eq_occ(ps, q)))
      +ert2 = Equal.cong(Bool, Nat, z => Nat.add(Bool.pick(Nat, z, 1n, 0n), Hp.Rt.count(rs, q)), U32.is_eq(n, q), False{}, hne)
      +edelta = Equal.trans(Nat, Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.Rt.count(rs2, q)),
        Nat.add(Hp.Rt.count(ps, q), Hp.Rt.count(rs, q)), Hp.Rt.count(rs1, q),
        Equal.trans(Nat, Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.Rt.count(rs2, q)),
          Nat.add(Hp.Rt.count(ps, q), Hp.Rt.count(rs2, q)), Nat.add(Hp.Rt.count(ps, q), Hp.Rt.count(rs, q)),
          Equal.cong(Nat, Nat, z => Nat.add(z, Hp.Rt.count(rs2, q)), Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.Rt.count(ps, q), eocc),
          Equal.cong(Nat, Nat, z => Nat.add(Hp.Rt.count(ps, q), z), Hp.Rt.count(rs2, q), Hp.Rt.count(rs, q), ert2)),
        Equal.sym(Nat, Hp.Rt.count(rs1, q), Nat.add(Hp.Rt.count(ps, q), Hp.Rt.count(rs, q)), pr.rt_count_app(ps, rs, q)))
      +esum = Equal.trans(Nat, Nat.add(Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.V.refs(L, m2, q)), Hp.Rt.count(rs2, q)),
        Nat.add(Hp.V.refs(L, m2, q), Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.Rt.count(rs2, q))),
        Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs1, q)),
        Equal.trans(Nat, Nat.add(Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.V.refs(L, m2, q)), Hp.Rt.count(rs2, q)),
          Nat.add(Nat.add(Hp.V.refs(L, m2, q), Hp.V.occ(Hp.Ptrs(m2, n), q)), Hp.Rt.count(rs2, q)),
          Nat.add(Hp.V.refs(L, m2, q), Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.Rt.count(rs2, q))),
          Equal.cong(Nat, Nat, z => Nat.add(z, Hp.Rt.count(rs2, q)),
            Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.V.refs(L, m2, q)),
            Nat.add(Hp.V.refs(L, m2, q), Hp.V.occ(Hp.Ptrs(m2, n), q)),
            pr.nat_add_comm(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.V.refs(L, m2, q))),
          pr.nat_add_assoc(Hp.V.refs(L, m2, q), Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.Rt.count(rs2, q))),
        Equal.trans(Nat, Nat.add(Hp.V.refs(L, m2, q), Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.Rt.count(rs2, q))),
          Nat.add(Hp.V.refs(L, m, q), Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.Rt.count(rs2, q))),
          Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs1, q)),
          Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.Rt.count(rs2, q))),
            Hp.V.refs(L, m2, q), Hp.V.refs(L, m, q), eref),
          Equal.cong(Nat, Nat, z => Nat.add(Hp.V.refs(L, m, q), z),
            Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.Rt.count(rs2, q)), Hp.Rt.count(rs1, q), edelta)))
      +hq2 = Equal.trans(Bool,
        Bool.not(Hp.V.counted(m2, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, q)), Nat.add(Hp.V.refs(Con{n, L}, m2, q), Hp.Rt.count(rs2, q))),
        Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs1, q))),
        True{},
        (
          %Equal.sym(Bool, Hp.V.counted(m2, q), Hp.V.counted(m, q), ecnt) :
            {Bool.or(Bool.not(_), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, q)), Nat.add(Hp.V.refs(Con{n, L}, m2, q), Hp.Rt.count(rs2, q)))) ==
              Bool.or(Bool.not(Hp.V.counted(m, q)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs1, q)))) : Bool}
          %Equal.sym(U32, Hp.Fd(1n, m2, q), Hp.Fd(1n, m, q), ef1) :
            {Bool.or(Bool.not(Hp.V.counted(m, q)), Nat.is_eq(U32.to_nat(_), Nat.add(Hp.V.refs(Con{n, L}, m2, q), Hp.Rt.count(rs2, q)))) ==
              Bool.or(Bool.not(Hp.V.counted(m, q)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs1, q)))) : Bool}
          Equal.cong(Nat, Bool, z => Bool.or(Bool.not(Hp.V.counted(m, q)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), z)),
            Nat.add(Hp.V.refs(Con{n, L}, m2, q), Hp.Rt.count(rs2, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs1, q)), esum)),
        hq)
      K.bool.and_i(Bool.not(Hp.V.counted(m2, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, q)), Nat.add(Hp.V.refs(Con{n, L}, m2, q), Hp.Rt.count(rs2, q))),
        Hp.Cnt.go(rest, m2, Con{n, L}, rs2), hq2,
        pr.cnt_go_node(rest, x, st, L, r, v, ps, rs, hs, hsr, hr, eptrs, t))

def pr.h_node_cnt(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +ps: List<&2, Hp.Rt>, +rs: List<&2, Hp.Rt>,
  +r: Nat, +v: Cr.Cir.Cell, +t: Bk.Term,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hcnt: {Hp.Cnt(Lg.St.cells(st), L, List.append(&2, Hp.Rt, ps, rs)) == True{} : Bool},
  +hclo: {Hp.Clo(x, st, L) == True{} : Bool},
  +hv1: {Cr.Cir.Cell.get(1n, v) == 1 : U32},
  +eptrs: {R.Rts.cs(ps) == Hp.Ptrs(Lg.St.cells(R.Make.st(st, r, v)), R.Alloc.cell(st)) : List<&2, U32>},
  +hin_pcs: {Hp.V.all.in(R.Rts.cs(ps), x, st, L) == True{} : Bool},
  +hin_rs: {Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L) == True{} : Bool}) ->
  {Hp.Cnt(Lg.St.cells(R.Make.st(st, r, v)), Con{R.Alloc.cell(st), L}, Con{Hp.Rt{R.Alloc.cell(st), 0n, t}, rs}) == True{} : Bool}:
  +st2 = R.Make.st(st, r, v)
  +n = R.Alloc.cell(st)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +ef1n = Equal.trans(U32, Hp.Fd(1n, m2, n), Cr.Cir.Cell.get(1n, v), 1,
    Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, n), v, pr.fresh_get_self(st, r, v)), hv1)
  +eoccn = Equal.trans(Nat, Hp.V.occ(Hp.Ptrs(m2, n), n), Hp.V.occ(R.Rts.cs(ps), n), 0n,
    Equal.cong(List<&2, U32>, Nat, z => Hp.V.occ(z, n), Hp.Ptrs(m2, n), R.Rts.cs(ps), Equal.sym(List<&2, U32>, R.Rts.cs(ps), Hp.Ptrs(m2, n), eptrs)),
    pr.occ_zero_of_not_mem(R.Rts.cs(ps), n, pr.all_in_not_mem_fresh(R.Rts.cs(ps), x, st, L, hroom, hin_pcs)))
  +erefn = Equal.trans(Nat, Hp.V.refs(L, m2, n), Hp.V.refs(L, m, n), 0n,
    pr.fresh_refs_go(L, x, st, L, r, v, n, hroom, pr.live_sub_refl(L)), pr.fresh_refs_zero(L, x, st, L, hroom, hclo))
  +ertn = Equal.trans(Nat, Hp.Rt.count(Con{Hp.Rt{n, 0n, t}, rs}, n),
    Nat.add(Bool.pick(Nat, U32.is_eq(n, n), 1n, 0n), 0n), 1n,
    Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, U32.is_eq(n, n), 1n, 0n), z),
      Hp.Rt.count(rs, n), 0n, pr.fresh_rt_count_zero(rs, x, st, L, hroom, hfix, hin_rs)),
    Equal.cong(Bool, Nat, z => Nat.add(Bool.pick(Nat, z, 1n, 0n), 0n), U32.is_eq(n, n), True{}, pr.u32_eq_refl(n)))
  +ecnt_n = K.bool.or_r(Bool.not(Hp.V.counted(m2, n)),
    Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, n)), Nat.add(Hp.V.refs(Con{n, L}, m2, n), Hp.Rt.count(Con{Hp.Rt{n, 0n, t}, rs}, n))),
    (
      %Equal.sym(U32, Hp.Fd(1n, m2, n), 1, ef1n) :
        {Nat.is_eq(U32.to_nat(_), Nat.add(Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), n), Hp.V.refs(L, m2, n)), Hp.Rt.count(Con{Hp.Rt{n, 0n, t}, rs}, n))) == True{} : Bool}
      %Equal.sym(Nat, Hp.V.occ(Hp.Ptrs(m2, n), n), 0n, eoccn) :
        {Nat.is_eq(1n, Nat.add(Nat.add(_, Hp.V.refs(L, m2, n)), Hp.Rt.count(Con{Hp.Rt{n, 0n, t}, rs}, n))) == True{} : Bool}
      %Equal.sym(Nat, Hp.V.refs(L, m2, n), 0n, erefn) :
        {Nat.is_eq(1n, Nat.add(_, Hp.Rt.count(Con{Hp.Rt{n, 0n, t}, rs}, n))) == True{} : Bool}
      %Equal.sym(Nat, Hp.Rt.count(Con{Hp.Rt{n, 0n, t}, rs}, n), 1n, ertn) :
        {Nat.is_eq(1n, _) == True{} : Bool}
      {==}))
  K.bool.and_i(
    Bool.not(Hp.V.counted(m2, n)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, n)), Nat.add(Hp.V.refs(Con{n, L}, m2, n), Hp.Rt.count(Con{Hp.Rt{n, 0n, t}, rs}, n))),
    Hp.Cnt.go(L, m2, Con{n, L}, Con{Hp.Rt{n, 0n, t}, rs}), ecnt_n,
    pr.cnt_go_node(L, x, st, L, r, v, ps, rs, hroom, pr.live_sub_refl(L), hcnt, eptrs, t))

def pr.h_node_evn(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +ps: List<&2, Hp.Rt>,
  +r: Nat, +v: Cr.Cir.Cell, +t: Bk.Term,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hfix2: {Hp.Fix(x, R.Make.st(st, r, v)) == True{} : Bool},
  +hheldn: {Hp.V.held.at(x, R.Make.st(st, r, v), R.Alloc.cell(st), 0n, t) == True{} : Bool},
  +eptrs: {R.Rts.cs(ps) == Hp.Ptrs(Lg.St.cells(R.Make.st(st, r, v)), R.Alloc.cell(st)) : List<&2, U32>},
  +hrts_ps: {Hp.Rts(ps, x, st) == True{} : Bool},
  +hin_ps: {Hp.V.all.in(Hp.Rts.cells(ps, st), x, st, L) == True{} : Bool}) ->
  {Hp.V.cells(U32.to_nat(Lg.St.next(R.Make.st(st, r, v))), Lg.St.cells(R.Make.st(st, r, v)), R.Alloc.cell(st)) ==
    Con{R.Alloc.cell(st), Hp.Rts.cells(ps, st)} : List<&2, U32>}:
  +st2 = R.Make.st(st, r, v)
  +n = R.Alloc.cell(st)
  +m2 = Lg.St.cells(st2)
  pr.nat_pos_elim(U32.to_nat(Lg.St.next(st2)),
    {Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, n) == Con{n, Hp.Rts.cells(ps, st)} : List<&2, U32>},
    pr.next_pos(x, st2, hfix2),
    f2 => en2 => (
      +hvisn = K.bool.and_l(Hp.V.is(Hp.V.at(x, st2, n, 0n), t), Hp.V.rc(U32.to_nat(Lg.St.next(st2)), m2, n, 0n), hheldn)
      pr.vis_elim(Hp.V.at(x, st2, n, 0n), t,
        {Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, n) == Con{n, Hp.Rts.cells(ps, st)} : List<&2, U32>}, hvisn,
        etmn => (
          +etmn1 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f2, x, m2, n, 0n), Hp.V.at(x, st2, n, 0n), Some{t},
            Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m2, n, 0n), 1n+f2, U32.to_nat(Lg.St.next(st2)),
              Equal.sym(Nat, U32.to_nat(Lg.St.next(st2)), 1n+f2, en2)), etmn)
          +e1 = pr.vcells_of_node(f2, x, st2, n, 0n, t, en2, etmn1)
          +e2 = Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{n, Hp.V.cells.ptrs(z, st2)}, Hp.Ptrs(m2, n), R.Rts.cs(ps),
            Equal.sym(List<&2, U32>, R.Rts.cs(ps), Hp.Ptrs(m2, n), eptrs))
          +e3 = Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{n, z}, Hp.V.cells.ptrs(R.Rts.cs(ps), st2), Hp.Rts.cells(ps, st2),
            Equal.sym(List<&2, U32>, Hp.Rts.cells(ps, st2), Hp.V.cells.ptrs(R.Rts.cs(ps), st2), pr.rts_cells_eq_ptrs(ps, st2)))
          +e4 = Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{n, z}, Hp.Rts.cells(ps, st2), Hp.Rts.cells(ps, st),
            pr.fresh_rts_cells(ps, x, st, L, r, v, hroom, hrts_ps, hin_ps))
          Equal.trans(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, n), Con{n, Hp.Rts.cells(ps, st2)}, Con{n, Hp.Rts.cells(ps, st)},
            Equal.trans(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, n), Con{n, Hp.V.cells.ptrs(R.Rts.cs(ps), st2)}, Con{n, Hp.Rts.cells(ps, st2)},
              Equal.trans(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, n), Con{n, Hp.V.cells.ptrs(Hp.Ptrs(m2, n), st2)}, Con{n, Hp.V.cells.ptrs(R.Rts.cs(ps), st2)}, e1, e2), e3), e4)))))

def pr.h_node_cov(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +ps: List<&2, Hp.Rt>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +r: Nat, +v: Cr.Cir.Cell, +t: Bk.Term,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hclo: {Hp.Clo(x, st, L) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, List.append(&2, Hp.Rt, ps, rs), fs, chs)) == True{} : Bool},
  +hin_held: {Hp.V.all.in(Hp.V.held(st, List.append(&2, Hp.Rt, ps, rs), fs, chs), x, st, L) == True{} : Bool},
  +hstat: {Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n) == True{} : Bool},
  +hnsn: {Hp.Fl(Lg.St.cells(R.Make.st(st, r, v)), R.Alloc.cell(st), Mc.F.static()) == False{} : Bool},
  +hnbn: {Bool.not(Hp.Fl(Lg.St.cells(R.Make.st(st, r, v)), R.Alloc.cell(st), Mc.F.build())) == True{} : Bool},
  +evn: {Hp.V.cells(U32.to_nat(Lg.St.next(R.Make.st(st, r, v))), Lg.St.cells(R.Make.st(st, r, v)), R.Alloc.cell(st)) ==
    Con{R.Alloc.cell(st), Hp.Rts.cells(ps, st)} : List<&2, U32>},
  +erc_rs: {Hp.Rts.cells(rs, R.Make.st(st, r, v)) == Hp.Rts.cells(rs, st) : List<&2, U32>},
  +efrc2: {Hp.Frs.cells(fs, R.Make.st(st, r, v), Lg.St.reg(R.Make.st(st, r, v), Mc.R.sp())) == Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())) : List<&2, U32>},
  +echc2: {Hp.Chs.cells(chs, R.Make.st(st, r, v)) == Hp.Chs.cells(chs, st) : List<&2, U32>}) ->
  {Hp.Cov(x, R.Make.st(st, r, v), Con{R.Alloc.cell(st), L}, Con{Hp.Rt{R.Alloc.cell(st), 0n, t}, rs}, fs, chs) == True{} : Bool}:
  +st2 = R.Make.st(st, r, v)
  +n = R.Alloc.cell(st)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  +held1 = Hp.V.held(st, List.append(&2, Hp.Rt, ps, rs), fs, chs)
  +held2 = Hp.V.held(st2, Con{Hp.Rt{n, 0n, t}, rs}, fs, chs)
  +erc2 = Equal.trans(List<&2, U32>, Hp.Rts.cells(Con{Hp.Rt{n, 0n, t}, rs}, st2),
    Con{n, List.append(&2, U32, Hp.Rts.cells(ps, st), Hp.Rts.cells(rs, st))},
    Con{n, Hp.Rts.cells(List.append(&2, Hp.Rt, ps, rs), st)},
    (
      %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, n), Con{n, Hp.Rts.cells(ps, st)}, evn) :
        {List.append(&2, U32, _, Hp.Rts.cells(rs, st2)) == Con{n, List.append(&2, U32, Hp.Rts.cells(ps, st), Hp.Rts.cells(rs, st))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{n, List.append(&2, U32, Hp.Rts.cells(ps, st), z)},
        Hp.Rts.cells(rs, st2), Hp.Rts.cells(rs, st), erc_rs)),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{n, z},
      List.append(&2, U32, Hp.Rts.cells(ps, st), Hp.Rts.cells(rs, st)), Hp.Rts.cells(List.append(&2, Hp.Rt, ps, rs), st),
      Equal.sym(List<&2, U32>, Hp.Rts.cells(List.append(&2, Hp.Rt, ps, rs), st),
        List.append(&2, U32, Hp.Rts.cells(ps, st), Hp.Rts.cells(rs, st)), pr.rts_cells_app(ps, rs, st))))
  +eheld = {(
    %Equal.sym(List<&2, U32>, Hp.Rts.cells(Con{Hp.Rt{n, 0n, t}, rs}, st2), Con{n, Hp.Rts.cells(List.append(&2, Hp.Rt, ps, rs), st)}, erc2) :
      {List.append(&2, U32, _, List.append(&2, U32, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Chs.cells(chs, st2))) == Con{n, held1} : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), efrc2) :
      {Con{n, List.append(&2, U32, Hp.Rts.cells(List.append(&2, Hp.Rt, ps, rs), st), List.append(&2, U32, _, Hp.Chs.cells(chs, st2)))} == Con{n, held1} : List<&2, U32>}
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{n, List.append(&2, U32, Hp.Rts.cells(List.append(&2, Hp.Rt, ps, rs), st),
      List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), z))}, Hp.Chs.cells(chs, st2), Hp.Chs.cells(chs, st), echc2)) : {held2 == Con{n, held1} : List<&2, U32>}}
  +hgo_n = K.bool.and_i(Bool.not(Hp.Fl(m2, n, Mc.F.build())) && (Hp.Fl(m2, n, Mc.F.static()) || K.Mem(held2, n)), Hp.V.st.ok(m2, n),
    K.bool.and_i(Bool.not(Hp.Fl(m2, n, Mc.F.build())), Hp.Fl(m2, n, Mc.F.static()) || K.Mem(held2, n), hnbn,
      K.bool.or_r(Hp.Fl(m2, n, Mc.F.static()), K.Mem(held2, n),
        Equal.trans(Bool, K.Mem(held2, n), K.Mem(Con{n, held1}, n), True{},
          Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, n), held2, Con{n, held1}, eheld), pr.mem_con_self(n, held1)))),
    K.bool.or_l(Bool.not(Hp.Fl(m2, n, Mc.F.static())),
      Hp.V.all.static(Hp.Ptrs(m2, n), m2) && (Bool.not(U32.is_zero(Hp.Tg(m2, n))) || Bool.not(U32.is_zero(Hp.Fv(m2, n)))),
      Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m2, n, Mc.F.static()), False{}, hnsn)))
  +hsubh = Equal.trans(Bool, R.Live.sub(held1, held2), R.Live.sub(held1, Con{n, held1}), True{},
    Equal.cong(List<&2, U32>, Bool, z => R.Live.sub(held1, z), held2, Con{n, held1}, eheld),
    pr.live_sub_con(held1, n, held1, pr.live_sub_refl(held1)))
  +hgo2 = K.bool.and_i(Bool.not(Hp.Fl(m2, n, Mc.F.build())) && (Hp.Fl(m2, n, Mc.F.static()) || K.Mem(held2, n)) && Hp.V.st.ok(m2, n),
    Hp.Cov.go(L, m2, held2), hgo_n,
    pr.fresh_cov_go(L, x, st, L, r, v, held1, held2, hroom, pr.live_sub_refl(L), hclo, hsubh, hgo))
  +hin2 = Equal.trans(Bool, Hp.V.all.in(held2, x, st2, Con{n, L}), Hp.V.all.in(Con{n, held1}, x, st2, Con{n, L}), True{},
    Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st2, Con{n, L}), held2, Con{n, held1}, eheld),
    K.bool.and_i(Hp.V.in(x, st2, Con{n, L}, n), Hp.V.all.in(held1, x, st2, Con{n, L}),
      K.bool.or_l(K.Mem(Con{n, L}, n), Hp.V.img(x, m2, n), pr.mem_con_self(n, L)),
      pr.fresh_all_in_mono(held1, x, st, L, r, v, hroom, hin_held)))
  +estat = Equal.trans(Nat, Hp.V.stat(Con{n, L}, m2), Hp.V.stat(L, m2), Hp.V.stat(L, m),
    Equal.cong(Bool, Nat, z => Nat.add(Bool.pick(Nat, z, 1n, 0n), Hp.V.stat(L, m2)), Hp.Fl(m2, n, Mc.F.static()), False{}, hnsn),
    pr.fresh_stat_go(L, x, st, L, r, v, hroom, pr.live_sub_refl(L)))
  +hstat2 = Equal.trans(Bool, Nat.is_le(Hp.V.stat(Con{n, L}, m2), 6144n), Nat.is_le(Hp.V.stat(L, m), 6144n), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(z, 6144n), Hp.V.stat(Con{n, L}, m2), Hp.V.stat(L, m), estat), hstat)
  pr.mk_cov(x, st2, Con{n, L}, Con{Hp.Rt{n, 0n, t}, rs}, fs, chs, hgo2, hin2, hstat2)

def R.h.node(x, st, L, rs, fs, chs, r, v, ps, t, hs, hr, hn, hc):
  +st2 = R.Make.st(st, r, v)
  +n = R.Alloc.cell(st)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  +hrlt = K.bool.and_l(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.sp())), hr)
  +hc12 = K.bool.and_l(U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) && Hp.V.counted(Cr.Cir.Cells.set(m, n, v), n), R.Node.ok(x, st2, n, ps, t), hc)
  +hv1 = pr.u32_eq_ok(Cr.Cir.Cell.get(1n, v), 1, K.bool.and_l(U32.is_eq(Cr.Cir.Cell.get(1n, v), 1), Hp.V.counted(Cr.Cir.Cells.set(m, n, v), n), hc12))
  +hcntv = K.bool.and_r(U32.is_eq(Cr.Cir.Cell.get(1n, v), 1), Hp.V.counted(Cr.Cir.Cells.set(m, n, v), n), hc12)
  +hnode = K.bool.and_r(U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) && Hp.V.counted(Cr.Cir.Cells.set(m, n, v), n), R.Node.ok(x, st2, n, ps, t), hc)
  +hheldn = K.bool.and_l(Hp.V.held.at(x, st2, n, 0n, t), R.Cells.is_eq(R.Rts.cs(ps), Hp.Ptrs(m2, n)), hnode)
  +eptrs = pr.cells_is_eq_ok(R.Rts.cs(ps), Hp.Ptrs(m2, n),
    K.bool.and_r(Hp.V.held.at(x, st2, n, 0n, t), R.Cells.is_eq(R.Rts.cs(ps), Hp.Ptrs(m2, n)), hnode))
  +hcntn2 = Equal.trans(Bool, Hp.V.counted(m2, n), Hp.V.counted(Cr.Cir.Cells.set(m, n, v), n), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.V.counted(z, n), m2, Cr.Cir.Cells.set(m, n, v), pr.put_alloc_cells(st, r, v)), hcntv)
  +hnsn = K.bool.not_t(Hp.Fl(m2, n, Mc.F.static()),
    K.bool.and_r(U32.is_lt(Hp.Tg(m2, n), 25), Bool.not(Hp.Fl(m2, n, Mc.F.static())),
      K.bool.and_l(U32.is_lt(Hp.Tg(m2, n), 25) && Bool.not(Hp.Fl(m2, n, Mc.F.static())), Bool.not(Hp.Fl(m2, n, Mc.F.build())), hcntn2)))
  +hnbn = K.bool.and_r(U32.is_lt(Hp.Tg(m2, n), 25) && Bool.not(Hp.Fl(m2, n, Mc.F.static())), Bool.not(Hp.Fl(m2, n, Mc.F.build())), hcntn2)
  pr.h_elim(x, st, L, List.append(&2, Hp.Rt, ps, rs), fs, chs,
    {Hp.H(x, st2, Con{n, L}, Con{Hp.Rt{n, 0n, t}, rs}, fs, chs) == True{} : Bool}, hs,
    hroom => hcnt => hclo => hrts => hfrs => hchs => hcov =>
      pr.cov_elim(x, st, L, List.append(&2, Hp.Rt, ps, rs), fs, chs,
        {Hp.H(x, st2, Con{n, L}, Con{Hp.Rt{n, 0n, t}, rs}, fs, chs) == True{} : Bool}, hcov,
        hgo => hin_held => hstat => (
          +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
          +hroom2 = pr.fresh_room(x, st, L, r, v, hroom, hrlt, hn)
          +hfix2 = K.bool.and_r(Hp.Part(x, st2, Con{n, L}), Hp.Fix(x, st2), hroom2)
          +hin_rts_all = pr.all_in_app_l(Hp.Rts.cells(List.append(&2, Hp.Rt, ps, rs), st),
            List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)), x, st, L, hin_held)
          +hin_fc = pr.all_in_app_r(Hp.Rts.cells(List.append(&2, Hp.Rt, ps, rs), st),
            List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)), x, st, L, hin_held)
          +hin_frs = pr.all_in_app_l(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st), x, st, L, hin_fc)
          +hin_chs = pr.all_in_app_r(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st), x, st, L, hin_fc)
          +hin_ps_rs = Equal.trans(Bool, Hp.V.all.in(List.append(&2, U32, Hp.Rts.cells(ps, st), Hp.Rts.cells(rs, st)), x, st, L),
            Hp.V.all.in(Hp.Rts.cells(List.append(&2, Hp.Rt, ps, rs), st), x, st, L), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st, L),
              List.append(&2, U32, Hp.Rts.cells(ps, st), Hp.Rts.cells(rs, st)),
              Hp.Rts.cells(List.append(&2, Hp.Rt, ps, rs), st),
              Equal.sym(List<&2, U32>, Hp.Rts.cells(List.append(&2, Hp.Rt, ps, rs), st),
                List.append(&2, U32, Hp.Rts.cells(ps, st), Hp.Rts.cells(rs, st)), pr.rts_cells_app(ps, rs, st))), hin_rts_all)
          +hin_ps = pr.all_in_app_l(Hp.Rts.cells(ps, st), Hp.Rts.cells(rs, st), x, st, L, hin_ps_rs)
          +hin_rs = pr.all_in_app_r(Hp.Rts.cells(ps, st), Hp.Rts.cells(rs, st), x, st, L, hin_ps_rs)
          +hin_pcs = pr.rts_cs_all_in(ps, x, st, L, hfix, hin_ps)
          +hcnt2 = pr.h_node_cnt(x, st, L, ps, rs, r, v, t, hroom, hcnt, hclo, hv1, eptrs, hin_pcs, hin_rs)
          +hclo_n = Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(m2, n), x, st2, Con{n, L}), Hp.V.all.in(R.Rts.cs(ps), x, st2, Con{n, L}), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st2, Con{n, L}), Hp.Ptrs(m2, n), R.Rts.cs(ps),
              Equal.sym(List<&2, U32>, R.Rts.cs(ps), Hp.Ptrs(m2, n), eptrs)),
            pr.fresh_all_in_mono(R.Rts.cs(ps), x, st, L, r, v, hroom, hin_pcs))
          +hclo2 = K.bool.and_i(Hp.V.all.in(Hp.Ptrs(m2, n), x, st2, Con{n, L}), Hp.Clo.go(L, x, st2, Con{n, L}),
            hclo_n, pr.fresh_clo_go(L, x, st, L, r, v, hroom, pr.live_sub_refl(L), hclo))
          +hrts_ps = pr.rts_app_l(ps, rs, x, st, hrts)
          +hrts_rs = pr.rts_app_r(ps, rs, x, st, hrts)
          +hrts_n = K.bool.and_i((Hp.V.own(x, st2, n) || Hp.V.img(x, m2, n)) && Lg.St.is_cell(st2, n), Hp.V.held.at(x, st2, n, 0n, t),
            K.bool.and_i(Hp.V.own(x, st2, n) || Hp.V.img(x, m2, n), Lg.St.is_cell(st2, n),
              K.bool.or_l(Hp.V.own(x, st2, n), Hp.V.img(x, m2, n), pr.fresh_own_n(x, st, L, r, v, hroom2)),
              pr.make_is_cell_self(x, st, L, r, v, hroom, hrlt)), hheldn)
          +hrts2 = K.bool.and_i((Hp.V.own(x, st2, n) || Hp.V.img(x, m2, n)) && Lg.St.is_cell(st2, n) && Hp.V.held.at(x, st2, n, 0n, t),
            Hp.Rts(rs, x, st2), hrts_n, pr.fresh_rts(rs, x, st, L, r, v, hroom, hrts_rs, hin_rs))
          +esp = pr.make_sp_reg(x, st, L, r, v, hroom, hr)
          +hfrs_go = K.bool.and_l(Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), hfrs)
          +hfrs_nd = K.bool.and_r(Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), hfrs)
          +hfrs_go2 = Equal.trans(Bool, Hp.Frs.go(fs, x, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.go(fs, x, st2, Lg.St.reg(st, Mc.R.sp())), True{},
            Equal.cong(U32, Bool, z => Hp.Frs.go(fs, x, st2, z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
            pr.fresh_frs_go(fs, x, st, L, r, v, Lg.St.reg(st, Mc.R.sp()), Hp.V.held(st, List.append(&2, Hp.Rt, ps, rs), fs, chs), hroom, hgo, hfrs_go, hin_frs))
          +hfrs_nd2 = Equal.trans(Bool, Hp.V.nodup(Hp.Frs.nodes(fs, m2, Lg.St.reg(st2, Mc.R.sp()))),
            Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z),
              Hp.Frs.nodes(fs, m2, Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp())),
              Equal.trans(List<&2, U32>, Hp.Frs.nodes(fs, m2, Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.nodes(fs, m2, Lg.St.reg(st, Mc.R.sp())),
                Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp())),
                Equal.cong(U32, List<&2, U32>, z => Hp.Frs.nodes(fs, m2, z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
                pr.fresh_frs_nodes(fs, x, st, L, r, v, Lg.St.reg(st, Mc.R.sp()), hroom, hin_frs))), hfrs_nd)
          +hfrs2 = K.bool.and_i(Hp.Frs.go(fs, x, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m2, Lg.St.reg(st2, Mc.R.sp()))), hfrs_go2, hfrs_nd2)
          +hchs_all = K.bool.and_l(Hp.Chs.all(chs, x, st), Hp.V.nodup(Hp.Chs.nodes(chs, m)), hchs)
          +hchs_nd = K.bool.and_r(Hp.Chs.all(chs, x, st), Hp.V.nodup(Hp.Chs.nodes(chs, m)), hchs)
          +hchs2 = K.bool.and_i(Hp.Chs.all(chs, x, st2), Hp.V.nodup(Hp.Chs.nodes(chs, m2)),
            pr.fresh_chs_all(chs, x, st, L, r, v, Hp.V.held(st, List.append(&2, Hp.Rt, ps, rs), fs, chs), hroom, hgo, hchs_all, hin_chs),
            Equal.trans(Bool, Hp.V.nodup(Hp.Chs.nodes(chs, m2)), Hp.V.nodup(Hp.Chs.nodes(chs, m)), True{},
              Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z), Hp.Chs.nodes(chs, m2), Hp.Chs.nodes(chs, m),
                pr.fresh_chs_nodes(chs, x, st, L, r, v, hroom, hin_chs)), hchs_nd))
          +evn = pr.h_node_evn(x, st, L, ps, r, v, t, hroom, hfix2, hheldn, eptrs, hrts_ps, hin_ps)
          +erc_rs = pr.fresh_rts_cells(rs, x, st, L, r, v, hroom, hrts_rs, hin_rs)
          +efrc2 = Equal.trans(List<&2, U32>, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())),
            Hp.Frs.cells(fs, st2, Lg.St.reg(st, Mc.R.sp())), Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())),
            Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(fs, st2, z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
            pr.fresh_frs_cells(fs, x, st, L, r, v, Lg.St.reg(st, Mc.R.sp()), Hp.V.held(st, List.append(&2, Hp.Rt, ps, rs), fs, chs), hroom, hgo, hfrs_go, hin_frs))
          +echc2 = pr.fresh_chs_cells(chs, x, st, L, r, v, Hp.V.held(st, List.append(&2, Hp.Rt, ps, rs), fs, chs), hroom, hgo, hchs_all, hin_chs)
          +hcov2 = pr.h_node_cov(x, st, L, ps, rs, fs, chs, r, v, t, hroom, hclo, hgo, hin_held, hstat, hnsn, hnbn, evn, erc_rs, efrc2, echc2)
          pr.mk_h(x, st2, Con{n, L}, Con{Hp.Rt{n, 0n, t}, rs}, fs, chs, hroom2, hcnt2, hclo2, hrts2, hfrs2, hchs2, hcov2))))

def pr.cnt_go_arg(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +c: U32, +t: Bk.Term, +rs: List<&2, Hp.Rt>,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hsub: {R.Live.sub(cs, L) == True{} : Bool},
  +hcnt: {Hp.Cnt.go(cs, Lg.St.cells(st), L, Con{Hp.Rt{c, 0n, t}, rs}) == True{} : Bool},
  +eptrs: {Hp.Ptrs(Lg.St.cells(R.Make.st(st, r, v)), R.Alloc.cell(st)) == [c] : List<&2, U32>}) ->
  {Hp.Cnt.go(cs, Lg.St.cells(R.Make.st(st, r, v)), Con{R.Alloc.cell(st), L}, rs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      +st2 = R.Make.st(st, r, v)
      +n = R.Alloc.cell(st)
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +rs1 = {Con{Hp.Rt{c, 0n, t}, rs} : List<&2, Hp.Rt>}
      +hmq = K.bool.and_l(K.Mem(L, q), R.Live.sub(rest, L), hsub)
      +hsr = K.bool.and_r(K.Mem(L, q), R.Live.sub(rest, L), hsub)
      +hq = K.bool.and_l(Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs1, q))),
        Hp.Cnt.go(rest, m, L, rs1), hcnt)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs1, q))),
        Hp.Cnt.go(rest, m, L, rs1), hcnt)
      +hne = pr.in_ne_fresh(x, st, L, q, hs, K.bool.or_l(K.Mem(L, q), Hp.V.img(x, m, q), hmq))
      +eg = pr.fresh_get_ne(st, r, v, q, hne)
      +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, q), Cr.Cir.Cells.get(m, q), eg)
      +ecnt = Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_lt(U32.and(Cr.Cir.Cell.get(0n, z), 63), 25) &&
        Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0)) &&
        Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.build()), 0)),
        Cr.Cir.Cells.get(m2, q), Cr.Cir.Cells.get(m, q), eg)
      +eref = pr.fresh_refs_go(L, x, st, L, r, v, q, hs, pr.live_sub_refl(L))
      +eocc = Equal.trans(Nat, Hp.V.occ(Hp.Ptrs(m2, n), q), Nat.add(Bool.pick(Nat, U32.is_eq(c, q), 1n, 0n), 0n),
        Bool.pick(Nat, U32.is_eq(c, q), 1n, 0n),
        Equal.cong(List<&2, U32>, Nat, z => Hp.V.occ(z, q), Hp.Ptrs(m2, n), [c], eptrs),
        N.add_zero(Bool.pick(Nat, U32.is_eq(c, q), 1n, 0n)))
      +edelta = Equal.cong(Nat, Nat, z => Nat.add(z, Hp.Rt.count(rs, q)),
        Hp.V.occ(Hp.Ptrs(m2, n), q), Bool.pick(Nat, U32.is_eq(c, q), 1n, 0n), eocc)
      +esum = Equal.trans(Nat, Nat.add(Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.V.refs(L, m2, q)), Hp.Rt.count(rs, q)),
        Nat.add(Hp.V.refs(L, m2, q), Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.Rt.count(rs, q))),
        Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs1, q)),
        Equal.trans(Nat, Nat.add(Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.V.refs(L, m2, q)), Hp.Rt.count(rs, q)),
          Nat.add(Nat.add(Hp.V.refs(L, m2, q), Hp.V.occ(Hp.Ptrs(m2, n), q)), Hp.Rt.count(rs, q)),
          Nat.add(Hp.V.refs(L, m2, q), Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.Rt.count(rs, q))),
          Equal.cong(Nat, Nat, z => Nat.add(z, Hp.Rt.count(rs, q)),
            Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.V.refs(L, m2, q)),
            Nat.add(Hp.V.refs(L, m2, q), Hp.V.occ(Hp.Ptrs(m2, n), q)),
            pr.nat_add_comm(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.V.refs(L, m2, q))),
          pr.nat_add_assoc(Hp.V.refs(L, m2, q), Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.Rt.count(rs, q))),
        Equal.trans(Nat, Nat.add(Hp.V.refs(L, m2, q), Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.Rt.count(rs, q))),
          Nat.add(Hp.V.refs(L, m, q), Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.Rt.count(rs, q))),
          Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs1, q)),
          Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.Rt.count(rs, q))),
            Hp.V.refs(L, m2, q), Hp.V.refs(L, m, q), eref),
          Equal.cong(Nat, Nat, z => Nat.add(Hp.V.refs(L, m, q), z),
            Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.Rt.count(rs, q)), Hp.Rt.count(rs1, q), edelta)))
      +hq2 = Equal.trans(Bool,
        Bool.not(Hp.V.counted(m2, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, q)), Nat.add(Hp.V.refs(Con{n, L}, m2, q), Hp.Rt.count(rs, q))),
        Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs1, q))),
        True{},
        (
          %Equal.sym(Bool, Hp.V.counted(m2, q), Hp.V.counted(m, q), ecnt) :
            {Bool.or(Bool.not(_), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, q)), Nat.add(Hp.V.refs(Con{n, L}, m2, q), Hp.Rt.count(rs, q)))) ==
              Bool.or(Bool.not(Hp.V.counted(m, q)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs1, q)))) : Bool}
          %Equal.sym(U32, Hp.Fd(1n, m2, q), Hp.Fd(1n, m, q), ef1) :
            {Bool.or(Bool.not(Hp.V.counted(m, q)), Nat.is_eq(U32.to_nat(_), Nat.add(Hp.V.refs(Con{n, L}, m2, q), Hp.Rt.count(rs, q)))) ==
              Bool.or(Bool.not(Hp.V.counted(m, q)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs1, q)))) : Bool}
          Equal.cong(Nat, Bool, z => Bool.or(Bool.not(Hp.V.counted(m, q)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), z)),
            Nat.add(Hp.V.refs(Con{n, L}, m2, q), Hp.Rt.count(rs, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs1, q)), esum)),
        hq)
      K.bool.and_i(Bool.not(Hp.V.counted(m2, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, q)), Nat.add(Hp.V.refs(Con{n, L}, m2, q), Hp.Rt.count(rs, q))),
        Hp.Cnt.go(rest, m2, Con{n, L}, rs), hq2,
        pr.cnt_go_arg(rest, x, st, L, r, v, c, t, rs, hs, hsr, hr, eptrs))

def pr.chs_nodes_sub_cells_go(as: List<&2, A.Ag>, +st: Cr.Cir.State, +c: U32) ->
  {R.Live.sub(Hp.Chs.nodes.go(as, Lg.St.cells(st), c), Hp.Chs.cells.go(as, st, c)) == True{} : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      +m = Lg.St.cells(st)
      +p = Hp.V.cells.ptrs(Hp.Ptrs(m, c), st)
      +cr = Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))
      K.bool.and_i(K.Mem(Con{c, List.append(&2, U32, p, cr)}, c),
        R.Live.sub(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)), Con{c, List.append(&2, U32, p, cr)}),
        pr.mem_con_self(c, List.append(&2, U32, p, cr)),
        pr.live_sub_con(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)), c, List.append(&2, U32, p, cr),
          pr.live_sub_to_app_r(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)), p, cr,
            pr.chs_nodes_sub_cells_go(rest, st, Hp.Fd(1n, m, c)))))

def pr.chs_nodes_sub_cells(chs: List<&2, Hp.Ch>, +st: Cr.Cir.State) ->
  {R.Live.sub(Hp.Chs.nodes(chs, Lg.St.cells(st)), Hp.Chs.cells(chs, st)) == True{} : Bool}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      +c1 = Hp.Chs.cells.go(as, st, c)
      +c2 = Hp.Chs.cells(rest, st)
      pr.live_sub_app_i(Hp.Chs.nodes.go(as, Lg.St.cells(st), c), Hp.Chs.nodes(rest, Lg.St.cells(st)), List.append(&2, U32, c1, c2),
        pr.live_sub_to_app_l(Hp.Chs.nodes.go(as, Lg.St.cells(st), c), c1, c2, pr.chs_nodes_sub_cells_go(as, st, c)),
        pr.live_sub_to_app_r(Hp.Chs.nodes(rest, Lg.St.cells(st)), c1, c2, pr.chs_nodes_sub_cells(rest, st)))

def pr.all_in_of_sub(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hsub: {R.Live.sub(xs, ys) == True{} : Bool}, +hin: {Hp.V.all.in(ys, x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(xs, x, st, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.bool.and_i(Hp.V.in(x, st, L, a), Hp.V.all.in(rest, x, st, L),
        pr.all_in_mem(ys, x, st, L, a, hin, K.bool.and_l(K.Mem(ys, a), R.Live.sub(rest, ys), hsub)),
        pr.all_in_of_sub(rest, ys, x, st, L, K.bool.and_r(K.Mem(ys, a), R.Live.sub(rest, ys), hsub), hin))

def pr.h_arg_chs(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +r: Nat, +q: Bk.Quan, +k: Bool, +t: Bk.Term, +c: U32, +ln: U32, +as: List<&2, A.Ag>,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hrlt: {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool},
  +hroom2: {Hp.Room(x, R.Make.st(st, r, Cr.Cir.Cell{R.Arg.header(A.Ag{q, k, t}), ln, c, 0}), Con{R.Alloc.cell(st), L}) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs})) == True{} : Bool},
  +hchs: {Hp.Chs(Con{Hp.Ch{ln, as}, chs}, x, st) == True{} : Bool},
  +hin_chs: {Hp.V.all.in(Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st), x, st, L) == True{} : Bool},
  +hin_vc: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hheld_c: {Hp.V.held.at(x, st, c, 0n, t) == True{} : Bool},
  +ef1_n: {Hp.Fd(1n, Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{R.Arg.header(A.Ag{q, k, t}), ln, c, 0})), R.Alloc.cell(st)) == ln : U32},
  +ef2_n: {Hp.Fd(2n, Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{R.Arg.header(A.Ag{q, k, t}), ln, c, 0})), R.Alloc.cell(st)) == c : U32},
  +etg_n: {Hp.Tg(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{R.Arg.header(A.Ag{q, k, t}), ln, c, 0})), R.Alloc.cell(st)) == Mc.K.arg() : U32},
  +eqn_n: {Hp.Qn(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{R.Arg.header(A.Ag{q, k, t}), ln, c, 0})), R.Alloc.cell(st)) == Mc.Img.quan(q) : U32},
  +ekn_n: {Hp.Fl(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{R.Arg.header(A.Ag{q, k, t}), ln, c, 0})), R.Alloc.cell(st), Mc.F.known()) == k : Bool},
  +hns_n: {Hp.Fl(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{R.Arg.header(A.Ag{q, k, t}), ln, c, 0})), R.Alloc.cell(st), Mc.F.static()) == False{} : Bool}) ->
  {Hp.Chs(Con{Hp.Ch{R.Alloc.cell(st), Con{A.Ag{q, k, t}, as}}, chs}, x, R.Make.st(st, r, Cr.Cir.Cell{R.Arg.header(A.Ag{q, k, t}), ln, c, 0})) == True{} : Bool}:
  +v = {Cr.Cir.Cell{R.Arg.header(A.Ag{q, k, t}), ln, c, 0} : Cr.Cir.Cell}
  +st2 = R.Make.st(st, r, v)
  +n = R.Alloc.cell(st)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  +held1 = Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs})
  +hchs_all = K.bool.and_l(Hp.Chs.all(Con{Hp.Ch{ln, as}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)), hchs)
  +hchs_nd = K.bool.and_r(Hp.Chs.all(Con{Hp.Ch{ln, as}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)), hchs)
  +hchs_all2 = pr.fresh_chs_all(Con{Hp.Ch{ln, as}, chs}, x, st, L, r, v, held1, hroom, hgo, hchs_all, hin_chs)
  +hch_as2 = K.bool.and_l(Hp.Chs.go(as, x, st2, ln), Hp.Chs.all(chs, x, st2), hchs_all2)
  +hch_rest2 = K.bool.and_r(Hp.Chs.go(as, x, st2, ln), Hp.Chs.all(chs, x, st2), hchs_all2)
  +a1 = pr.fresh_own_n(x, st, L, r, v, hroom2)
  +a2 = pr.make_is_cell_self(x, st, L, r, v, hroom, hrlt)
  +a3 = Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m2, n, Mc.F.static()), False{}, hns_n)
  +a4 = Equal.trans(Bool, U32.is_eq(Hp.Tg(m2, n), Mc.K.arg()), U32.is_eq(Mc.K.arg(), Mc.K.arg()), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.K.arg()), Hp.Tg(m2, n), Mc.K.arg(), etg_n), {==})
  +a5 = Equal.trans(Bool, U32.is_eq(Hp.Qn(m2, n), Mc.Img.quan(q)), U32.is_eq(Mc.Img.quan(q), Mc.Img.quan(q)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.Img.quan(q)), Hp.Qn(m2, n), Mc.Img.quan(q), eqn_n), pr.u32_eq_refl(Mc.Img.quan(q)))
  +a6 = Equal.trans(Bool, Hp.V.beq(Hp.Fl(m2, n, Mc.F.known()), k), Hp.V.beq(k, k), True{},
    Equal.cong(Bool, Bool, z => Hp.V.beq(z, k), Hp.Fl(m2, n, Mc.F.known()), k, ekn_n), pr.beq_refl(k))
  +a7 = Equal.trans(Bool, Hp.V.held.at(x, st2, Hp.Fd(2n, m2, n), 0n, t), Hp.V.held.at(x, st2, c, 0n, t), True{},
    Equal.cong(U32, Bool, z => Hp.V.held.at(x, st2, z, 0n, t), Hp.Fd(2n, m2, n), c, ef2_n),
    pr.fresh_held_at(x, st, L, r, v, c, 0n, t, hroom, hheld_c, hin_vc))
  +a8 = Equal.trans(Bool, Hp.Chs.go(as, x, st2, Hp.Fd(1n, m2, n)), Hp.Chs.go(as, x, st2, ln), True{},
    Equal.cong(U32, Bool, z => Hp.Chs.go(as, x, st2, z), Hp.Fd(1n, m2, n), ln, ef1_n), hch_as2)
  +p2 = K.bool.and_i(Hp.V.own(x, st2, n), Lg.St.is_cell(st2, n), a1, a2)
  +p3 = K.bool.and_i(Hp.V.own(x, st2, n) && Lg.St.is_cell(st2, n), Bool.not(Hp.Fl(m2, n, Mc.F.static())), p2, a3)
  +p4 = K.bool.and_i(Hp.V.own(x, st2, n) && Lg.St.is_cell(st2, n) && Bool.not(Hp.Fl(m2, n, Mc.F.static())), U32.is_eq(Hp.Tg(m2, n), Mc.K.arg()), p3, a4)
  +p5 = K.bool.and_i(Hp.V.own(x, st2, n) && Lg.St.is_cell(st2, n) && Bool.not(Hp.Fl(m2, n, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, n), Mc.K.arg()),
    U32.is_eq(Hp.Qn(m2, n), Mc.Img.quan(q)), p4, a5)
  +p6 = K.bool.and_i(Hp.V.own(x, st2, n) && Lg.St.is_cell(st2, n) && Bool.not(Hp.Fl(m2, n, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, n), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(m2, n), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m2, n, Mc.F.known()), k), p5, a6)
  +p7 = K.bool.and_i(Hp.V.own(x, st2, n) && Lg.St.is_cell(st2, n) && Bool.not(Hp.Fl(m2, n, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, n), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(m2, n), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m2, n, Mc.F.known()), k), Hp.V.held.at(x, st2, Hp.Fd(2n, m2, n), 0n, t), p6, a7)
  +hch_n_go = K.bool.and_i(Hp.V.own(x, st2, n) && Lg.St.is_cell(st2, n) && Bool.not(Hp.Fl(m2, n, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, n), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(m2, n), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m2, n, Mc.F.known()), k) && Hp.V.held.at(x, st2, Hp.Fd(2n, m2, n), 0n, t),
    Hp.Chs.go(as, x, st2, Hp.Fd(1n, m2, n)), p7, a8)
  +enodes_old = pr.fresh_chs_nodes(Con{Hp.Ch{ln, as}, chs}, x, st, L, r, v, hroom, hin_chs)
  +enodes2 = Equal.trans(List<&2, U32>,
    Hp.Chs.nodes(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, m2),
    Con{n, Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m2)},
    Con{n, Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)},
    Equal.cong(U32, List<&2, U32>, z => Con{n, List.append(&2, U32, Hp.Chs.nodes.go(as, m2, z), Hp.Chs.nodes(chs, m2))},
      Hp.Fd(1n, m2, n), ln, ef1_n),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{n, z},
      Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m2), Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m), enodes_old))
  +hnm_nodes = pr.all_in_not_mem_fresh(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m), x, st, L, hroom,
    pr.all_in_of_sub(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m), Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st), x, st, L,
      pr.chs_nodes_sub_cells(Con{Hp.Ch{ln, as}, chs}, st), hin_chs))
  +hchs_nd2 = Equal.trans(Bool, Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, m2)),
    Hp.V.nodup(Con{n, Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)}), True{},
    Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z),
      Hp.Chs.nodes(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, m2), Con{n, Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)}, enodes2),
    K.bool.and_i(Bool.not(K.Mem(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m), n)),
      Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)),
      Equal.cong(Bool, Bool, z => Bool.not(z), K.Mem(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m), n), False{}, hnm_nodes), hchs_nd))
  K.bool.and_i(Hp.Chs.all(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, x, st2),
    Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, m2)),
    K.bool.and_i(Hp.Chs.go(Con{A.Ag{q, k, t}, as}, x, st2, n), Hp.Chs.all(chs, x, st2), hch_n_go, hch_rest2), hchs_nd2)

def pr.h_arg_cov(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +r: Nat, +q: Bk.Quan, +k: Bool, +t: Bk.Term, +c: U32, +ln: U32, +as: List<&2, A.Ag>,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hclo: {Hp.Clo(x, st, L) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs})) == True{} : Bool},
  +hstat: {Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n) == True{} : Bool},
  +hin_vc: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hin_rs: {Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L) == True{} : Bool},
  +hin_frs: {Hp.V.all.in(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), x, st, L) == True{} : Bool},
  +hin_chs: {Hp.V.all.in(Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st), x, st, L) == True{} : Bool},
  +ef1_n: {Hp.Fd(1n, Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{R.Arg.header(A.Ag{q, k, t}), ln, c, 0})), R.Alloc.cell(st)) == ln : U32},
  +hns_n: {Hp.Fl(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{R.Arg.header(A.Ag{q, k, t}), ln, c, 0})), R.Alloc.cell(st), Mc.F.static()) == False{} : Bool},
  +hnb_n: {Hp.Fl(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{R.Arg.header(A.Ag{q, k, t}), ln, c, 0})), R.Alloc.cell(st), Mc.F.build()) == False{} : Bool},
  +eptrs: {Hp.Ptrs(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{R.Arg.header(A.Ag{q, k, t}), ln, c, 0})), R.Alloc.cell(st)) == [c] : List<&2, U32>},
  +ec_vc: {Hp.V.cells(U32.to_nat(Lg.St.next(R.Make.st(st, r, Cr.Cir.Cell{R.Arg.header(A.Ag{q, k, t}), ln, c, 0}))),
    Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{R.Arg.header(A.Ag{q, k, t}), ln, c, 0})), c) == Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c) : List<&2, U32>},
  +erc2: {Hp.Rts.cells(rs, R.Make.st(st, r, Cr.Cir.Cell{R.Arg.header(A.Ag{q, k, t}), ln, c, 0})) == Hp.Rts.cells(rs, st) : List<&2, U32>},
  +efrc2: {Hp.Frs.cells(fs, R.Make.st(st, r, Cr.Cir.Cell{R.Arg.header(A.Ag{q, k, t}), ln, c, 0}), Lg.St.reg(R.Make.st(st, r, Cr.Cir.Cell{R.Arg.header(A.Ag{q, k, t}), ln, c, 0}), Mc.R.sp())) ==
    Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())) : List<&2, U32>},
  +echc_old: {Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, R.Make.st(st, r, Cr.Cir.Cell{R.Arg.header(A.Ag{q, k, t}), ln, c, 0})) ==
    Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st) : List<&2, U32>}) ->
  {Hp.Cov(x, R.Make.st(st, r, Cr.Cir.Cell{R.Arg.header(A.Ag{q, k, t}), ln, c, 0}), Con{R.Alloc.cell(st), L}, rs, fs, Con{Hp.Ch{R.Alloc.cell(st), Con{A.Ag{q, k, t}, as}}, chs}) == True{} : Bool}:
  +v = {Cr.Cir.Cell{R.Arg.header(A.Ag{q, k, t}), ln, c, 0} : Cr.Cir.Cell}
  +st2 = R.Make.st(st, r, v)
  +n = R.Alloc.cell(st)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  +vc = Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c)
  +rc = Hp.Rts.cells(rs, st)
  +fc = Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp()))
  +cc = Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st)
  +held1 = Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs})
  +held2 = Hp.V.held(st2, rs, fs, Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs})
  +held2_flat = List.append(&2, U32, rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}))
  +epc = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m2, n), st2),
    List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, c), []), vc,
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st2), Hp.Ptrs(m2, n), [c], eptrs),
    Equal.trans(List<&2, U32>, List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, c), []),
      Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, c), vc,
      pr.mem_app_nil(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, c)), ec_vc))
  +echc2 = Equal.trans(List<&2, U32>,
    Hp.Chs.cells(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, st2),
    Con{n, List.append(&2, U32, vc, Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st2))},
    Con{n, List.append(&2, U32, vc, cc)},
    (
      %Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m2, n), st2), vc, epc) :
        {Con{n, List.append(&2, U32, List.append(&2, U32, _, Hp.Chs.cells.go(as, st2, Hp.Fd(1n, m2, n))), Hp.Chs.cells(chs, st2))} ==
          Con{n, List.append(&2, U32, vc, List.append(&2, U32, Hp.Chs.cells.go(as, st2, ln), Hp.Chs.cells(chs, st2)))} : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(1n, m2, n), ln, ef1_n) :
        {Con{n, List.append(&2, U32, List.append(&2, U32, vc, Hp.Chs.cells.go(as, st2, _)), Hp.Chs.cells(chs, st2))} ==
          Con{n, List.append(&2, U32, vc, List.append(&2, U32, Hp.Chs.cells.go(as, st2, ln), Hp.Chs.cells(chs, st2)))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{n, z},
        List.append(&2, U32, List.append(&2, U32, vc, Hp.Chs.cells.go(as, st2, ln)), Hp.Chs.cells(chs, st2)),
        List.append(&2, U32, vc, List.append(&2, U32, Hp.Chs.cells.go(as, st2, ln), Hp.Chs.cells(chs, st2))),
        pr.list_app_assoc(U32, vc, Hp.Chs.cells.go(as, st2, ln), Hp.Chs.cells(chs, st2)))),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{n, List.append(&2, U32, vc, z)},
      Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st2), cc, echc_old))
  +eheld2 = {(
    %Equal.sym(List<&2, U32>, Hp.Rts.cells(rs, st2), rc, erc2) :
      {List.append(&2, U32, _, List.append(&2, U32, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Chs.cells(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, st2))) == held2_flat : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())), fc, efrc2) :
      {List.append(&2, U32, rc, List.append(&2, U32, _, Hp.Chs.cells(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, st2))) == held2_flat : List<&2, U32>}
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, rc, List.append(&2, U32, fc, z)),
      Hp.Chs.cells(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, st2), Con{n, List.append(&2, U32, vc, cc)}, echc2)) : {held2 == held2_flat : List<&2, U32>}}
  +hmem_n2 = Equal.trans(Bool, K.Mem(held2, n), K.Mem(held2_flat, n), True{},
    Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, n), held2, held2_flat, eheld2),
    pr.mem_app_r(rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}), n,
      pr.mem_app_r(fc, Con{n, List.append(&2, U32, vc, cc)}, n, pr.mem_con_self(n, List.append(&2, U32, vc, cc)))))
  +hsub_h = Equal.trans(Bool, R.Live.sub(held1, held2), R.Live.sub(held1, held2_flat), True{},
    Equal.cong(List<&2, U32>, Bool, z => R.Live.sub(held1, z), held2, held2_flat, eheld2),
    pr.live_sub_app_i(List.append(&2, U32, vc, rc), List.append(&2, U32, fc, cc), held2_flat,
      pr.live_sub_app_i(vc, rc, held2_flat,
        pr.live_sub_to_app_r(vc, rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}),
          pr.live_sub_to_app_r(vc, fc, Con{n, List.append(&2, U32, vc, cc)},
            pr.live_sub_con(vc, n, List.append(&2, U32, vc, cc),
              pr.live_sub_to_app_l(vc, vc, cc, pr.live_sub_refl(vc))))),
        pr.live_sub_to_app_l(rc, rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}), pr.live_sub_refl(rc))),
      pr.live_sub_app_i(fc, cc, held2_flat,
        pr.live_sub_to_app_r(fc, rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}),
          pr.live_sub_to_app_l(fc, fc, Con{n, List.append(&2, U32, vc, cc)}, pr.live_sub_refl(fc))),
        pr.live_sub_to_app_r(cc, rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}),
          pr.live_sub_to_app_r(cc, fc, Con{n, List.append(&2, U32, vc, cc)},
            pr.live_sub_con(cc, n, List.append(&2, U32, vc, cc),
              pr.live_sub_to_app_r(cc, vc, cc, pr.live_sub_refl(cc))))))))
  +hgo_n = K.bool.and_i(Bool.not(Hp.Fl(m2, n, Mc.F.build())) && (Hp.Fl(m2, n, Mc.F.static()) || K.Mem(held2, n)), Hp.V.st.ok(m2, n),
    K.bool.and_i(Bool.not(Hp.Fl(m2, n, Mc.F.build())), Hp.Fl(m2, n, Mc.F.static()) || K.Mem(held2, n),
      Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m2, n, Mc.F.build()), False{}, hnb_n),
      K.bool.or_r(Hp.Fl(m2, n, Mc.F.static()), K.Mem(held2, n), hmem_n2)),
    K.bool.or_l(Bool.not(Hp.Fl(m2, n, Mc.F.static())),
      Hp.V.all.static(Hp.Ptrs(m2, n), m2) && (Bool.not(U32.is_zero(Hp.Tg(m2, n))) || Bool.not(U32.is_zero(Hp.Fv(m2, n)))),
      Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m2, n, Mc.F.static()), False{}, hns_n)))
  +hgo2 = K.bool.and_i(Bool.not(Hp.Fl(m2, n, Mc.F.build())) && (Hp.Fl(m2, n, Mc.F.static()) || K.Mem(held2, n)) && Hp.V.st.ok(m2, n),
    Hp.Cov.go(L, m2, held2), hgo_n,
    pr.fresh_cov_go(L, x, st, L, r, v, held1, held2, hroom, pr.live_sub_refl(L), hclo, hsub_h, hgo))
  +hin2 = Equal.trans(Bool, Hp.V.all.in(held2, x, st2, Con{n, L}), Hp.V.all.in(held2_flat, x, st2, Con{n, L}), True{},
    Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st2, Con{n, L}), held2, held2_flat, eheld2),
    pr.all_in_app_i(rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}), x, st2, Con{n, L},
      pr.fresh_all_in_mono(rc, x, st, L, r, v, hroom, hin_rs),
      pr.all_in_app_i(fc, Con{n, List.append(&2, U32, vc, cc)}, x, st2, Con{n, L},
        pr.fresh_all_in_mono(fc, x, st, L, r, v, hroom, hin_frs),
        K.bool.and_i(Hp.V.in(x, st2, Con{n, L}, n), Hp.V.all.in(List.append(&2, U32, vc, cc), x, st2, Con{n, L}),
          K.bool.or_l(K.Mem(Con{n, L}, n), Hp.V.img(x, m2, n), pr.mem_con_self(n, L)),
          pr.all_in_app_i(vc, cc, x, st2, Con{n, L},
            pr.fresh_all_in_mono(vc, x, st, L, r, v, hroom, hin_vc),
            pr.fresh_all_in_mono(cc, x, st, L, r, v, hroom, hin_chs))))))
  +estat = Equal.trans(Nat, Hp.V.stat(Con{n, L}, m2), Hp.V.stat(L, m2), Hp.V.stat(L, m),
    Equal.cong(Bool, Nat, z => Nat.add(Bool.pick(Nat, z, 1n, 0n), Hp.V.stat(L, m2)), Hp.Fl(m2, n, Mc.F.static()), False{}, hns_n),
    pr.fresh_stat_go(L, x, st, L, r, v, hroom, pr.live_sub_refl(L)))
  +hstat2 = Equal.trans(Bool, Nat.is_le(Hp.V.stat(Con{n, L}, m2), 6144n), Nat.is_le(Hp.V.stat(L, m), 6144n), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(z, 6144n), Hp.V.stat(Con{n, L}, m2), Hp.V.stat(L, m), estat), hstat)
  pr.mk_cov(x, st2, Con{n, L}, rs, fs, Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, hgo2, hin2, hstat2)

def pr.h_arg_go(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +r: Nat, ag: A.Ag, +c: U32, +ln: U32, +as: List<&2, A.Ag>,
  +hs: {Hp.H(x, st, L, Con{Hp.Rt{c, 0n, R.Arg.t(ag)}, rs}, fs, Con{Hp.Ch{ln, as}, chs}) == True{} : Bool},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.sp())) == True{} : Bool},
  +hn: {U32.is_le(Lg.St.next(R.Make.st(st, r, Cr.Cir.Cell{R.Arg.header(ag), ln, c, 0})), 268435456) == True{} : Bool}) ->
  {Hp.H(x, R.Make.st(st, r, Cr.Cir.Cell{R.Arg.header(ag), ln, c, 0}),
    Con{R.Alloc.cell(st), L}, rs, fs, Con{Hp.Ch{R.Alloc.cell(st), Con{ag, as}}, chs}) == True{} : Bool}:
  match ag:
    case A.Ag{+q, +k, +t}:
      +v = {Cr.Cir.Cell{R.Arg.header(A.Ag{q, k, t}), ln, c, 0} : Cr.Cir.Cell}
      +st2 = R.Make.st(st, r, v)
      +n = R.Alloc.cell(st)
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +hrlt = K.bool.and_l(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.sp())), hr)
      +eg_n = pr.fresh_get_self(st, r, v)
      +ef0_n = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, n), v, eg_n)
      +ef1_n = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, n), v, eg_n)
      +ef2_n = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m2, n), v, eg_n)
      +etg_n = Equal.trans(U32, Hp.Tg(m2, n), Hs.Hd.tag(R.Arg.header(A.Ag{q, k, t})), Mc.K.arg(),
        Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m2, n), R.Arg.header(A.Ag{q, k, t}), ef0_n),
        pr.hdr_tag(Mc.K.arg(), q, k, {==}))
      +eqn_n = Equal.trans(U32, Hp.Qn(m2, n), Hs.Hd.q(R.Arg.header(A.Ag{q, k, t})), Mc.Img.quan(q),
        Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 6n), 3), Hp.Fd(0n, m2, n), R.Arg.header(A.Ag{q, k, t}), ef0_n),
        pr.hdr_q(Mc.K.arg(), q, k, {==}))
      +ekn_n = Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.known()), Hs.Hd.has(R.Arg.header(A.Ag{q, k, t}), Mc.F.known()), k,
        Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.known()), 0), Hp.Fd(0n, m2, n), R.Arg.header(A.Ag{q, k, t}), ef0_n),
        pr.hdr_known(Mc.K.arg(), q, k, {==}))
      +hns_n = Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.static()), Hs.Hd.has(R.Arg.header(A.Ag{q, k, t}), Mc.F.static()), False{},
        Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, n), R.Arg.header(A.Ag{q, k, t}), ef0_n),
        pr.hdr_not_static(Mc.K.arg(), q, k, {==}))
      +hnb_n = Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.build()), Hs.Hd.has(R.Arg.header(A.Ag{q, k, t}), Mc.F.build()), False{},
        Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.build()), 0), Hp.Fd(0n, m2, n), R.Arg.header(A.Ag{q, k, t}), ef0_n),
        pr.hdr_not_build(Mc.K.arg(), q, k, {==}))
      +eptrs = Equal.trans(List<&2, U32>, Hp.Ptrs(m2, n), [Hp.Fd(2n, m2, n)], [c],
        pr.arg_ptrs(m2, n, hnb_n, etg_n),
        Equal.cong(U32, List<&2, U32>, z => [z], Hp.Fd(2n, m2, n), c, ef2_n))
      pr.h_elim(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs},
        {Hp.H(x, st2, Con{n, L}, rs, fs, Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}) == True{} : Bool}, hs,
        hroom => hcnt => hclo => hrts => hfrs => hchs => hcov =>
          pr.cov_elim(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs},
            {Hp.H(x, st2, Con{n, L}, rs, fs, Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}) == True{} : Bool}, hcov,
            hgo => hin_held => hstat => (
              +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
              +hroom2 = pr.fresh_room(x, st, L, r, v, hroom, hrlt, hn)
              +hin_rts_all = pr.all_in_app_l(Hp.Rts.cells(Con{Hp.Rt{c, 0n, t}, rs}, st),
                List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st)), x, st, L, hin_held)
              +hin_fc = pr.all_in_app_r(Hp.Rts.cells(Con{Hp.Rt{c, 0n, t}, rs}, st),
                List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st)), x, st, L, hin_held)
              +hin_frs = pr.all_in_app_l(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st), x, st, L, hin_fc)
              +hin_chs = pr.all_in_app_r(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st), x, st, L, hin_fc)
              +hin_vc = pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), Hp.Rts.cells(rs, st), x, st, L, hin_rts_all)
              +hin_rs = pr.all_in_app_r(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), Hp.Rts.cells(rs, st), x, st, L, hin_rts_all)
              +hin_c = pr.all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L, c, hin_vc,
                pr.vcells_head_mem(U32.to_nat(Lg.St.next(st)), m, c, pr.next_pos(x, st, hfix)))
              +hncnt_n = Equal.trans(Bool, U32.is_lt(Hp.Tg(m2, n), 25), U32.is_lt(Mc.K.arg(), 25), False{},
                Equal.cong(U32, Bool, z => U32.is_lt(z, 25), Hp.Tg(m2, n), Mc.K.arg(), etg_n), {==})
              +hcnt_n = K.bool.or_l(Bool.not(Hp.V.counted(m2, n)),
                Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, n)), Nat.add(Hp.V.refs(Con{n, L}, m2, n), Hp.Rt.count(rs, n))),
                Equal.cong(Bool, Bool, z => Bool.not(Bool.and(Bool.and(z, Bool.not(Hp.Fl(m2, n, Mc.F.static()))), Bool.not(Hp.Fl(m2, n, Mc.F.build())))),
                  U32.is_lt(Hp.Tg(m2, n), 25), False{}, hncnt_n))
              +hcnt2 = K.bool.and_i(
                Bool.not(Hp.V.counted(m2, n)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, n)), Nat.add(Hp.V.refs(Con{n, L}, m2, n), Hp.Rt.count(rs, n))),
                Hp.Cnt.go(L, m2, Con{n, L}, rs), hcnt_n,
                pr.cnt_go_arg(L, x, st, L, r, v, c, t, rs, hroom, pr.live_sub_refl(L), hcnt, eptrs))
              +hclo_n = Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(m2, n), x, st2, Con{n, L}), Hp.V.all.in([c], x, st2, Con{n, L}), True{},
                Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st2, Con{n, L}), Hp.Ptrs(m2, n), [c], eptrs),
                K.bool.and_i(Hp.V.in(x, st2, Con{n, L}, c), True{}, pr.fresh_in_mono(x, st, L, r, v, c, hroom, hin_c), {==}))
              +hclo2 = K.bool.and_i(Hp.V.all.in(Hp.Ptrs(m2, n), x, st2, Con{n, L}), Hp.Clo.go(L, x, st2, Con{n, L}),
                hclo_n, pr.fresh_clo_go(L, x, st, L, r, v, hroom, pr.live_sub_refl(L), hclo))
              +hrts_c = K.bool.and_l((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, 0n, t),
                Hp.Rts(rs, x, st), hrts)
              +hheld_c = K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c), Hp.V.held.at(x, st, c, 0n, t), hrts_c)
              +hvis_c = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c, 0n), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, 0n), hheld_c)
              +hrts_rs = K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, 0n, t),
                Hp.Rts(rs, x, st), hrts)
              +hrts2 = pr.fresh_rts(rs, x, st, L, r, v, hroom, hrts_rs, hin_rs)
              +esp = pr.make_sp_reg(x, st, L, r, v, hroom, hr)
              +held1 = Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs})
              +hfrs_go = K.bool.and_l(Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), hfrs)
              +hfrs_nd = K.bool.and_r(Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), hfrs)
              +hfrs_go2 = Equal.trans(Bool, Hp.Frs.go(fs, x, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.go(fs, x, st2, Lg.St.reg(st, Mc.R.sp())), True{},
                Equal.cong(U32, Bool, z => Hp.Frs.go(fs, x, st2, z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
                pr.fresh_frs_go(fs, x, st, L, r, v, Lg.St.reg(st, Mc.R.sp()), held1, hroom, hgo, hfrs_go, hin_frs))
              +hfrs_nd2 = Equal.trans(Bool, Hp.V.nodup(Hp.Frs.nodes(fs, m2, Lg.St.reg(st2, Mc.R.sp()))),
                Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), True{},
                Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z),
                  Hp.Frs.nodes(fs, m2, Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp())),
                  Equal.trans(List<&2, U32>, Hp.Frs.nodes(fs, m2, Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.nodes(fs, m2, Lg.St.reg(st, Mc.R.sp())),
                    Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp())),
                    Equal.cong(U32, List<&2, U32>, z => Hp.Frs.nodes(fs, m2, z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
                    pr.fresh_frs_nodes(fs, x, st, L, r, v, Lg.St.reg(st, Mc.R.sp()), hroom, hin_frs))), hfrs_nd)
              +hfrs2 = K.bool.and_i(Hp.Frs.go(fs, x, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m2, Lg.St.reg(st2, Mc.R.sp()))), hfrs_go2, hfrs_nd2)
              +hchs2 = pr.h_arg_chs(x, st, L, rs, fs, chs, r, q, k, t, c, ln, as, hroom, hrlt, hroom2, hgo, hchs, hin_chs, hin_vc, hheld_c, ef1_n, ef2_n, etg_n, eqn_n, ekn_n, hns_n)
              +hchs_all = K.bool.and_l(Hp.Chs.all(Con{Hp.Ch{ln, as}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)), hchs)
              +ec_vc = pr.fresh_vcells_eq(x, st, L, r, v, c, 0n, t, hroom, hvis_c, hin_vc)
              +erc2 = pr.fresh_rts_cells(rs, x, st, L, r, v, hroom, hrts_rs, hin_rs)
              +efrc2 = Equal.trans(List<&2, U32>, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())),
                Hp.Frs.cells(fs, st2, Lg.St.reg(st, Mc.R.sp())), Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())),
                Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(fs, st2, z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
                pr.fresh_frs_cells(fs, x, st, L, r, v, Lg.St.reg(st, Mc.R.sp()), held1, hroom, hgo, hfrs_go, hin_frs))
              +echc_old = pr.fresh_chs_cells(Con{Hp.Ch{ln, as}, chs}, x, st, L, r, v, held1, hroom, hgo, hchs_all, hin_chs)
              +hcov2 = pr.h_arg_cov(x, st, L, rs, fs, chs, r, q, k, t, c, ln, as, hroom, hclo, hgo, hstat, hin_vc, hin_rs, hin_frs, hin_chs, ef1_n, hns_n, hnb_n, eptrs, ec_vc, erc2, efrc2, echc_old)
              pr.mk_h(x, st2, Con{n, L}, rs, fs, Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, hroom2, hcnt2, hclo2, hrts2, hfrs2, hchs2, hcov2))))

def R.h.arg(x, st, L, rs, fs, chs, r, ag, c, ln, as, hs, hr, hn):
  pr.h_arg_go(x, st, L, rs, fs, chs, r, ag, c, ln, as, hs, hr, hn)

# =============================================================================
# Section 6A: Shared routine postcondition helpers (Same, Stat, Hw, H.set, Tot)
# =============================================================================

def pr.nat_le_from_T(+a: Nat, +b: Nat, h: N.Le(a, b)) -> {Nat.is_le(a, b) == True{} : Bool}:
  pr.fromT(Nat.is_le(a, b), h)

def pr.nat_le_refl(+a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  pr.nat_le_from_T(a, a, N.le_refl(a))

def pr.name_eq_refl(xs: List<&2, Word(8n)>) -> {Sd.Name.is_eq(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K.bool.and_i(Sd.Byte.is_eq(b, b), Sd.Name.is_eq(rest, rest),
        Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), Word.cmp(8n, b, b), EQ{}, pr.word_cmp_refl(8n, b)),
        pr.name_eq_refl(rest))

def pr.nat_sub(xs: List<&2, Nat>, +ys: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{a, rest}:
      K.Has(ys, a) && pr.nat_sub(rest, ys)

def pr.has_of_sub(xs: List<&2, Nat>, +ys: List<&2, Nat>, +r: Nat,
  +hsub: {pr.nat_sub(xs, ys) == True{} : Bool}, +hh: {K.Has(xs, r) == True{} : Bool}) ->
  {K.Has(ys, r) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({K.Has(ys, r) == True{} : Bool}, hh)
    case Con{+a, +rest}:
      +ha = K.bool.and_l(K.Has(ys, a), pr.nat_sub(rest, ys), hsub)
      +hr = K.bool.and_r(K.Has(ys, a), pr.nat_sub(rest, ys), hsub)
      pr.or_elim(Nat.is_eq(a, r), K.Has(rest, r), {K.Has(ys, r) == True{} : Bool}, hh,
        heq => Equal.trans(Bool, K.Has(ys, r), K.Has(ys, a), True{},
          Equal.cong(Nat, Bool, z => K.Has(ys, z), r, a, Equal.sym(Nat, a, r, K.nat.is_eq_ok(a, r, heq))), ha),
        hrest => pr.has_of_sub(rest, ys, r, hr, hrest))

def pr.regs_kept_weaken(rs1: List<&2, U32>, rs2: List<&2, U32>, +ws1: List<&2, Nat>, +ws2: List<&2, Nat>, +i: Nat,
  +hsub: {pr.nat_sub(ws1, ws2) == True{} : Bool},
  +hk: {Lg.Regs.kept(rs1, rs2, ws1, i) == True{} : Bool}) ->
  {Lg.Regs.kept(rs1, rs2, ws2, i) == True{} : Bool}:
  match rs1 rs2:
    case Nil{} Nil{}:
      {==}
    case Con{+x, +xr} Con{+y, +yr}:
      +h1 = K.bool.and_l(K.Has(ws1, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws1, 1n+i), hk)
      +h2 = K.bool.and_r(K.Has(ws1, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws1, 1n+i), hk)
      +h1_2 = pr.or_elim(K.Has(ws1, i), U32.is_eq(x, y), {Bool.or(K.Has(ws2, i), U32.is_eq(x, y)) == True{} : Bool}, h1,
        hh => K.bool.or_l(K.Has(ws2, i), U32.is_eq(x, y), pr.has_of_sub(ws1, ws2, i, hsub, hh)),
        heq => K.bool.or_r(K.Has(ws2, i), U32.is_eq(x, y), heq))
      K.bool.and_i(K.Has(ws2, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws2, 1n+i), h1_2,
        pr.regs_kept_weaken(xr, yr, ws1, ws2, 1n+i, hsub, h2))
    case Nil{} Con{_, _}:
      K.bool.ff({False{} == True{} : Bool}, hk)
    case Con{_, _} Nil{}:
      K.bool.ff({False{} == True{} : Bool}, hk)

def pr.fixed_limit(f: Lg.St.Fixed) -> U32:
  match f:
    case Lg.St.Fixed{lim, _, _, _}:
      lim

def pr.fixed_input(f: Lg.St.Fixed) -> List<&2, Word(8n)>:
  match f:
    case Lg.St.Fixed{_, inp, _, _}:
      inp

def pr.fixed_first(f: Lg.St.Fixed) -> U32:
  match f:
    case Lg.St.Fixed{_, _, fi, _}:
      fi

def pr.fixed_image(f: Lg.St.Fixed) -> U32:
  match f:
    case Lg.St.Fixed{_, _, _, im}:
      im

def pr.st_fixed_limit(st: Cr.Cir.State) -> {pr.fixed_limit(Lg.St.fixed(st)) == Lg.St.limit(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_fixed_input(st: Cr.Cir.State) -> {pr.fixed_input(Lg.St.fixed(st)) == Lg.St.input(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_fixed_first(st: Cr.Cir.State) -> {pr.fixed_first(Lg.St.fixed(st)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_fixed_image(st: Cr.Cir.State) -> {pr.fixed_image(Lg.St.fixed(st)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.same_of_frame(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws1: List<&2, Nat>, +ws2: List<&2, Nat>,
  +hsub: {pr.nat_sub(ws1, ws2) == True{} : Bool},
  +hk: {Lg.St.kept(st, st2, ws1) == True{} : Bool},
  +efix: {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed},
  +eout: {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>},
  +eoutn: {Lg.St.outn(st2) == Lg.St.outn(st) : U32}) ->
  {R.Same(st, st2, ws2) == True{} : Bool}:
  +hrk = pr.regs_kept_weaken(Lg.St.regs(st), Lg.St.regs(st2), ws1, ws2, 0n, hsub,
    K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws1, 0n), U32.is_le(Lg.St.next(st), Lg.St.next(st2)), hk))
  +elim = Equal.trans(U32, Lg.St.limit(st2), pr.fixed_limit(Lg.St.fixed(st2)), Lg.St.limit(st),
    Equal.sym(U32, pr.fixed_limit(Lg.St.fixed(st2)), Lg.St.limit(st2), pr.st_fixed_limit(st2)),
    Equal.trans(U32, pr.fixed_limit(Lg.St.fixed(st2)), pr.fixed_limit(Lg.St.fixed(st)), Lg.St.limit(st),
      Equal.cong(Lg.St.Fixed, U32, z => pr.fixed_limit(z), Lg.St.fixed(st2), Lg.St.fixed(st), efix),
      pr.st_fixed_limit(st)))
  +einp = Equal.trans(List<&2, Word(8n)>, Lg.St.input(st2), pr.fixed_input(Lg.St.fixed(st2)), Lg.St.input(st),
    Equal.sym(List<&2, Word(8n)>, pr.fixed_input(Lg.St.fixed(st2)), Lg.St.input(st2), pr.st_fixed_input(st2)),
    Equal.trans(List<&2, Word(8n)>, pr.fixed_input(Lg.St.fixed(st2)), pr.fixed_input(Lg.St.fixed(st)), Lg.St.input(st),
      Equal.cong(Lg.St.Fixed, List<&2, Word(8n)>, z => pr.fixed_input(z), Lg.St.fixed(st2), Lg.St.fixed(st), efix),
      pr.st_fixed_input(st)))
  +efi = Equal.trans(U32, Lg.St.first(st2), pr.fixed_first(Lg.St.fixed(st2)), Lg.St.first(st),
    Equal.sym(U32, pr.fixed_first(Lg.St.fixed(st2)), Lg.St.first(st2), pr.st_fixed_first(st2)),
    Equal.trans(U32, pr.fixed_first(Lg.St.fixed(st2)), pr.fixed_first(Lg.St.fixed(st)), Lg.St.first(st),
      Equal.cong(Lg.St.Fixed, U32, z => pr.fixed_first(z), Lg.St.fixed(st2), Lg.St.fixed(st), efix),
      pr.st_fixed_first(st)))
  +eim = Equal.trans(U32, Lg.St.image(st2), pr.fixed_image(Lg.St.fixed(st2)), Lg.St.image(st),
    Equal.sym(U32, pr.fixed_image(Lg.St.fixed(st2)), Lg.St.image(st2), pr.st_fixed_image(st2)),
    Equal.trans(U32, pr.fixed_image(Lg.St.fixed(st2)), pr.fixed_image(Lg.St.fixed(st)), Lg.St.image(st),
      Equal.cong(Lg.St.Fixed, U32, z => pr.fixed_image(z), Lg.St.fixed(st2), Lg.St.fixed(st), efix),
      pr.st_fixed_image(st)))
  +a2 = Equal.trans(Bool, U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)), U32.is_eq(Lg.St.limit(st), Lg.St.limit(st)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Lg.St.limit(st)), Lg.St.limit(st2), Lg.St.limit(st), elim), pr.u32_eq_refl(Lg.St.limit(st)))
  +a3 = Equal.trans(Bool, Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)), Sd.Name.is_eq(Lg.St.input(st), Lg.St.input(st)), True{},
    Equal.cong(List<&2, Word(8n)>, Bool, z => Sd.Name.is_eq(z, Lg.St.input(st)), Lg.St.input(st2), Lg.St.input(st), einp), pr.name_eq_refl(Lg.St.input(st)))
  +a4 = Equal.trans(Bool, U32.is_eq(Lg.St.first(st2), Lg.St.first(st)), U32.is_eq(Lg.St.first(st), Lg.St.first(st)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Lg.St.first(st)), Lg.St.first(st2), Lg.St.first(st), efi), pr.u32_eq_refl(Lg.St.first(st)))
  +a5 = Equal.trans(Bool, U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), U32.is_eq(Lg.St.image(st), Lg.St.image(st)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Lg.St.image(st)), Lg.St.image(st2), Lg.St.image(st), eim), pr.u32_eq_refl(Lg.St.image(st)))
  +a6 = Equal.trans(Bool, U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)), U32.is_eq(Lg.St.outn(st), Lg.St.outn(st)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Lg.St.outn(st)), Lg.St.outn(st2), Lg.St.outn(st), eoutn), pr.u32_eq_refl(Lg.St.outn(st)))
  +a7 = Equal.trans(Bool, Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st)), Sd.Name.is_eq(Lg.St.out(st), Lg.St.out(st)), True{},
    Equal.cong(List<&2, Word(8n)>, Bool, z => Sd.Name.is_eq(z, Lg.St.out(st)), Lg.St.out(st2), Lg.St.out(st), eout), pr.name_eq_refl(Lg.St.out(st)))
  +p2 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws2, 0n), U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)), hrk, a2)
  +p3 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws2, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)),
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)), p2, a3)
  +p4 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws2, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)), U32.is_eq(Lg.St.first(st2), Lg.St.first(st)), p3, a4)
  +p5 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws2, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)),
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), p4, a5)
  +p6 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws2, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)), p5, a6)
  K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws2, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)) && U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)),
    Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st)), p6, a7)

def pr.tot_same_unpack(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws1: List<&2, Nat>, +ws2: List<&2, Nat>, -Q: Cr.Cir.State -> Type,
  +hsub: {pr.nat_sub(ws1, ws2) == True{} : Bool},
  p: (Q(st2) & ({Lg.St.kept(st, st2, ws1) == True{} : Bool} & {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed})) &
    ({Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st) : U32})) ->
  Q(st2) & {R.Same(st, st2, ws2) == True{} : Bool}:
  match p:
    case Tuple{Tuple{q, Tuple{hk, efix}}, Tuple{eout, eoutn}}:
      Tuple{q, pr.same_of_frame(st, st2, ws1, ws2, hsub, hk, efix, eout, eoutn)}

def pr.tot_same(+funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, +ws: List<&2, Nat>,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +ne: {Lg.Cir.emits(s) == False{} : Bool},
  +hsub: {pr.nat_sub(Lg.Cir.writes(s), ws) == True{} : Bool},
  t: Lg.Tot.with(funcs, s, st, b, Q, H)) ->
  Lg.Tot.with(funcs, s, st, b, x => Q(x) & {R.Same(st, x, ws) == True{} : Bool}, H):
  t1 = Lg.tot.frame.go(funcs, False{}, s, st, b, Q, H, t)
  t2 = Lg.tot.frame_out.go(funcs, False{}, s, st, b,
    x => Q(x) & ({Lg.St.kept(st, x, Lg.Cir.writes(s)) == True{} : Bool} & {Lg.St.fixed(x) == Lg.St.fixed(st) : Lg.St.Fixed}),
    H, ne, t1)
  Lg.tot.wk.go(funcs, False{}, s, st, b, b,
    x => (Q(x) & ({Lg.St.kept(st, x, Lg.Cir.writes(s)) == True{} : Bool} & {Lg.St.fixed(x) == Lg.St.fixed(st) : Lg.St.Fixed})) &
      ({Lg.St.out(x) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(x) == Lg.St.outn(st) : U32}),
    x => Q(x) & {R.Same(st, x, ws) == True{} : Bool},
    H, H, pr.nat_le_refl(b),
    x => p => pr.tot_same_unpack(st, x, Lg.Cir.writes(s), ws, Q, hsub, p),
    k => x => h => h, t2)

# Stat helpers
def pr.u32_iter_inc(k: Nat, +p: U32) -> U32:
  match k:
    case 0n:
      p
    case 1n+j:
      pr.u32_iter_inc(j, U32.inc(p))

def pr.u32_iter_inc_nat(k: Nat, +p: U32, +b: U32, +h: N.Le(Nat.add(U32.to_nat(p), k), U32.to_nat(b))) ->
  {U32.to_nat(pr.u32_iter_inc(k, p)) == Nat.add(U32.to_nat(p), k) : Nat}:
  match k:
    case 0n:
      Equal.sym(Nat, Nat.add(U32.to_nat(p), 0n), U32.to_nat(p), N.add_zero(U32.to_nat(p)))
    case 1n++j:
      +h1 = Equal.trans(Nat, Nat.add(U32.to_nat(p), 1n+j), 1n+Nat.add(U32.to_nat(p), j), Nat.add(1n+U32.to_nat(p), j),
        N.add_succ_r(U32.to_nat(p), j), {==})
      +hp1 = N.le_trans(1n+U32.to_nat(p), Nat.add(1n+U32.to_nat(p), j), U32.to_nat(b),
        N.le_add_r(1n+U32.to_nat(p), j),
        (%h1 : N.Le(_, U32.to_nat(b)); h))
      +einc = pr.u32_inc_nat(p, b, hp1)
      +hj = {(%Equal.sym(Nat, U32.to_nat(U32.inc(p)), 1n+U32.to_nat(p), einc) : N.Le(Nat.add(_, j), U32.to_nat(b));
        (%h1 : N.Le(_, U32.to_nat(b)); h)) :
        N.Le(Nat.add(U32.to_nat(U32.inc(p)), j), U32.to_nat(b))}
      Equal.trans(Nat, U32.to_nat(pr.u32_iter_inc(j, U32.inc(p))), Nat.add(U32.to_nat(U32.inc(p)), j), Nat.add(U32.to_nat(p), 1n+j),
        pr.u32_iter_inc_nat(j, U32.inc(p), b, hj),
        Equal.trans(Nat, Nat.add(U32.to_nat(U32.inc(p)), j), Nat.add(1n+U32.to_nat(p), j), Nat.add(U32.to_nat(p), 1n+j),
          Equal.cong(Nat, Nat, z => Nat.add(z, j), U32.to_nat(U32.inc(p)), 1n+U32.to_nat(p), einc),
          Equal.sym(Nat, Nat.add(U32.to_nat(p), 1n+j), Nat.add(1n+U32.to_nat(p), j), h1)))

def pr.stat_go_snoc(k: Nat, +m: Cr.Cir.Cells, +p: U32) ->
  {R.Stat.go(1n+k, m, p) == Nat.add(R.Stat.go(k, m, p), Bool.pick(Nat, Hp.Fl(m, pr.u32_iter_inc(k, p), Mc.F.static()), 1n, 0n)) : Nat}:
  match k:
    case 0n:
      N.add_zero(Bool.pick(Nat, Hp.Fl(m, p, Mc.F.static()), 1n, 0n))
    case 1n++j:
      +b = Bool.pick(Nat, Hp.Fl(m, p, Mc.F.static()), 1n, 0n)
      Equal.trans(Nat, Nat.add(b, R.Stat.go(1n+j, m, U32.inc(p))),
        Nat.add(b, Nat.add(R.Stat.go(j, m, U32.inc(p)), Bool.pick(Nat, Hp.Fl(m, pr.u32_iter_inc(j, U32.inc(p)), Mc.F.static()), 1n, 0n))),
        Nat.add(Nat.add(b, R.Stat.go(j, m, U32.inc(p))), Bool.pick(Nat, Hp.Fl(m, pr.u32_iter_inc(j, U32.inc(p)), Mc.F.static()), 1n, 0n)),
        Equal.cong(Nat, Nat, z => Nat.add(b, z), R.Stat.go(1n+j, m, U32.inc(p)),
          Nat.add(R.Stat.go(j, m, U32.inc(p)), Bool.pick(Nat, Hp.Fl(m, pr.u32_iter_inc(j, U32.inc(p)), Mc.F.static()), 1n, 0n)),
          pr.stat_go_snoc(j, m, U32.inc(p))),
        Equal.sym(Nat, Nat.add(Nat.add(b, R.Stat.go(j, m, U32.inc(p))), Bool.pick(Nat, Hp.Fl(m, pr.u32_iter_inc(j, U32.inc(p)), Mc.F.static()), 1n, 0n)),
          Nat.add(b, Nat.add(R.Stat.go(j, m, U32.inc(p)), Bool.pick(Nat, Hp.Fl(m, pr.u32_iter_inc(j, U32.inc(p)), Mc.F.static()), 1n, 0n))),
          pr.nat_add_assoc(b, R.Stat.go(j, m, U32.inc(p)), Bool.pick(Nat, Hp.Fl(m, pr.u32_iter_inc(j, U32.inc(p)), Mc.F.static()), 1n, 0n))))

def pr.stat_go_le_put(k: Nat, +m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell, +p: U32,
  +hns: {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0) == False{} : Bool}) ->
  N.Le(R.Stat.go(k, Cr.Cir.Cells.set(m, o, v), p), R.Stat.go(k, m, p)):
  match k:
    case 0n:
      Unit{}
    case 1n++j:
      +m2 = Cr.Cir.Cells.set(m, o, v)
      +hhead = K.bool.case(U32.is_eq(o, p),
        N.Le(Bool.pick(Nat, Hp.Fl(m2, p, Mc.F.static()), 1n, 0n), Bool.pick(Nat, Hp.Fl(m, p, Mc.F.static()), 1n, 0n)),
        heq => (
          +ef0 = Equal.trans(U32, Hp.Fd(0n, m2, p), Cr.Cir.Cell.get(0n, Cr.Cir.Cells.get(m2, o)), Cr.Cir.Cell.get(0n, v),
            Equal.cong(U32, U32, z => Hp.Fd(0n, m2, z), p, o, Equal.sym(U32, o, p, pr.u32_eq_ok(o, p, heq))),
            Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, o), v, pr.cells_get_set_same(m, o, v)))
          +efl = Equal.trans(Bool, Hp.Fl(m2, p, Mc.F.static()), U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0), False{},
            Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, p), Cr.Cir.Cell.get(0n, v), ef0), hns)
          %Equal.sym(Bool, Hp.Fl(m2, p, Mc.F.static()), False{}, efl) :
            N.Le(Bool.pick(Nat, _, 1n, 0n), Bool.pick(Nat, Hp.Fl(m, p, Mc.F.static()), 1n, 0n))
          N.le_zero(Bool.pick(Nat, Hp.Fl(m, p, Mc.F.static()), 1n, 0n))),
        hne => (
          +eg = pr.cells_get_set_ne(m, o, v, p, hne)
          +efl = Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0),
            Cr.Cir.Cells.get(m2, p), Cr.Cir.Cells.get(m, p), eg)
          %Equal.sym(Bool, Hp.Fl(m2, p, Mc.F.static()), Hp.Fl(m, p, Mc.F.static()), efl) :
            N.Le(Bool.pick(Nat, _, 1n, 0n), Bool.pick(Nat, Hp.Fl(m, p, Mc.F.static()), 1n, 0n))
          N.le_refl(Bool.pick(Nat, Hp.Fl(m, p, Mc.F.static()), 1n, 0n))))
      pr.nat_le_add(Bool.pick(Nat, Hp.Fl(m2, p, Mc.F.static()), 1n, 0n), Bool.pick(Nat, Hp.Fl(m, p, Mc.F.static()), 1n, 0n),
        R.Stat.go(j, m2, U32.inc(p)), R.Stat.go(j, m, U32.inc(p)), hhead, pr.stat_go_le_put(j, m, o, v, U32.inc(p), hns))

def pr.stat_set(st: Cr.Cir.State, +r: Nat, +v: U32) -> {R.Stat(Lg.St.set(st, r, v)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.stat_make_le(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hns: {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0) == False{} : Bool}) ->
  {Nat.is_le(R.Stat(R.Make.st(st, r, v)), R.Stat(st)) == True{} : Bool}:
  +st2 = R.Make.st(st, r, v)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  +n = R.Alloc.cell(st)
  +fi = Lg.St.first(st)
  +nx = Lg.St.next(st)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  +efi = pr.make_first(st, r, v)
  +ecells = pr.put_alloc_cells(st, r, v)
  +hfi_le = pr.u32_le_nat(fi, nx,
    Equal.trans(Bool, U32.is_le(fi, nx), U32.is_le(Hp.Cx.fi(x), nx), True{},
      Equal.cong(U32, Bool, z => U32.is_le(z, nx), fi, Hp.Cx.fi(x),
        Equal.sym(U32, Hp.Cx.fi(x), fi, pr.fix_fi_eq(x, st, hfix))),
      pr.fix_fi_le_next(x, st, hfix)))
  K.bool.case(U32.is_zero(Lg.St.free(st)),
    {Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool},
    hz => (
      +enx = Equal.trans(U32, Lg.St.next(st2), Bool.pick(U32, U32.is_zero(Lg.St.free(st)), U32.inc(nx), nx), U32.inc(nx),
        pr.make_next(st, r, v),
        Equal.cong(Bool, U32, z => Bool.pick(U32, z, U32.inc(nx), nx), U32.is_zero(Lg.St.free(st)), True{}, hz))
      +en_eq = Equal.cong(Bool, U32, z => Bool.pick(U32, z, nx, Lg.St.free(st)),
        U32.is_zero(Lg.St.free(st)), True{}, hz)
      +hinc = pr.u32_inc_nat_cap(nx, pr.fix_cap(x, st, hfix))
      +ek = Equal.trans(Nat, R.Mem.cells(st2), Nat.sub(1n+U32.to_nat(nx), U32.to_nat(fi)), 1n+R.Mem.cells(st),
        (
          %Equal.sym(U32, Lg.St.next(st2), U32.inc(nx), enx) :
            {Nat.sub(U32.to_nat(_), U32.to_nat(Lg.St.first(st2))) == Nat.sub(1n+U32.to_nat(nx), U32.to_nat(fi)) : Nat}
          %Equal.sym(U32, Lg.St.first(st2), fi, efi) :
            {Nat.sub(U32.to_nat(U32.inc(nx)), U32.to_nat(_)) == Nat.sub(1n+U32.to_nat(nx), U32.to_nat(fi)) : Nat}
          Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(fi)), U32.to_nat(U32.inc(nx)), 1n+U32.to_nat(nx), hinc)),
        pr.nat_sub_succ_l(U32.to_nat(fi), U32.to_nat(nx), hfi_le))
      +eadd = pr.nat_sub_add(U32.to_nat(fi), U32.to_nat(nx), hfi_le)
      +eiter = pr.u32_to_nat_inj(pr.u32_iter_inc(R.Mem.cells(st), fi), nx,
        Equal.trans(Nat, U32.to_nat(pr.u32_iter_inc(R.Mem.cells(st), fi)), Nat.add(U32.to_nat(fi), R.Mem.cells(st)), U32.to_nat(nx),
          pr.u32_iter_inc_nat(R.Mem.cells(st), fi, nx, (%Equal.sym(Nat, Nat.add(U32.to_nat(fi), R.Mem.cells(st)), U32.to_nat(nx), eadd) : N.Le(_, U32.to_nat(nx)); N.le_refl(U32.to_nat(nx)))),
          eadd))
      +efl_nx = Equal.trans(Bool, Hp.Fl(Cr.Cir.Cells.set(m, n, v), pr.u32_iter_inc(R.Mem.cells(st), fi), Mc.F.static()),
        Hp.Fl(Cr.Cir.Cells.set(m, n, v), n, Mc.F.static()), False{},
        Equal.cong(U32, Bool, z => Hp.Fl(Cr.Cir.Cells.set(m, n, v), z, Mc.F.static()),
          pr.u32_iter_inc(R.Mem.cells(st), fi), n,
          Equal.trans(U32, pr.u32_iter_inc(R.Mem.cells(st), fi), nx, n, eiter, Equal.sym(U32, n, nx, en_eq))),
        Equal.trans(Bool, Hp.Fl(Cr.Cir.Cells.set(m, n, v), n, Mc.F.static()),
          U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0), False{},
          Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0),
            Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, n, v), n), v, pr.cells_get_set_same(m, n, v)), hns))
      +est2 = Equal.trans(Nat, R.Stat(st2), R.Stat.go(1n+R.Mem.cells(st), Cr.Cir.Cells.set(m, n, v), fi),
        R.Stat.go(R.Mem.cells(st), Cr.Cir.Cells.set(m, n, v), fi),
        (
          %Equal.sym(Nat, R.Mem.cells(st2), 1n+R.Mem.cells(st), ek) :
            {R.Stat.go(_, m2, Lg.St.first(st2)) == R.Stat.go(1n+R.Mem.cells(st), Cr.Cir.Cells.set(m, n, v), fi) : Nat}
          %Equal.sym(Cr.Cir.Cells, m2, Cr.Cir.Cells.set(m, n, v), ecells) :
            {R.Stat.go(1n+R.Mem.cells(st), _, Lg.St.first(st2)) == R.Stat.go(1n+R.Mem.cells(st), Cr.Cir.Cells.set(m, n, v), fi) : Nat}
          Equal.cong(U32, Nat, z => R.Stat.go(1n+R.Mem.cells(st), Cr.Cir.Cells.set(m, n, v), z), Lg.St.first(st2), fi, efi)),
        Equal.trans(Nat, R.Stat.go(1n+R.Mem.cells(st), Cr.Cir.Cells.set(m, n, v), fi),
          Nat.add(R.Stat.go(R.Mem.cells(st), Cr.Cir.Cells.set(m, n, v), fi), 0n),
          R.Stat.go(R.Mem.cells(st), Cr.Cir.Cells.set(m, n, v), fi),
          Equal.trans(Nat, R.Stat.go(1n+R.Mem.cells(st), Cr.Cir.Cells.set(m, n, v), fi),
            Nat.add(R.Stat.go(R.Mem.cells(st), Cr.Cir.Cells.set(m, n, v), fi),
              Bool.pick(Nat, Hp.Fl(Cr.Cir.Cells.set(m, n, v), pr.u32_iter_inc(R.Mem.cells(st), fi), Mc.F.static()), 1n, 0n)),
            Nat.add(R.Stat.go(R.Mem.cells(st), Cr.Cir.Cells.set(m, n, v), fi), 0n),
            pr.stat_go_snoc(R.Mem.cells(st), Cr.Cir.Cells.set(m, n, v), fi),
            Equal.cong(Bool, Nat, z => Nat.add(R.Stat.go(R.Mem.cells(st), Cr.Cir.Cells.set(m, n, v), fi), Bool.pick(Nat, z, 1n, 0n)),
              Hp.Fl(Cr.Cir.Cells.set(m, n, v), pr.u32_iter_inc(R.Mem.cells(st), fi), Mc.F.static()), False{}, efl_nx)),
          N.add_zero(R.Stat.go(R.Mem.cells(st), Cr.Cir.Cells.set(m, n, v), fi))))
      pr.nat_le_from_T(R.Stat(st2), R.Stat(st),
        (%Equal.sym(Nat, R.Stat(st2), R.Stat.go(R.Mem.cells(st), Cr.Cir.Cells.set(m, n, v), fi), est2) : N.Le(_, R.Stat(st));
          pr.stat_go_le_put(R.Mem.cells(st), m, n, v, fi, hns)))),
    hnz => (
      +enx = Equal.trans(U32, Lg.St.next(st2), Bool.pick(U32, U32.is_zero(Lg.St.free(st)), U32.inc(nx), nx), nx,
        pr.make_next(st, r, v),
        Equal.cong(Bool, U32, z => Bool.pick(U32, z, U32.inc(nx), nx), U32.is_zero(Lg.St.free(st)), False{}, hnz))
      +ek = {(
        %Equal.sym(U32, Lg.St.next(st2), nx, enx) : {Nat.sub(U32.to_nat(_), U32.to_nat(Lg.St.first(st2))) == R.Mem.cells(st) : Nat}
        Equal.cong(U32, Nat, z => Nat.sub(U32.to_nat(nx), U32.to_nat(z)), Lg.St.first(st2), fi, efi)) :
        {R.Mem.cells(st2) == R.Mem.cells(st) : Nat}}
      +est2 = {(
        %Equal.sym(Nat, R.Mem.cells(st2), R.Mem.cells(st), ek) :
          {R.Stat.go(_, m2, Lg.St.first(st2)) == R.Stat.go(R.Mem.cells(st), Cr.Cir.Cells.set(m, n, v), fi) : Nat}
        %Equal.sym(Cr.Cir.Cells, m2, Cr.Cir.Cells.set(m, n, v), ecells) :
          {R.Stat.go(R.Mem.cells(st), _, Lg.St.first(st2)) == R.Stat.go(R.Mem.cells(st), Cr.Cir.Cells.set(m, n, v), fi) : Nat}
        Equal.cong(U32, Nat, z => R.Stat.go(R.Mem.cells(st), Cr.Cir.Cells.set(m, n, v), z), Lg.St.first(st2), fi, efi)) :
        {R.Stat(st2) == R.Stat.go(R.Mem.cells(st), Cr.Cir.Cells.set(m, n, v), fi) : Nat}}
      pr.nat_le_from_T(R.Stat(st2), R.Stat(st),
        (%Equal.sym(Nat, R.Stat(st2), R.Stat.go(R.Mem.cells(st), Cr.Cir.Cells.set(m, n, v), fi), est2) : N.Le(_, R.Stat(st));
          pr.stat_go_le_put(R.Mem.cells(st), m, n, v, fi, hns)))))

# Hw helpers
def pr.nat_le_max_l(a: Nat, b: Nat) -> N.Le(a, Nat.max(a, b)):
  match a b:
    case 0n b:
      N.le_zero(b)
    case 1n+ap 0n:
      N.le_refl(ap)
    case 1n+ap 1n+bp:
      pr.nat_le_max_l(ap, bp)

def pr.nat_le_max_r(a: Nat, b: Nat) -> N.Le(b, Nat.max(a, b)):
  match a b:
    case 0n b:
      N.le_refl(b)
    case 1n+ap 0n:
      N.le_zero(1n+ap)
    case 1n+ap 1n+bp:
      pr.nat_le_max_r(ap, bp)

def pr.hw_make(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hs: {Hp.Room(x, st, L) == True{} : Bool}) ->
  {R.Hw(st, R.Make.st(st, r, v), Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool}:
  +st2 = R.Make.st(st, r, v)
  +nx = Lg.St.next(st)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  K.bool.case(U32.is_zero(Lg.St.free(st)),
    {R.Hw(st, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool},
    hz => (
      +enx = Equal.trans(U32, Lg.St.next(st2), Bool.pick(U32, U32.is_zero(Lg.St.free(st)), U32.inc(nx), nx), U32.inc(nx),
        pr.make_next(st, r, v),
        Equal.cong(Bool, U32, z => Bool.pick(U32, z, U32.inc(nx), nx), U32.is_zero(Lg.St.free(st)), True{}, hz))
      +e1 = Equal.trans(Nat, U32.to_nat(Lg.St.next(st2)), 1n+U32.to_nat(nx), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
        Equal.trans(Nat, U32.to_nat(Lg.St.next(st2)), U32.to_nat(U32.inc(nx)), 1n+U32.to_nat(nx),
          Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(st2), U32.inc(nx), enx),
          pr.u32_inc_nat_cap(nx, pr.fix_cap(x, st, hfix))),
        Equal.trans(Nat, 1n+U32.to_nat(nx), Nat.add(U32.to_nat(nx), 1n), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
          pr.nat_add_comm(1n, U32.to_nat(nx)),
          pr.room_zero_next(x, st, L, hs, hz)))
      pr.nat_le_from_T(U32.to_nat(Lg.St.next(st2)), Nat.max(U32.to_nat(nx), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L))),
        (%Equal.sym(Nat, U32.to_nat(Lg.St.next(st2)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)), e1) :
          N.Le(_, Nat.max(U32.to_nat(nx), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L))));
          pr.nat_le_max_r(U32.to_nat(nx), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))))),
    hnz => (
      +enx = Equal.trans(U32, Lg.St.next(st2), Bool.pick(U32, U32.is_zero(Lg.St.free(st)), U32.inc(nx), nx), nx,
        pr.make_next(st, r, v),
        Equal.cong(Bool, U32, z => Bool.pick(U32, z, U32.inc(nx), nx), U32.is_zero(Lg.St.free(st)), False{}, hnz))
      pr.nat_le_from_T(U32.to_nat(Lg.St.next(st2)), Nat.max(U32.to_nat(nx), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L))),
        (%Equal.sym(U32, Lg.St.next(st2), nx, enx) :
          N.Le(U32.to_nat(_), Nat.max(U32.to_nat(nx), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L))));
          pr.nat_le_max_l(U32.to_nat(nx), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))))))

# H preserved under St.set(st, r, v) when r != free, r != sp
def pr.st_set_reg_ne(+st: Cr.Cir.State, +r: Nat, +q: Nat, +v: U32,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hne: {Nat.is_eq(r, q) == False{} : Bool}) ->
  {Lg.St.reg(Lg.St.set(st, r, v), q) == Lg.St.reg(st, q) : U32}:
  Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(Lg.St.set(st, r, v), q), Lg.Reg(st, q),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.set(st, r, v), q),
      Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{v}, Lg.Reg(st, q)),
      Lg.Reg(st, q), Lg.reg.set(st, r, v, q, hr),
      Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{v}, Lg.Reg(st, q)),
        Nat.is_eq(r, q), False{}, hne)))

def pr.st_set_reg_eq(+st: Cr.Cir.State, +r: Nat, +v: U32,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Lg.Reg(Lg.St.set(st, r, v), r) == Some{v} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.set(st, r, v), r),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, r), Some{v}, Lg.Reg(st, r)),
    Some{v}, Lg.reg.set(st, r, v, r, hr),
    Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{v}, Lg.Reg(st, r)),
      Nat.is_eq(r, r), True{}, K.nat.is_eq_refl(r)))

def pr.own_set(+x: Hp.Cx, st: Cr.Cir.State, +r: Nat, +v: U32, +c: U32) ->
  {Hp.V.own(x, Lg.St.set(st, r, v), c) == Hp.V.own(x, st, c) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.all_own_set(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +r: Nat, +v: U32) ->
  {Hp.V.all.own(cs, x, Lg.St.set(st, r, v)) == Hp.V.all.own(cs, x, st) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      %Equal.sym(Bool, Hp.V.own(x, Lg.St.set(st, r, v), c), Hp.V.own(x, st, c), pr.own_set(x, st, r, v, c)) :
        {Bool.and(_, Hp.V.all.own(rest, x, Lg.St.set(st, r, v))) == Bool.and(Hp.V.own(x, st, c), Hp.V.all.own(rest, x, st)) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(Hp.V.own(x, st, c), z),
        Hp.V.all.own(rest, x, Lg.St.set(st, r, v)), Hp.V.all.own(rest, x, st), pr.all_own_set(rest, x, st, r, v))

def pr.in_set(+x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: U32, +c: U32) ->
  {Hp.V.in(x, Lg.St.set(st, r, v), L, c) == Hp.V.in(x, st, L, c) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.all_in_set(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: U32) ->
  {Hp.V.all.in(cs, x, Lg.St.set(st, r, v), L) == Hp.V.all.in(cs, x, st, L) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      %Equal.sym(Bool, Hp.V.in(x, Lg.St.set(st, r, v), L, c), Hp.V.in(x, st, L, c), pr.in_set(x, st, L, r, v, c)) :
        {Bool.and(_, Hp.V.all.in(rest, x, Lg.St.set(st, r, v), L)) == Bool.and(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L)) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(Hp.V.in(x, st, L, c), z),
        Hp.V.all.in(rest, x, Lg.St.set(st, r, v), L), Hp.V.all.in(rest, x, st, L), pr.all_in_set(rest, x, st, L, r, v))

def pr.clo_go_set(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: U32) ->
  {Hp.Clo.go(cs, x, Lg.St.set(st, r, v), L) == Hp.Clo.go(cs, x, st, L) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +ep = Equal.cong(Cr.Cir.Cells, List<&2, U32>, z => Hp.Ptrs(z, c), Lg.St.cells(Lg.St.set(st, r, v)), Lg.St.cells(st), Lg.cells.set(st, r, v))
      +eh = Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(Lg.St.cells(Lg.St.set(st, r, v)), c), x, Lg.St.set(st, r, v), L),
        Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, Lg.St.set(st, r, v), L), Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L),
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, Lg.St.set(st, r, v), L),
          Hp.Ptrs(Lg.St.cells(Lg.St.set(st, r, v)), c), Hp.Ptrs(Lg.St.cells(st), c), ep),
        pr.all_in_set(Hp.Ptrs(Lg.St.cells(st), c), x, st, L, r, v))
      %Equal.sym(Bool, Hp.V.all.in(Hp.Ptrs(Lg.St.cells(Lg.St.set(st, r, v)), c), x, Lg.St.set(st, r, v), L),
        Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L), eh) :
        {Bool.and(_, Hp.Clo.go(rest, x, Lg.St.set(st, r, v), L)) == Bool.and(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L), Hp.Clo.go(rest, x, st, L)) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L), z),
        Hp.Clo.go(rest, x, Lg.St.set(st, r, v), L), Hp.Clo.go(rest, x, st, L), pr.clo_go_set(rest, x, st, L, r, v))

def pr.rt_one_set(+x: Hp.Cx, st: Cr.Cir.State, +r: Nat, +v: U32, +c: U32, +d: Nat, +t: Bk.Term) ->
  {((Hp.V.own(x, Lg.St.set(st, r, v), c) || Hp.V.img(x, Lg.St.cells(Lg.St.set(st, r, v)), c)) &&
    Cr.Cir.is_cell(c, Lg.St.image(Lg.St.set(st, r, v)), Lg.St.first(Lg.St.set(st, r, v)), Lg.St.next(Lg.St.set(st, r, v))) &&
    Hp.V.held.at(x, Lg.St.set(st, r, v), c, d, t)) ==
   ((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) &&
    Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    Hp.V.held.at(x, st, c, d, t)) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.rts_set(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st: Cr.Cir.State, +r: Nat, +v: U32) ->
  {Hp.Rts(rs, x, Lg.St.set(st, r, v)) == Hp.Rts(rs, x, st) : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, +d, +t}, +rest}:
      %Equal.sym(Bool,
        (Hp.V.own(x, Lg.St.set(st, r, v), c) || Hp.V.img(x, Lg.St.cells(Lg.St.set(st, r, v)), c)) &&
          Cr.Cir.is_cell(c, Lg.St.image(Lg.St.set(st, r, v)), Lg.St.first(Lg.St.set(st, r, v)), Lg.St.next(Lg.St.set(st, r, v))) &&
          Hp.V.held.at(x, Lg.St.set(st, r, v), c, d, t),
        (Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) &&
          Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
          Hp.V.held.at(x, st, c, d, t), pr.rt_one_set(x, st, r, v, c, d, t)) :
        {Bool.and(_, Hp.Rts(rest, x, Lg.St.set(st, r, v))) ==
          Bool.and((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) &&
            Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
            Hp.V.held.at(x, st, c, d, t), Hp.Rts(rest, x, st)) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) &&
        Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && Hp.V.held.at(x, st, c, d, t), z),
        Hp.Rts(rest, x, Lg.St.set(st, r, v)), Hp.Rts(rest, x, st), pr.rts_set(rest, x, st, r, v))

def pr.fr_one_set(+x: Hp.Cx, st: Cr.Cir.State, +r: Nat, +v: U32, +c: U32, fr: A.AF) ->
  {(Hp.V.own(x, Lg.St.set(st, r, v), c) &&
    Cr.Cir.is_cell(c, Lg.St.image(Lg.St.set(st, r, v)), Lg.St.first(Lg.St.set(st, r, v)), Lg.St.next(Lg.St.set(st, r, v))) &&
    Hp.V.frame(x, Lg.St.set(st, r, v), c, fr)) ==
   (Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && Hp.V.frame(x, st, c, fr)) : Bool}:
  match st fr:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} A.AF{kind, _, _, _, _}:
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

def pr.frs_go_set(fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +r: Nat, +v: U32) ->
  {Hp.Frs.go(fs, x, Lg.St.set(st, r, v), c) == Hp.Frs.go(fs, x, st, c) : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{+fr, +rest}:
      +ef1 = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(1n, z, c), Lg.St.cells(Lg.St.set(st, r, v)), Lg.St.cells(st), Lg.cells.set(st, r, v))
      +et = Equal.trans(Bool, Hp.Frs.go(rest, x, Lg.St.set(st, r, v), Hp.Fd(1n, Lg.St.cells(Lg.St.set(st, r, v)), c)),
        Hp.Frs.go(rest, x, Lg.St.set(st, r, v), Hp.Fd(1n, Lg.St.cells(st), c)),
        Hp.Frs.go(rest, x, st, Hp.Fd(1n, Lg.St.cells(st), c)),
        Equal.cong(U32, Bool, z => Hp.Frs.go(rest, x, Lg.St.set(st, r, v), z),
          Hp.Fd(1n, Lg.St.cells(Lg.St.set(st, r, v)), c), Hp.Fd(1n, Lg.St.cells(st), c), ef1),
        pr.frs_go_set(rest, x, st, Hp.Fd(1n, Lg.St.cells(st), c), r, v))
      %Equal.sym(Bool,
        Hp.V.own(x, Lg.St.set(st, r, v), c) &&
          Cr.Cir.is_cell(c, Lg.St.image(Lg.St.set(st, r, v)), Lg.St.first(Lg.St.set(st, r, v)), Lg.St.next(Lg.St.set(st, r, v))) &&
          Hp.V.frame(x, Lg.St.set(st, r, v), c, fr),
        Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && Hp.V.frame(x, st, c, fr),
        pr.fr_one_set(x, st, r, v, c, fr)) :
        {Bool.and(_, Hp.Frs.go(rest, x, Lg.St.set(st, r, v), Hp.Fd(1n, Lg.St.cells(Lg.St.set(st, r, v)), c))) ==
          Bool.and(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && Hp.V.frame(x, st, c, fr),
            Hp.Frs.go(rest, x, st, Hp.Fd(1n, Lg.St.cells(st), c))) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        Hp.V.frame(x, st, c, fr), z),
        Hp.Frs.go(rest, x, Lg.St.set(st, r, v), Hp.Fd(1n, Lg.St.cells(Lg.St.set(st, r, v)), c)),
        Hp.Frs.go(rest, x, st, Hp.Fd(1n, Lg.St.cells(st), c)), et)

def pr.ch_one_set(+x: Hp.Cx, st: Cr.Cir.State, +r: Nat, +v: U32, +c: U32, +ag: A.Ag) ->
  {(Hp.V.own(x, Lg.St.set(st, r, v), c) &&
    Cr.Cir.is_cell(c, Lg.St.image(Lg.St.set(st, r, v)), Lg.St.first(Lg.St.set(st, r, v)), Lg.St.next(Lg.St.set(st, r, v))) &&
    Bool.not(Hp.Fl(Lg.St.cells(Lg.St.set(st, r, v)), c, Mc.F.static())) &&
    U32.is_eq(Hp.Tg(Lg.St.cells(Lg.St.set(st, r, v)), c), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(Lg.St.cells(Lg.St.set(st, r, v)), c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
    Hp.V.beq(Hp.Fl(Lg.St.cells(Lg.St.set(st, r, v)), c, Mc.F.known()), Hp.V.ag.k(ag)) &&
    Hp.V.held.at(x, Lg.St.set(st, r, v), Hp.Fd(2n, Lg.St.cells(Lg.St.set(st, r, v)), c), 0n, Hp.V.ag.t(ag))) ==
   (Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    Bool.not(Hp.Fl(Lg.St.cells(st), c, Mc.F.static())) &&
    U32.is_eq(Hp.Tg(Lg.St.cells(st), c), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(Lg.St.cells(st), c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
    Hp.V.beq(Hp.Fl(Lg.St.cells(st), c, Mc.F.known()), Hp.V.ag.k(ag)) &&
    Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), c), 0n, Hp.V.ag.t(ag))) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.chs_go_set(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +r: Nat, +v: U32) ->
  {Hp.Chs.go(as, x, Lg.St.set(st, r, v), c) == Hp.Chs.go(as, x, st, c) : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{+ag, +rest}:
      +s2 = Lg.St.set(st, r, v)
      +m1 = Lg.St.cells(st)
      +m2 = Lg.St.cells(s2)
      +ef1 = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(1n, z, c), m2, m1, Lg.cells.set(st, r, v))
      +et = Equal.trans(Bool, Hp.Chs.go(rest, x, s2, Hp.Fd(1n, m2, c)),
        Hp.Chs.go(rest, x, s2, Hp.Fd(1n, m1, c)),
        Hp.Chs.go(rest, x, st, Hp.Fd(1n, m1, c)),
        Equal.cong(U32, Bool, z => Hp.Chs.go(rest, x, s2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c), ef1),
        pr.chs_go_set(rest, x, st, Hp.Fd(1n, m1, c), r, v))
      %Equal.sym(Bool,
        Hp.V.own(x, s2, c) && Cr.Cir.is_cell(c, Lg.St.image(s2), Lg.St.first(s2), Lg.St.next(s2)) &&
          Bool.not(Hp.Fl(m2, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, c), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(m2, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
          Hp.V.beq(Hp.Fl(m2, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
          Hp.V.held.at(x, s2, Hp.Fd(2n, m2, c), 0n, Hp.V.ag.t(ag)),
        Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
          Bool.not(Hp.Fl(m1, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m1, c), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
          Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
          Hp.V.held.at(x, st, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag)),
        pr.ch_one_set(x, st, r, v, c, ag)) :
        {Bool.and(_, Hp.Chs.go(rest, x, s2, Hp.Fd(1n, m2, c))) ==
          Bool.and(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
            Bool.not(Hp.Fl(m1, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m1, c), Mc.K.arg()) &&
            U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
            Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
            Hp.V.held.at(x, st, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag)),
            Hp.Chs.go(rest, x, st, Hp.Fd(1n, m1, c))) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        Bool.not(Hp.Fl(m1, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m1, c), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
        Hp.V.held.at(x, st, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag)), z),
        Hp.Chs.go(rest, x, s2, Hp.Fd(1n, m2, c)), Hp.Chs.go(rest, x, st, Hp.Fd(1n, m1, c)), et)

def pr.chs_all_set(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +r: Nat, +v: U32) ->
  {Hp.Chs.all(chs, x, Lg.St.set(st, r, v)) == Hp.Chs.all(chs, x, st) : Bool}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      %Equal.sym(Bool, Hp.Chs.go(as, x, Lg.St.set(st, r, v), c), Hp.Chs.go(as, x, st, c), pr.chs_go_set(as, x, st, c, r, v)) :
        {Bool.and(_, Hp.Chs.all(rest, x, Lg.St.set(st, r, v))) == Bool.and(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st)) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(Hp.Chs.go(as, x, st, c), z),
        Hp.Chs.all(rest, x, Lg.St.set(st, r, v)), Hp.Chs.all(rest, x, st), pr.chs_all_set(rest, x, st, r, v))

def pr.vcells_set(st: Cr.Cir.State, +r: Nat, +v: U32, +c: U32) ->
  {Hp.V.cells(U32.to_nat(Lg.St.next(Lg.St.set(st, r, v))), Lg.St.cells(Lg.St.set(st, r, v)), c) ==
   Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c) : List<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.vcells_ptrs_set(ps: List<&2, U32>, +st: Cr.Cir.State, +r: Nat, +v: U32) ->
  {Hp.V.cells.ptrs(ps, Lg.St.set(st, r, v)) == Hp.V.cells.ptrs(ps, st) : List<&2, U32>}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(Lg.St.set(st, r, v))), Lg.St.cells(Lg.St.set(st, r, v)), p),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), pr.vcells_set(st, r, v, p)) :
        {List.append(&2, U32, _, Hp.V.cells.ptrs(rest, Lg.St.set(st, r, v))) ==
          List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), Hp.V.cells.ptrs(rest, st)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), z),
        Hp.V.cells.ptrs(rest, Lg.St.set(st, r, v)), Hp.V.cells.ptrs(rest, st), pr.vcells_ptrs_set(rest, st, r, v))

def pr.rts_cells_set(rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +r: Nat, +v: U32) ->
  {Hp.Rts.cells(rs, Lg.St.set(st, r, v)) == Hp.Rts.cells(rs, st) : List<&2, U32>}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, _, _}, +rest}:
      %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(Lg.St.set(st, r, v))), Lg.St.cells(Lg.St.set(st, r, v)), c),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), pr.vcells_set(st, r, v, c)) :
        {List.append(&2, U32, _, Hp.Rts.cells(rest, Lg.St.set(st, r, v))) ==
          List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.Rts.cells(rest, st)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), z),
        Hp.Rts.cells(rest, Lg.St.set(st, r, v)), Hp.Rts.cells(rest, st), pr.rts_cells_set(rest, st, r, v))

def pr.frs_cells_set(fs: List<&2, A.AF>, +st: Cr.Cir.State, +c: U32, +r: Nat, +v: U32) ->
  {Hp.Frs.cells(fs, Lg.St.set(st, r, v), c) == Hp.Frs.cells(fs, st, c) : List<&2, U32>}:
  match fs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      +ep = Equal.cong(Cr.Cir.Cells, List<&2, U32>, z => Hp.Ptrs(z, c), Lg.St.cells(Lg.St.set(st, r, v)), Lg.St.cells(st), Lg.cells.set(st, r, v))
      +ef1 = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(1n, z, c), Lg.St.cells(Lg.St.set(st, r, v)), Lg.St.cells(st), Lg.cells.set(st, r, v))
      +eh = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(Lg.St.set(st, r, v)), c), Lg.St.set(st, r, v)),
        Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), Lg.St.set(st, r, v)), Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, Lg.St.set(st, r, v)),
          Hp.Ptrs(Lg.St.cells(Lg.St.set(st, r, v)), c), Hp.Ptrs(Lg.St.cells(st), c), ep),
        pr.vcells_ptrs_set(Hp.Ptrs(Lg.St.cells(st), c), st, r, v))
      +et = Equal.trans(List<&2, U32>, Hp.Frs.cells(rest, Lg.St.set(st, r, v), Hp.Fd(1n, Lg.St.cells(Lg.St.set(st, r, v)), c)),
        Hp.Frs.cells(rest, Lg.St.set(st, r, v), Hp.Fd(1n, Lg.St.cells(st), c)),
        Hp.Frs.cells(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)),
        Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(rest, Lg.St.set(st, r, v), z),
          Hp.Fd(1n, Lg.St.cells(Lg.St.set(st, r, v)), c), Hp.Fd(1n, Lg.St.cells(st), c), ef1),
        pr.frs_cells_set(rest, st, Hp.Fd(1n, Lg.St.cells(st), c), r, v))
      %Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(Lg.St.set(st, r, v)), c), Lg.St.set(st, r, v)),
        Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), eh) :
        {Con{c, List.append(&2, U32, _, Hp.Frs.cells(rest, Lg.St.set(st, r, v), Hp.Fd(1n, Lg.St.cells(Lg.St.set(st, r, v)), c)))} ==
          Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), z)},
        Hp.Frs.cells(rest, Lg.St.set(st, r, v), Hp.Fd(1n, Lg.St.cells(Lg.St.set(st, r, v)), c)),
        Hp.Frs.cells(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)), et)

def pr.chs_cells_go_set(as: List<&2, A.Ag>, +st: Cr.Cir.State, +c: U32, +r: Nat, +v: U32) ->
  {Hp.Chs.cells.go(as, Lg.St.set(st, r, v), c) == Hp.Chs.cells.go(as, st, c) : List<&2, U32>}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      +ep = Equal.cong(Cr.Cir.Cells, List<&2, U32>, z => Hp.Ptrs(z, c), Lg.St.cells(Lg.St.set(st, r, v)), Lg.St.cells(st), Lg.cells.set(st, r, v))
      +ef1 = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(1n, z, c), Lg.St.cells(Lg.St.set(st, r, v)), Lg.St.cells(st), Lg.cells.set(st, r, v))
      +eh = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(Lg.St.set(st, r, v)), c), Lg.St.set(st, r, v)),
        Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), Lg.St.set(st, r, v)), Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, Lg.St.set(st, r, v)),
          Hp.Ptrs(Lg.St.cells(Lg.St.set(st, r, v)), c), Hp.Ptrs(Lg.St.cells(st), c), ep),
        pr.vcells_ptrs_set(Hp.Ptrs(Lg.St.cells(st), c), st, r, v))
      +et = Equal.trans(List<&2, U32>, Hp.Chs.cells.go(rest, Lg.St.set(st, r, v), Hp.Fd(1n, Lg.St.cells(Lg.St.set(st, r, v)), c)),
        Hp.Chs.cells.go(rest, Lg.St.set(st, r, v), Hp.Fd(1n, Lg.St.cells(st), c)),
        Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)),
        Equal.cong(U32, List<&2, U32>, z => Hp.Chs.cells.go(rest, Lg.St.set(st, r, v), z),
          Hp.Fd(1n, Lg.St.cells(Lg.St.set(st, r, v)), c), Hp.Fd(1n, Lg.St.cells(st), c), ef1),
        pr.chs_cells_go_set(rest, st, Hp.Fd(1n, Lg.St.cells(st), c), r, v))
      %Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(Lg.St.set(st, r, v)), c), Lg.St.set(st, r, v)),
        Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), eh) :
        {Con{c, List.append(&2, U32, _, Hp.Chs.cells.go(rest, Lg.St.set(st, r, v), Hp.Fd(1n, Lg.St.cells(Lg.St.set(st, r, v)), c)))} ==
          Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), z)},
        Hp.Chs.cells.go(rest, Lg.St.set(st, r, v), Hp.Fd(1n, Lg.St.cells(Lg.St.set(st, r, v)), c)),
        Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)), et)

def pr.chs_cells_set(chs: List<&2, Hp.Ch>, +st: Cr.Cir.State, +r: Nat, +v: U32) ->
  {Hp.Chs.cells(chs, Lg.St.set(st, r, v)) == Hp.Chs.cells(chs, st) : List<&2, U32>}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      %Equal.sym(List<&2, U32>, Hp.Chs.cells.go(as, Lg.St.set(st, r, v), c), Hp.Chs.cells.go(as, st, c),
        pr.chs_cells_go_set(as, st, c, r, v)) :
        {List.append(&2, U32, _, Hp.Chs.cells(rest, Lg.St.set(st, r, v))) ==
          List.append(&2, U32, Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.cells.go(as, st, c), z),
        Hp.Chs.cells(rest, Lg.St.set(st, r, v)), Hp.Chs.cells(rest, st), pr.chs_cells_set(rest, st, r, v))

def pr.part_of_set(mf: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: U32) ->
  {Hp.Part.of(mf, x, Lg.St.set(st, r, v), L) == Hp.Part.of(mf, x, st, L) : Bool}:
  match mf:
    case None{}:
      {==}
    case Some{+F}:
      +all = List.append(&2, U32, L, F)
      %Equal.sym(Bool, Hp.V.all.own(all, x, Lg.St.set(st, r, v)), Hp.V.all.own(all, x, st),
        pr.all_own_set(all, x, st, r, v)) :
        {(Hp.V.nodup(all) && _ && Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(Lg.St.set(st, r, v))), U32.to_nat(Hp.Cx.fi(x))))) ==
          (Hp.V.nodup(all) && Hp.V.all.own(all, x, st) && Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))))) : Bool}
      Equal.cong(U32, Bool, z => Hp.V.nodup(all) && Hp.V.all.own(all, x, st) &&
        Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(z), U32.to_nat(Hp.Cx.fi(x)))),
        Lg.St.next(Lg.St.set(st, r, v)), Lg.St.next(st), Lg.next.set(st, r, v))

def pr.room_set_eq(+x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: U32) ->
  {Hp.Room(x, Lg.St.set(st, r, v), L) == Hp.Room(x, st, L) : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s1 = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +s2 = Lg.St.set(s1, r, v)
      +enr = Lg.nregs.set(s1, r, v)
      +F = Hp.Free.list(U32.to_nat(next), cells, free)
      +epart = pr.part_of_set(F, x, s1, L, r, v)
      +efix = Equal.cong(Nat, Bool, z => Hp.ImgOK(x, cells) && U32.is_eq(Hp.Cx.im(x), image) && U32.is_eq(Hp.Cx.fi(x), first) &&
        U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), next) && U32.is_le(next, 268435456) &&
        Nat.is_eq(z, Mc.Mach.regs()) && U32.is_zero(outn) && Hp.V.no_out(out) &&
        (U32.is_zero(free) || Cr.Cir.is_cell(free, image, first, next)),
        Lg.St.nregs(s2), Lg.St.nregs(s1), enr)
      %Equal.sym(Bool, Hp.Part(x, s2, L), Hp.Part(x, s1, L), epart) :
        {Bool.and(_, Hp.Fix(x, s2)) == Bool.and(Hp.Part(x, s1, L), Hp.Fix(x, s1)) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(Hp.Part(x, s1, L), z), Hp.Fix(x, s2), Hp.Fix(x, s1), efix)

def pr.h_set_eq(+x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +r: Nat, +v: U32,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hnsp: {Nat.is_eq(r, Mc.R.sp()) == False{} : Bool}) ->
  {Hp.H(x, Lg.St.set(st, r, v), L, rs, fs, chs) == Hp.H(x, st, L, rs, fs, chs) : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s1 = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +s2 = Lg.St.set(s1, r, v)
      +esp = pr.st_set_reg_ne(s1, r, Mc.R.sp(), v, hr, hnsp)
      +eroom = pr.room_set_eq(x, s1, L, r, v)
      +eclo = pr.clo_go_set(L, x, s1, L, r, v)
      +erts = pr.rts_set(rs, x, s1, r, v)
      +efrs_g = Equal.trans(Bool, Hp.Frs.go(fs, x, s2, Lg.St.reg(s2, Mc.R.sp())),
        Hp.Frs.go(fs, x, s2, Lg.St.reg(s1, Mc.R.sp())), Hp.Frs.go(fs, x, s1, Lg.St.reg(s1, Mc.R.sp())),
        Equal.cong(U32, Bool, z => Hp.Frs.go(fs, x, s2, z), Lg.St.reg(s2, Mc.R.sp()), Lg.St.reg(s1, Mc.R.sp()), esp),
        pr.frs_go_set(fs, x, s1, Lg.St.reg(s1, Mc.R.sp()), r, v))
      +efrs_n = Equal.cong(U32, Bool, z => Hp.V.nodup(Hp.Frs.nodes(fs, cells, z)),
        Lg.St.reg(s2, Mc.R.sp()), Lg.St.reg(s1, Mc.R.sp()), esp)
      +efrs = {(
        %Equal.sym(Bool, Hp.Frs.go(fs, x, s2, Lg.St.reg(s2, Mc.R.sp())), Hp.Frs.go(fs, x, s1, Lg.St.reg(s1, Mc.R.sp())), efrs_g) :
          {Bool.and(_, Hp.V.nodup(Hp.Frs.nodes(fs, cells, Lg.St.reg(s2, Mc.R.sp())))) ==
            Bool.and(Hp.Frs.go(fs, x, s1, Lg.St.reg(s1, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, cells, Lg.St.reg(s1, Mc.R.sp())))) : Bool}
        Equal.cong(Bool, Bool, z => Bool.and(Hp.Frs.go(fs, x, s1, Lg.St.reg(s1, Mc.R.sp())), z),
          Hp.V.nodup(Hp.Frs.nodes(fs, cells, Lg.St.reg(s2, Mc.R.sp()))), Hp.V.nodup(Hp.Frs.nodes(fs, cells, Lg.St.reg(s1, Mc.R.sp()))), efrs_n)) :
        {Hp.Frs(fs, x, s2) == Hp.Frs(fs, x, s1) : Bool}}
      +echs = Equal.cong(Bool, Bool, z => z && Hp.V.nodup(Hp.Chs.nodes(chs, cells)),
        Hp.Chs.all(chs, x, s2), Hp.Chs.all(chs, x, s1), pr.chs_all_set(chs, x, s1, r, v))
      +efc = Equal.trans(List<&2, U32>, Hp.Frs.cells(fs, s2, Lg.St.reg(s2, Mc.R.sp())),
        Hp.Frs.cells(fs, s2, Lg.St.reg(s1, Mc.R.sp())), Hp.Frs.cells(fs, s1, Lg.St.reg(s1, Mc.R.sp())),
        Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(fs, s2, z), Lg.St.reg(s2, Mc.R.sp()), Lg.St.reg(s1, Mc.R.sp()), esp),
        pr.frs_cells_set(fs, s1, Lg.St.reg(s1, Mc.R.sp()), r, v))
      +eheld = {(
        %Equal.sym(List<&2, U32>, Hp.Rts.cells(rs, s2), Hp.Rts.cells(rs, s1), pr.rts_cells_set(rs, s1, r, v)) :
          {List.append(&2, U32, _, List.append(&2, U32, Hp.Frs.cells(fs, s2, Lg.St.reg(s2, Mc.R.sp())), Hp.Chs.cells(chs, s2))) ==
            Hp.V.held(s1, rs, fs, chs) : List<&2, U32>}
        %Equal.sym(List<&2, U32>, Hp.Frs.cells(fs, s2, Lg.St.reg(s2, Mc.R.sp())), Hp.Frs.cells(fs, s1, Lg.St.reg(s1, Mc.R.sp())), efc) :
          {List.append(&2, U32, Hp.Rts.cells(rs, s1), List.append(&2, U32, _, Hp.Chs.cells(chs, s2))) ==
            Hp.V.held(s1, rs, fs, chs) : List<&2, U32>}
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Rts.cells(rs, s1),
          List.append(&2, U32, Hp.Frs.cells(fs, s1, Lg.St.reg(s1, Mc.R.sp())), z)),
          Hp.Chs.cells(chs, s2), Hp.Chs.cells(chs, s1), pr.chs_cells_set(chs, s1, r, v))) :
        {Hp.V.held(s2, rs, fs, chs) == Hp.V.held(s1, rs, fs, chs) : List<&2, U32>}}
      +ecov = Equal.trans(Bool, Hp.Cov(x, s2, L, rs, fs, chs),
        Hp.Cov.go(L, cells, Hp.V.held(s1, rs, fs, chs)) && Hp.V.all.in(Hp.V.held(s1, rs, fs, chs), x, s2, L) && Nat.is_le(Hp.V.stat(L, cells), 6144n),
        Hp.Cov(x, s1, L, rs, fs, chs),
        Equal.cong(List<&2, U32>, Bool, z => Hp.Cov.go(L, cells, z) && Hp.V.all.in(z, x, s2, L) && Nat.is_le(Hp.V.stat(L, cells), 6144n),
          Hp.V.held(s2, rs, fs, chs), Hp.V.held(s1, rs, fs, chs), eheld),
        Equal.cong(Bool, Bool, z => Hp.Cov.go(L, cells, Hp.V.held(s1, rs, fs, chs)) && z && Nat.is_le(Hp.V.stat(L, cells), 6144n),
          Hp.V.all.in(Hp.V.held(s1, rs, fs, chs), x, s2, L), Hp.V.all.in(Hp.V.held(s1, rs, fs, chs), x, s1, L),
          pr.all_in_set(Hp.V.held(s1, rs, fs, chs), x, s1, L, r, v)))
      %Equal.sym(Bool, Hp.Room(x, s2, L), Hp.Room(x, s1, L), eroom) :
        {(_ && Hp.Cnt(cells, L, rs) && Hp.Clo(x, s2, L) && Hp.Rts(rs, x, s2) && Hp.Frs(fs, x, s2) && Hp.Chs(chs, x, s2) && Hp.Cov(x, s2, L, rs, fs, chs)) ==
          Hp.H(x, s1, L, rs, fs, chs) : Bool}
      %Equal.sym(Bool, Hp.Clo(x, s2, L), Hp.Clo(x, s1, L), eclo) :
        {(Hp.Room(x, s1, L) && Hp.Cnt(cells, L, rs) && _ && Hp.Rts(rs, x, s2) && Hp.Frs(fs, x, s2) && Hp.Chs(chs, x, s2) && Hp.Cov(x, s2, L, rs, fs, chs)) ==
          Hp.H(x, s1, L, rs, fs, chs) : Bool}
      %Equal.sym(Bool, Hp.Rts(rs, x, s2), Hp.Rts(rs, x, s1), erts) :
        {(Hp.Room(x, s1, L) && Hp.Cnt(cells, L, rs) && Hp.Clo(x, s1, L) && _ && Hp.Frs(fs, x, s2) && Hp.Chs(chs, x, s2) && Hp.Cov(x, s2, L, rs, fs, chs)) ==
          Hp.H(x, s1, L, rs, fs, chs) : Bool}
      %Equal.sym(Bool, Hp.Frs(fs, x, s2), Hp.Frs(fs, x, s1), efrs) :
        {(Hp.Room(x, s1, L) && Hp.Cnt(cells, L, rs) && Hp.Clo(x, s1, L) && Hp.Rts(rs, x, s1) && _ && Hp.Chs(chs, x, s2) && Hp.Cov(x, s2, L, rs, fs, chs)) ==
          Hp.H(x, s1, L, rs, fs, chs) : Bool}
      %Equal.sym(Bool, Hp.Chs(chs, x, s2), Hp.Chs(chs, x, s1), echs) :
        {(Hp.Room(x, s1, L) && Hp.Cnt(cells, L, rs) && Hp.Clo(x, s1, L) && Hp.Rts(rs, x, s1) && Hp.Frs(fs, x, s1) && _ && Hp.Cov(x, s2, L, rs, fs, chs)) ==
          Hp.H(x, s1, L, rs, fs, chs) : Bool}
      Equal.cong(Bool, Bool, z => Hp.Room(x, s1, L) && Hp.Cnt(cells, L, rs) && Hp.Clo(x, s1, L) && Hp.Rts(rs, x, s1) && Hp.Frs(fs, x, s1) && Hp.Chs(chs, x, s1) && z,
        Hp.Cov(x, s2, L, rs, fs, chs), Hp.Cov(x, s1, L, rs, fs, chs), ecov)

def pr.h_set(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +r: Nat, +v: U32,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hnsp: {Nat.is_eq(r, Mc.R.sp()) == False{} : Bool},
  +hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.H(x, Lg.St.set(st, r, v), L, rs, fs, chs) == True{} : Bool}:
  Equal.trans(Bool, Hp.H(x, Lg.St.set(st, r, v), L, rs, fs, chs), Hp.H(x, st, L, rs, fs, chs), True{},
    pr.h_set_eq(x, st, L, rs, fs, chs, r, v, hr, hnsp), hh)

def pr.mb_is_some(+r: Maybe<&2, U32>, +v: U32, +e: {r == Some{v} : Maybe<&2, U32>}) ->
  {I.Mb.is(r, v) == True{} : Bool}:
  Equal.trans(Bool, I.Mb.is(r, v), U32.is_eq(v, v), True{},
    Equal.cong(Maybe<&2, U32>, Bool, z => I.Mb.is(z, v), r, Some{v}, e), pr.u32_eq_refl(v))

def pr.or_f_l(a: Bool, +b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      K.bool.tf({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def pr.or_f_r(a: Bool, +b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.bool.tf({b == False{} : Bool}, h)
    case False{}:
      h

def pr.pair_elim(-A: Type, -B: Type, -G: Type, p: A & B, k: A -> B -> G) -> G:
  match p:
    case Tuple{a, b}:
      k(a, b)

def pr.pair_elim_eq(-T: Type, -x: T, -y: T, -B: Type, -G: Type, p: {x == y : T} & B,
  k: @+e: {x == y : T} -> B -> G) -> G:
  match p:
    case Tuple{+e, b}:
      k(e, b)

def pr.tot_nop(+funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, q: Q(st)) ->
  Lg.Tot.with(funcs, Cr.Cir.Stmt.nop{}, st, b, Q, Lg.No):
  Lg.tot.of_wp.go(funcs, False{}, Cr.Cir.Stmt.nop{}, st, b, h => s => Q(s), Lg.No, q)

def pr.tot_set(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  q: Q(Lg.St.set(st, r, v))) ->
  Lg.Tot.with(funcs, Cr.Cir.Stmt.set{r, e}, st, b, Q, Lg.No):
  Lg.tot.of_wp.go(funcs, False{}, Cr.Cir.Stmt.set{r, e}, st, b, h => s => Q(s), Lg.No,
    Lg.wp.set(r, e, st, b, h => s => Q(s), Lg.No, v, he, hr, q))

def pr.tot_store(+funcs: List<&2, Cr.Cir.Func>, +k: Nat, +c: Cr.Cir.Expr, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, +i: U32, +v: U32,
  +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>},
  +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool},
  q: Q(Lg.St.store(st, k, i, v))) ->
  Lg.Tot.with(funcs, Cr.Cir.Stmt.store{k, c, e}, st, b, Q, Lg.No):
  Lg.tot.of_wp.go(funcs, False{}, Cr.Cir.Stmt.store{k, c, e}, st, b, h => s => Q(s), Lg.No,
    Lg.wp.store(k, c, e, st, b, h => s => Q(s), Lg.No, i, v, hc, he, hi, q))

def pr.h_room(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.Room(x, st, L) == True{} : Bool}:
  pr.h_elim(x, st, L, rs, fs, chs, {Hp.Room(x, st, L) == True{} : Bool}, hh,
    hroom => hcnt => hclo => hrts => hfrs => hchs => hcov => hroom)

def pr.live_sub_all_in(xs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hsub: {R.Live.sub(xs, L) == True{} : Bool}) ->
  {Hp.V.all.in(xs, x, st, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L),
        K.bool.or_l(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c),
          K.bool.and_l(K.Mem(L, c), R.Live.sub(rest, L), hsub)),
        pr.live_sub_all_in(rest, x, st, L, K.bool.and_r(K.Mem(L, c), R.Live.sub(rest, L), hsub)))

# =============================================================================
# Section 6B: Proof of R.one.spec
# =============================================================================

def pr.one_post(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +c: U32, +t: Bk.Term,
  +hs: {Hp.H(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs) == True{} : Bool},
  +hn: {U32.is_le(Lg.St.next(R.Make.st(st, Mc.R.wa(), Cr.Cir.Cell{Mc.K.arg(), 0, c, 0})), 268435456) == True{} : Bool},
  +hsame: {R.Same(st, Lg.St.set(Lg.St.set(R.Make.st(st, Mc.R.wa(), Cr.Cir.Cell{Mc.K.arg(), 0, c, 0}),
    Mc.R.cenv(), R.Alloc.cell(st)), Mc.R.clen(), 1), R.One.scr()) == True{} : Bool}) ->
  &n:U32 -> &L2:List<&2, U32> -> {
    I.Mb.is(Lg.Reg(Lg.St.set(Lg.St.set(R.Make.st(st, Mc.R.wa(), Cr.Cir.Cell{Mc.K.arg(), 0, c, 0}),
      Mc.R.cenv(), R.Alloc.cell(st)), Mc.R.clen(), 1), Mc.R.wa()), n) &&
    I.Mb.is(Lg.Reg(Lg.St.set(Lg.St.set(R.Make.st(st, Mc.R.wa(), Cr.Cir.Cell{Mc.K.arg(), 0, c, 0}),
      Mc.R.cenv(), R.Alloc.cell(st)), Mc.R.clen(), 1), Mc.R.cenv()), n) &&
    I.Mb.is(Lg.Reg(Lg.St.set(Lg.St.set(R.Make.st(st, Mc.R.wa(), Cr.Cir.Cell{Mc.K.arg(), 0, c, 0}),
      Mc.R.cenv(), R.Alloc.cell(st)), Mc.R.clen(), 1), Mc.R.clen()), 1) &&
    Hp.H(x, Lg.St.set(Lg.St.set(R.Make.st(st, Mc.R.wa(), Cr.Cir.Cell{Mc.K.arg(), 0, c, 0}),
      Mc.R.cenv(), R.Alloc.cell(st)), Mc.R.clen(), 1), L2, rs, fs, Con{Hp.Ch{n, [A.Ag{Bk.Quan.Q0{}, False{}, t}]}, chs}) &&
    R.Kept(st, Lg.St.set(Lg.St.set(R.Make.st(st, Mc.R.wa(), Cr.Cir.Cell{Mc.K.arg(), 0, c, 0}),
      Mc.R.cenv(), R.Alloc.cell(st)), Mc.R.clen(), 1), L, R.One.scr()) &&
    Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L)) &&
    R.Hw(st, Lg.St.set(Lg.St.set(R.Make.st(st, Mc.R.wa(), Cr.Cir.Cell{Mc.K.arg(), 0, c, 0}),
      Mc.R.cenv(), R.Alloc.cell(st)), Mc.R.clen(), 1), Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) &&
    Nat.is_le(R.Stat(Lg.St.set(Lg.St.set(R.Make.st(st, Mc.R.wa(), Cr.Cir.Cell{Mc.K.arg(), 0, c, 0}),
      Mc.R.cenv(), R.Alloc.cell(st)), Mc.R.clen(), 1)), R.Stat(st)) == True{} : Bool}:
  +ag = {A.Ag{Bk.Quan.Q0{}, False{}, t} : A.Ag}
  +v = {Cr.Cir.Cell{Mc.K.arg(), 0, c, 0} : Cr.Cir.Cell}
  +n = R.Alloc.cell(st)
  +s1 = R.Make.st(st, Mc.R.wa(), v)
  +s2 = Lg.St.set(s1, Mc.R.cenv(), n)
  +s3 = Lg.St.set(s2, Mc.R.clen(), 1)
  +hroom = pr.h_room(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs, hs)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +enr0 = pr.fix_nregs(x, st, hfix)
  +enr1 = Equal.trans(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), Mc.Mach.regs(), pr.make_nregs(st, Mc.R.wa(), v), enr0)
  +enr2 = Equal.trans(Nat, Lg.St.nregs(s2), Lg.St.nregs(s1), Mc.Mach.regs(), Lg.nregs.set(s1, Mc.R.cenv(), n), enr1)
  +hlt_wa = Equal.trans(Bool, Nat.is_lt(Mc.R.wa(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.wa(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.wa(), z), Lg.St.nregs(st), Mc.Mach.regs(), enr0), {==})
  +hlt_ce = Equal.trans(Bool, Nat.is_lt(Mc.R.cenv(), Lg.St.nregs(s1)), Nat.is_lt(Mc.R.cenv(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.cenv(), z), Lg.St.nregs(s1), Mc.Mach.regs(), enr1), {==})
  +hlt_cl = Equal.trans(Bool, Nat.is_lt(Mc.R.clen(), Lg.St.nregs(s2)), Nat.is_lt(Mc.R.clen(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.clen(), z), Lg.St.nregs(s2), Mc.Mach.regs(), enr2), {==})
  +ewa1 = pr.make_reg_self(st, Mc.R.wa(), v, hlt_wa)
  +ewa2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.wa()), Lg.Reg(s1, Mc.R.wa()), Some{n},
    Lg.reg.set(s1, Mc.R.cenv(), n, Mc.R.wa(), hlt_ce), ewa1)
  +ewa3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.wa()), Lg.Reg(s2, Mc.R.wa()), Some{n},
    Lg.reg.set(s2, Mc.R.clen(), 1, Mc.R.wa(), hlt_cl), ewa2)
  +ece2 = pr.st_set_reg_eq(s1, Mc.R.cenv(), n, hlt_ce)
  +ece3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.cenv()), Lg.Reg(s2, Mc.R.cenv()), Some{n},
    Lg.reg.set(s2, Mc.R.clen(), 1, Mc.R.cenv(), hlt_cl), ece2)
  +ecl3 = pr.st_set_reg_eq(s2, Mc.R.clen(), 1, hlt_cl)
  +b1 = pr.mb_is_some(Lg.Reg(s3, Mc.R.wa()), n, ewa3)
  +b2 = pr.mb_is_some(Lg.Reg(s3, Mc.R.cenv()), n, ece3)
  +b3 = pr.mb_is_some(Lg.Reg(s3, Mc.R.clen()), 1, ecl3)
  +hh1 = R.h.arg(x, st, L, rs, fs, chs, Mc.R.wa(), ag, c, 0, [], hs, {==}, hn)
  +hh2 = pr.h_set(x, s1, Con{n, L}, rs, fs, Con{Hp.Ch{n, [ag]}, chs}, Mc.R.cenv(), n, hlt_ce, {==}, hh1)
  +b4 = pr.h_set(x, s2, Con{n, L}, rs, fs, Con{Hp.Ch{n, [ag]}, chs}, Mc.R.clen(), 1, hlt_cl, {==}, hh2)
  +ecells3 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s3), Lg.St.cells(s2), Lg.St.cells(s1),
    Lg.cells.set(s2, Mc.R.clen(), 1), Lg.cells.set(s1, Mc.R.cenv(), n))
  +hag = Equal.trans(Bool, Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(s3)),
    Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(s1)), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(L, Lg.St.cells(st), z), Lg.St.cells(s3), Lg.St.cells(s1), ecells3),
    pr.fresh_agree(L, x, st, L, Mc.R.wa(), v, hroom, pr.live_sub_all_in(L, x, st, L, pr.live_sub_refl(L))))
  +b5 = K.bool.and_i(Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(s3)), R.Same(st, s3, R.One.scr()), hag, hsame)
  +b6 = pr.nat_le_refl(1n+List.length(&2, U32, L))
  +enx3 = Equal.trans(U32, Lg.St.next(s3), Lg.St.next(s2), Lg.St.next(s1),
    Lg.next.set(s2, Mc.R.clen(), 1), Lg.next.set(s1, Mc.R.cenv(), n))
  +b7 = Equal.trans(Bool, R.Hw(st, s3, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    R.Hw(st, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), True{},
    Equal.cong(U32, Bool, z => Nat.is_le(U32.to_nat(z), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))),
      Lg.St.next(s3), Lg.St.next(s1), enx3),
    pr.hw_make(x, st, L, Mc.R.wa(), v, hroom))
  +estat3 = Equal.trans(Nat, R.Stat(s3), R.Stat(s2), R.Stat(s1),
    pr.stat_set(s2, Mc.R.clen(), 1), pr.stat_set(s1, Mc.R.cenv(), n))
  +b8 = Equal.trans(Bool, Nat.is_le(R.Stat(s3), R.Stat(st)), Nat.is_le(R.Stat(s1), R.Stat(st)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(z, R.Stat(st)), R.Stat(s3), R.Stat(s1), estat3),
    pr.stat_make_le(x, st, L, Mc.R.wa(), v, hroom, {==}))
  +p2 = K.bool.and_i(I.Mb.is(Lg.Reg(s3, Mc.R.wa()), n), I.Mb.is(Lg.Reg(s3, Mc.R.cenv()), n), b1, b2)
  +p3 = K.bool.and_i(I.Mb.is(Lg.Reg(s3, Mc.R.wa()), n) && I.Mb.is(Lg.Reg(s3, Mc.R.cenv()), n), I.Mb.is(Lg.Reg(s3, Mc.R.clen()), 1), p2, b3)
  +p4 = K.bool.and_i(I.Mb.is(Lg.Reg(s3, Mc.R.wa()), n) && I.Mb.is(Lg.Reg(s3, Mc.R.cenv()), n) && I.Mb.is(Lg.Reg(s3, Mc.R.clen()), 1),
    Hp.H(x, s3, Con{n, L}, rs, fs, Con{Hp.Ch{n, [ag]}, chs}), p3, b4)
  +p5 = K.bool.and_i(I.Mb.is(Lg.Reg(s3, Mc.R.wa()), n) && I.Mb.is(Lg.Reg(s3, Mc.R.cenv()), n) && I.Mb.is(Lg.Reg(s3, Mc.R.clen()), 1) &&
    Hp.H(x, s3, Con{n, L}, rs, fs, Con{Hp.Ch{n, [ag]}, chs}), R.Kept(st, s3, L, R.One.scr()), p4, b5)
  +p6 = K.bool.and_i(I.Mb.is(Lg.Reg(s3, Mc.R.wa()), n) && I.Mb.is(Lg.Reg(s3, Mc.R.cenv()), n) && I.Mb.is(Lg.Reg(s3, Mc.R.clen()), 1) &&
    Hp.H(x, s3, Con{n, L}, rs, fs, Con{Hp.Ch{n, [ag]}, chs}) && R.Kept(st, s3, L, R.One.scr()),
    Nat.is_le(List.length(&2, U32, Con{n, L}), 1n+List.length(&2, U32, L)), p5, b6)
  +p7 = K.bool.and_i(I.Mb.is(Lg.Reg(s3, Mc.R.wa()), n) && I.Mb.is(Lg.Reg(s3, Mc.R.cenv()), n) && I.Mb.is(Lg.Reg(s3, Mc.R.clen()), 1) &&
    Hp.H(x, s3, Con{n, L}, rs, fs, Con{Hp.Ch{n, [ag]}, chs}) && R.Kept(st, s3, L, R.One.scr()) &&
    Nat.is_le(List.length(&2, U32, Con{n, L}), 1n+List.length(&2, U32, L)),
    R.Hw(st, s3, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), p6, b7)
  Tuple{n, Tuple{Con{n, L},
    K.bool.and_i(I.Mb.is(Lg.Reg(s3, Mc.R.wa()), n) && I.Mb.is(Lg.Reg(s3, Mc.R.cenv()), n) && I.Mb.is(Lg.Reg(s3, Mc.R.clen()), 1) &&
      Hp.H(x, s3, Con{n, L}, rs, fs, Con{Hp.Ch{n, [ag]}, chs}) && R.Kept(st, s3, L, R.One.scr()) &&
      Nat.is_le(List.length(&2, U32, Con{n, L}), 1n+List.length(&2, U32, L)) &&
      R.Hw(st, s3, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), Nat.is_le(R.Stat(s3), R.Stat(st)), p7, b8)}}

def pr.one_rest(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hn: {U32.is_le(Lg.St.next(R.Make.st(st, Mc.R.wa(), Cr.Cir.Cell{Mc.K.arg(), 0, c, 0})), 268435456) == True{} : Bool}) ->
  Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.cenv(), Mc.M.g(Mc.R.wa())), Mc.M.set(Mc.R.clen(), Mc.M.c(1))]),
    R.Make.st(st, Mc.R.wa(), Cr.Cir.Cell{Mc.K.arg(), 0, c, 0}),
    I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    st2 => {st2 == Lg.St.set(Lg.St.set(R.Make.st(st, Mc.R.wa(), Cr.Cir.Cell{Mc.K.arg(), 0, c, 0}),
      Mc.R.cenv(), R.Alloc.cell(st)), Mc.R.clen(), 1) : Cr.Cir.State} &
      {U32.is_le(Lg.St.next(R.Make.st(st, Mc.R.wa(), Cr.Cir.Cell{Mc.K.arg(), 0, c, 0})), 268435456) == True{} : Bool},
    Lg.No):
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +enr0 = pr.fix_nregs(x, st, hfix)
  +bd = I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L))
  +v = {Cr.Cir.Cell{Mc.K.arg(), 0, c, 0} : Cr.Cir.Cell}
  +n = R.Alloc.cell(st)
  +s1 = R.Make.st(st, Mc.R.wa(), v)
  +s2 = Lg.St.set(s1, Mc.R.cenv(), n)
  +s3 = Lg.St.set(s2, Mc.R.clen(), 1)
  +hlt_wa = Equal.trans(Bool, Nat.is_lt(Mc.R.wa(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.wa(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.wa(), z), Lg.St.nregs(st), Mc.Mach.regs(), enr0), {==})
  +enr1 = Equal.trans(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), Mc.Mach.regs(), pr.make_nregs(st, Mc.R.wa(), v), enr0)
  +enr2 = Equal.trans(Nat, Lg.St.nregs(s2), Lg.St.nregs(s1), Mc.Mach.regs(), Lg.nregs.set(s1, Mc.R.cenv(), n), enr1)
  +hlt_ce = Equal.trans(Bool, Nat.is_lt(Mc.R.cenv(), Lg.St.nregs(s1)), Nat.is_lt(Mc.R.cenv(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.cenv(), z), Lg.St.nregs(s1), Mc.Mach.regs(), enr1), {==})
  +hlt_cl = Equal.trans(Bool, Nat.is_lt(Mc.R.clen(), Lg.St.nregs(s2)), Nat.is_lt(Mc.R.clen(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.clen(), z), Lg.St.nregs(s2), Mc.Mach.regs(), enr2), {==})
  +ewa1 = pr.make_reg_self(st, Mc.R.wa(), v, hlt_wa)
  Lg.tot.seq.go(funcs, False{}, Mc.M.set(Mc.R.cenv(), Mc.M.g(Mc.R.wa())), Mc.M.do([Mc.M.set(Mc.R.clen(), Mc.M.c(1))]),
    s1, bd, z => {z == s3 : Cr.Cir.State} & {U32.is_le(Lg.St.next(s1), 268435456) == True{} : Bool}, Lg.No,
    pr.tot_set(funcs, Mc.R.cenv(), Mc.M.g(Mc.R.wa()), s1, bd,
      z => Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.clen(), Mc.M.c(1))]), z, bd,
        w => {w == s3 : Cr.Cir.State} & {U32.is_le(Lg.St.next(s1), 268435456) == True{} : Bool}, Lg.No),
      n, ewa1, hlt_ce,
      Lg.tot.seq.go(funcs, False{}, Mc.M.set(Mc.R.clen(), Mc.M.c(1)), Cr.Cir.Stmt.nop{}, s2, bd,
        z => {z == s3 : Cr.Cir.State} & {U32.is_le(Lg.St.next(s1), 268435456) == True{} : Bool}, Lg.No,
        pr.tot_set(funcs, Mc.R.clen(), Mc.M.c(1), s2, bd,
          z => Lg.Tot.with(funcs, Cr.Cir.Stmt.nop{}, z, bd,
            w => {w == s3 : Cr.Cir.State} & {U32.is_le(Lg.St.next(s1), 268435456) == True{} : Bool}, Lg.No),
          1, {==}, hlt_cl,
          pr.tot_nop(funcs, s3, bd, z => {z == s3 : Cr.Cir.State} & {U32.is_le(Lg.St.next(s1), 268435456) == True{} : Bool}, Tuple{{==}, hn})))))

def R.one.spec(funcs, x, st, L, rs, fs, chs, r, c, t, hs, hr, hw):
  +hroom = pr.h_room(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs, hs)
  +bd = I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L))
  +v = {Cr.Cir.Cell{Mc.K.arg(), 0, c, 0} : Cr.Cir.Cell}
  +n = R.Alloc.cell(st)
  +s1 = R.Make.st(st, Mc.R.wa(), v)
  +s2 = Lg.St.set(s1, Mc.R.cenv(), n)
  +s3 = Lg.St.set(s2, Mc.R.clen(), 1)
  +hevs = Equal.cong(Maybe<&2, U32>, Maybe<&2, List<&2, U32>>, z => R.Evs.con(Some{Mc.K.arg()}, R.Evs.con(Some{0}, R.Evs.con(z, Some{[0]}))),
    Lg.Reg(st, r), Some{c}, hr)
  tmake = R.make4.spec(funcs, x, st, L, Mc.R.wa(), Mc.M.c(Mc.K.arg()), Mc.M.c(0), Mc.M.g(r), Mc.M.c(0),
    Mc.K.arg(), 0, c, 0, hroom, {==}, hevs)
  tall = Lg.tot.seq.go(funcs, False{}, Cr.Cir.Stmt.make{Mc.R.wa(), Mc.M.c(Mc.K.arg()), Mc.M.c(0), Mc.M.g(r), Mc.M.c(0)},
    Mc.M.do([Mc.M.set(Mc.R.cenv(), Mc.M.g(Mc.R.wa())), Mc.M.set(Mc.R.clen(), Mc.M.c(1))]),
    st, bd, st2 => {st2 == s3 : Cr.Cir.State} & {U32.is_le(Lg.St.next(s1), 268435456) == True{} : Bool}, Lg.No,
    Lg.tot.wk.go(funcs, False{}, Cr.Cir.Stmt.make{Mc.R.wa(), Mc.M.c(Mc.K.arg()), Mc.M.c(0), Mc.M.g(r), Mc.M.c(0)}, st, bd, bd,
      z => {z == s1 : Cr.Cir.State} & {U32.is_le(Lg.St.next(z), 268435456) == True{} : Bool},
      z => Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.cenv(), Mc.M.g(Mc.R.wa())), Mc.M.set(Mc.R.clen(), Mc.M.c(1))]), z, bd,
        st2 => {st2 == s3 : Cr.Cir.State} & {U32.is_le(Lg.St.next(s1), 268435456) == True{} : Bool}, Lg.No),
      Lg.No, Lg.No, pr.nat_le_refl(bd),
      z => p => pr.pair_elim_eq(Cr.Cir.State, z, s1, {U32.is_le(Lg.St.next(z), 268435456) == True{} : Bool},
        Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.cenv(), Mc.M.g(Mc.R.wa())), Mc.M.set(Mc.R.clen(), Mc.M.c(1))]), z, bd,
          st2 => {st2 == s3 : Cr.Cir.State} & {U32.is_le(Lg.St.next(s1), 268435456) == True{} : Bool}, Lg.No),
        p, ez => hnz => (
          %Equal.sym(Cr.Cir.State, z, s1, ez) :
            Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.cenv(), Mc.M.g(Mc.R.wa())), Mc.M.set(Mc.R.clen(), Mc.M.c(1))]), _, bd,
              st2 => {st2 == s3 : Cr.Cir.State} & {U32.is_le(Lg.St.next(s1), 268435456) == True{} : Bool}, Lg.No)
          pr.one_rest(funcs, x, st, L, c, hroom,
            Equal.trans(Bool, U32.is_le(Lg.St.next(s1), 268435456), U32.is_le(Lg.St.next(z), 268435456), True{},
              Equal.cong(Cr.Cir.State, Bool, w => U32.is_le(Lg.St.next(w), 268435456), s1, z, Equal.sym(Cr.Cir.State, z, s1, ez)), hnz)))),
      k => z => h => h, tmake))
  tsame = pr.tot_same(funcs, Mc.M.one(r), st, bd, R.One.scr(),
    st2 => {st2 == s3 : Cr.Cir.State} & {U32.is_le(Lg.St.next(s1), 268435456) == True{} : Bool}, Lg.No, {==}, {==}, tall)
  Lg.tot.wk.go(funcs, False{}, Mc.M.one(r), st, bd, bd,
    z => ({z == s3 : Cr.Cir.State} & {U32.is_le(Lg.St.next(s1), 268435456) == True{} : Bool}) & {R.Same(st, z, R.One.scr()) == True{} : Bool},
    st2 => &n2:U32 -> &L2:List<&2, U32> -> {I.Mb.is(Lg.Reg(st2, Mc.R.wa()), n2) && I.Mb.is(Lg.Reg(st2, Mc.R.cenv()), n2) &&
      I.Mb.is(Lg.Reg(st2, Mc.R.clen()), 1) && Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{n2, [A.Ag{Bk.Quan.Q0{}, False{}, t}]}, chs}) &&
      R.Kept(st, st2, L, R.One.scr()) && Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L)) &&
      R.Hw(st, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) && Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool},
    Lg.No, Lg.No, pr.nat_le_refl(bd),
    st2 => p => pr.pair_elim({st2 == s3 : Cr.Cir.State} & {U32.is_le(Lg.St.next(s1), 268435456) == True{} : Bool},
      {R.Same(st, st2, R.One.scr()) == True{} : Bool},
      &n2:U32 -> &L2:List<&2, U32> -> {I.Mb.is(Lg.Reg(st2, Mc.R.wa()), n2) && I.Mb.is(Lg.Reg(st2, Mc.R.cenv()), n2) &&
        I.Mb.is(Lg.Reg(st2, Mc.R.clen()), 1) && Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{n2, [A.Ag{Bk.Quan.Q0{}, False{}, t}]}, chs}) &&
        R.Kept(st, st2, L, R.One.scr()) && Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L)) &&
        R.Hw(st, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) && Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool},
      p, qex => hsm => pr.pair_elim_eq(Cr.Cir.State, st2, s3, {U32.is_le(Lg.St.next(s1), 268435456) == True{} : Bool},
        &n2:U32 -> &L2:List<&2, U32> -> {I.Mb.is(Lg.Reg(st2, Mc.R.wa()), n2) && I.Mb.is(Lg.Reg(st2, Mc.R.cenv()), n2) &&
          I.Mb.is(Lg.Reg(st2, Mc.R.clen()), 1) && Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{n2, [A.Ag{Bk.Quan.Q0{}, False{}, t}]}, chs}) &&
          R.Kept(st, st2, L, R.One.scr()) && Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L)) &&
          R.Hw(st, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) && Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool},
        qex, ez => hn => (
          %Equal.sym(Cr.Cir.State, st2, s3, ez) :
            &n2:U32 -> &L2:List<&2, U32> -> {I.Mb.is(Lg.Reg(_, Mc.R.wa()), n2) && I.Mb.is(Lg.Reg(_, Mc.R.cenv()), n2) &&
              I.Mb.is(Lg.Reg(_, Mc.R.clen()), 1) && Hp.H(x, _, L2, rs, fs, Con{Hp.Ch{n2, [A.Ag{Bk.Quan.Q0{}, False{}, t}]}, chs}) &&
              R.Kept(st, _, L, R.One.scr()) && Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L)) &&
              R.Hw(st, _, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) && Nat.is_le(R.Stat(_), R.Stat(st)) == True{} : Bool}
          pr.one_post(x, st, L, rs, fs, chs, c, t, hs, hn,
            Equal.trans(Bool, R.Same(st, s3, R.One.scr()), R.Same(st, st2, R.One.scr()), True{},
              Equal.cong(Cr.Cir.State, Bool, w => R.Same(st, w, R.One.scr()), s3, st2, Equal.sym(Cr.Cir.State, st2, s3, ez)), hsm))))),
    k => z => h => h, tsame)

# =============================================================================
# Section 6C: Proof of R.push.spec
# =============================================================================

def pr.fk_ptrs_vals(k: A.FK, +ca: U32, +cb: U32) -> List<&2, U32>:
  match k:
    case A.FK.rwt{}:
      [ca, cb]
    case A.FK.arg{}:
      [ca]
    case A.FK.val{}:
      [ca]
    case A.FK.fun{}:
      [ca]
    case A.FK.let{}:
      [ca]
    case A.FK.tupb{}:
      [ca]
    case A.FK.tupa{}:
      [ca]
    case A.FK.minb{}:
      [ca]
    case A.FK.mina{}:
      [ca]

def pr.fk_ptrs_eq(k: A.FK, +m: Cr.Cir.Cells, +c: U32, +ca: U32, +cb: U32,
  +ef2: {Hp.Fd(2n, m, c) == ca : U32}, +ef3: {Hp.Fd(3n, m, c) == cb : U32}) ->
  {pr.fk_ptrs(k, m, c) == pr.fk_ptrs_vals(k, ca, cb) : List<&2, U32>}:
  match k:
    case A.FK.rwt{}:
      %Equal.sym(U32, Hp.Fd(2n, m, c), ca, ef2) : {Con{_, [Hp.Fd(3n, m, c)]} == [ca, cb] : List<&2, U32>}
      Equal.cong(U32, List<&2, U32>, z => [ca, z], Hp.Fd(3n, m, c), cb, ef3)
    case A.FK.arg{}:
      Equal.cong(U32, List<&2, U32>, z => [z], Hp.Fd(2n, m, c), ca, ef2)
    case A.FK.val{}:
      Equal.cong(U32, List<&2, U32>, z => [z], Hp.Fd(2n, m, c), ca, ef2)
    case A.FK.fun{}:
      Equal.cong(U32, List<&2, U32>, z => [z], Hp.Fd(2n, m, c), ca, ef2)
    case A.FK.let{}:
      Equal.cong(U32, List<&2, U32>, z => [z], Hp.Fd(2n, m, c), ca, ef2)
    case A.FK.tupb{}:
      Equal.cong(U32, List<&2, U32>, z => [z], Hp.Fd(2n, m, c), ca, ef2)
    case A.FK.tupa{}:
      Equal.cong(U32, List<&2, U32>, z => [z], Hp.Fd(2n, m, c), ca, ef2)
    case A.FK.minb{}:
      Equal.cong(U32, List<&2, U32>, z => [z], Hp.Fd(2n, m, c), ca, ef2)
    case A.FK.mina{}:
      Equal.cong(U32, List<&2, U32>, z => [z], Hp.Fd(2n, m, c), ca, ef2)

def pr.push_rts_count_one(+ca: U32, +rs: List<&2, Hp.Rt>, +q: U32) ->
  {Nat.add(Nat.add(Bool.pick(Nat, U32.is_eq(ca, q), 1n, 0n), 0n), Hp.Rt.count(rs, q)) ==
   Nat.add(Bool.pick(Nat, U32.is_eq(ca, q), 1n, 0n), Hp.Rt.count(rs, q)) : Nat}:
  Equal.cong(Nat, Nat, z => Nat.add(z, Hp.Rt.count(rs, q)),
    Nat.add(Bool.pick(Nat, U32.is_eq(ca, q), 1n, 0n), 0n),
    Bool.pick(Nat, U32.is_eq(ca, q), 1n, 0n),
    N.add_zero(Bool.pick(Nat, U32.is_eq(ca, q), 1n, 0n)))

def pr.push_rts_count(k: A.FK, +ca: U32, +cb: U32, +a: Bk.Term, +b: Bk.Term, +rs: List<&2, Hp.Rt>, +q: U32) ->
  {Nat.add(Hp.V.occ(pr.fk_ptrs_vals(k, ca, cb), q), Hp.Rt.count(rs, q)) ==
   Hp.Rt.count(R.Push.rts.of(k, ca, cb, a, b, rs), q) : Nat}:
  match k:
    case A.FK.rwt{}:
      +e1 = Bool.pick(Nat, U32.is_eq(ca, q), 1n, 0n)
      +e2 = Bool.pick(Nat, U32.is_eq(cb, q), 1n, 0n)
      +ez = Equal.cong(Nat, Nat, z => Nat.add(Nat.add(e1, z), Hp.Rt.count(rs, q)), Nat.add(e2, 0n), e2, N.add_zero(e2))
      Equal.trans(Nat, Nat.add(Nat.add(e1, Nat.add(e2, 0n)), Hp.Rt.count(rs, q)),
        Nat.add(Nat.add(e1, e2), Hp.Rt.count(rs, q)), Nat.add(e1, Nat.add(e2, Hp.Rt.count(rs, q))),
        ez, pr.nat_add_assoc(e1, e2, Hp.Rt.count(rs, q)))
    case A.FK.arg{}:
      pr.push_rts_count_one(ca, rs, q)
    case A.FK.val{}:
      pr.push_rts_count_one(ca, rs, q)
    case A.FK.fun{}:
      pr.push_rts_count_one(ca, rs, q)
    case A.FK.let{}:
      pr.push_rts_count_one(ca, rs, q)
    case A.FK.tupb{}:
      pr.push_rts_count_one(ca, rs, q)
    case A.FK.tupa{}:
      pr.push_rts_count_one(ca, rs, q)
    case A.FK.minb{}:
      pr.push_rts_count_one(ca, rs, q)
    case A.FK.mina{}:
      pr.push_rts_count_one(ca, rs, q)

def pr.push_rts_cells_one(+ca: U32, +rs: List<&2, Hp.Rt>, +st: Cr.Cir.State) ->
  {List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca), Hp.Rts.cells(rs, st)) ==
   List.append(&2, U32, List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca), []), Hp.Rts.cells(rs, st)) : List<&2, U32>}:
  Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Rts.cells(rs, st)),
    Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca),
    List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca), []),
    Equal.sym(List<&2, U32>, List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca), []),
      Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca),
      pr.mem_app_nil(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca))))

def pr.push_rts_cells(k: A.FK, +ca: U32, +cb: U32, +a: Bk.Term, +b: Bk.Term, +rs: List<&2, Hp.Rt>, +st: Cr.Cir.State) ->
  {Hp.Rts.cells(R.Push.rts.of(k, ca, cb, a, b, rs), st) ==
   List.append(&2, U32, Hp.V.cells.ptrs(pr.fk_ptrs_vals(k, ca, cb), st), Hp.Rts.cells(rs, st)) : List<&2, U32>}:
  match k:
    case A.FK.rwt{}:
      +va = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca)
      +vb = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cb)
      +rc = Hp.Rts.cells(rs, st)
      Equal.trans(List<&2, U32>, List.append(&2, U32, va, List.append(&2, U32, vb, rc)),
        List.append(&2, U32, List.append(&2, U32, va, vb), rc),
        List.append(&2, U32, List.append(&2, U32, va, List.append(&2, U32, vb, [])), rc),
        Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, va, vb), rc),
          List.append(&2, U32, va, List.append(&2, U32, vb, rc)), pr.list_app_assoc(U32, va, vb, rc)),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, List.append(&2, U32, va, z), rc),
          vb, List.append(&2, U32, vb, []), Equal.sym(List<&2, U32>, List.append(&2, U32, vb, []), vb, pr.mem_app_nil(vb))))
    case A.FK.arg{}:
      pr.push_rts_cells_one(ca, rs, st)
    case A.FK.val{}:
      pr.push_rts_cells_one(ca, rs, st)
    case A.FK.fun{}:
      pr.push_rts_cells_one(ca, rs, st)
    case A.FK.let{}:
      pr.push_rts_cells_one(ca, rs, st)
    case A.FK.tupb{}:
      pr.push_rts_cells_one(ca, rs, st)
    case A.FK.tupa{}:
      pr.push_rts_cells_one(ca, rs, st)
    case A.FK.minb{}:
      pr.push_rts_cells_one(ca, rs, st)
    case A.FK.mina{}:
      pr.push_rts_cells_one(ca, rs, st)

def pr.push_rts_elim_one(+x: Hp.Cx, +st: Cr.Cir.State, +ca: U32, +d: Nat, +a: Bk.Term, +rs: List<&2, Hp.Rt>,
  +hrts: {Hp.Rts(Con{Hp.Rt{ca, d, a}, rs}, x, st) == True{} : Bool}) ->
  {Hp.Rts(rs, x, st) && Hp.V.held.at(x, st, ca, d, a) && True{} == True{} : Bool}:
  +h1 = K.bool.and_l((Hp.V.own(x, st, ca) || Hp.V.img(x, Lg.St.cells(st), ca)) && Lg.St.is_cell(st, ca) && Hp.V.held.at(x, st, ca, d, a),
    Hp.Rts(rs, x, st), hrts)
  +ha = K.bool.and_r((Hp.V.own(x, st, ca) || Hp.V.img(x, Lg.St.cells(st), ca)) && Lg.St.is_cell(st, ca), Hp.V.held.at(x, st, ca, d, a), h1)
  +hrs = K.bool.and_r((Hp.V.own(x, st, ca) || Hp.V.img(x, Lg.St.cells(st), ca)) && Lg.St.is_cell(st, ca) && Hp.V.held.at(x, st, ca, d, a),
    Hp.Rts(rs, x, st), hrts)
  K.bool.and_i(Hp.Rts(rs, x, st) && Hp.V.held.at(x, st, ca, d, a), True{},
    K.bool.and_i(Hp.Rts(rs, x, st), Hp.V.held.at(x, st, ca, d, a), hrs, ha), {==})

def pr.push_rts_elim(k: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +ca: U32, +cb: U32, +a: Bk.Term, +b: Bk.Term, +rs: List<&2, Hp.Rt>,
  +hrts: {Hp.Rts(R.Push.rts.of(k, ca, cb, a, b, rs), x, st) == True{} : Bool}) ->
  {Hp.Rts(rs, x, st) && Hp.V.held.at(x, st, ca, Hp.V.FK.depth(k), a) && Hp.V.frame.b(k, x, st, cb, b) == True{} : Bool}:
  match k:
    case A.FK.rwt{}:
      +h1 = K.bool.and_l((Hp.V.own(x, st, ca) || Hp.V.img(x, Lg.St.cells(st), ca)) && Lg.St.is_cell(st, ca) && Hp.V.held.at(x, st, ca, 2n, a),
        Hp.Rts(Con{Hp.Rt{cb, 0n, b}, rs}, x, st), hrts)
      +ha = K.bool.and_r((Hp.V.own(x, st, ca) || Hp.V.img(x, Lg.St.cells(st), ca)) && Lg.St.is_cell(st, ca), Hp.V.held.at(x, st, ca, 2n, a), h1)
      +hr1 = K.bool.and_r((Hp.V.own(x, st, ca) || Hp.V.img(x, Lg.St.cells(st), ca)) && Lg.St.is_cell(st, ca) && Hp.V.held.at(x, st, ca, 2n, a),
        Hp.Rts(Con{Hp.Rt{cb, 0n, b}, rs}, x, st), hrts)
      +h2 = K.bool.and_l((Hp.V.own(x, st, cb) || Hp.V.img(x, Lg.St.cells(st), cb)) && Lg.St.is_cell(st, cb) && Hp.V.held.at(x, st, cb, 0n, b),
        Hp.Rts(rs, x, st), hr1)
      +hb = K.bool.and_r((Hp.V.own(x, st, cb) || Hp.V.img(x, Lg.St.cells(st), cb)) && Lg.St.is_cell(st, cb), Hp.V.held.at(x, st, cb, 0n, b), h2)
      +hrs = K.bool.and_r((Hp.V.own(x, st, cb) || Hp.V.img(x, Lg.St.cells(st), cb)) && Lg.St.is_cell(st, cb) && Hp.V.held.at(x, st, cb, 0n, b),
        Hp.Rts(rs, x, st), hr1)
      K.bool.and_i(Hp.Rts(rs, x, st) && Hp.V.held.at(x, st, ca, 2n, a), Hp.V.held.at(x, st, cb, 0n, b),
        K.bool.and_i(Hp.Rts(rs, x, st), Hp.V.held.at(x, st, ca, 2n, a), hrs, ha), hb)
    case A.FK.arg{}:
      pr.push_rts_elim_one(x, st, ca, 0n, a, rs, hrts)
    case A.FK.val{}:
      pr.push_rts_elim_one(x, st, ca, 0n, a, rs, hrts)
    case A.FK.fun{}:
      pr.push_rts_elim_one(x, st, ca, 0n, a, rs, hrts)
    case A.FK.let{}:
      pr.push_rts_elim_one(x, st, ca, 1n, a, rs, hrts)
    case A.FK.tupb{}:
      pr.push_rts_elim_one(x, st, ca, 0n, a, rs, hrts)
    case A.FK.tupa{}:
      pr.push_rts_elim_one(x, st, ca, 0n, a, rs, hrts)
    case A.FK.minb{}:
      pr.push_rts_elim_one(x, st, ca, 0n, a, rs, hrts)
    case A.FK.mina{}:
      pr.push_rts_elim_one(x, st, ca, 0n, a, rs, hrts)

def pr.push_ptrs_all_in_one(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +ca: U32,
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hin: {Hp.V.all.in(List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca), []), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in([ca], x, st, L) == True{} : Bool}:
  +hva = pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca), [], x, st, L, hin)
  +hca = pr.all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca), x, st, L, ca, hva,
    pr.vcells_head_mem(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca, pr.next_pos(x, st, hfix)))
  K.bool.and_i(Hp.V.in(x, st, L, ca), True{}, hca, {==})

def pr.push_ptrs_all_in(k: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +ca: U32, +cb: U32,
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells.ptrs(pr.fk_ptrs_vals(k, ca, cb), st), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(pr.fk_ptrs_vals(k, ca, cb), x, st, L) == True{} : Bool}:
  match k:
    case A.FK.rwt{}:
      +va = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca)
      +vb = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cb)
      +hva = pr.all_in_app_l(va, List.append(&2, U32, vb, []), x, st, L, hin)
      +hvb0 = pr.all_in_app_r(va, List.append(&2, U32, vb, []), x, st, L, hin)
      +hvb = pr.all_in_app_l(vb, [], x, st, L, hvb0)
      +hca = pr.all_in_mem(va, x, st, L, ca, hva, pr.vcells_head_mem(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca, pr.next_pos(x, st, hfix)))
      +hcb = pr.all_in_mem(vb, x, st, L, cb, hvb, pr.vcells_head_mem(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cb, pr.next_pos(x, st, hfix)))
      K.bool.and_i(Hp.V.in(x, st, L, ca), Hp.V.all.in([cb], x, st, L), hca, K.bool.and_i(Hp.V.in(x, st, L, cb), True{}, hcb, {==}))
    case A.FK.arg{}:
      pr.push_ptrs_all_in_one(x, st, L, ca, hfix, hin)
    case A.FK.val{}:
      pr.push_ptrs_all_in_one(x, st, L, ca, hfix, hin)
    case A.FK.fun{}:
      pr.push_ptrs_all_in_one(x, st, L, ca, hfix, hin)
    case A.FK.let{}:
      pr.push_ptrs_all_in_one(x, st, L, ca, hfix, hin)
    case A.FK.tupb{}:
      pr.push_ptrs_all_in_one(x, st, L, ca, hfix, hin)
    case A.FK.tupa{}:
      pr.push_ptrs_all_in_one(x, st, L, ca, hfix, hin)
    case A.FK.minb{}:
      pr.push_ptrs_all_in_one(x, st, L, ca, hfix, hin)
    case A.FK.mina{}:
      pr.push_ptrs_all_in_one(x, st, L, ca, hfix, hin)

def pr.push_vcells_ptrs_fresh_one(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +ca: U32, +d: Nat, +a: Bk.Term,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +ha: {Hp.V.held.at(x, st, ca, d, a) == True{} : Bool},
  +hin: {Hp.V.all.in(List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca), []), x, st, L) == True{} : Bool}) ->
  {Hp.V.cells.ptrs([ca], R.Make.st(st, r, v)) == Hp.V.cells.ptrs([ca], st) : List<&2, U32>}:
  +st2 = R.Make.st(st, r, v)
  +hva = pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca), [], x, st, L, hin)
  +hvis = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, ca, d), a), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca, d), ha)
  +eva = pr.fresh_vcells_eq(x, st, L, r, v, ca, d, a, hroom, hvis, hva)
  Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, []),
    Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), ca),
    Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca), eva)

def pr.push_vcells_ptrs_fresh(k: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +ca: U32, +cb: U32, +a: Bk.Term, +b: Bk.Term,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +ha: {Hp.V.held.at(x, st, ca, Hp.V.FK.depth(k), a) == True{} : Bool},
  +hb: {Hp.V.frame.b(k, x, st, cb, b) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells.ptrs(pr.fk_ptrs_vals(k, ca, cb), st), x, st, L) == True{} : Bool}) ->
  {Hp.V.cells.ptrs(pr.fk_ptrs_vals(k, ca, cb), R.Make.st(st, r, v)) ==
   Hp.V.cells.ptrs(pr.fk_ptrs_vals(k, ca, cb), st) : List<&2, U32>}:
  match k:
    case A.FK.rwt{}:
      +st2 = R.Make.st(st, r, v)
      +va = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca)
      +vb = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cb)
      +hva = pr.all_in_app_l(va, List.append(&2, U32, vb, []), x, st, L, hin)
      +hvb0 = pr.all_in_app_r(va, List.append(&2, U32, vb, []), x, st, L, hin)
      +hvb = pr.all_in_app_l(vb, [], x, st, L, hvb0)
      +hvisa = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, ca, 2n), a), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca, 2n), ha)
      +hvisb = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, cb, 0n), b), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cb, 0n), hb)
      +eva = pr.fresh_vcells_eq(x, st, L, r, v, ca, 2n, a, hroom, hvisa, hva)
      +evb = pr.fresh_vcells_eq(x, st, L, r, v, cb, 0n, b, hroom, hvisb, hvb)
      %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), ca), va, eva) :
        {List.append(&2, U32, _, List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), cb), [])) ==
          List.append(&2, U32, va, List.append(&2, U32, vb, [])) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, va, List.append(&2, U32, z, [])),
        Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), cb), vb, evb)
    case A.FK.arg{}:
      pr.push_vcells_ptrs_fresh_one(x, st, L, r, v, ca, 0n, a, hroom, ha, hin)
    case A.FK.val{}:
      pr.push_vcells_ptrs_fresh_one(x, st, L, r, v, ca, 0n, a, hroom, ha, hin)
    case A.FK.fun{}:
      pr.push_vcells_ptrs_fresh_one(x, st, L, r, v, ca, 0n, a, hroom, ha, hin)
    case A.FK.let{}:
      pr.push_vcells_ptrs_fresh_one(x, st, L, r, v, ca, 1n, a, hroom, ha, hin)
    case A.FK.tupb{}:
      pr.push_vcells_ptrs_fresh_one(x, st, L, r, v, ca, 0n, a, hroom, ha, hin)
    case A.FK.tupa{}:
      pr.push_vcells_ptrs_fresh_one(x, st, L, r, v, ca, 0n, a, hroom, ha, hin)
    case A.FK.minb{}:
      pr.push_vcells_ptrs_fresh_one(x, st, L, r, v, ca, 0n, a, hroom, ha, hin)
    case A.FK.mina{}:
      pr.push_vcells_ptrs_fresh_one(x, st, L, r, v, ca, 0n, a, hroom, ha, hin)

def pr.push_frame_b_fresh(k: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +ca: U32, +cb: U32, +b: Bk.Term,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hb: {Hp.V.frame.b(k, x, st, cb, b) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells.ptrs(pr.fk_ptrs_vals(k, ca, cb), st), x, st, L) == True{} : Bool}) ->
  {Hp.V.frame.b(k, x, R.Make.st(st, r, v), cb, b) == True{} : Bool}:
  match k:
    case A.FK.rwt{}:
      +va = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca)
      +vb = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cb)
      +hvb0 = pr.all_in_app_r(va, List.append(&2, U32, vb, []), x, st, L, hin)
      +hvb = pr.all_in_app_l(vb, [], x, st, L, hvb0)
      pr.fresh_held_at(x, st, L, r, v, cb, 0n, b, hroom, hb, hvb)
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

def pr.push_all_in_ca(k: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +ca: U32, +cb: U32,
  +hin: {Hp.V.all.in(Hp.V.cells.ptrs(pr.fk_ptrs_vals(k, ca, cb), st), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca), x, st, L) == True{} : Bool}:
  match k:
    case A.FK.rwt{}:
      pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca),
        List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cb), []), x, st, L, hin)
    case A.FK.arg{}:
      pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca), [], x, st, L, hin)
    case A.FK.val{}:
      pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca), [], x, st, L, hin)
    case A.FK.fun{}:
      pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca), [], x, st, L, hin)
    case A.FK.let{}:
      pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca), [], x, st, L, hin)
    case A.FK.tupb{}:
      pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca), [], x, st, L, hin)
    case A.FK.tupa{}:
      pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca), [], x, st, L, hin)
    case A.FK.minb{}:
      pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca), [], x, st, L, hin)
    case A.FK.mina{}:
      pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca), [], x, st, L, hin)

def pr.frs_nodes_sub_cells(fs: List<&2, A.AF>, +st: Cr.Cir.State, +c: U32) ->
  {R.Live.sub(Hp.Frs.nodes(fs, Lg.St.cells(st), c), Hp.Frs.cells(fs, st, c)) == True{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      +m = Lg.St.cells(st)
      +p = Hp.V.cells.ptrs(Hp.Ptrs(m, c), st)
      +fr = Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))
      K.bool.and_i(K.Mem(Con{c, List.append(&2, U32, p, fr)}, c),
        R.Live.sub(Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)), Con{c, List.append(&2, U32, p, fr)}),
        pr.mem_con_self(c, List.append(&2, U32, p, fr)),
        pr.live_sub_con(Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)), c, List.append(&2, U32, p, fr),
          pr.live_sub_to_app_r(Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)), p, fr,
            pr.frs_nodes_sub_cells(rest, st, Hp.Fd(1n, m, c)))))

def pr.cnt_go_push(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +kind: A.FK, +ca: U32, +cb: U32, +a: Bk.Term, +b: Bk.Term, +rs: List<&2, Hp.Rt>,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hsub: {R.Live.sub(cs, L) == True{} : Bool},
  +hcnt: {Hp.Cnt.go(cs, Lg.St.cells(st), L, R.Push.rts.of(kind, ca, cb, a, b, rs)) == True{} : Bool},
  +eptrs: {Hp.Ptrs(Lg.St.cells(R.Make.st(st, r, v)), R.Alloc.cell(st)) == pr.fk_ptrs_vals(kind, ca, cb) : List<&2, U32>}) ->
  {Hp.Cnt.go(cs, Lg.St.cells(R.Make.st(st, r, v)), Con{R.Alloc.cell(st), L}, rs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      +n = R.Alloc.cell(st)
      +st2 = R.Make.st(st, r, v)
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +rs1 = R.Push.rts.of(kind, ca, cb, a, b, rs)
      +hmq = K.bool.and_l(K.Mem(L, q), R.Live.sub(rest, L), hsub)
      +hsr = K.bool.and_r(K.Mem(L, q), R.Live.sub(rest, L), hsub)
      +hq = K.bool.and_l(Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs1, q))),
        Hp.Cnt.go(rest, m, L, rs1), hcnt)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs1, q))),
        Hp.Cnt.go(rest, m, L, rs1), hcnt)
      +hne = pr.in_ne_fresh(x, st, L, q, hs, K.bool.or_l(K.Mem(L, q), Hp.V.img(x, m, q), hmq))
      +eg = pr.fresh_get_ne(st, r, v, q, hne)
      +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, q), Cr.Cir.Cells.get(m, q), eg)
      +ecnt = Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_lt(U32.and(Cr.Cir.Cell.get(0n, z), 63), 25) &&
        Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0)) &&
        Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.build()), 0)),
        Cr.Cir.Cells.get(m2, q), Cr.Cir.Cells.get(m, q), eg)
      +eref = pr.fresh_refs_go(L, x, st, L, r, v, q, hs, pr.live_sub_refl(L))
      +edelta = Equal.trans(Nat, Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.Rt.count(rs, q)),
        Nat.add(Hp.V.occ(pr.fk_ptrs_vals(kind, ca, cb), q), Hp.Rt.count(rs, q)), Hp.Rt.count(rs1, q),
        Equal.cong(List<&2, U32>, Nat, z => Nat.add(Hp.V.occ(z, q), Hp.Rt.count(rs, q)),
          Hp.Ptrs(m2, n), pr.fk_ptrs_vals(kind, ca, cb), eptrs),
        pr.push_rts_count(kind, ca, cb, a, b, rs, q))
      +esum = Equal.trans(Nat, Nat.add(Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.V.refs(L, m2, q)), Hp.Rt.count(rs, q)),
        Nat.add(Hp.V.refs(L, m2, q), Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.Rt.count(rs, q))),
        Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs1, q)),
        Equal.trans(Nat, Nat.add(Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.V.refs(L, m2, q)), Hp.Rt.count(rs, q)),
          Nat.add(Nat.add(Hp.V.refs(L, m2, q), Hp.V.occ(Hp.Ptrs(m2, n), q)), Hp.Rt.count(rs, q)),
          Nat.add(Hp.V.refs(L, m2, q), Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.Rt.count(rs, q))),
          Equal.cong(Nat, Nat, z => Nat.add(z, Hp.Rt.count(rs, q)),
            Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.V.refs(L, m2, q)),
            Nat.add(Hp.V.refs(L, m2, q), Hp.V.occ(Hp.Ptrs(m2, n), q)),
            pr.nat_add_comm(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.V.refs(L, m2, q))),
          pr.nat_add_assoc(Hp.V.refs(L, m2, q), Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.Rt.count(rs, q))),
        Equal.trans(Nat, Nat.add(Hp.V.refs(L, m2, q), Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.Rt.count(rs, q))),
          Nat.add(Hp.V.refs(L, m, q), Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.Rt.count(rs, q))),
          Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs1, q)),
          Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.Rt.count(rs, q))),
            Hp.V.refs(L, m2, q), Hp.V.refs(L, m, q), eref),
          Equal.cong(Nat, Nat, z => Nat.add(Hp.V.refs(L, m, q), z),
            Nat.add(Hp.V.occ(Hp.Ptrs(m2, n), q), Hp.Rt.count(rs, q)), Hp.Rt.count(rs1, q), edelta)))
      +hq2 = Equal.trans(Bool,
        Bool.not(Hp.V.counted(m2, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, q)), Nat.add(Hp.V.refs(Con{n, L}, m2, q), Hp.Rt.count(rs, q))),
        Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs1, q))),
        True{},
        (
          %Equal.sym(Bool, Hp.V.counted(m2, q), Hp.V.counted(m, q), ecnt) :
            {Bool.or(Bool.not(_), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, q)), Nat.add(Hp.V.refs(Con{n, L}, m2, q), Hp.Rt.count(rs, q)))) ==
              Bool.or(Bool.not(Hp.V.counted(m, q)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs1, q)))) : Bool}
          %Equal.sym(U32, Hp.Fd(1n, m2, q), Hp.Fd(1n, m, q), ef1) :
            {Bool.or(Bool.not(Hp.V.counted(m, q)), Nat.is_eq(U32.to_nat(_), Nat.add(Hp.V.refs(Con{n, L}, m2, q), Hp.Rt.count(rs, q)))) ==
              Bool.or(Bool.not(Hp.V.counted(m, q)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs1, q)))) : Bool}
          Equal.cong(Nat, Bool, z => Bool.or(Bool.not(Hp.V.counted(m, q)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), z)),
            Nat.add(Hp.V.refs(Con{n, L}, m2, q), Hp.Rt.count(rs, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs1, q)), esum)),
        hq)
      K.bool.and_i(Bool.not(Hp.V.counted(m2, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, q)), Nat.add(Hp.V.refs(Con{n, L}, m2, q), Hp.Rt.count(rs, q))),
        Hp.Cnt.go(rest, m2, Con{n, L}, rs), hq2,
        pr.cnt_go_push(rest, x, st, L, r, v, kind, ca, cb, a, b, rs, hs, hsr, hr, eptrs))

def pr.push_frs(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +kind: A.FK, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term, +ca: U32, +cb: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hroom4: {Hp.Room(x, R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(A.AF{kind, q, k, a, b}), Lg.St.reg(st, Mc.R.sp()), ca, cb}), Con{R.Alloc.cell(st), L}) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, R.Push.rts.of(kind, ca, cb, a, b, rs), fs, chs)) == True{} : Bool},
  +hfrs: {Hp.Frs(fs, x, st) == True{} : Bool},
  +hin_frs: {Hp.V.all.in(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), x, st, L) == True{} : Bool},
  +hin_ptrs: {Hp.V.all.in(Hp.V.cells.ptrs(pr.fk_ptrs_vals(kind, ca, cb), st), x, st, L) == True{} : Bool},
  +ha: {Hp.V.held.at(x, st, ca, Hp.V.FK.depth(kind), a) == True{} : Bool},
  +hb: {Hp.V.frame.b(kind, x, st, cb, b) == True{} : Bool},
  +ef1_n: {Hp.Fd(1n, Lg.St.cells(R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(A.AF{kind, q, k, a, b}), Lg.St.reg(st, Mc.R.sp()), ca, cb})), R.Alloc.cell(st)) == Lg.St.reg(st, Mc.R.sp()) : U32},
  +ef2_n: {Hp.Fd(2n, Lg.St.cells(R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(A.AF{kind, q, k, a, b}), Lg.St.reg(st, Mc.R.sp()), ca, cb})), R.Alloc.cell(st)) == ca : U32},
  +ef3_n: {Hp.Fd(3n, Lg.St.cells(R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(A.AF{kind, q, k, a, b}), Lg.St.reg(st, Mc.R.sp()), ca, cb})), R.Alloc.cell(st)) == cb : U32},
  +etg_n: {Hp.Tg(Lg.St.cells(R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(A.AF{kind, q, k, a, b}), Lg.St.reg(st, Mc.R.sp()), ca, cb})), R.Alloc.cell(st)) == A.FK.tag(kind) : U32},
  +eqn_n: {Hp.Qn(Lg.St.cells(R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(A.AF{kind, q, k, a, b}), Lg.St.reg(st, Mc.R.sp()), ca, cb})), R.Alloc.cell(st)) == Mc.Img.quan(q) : U32},
  +ekn_n: {Hp.Fl(Lg.St.cells(R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(A.AF{kind, q, k, a, b}), Lg.St.reg(st, Mc.R.sp()), ca, cb})), R.Alloc.cell(st), Mc.F.known()) == k : Bool},
  +hns_n: {Hp.Fl(Lg.St.cells(R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(A.AF{kind, q, k, a, b}), Lg.St.reg(st, Mc.R.sp()), ca, cb})), R.Alloc.cell(st), Mc.F.static()) == False{} : Bool},
  +hlt_sp4: {Nat.is_lt(Mc.R.sp(), Lg.St.nregs(R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(A.AF{kind, q, k, a, b}), Lg.St.reg(st, Mc.R.sp()), ca, cb}))) == True{} : Bool}) ->
  {Hp.Frs(Con{A.AF{kind, q, k, a, b}, fs}, x, Lg.St.set(R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(A.AF{kind, q, k, a, b}), Lg.St.reg(st, Mc.R.sp()), ca, cb}), Mc.R.sp(), R.Alloc.cell(st))) == True{} : Bool}:
  +fr = {A.AF{kind, q, k, a, b} : A.AF}
  +sp0 = Lg.St.reg(st, Mc.R.sp())
  +v = {Cr.Cir.Cell{R.Fr.header(fr), sp0, ca, cb} : Cr.Cir.Cell}
  +n = R.Alloc.cell(st)
  +s4 = R.Make.st(st, Mc.R.fr(), v)
  +s5 = Lg.St.set(s4, Mc.R.sp(), n)
  +m = Lg.St.cells(st)
  +m4 = Lg.St.cells(s4)
  +m5 = Lg.St.cells(s5)
  +esp5 = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(s5, Mc.R.sp()), Some{n}, pr.st_set_reg_eq(s4, Mc.R.sp(), n, hlt_sp4))
  +hown_n4 = pr.fresh_own_n(x, st, L, Mc.R.fr(), v, hroom4)
  +hic_n4 = pr.make_is_cell_self(x, st, L, Mc.R.fr(), v, hroom, {==})
  +a1 = Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m4, n, Mc.F.static()), False{}, hns_n)
  +a2 = Equal.trans(Bool, U32.is_eq(Hp.Tg(m4, n), A.FK.tag(kind)), U32.is_eq(A.FK.tag(kind), A.FK.tag(kind)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, A.FK.tag(kind)), Hp.Tg(m4, n), A.FK.tag(kind), etg_n), pr.u32_eq_refl(A.FK.tag(kind)))
  +a3 = Equal.trans(Bool, U32.is_eq(Hp.Qn(m4, n), Mc.Img.quan(q)), U32.is_eq(Mc.Img.quan(q), Mc.Img.quan(q)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.Img.quan(q)), Hp.Qn(m4, n), Mc.Img.quan(q), eqn_n), pr.u32_eq_refl(Mc.Img.quan(q)))
  +a4 = Equal.trans(Bool, Hp.V.beq(Hp.Fl(m4, n, Mc.F.known()), k), Hp.V.beq(k, k), True{},
    Equal.cong(Bool, Bool, z => Hp.V.beq(z, k), Hp.Fl(m4, n, Mc.F.known()), k, ekn_n), pr.beq_refl(k))
  +a5 = Equal.trans(Bool, Hp.V.held.at(x, s4, Hp.Fd(2n, m4, n), Hp.V.FK.depth(kind), a),
    Hp.V.held.at(x, s4, ca, Hp.V.FK.depth(kind), a), True{},
    Equal.cong(U32, Bool, z => Hp.V.held.at(x, s4, z, Hp.V.FK.depth(kind), a), Hp.Fd(2n, m4, n), ca, ef2_n),
    pr.fresh_held_at(x, st, L, Mc.R.fr(), v, ca, Hp.V.FK.depth(kind), a, hroom, ha, pr.push_all_in_ca(kind, x, st, L, ca, cb, hin_ptrs)))
  +a6 = Equal.trans(Bool, Hp.V.frame.b(kind, x, s4, Hp.Fd(3n, m4, n), b), Hp.V.frame.b(kind, x, s4, cb, b), True{},
    Equal.cong(U32, Bool, z => Hp.V.frame.b(kind, x, s4, z, b), Hp.Fd(3n, m4, n), cb, ef3_n),
    pr.push_frame_b_fresh(kind, x, st, L, Mc.R.fr(), v, ca, cb, b, hroom, hb, hin_ptrs))
  +p2 = K.bool.and_i(Bool.not(Hp.Fl(m4, n, Mc.F.static())), U32.is_eq(Hp.Tg(m4, n), A.FK.tag(kind)), a1, a2)
  +p3 = K.bool.and_i(Bool.not(Hp.Fl(m4, n, Mc.F.static())) && U32.is_eq(Hp.Tg(m4, n), A.FK.tag(kind)), U32.is_eq(Hp.Qn(m4, n), Mc.Img.quan(q)), p2, a3)
  +p4 = K.bool.and_i(Bool.not(Hp.Fl(m4, n, Mc.F.static())) && U32.is_eq(Hp.Tg(m4, n), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m4, n), Mc.Img.quan(q)),
    Hp.V.beq(Hp.Fl(m4, n, Mc.F.known()), k), p3, a4)
  +p5 = K.bool.and_i(Bool.not(Hp.Fl(m4, n, Mc.F.static())) && U32.is_eq(Hp.Tg(m4, n), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m4, n), Mc.Img.quan(q)) &&
    Hp.V.beq(Hp.Fl(m4, n, Mc.F.known()), k), Hp.V.held.at(x, s4, Hp.Fd(2n, m4, n), Hp.V.FK.depth(kind), a), p4, a5)
  +hvfr4 = K.bool.and_i(Bool.not(Hp.Fl(m4, n, Mc.F.static())) && U32.is_eq(Hp.Tg(m4, n), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m4, n), Mc.Img.quan(q)) &&
    Hp.V.beq(Hp.Fl(m4, n, Mc.F.known()), k) && Hp.V.held.at(x, s4, Hp.Fd(2n, m4, n), Hp.V.FK.depth(kind), a),
    Hp.V.frame.b(kind, x, s4, Hp.Fd(3n, m4, n), b), p5, a6)
  +hhead4 = K.bool.and_i(Hp.V.own(x, s4, n) && Lg.St.is_cell(s4, n), Hp.V.frame(x, s4, n, fr),
    K.bool.and_i(Hp.V.own(x, s4, n), Lg.St.is_cell(s4, n), hown_n4, hic_n4), hvfr4)
  +hfrs_go0 = K.bool.and_l(Hp.Frs.go(fs, x, st, sp0), Hp.V.nodup(Hp.Frs.nodes(fs, m, sp0)), hfrs)
  +hfrs_nd0 = K.bool.and_r(Hp.Frs.go(fs, x, st, sp0), Hp.V.nodup(Hp.Frs.nodes(fs, m, sp0)), hfrs)
  +htail4 = Equal.trans(Bool, Hp.Frs.go(fs, x, s4, Hp.Fd(1n, m4, n)), Hp.Frs.go(fs, x, s4, sp0), True{},
    Equal.cong(U32, Bool, z => Hp.Frs.go(fs, x, s4, z), Hp.Fd(1n, m4, n), sp0, ef1_n),
    pr.fresh_frs_go(fs, x, st, L, Mc.R.fr(), v, sp0, Hp.V.held(st, R.Push.rts.of(kind, ca, cb, a, b, rs), fs, chs), hroom, hgo, hfrs_go0, hin_frs))
  +hgo4 = K.bool.and_i(Hp.V.own(x, s4, n) && Lg.St.is_cell(s4, n) && Hp.V.frame(x, s4, n, fr),
    Hp.Frs.go(fs, x, s4, Hp.Fd(1n, m4, n)), hhead4, htail4)
  +hgo5 = Equal.trans(Bool, Hp.Frs.go(Con{fr, fs}, x, s5, Lg.St.reg(s5, Mc.R.sp())),
    Hp.Frs.go(Con{fr, fs}, x, s4, n), True{},
    Equal.trans(Bool, Hp.Frs.go(Con{fr, fs}, x, s5, Lg.St.reg(s5, Mc.R.sp())),
      Hp.Frs.go(Con{fr, fs}, x, s5, n), Hp.Frs.go(Con{fr, fs}, x, s4, n),
      Equal.cong(U32, Bool, z => Hp.Frs.go(Con{fr, fs}, x, s5, z), Lg.St.reg(s5, Mc.R.sp()), n, esp5),
      pr.frs_go_set(Con{fr, fs}, x, s4, n, Mc.R.sp(), n)), hgo4)
  +enodes4 = Equal.trans(List<&2, U32>, Hp.Frs.nodes(fs, m4, Hp.Fd(1n, m4, n)),
    Hp.Frs.nodes(fs, m4, sp0), Hp.Frs.nodes(fs, m, sp0),
    Equal.cong(U32, List<&2, U32>, z => Hp.Frs.nodes(fs, m4, z), Hp.Fd(1n, m4, n), sp0, ef1_n),
    pr.fresh_frs_nodes(fs, x, st, L, Mc.R.fr(), v, sp0, hroom, hin_frs))
  +enodes5 = Equal.trans(List<&2, U32>, Hp.Frs.nodes(Con{fr, fs}, m5, Lg.St.reg(s5, Mc.R.sp())),
    Hp.Frs.nodes(Con{fr, fs}, m4, n), Con{n, Hp.Frs.nodes(fs, m, sp0)},
    (
      %Equal.sym(Cr.Cir.Cells, m5, m4, Lg.cells.set(s4, Mc.R.sp(), n)) :
        {Hp.Frs.nodes(Con{fr, fs}, _, Lg.St.reg(s5, Mc.R.sp())) == Hp.Frs.nodes(Con{fr, fs}, m4, n) : List<&2, U32>}
      Equal.cong(U32, List<&2, U32>, z => Hp.Frs.nodes(Con{fr, fs}, m4, z), Lg.St.reg(s5, Mc.R.sp()), n, esp5)),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{n, z}, Hp.Frs.nodes(fs, m4, Hp.Fd(1n, m4, n)), Hp.Frs.nodes(fs, m, sp0), enodes4))
  +hin_fn = pr.all_in_of_sub(Hp.Frs.nodes(fs, m, sp0), Hp.Frs.cells(fs, st, sp0), x, st, L, pr.frs_nodes_sub_cells(fs, st, sp0), hin_frs)
  +hnm_fn = pr.all_in_not_mem_fresh(Hp.Frs.nodes(fs, m, sp0), x, st, L, hroom, hin_fn)
  +hnd5 = Equal.trans(Bool, Hp.V.nodup(Hp.Frs.nodes(Con{fr, fs}, m5, Lg.St.reg(s5, Mc.R.sp()))),
    Hp.V.nodup(Con{n, Hp.Frs.nodes(fs, m, sp0)}), True{},
    Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z),
      Hp.Frs.nodes(Con{fr, fs}, m5, Lg.St.reg(s5, Mc.R.sp())), Con{n, Hp.Frs.nodes(fs, m, sp0)}, enodes5),
    K.bool.and_i(Bool.not(K.Mem(Hp.Frs.nodes(fs, m, sp0), n)), Hp.V.nodup(Hp.Frs.nodes(fs, m, sp0)),
      Equal.cong(Bool, Bool, z => Bool.not(z), K.Mem(Hp.Frs.nodes(fs, m, sp0), n), False{}, hnm_fn), hfrs_nd0))
  K.bool.and_i(Hp.Frs.go(Con{fr, fs}, x, s5, Lg.St.reg(s5, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(Con{fr, fs}, m5, Lg.St.reg(s5, Mc.R.sp()))), hgo5, hnd5)

def pr.push_cov(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +kind: A.FK, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term, +ca: U32, +cb: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hclo: {Hp.Clo(x, st, L) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, R.Push.rts.of(kind, ca, cb, a, b, rs), fs, chs)) == True{} : Bool},
  +hstat: {Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n) == True{} : Bool},
  +hin_ptrs: {Hp.V.all.in(Hp.V.cells.ptrs(pr.fk_ptrs_vals(kind, ca, cb), st), x, st, L) == True{} : Bool},
  +hin_rs: {Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L) == True{} : Bool},
  +hin_frs: {Hp.V.all.in(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), x, st, L) == True{} : Bool},
  +hin_chs: {Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L) == True{} : Bool},
  +ef1_n: {Hp.Fd(1n, Lg.St.cells(R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(A.AF{kind, q, k, a, b}), Lg.St.reg(st, Mc.R.sp()), ca, cb})), R.Alloc.cell(st)) == Lg.St.reg(st, Mc.R.sp()) : U32},
  +hns_n: {Hp.Fl(Lg.St.cells(R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(A.AF{kind, q, k, a, b}), Lg.St.reg(st, Mc.R.sp()), ca, cb})), R.Alloc.cell(st), Mc.F.static()) == False{} : Bool},
  +hnb_n: {Hp.Fl(Lg.St.cells(R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(A.AF{kind, q, k, a, b}), Lg.St.reg(st, Mc.R.sp()), ca, cb})), R.Alloc.cell(st), Mc.F.build()) == False{} : Bool},
  +eptrs: {Hp.Ptrs(Lg.St.cells(R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(A.AF{kind, q, k, a, b}), Lg.St.reg(st, Mc.R.sp()), ca, cb})), R.Alloc.cell(st)) == pr.fk_ptrs_vals(kind, ca, cb) : List<&2, U32>},
  +evcp: {Hp.V.cells.ptrs(pr.fk_ptrs_vals(kind, ca, cb), R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(A.AF{kind, q, k, a, b}), Lg.St.reg(st, Mc.R.sp()), ca, cb})) ==
    Hp.V.cells.ptrs(pr.fk_ptrs_vals(kind, ca, cb), st) : List<&2, U32>},
  +erc4: {Hp.Rts.cells(rs, R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(A.AF{kind, q, k, a, b}), Lg.St.reg(st, Mc.R.sp()), ca, cb})) == Hp.Rts.cells(rs, st) : List<&2, U32>},
  +efrc4: {Hp.Frs.cells(fs, R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(A.AF{kind, q, k, a, b}), Lg.St.reg(st, Mc.R.sp()), ca, cb}), Lg.St.reg(st, Mc.R.sp())) ==
    Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())) : List<&2, U32>},
  +echc4: {Hp.Chs.cells(chs, R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(A.AF{kind, q, k, a, b}), Lg.St.reg(st, Mc.R.sp()), ca, cb})) == Hp.Chs.cells(chs, st) : List<&2, U32>},
  +hlt_sp4: {Nat.is_lt(Mc.R.sp(), Lg.St.nregs(R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(A.AF{kind, q, k, a, b}), Lg.St.reg(st, Mc.R.sp()), ca, cb}))) == True{} : Bool}) ->
  {Hp.Cov(x, Lg.St.set(R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(A.AF{kind, q, k, a, b}), Lg.St.reg(st, Mc.R.sp()), ca, cb}), Mc.R.sp(), R.Alloc.cell(st)),
    Con{R.Alloc.cell(st), L}, rs, Con{A.AF{kind, q, k, a, b}, fs}, chs) == True{} : Bool}:
  +fr = {A.AF{kind, q, k, a, b} : A.AF}
  +sp0 = Lg.St.reg(st, Mc.R.sp())
  +v = {Cr.Cir.Cell{R.Fr.header(fr), sp0, ca, cb} : Cr.Cir.Cell}
  +n = R.Alloc.cell(st)
  +s4 = R.Make.st(st, Mc.R.fr(), v)
  +s5 = Lg.St.set(s4, Mc.R.sp(), n)
  +m = Lg.St.cells(st)
  +m4 = Lg.St.cells(s4)
  +m5 = Lg.St.cells(s5)
  +vp = Hp.V.cells.ptrs(pr.fk_ptrs_vals(kind, ca, cb), st)
  +rc = Hp.Rts.cells(rs, st)
  +fc = Hp.Frs.cells(fs, st, sp0)
  +cc = Hp.Chs.cells(chs, st)
  +held1 = Hp.V.held(st, R.Push.rts.of(kind, ca, cb, a, b, rs), fs, chs)
  +held1_flat = List.append(&2, U32, List.append(&2, U32, vp, rc), List.append(&2, U32, fc, cc))
  +held5 = Hp.V.held(s5, rs, Con{fr, fs}, chs)
  +held5_flat = List.append(&2, U32, rc, List.append(&2, U32, Con{n, List.append(&2, U32, vp, fc)}, cc))
  +eheld1 = Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, List.append(&2, U32, fc, cc)),
    Hp.Rts.cells(R.Push.rts.of(kind, ca, cb, a, b, rs), st), List.append(&2, U32, vp, rc),
    pr.push_rts_cells(kind, ca, cb, a, b, rs, st))
  +esp5 = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(s5, Mc.R.sp()), Some{n}, pr.st_set_reg_eq(s4, Mc.R.sp(), n, hlt_sp4))
  +erc5 = Equal.trans(List<&2, U32>, Hp.Rts.cells(rs, s5), Hp.Rts.cells(rs, s4), rc, pr.rts_cells_set(rs, s4, Mc.R.sp(), n), erc4)
  +echc5 = Equal.trans(List<&2, U32>, Hp.Chs.cells(chs, s5), Hp.Chs.cells(chs, s4), cc, pr.chs_cells_set(chs, s4, Mc.R.sp(), n), echc4)
  +epc4 = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m4, n), s4), Hp.V.cells.ptrs(pr.fk_ptrs_vals(kind, ca, cb), s4), vp,
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, s4), Hp.Ptrs(m4, n), pr.fk_ptrs_vals(kind, ca, cb), eptrs), evcp)
  +efc_n4 = {(
    %Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m4, n), s4), vp, epc4) :
      {Con{n, List.append(&2, U32, _, Hp.Frs.cells(fs, s4, Hp.Fd(1n, m4, n)))} == Con{n, List.append(&2, U32, vp, fc)} : List<&2, U32>}
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{n, List.append(&2, U32, vp, z)},
      Hp.Frs.cells(fs, s4, Hp.Fd(1n, m4, n)), fc,
      Equal.trans(List<&2, U32>, Hp.Frs.cells(fs, s4, Hp.Fd(1n, m4, n)), Hp.Frs.cells(fs, s4, sp0), fc,
        Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(fs, s4, z), Hp.Fd(1n, m4, n), sp0, ef1_n), efrc4))) :
    {Hp.Frs.cells(Con{fr, fs}, s4, n) == Con{n, List.append(&2, U32, vp, fc)} : List<&2, U32>}}
  +efc5 = Equal.trans(List<&2, U32>, Hp.Frs.cells(Con{fr, fs}, s5, Lg.St.reg(s5, Mc.R.sp())),
    Hp.Frs.cells(Con{fr, fs}, s4, n), Con{n, List.append(&2, U32, vp, fc)},
    Equal.trans(List<&2, U32>, Hp.Frs.cells(Con{fr, fs}, s5, Lg.St.reg(s5, Mc.R.sp())),
      Hp.Frs.cells(Con{fr, fs}, s5, n), Hp.Frs.cells(Con{fr, fs}, s4, n),
      Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(Con{fr, fs}, s5, z), Lg.St.reg(s5, Mc.R.sp()), n, esp5),
      pr.frs_cells_set(Con{fr, fs}, s4, n, Mc.R.sp(), n)), efc_n4)
  +eheld5 = {(
    %Equal.sym(List<&2, U32>, Hp.Rts.cells(rs, s5), rc, erc5) :
      {List.append(&2, U32, _, List.append(&2, U32, Hp.Frs.cells(Con{fr, fs}, s5, Lg.St.reg(s5, Mc.R.sp())), Hp.Chs.cells(chs, s5))) == held5_flat : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.Frs.cells(Con{fr, fs}, s5, Lg.St.reg(s5, Mc.R.sp())), Con{n, List.append(&2, U32, vp, fc)}, efc5) :
      {List.append(&2, U32, rc, List.append(&2, U32, _, Hp.Chs.cells(chs, s5))) == held5_flat : List<&2, U32>}
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, rc, List.append(&2, U32, Con{n, List.append(&2, U32, vp, fc)}, z)),
      Hp.Chs.cells(chs, s5), cc, echc5)) : {held5 == held5_flat : List<&2, U32>}}
  +hmem_n5 = Equal.trans(Bool, K.Mem(held5, n), K.Mem(held5_flat, n), True{},
    Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, n), held5, held5_flat, eheld5),
    pr.mem_app_r(rc, List.append(&2, U32, Con{n, List.append(&2, U32, vp, fc)}, cc), n,
      pr.mem_app_l(Con{n, List.append(&2, U32, vp, fc)}, cc, n, pr.mem_con_self(n, List.append(&2, U32, vp, fc)))))
  +hsub_flat = pr.live_sub_app_i(List.append(&2, U32, vp, rc), List.append(&2, U32, fc, cc), held5_flat,
    pr.live_sub_app_i(vp, rc, held5_flat,
      pr.live_sub_to_app_r(vp, rc, List.append(&2, U32, Con{n, List.append(&2, U32, vp, fc)}, cc),
        pr.live_sub_to_app_l(vp, Con{n, List.append(&2, U32, vp, fc)}, cc,
          pr.live_sub_con(vp, n, List.append(&2, U32, vp, fc), pr.live_sub_to_app_l(vp, vp, fc, pr.live_sub_refl(vp))))),
      pr.live_sub_to_app_l(rc, rc, List.append(&2, U32, Con{n, List.append(&2, U32, vp, fc)}, cc), pr.live_sub_refl(rc))),
    pr.live_sub_app_i(fc, cc, held5_flat,
      pr.live_sub_to_app_r(fc, rc, List.append(&2, U32, Con{n, List.append(&2, U32, vp, fc)}, cc),
        pr.live_sub_to_app_l(fc, Con{n, List.append(&2, U32, vp, fc)}, cc,
          pr.live_sub_con(fc, n, List.append(&2, U32, vp, fc), pr.live_sub_to_app_r(fc, vp, fc, pr.live_sub_refl(fc))))),
      pr.live_sub_to_app_r(cc, rc, List.append(&2, U32, Con{n, List.append(&2, U32, vp, fc)}, cc),
        pr.live_sub_to_app_r(cc, Con{n, List.append(&2, U32, vp, fc)}, cc, pr.live_sub_refl(cc)))))
  +hsub_h = Equal.trans(Bool, R.Live.sub(held1, held5), R.Live.sub(held1_flat, held5_flat), True{},
    (
      %Equal.sym(List<&2, U32>, held1, held1_flat, eheld1) : {R.Live.sub(_, held5) == R.Live.sub(held1_flat, held5_flat) : Bool}
      Equal.cong(List<&2, U32>, Bool, z => R.Live.sub(held1_flat, z), held5, held5_flat, eheld5)), hsub_flat)
  +hgo_n4 = K.bool.and_i(Bool.not(Hp.Fl(m4, n, Mc.F.build())) && (Hp.Fl(m4, n, Mc.F.static()) || K.Mem(held5, n)), Hp.V.st.ok(m4, n),
    K.bool.and_i(Bool.not(Hp.Fl(m4, n, Mc.F.build())), Hp.Fl(m4, n, Mc.F.static()) || K.Mem(held5, n),
      Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m4, n, Mc.F.build()), False{}, hnb_n),
      K.bool.or_r(Hp.Fl(m4, n, Mc.F.static()), K.Mem(held5, n), hmem_n5)),
    K.bool.or_l(Bool.not(Hp.Fl(m4, n, Mc.F.static())),
      Hp.V.all.static(Hp.Ptrs(m4, n), m4) && (Bool.not(U32.is_zero(Hp.Tg(m4, n))) || Bool.not(U32.is_zero(Hp.Fv(m4, n)))),
      Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m4, n, Mc.F.static()), False{}, hns_n)))
  +hgo4 = K.bool.and_i(Bool.not(Hp.Fl(m4, n, Mc.F.build())) && (Hp.Fl(m4, n, Mc.F.static()) || K.Mem(held5, n)) && Hp.V.st.ok(m4, n),
    Hp.Cov.go(L, m4, held5), hgo_n4,
    pr.fresh_cov_go(L, x, st, L, Mc.R.fr(), v, held1, held5, hroom, pr.live_sub_refl(L), hclo, hsub_h, hgo))
  +hgo5 = Equal.trans(Bool, Hp.Cov.go(Con{n, L}, m5, held5), Hp.Cov.go(Con{n, L}, m4, held5), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Cov.go(Con{n, L}, z, held5), m5, m4, Lg.cells.set(s4, Mc.R.sp(), n)), hgo4)
  +hin4 = Equal.trans(Bool, Hp.V.all.in(held5, x, s4, Con{n, L}), Hp.V.all.in(held5_flat, x, s4, Con{n, L}), True{},
    Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s4, Con{n, L}), held5, held5_flat, eheld5),
    pr.all_in_app_i(rc, List.append(&2, U32, Con{n, List.append(&2, U32, vp, fc)}, cc), x, s4, Con{n, L},
      pr.fresh_all_in_mono(rc, x, st, L, Mc.R.fr(), v, hroom, hin_rs),
      pr.all_in_app_i(Con{n, List.append(&2, U32, vp, fc)}, cc, x, s4, Con{n, L},
        K.bool.and_i(Hp.V.in(x, s4, Con{n, L}, n), Hp.V.all.in(List.append(&2, U32, vp, fc), x, s4, Con{n, L}),
          K.bool.or_l(K.Mem(Con{n, L}, n), Hp.V.img(x, m4, n), pr.mem_con_self(n, L)),
          pr.all_in_app_i(vp, fc, x, s4, Con{n, L},
            pr.fresh_all_in_mono(vp, x, st, L, Mc.R.fr(), v, hroom, hin_ptrs),
            pr.fresh_all_in_mono(fc, x, st, L, Mc.R.fr(), v, hroom, hin_frs))),
        pr.fresh_all_in_mono(cc, x, st, L, Mc.R.fr(), v, hroom, hin_chs))))
  +hin5 = Equal.trans(Bool, Hp.V.all.in(held5, x, s5, Con{n, L}), Hp.V.all.in(held5, x, s4, Con{n, L}), True{},
    pr.all_in_set(held5, x, s4, Con{n, L}, Mc.R.sp(), n), hin4)
  +estat5 = Equal.trans(Nat, Hp.V.stat(Con{n, L}, m5), Hp.V.stat(Con{n, L}, m4), Hp.V.stat(L, m),
    Equal.cong(Cr.Cir.Cells, Nat, z => Hp.V.stat(Con{n, L}, z), m5, m4, Lg.cells.set(s4, Mc.R.sp(), n)),
    Equal.trans(Nat, Hp.V.stat(Con{n, L}, m4), Hp.V.stat(L, m4), Hp.V.stat(L, m),
      Equal.cong(Bool, Nat, z => Nat.add(Bool.pick(Nat, z, 1n, 0n), Hp.V.stat(L, m4)), Hp.Fl(m4, n, Mc.F.static()), False{}, hns_n),
      pr.fresh_stat_go(L, x, st, L, Mc.R.fr(), v, hroom, pr.live_sub_refl(L))))
  +hstat5 = Equal.trans(Bool, Nat.is_le(Hp.V.stat(Con{n, L}, m5), 6144n), Nat.is_le(Hp.V.stat(L, m), 6144n), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(z, 6144n), Hp.V.stat(Con{n, L}, m5), Hp.V.stat(L, m), estat5), hstat)
  K.bool.and_i(Hp.Cov.go(Con{n, L}, m5, held5) && Hp.V.all.in(held5, x, s5, Con{n, L}),
    Nat.is_le(Hp.V.stat(Con{n, L}, m5), 6144n),
    K.bool.and_i(Hp.Cov.go(Con{n, L}, m5, held5), Hp.V.all.in(held5, x, s5, Con{n, L}), hgo5, hin5), hstat5)

def pr.push_h(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, fr: A.AF, +ca: U32, +cb: U32,
  +hs: {Hp.H(x, st, L, R.Push.rts(fr, ca, cb, rs), fs, chs) == True{} : Bool},
  +hn: {U32.is_le(Lg.St.next(R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(fr), Lg.St.reg(st, Mc.R.sp()), ca, cb})), 268435456) == True{} : Bool}) ->
  {Hp.H(x, Lg.St.set(R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(fr), Lg.St.reg(st, Mc.R.sp()), ca, cb}), Mc.R.sp(), R.Alloc.cell(st)),
    Con{R.Alloc.cell(st), L}, rs, Con{fr, fs}, chs) == True{} : Bool}:
  match fr:
    case A.AF{+kind, +q, +k, +a, +b}:
      +fr0 = {A.AF{kind, q, k, a, b} : A.AF}
      +sp0 = Lg.St.reg(st, Mc.R.sp())
      +v = {Cr.Cir.Cell{R.Fr.header(fr0), sp0, ca, cb} : Cr.Cir.Cell}
      +n = R.Alloc.cell(st)
      +s4 = R.Make.st(st, Mc.R.fr(), v)
      +s5 = Lg.St.set(s4, Mc.R.sp(), n)
      +m = Lg.St.cells(st)
      +m4 = Lg.St.cells(s4)
      +m5 = Lg.St.cells(s5)
      +eg_n = pr.fresh_get_self(st, Mc.R.fr(), v)
      +ef0_n = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m4, n), v, eg_n)
      +ef1_n = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m4, n), v, eg_n)
      +ef2_n = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m4, n), v, eg_n)
      +ef3_n = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z), Cr.Cir.Cells.get(m4, n), v, eg_n)
      +hlt64 = pr.fk_lt64(kind)
      +etg_n = Equal.trans(U32, Hp.Tg(m4, n), Hs.Hd.tag(R.Fr.header(fr0)), A.FK.tag(kind),
        Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m4, n), R.Fr.header(fr0), ef0_n),
        pr.hdr_tag(A.FK.tag(kind), q, k, hlt64))
      +eqn_n = Equal.trans(U32, Hp.Qn(m4, n), Hs.Hd.q(R.Fr.header(fr0)), Mc.Img.quan(q),
        Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 6n), 3), Hp.Fd(0n, m4, n), R.Fr.header(fr0), ef0_n),
        pr.hdr_q(A.FK.tag(kind), q, k, hlt64))
      +ekn_n = Equal.trans(Bool, Hp.Fl(m4, n, Mc.F.known()), Hs.Hd.has(R.Fr.header(fr0), Mc.F.known()), k,
        Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.known()), 0), Hp.Fd(0n, m4, n), R.Fr.header(fr0), ef0_n),
        pr.hdr_known(A.FK.tag(kind), q, k, hlt64))
      +hns_n = Equal.trans(Bool, Hp.Fl(m4, n, Mc.F.static()), Hs.Hd.has(R.Fr.header(fr0), Mc.F.static()), False{},
        Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m4, n), R.Fr.header(fr0), ef0_n),
        pr.hdr_not_static(A.FK.tag(kind), q, k, hlt64))
      +hnb_n = Equal.trans(Bool, Hp.Fl(m4, n, Mc.F.build()), Hs.Hd.has(R.Fr.header(fr0), Mc.F.build()), False{},
        Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.build()), 0), Hp.Fd(0n, m4, n), R.Fr.header(fr0), ef0_n),
        pr.hdr_not_build(A.FK.tag(kind), q, k, hlt64))
      +eptrs = Equal.trans(List<&2, U32>, Hp.Ptrs(m4, n), pr.fk_ptrs(kind, m4, n), pr.fk_ptrs_vals(kind, ca, cb),
        pr.frame_ptrs(kind, m4, n, hnb_n, etg_n), pr.fk_ptrs_eq(kind, m4, n, ca, cb, ef2_n, ef3_n))
      pr.h_elim(x, st, L, R.Push.rts.of(kind, ca, cb, a, b, rs), fs, chs,
        {Hp.H(x, s5, Con{n, L}, rs, Con{fr0, fs}, chs) == True{} : Bool}, hs,
        hroom => hcnt => hclo => hrts => hfrs => hchs => hcov =>
          pr.cov_elim(x, st, L, R.Push.rts.of(kind, ca, cb, a, b, rs), fs, chs,
            {Hp.H(x, s5, Con{n, L}, rs, Con{fr0, fs}, chs) == True{} : Bool}, hcov,
            hgo => hin_held => hstat => (
              +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
              +enr4 = Equal.trans(Nat, Lg.St.nregs(s4), Lg.St.nregs(st), Mc.Mach.regs(), pr.make_nregs(st, Mc.R.fr(), v), pr.fix_nregs(x, st, hfix))
              +hlt_sp4 = Equal.trans(Bool, Nat.is_lt(Mc.R.sp(), Lg.St.nregs(s4)), Nat.is_lt(Mc.R.sp(), Mc.Mach.regs()), True{},
                Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.sp(), z), Lg.St.nregs(s4), Mc.Mach.regs(), enr4), {==})
              +hroom4 = pr.fresh_room(x, st, L, Mc.R.fr(), v, hroom, {==}, hn)
              +hroom5 = Equal.trans(Bool, Hp.Room(x, s5, Con{n, L}), Hp.Room(x, s4, Con{n, L}), True{},
                pr.room_set_eq(x, s4, Con{n, L}, Mc.R.sp(), n), hroom4)
              +hin_rts_all = pr.all_in_app_l(Hp.Rts.cells(R.Push.rts.of(kind, ca, cb, a, b, rs), st),
                List.append(&2, U32, Hp.Frs.cells(fs, st, sp0), Hp.Chs.cells(chs, st)), x, st, L, hin_held)
              +hin_fc = pr.all_in_app_r(Hp.Rts.cells(R.Push.rts.of(kind, ca, cb, a, b, rs), st),
                List.append(&2, U32, Hp.Frs.cells(fs, st, sp0), Hp.Chs.cells(chs, st)), x, st, L, hin_held)
              +hin_frs = pr.all_in_app_l(Hp.Frs.cells(fs, st, sp0), Hp.Chs.cells(chs, st), x, st, L, hin_fc)
              +hin_chs = pr.all_in_app_r(Hp.Frs.cells(fs, st, sp0), Hp.Chs.cells(chs, st), x, st, L, hin_fc)
              +hin_rts_flat = Equal.trans(Bool,
                Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(pr.fk_ptrs_vals(kind, ca, cb), st), Hp.Rts.cells(rs, st)), x, st, L),
                Hp.V.all.in(Hp.Rts.cells(R.Push.rts.of(kind, ca, cb, a, b, rs), st), x, st, L), True{},
                Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st, L),
                  List.append(&2, U32, Hp.V.cells.ptrs(pr.fk_ptrs_vals(kind, ca, cb), st), Hp.Rts.cells(rs, st)),
                  Hp.Rts.cells(R.Push.rts.of(kind, ca, cb, a, b, rs), st),
                  Equal.sym(List<&2, U32>, Hp.Rts.cells(R.Push.rts.of(kind, ca, cb, a, b, rs), st),
                    List.append(&2, U32, Hp.V.cells.ptrs(pr.fk_ptrs_vals(kind, ca, cb), st), Hp.Rts.cells(rs, st)),
                    pr.push_rts_cells(kind, ca, cb, a, b, rs, st))), hin_rts_all)
              +hin_ptrs = pr.all_in_app_l(Hp.V.cells.ptrs(pr.fk_ptrs_vals(kind, ca, cb), st), Hp.Rts.cells(rs, st), x, st, L, hin_rts_flat)
              +hin_rs = pr.all_in_app_r(Hp.V.cells.ptrs(pr.fk_ptrs_vals(kind, ca, cb), st), Hp.Rts.cells(rs, st), x, st, L, hin_rts_flat)
              +hncnt_n = Equal.trans(Bool, U32.is_lt(Hp.Tg(m4, n), 25), U32.is_lt(A.FK.tag(kind), 25), False{},
                Equal.cong(U32, Bool, z => U32.is_lt(z, 25), Hp.Tg(m4, n), A.FK.tag(kind), etg_n), pr.fk_not_lt25(kind))
              +hcnt_n = K.bool.or_l(Bool.not(Hp.V.counted(m4, n)),
                Nat.is_eq(U32.to_nat(Hp.Fd(1n, m4, n)), Nat.add(Hp.V.refs(Con{n, L}, m4, n), Hp.Rt.count(rs, n))),
                Equal.cong(Bool, Bool, z => Bool.not(Bool.and(Bool.and(z, Bool.not(Hp.Fl(m4, n, Mc.F.static()))), Bool.not(Hp.Fl(m4, n, Mc.F.build())))),
                  U32.is_lt(Hp.Tg(m4, n), 25), False{}, hncnt_n))
              +hcnt4 = K.bool.and_i(
                Bool.not(Hp.V.counted(m4, n)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m4, n)), Nat.add(Hp.V.refs(Con{n, L}, m4, n), Hp.Rt.count(rs, n))),
                Hp.Cnt.go(L, m4, Con{n, L}, rs), hcnt_n,
                pr.cnt_go_push(L, x, st, L, Mc.R.fr(), v, kind, ca, cb, a, b, rs, hroom, pr.live_sub_refl(L), hcnt, eptrs))
              +hcnt5 = Equal.trans(Bool, Hp.Cnt(m5, Con{n, L}, rs), Hp.Cnt(m4, Con{n, L}, rs), True{},
                Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Cnt(z, Con{n, L}, rs), m5, m4, Lg.cells.set(s4, Mc.R.sp(), n)), hcnt4)
              +hclo_n4 = Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(m4, n), x, s4, Con{n, L}),
                Hp.V.all.in(pr.fk_ptrs_vals(kind, ca, cb), x, s4, Con{n, L}), True{},
                Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s4, Con{n, L}), Hp.Ptrs(m4, n), pr.fk_ptrs_vals(kind, ca, cb), eptrs),
                pr.fresh_all_in_mono(pr.fk_ptrs_vals(kind, ca, cb), x, st, L, Mc.R.fr(), v, hroom,
                  pr.push_ptrs_all_in(kind, x, st, L, ca, cb, hfix, hin_ptrs)))
              +hclo4 = K.bool.and_i(Hp.V.all.in(Hp.Ptrs(m4, n), x, s4, Con{n, L}), Hp.Clo.go(L, x, s4, Con{n, L}),
                hclo_n4, pr.fresh_clo_go(L, x, st, L, Mc.R.fr(), v, hroom, pr.live_sub_refl(L), hclo))
              +hclo5 = Equal.trans(Bool, Hp.Clo(x, s5, Con{n, L}), Hp.Clo(x, s4, Con{n, L}), True{},
                pr.clo_go_set(Con{n, L}, x, s4, Con{n, L}, Mc.R.sp(), n), hclo4)
              +helim = pr.push_rts_elim(kind, x, st, ca, cb, a, b, rs, hrts)
              +hrts_ha = K.bool.and_l(Hp.Rts(rs, x, st) && Hp.V.held.at(x, st, ca, Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st, cb, b), helim)
              +hrts_rs = K.bool.and_l(Hp.Rts(rs, x, st), Hp.V.held.at(x, st, ca, Hp.V.FK.depth(kind), a), hrts_ha)
              +ha = K.bool.and_r(Hp.Rts(rs, x, st), Hp.V.held.at(x, st, ca, Hp.V.FK.depth(kind), a), hrts_ha)
              +hb = K.bool.and_r(Hp.Rts(rs, x, st) && Hp.V.held.at(x, st, ca, Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st, cb, b), helim)
              +hrts5 = Equal.trans(Bool, Hp.Rts(rs, x, s5), Hp.Rts(rs, x, s4), True{},
                pr.rts_set(rs, x, s4, Mc.R.sp(), n), pr.fresh_rts(rs, x, st, L, Mc.R.fr(), v, hroom, hrts_rs, hin_rs))
              +hfrs5 = pr.push_frs(x, st, L, rs, fs, chs, kind, q, k, a, b, ca, cb, hroom, hroom4, hgo, hfrs, hin_frs, hin_ptrs, ha, hb,
                ef1_n, ef2_n, ef3_n, etg_n, eqn_n, ekn_n, hns_n, hlt_sp4)
              +hchs_all = K.bool.and_l(Hp.Chs.all(chs, x, st), Hp.V.nodup(Hp.Chs.nodes(chs, m)), hchs)
              +hchs_nd = K.bool.and_r(Hp.Chs.all(chs, x, st), Hp.V.nodup(Hp.Chs.nodes(chs, m)), hchs)
              +held1 = Hp.V.held(st, R.Push.rts.of(kind, ca, cb, a, b, rs), fs, chs)
              +hchs_all5 = Equal.trans(Bool, Hp.Chs.all(chs, x, s5), Hp.Chs.all(chs, x, s4), True{},
                pr.chs_all_set(chs, x, s4, Mc.R.sp(), n), pr.fresh_chs_all(chs, x, st, L, Mc.R.fr(), v, held1, hroom, hgo, hchs_all, hin_chs))
              +hchs_nd5 = Equal.trans(Bool, Hp.V.nodup(Hp.Chs.nodes(chs, m5)), Hp.V.nodup(Hp.Chs.nodes(chs, m)), True{},
                Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z), Hp.Chs.nodes(chs, m5), Hp.Chs.nodes(chs, m),
                  Equal.trans(List<&2, U32>, Hp.Chs.nodes(chs, m5), Hp.Chs.nodes(chs, m4), Hp.Chs.nodes(chs, m),
                    Equal.cong(Cr.Cir.Cells, List<&2, U32>, z => Hp.Chs.nodes(chs, z), m5, m4, Lg.cells.set(s4, Mc.R.sp(), n)),
                    pr.fresh_chs_nodes(chs, x, st, L, Mc.R.fr(), v, hroom, hin_chs))), hchs_nd)
              +hchs5 = K.bool.and_i(Hp.Chs.all(chs, x, s5), Hp.V.nodup(Hp.Chs.nodes(chs, m5)), hchs_all5, hchs_nd5)
              +evcp = pr.push_vcells_ptrs_fresh(kind, x, st, L, Mc.R.fr(), v, ca, cb, a, b, hroom, ha, hb, hin_ptrs)
              +erc4 = pr.fresh_rts_cells(rs, x, st, L, Mc.R.fr(), v, hroom, hrts_rs, hin_rs)
              +hfrs_go0 = K.bool.and_l(Hp.Frs.go(fs, x, st, sp0), Hp.V.nodup(Hp.Frs.nodes(fs, m, sp0)), hfrs)
              +efrc4 = pr.fresh_frs_cells(fs, x, st, L, Mc.R.fr(), v, sp0, held1, hroom, hgo, hfrs_go0, hin_frs)
              +echc4 = pr.fresh_chs_cells(chs, x, st, L, Mc.R.fr(), v, held1, hroom, hgo, hchs_all, hin_chs)
              +hcov5 = pr.push_cov(x, st, L, rs, fs, chs, kind, q, k, a, b, ca, cb, hroom, hclo, hgo, hstat, hin_ptrs, hin_rs, hin_frs, hin_chs,
                ef1_n, hns_n, hnb_n, eptrs, evcp, erc4, efrc4, echc4, hlt_sp4)
              pr.mk_h(x, s5, Con{n, L}, rs, Con{fr0, fs}, chs, hroom5, hcnt5, hclo5, hrts5, hfrs5, hchs5, hcov5))))

def pr.fr_not_static(fr: A.AF) ->
  {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, Cr.Cir.Cell{R.Fr.header(fr), 0, 0, 0}), Mc.F.static()), 0) == False{} : Bool}:
  match fr:
    case A.AF{+kind, q, k, _, _}:
      pr.hdr_not_static(A.FK.tag(kind), q, k, pr.fk_lt64(kind))

def pr.push_post(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +fr: A.AF, +ca: U32, +cb: U32,
  +hs: {Hp.H(x, st, L, R.Push.rts(fr, ca, cb, rs), fs, chs) == True{} : Bool},
  +hn: {U32.is_le(Lg.St.next(R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(fr), Lg.St.reg(st, Mc.R.sp()), ca, cb})), 268435456) == True{} : Bool},
  +hsame: {R.Same(st, Lg.St.set(R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(fr), Lg.St.reg(st, Mc.R.sp()), ca, cb}),
    Mc.R.sp(), R.Alloc.cell(st)), R.Push.scr()) == True{} : Bool}) ->
  &L2:List<&2, U32> -> {
    Hp.H(x, Lg.St.set(R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(fr), Lg.St.reg(st, Mc.R.sp()), ca, cb}),
      Mc.R.sp(), R.Alloc.cell(st)), L2, rs, Con{fr, fs}, chs) &&
    R.Kept(st, Lg.St.set(R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(fr), Lg.St.reg(st, Mc.R.sp()), ca, cb}),
      Mc.R.sp(), R.Alloc.cell(st)), L, R.Push.scr()) &&
    Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L)) &&
    R.Hw(st, Lg.St.set(R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(fr), Lg.St.reg(st, Mc.R.sp()), ca, cb}),
      Mc.R.sp(), R.Alloc.cell(st)), Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) &&
    Nat.is_le(R.Stat(Lg.St.set(R.Make.st(st, Mc.R.fr(), Cr.Cir.Cell{R.Fr.header(fr), Lg.St.reg(st, Mc.R.sp()), ca, cb}),
      Mc.R.sp(), R.Alloc.cell(st))), R.Stat(st)) == True{} : Bool}:
  +v = {Cr.Cir.Cell{R.Fr.header(fr), Lg.St.reg(st, Mc.R.sp()), ca, cb} : Cr.Cir.Cell}
  +n = R.Alloc.cell(st)
  +s4 = R.Make.st(st, Mc.R.fr(), v)
  +s5 = Lg.St.set(s4, Mc.R.sp(), n)
  +hroom = pr.h_room(x, st, L, R.Push.rts(fr, ca, cb, rs), fs, chs, hs)
  +b1 = pr.push_h(x, st, L, rs, fs, chs, fr, ca, cb, hs, hn)
  +hag = Equal.trans(Bool, Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(s5)), Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(s4)), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(L, Lg.St.cells(st), z), Lg.St.cells(s5), Lg.St.cells(s4), Lg.cells.set(s4, Mc.R.sp(), n)),
    pr.fresh_agree(L, x, st, L, Mc.R.fr(), v, hroom, pr.live_sub_all_in(L, x, st, L, pr.live_sub_refl(L))))
  +b2 = K.bool.and_i(Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(s5)), R.Same(st, s5, R.Push.scr()), hag, hsame)
  +b3 = pr.nat_le_refl(1n+List.length(&2, U32, L))
  +b4 = Equal.trans(Bool, R.Hw(st, s5, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    R.Hw(st, s4, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), True{},
    Equal.cong(U32, Bool, z => Nat.is_le(U32.to_nat(z), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))),
      Lg.St.next(s5), Lg.St.next(s4), Lg.next.set(s4, Mc.R.sp(), n)),
    pr.hw_make(x, st, L, Mc.R.fr(), v, hroom))
  +b5 = Equal.trans(Bool, Nat.is_le(R.Stat(s5), R.Stat(st)), Nat.is_le(R.Stat(s4), R.Stat(st)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(z, R.Stat(st)), R.Stat(s5), R.Stat(s4), pr.stat_set(s4, Mc.R.sp(), n)),
    pr.stat_make_le(x, st, L, Mc.R.fr(), v, hroom, pr.fr_not_static(fr)))
  +p2 = K.bool.and_i(Hp.H(x, s5, Con{n, L}, rs, Con{fr, fs}, chs), R.Kept(st, s5, L, R.Push.scr()), b1, b2)
  +p3 = K.bool.and_i(Hp.H(x, s5, Con{n, L}, rs, Con{fr, fs}, chs) && R.Kept(st, s5, L, R.Push.scr()),
    Nat.is_le(List.length(&2, U32, Con{n, L}), 1n+List.length(&2, U32, L)), p2, b3)
  +p4 = K.bool.and_i(Hp.H(x, s5, Con{n, L}, rs, Con{fr, fs}, chs) && R.Kept(st, s5, L, R.Push.scr()) &&
    Nat.is_le(List.length(&2, U32, Con{n, L}), 1n+List.length(&2, U32, L)),
    R.Hw(st, s5, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), p3, b4)
  Tuple{Con{n, L},
    K.bool.and_i(Hp.H(x, s5, Con{n, L}, rs, Con{fr, fs}, chs) && R.Kept(st, s5, L, R.Push.scr()) &&
      Nat.is_le(List.length(&2, U32, Con{n, L}), 1n+List.length(&2, U32, L)) &&
      R.Hw(st, s5, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), Nat.is_le(R.Stat(s5), R.Stat(st)), p4, b5)}

def R.push.spec(funcs, x, st, L, rs, fs, chs, fr, h, a, b, ca, cb, hs, he):
  +hroom = pr.h_room(x, st, L, R.Push.rts(fr, ca, cb, rs), fs, chs, hs)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +enr0 = pr.fix_nregs(x, st, hfix)
  +bd = I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L))
  +hd = R.Fr.header(fr)
  +sp0 = Lg.St.reg(st, Mc.R.sp())
  +n = R.Alloc.cell(st)
  +v4 = {Cr.Cir.Cell{hd, sp0, ca, cb} : Cr.Cir.Cell}
  +s4 = R.Make.st(st, Mc.R.fr(), v4)
  +s5 = Lg.St.set(s4, Mc.R.sp(), n)
  +eh = pr.evs_con_l(R.Ev(h, x, st, L, []), R.Evs([a, b], x, st, L, []), hd, [ca, cb], he)
  +he2 = pr.evs_con_r(R.Ev(h, x, st, L, []), R.Evs([a, b], x, st, L, []), hd, [ca, cb], he)
  +hlt_sp0 = Equal.trans(Bool, Nat.is_lt(Mc.R.sp(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.sp(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.sp(), z), Lg.St.nregs(st), Mc.Mach.regs(), enr0), {==})
  +esp0 = Lg.reg.some(st, Mc.R.sp(), hlt_sp0)
  +hevs4 = {(
    %Equal.sym(Maybe<&2, U32>, R.Ev(h, x, st, L, []), Some{hd}, eh) :
      {R.Evs.con(_, R.Evs.con(Lg.Reg(st, Mc.R.sp()), R.Evs([a, b], x, st, L, []))) == Some{[hd, sp0, ca, cb]} : Maybe<&2, List<&2, U32>>}
    %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, Mc.R.sp()), Some{sp0}, esp0) :
      {R.Evs.con(Some{hd}, R.Evs.con(_, R.Evs([a, b], x, st, L, []))) == Some{[hd, sp0, ca, cb]} : Maybe<&2, List<&2, U32>>}
    %Equal.sym(Maybe<&2, List<&2, U32>>, R.Evs([a, b], x, st, L, []), Some{[ca, cb]}, he2) :
      {R.Evs.con(Some{hd}, R.Evs.con(Some{sp0}, _)) == Some{[hd, sp0, ca, cb]} : Maybe<&2, List<&2, U32>>}
    {==}) : {R.Evs([h, Mc.M.g(Mc.R.sp()), a, b], x, st, L, []) == Some{[hd, sp0, ca, cb]} : Maybe<&2, List<&2, U32>>}}
  +hlt_fr = Equal.trans(Bool, Nat.is_lt(Mc.R.fr(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.fr(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.fr(), z), Lg.St.nregs(st), Mc.Mach.regs(), enr0), {==})
  +enr4 = Equal.trans(Nat, Lg.St.nregs(s4), Lg.St.nregs(st), Mc.Mach.regs(), pr.make_nregs(st, Mc.R.fr(), v4), enr0)
  +hlt_sp4 = Equal.trans(Bool, Nat.is_lt(Mc.R.sp(), Lg.St.nregs(s4)), Nat.is_lt(Mc.R.sp(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.sp(), z), Lg.St.nregs(s4), Mc.Mach.regs(), enr4), {==})
  tmake = R.make4.spec(funcs, x, st, L, Mc.R.fr(), h, Mc.M.g(Mc.R.sp()), a, b, hd, sp0, ca, cb, hroom, {==}, hevs4)
  tall = Lg.tot.seq.go(funcs, False{}, Cr.Cir.Stmt.make{Mc.R.fr(), h, Mc.M.g(Mc.R.sp()), a, b},
    Mc.M.do([Mc.M.set(Mc.R.sp(), Mc.M.g(Mc.R.fr()))]),
    st, bd, st2 => {st2 == s5 : Cr.Cir.State} & {U32.is_le(Lg.St.next(s4), 268435456) == True{} : Bool}, Lg.No,
    Lg.tot.wk.go(funcs, False{}, Cr.Cir.Stmt.make{Mc.R.fr(), h, Mc.M.g(Mc.R.sp()), a, b}, st, bd, bd,
      z => {z == s4 : Cr.Cir.State} & {U32.is_le(Lg.St.next(z), 268435456) == True{} : Bool},
      z => Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.sp(), Mc.M.g(Mc.R.fr()))]),
        z, bd, st2 => {st2 == s5 : Cr.Cir.State} & {U32.is_le(Lg.St.next(s4), 268435456) == True{} : Bool}, Lg.No),
      Lg.No, Lg.No, pr.nat_le_refl(bd),
      z => p => pr.pair_elim_eq(Cr.Cir.State, z, s4, {U32.is_le(Lg.St.next(z), 268435456) == True{} : Bool},
        Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.sp(), Mc.M.g(Mc.R.fr()))]),
          z, bd, st2 => {st2 == s5 : Cr.Cir.State} & {U32.is_le(Lg.St.next(s4), 268435456) == True{} : Bool}, Lg.No),
        p, ez => hnz => (
          +hn4 = Equal.trans(Bool, U32.is_le(Lg.St.next(s4), 268435456), U32.is_le(Lg.St.next(z), 268435456), True{},
            Equal.cong(Cr.Cir.State, Bool, w => U32.is_le(Lg.St.next(w), 268435456), s4, z, Equal.sym(Cr.Cir.State, z, s4, ez)), hnz)
          %Equal.sym(Cr.Cir.State, z, s4, ez) :
            Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.sp(), Mc.M.g(Mc.R.fr()))]),
              _, bd, st2 => {st2 == s5 : Cr.Cir.State} & {U32.is_le(Lg.St.next(s4), 268435456) == True{} : Bool}, Lg.No)
          Lg.tot.seq.go(funcs, False{}, Mc.M.set(Mc.R.sp(), Mc.M.g(Mc.R.fr())), Cr.Cir.Stmt.nop{},
            s4, bd, w => {w == s5 : Cr.Cir.State} & {U32.is_le(Lg.St.next(s4), 268435456) == True{} : Bool}, Lg.No,
            pr.tot_set(funcs, Mc.R.sp(), Mc.M.g(Mc.R.fr()), s4, bd,
              w => Lg.Tot.with(funcs, Cr.Cir.Stmt.nop{}, w, bd, u => {u == s5 : Cr.Cir.State} & {U32.is_le(Lg.St.next(s4), 268435456) == True{} : Bool}, Lg.No),
              n, pr.make_reg_self(st, Mc.R.fr(), v4, hlt_fr), hlt_sp4,
              pr.tot_nop(funcs, s5, bd, u => {u == s5 : Cr.Cir.State} & {U32.is_le(Lg.St.next(s4), 268435456) == True{} : Bool}, Tuple{{==}, hn4}))))),
      k => z => h0 => h0, tmake))
  tsame = pr.tot_same(funcs, Mc.M.push(h, a, b), st, bd, R.Push.scr(),
    st2 => {st2 == s5 : Cr.Cir.State} & {U32.is_le(Lg.St.next(s4), 268435456) == True{} : Bool}, Lg.No, {==}, {==}, tall)
  Lg.tot.wk.go(funcs, False{}, Mc.M.push(h, a, b), st, bd, bd,
    z => ({z == s5 : Cr.Cir.State} & {U32.is_le(Lg.St.next(s4), 268435456) == True{} : Bool}) & {R.Same(st, z, R.Push.scr()) == True{} : Bool},
    st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, Con{fr, fs}, chs) && R.Kept(st, st2, L, R.Push.scr()) &&
      Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L)) &&
      R.Hw(st, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) && Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool},
    Lg.No, Lg.No, pr.nat_le_refl(bd),
    st2 => p => pr.pair_elim({st2 == s5 : Cr.Cir.State} & {U32.is_le(Lg.St.next(s4), 268435456) == True{} : Bool},
      {R.Same(st, st2, R.Push.scr()) == True{} : Bool},
      &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, Con{fr, fs}, chs) && R.Kept(st, st2, L, R.Push.scr()) &&
        Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L)) &&
        R.Hw(st, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) && Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool},
      p, qex => hsm => pr.pair_elim_eq(Cr.Cir.State, st2, s5, {U32.is_le(Lg.St.next(s4), 268435456) == True{} : Bool},
        &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, Con{fr, fs}, chs) && R.Kept(st, st2, L, R.Push.scr()) &&
          Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L)) &&
          R.Hw(st, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) && Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool},
        qex, ez => hn => (
          %Equal.sym(Cr.Cir.State, st2, s5, ez) :
            &L2:List<&2, U32> -> {Hp.H(x, _, L2, rs, Con{fr, fs}, chs) && R.Kept(st, _, L, R.Push.scr()) &&
              Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L)) &&
              R.Hw(st, _, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) && Nat.is_le(R.Stat(_), R.Stat(st)) == True{} : Bool}
          pr.push_post(x, st, L, rs, fs, chs, fr, ca, cb, hs, hn,
            Equal.trans(Bool, R.Same(st, s5, R.Push.scr()), R.Same(st, st2, R.Push.scr()), True{},
              Equal.cong(Cr.Cir.State, Bool, w => R.Same(st, w, R.Push.scr()), s5, st2, Equal.sym(Cr.Cir.State, st2, s5, ez)), hsm))))),
    k => z => h0 => h0, tsame)

# =============================================================================
# Section 6D-1: Shared sp-disjointness and cell-overwrite helpers (pop + swap)
# =============================================================================

def pr.fk_ne_arg(k: A.FK) -> {U32.is_eq(A.FK.tag(k), Mc.K.arg()) == False{} : Bool}:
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

def pr.or_map_l_v(-A: Type, -A2: Type, -B: Type, e: Or(A, B), f: A -> A2) -> Or(A2, B):
  match e:
    case Inl{a}:
      Inl{f(a)}
    case Inr{b}:
      Inr{b}

def pr.mem_app_or_v(xs: List<&2, U32>, +ys: List<&2, U32>, +q: U32,
  +hm: {K.Mem(List.append(&2, U32, xs, ys), q) == True{} : Bool}) ->
  Or({K.Mem(xs, q) == True{} : Bool}, {K.Mem(ys, q) == True{} : Bool}):
  match xs:
    case Nil{}:
      Inr{hm}
    case Con{+c, +rest}:
      K.bool.case(U32.is_eq(c, q), Or({K.Mem(Con{c, rest}, q) == True{} : Bool}, {K.Mem(ys, q) == True{} : Bool}),
        ht => Inl{(%Equal.sym(Bool, U32.is_eq(c, q), True{}, ht) : {Bool.or(_, K.Mem(rest, q)) == True{} : Bool}; {==})},
        hf => pr.or_map_l_v({K.Mem(rest, q) == True{} : Bool}, {K.Mem(Con{c, rest}, q) == True{} : Bool}, {K.Mem(ys, q) == True{} : Bool},
          pr.mem_app_or_v(rest, ys, q, (%hf : {Bool.or(_, K.Mem(List.append(&2, U32, rest, ys), q)) == True{} : Bool}; hm)),
          hl => (%Equal.sym(Bool, U32.is_eq(c, q), False{}, hf) : {Bool.or(_, K.Mem(rest, q)) == True{} : Bool}; hl)))

def pr.vapp_mem_or(+b: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +q: U32,
  +hm: {K.Mem(Hp.V.app(b, xs, ys), q) == True{} : Bool}) ->
  Or({U32.is_zero(b) == False{} : Bool} & {K.Mem(xs, q) == True{} : Bool}, {K.Mem(ys, q) == True{} : Bool}):
  K.bool.case(U32.is_zero(b),
    Or({U32.is_zero(b) == False{} : Bool} & {K.Mem(xs, q) == True{} : Bool}, {K.Mem(ys, q) == True{} : Bool}),
    hz => Inr{Equal.trans(Bool, K.Mem(ys, q), K.Mem(Hp.V.app(b, xs, ys), q), True{},
      Equal.cong(Bool, Bool, z => K.Mem(Bool.pick(List<&2, U32>, z, ys, List.append(&2, U32, xs, ys)), q),
        True{}, U32.is_zero(b), Equal.sym(Bool, U32.is_zero(b), True{}, hz)), hm)},
    hnz => pr.or_map_l_v({K.Mem(xs, q) == True{} : Bool}, {U32.is_zero(b) == False{} : Bool} & {K.Mem(xs, q) == True{} : Bool}, {K.Mem(ys, q) == True{} : Bool},
      pr.mem_app_or_v(xs, ys, q, Equal.trans(Bool, K.Mem(List.append(&2, U32, xs, ys), q), K.Mem(Hp.V.app(b, xs, ys), q), True{},
        Equal.cong(Bool, Bool, z => K.Mem(Bool.pick(List<&2, U32>, z, ys, List.append(&2, U32, xs, ys)), q),
          False{}, U32.is_zero(b), Equal.sym(Bool, U32.is_zero(b), False{}, hnz)), hm)),
      hl => Tuple{hnz, hl}))

def pr.vapp_mem_elim_k(+b: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +q: U32, -G: Type,
  e: Or({U32.is_zero(b) == False{} : Bool} & {K.Mem(xs, q) == True{} : Bool}, {K.Mem(ys, q) == True{} : Bool}),
  kx: @+hnz: {U32.is_zero(b) == False{} : Bool} -> @+hmx: {K.Mem(xs, q) == True{} : Bool} -> G,
  ky: @+hmy: {K.Mem(ys, q) == True{} : Bool} -> G) -> G:
  match e:
    case Inl{p}:
      match p:
        case Tuple{+hnz, hmx}:
          kx(hnz, hmx)
    case Inr{+hmy}:
      ky(hmy)

def pr.vapp_mem_elim(+b: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +q: U32, -G: Type,
  +hm: {K.Mem(Hp.V.app(b, xs, ys), q) == True{} : Bool},
  kx: @+hnz: {U32.is_zero(b) == False{} : Bool} -> @+hmx: {K.Mem(xs, q) == True{} : Bool} -> G,
  ky: @+hmy: {K.Mem(ys, q) == True{} : Bool} -> G) -> G:
  pr.vapp_mem_elim_k(b, xs, ys, q, G, pr.vapp_mem_or(b, xs, ys, q, hm), kx, ky)

def pr.vopt_mem_or(+b: U32, +x: U32, +ys: List<&2, U32>, +q: U32,
  +hm: {K.Mem(Hp.V.opt(b, x, ys), q) == True{} : Bool}) ->
  Or({U32.is_zero(b) == False{} : Bool} & {x == q : U32}, {K.Mem(ys, q) == True{} : Bool}):
  K.bool.case(U32.is_zero(b),
    Or({U32.is_zero(b) == False{} : Bool} & {x == q : U32}, {K.Mem(ys, q) == True{} : Bool}),
    hz => Inr{Equal.trans(Bool, K.Mem(ys, q), K.Mem(Hp.V.opt(b, x, ys), q), True{},
      Equal.cong(Bool, Bool, z => K.Mem(Bool.pick(List<&2, U32>, z, ys, Con{x, ys}), q),
        True{}, U32.is_zero(b), Equal.sym(Bool, U32.is_zero(b), True{}, hz)), hm)},
    hnz => (
      +hm1 = Equal.trans(Bool, K.Mem(Con{x, ys}, q), K.Mem(Hp.V.opt(b, x, ys), q), True{},
        Equal.cong(Bool, Bool, z => K.Mem(Bool.pick(List<&2, U32>, z, ys, Con{x, ys}), q),
          False{}, U32.is_zero(b), Equal.sym(Bool, U32.is_zero(b), False{}, hnz)), hm)
      K.bool.case(U32.is_eq(x, q),
        Or({U32.is_zero(b) == False{} : Bool} & {x == q : U32}, {K.Mem(ys, q) == True{} : Bool}),
        heq => Inl{Tuple{hnz, pr.u32_eq_ok(x, q, heq)}},
        hne => Inr{(%hne : {Bool.or(_, K.Mem(ys, q)) == True{} : Bool}; hm1)})))

def pr.vopt_mem_elim_k(+b: U32, +x: U32, +ys: List<&2, U32>, +q: U32, -G: Type,
  e: Or({U32.is_zero(b) == False{} : Bool} & {x == q : U32}, {K.Mem(ys, q) == True{} : Bool}),
  kx: @+hnz: {U32.is_zero(b) == False{} : Bool} -> @+ex: {x == q : U32} -> G,
  ky: @+hmy: {K.Mem(ys, q) == True{} : Bool} -> G) -> G:
  match e:
    case Inl{p}:
      match p:
        case Tuple{+hnz, ex}:
          kx(hnz, ex)
    case Inr{+hmy}:
      ky(hmy)

def pr.vopt_mem_elim(+b: U32, +x: U32, +ys: List<&2, U32>, +q: U32, -G: Type,
  +hm: {K.Mem(Hp.V.opt(b, x, ys), q) == True{} : Bool},
  kx: @+hnz: {U32.is_zero(b) == False{} : Bool} -> @+ex: {x == q : U32} -> G,
  ky: @+hmy: {K.Mem(ys, q) == True{} : Bool} -> G) -> G:
  pr.vopt_mem_elim_k(b, x, ys, q, G, pr.vopt_mem_or(b, x, ys, q, hm), kx, ky)

def pr.vcells_all_lt25_step(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +q: U32,
  +he: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hm: {K.Mem(Hp.V.cells(1n+f, m, c), q) == True{} : Bool},
  r2c: @+c2: U32 -> @+d2: Nat -> @+t2: Bk.Term ->
       @+he2: {Hp.V.tm(f, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} ->
       @+hm2: {K.Mem(Hp.V.cells(f, m, c2), q) == True{} : Bool} ->
       {U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool},
  r2k: @+c2: U32 -> @+d2: Nat -> @+t2: Bk.Term ->
       @+he2: {Hp.V.tm(f, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} ->
       @+hm2: {K.Mem(Hp.V.cells(f, m, c2), q) == True{} : Bool} ->
       {U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool},
  r3c: @+c2: U32 -> @+d2: Nat -> @+t2: Bk.Term ->
       @+he2: {Hp.V.tm(f, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} ->
       @+hm2: {K.Mem(Hp.V.cells(f, m, c2), q) == True{} : Bool} ->
       {U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool},
  r3k: @+c2: U32 -> @+d2: Nat -> @+t2: Bk.Term ->
       @+he2: {Hp.V.tm(f, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} ->
       @+hm2: {K.Mem(Hp.V.cells(f, m, c2), q) == True{} : Bool} ->
       {U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool},
  on_aux: @+haux: {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool} ->
          @+hm3: {K.Mem(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), q) == True{} : Bool} ->
          {U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool}:
  +hnb = pr.vtm_not_build(1n+f, x, m, c, d, t, he)
  +mk = Hs.Tbl.mask(Hp.Tg(m, c))
  +emk = Equal.cong(Bool, U32, z => Bool.pick(U32, z,
    U32.and(mk, U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), mk),
    Hp.Fl(m, c, Mc.F.build()), False{}, hnb)
  +hm0 = Equal.trans(Bool,
    K.Mem(Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
      Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))}, q),
    K.Mem(Hp.V.cells(1n+f, m, c), q), True{},
    Equal.cong(U32, Bool, z => K.Mem(Con{c, Hp.V.app(U32.and(z, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
      Hp.V.app(U32.and(z, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))}, q),
      mk, Hp.V.mask(m, c), Equal.sym(U32, Hp.V.mask(m, c), mk, emk)), hm)
  pr.or_elim(U32.is_eq(c, q),
    K.Mem(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
      Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), q),
    {U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool}, hm0,
    heq => Equal.trans(Bool, U32.is_lt(Hp.Tg(m, q), 25), U32.is_lt(Hp.Tg(m, c), 25), True{},
      Equal.cong(U32, Bool, z => U32.is_lt(Hp.Tg(m, z), 25), q, c, Equal.sym(U32, c, q, pr.u32_eq_ok(c, q, heq))),
      pr.vtm_tag_lt25(1n+f, x, m, c, d, t, he)),
    hm1 => pr.vapp_mem_elim(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
      Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []),
      q, {U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool}, hm1,
      hnz2 => hm2 =>
        K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()),
          {U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool},
          hcon => pr.vcon_elim(f, x, m, c, d, t, {U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool},
            he, pr.u32_eq_ok(Hp.Tg(m, c), Mc.T.con(), hcon),
            hd => _ => ehd => _ => r2c(Hp.Fd(2n, m, c), d, hd, ehd, hm2)),
          hncon => (
            +hd = K.bool.and_i(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), True{},
              Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_eq(Hp.Tg(m, c), Mc.T.con()), False{}, hncon), {==})
            pr.vcells_kid_elim(f, x, m, c, d, 2n, t, {U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool}, he, hnz2, hd,
              u => eu => r2k(Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), u, eu, hm2)))),
      hm2 => pr.vapp_mem_elim(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [],
        q, {U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool}, hm2,
        hnz3 => hm3 =>
          K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()),
            {U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool},
            hcon => pr.vcon_elim(f, x, m, c, d, t, {U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool},
              he, pr.u32_eq_ok(Hp.Tg(m, c), Mc.T.con(), hcon),
              _ => tl => _ => etl => r3c(Hp.Fd(3n, m, c), d, tl, etl, hm3)),
            hncon =>
              K.bool.case(Hp.V.has_aux(Hp.Tg(m, c)),
                {U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool},
                haux => on_aux(haux, hm3),
                hnaux => (
                  +hd = K.bool.and_i(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), Bool.not(Hp.V.has_aux(Hp.Tg(m, c))),
                    Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_eq(Hp.Tg(m, c), Mc.T.con()), False{}, hncon),
                    Equal.cong(Bool, Bool, z => Bool.not(z), Hp.V.has_aux(Hp.Tg(m, c)), False{}, hnaux))
                  pr.vcells_kid_elim(f, x, m, c, d, 3n, t, {U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool}, he, hnz3, hd,
                    u => eu => r3k(Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), u, eu, hm3))))),
        hm3 => K.bool.ff({U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool}, hm3))))

def pr.vcells_all_lt25(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +q: U32,
  +he: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hm: {K.Mem(Hp.V.cells(g, m, c), q) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool}:
  match g:
    case 0n:
      K.bool.ff({U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool}, hm)
    case 1n:
      pr.vcells_all_lt25_step(0n, x, m, c, d, t, q, he, hm,
        c2 => d2 => t2 => he2 => hm2 => K.bool.ff({U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool}, hm2),
        c2 => d2 => t2 => he2 => hm2 => K.bool.ff({U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool}, hm2),
        c2 => d2 => t2 => he2 => hm2 => K.bool.ff({U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool}, hm2),
        c2 => d2 => t2 => he2 => hm2 => K.bool.ff({U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool}, hm2),
        haux => hm3 => Empty.absurd({U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool}, Hp.view.aux_deep(x, m, c, d, t, he, haux)))
    case 2n++f2:
      pr.vcells_all_lt25_step(1n+f2, x, m, c, d, t, q, he, hm,
        c2 => d2 => t2 => he2 => hm2 => pr.vcells_all_lt25(1n+f2, x, m, c2, d2, t2, q, he2, hm2),
        c2 => d2 => t2 => he2 => hm2 => pr.vcells_all_lt25(1n+f2, x, m, c2, d2, t2, q, he2, hm2),
        c2 => d2 => t2 => he2 => hm2 => pr.vcells_all_lt25(1n+f2, x, m, c2, d2, t2, q, he2, hm2),
        c2 => d2 => t2 => he2 => hm2 => pr.vcells_all_lt25(1n+f2, x, m, c2, d2, t2, q, he2, hm2),
        haux => hm3 => (
          +p = Hp.Fd(3n, m, c)
          pr.vaux_elim(f2, x, m, c, d, t, {U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool}, he, haux,
            ta => tb => hachk => ea => eb => (
              +emkp = pr.vaux_mask_3(m, p, t, hachk)
              +hmp0 = Equal.trans(Bool,
                K.Mem(Con{p, List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(2n, m, p)),
                  List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), []))}, q),
                K.Mem(Hp.V.cells(1n+f2, m, p), q), True{},
                Equal.cong(U32, Bool, z => K.Mem(Con{p, Hp.V.app(U32.and(z, 1), Hp.V.cells(f2, m, Hp.Fd(2n, m, p)),
                  Hp.V.app(U32.and(z, 2), Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), []))}, q),
                  3, Hp.V.mask(m, p), Equal.sym(U32, Hp.V.mask(m, p), 3, emkp)), hm3)
              pr.or_elim(U32.is_eq(p, q),
                K.Mem(List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(2n, m, p)),
                  List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), [])), q),
                {U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool}, hmp0,
                heqp => pr.vaux_chk_parts(m, p, Hp.V.aux.tag(t), {U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool}, hachk,
                  etgp => _ => Equal.trans(Bool, U32.is_lt(Hp.Tg(m, q), 25), U32.is_lt(Hp.V.aux.tag(t), 25), True{},
                    Equal.cong(U32, Bool, z => U32.is_lt(z, 25), Hp.Tg(m, q), Hp.V.aux.tag(t),
                      Equal.trans(U32, Hp.Tg(m, q), Hp.Tg(m, p), Hp.V.aux.tag(t),
                        Equal.cong(U32, U32, z => Hp.Tg(m, z), q, p, Equal.sym(U32, p, q, pr.u32_eq_ok(p, q, heqp))), etgp)),
                    pr.aux_tag_lt25(t))),
                hmp1 => pr.mem_app_elim(Hp.V.cells(f2, m, Hp.Fd(2n, m, p)),
                  List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), []), q,
                  {U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool}, hmp1,
                  hma => pr.vcells_all_lt25(f2, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n)), ta, q, ea, hma),
                  hmb0 => pr.mem_app_elim(Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), [], q,
                    {U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool}, hmb0,
                    hmb => pr.vcells_all_lt25(f2, x, m, Hp.Fd(3n, m, p), d, tb, q, eb, hmb),
                    hnil => K.bool.ff({U32.is_lt(Hp.Tg(m, q), 25) == True{} : Bool}, hnil))))))))

def pr.vcells_not_mem_ge25(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +sp: U32,
  +hvis: {Hp.V.is(Hp.V.tm(g, x, m, c, d), t) == True{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(m, sp), 25) == False{} : Bool}) ->
  {K.Mem(Hp.V.cells(g, m, c), sp) == False{} : Bool}:
  K.bool.case(K.Mem(Hp.V.cells(g, m, c), sp), {K.Mem(Hp.V.cells(g, m, c), sp) == False{} : Bool},
    hm => pr.vis_elim(Hp.V.tm(g, x, m, c, d), t, {K.Mem(Hp.V.cells(g, m, c), sp) == False{} : Bool}, hvis,
      he => K.bool.tf2({K.Mem(Hp.V.cells(g, m, c), sp) == False{} : Bool}, U32.is_lt(Hp.Tg(m, sp), 25),
        pr.vcells_all_lt25(g, x, m, c, d, t, sp, he, hm), hge25)),
    hf => hf)

def pr.vtm_ptrs_lt25_aux(f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +p: U32,
  +he: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +e3: {Hp.Fd(3n, m, c) == p : U32},
  +haux: {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}:
  match f:
    case 0n:
      Empty.absurd({U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, Hp.view.aux_deep(x, m, c, d, t, he, haux))
    case 1n++f2:
      pr.vaux_elim(f2, x, m, c, d, t, {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, he, haux,
        _ => _ => hachk => _ => _ =>
          pr.vaux_chk_parts(m, Hp.Fd(3n, m, c), Hp.V.aux.tag(t), {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hachk,
            etgp => _ => Equal.trans(Bool, U32.is_lt(Hp.Tg(m, p), 25), U32.is_lt(Hp.V.aux.tag(t), 25), True{},
              Equal.cong(U32, Bool, z => U32.is_lt(z, 25), Hp.Tg(m, p), Hp.V.aux.tag(t),
                Equal.trans(U32, Hp.Tg(m, p), Hp.Tg(m, Hp.Fd(3n, m, c)), Hp.V.aux.tag(t),
                  Equal.cong(U32, U32, z => Hp.Tg(m, z), p, Hp.Fd(3n, m, c), Equal.sym(U32, Hp.Fd(3n, m, c), p, e3)), etgp)),
              pr.aux_tag_lt25(t))))

def pr.vtm_ptrs_lt25(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +p: U32,
  +he: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hmp: {K.Mem(Hp.Ptrs(m, c), p) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}:
  +hnb = pr.vtm_not_build(1n+f, x, m, c, d, t, he)
  +mk = Hs.Tbl.mask(Hp.Tg(m, c))
  +emk = Equal.cong(Bool, U32, z => Bool.pick(U32, z,
    U32.and(mk, U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), mk),
    Hp.Fl(m, c, Mc.F.build()), False{}, hnb)
  +hm0 = Equal.trans(Bool,
    K.Mem(Hp.V.opt(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), [])), p),
    K.Mem(Hp.Ptrs(m, c), p), True{},
    Equal.cong(U32, Bool, z => K.Mem(Hp.V.opt(U32.and(z, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(z, 2), Hp.Fd(3n, m, c), [])), p),
      mk, Hp.V.mask(m, c), Equal.sym(U32, Hp.V.mask(m, c), mk, emk)), hmp)
  pr.vopt_mem_elim(U32.and(mk, 1), Hp.Fd(2n, m, c),
    Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), []),
    p, {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hm0,
    hnz2 => e2 =>
      K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()),
        {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool},
        hcon => pr.vcon_elim(f, x, m, c, d, t, {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool},
          he, pr.u32_eq_ok(Hp.Tg(m, c), Mc.T.con(), hcon),
          hd => _ => ehd => _ => Equal.trans(Bool, U32.is_lt(Hp.Tg(m, p), 25), U32.is_lt(Hp.Tg(m, Hp.Fd(2n, m, c)), 25), True{},
            Equal.cong(U32, Bool, z => U32.is_lt(Hp.Tg(m, z), 25), p, Hp.Fd(2n, m, c), Equal.sym(U32, Hp.Fd(2n, m, c), p, e2)),
            pr.vtm_tag_lt25(f, x, m, Hp.Fd(2n, m, c), d, hd, ehd))),
        hncon => (
          +hd = K.bool.and_i(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), True{},
            Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_eq(Hp.Tg(m, c), Mc.T.con()), False{}, hncon), {==})
          pr.vcells_kid_elim(f, x, m, c, d, 2n, t, {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, he, hnz2, hd,
            u => eu => Equal.trans(Bool, U32.is_lt(Hp.Tg(m, p), 25), U32.is_lt(Hp.Tg(m, Hp.Fd(2n, m, c)), 25), True{},
              Equal.cong(U32, Bool, z => U32.is_lt(Hp.Tg(m, z), 25), p, Hp.Fd(2n, m, c), Equal.sym(U32, Hp.Fd(2n, m, c), p, e2)),
              pr.vtm_tag_lt25(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), u, eu))))),
    hm1 => pr.vopt_mem_elim(U32.and(mk, 2), Hp.Fd(3n, m, c), [],
      p, {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hm1,
      hnz3 => e3 =>
        K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()),
          {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool},
          hcon => pr.vcon_elim(f, x, m, c, d, t, {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool},
            he, pr.u32_eq_ok(Hp.Tg(m, c), Mc.T.con(), hcon),
            _ => tl => _ => etl => Equal.trans(Bool, U32.is_lt(Hp.Tg(m, p), 25), U32.is_lt(Hp.Tg(m, Hp.Fd(3n, m, c)), 25), True{},
              Equal.cong(U32, Bool, z => U32.is_lt(Hp.Tg(m, z), 25), p, Hp.Fd(3n, m, c), Equal.sym(U32, Hp.Fd(3n, m, c), p, e3)),
              pr.vtm_tag_lt25(f, x, m, Hp.Fd(3n, m, c), d, tl, etl))),
          hncon =>
            K.bool.case(Hp.V.has_aux(Hp.Tg(m, c)),
              {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool},
              haux => pr.vtm_ptrs_lt25_aux(f, x, m, c, d, t, p, he, e3, haux),
              hnaux => (
                +hd = K.bool.and_i(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), Bool.not(Hp.V.has_aux(Hp.Tg(m, c))),
                  Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_eq(Hp.Tg(m, c), Mc.T.con()), False{}, hncon),
                  Equal.cong(Bool, Bool, z => Bool.not(z), Hp.V.has_aux(Hp.Tg(m, c)), False{}, hnaux))
                pr.vcells_kid_elim(f, x, m, c, d, 3n, t, {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, he, hnz3, hd,
                  u => eu => Equal.trans(Bool, U32.is_lt(Hp.Tg(m, p), 25), U32.is_lt(Hp.Tg(m, Hp.Fd(3n, m, c)), 25), True{},
                    Equal.cong(U32, Bool, z => U32.is_lt(Hp.Tg(m, z), 25), p, Hp.Fd(3n, m, c), Equal.sym(U32, Hp.Fd(3n, m, c), p, e3)),
                    pr.vtm_tag_lt25(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), u, eu)))))),
      hm2 => K.bool.ff({U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hm2)))

def pr.vcells_ptrs_lt25_step(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +l: U32, +p: U32,
  +he: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hml: {K.Mem(Hp.V.cells(1n+f, m, c), l) == True{} : Bool},
  +hmp: {K.Mem(Hp.Ptrs(m, l), p) == True{} : Bool},
  r2c: @+c2: U32 -> @+d2: Nat -> @+t2: Bk.Term ->
       @+he2: {Hp.V.tm(f, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} ->
       @+hml2: {K.Mem(Hp.V.cells(f, m, c2), l) == True{} : Bool} ->
       {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool},
  r2k: @+c2: U32 -> @+d2: Nat -> @+t2: Bk.Term ->
       @+he2: {Hp.V.tm(f, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} ->
       @+hml2: {K.Mem(Hp.V.cells(f, m, c2), l) == True{} : Bool} ->
       {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool},
  r3c: @+c2: U32 -> @+d2: Nat -> @+t2: Bk.Term ->
       @+he2: {Hp.V.tm(f, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} ->
       @+hml2: {K.Mem(Hp.V.cells(f, m, c2), l) == True{} : Bool} ->
       {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool},
  r3k: @+c2: U32 -> @+d2: Nat -> @+t2: Bk.Term ->
       @+he2: {Hp.V.tm(f, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} ->
       @+hml2: {K.Mem(Hp.V.cells(f, m, c2), l) == True{} : Bool} ->
       {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool},
  on_aux: @+haux: {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool} ->
          @+hm3: {K.Mem(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), l) == True{} : Bool} ->
          {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}:
  +hnb = pr.vtm_not_build(1n+f, x, m, c, d, t, he)
  +mk = Hs.Tbl.mask(Hp.Tg(m, c))
  +emk = Equal.cong(Bool, U32, z => Bool.pick(U32, z,
    U32.and(mk, U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), mk),
    Hp.Fl(m, c, Mc.F.build()), False{}, hnb)
  +hm0 = Equal.trans(Bool,
    K.Mem(Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
      Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))}, l),
    K.Mem(Hp.V.cells(1n+f, m, c), l), True{},
    Equal.cong(U32, Bool, z => K.Mem(Con{c, Hp.V.app(U32.and(z, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
      Hp.V.app(U32.and(z, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))}, l),
      mk, Hp.V.mask(m, c), Equal.sym(U32, Hp.V.mask(m, c), mk, emk)), hml)
  pr.or_elim(U32.is_eq(c, l),
    K.Mem(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
      Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), l),
    {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hm0,
    heq => pr.vtm_ptrs_lt25(f, x, m, c, d, t, p, he,
      Equal.trans(Bool, K.Mem(Hp.Ptrs(m, c), p), K.Mem(Hp.Ptrs(m, l), p), True{},
        Equal.cong(U32, Bool, z => K.Mem(Hp.Ptrs(m, z), p), c, l, pr.u32_eq_ok(c, l, heq)), hmp)),
    hm1 => pr.vapp_mem_elim(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
      Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []),
      l, {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hm1,
      hnz2 => hm2 =>
        K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()),
          {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool},
          hcon => pr.vcon_elim(f, x, m, c, d, t, {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool},
            he, pr.u32_eq_ok(Hp.Tg(m, c), Mc.T.con(), hcon),
            hd => _ => ehd => _ => r2c(Hp.Fd(2n, m, c), d, hd, ehd, hm2)),
          hncon => (
            +hd = K.bool.and_i(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), True{},
              Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_eq(Hp.Tg(m, c), Mc.T.con()), False{}, hncon), {==})
            pr.vcells_kid_elim(f, x, m, c, d, 2n, t, {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, he, hnz2, hd,
              u => eu => r2k(Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), u, eu, hm2)))),
      hm2 => pr.vapp_mem_elim(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [],
        l, {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hm2,
        hnz3 => hm3 =>
          K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()),
            {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool},
            hcon => pr.vcon_elim(f, x, m, c, d, t, {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool},
              he, pr.u32_eq_ok(Hp.Tg(m, c), Mc.T.con(), hcon),
              _ => tl => _ => etl => r3c(Hp.Fd(3n, m, c), d, tl, etl, hm3)),
            hncon =>
              K.bool.case(Hp.V.has_aux(Hp.Tg(m, c)),
                {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool},
                haux => on_aux(haux, hm3),
                hnaux => (
                  +hd = K.bool.and_i(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), Bool.not(Hp.V.has_aux(Hp.Tg(m, c))),
                    Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_eq(Hp.Tg(m, c), Mc.T.con()), False{}, hncon),
                    Equal.cong(Bool, Bool, z => Bool.not(z), Hp.V.has_aux(Hp.Tg(m, c)), False{}, hnaux))
                  pr.vcells_kid_elim(f, x, m, c, d, 3n, t, {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, he, hnz3, hd,
                    u => eu => r3k(Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), u, eu, hm3))))),
        hm3 => K.bool.ff({U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hm3))))

def pr.vcells_ptrs_lt25(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +l: U32, +p: U32,
  +he: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hml: {K.Mem(Hp.V.cells(g, m, c), l) == True{} : Bool},
  +hmp: {K.Mem(Hp.Ptrs(m, l), p) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}:
  match g:
    case 0n:
      K.bool.ff({U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hml)
    case 1n:
      pr.vcells_ptrs_lt25_step(0n, x, m, c, d, t, l, p, he, hml, hmp,
        c2 => d2 => t2 => he2 => hml2 => K.bool.ff({U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hml2),
        c2 => d2 => t2 => he2 => hml2 => K.bool.ff({U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hml2),
        c2 => d2 => t2 => he2 => hml2 => K.bool.ff({U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hml2),
        c2 => d2 => t2 => he2 => hml2 => K.bool.ff({U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hml2),
        haux => hm3 => Empty.absurd({U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, Hp.view.aux_deep(x, m, c, d, t, he, haux)))
    case 2n++f2:
      pr.vcells_ptrs_lt25_step(1n+f2, x, m, c, d, t, l, p, he, hml, hmp,
        c2 => d2 => t2 => he2 => hml2 => pr.vcells_ptrs_lt25(1n+f2, x, m, c2, d2, t2, l, p, he2, hml2, hmp),
        c2 => d2 => t2 => he2 => hml2 => pr.vcells_ptrs_lt25(1n+f2, x, m, c2, d2, t2, l, p, he2, hml2, hmp),
        c2 => d2 => t2 => he2 => hml2 => pr.vcells_ptrs_lt25(1n+f2, x, m, c2, d2, t2, l, p, he2, hml2, hmp),
        c2 => d2 => t2 => he2 => hml2 => pr.vcells_ptrs_lt25(1n+f2, x, m, c2, d2, t2, l, p, he2, hml2, hmp),
        haux => hm3 => (
          +q = Hp.Fd(3n, m, c)
          pr.vaux_elim(f2, x, m, c, d, t, {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, he, haux,
            ta => tb => hachk => ea => eb => (
              +emkq = pr.vaux_mask_3(m, q, t, hachk)
              +hmq0 = Equal.trans(Bool,
                K.Mem(Con{q, List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(2n, m, q)),
                  List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, q)), []))}, l),
                K.Mem(Hp.V.cells(1n+f2, m, q), l), True{},
                Equal.cong(U32, Bool, z => K.Mem(Con{q, Hp.V.app(U32.and(z, 1), Hp.V.cells(f2, m, Hp.Fd(2n, m, q)),
                  Hp.V.app(U32.and(z, 2), Hp.V.cells(f2, m, Hp.Fd(3n, m, q)), []))}, l),
                  3, Hp.V.mask(m, q), Equal.sym(U32, Hp.V.mask(m, q), 3, emkq)), hm3)
              pr.or_elim(U32.is_eq(q, l),
                K.Mem(List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(2n, m, q)),
                  List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, q)), [])), l),
                {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hmq0,
                heqq => (
                  +hmpq = Equal.trans(Bool,
                    K.Mem([Hp.Fd(2n, m, q), Hp.Fd(3n, m, q)], p),
                    K.Mem(Hp.Ptrs(m, l), p), True{},
                    Equal.trans(Bool, K.Mem([Hp.Fd(2n, m, q), Hp.Fd(3n, m, q)], p), K.Mem(Hp.Ptrs(m, q), p), K.Mem(Hp.Ptrs(m, l), p),
                      Equal.cong(U32, Bool, z => K.Mem(Hp.V.opt(U32.and(z, 1), Hp.Fd(2n, m, q), Hp.V.opt(U32.and(z, 2), Hp.Fd(3n, m, q), [])), p),
                        3, Hp.V.mask(m, q), Equal.sym(U32, Hp.V.mask(m, q), 3, emkq)),
                      Equal.cong(U32, Bool, z => K.Mem(Hp.Ptrs(m, z), p), q, l, pr.u32_eq_ok(q, l, heqq))), hmp)
                  pr.or_elim(U32.is_eq(Hp.Fd(2n, m, q), p), K.Mem([Hp.Fd(3n, m, q)], p),
                    {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hmpq,
                    heq2 => Equal.trans(Bool, U32.is_lt(Hp.Tg(m, p), 25), U32.is_lt(Hp.Tg(m, Hp.Fd(2n, m, q)), 25), True{},
                      Equal.cong(U32, Bool, z => U32.is_lt(Hp.Tg(m, z), 25), p, Hp.Fd(2n, m, q), Equal.sym(U32, Hp.Fd(2n, m, q), p, pr.u32_eq_ok(Hp.Fd(2n, m, q), p, heq2))),
                      pr.vtm_tag_lt25(f2, x, m, Hp.Fd(2n, m, q), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n)), ta, ea)),
                    hmp3 => pr.or_elim(U32.is_eq(Hp.Fd(3n, m, q), p), False{},
                      {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hmp3,
                      heq3 => Equal.trans(Bool, U32.is_lt(Hp.Tg(m, p), 25), U32.is_lt(Hp.Tg(m, Hp.Fd(3n, m, q)), 25), True{},
                        Equal.cong(U32, Bool, z => U32.is_lt(Hp.Tg(m, z), 25), p, Hp.Fd(3n, m, q), Equal.sym(U32, Hp.Fd(3n, m, q), p, pr.u32_eq_ok(Hp.Fd(3n, m, q), p, heq3))),
                        pr.vtm_tag_lt25(f2, x, m, Hp.Fd(3n, m, q), d, tb, eb)),
                      hf => K.bool.ff({U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hf)))),
                hmq1 => pr.mem_app_elim(Hp.V.cells(f2, m, Hp.Fd(2n, m, q)),
                  List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, q)), []), l,
                  {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hmq1,
                  hma => pr.vcells_ptrs_lt25(f2, x, m, Hp.Fd(2n, m, q), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n)), ta, l, p, ea, hma, hmp),
                  hmb0 => pr.mem_app_elim(Hp.V.cells(f2, m, Hp.Fd(3n, m, q)), [], l,
                    {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hmb0,
                    hmb => pr.vcells_ptrs_lt25(f2, x, m, Hp.Fd(3n, m, q), d, tb, l, p, eb, hmb, hmp),
                    hnil => K.bool.ff({U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hnil))))))))

def pr.cov_go_mem(cs: List<&2, U32>, +m: Cr.Cir.Cells, +hs: List<&2, U32>, +l: U32,
  +hgo: {Hp.Cov.go(cs, m, hs) == True{} : Bool}, +hm: {K.Mem(cs, l) == True{} : Bool}) ->
  {Bool.not(Hp.Fl(m, l, Mc.F.build())) && (Hp.Fl(m, l, Mc.F.static()) || K.Mem(hs, l)) && Hp.V.st.ok(m, l) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({Bool.not(Hp.Fl(m, l, Mc.F.build())) && (Hp.Fl(m, l, Mc.F.static()) || K.Mem(hs, l)) && Hp.V.st.ok(m, l) == True{} : Bool}, hm)
    case Con{+c, +rest}:
      +hc = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)) && Hp.V.st.ok(m, c),
        Hp.Cov.go(rest, m, hs), hgo)
      +hr = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)) && Hp.V.st.ok(m, c),
        Hp.Cov.go(rest, m, hs), hgo)
      pr.or_elim(U32.is_eq(c, l), K.Mem(rest, l),
        {Bool.not(Hp.Fl(m, l, Mc.F.build())) && (Hp.Fl(m, l, Mc.F.static()) || K.Mem(hs, l)) && Hp.V.st.ok(m, l) == True{} : Bool}, hm,
        heq => Equal.trans(Bool,
          Bool.not(Hp.Fl(m, l, Mc.F.build())) && (Hp.Fl(m, l, Mc.F.static()) || K.Mem(hs, l)) && Hp.V.st.ok(m, l),
          Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)) && Hp.V.st.ok(m, c), True{},
          Equal.cong(U32, Bool, z => Bool.not(Hp.Fl(m, z, Mc.F.build())) && (Hp.Fl(m, z, Mc.F.static()) || K.Mem(hs, z)) && Hp.V.st.ok(m, z),
            l, c, Equal.sym(U32, c, l, pr.u32_eq_ok(c, l, heq))), hc),
        hmr => pr.cov_go_mem(rest, m, hs, l, hr, hmr))

def pr.all_static_mem(ps: List<&2, U32>, +m: Cr.Cir.Cells, +p: U32,
  +has: {Hp.V.all.static(ps, m) == True{} : Bool}, +hm: {K.Mem(ps, p) == True{} : Bool}) ->
  {Hp.Fl(m, p, Mc.F.static()) == True{} : Bool}:
  match ps:
    case Nil{}:
      K.bool.ff({Hp.Fl(m, p, Mc.F.static()) == True{} : Bool}, hm)
    case Con{+c, +rest}:
      +hc = K.bool.and_l(Hp.Fl(m, c, Mc.F.static()), Hp.V.all.static(rest, m), has)
      +hr = K.bool.and_r(Hp.Fl(m, c, Mc.F.static()), Hp.V.all.static(rest, m), has)
      pr.or_elim(U32.is_eq(c, p), K.Mem(rest, p), {Hp.Fl(m, p, Mc.F.static()) == True{} : Bool}, hm,
        heq => Equal.trans(Bool, Hp.Fl(m, p, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), True{},
          Equal.cong(U32, Bool, z => Hp.Fl(m, z, Mc.F.static()), p, c, Equal.sym(U32, c, p, pr.u32_eq_ok(c, p, heq))), hc),
        hmr => pr.all_static_mem(rest, m, p, hr, hmr))

def pr.nat_not_lt_self(n: Nat, h: N.Le(1n+n, n)) -> Empty:
  match n:
    case 0n:
      h
    case 1n+p:
      pr.nat_not_lt_self(p, h)

def pr.u32_lt_not_le(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) ->
  {U32.is_le(b, a) == False{} : Bool}:
  K.bool.case(U32.is_le(b, a), {U32.is_le(b, a) == False{} : Bool},
    ht => Empty.absurd({U32.is_le(b, a) == False{} : Bool},
      pr.nat_not_lt_self(U32.to_nat(a), N.le_trans(1n+U32.to_nat(a), U32.to_nat(b), U32.to_nat(a),
        pr.u32_lt_nat(a, b, h), pr.u32_le_nat(b, a, ht)))),
    hf => hf)

def pr.own_not_img(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +hfix: {Hp.Fix(x, st) == True{} : Bool}, +hown: {Hp.V.own(x, st, c) == True{} : Bool}) ->
  {Hp.V.img(x, Lg.St.cells(st), c) == False{} : Bool}:
  +hfi_le = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hown)
  +him_lt_c = pr.u32_lt_le_trans(Hp.Cx.im(x), Hp.Cx.fi(x), c, pr.fix_im_lt_fi(x, st, hfix), hfi_le)
  +hnle = pr.u32_lt_not_le(Hp.Cx.im(x), c, him_lt_c)
  %Equal.sym(Bool, U32.is_le(c, Hp.Cx.im(x)), False{}, hnle) :
    {Bool.and(Bool.and(Bool.not(U32.is_zero(c)), _), Hp.Fl(Lg.St.cells(st), c, Mc.F.static())) == False{} : Bool}
  K.bool.case(Bool.not(U32.is_zero(c)),
    {Bool.and(Bool.and(Bool.not(U32.is_zero(c)), False{}), Hp.Fl(Lg.St.cells(st), c, Mc.F.static())) == False{} : Bool},
    ht => (
      %Equal.sym(Bool, Bool.not(U32.is_zero(c)), True{}, ht) :
        {Bool.and(Bool.and(_, False{}), Hp.Fl(Lg.St.cells(st), c, Mc.F.static())) == False{} : Bool}
      {==}),
    hf => (
      %Equal.sym(Bool, Bool.not(U32.is_zero(c)), False{}, hf) :
        {Bool.and(Bool.and(_, False{}), Hp.Fl(Lg.St.cells(st), c, Mc.F.static())) == False{} : Bool}
      {==}))

def pr.own_in_live(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hown: {Hp.V.own(x, st, c) == True{} : Bool},
  +hin: {Hp.V.in(x, st, L, c) == True{} : Bool}) ->
  {K.Mem(L, c) == True{} : Bool}:
  pr.or_elim(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c), {K.Mem(L, c) == True{} : Bool}, hin,
    hm => hm,
    hi => K.bool.tf2({K.Mem(L, c) == True{} : Bool}, Hp.V.img(x, Lg.St.cells(st), c), hi, pr.own_not_img(x, st, c, hfix, hown)))

def pr.rts_cells_ptrs_lt25(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st: Cr.Cir.State, +l: U32, +p: U32,
  +hrts: {Hp.Rts(rs, x, st) == True{} : Bool},
  +hml: {K.Mem(Hp.Rts.cells(rs, st), l) == True{} : Bool},
  +hmp: {K.Mem(Hp.Ptrs(Lg.St.cells(st), l), p) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(Lg.St.cells(st), p), 25) == True{} : Bool}:
  match rs:
    case Nil{}:
      K.bool.ff({U32.is_lt(Hp.Tg(Lg.St.cells(st), p), 25) == True{} : Bool}, hml)
    case Con{Hp.Rt{+c, +d, +t}, +rest}:
      +m = Lg.St.cells(st)
      +h1 = K.bool.and_l((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, d, t),
        Hp.Rts(rest, x, st), hrts)
      +hr = K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, d, t),
        Hp.Rts(rest, x, st), hrts)
      +hha = K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c), Hp.V.held.at(x, st, c, d, t), h1)
      +hvis = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, d), hha)
      pr.mem_app_elim(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), Hp.Rts.cells(rest, st), l,
        {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hml,
        hvc => pr.vis_elim(Hp.V.at(x, st, c, d), t, {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hvis,
          he => pr.vcells_ptrs_lt25(U32.to_nat(Lg.St.next(st)), x, m, c, d, t, l, p, he, hvc, hmp)),
        hmr => pr.rts_cells_ptrs_lt25(rest, x, st, l, p, hr, hmr, hmp))

def pr.fk_ptrs_lt25_one(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +d: Nat, +a: Bk.Term, +p: U32,
  +ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), c), d, a) == True{} : Bool},
  +hmp: {K.Mem([Hp.Fd(2n, Lg.St.cells(st), c)], p) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(Lg.St.cells(st), p), 25) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +hvis = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, Hp.Fd(2n, m, c), d), a), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c), d), ha)
  +ep = pr.u32_eq_ok(Hp.Fd(2n, m, c), p, pr.or_elim(U32.is_eq(Hp.Fd(2n, m, c), p), False{}, {U32.is_eq(Hp.Fd(2n, m, c), p) == True{} : Bool},
    hmp, ht => ht, hf => K.bool.ff({U32.is_eq(Hp.Fd(2n, m, c), p) == True{} : Bool}, hf)))
  pr.vis_elim(Hp.V.at(x, st, Hp.Fd(2n, m, c), d), a, {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hvis,
    he => Equal.trans(Bool, U32.is_lt(Hp.Tg(m, p), 25), U32.is_lt(Hp.Tg(m, Hp.Fd(2n, m, c)), 25), True{},
      Equal.cong(U32, Bool, z => U32.is_lt(Hp.Tg(m, z), 25), p, Hp.Fd(2n, m, c), Equal.sym(U32, Hp.Fd(2n, m, c), p, ep)),
      pr.vtm_tag_lt25(U32.to_nat(Lg.St.next(st)), x, m, Hp.Fd(2n, m, c), d, a, he)))

def pr.fk_ptrs_lt25(k: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +a: Bk.Term, +b: Bk.Term, +p: U32,
  +ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), c), Hp.V.FK.depth(k), a) == True{} : Bool},
  +hb: {Hp.V.frame.b(k, x, st, Hp.Fd(3n, Lg.St.cells(st), c), b) == True{} : Bool},
  +hmp: {K.Mem(pr.fk_ptrs(k, Lg.St.cells(st), c), p) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(Lg.St.cells(st), p), 25) == True{} : Bool}:
  match k:
    case A.FK.rwt{}:
      +m = Lg.St.cells(st)
      pr.or_elim(U32.is_eq(Hp.Fd(2n, m, c), p), K.Mem([Hp.Fd(3n, m, c)], p), {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hmp,
        heq => (
          +hvis = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, Hp.Fd(2n, m, c), 2n), a), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c), 2n), ha)
          pr.vis_elim(Hp.V.at(x, st, Hp.Fd(2n, m, c), 2n), a, {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hvis,
            he => Equal.trans(Bool, U32.is_lt(Hp.Tg(m, p), 25), U32.is_lt(Hp.Tg(m, Hp.Fd(2n, m, c)), 25), True{},
              Equal.cong(U32, Bool, z => U32.is_lt(Hp.Tg(m, z), 25), p, Hp.Fd(2n, m, c), Equal.sym(U32, Hp.Fd(2n, m, c), p, pr.u32_eq_ok(Hp.Fd(2n, m, c), p, heq))),
              pr.vtm_tag_lt25(U32.to_nat(Lg.St.next(st)), x, m, Hp.Fd(2n, m, c), 2n, a, he)))),
        hm3 => (
          +ep = pr.u32_eq_ok(Hp.Fd(3n, m, c), p, pr.or_elim(U32.is_eq(Hp.Fd(3n, m, c), p), False{}, {U32.is_eq(Hp.Fd(3n, m, c), p) == True{} : Bool},
            hm3, ht => ht, hf => K.bool.ff({U32.is_eq(Hp.Fd(3n, m, c), p) == True{} : Bool}, hf)))
          +hvis = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, Hp.Fd(3n, m, c), 0n), b), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(3n, m, c), 0n), hb)
          pr.vis_elim(Hp.V.at(x, st, Hp.Fd(3n, m, c), 0n), b, {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hvis,
            he => Equal.trans(Bool, U32.is_lt(Hp.Tg(m, p), 25), U32.is_lt(Hp.Tg(m, Hp.Fd(3n, m, c)), 25), True{},
              Equal.cong(U32, Bool, z => U32.is_lt(Hp.Tg(m, z), 25), p, Hp.Fd(3n, m, c), Equal.sym(U32, Hp.Fd(3n, m, c), p, ep)),
              pr.vtm_tag_lt25(U32.to_nat(Lg.St.next(st)), x, m, Hp.Fd(3n, m, c), 0n, b, he)))))
    case A.FK.arg{}:
      pr.fk_ptrs_lt25_one(x, st, c, 0n, a, p, ha, hmp)
    case A.FK.val{}:
      pr.fk_ptrs_lt25_one(x, st, c, 0n, a, p, ha, hmp)
    case A.FK.fun{}:
      pr.fk_ptrs_lt25_one(x, st, c, 0n, a, p, ha, hmp)
    case A.FK.let{}:
      pr.fk_ptrs_lt25_one(x, st, c, 1n, a, p, ha, hmp)
    case A.FK.tupb{}:
      pr.fk_ptrs_lt25_one(x, st, c, 0n, a, p, ha, hmp)
    case A.FK.tupa{}:
      pr.fk_ptrs_lt25_one(x, st, c, 0n, a, p, ha, hmp)
    case A.FK.minb{}:
      pr.fk_ptrs_lt25_one(x, st, c, 0n, a, p, ha, hmp)
    case A.FK.mina{}:
      pr.fk_ptrs_lt25_one(x, st, c, 0n, a, p, ha, hmp)

def pr.fk_cells_ptrs_lt25_one(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +d: Nat, +a: Bk.Term, +l: U32, +p: U32,
  +ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), c), d, a) == True{} : Bool},
  +hml: {K.Mem(Hp.V.cells.ptrs([Hp.Fd(2n, Lg.St.cells(st), c)], st), l) == True{} : Bool},
  +hmp: {K.Mem(Hp.Ptrs(Lg.St.cells(st), l), p) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(Lg.St.cells(st), p), 25) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +hvis = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, Hp.Fd(2n, m, c), d), a), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c), d), ha)
  pr.mem_app_elim(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c)), [], l,
    {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hml,
    hvc => pr.vis_elim(Hp.V.at(x, st, Hp.Fd(2n, m, c), d), a, {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hvis,
      he => pr.vcells_ptrs_lt25(U32.to_nat(Lg.St.next(st)), x, m, Hp.Fd(2n, m, c), d, a, l, p, he, hvc, hmp)),
    he => K.bool.ff({U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, he))

def pr.fk_cells_ptrs_lt25(k: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +a: Bk.Term, +b: Bk.Term, +l: U32, +p: U32,
  +ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), c), Hp.V.FK.depth(k), a) == True{} : Bool},
  +hb: {Hp.V.frame.b(k, x, st, Hp.Fd(3n, Lg.St.cells(st), c), b) == True{} : Bool},
  +hml: {K.Mem(Hp.V.cells.ptrs(pr.fk_ptrs(k, Lg.St.cells(st), c), st), l) == True{} : Bool},
  +hmp: {K.Mem(Hp.Ptrs(Lg.St.cells(st), l), p) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(Lg.St.cells(st), p), 25) == True{} : Bool}:
  match k:
    case A.FK.rwt{}:
      +m = Lg.St.cells(st)
      pr.mem_app_elim(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c)),
        Hp.V.cells.ptrs([Hp.Fd(3n, m, c)], st), l, {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hml,
        hvc => (
          +hvis = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, Hp.Fd(2n, m, c), 2n), a), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c), 2n), ha)
          pr.vis_elim(Hp.V.at(x, st, Hp.Fd(2n, m, c), 2n), a, {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hvis,
            he => pr.vcells_ptrs_lt25(U32.to_nat(Lg.St.next(st)), x, m, Hp.Fd(2n, m, c), 2n, a, l, p, he, hvc, hmp))),
        hm3 => pr.mem_app_elim(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(3n, m, c)), [], l,
          {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hm3,
          hvc => (
            +hvis = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, Hp.Fd(3n, m, c), 0n), b), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(3n, m, c), 0n), hb)
            pr.vis_elim(Hp.V.at(x, st, Hp.Fd(3n, m, c), 0n), b, {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hvis,
              he => pr.vcells_ptrs_lt25(U32.to_nat(Lg.St.next(st)), x, m, Hp.Fd(3n, m, c), 0n, b, l, p, he, hvc, hmp))),
          he => K.bool.ff({U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, he)))
    case A.FK.arg{}:
      pr.fk_cells_ptrs_lt25_one(x, st, c, 0n, a, l, p, ha, hml, hmp)
    case A.FK.val{}:
      pr.fk_cells_ptrs_lt25_one(x, st, c, 0n, a, l, p, ha, hml, hmp)
    case A.FK.fun{}:
      pr.fk_cells_ptrs_lt25_one(x, st, c, 0n, a, l, p, ha, hml, hmp)
    case A.FK.let{}:
      pr.fk_cells_ptrs_lt25_one(x, st, c, 1n, a, l, p, ha, hml, hmp)
    case A.FK.tupb{}:
      pr.fk_cells_ptrs_lt25_one(x, st, c, 0n, a, l, p, ha, hml, hmp)
    case A.FK.tupa{}:
      pr.fk_cells_ptrs_lt25_one(x, st, c, 0n, a, l, p, ha, hml, hmp)
    case A.FK.minb{}:
      pr.fk_cells_ptrs_lt25_one(x, st, c, 0n, a, l, p, ha, hml, hmp)
    case A.FK.mina{}:
      pr.fk_cells_ptrs_lt25_one(x, st, c, 0n, a, l, p, ha, hml, hmp)

def pr.vframe_elim(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, fr: A.AF, -G: Type,
  +hfr: {Hp.V.frame(x, st, c, fr) == True{} : Bool},
  cont: @+kind: A.FK -> @+q: Bk.Quan -> @+k: Bool -> @+a: Bk.Term -> @+b: Bk.Term ->
    @+efr: {fr == A.AF{kind, q, k, a, b} : A.AF} ->
    @+hns: {Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == False{} : Bool} ->
    @+etg: {Hp.Tg(Lg.St.cells(st), c) == A.FK.tag(kind) : U32} ->
    @+ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), c), Hp.V.FK.depth(kind), a) == True{} : Bool} ->
    @+hb: {Hp.V.frame.b(kind, x, st, Hp.Fd(3n, Lg.St.cells(st), c), b) == True{} : Bool} -> G) -> G:
  match fr:
    case A.AF{+kind, +q, +k, +a, +b}:
      +m = Lg.St.cells(st)
      +h5 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k) &&
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, c), b), hfr)
      +hb = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k) &&
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, c), b), hfr)
      +h4 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), h5)
      +ha = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), h5)
      +h3 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k), h4)
      +h2 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)),
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)), h3)
      +hns = K.bool.not_t(Hp.Fl(m, c, Mc.F.static()), K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)), h2))
      +etg = pr.u32_eq_ok(Hp.Tg(m, c), A.FK.tag(kind), K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)), h2))
      cont(kind, q, k, a, b, {==}, hns, etg, ha, hb)

def pr.frs_cells_ptrs_lt25(fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +L: List<&2, U32>, +hs0: List<&2, U32>,
  +l: U32, +p: U32,
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), hs0) == True{} : Bool},
  +hfrs: {Hp.Frs.go(fs, x, st, c) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Frs.cells(fs, st, c), x, st, L) == True{} : Bool},
  +hml: {K.Mem(Hp.Frs.cells(fs, st, c), l) == True{} : Bool},
  +hmp: {K.Mem(Hp.Ptrs(Lg.St.cells(st), l), p) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(Lg.St.cells(st), p), 25) == True{} : Bool}:
  match fs:
    case Nil{}:
      K.bool.ff({U32.is_lt(Hp.Tg(Lg.St.cells(st), p), 25) == True{} : Bool}, hml)
    case Con{+fr, +rest}:
      +m = Lg.St.cells(st)
      +h1 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Hp.V.frame(x, st, c, fr), Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)), hfrs)
      +hr = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Hp.V.frame(x, st, c, fr), Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)), hfrs)
      +hown_c = K.bool.and_l(Hp.V.own(x, st, c), Lg.St.is_cell(st, c), K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c), Hp.V.frame(x, st, c, fr), h1))
      +hvfr = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c), Hp.V.frame(x, st, c, fr), h1)
      +hin_c = K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
      +hin_rest_all = K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
      +hin_rest = pr.all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c)), x, st, L, hin_rest_all)
      +hm_c = pr.own_in_live(x, st, L, c, hfix, hown_c, hin_c)
      +hcov_c = pr.cov_go_mem(L, m, hs0, c, hgo, hm_c)
      +hnb_c = K.bool.not_t(Hp.Fl(m, c, Mc.F.build()),
        K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs0, c),
          K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs0, c)), Hp.V.st.ok(m, c), hcov_c)))
      pr.vframe_elim(x, st, c, fr, {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hvfr,
        kind => q => k => a => b => efr => hns => etg => ha => hb => (
          +eptrs = pr.frame_ptrs(kind, m, c, hnb_c, etg)
          pr.or_elim(U32.is_eq(c, l), K.Mem(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))), l),
            {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hml,
            heq => pr.fk_ptrs_lt25(kind, x, st, c, a, b, p, ha, hb,
              Equal.trans(Bool, K.Mem(pr.fk_ptrs(kind, m, c), p), K.Mem(Hp.Ptrs(m, l), p), True{},
                Equal.trans(Bool, K.Mem(pr.fk_ptrs(kind, m, c), p), K.Mem(Hp.Ptrs(m, c), p), K.Mem(Hp.Ptrs(m, l), p),
                  Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, p), pr.fk_ptrs(kind, m, c), Hp.Ptrs(m, c),
                    Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), pr.fk_ptrs(kind, m, c), eptrs)),
                  Equal.cong(U32, Bool, z => K.Mem(Hp.Ptrs(m, z), p), c, l, pr.u32_eq_ok(c, l, heq))), hmp)),
            hm1 => pr.mem_app_elim(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c)), l,
              {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hm1,
              hvp => pr.fk_cells_ptrs_lt25(kind, x, st, c, a, b, l, p, ha, hb,
                Equal.trans(Bool, K.Mem(Hp.V.cells.ptrs(pr.fk_ptrs(kind, m, c), st), l), K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), l), True{},
                  Equal.cong(List<&2, U32>, Bool, z => K.Mem(Hp.V.cells.ptrs(z, st), l), pr.fk_ptrs(kind, m, c), Hp.Ptrs(m, c),
                    Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), pr.fk_ptrs(kind, m, c), eptrs)), hvp), hmp),
              hmr => pr.frs_cells_ptrs_lt25(rest, x, st, Hp.Fd(1n, m, c), L, hs0, l, p, hfix, hgo, hr, hin_rest, hmr, hmp)))))

def pr.chs_go_ptrs_lt25(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +L: List<&2, U32>, +hs0: List<&2, U32>,
  +l: U32, +p: U32,
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), hs0) == True{} : Bool},
  +hch: {Hp.Chs.go(as, x, st, c) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(as, st, c), x, st, L) == True{} : Bool},
  +hml: {K.Mem(Hp.Chs.cells.go(as, st, c), l) == True{} : Bool},
  +hmp: {K.Mem(Hp.Ptrs(Lg.St.cells(st), l), p) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(Lg.St.cells(st), p), 25) == True{} : Bool}:
  match as:
    case Nil{}:
      K.bool.ff({U32.is_lt(Hp.Tg(Lg.St.cells(st), p), 25) == True{} : Bool}, hml)
    case Con{+ag, +rest}:
      +m = Lg.St.cells(st)
      +h7 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)) && Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)),
        Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hch)
      +hr = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)) && Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)),
        Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hch)
      +h6 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), h7)
      +hha = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), h7)
      +h5 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))),
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), h6)
      +h4 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), h5)
      +h3 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())),
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), h4)
      +etg = pr.u32_eq_ok(Hp.Tg(m, c), Mc.K.arg(),
        K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), h4))
      +hown_c = K.bool.and_l(Hp.V.own(x, st, c), Lg.St.is_cell(st, c),
        K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c), Bool.not(Hp.Fl(m, c, Mc.F.static())), h3))
      +hin_c = K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
      +hin_rest_all = K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
      +hin_rest = pr.all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L, hin_rest_all)
      +hcov_c = pr.cov_go_mem(L, m, hs0, c, hgo, pr.own_in_live(x, st, L, c, hfix, hown_c, hin_c))
      +hnb_c = K.bool.not_t(Hp.Fl(m, c, Mc.F.build()),
        K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs0, c),
          K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs0, c)), Hp.V.st.ok(m, c), hcov_c)))
      +eptrs = pr.arg_ptrs(m, c, hnb_c, etg)
      pr.or_elim(U32.is_eq(c, l), K.Mem(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), l),
        {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hml,
        heq => pr.fk_ptrs_lt25_one(x, st, c, 0n, Hp.V.ag.t(ag), p, hha,
          Equal.trans(Bool, K.Mem([Hp.Fd(2n, m, c)], p), K.Mem(Hp.Ptrs(m, l), p), True{},
            Equal.trans(Bool, K.Mem([Hp.Fd(2n, m, c)], p), K.Mem(Hp.Ptrs(m, c), p), K.Mem(Hp.Ptrs(m, l), p),
              Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, p), [Hp.Fd(2n, m, c)], Hp.Ptrs(m, c),
                Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), [Hp.Fd(2n, m, c)], eptrs)),
              Equal.cong(U32, Bool, z => K.Mem(Hp.Ptrs(m, z), p), c, l, pr.u32_eq_ok(c, l, heq))), hmp)),
        hm1 => pr.mem_app_elim(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), l,
          {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool}, hm1,
          hvp => pr.fk_cells_ptrs_lt25_one(x, st, c, 0n, Hp.V.ag.t(ag), l, p, hha,
            Equal.trans(Bool, K.Mem(Hp.V.cells.ptrs([Hp.Fd(2n, m, c)], st), l), K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), l), True{},
              Equal.cong(List<&2, U32>, Bool, z => K.Mem(Hp.V.cells.ptrs(z, st), l), [Hp.Fd(2n, m, c)], Hp.Ptrs(m, c),
                Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), [Hp.Fd(2n, m, c)], eptrs)), hvp), hmp),
          hmr => pr.chs_go_ptrs_lt25(rest, x, st, Hp.Fd(1n, m, c), L, hs0, l, p, hfix, hgo, hr, hin_rest, hmr, hmp)))

def pr.chs_cells_ptrs_lt25(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hs0: List<&2, U32>,
  +l: U32, +p: U32,
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), hs0) == True{} : Bool},
  +hchs: {Hp.Chs.all(chs, x, st) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L) == True{} : Bool},
  +hml: {K.Mem(Hp.Chs.cells(chs, st), l) == True{} : Bool},
  +hmp: {K.Mem(Hp.Ptrs(Lg.St.cells(st), l), p) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(Lg.St.cells(st), p), 25) == True{} : Bool}:
  match chs:
    case Nil{}:
      K.bool.ff({U32.is_lt(Hp.Tg(Lg.St.cells(st), p), 25) == True{} : Bool}, hml)
    case Con{Hp.Ch{+c, +as}, +rest}:
      +h1 = K.bool.and_l(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hchs)
      +hr = K.bool.and_r(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hchs)
      +hin1 = pr.all_in_app_l(Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st), x, st, L, hin)
      +hinr = pr.all_in_app_r(Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st), x, st, L, hin)
      pr.mem_app_elim(Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st), l,
        {U32.is_lt(Hp.Tg(Lg.St.cells(st), p), 25) == True{} : Bool}, hml,
        hm1 => pr.chs_go_ptrs_lt25(as, x, st, c, L, hs0, l, p, hfix, hgo, h1, hin1, hm1, hmp),
        hmr => pr.chs_cells_ptrs_lt25(rest, x, st, L, hs0, l, p, hfix, hgo, hr, hinr, hmr, hmp))

def pr.live_ptr_ne_sp(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +l: U32, +sp: U32,
  +hs: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool},
  +hml: {K.Mem(L, l) == True{} : Bool},
  +hns_sp: {Hp.Fl(Lg.St.cells(st), sp, Mc.F.static()) == False{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool}) ->
  {K.Mem(Hp.Ptrs(Lg.St.cells(st), l), sp) == False{} : Bool}:
  +m = Lg.St.cells(st)
  K.bool.case(K.Mem(Hp.Ptrs(m, l), sp), {K.Mem(Hp.Ptrs(m, l), sp) == False{} : Bool},
    hmp => pr.h_elim(x, st, L, rs, fs, chs, {K.Mem(Hp.Ptrs(m, l), sp) == False{} : Bool}, hs,
      hroom => hcnt => hclo => hrts => hfrs => hchs => hcov =>
        pr.cov_elim(x, st, L, rs, fs, chs, {K.Mem(Hp.Ptrs(m, l), sp) == False{} : Bool}, hcov,
          hgo => hin_held => hstat => (
            +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
            +held = Hp.V.held(st, rs, fs, chs)
            +hcov_l = pr.cov_go_mem(L, m, held, l, hgo, hml)
            +hor = K.bool.and_r(Bool.not(Hp.Fl(m, l, Mc.F.build())), Hp.Fl(m, l, Mc.F.static()) || K.Mem(held, l),
              K.bool.and_l(Bool.not(Hp.Fl(m, l, Mc.F.build())) && (Hp.Fl(m, l, Mc.F.static()) || K.Mem(held, l)), Hp.V.st.ok(m, l), hcov_l))
            +hstok = K.bool.and_r(Bool.not(Hp.Fl(m, l, Mc.F.build())) && (Hp.Fl(m, l, Mc.F.static()) || K.Mem(held, l)), Hp.V.st.ok(m, l), hcov_l)
            pr.or_elim(Hp.Fl(m, l, Mc.F.static()), K.Mem(held, l), {K.Mem(Hp.Ptrs(m, l), sp) == False{} : Bool}, hor,
              hst => (
                +has = K.bool.and_l(Hp.V.all.static(Hp.Ptrs(m, l), m), Bool.not(U32.is_zero(Hp.Tg(m, l))) || Bool.not(U32.is_zero(Hp.Fv(m, l))),
                  pr.or_elim(Bool.not(Hp.Fl(m, l, Mc.F.static())),
                    Hp.V.all.static(Hp.Ptrs(m, l), m) && (Bool.not(U32.is_zero(Hp.Tg(m, l))) || Bool.not(U32.is_zero(Hp.Fv(m, l)))),
                    {Hp.V.all.static(Hp.Ptrs(m, l), m) && (Bool.not(U32.is_zero(Hp.Tg(m, l))) || Bool.not(U32.is_zero(Hp.Fv(m, l)))) == True{} : Bool},
                    hstok, hnt => K.bool.tf2({Hp.V.all.static(Hp.Ptrs(m, l), m) && (Bool.not(U32.is_zero(Hp.Tg(m, l))) || Bool.not(U32.is_zero(Hp.Fv(m, l)))) == True{} : Bool},
                      Hp.Fl(m, l, Mc.F.static()), hst, K.bool.not_t(Hp.Fl(m, l, Mc.F.static()), hnt)), ha => ha))
                K.bool.tf2({K.Mem(Hp.Ptrs(m, l), sp) == False{} : Bool}, Hp.Fl(m, sp, Mc.F.static()),
                  pr.all_static_mem(Hp.Ptrs(m, l), m, sp, has, hmp), hns_sp)),
              hmh => (
                +hin_fc = pr.all_in_app_r(Hp.Rts.cells(rs, st), List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)), x, st, L, hin_held)
                +hin_frs = pr.all_in_app_l(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st), x, st, L, hin_fc)
                +hin_chs = pr.all_in_app_r(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st), x, st, L, hin_fc)
                +hfrs_go = K.bool.and_l(Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), hfrs)
                +hchs_all = K.bool.and_l(Hp.Chs.all(chs, x, st), Hp.V.nodup(Hp.Chs.nodes(chs, m)), hchs)
                +hlt = pr.mem_app_elim(Hp.Rts.cells(rs, st), List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)),
                  l, {U32.is_lt(Hp.Tg(m, sp), 25) == True{} : Bool}, hmh,
                  hmr => pr.rts_cells_ptrs_lt25(rs, x, st, l, sp, hrts, hmr, hmp),
                  hmfc => pr.mem_app_elim(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st), l,
                    {U32.is_lt(Hp.Tg(m, sp), 25) == True{} : Bool}, hmfc,
                    hmf => pr.frs_cells_ptrs_lt25(fs, x, st, Lg.St.reg(st, Mc.R.sp()), L, held, l, sp, hfix, hgo, hfrs_go, hin_frs, hmf, hmp),
                    hmc => pr.chs_cells_ptrs_lt25(chs, x, st, L, held, l, sp, hfix, hgo, hchs_all, hin_chs, hmc, hmp)))
                K.bool.tf2({K.Mem(Hp.Ptrs(m, l), sp) == False{} : Bool}, U32.is_lt(Hp.Tg(m, sp), 25), hlt, hge25)))))),
    hf => hf)

def pr.chs_nodes_go_arg_tag(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +q: U32,
  +hch: {Hp.Chs.go(as, x, st, c) == True{} : Bool},
  +hm: {K.Mem(Hp.Chs.nodes.go(as, Lg.St.cells(st), c), q) == True{} : Bool}) ->
  {Hp.Tg(Lg.St.cells(st), q) == Mc.K.arg() : U32}:
  match as:
    case Nil{}:
      K.bool.ff({Hp.Tg(Lg.St.cells(st), q) == Mc.K.arg() : U32}, hm)
    case Con{+ag, +rest}:
      +m = Lg.St.cells(st)
      +h7 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)) && Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)),
        Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hch)
      +hr = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)) && Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)),
        Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hch)
      +h6 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), h7)
      +h5 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))),
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), h6)
      +h4 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), h5)
      +etg = pr.u32_eq_ok(Hp.Tg(m, c), Mc.K.arg(),
        K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), h4))
      pr.or_elim(U32.is_eq(c, q), K.Mem(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)), q), {Hp.Tg(m, q) == Mc.K.arg() : U32}, hm,
        heq => Equal.trans(U32, Hp.Tg(m, q), Hp.Tg(m, c), Mc.K.arg(),
          Equal.cong(U32, U32, z => Hp.Tg(m, z), q, c, Equal.sym(U32, c, q, pr.u32_eq_ok(c, q, heq))), etg),
        hmr => pr.chs_nodes_go_arg_tag(rest, x, st, Hp.Fd(1n, m, c), q, hr, hmr))

def pr.chs_nodes_arg_tag(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +q: U32,
  +hchs: {Hp.Chs.all(chs, x, st) == True{} : Bool},
  +hm: {K.Mem(Hp.Chs.nodes(chs, Lg.St.cells(st)), q) == True{} : Bool}) ->
  {Hp.Tg(Lg.St.cells(st), q) == Mc.K.arg() : U32}:
  match chs:
    case Nil{}:
      K.bool.ff({Hp.Tg(Lg.St.cells(st), q) == Mc.K.arg() : U32}, hm)
    case Con{Hp.Ch{+c, +as}, +rest}:
      +h1 = K.bool.and_l(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hchs)
      +hr = K.bool.and_r(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hchs)
      pr.mem_app_elim(Hp.Chs.nodes.go(as, Lg.St.cells(st), c), Hp.Chs.nodes(rest, Lg.St.cells(st)), q,
        {Hp.Tg(Lg.St.cells(st), q) == Mc.K.arg() : U32}, hm,
        hm1 => pr.chs_nodes_go_arg_tag(as, x, st, c, q, h1, hm1),
        hmr => pr.chs_nodes_arg_tag(rest, x, st, q, hr, hmr))

# Generic single-cell overwrite preservation (next, first, image unchanged; cells = Cells.set(m, sp, v))
def pr.put_own_eq(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32,
  +enx: {Lg.St.next(st2) == Lg.St.next(st) : U32}) ->
  {Hp.V.own(x, st2, c) == Hp.V.own(x, st, c) : Bool}:
  Equal.cong(U32, Bool, z => U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, z), Lg.St.next(st2), Lg.St.next(st), enx)

def pr.put_all_own_eq(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +enx: {Lg.St.next(st2) == Lg.St.next(st) : U32}) ->
  {Hp.V.all.own(cs, x, st2) == Hp.V.all.own(cs, x, st) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      %Equal.sym(Bool, Hp.V.own(x, st2, c), Hp.V.own(x, st, c), pr.put_own_eq(x, st, st2, c, enx)) :
        {Bool.and(_, Hp.V.all.own(rest, x, st2)) == Bool.and(Hp.V.own(x, st, c), Hp.V.all.own(rest, x, st)) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(Hp.V.own(x, st, c), z),
        Hp.V.all.own(rest, x, st2), Hp.V.all.own(rest, x, st), pr.put_all_own_eq(rest, x, st, st2, enx))

def pr.put_is_cell_eq(+st: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32,
  +eim: {Lg.St.image(st2) == Lg.St.image(st) : U32},
  +efi: {Lg.St.first(st2) == Lg.St.first(st) : U32},
  +enx: {Lg.St.next(st2) == Lg.St.next(st) : U32}) ->
  {Lg.St.is_cell(st2, c) == Lg.St.is_cell(st, c) : Bool}:
  %Equal.sym(U32, Lg.St.image(st2), Lg.St.image(st), eim) :
    {Cr.Cir.is_cell(c, _, Lg.St.first(st2), Lg.St.next(st2)) == Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) : Bool}
  %Equal.sym(U32, Lg.St.first(st2), Lg.St.first(st), efi) :
    {Cr.Cir.is_cell(c, Lg.St.image(st), _, Lg.St.next(st2)) == Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) : Bool}
  Equal.cong(U32, Bool, z => Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), z), Lg.St.next(st2), Lg.St.next(st), enx)

def pr.u32_lt_ne(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) ->
  {U32.is_eq(a, b) == False{} : Bool}:
  K.bool.case(U32.is_eq(a, b), {U32.is_eq(a, b) == False{} : Bool},
    ht => Empty.absurd({U32.is_eq(a, b) == False{} : Bool},
      pr.nat_not_lt_self(U32.to_nat(a),
        (%Equal.sym(U32, a, b, pr.u32_eq_ok(a, b, ht)) : N.Le(1n+U32.to_nat(a), U32.to_nat(_)); pr.u32_lt_nat(a, b, h)))),
    hf => hf)

def pr.put_img_eq(+x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +sp: U32, +v: Cr.Cir.Cell, +c: U32,
  +ecells: {m2 == Cr.Cir.Cells.set(m, sp, v) : Cr.Cir.Cells},
  +hlt: {U32.is_lt(Hp.Cx.im(x), sp) == True{} : Bool}) ->
  {Hp.V.img(x, m2, c) == Hp.V.img(x, m, c) : Bool}:
  K.bool.case(U32.is_le(c, Hp.Cx.im(x)), {Hp.V.img(x, m2, c) == Hp.V.img(x, m, c) : Bool},
    hle => (
      +hne = pr.u32_ne_sym(c, sp, pr.u32_lt_ne(c, sp, pr.u32_le_lt_trans(c, Hp.Cx.im(x), sp, hle, hlt)))
      +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, sp, v), c), Cr.Cir.Cells.get(m, c),
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, c), m2, Cr.Cir.Cells.set(m, sp, v), ecells),
        pr.cells_get_set_ne(m, sp, v, c, hne))
      Equal.cong(Cr.Cir.Cell, Bool, z => Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)) &&
        U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg)),
    hnle => (
      %Equal.sym(Bool, U32.is_le(c, Hp.Cx.im(x)), False{}, hnle) :
        {Bool.and(Bool.and(Bool.not(U32.is_zero(c)), _), Hp.Fl(m2, c, Mc.F.static())) ==
          Bool.and(Bool.and(Bool.not(U32.is_zero(c)), _), Hp.Fl(m, c, Mc.F.static())) : Bool}
      K.bool.case(Bool.not(U32.is_zero(c)),
        {Bool.and(Bool.and(Bool.not(U32.is_zero(c)), False{}), Hp.Fl(m2, c, Mc.F.static())) ==
          Bool.and(Bool.and(Bool.not(U32.is_zero(c)), False{}), Hp.Fl(m, c, Mc.F.static())) : Bool},
        ht => (
          %Equal.sym(Bool, Bool.not(U32.is_zero(c)), True{}, ht) :
            {Bool.and(Bool.and(_, False{}), Hp.Fl(m2, c, Mc.F.static())) == Bool.and(Bool.and(_, False{}), Hp.Fl(m, c, Mc.F.static())) : Bool}
          {==}),
        hf => (
          %Equal.sym(Bool, Bool.not(U32.is_zero(c)), False{}, hf) :
            {Bool.and(Bool.and(_, False{}), Hp.Fl(m2, c, Mc.F.static())) == Bool.and(Bool.and(_, False{}), Hp.Fl(m, c, Mc.F.static())) : Bool}
          {==}))))

def pr.put_held_at(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +sp: U32, +v: Cr.Cir.Cell,
  +c: U32, +d: Nat, +t: Bk.Term,
  +enx: {Lg.St.next(st2) == Lg.St.next(st) : U32},
  +ecells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), sp, v) : Cr.Cir.Cells},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool},
  +hha: {Hp.V.held.at(x, st, c, d, t) == True{} : Bool}) ->
  {Hp.V.held.at(x, st2, c, d, t) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  +g = U32.to_nat(Lg.St.next(st))
  +hvis = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(g, m, c, d), hha)
  +hrc = K.bool.and_r(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(g, m, c, d), hha)
  +hnm = pr.vcells_not_mem_ge25(g, x, m, c, d, t, sp, hvis, hge25)
  +hag = Equal.trans(Bool, Hp.Agree(Hp.V.cells(g, m, c), m, m2),
    Hp.Agree(Hp.V.cells(g, m, c), m, Cr.Cir.Cells.set(m, sp, v)), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(Hp.V.cells(g, m, c), m, z), m2, Cr.Cir.Cells.set(m, sp, v), ecells),
    Hp.agree.put(Hp.V.cells(g, m, c), m, sp, v, hnm))
  +hvis2 = Equal.trans(Bool, Hp.V.is(Hp.V.tm(U32.to_nat(Lg.St.next(st2)), x, m2, c, d), t),
    Hp.V.is(Hp.V.tm(g, x, m, c, d), t), True{},
    Equal.trans(Bool, Hp.V.is(Hp.V.tm(U32.to_nat(Lg.St.next(st2)), x, m2, c, d), t),
      Hp.V.is(Hp.V.tm(g, x, m2, c, d), t), Hp.V.is(Hp.V.tm(g, x, m, c, d), t),
      Equal.cong(U32, Bool, z => Hp.V.is(Hp.V.tm(U32.to_nat(z), x, m2, c, d), t), Lg.St.next(st2), Lg.St.next(st), enx),
      Equal.cong(Maybe<&2, Bk.Term>, Bool, z => Hp.V.is(z, t), Hp.V.tm(g, x, m2, c, d), Hp.V.tm(g, x, m, c, d),
        Hp.view.frame(g, x, m, m2, c, d, hag))),
    hvis)
  +hrc2 = Equal.trans(Bool, Hp.V.rc(U32.to_nat(Lg.St.next(st2)), m2, c, d), Hp.V.rc(g, m, c, d), True{},
    Equal.trans(Bool, Hp.V.rc(U32.to_nat(Lg.St.next(st2)), m2, c, d), Hp.V.rc(g, m2, c, d), Hp.V.rc(g, m, c, d),
      Equal.cong(U32, Bool, z => Hp.V.rc(U32.to_nat(z), m2, c, d), Lg.St.next(st2), Lg.St.next(st), enx),
      Hp.view.rc_frame(g, m, m2, c, d, hag)),
    hrc)
  K.bool.and_i(Hp.V.is(Hp.V.at(x, st2, c, d), t), Hp.V.rc(U32.to_nat(Lg.St.next(st2)), m2, c, d), hvis2, hrc2)

def pr.put_vcells_eq(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +sp: U32, +v: Cr.Cir.Cell,
  +c: U32, +d: Nat, +t: Bk.Term,
  +enx: {Lg.St.next(st2) == Lg.St.next(st) : U32},
  +ecells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), sp, v) : Cr.Cir.Cells},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool},
  +hha: {Hp.V.held.at(x, st, c, d, t) == True{} : Bool}) ->
  {Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), c) == Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c) : List<&2, U32>}:
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  +g = U32.to_nat(Lg.St.next(st))
  +hvis = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(g, m, c, d), hha)
  +hnm = pr.vcells_not_mem_ge25(g, x, m, c, d, t, sp, hvis, hge25)
  +hag = Equal.trans(Bool, Hp.Agree(Hp.V.cells(g, m, c), m, m2),
    Hp.Agree(Hp.V.cells(g, m, c), m, Cr.Cir.Cells.set(m, sp, v)), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(Hp.V.cells(g, m, c), m, z), m2, Cr.Cir.Cells.set(m, sp, v), ecells),
    Hp.agree.put(Hp.V.cells(g, m, c), m, sp, v, hnm))
  Equal.trans(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, c), Hp.V.cells(g, m2, c), Hp.V.cells(g, m, c),
    Equal.cong(U32, List<&2, U32>, z => Hp.V.cells(U32.to_nat(z), m2, c), Lg.St.next(st2), Lg.St.next(st), enx),
    pr.vcells_frame(g, m, m2, c, hag))

def pr.put_rts(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +sp: U32, +v: Cr.Cir.Cell,
  +eim: {Lg.St.image(st2) == Lg.St.image(st) : U32},
  +efi: {Lg.St.first(st2) == Lg.St.first(st) : U32},
  +enx: {Lg.St.next(st2) == Lg.St.next(st) : U32},
  +ecells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), sp, v) : Cr.Cir.Cells},
  +hlt: {U32.is_lt(Hp.Cx.im(x), sp) == True{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool},
  +hrts: {Hp.Rts(rs, x, st) == True{} : Bool}) ->
  {Hp.Rts(rs, x, st2) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, +d, +t}, +rest}:
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +h1 = K.bool.and_l((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, d, t), Hp.Rts(rest, x, st), hrts)
      +hr = K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, d, t), Hp.Rts(rest, x, st), hrts)
      +hoi = K.bool.and_l(Hp.V.own(x, st, c) || Hp.V.img(x, m, c), Lg.St.is_cell(st, c),
        K.bool.and_l((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c), Hp.V.held.at(x, st, c, d, t), h1))
      +hic = K.bool.and_r(Hp.V.own(x, st, c) || Hp.V.img(x, m, c), Lg.St.is_cell(st, c),
        K.bool.and_l((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c), Hp.V.held.at(x, st, c, d, t), h1))
      +hha = K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c), Hp.V.held.at(x, st, c, d, t), h1)
      +hoi2 = Equal.trans(Bool, Hp.V.own(x, st2, c) || Hp.V.img(x, m2, c), Hp.V.own(x, st, c) || Hp.V.img(x, m, c), True{},
        (
          %Equal.sym(Bool, Hp.V.own(x, st2, c), Hp.V.own(x, st, c), pr.put_own_eq(x, st, st2, c, enx)) :
            {Bool.or(_, Hp.V.img(x, m2, c)) == Bool.or(Hp.V.own(x, st, c), Hp.V.img(x, m, c)) : Bool}
          Equal.cong(Bool, Bool, z => Bool.or(Hp.V.own(x, st, c), z), Hp.V.img(x, m2, c), Hp.V.img(x, m, c),
            pr.put_img_eq(x, m, m2, sp, v, c, ecells, hlt))), hoi)
      +hic2 = Equal.trans(Bool, Lg.St.is_cell(st2, c), Lg.St.is_cell(st, c), True{}, pr.put_is_cell_eq(st, st2, c, eim, efi, enx), hic)
      +hha2 = pr.put_held_at(x, st, st2, sp, v, c, d, t, enx, ecells, hge25, hha)
      K.bool.and_i((Hp.V.own(x, st2, c) || Hp.V.img(x, m2, c)) && Lg.St.is_cell(st2, c) && Hp.V.held.at(x, st2, c, d, t),
        Hp.Rts(rest, x, st2),
        K.bool.and_i((Hp.V.own(x, st2, c) || Hp.V.img(x, m2, c)) && Lg.St.is_cell(st2, c), Hp.V.held.at(x, st2, c, d, t),
          K.bool.and_i(Hp.V.own(x, st2, c) || Hp.V.img(x, m2, c), Lg.St.is_cell(st2, c), hoi2, hic2), hha2),
        pr.put_rts(rest, x, st, st2, sp, v, eim, efi, enx, ecells, hlt, hge25, hr))

def pr.put_rts_cells(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +sp: U32, +v: Cr.Cir.Cell,
  +enx: {Lg.St.next(st2) == Lg.St.next(st) : U32},
  +ecells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), sp, v) : Cr.Cir.Cells},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool},
  +hrts: {Hp.Rts(rs, x, st) == True{} : Bool}) ->
  {Hp.Rts.cells(rs, st2) == Hp.Rts.cells(rs, st) : List<&2, U32>}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, +d, +t}, +rest}:
      +m = Lg.St.cells(st)
      +h1 = K.bool.and_l((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, d, t), Hp.Rts(rest, x, st), hrts)
      +hr = K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, d, t), Hp.Rts(rest, x, st), hrts)
      +hha = K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c), Hp.V.held.at(x, st, c, d, t), h1)
      +evc = pr.put_vcells_eq(x, st, st2, sp, v, c, d, t, enx, ecells, hge25, hha)
      %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), c),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), evc) :
        {List.append(&2, U32, _, Hp.Rts.cells(rest, st2)) == List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), Hp.Rts.cells(rest, st)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), z),
        Hp.Rts.cells(rest, st2), Hp.Rts.cells(rest, st), pr.put_rts_cells(rest, x, st, st2, sp, v, enx, ecells, hge25, hr))

def pr.put_frame_b(k: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +sp: U32, +v: Cr.Cir.Cell,
  +c: U32, +b: Bk.Term,
  +enx: {Lg.St.next(st2) == Lg.St.next(st) : U32},
  +ecells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), sp, v) : Cr.Cir.Cells},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool},
  +hb: {Hp.V.frame.b(k, x, st, c, b) == True{} : Bool}) ->
  {Hp.V.frame.b(k, x, st2, c, b) == True{} : Bool}:
  match k:
    case A.FK.rwt{}:
      pr.put_held_at(x, st, st2, sp, v, c, 0n, b, enx, ecells, hge25, hb)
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

def pr.put_vframe(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +sp: U32, +v: Cr.Cir.Cell, +c: U32, fr: A.AF,
  +enx: {Lg.St.next(st2) == Lg.St.next(st) : U32},
  +ecells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), sp, v) : Cr.Cir.Cells},
  +hne: {U32.is_eq(sp, c) == False{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool},
  +hfr: {Hp.V.frame(x, st, c, fr) == True{} : Bool}) ->
  {Hp.V.frame(x, st2, c, fr) == True{} : Bool}:
  match fr:
    case A.AF{+kind, +q, +k, +a, +b}:
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, sp, v), c), Cr.Cir.Cells.get(m, c),
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, c), m2, Cr.Cir.Cells.set(m, sp, v), ecells),
        pr.cells_get_set_ne(m, sp, v, c, hne))
      +ef0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg)
      +ef2 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg)
      +ef3 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg)
      +h5 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k) &&
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, c), b), hfr)
      +hb = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k) &&
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, c), b), hfr)
      +h4 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), h5)
      +ha = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), h5)
      +h4_2 = Equal.trans(Bool,
        Bool.not(Hp.Fl(m2, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, c), A.FK.tag(kind)) &&
          U32.is_eq(Hp.Qn(m2, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m2, c, Mc.F.known()), k),
        Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
          U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k), True{},
        Equal.cong(U32, Bool, z => Bool.not(U32.is_ne(U32.and(z, Mc.F.static()), 0)) && U32.is_eq(U32.and(z, 63), A.FK.tag(kind)) &&
          U32.is_eq(U32.and(U32.shrn(z, 6n), 3), Mc.Img.quan(q)) && Hp.V.beq(U32.is_ne(U32.and(z, Mc.F.known()), 0), k),
          Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef0), h4)
      +ha2 = Equal.trans(Bool, Hp.V.held.at(x, st2, Hp.Fd(2n, m2, c), Hp.V.FK.depth(kind), a),
        Hp.V.held.at(x, st2, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), True{},
        Equal.cong(U32, Bool, z => Hp.V.held.at(x, st2, z, Hp.V.FK.depth(kind), a), Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), ef2),
        pr.put_held_at(x, st, st2, sp, v, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a, enx, ecells, hge25, ha))
      +hb2 = Equal.trans(Bool, Hp.V.frame.b(kind, x, st2, Hp.Fd(3n, m2, c), b),
        Hp.V.frame.b(kind, x, st2, Hp.Fd(3n, m, c), b), True{},
        Equal.cong(U32, Bool, z => Hp.V.frame.b(kind, x, st2, z, b), Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), ef3),
        pr.put_frame_b(kind, x, st, st2, sp, v, Hp.Fd(3n, m, c), b, enx, ecells, hge25, hb))
      K.bool.and_i(Bool.not(Hp.Fl(m2, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, c), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m2, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m2, c, Mc.F.known()), k) &&
        Hp.V.held.at(x, st2, Hp.Fd(2n, m2, c), Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st2, Hp.Fd(3n, m2, c), b),
        K.bool.and_i(Bool.not(Hp.Fl(m2, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, c), A.FK.tag(kind)) &&
          U32.is_eq(Hp.Qn(m2, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m2, c, Mc.F.known()), k),
          Hp.V.held.at(x, st2, Hp.Fd(2n, m2, c), Hp.V.FK.depth(kind), a), h4_2, ha2), hb2)

def pr.put_frs_go(fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +sp: U32, +v: Cr.Cir.Cell, +c: U32,
  +eim: {Lg.St.image(st2) == Lg.St.image(st) : U32},
  +efi: {Lg.St.first(st2) == Lg.St.first(st) : U32},
  +enx: {Lg.St.next(st2) == Lg.St.next(st) : U32},
  +ecells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), sp, v) : Cr.Cir.Cells},
  +hnm: {K.Mem(Hp.Frs.nodes(fs, Lg.St.cells(st), c), sp) == False{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool},
  +hfrs: {Hp.Frs.go(fs, x, st, c) == True{} : Bool}) ->
  {Hp.Frs.go(fs, x, st2, c) == True{} : Bool}:
  match fs:
    case Nil{}:
      hfrs
    case Con{+fr, +rest}:
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +hne = pr.u32_ne_sym(c, sp, pr.or_f_l(U32.is_eq(c, sp), K.Mem(Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)), sp), hnm))
      +hnmr = pr.or_f_r(U32.is_eq(c, sp), K.Mem(Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)), sp), hnm)
      +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, sp, v), c), Cr.Cir.Cells.get(m, c),
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, c), m2, Cr.Cir.Cells.set(m, sp, v), ecells),
        pr.cells_get_set_ne(m, sp, v, c, hne))
      +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg)
      +h1 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Hp.V.frame(x, st, c, fr), Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)), hfrs)
      +hr = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Hp.V.frame(x, st, c, fr), Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)), hfrs)
      +hown = K.bool.and_l(Hp.V.own(x, st, c), Lg.St.is_cell(st, c), K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c), Hp.V.frame(x, st, c, fr), h1))
      +hic = K.bool.and_r(Hp.V.own(x, st, c), Lg.St.is_cell(st, c), K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c), Hp.V.frame(x, st, c, fr), h1))
      +hvfr = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c), Hp.V.frame(x, st, c, fr), h1)
      +hown2 = Equal.trans(Bool, Hp.V.own(x, st2, c), Hp.V.own(x, st, c), True{}, pr.put_own_eq(x, st, st2, c, enx), hown)
      +hic2 = Equal.trans(Bool, Lg.St.is_cell(st2, c), Lg.St.is_cell(st, c), True{}, pr.put_is_cell_eq(st, st2, c, eim, efi, enx), hic)
      +hvfr2 = pr.put_vframe(x, st, st2, sp, v, c, fr, enx, ecells, hne, hge25, hvfr)
      +hr2 = Equal.trans(Bool, Hp.Frs.go(rest, x, st2, Hp.Fd(1n, m2, c)), Hp.Frs.go(rest, x, st2, Hp.Fd(1n, m, c)), True{},
        Equal.cong(U32, Bool, z => Hp.Frs.go(rest, x, st2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), ef1),
        pr.put_frs_go(rest, x, st, st2, sp, v, Hp.Fd(1n, m, c), eim, efi, enx, ecells, hnmr, hge25, hr))
      K.bool.and_i(Hp.V.own(x, st2, c) && Lg.St.is_cell(st2, c) && Hp.V.frame(x, st2, c, fr), Hp.Frs.go(rest, x, st2, Hp.Fd(1n, m2, c)),
        K.bool.and_i(Hp.V.own(x, st2, c) && Lg.St.is_cell(st2, c), Hp.V.frame(x, st2, c, fr),
          K.bool.and_i(Hp.V.own(x, st2, c), Lg.St.is_cell(st2, c), hown2, hic2), hvfr2), hr2)

def pr.put_frs_nodes(fs: List<&2, A.AF>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +sp: U32, +v: Cr.Cir.Cell, +c: U32,
  +ecells: {m2 == Cr.Cir.Cells.set(m, sp, v) : Cr.Cir.Cells},
  +hnm: {K.Mem(Hp.Frs.nodes(fs, m, c), sp) == False{} : Bool}) ->
  {Hp.Frs.nodes(fs, m2, c) == Hp.Frs.nodes(fs, m, c) : List<&2, U32>}:
  match fs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      +hne = pr.u32_ne_sym(c, sp, pr.or_f_l(U32.is_eq(c, sp), K.Mem(Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)), sp), hnm))
      +hnmr = pr.or_f_r(U32.is_eq(c, sp), K.Mem(Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)), sp), hnm)
      +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c),
        Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, sp, v), c), Cr.Cir.Cells.get(m, c),
          Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, c), m2, Cr.Cir.Cells.set(m, sp, v), ecells),
          pr.cells_get_set_ne(m, sp, v, c, hne)))
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.Frs.nodes(rest, m2, Hp.Fd(1n, m2, c)), Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)),
        Equal.trans(List<&2, U32>, Hp.Frs.nodes(rest, m2, Hp.Fd(1n, m2, c)), Hp.Frs.nodes(rest, m2, Hp.Fd(1n, m, c)),
          Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)),
          Equal.cong(U32, List<&2, U32>, z => Hp.Frs.nodes(rest, m2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), ef1),
          pr.put_frs_nodes(rest, m, m2, sp, v, Hp.Fd(1n, m, c), ecells, hnmr)))

def pr.put_fk_cells_ptrs_one(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +sp: U32, +v: Cr.Cir.Cell,
  +c: U32, +d: Nat, +a: Bk.Term,
  +enx: {Lg.St.next(st2) == Lg.St.next(st) : U32},
  +ecells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), sp, v) : Cr.Cir.Cells},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool},
  +ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), c), d, a) == True{} : Bool}) ->
  {Hp.V.cells.ptrs([Hp.Fd(2n, Lg.St.cells(st), c)], st2) == Hp.V.cells.ptrs([Hp.Fd(2n, Lg.St.cells(st), c)], st) : List<&2, U32>}:
  Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, []),
    Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Hp.Fd(2n, Lg.St.cells(st), c)),
    Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)),
    pr.put_vcells_eq(x, st, st2, sp, v, Hp.Fd(2n, Lg.St.cells(st), c), d, a, enx, ecells, hge25, ha))

def pr.put_fk_cells_ptrs(k: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +sp: U32, +v: Cr.Cir.Cell,
  +c: U32, +a: Bk.Term, +b: Bk.Term,
  +enx: {Lg.St.next(st2) == Lg.St.next(st) : U32},
  +ecells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), sp, v) : Cr.Cir.Cells},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool},
  +ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), c), Hp.V.FK.depth(k), a) == True{} : Bool},
  +hb: {Hp.V.frame.b(k, x, st, Hp.Fd(3n, Lg.St.cells(st), c), b) == True{} : Bool}) ->
  {Hp.V.cells.ptrs(pr.fk_ptrs(k, Lg.St.cells(st), c), st2) == Hp.V.cells.ptrs(pr.fk_ptrs(k, Lg.St.cells(st), c), st) : List<&2, U32>}:
  match k:
    case A.FK.rwt{}:
      +m = Lg.St.cells(st)
      +ea = pr.put_vcells_eq(x, st, st2, sp, v, Hp.Fd(2n, m, c), 2n, a, enx, ecells, hge25, ha)
      +eb = pr.put_vcells_eq(x, st, st2, sp, v, Hp.Fd(3n, m, c), 0n, b, enx, ecells, hge25, hb)
      %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Hp.Fd(2n, m, c)),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c)), ea) :
        {List.append(&2, U32, _, List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Hp.Fd(3n, m, c)), [])) ==
          List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c)),
            List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(3n, m, c)), [])) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c)), List.append(&2, U32, z, [])),
        Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Hp.Fd(3n, m, c)),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(3n, m, c)), eb)
    case A.FK.arg{}:
      pr.put_fk_cells_ptrs_one(x, st, st2, sp, v, c, 0n, a, enx, ecells, hge25, ha)
    case A.FK.val{}:
      pr.put_fk_cells_ptrs_one(x, st, st2, sp, v, c, 0n, a, enx, ecells, hge25, ha)
    case A.FK.fun{}:
      pr.put_fk_cells_ptrs_one(x, st, st2, sp, v, c, 0n, a, enx, ecells, hge25, ha)
    case A.FK.let{}:
      pr.put_fk_cells_ptrs_one(x, st, st2, sp, v, c, 1n, a, enx, ecells, hge25, ha)
    case A.FK.tupb{}:
      pr.put_fk_cells_ptrs_one(x, st, st2, sp, v, c, 0n, a, enx, ecells, hge25, ha)
    case A.FK.tupa{}:
      pr.put_fk_cells_ptrs_one(x, st, st2, sp, v, c, 0n, a, enx, ecells, hge25, ha)
    case A.FK.minb{}:
      pr.put_fk_cells_ptrs_one(x, st, st2, sp, v, c, 0n, a, enx, ecells, hge25, ha)
    case A.FK.mina{}:
      pr.put_fk_cells_ptrs_one(x, st, st2, sp, v, c, 0n, a, enx, ecells, hge25, ha)

def pr.put_frs_cells(fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +sp: U32, +v: Cr.Cir.Cell,
  +c: U32, +L: List<&2, U32>, +hs0: List<&2, U32>,
  +enx: {Lg.St.next(st2) == Lg.St.next(st) : U32},
  +ecells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), sp, v) : Cr.Cir.Cells},
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), hs0) == True{} : Bool},
  +hfrs: {Hp.Frs.go(fs, x, st, c) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Frs.cells(fs, st, c), x, st, L) == True{} : Bool},
  +hnm: {K.Mem(Hp.Frs.nodes(fs, Lg.St.cells(st), c), sp) == False{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool}) ->
  {Hp.Frs.cells(fs, st2, c) == Hp.Frs.cells(fs, st, c) : List<&2, U32>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+fr, +rest}:
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +hne = pr.u32_ne_sym(c, sp, pr.or_f_l(U32.is_eq(c, sp), K.Mem(Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)), sp), hnm))
      +hnmr = pr.or_f_r(U32.is_eq(c, sp), K.Mem(Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)), sp), hnm)
      +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, sp, v), c), Cr.Cir.Cells.get(m, c),
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, c), m2, Cr.Cir.Cells.set(m, sp, v), ecells),
        pr.cells_get_set_ne(m, sp, v, c, hne))
      +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg)
      +epc_eq = Equal.cong(Cr.Cir.Cell, List<&2, U32>, z => pr.cell_ptrs(z),
        Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg)
      +h1 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Hp.V.frame(x, st, c, fr), Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)), hfrs)
      +hr = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Hp.V.frame(x, st, c, fr), Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)), hfrs)
      +hown_c = K.bool.and_l(Hp.V.own(x, st, c), Lg.St.is_cell(st, c), K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c), Hp.V.frame(x, st, c, fr), h1))
      +hvfr = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c), Hp.V.frame(x, st, c, fr), h1)
      +hin_c = K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
      +hin_rest = pr.all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c)), x, st, L,
        K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin))
      +hcov_c = pr.cov_go_mem(L, m, hs0, c, hgo, pr.own_in_live(x, st, L, c, hfix, hown_c, hin_c))
      +hnb_c = K.bool.not_t(Hp.Fl(m, c, Mc.F.build()),
        K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs0, c),
          K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs0, c)), Hp.V.st.ok(m, c), hcov_c)))
      +evcp = pr.vframe_elim(x, st, c, fr,
        {Hp.V.cells.ptrs(Hp.Ptrs(m2, c), st2) == Hp.V.cells.ptrs(Hp.Ptrs(m, c), st) : List<&2, U32>}, hvfr,
        kind => q => k => a => b => efr => hns => etg => ha => hb => (
          +eptrs = pr.frame_ptrs(kind, m, c, hnb_c, etg)
          Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m2, c), st2), Hp.V.cells.ptrs(pr.fk_ptrs(kind, m, c), st2), Hp.V.cells.ptrs(Hp.Ptrs(m, c), st),
            Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st2), Hp.Ptrs(m2, c), pr.fk_ptrs(kind, m, c),
              Equal.trans(List<&2, U32>, Hp.Ptrs(m2, c), Hp.Ptrs(m, c), pr.fk_ptrs(kind, m, c), epc_eq, eptrs)),
            Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(pr.fk_ptrs(kind, m, c), st2), Hp.V.cells.ptrs(pr.fk_ptrs(kind, m, c), st), Hp.V.cells.ptrs(Hp.Ptrs(m, c), st),
              pr.put_fk_cells_ptrs(kind, x, st, st2, sp, v, c, a, b, enx, ecells, hge25, ha, hb),
              Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st), pr.fk_ptrs(kind, m, c), Hp.Ptrs(m, c),
                Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), pr.fk_ptrs(kind, m, c), eptrs))))))
      +et = Equal.trans(List<&2, U32>, Hp.Frs.cells(rest, st2, Hp.Fd(1n, m2, c)), Hp.Frs.cells(rest, st2, Hp.Fd(1n, m, c)), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c)),
        Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(rest, st2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), ef1),
        pr.put_frs_cells(rest, x, st, st2, sp, v, Hp.Fd(1n, m, c), L, hs0, enx, ecells, hfix, hgo, hr, hin_rest, hnmr, hge25))
      %Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m2, c), st2), Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), evcp) :
        {Con{c, List.append(&2, U32, _, Hp.Frs.cells(rest, st2, Hp.Fd(1n, m2, c)))} ==
          Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c)))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), z)},
        Hp.Frs.cells(rest, st2, Hp.Fd(1n, m2, c)), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c)), et)

def pr.put_chs_go(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +sp: U32, +v: Cr.Cir.Cell, +c: U32,
  +eim: {Lg.St.image(st2) == Lg.St.image(st) : U32},
  +efi: {Lg.St.first(st2) == Lg.St.first(st) : U32},
  +enx: {Lg.St.next(st2) == Lg.St.next(st) : U32},
  +ecells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), sp, v) : Cr.Cir.Cells},
  +hne_arg: {U32.is_eq(Hp.Tg(Lg.St.cells(st), sp), Mc.K.arg()) == False{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool},
  +hch: {Hp.Chs.go(as, x, st, c) == True{} : Bool}) ->
  {Hp.Chs.go(as, x, st2, c) == True{} : Bool}:
  match as:
    case Nil{}:
      hch
    case Con{+ag, +rest}:
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +h7 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)) && Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)),
        Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hch)
      +hr = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)) && Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)),
        Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hch)
      +h6 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), h7)
      +hha = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), h7)
      +h5 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))),
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), h6)
      +h4 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), h5)
      +htg_c = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), h4)
      +hne = K.bool.case(U32.is_eq(sp, c), {U32.is_eq(sp, c) == False{} : Bool},
        ht => K.bool.tf2({U32.is_eq(sp, c) == False{} : Bool}, U32.is_eq(Hp.Tg(m, sp), Mc.K.arg()),
          Equal.trans(Bool, U32.is_eq(Hp.Tg(m, sp), Mc.K.arg()), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), True{},
            Equal.cong(U32, Bool, z => U32.is_eq(Hp.Tg(m, z), Mc.K.arg()), sp, c, pr.u32_eq_ok(sp, c, ht)), htg_c), hne_arg),
        hf => hf)
      +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, sp, v), c), Cr.Cir.Cells.get(m, c),
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, c), m2, Cr.Cir.Cells.set(m, sp, v), ecells),
        pr.cells_get_set_ne(m, sp, v, c, hne))
      +ef0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg)
      +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg)
      +ef2 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg)
      +h6_2 = Equal.trans(Bool,
        Hp.V.own(x, st2, c) && Lg.St.is_cell(st2, c) && Bool.not(Hp.Fl(m2, c, Mc.F.static())) &&
          U32.is_eq(Hp.Tg(m2, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m2, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
          Hp.V.beq(Hp.Fl(m2, c, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
          U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
          Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), True{},
        (
          %Equal.sym(Bool, Hp.V.own(x, st2, c), Hp.V.own(x, st, c), pr.put_own_eq(x, st, st2, c, enx)) :
            {(_ && Lg.St.is_cell(st2, c) && Bool.not(Hp.Fl(m2, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, c), Mc.K.arg()) &&
              U32.is_eq(Hp.Qn(m2, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m2, c, Mc.F.known()), Hp.V.ag.k(ag))) ==
              (Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) &&
                U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag))) : Bool}
          %Equal.sym(Bool, Lg.St.is_cell(st2, c), Lg.St.is_cell(st, c), pr.put_is_cell_eq(st, st2, c, eim, efi, enx)) :
            {(Hp.V.own(x, st, c) && _ && Bool.not(Hp.Fl(m2, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, c), Mc.K.arg()) &&
              U32.is_eq(Hp.Qn(m2, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m2, c, Mc.F.known()), Hp.V.ag.k(ag))) ==
              (Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) &&
                U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag))) : Bool}
          Equal.cong(U32, Bool, z => Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(U32.is_ne(U32.and(z, Mc.F.static()), 0)) &&
            U32.is_eq(U32.and(z, 63), Mc.K.arg()) && U32.is_eq(U32.and(U32.shrn(z, 6n), 3), Mc.Img.quan(Hp.V.ag.q(ag))) &&
            Hp.V.beq(U32.is_ne(U32.and(z, Mc.F.known()), 0), Hp.V.ag.k(ag)), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef0)), h6)
      +hha2 = Equal.trans(Bool, Hp.V.held.at(x, st2, Hp.Fd(2n, m2, c), 0n, Hp.V.ag.t(ag)),
        Hp.V.held.at(x, st2, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), True{},
        Equal.cong(U32, Bool, z => Hp.V.held.at(x, st2, z, 0n, Hp.V.ag.t(ag)), Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), ef2),
        pr.put_held_at(x, st, st2, sp, v, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag), enx, ecells, hge25, hha))
      +hr2 = Equal.trans(Bool, Hp.Chs.go(rest, x, st2, Hp.Fd(1n, m2, c)), Hp.Chs.go(rest, x, st2, Hp.Fd(1n, m, c)), True{},
        Equal.cong(U32, Bool, z => Hp.Chs.go(rest, x, st2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), ef1),
        pr.put_chs_go(rest, x, st, st2, sp, v, Hp.Fd(1n, m, c), eim, efi, enx, ecells, hne_arg, hge25, hr))
      K.bool.and_i(Hp.V.own(x, st2, c) && Lg.St.is_cell(st2, c) && Bool.not(Hp.Fl(m2, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m2, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m2, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m2, c, Mc.F.known()), Hp.V.ag.k(ag)) && Hp.V.held.at(x, st2, Hp.Fd(2n, m2, c), 0n, Hp.V.ag.t(ag)),
        Hp.Chs.go(rest, x, st2, Hp.Fd(1n, m2, c)),
        K.bool.and_i(Hp.V.own(x, st2, c) && Lg.St.is_cell(st2, c) && Bool.not(Hp.Fl(m2, c, Mc.F.static())) &&
          U32.is_eq(Hp.Tg(m2, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m2, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
          Hp.V.beq(Hp.Fl(m2, c, Mc.F.known()), Hp.V.ag.k(ag)), Hp.V.held.at(x, st2, Hp.Fd(2n, m2, c), 0n, Hp.V.ag.t(ag)), h6_2, hha2), hr2)

def pr.put_chs_all(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +sp: U32, +v: Cr.Cir.Cell,
  +eim: {Lg.St.image(st2) == Lg.St.image(st) : U32},
  +efi: {Lg.St.first(st2) == Lg.St.first(st) : U32},
  +enx: {Lg.St.next(st2) == Lg.St.next(st) : U32},
  +ecells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), sp, v) : Cr.Cir.Cells},
  +hne_arg: {U32.is_eq(Hp.Tg(Lg.St.cells(st), sp), Mc.K.arg()) == False{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool},
  +hchs: {Hp.Chs.all(chs, x, st) == True{} : Bool}) ->
  {Hp.Chs.all(chs, x, st2) == True{} : Bool}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      K.bool.and_i(Hp.Chs.go(as, x, st2, c), Hp.Chs.all(rest, x, st2),
        pr.put_chs_go(as, x, st, st2, sp, v, c, eim, efi, enx, ecells, hne_arg, hge25, K.bool.and_l(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hchs)),
        pr.put_chs_all(rest, x, st, st2, sp, v, eim, efi, enx, ecells, hne_arg, hge25, K.bool.and_r(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hchs)))

def pr.put_chs_nodes_go(as: List<&2, A.Ag>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +sp: U32, +v: Cr.Cir.Cell, +c: U32,
  +ecells: {m2 == Cr.Cir.Cells.set(m, sp, v) : Cr.Cir.Cells},
  +hnm: {K.Mem(Hp.Chs.nodes.go(as, m, c), sp) == False{} : Bool}) ->
  {Hp.Chs.nodes.go(as, m2, c) == Hp.Chs.nodes.go(as, m, c) : List<&2, U32>}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      +hne = pr.u32_ne_sym(c, sp, pr.or_f_l(U32.is_eq(c, sp), K.Mem(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)), sp), hnm))
      +hnmr = pr.or_f_r(U32.is_eq(c, sp), K.Mem(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)), sp), hnm)
      +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c),
        Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, sp, v), c), Cr.Cir.Cells.get(m, c),
          Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, c), m2, Cr.Cir.Cells.set(m, sp, v), ecells),
          pr.cells_get_set_ne(m, sp, v, c, hne)))
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.Chs.nodes.go(rest, m2, Hp.Fd(1n, m2, c)), Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)),
        Equal.trans(List<&2, U32>, Hp.Chs.nodes.go(rest, m2, Hp.Fd(1n, m2, c)), Hp.Chs.nodes.go(rest, m2, Hp.Fd(1n, m, c)),
          Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)),
          Equal.cong(U32, List<&2, U32>, z => Hp.Chs.nodes.go(rest, m2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), ef1),
          pr.put_chs_nodes_go(rest, m, m2, sp, v, Hp.Fd(1n, m, c), ecells, hnmr)))

def pr.put_chs_nodes(chs: List<&2, Hp.Ch>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +sp: U32, +v: Cr.Cir.Cell,
  +ecells: {m2 == Cr.Cir.Cells.set(m, sp, v) : Cr.Cir.Cells},
  +hnm: {K.Mem(Hp.Chs.nodes(chs, m), sp) == False{} : Bool}) ->
  {Hp.Chs.nodes(chs, m2) == Hp.Chs.nodes(chs, m) : List<&2, U32>}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      +hnm1 = K.bool.case(K.Mem(Hp.Chs.nodes.go(as, m, c), sp), {K.Mem(Hp.Chs.nodes.go(as, m, c), sp) == False{} : Bool},
        ht => K.bool.tf2({K.Mem(Hp.Chs.nodes.go(as, m, c), sp) == False{} : Bool}, K.Mem(Hp.Chs.nodes(Con{Hp.Ch{c, as}, rest}, m), sp),
          pr.mem_app_l(Hp.Chs.nodes.go(as, m, c), Hp.Chs.nodes(rest, m), sp, ht), hnm), hf => hf)
      +hnmr = K.bool.case(K.Mem(Hp.Chs.nodes(rest, m), sp), {K.Mem(Hp.Chs.nodes(rest, m), sp) == False{} : Bool},
        ht => K.bool.tf2({K.Mem(Hp.Chs.nodes(rest, m), sp) == False{} : Bool}, K.Mem(Hp.Chs.nodes(Con{Hp.Ch{c, as}, rest}, m), sp),
          pr.mem_app_r(Hp.Chs.nodes.go(as, m, c), Hp.Chs.nodes(rest, m), sp, ht), hnm), hf => hf)
      %Equal.sym(List<&2, U32>, Hp.Chs.nodes.go(as, m2, c), Hp.Chs.nodes.go(as, m, c), pr.put_chs_nodes_go(as, m, m2, sp, v, c, ecells, hnm1)) :
        {List.append(&2, U32, _, Hp.Chs.nodes(rest, m2)) == List.append(&2, U32, Hp.Chs.nodes.go(as, m, c), Hp.Chs.nodes(rest, m)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.nodes.go(as, m, c), z),
        Hp.Chs.nodes(rest, m2), Hp.Chs.nodes(rest, m), pr.put_chs_nodes(rest, m, m2, sp, v, ecells, hnmr))

def pr.put_chs_cells_go(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +sp: U32, +v: Cr.Cir.Cell,
  +c: U32, +L: List<&2, U32>, +hs0: List<&2, U32>,
  +enx: {Lg.St.next(st2) == Lg.St.next(st) : U32},
  +ecells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), sp, v) : Cr.Cir.Cells},
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), hs0) == True{} : Bool},
  +hch: {Hp.Chs.go(as, x, st, c) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(as, st, c), x, st, L) == True{} : Bool},
  +hne_arg: {U32.is_eq(Hp.Tg(Lg.St.cells(st), sp), Mc.K.arg()) == False{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool}) ->
  {Hp.Chs.cells.go(as, st2, c) == Hp.Chs.cells.go(as, st, c) : List<&2, U32>}:
  match as:
    case Nil{}:
      {==}
    case Con{+ag, +rest}:
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +h7 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)) && Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)),
        Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hch)
      +hr = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)) && Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)),
        Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hch)
      +h6 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), h7)
      +hha = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), h7)
      +h5 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))),
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), h6)
      +h4 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), h5)
      +h3 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())),
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), h4)
      +htg_c = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), h4)
      +etg = pr.u32_eq_ok(Hp.Tg(m, c), Mc.K.arg(), htg_c)
      +hown_c = K.bool.and_l(Hp.V.own(x, st, c), Lg.St.is_cell(st, c),
        K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c), Bool.not(Hp.Fl(m, c, Mc.F.static())), h3))
      +hne = K.bool.case(U32.is_eq(sp, c), {U32.is_eq(sp, c) == False{} : Bool},
        ht => K.bool.tf2({U32.is_eq(sp, c) == False{} : Bool}, U32.is_eq(Hp.Tg(m, sp), Mc.K.arg()),
          Equal.trans(Bool, U32.is_eq(Hp.Tg(m, sp), Mc.K.arg()), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), True{},
            Equal.cong(U32, Bool, z => U32.is_eq(Hp.Tg(m, z), Mc.K.arg()), sp, c, pr.u32_eq_ok(sp, c, ht)), htg_c), hne_arg),
        hf => hf)
      +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, sp, v), c), Cr.Cir.Cells.get(m, c),
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, c), m2, Cr.Cir.Cells.set(m, sp, v), ecells),
        pr.cells_get_set_ne(m, sp, v, c, hne))
      +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg)
      +epc_eq = Equal.cong(Cr.Cir.Cell, List<&2, U32>, z => pr.cell_ptrs(z),
        Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg)
      +hin_c = K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
      +hin_rest = pr.all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L,
        K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin))
      +hcov_c = pr.cov_go_mem(L, m, hs0, c, hgo, pr.own_in_live(x, st, L, c, hfix, hown_c, hin_c))
      +hnb_c = K.bool.not_t(Hp.Fl(m, c, Mc.F.build()),
        K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs0, c),
          K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs0, c)), Hp.V.st.ok(m, c), hcov_c)))
      +eptrs = pr.arg_ptrs(m, c, hnb_c, etg)
      +evcp = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m2, c), st2), Hp.V.cells.ptrs([Hp.Fd(2n, m, c)], st2), Hp.V.cells.ptrs(Hp.Ptrs(m, c), st),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st2), Hp.Ptrs(m2, c), [Hp.Fd(2n, m, c)],
          Equal.trans(List<&2, U32>, Hp.Ptrs(m2, c), Hp.Ptrs(m, c), [Hp.Fd(2n, m, c)], epc_eq, eptrs)),
        Equal.trans(List<&2, U32>, Hp.V.cells.ptrs([Hp.Fd(2n, m, c)], st2), Hp.V.cells.ptrs([Hp.Fd(2n, m, c)], st), Hp.V.cells.ptrs(Hp.Ptrs(m, c), st),
          pr.put_fk_cells_ptrs_one(x, st, st2, sp, v, c, 0n, Hp.V.ag.t(ag), enx, ecells, hge25, hha),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st), [Hp.Fd(2n, m, c)], Hp.Ptrs(m, c),
            Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), [Hp.Fd(2n, m, c)], eptrs))))
      +et = Equal.trans(List<&2, U32>, Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m2, c)), Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m, c)), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)),
        Equal.cong(U32, List<&2, U32>, z => Hp.Chs.cells.go(rest, st2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), ef1),
        pr.put_chs_cells_go(rest, x, st, st2, sp, v, Hp.Fd(1n, m, c), L, hs0, enx, ecells, hfix, hgo, hr, hin_rest, hne_arg, hge25))
      %Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m2, c), st2), Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), evcp) :
        {Con{c, List.append(&2, U32, _, Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m2, c)))} ==
          Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), z)},
        Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m2, c)), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), et)

def pr.put_chs_cells(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +sp: U32, +v: Cr.Cir.Cell,
  +L: List<&2, U32>, +hs0: List<&2, U32>,
  +enx: {Lg.St.next(st2) == Lg.St.next(st) : U32},
  +ecells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), sp, v) : Cr.Cir.Cells},
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), hs0) == True{} : Bool},
  +hchs: {Hp.Chs.all(chs, x, st) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L) == True{} : Bool},
  +hne_arg: {U32.is_eq(Hp.Tg(Lg.St.cells(st), sp), Mc.K.arg()) == False{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool}) ->
  {Hp.Chs.cells(chs, st2) == Hp.Chs.cells(chs, st) : List<&2, U32>}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      +h1 = K.bool.and_l(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hchs)
      +hr = K.bool.and_r(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hchs)
      +hin1 = pr.all_in_app_l(Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st), x, st, L, hin)
      +hinr = pr.all_in_app_r(Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st), x, st, L, hin)
      %Equal.sym(List<&2, U32>, Hp.Chs.cells.go(as, st2, c), Hp.Chs.cells.go(as, st, c),
        pr.put_chs_cells_go(as, x, st, st2, sp, v, c, L, hs0, enx, ecells, hfix, hgo, h1, hin1, hne_arg, hge25)) :
        {List.append(&2, U32, _, Hp.Chs.cells(rest, st2)) == List.append(&2, U32, Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.cells.go(as, st, c), z),
        Hp.Chs.cells(rest, st2), Hp.Chs.cells(rest, st),
        pr.put_chs_cells(rest, x, st, st2, sp, v, L, hs0, enx, ecells, hfix, hgo, hr, hinr, hne_arg, hge25))

def pr.put_vstat_eq(cs: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +sp: U32, +v: Cr.Cir.Cell,
  +ecells: {m2 == Cr.Cir.Cells.set(m, sp, v) : Cr.Cir.Cells},
  +hnm: {K.Mem(cs, sp) == False{} : Bool}) ->
  {Hp.V.stat(cs, m2) == Hp.V.stat(cs, m) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +hne = pr.u32_ne_sym(c, sp, pr.or_f_l(U32.is_eq(c, sp), K.Mem(rest, sp), hnm))
      +hnmr = pr.or_f_r(U32.is_eq(c, sp), K.Mem(rest, sp), hnm)
      +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, sp, v), c), Cr.Cir.Cells.get(m, c),
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, c), m2, Cr.Cir.Cells.set(m, sp, v), ecells),
        pr.cells_get_set_ne(m, sp, v, c, hne))
      +efl = Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0),
        Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg)
      %Equal.sym(Bool, Hp.Fl(m2, c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), efl) :
        {Nat.add(Bool.pick(Nat, _, 1n, 0n), Hp.V.stat(rest, m2)) == Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m)) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), z),
        Hp.V.stat(rest, m2), Hp.V.stat(rest, m), pr.put_vstat_eq(rest, m, m2, sp, v, ecells, hnmr))

def pr.put_refs_eq(cs: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +sp: U32, +v: Cr.Cir.Cell, +q: U32,
  +ecells: {m2 == Cr.Cir.Cells.set(m, sp, v) : Cr.Cir.Cells},
  +hnm: {K.Mem(cs, sp) == False{} : Bool}) ->
  {Hp.V.refs(cs, m2, q) == Hp.V.refs(cs, m, q) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +hne = pr.u32_ne_sym(c, sp, pr.or_f_l(U32.is_eq(c, sp), K.Mem(rest, sp), hnm))
      +hnmr = pr.or_f_r(U32.is_eq(c, sp), K.Mem(rest, sp), hnm)
      +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, sp, v), c), Cr.Cir.Cells.get(m, c),
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, c), m2, Cr.Cir.Cells.set(m, sp, v), ecells),
        pr.cells_get_set_ne(m, sp, v, c, hne))
      +ep = Equal.cong(Cr.Cir.Cell, List<&2, U32>, z => pr.cell_ptrs(z),
        Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg)
      %Equal.sym(List<&2, U32>, Hp.Ptrs(m2, c), Hp.Ptrs(m, c), ep) :
        {Nat.add(Hp.V.occ(_, q), Hp.V.refs(rest, m2, q)) == Nat.add(Hp.V.occ(Hp.Ptrs(m, c), q), Hp.V.refs(rest, m, q)) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Hp.V.occ(Hp.Ptrs(m, c), q), z),
        Hp.V.refs(rest, m2, q), Hp.V.refs(rest, m, q), pr.put_refs_eq(rest, m, m2, sp, v, q, ecells, hnmr))

# =============================================================================
# Section 6C: Proof of R.inc.spec
# =============================================================================

def pr.word_zero(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{False{}, pr.word_zero(p)}

def pr.word_adc_zero_f(n: Nat, a: Word(n)) -> {Word.adc(n, a, pr.word_zero(n), False{}, False{}) == a : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.adc(p, at, pr.word_zero(p), False{}, False{}), at, pr.word_adc_zero_f(p, at))
        case WCon{True{}, at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
            Word.adc(p, at, pr.word_zero(p), False{}, False{}), at, pr.word_adc_zero_f(p, at))

def pr.word_adc_zero_t(n: Nat, a: Word(n)) -> {Word.adc(n, a, pr.word_zero(n), False{}, True{}) == Word.inc(n, a) : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
            Word.adc(p, at, pr.word_zero(p), False{}, False{}), at, pr.word_adc_zero_f(p, at))
        case WCon{True{}, at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.adc(p, at, pr.word_zero(p), False{}, True{}), Word.inc(p, at), pr.word_adc_zero_t(p, at))

def pr.u32_add_1(a: U32) -> {U32.add(a, 1) == U32.inc(a) : U32}:
  match a:
    case U32{w}:
      match w:
        case WCon{False{}, wt}:
          Equal.cong(Word(31n), U32, z => U32{WCon{True{}, z}},
            Word.adc(31n, wt, pr.word_zero(31n), False{}, False{}), wt, pr.word_adc_zero_f(31n, wt))
        case WCon{True{}, wt}:
          Equal.cong(Word(31n), U32, z => U32{WCon{False{}, z}},
            Word.adc(31n, wt, pr.word_zero(31n), False{}, True{}), Word.inc(31n, wt), pr.word_adc_zero_t(31n, wt))

def pr.nat_eq_refl(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      pr.nat_eq_refl(p)

def pr.nat_eq_of_eq(+a: Nat, +b: Nat, +e: {a == b : Nat}) -> {Nat.is_eq(a, b) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(a, b), Nat.is_eq(b, b), True{},
    Equal.cong(Nat, Bool, z => Nat.is_eq(z, b), a, b, e), pr.nat_eq_refl(b))

def pr.nat_eq_ok(a: Nat, b: Nat, +h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      K.bool.ff({0n == 1n+q : Nat}, h)
    case 1n+p 0n:
      K.bool.ff({1n+p == 0n : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, p, q, pr.nat_eq_ok(p, q, h))

def pr.inc_cov_go_app(cs: List<&2, U32>, +m: Cr.Cir.Cells, +hs1: List<&2, U32>, +hs2: List<&2, U32>,
  +hgo: {Hp.Cov.go(cs, m, hs2) == True{} : Bool}) ->
  {Hp.Cov.go(cs, m, List.append(&2, U32, hs1, hs2)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      +h1 = K.bool.and_l(Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs2, q)) && Hp.V.st.ok(m, q),
        Hp.Cov.go(rest, m, hs2), hgo)
      +hr = K.bool.and_r(Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs2, q)) && Hp.V.st.ok(m, q),
        Hp.Cov.go(rest, m, hs2), hgo)
      +hnb = K.bool.and_l(Bool.not(Hp.Fl(m, q, Mc.F.build())), Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs2, q),
        K.bool.and_l(Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs2, q)), Hp.V.st.ok(m, q), h1))
      +hor = K.bool.and_r(Bool.not(Hp.Fl(m, q, Mc.F.build())), Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs2, q),
        K.bool.and_l(Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs2, q)), Hp.V.st.ok(m, q), h1))
      +hst = K.bool.and_r(Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs2, q)), Hp.V.st.ok(m, q), h1)
      +hor2 = pr.or_elim(Hp.Fl(m, q, Mc.F.static()), K.Mem(hs2, q),
        {Hp.Fl(m, q, Mc.F.static()) || K.Mem(List.append(&2, U32, hs1, hs2), q) == True{} : Bool}, hor,
        hs => K.bool.or_l(Hp.Fl(m, q, Mc.F.static()), K.Mem(List.append(&2, U32, hs1, hs2), q), hs),
        hm => K.bool.or_r(Hp.Fl(m, q, Mc.F.static()), K.Mem(List.append(&2, U32, hs1, hs2), q), pr.mem_app_r(hs1, hs2, q, hm)))
      K.bool.and_i(Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(List.append(&2, U32, hs1, hs2), q)) && Hp.V.st.ok(m, q),
        Hp.Cov.go(rest, m, List.append(&2, U32, hs1, hs2)),
        K.bool.and_i(Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(List.append(&2, U32, hs1, hs2), q)),
          Hp.V.st.ok(m, q),
          K.bool.and_i(Bool.not(Hp.Fl(m, q, Mc.F.build())), Hp.Fl(m, q, Mc.F.static()) || K.Mem(List.append(&2, U32, hs1, hs2), q), hnb, hor2),
          hst),
        pr.inc_cov_go_app(rest, m, hs1, hs2, hr))

def pr.inc_cnt_static(cs: List<&2, U32>, +L: List<&2, U32>, +m: Cr.Cir.Cells, +rs: List<&2, Hp.Rt>,
  +c: U32, +d: Nat, +t: Bk.Term,
  +hst: {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool},
  +hcnt: {Hp.Cnt.go(cs, m, L, rs) == True{} : Bool}) ->
  {Hp.Cnt.go(cs, m, L, Con{Hp.Rt{c, d, t}, rs}) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      +h1 = K.bool.and_l(Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))),
        Hp.Cnt.go(rest, m, L, rs), hcnt)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))),
        Hp.Cnt.go(rest, m, L, rs), hcnt)
      +h1n = K.bool.case(Hp.V.counted(m, q),
        {Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, q))) == True{} : Bool},
        hct => (
          +hns_q = K.bool.not_t(Hp.Fl(m, q, Mc.F.static()),
            K.bool.and_r(U32.is_lt(Hp.Tg(m, q), 25), Bool.not(Hp.Fl(m, q, Mc.F.static())),
              K.bool.and_l(U32.is_lt(Hp.Tg(m, q), 25) && Bool.not(Hp.Fl(m, q, Mc.F.static())), Bool.not(Hp.Fl(m, q, Mc.F.build())), hct)))
          +hne = K.bool.case(U32.is_eq(c, q), {U32.is_eq(c, q) == False{} : Bool},
            heq => K.bool.tf2({U32.is_eq(c, q) == False{} : Bool}, Hp.Fl(m, q, Mc.F.static()),
              Equal.trans(Bool, Hp.Fl(m, q, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), True{},
                Equal.cong(U32, Bool, z => Hp.Fl(m, z, Mc.F.static()), q, c, Equal.sym(U32, c, q, pr.u32_eq_ok(c, q, heq))), hst),
              hns_q),
            hf => hf)
          +heq_old = pr.or_elim(Bool.not(Hp.V.counted(m, q)),
            Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))),
            {Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))) == True{} : Bool}, h1,
            hnc => K.bool.tf2({Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))) == True{} : Bool},
              Hp.V.counted(m, q), hct, K.bool.not_t(Hp.V.counted(m, q), hnc)),
            he => he)
          +erc = Equal.cong(Bool, Nat, z => Nat.add(Bool.pick(Nat, z, 1n, 0n), Hp.Rt.count(rs, q)), U32.is_eq(c, q), False{}, hne)
          K.bool.or_r(Bool.not(Hp.V.counted(m, q)),
            Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, q))),
            Equal.trans(Bool,
              Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, q))),
              Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))), True{},
              Equal.cong(Nat, Bool, z => Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), z)),
                Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, q), Hp.Rt.count(rs, q), erc),
              heq_old))),
        hnct => K.bool.or_l(Bool.not(Hp.V.counted(m, q)),
          Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, q))),
          K.bool.not_f(Hp.V.counted(m, q), hnct)))
      K.bool.and_i(Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, q))),
        Hp.Cnt.go(rest, m, L, Con{Hp.Rt{c, d, t}, rs}), h1n, pr.inc_cnt_static(rest, L, m, rs, c, d, t, hst, hr))

def pr.in_to_own_or_img(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hin: {Hp.V.in(x, st, L, c) == True{} : Bool}) ->
  {Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c) == True{} : Bool}:
  pr.or_elim(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c),
    {Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c) == True{} : Bool}, hin,
    hmL => pr.part_elim(Hp.V.free(st), x, st, L,
      {Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c) == True{} : Bool},
      K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom),
      F => efree => hnd => hown => hlen =>
        K.bool.or_l(Hp.V.own(x, st, c), Hp.V.img(x, Lg.St.cells(st), c),
          pr.all_own_mem(List.append(&2, U32, L, F), x, st, c, hown, pr.mem_app_l(L, F, c, hmL)))),
    himg => K.bool.or_r(Hp.V.own(x, st, c), Hp.V.img(x, Lg.St.cells(st), c), himg))

def pr.inc_h_static(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +c: U32, +d: Nat, +t: Bk.Term,
  +hs: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool},
  +hn: {Hp.V.Held(x, st, L, c, d, t) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hst: {Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == True{} : Bool}) ->
  {Hp.H(x, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +h12 = K.bool.and_l(Hp.V.Held(x, st, L, c, d, t) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, d),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L), hn)
  +hcin = K.bool.and_r(Hp.V.Held(x, st, L, c, d, t) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, d),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L), hn)
  +hheld = K.bool.and_l(Hp.V.Held(x, st, L, c, d, t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, d), h12)
  +hrc = K.bool.and_r(Hp.V.Held(x, st, L, c, d, t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, d), h12)
  +hin_c = K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.is(Hp.V.at(x, st, c, d), t), hheld)
  +hvis = K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.is(Hp.V.at(x, st, c, d), t), hheld)
  +hha = K.bool.and_i(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, d), hvis, hrc)
  pr.h_elim(x, st, L, rs, fs, chs, {Hp.H(x, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool}, hs,
    hroom => hcnt => hclo => hrts => hfrs => hchs => hcov =>
      pr.cov_elim(x, st, L, rs, fs, chs, {Hp.H(x, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool}, hcov,
        hgo => hin_held => hstat => (
          +hcnt2 = pr.inc_cnt_static(L, L, m, rs, c, d, t, hst, hcnt)
          +hrts2 = K.bool.and_i((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, d, t),
            Hp.Rts(rs, x, st),
            K.bool.and_i((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c), Hp.V.held.at(x, st, c, d, t),
              K.bool.and_i(Hp.V.own(x, st, c) || Hp.V.img(x, m, c), Lg.St.is_cell(st, c),
                pr.in_to_own_or_img(x, st, L, c, hroom, hin_c), pr.in_is_cell(x, st, L, c, hroom, hin_c)), hha),
            hrts)
          +vcs = Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c)
          +eheld = pr.list_app_assoc(U32, vcs, Hp.Rts.cells(rs, st),
            List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)))
          +hgo2 = Equal.trans(Bool, Hp.Cov.go(L, m, Hp.V.held(st, Con{Hp.Rt{c, d, t}, rs}, fs, chs)),
            Hp.Cov.go(L, m, List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs))), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hp.Cov.go(L, m, z),
              Hp.V.held(st, Con{Hp.Rt{c, d, t}, rs}, fs, chs),
              List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs)), eheld),
            pr.inc_cov_go_app(L, m, vcs, Hp.V.held(st, rs, fs, chs), hgo))
          +hin2 = Equal.trans(Bool, Hp.V.all.in(Hp.V.held(st, Con{Hp.Rt{c, d, t}, rs}, fs, chs), x, st, L),
            Hp.V.all.in(List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs)), x, st, L), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st, L),
              Hp.V.held(st, Con{Hp.Rt{c, d, t}, rs}, fs, chs),
              List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs)), eheld),
            pr.all_in_app_i(vcs, Hp.V.held(st, rs, fs, chs), x, st, L, hcin, hin_held))
          pr.mk_h(x, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs, hroom, hcnt2, hclo, hrts2, hfrs, hchs,
            pr.mk_cov(x, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs, hgo2, hin2, hstat)))))

# Store to field 1 preservation helpers
def pr.cell_get_set1_ne(z: Cr.Cir.Cell, +k: Nat, +v: U32, +hk: {Nat.is_eq(k, 1n) == False{} : Bool}) ->
  {Cr.Cir.Cell.get(k, Cr.Cir.Cell.set(1n, z, v)) == Cr.Cir.Cell.get(k, z) : U32}:
  match z:
    case Cr.Cir.Cell{f0, f1, f2, f3}:
      match k:
        case 0n:
          {==}
        case 1n:
          K.bool.tf({v == f1 : U32}, hk)
        case 2n:
          {==}
        case 3n+_:
          {==}

def pr.store1_fd_ne(+m: Cr.Cir.Cells, +o: U32, +v: U32, +k: Nat, +j: U32, +hk: {Nat.is_eq(k, 1n) == False{} : Bool}) ->
  {Hp.Fd(k, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), j) == Hp.Fd(k, m, j) : U32}:
  +cnew = Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)
  +m2 = Cr.Cir.Cells.set(m, o, cnew)
  K.bool.case(U32.is_eq(o, j), {Hp.Fd(k, m2, j) == Hp.Fd(k, m, j) : U32},
    heq => (
      +eoj = pr.u32_eq_ok(o, j, heq)
      %eoj : {Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(m2, _)) == Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(m, _)) : U32}
      Equal.trans(U32, Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(m2, o)), Cr.Cir.Cell.get(k, cnew), Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(m, o)),
        Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(k, z), Cr.Cir.Cells.get(m2, o), cnew, pr.cells_get_set_same(m, o, cnew)),
        pr.cell_get_set1_ne(Cr.Cir.Cells.get(m, o), k, v, hk))),
    hne => Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(k, z), Cr.Cir.Cells.get(m2, j), Cr.Cir.Cells.get(m, j),
      pr.cells_get_set_ne(m, o, cnew, j, hne)))

def pr.cell_get_set1_same(z: Cr.Cir.Cell, +v: U32) -> {Cr.Cir.Cell.get(1n, Cr.Cir.Cell.set(1n, z, v)) == v : U32}:
  match z:
    case Cr.Cir.Cell{_, _, _, _}:
      {==}

def pr.store1_fd1_same(+m: Cr.Cir.Cells, +o: U32, +v: U32) ->
  {Hp.Fd(1n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), o) == v : U32}:
  +cnew = Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)
  +m2 = Cr.Cir.Cells.set(m, o, cnew)
  Equal.trans(U32, Hp.Fd(1n, m2, o), Cr.Cir.Cell.get(1n, cnew), v,
    Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, o), cnew, pr.cells_get_set_same(m, o, cnew)),
    pr.cell_get_set1_same(Cr.Cir.Cells.get(m, o), v))

def pr.store1_fd1_ne(+m: Cr.Cir.Cells, +o: U32, +v: U32, +j: U32, +hne: {U32.is_eq(o, j) == False{} : Bool}) ->
  {Hp.Fd(1n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), j) == Hp.Fd(1n, m, j) : U32}:
  +cnew = Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)
  Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z),
    Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, cnew), j), Cr.Cir.Cells.get(m, j), pr.cells_get_set_ne(m, o, cnew, j, hne))

def pr.store1_fl(+m: Cr.Cir.Cells, +o: U32, +v: U32, +j: U32, +fl: U32) ->
  {Hp.Fl(Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), j, fl) == Hp.Fl(m, j, fl) : Bool}:
  Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, fl), 0),
    Hp.Fd(0n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), j), Hp.Fd(0n, m, j),
    pr.store1_fd_ne(m, o, v, 0n, j, {==}))

def pr.store1_tg(+m: Cr.Cir.Cells, +o: U32, +v: U32, +j: U32) ->
  {Hp.Tg(Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), j) == Hp.Tg(m, j) : U32}:
  Equal.cong(U32, U32, z => U32.and(z, 63),
    Hp.Fd(0n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), j), Hp.Fd(0n, m, j),
    pr.store1_fd_ne(m, o, v, 0n, j, {==}))

def pr.store1_qn(+m: Cr.Cir.Cells, +o: U32, +v: U32, +j: U32) ->
  {Hp.Qn(Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), j) == Hp.Qn(m, j) : U32}:
  Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 6n), 3),
    Hp.Fd(0n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), j), Hp.Fd(0n, m, j),
    pr.store1_fd_ne(m, o, v, 0n, j, {==}))

def pr.store1_fv(+m: Cr.Cir.Cells, +o: U32, +v: U32, +j: U32) ->
  {Hp.Fv(Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), j) == Hp.Fv(m, j) : U32}:
  Equal.cong(U32, U32, z => U32.shrn(z, 13n),
    Hp.Fd(0n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), j), Hp.Fd(0n, m, j),
    pr.store1_fd_ne(m, o, v, 0n, j, {==}))

def pr.store1_ptrs(+m: Cr.Cir.Cells, +o: U32, +v: U32, +j: U32) ->
  {Hp.Ptrs(Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), j) == Hp.Ptrs(m, j) : List<&2, U32>}:
  +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
  +e0 = pr.store1_fd_ne(m, o, v, 0n, j, {==})
  +e2 = pr.store1_fd_ne(m, o, v, 2n, j, {==})
  +e3 = pr.store1_fd_ne(m, o, v, 3n, j, {==})
  +emk = Equal.cong(U32, U32, z => Bool.pick(U32, U32.is_ne(U32.and(z, Mc.F.build()), 0),
    U32.and(Hs.Tbl.mask(U32.and(z, 63)), U32.not(U32.shrn(U32.and(z, 24576), 13n))),
    Hs.Tbl.mask(U32.and(z, 63))), Hp.Fd(0n, m2, j), Hp.Fd(0n, m, j), e0)
  %Equal.sym(U32, Hp.V.mask(m2, j), Hp.V.mask(m, j), emk) :
    {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m2, j), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m2, j), [])) ==
      Hp.V.opt(U32.and(Hp.V.mask(m, j), 1), Hp.Fd(2n, m, j), Hp.V.opt(U32.and(Hp.V.mask(m, j), 2), Hp.Fd(3n, m, j), [])) : List<&2, U32>}
  %Equal.sym(U32, Hp.Fd(2n, m2, j), Hp.Fd(2n, m, j), e2) :
    {Hp.V.opt(U32.and(Hp.V.mask(m, j), 1), _, Hp.V.opt(U32.and(Hp.V.mask(m, j), 2), Hp.Fd(3n, m2, j), [])) ==
      Hp.V.opt(U32.and(Hp.V.mask(m, j), 1), Hp.Fd(2n, m, j), Hp.V.opt(U32.and(Hp.V.mask(m, j), 2), Hp.Fd(3n, m, j), [])) : List<&2, U32>}
  Equal.cong(U32, List<&2, U32>, z => Hp.V.opt(U32.and(Hp.V.mask(m, j), 1), Hp.Fd(2n, m, j),
    Hp.V.opt(U32.and(Hp.V.mask(m, j), 2), z, [])),
    Hp.Fd(3n, m2, j), Hp.Fd(3n, m, j), e3)

def pr.store1_img(+x: Hp.Cx, +m: Cr.Cir.Cells, +o: U32, +v: U32, +j: U32) ->
  {Hp.V.img(x, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), j) == Hp.V.img(x, m, j) : Bool}:
  Equal.cong(Bool, Bool, z => Bool.not(U32.is_zero(j)) && U32.is_le(j, Hp.Cx.im(x)) && z,
    Hp.Fl(Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), j, Mc.F.static()),
    Hp.Fl(m, j, Mc.F.static()), pr.store1_fl(m, o, v, j, Mc.F.static()))

def pr.st_store_cells(st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32) ->
  {Lg.St.cells(Lg.St.store(st, k, o, v)) == Cr.Cir.Cells.set(Lg.St.cells(st), o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(Lg.St.cells(st), o), v)) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_store_free(st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32) ->
  {Lg.St.free(Lg.St.store(st, k, o, v)) == Lg.St.free(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_store_next(st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32) ->
  {Lg.St.next(Lg.St.store(st, k, o, v)) == Lg.St.next(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_store_first(st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32) ->
  {Lg.St.first(Lg.St.store(st, k, o, v)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_store_image(st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32) ->
  {Lg.St.image(Lg.St.store(st, k, o, v)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_store_regs(st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32) ->
  {Lg.St.regs(Lg.St.store(st, k, o, v)) == Lg.St.regs(st) : List<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_store_reg(st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32, +r: Nat) ->
  {Lg.St.reg(Lg.St.store(st, k, o, v), r) == Lg.St.reg(st, r) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_store_out(st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32) ->
  {Lg.St.out(Lg.St.store(st, k, o, v)) == Lg.St.out(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_store_outn(st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32) ->
  {Lg.St.outn(Lg.St.store(st, k, o, v)) == Lg.St.outn(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_store_nregs(st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32) ->
  {Lg.St.nregs(Lg.St.store(st, k, o, v)) == Lg.St.nregs(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.store1_in(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +o: U32, +v: U32, +j: U32) ->
  {Hp.V.in(x, Lg.St.store(st, 1n, o, v), L, j) == Hp.V.in(x, st, L, j) : Bool}:
  +st2 = Lg.St.store(st, 1n, o, v)
  +m = Lg.St.cells(st)
  +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
  Equal.trans(Bool, K.Mem(L, j) || Hp.V.img(x, Lg.St.cells(st2), j), K.Mem(L, j) || Hp.V.img(x, m2, j), K.Mem(L, j) || Hp.V.img(x, m, j),
    Equal.cong(Cr.Cir.Cells, Bool, z => K.Mem(L, j) || Hp.V.img(x, z, j), Lg.St.cells(st2), m2, pr.st_store_cells(st, 1n, o, v)),
    Equal.cong(Bool, Bool, z => K.Mem(L, j) || z, Hp.V.img(x, m2, j), Hp.V.img(x, m, j), pr.store1_img(x, m, o, v, j)))

def pr.store1_all_in(xs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +o: U32, +v: U32) ->
  {Hp.V.all.in(xs, x, Lg.St.store(st, 1n, o, v), L) == Hp.V.all.in(xs, x, st, L) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      %Equal.sym(Bool, Hp.V.in(x, Lg.St.store(st, 1n, o, v), L, j), Hp.V.in(x, st, L, j), pr.store1_in(x, st, L, o, v, j)) :
        {Bool.and(_, Hp.V.all.in(rest, x, Lg.St.store(st, 1n, o, v), L)) == Bool.and(Hp.V.in(x, st, L, j), Hp.V.all.in(rest, x, st, L)) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(Hp.V.in(x, st, L, j), z),
        Hp.V.all.in(rest, x, Lg.St.store(st, 1n, o, v), L), Hp.V.all.in(rest, x, st, L), pr.store1_all_in(rest, x, st, L, o, v))

def pr.store1_clo_go(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +o: U32, +v: U32) ->
  {Hp.Clo.go(cs, x, Lg.St.store(st, 1n, o, v), L) == Hp.Clo.go(cs, x, st, L) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      +st2 = Lg.St.store(st, 1n, o, v)
      +m = Lg.St.cells(st)
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
      +ep = Equal.trans(List<&2, U32>, Hp.Ptrs(Lg.St.cells(st2), j), Hp.Ptrs(m2, j), Hp.Ptrs(m, j),
        Equal.cong(Cr.Cir.Cells, List<&2, U32>, z => Hp.Ptrs(z, j), Lg.St.cells(st2), m2, pr.st_store_cells(st, 1n, o, v)),
        pr.store1_ptrs(m, o, v, j))
      +eh = Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st2), j), x, st2, L), Hp.V.all.in(Hp.Ptrs(m, j), x, st2, L), Hp.V.all.in(Hp.Ptrs(m, j), x, st, L),
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st2, L), Hp.Ptrs(Lg.St.cells(st2), j), Hp.Ptrs(m, j), ep),
        pr.store1_all_in(Hp.Ptrs(m, j), x, st, L, o, v))
      %Equal.sym(Bool, Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st2), j), x, st2, L), Hp.V.all.in(Hp.Ptrs(m, j), x, st, L), eh) :
        {Bool.and(_, Hp.Clo.go(rest, x, st2, L)) == Bool.and(Hp.V.all.in(Hp.Ptrs(m, j), x, st, L), Hp.Clo.go(rest, x, st, L)) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(Hp.V.all.in(Hp.Ptrs(m, j), x, st, L), z),
        Hp.Clo.go(rest, x, st2, L), Hp.Clo.go(rest, x, st, L), pr.store1_clo_go(rest, x, st, L, o, v))

def pr.store1_refs(cs: List<&2, U32>, +m: Cr.Cir.Cells, +o: U32, +v: U32, +q: U32) ->
  {Hp.V.refs(cs, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), q) == Hp.V.refs(cs, m, q) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
      %Equal.sym(List<&2, U32>, Hp.Ptrs(m2, j), Hp.Ptrs(m, j), pr.store1_ptrs(m, o, v, j)) :
        {Nat.add(Hp.V.occ(_, q), Hp.V.refs(rest, m2, q)) == Nat.add(Hp.V.occ(Hp.Ptrs(m, j), q), Hp.V.refs(rest, m, q)) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Hp.V.occ(Hp.Ptrs(m, j), q), z),
        Hp.V.refs(rest, m2, q), Hp.V.refs(rest, m, q), pr.store1_refs(rest, m, o, v, q))

def pr.store1_vstat(cs: List<&2, U32>, +m: Cr.Cir.Cells, +o: U32, +v: U32) ->
  {Hp.V.stat(cs, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))) == Hp.V.stat(cs, m) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
      %Equal.sym(Bool, Hp.Fl(m2, j, Mc.F.static()), Hp.Fl(m, j, Mc.F.static()), pr.store1_fl(m, o, v, j, Mc.F.static())) :
        {Nat.add(Bool.pick(Nat, _, 1n, 0n), Hp.V.stat(rest, m2)) == Nat.add(Bool.pick(Nat, Hp.Fl(m, j, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m)) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m, j, Mc.F.static()), 1n, 0n), z),
        Hp.V.stat(rest, m2), Hp.V.stat(rest, m), pr.store1_vstat(rest, m, o, v))

def pr.store1_stat_go(k: Nat, +m: Cr.Cir.Cells, +o: U32, +v: U32, +p: U32) ->
  {R.Stat.go(k, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), p) == R.Stat.go(k, m, p) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+j:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
      %Equal.sym(Bool, Hp.Fl(m2, p, Mc.F.static()), Hp.Fl(m, p, Mc.F.static()), pr.store1_fl(m, o, v, p, Mc.F.static())) :
        {Nat.add(Bool.pick(Nat, _, 1n, 0n), R.Stat.go(j, m2, U32.inc(p))) == Nat.add(Bool.pick(Nat, Hp.Fl(m, p, Mc.F.static()), 1n, 0n), R.Stat.go(j, m, U32.inc(p))) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m, p, Mc.F.static()), 1n, 0n), z),
        R.Stat.go(j, m2, U32.inc(p)), R.Stat.go(j, m, U32.inc(p)), pr.store1_stat_go(j, m, o, v, U32.inc(p)))

def pr.store1_all_static(ps: List<&2, U32>, +m: Cr.Cir.Cells, +o: U32, +v: U32) ->
  {Hp.V.all.static(ps, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))) == Hp.V.all.static(ps, m) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
      %Equal.sym(Bool, Hp.Fl(m2, j, Mc.F.static()), Hp.Fl(m, j, Mc.F.static()), pr.store1_fl(m, o, v, j, Mc.F.static())) :
        {Bool.and(_, Hp.V.all.static(rest, m2)) == Bool.and(Hp.Fl(m, j, Mc.F.static()), Hp.V.all.static(rest, m)) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(Hp.Fl(m, j, Mc.F.static()), z),
        Hp.V.all.static(rest, m2), Hp.V.all.static(rest, m), pr.store1_all_static(rest, m, o, v))

def pr.store1_st_ok(+m: Cr.Cir.Cells, +o: U32, +v: U32, +j: U32) ->
  {Hp.V.st.ok(Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), j) == Hp.V.st.ok(m, j) : Bool}:
  +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
  +es = pr.store1_fl(m, o, v, j, Mc.F.static())
  +ep = pr.store1_ptrs(m, o, v, j)
  +eas = Equal.trans(Bool, Hp.V.all.static(Hp.Ptrs(m2, j), m2), Hp.V.all.static(Hp.Ptrs(m, j), m2), Hp.V.all.static(Hp.Ptrs(m, j), m),
    Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.static(z, m2), Hp.Ptrs(m2, j), Hp.Ptrs(m, j), ep),
    pr.store1_all_static(Hp.Ptrs(m, j), m, o, v))
  +etg = pr.store1_tg(m, o, v, j)
  +efv = pr.store1_fv(m, o, v, j)
  %Equal.sym(Bool, Hp.Fl(m2, j, Mc.F.static()), Hp.Fl(m, j, Mc.F.static()), es) :
    {Bool.not(_) || (Hp.V.all.static(Hp.Ptrs(m2, j), m2) && (Bool.not(U32.is_zero(Hp.Tg(m2, j))) || Bool.not(U32.is_zero(Hp.Fv(m2, j))))) ==
      Bool.not(Hp.Fl(m, j, Mc.F.static())) || (Hp.V.all.static(Hp.Ptrs(m, j), m) && (Bool.not(U32.is_zero(Hp.Tg(m, j))) || Bool.not(U32.is_zero(Hp.Fv(m, j))))) : Bool}
  %Equal.sym(Bool, Hp.V.all.static(Hp.Ptrs(m2, j), m2), Hp.V.all.static(Hp.Ptrs(m, j), m), eas) :
    {Bool.not(Hp.Fl(m, j, Mc.F.static())) || (_ && (Bool.not(U32.is_zero(Hp.Tg(m2, j))) || Bool.not(U32.is_zero(Hp.Fv(m2, j))))) ==
      Bool.not(Hp.Fl(m, j, Mc.F.static())) || (Hp.V.all.static(Hp.Ptrs(m, j), m) && (Bool.not(U32.is_zero(Hp.Tg(m, j))) || Bool.not(U32.is_zero(Hp.Fv(m, j))))) : Bool}
  %Equal.sym(U32, Hp.Tg(m2, j), Hp.Tg(m, j), etg) :
    {Bool.not(Hp.Fl(m, j, Mc.F.static())) || (Hp.V.all.static(Hp.Ptrs(m, j), m) && (Bool.not(U32.is_zero(_)) || Bool.not(U32.is_zero(Hp.Fv(m2, j))))) ==
      Bool.not(Hp.Fl(m, j, Mc.F.static())) || (Hp.V.all.static(Hp.Ptrs(m, j), m) && (Bool.not(U32.is_zero(Hp.Tg(m, j))) || Bool.not(U32.is_zero(Hp.Fv(m, j))))) : Bool}
  Equal.cong(U32, Bool, z => Bool.not(Hp.Fl(m, j, Mc.F.static())) || (Hp.V.all.static(Hp.Ptrs(m, j), m) && (Bool.not(U32.is_zero(Hp.Tg(m, j))) || Bool.not(U32.is_zero(z)))),
    Hp.Fv(m2, j), Hp.Fv(m, j), efv)

def pr.store1_cov_go(cs: List<&2, U32>, +m: Cr.Cir.Cells, +o: U32, +v: U32, +hs: List<&2, U32>) ->
  {Hp.Cov.go(cs, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), hs) == Hp.Cov.go(cs, m, hs) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
      %Equal.sym(Bool, Hp.Fl(m2, j, Mc.F.build()), Hp.Fl(m, j, Mc.F.build()), pr.store1_fl(m, o, v, j, Mc.F.build())) :
        {(Bool.not(_) && (Hp.Fl(m2, j, Mc.F.static()) || K.Mem(hs, j)) && Hp.V.st.ok(m2, j)) && Hp.Cov.go(rest, m2, hs) ==
          (Bool.not(Hp.Fl(m, j, Mc.F.build())) && (Hp.Fl(m, j, Mc.F.static()) || K.Mem(hs, j)) && Hp.V.st.ok(m, j)) && Hp.Cov.go(rest, m, hs) : Bool}
      %Equal.sym(Bool, Hp.Fl(m2, j, Mc.F.static()), Hp.Fl(m, j, Mc.F.static()), pr.store1_fl(m, o, v, j, Mc.F.static())) :
        {(Bool.not(Hp.Fl(m, j, Mc.F.build())) && (_ || K.Mem(hs, j)) && Hp.V.st.ok(m2, j)) && Hp.Cov.go(rest, m2, hs) ==
          (Bool.not(Hp.Fl(m, j, Mc.F.build())) && (Hp.Fl(m, j, Mc.F.static()) || K.Mem(hs, j)) && Hp.V.st.ok(m, j)) && Hp.Cov.go(rest, m, hs) : Bool}
      %Equal.sym(Bool, Hp.V.st.ok(m2, j), Hp.V.st.ok(m, j), pr.store1_st_ok(m, o, v, j)) :
        {(Bool.not(Hp.Fl(m, j, Mc.F.build())) && (Hp.Fl(m, j, Mc.F.static()) || K.Mem(hs, j)) && _) && Hp.Cov.go(rest, m2, hs) ==
          (Bool.not(Hp.Fl(m, j, Mc.F.build())) && (Hp.Fl(m, j, Mc.F.static()) || K.Mem(hs, j)) && Hp.V.st.ok(m, j)) && Hp.Cov.go(rest, m, hs) : Bool}
      Equal.cong(Bool, Bool, z => (Bool.not(Hp.Fl(m, j, Mc.F.build())) && (Hp.Fl(m, j, Mc.F.static()) || K.Mem(hs, j)) && Hp.V.st.ok(m, j)) && z,
        Hp.Cov.go(rest, m2, hs), Hp.Cov.go(rest, m, hs), pr.store1_cov_go(rest, m, o, v, hs))

def pr.store1_held_at(+x: Hp.Cx, +st: Cr.Cir.State, +o: U32, +v: U32, +q: U32, +d: Nat, +t: Bk.Term) ->
  {Hp.V.held.at(x, Lg.St.store(st, 1n, o, v), q, d, t) == Hp.V.held.at(x, st, q, d, t) : Bool}:
  +st2 = Lg.St.store(st, 1n, o, v)
  +m = Lg.St.cells(st)
  +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
  +g = U32.to_nat(Lg.St.next(st))
  +hag = Equal.trans(Bool, Hp.Agree(Hp.V.cells(g, m, q), m, Lg.St.cells(st2)),
    Hp.Agree(Hp.V.cells(g, m, q), m, m2), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(Hp.V.cells(g, m, q), m, z), Lg.St.cells(st2), m2, pr.st_store_cells(st, 1n, o, v)),
    Hp.agree.store1(Hp.V.cells(g, m, q), m, o, v))
  +etm = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.at(x, st2, q, d), Hp.V.tm(g, x, Lg.St.cells(st2), q, d), Hp.V.at(x, st, q, d),
    Equal.cong(U32, Maybe<&2, Bk.Term>, z => Hp.V.tm(U32.to_nat(z), x, Lg.St.cells(st2), q, d), Lg.St.next(st2), Lg.St.next(st), pr.st_store_next(st, 1n, o, v)),
    Hp.view.frame(g, x, m, Lg.St.cells(st2), q, d, hag))
  +erc = Equal.trans(Bool, Hp.V.rc(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), q, d), Hp.V.rc(g, Lg.St.cells(st2), q, d), Hp.V.rc(g, m, q, d),
    Equal.cong(U32, Bool, z => Hp.V.rc(U32.to_nat(z), Lg.St.cells(st2), q, d), Lg.St.next(st2), Lg.St.next(st), pr.st_store_next(st, 1n, o, v)),
    Hp.view.rc_frame(g, m, Lg.St.cells(st2), q, d, hag))
  %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.at(x, st2, q, d), Hp.V.at(x, st, q, d), etm) :
    {Hp.V.is(_, t) && Hp.V.rc(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), q, d) == Hp.V.is(Hp.V.at(x, st, q, d), t) && Hp.V.rc(g, m, q, d) : Bool}
  Equal.cong(Bool, Bool, z => Hp.V.is(Hp.V.at(x, st, q, d), t) && z,
    Hp.V.rc(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), q, d), Hp.V.rc(g, m, q, d), erc)

def pr.store1_vcells(+st: Cr.Cir.State, +o: U32, +v: U32, +q: U32) ->
  {Hp.V.cells(U32.to_nat(Lg.St.next(Lg.St.store(st, 1n, o, v))), Lg.St.cells(Lg.St.store(st, 1n, o, v)), q) ==
   Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), q) : List<&2, U32>}:
  +st2 = Lg.St.store(st, 1n, o, v)
  +m = Lg.St.cells(st)
  +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
  +g = U32.to_nat(Lg.St.next(st))
  +hag = Equal.trans(Bool, Hp.Agree(Hp.V.cells(g, m, q), m, Lg.St.cells(st2)),
    Hp.Agree(Hp.V.cells(g, m, q), m, m2), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(Hp.V.cells(g, m, q), m, z), Lg.St.cells(st2), m2, pr.st_store_cells(st, 1n, o, v)),
    Hp.agree.store1(Hp.V.cells(g, m, q), m, o, v))
  Equal.trans(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), q),
    Hp.V.cells(g, Lg.St.cells(st2), q), Hp.V.cells(g, m, q),
    Equal.cong(U32, List<&2, U32>, z => Hp.V.cells(U32.to_nat(z), Lg.St.cells(st2), q), Lg.St.next(st2), Lg.St.next(st), pr.st_store_next(st, 1n, o, v)),
    pr.vcells_frame(g, m, Lg.St.cells(st2), q, hag))

def pr.store1_vcells_ptrs(ps: List<&2, U32>, +st: Cr.Cir.State, +o: U32, +v: U32) ->
  {Hp.V.cells.ptrs(ps, Lg.St.store(st, 1n, o, v)) == Hp.V.cells.ptrs(ps, st) : List<&2, U32>}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +st2 = Lg.St.store(st, 1n, o, v)
      %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), p),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), pr.store1_vcells(st, o, v, p)) :
        {List.append(&2, U32, _, Hp.V.cells.ptrs(rest, st2)) ==
          List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), Hp.V.cells.ptrs(rest, st)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), z),
        Hp.V.cells.ptrs(rest, st2), Hp.V.cells.ptrs(rest, st), pr.store1_vcells_ptrs(rest, st, o, v))

def pr.store1_rts(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st: Cr.Cir.State, +o: U32, +v: U32) ->
  {Hp.Rts(rs, x, Lg.St.store(st, 1n, o, v)) == Hp.Rts(rs, x, st) : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+q, +d, +t}, +rest}:
      +st2 = Lg.St.store(st, 1n, o, v)
      +m = Lg.St.cells(st)
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
      +eown = Equal.cong(U32, Bool, z => U32.is_le(Hp.Cx.fi(x), q) && U32.is_lt(q, z), Lg.St.next(st2), Lg.St.next(st), pr.st_store_next(st, 1n, o, v))
      +eimg = Equal.trans(Bool, Hp.V.img(x, Lg.St.cells(st2), q), Hp.V.img(x, m2, q), Hp.V.img(x, m, q),
        Equal.cong(Cr.Cir.Cells, Bool, z => Hp.V.img(x, z, q), Lg.St.cells(st2), m2, pr.st_store_cells(st, 1n, o, v)),
        pr.store1_img(x, m, o, v, q))
      +eic = pr.st_is_cell_store(st, 1n, o, v, q)
      +eha = pr.store1_held_at(x, st, o, v, q, d, t)
      %Equal.sym(Bool, Hp.V.own(x, st2, q), Hp.V.own(x, st, q), eown) :
        {((_ || Hp.V.img(x, Lg.St.cells(st2), q)) && Lg.St.is_cell(st2, q) && Hp.V.held.at(x, st2, q, d, t)) && Hp.Rts(rest, x, st2) ==
          ((Hp.V.own(x, st, q) || Hp.V.img(x, m, q)) && Lg.St.is_cell(st, q) && Hp.V.held.at(x, st, q, d, t)) && Hp.Rts(rest, x, st) : Bool}
      %Equal.sym(Bool, Hp.V.img(x, Lg.St.cells(st2), q), Hp.V.img(x, m, q), eimg) :
        {((Hp.V.own(x, st, q) || _) && Lg.St.is_cell(st2, q) && Hp.V.held.at(x, st2, q, d, t)) && Hp.Rts(rest, x, st2) ==
          ((Hp.V.own(x, st, q) || Hp.V.img(x, m, q)) && Lg.St.is_cell(st, q) && Hp.V.held.at(x, st, q, d, t)) && Hp.Rts(rest, x, st) : Bool}
      %Equal.sym(Bool, Lg.St.is_cell(st2, q), Lg.St.is_cell(st, q), eic) :
        {((Hp.V.own(x, st, q) || Hp.V.img(x, m, q)) && _ && Hp.V.held.at(x, st2, q, d, t)) && Hp.Rts(rest, x, st2) ==
          ((Hp.V.own(x, st, q) || Hp.V.img(x, m, q)) && Lg.St.is_cell(st, q) && Hp.V.held.at(x, st, q, d, t)) && Hp.Rts(rest, x, st) : Bool}
      %Equal.sym(Bool, Hp.V.held.at(x, st2, q, d, t), Hp.V.held.at(x, st, q, d, t), eha) :
        {((Hp.V.own(x, st, q) || Hp.V.img(x, m, q)) && Lg.St.is_cell(st, q) && _) && Hp.Rts(rest, x, st2) ==
          ((Hp.V.own(x, st, q) || Hp.V.img(x, m, q)) && Lg.St.is_cell(st, q) && Hp.V.held.at(x, st, q, d, t)) && Hp.Rts(rest, x, st) : Bool}
      Equal.cong(Bool, Bool, z => ((Hp.V.own(x, st, q) || Hp.V.img(x, m, q)) && Lg.St.is_cell(st, q) && Hp.V.held.at(x, st, q, d, t)) && z,
        Hp.Rts(rest, x, st2), Hp.Rts(rest, x, st), pr.store1_rts(rest, x, st, o, v))

def pr.store1_rts_cells(rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +o: U32, +v: U32) ->
  {Hp.Rts.cells(rs, Lg.St.store(st, 1n, o, v)) == Hp.Rts.cells(rs, st) : List<&2, U32>}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+q, _, _}, +rest}:
      +st2 = Lg.St.store(st, 1n, o, v)
      %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), q),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), q), pr.store1_vcells(st, o, v, q)) :
        {List.append(&2, U32, _, Hp.Rts.cells(rest, st2)) ==
          List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), q), Hp.Rts.cells(rest, st)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), q), z),
        Hp.Rts.cells(rest, st2), Hp.Rts.cells(rest, st), pr.store1_rts_cells(rest, st, o, v))

def pr.store1_frame_b(k: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +o: U32, +v: U32, +j: U32, +b: Bk.Term) ->
  {Hp.V.frame.b(k, x, Lg.St.store(st, 1n, o, v), j, b) == Hp.V.frame.b(k, x, st, j, b) : Bool}:
  match k:
    case A.FK.rwt{}:
      pr.store1_held_at(x, st, o, v, j, 0n, b)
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

def pr.store1_vframe(+x: Hp.Cx, +st: Cr.Cir.State, +o: U32, +v: U32, +j: U32, fr: A.AF) ->
  {Hp.V.frame(x, Lg.St.store(st, 1n, o, v), j, fr) == Hp.V.frame(x, st, j, fr) : Bool}:
  match fr:
    case A.AF{+kind, +q, +k, +a, +b}:
      +st2 = Lg.St.store(st, 1n, o, v)
      +m = Lg.St.cells(st)
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
      +ec = pr.st_store_cells(st, 1n, o, v)
      +es = Equal.trans(Bool, Hp.Fl(Lg.St.cells(st2), j, Mc.F.static()), Hp.Fl(m2, j, Mc.F.static()), Hp.Fl(m, j, Mc.F.static()),
        Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Fl(z, j, Mc.F.static()), Lg.St.cells(st2), m2, ec), pr.store1_fl(m, o, v, j, Mc.F.static()))
      +et = Equal.trans(U32, Hp.Tg(Lg.St.cells(st2), j), Hp.Tg(m2, j), Hp.Tg(m, j),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Tg(z, j), Lg.St.cells(st2), m2, ec), pr.store1_tg(m, o, v, j))
      +eq = Equal.trans(U32, Hp.Qn(Lg.St.cells(st2), j), Hp.Qn(m2, j), Hp.Qn(m, j),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Qn(z, j), Lg.St.cells(st2), m2, ec), pr.store1_qn(m, o, v, j))
      +ek = Equal.trans(Bool, Hp.Fl(Lg.St.cells(st2), j, Mc.F.known()), Hp.Fl(m2, j, Mc.F.known()), Hp.Fl(m, j, Mc.F.known()),
        Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Fl(z, j, Mc.F.known()), Lg.St.cells(st2), m2, ec), pr.store1_fl(m, o, v, j, Mc.F.known()))
      +e2 = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(st2), j), Hp.Fd(2n, m2, j), Hp.Fd(2n, m, j),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, j), Lg.St.cells(st2), m2, ec), pr.store1_fd_ne(m, o, v, 2n, j, {==}))
      +e3 = Equal.trans(U32, Hp.Fd(3n, Lg.St.cells(st2), j), Hp.Fd(3n, m2, j), Hp.Fd(3n, m, j),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(3n, z, j), Lg.St.cells(st2), m2, ec), pr.store1_fd_ne(m, o, v, 3n, j, {==}))
      +eha = Equal.trans(Bool, Hp.V.held.at(x, st2, Hp.Fd(2n, Lg.St.cells(st2), j), Hp.V.FK.depth(kind), a),
        Hp.V.held.at(x, st2, Hp.Fd(2n, m, j), Hp.V.FK.depth(kind), a), Hp.V.held.at(x, st, Hp.Fd(2n, m, j), Hp.V.FK.depth(kind), a),
        Equal.cong(U32, Bool, z => Hp.V.held.at(x, st2, z, Hp.V.FK.depth(kind), a), Hp.Fd(2n, Lg.St.cells(st2), j), Hp.Fd(2n, m, j), e2),
        pr.store1_held_at(x, st, o, v, Hp.Fd(2n, m, j), Hp.V.FK.depth(kind), a))
      +ehb = Equal.trans(Bool, Hp.V.frame.b(kind, x, st2, Hp.Fd(3n, Lg.St.cells(st2), j), b),
        Hp.V.frame.b(kind, x, st2, Hp.Fd(3n, m, j), b), Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, j), b),
        Equal.cong(U32, Bool, z => Hp.V.frame.b(kind, x, st2, z, b), Hp.Fd(3n, Lg.St.cells(st2), j), Hp.Fd(3n, m, j), e3),
        pr.store1_frame_b(kind, x, st, o, v, Hp.Fd(3n, m, j), b))
      %Equal.sym(Bool, Hp.Fl(Lg.St.cells(st2), j, Mc.F.static()), Hp.Fl(m, j, Mc.F.static()), es) :
        {Bool.not(_) && U32.is_eq(Hp.Tg(Lg.St.cells(st2), j), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(Lg.St.cells(st2), j), Mc.Img.quan(q)) &&
          Hp.V.beq(Hp.Fl(Lg.St.cells(st2), j, Mc.F.known()), k) && Hp.V.held.at(x, st2, Hp.Fd(2n, Lg.St.cells(st2), j), Hp.V.FK.depth(kind), a) &&
          Hp.V.frame.b(kind, x, st2, Hp.Fd(3n, Lg.St.cells(st2), j), b) ==
          Bool.not(Hp.Fl(m, j, Mc.F.static())) && U32.is_eq(Hp.Tg(m, j), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(q)) &&
          Hp.V.beq(Hp.Fl(m, j, Mc.F.known()), k) && Hp.V.held.at(x, st, Hp.Fd(2n, m, j), Hp.V.FK.depth(kind), a) &&
          Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, j), b) : Bool}
      %Equal.sym(U32, Hp.Tg(Lg.St.cells(st2), j), Hp.Tg(m, j), et) :
        {Bool.not(Hp.Fl(m, j, Mc.F.static())) && U32.is_eq(_, A.FK.tag(kind)) && U32.is_eq(Hp.Qn(Lg.St.cells(st2), j), Mc.Img.quan(q)) &&
          Hp.V.beq(Hp.Fl(Lg.St.cells(st2), j, Mc.F.known()), k) && Hp.V.held.at(x, st2, Hp.Fd(2n, Lg.St.cells(st2), j), Hp.V.FK.depth(kind), a) &&
          Hp.V.frame.b(kind, x, st2, Hp.Fd(3n, Lg.St.cells(st2), j), b) ==
          Bool.not(Hp.Fl(m, j, Mc.F.static())) && U32.is_eq(Hp.Tg(m, j), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(q)) &&
          Hp.V.beq(Hp.Fl(m, j, Mc.F.known()), k) && Hp.V.held.at(x, st, Hp.Fd(2n, m, j), Hp.V.FK.depth(kind), a) &&
          Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, j), b) : Bool}
      %Equal.sym(U32, Hp.Qn(Lg.St.cells(st2), j), Hp.Qn(m, j), eq) :
        {Bool.not(Hp.Fl(m, j, Mc.F.static())) && U32.is_eq(Hp.Tg(m, j), A.FK.tag(kind)) && U32.is_eq(_, Mc.Img.quan(q)) &&
          Hp.V.beq(Hp.Fl(Lg.St.cells(st2), j, Mc.F.known()), k) && Hp.V.held.at(x, st2, Hp.Fd(2n, Lg.St.cells(st2), j), Hp.V.FK.depth(kind), a) &&
          Hp.V.frame.b(kind, x, st2, Hp.Fd(3n, Lg.St.cells(st2), j), b) ==
          Bool.not(Hp.Fl(m, j, Mc.F.static())) && U32.is_eq(Hp.Tg(m, j), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(q)) &&
          Hp.V.beq(Hp.Fl(m, j, Mc.F.known()), k) && Hp.V.held.at(x, st, Hp.Fd(2n, m, j), Hp.V.FK.depth(kind), a) &&
          Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, j), b) : Bool}
      %Equal.sym(Bool, Hp.Fl(Lg.St.cells(st2), j, Mc.F.known()), Hp.Fl(m, j, Mc.F.known()), ek) :
        {Bool.not(Hp.Fl(m, j, Mc.F.static())) && U32.is_eq(Hp.Tg(m, j), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(q)) &&
          Hp.V.beq(_, k) && Hp.V.held.at(x, st2, Hp.Fd(2n, Lg.St.cells(st2), j), Hp.V.FK.depth(kind), a) &&
          Hp.V.frame.b(kind, x, st2, Hp.Fd(3n, Lg.St.cells(st2), j), b) ==
          Bool.not(Hp.Fl(m, j, Mc.F.static())) && U32.is_eq(Hp.Tg(m, j), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(q)) &&
          Hp.V.beq(Hp.Fl(m, j, Mc.F.known()), k) && Hp.V.held.at(x, st, Hp.Fd(2n, m, j), Hp.V.FK.depth(kind), a) &&
          Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, j), b) : Bool}
      %Equal.sym(Bool, Hp.V.held.at(x, st2, Hp.Fd(2n, Lg.St.cells(st2), j), Hp.V.FK.depth(kind), a),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, j), Hp.V.FK.depth(kind), a), eha) :
        {Bool.not(Hp.Fl(m, j, Mc.F.static())) && U32.is_eq(Hp.Tg(m, j), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(q)) &&
          Hp.V.beq(Hp.Fl(m, j, Mc.F.known()), k) && _ && Hp.V.frame.b(kind, x, st2, Hp.Fd(3n, Lg.St.cells(st2), j), b) ==
          Bool.not(Hp.Fl(m, j, Mc.F.static())) && U32.is_eq(Hp.Tg(m, j), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(q)) &&
          Hp.V.beq(Hp.Fl(m, j, Mc.F.known()), k) && Hp.V.held.at(x, st, Hp.Fd(2n, m, j), Hp.V.FK.depth(kind), a) &&
          Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, j), b) : Bool}
      Equal.cong(Bool, Bool, z => Bool.not(Hp.Fl(m, j, Mc.F.static())) && U32.is_eq(Hp.Tg(m, j), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, j, Mc.F.known()), k) &&
        Hp.V.held.at(x, st, Hp.Fd(2n, m, j), Hp.V.FK.depth(kind), a) && z,
        Hp.V.frame.b(kind, x, st2, Hp.Fd(3n, Lg.St.cells(st2), j), b), Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, j), b), ehb)

def pr.store1_frs_ne(+x: Hp.Cx, +st: Cr.Cir.State, +o: U32, +j: U32, fr: A.AF,
  +hlt: {U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 25) == True{} : Bool},
  +hvf: {Hp.V.frame(x, st, j, fr) == True{} : Bool}) -> {U32.is_eq(o, j) == False{} : Bool}:
  +m = Lg.St.cells(st)
  pr.vframe_elim(x, st, j, fr, {U32.is_eq(o, j) == False{} : Bool}, hvf,
    kind => q => k => a => b => efr => hns => htg => ha => hb =>
      K.bool.case(U32.is_eq(o, j), {U32.is_eq(o, j) == False{} : Bool},
        heq => K.bool.tf2({U32.is_eq(o, j) == False{} : Bool}, U32.is_lt(A.FK.tag(kind), 25),
          Equal.trans(Bool, U32.is_lt(A.FK.tag(kind), 25), U32.is_lt(Hp.Tg(m, o), 25), True{},
            Equal.cong(U32, Bool, z => U32.is_lt(z, 25), A.FK.tag(kind), Hp.Tg(m, o),
              Equal.sym(U32, Hp.Tg(m, o), A.FK.tag(kind),
                Equal.trans(U32, Hp.Tg(m, o), Hp.Tg(m, j), A.FK.tag(kind),
                  Equal.cong(U32, U32, z => Hp.Tg(m, z), o, j, pr.u32_eq_ok(o, j, heq)), htg))), hlt),
          pr.fk_not_lt25(kind)),
        hf => hf))

def pr.store1_frs_go(fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +o: U32, +v: U32, +j: U32,
  +hlt: {U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 25) == True{} : Bool},
  +hfg: {Hp.Frs.go(fs, x, st, j) == True{} : Bool}) ->
  {Hp.Frs.go(fs, x, Lg.St.store(st, 1n, o, v), j) == True{} : Bool}:
  match fs:
    case Nil{}:
      hfg
    case Con{+fr, +rest}:
      +st2 = Lg.St.store(st, 1n, o, v)
      +m = Lg.St.cells(st)
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
      +h1 = K.bool.and_l(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Hp.V.frame(x, st, j, fr), Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, j)), hfg)
      +hr = K.bool.and_r(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Hp.V.frame(x, st, j, fr), Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, j)), hfg)
      +hown = K.bool.and_l(Hp.V.own(x, st, j), Lg.St.is_cell(st, j), K.bool.and_l(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j), Hp.V.frame(x, st, j, fr), h1))
      +hic = K.bool.and_r(Hp.V.own(x, st, j), Lg.St.is_cell(st, j), K.bool.and_l(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j), Hp.V.frame(x, st, j, fr), h1))
      +hvf = K.bool.and_r(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j), Hp.V.frame(x, st, j, fr), h1)
      +hne = pr.store1_frs_ne(x, st, o, j, fr, hlt, hvf)
      +ef1 = Equal.trans(U32, Hp.Fd(1n, Lg.St.cells(st2), j), Hp.Fd(1n, m2, j), Hp.Fd(1n, m, j),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(1n, z, j), Lg.St.cells(st2), m2, pr.st_store_cells(st, 1n, o, v)),
        pr.store1_fd1_ne(m, o, v, j, hne))
      +hown2 = Equal.trans(Bool, Hp.V.own(x, st2, j), Hp.V.own(x, st, j), True{},
        Equal.cong(U32, Bool, z => U32.is_le(Hp.Cx.fi(x), j) && U32.is_lt(j, z), Lg.St.next(st2), Lg.St.next(st), pr.st_store_next(st, 1n, o, v)), hown)
      +hic2 = Equal.trans(Bool, Lg.St.is_cell(st2, j), Lg.St.is_cell(st, j), True{}, pr.st_is_cell_store(st, 1n, o, v, j), hic)
      +hvf2 = Equal.trans(Bool, Hp.V.frame(x, st2, j, fr), Hp.V.frame(x, st, j, fr), True{}, pr.store1_vframe(x, st, o, v, j, fr), hvf)
      +hr2 = Equal.trans(Bool, Hp.Frs.go(rest, x, st2, Hp.Fd(1n, Lg.St.cells(st2), j)), Hp.Frs.go(rest, x, st2, Hp.Fd(1n, m, j)), True{},
        Equal.cong(U32, Bool, z => Hp.Frs.go(rest, x, st2, z), Hp.Fd(1n, Lg.St.cells(st2), j), Hp.Fd(1n, m, j), ef1),
        pr.store1_frs_go(rest, x, st, o, v, Hp.Fd(1n, m, j), hlt, hr))
      K.bool.and_i(Hp.V.own(x, st2, j) && Lg.St.is_cell(st2, j) && Hp.V.frame(x, st2, j, fr),
        Hp.Frs.go(rest, x, st2, Hp.Fd(1n, Lg.St.cells(st2), j)),
        K.bool.and_i(Hp.V.own(x, st2, j) && Lg.St.is_cell(st2, j), Hp.V.frame(x, st2, j, fr),
          K.bool.and_i(Hp.V.own(x, st2, j), Lg.St.is_cell(st2, j), hown2, hic2), hvf2), hr2)

def pr.store1_frs_nodes(fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +o: U32, +v: U32, +j: U32,
  +hlt: {U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 25) == True{} : Bool},
  +hfg: {Hp.Frs.go(fs, x, st, j) == True{} : Bool}) ->
  {Hp.Frs.nodes(fs, Lg.St.cells(Lg.St.store(st, 1n, o, v)), j) == Hp.Frs.nodes(fs, Lg.St.cells(st), j) : List<&2, U32>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+fr, +rest}:
      +st2 = Lg.St.store(st, 1n, o, v)
      +m = Lg.St.cells(st)
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
      +h1 = K.bool.and_l(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Hp.V.frame(x, st, j, fr), Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, j)), hfg)
      +hr = K.bool.and_r(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Hp.V.frame(x, st, j, fr), Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, j)), hfg)
      +hvf = K.bool.and_r(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j), Hp.V.frame(x, st, j, fr), h1)
      +hne = pr.store1_frs_ne(x, st, o, j, fr, hlt, hvf)
      +ef1 = Equal.trans(U32, Hp.Fd(1n, Lg.St.cells(st2), j), Hp.Fd(1n, m2, j), Hp.Fd(1n, m, j),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(1n, z, j), Lg.St.cells(st2), m2, pr.st_store_cells(st, 1n, o, v)),
        pr.store1_fd1_ne(m, o, v, j, hne))
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{j, z},
        Hp.Frs.nodes(rest, Lg.St.cells(st2), Hp.Fd(1n, Lg.St.cells(st2), j)),
        Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, j)),
        Equal.trans(List<&2, U32>, Hp.Frs.nodes(rest, Lg.St.cells(st2), Hp.Fd(1n, Lg.St.cells(st2), j)),
          Hp.Frs.nodes(rest, Lg.St.cells(st2), Hp.Fd(1n, m, j)), Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, j)),
          Equal.cong(U32, List<&2, U32>, z => Hp.Frs.nodes(rest, Lg.St.cells(st2), z), Hp.Fd(1n, Lg.St.cells(st2), j), Hp.Fd(1n, m, j), ef1),
          pr.store1_frs_nodes(rest, x, st, o, v, Hp.Fd(1n, m, j), hlt, hr)))

def pr.store1_frs_cells(fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +o: U32, +v: U32, +j: U32,
  +hlt: {U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 25) == True{} : Bool},
  +hfg: {Hp.Frs.go(fs, x, st, j) == True{} : Bool}) ->
  {Hp.Frs.cells(fs, Lg.St.store(st, 1n, o, v), j) == Hp.Frs.cells(fs, st, j) : List<&2, U32>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+fr, +rest}:
      +st2 = Lg.St.store(st, 1n, o, v)
      +m = Lg.St.cells(st)
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
      +h1 = K.bool.and_l(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Hp.V.frame(x, st, j, fr), Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, j)), hfg)
      +hr = K.bool.and_r(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Hp.V.frame(x, st, j, fr), Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, j)), hfg)
      +hvf = K.bool.and_r(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j), Hp.V.frame(x, st, j, fr), h1)
      +hne = pr.store1_frs_ne(x, st, o, j, fr, hlt, hvf)
      +ef1 = Equal.trans(U32, Hp.Fd(1n, Lg.St.cells(st2), j), Hp.Fd(1n, m2, j), Hp.Fd(1n, m, j),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(1n, z, j), Lg.St.cells(st2), m2, pr.st_store_cells(st, 1n, o, v)),
        pr.store1_fd1_ne(m, o, v, j, hne))
      +ep = Equal.trans(List<&2, U32>, Hp.Ptrs(Lg.St.cells(st2), j), Hp.Ptrs(m2, j), Hp.Ptrs(m, j),
        Equal.cong(Cr.Cir.Cells, List<&2, U32>, z => Hp.Ptrs(z, j), Lg.St.cells(st2), m2, pr.st_store_cells(st, 1n, o, v)),
        pr.store1_ptrs(m, o, v, j))
      +evp = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st2), j), st2),
        Hp.V.cells.ptrs(Hp.Ptrs(m, j), st2), Hp.V.cells.ptrs(Hp.Ptrs(m, j), st),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st2), Hp.Ptrs(Lg.St.cells(st2), j), Hp.Ptrs(m, j), ep),
        pr.store1_vcells_ptrs(Hp.Ptrs(m, j), st, o, v))
      +er = Equal.trans(List<&2, U32>, Hp.Frs.cells(rest, st2, Hp.Fd(1n, Lg.St.cells(st2), j)),
        Hp.Frs.cells(rest, st2, Hp.Fd(1n, m, j)), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, j)),
        Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(rest, st2, z), Hp.Fd(1n, Lg.St.cells(st2), j), Hp.Fd(1n, m, j), ef1),
        pr.store1_frs_cells(rest, x, st, o, v, Hp.Fd(1n, m, j), hlt, hr))
      %Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st2), j), st2), Hp.V.cells.ptrs(Hp.Ptrs(m, j), st), evp) :
        {Con{j, List.append(&2, U32, _, Hp.Frs.cells(rest, st2, Hp.Fd(1n, Lg.St.cells(st2), j)))} ==
          Con{j, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, j), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, j)))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{j, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, j), st), z)},
        Hp.Frs.cells(rest, st2, Hp.Fd(1n, Lg.St.cells(st2), j)), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, j)), er)

def pr.store1_arg_ne(+m: Cr.Cir.Cells, +o: U32, +j: U32,
  +hlt: {U32.is_lt(Hp.Tg(m, o), 25) == True{} : Bool},
  +htg: {U32.is_eq(Hp.Tg(m, j), Mc.K.arg()) == True{} : Bool}) -> {U32.is_eq(o, j) == False{} : Bool}:
  +etg = pr.u32_eq_ok(Hp.Tg(m, j), Mc.K.arg(), htg)
  K.bool.case(U32.is_eq(o, j), {U32.is_eq(o, j) == False{} : Bool},
    heq => K.bool.tf({U32.is_eq(o, j) == False{} : Bool},
      Equal.trans(Bool, True{}, U32.is_lt(Hp.Tg(m, o), 25), False{},
        Equal.sym(Bool, U32.is_lt(Hp.Tg(m, o), 25), True{}, hlt),
        Equal.cong(U32, Bool, z => U32.is_lt(z, 25), Hp.Tg(m, o), Mc.K.arg(),
          Equal.trans(U32, Hp.Tg(m, o), Hp.Tg(m, j), Mc.K.arg(),
            Equal.cong(U32, U32, z => Hp.Tg(m, z), o, j, pr.u32_eq_ok(o, j, heq)), etg)))),
    hf => hf)

def pr.store1_chs_go(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +o: U32, +v: U32, +j: U32,
  +hlt: {U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 25) == True{} : Bool},
  +hch: {Hp.Chs.go(as, x, st, j) == True{} : Bool}) ->
  {Hp.Chs.go(as, x, Lg.St.store(st, 1n, o, v), j) == True{} : Bool}:
  match as:
    case Nil{}:
      hch
    case Con{+ag, +rest}:
      +st2 = Lg.St.store(st, 1n, o, v)
      +m = Lg.St.cells(st)
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
      +ec = pr.st_store_cells(st, 1n, o, v)
      +h7 = K.bool.and_l(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Bool.not(Hp.Fl(m, j, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, j), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, j, Mc.F.known()), Hp.V.ag.k(ag)) && Hp.V.held.at(x, st, Hp.Fd(2n, m, j), 0n, Hp.V.ag.t(ag)),
        Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, j)), hch)
      +hr = K.bool.and_r(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Bool.not(Hp.Fl(m, j, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, j), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, j, Mc.F.known()), Hp.V.ag.k(ag)) && Hp.V.held.at(x, st, Hp.Fd(2n, m, j), 0n, Hp.V.ag.t(ag)),
        Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, j)), hch)
      +h6 = K.bool.and_l(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Bool.not(Hp.Fl(m, j, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, j), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, j, Mc.F.known()), Hp.V.ag.k(ag)), Hp.V.held.at(x, st, Hp.Fd(2n, m, j), 0n, Hp.V.ag.t(ag)), h7)
      +hha = K.bool.and_r(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Bool.not(Hp.Fl(m, j, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, j), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, j, Mc.F.known()), Hp.V.ag.k(ag)), Hp.V.held.at(x, st, Hp.Fd(2n, m, j), 0n, Hp.V.ag.t(ag)), h7)
      +h5 = K.bool.and_l(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Bool.not(Hp.Fl(m, j, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, j), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(Hp.V.ag.q(ag))),
        Hp.V.beq(Hp.Fl(m, j, Mc.F.known()), Hp.V.ag.k(ag)), h6)
      +hkn = K.bool.and_r(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Bool.not(Hp.Fl(m, j, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, j), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(Hp.V.ag.q(ag))),
        Hp.V.beq(Hp.Fl(m, j, Mc.F.known()), Hp.V.ag.k(ag)), h6)
      +h4 = K.bool.and_l(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Bool.not(Hp.Fl(m, j, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, j), Mc.K.arg()), U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(Hp.V.ag.q(ag))), h5)
      +hqn = K.bool.and_r(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Bool.not(Hp.Fl(m, j, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, j), Mc.K.arg()), U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(Hp.V.ag.q(ag))), h5)
      +h3 = K.bool.and_l(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Bool.not(Hp.Fl(m, j, Mc.F.static())), U32.is_eq(Hp.Tg(m, j), Mc.K.arg()), h4)
      +htg = K.bool.and_r(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Bool.not(Hp.Fl(m, j, Mc.F.static())), U32.is_eq(Hp.Tg(m, j), Mc.K.arg()), h4)
      +h2 = K.bool.and_l(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j), Bool.not(Hp.Fl(m, j, Mc.F.static())), h3)
      +hns = K.bool.and_r(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j), Bool.not(Hp.Fl(m, j, Mc.F.static())), h3)
      +hown = K.bool.and_l(Hp.V.own(x, st, j), Lg.St.is_cell(st, j), h2)
      +hic = K.bool.and_r(Hp.V.own(x, st, j), Lg.St.is_cell(st, j), h2)
      +hne = pr.store1_arg_ne(m, o, j, hlt, htg)
      +ef1 = Equal.trans(U32, Hp.Fd(1n, Lg.St.cells(st2), j), Hp.Fd(1n, m2, j), Hp.Fd(1n, m, j),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(1n, z, j), Lg.St.cells(st2), m2, ec), pr.store1_fd1_ne(m, o, v, j, hne))
      +ef2 = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(st2), j), Hp.Fd(2n, m2, j), Hp.Fd(2n, m, j),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, j), Lg.St.cells(st2), m2, ec), pr.store1_fd_ne(m, o, v, 2n, j, {==}))
      +hown2 = Equal.trans(Bool, Hp.V.own(x, st2, j), Hp.V.own(x, st, j), True{},
        Equal.cong(U32, Bool, z => U32.is_le(Hp.Cx.fi(x), j) && U32.is_lt(j, z), Lg.St.next(st2), Lg.St.next(st), pr.st_store_next(st, 1n, o, v)), hown)
      +hic2 = Equal.trans(Bool, Lg.St.is_cell(st2, j), Lg.St.is_cell(st, j), True{}, pr.st_is_cell_store(st, 1n, o, v, j), hic)
      +hns2 = Equal.trans(Bool, Bool.not(Hp.Fl(Lg.St.cells(st2), j, Mc.F.static())), Bool.not(Hp.Fl(m, j, Mc.F.static())), True{},
        Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(Lg.St.cells(st2), j, Mc.F.static()), Hp.Fl(m, j, Mc.F.static()),
          Equal.trans(Bool, Hp.Fl(Lg.St.cells(st2), j, Mc.F.static()), Hp.Fl(m2, j, Mc.F.static()), Hp.Fl(m, j, Mc.F.static()),
            Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Fl(z, j, Mc.F.static()), Lg.St.cells(st2), m2, ec), pr.store1_fl(m, o, v, j, Mc.F.static()))), hns)
      +htg2 = Equal.trans(Bool, U32.is_eq(Hp.Tg(Lg.St.cells(st2), j), Mc.K.arg()), U32.is_eq(Hp.Tg(m, j), Mc.K.arg()), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.K.arg()), Hp.Tg(Lg.St.cells(st2), j), Hp.Tg(m, j),
          Equal.trans(U32, Hp.Tg(Lg.St.cells(st2), j), Hp.Tg(m2, j), Hp.Tg(m, j),
            Equal.cong(Cr.Cir.Cells, U32, z => Hp.Tg(z, j), Lg.St.cells(st2), m2, ec), pr.store1_tg(m, o, v, j))), htg)
      +hqn2 = Equal.trans(Bool, U32.is_eq(Hp.Qn(Lg.St.cells(st2), j), Mc.Img.quan(Hp.V.ag.q(ag))), U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(Hp.V.ag.q(ag))), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.Img.quan(Hp.V.ag.q(ag))), Hp.Qn(Lg.St.cells(st2), j), Hp.Qn(m, j),
          Equal.trans(U32, Hp.Qn(Lg.St.cells(st2), j), Hp.Qn(m2, j), Hp.Qn(m, j),
            Equal.cong(Cr.Cir.Cells, U32, z => Hp.Qn(z, j), Lg.St.cells(st2), m2, ec), pr.store1_qn(m, o, v, j))), hqn)
      +hkn2 = Equal.trans(Bool, Hp.V.beq(Hp.Fl(Lg.St.cells(st2), j, Mc.F.known()), Hp.V.ag.k(ag)), Hp.V.beq(Hp.Fl(m, j, Mc.F.known()), Hp.V.ag.k(ag)), True{},
        Equal.cong(Bool, Bool, z => Hp.V.beq(z, Hp.V.ag.k(ag)), Hp.Fl(Lg.St.cells(st2), j, Mc.F.known()), Hp.Fl(m, j, Mc.F.known()),
          Equal.trans(Bool, Hp.Fl(Lg.St.cells(st2), j, Mc.F.known()), Hp.Fl(m2, j, Mc.F.known()), Hp.Fl(m, j, Mc.F.known()),
            Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Fl(z, j, Mc.F.known()), Lg.St.cells(st2), m2, ec), pr.store1_fl(m, o, v, j, Mc.F.known()))), hkn)
      +hha2 = Equal.trans(Bool, Hp.V.held.at(x, st2, Hp.Fd(2n, Lg.St.cells(st2), j), 0n, Hp.V.ag.t(ag)),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, j), 0n, Hp.V.ag.t(ag)), True{},
        Equal.trans(Bool, Hp.V.held.at(x, st2, Hp.Fd(2n, Lg.St.cells(st2), j), 0n, Hp.V.ag.t(ag)),
          Hp.V.held.at(x, st2, Hp.Fd(2n, m, j), 0n, Hp.V.ag.t(ag)), Hp.V.held.at(x, st, Hp.Fd(2n, m, j), 0n, Hp.V.ag.t(ag)),
          Equal.cong(U32, Bool, z => Hp.V.held.at(x, st2, z, 0n, Hp.V.ag.t(ag)), Hp.Fd(2n, Lg.St.cells(st2), j), Hp.Fd(2n, m, j), ef2),
          pr.store1_held_at(x, st, o, v, Hp.Fd(2n, m, j), 0n, Hp.V.ag.t(ag))), hha)
      +hr2 = Equal.trans(Bool, Hp.Chs.go(rest, x, st2, Hp.Fd(1n, Lg.St.cells(st2), j)), Hp.Chs.go(rest, x, st2, Hp.Fd(1n, m, j)), True{},
        Equal.cong(U32, Bool, z => Hp.Chs.go(rest, x, st2, z), Hp.Fd(1n, Lg.St.cells(st2), j), Hp.Fd(1n, m, j), ef1),
        pr.store1_chs_go(rest, x, st, o, v, Hp.Fd(1n, m, j), hlt, hr))
      +b2 = K.bool.and_i(Hp.V.own(x, st2, j), Lg.St.is_cell(st2, j), hown2, hic2)
      +b3 = K.bool.and_i(Hp.V.own(x, st2, j) && Lg.St.is_cell(st2, j), Bool.not(Hp.Fl(Lg.St.cells(st2), j, Mc.F.static())), b2, hns2)
      +b4 = K.bool.and_i(Hp.V.own(x, st2, j) && Lg.St.is_cell(st2, j) && Bool.not(Hp.Fl(Lg.St.cells(st2), j, Mc.F.static())), U32.is_eq(Hp.Tg(Lg.St.cells(st2), j), Mc.K.arg()), b3, htg2)
      +b5 = K.bool.and_i(Hp.V.own(x, st2, j) && Lg.St.is_cell(st2, j) && Bool.not(Hp.Fl(Lg.St.cells(st2), j, Mc.F.static())) && U32.is_eq(Hp.Tg(Lg.St.cells(st2), j), Mc.K.arg()),
        U32.is_eq(Hp.Qn(Lg.St.cells(st2), j), Mc.Img.quan(Hp.V.ag.q(ag))), b4, hqn2)
      +b6 = K.bool.and_i(Hp.V.own(x, st2, j) && Lg.St.is_cell(st2, j) && Bool.not(Hp.Fl(Lg.St.cells(st2), j, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(Lg.St.cells(st2), j), Mc.K.arg()) && U32.is_eq(Hp.Qn(Lg.St.cells(st2), j), Mc.Img.quan(Hp.V.ag.q(ag))),
        Hp.V.beq(Hp.Fl(Lg.St.cells(st2), j, Mc.F.known()), Hp.V.ag.k(ag)), b5, hkn2)
      +b7 = K.bool.and_i(Hp.V.own(x, st2, j) && Lg.St.is_cell(st2, j) && Bool.not(Hp.Fl(Lg.St.cells(st2), j, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(Lg.St.cells(st2), j), Mc.K.arg()) && U32.is_eq(Hp.Qn(Lg.St.cells(st2), j), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(Lg.St.cells(st2), j, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.held.at(x, st2, Hp.Fd(2n, Lg.St.cells(st2), j), 0n, Hp.V.ag.t(ag)), b6, hha2)
      K.bool.and_i(Hp.V.own(x, st2, j) && Lg.St.is_cell(st2, j) && Bool.not(Hp.Fl(Lg.St.cells(st2), j, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(Lg.St.cells(st2), j), Mc.K.arg()) && U32.is_eq(Hp.Qn(Lg.St.cells(st2), j), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(Lg.St.cells(st2), j, Mc.F.known()), Hp.V.ag.k(ag)) && Hp.V.held.at(x, st2, Hp.Fd(2n, Lg.St.cells(st2), j), 0n, Hp.V.ag.t(ag)),
        Hp.Chs.go(rest, x, st2, Hp.Fd(1n, Lg.St.cells(st2), j)), b7, hr2)

def pr.store1_chs_all(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +o: U32, +v: U32,
  +hlt: {U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 25) == True{} : Bool},
  +hchs: {Hp.Chs.all(chs, x, st) == True{} : Bool}) ->
  {Hp.Chs.all(chs, x, Lg.St.store(st, 1n, o, v)) == True{} : Bool}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+j, +as}, +rest}:
      K.bool.and_i(Hp.Chs.go(as, x, Lg.St.store(st, 1n, o, v), j), Hp.Chs.all(rest, x, Lg.St.store(st, 1n, o, v)),
        pr.store1_chs_go(as, x, st, o, v, j, hlt, K.bool.and_l(Hp.Chs.go(as, x, st, j), Hp.Chs.all(rest, x, st), hchs)),
        pr.store1_chs_all(rest, x, st, o, v, hlt, K.bool.and_r(Hp.Chs.go(as, x, st, j), Hp.Chs.all(rest, x, st), hchs)))

def pr.store1_chs_nodes_go(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +o: U32, +v: U32, +j: U32,
  +hlt: {U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 25) == True{} : Bool},
  +hch: {Hp.Chs.go(as, x, st, j) == True{} : Bool}) ->
  {Hp.Chs.nodes.go(as, Lg.St.cells(Lg.St.store(st, 1n, o, v)), j) == Hp.Chs.nodes.go(as, Lg.St.cells(st), j) : List<&2, U32>}:
  match as:
    case Nil{}:
      {==}
    case Con{+ag, +rest}:
      +st2 = Lg.St.store(st, 1n, o, v)
      +m = Lg.St.cells(st)
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
      +h7 = K.bool.and_l(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Bool.not(Hp.Fl(m, j, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, j), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, j, Mc.F.known()), Hp.V.ag.k(ag)) && Hp.V.held.at(x, st, Hp.Fd(2n, m, j), 0n, Hp.V.ag.t(ag)),
        Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, j)), hch)
      +hr = K.bool.and_r(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Bool.not(Hp.Fl(m, j, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, j), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, j, Mc.F.known()), Hp.V.ag.k(ag)) && Hp.V.held.at(x, st, Hp.Fd(2n, m, j), 0n, Hp.V.ag.t(ag)),
        Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, j)), hch)
      +h6 = K.bool.and_l(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Bool.not(Hp.Fl(m, j, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, j), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, j, Mc.F.known()), Hp.V.ag.k(ag)), Hp.V.held.at(x, st, Hp.Fd(2n, m, j), 0n, Hp.V.ag.t(ag)), h7)
      +h5 = K.bool.and_l(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Bool.not(Hp.Fl(m, j, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, j), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(Hp.V.ag.q(ag))),
        Hp.V.beq(Hp.Fl(m, j, Mc.F.known()), Hp.V.ag.k(ag)), h6)
      +h4 = K.bool.and_l(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Bool.not(Hp.Fl(m, j, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, j), Mc.K.arg()), U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(Hp.V.ag.q(ag))), h5)
      +htg = K.bool.and_r(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Bool.not(Hp.Fl(m, j, Mc.F.static())), U32.is_eq(Hp.Tg(m, j), Mc.K.arg()), h4)
      +hne = pr.store1_arg_ne(m, o, j, hlt, htg)
      +ef1 = Equal.trans(U32, Hp.Fd(1n, Lg.St.cells(st2), j), Hp.Fd(1n, m2, j), Hp.Fd(1n, m, j),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(1n, z, j), Lg.St.cells(st2), m2, pr.st_store_cells(st, 1n, o, v)),
        pr.store1_fd1_ne(m, o, v, j, hne))
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{j, z},
        Hp.Chs.nodes.go(rest, Lg.St.cells(st2), Hp.Fd(1n, Lg.St.cells(st2), j)), Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, j)),
        Equal.trans(List<&2, U32>, Hp.Chs.nodes.go(rest, Lg.St.cells(st2), Hp.Fd(1n, Lg.St.cells(st2), j)),
          Hp.Chs.nodes.go(rest, Lg.St.cells(st2), Hp.Fd(1n, m, j)), Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, j)),
          Equal.cong(U32, List<&2, U32>, z => Hp.Chs.nodes.go(rest, Lg.St.cells(st2), z), Hp.Fd(1n, Lg.St.cells(st2), j), Hp.Fd(1n, m, j), ef1),
          pr.store1_chs_nodes_go(rest, x, st, o, v, Hp.Fd(1n, m, j), hlt, hr)))

def pr.store1_chs_nodes(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +o: U32, +v: U32,
  +hlt: {U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 25) == True{} : Bool},
  +hchs: {Hp.Chs.all(chs, x, st) == True{} : Bool}) ->
  {Hp.Chs.nodes(chs, Lg.St.cells(Lg.St.store(st, 1n, o, v))) == Hp.Chs.nodes(chs, Lg.St.cells(st)) : List<&2, U32>}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+j, +as}, +rest}:
      +st2 = Lg.St.store(st, 1n, o, v)
      +h1 = K.bool.and_l(Hp.Chs.go(as, x, st, j), Hp.Chs.all(rest, x, st), hchs)
      +hr = K.bool.and_r(Hp.Chs.go(as, x, st, j), Hp.Chs.all(rest, x, st), hchs)
      %Equal.sym(List<&2, U32>, Hp.Chs.nodes.go(as, Lg.St.cells(st2), j), Hp.Chs.nodes.go(as, Lg.St.cells(st), j),
        pr.store1_chs_nodes_go(as, x, st, o, v, j, hlt, h1)) :
        {List.append(&2, U32, _, Hp.Chs.nodes(rest, Lg.St.cells(st2))) ==
          List.append(&2, U32, Hp.Chs.nodes.go(as, Lg.St.cells(st), j), Hp.Chs.nodes(rest, Lg.St.cells(st))) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.nodes.go(as, Lg.St.cells(st), j), z),
        Hp.Chs.nodes(rest, Lg.St.cells(st2)), Hp.Chs.nodes(rest, Lg.St.cells(st)), pr.store1_chs_nodes(rest, x, st, o, v, hlt, hr))

def pr.store1_chs_cells_go(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +o: U32, +v: U32, +j: U32,
  +hlt: {U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 25) == True{} : Bool},
  +hch: {Hp.Chs.go(as, x, st, j) == True{} : Bool}) ->
  {Hp.Chs.cells.go(as, Lg.St.store(st, 1n, o, v), j) == Hp.Chs.cells.go(as, st, j) : List<&2, U32>}:
  match as:
    case Nil{}:
      {==}
    case Con{+ag, +rest}:
      +st2 = Lg.St.store(st, 1n, o, v)
      +m = Lg.St.cells(st)
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
      +ec = pr.st_store_cells(st, 1n, o, v)
      +h7 = K.bool.and_l(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Bool.not(Hp.Fl(m, j, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, j), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, j, Mc.F.known()), Hp.V.ag.k(ag)) && Hp.V.held.at(x, st, Hp.Fd(2n, m, j), 0n, Hp.V.ag.t(ag)),
        Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, j)), hch)
      +hr = K.bool.and_r(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Bool.not(Hp.Fl(m, j, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, j), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, j, Mc.F.known()), Hp.V.ag.k(ag)) && Hp.V.held.at(x, st, Hp.Fd(2n, m, j), 0n, Hp.V.ag.t(ag)),
        Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, j)), hch)
      +h6 = K.bool.and_l(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Bool.not(Hp.Fl(m, j, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, j), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, j, Mc.F.known()), Hp.V.ag.k(ag)), Hp.V.held.at(x, st, Hp.Fd(2n, m, j), 0n, Hp.V.ag.t(ag)), h7)
      +h5 = K.bool.and_l(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Bool.not(Hp.Fl(m, j, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, j), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(Hp.V.ag.q(ag))),
        Hp.V.beq(Hp.Fl(m, j, Mc.F.known()), Hp.V.ag.k(ag)), h6)
      +h4 = K.bool.and_l(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Bool.not(Hp.Fl(m, j, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, j), Mc.K.arg()), U32.is_eq(Hp.Qn(m, j), Mc.Img.quan(Hp.V.ag.q(ag))), h5)
      +htg = K.bool.and_r(Hp.V.own(x, st, j) && Lg.St.is_cell(st, j) && Bool.not(Hp.Fl(m, j, Mc.F.static())), U32.is_eq(Hp.Tg(m, j), Mc.K.arg()), h4)
      +hne = pr.store1_arg_ne(m, o, j, hlt, htg)
      +ef1 = Equal.trans(U32, Hp.Fd(1n, Lg.St.cells(st2), j), Hp.Fd(1n, m2, j), Hp.Fd(1n, m, j),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(1n, z, j), Lg.St.cells(st2), m2, ec), pr.store1_fd1_ne(m, o, v, j, hne))
      +ep = Equal.trans(List<&2, U32>, Hp.Ptrs(Lg.St.cells(st2), j), Hp.Ptrs(m2, j), Hp.Ptrs(m, j),
        Equal.cong(Cr.Cir.Cells, List<&2, U32>, z => Hp.Ptrs(z, j), Lg.St.cells(st2), m2, ec), pr.store1_ptrs(m, o, v, j))
      +evp = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st2), j), st2),
        Hp.V.cells.ptrs(Hp.Ptrs(m, j), st2), Hp.V.cells.ptrs(Hp.Ptrs(m, j), st),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st2), Hp.Ptrs(Lg.St.cells(st2), j), Hp.Ptrs(m, j), ep),
        pr.store1_vcells_ptrs(Hp.Ptrs(m, j), st, o, v))
      +er = Equal.trans(List<&2, U32>, Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, Lg.St.cells(st2), j)),
        Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m, j)), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, j)),
        Equal.cong(U32, List<&2, U32>, z => Hp.Chs.cells.go(rest, st2, z), Hp.Fd(1n, Lg.St.cells(st2), j), Hp.Fd(1n, m, j), ef1),
        pr.store1_chs_cells_go(rest, x, st, o, v, Hp.Fd(1n, m, j), hlt, hr))
      %Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st2), j), st2), Hp.V.cells.ptrs(Hp.Ptrs(m, j), st), evp) :
        {Con{j, List.append(&2, U32, _, Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, Lg.St.cells(st2), j)))} ==
          Con{j, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, j), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, j)))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{j, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, j), st), z)},
        Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, Lg.St.cells(st2), j)), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, j)), er)

def pr.store1_chs_cells(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +o: U32, +v: U32,
  +hlt: {U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 25) == True{} : Bool},
  +hchs: {Hp.Chs.all(chs, x, st) == True{} : Bool}) ->
  {Hp.Chs.cells(chs, Lg.St.store(st, 1n, o, v)) == Hp.Chs.cells(chs, st) : List<&2, U32>}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+j, +as}, +rest}:
      +st2 = Lg.St.store(st, 1n, o, v)
      +h1 = K.bool.and_l(Hp.Chs.go(as, x, st, j), Hp.Chs.all(rest, x, st), hchs)
      +hr = K.bool.and_r(Hp.Chs.go(as, x, st, j), Hp.Chs.all(rest, x, st), hchs)
      %Equal.sym(List<&2, U32>, Hp.Chs.cells.go(as, st2, j), Hp.Chs.cells.go(as, st, j),
        pr.store1_chs_cells_go(as, x, st, o, v, j, hlt, h1)) :
        {List.append(&2, U32, _, Hp.Chs.cells(rest, st2)) == List.append(&2, U32, Hp.Chs.cells.go(as, st, j), Hp.Chs.cells(rest, st)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.cells.go(as, st, j), z),
        Hp.Chs.cells(rest, st2), Hp.Chs.cells(rest, st), pr.store1_chs_cells(rest, x, st, o, v, hlt, hr))

def pr.inc_cnt_nonstatic(cs: List<&2, U32>, +L: List<&2, U32>, +m: Cr.Cir.Cells, +rs: List<&2, Hp.Rt>,
  +c: U32, +d: Nat, +t: Bk.Term,
  +einc: {U32.to_nat(U32.add(Hp.Fd(1n, m, c), 1)) == 1n+U32.to_nat(Hp.Fd(1n, m, c)) : Nat},
  +hcnt: {Hp.Cnt.go(cs, m, L, rs) == True{} : Bool}) ->
  {Hp.Cnt.go(cs, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, c), U32.add(Hp.Fd(1n, m, c), 1))), L, Con{Hp.Rt{c, d, t}, rs}) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      +v = U32.add(Hp.Fd(1n, m, c), 1)
      +m2 = Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, c), v))
      +h1 = K.bool.and_l(Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))),
        Hp.Cnt.go(rest, m, L, rs), hcnt)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))),
        Hp.Cnt.go(rest, m, L, rs), hcnt)
      +ect = {(
        %Equal.sym(U32, Hp.Tg(m2, q), Hp.Tg(m, q), pr.store1_tg(m, c, v, q)) :
          {U32.is_lt(_, 25) && Bool.not(Hp.Fl(m2, q, Mc.F.static())) && Bool.not(Hp.Fl(m2, q, Mc.F.build())) ==
            U32.is_lt(Hp.Tg(m, q), 25) && Bool.not(Hp.Fl(m, q, Mc.F.static())) && Bool.not(Hp.Fl(m, q, Mc.F.build())) : Bool}
        %Equal.sym(Bool, Hp.Fl(m2, q, Mc.F.static()), Hp.Fl(m, q, Mc.F.static()), pr.store1_fl(m, c, v, q, Mc.F.static())) :
          {U32.is_lt(Hp.Tg(m, q), 25) && Bool.not(_) && Bool.not(Hp.Fl(m2, q, Mc.F.build())) ==
            U32.is_lt(Hp.Tg(m, q), 25) && Bool.not(Hp.Fl(m, q, Mc.F.static())) && Bool.not(Hp.Fl(m, q, Mc.F.build())) : Bool}
        Equal.cong(Bool, Bool, z => U32.is_lt(Hp.Tg(m, q), 25) && Bool.not(Hp.Fl(m, q, Mc.F.static())) && Bool.not(z),
          Hp.Fl(m2, q, Mc.F.build()), Hp.Fl(m, q, Mc.F.build()), pr.store1_fl(m, c, v, q, Mc.F.build()))) : {Hp.V.counted(m2, q) == Hp.V.counted(m, q) : Bool}}
      +erefs = pr.store1_refs(L, m, c, v, q)
      +h1n = K.bool.case(Hp.V.counted(m, q),
        {Bool.not(Hp.V.counted(m2, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, q)), Nat.add(Hp.V.refs(L, m2, q), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, q))) == True{} : Bool},
        hct => (
          +heq_old = pr.nat_eq_ok(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q)),
            pr.or_elim(Bool.not(Hp.V.counted(m, q)),
              Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))),
              {Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))) == True{} : Bool}, h1,
              hnc => K.bool.tf2({Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))) == True{} : Bool},
                Hp.V.counted(m, q), hct, K.bool.not_t(Hp.V.counted(m, q), hnc)),
              he => he))
          +heq_new = K.bool.case(U32.is_eq(c, q),
            {U32.to_nat(Hp.Fd(1n, m2, q)) == Nat.add(Hp.V.refs(L, m2, q), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, q)) : Nat},
            heqc => (
              +ecq = pr.u32_eq_ok(c, q, heqc)
              +ef1 = Equal.trans(U32, Hp.Fd(1n, m2, q), Hp.Fd(1n, m2, c), v,
                Equal.cong(U32, U32, z => Hp.Fd(1n, m2, z), q, c, Equal.sym(U32, c, q, ecq)),
                pr.store1_fd1_same(m, c, v))
              +elhs = Equal.trans(Nat, U32.to_nat(Hp.Fd(1n, m2, q)), U32.to_nat(v), 1n+U32.to_nat(Hp.Fd(1n, m, q)),
                Equal.cong(U32, Nat, z => U32.to_nat(z), Hp.Fd(1n, m2, q), v, ef1),
                Equal.trans(Nat, U32.to_nat(v), 1n+U32.to_nat(Hp.Fd(1n, m, c)), 1n+U32.to_nat(Hp.Fd(1n, m, q)),
                  einc, Equal.cong(U32, Nat, z => 1n+U32.to_nat(Hp.Fd(1n, m, z)), c, q, ecq)))
              +erc = Equal.cong(Bool, Nat, z => Nat.add(Bool.pick(Nat, z, 1n, 0n), Hp.Rt.count(rs, q)), U32.is_eq(c, q), True{}, heqc)
              +erhs = Equal.trans(Nat, Nat.add(Hp.V.refs(L, m2, q), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, q)),
                Nat.add(Hp.V.refs(L, m, q), 1n+Hp.Rt.count(rs, q)), 1n+Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q)),
                Equal.trans(Nat, Nat.add(Hp.V.refs(L, m2, q), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, q)),
                  Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, q)),
                  Nat.add(Hp.V.refs(L, m, q), 1n+Hp.Rt.count(rs, q)),
                  Equal.cong(Nat, Nat, z => Nat.add(z, Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, q)), Hp.V.refs(L, m2, q), Hp.V.refs(L, m, q), erefs),
                  Equal.cong(Nat, Nat, z => Nat.add(Hp.V.refs(L, m, q), z), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, q), 1n+Hp.Rt.count(rs, q), erc)),
                N.add_succ_r(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q)))
              Equal.trans(Nat, U32.to_nat(Hp.Fd(1n, m2, q)), 1n+Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q)),
                Nat.add(Hp.V.refs(L, m2, q), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, q)),
                Equal.trans(Nat, U32.to_nat(Hp.Fd(1n, m2, q)), 1n+U32.to_nat(Hp.Fd(1n, m, q)), 1n+Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q)),
                  elhs, Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q)), heq_old)),
                Equal.sym(Nat, Nat.add(Hp.V.refs(L, m2, q), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, q)), 1n+Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q)), erhs))),
            hnec => (
              +ef1 = pr.store1_fd1_ne(m, c, v, q, hnec)
              +erc = Equal.cong(Bool, Nat, z => Nat.add(Bool.pick(Nat, z, 1n, 0n), Hp.Rt.count(rs, q)), U32.is_eq(c, q), False{}, hnec)
              +erhs = Equal.trans(Nat, Nat.add(Hp.V.refs(L, m2, q), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, q)),
                Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q)),
                Equal.cong(Nat, Nat, z => Nat.add(z, Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, q)), Hp.V.refs(L, m2, q), Hp.V.refs(L, m, q), erefs),
                Equal.cong(Nat, Nat, z => Nat.add(Hp.V.refs(L, m, q), z), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, q), Hp.Rt.count(rs, q), erc))
              Equal.trans(Nat, U32.to_nat(Hp.Fd(1n, m2, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q)),
                Nat.add(Hp.V.refs(L, m2, q), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, q)),
                Equal.trans(Nat, U32.to_nat(Hp.Fd(1n, m2, q)), U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q)),
                  Equal.cong(U32, Nat, z => U32.to_nat(z), Hp.Fd(1n, m2, q), Hp.Fd(1n, m, q), ef1), heq_old),
                Equal.sym(Nat, Nat.add(Hp.V.refs(L, m2, q), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q)), erhs))))
          K.bool.or_r(Bool.not(Hp.V.counted(m2, q)),
            Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, q)), Nat.add(Hp.V.refs(L, m2, q), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, q))),
            pr.nat_eq_of_eq(U32.to_nat(Hp.Fd(1n, m2, q)), Nat.add(Hp.V.refs(L, m2, q), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, q)), heq_new))),
        hnct => K.bool.or_l(Bool.not(Hp.V.counted(m2, q)),
          Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, q)), Nat.add(Hp.V.refs(L, m2, q), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, q))),
          K.bool.not_f(Hp.V.counted(m2, q), Equal.trans(Bool, Hp.V.counted(m2, q), Hp.V.counted(m, q), False{}, ect, hnct))))
      K.bool.and_i(Bool.not(Hp.V.counted(m2, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, q)), Nat.add(Hp.V.refs(L, m2, q), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, q))),
        Hp.Cnt.go(rest, m2, L, Con{Hp.Rt{c, d, t}, rs}), h1n, pr.inc_cnt_nonstatic(rest, L, m, rs, c, d, t, einc, hr))

def pr.mem_L_gt_im(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hmL: {K.Mem(L, c) == True{} : Bool}) -> {U32.is_lt(Hp.Cx.im(x), c) == True{} : Bool}:
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hown = pr.part_elim(Hp.V.free(st), x, st, L, {Hp.V.own(x, st, c) == True{} : Bool}, hpart,
    F => _ => _ => hall => _ => pr.all_own_mem(List.append(&2, U32, L, F), x, st, c, hall, pr.mem_app_l(L, F, c, hmL)))
  pr.u32_lt_le_trans(Hp.Cx.im(x), Hp.Cx.fi(x), c, pr.fix_im_lt_fi(x, st, hfix),
    K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hown))

def pr.inc_fix_nonstatic(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +v: U32,
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hlt: {U32.is_lt(Hp.Cx.im(x), c) == True{} : Bool}) -> {Hp.Fix(x, Lg.St.store(st, 1n, c, v)) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +st2 = Lg.St.store(st, 1n, c, v)
  +m2 = Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, c), v))
  +ec = pr.st_store_cells(st, 1n, c, v)
  +eim = pr.st_store_image(st, 1n, c, v)
  +efi = pr.st_store_first(st, 1n, c, v)
  +enx = pr.st_store_next(st, 1n, c, v)
  +enr = pr.st_store_nregs(st, 1n, c, v)
  +eon = pr.st_store_outn(st, 1n, c, v)
  +eou = pr.st_store_out(st, 1n, c, v)
  +efr = pr.st_store_free(st, 1n, c, v)
  +hout = K.bool.or_l(U32.is_lt(Hp.Cx.im(x), c),
    Nat.is_eq(1n, 1n) && (U32.is_lt(c, Mc.I.table()) || U32.is_le(Mc.I.book(), c)), hlt)
  +himgok2 = Equal.trans(Bool, Hp.ImgOK(x, Lg.St.cells(st2)), Hp.ImgOK(x, m2), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.ImgOK(x, z), Lg.St.cells(st2), m2, ec),
    I.img.frame(x, m, m2, pr.fix_img(x, st, hfix), I.img.store(x, m, c, 1n, v, hout)))
  +h10 = Equal.trans(Bool,
    U32.is_zero(Lg.St.free(st2)) || Cr.Cir.is_cell(Lg.St.free(st2), Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)),
    U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
    True{},
    {(
      %Equal.sym(U32, Lg.St.free(st2), Lg.St.free(st), efr) :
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
    pr.fix_free(x, st, hfix))
  pr.mk_fix(x, st2, himgok2,
    Equal.trans(Bool, U32.is_eq(Hp.Cx.im(x), Lg.St.image(st2)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), True{},
      Equal.cong(U32, Bool, z => U32.is_eq(Hp.Cx.im(x), z), Lg.St.image(st2), Lg.St.image(st), eim),
      K.bool.and_r(Hp.ImgOK(x, m), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), pr.fix_2(x, st, hfix))),
    Equal.trans(Bool, U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st2)), U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), True{},
      Equal.cong(U32, Bool, z => U32.is_eq(Hp.Cx.fi(x), z), Lg.St.first(st2), Lg.St.first(st), efi),
      K.bool.and_r(Hp.ImgOK(x, m) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), pr.fix_3(x, st, hfix))),
    pr.fix_im_lt_fi(x, st, hfix),
    Equal.trans(Bool, U32.is_le(Hp.Cx.fi(x), Lg.St.next(st2)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), True{},
      Equal.cong(U32, Bool, z => U32.is_le(Hp.Cx.fi(x), z), Lg.St.next(st2), Lg.St.next(st), enx), pr.fix_fi_le_next(x, st, hfix)),
    Equal.trans(Bool, U32.is_le(Lg.St.next(st2), 268435456), U32.is_le(Lg.St.next(st), 268435456), True{},
      Equal.cong(U32, Bool, z => U32.is_le(z, 268435456), Lg.St.next(st2), Lg.St.next(st), enx), pr.fix_cap(x, st, hfix)),
    Equal.cong(Nat, Bool, z => Nat.is_eq(z, Mc.Mach.regs()), Lg.St.nregs(st2), Mc.Mach.regs(),
      Equal.trans(Nat, Lg.St.nregs(st2), Lg.St.nregs(st), Mc.Mach.regs(), enr, pr.fix_nregs(x, st, hfix))),
    Equal.cong(U32, Bool, z => U32.is_zero(z), Lg.St.outn(st2), 0,
      Equal.trans(U32, Lg.St.outn(st2), Lg.St.outn(st), 0, eon, pr.fix_outn(x, st, hfix))),
    Equal.trans(Bool, Hp.V.no_out(Lg.St.out(st2)), Hp.V.no_out(Lg.St.out(st)), True{},
      Equal.cong(List<&2, Word(8n)>, Bool, z => Hp.V.no_out(z), Lg.St.out(st2), Lg.St.out(st), eou), pr.fix_no_out(x, st, hfix)),
    h10)

def pr.inc_part_nonstatic(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +v: U32,
  +hpart: {Hp.Part(x, st, L) == True{} : Bool},
  +hmL: {K.Mem(L, c) == True{} : Bool}) -> {Hp.Part(x, Lg.St.store(st, 1n, c, v), L) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +st2 = Lg.St.store(st, 1n, c, v)
  +m2 = Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, c), v))
  +ec = pr.st_store_cells(st, 1n, c, v)
  pr.part_elim(Hp.V.free(st), x, st, L, {Hp.Part(x, st2, L) == True{} : Bool}, hpart,
    F => efree => hnd => hown => hlen => (
      +hnmF = K.bool.case(K.Mem(F, c), {K.Mem(F, c) == False{} : Bool},
        ht => Empty.absurd({K.Mem(F, c) == False{} : Bool}, pr.nodup_app_disj(L, F, c, hnd, hmL, ht)), hf => hf)
      +efree2 = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.free(st2),
        Hp.Free.list(U32.to_nat(Lg.St.next(st)), m2, Lg.St.free(st)), Some{F},
        {(
          %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st), pr.st_store_next(st, 1n, c, v)) :
            {Hp.Free.list(U32.to_nat(_), Lg.St.cells(st2), Lg.St.free(st2)) ==
              Hp.Free.list(U32.to_nat(Lg.St.next(st)), m2, Lg.St.free(st)) : Maybe<&2, List<&2, U32>>}
          %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m2, ec) :
            {Hp.Free.list(U32.to_nat(Lg.St.next(st)), _, Lg.St.free(st2)) ==
              Hp.Free.list(U32.to_nat(Lg.St.next(st)), m2, Lg.St.free(st)) : Maybe<&2, List<&2, U32>>}
          Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(U32.to_nat(Lg.St.next(st)), m2, z),
            Lg.St.free(st2), Lg.St.free(st), pr.st_store_free(st, 1n, c, v))) :
          {Hp.V.free(st2) == Hp.Free.list(U32.to_nat(Lg.St.next(st)), m2, Lg.St.free(st)) : Maybe<&2, List<&2, U32>>}},
        pr.free_list_put_outside(U32.to_nat(Lg.St.next(st)), m, Lg.St.free(st), c,
          Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, c), v), F, efree, hnmF))
      +all = List.append(&2, U32, L, F)
      +hown2 = Equal.trans(Bool, Hp.V.all.own(all, x, st2), Hp.V.all.own(all, x, st), True{},
        pr.put_all_own_eq(all, x, st, st2, pr.st_store_next(st, 1n, c, v)), hown)
      +hlen2 = Equal.trans(Bool, Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x)))),
        Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), True{},
        Equal.cong(U32, Bool, z => Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(z), U32.to_nat(Hp.Cx.fi(x)))),
          Lg.St.next(st2), Lg.St.next(st), pr.st_store_next(st, 1n, c, v)), hlen)
      Equal.trans(Bool, Hp.Part.of(Hp.V.free(st2), x, st2, L), Hp.Part.of(Some{F}, x, st2, L), True{},
        Equal.cong(Maybe<&2, List<&2, U32>>, Bool, z => Hp.Part.of(z, x, st2, L), Hp.V.free(st2), Some{F}, efree2),
        K.bool.and_i(Hp.V.nodup(all) && Hp.V.all.own(all, x, st2),
          Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x)))),
          K.bool.and_i(Hp.V.nodup(all), Hp.V.all.own(all, x, st2), hnd, hown2), hlen2))))

def pr.inc_held_nonstatic(+x: Hp.Cx, +st: Cr.Cir.State, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +c: U32, +d: Nat, +t: Bk.Term, +v: U32,
  +hlt25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), c), 25) == True{} : Bool},
  +hfg: {Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())) == True{} : Bool},
  +hca: {Hp.Chs.all(chs, x, st) == True{} : Bool}) ->
  {Hp.V.held(Lg.St.store(st, 1n, c, v), Con{Hp.Rt{c, d, t}, rs}, fs, chs) ==
    List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.V.held(st, rs, fs, chs)) : List<&2, U32>}:
  +st2 = Lg.St.store(st, 1n, c, v)
  +esp = pr.st_store_reg(st, 1n, c, v, Mc.R.sp())
  +evc = pr.store1_vcells(st, c, v, c)
  +ercs = pr.store1_rts_cells(rs, st, c, v)
  +efcs = Equal.trans(List<&2, U32>, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())),
    Hp.Frs.cells(fs, st2, Lg.St.reg(st, Mc.R.sp())), Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())),
    Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(fs, st2, z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
    pr.store1_frs_cells(fs, x, st, c, v, Lg.St.reg(st, Mc.R.sp()), hlt25, hfg))
  +eccs = pr.store1_chs_cells(chs, x, st, c, v, hlt25, hca)
  +vcs = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c)
  +e1 = {(
    %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), c), vcs, evc) :
      {List.append(&2, U32, List.append(&2, U32, _, Hp.Rts.cells(rs, st2)), List.append(&2, U32, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Chs.cells(chs, st2))) ==
        List.append(&2, U32, List.append(&2, U32, vcs, Hp.Rts.cells(rs, st)), List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st))) : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.Rts.cells(rs, st2), Hp.Rts.cells(rs, st), ercs) :
      {List.append(&2, U32, List.append(&2, U32, vcs, _), List.append(&2, U32, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Chs.cells(chs, st2))) ==
        List.append(&2, U32, List.append(&2, U32, vcs, Hp.Rts.cells(rs, st)), List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st))) : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), efcs) :
      {List.append(&2, U32, List.append(&2, U32, vcs, Hp.Rts.cells(rs, st)), List.append(&2, U32, _, Hp.Chs.cells(chs, st2))) ==
        List.append(&2, U32, List.append(&2, U32, vcs, Hp.Rts.cells(rs, st)), List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st))) : List<&2, U32>}
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, List.append(&2, U32, vcs, Hp.Rts.cells(rs, st)), List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), z)),
      Hp.Chs.cells(chs, st2), Hp.Chs.cells(chs, st), eccs)) :
    {Hp.V.held(st2, Con{Hp.Rt{c, d, t}, rs}, fs, chs) ==
      List.append(&2, U32, List.append(&2, U32, vcs, Hp.Rts.cells(rs, st)), List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st))) : List<&2, U32>}}
  Equal.trans(List<&2, U32>, Hp.V.held(st2, Con{Hp.Rt{c, d, t}, rs}, fs, chs),
    List.append(&2, U32, List.append(&2, U32, vcs, Hp.Rts.cells(rs, st)), List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st))),
    List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs)),
    e1, pr.list_app_assoc(U32, vcs, Hp.Rts.cells(rs, st), List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st))))

def pr.inc_h_nonstatic(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +c: U32, +d: Nat, +t: Bk.Term,
  +hs: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool},
  +hn: {Hp.V.Held(x, st, L, c, d, t) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +hns: {Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == False{} : Bool}) ->
  {Hp.H(x, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)), L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +v = U32.add(Hp.Fd(1n, m, c), 1)
  +st2 = Lg.St.store(st, 1n, c, v)
  +m2 = Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, c), v))
  +ec = pr.st_store_cells(st, 1n, c, v)
  +h12 = K.bool.and_l(Hp.V.Held(x, st, L, c, d, t) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, d),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L), hn)
  +hcin = K.bool.and_r(Hp.V.Held(x, st, L, c, d, t) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, d),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L), hn)
  +hheld = K.bool.and_l(Hp.V.Held(x, st, L, c, d, t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, d), h12)
  +hrc = K.bool.and_r(Hp.V.Held(x, st, L, c, d, t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, d), h12)
  +hin_c = K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.is(Hp.V.at(x, st, c, d), t), hheld)
  +hvis = K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.is(Hp.V.at(x, st, c, d), t), hheld)
  +hha = K.bool.and_i(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, d), hvis, hrc)
  +hmL = pr.or_elim(K.Mem(L, c), Hp.V.img(x, m, c), {K.Mem(L, c) == True{} : Bool}, hin_c,
    hm => hm,
    himg => K.bool.tf2({K.Mem(L, c) == True{} : Bool}, Hp.Fl(m, c, Mc.F.static()),
      K.bool.and_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(m, c, Mc.F.static()), himg), hns))
  +hlt25 = pr.vis_elim(Hp.V.at(x, st, c, d), t, {U32.is_lt(Hp.Tg(m, c), 25) == True{} : Bool}, hvis,
    etm => pr.vtm_tag_lt25(U32.to_nat(Lg.St.next(st)), x, m, c, d, t, etm))
  +hnb_c = pr.vis_elim(Hp.V.at(x, st, c, d), t, {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}, hvis,
    etm => pr.vtm_not_build(U32.to_nat(Lg.St.next(st)), x, m, c, d, t, etm))
  +hct_c = K.bool.and_i(U32.is_lt(Hp.Tg(m, c), 25) && Bool.not(Hp.Fl(m, c, Mc.F.static())), Bool.not(Hp.Fl(m, c, Mc.F.build())),
    K.bool.and_i(U32.is_lt(Hp.Tg(m, c), 25), Bool.not(Hp.Fl(m, c, Mc.F.static())), hlt25, K.bool.not_f(Hp.Fl(m, c, Mc.F.static()), hns)),
    K.bool.not_f(Hp.Fl(m, c, Mc.F.build()), hnb_c))
  +hlt231 = Hp.h.count(x, st, L, rs, fs, chs, c, hs, hb, K.bool.and_i(K.Mem(L, c), Hp.V.counted(m, c), hmL, hct_c))
  +einc = Equal.trans(Nat, U32.to_nat(v), U32.to_nat(U32.inc(Hp.Fd(1n, m, c))), 1n+U32.to_nat(Hp.Fd(1n, m, c)),
    Equal.cong(U32, Nat, z => U32.to_nat(z), v, U32.inc(Hp.Fd(1n, m, c)), pr.u32_add_1(Hp.Fd(1n, m, c))),
    pr.u32_inc_nat(Hp.Fd(1n, m, c), 2147483648, pr.u32_lt_nat(Hp.Fd(1n, m, c), 2147483648, hlt231)))
  pr.h_elim(x, st, L, rs, fs, chs, {Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool}, hs,
    hroom => hcnt => hclo => hrts => hfrs => hchs => hcov =>
      pr.cov_elim(x, st, L, rs, fs, chs, {Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool}, hcov,
        hgo => hin_held => hstat => (
          +hlt_im_c = pr.mem_L_gt_im(x, st, L, c, hroom, hmL)
          +hroom2 = K.bool.and_i(Hp.Part(x, st2, L), Hp.Fix(x, st2),
            pr.inc_part_nonstatic(x, st, L, c, v, K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom), hmL),
            pr.inc_fix_nonstatic(x, st, c, v, K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom), hlt_im_c))
          +hcnt2 = Equal.trans(Bool, Hp.Cnt(Lg.St.cells(st2), L, Con{Hp.Rt{c, d, t}, rs}),
            Hp.Cnt(m2, L, Con{Hp.Rt{c, d, t}, rs}), True{},
            Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Cnt(z, L, Con{Hp.Rt{c, d, t}, rs}), Lg.St.cells(st2), m2, ec),
            pr.inc_cnt_nonstatic(L, L, m, rs, c, d, t, einc, hcnt))
          +hclo2 = Equal.trans(Bool, Hp.Clo(x, st2, L), Hp.Clo(x, st, L), True{}, pr.store1_clo_go(L, x, st, L, c, v), hclo)
          +hrts_c = K.bool.and_i((Hp.V.own(x, st2, c) || Hp.V.img(x, Lg.St.cells(st2), c)) && Lg.St.is_cell(st2, c),
            Hp.V.held.at(x, st2, c, d, t),
            K.bool.and_i(Hp.V.own(x, st2, c) || Hp.V.img(x, Lg.St.cells(st2), c), Lg.St.is_cell(st2, c),
              pr.in_to_own_or_img(x, st2, L, c, hroom2, Equal.trans(Bool, Hp.V.in(x, st2, L, c), Hp.V.in(x, st, L, c), True{}, pr.store1_in(x, st, L, c, v, c), hin_c)),
              Equal.trans(Bool, Lg.St.is_cell(st2, c), Lg.St.is_cell(st, c), True{}, pr.st_is_cell_store(st, 1n, c, v, c), pr.in_is_cell(x, st, L, c, hroom, hin_c))),
            Equal.trans(Bool, Hp.V.held.at(x, st2, c, d, t), Hp.V.held.at(x, st, c, d, t), True{}, pr.store1_held_at(x, st, c, v, c, d, t), hha))
          +hrts2 = K.bool.and_i((Hp.V.own(x, st2, c) || Hp.V.img(x, Lg.St.cells(st2), c)) && Lg.St.is_cell(st2, c) && Hp.V.held.at(x, st2, c, d, t),
            Hp.Rts(rs, x, st2), hrts_c,
            Equal.trans(Bool, Hp.Rts(rs, x, st2), Hp.Rts(rs, x, st), True{}, pr.store1_rts(rs, x, st, c, v), hrts))
          +esp = pr.st_store_reg(st, 1n, c, v, Mc.R.sp())
          +hfg = K.bool.and_l(Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), hfrs)
          +hfnd = K.bool.and_r(Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), hfrs)
          +hfg2 = Equal.trans(Bool, Hp.Frs.go(fs, x, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.go(fs, x, st2, Lg.St.reg(st, Mc.R.sp())), True{},
            Equal.cong(U32, Bool, z => Hp.Frs.go(fs, x, st2, z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
            pr.store1_frs_go(fs, x, st, c, v, Lg.St.reg(st, Mc.R.sp()), hlt25, hfg))
          +hfnd2 = Equal.trans(Bool, Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.sp()))),
            Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z),
              Hp.Frs.nodes(fs, Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp())),
              Equal.trans(List<&2, U32>, Hp.Frs.nodes(fs, Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.sp())),
                Hp.Frs.nodes(fs, Lg.St.cells(st2), Lg.St.reg(st, Mc.R.sp())), Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp())),
                Equal.cong(U32, List<&2, U32>, z => Hp.Frs.nodes(fs, Lg.St.cells(st2), z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
                pr.store1_frs_nodes(fs, x, st, c, v, Lg.St.reg(st, Mc.R.sp()), hlt25, hfg))), hfnd)
          +hfrs2 = K.bool.and_i(Hp.Frs.go(fs, x, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.sp()))), hfg2, hfnd2)
          +hca = K.bool.and_l(Hp.Chs.all(chs, x, st), Hp.V.nodup(Hp.Chs.nodes(chs, m)), hchs)
          +hcnd = K.bool.and_r(Hp.Chs.all(chs, x, st), Hp.V.nodup(Hp.Chs.nodes(chs, m)), hchs)
          +hchs2 = K.bool.and_i(Hp.Chs.all(chs, x, st2), Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st2))),
            pr.store1_chs_all(chs, x, st, c, v, hlt25, hca),
            Equal.trans(Bool, Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st2))), Hp.V.nodup(Hp.Chs.nodes(chs, m)), True{},
              Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z), Hp.Chs.nodes(chs, Lg.St.cells(st2)), Hp.Chs.nodes(chs, m),
                pr.store1_chs_nodes(chs, x, st, c, v, hlt25, hca)), hcnd))
          +eheld2 = pr.inc_held_nonstatic(x, st, rs, fs, chs, c, d, t, v, hlt25, hfg, hca)
          +vcs = Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c)
          +hgo2 = Equal.trans(Bool, Hp.Cov.go(L, Lg.St.cells(st2), Hp.V.held(st2, Con{Hp.Rt{c, d, t}, rs}, fs, chs)),
            Hp.Cov.go(L, m, List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs))), True{},
            Equal.trans(Bool, Hp.Cov.go(L, Lg.St.cells(st2), Hp.V.held(st2, Con{Hp.Rt{c, d, t}, rs}, fs, chs)),
              Hp.Cov.go(L, m2, List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs))),
              Hp.Cov.go(L, m, List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs))),
              {(
                %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m2, ec) :
                  {Hp.Cov.go(L, _, Hp.V.held(st2, Con{Hp.Rt{c, d, t}, rs}, fs, chs)) == Hp.Cov.go(L, m2, List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs))) : Bool}
                Equal.cong(List<&2, U32>, Bool, z => Hp.Cov.go(L, m2, z),
                  Hp.V.held(st2, Con{Hp.Rt{c, d, t}, rs}, fs, chs), List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs)), eheld2)) :
                {Hp.Cov.go(L, Lg.St.cells(st2), Hp.V.held(st2, Con{Hp.Rt{c, d, t}, rs}, fs, chs)) == Hp.Cov.go(L, m2, List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs))) : Bool}},
              pr.store1_cov_go(L, m, c, v, List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs)))),
            pr.inc_cov_go_app(L, m, vcs, Hp.V.held(st, rs, fs, chs), hgo))
          +hin2 = Equal.trans(Bool, Hp.V.all.in(Hp.V.held(st2, Con{Hp.Rt{c, d, t}, rs}, fs, chs), x, st2, L),
            Hp.V.all.in(List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs)), x, st, L), True{},
            Equal.trans(Bool, Hp.V.all.in(Hp.V.held(st2, Con{Hp.Rt{c, d, t}, rs}, fs, chs), x, st2, L),
              Hp.V.all.in(List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs)), x, st2, L),
              Hp.V.all.in(List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs)), x, st, L),
              Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st2, L),
                Hp.V.held(st2, Con{Hp.Rt{c, d, t}, rs}, fs, chs), List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs)), eheld2),
              pr.store1_all_in(List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs)), x, st, L, c, v)),
            pr.all_in_app_i(vcs, Hp.V.held(st, rs, fs, chs), x, st, L, hcin, hin_held))
          +hstat2 = Equal.trans(Bool, Nat.is_le(Hp.V.stat(L, Lg.St.cells(st2)), 6144n), Nat.is_le(Hp.V.stat(L, m), 6144n), True{},
            Equal.cong(Nat, Bool, z => Nat.is_le(z, 6144n), Hp.V.stat(L, Lg.St.cells(st2)), Hp.V.stat(L, m),
              Equal.trans(Nat, Hp.V.stat(L, Lg.St.cells(st2)), Hp.V.stat(L, m2), Hp.V.stat(L, m),
                Equal.cong(Cr.Cir.Cells, Nat, z => Hp.V.stat(L, z), Lg.St.cells(st2), m2, ec), pr.store1_vstat(L, m, c, v))), hstat)
          pr.mk_h(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs, hroom2, hcnt2, hclo2, hrts2, hfrs2, hchs2,
            pr.mk_cov(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs, hgo2, hin2, hstat2)))))

def pr.imgok_agree_go_refl(n: Nat, +c: U32, +m: Cr.Cir.Cells) ->
  {I.ImgOK.agree.go(n, c, m, m) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      +hsame = K.bool.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
        U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)),
        K.bool.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
          pr.u32_eq_refl(Hp.Fd(0n, m, c)), pr.u32_eq_refl(Hp.Fd(2n, m, c))),
        pr.u32_eq_refl(Hp.Fd(3n, m, c)))
      K.bool.and_i(Hp.V.same(m, m, c), I.ImgOK.agree.go(j, U32.inc(c), m, m), hsame, pr.imgok_agree_go_refl(j, U32.inc(c), m))

def pr.imgok_agree_tbl_refl(n: Nat, +c: U32, +m: Cr.Cir.Cells) ->
  {I.ImgOK.agree.tbl(n, c, m, m) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      +hsame = K.bool.and_i(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
        U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)),
        K.bool.and_i(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
          pr.u32_eq_refl(Hp.Fd(1n, m, c)), pr.u32_eq_refl(Hp.Fd(2n, m, c))),
        pr.u32_eq_refl(Hp.Fd(3n, m, c)))
      K.bool.and_i(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)) && U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)),
        I.ImgOK.agree.tbl(j, U32.inc(c), m, m), hsame, pr.imgok_agree_tbl_refl(j, U32.inc(c), m))

def pr.imgok_agree_refl(+x: Hp.Cx, +m: Cr.Cir.Cells) -> {I.ImgOK.agree(x, m, m) == True{} : Bool}:
  I.ImgOK.agree.fold(x, m, m, K.bool.or_r(U32.is_lt(Hp.Cx.im(x), 307),
    I.ImgOK.agree.go(282n, 1, m, m) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m) &&
      I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m),
    K.bool.and_i(I.ImgOK.agree.go(282n, 1, m, m) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m),
      I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m),
      K.bool.and_i(I.ImgOK.agree.go(282n, 1, m, m), I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m),
        pr.imgok_agree_go_refl(282n, 1, m), pr.imgok_agree_tbl_refl(25n, Mc.I.table(), m)),
      pr.imgok_agree_go_refl(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m))))

def pr.inc_eval_ne(+r: Nat, +st: Cr.Cir.State, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hnz: {U32.is_zero(c) == False{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.ne(Mc.M.g(r), Mc.M.c(0)), st) == Some{1} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, r), Some{c}, hr) :
    {Cr.Cir.eval.op(Cr.Cir.Op.ne{}, _, Some{0}) == Some{1} : Maybe<&2, U32>}
  +ene = Equal.trans(Bool, U32.is_ne(c, 0), Bool.not(U32.is_zero(c)), True{},
    {==}, K.bool.not_f(U32.is_zero(c), hnz))
  Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_ne(c, 0), True{}, ene)

def pr.inc_eval_nstat(+r: Nat, +st: Cr.Cir.State, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), st) ==
   Some{Bool.pick(U32, Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), 0, 1)} : Maybe<&2, U32>}:
  +ef0 = pr.eval_field_g(0n, r, st, c, hr, hc)
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(0n, Mc.M.g(r)), st), Some{Hp.Fd(0n, Lg.St.cells(st), c)}, ef0) :
    {Cr.Cir.eval.eqz(Cr.Cir.eval.op(Cr.Cir.Op.ne{}, Cr.Cir.eval.op(Cr.Cir.Op.and{}, _, Some{Mc.F.static()}), Some{0})) ==
      Some{Bool.pick(U32, Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), 0, 1)} : Maybe<&2, U32>}
  K.bool.case(Hp.Fl(Lg.St.cells(st), c, Mc.F.static()),
    {Some{Bool.to_u32(U32.is_zero(Bool.to_u32(Hp.Fl(Lg.St.cells(st), c, Mc.F.static()))))} ==
      Some{Bool.pick(U32, Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), 0, 1)} : Maybe<&2, U32>},
    ht => (
      %Equal.sym(Bool, Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), True{}, ht) :
        {Some{Bool.to_u32(U32.is_zero(Bool.to_u32(_)))} == Some{Bool.pick(U32, _, 0, 1)} : Maybe<&2, U32>}
      {==}),
    hf => (
      %Equal.sym(Bool, Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), False{}, hf) :
        {Some{Bool.to_u32(U32.is_zero(Bool.to_u32(_)))} == Some{Bool.pick(U32, _, 0, 1)} : Maybe<&2, U32>}
      {==}))

def pr.inc_eval_add1(+r: Nat, +st: Cr.Cir.State, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)), st) == Some{U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)} : Maybe<&2, U32>}:
  +ef1 = pr.eval_field_g(1n, r, st, c, hr, hc)
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(1n, Mc.M.g(r)), st), Some{Hp.Fd(1n, Lg.St.cells(st), c)}, ef1) :
    {Cr.Cir.eval.op(Cr.Cir.Op.add{}, _, Some{1}) == Some{U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)} : Maybe<&2, U32>}
  {==}

def pr.inc_post_pack(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +d: Nat, +t: Bk.Term,
  p: {Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(st2)) &&
    U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} & {R.Same(st, st2, []) == True{} : Bool}) ->
  {Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(st, st2, L, []) &&
    U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}:
  match p:
    case Tuple{+h, hs}:
      +h4 = K.bool.and_l(Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(st2)) &&
        U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)),
        I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), h)
      +hi = K.bool.and_r(Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(st2)) &&
        U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)),
        I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), h)
      +h3 = K.bool.and_l(Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(st2)) &&
        U32.is_eq(Lg.St.next(st2), Lg.St.next(st)), Nat.is_le(R.Stat(st2), R.Stat(st)), h4)
      +hst = K.bool.and_r(Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(st2)) &&
        U32.is_eq(Lg.St.next(st2), Lg.St.next(st)), Nat.is_le(R.Stat(st2), R.Stat(st)), h4)
      +h2 = K.bool.and_l(Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(st2)),
        U32.is_eq(Lg.St.next(st2), Lg.St.next(st)), h3)
      +hnx = K.bool.and_r(Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(st2)),
        U32.is_eq(Lg.St.next(st2), Lg.St.next(st)), h3)
      +hh = K.bool.and_l(Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs), Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(st2)), h2)
      +hag = K.bool.and_r(Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs), Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(st2)), h2)
      +hk = K.bool.and_i(Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(st2)), R.Same(st, st2, []), hag, hs)
      +b2 = K.bool.and_i(Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs), R.Kept(st, st2, L, []), hh, hk)
      +b3 = K.bool.and_i(Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(st, st2, L, []), U32.is_eq(Lg.St.next(st2), Lg.St.next(st)), b2, hnx)
      +b4 = K.bool.and_i(Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(st, st2, L, []) && U32.is_eq(Lg.St.next(st2), Lg.St.next(st)),
        Nat.is_le(R.Stat(st2), R.Stat(st)), b3, hst)
      K.bool.and_i(Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(st, st2, L, []) && U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) &&
        Nat.is_le(R.Stat(st2), R.Stat(st)), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), b4, hi)

def pr.inc_Q0(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +d: Nat, +t: Bk.Term, s2: Cr.Cir.State) -> Type:
  {Hp.H(x, s2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(s2)) &&
    U32.is_eq(Lg.St.next(s2), Lg.St.next(st)) && Nat.is_le(R.Stat(s2), R.Stat(st)) &&
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)) == True{} : Bool}

def R.inc.spec(funcs, x, st, L, rs, fs, chs, r, c, d, t, hs, hr, hn, hb):
  +m = Lg.St.cells(st)
  +hroom = pr.h_room(x, st, L, rs, fs, chs, hs)
  +h12 = K.bool.and_l(Hp.V.Held(x, st, L, c, d, t) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, d),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L), hn)
  +hheld = K.bool.and_l(Hp.V.Held(x, st, L, c, d, t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, d), h12)
  +hin_c = K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.is(Hp.V.at(x, st, c, d), t), hheld)
  +hvis = K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.is(Hp.V.at(x, st, c, d), t), hheld)
  +hnz = pr.vis_elim(Hp.V.at(x, st, c, d), t, {U32.is_zero(c) == False{} : Bool}, hvis,
    etm => pr.vtm_nonzero(U32.to_nat(Lg.St.next(st)), x, m, c, d, t, etm))
  +hc = pr.in_is_cell(x, st, L, c, hroom, hin_c)
  t_inner = K.bool.case(Hp.Fl(m, c, Mc.F.static()),
    Lg.Tot.with(funcs, Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))),
      st, 0n, s2 => pr.inc_Q0(x, st, L, rs, fs, chs, c, d, t, s2), Lg.No),
    hst => (
      +ec = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), st),
        Some{Bool.pick(U32, Hp.Fl(m, c, Mc.F.static()), 0, 1)}, Some{0},
        pr.inc_eval_nstat(r, st, c, hr, hc),
        Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.pick(U32, z, 0, 1)}, Hp.Fl(m, c, Mc.F.static()), True{}, hst))
      +hh = pr.inc_h_static(x, st, L, rs, fs, chs, c, d, t, hs, hn, hst)
      +b2 = K.bool.and_i(Hp.H(x, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs), Hp.Agree(L, m, m), hh, Hp.agree.refl(L, m))
      +b3 = K.bool.and_i(Hp.H(x, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && Hp.Agree(L, m, m), U32.is_eq(Lg.St.next(st), Lg.St.next(st)), b2, pr.u32_eq_refl(Lg.St.next(st)))
      +b4 = K.bool.and_i(Hp.H(x, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && Hp.Agree(L, m, m) && U32.is_eq(Lg.St.next(st), Lg.St.next(st)),
        Nat.is_le(R.Stat(st), R.Stat(st)), b3, pr.nat_le_refl(R.Stat(st)))
      +q = K.bool.and_i(Hp.H(x, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && Hp.Agree(L, m, m) && U32.is_eq(Lg.St.next(st), Lg.St.next(st)) &&
        Nat.is_le(R.Stat(st), R.Stat(st)), I.ImgOK.agree(x, m, m), b4, pr.imgok_agree_refl(x, m))
      Lg.tot.if.go(funcs, False{}, Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
        Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))), Cr.Cir.Stmt.nop{},
        st, 0n, s2 => pr.inc_Q0(x, st, L, rs, fs, chs, c, d, t, s2), Lg.No, 0, ec,
        pr.tot_nop(funcs, st, 0n, s2 => pr.inc_Q0(x, st, L, rs, fs, chs, c, d, t, s2), q))),
    hns => (
      +ec = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), st),
        Some{Bool.pick(U32, Hp.Fl(m, c, Mc.F.static()), 0, 1)}, Some{1},
        pr.inc_eval_nstat(r, st, c, hr, hc),
        Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.pick(U32, z, 0, 1)}, Hp.Fl(m, c, Mc.F.static()), False{}, hns))
      +v = U32.add(Hp.Fd(1n, m, c), 1)
      +st2 = Lg.St.store(st, 1n, c, v)
      +m2 = Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, c), v))
      +ecells = pr.st_store_cells(st, 1n, c, v)
      +hmL = pr.or_elim(K.Mem(L, c), Hp.V.img(x, m, c), {K.Mem(L, c) == True{} : Bool}, hin_c,
        hm => hm,
        himg => K.bool.tf2({K.Mem(L, c) == True{} : Bool}, Hp.Fl(m, c, Mc.F.static()),
          K.bool.and_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(m, c, Mc.F.static()), himg), hns))
      +hlt_im_c = pr.mem_L_gt_im(x, st, L, c, hroom, hmL)
      +hout = K.bool.or_l(U32.is_lt(Hp.Cx.im(x), c),
        Nat.is_eq(1n, 1n) && (U32.is_lt(c, Mc.I.table()) || U32.is_le(Mc.I.book(), c)), hlt_im_c)
      +hh = pr.inc_h_nonstatic(x, st, L, rs, fs, chs, c, d, t, hs, hn, hb, hns)
      +hag = Equal.trans(Bool, Hp.Agree(L, m, Lg.St.cells(st2)), Hp.Agree(L, m, m2), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(L, m, z), Lg.St.cells(st2), m2, ecells), Hp.agree.store1(L, m, c, v))
      +hnx = Equal.trans(Bool, U32.is_eq(Lg.St.next(st2), Lg.St.next(st)), U32.is_eq(Lg.St.next(st), Lg.St.next(st)), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, Lg.St.next(st)), Lg.St.next(st2), Lg.St.next(st), pr.st_store_next(st, 1n, c, v)),
        pr.u32_eq_refl(Lg.St.next(st)))
      +estat = Equal.trans(Nat, R.Stat(st2), R.Stat.go(R.Mem.cells(st), m2, Lg.St.first(st)), R.Stat(st),
        {(
          %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st), pr.st_store_next(st, 1n, c, v)) :
            {R.Stat.go(Nat.sub(U32.to_nat(_), U32.to_nat(Lg.St.first(st2))), Lg.St.cells(st2), Lg.St.first(st2)) ==
              R.Stat.go(R.Mem.cells(st), m2, Lg.St.first(st)) : Nat}
          %Equal.sym(U32, Lg.St.first(st2), Lg.St.first(st), pr.st_store_first(st, 1n, c, v)) :
            {R.Stat.go(Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(_)), Lg.St.cells(st2), _) ==
              R.Stat.go(R.Mem.cells(st), m2, Lg.St.first(st)) : Nat}
          Equal.cong(Cr.Cir.Cells, Nat, z => R.Stat.go(R.Mem.cells(st), z, Lg.St.first(st)), Lg.St.cells(st2), m2, ecells)) :
          {R.Stat(st2) == R.Stat.go(R.Mem.cells(st), m2, Lg.St.first(st)) : Nat}},
        pr.store1_stat_go(R.Mem.cells(st), m, c, v, Lg.St.first(st)))
      +hst = Equal.trans(Bool, Nat.is_le(R.Stat(st2), R.Stat(st)), Nat.is_le(R.Stat(st), R.Stat(st)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(z, R.Stat(st)), R.Stat(st2), R.Stat(st), estat), pr.nat_le_refl(R.Stat(st)))
      +hi = Equal.trans(Bool, I.ImgOK.agree(x, m, Lg.St.cells(st2)), I.ImgOK.agree(x, m, m2), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => I.ImgOK.agree(x, m, z), Lg.St.cells(st2), m2, ecells),
        I.img.store(x, m, c, 1n, v, hout))
      +b2 = K.bool.and_i(Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs), Hp.Agree(L, m, Lg.St.cells(st2)), hh, hag)
      +b3 = K.bool.and_i(Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && Hp.Agree(L, m, Lg.St.cells(st2)),
        U32.is_eq(Lg.St.next(st2), Lg.St.next(st)), b2, hnx)
      +b4 = K.bool.and_i(Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && Hp.Agree(L, m, Lg.St.cells(st2)) &&
        U32.is_eq(Lg.St.next(st2), Lg.St.next(st)), Nat.is_le(R.Stat(st2), R.Stat(st)), b3, hst)
      +q = K.bool.and_i(Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && Hp.Agree(L, m, Lg.St.cells(st2)) &&
        U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)),
        I.ImgOK.agree(x, m, Lg.St.cells(st2)), b4, hi)
      Lg.tot.if.go(funcs, False{}, Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
        Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))), Cr.Cir.Stmt.nop{},
        st, 0n, s2 => pr.inc_Q0(x, st, L, rs, fs, chs, c, d, t, s2), Lg.No, 1, ec,
        pr.tot_store(funcs, 1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)),
          st, 0n, s2 => pr.inc_Q0(x, st, L, rs, fs, chs, c, d, t, s2), c, v, hr, pr.inc_eval_add1(r, st, c, hr, hc), hc, q))))
  t0 = Lg.tot.if.go(funcs, False{}, Mc.M.ne(Mc.M.g(r), Mc.M.c(0)),
    Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))),
    Cr.Cir.Stmt.nop{}, st, 0n, s2 => pr.inc_Q0(x, st, L, rs, fs, chs, c, d, t, s2), Lg.No, 1, pr.inc_eval_ne(r, st, c, hr, hnz), t_inner)
  ts = pr.tot_same(funcs, Mc.M.inc(r), st, 0n, [], s2 => pr.inc_Q0(x, st, L, rs, fs, chs, c, d, t, s2), Lg.No, {==}, {==}, t0)
  Lg.tot.wk.go(funcs, False{}, Mc.M.inc(r), st, 0n, 0n, s2 => pr.inc_Q0(x, st, L, rs, fs, chs, c, d, t, s2) & {R.Same(st, s2, []) == True{} : Bool},
    s2 => {Hp.H(x, s2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(st, s2, L, []) &&
      U32.is_eq(Lg.St.next(s2), Lg.St.next(st)) && Nat.is_le(R.Stat(s2), R.Stat(st)) &&
      I.ImgOK.agree(x, m, Lg.St.cells(s2)) == True{} : Bool},
    Lg.No, Lg.No, {==}, s2 => p => pr.inc_post_pack(x, st, s2, L, rs, fs, chs, c, d, t, p), k => s2 => h => h, ts)

# =============================================================================
# Section 6D: R.pop.spec
# =============================================================================

def pr.cells_set_at_same(n: Nat, w: Word(n), m: Cr.Cir.Cells, +v1: Cr.Cir.Cell, +v2: Cr.Cir.Cell) ->
  {Cr.Cir.Cells.set.at(n, w, Cr.Cir.Cells.set.at(n, w, m, v1), v2) == Cr.Cir.Cells.set.at(n, w, m, v2) : Cr.Cir.Cells}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{bit, t}:
      match bit m:
        case False{} Cr.Cir.Cells.node{lo, hi}:
          Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{z, hi},
            Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, lo, v1), v2), Cr.Cir.Cells.set.at(p, t, lo, v2),
            pr.cells_set_at_same(p, t, lo, v1, v2))
        case True{} Cr.Cir.Cells.node{lo, hi}:
          Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{lo, z},
            Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, hi, v1), v2), Cr.Cir.Cells.set.at(p, t, hi, v2),
            pr.cells_set_at_same(p, t, hi, v1, v2))
        case False{} Cr.Cir.Cells.none{}:
          Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{z, Cr.Cir.Cells.none{}},
            Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, v1), v2), Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, v2),
            pr.cells_set_at_same(p, t, Cr.Cir.Cells.none{}, v1, v2))
        case True{} Cr.Cir.Cells.none{}:
          Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{Cr.Cir.Cells.none{}, z},
            Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, v1), v2), Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, v2),
            pr.cells_set_at_same(p, t, Cr.Cir.Cells.none{}, v1, v2))
        case False{} Cr.Cir.Cells.one{_}:
          Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{z, Cr.Cir.Cells.none{}},
            Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, v1), v2), Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, v2),
            pr.cells_set_at_same(p, t, Cr.Cir.Cells.none{}, v1, v2))
        case True{} Cr.Cir.Cells.one{_}:
          Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{Cr.Cir.Cells.none{}, z},
            Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, v1), v2), Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, v2),
            pr.cells_set_at_same(p, t, Cr.Cir.Cells.none{}, v1, v2))

def pr.cells_set_same(m: Cr.Cir.Cells, i: U32, +v1: Cr.Cir.Cell, +v2: Cr.Cir.Cell) ->
  {Cr.Cir.Cells.set(Cr.Cir.Cells.set(m, i, v1), i, v2) == Cr.Cir.Cells.set(m, i, v2) : Cr.Cir.Cells}:
  match i:
    case U32{w}:
      pr.cells_set_at_same(32n, w, m, v1, v2)

def pr.st_set_cells(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.cells(Lg.St.set(st, r, v)) == Lg.St.cells(st) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_set_is_cell(st: Cr.Cir.State, +r: Nat, +v: U32, +c: U32) ->
  {Lg.St.is_cell(Lg.St.set(st, r, v), c) == Lg.St.is_cell(st, c) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.list_get_some(xs: List<&2, U32>, r: Nat, +hlt: {Nat.is_lt(r, List.length(&2, U32, xs)) == True{} : Bool}) ->
  {List.get(&2, U32, xs, r) == Some{Maybe.default(&2, U32, List.get(&2, U32, xs, r), 0)} : Maybe<&2, U32>}:
  match xs r:
    case Nil{} 0n:
      K.bool.ff({None{} == Some{0} : Maybe<&2, U32>}, hlt)
    case Nil{} 1n+_:
      K.bool.ff({None{} == Some{0} : Maybe<&2, U32>}, hlt)
    case Con{_, _} 0n:
      {==}
    case Con{_, t} 1n+k:
      pr.list_get_some(t, k, hlt)

def pr.reg_some(st: Cr.Cir.State, +r: Nat, +hlt: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Lg.Reg(st, r) == Some{Lg.St.reg(st, r)} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{regs, _, _, _, _, _, _, _, _, _, _}:
      pr.list_get_some(regs, r, hlt)

def pr.pop_st(+st: Cr.Cir.State) -> Cr.Cir.State:
  +sp = Lg.St.reg(st, Mc.R.sp())
  +nxt = Hp.Fd(1n, Lg.St.cells(st), sp)
  R.Release.st(Lg.St.set(Lg.St.set(st, Mc.R.fr(), sp), Mc.R.sp(), nxt), sp)

def pr.pop_cell(+st: Cr.Cir.State) -> Cr.Cir.Cell:
  +m = Lg.St.cells(st)
  +sp = Lg.St.reg(st, Mc.R.sp())
  Cr.Cir.Cell.set(1n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, sp), Mc.K.free()), Lg.St.free(st))

def pr.pop_st_image(st: Cr.Cir.State) -> {Lg.St.image(pr.pop_st(st)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.pop_st_first(st: Cr.Cir.State) -> {Lg.St.first(pr.pop_st(st)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.pop_st_next(st: Cr.Cir.State) -> {Lg.St.next(pr.pop_st(st)) == Lg.St.next(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.pop_st_outn(st: Cr.Cir.State) -> {Lg.St.outn(pr.pop_st(st)) == Lg.St.outn(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.pop_st_out(st: Cr.Cir.State) -> {Lg.St.out(pr.pop_st(st)) == Lg.St.out(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.pop_st_cells(st: Cr.Cir.State) ->
  {Lg.St.cells(pr.pop_st(st)) == Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp()), pr.pop_cell(st)) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.pop_st_free(st: Cr.Cir.State) ->
  {Lg.St.free(pr.pop_st(st)) == Lg.St.reg(st, Mc.R.sp()) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.pop_st_nregs(st: Cr.Cir.State) -> {Lg.St.nregs(pr.pop_st(st)) == Lg.St.nregs(st) : Nat}:
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      +s0 = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +sp = Lg.St.reg(s0, Mc.R.sp())
      +nxt = Hp.Fd(1n, Lg.St.cells(s0), sp)
      +s1 = Lg.St.set(s0, Mc.R.fr(), sp)
      Equal.trans(Nat, Lg.St.nregs(Lg.St.set(s1, Mc.R.sp(), nxt)), Lg.St.nregs(s1), Lg.St.nregs(s0),
        Lg.nregs.set(s1, Mc.R.sp(), nxt), Lg.nregs.set(s0, Mc.R.fr(), sp))

def pr.pop_st_reg_sp(st: Cr.Cir.State, +enr: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}) ->
  {Lg.St.reg(pr.pop_st(st), Mc.R.sp()) == Hp.Fd(1n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())) : U32}:
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      +s0 = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +sp = Lg.St.reg(s0, Mc.R.sp())
      +nxt = Hp.Fd(1n, Lg.St.cells(s0), sp)
      +s1 = Lg.St.set(s0, Mc.R.fr(), sp)
      +enr1 = Equal.trans(Nat, Lg.St.nregs(s1), Lg.St.nregs(s0), Mc.Mach.regs(), Lg.nregs.set(s0, Mc.R.fr(), sp), enr)
      +hsp1 = Equal.trans(Bool, Nat.is_lt(Mc.R.sp(), Lg.St.nregs(s1)), Nat.is_lt(Mc.R.sp(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.sp(), z), Lg.St.nregs(s1), Mc.Mach.regs(), enr1), {==})
      Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(Lg.St.set(s1, Mc.R.sp(), nxt), Mc.R.sp()), Some{nxt},
        pr.st_set_reg_eq(s1, Mc.R.sp(), nxt, hsp1))

def pr.pop_exec(+funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State, +enr: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
  +hnz_sp: {U32.is_zero(Lg.St.reg(st, Mc.R.sp())) == False{} : Bool},
  +hic: {Lg.St.is_cell(st, Lg.St.reg(st, Mc.R.sp())) == True{} : Bool}) ->
  Lg.Tot.with(funcs, Mc.M.pop(), st, 0n, z => {z == pr.pop_st(st) : Cr.Cir.State}, Lg.No):
  +sp = Lg.St.reg(st, Mc.R.sp())
  +nxt = Hp.Fd(1n, Lg.St.cells(st), sp)
  +s1 = Lg.St.set(st, Mc.R.fr(), sp)
  +s2 = Lg.St.set(s1, Mc.R.sp(), nxt)
  +s3 = pr.pop_st(st)
  +hsp0 = Equal.trans(Bool, Nat.is_lt(Mc.R.sp(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.sp(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.sp(), z), Lg.St.nregs(st), Mc.Mach.regs(), enr), {==})
  +hfr0 = Equal.trans(Bool, Nat.is_lt(Mc.R.fr(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.fr(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.fr(), z), Lg.St.nregs(st), Mc.Mach.regs(), enr), {==})
  +enr1 = Equal.trans(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.fr(), sp), enr)
  +hsp1 = Equal.trans(Bool, Nat.is_lt(Mc.R.sp(), Lg.St.nregs(s1)), Nat.is_lt(Mc.R.sp(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.sp(), z), Lg.St.nregs(s1), Mc.Mach.regs(), enr1), {==})
  +egr_sp = pr.reg_some(st, Mc.R.sp(), hsp0)
  +egr_fr1 = pr.st_set_reg_eq(st, Mc.R.fr(), sp, hfr0)
  +egr_fr2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.fr()), Lg.Reg(s1, Mc.R.fr()), Some{sp},
    Lg.reg.set(s1, Mc.R.sp(), nxt, Mc.R.fr(), hsp1), egr_fr1)
  +hic1 = Equal.trans(Bool, Lg.St.is_cell(s1, sp), Lg.St.is_cell(st, sp), True{}, pr.st_set_is_cell(st, Mc.R.fr(), sp, sp), hic)
  +hic2 = Equal.trans(Bool, Lg.St.is_cell(s2, sp), Lg.St.is_cell(s1, sp), True{}, pr.st_set_is_cell(s1, Mc.R.sp(), nxt, sp), hic1)
  +ef1 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(1n, Mc.M.g(Mc.R.fr())), s1), Some{Hp.Fd(1n, Lg.St.cells(s1), sp)}, Some{nxt},
    pr.eval_field_g(1n, Mc.R.fr(), s1, sp, egr_fr1, hic1),
    Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Fd(1n, z, sp)}, Lg.St.cells(s1), Lg.St.cells(st), pr.st_set_cells(st, Mc.R.fr(), sp)))
  t_rel = Lg.tot.seq.go(funcs, False{}, Mc.M.release(Mc.R.fr()), Cr.Cir.Stmt.nop{}, s2, 0n, z => {z == s3 : Cr.Cir.State}, Lg.No,
    Lg.tot.wk.go(funcs, False{}, Mc.M.release(Mc.R.fr()), s2, 0n, 0n, z => {z == s3 : Cr.Cir.State},
      z => Lg.Tot.with(funcs, Cr.Cir.Stmt.nop{}, z, 0n, w => {w == s3 : Cr.Cir.State}, Lg.No),
      Lg.No, Lg.No, {==},
      z => ez => pr.tot_nop(funcs, z, 0n, w => {w == s3 : Cr.Cir.State}, ez), k => z => h => h,
      R.release.spec(funcs, s2, Mc.R.fr(), sp, egr_fr2, K.bool.and_i(Bool.not(U32.is_zero(sp)), Lg.St.is_cell(s2, sp), K.bool.not_f(U32.is_zero(sp), hnz_sp), hic2))))
  Lg.tot.seq.go(funcs, False{}, Mc.M.set(Mc.R.fr(), Mc.M.g(Mc.R.sp())),
    Mc.M.do([Mc.M.set(Mc.R.sp(), Mc.M.f(1n, Mc.M.g(Mc.R.fr()))), Mc.M.release(Mc.R.fr())]),
    st, 0n, z => {z == s3 : Cr.Cir.State}, Lg.No,
    pr.tot_set(funcs, Mc.R.fr(), Mc.M.g(Mc.R.sp()), st, 0n,
      z => Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.sp(), Mc.M.f(1n, Mc.M.g(Mc.R.fr()))), Mc.M.release(Mc.R.fr())]),
        z, 0n, w => {w == s3 : Cr.Cir.State}, Lg.No),
      sp, egr_sp, hfr0,
      Lg.tot.seq.go(funcs, False{}, Mc.M.set(Mc.R.sp(), Mc.M.f(1n, Mc.M.g(Mc.R.fr()))),
        Mc.M.do([Mc.M.release(Mc.R.fr())]), s1, 0n, z => {z == s3 : Cr.Cir.State}, Lg.No,
        pr.tot_set(funcs, Mc.R.sp(), Mc.M.f(1n, Mc.M.g(Mc.R.fr())), s1, 0n,
          z => Lg.Tot.with(funcs, Mc.M.do([Mc.M.release(Mc.R.fr())]), z, 0n, w => {w == s3 : Cr.Cir.State}, Lg.No),
          nxt, ef1, hsp1, t_rel))))

def pr.pop_fix(+x: Hp.Cx, +st: Cr.Cir.State,
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hlt: {U32.is_lt(Hp.Cx.im(x), Lg.St.reg(st, Mc.R.sp())) == True{} : Bool},
  +hic: {Lg.St.is_cell(st, Lg.St.reg(st, Mc.R.sp())) == True{} : Bool}) ->
  {Hp.Fix(x, pr.pop_st(st)) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +s3 = pr.pop_st(st)
  +enr = pr.fix_nregs(x, st, hfix)
  +ecells = pr.pop_st_cells(st)
  +eim = pr.pop_st_image(st)
  +efi = pr.pop_st_first(st)
  +enx = pr.pop_st_next(st)
  +eon = pr.pop_st_outn(st)
  +eou = pr.pop_st_out(st)
  +enr3 = pr.pop_st_nregs(st)
  +efr3 = pr.pop_st_free(st)
  +himgok3 = Equal.trans(Bool, Hp.ImgOK(x, Lg.St.cells(s3)), Hp.ImgOK(x, Cr.Cir.Cells.set(m, sp, pr.pop_cell(st))), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.ImgOK(x, z), Lg.St.cells(s3), Cr.Cir.Cells.set(m, sp, pr.pop_cell(st)), ecells),
    I.img.frame(x, m, Cr.Cir.Cells.set(m, sp, pr.pop_cell(st)), pr.fix_img(x, st, hfix), I.img.put(x, m, sp, pr.pop_cell(st), hlt)))
  +h10 = K.bool.or_r(U32.is_zero(Lg.St.free(s3)),
    Lg.St.is_cell(s3, Lg.St.free(s3)),
    Equal.trans(Bool, Lg.St.is_cell(s3, Lg.St.free(s3)), Lg.St.is_cell(s3, sp), True{},
      Equal.cong(U32, Bool, z => Lg.St.is_cell(s3, z), Lg.St.free(s3), sp, efr3),
      Equal.trans(Bool, Lg.St.is_cell(s3, sp), Lg.St.is_cell(st, sp), True{}, pr.put_is_cell_eq(st, s3, sp, eim, efi, enx), hic)))
  pr.mk_fix(x, s3, himgok3,
    Equal.trans(Bool, U32.is_eq(Hp.Cx.im(x), Lg.St.image(s3)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), True{},
      Equal.cong(U32, Bool, z => U32.is_eq(Hp.Cx.im(x), z), Lg.St.image(s3), Lg.St.image(st), eim),
      K.bool.and_r(Hp.ImgOK(x, m), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), pr.fix_2(x, st, hfix))),
    Equal.trans(Bool, U32.is_eq(Hp.Cx.fi(x), Lg.St.first(s3)), U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), True{},
      Equal.cong(U32, Bool, z => U32.is_eq(Hp.Cx.fi(x), z), Lg.St.first(s3), Lg.St.first(st), efi),
      K.bool.and_r(Hp.ImgOK(x, m) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), pr.fix_3(x, st, hfix))),
    pr.fix_im_lt_fi(x, st, hfix),
    Equal.trans(Bool, U32.is_le(Hp.Cx.fi(x), Lg.St.next(s3)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), True{},
      Equal.cong(U32, Bool, z => U32.is_le(Hp.Cx.fi(x), z), Lg.St.next(s3), Lg.St.next(st), enx), pr.fix_fi_le_next(x, st, hfix)),
    Equal.trans(Bool, U32.is_le(Lg.St.next(s3), 268435456), U32.is_le(Lg.St.next(st), 268435456), True{},
      Equal.cong(U32, Bool, z => U32.is_le(z, 268435456), Lg.St.next(s3), Lg.St.next(st), enx), pr.fix_cap(x, st, hfix)),
    Equal.cong(Nat, Bool, z => Nat.is_eq(z, Mc.Mach.regs()), Lg.St.nregs(s3), Mc.Mach.regs(),
      Equal.trans(Nat, Lg.St.nregs(s3), Lg.St.nregs(st), Mc.Mach.regs(), enr3, enr)),
    Equal.cong(U32, Bool, z => U32.is_zero(z), Lg.St.outn(s3), 0,
      Equal.trans(U32, Lg.St.outn(s3), Lg.St.outn(st), 0, eon, pr.fix_outn(x, st, hfix))),
    Equal.trans(Bool, Hp.V.no_out(Lg.St.out(s3)), Hp.V.no_out(Lg.St.out(st)), True{},
      Equal.cong(List<&2, Word(8n)>, Bool, z => Hp.V.no_out(z), Lg.St.out(s3), Lg.St.out(st), eou), pr.fix_no_out(x, st, hfix)),
    h10)

def pr.pop_part(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hmsp: {K.Mem(L, Lg.St.reg(st, Mc.R.sp())) == True{} : Bool},
  +hown_sp: {Hp.V.own(x, st, Lg.St.reg(st, Mc.R.sp())) == True{} : Bool}) ->
  {Hp.Part(x, pr.pop_st(st), pr.rm_u32(L, Lg.St.reg(st, Mc.R.sp()))) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +s3 = pr.pop_st(st)
  +L2 = pr.rm_u32(L, sp)
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +enx = pr.pop_st_next(st)
  +ecells = pr.pop_st_cells(st)
  +efr3 = pr.pop_st_free(st)
  +vc = pr.pop_cell(st)
  +m3 = Cr.Cir.Cells.set(m, sp, vc)
  +hfinx = pr.fix_fi_le_next(x, st, hfix)
  +himfi = pr.fix_im_lt_fi(x, st, hfix)
  +hnz_sp = pr.u32_ne_sym(0, sp, pr.u32_ne_of_lt(0, sp,
    pr.u32_lt_le_trans(0, Hp.Cx.fi(x), sp,
      pr.u32_lt_of_nat(0, Hp.Cx.fi(x), N.le_trans(1n, 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)),
        N.le_zero(U32.to_nat(Hp.Cx.im(x))), pr.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), himfi))),
      K.bool.and_l(U32.is_le(Hp.Cx.fi(x), sp), U32.is_lt(sp, Lg.St.next(st)), hown_sp))))
  pr.part_elim(Hp.V.free(st), x, st, L, {Hp.Part(x, s3, L2) == True{} : Bool}, hpart,
    F => efree => hnd => hown => hlen => (
      +hnmF = K.bool.case(K.Mem(F, sp), {K.Mem(F, sp) == False{} : Bool},
        ht => Empty.absurd({K.Mem(F, sp) == False{} : Bool}, pr.nodup_app_disj(L, F, sp, hnd, hmsp, ht)), hf => hf)
      +eL_len = pr.rm_len_mem(L, sp, hmsp)
      +elen_app = Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, L2, Con{sp, F})),
        Nat.add(List.length(&2, U32, L2), 1n+List.length(&2, U32, F)),
        List.length(&2, U32, List.append(&2, U32, L, F)),
        pr.len_app(L2, Con{sp, F}),
        Equal.trans(Nat, Nat.add(List.length(&2, U32, L2), 1n+List.length(&2, U32, F)),
          Nat.add(1n+List.length(&2, U32, L2), List.length(&2, U32, F)),
          List.length(&2, U32, List.append(&2, U32, L, F)),
          N.add_succ_r(List.length(&2, U32, L2), List.length(&2, U32, F)),
          Equal.trans(Nat, Nat.add(1n+List.length(&2, U32, L2), List.length(&2, U32, F)),
            Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)),
            List.length(&2, U32, List.append(&2, U32, L, F)),
            Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, U32, F)), 1n+List.length(&2, U32, L2), List.length(&2, U32, L), eL_len),
            Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, L, F)), Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)), pr.len_app(L, F)))))
      +eall_eq = K.nat.is_eq_ok(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), hlen)
      +hF1_le = N.le_trans(1n+List.length(&2, U32, F), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), U32.to_nat(Lg.St.next(st)),
        N.le_rw_r(1n+List.length(&2, U32, F), List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), eall_eq,
          N.le_rw_r(1n+List.length(&2, U32, F), List.length(&2, U32, List.append(&2, U32, L2, Con{sp, F})), List.length(&2, U32, List.append(&2, U32, L, F)), elen_app,
            N.le_rw_r(1n+List.length(&2, U32, F), Nat.add(List.length(&2, U32, L2), 1n+List.length(&2, U32, F)), List.length(&2, U32, List.append(&2, U32, L2, Con{sp, F})),
              Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, L2, Con{sp, F})), Nat.add(List.length(&2, U32, L2), 1n+List.length(&2, U32, F)), pr.len_app(L2, Con{sp, F})),
              N.le_add_l(List.length(&2, U32, L2), 1n+List.length(&2, U32, F))))),
        N.le_rw_r(Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
          Nat.add(U32.to_nat(Hp.Cx.fi(x)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), U32.to_nat(Lg.St.next(st)),
          pr.nat_sub_add(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)), pr.u32_le_nat(Hp.Cx.fi(x), Lg.St.next(st), hfinx)),
          N.le_add_l(U32.to_nat(Hp.Cx.fi(x)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))))))
      +hf_exact = pr.free_list_put_outside(List.length(&2, U32, F), m, Lg.St.free(st), sp, vc, F,
        pr.free_list_exact(U32.to_nat(Lg.St.next(st)), m, Lg.St.free(st), F, efree), hnmF)
      +eg_sp = pr.cells_get_set_same(m, sp, vc)
      +ef0_sp = Equal.trans(U32, Hp.Fd(0n, m3, sp), Cr.Cir.Cell.get(0n, vc), Mc.K.free(),
        Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m3, sp), vc, eg_sp),
        Equal.trans(U32, Cr.Cir.Cell.get(0n, vc), Cr.Cir.Cell.get(0n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, sp), Mc.K.free())), Mc.K.free(),
          Lg.cell.get_set(1n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, sp), Mc.K.free()), Lg.St.free(st), 0n, {==}, {==}),
          Lg.cell.get_set(0n, Cr.Cir.Cells.get(m, sp), Mc.K.free(), 0n, {==}, {==})))
      +ef1_sp = Equal.trans(U32, Hp.Fd(1n, m3, sp), Cr.Cir.Cell.get(1n, vc), Lg.St.free(st),
        Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m3, sp), vc, eg_sp),
        Lg.cell.get_set(1n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, sp), Mc.K.free()), Lg.St.free(st), 1n, {==}, {==}))
      +hf_step = {(
        %Equal.sym(Bool, U32.is_zero(sp), False{}, hnz_sp) :
          {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m3, sp), Mc.K.free()), sp, Hp.Free.list(List.length(&2, U32, F), m3, Hp.Fd(1n, m3, sp))) == Some{Con{sp, F}} : Maybe<&2, List<&2, U32>>}
        %Equal.sym(U32, Hp.Fd(0n, m3, sp), Mc.K.free(), ef0_sp) :
          {Hp.V.free.step(False{}, U32.is_eq(U32.and(_, 63), Mc.K.free()), sp, Hp.Free.list(List.length(&2, U32, F), m3, Hp.Fd(1n, m3, sp))) == Some{Con{sp, F}} : Maybe<&2, List<&2, U32>>}
        %Equal.sym(U32, Hp.Fd(1n, m3, sp), Lg.St.free(st), ef1_sp) :
          {Hp.V.cons(sp, Hp.Free.list(List.length(&2, U32, F), m3, _)) == Some{Con{sp, F}} : Maybe<&2, List<&2, U32>>}
        Equal.cong(Maybe<&2, List<&2, U32>>, Maybe<&2, List<&2, U32>>, z => Hp.V.cons(sp, z),
          Hp.Free.list(List.length(&2, U32, F), m3, Lg.St.free(st)), Some{F}, hf_exact)) :
        {Hp.Free.list(1n+List.length(&2, U32, F), m3, sp) == Some{Con{sp, F}} : Maybe<&2, List<&2, U32>>}}
      +efree3 = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.free(s3), Hp.Free.list(U32.to_nat(Lg.St.next(st)), m3, sp), Some{Con{sp, F}},
        {(
          %Equal.sym(U32, Lg.St.next(s3), Lg.St.next(st), enx) :
            {Hp.Free.list(U32.to_nat(_), Lg.St.cells(s3), Lg.St.free(s3)) == Hp.Free.list(U32.to_nat(Lg.St.next(st)), m3, sp) : Maybe<&2, List<&2, U32>>}
          %Equal.sym(Cr.Cir.Cells, Lg.St.cells(s3), m3, ecells) :
            {Hp.Free.list(U32.to_nat(Lg.St.next(st)), _, Lg.St.free(s3)) == Hp.Free.list(U32.to_nat(Lg.St.next(st)), m3, sp) : Maybe<&2, List<&2, U32>>}
          Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(U32.to_nat(Lg.St.next(st)), m3, z), Lg.St.free(s3), sp, efr3)) :
          {Hp.V.free(s3) == Hp.Free.list(U32.to_nat(Lg.St.next(st)), m3, sp) : Maybe<&2, List<&2, U32>>}},
        pr.free_list_le(1n+List.length(&2, U32, F), U32.to_nat(Lg.St.next(st)), m3, sp, Con{sp, F}, hf_step, hF1_le))
      +all3 = List.append(&2, U32, L2, Con{sp, F})
      +hnd3 = pr.rm_nodup_app(L, F, sp, hnd, hmsp)
      +hown3 = Equal.trans(Bool, Hp.V.all.own(all3, x, s3), Hp.V.all.own(all3, x, st), True{},
        pr.put_all_own_eq(all3, x, st, s3, enx), pr.rm_all_own_app(L, F, sp, x, st, hown, hmsp))
      +hlen3 = Equal.trans(Bool, Nat.is_eq(List.length(&2, U32, all3), Nat.sub(U32.to_nat(Lg.St.next(s3)), U32.to_nat(Hp.Cx.fi(x)))),
        Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), True{},
        {(
          %Equal.sym(Nat, List.length(&2, U32, all3), List.length(&2, U32, List.append(&2, U32, L, F)), elen_app) :
            {Nat.is_eq(_, Nat.sub(U32.to_nat(Lg.St.next(s3)), U32.to_nat(Hp.Cx.fi(x)))) ==
              Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))) : Bool}
          Equal.cong(U32, Bool, z => Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(z), U32.to_nat(Hp.Cx.fi(x)))),
            Lg.St.next(s3), Lg.St.next(st), enx)) :
          {Nat.is_eq(List.length(&2, U32, all3), Nat.sub(U32.to_nat(Lg.St.next(s3)), U32.to_nat(Hp.Cx.fi(x)))) ==
            Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))) : Bool}}, hlen)
      Equal.trans(Bool, Hp.Part.of(Hp.V.free(s3), x, s3, L2), Hp.Part.of(Some{Con{sp, F}}, x, s3, L2), True{},
        Equal.cong(Maybe<&2, List<&2, U32>>, Bool, z => Hp.Part.of(z, x, s3, L2), Hp.V.free(s3), Some{Con{sp, F}}, efree3),
        K.bool.and_i(Hp.V.nodup(all3) && Hp.V.all.own(all3, x, s3),
          Nat.is_eq(List.length(&2, U32, all3), Nat.sub(U32.to_nat(Lg.St.next(s3)), U32.to_nat(Hp.Cx.fi(x)))),
          K.bool.and_i(Hp.V.nodup(all3), Hp.V.all.own(all3, x, s3), hnd3, hown3), hlen3))))

def pr.cnt_go_mem(cs: List<&2, U32>, +m: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +q: U32,
  +hcnt: {Hp.Cnt.go(cs, m, L, rs) == True{} : Bool}, +hm: {K.Mem(cs, q) == True{} : Bool}) ->
  {Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))) == True{} : Bool}, hm)
    case Con{+c, +rest}:
      +h1 = K.bool.and_l(Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))),
        Hp.Cnt.go(rest, m, L, rs), hcnt)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))),
        Hp.Cnt.go(rest, m, L, rs), hcnt)
      pr.or_elim(U32.is_eq(c, q), K.Mem(rest, q),
        {Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))) == True{} : Bool}, hm,
        heq => Equal.trans(Bool,
          Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))),
          Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))), True{},
          Equal.cong(U32, Bool, z => Bool.not(Hp.V.counted(m, z)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, z)), Nat.add(Hp.V.refs(L, m, z), Hp.Rt.count(rs, z))),
            q, c, Equal.sym(U32, c, q, pr.u32_eq_ok(c, q, heq))), h1),
        hmr => pr.cnt_go_mem(rest, m, L, rs, q, hr, hmr))

def pr.pop_cnt(cs: List<&2, U32>, +m: Cr.Cir.Cells, +m3: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +sp: U32, +vc: Cr.Cir.Cell, +kind: A.FK, +a: Bk.Term, +b: Bk.Term,
  +ecells: {m3 == Cr.Cir.Cells.set(m, sp, vc) : Cr.Cir.Cells},
  +hsub: {R.Live.sub(cs, L) == True{} : Bool},
  +hnm_cs: {K.Mem(cs, sp) == False{} : Bool},
  +hnm_L2: {K.Mem(pr.rm_u32(L, sp), sp) == False{} : Bool},
  +hmsp: {K.Mem(L, sp) == True{} : Bool},
  +ep_sp: {Hp.Ptrs(m, sp) == pr.fk_ptrs_vals(kind, Hp.Fd(2n, m, sp), Hp.Fd(3n, m, sp)) : List<&2, U32>},
  +hcnt: {Hp.Cnt(m, L, rs) == True{} : Bool}) ->
  {Hp.Cnt.go(cs, m3, pr.rm_u32(L, sp), R.Push.rts.of(kind, Hp.Fd(2n, m, sp), Hp.Fd(3n, m, sp), a, b, rs)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      +L2 = pr.rm_u32(L, sp)
      +ca = Hp.Fd(2n, m, sp)
      +cb = Hp.Fd(3n, m, sp)
      +rs3 = R.Push.rts.of(kind, ca, cb, a, b, rs)
      +hmq = K.bool.and_l(K.Mem(L, q), R.Live.sub(rest, L), hsub)
      +hsubr = K.bool.and_r(K.Mem(L, q), R.Live.sub(rest, L), hsub)
      +hne = pr.u32_ne_sym(q, sp, pr.or_f_l(U32.is_eq(q, sp), K.Mem(rest, sp), hnm_cs))
      +hnmr = pr.or_f_r(U32.is_eq(q, sp), K.Mem(rest, sp), hnm_cs)
      +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m3, q), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, sp, vc), q), Cr.Cir.Cells.get(m, q),
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, q), m3, Cr.Cir.Cells.set(m, sp, vc), ecells),
        pr.cells_get_set_ne(m, sp, vc, q, hne))
      +ef0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m3, q), Cr.Cir.Cells.get(m, q), eg)
      +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m3, q), Cr.Cir.Cells.get(m, q), eg)
      +ect = Equal.cong(U32, Bool, z => U32.is_lt(U32.and(z, 63), 25) && Bool.not(U32.is_ne(U32.and(z, Mc.F.static()), 0)) && Bool.not(U32.is_ne(U32.and(z, Mc.F.build()), 0)),
        Hp.Fd(0n, m3, q), Hp.Fd(0n, m, q), ef0)
      +erefs = pr.put_refs_eq(L2, m, m3, sp, vc, q, ecells, hnm_L2)
      +esum = Equal.trans(Nat, Nat.add(Hp.V.refs(L2, m3, q), Hp.Rt.count(rs3, q)),
        Nat.add(Hp.V.refs(L2, m, q), Nat.add(Hp.V.occ(Hp.Ptrs(m, sp), q), Hp.Rt.count(rs, q))),
        Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q)),
        {(
          %Equal.sym(Nat, Hp.V.refs(L2, m3, q), Hp.V.refs(L2, m, q), erefs) :
            {Nat.add(_, Hp.Rt.count(rs3, q)) == Nat.add(Hp.V.refs(L2, m, q), Nat.add(Hp.V.occ(Hp.Ptrs(m, sp), q), Hp.Rt.count(rs, q))) : Nat}
          Equal.cong(Nat, Nat, z => Nat.add(Hp.V.refs(L2, m, q), z), Hp.Rt.count(rs3, q), Nat.add(Hp.V.occ(Hp.Ptrs(m, sp), q), Hp.Rt.count(rs, q)),
            Equal.trans(Nat, Hp.Rt.count(rs3, q), Nat.add(Hp.V.occ(pr.fk_ptrs_vals(kind, ca, cb), q), Hp.Rt.count(rs, q)),
              Nat.add(Hp.V.occ(Hp.Ptrs(m, sp), q), Hp.Rt.count(rs, q)),
              Equal.sym(Nat, Nat.add(Hp.V.occ(pr.fk_ptrs_vals(kind, ca, cb), q), Hp.Rt.count(rs, q)), Hp.Rt.count(rs3, q), pr.push_rts_count(kind, ca, cb, a, b, rs, q)),
              Equal.cong(List<&2, U32>, Nat, z => Nat.add(Hp.V.occ(z, q), Hp.Rt.count(rs, q)), pr.fk_ptrs_vals(kind, ca, cb), Hp.Ptrs(m, sp),
                Equal.sym(List<&2, U32>, Hp.Ptrs(m, sp), pr.fk_ptrs_vals(kind, ca, cb), ep_sp))))) :
          {Nat.add(Hp.V.refs(L2, m3, q), Hp.Rt.count(rs3, q)) == Nat.add(Hp.V.refs(L2, m, q), Nat.add(Hp.V.occ(Hp.Ptrs(m, sp), q), Hp.Rt.count(rs, q))) : Nat}},
        Equal.trans(Nat, Nat.add(Hp.V.refs(L2, m, q), Nat.add(Hp.V.occ(Hp.Ptrs(m, sp), q), Hp.Rt.count(rs, q))),
          Nat.add(Nat.add(Hp.V.occ(Hp.Ptrs(m, sp), q), Hp.V.refs(L2, m, q)), Hp.Rt.count(rs, q)),
          Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q)),
          Equal.trans(Nat, Nat.add(Hp.V.refs(L2, m, q), Nat.add(Hp.V.occ(Hp.Ptrs(m, sp), q), Hp.Rt.count(rs, q))),
            Nat.add(Nat.add(Hp.V.refs(L2, m, q), Hp.V.occ(Hp.Ptrs(m, sp), q)), Hp.Rt.count(rs, q)),
            Nat.add(Nat.add(Hp.V.occ(Hp.Ptrs(m, sp), q), Hp.V.refs(L2, m, q)), Hp.Rt.count(rs, q)),
            Equal.sym(Nat, Nat.add(Nat.add(Hp.V.refs(L2, m, q), Hp.V.occ(Hp.Ptrs(m, sp), q)), Hp.Rt.count(rs, q)),
              Nat.add(Hp.V.refs(L2, m, q), Nat.add(Hp.V.occ(Hp.Ptrs(m, sp), q), Hp.Rt.count(rs, q))),
              pr.nat_add_assoc(Hp.V.refs(L2, m, q), Hp.V.occ(Hp.Ptrs(m, sp), q), Hp.Rt.count(rs, q))),
            Equal.cong(Nat, Nat, z => Nat.add(z, Hp.Rt.count(rs, q)), Nat.add(Hp.V.refs(L2, m, q), Hp.V.occ(Hp.Ptrs(m, sp), q)),
              Nat.add(Hp.V.occ(Hp.Ptrs(m, sp), q), Hp.V.refs(L2, m, q)), pr.nat_add_comm(Hp.V.refs(L2, m, q), Hp.V.occ(Hp.Ptrs(m, sp), q)))),
          Equal.cong(Nat, Nat, z => Nat.add(z, Hp.Rt.count(rs, q)), Nat.add(Hp.V.occ(Hp.Ptrs(m, sp), q), Hp.V.refs(L2, m, q)), Hp.V.refs(L, m, q),
            Equal.sym(Nat, Hp.V.refs(L, m, q), Nat.add(Hp.V.occ(Hp.Ptrs(m, sp), q), Hp.V.refs(L2, m, q)), pr.rm_refs(L, m, sp, q, hmsp)))))
      +h1 = Equal.trans(Bool,
        Bool.not(Hp.V.counted(m3, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m3, q)), Nat.add(Hp.V.refs(L2, m3, q), Hp.Rt.count(rs3, q))),
        Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))), True{},
        {(
          %Equal.sym(Bool, Hp.V.counted(m3, q), Hp.V.counted(m, q), ect) :
            {Bool.not(_) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m3, q)), Nat.add(Hp.V.refs(L2, m3, q), Hp.Rt.count(rs3, q))) ==
              Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))) : Bool}
          %Equal.sym(U32, Hp.Fd(1n, m3, q), Hp.Fd(1n, m, q), ef1) :
            {Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(_), Nat.add(Hp.V.refs(L2, m3, q), Hp.Rt.count(rs3, q))) ==
              Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))) : Bool}
          Equal.cong(Nat, Bool, z => Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), z),
            Nat.add(Hp.V.refs(L2, m3, q), Hp.Rt.count(rs3, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q)), esum)) :
          {Bool.not(Hp.V.counted(m3, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m3, q)), Nat.add(Hp.V.refs(L2, m3, q), Hp.Rt.count(rs3, q))) ==
            Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))) : Bool}},
        pr.cnt_go_mem(L, m, L, rs, q, hcnt, hmq))
      K.bool.and_i(Bool.not(Hp.V.counted(m3, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m3, q)), Nat.add(Hp.V.refs(L2, m3, q), Hp.Rt.count(rs3, q))),
        Hp.Cnt.go(rest, m3, L2, rs3), h1, pr.pop_cnt(rest, m, m3, L, rs, sp, vc, kind, a, b, ecells, hsubr, hnmr, hnm_L2, hmsp, ep_sp, hcnt))

def pr.clo_go_mem(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +q: U32,
  +hclo: {Hp.Clo.go(cs, x, st, L) == True{} : Bool}, +hm: {K.Mem(cs, q) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), q), x, st, L) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), q), x, st, L) == True{} : Bool}, hm)
    case Con{+c, +rest}:
      +h1 = K.bool.and_l(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      +hr = K.bool.and_r(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      pr.or_elim(U32.is_eq(c, q), K.Mem(rest, q), {Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), q), x, st, L) == True{} : Bool}, hm,
        heq => Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), q), x, st, L), Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L), True{},
          Equal.cong(U32, Bool, z => Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), z), x, st, L), q, c, Equal.sym(U32, c, q, pr.u32_eq_ok(c, q, heq))), h1),
        hmr => pr.clo_go_mem(rest, x, st, L, q, hr, hmr))

def pr.pop_all_in_rm(ps: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +s3: Cr.Cir.State, +L: List<&2, U32>, +sp: U32, +vc: Cr.Cir.Cell,
  +ecells: {Lg.St.cells(s3) == Cr.Cir.Cells.set(Lg.St.cells(st), sp, vc) : Cr.Cir.Cells},
  +hlt: {U32.is_lt(Hp.Cx.im(x), sp) == True{} : Bool},
  +hin: {Hp.V.all.in(ps, x, st, L) == True{} : Bool},
  +hnm: {K.Mem(ps, sp) == False{} : Bool}) ->
  {Hp.V.all.in(ps, x, s3, pr.rm_u32(L, sp)) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +L2 = pr.rm_u32(L, sp)
      +h1 = K.bool.and_l(Hp.V.in(x, st, L, p), Hp.V.all.in(rest, x, st, L), hin)
      +hr = K.bool.and_r(Hp.V.in(x, st, L, p), Hp.V.all.in(rest, x, st, L), hin)
      +hne = pr.u32_ne_sym(p, sp, pr.or_f_l(U32.is_eq(p, sp), K.Mem(rest, sp), hnm))
      +hnmr = pr.or_f_r(U32.is_eq(p, sp), K.Mem(rest, sp), hnm)
      +hp = pr.or_elim(K.Mem(L, p), Hp.V.img(x, Lg.St.cells(st), p), {Hp.V.in(x, s3, L2, p) == True{} : Bool}, h1,
        hml => K.bool.or_l(K.Mem(L2, p), Hp.V.img(x, Lg.St.cells(s3), p),
          Equal.trans(Bool, K.Mem(L2, p), K.Mem(L, p), True{}, pr.rm_mem_ne(L, sp, p, hne), hml)),
        himg => K.bool.or_r(K.Mem(L2, p), Hp.V.img(x, Lg.St.cells(s3), p),
          Equal.trans(Bool, Hp.V.img(x, Lg.St.cells(s3), p), Hp.V.img(x, Lg.St.cells(st), p), True{},
            pr.put_img_eq(x, Lg.St.cells(st), Lg.St.cells(s3), sp, vc, p, ecells, hlt), himg)))
      K.bool.and_i(Hp.V.in(x, s3, L2, p), Hp.V.all.in(rest, x, s3, L2), hp, pr.pop_all_in_rm(rest, x, st, s3, L, sp, vc, ecells, hlt, hr, hnmr))

def pr.pop_clo(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +s3: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fr: A.AF, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +sp: U32, +vc: Cr.Cir.Cell,
  +ecells: {Lg.St.cells(s3) == Cr.Cir.Cells.set(Lg.St.cells(st), sp, vc) : Cr.Cir.Cells},
  +hlt: {U32.is_lt(Hp.Cx.im(x), sp) == True{} : Bool},
  +hns_sp: {Hp.Fl(Lg.St.cells(st), sp, Mc.F.static()) == False{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool},
  +hs: {Hp.H(x, st, L, rs, Con{fr, fs}, chs) == True{} : Bool},
  +hsub: {R.Live.sub(cs, L) == True{} : Bool},
  +hnm_cs: {K.Mem(cs, sp) == False{} : Bool}) ->
  {Hp.Clo.go(cs, x, s3, pr.rm_u32(L, sp)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      +m = Lg.St.cells(st)
      +m3 = Lg.St.cells(s3)
      +L2 = pr.rm_u32(L, sp)
      +hmq = K.bool.and_l(K.Mem(L, q), R.Live.sub(rest, L), hsub)
      +hsubr = K.bool.and_r(K.Mem(L, q), R.Live.sub(rest, L), hsub)
      +hne = pr.u32_ne_sym(q, sp, pr.or_f_l(U32.is_eq(q, sp), K.Mem(rest, sp), hnm_cs))
      +hnmr = pr.or_f_r(U32.is_eq(q, sp), K.Mem(rest, sp), hnm_cs)
      +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m3, q), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, sp, vc), q), Cr.Cir.Cells.get(m, q),
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, q), m3, Cr.Cir.Cells.set(m, sp, vc), ecells),
        pr.cells_get_set_ne(m, sp, vc, q, hne))
      +ep = Equal.cong(Cr.Cir.Cell, List<&2, U32>, z => pr.cell_ptrs(z), Cr.Cir.Cells.get(m3, q), Cr.Cir.Cells.get(m, q), eg)
      +hclo0 = pr.h_elim(x, st, L, rs, Con{fr, fs}, chs, {Hp.Clo(x, st, L) == True{} : Bool}, hs, _ => _ => hc => _ => _ => _ => _ => hc)
      +hin_q = pr.clo_go_mem(L, x, st, L, q, hclo0, hmq)
      +hnm_q = pr.live_ptr_ne_sp(x, st, L, rs, Con{fr, fs}, chs, q, sp, hs, hmq, hns_sp, hge25)
      +h1 = Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(m3, q), x, s3, L2), Hp.V.all.in(Hp.Ptrs(m, q), x, s3, L2), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s3, L2), Hp.Ptrs(m3, q), Hp.Ptrs(m, q), ep),
        pr.pop_all_in_rm(Hp.Ptrs(m, q), x, st, s3, L, sp, vc, ecells, hlt, hin_q, hnm_q))
      K.bool.and_i(Hp.V.all.in(Hp.Ptrs(m3, q), x, s3, L2), Hp.Clo.go(rest, x, s3, L2), h1,
        pr.pop_clo(rest, x, st, s3, L, rs, fr, fs, chs, sp, vc, ecells, hlt, hns_sp, hge25, hs, hsubr, hnmr))

def pr.pop_rt_one(+x: Hp.Cx, +st: Cr.Cir.State, +s3: Cr.Cir.State, +L: List<&2, U32>, +sp: U32, +vc: Cr.Cir.Cell,
  +c: U32, +d: Nat, +t: Bk.Term,
  +eim: {Lg.St.image(s3) == Lg.St.image(st) : U32},
  +efi: {Lg.St.first(s3) == Lg.St.first(st) : U32},
  +enx: {Lg.St.next(s3) == Lg.St.next(st) : U32},
  +ecells: {Lg.St.cells(s3) == Cr.Cir.Cells.set(Lg.St.cells(st), sp, vc) : Cr.Cir.Cells},
  +hlt: {U32.is_lt(Hp.Cx.im(x), sp) == True{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool},
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hin: {Hp.V.in(x, st, L, c) == True{} : Bool},
  +hha: {Hp.V.held.at(x, st, c, d, t) == True{} : Bool}) ->
  {(Hp.V.own(x, s3, c) || Hp.V.img(x, Lg.St.cells(s3), c)) && Lg.St.is_cell(s3, c) && Hp.V.held.at(x, s3, c, d, t) == True{} : Bool}:
  +hoi = pr.in_to_own_or_img(x, st, L, c, hroom, hin)
  +hic = pr.in_is_cell(x, st, L, c, hroom, hin)
  +hoi3 = Equal.trans(Bool, Hp.V.own(x, s3, c) || Hp.V.img(x, Lg.St.cells(s3), c), Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c), True{},
    {(
      %Equal.sym(Bool, Hp.V.own(x, s3, c), Hp.V.own(x, st, c), pr.put_own_eq(x, st, s3, c, enx)) :
        {Bool.or(_, Hp.V.img(x, Lg.St.cells(s3), c)) == Bool.or(Hp.V.own(x, st, c), Hp.V.img(x, Lg.St.cells(st), c)) : Bool}
      Equal.cong(Bool, Bool, z => Bool.or(Hp.V.own(x, st, c), z), Hp.V.img(x, Lg.St.cells(s3), c), Hp.V.img(x, Lg.St.cells(st), c),
        pr.put_img_eq(x, Lg.St.cells(st), Lg.St.cells(s3), sp, vc, c, ecells, hlt))) :
      {Bool.or(Hp.V.own(x, s3, c), Hp.V.img(x, Lg.St.cells(s3), c)) == Bool.or(Hp.V.own(x, st, c), Hp.V.img(x, Lg.St.cells(st), c)) : Bool}}, hoi)
  +hic3 = Equal.trans(Bool, Lg.St.is_cell(s3, c), Lg.St.is_cell(st, c), True{}, pr.put_is_cell_eq(st, s3, c, eim, efi, enx), hic)
  +hha3 = pr.put_held_at(x, st, s3, sp, vc, c, d, t, enx, ecells, hge25, hha)
  K.bool.and_i((Hp.V.own(x, s3, c) || Hp.V.img(x, Lg.St.cells(s3), c)) && Lg.St.is_cell(s3, c), Hp.V.held.at(x, s3, c, d, t),
    K.bool.and_i(Hp.V.own(x, s3, c) || Hp.V.img(x, Lg.St.cells(s3), c), Lg.St.is_cell(s3, c), hoi3, hic3), hha3)

def pr.pop_rts_of(kind: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +s3: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +sp: U32, +vc: Cr.Cir.Cell, +ca: U32, +cb: U32, +a: Bk.Term, +b: Bk.Term,
  +eim: {Lg.St.image(s3) == Lg.St.image(st) : U32},
  +efi: {Lg.St.first(s3) == Lg.St.first(st) : U32},
  +enx: {Lg.St.next(s3) == Lg.St.next(st) : U32},
  +ecells: {Lg.St.cells(s3) == Cr.Cir.Cells.set(Lg.St.cells(st), sp, vc) : Cr.Cir.Cells},
  +hlt: {U32.is_lt(Hp.Cx.im(x), sp) == True{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool},
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hrts3: {Hp.Rts(rs, x, s3) == True{} : Bool},
  +hin_p: {Hp.V.all.in(pr.fk_ptrs_vals(kind, ca, cb), x, st, L) == True{} : Bool},
  +ha: {Hp.V.held.at(x, st, ca, Hp.V.FK.depth(kind), a) == True{} : Bool},
  +hb: {Hp.V.frame.b(kind, x, st, cb, b) == True{} : Bool}) ->
  {Hp.Rts(R.Push.rts.of(kind, ca, cb, a, b, rs), x, s3) == True{} : Bool}:
  match kind:
    case A.FK.rwt{}:
      +hin_a = K.bool.and_l(Hp.V.in(x, st, L, ca), Hp.V.all.in([cb], x, st, L), hin_p)
      +hin_b = K.bool.and_l(Hp.V.in(x, st, L, cb), True{}, K.bool.and_r(Hp.V.in(x, st, L, ca), Hp.V.all.in([cb], x, st, L), hin_p))
      +hr_b = K.bool.and_i((Hp.V.own(x, s3, cb) || Hp.V.img(x, Lg.St.cells(s3), cb)) && Lg.St.is_cell(s3, cb) && Hp.V.held.at(x, s3, cb, 0n, b),
        Hp.Rts(rs, x, s3), pr.pop_rt_one(x, st, s3, L, sp, vc, cb, 0n, b, eim, efi, enx, ecells, hlt, hge25, hroom, hin_b, hb), hrts3)
      K.bool.and_i((Hp.V.own(x, s3, ca) || Hp.V.img(x, Lg.St.cells(s3), ca)) && Lg.St.is_cell(s3, ca) && Hp.V.held.at(x, s3, ca, 2n, a),
        Hp.Rts(Con{Hp.Rt{cb, 0n, b}, rs}, x, s3), pr.pop_rt_one(x, st, s3, L, sp, vc, ca, 2n, a, eim, efi, enx, ecells, hlt, hge25, hroom, hin_a, ha), hr_b)
    case A.FK.arg{}:
      K.bool.and_i((Hp.V.own(x, s3, ca) || Hp.V.img(x, Lg.St.cells(s3), ca)) && Lg.St.is_cell(s3, ca) && Hp.V.held.at(x, s3, ca, 0n, a),
        Hp.Rts(rs, x, s3), pr.pop_rt_one(x, st, s3, L, sp, vc, ca, 0n, a, eim, efi, enx, ecells, hlt, hge25, hroom, K.bool.and_l(Hp.V.in(x, st, L, ca), True{}, hin_p), ha), hrts3)
    case A.FK.val{}:
      K.bool.and_i((Hp.V.own(x, s3, ca) || Hp.V.img(x, Lg.St.cells(s3), ca)) && Lg.St.is_cell(s3, ca) && Hp.V.held.at(x, s3, ca, 0n, a),
        Hp.Rts(rs, x, s3), pr.pop_rt_one(x, st, s3, L, sp, vc, ca, 0n, a, eim, efi, enx, ecells, hlt, hge25, hroom, K.bool.and_l(Hp.V.in(x, st, L, ca), True{}, hin_p), ha), hrts3)
    case A.FK.fun{}:
      K.bool.and_i((Hp.V.own(x, s3, ca) || Hp.V.img(x, Lg.St.cells(s3), ca)) && Lg.St.is_cell(s3, ca) && Hp.V.held.at(x, s3, ca, 0n, a),
        Hp.Rts(rs, x, s3), pr.pop_rt_one(x, st, s3, L, sp, vc, ca, 0n, a, eim, efi, enx, ecells, hlt, hge25, hroom, K.bool.and_l(Hp.V.in(x, st, L, ca), True{}, hin_p), ha), hrts3)
    case A.FK.let{}:
      K.bool.and_i((Hp.V.own(x, s3, ca) || Hp.V.img(x, Lg.St.cells(s3), ca)) && Lg.St.is_cell(s3, ca) && Hp.V.held.at(x, s3, ca, 1n, a),
        Hp.Rts(rs, x, s3), pr.pop_rt_one(x, st, s3, L, sp, vc, ca, 1n, a, eim, efi, enx, ecells, hlt, hge25, hroom, K.bool.and_l(Hp.V.in(x, st, L, ca), True{}, hin_p), ha), hrts3)
    case A.FK.tupb{}:
      K.bool.and_i((Hp.V.own(x, s3, ca) || Hp.V.img(x, Lg.St.cells(s3), ca)) && Lg.St.is_cell(s3, ca) && Hp.V.held.at(x, s3, ca, 0n, a),
        Hp.Rts(rs, x, s3), pr.pop_rt_one(x, st, s3, L, sp, vc, ca, 0n, a, eim, efi, enx, ecells, hlt, hge25, hroom, K.bool.and_l(Hp.V.in(x, st, L, ca), True{}, hin_p), ha), hrts3)
    case A.FK.tupa{}:
      K.bool.and_i((Hp.V.own(x, s3, ca) || Hp.V.img(x, Lg.St.cells(s3), ca)) && Lg.St.is_cell(s3, ca) && Hp.V.held.at(x, s3, ca, 0n, a),
        Hp.Rts(rs, x, s3), pr.pop_rt_one(x, st, s3, L, sp, vc, ca, 0n, a, eim, efi, enx, ecells, hlt, hge25, hroom, K.bool.and_l(Hp.V.in(x, st, L, ca), True{}, hin_p), ha), hrts3)
    case A.FK.minb{}:
      K.bool.and_i((Hp.V.own(x, s3, ca) || Hp.V.img(x, Lg.St.cells(s3), ca)) && Lg.St.is_cell(s3, ca) && Hp.V.held.at(x, s3, ca, 0n, a),
        Hp.Rts(rs, x, s3), pr.pop_rt_one(x, st, s3, L, sp, vc, ca, 0n, a, eim, efi, enx, ecells, hlt, hge25, hroom, K.bool.and_l(Hp.V.in(x, st, L, ca), True{}, hin_p), ha), hrts3)
    case A.FK.mina{}:
      K.bool.and_i((Hp.V.own(x, s3, ca) || Hp.V.img(x, Lg.St.cells(s3), ca)) && Lg.St.is_cell(s3, ca) && Hp.V.held.at(x, s3, ca, 0n, a),
        Hp.Rts(rs, x, s3), pr.pop_rt_one(x, st, s3, L, sp, vc, ca, 0n, a, eim, efi, enx, ecells, hlt, hge25, hroom, K.bool.and_l(Hp.V.in(x, st, L, ca), True{}, hin_p), ha), hrts3)

def pr.vcells_ptrs_not_mem_ge25(kind: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +ca: U32, +cb: U32, +a: Bk.Term, +b: Bk.Term, +sp: U32,
  +ha: {Hp.V.held.at(x, st, ca, Hp.V.FK.depth(kind), a) == True{} : Bool},
  +hb: {Hp.V.frame.b(kind, x, st, cb, b) == True{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool}) ->
  {K.Mem(Hp.V.cells.ptrs(pr.fk_ptrs_vals(kind, ca, cb), st), sp) == False{} : Bool}:
  match kind:
    case A.FK.rwt{}:
      +g = U32.to_nat(Lg.St.next(st))
      +m = Lg.St.cells(st)
      +ha0 = pr.vcells_not_mem_ge25(g, x, m, ca, 2n, a, sp, K.bool.and_l(Hp.V.is(Hp.V.at(x, st, ca, 2n), a), Hp.V.rc(g, m, ca, 2n), ha), hge25)
      +hb0 = pr.vcells_not_mem_ge25(g, x, m, cb, 0n, b, sp, K.bool.and_l(Hp.V.is(Hp.V.at(x, st, cb, 0n), b), Hp.V.rc(g, m, cb, 0n), hb), hge25)
      pr.mem_app_f(Hp.V.cells(g, m, ca), List.append(&2, U32, Hp.V.cells(g, m, cb), []), sp, ha0,
        pr.mem_app_f(Hp.V.cells(g, m, cb), [], sp, hb0, {==}))
    case A.FK.arg{}:
      +g = U32.to_nat(Lg.St.next(st))
      +m = Lg.St.cells(st)
      pr.mem_app_f(Hp.V.cells(g, m, ca), [], sp,
        pr.vcells_not_mem_ge25(g, x, m, ca, 0n, a, sp, K.bool.and_l(Hp.V.is(Hp.V.at(x, st, ca, 0n), a), Hp.V.rc(g, m, ca, 0n), ha), hge25), {==})
    case A.FK.val{}:
      +g = U32.to_nat(Lg.St.next(st))
      +m = Lg.St.cells(st)
      pr.mem_app_f(Hp.V.cells(g, m, ca), [], sp,
        pr.vcells_not_mem_ge25(g, x, m, ca, 0n, a, sp, K.bool.and_l(Hp.V.is(Hp.V.at(x, st, ca, 0n), a), Hp.V.rc(g, m, ca, 0n), ha), hge25), {==})
    case A.FK.fun{}:
      +g = U32.to_nat(Lg.St.next(st))
      +m = Lg.St.cells(st)
      pr.mem_app_f(Hp.V.cells(g, m, ca), [], sp,
        pr.vcells_not_mem_ge25(g, x, m, ca, 0n, a, sp, K.bool.and_l(Hp.V.is(Hp.V.at(x, st, ca, 0n), a), Hp.V.rc(g, m, ca, 0n), ha), hge25), {==})
    case A.FK.let{}:
      +g = U32.to_nat(Lg.St.next(st))
      +m = Lg.St.cells(st)
      pr.mem_app_f(Hp.V.cells(g, m, ca), [], sp,
        pr.vcells_not_mem_ge25(g, x, m, ca, 1n, a, sp, K.bool.and_l(Hp.V.is(Hp.V.at(x, st, ca, 1n), a), Hp.V.rc(g, m, ca, 1n), ha), hge25), {==})
    case A.FK.tupb{}:
      +g = U32.to_nat(Lg.St.next(st))
      +m = Lg.St.cells(st)
      pr.mem_app_f(Hp.V.cells(g, m, ca), [], sp,
        pr.vcells_not_mem_ge25(g, x, m, ca, 0n, a, sp, K.bool.and_l(Hp.V.is(Hp.V.at(x, st, ca, 0n), a), Hp.V.rc(g, m, ca, 0n), ha), hge25), {==})
    case A.FK.tupa{}:
      +g = U32.to_nat(Lg.St.next(st))
      +m = Lg.St.cells(st)
      pr.mem_app_f(Hp.V.cells(g, m, ca), [], sp,
        pr.vcells_not_mem_ge25(g, x, m, ca, 0n, a, sp, K.bool.and_l(Hp.V.is(Hp.V.at(x, st, ca, 0n), a), Hp.V.rc(g, m, ca, 0n), ha), hge25), {==})
    case A.FK.minb{}:
      +g = U32.to_nat(Lg.St.next(st))
      +m = Lg.St.cells(st)
      pr.mem_app_f(Hp.V.cells(g, m, ca), [], sp,
        pr.vcells_not_mem_ge25(g, x, m, ca, 0n, a, sp, K.bool.and_l(Hp.V.is(Hp.V.at(x, st, ca, 0n), a), Hp.V.rc(g, m, ca, 0n), ha), hge25), {==})
    case A.FK.mina{}:
      +g = U32.to_nat(Lg.St.next(st))
      +m = Lg.St.cells(st)
      pr.mem_app_f(Hp.V.cells(g, m, ca), [], sp,
        pr.vcells_not_mem_ge25(g, x, m, ca, 0n, a, sp, K.bool.and_l(Hp.V.is(Hp.V.at(x, st, ca, 0n), a), Hp.V.rc(g, m, ca, 0n), ha), hge25), {==})

def pr.rts_cells_not_mem_ge25(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st: Cr.Cir.State, +sp: U32,
  +hrts: {Hp.Rts(rs, x, st) == True{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool}) ->
  {K.Mem(Hp.Rts.cells(rs, st), sp) == False{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, +d, +t}, +rest}:
      +m = Lg.St.cells(st)
      +g = U32.to_nat(Lg.St.next(st))
      +h1 = K.bool.and_l((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, d, t), Hp.Rts(rest, x, st), hrts)
      +hr = K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, d, t), Hp.Rts(rest, x, st), hrts)
      +hha = K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c), Hp.V.held.at(x, st, c, d, t), h1)
      +hnm1 = pr.vcells_not_mem_ge25(g, x, m, c, d, t, sp, K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(g, m, c, d), hha), hge25)
      pr.mem_app_f(Hp.V.cells(g, m, c), Hp.Rts.cells(rest, st), sp, hnm1, pr.rts_cells_not_mem_ge25(rest, x, st, sp, hr, hge25))

def pr.frs_cells_not_mem_sp(fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +L: List<&2, U32>, +hs0: List<&2, U32>, +sp: U32,
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), hs0) == True{} : Bool},
  +hfrs: {Hp.Frs.go(fs, x, st, c) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Frs.cells(fs, st, c), x, st, L) == True{} : Bool},
  +hnm: {K.Mem(Hp.Frs.nodes(fs, Lg.St.cells(st), c), sp) == False{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool}) ->
  {K.Mem(Hp.Frs.cells(fs, st, c), sp) == False{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{+fr, +rest}:
      +m = Lg.St.cells(st)
      +hne = pr.or_f_l(U32.is_eq(c, sp), K.Mem(Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)), sp), hnm)
      +hnmr = pr.or_f_r(U32.is_eq(c, sp), K.Mem(Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)), sp), hnm)
      +h1 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Hp.V.frame(x, st, c, fr), Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)), hfrs)
      +hr = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Hp.V.frame(x, st, c, fr), Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)), hfrs)
      +hown = K.bool.and_l(Hp.V.own(x, st, c), Lg.St.is_cell(st, c), K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c), Hp.V.frame(x, st, c, fr), h1))
      +hvfr = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c), Hp.V.frame(x, st, c, fr), h1)
      +hin_c = K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
      +hin_r = K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
      +hin_rest = pr.all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c)), x, st, L, hin_r)
      +hmc = pr.own_in_live(x, st, L, c, hfix, hown, hin_c)
      +hnb_c = K.bool.not_t(Hp.Fl(m, c, Mc.F.build()), K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs0, c),
        K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs0, c)), Hp.V.st.ok(m, c), pr.cov_go_mem(L, m, hs0, c, hgo, hmc))))
      +hnm_k = pr.vframe_elim(x, st, c, fr, {K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), sp) == False{} : Bool}, hvfr,
        kind => _ => _ => a => b => _ => _ => etg => ha => hb => (
          +ep = Equal.trans(List<&2, U32>, Hp.Ptrs(m, c), pr.fk_ptrs(kind, m, c), pr.fk_ptrs_vals(kind, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)),
            pr.frame_ptrs(kind, m, c, hnb_c, etg), pr.fk_ptrs_eq(kind, m, c, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), {==}, {==}))
          Equal.trans(Bool, K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), sp), K.Mem(Hp.V.cells.ptrs(pr.fk_ptrs_vals(kind, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)), st), sp), False{},
            Equal.cong(List<&2, U32>, Bool, z => K.Mem(Hp.V.cells.ptrs(z, st), sp), Hp.Ptrs(m, c), pr.fk_ptrs_vals(kind, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)), ep),
            pr.vcells_ptrs_not_mem_ge25(kind, x, st, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), a, b, sp, ha, hb, hge25))))
      pr.mem_con_ne(c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))), sp, hne,
        pr.mem_app_f(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c)), sp, hnm_k,
          pr.frs_cells_not_mem_sp(rest, x, st, Hp.Fd(1n, m, c), L, hs0, sp, hfix, hgo, hr, hin_rest, hnmr, hge25)))

def pr.chs_cells_go_not_mem_sp(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +L: List<&2, U32>, +hs0: List<&2, U32>, +sp: U32,
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), hs0) == True{} : Bool},
  +hch: {Hp.Chs.go(as, x, st, c) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(as, st, c), x, st, L) == True{} : Bool},
  +hne_arg: {U32.is_eq(Hp.Tg(Lg.St.cells(st), sp), Mc.K.arg()) == False{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool}) ->
  {K.Mem(Hp.Chs.cells.go(as, st, c), sp) == False{} : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{+ag, +rest}:
      +m = Lg.St.cells(st)
      +g = U32.to_nat(Lg.St.next(st))
      +h7 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)) && Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)),
        Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hch)
      +hr = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)) && Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)),
        Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hch)
      +h6 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), h7)
      +hha = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), h7)
      +h4 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()),
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))),
        K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
          U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), h6))
      +etg = pr.u32_eq_ok(Hp.Tg(m, c), Mc.K.arg(), K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), h4))
      +hown = K.bool.and_l(Hp.V.own(x, st, c), Lg.St.is_cell(st, c), K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c), Bool.not(Hp.Fl(m, c, Mc.F.static())),
        K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), h4)))
      +hne = K.bool.case(U32.is_eq(c, sp), {U32.is_eq(c, sp) == False{} : Bool},
        heq => K.bool.tf2({U32.is_eq(c, sp) == False{} : Bool}, U32.is_eq(Hp.Tg(m, sp), Mc.K.arg()),
          Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.K.arg()), Hp.Tg(m, sp), Mc.K.arg(),
            Equal.trans(U32, Hp.Tg(m, sp), Hp.Tg(m, c), Mc.K.arg(), Equal.cong(U32, U32, z => Hp.Tg(m, z), sp, c, Equal.sym(U32, c, sp, pr.u32_eq_ok(c, sp, heq))), etg)), hne_arg),
        hf => hf)
      +hin_c = K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
      +hin_r = K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
      +hin_rest = pr.all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L, hin_r)
      +hmc = pr.own_in_live(x, st, L, c, hfix, hown, hin_c)
      +hnb_c = K.bool.not_t(Hp.Fl(m, c, Mc.F.build()), K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs0, c),
        K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs0, c)), Hp.V.st.ok(m, c), pr.cov_go_mem(L, m, hs0, c, hgo, hmc))))
      +ep = pr.frame_ptrs_one(m, c, Mc.K.arg(), hnb_c, etg, {==})
      +hnm_k = Equal.trans(Bool, K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), sp), K.Mem(List.append(&2, U32, Hp.V.cells(g, m, Hp.Fd(2n, m, c)), []), sp), False{},
        Equal.cong(List<&2, U32>, Bool, z => K.Mem(Hp.V.cells.ptrs(z, st), sp), Hp.Ptrs(m, c), [Hp.Fd(2n, m, c)], ep),
        pr.mem_app_f(Hp.V.cells(g, m, Hp.Fd(2n, m, c)), [], sp,
          pr.vcells_not_mem_ge25(g, x, m, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag), sp,
            K.bool.and_l(Hp.V.is(Hp.V.at(x, st, Hp.Fd(2n, m, c), 0n), Hp.V.ag.t(ag)), Hp.V.rc(g, m, Hp.Fd(2n, m, c), 0n), hha), hge25), {==}))
      pr.mem_con_ne(c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), sp, hne,
        pr.mem_app_f(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), sp, hnm_k,
          pr.chs_cells_go_not_mem_sp(rest, x, st, Hp.Fd(1n, m, c), L, hs0, sp, hfix, hgo, hr, hin_rest, hne_arg, hge25)))

def pr.chs_cells_not_mem_sp(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hs0: List<&2, U32>, +sp: U32,
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), hs0) == True{} : Bool},
  +hchs: {Hp.Chs.all(chs, x, st) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L) == True{} : Bool},
  +hne_arg: {U32.is_eq(Hp.Tg(Lg.St.cells(st), sp), Mc.K.arg()) == False{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool}) ->
  {K.Mem(Hp.Chs.cells(chs, st), sp) == False{} : Bool}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      +h1 = K.bool.and_l(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hchs)
      +hr = K.bool.and_r(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hchs)
      +hin1 = pr.all_in_app_l(Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st), x, st, L, hin)
      +hinr = pr.all_in_app_r(Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st), x, st, L, hin)
      pr.mem_app_f(Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st), sp,
        pr.chs_cells_go_not_mem_sp(as, x, st, c, L, hs0, sp, hfix, hgo, h1, hin1, hne_arg, hge25),
        pr.chs_cells_not_mem_sp(rest, x, st, L, hs0, sp, hfix, hgo, hr, hinr, hne_arg, hge25))


def pr.all_static_put_out(ps: List<&2, U32>, +m: Cr.Cir.Cells, +m3: Cr.Cir.Cells, +sp: U32, +vc: Cr.Cir.Cell,
  +ecells: {m3 == Cr.Cir.Cells.set(m, sp, vc) : Cr.Cir.Cells},
  +hnm: {K.Mem(ps, sp) == False{} : Bool},
  +has: {Hp.V.all.static(ps, m) == True{} : Bool}) ->
  {Hp.V.all.static(ps, m3) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +hne = pr.u32_ne_sym(p, sp, pr.or_f_l(U32.is_eq(p, sp), K.Mem(rest, sp), hnm))
      +hnmr = pr.or_f_r(U32.is_eq(p, sp), K.Mem(rest, sp), hnm)
      +h1 = K.bool.and_l(Hp.Fl(m, p, Mc.F.static()), Hp.V.all.static(rest, m), has)
      +hr = K.bool.and_r(Hp.Fl(m, p, Mc.F.static()), Hp.V.all.static(rest, m), has)
      +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m3, p), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, sp, vc), p), Cr.Cir.Cells.get(m, p),
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, p), m3, Cr.Cir.Cells.set(m, sp, vc), ecells),
        pr.cells_get_set_ne(m, sp, vc, p, hne))
      +h1b = Equal.trans(Bool, Hp.Fl(m3, p, Mc.F.static()), Hp.Fl(m, p, Mc.F.static()), True{},
        Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0), Cr.Cir.Cells.get(m3, p), Cr.Cir.Cells.get(m, p), eg), h1)
      K.bool.and_i(Hp.Fl(m3, p, Mc.F.static()), Hp.V.all.static(rest, m3), h1b, pr.all_static_put_out(rest, m, m3, sp, vc, ecells, hnmr, hr))

def pr.stok_put_out(+m: Cr.Cir.Cells, +m3: Cr.Cir.Cells, +sp: U32, +vc: Cr.Cir.Cell, +q: U32,
  +ecells: {m3 == Cr.Cir.Cells.set(m, sp, vc) : Cr.Cir.Cells},
  +hne: {U32.is_eq(sp, q) == False{} : Bool},
  +hnm_p: {K.Mem(Hp.Ptrs(m, q), sp) == False{} : Bool},
  +hst: {Hp.V.st.ok(m, q) == True{} : Bool}) ->
  {Hp.V.st.ok(m3, q) == True{} : Bool}:
  +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m3, q), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, sp, vc), q), Cr.Cir.Cells.get(m, q),
    Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, q), m3, Cr.Cir.Cells.set(m, sp, vc), ecells),
    pr.cells_get_set_ne(m, sp, vc, q, hne))
  +ef0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m3, q), Cr.Cir.Cells.get(m, q), eg)
  +ep = Equal.cong(Cr.Cir.Cell, List<&2, U32>, z => pr.cell_ptrs(z), Cr.Cir.Cells.get(m3, q), Cr.Cir.Cells.get(m, q), eg)
  pr.or_elim(Bool.not(Hp.Fl(m, q, Mc.F.static())),
    Hp.V.all.static(Hp.Ptrs(m, q), m) && (Bool.not(U32.is_zero(Hp.Tg(m, q))) || Bool.not(U32.is_zero(Hp.Fv(m, q)))),
    {Hp.V.st.ok(m3, q) == True{} : Bool}, hst,
    hns => K.bool.or_l(Bool.not(Hp.Fl(m3, q, Mc.F.static())),
      Hp.V.all.static(Hp.Ptrs(m3, q), m3) && (Bool.not(U32.is_zero(Hp.Tg(m3, q))) || Bool.not(U32.is_zero(Hp.Fv(m3, q)))),
      Equal.trans(Bool, Bool.not(Hp.Fl(m3, q, Mc.F.static())), Bool.not(Hp.Fl(m, q, Mc.F.static())), True{},
        Equal.cong(U32, Bool, z => Bool.not(U32.is_ne(U32.and(z, Mc.F.static()), 0)), Hp.Fd(0n, m3, q), Hp.Fd(0n, m, q), ef0), hns)),
    hs2 => K.bool.or_r(Bool.not(Hp.Fl(m3, q, Mc.F.static())),
      Hp.V.all.static(Hp.Ptrs(m3, q), m3) && (Bool.not(U32.is_zero(Hp.Tg(m3, q))) || Bool.not(U32.is_zero(Hp.Fv(m3, q)))),
      K.bool.and_i(Hp.V.all.static(Hp.Ptrs(m3, q), m3), Bool.not(U32.is_zero(Hp.Tg(m3, q))) || Bool.not(U32.is_zero(Hp.Fv(m3, q))),
        Equal.trans(Bool, Hp.V.all.static(Hp.Ptrs(m3, q), m3), Hp.V.all.static(Hp.Ptrs(m, q), m3), True{},
          Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.static(z, m3), Hp.Ptrs(m3, q), Hp.Ptrs(m, q), ep),
          pr.all_static_put_out(Hp.Ptrs(m, q), m, m3, sp, vc, ecells, hnm_p,
            K.bool.and_l(Hp.V.all.static(Hp.Ptrs(m, q), m), Bool.not(U32.is_zero(Hp.Tg(m, q))) || Bool.not(U32.is_zero(Hp.Fv(m, q))), hs2))),
        Equal.trans(Bool, Bool.not(U32.is_zero(Hp.Tg(m3, q))) || Bool.not(U32.is_zero(Hp.Fv(m3, q))),
          Bool.not(U32.is_zero(Hp.Tg(m, q))) || Bool.not(U32.is_zero(Hp.Fv(m, q))), True{},
          Equal.cong(U32, Bool, z => Bool.not(U32.is_zero(U32.and(z, 63))) || Bool.not(U32.is_zero(U32.shrn(z, 13n))), Hp.Fd(0n, m3, q), Hp.Fd(0n, m, q), ef0),
          K.bool.and_r(Hp.V.all.static(Hp.Ptrs(m, q), m), Bool.not(U32.is_zero(Hp.Tg(m, q))) || Bool.not(U32.is_zero(Hp.Fv(m, q))), hs2)))))

def pr.pop_held_mem_old_to_new(+a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>, +d: List<&2, U32>, +sp: U32, +q: U32,
  +hne: {U32.is_eq(sp, q) == False{} : Bool},
  +hm: {K.Mem(List.append(&2, U32, a, List.append(&2, U32, Con{sp, List.append(&2, U32, b, c)}, d)), q) == True{} : Bool}) ->
  {K.Mem(List.append(&2, U32, List.append(&2, U32, b, a), List.append(&2, U32, c, d)), q) == True{} : Bool}:
  pr.mem_app_elim(a, List.append(&2, U32, Con{sp, List.append(&2, U32, b, c)}, d), q,
    {K.Mem(List.append(&2, U32, List.append(&2, U32, b, a), List.append(&2, U32, c, d)), q) == True{} : Bool}, hm,
    ha => pr.mem_app_l(List.append(&2, U32, b, a), List.append(&2, U32, c, d), q, pr.mem_app_r(b, a, q, ha)),
    hbcd => pr.mem_app_elim(Con{sp, List.append(&2, U32, b, c)}, d, q,
      {K.Mem(List.append(&2, U32, List.append(&2, U32, b, a), List.append(&2, U32, c, d)), q) == True{} : Bool}, hbcd,
      hspbc => pr.or_elim(U32.is_eq(sp, q), K.Mem(List.append(&2, U32, b, c), q),
        {K.Mem(List.append(&2, U32, List.append(&2, U32, b, a), List.append(&2, U32, c, d)), q) == True{} : Bool}, hspbc,
        heq => K.bool.tf2({K.Mem(List.append(&2, U32, List.append(&2, U32, b, a), List.append(&2, U32, c, d)), q) == True{} : Bool}, U32.is_eq(sp, q), heq, hne),
        hbc => pr.mem_app_elim(b, c, q,
          {K.Mem(List.append(&2, U32, List.append(&2, U32, b, a), List.append(&2, U32, c, d)), q) == True{} : Bool}, hbc,
          hb => pr.mem_app_l(List.append(&2, U32, b, a), List.append(&2, U32, c, d), q, pr.mem_app_l(b, a, q, hb)),
          hc => pr.mem_app_r(List.append(&2, U32, b, a), List.append(&2, U32, c, d), q, pr.mem_app_l(c, d, q, hc)))),
      hd => pr.mem_app_r(List.append(&2, U32, b, a), List.append(&2, U32, c, d), q, pr.mem_app_r(c, d, q, hd))))

def pr.pop_cov_go(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +m3: Cr.Cir.Cells, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fr: A.AF, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +sp: U32, +vc: Cr.Cir.Cell,
  +hs_new: List<&2, U32>,
  +ecells: {m3 == Cr.Cir.Cells.set(Lg.St.cells(st), sp, vc) : Cr.Cir.Cells},
  +ehs_new: {hs_new == List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), sp), st), Hp.Rts.cells(rs, st)),
    List.append(&2, U32, Hp.Frs.cells(fs, st, Hp.Fd(1n, Lg.St.cells(st), sp)), Hp.Chs.cells(chs, st))) : List<&2, U32>},
  +esp: {sp == Lg.St.reg(st, Mc.R.sp()) : U32},
  +hsub: {R.Live.sub(cs, L) == True{} : Bool},
  +hnm_cs: {K.Mem(cs, sp) == False{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, Con{fr, fs}, chs)) == True{} : Bool},
  +hs: {Hp.H(x, st, L, rs, Con{fr, fs}, chs) == True{} : Bool},
  +hns_sp: {Hp.Fl(Lg.St.cells(st), sp, Mc.F.static()) == False{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool}) ->
  {Hp.Cov.go(cs, m3, hs_new) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      +m = Lg.St.cells(st)
      +nxt = Hp.Fd(1n, m, sp)
      +hs_old = Hp.V.held(st, rs, Con{fr, fs}, chs)
      +hmq = K.bool.and_l(K.Mem(L, q), R.Live.sub(rest, L), hsub)
      +hsubr = K.bool.and_r(K.Mem(L, q), R.Live.sub(rest, L), hsub)
      +hne = pr.u32_ne_sym(q, sp, pr.or_f_l(U32.is_eq(q, sp), K.Mem(rest, sp), hnm_cs))
      +hnmr = pr.or_f_r(U32.is_eq(q, sp), K.Mem(rest, sp), hnm_cs)
      +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m3, q), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, sp, vc), q), Cr.Cir.Cells.get(m, q),
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, q), m3, Cr.Cir.Cells.set(m, sp, vc), ecells),
        pr.cells_get_set_ne(m, sp, vc, q, hne))
      +ef0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m3, q), Cr.Cir.Cells.get(m, q), eg)
      +hcq = pr.cov_go_mem(L, m, hs_old, q, hgo, hmq)
      +h12 = K.bool.and_l(Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs_old, q)), Hp.V.st.ok(m, q), hcq)
      +hnb = K.bool.and_l(Bool.not(Hp.Fl(m, q, Mc.F.build())), Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs_old, q), h12)
      +hor = K.bool.and_r(Bool.not(Hp.Fl(m, q, Mc.F.build())), Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs_old, q), h12)
      +hst = K.bool.and_r(Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs_old, q)), Hp.V.st.ok(m, q), hcq)
      +hnb3 = Equal.trans(Bool, Bool.not(Hp.Fl(m3, q, Mc.F.build())), Bool.not(Hp.Fl(m, q, Mc.F.build())), True{},
        Equal.cong(U32, Bool, z => Bool.not(U32.is_ne(U32.and(z, Mc.F.build()), 0)), Hp.Fd(0n, m3, q), Hp.Fd(0n, m, q), ef0), hnb)
      +hor3 = pr.or_elim(Hp.Fl(m, q, Mc.F.static()), K.Mem(hs_old, q), {Hp.Fl(m3, q, Mc.F.static()) || K.Mem(hs_new, q) == True{} : Bool}, hor,
        hfl => K.bool.or_l(Hp.Fl(m3, q, Mc.F.static()), K.Mem(hs_new, q),
          Equal.trans(Bool, Hp.Fl(m3, q, Mc.F.static()), Hp.Fl(m, q, Mc.F.static()), True{},
            Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m3, q), Hp.Fd(0n, m, q), ef0), hfl)),
        hmh => (
          +hm0 = Equal.trans(Bool,
            K.Mem(List.append(&2, U32, Hp.Rts.cells(rs, st), List.append(&2, U32, Con{sp, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), Hp.Frs.cells(fs, st, nxt))}, Hp.Chs.cells(chs, st))), q),
            K.Mem(hs_old, q), True{},
            Equal.cong(U32, Bool, z => K.Mem(List.append(&2, U32, Hp.Rts.cells(rs, st),
              List.append(&2, U32, Con{z, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, z), st), Hp.Frs.cells(fs, st, Hp.Fd(1n, m, z)))}, Hp.Chs.cells(chs, st))), q),
              sp, Lg.St.reg(st, Mc.R.sp()), esp), hmh)
          +hm1 = pr.pop_held_mem_old_to_new(Hp.Rts.cells(rs, st), Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), Hp.Frs.cells(fs, st, nxt), Hp.Chs.cells(chs, st), sp, q, hne, hm0)
          K.bool.or_r(Hp.Fl(m3, q, Mc.F.static()), K.Mem(hs_new, q),
            Equal.trans(Bool, K.Mem(hs_new, q),
              K.Mem(List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), Hp.Rts.cells(rs, st)), List.append(&2, U32, Hp.Frs.cells(fs, st, nxt), Hp.Chs.cells(chs, st))), q), True{},
              Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, q), hs_new,
                List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), Hp.Rts.cells(rs, st)), List.append(&2, U32, Hp.Frs.cells(fs, st, nxt), Hp.Chs.cells(chs, st))), ehs_new), hm1))))
      +hst3 = pr.stok_put_out(m, m3, sp, vc, q, ecells, hne, pr.live_ptr_ne_sp(x, st, L, rs, Con{fr, fs}, chs, q, sp, hs, hmq, hns_sp, hge25), hst)
      K.bool.and_i(Bool.not(Hp.Fl(m3, q, Mc.F.build())) && (Hp.Fl(m3, q, Mc.F.static()) || K.Mem(hs_new, q)) && Hp.V.st.ok(m3, q),
        Hp.Cov.go(rest, m3, hs_new),
        K.bool.and_i(Bool.not(Hp.Fl(m3, q, Mc.F.build())) && (Hp.Fl(m3, q, Mc.F.static()) || K.Mem(hs_new, q)), Hp.V.st.ok(m3, q),
          K.bool.and_i(Bool.not(Hp.Fl(m3, q, Mc.F.build())), Hp.Fl(m3, q, Mc.F.static()) || K.Mem(hs_new, q), hnb3, hor3), hst3),
        pr.pop_cov_go(rest, x, st, m3, L, rs, fr, fs, chs, sp, vc, hs_new, ecells, ehs_new, esp, hsubr, hnmr, hgo, hs, hns_sp, hge25))

def pr.agree_put_out(cs: List<&2, U32>, +m: Cr.Cir.Cells, +m3: Cr.Cir.Cells, +sp: U32, +vc: Cr.Cir.Cell,
  +ecells: {m3 == Cr.Cir.Cells.set(m, sp, vc) : Cr.Cir.Cells},
  +hnm: {K.Mem(cs, sp) == False{} : Bool}) ->
  {Hp.Agree(cs, m, m3) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      +hne = pr.u32_ne_sym(q, sp, pr.or_f_l(U32.is_eq(q, sp), K.Mem(rest, sp), hnm))
      +hnmr = pr.or_f_r(U32.is_eq(q, sp), K.Mem(rest, sp), hnm)
      +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m3, q), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, sp, vc), q), Cr.Cir.Cells.get(m, q),
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, q), m3, Cr.Cir.Cells.set(m, sp, vc), ecells),
        pr.cells_get_set_ne(m, sp, vc, q, hne))
      +hsame = Equal.trans(Bool, Hp.V.same(m, m3, q), Hp.V.same(m, m, q), True{},
        Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_eq(Cr.Cir.Cell.get(0n, z), Hp.Fd(0n, m, q)) && U32.is_eq(Cr.Cir.Cell.get(2n, z), Hp.Fd(2n, m, q)) &&
          U32.is_eq(Cr.Cir.Cell.get(3n, z), Hp.Fd(3n, m, q)),
          Cr.Cir.Cells.get(m3, q), Cr.Cir.Cells.get(m, q), eg),
        K.bool.and_i(U32.is_eq(Hp.Fd(0n, m, q), Hp.Fd(0n, m, q)) && U32.is_eq(Hp.Fd(2n, m, q), Hp.Fd(2n, m, q)), U32.is_eq(Hp.Fd(3n, m, q), Hp.Fd(3n, m, q)),
          K.bool.and_i(U32.is_eq(Hp.Fd(0n, m, q), Hp.Fd(0n, m, q)), U32.is_eq(Hp.Fd(2n, m, q), Hp.Fd(2n, m, q)),
            pr.u32_eq_refl(Hp.Fd(0n, m, q)), pr.u32_eq_refl(Hp.Fd(2n, m, q))),
          pr.u32_eq_refl(Hp.Fd(3n, m, q))))
      K.bool.and_i(Hp.V.same(m, m3, q), Hp.Agree(rest, m, m3), hsame, pr.agree_put_out(rest, m, m3, sp, vc, ecells, hnmr))

def pr.pop_h(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fr: A.AF, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hs: {Hp.H(x, st, L, rs, Con{fr, fs}, chs) == True{} : Bool}) ->
  {Hp.H(x, pr.pop_st(st), pr.rm_u32(L, Lg.St.reg(st, Mc.R.sp())),
    R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), rs),
    fs, chs) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +nxt = Hp.Fd(1n, m, sp)
  +ca = Hp.Fd(2n, m, sp)
  +cb = Hp.Fd(3n, m, sp)
  +s3 = pr.pop_st(st)
  +vc = pr.pop_cell(st)
  +L2 = pr.rm_u32(L, sp)
  +rs3 = R.Push.rts(fr, ca, cb, rs)
  pr.h_elim(x, st, L, rs, Con{fr, fs}, chs, {Hp.H(x, s3, L2, rs3, fs, chs) == True{} : Bool}, hs,
    hroom => hcnt => hclo => hrts => hfrs => hchs => hcov =>
      pr.cov_elim(x, st, L, rs, Con{fr, fs}, chs, {Hp.H(x, s3, L2, rs3, fs, chs) == True{} : Bool}, hcov,
        hgo => hin_held => hstat => (
          +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
          +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
          +enr = pr.fix_nregs(x, st, hfix)
          +eim = pr.pop_st_image(st)
          +efi = pr.pop_st_first(st)
          +enx = pr.pop_st_next(st)
          +ecells = pr.pop_st_cells(st)
          +esp3 = pr.pop_st_reg_sp(st, enr)
          +hfg_all = K.bool.and_l(Hp.Frs.go(Con{fr, fs}, x, st, sp), Hp.V.nodup(Hp.Frs.nodes(Con{fr, fs}, m, sp)), hfrs)
          +hfnd_all = K.bool.and_r(Hp.Frs.go(Con{fr, fs}, x, st, sp), Hp.V.nodup(Hp.Frs.nodes(Con{fr, fs}, m, sp)), hfrs)
          +hfr0 = K.bool.and_l(Hp.V.own(x, st, sp) && Lg.St.is_cell(st, sp) && Hp.V.frame(x, st, sp, fr), Hp.Frs.go(fs, x, st, nxt), hfg_all)
          +hfg_fs = K.bool.and_r(Hp.V.own(x, st, sp) && Lg.St.is_cell(st, sp) && Hp.V.frame(x, st, sp, fr), Hp.Frs.go(fs, x, st, nxt), hfg_all)
          +hown_sp = K.bool.and_l(Hp.V.own(x, st, sp), Lg.St.is_cell(st, sp), K.bool.and_l(Hp.V.own(x, st, sp) && Lg.St.is_cell(st, sp), Hp.V.frame(x, st, sp, fr), hfr0))
          +hic_sp = K.bool.and_r(Hp.V.own(x, st, sp), Lg.St.is_cell(st, sp), K.bool.and_l(Hp.V.own(x, st, sp) && Lg.St.is_cell(st, sp), Hp.V.frame(x, st, sp, fr), hfr0))
          +hvfr_sp = K.bool.and_r(Hp.V.own(x, st, sp) && Lg.St.is_cell(st, sp), Hp.V.frame(x, st, sp, fr), hfr0)
          +hnm_fs = K.bool.not_t(K.Mem(Hp.Frs.nodes(fs, m, nxt), sp),
            K.bool.and_l(Bool.not(K.Mem(Hp.Frs.nodes(fs, m, nxt), sp)), Hp.V.nodup(Hp.Frs.nodes(fs, m, nxt)), hfnd_all))
          +hfnd_fs = K.bool.and_r(Bool.not(K.Mem(Hp.Frs.nodes(fs, m, nxt), sp)), Hp.V.nodup(Hp.Frs.nodes(fs, m, nxt)), hfnd_all)
          +hlt_sp = pr.u32_lt_le_trans(Hp.Cx.im(x), Hp.Cx.fi(x), sp, pr.fix_im_lt_fi(x, st, hfix), K.bool.and_l(U32.is_le(Hp.Cx.fi(x), sp), U32.is_lt(sp, Lg.St.next(st)), hown_sp))
          +hin_fc = pr.all_in_app_r(Hp.Rts.cells(rs, st), List.append(&2, U32, Hp.Frs.cells(Con{fr, fs}, st, sp), Hp.Chs.cells(chs, st)), x, st, L, hin_held)
          +hin_fr_all = pr.all_in_app_l(Hp.Frs.cells(Con{fr, fs}, st, sp), Hp.Chs.cells(chs, st), x, st, L, hin_fc)
          +hin_chs = pr.all_in_app_r(Hp.Frs.cells(Con{fr, fs}, st, sp), Hp.Chs.cells(chs, st), x, st, L, hin_fc)
          +hin_sp = K.bool.and_l(Hp.V.in(x, st, L, sp), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), Hp.Frs.cells(fs, st, nxt)), x, st, L), hin_fr_all)
          +hin_fr_tail = K.bool.and_r(Hp.V.in(x, st, L, sp), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), Hp.Frs.cells(fs, st, nxt)), x, st, L), hin_fr_all)
          +hin_fs = pr.all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), Hp.Frs.cells(fs, st, nxt), x, st, L, hin_fr_tail)
          +hmsp = pr.own_in_live(x, st, L, sp, hfix, hown_sp, hin_sp)
          +hnd_L = pr.part_elim(Hp.V.free(st), x, st, L, {Hp.V.nodup(L) == True{} : Bool}, hpart, F => _ => hnd => _ => _ => pr.nodup_app_l(L, F, hnd))
          +hnm_L2 = pr.rm_not_mem(L, sp, hnd_L)
          +hsub_L2 = pr.rm_sub(L, sp)
          +hnb_sp = K.bool.not_t(Hp.Fl(m, sp, Mc.F.build()), K.bool.and_l(Bool.not(Hp.Fl(m, sp, Mc.F.build())), Hp.Fl(m, sp, Mc.F.static()) || K.Mem(Hp.V.held(st, rs, Con{fr, fs}, chs), sp),
            K.bool.and_l(Bool.not(Hp.Fl(m, sp, Mc.F.build())) && (Hp.Fl(m, sp, Mc.F.static()) || K.Mem(Hp.V.held(st, rs, Con{fr, fs}, chs), sp)), Hp.V.st.ok(m, sp),
              pr.cov_go_mem(L, m, Hp.V.held(st, rs, Con{fr, fs}, chs), sp, hgo, hmsp))))
          pr.vframe_elim(x, st, sp, fr, {Hp.H(x, s3, L2, rs3, fs, chs) == True{} : Bool}, hvfr_sp,
            kind => q => k => a => b => efr => hns_sp => etg_sp => ha => hb => (
              +hge25 = Equal.trans(Bool, U32.is_lt(Hp.Tg(m, sp), 25), U32.is_lt(A.FK.tag(kind), 25), False{},
                Equal.cong(U32, Bool, z => U32.is_lt(z, 25), Hp.Tg(m, sp), A.FK.tag(kind), etg_sp), pr.fk_not_lt25(kind))
              +hne_arg = Equal.trans(Bool, U32.is_eq(Hp.Tg(m, sp), Mc.K.arg()), U32.is_eq(A.FK.tag(kind), Mc.K.arg()), False{},
                Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.K.arg()), Hp.Tg(m, sp), A.FK.tag(kind), etg_sp), pr.fk_ne_arg(kind))
              +ep_sp = Equal.trans(List<&2, U32>, Hp.Ptrs(m, sp), pr.fk_ptrs(kind, m, sp), pr.fk_ptrs_vals(kind, ca, cb),
                pr.frame_ptrs(kind, m, sp, hnb_sp, etg_sp), pr.fk_ptrs_eq(kind, m, sp, ca, cb, {==}, {==}))
              +hroom3 = K.bool.and_i(Hp.Part(x, s3, L2), Hp.Fix(x, s3), pr.pop_part(x, st, L, hroom, hmsp, hown_sp), pr.pop_fix(x, st, hfix, hlt_sp, hic_sp))
              +ers3 = Equal.cong(A.AF, List<&2, Hp.Rt>, z => R.Push.rts(z, ca, cb, rs), fr, A.AF{kind, q, k, a, b}, efr)
              +hcnt3 = Equal.trans(Bool, Hp.Cnt(Lg.St.cells(s3), L2, rs3), Hp.Cnt(Lg.St.cells(s3), L2, R.Push.rts.of(kind, ca, cb, a, b, rs)), True{},
                Equal.cong(List<&2, Hp.Rt>, Bool, z => Hp.Cnt(Lg.St.cells(s3), L2, z), rs3, R.Push.rts.of(kind, ca, cb, a, b, rs), ers3),
                pr.pop_cnt(L2, m, Lg.St.cells(s3), L, rs, sp, vc, kind, a, b, ecells, hsub_L2, hnm_L2, hnm_L2, hmsp, ep_sp, hcnt))
              +hclo3 = pr.pop_clo(L2, x, st, s3, L, rs, fr, fs, chs, sp, vc, ecells, hlt_sp, hns_sp, hge25, hs, hsub_L2, hnm_L2)
              +hrts_old3 = pr.put_rts(rs, x, st, s3, sp, vc, eim, efi, enx, ecells, hlt_sp, hge25, hrts)
              +hin_ptrs = Equal.trans(Bool, Hp.V.all.in(pr.fk_ptrs_vals(kind, ca, cb), x, st, L), Hp.V.all.in(Hp.Ptrs(m, sp), x, st, L), True{},
                Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st, L), pr.fk_ptrs_vals(kind, ca, cb), Hp.Ptrs(m, sp),
                  Equal.sym(List<&2, U32>, Hp.Ptrs(m, sp), pr.fk_ptrs_vals(kind, ca, cb), ep_sp)),
                pr.clo_go_mem(L, x, st, L, sp, hclo, hmsp))
              +hrts3 = Equal.trans(Bool, Hp.Rts(rs3, x, s3), Hp.Rts(R.Push.rts.of(kind, ca, cb, a, b, rs), x, s3), True{},
                Equal.cong(List<&2, Hp.Rt>, Bool, z => Hp.Rts(z, x, s3), rs3, R.Push.rts.of(kind, ca, cb, a, b, rs), ers3),
                pr.pop_rts_of(kind, x, st, s3, L, rs, sp, vc, ca, cb, a, b, eim, efi, enx, ecells, hlt_sp, hge25, hroom, hrts_old3, hin_ptrs, ha, hb))
              +hfrs3 = K.bool.and_i(Hp.Frs.go(fs, x, s3, Lg.St.reg(s3, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(s3), Lg.St.reg(s3, Mc.R.sp()))),
                Equal.trans(Bool, Hp.Frs.go(fs, x, s3, Lg.St.reg(s3, Mc.R.sp())), Hp.Frs.go(fs, x, s3, nxt), True{},
                  Equal.cong(U32, Bool, z => Hp.Frs.go(fs, x, s3, z), Lg.St.reg(s3, Mc.R.sp()), nxt, esp3),
                  pr.put_frs_go(fs, x, st, s3, sp, vc, nxt, eim, efi, enx, ecells, hnm_fs, hge25, hfg_fs)),
                Equal.trans(Bool, Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(s3), Lg.St.reg(s3, Mc.R.sp()))), Hp.V.nodup(Hp.Frs.nodes(fs, m, nxt)), True{},
                  Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z), Hp.Frs.nodes(fs, Lg.St.cells(s3), Lg.St.reg(s3, Mc.R.sp())), Hp.Frs.nodes(fs, m, nxt),
                    Equal.trans(List<&2, U32>, Hp.Frs.nodes(fs, Lg.St.cells(s3), Lg.St.reg(s3, Mc.R.sp())), Hp.Frs.nodes(fs, Lg.St.cells(s3), nxt), Hp.Frs.nodes(fs, m, nxt),
                      Equal.cong(U32, List<&2, U32>, z => Hp.Frs.nodes(fs, Lg.St.cells(s3), z), Lg.St.reg(s3, Mc.R.sp()), nxt, esp3),
                      pr.put_frs_nodes(fs, m, Lg.St.cells(s3), sp, vc, nxt, ecells, hnm_fs))), hfnd_fs))
              +hca = K.bool.and_l(Hp.Chs.all(chs, x, st), Hp.V.nodup(Hp.Chs.nodes(chs, m)), hchs)
              +hcnd = K.bool.and_r(Hp.Chs.all(chs, x, st), Hp.V.nodup(Hp.Chs.nodes(chs, m)), hchs)
              +hnm_chs = K.bool.case(K.Mem(Hp.Chs.nodes(chs, m), sp), {K.Mem(Hp.Chs.nodes(chs, m), sp) == False{} : Bool},
                ht => K.bool.tf2({K.Mem(Hp.Chs.nodes(chs, m), sp) == False{} : Bool}, U32.is_eq(Hp.Tg(m, sp), Mc.K.arg()),
                  Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.K.arg()), Hp.Tg(m, sp), Mc.K.arg(), pr.chs_nodes_arg_tag(chs, x, st, sp, hca, ht)), hne_arg), hf => hf)
              +hchs3 = K.bool.and_i(Hp.Chs.all(chs, x, s3), Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(s3))),
                pr.put_chs_all(chs, x, st, s3, sp, vc, eim, efi, enx, ecells, hne_arg, hge25, hca),
                Equal.trans(Bool, Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(s3))), Hp.V.nodup(Hp.Chs.nodes(chs, m)), True{},
                  Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z), Hp.Chs.nodes(chs, Lg.St.cells(s3)), Hp.Chs.nodes(chs, m),
                    pr.put_chs_nodes(chs, m, Lg.St.cells(s3), sp, vc, ecells, hnm_chs)), hcnd))
              +ercs = pr.put_rts_cells(rs, x, st, s3, sp, vc, enx, ecells, hge25, hrts)
              +efk_c = pr.put_fk_cells_ptrs(kind, x, st, s3, sp, vc, sp, a, b, enx, ecells, hge25, ha, hb)
              +e_rc3 = Equal.trans(List<&2, U32>, Hp.Rts.cells(rs3, s3),
                List.append(&2, U32, Hp.V.cells.ptrs(pr.fk_ptrs_vals(kind, ca, cb), s3), Hp.Rts.cells(rs, s3)),
                List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), Hp.Rts.cells(rs, st)),
                Equal.trans(List<&2, U32>, Hp.Rts.cells(rs3, s3), Hp.Rts.cells(R.Push.rts.of(kind, ca, cb, a, b, rs), s3),
                  List.append(&2, U32, Hp.V.cells.ptrs(pr.fk_ptrs_vals(kind, ca, cb), s3), Hp.Rts.cells(rs, s3)),
                  Equal.cong(List<&2, Hp.Rt>, List<&2, U32>, z => Hp.Rts.cells(z, s3), rs3, R.Push.rts.of(kind, ca, cb, a, b, rs), ers3),
                  pr.push_rts_cells(kind, ca, cb, a, b, rs, s3)),
                {(
                  %Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(pr.fk_ptrs_vals(kind, ca, cb), s3), Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st),
                    Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(pr.fk_ptrs_vals(kind, ca, cb), s3), Hp.V.cells.ptrs(pr.fk_ptrs(kind, m, sp), s3), Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st),
                      Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, s3), pr.fk_ptrs_vals(kind, ca, cb), pr.fk_ptrs(kind, m, sp),
                        Equal.sym(List<&2, U32>, pr.fk_ptrs(kind, m, sp), pr.fk_ptrs_vals(kind, ca, cb), pr.fk_ptrs_eq(kind, m, sp, ca, cb, {==}, {==}))),
                      Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(pr.fk_ptrs(kind, m, sp), s3), Hp.V.cells.ptrs(pr.fk_ptrs(kind, m, sp), st), Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st),
                        efk_c, Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st), pr.fk_ptrs(kind, m, sp), Hp.Ptrs(m, sp),
                          Equal.sym(List<&2, U32>, Hp.Ptrs(m, sp), pr.fk_ptrs(kind, m, sp), pr.frame_ptrs(kind, m, sp, hnb_sp, etg_sp)))))) :
                    {List.append(&2, U32, _, Hp.Rts.cells(rs, s3)) == List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), Hp.Rts.cells(rs, st)) : List<&2, U32>}
                  Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), z),
                    Hp.Rts.cells(rs, s3), Hp.Rts.cells(rs, st), ercs)) :
                  {List.append(&2, U32, Hp.V.cells.ptrs(pr.fk_ptrs_vals(kind, ca, cb), s3), Hp.Rts.cells(rs, s3)) ==
                    List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), Hp.Rts.cells(rs, st)) : List<&2, U32>}})
              +efcs = Equal.trans(List<&2, U32>, Hp.Frs.cells(fs, s3, Lg.St.reg(s3, Mc.R.sp())), Hp.Frs.cells(fs, s3, nxt), Hp.Frs.cells(fs, st, nxt),
                Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(fs, s3, z), Lg.St.reg(s3, Mc.R.sp()), nxt, esp3),
                pr.put_frs_cells(fs, x, st, s3, sp, vc, nxt, L, Hp.V.held(st, rs, Con{fr, fs}, chs), enx, ecells, hfix, hgo, hfg_fs, hin_fs, hnm_fs, hge25))
              +eccs = pr.put_chs_cells(chs, x, st, s3, sp, vc, L, Hp.V.held(st, rs, Con{fr, fs}, chs), enx, ecells, hfix, hgo, hca, hin_chs, hne_arg, hge25)
              +h_base = List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), Hp.Rts.cells(rs, st)),
                List.append(&2, U32, Hp.Frs.cells(fs, st, nxt), Hp.Chs.cells(chs, st)))
              +eheld3 = {(
                %Equal.sym(List<&2, U32>, Hp.Rts.cells(rs3, s3), List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), Hp.Rts.cells(rs, st)), e_rc3) :
                  {List.append(&2, U32, _, List.append(&2, U32, Hp.Frs.cells(fs, s3, Lg.St.reg(s3, Mc.R.sp())), Hp.Chs.cells(chs, s3))) == h_base : List<&2, U32>}
                %Equal.sym(List<&2, U32>, Hp.Frs.cells(fs, s3, Lg.St.reg(s3, Mc.R.sp())), Hp.Frs.cells(fs, st, nxt), efcs) :
                  {List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), Hp.Rts.cells(rs, st)), List.append(&2, U32, _, Hp.Chs.cells(chs, s3))) == h_base : List<&2, U32>}
                Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), Hp.Rts.cells(rs, st)), List.append(&2, U32, Hp.Frs.cells(fs, st, nxt), z)),
                  Hp.Chs.cells(chs, s3), Hp.Chs.cells(chs, st), eccs)) :
                {Hp.V.held(s3, rs3, fs, chs) == h_base : List<&2, U32>}}
              +hgo3 = Equal.trans(Bool, Hp.Cov.go(L2, Lg.St.cells(s3), Hp.V.held(s3, rs3, fs, chs)), Hp.Cov.go(L2, Lg.St.cells(s3), h_base), True{},
                Equal.cong(List<&2, U32>, Bool, z => Hp.Cov.go(L2, Lg.St.cells(s3), z), Hp.V.held(s3, rs3, fs, chs), h_base, eheld3),
                pr.pop_cov_go(L2, x, st, Lg.St.cells(s3), L, rs, fr, fs, chs, sp, vc, h_base, ecells, {==}, {==}, hsub_L2, hnm_L2, hgo, hs, hns_sp, hge25))
              +hnm_hbase = pr.mem_app_f(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), Hp.Rts.cells(rs, st)),
                List.append(&2, U32, Hp.Frs.cells(fs, st, nxt), Hp.Chs.cells(chs, st)), sp,
                pr.mem_app_f(Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), Hp.Rts.cells(rs, st), sp,
                  Equal.trans(Bool, K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), sp), K.Mem(Hp.V.cells.ptrs(pr.fk_ptrs_vals(kind, ca, cb), st), sp), False{},
                    Equal.cong(List<&2, U32>, Bool, z => K.Mem(Hp.V.cells.ptrs(z, st), sp), Hp.Ptrs(m, sp), pr.fk_ptrs_vals(kind, ca, cb), ep_sp),
                    pr.vcells_ptrs_not_mem_ge25(kind, x, st, ca, cb, a, b, sp, ha, hb, hge25)),
                  pr.rts_cells_not_mem_ge25(rs, x, st, sp, hrts, hge25)),
                pr.mem_app_f(Hp.Frs.cells(fs, st, nxt), Hp.Chs.cells(chs, st), sp,
                  pr.frs_cells_not_mem_sp(fs, x, st, nxt, L, Hp.V.held(st, rs, Con{fr, fs}, chs), sp, hfix, hgo, hfg_fs, hin_fs, hnm_fs, hge25),
                  pr.chs_cells_not_mem_sp(chs, x, st, L, Hp.V.held(st, rs, Con{fr, fs}, chs), sp, hfix, hgo, hca, hin_chs, hne_arg, hge25)))
              +hin_hbase0 = pr.all_in_app_i(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), Hp.Rts.cells(rs, st)),
                List.append(&2, U32, Hp.Frs.cells(fs, st, nxt), Hp.Chs.cells(chs, st)), x, st, L,
                pr.all_in_app_i(Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), Hp.Rts.cells(rs, st), x, st, L,
                  pr.all_in_app_l(Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), Hp.Frs.cells(fs, st, nxt), x, st, L, hin_fr_tail),
                  pr.all_in_app_l(Hp.Rts.cells(rs, st), List.append(&2, U32, Hp.Frs.cells(Con{fr, fs}, st, sp), Hp.Chs.cells(chs, st)), x, st, L, hin_held)),
                pr.all_in_app_i(Hp.Frs.cells(fs, st, nxt), Hp.Chs.cells(chs, st), x, st, L, hin_fs, hin_chs))
              +hin3 = Equal.trans(Bool, Hp.V.all.in(Hp.V.held(s3, rs3, fs, chs), x, s3, L2), Hp.V.all.in(h_base, x, s3, L2), True{},
                Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s3, L2), Hp.V.held(s3, rs3, fs, chs), h_base, eheld3),
                pr.pop_all_in_rm(h_base, x, st, s3, L, sp, vc, ecells, hlt_sp, hin_hbase0, hnm_hbase))
              +hstat3 = pr.fromT(Nat.is_le(Hp.V.stat(L2, Lg.St.cells(s3)), 6144n),
                N.le_rw_l(Hp.V.stat(L2, m), Hp.V.stat(L2, Lg.St.cells(s3)), 6144n,
                  Equal.sym(Nat, Hp.V.stat(L2, Lg.St.cells(s3)), Hp.V.stat(L2, m), pr.put_vstat_eq(L2, m, Lg.St.cells(s3), sp, vc, ecells, hnm_L2)),
                  N.le_trans(Hp.V.stat(L2, m), Hp.V.stat(L, m), 6144n, pr.rm_stat_le(L, m, sp), N.toT(Nat.is_le(Hp.V.stat(L, m), 6144n), hstat))))
              pr.mk_h(x, s3, L2, rs3, fs, chs, hroom3, hcnt3, hclo3, hrts3, hfrs3, hchs3,
                pr.mk_cov(x, s3, L2, rs3, fs, chs, hgo3, hin3, hstat3)))))))

def pr.pop_post(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fr: A.AF, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hs: {Hp.H(x, st, L, rs, Con{fr, fs}, chs) == True{} : Bool},
  +hsame: {R.Same(st, pr.pop_st(st), R.Pop.scr()) == True{} : Bool}) ->
  &L2:List<&2, U32> -> {Hp.H(x, pr.pop_st(st), L2,
    R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), rs),
    fs, chs) && R.Kept(st, pr.pop_st(st), L2, R.Pop.scr()) && R.Shrunk(L2, L) &&
    U32.is_eq(Lg.St.next(pr.pop_st(st)), Lg.St.next(st)) && Nat.is_le(R.Stat(pr.pop_st(st)), R.Stat(st)) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +s3 = pr.pop_st(st)
  +vc = pr.pop_cell(st)
  +L2 = pr.rm_u32(L, sp)
  +rs3 = R.Push.rts(fr, Hp.Fd(2n, m, sp), Hp.Fd(3n, m, sp), rs)
  +hroom = pr.h_room(x, st, L, rs, Con{fr, fs}, chs, hs)
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +ecells = pr.pop_st_cells(st)
  +hnd_L = pr.part_elim(Hp.V.free(st), x, st, L, {Hp.V.nodup(L) == True{} : Bool}, hpart, F => _ => hnd => _ => _ => pr.nodup_app_l(L, F, hnd))
  +hnm_L2 = pr.rm_not_mem(L, sp, hnd_L)
  +hh3 = pr.pop_h(x, st, L, rs, fr, fs, chs, hs)
  +hkept = K.bool.and_i(Hp.Agree(L2, m, Lg.St.cells(s3)), R.Same(st, s3, R.Pop.scr()), pr.agree_put_out(L2, m, Lg.St.cells(s3), sp, vc, ecells, hnm_L2), hsame)
  +hfr_all = pr.h_elim(x, st, L, rs, Con{fr, fs}, chs, {Hp.Frs(Con{fr, fs}, x, st) == True{} : Bool}, hs, _ => _ => _ => _ => hf => _ => _ => hf)
  +hcov = pr.h_elim(x, st, L, rs, Con{fr, fs}, chs, {Hp.Cov(x, st, L, rs, Con{fr, fs}, chs) == True{} : Bool}, hs, _ => _ => _ => _ => _ => _ => hc => hc)
  +hin_held = pr.cov_elim(x, st, L, rs, Con{fr, fs}, chs, {Hp.V.all.in(Hp.V.held(st, rs, Con{fr, fs}, chs), x, st, L) == True{} : Bool}, hcov, _ => hi => _ => hi)
  +hin_fr_all = pr.all_in_app_l(Hp.Frs.cells(Con{fr, fs}, st, sp), Hp.Chs.cells(chs, st), x, st, L,
    pr.all_in_app_r(Hp.Rts.cells(rs, st), List.append(&2, U32, Hp.Frs.cells(Con{fr, fs}, st, sp), Hp.Chs.cells(chs, st)), x, st, L, hin_held))
  +hown_sp = K.bool.and_l(Hp.V.own(x, st, sp), Lg.St.is_cell(st, sp),
    K.bool.and_l(Hp.V.own(x, st, sp) && Lg.St.is_cell(st, sp), Hp.V.frame(x, st, sp, fr),
      K.bool.and_l(Hp.V.own(x, st, sp) && Lg.St.is_cell(st, sp) && Hp.V.frame(x, st, sp, fr), Hp.Frs.go(fs, x, st, Hp.Fd(1n, m, sp)),
        K.bool.and_l(Hp.Frs.go(Con{fr, fs}, x, st, sp), Hp.V.nodup(Hp.Frs.nodes(Con{fr, fs}, m, sp)), hfr_all))))
  +hmsp = pr.own_in_live(x, st, L, sp, hfix, hown_sp,
    K.bool.and_l(Hp.V.in(x, st, L, sp), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), Hp.Frs.cells(fs, st, Hp.Fd(1n, m, sp))), x, st, L), hin_fr_all))
  +hlen_le = pr.fromT(Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)),
    N.le_rw_r(List.length(&2, U32, L2), 1n+List.length(&2, U32, L2), List.length(&2, U32, L),
      pr.rm_len_mem(L, sp, hmsp),
      N.weaken(List.length(&2, U32, L2), 1n+List.length(&2, U32, L2), N.le_refl(1n+List.length(&2, U32, L2)))))
  +hshr = K.bool.and_i(R.Live.sub(L2, L), Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)), pr.rm_sub(L, sp), hlen_le)
  +hnx = Equal.trans(Bool, U32.is_eq(Lg.St.next(s3), Lg.St.next(st)), U32.is_eq(Lg.St.next(st), Lg.St.next(st)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Lg.St.next(st)), Lg.St.next(s3), Lg.St.next(st), pr.pop_st_next(st)), pr.u32_eq_refl(Lg.St.next(st)))
  +hns_vc = Equal.trans(Bool, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, vc), Mc.F.static()), 0), U32.is_ne(U32.and(Mc.K.free(), Mc.F.static()), 0), False{},
    Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Cr.Cir.Cell.get(0n, vc), Mc.K.free(),
      Equal.trans(U32, Cr.Cir.Cell.get(0n, vc), Cr.Cir.Cell.get(0n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, sp), Mc.K.free())), Mc.K.free(),
        Lg.cell.get_set(1n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, sp), Mc.K.free()), Lg.St.free(st), 0n, {==}, {==}),
        Lg.cell.get_set(0n, Cr.Cir.Cells.get(m, sp), Mc.K.free(), 0n, {==}, {==}))), {==})
  +estat3 = {(
    %Equal.sym(U32, Lg.St.next(s3), Lg.St.next(st), pr.pop_st_next(st)) :
      {R.Stat.go(Nat.sub(U32.to_nat(_), U32.to_nat(Lg.St.first(s3))), Lg.St.cells(s3), Lg.St.first(s3)) == R.Stat.go(R.Mem.cells(st), Cr.Cir.Cells.set(m, sp, vc), Lg.St.first(st)) : Nat}
    %Equal.sym(U32, Lg.St.first(s3), Lg.St.first(st), pr.pop_st_first(st)) :
      {R.Stat.go(Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(_)), Lg.St.cells(s3), _) == R.Stat.go(R.Mem.cells(st), Cr.Cir.Cells.set(m, sp, vc), Lg.St.first(st)) : Nat}
    Equal.cong(Cr.Cir.Cells, Nat, z => R.Stat.go(R.Mem.cells(st), z, Lg.St.first(st)), Lg.St.cells(s3), Cr.Cir.Cells.set(m, sp, vc), ecells)) :
    {R.Stat(s3) == R.Stat.go(R.Mem.cells(st), Cr.Cir.Cells.set(m, sp, vc), Lg.St.first(st)) : Nat}}
  +hstat = pr.fromT(Nat.is_le(R.Stat(s3), R.Stat(st)),
    N.le_rw_l(R.Stat.go(R.Mem.cells(st), Cr.Cir.Cells.set(m, sp, vc), Lg.St.first(st)), R.Stat(s3), R.Stat(st),
      Equal.sym(Nat, R.Stat(s3), R.Stat.go(R.Mem.cells(st), Cr.Cir.Cells.set(m, sp, vc), Lg.St.first(st)), estat3),
      pr.stat_go_le_put(R.Mem.cells(st), m, sp, vc, Lg.St.first(st), hns_vc)))
  +b2 = K.bool.and_i(Hp.H(x, s3, L2, rs3, fs, chs), R.Kept(st, s3, L2, R.Pop.scr()), hh3, hkept)
  +b3 = K.bool.and_i(Hp.H(x, s3, L2, rs3, fs, chs) && R.Kept(st, s3, L2, R.Pop.scr()), R.Shrunk(L2, L), b2, hshr)
  +b4 = K.bool.and_i(Hp.H(x, s3, L2, rs3, fs, chs) && R.Kept(st, s3, L2, R.Pop.scr()) && R.Shrunk(L2, L), U32.is_eq(Lg.St.next(s3), Lg.St.next(st)), b3, hnx)
  Tuple{L2, K.bool.and_i(Hp.H(x, s3, L2, rs3, fs, chs) && R.Kept(st, s3, L2, R.Pop.scr()) && R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(s3), Lg.St.next(st)),
    Nat.is_le(R.Stat(s3), R.Stat(st)), b4, hstat)}

def R.pop.spec(funcs, x, st, L, rs, fr, fs, chs, hs):
  +hroom = pr.h_room(x, st, L, rs, Con{fr, fs}, chs, hs)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +enr = pr.fix_nregs(x, st, hfix)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +hfr_all = pr.h_elim(x, st, L, rs, Con{fr, fs}, chs, {Hp.Frs(Con{fr, fs}, x, st) == True{} : Bool}, hs, _ => _ => _ => _ => hf => _ => _ => hf)
  +hfr0 = K.bool.and_l(Hp.V.own(x, st, sp) && Lg.St.is_cell(st, sp), Hp.V.frame(x, st, sp, fr),
    K.bool.and_l(Hp.V.own(x, st, sp) && Lg.St.is_cell(st, sp) && Hp.V.frame(x, st, sp, fr), Hp.Frs.go(fs, x, st, Hp.Fd(1n, Lg.St.cells(st), sp)),
      K.bool.and_l(Hp.Frs.go(Con{fr, fs}, x, st, sp), Hp.V.nodup(Hp.Frs.nodes(Con{fr, fs}, Lg.St.cells(st), sp)), hfr_all)))
  +hown_sp = K.bool.and_l(Hp.V.own(x, st, sp), Lg.St.is_cell(st, sp), hfr0)
  +hic = K.bool.and_r(Hp.V.own(x, st, sp), Lg.St.is_cell(st, sp), hfr0)
  +hnz_sp = pr.u32_ne_sym(0, sp, pr.u32_ne_of_lt(0, sp,
    pr.u32_lt_le_trans(0, Hp.Cx.fi(x), sp,
      pr.u32_lt_of_nat(0, Hp.Cx.fi(x), N.le_trans(1n, 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)),
        N.le_zero(U32.to_nat(Hp.Cx.im(x))), pr.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), pr.fix_im_lt_fi(x, st, hfix)))),
      K.bool.and_l(U32.is_le(Hp.Cx.fi(x), sp), U32.is_lt(sp, Lg.St.next(st)), hown_sp))))
  tex = pr.pop_exec(funcs, st, enr, hnz_sp, hic)
  tsm = pr.tot_same(funcs, Mc.M.pop(), st, 0n, R.Pop.scr(), z => {z == pr.pop_st(st) : Cr.Cir.State}, Lg.No, {==}, {==}, tex)
  Lg.tot.wk.go(funcs, False{}, Mc.M.pop(), st, 0n, 0n,
    z => {z == pr.pop_st(st) : Cr.Cir.State} & {R.Same(st, z, R.Pop.scr()) == True{} : Bool},
    st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2,
      R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), rs),
      fs, chs) && R.Kept(st, st2, L2, R.Pop.scr()) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool},
    Lg.No, Lg.No, {==},
    st2 => p => pr.pair_elim_eq(Cr.Cir.State, st2, pr.pop_st(st), {R.Same(st, st2, R.Pop.scr()) == True{} : Bool},
      &L2:List<&2, U32> -> {Hp.H(x, st2, L2,
        R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), rs),
        fs, chs) && R.Kept(st, st2, L2, R.Pop.scr()) && R.Shrunk(L2, L) &&
        U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool},
      p, ez => hsm => (
        %Equal.sym(Cr.Cir.State, st2, pr.pop_st(st), ez) :
          &L2:List<&2, U32> -> {Hp.H(x, _, L2,
            R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), rs),
            fs, chs) && R.Kept(st, _, L2, R.Pop.scr()) && R.Shrunk(L2, L) &&
            U32.is_eq(Lg.St.next(_), Lg.St.next(st)) && Nat.is_le(R.Stat(_), R.Stat(st)) == True{} : Bool}
        pr.pop_post(x, st, L, rs, fr, fs, chs, hs,
          Equal.trans(Bool, R.Same(st, pr.pop_st(st), R.Pop.scr()), R.Same(st, st2, R.Pop.scr()), True{},
            Equal.cong(Cr.Cir.State, Bool, w => R.Same(st, w, R.Pop.scr()), pr.pop_st(st), st2, Equal.sym(Cr.Cir.State, st2, pr.pop_st(st), ez)), hsm)))),
    k => z => h0 => h0, tsm)

# =============================================================================
# Section 6E: R.swap.spec
# =============================================================================

def pr.st_store_is_cell(st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32, +c: U32) ->
  {Lg.St.is_cell(Lg.St.store(st, k, o, v), c) == Lg.St.is_cell(st, c) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.ev_eval_set(e: Cr.Cir.Expr, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +val: U32, +ws: List<&2, Nat>, +v: U32,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hwr: {K.Has(ws, r) == True{} : Bool},
  +he: {R.Ev(e, x, st, L, ws) == Some{v} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(e, Lg.St.set(st, r, val)) == Some{v} : Maybe<&2, U32>}:
  match e:
    case Cr.Cir.Expr.const{_}:
      he
    case Cr.Cir.Expr.get{+q}:
      +st1 = Lg.St.set(st, r, val)
      K.bool.case(K.Has(ws, q), {Lg.Reg(st1, q) == Some{v} : Maybe<&2, U32>},
        ht => (
          +en = Equal.trans(Maybe<&2, U32>, None{}, Bool.pick(Maybe<&2, U32>, K.Has(ws, q), None{}, Lg.Reg(st, q)), Some{v},
            Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, None{}, Lg.Reg(st, q)), True{}, K.Has(ws, q),
              Equal.sym(Bool, K.Has(ws, q), True{}, ht)), he)
          pr.none_ne_some(U32, {Lg.Reg(st1, q) == Some{v} : Maybe<&2, U32>}, v, en)),
        hf => (
          +er = Equal.trans(Maybe<&2, U32>, Lg.Reg(st, q), Bool.pick(Maybe<&2, U32>, K.Has(ws, q), None{}, Lg.Reg(st, q)), Some{v},
            Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, None{}, Lg.Reg(st, q)), False{}, K.Has(ws, q),
              Equal.sym(Bool, K.Has(ws, q), False{}, hf)), he)
          +hrq = K.has.ne(Nat.is_eq(r, q), q, ws, r, K.nat.is_eq_sym(q, r), hf, hwr)
          Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, q), Lg.Reg(st, q), Some{v},
            Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, q), Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{val}, Lg.Reg(st, q)), Lg.Reg(st, q),
              Lg.reg.set(st, r, val, q, hr),
              Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{val}, Lg.Reg(st, q)), Nat.is_eq(r, q), False{}, hrq)), er)))
    case Cr.Cir.Expr.op{+o, +a, +b}:
      +st1 = Lg.St.set(st, r, val)
      pr.eval_op_elim(o, R.Ev(a, x, st, L, ws), R.Ev(b, x, st, L, ws), v,
        {Cr.Cir.eval.op(o, Cr.Cir.eval(a, st1), Cr.Cir.eval(b, st1)) == Some{v} : Maybe<&2, U32>}, he,
        va => vb => ea => eb => eop => (
          +ia = pr.ev_eval_set(a, x, st, L, r, val, ws, va, hs, hr, hwr, ea)
          +ib = pr.ev_eval_set(b, x, st, L, r, val, ws, vb, hs, hr, hwr, eb)
          %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(a, st1), Some{va}, ia) : {Cr.Cir.eval.op(o, _, Cr.Cir.eval(b, st1)) == Some{v} : Maybe<&2, U32>}
          %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(b, st1), Some{vb}, ib) : {Cr.Cir.eval.op(o, Some{va}, _) == Some{v} : Maybe<&2, U32>}
          Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Cr.Cir.op.eval(o, va, vb), v, eop)))
    case Cr.Cir.Expr.eqz{+a}:
      +st1 = Lg.St.set(st, r, val)
      pr.eval_eqz_elim(R.Ev(a, x, st, L, ws), v, {Cr.Cir.eval.eqz(Cr.Cir.eval(a, st1)) == Some{v} : Maybe<&2, U32>}, he,
        va => ea => eez => (
          +ia = pr.ev_eval_set(a, x, st, L, r, val, ws, va, hs, hr, hwr, ea)
          %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(a, st1), Some{va}, ia) : {Cr.Cir.eval.eqz(_) == Some{v} : Maybe<&2, U32>}
          Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Bool.to_u32(U32.is_zero(va)), v, eez)))
    case Cr.Cir.Expr.field{+k, +ce}:
      +st1 = Lg.St.set(st, r, val)
      pr.ev_field_elim(k, R.Ev(ce, x, st, L, ws), x, st, L, v, {Cr.Cir.eval.field(k, Cr.Cir.eval(ce, st1), st1) == Some{v} : Maybe<&2, U32>}, he,
        c => ec => hin => efd => (
          +ic = pr.ev_eval_set(ce, x, st, L, r, val, ws, c, hs, hr, hwr, ec)
          +his = Equal.trans(Bool, Lg.St.is_cell(st1, c), Lg.St.is_cell(st, c), True{}, pr.st_set_is_cell(st, r, val, c), pr.in_is_cell(x, st, L, c, hs, hin))
          %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(ce, st1), Some{c}, ic) : {Cr.Cir.eval.field(k, _, st1) == Some{v} : Maybe<&2, U32>}
          Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.field(k, Some{c}, st1), Some{Hp.Fd(k, Lg.St.cells(st1), c)}, Some{v},
            pr.eval_field_cell(k, c, st1, his),
            Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(k, Lg.St.cells(st1), c), v,
              Equal.trans(U32, Hp.Fd(k, Lg.St.cells(st1), c), Hp.Fd(k, Lg.St.cells(st), c), v,
                Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(k, z, c), Lg.St.cells(st1), Lg.St.cells(st), pr.st_set_cells(st, r, val)), efd)))))
    case Cr.Cir.Expr.byte{+ie}:
      +st1 = Lg.St.set(st, r, val)
      pr.eval_byte_elim(R.Ev(ie, x, st, L, ws), Lg.St.input(st), v,
        {Cr.Cir.eval.byte(Cr.Cir.eval(ie, st1), Cr.Cir.eval.input(st1)) == Some{v} : Maybe<&2, U32>}, he,
        i => ei => eb => (
          +ii = pr.ev_eval_set(ie, x, st, L, r, val, ws, i, hs, hr, hwr, ei)
          %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(ie, st1), Some{i}, ii) :
            {Cr.Cir.eval.byte(_, Cr.Cir.eval.input(st1)) == Some{v} : Maybe<&2, U32>}
          %Equal.sym(List<&2, Word(8n)>, Cr.Cir.eval.input(st1), Lg.St.input(st),
            Equal.trans(List<&2, Word(8n)>, Cr.Cir.eval.input(st1), Lg.St.input(st1), Lg.St.input(st), pr.eval_input_eq(st1), pr.st_set_input(st, r, val))) :
            {Cr.Cir.eval.byte(Some{i}, _) == Some{v} : Maybe<&2, U32>}
          eb))
    case Cr.Cir.Expr.size{}:
      +st1 = Lg.St.set(st, r, val)
      Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.size(st1), Cr.Cir.eval.size(st), Some{v}, pr.eval_size_eq(st1, st, pr.st_set_input(st, r, val)), he)

def pr.swap_cell(+st: Cr.Cir.State, +hd_v: U32) -> Cr.Cir.Cell:
  +m = Lg.St.cells(st)
  +sp = Lg.St.reg(st, Mc.R.sp())
  Cr.Cir.Cell.set(2n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, sp), hd_v), Lg.St.reg(st, Mc.R.focus()))

def pr.swap_st(+st: Cr.Cir.State, +hd_v: U32) -> Cr.Cir.State:
  +sp = Lg.St.reg(st, Mc.R.sp())
  +ca = Hp.Fd(2n, Lg.St.cells(st), sp)
  +foc = Lg.St.reg(st, Mc.R.focus())
  +s1 = Lg.St.set(st, Mc.R.n(), ca)
  +s2 = Lg.St.store(s1, 0n, sp, hd_v)
  +s3 = Lg.St.store(s2, 2n, sp, foc)
  +s4 = Lg.St.set(s3, Mc.R.focus(), ca)
  Lg.St.set(s4, Mc.R.mode(), 0)

def pr.swap_st_image(st: Cr.Cir.State, +hd_v: U32) -> {Lg.St.image(pr.swap_st(st, hd_v)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.swap_st_first(st: Cr.Cir.State, +hd_v: U32) -> {Lg.St.first(pr.swap_st(st, hd_v)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.swap_st_next(st: Cr.Cir.State, +hd_v: U32) -> {Lg.St.next(pr.swap_st(st, hd_v)) == Lg.St.next(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.swap_st_free(st: Cr.Cir.State, +hd_v: U32) -> {Lg.St.free(pr.swap_st(st, hd_v)) == Lg.St.free(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.swap_st_outn(st: Cr.Cir.State, +hd_v: U32) -> {Lg.St.outn(pr.swap_st(st, hd_v)) == Lg.St.outn(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.swap_st_out(st: Cr.Cir.State, +hd_v: U32) -> {Lg.St.out(pr.swap_st(st, hd_v)) == Lg.St.out(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.swap_st_nregs(+st: Cr.Cir.State, +hd_v: U32) -> {Lg.St.nregs(pr.swap_st(st, hd_v)) == Lg.St.nregs(st) : Nat}:
  +sp = Lg.St.reg(st, Mc.R.sp())
  +ca = Hp.Fd(2n, Lg.St.cells(st), sp)
  +foc = Lg.St.reg(st, Mc.R.focus())
  +s1 = Lg.St.set(st, Mc.R.n(), ca)
  +s2 = Lg.St.store(s1, 0n, sp, hd_v)
  +s3 = Lg.St.store(s2, 2n, sp, foc)
  +s4 = Lg.St.set(s3, Mc.R.focus(), ca)
  Equal.trans(Nat, Lg.St.nregs(Lg.St.set(s4, Mc.R.mode(), 0)), Lg.St.nregs(s4), Lg.St.nregs(st),
    Lg.nregs.set(s4, Mc.R.mode(), 0),
    Equal.trans(Nat, Lg.St.nregs(s4), Lg.St.nregs(s3), Lg.St.nregs(st),
      Lg.nregs.set(s3, Mc.R.focus(), ca),
      Equal.trans(Nat, Lg.St.nregs(s3), Lg.St.nregs(s2), Lg.St.nregs(st),
        pr.st_store_nregs(s2, 2n, sp, foc),
        Equal.trans(Nat, Lg.St.nregs(s2), Lg.St.nregs(s1), Lg.St.nregs(st),
          pr.st_store_nregs(s1, 0n, sp, hd_v), Lg.nregs.set(st, Mc.R.n(), ca)))))

def pr.swap_st_cells(+st: Cr.Cir.State, +hd_v: U32) ->
  {Lg.St.cells(pr.swap_st(st, hd_v)) == Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp()), pr.swap_cell(st, hd_v)) : Cr.Cir.Cells}:
  +m = Lg.St.cells(st)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +ca = Hp.Fd(2n, m, sp)
  +foc = Lg.St.reg(st, Mc.R.focus())
  +s1 = Lg.St.set(st, Mc.R.n(), ca)
  +s2 = Lg.St.store(s1, 0n, sp, hd_v)
  +s3 = Lg.St.store(s2, 2n, sp, foc)
  +s4 = Lg.St.set(s3, Mc.R.focus(), ca)
  +c0 = Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, sp), hd_v)
  +m1 = Cr.Cir.Cells.set(m, sp, c0)
  +ec2 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s2), Cr.Cir.Cells.set(Lg.St.cells(s1), sp, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(Lg.St.cells(s1), sp), hd_v)), m1,
    pr.st_store_cells(s1, 0n, sp, hd_v),
    Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, sp, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(z, sp), hd_v)),
      Lg.St.cells(s1), m, pr.st_set_cells(st, Mc.R.n(), ca)))
  +ec3 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s3), Cr.Cir.Cells.set(Lg.St.cells(s2), sp, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(Lg.St.cells(s2), sp), foc)),
    Cr.Cir.Cells.set(m, sp, pr.swap_cell(st, hd_v)),
    pr.st_store_cells(s2, 2n, sp, foc),
    Equal.trans(Cr.Cir.Cells, Cr.Cir.Cells.set(Lg.St.cells(s2), sp, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(Lg.St.cells(s2), sp), foc)),
      Cr.Cir.Cells.set(m1, sp, pr.swap_cell(st, hd_v)), Cr.Cir.Cells.set(m, sp, pr.swap_cell(st, hd_v)),
      {(
        %Equal.sym(Cr.Cir.Cells, Lg.St.cells(s2), m1, ec2) :
          {Cr.Cir.Cells.set(_, sp, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(_, sp), foc)) == Cr.Cir.Cells.set(m1, sp, pr.swap_cell(st, hd_v)) : Cr.Cir.Cells}
        Equal.cong(Cr.Cir.Cell, Cr.Cir.Cells, z => Cr.Cir.Cells.set(m1, sp, Cr.Cir.Cell.set(2n, z, foc)),
          Cr.Cir.Cells.get(m1, sp), c0, pr.cells_get_set_same(m, sp, c0))) :
        {Cr.Cir.Cells.set(Lg.St.cells(s2), sp, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(Lg.St.cells(s2), sp), foc)) == Cr.Cir.Cells.set(m1, sp, pr.swap_cell(st, hd_v)) : Cr.Cir.Cells}},
      pr.cells_set_same(m, sp, c0, pr.swap_cell(st, hd_v))))
  Equal.trans(Cr.Cir.Cells, Lg.St.cells(pr.swap_st(st, hd_v)), Lg.St.cells(s4), Cr.Cir.Cells.set(m, sp, pr.swap_cell(st, hd_v)),
    pr.st_set_cells(s4, Mc.R.mode(), 0),
    Equal.trans(Cr.Cir.Cells, Lg.St.cells(s4), Lg.St.cells(s3), Cr.Cir.Cells.set(m, sp, pr.swap_cell(st, hd_v)), pr.st_set_cells(s3, Mc.R.focus(), ca), ec3))

def pr.swap_st_reg_other(+st: Cr.Cir.State, +hd_v: U32, +q: Nat,
  +enr: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
  +hn1: {Nat.is_eq(Mc.R.n(), q) == False{} : Bool},
  +hn2: {Nat.is_eq(Mc.R.focus(), q) == False{} : Bool},
  +hn3: {Nat.is_eq(Mc.R.mode(), q) == False{} : Bool}) ->
  {Lg.St.reg(pr.swap_st(st, hd_v), q) == Lg.St.reg(st, q) : U32}:
  +sp = Lg.St.reg(st, Mc.R.sp())
  +ca = Hp.Fd(2n, Lg.St.cells(st), sp)
  +foc = Lg.St.reg(st, Mc.R.focus())
  +s1 = Lg.St.set(st, Mc.R.n(), ca)
  +s2 = Lg.St.store(s1, 0n, sp, hd_v)
  +s3 = Lg.St.store(s2, 2n, sp, foc)
  +s4 = Lg.St.set(s3, Mc.R.focus(), ca)
  +enr1 = Equal.trans(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.n(), ca), enr)
  +enr2 = Equal.trans(Nat, Lg.St.nregs(s2), Lg.St.nregs(s1), Mc.Mach.regs(), pr.st_store_nregs(s1, 0n, sp, hd_v), enr1)
  +enr3 = Equal.trans(Nat, Lg.St.nregs(s3), Lg.St.nregs(s2), Mc.Mach.regs(), pr.st_store_nregs(s2, 2n, sp, foc), enr2)
  +enr4 = Equal.trans(Nat, Lg.St.nregs(s4), Lg.St.nregs(s3), Mc.Mach.regs(), Lg.nregs.set(s3, Mc.R.focus(), ca), enr3)
  +hn0 = Equal.trans(Bool, Nat.is_lt(Mc.R.n(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.n(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.n(), z), Lg.St.nregs(st), Mc.Mach.regs(), enr), {==})
  +hf3 = Equal.trans(Bool, Nat.is_lt(Mc.R.focus(), Lg.St.nregs(s3)), Nat.is_lt(Mc.R.focus(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.focus(), z), Lg.St.nregs(s3), Mc.Mach.regs(), enr3), {==})
  +hm4 = Equal.trans(Bool, Nat.is_lt(Mc.R.mode(), Lg.St.nregs(s4)), Nat.is_lt(Mc.R.mode(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.mode(), z), Lg.St.nregs(s4), Mc.Mach.regs(), enr4), {==})
  Equal.trans(U32, Lg.St.reg(pr.swap_st(st, hd_v), q), Lg.St.reg(s4, q), Lg.St.reg(st, q),
    pr.st_set_reg_ne(s4, Mc.R.mode(), q, 0, hm4, hn3),
    Equal.trans(U32, Lg.St.reg(s4, q), Lg.St.reg(s3, q), Lg.St.reg(st, q),
      pr.st_set_reg_ne(s3, Mc.R.focus(), q, ca, hf3, hn2),
      Equal.trans(U32, Lg.St.reg(s3, q), Lg.St.reg(s2, q), Lg.St.reg(st, q),
        pr.st_store_reg(s2, 2n, sp, foc, q),
        Equal.trans(U32, Lg.St.reg(s2, q), Lg.St.reg(s1, q), Lg.St.reg(st, q),
          pr.st_store_reg(s1, 0n, sp, hd_v, q), pr.st_set_reg_ne(st, Mc.R.n(), q, ca, hn0, hn1)))))

def pr.swap_st_reg_focus(+st: Cr.Cir.State, +hd_v: U32, +enr: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}) ->
  {Lg.Reg(pr.swap_st(st, hd_v), Mc.R.focus()) == Some{Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp()))} : Maybe<&2, U32>}:
  +sp = Lg.St.reg(st, Mc.R.sp())
  +ca = Hp.Fd(2n, Lg.St.cells(st), sp)
  +foc = Lg.St.reg(st, Mc.R.focus())
  +s1 = Lg.St.set(st, Mc.R.n(), ca)
  +s2 = Lg.St.store(s1, 0n, sp, hd_v)
  +s3 = Lg.St.store(s2, 2n, sp, foc)
  +s4 = Lg.St.set(s3, Mc.R.focus(), ca)
  +enr3 = Equal.trans(Nat, Lg.St.nregs(s3), Lg.St.nregs(s2), Mc.Mach.regs(), pr.st_store_nregs(s2, 2n, sp, foc),
    Equal.trans(Nat, Lg.St.nregs(s2), Lg.St.nregs(s1), Mc.Mach.regs(), pr.st_store_nregs(s1, 0n, sp, hd_v),
      Equal.trans(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.n(), ca), enr)))
  +enr4 = Equal.trans(Nat, Lg.St.nregs(s4), Lg.St.nregs(s3), Mc.Mach.regs(), Lg.nregs.set(s3, Mc.R.focus(), ca), enr3)
  +hf3 = Equal.trans(Bool, Nat.is_lt(Mc.R.focus(), Lg.St.nregs(s3)), Nat.is_lt(Mc.R.focus(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.focus(), z), Lg.St.nregs(s3), Mc.Mach.regs(), enr3), {==})
  +hm4 = Equal.trans(Bool, Nat.is_lt(Mc.R.mode(), Lg.St.nregs(s4)), Nat.is_lt(Mc.R.mode(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.mode(), z), Lg.St.nregs(s4), Mc.Mach.regs(), enr4), {==})
  Equal.trans(Maybe<&2, U32>, Lg.Reg(pr.swap_st(st, hd_v), Mc.R.focus()), Lg.Reg(s4, Mc.R.focus()), Some{ca},
    Lg.reg.set(s4, Mc.R.mode(), 0, Mc.R.focus(), hm4), pr.st_set_reg_eq(s3, Mc.R.focus(), ca, hf3))

def pr.swap_st_reg_mode(+st: Cr.Cir.State, +hd_v: U32, +enr: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}) ->
  {Lg.Reg(pr.swap_st(st, hd_v), Mc.R.mode()) == Some{0} : Maybe<&2, U32>}:
  +sp = Lg.St.reg(st, Mc.R.sp())
  +ca = Hp.Fd(2n, Lg.St.cells(st), sp)
  +foc = Lg.St.reg(st, Mc.R.focus())
  +s1 = Lg.St.set(st, Mc.R.n(), ca)
  +s2 = Lg.St.store(s1, 0n, sp, hd_v)
  +s3 = Lg.St.store(s2, 2n, sp, foc)
  +s4 = Lg.St.set(s3, Mc.R.focus(), ca)
  +enr4 = Equal.trans(Nat, Lg.St.nregs(s4), Lg.St.nregs(s3), Mc.Mach.regs(), Lg.nregs.set(s3, Mc.R.focus(), ca),
    Equal.trans(Nat, Lg.St.nregs(s3), Lg.St.nregs(s2), Mc.Mach.regs(), pr.st_store_nregs(s2, 2n, sp, foc),
      Equal.trans(Nat, Lg.St.nregs(s2), Lg.St.nregs(s1), Mc.Mach.regs(), pr.st_store_nregs(s1, 0n, sp, hd_v),
        Equal.trans(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.n(), ca), enr))))
  +hm4 = Equal.trans(Bool, Nat.is_lt(Mc.R.mode(), Lg.St.nregs(s4)), Nat.is_lt(Mc.R.mode(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.mode(), z), Lg.St.nregs(s4), Mc.Mach.regs(), enr4), {==})
  pr.st_set_reg_eq(s4, Mc.R.mode(), 0, hm4)

def pr.swap_exec(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +h: Cr.Cir.Expr, +hd_v: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +enr: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
  +hh: {Lg.Reg(st, Mc.R.h()) == Some{Lg.St.reg(st, Mc.R.sp())} : Maybe<&2, U32>},
  +hic: {Lg.St.is_cell(st, Lg.St.reg(st, Mc.R.sp())) == True{} : Bool},
  +he: {R.Ev(h, x, st, L, R.Swap.scr()) == Some{hd_v} : Maybe<&2, U32>}) ->
  Lg.Tot.with(funcs, Mc.M.swap(h), st, 0n, z => {z == pr.swap_st(st, hd_v) : Cr.Cir.State}, Lg.No):
  +sp = Lg.St.reg(st, Mc.R.sp())
  +ca = Hp.Fd(2n, Lg.St.cells(st), sp)
  +foc = Lg.St.reg(st, Mc.R.focus())
  +s1 = Lg.St.set(st, Mc.R.n(), ca)
  +s2 = Lg.St.store(s1, 0n, sp, hd_v)
  +s3 = Lg.St.store(s2, 2n, sp, foc)
  +s4 = Lg.St.set(s3, Mc.R.focus(), ca)
  +s5 = pr.swap_st(st, hd_v)
  +enr1 = Equal.trans(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.n(), ca), enr)
  +enr2 = Equal.trans(Nat, Lg.St.nregs(s2), Lg.St.nregs(s1), Mc.Mach.regs(), pr.st_store_nregs(s1, 0n, sp, hd_v), enr1)
  +enr3 = Equal.trans(Nat, Lg.St.nregs(s3), Lg.St.nregs(s2), Mc.Mach.regs(), pr.st_store_nregs(s2, 2n, sp, foc), enr2)
  +enr4 = Equal.trans(Nat, Lg.St.nregs(s4), Lg.St.nregs(s3), Mc.Mach.regs(), Lg.nregs.set(s3, Mc.R.focus(), ca), enr3)
  +hn0 = Equal.trans(Bool, Nat.is_lt(Mc.R.n(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.n(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.n(), z), Lg.St.nregs(st), Mc.Mach.regs(), enr), {==})
  +hf0 = Equal.trans(Bool, Nat.is_lt(Mc.R.focus(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.focus(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.focus(), z), Lg.St.nregs(st), Mc.Mach.regs(), enr), {==})
  +hf3 = Equal.trans(Bool, Nat.is_lt(Mc.R.focus(), Lg.St.nregs(s3)), Nat.is_lt(Mc.R.focus(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.focus(), z), Lg.St.nregs(s3), Mc.Mach.regs(), enr3), {==})
  +hm4 = Equal.trans(Bool, Nat.is_lt(Mc.R.mode(), Lg.St.nregs(s4)), Nat.is_lt(Mc.R.mode(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.mode(), z), Lg.St.nregs(s4), Mc.Mach.regs(), enr4), {==})
  +ef2 = pr.eval_field_g(2n, Mc.R.h(), st, sp, hh, hic)
  +eh1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.h()), Lg.Reg(st, Mc.R.h()), Some{sp}, Lg.reg.set(st, Mc.R.n(), ca, Mc.R.h(), hn0), hh)
  +ehd1 = pr.ev_eval_set(h, x, st, L, Mc.R.n(), ca, R.Swap.scr(), hd_v, hroom, hn0, {==}, he)
  +hic1 = Equal.trans(Bool, Lg.St.is_cell(s1, sp), Lg.St.is_cell(st, sp), True{}, pr.st_set_is_cell(st, Mc.R.n(), ca, sp), hic)
  +eh2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.h()), Lg.Reg(s1, Mc.R.h()), Some{sp},
    Lg.reg.store(s1, 0n, sp, hd_v, Mc.R.h()), eh1)
  +efoc2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.focus()), Lg.Reg(s1, Mc.R.focus()), Some{foc},
    Lg.reg.store(s1, 0n, sp, hd_v, Mc.R.focus()),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.focus()), Lg.Reg(st, Mc.R.focus()), Some{foc},
      Lg.reg.set(st, Mc.R.n(), ca, Mc.R.focus(), hn0), pr.reg_some(st, Mc.R.focus(), hf0)))
  +hic2 = Equal.trans(Bool, Lg.St.is_cell(s2, sp), Lg.St.is_cell(s1, sp), True{}, pr.st_store_is_cell(s1, 0n, sp, hd_v, sp), hic1)
  +en3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.n()), Lg.Reg(s2, Mc.R.n()), Some{ca},
    Lg.reg.store(s2, 2n, sp, foc, Mc.R.n()),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.n()), Lg.Reg(s1, Mc.R.n()), Some{ca},
      Lg.reg.store(s1, 0n, sp, hd_v, Mc.R.n()),
      pr.st_set_reg_eq(st, Mc.R.n(), ca, hn0)))
  t4 = Lg.tot.seq.go(funcs, False{}, Mc.M.set(Mc.R.mode(), Mc.M.c(0)), Cr.Cir.Stmt.nop{}, s4, 0n, z => {z == s5 : Cr.Cir.State}, Lg.No,
    pr.tot_set(funcs, Mc.R.mode(), Mc.M.c(0), s4, 0n, z => Lg.Tot.with(funcs, Cr.Cir.Stmt.nop{}, z, 0n, w => {w == s5 : Cr.Cir.State}, Lg.No),
      0, {==}, hm4, pr.tot_nop(funcs, s5, 0n, w => {w == s5 : Cr.Cir.State}, {==})))
  t3 = Lg.tot.seq.go(funcs, False{}, Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.do([Mc.M.set(Mc.R.mode(), Mc.M.c(0))]), s3, 0n, z => {z == s5 : Cr.Cir.State}, Lg.No,
    pr.tot_set(funcs, Mc.R.focus(), Mc.M.g(Mc.R.n()), s3, 0n,
      z => Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.mode(), Mc.M.c(0))]), z, 0n, w => {w == s5 : Cr.Cir.State}, Lg.No),
      ca, en3, hf3, t4))
  t2 = Lg.tot.seq.go(funcs, False{}, Mc.M.st(2n, Mc.M.g(Mc.R.h()), Mc.M.g(Mc.R.focus())),
    Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s2, 0n, z => {z == s5 : Cr.Cir.State}, Lg.No,
    pr.tot_store(funcs, 2n, Mc.M.g(Mc.R.h()), Mc.M.g(Mc.R.focus()), s2, 0n,
      z => Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]), z, 0n, w => {w == s5 : Cr.Cir.State}, Lg.No),
      sp, foc, eh2, efoc2, hic2, t3))
  t1 = Lg.tot.seq.go(funcs, False{}, Mc.M.st(0n, Mc.M.g(Mc.R.h()), h),
    Mc.M.do([Mc.M.st(2n, Mc.M.g(Mc.R.h()), Mc.M.g(Mc.R.focus())), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s1, 0n, z => {z == s5 : Cr.Cir.State}, Lg.No,
    pr.tot_store(funcs, 0n, Mc.M.g(Mc.R.h()), h, s1, 0n,
      z => Lg.Tot.with(funcs, Mc.M.do([Mc.M.st(2n, Mc.M.g(Mc.R.h()), Mc.M.g(Mc.R.focus())), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
        z, 0n, w => {w == s5 : Cr.Cir.State}, Lg.No),
      sp, hd_v, eh1, ehd1, hic1, t2))
  Lg.tot.seq.go(funcs, False{}, Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))),
    Mc.M.do([Mc.M.st(0n, Mc.M.g(Mc.R.h()), h), Mc.M.st(2n, Mc.M.g(Mc.R.h()), Mc.M.g(Mc.R.focus())), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    st, 0n, z => {z == s5 : Cr.Cir.State}, Lg.No,
    pr.tot_set(funcs, Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.h())), st, 0n,
      z => Lg.Tot.with(funcs, Mc.M.do([Mc.M.st(0n, Mc.M.g(Mc.R.h()), h), Mc.M.st(2n, Mc.M.g(Mc.R.h()), Mc.M.g(Mc.R.focus())), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
        z, 0n, w => {w == s5 : Cr.Cir.State}, Lg.No),
      ca, ef2, hn0, t1))

def pr.swap_kind_depth(k: A.FK, +hk: {R.Swap.kind(k) == True{} : Bool}) -> {Hp.V.FK.depth(k) == 0n : Nat}:
  match k:
    case A.FK.let{}:
      K.bool.ff({1n == 0n : Nat}, hk)
    case A.FK.rwt{}:
      K.bool.ff({2n == 0n : Nat}, hk)
    case A.FK.arg{}:
      {==}
    case A.FK.val{}:
      {==}
    case A.FK.fun{}:
      {==}
    case A.FK.tupb{}:
      {==}
    case A.FK.tupa{}:
      {==}
    case A.FK.minb{}:
      {==}
    case A.FK.mina{}:
      {==}

def pr.swap_kind_ptrs_vals(k: A.FK, +ca: U32, +cb: U32, +hk: {R.Swap.kind(k) == True{} : Bool}) ->
  {pr.fk_ptrs_vals(k, ca, cb) == [ca] : List<&2, U32>}:
  match k:
    case A.FK.let{}:
      K.bool.ff({[ca] == [ca] : List<&2, U32>}, hk)
    case A.FK.rwt{}:
      K.bool.ff({[ca, cb] == [ca] : List<&2, U32>}, hk)
    case A.FK.arg{}:
      {==}
    case A.FK.val{}:
      {==}
    case A.FK.fun{}:
      {==}
    case A.FK.tupb{}:
      {==}
    case A.FK.tupa{}:
      {==}
    case A.FK.minb{}:
      {==}
    case A.FK.mina{}:
      {==}

def pr.swap_kind_frame_b(k: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +cb: U32, +b: Bk.Term,
  +hk: {R.Swap.kind(k) == True{} : Bool}) ->
  {Hp.V.frame.b(k, x, st, cb, b) == True{} : Bool}:
  match k:
    case A.FK.let{}:
      {==}
    case A.FK.rwt{}:
      K.bool.ff({Hp.V.held.at(x, st, cb, 0n, b) == True{} : Bool}, hk)
    case A.FK.arg{}:
      {==}
    case A.FK.val{}:
      {==}
    case A.FK.fun{}:
      {==}
    case A.FK.tupb{}:
      {==}
    case A.FK.tupa{}:
      {==}
    case A.FK.minb{}:
      {==}
    case A.FK.mina{}:
      {==}

def pr.swap_fix(+x: Hp.Cx, +st: Cr.Cir.State, +hd_v: U32,
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hlt: {U32.is_lt(Hp.Cx.im(x), Lg.St.reg(st, Mc.R.sp())) == True{} : Bool}) ->
  {Hp.Fix(x, pr.swap_st(st, hd_v)) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +s5 = pr.swap_st(st, hd_v)
  +enr = pr.fix_nregs(x, st, hfix)
  +eim = pr.swap_st_image(st, hd_v)
  +efi = pr.swap_st_first(st, hd_v)
  +enx = pr.swap_st_next(st, hd_v)
  +ecells = pr.swap_st_cells(st, hd_v)
  +efree = pr.swap_st_free(st, hd_v)
  +himg5 = Equal.trans(Bool, Hp.ImgOK(x, Lg.St.cells(s5)), Hp.ImgOK(x, Cr.Cir.Cells.set(m, sp, pr.swap_cell(st, hd_v))), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.ImgOK(x, z), Lg.St.cells(s5), Cr.Cir.Cells.set(m, sp, pr.swap_cell(st, hd_v)), ecells),
    I.img.frame(x, m, Cr.Cir.Cells.set(m, sp, pr.swap_cell(st, hd_v)), pr.fix_img(x, st, hfix),
      I.img.put(x, m, sp, pr.swap_cell(st, hd_v), hlt)))
  +h2 = Equal.trans(Bool, U32.is_eq(Hp.Cx.im(x), Lg.St.image(s5)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(Hp.Cx.im(x), z), Lg.St.image(s5), Lg.St.image(st), eim),
    K.bool.and_r(Hp.ImgOK(x, m), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), pr.fix_2(x, st, hfix)))
  +h3 = Equal.trans(Bool, U32.is_eq(Hp.Cx.fi(x), Lg.St.first(s5)), U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(Hp.Cx.fi(x), z), Lg.St.first(s5), Lg.St.first(st), efi),
    K.bool.and_r(Hp.ImgOK(x, m) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), pr.fix_3(x, st, hfix)))
  +h4 = pr.fix_im_lt_fi(x, st, hfix)
  +h5 = Equal.trans(Bool, U32.is_le(Hp.Cx.fi(x), Lg.St.next(s5)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), True{},
    Equal.cong(U32, Bool, z => U32.is_le(Hp.Cx.fi(x), z), Lg.St.next(s5), Lg.St.next(st), enx), pr.fix_fi_le_next(x, st, hfix))
  +h6 = Equal.trans(Bool, U32.is_le(Lg.St.next(s5), 268435456), U32.is_le(Lg.St.next(st), 268435456), True{},
    Equal.cong(U32, Bool, z => U32.is_le(z, 268435456), Lg.St.next(s5), Lg.St.next(st), enx), pr.fix_cap(x, st, hfix))
  +h7 = Equal.cong(Nat, Bool, z => Nat.is_eq(z, Mc.Mach.regs()), Lg.St.nregs(s5), Mc.Mach.regs(),
    Equal.trans(Nat, Lg.St.nregs(s5), Lg.St.nregs(st), Mc.Mach.regs(), pr.swap_st_nregs(st, hd_v), enr))
  +h8 = Equal.cong(U32, Bool, z => U32.is_zero(z), Lg.St.outn(s5), 0,
    Equal.trans(U32, Lg.St.outn(s5), Lg.St.outn(st), 0, pr.swap_st_outn(st, hd_v), pr.fix_outn(x, st, hfix)))
  +h9 = Equal.trans(Bool, Hp.V.no_out(Lg.St.out(s5)), Hp.V.no_out(Lg.St.out(st)), True{},
    Equal.cong(List<&2, Word(8n)>, Bool, z => Hp.V.no_out(z), Lg.St.out(s5), Lg.St.out(st), pr.swap_st_out(st, hd_v)), pr.fix_no_out(x, st, hfix))
  +h10 = Equal.trans(Bool, U32.is_zero(Lg.St.free(s5)) || Lg.St.is_cell(s5, Lg.St.free(s5)),
    U32.is_zero(Lg.St.free(st)) || Lg.St.is_cell(st, Lg.St.free(st)), True{},
    {(
      %Equal.sym(U32, Lg.St.free(s5), Lg.St.free(st), efree) :
        {U32.is_zero(_) || Lg.St.is_cell(s5, _) == U32.is_zero(Lg.St.free(st)) || Lg.St.is_cell(st, Lg.St.free(st)) : Bool}
      Equal.cong(Bool, Bool, z => U32.is_zero(Lg.St.free(st)) || z,
        Lg.St.is_cell(s5, Lg.St.free(st)), Lg.St.is_cell(st, Lg.St.free(st)),
        pr.put_is_cell_eq(st, s5, Lg.St.free(st), eim, efi, enx))) :
      {U32.is_zero(Lg.St.free(s5)) || Lg.St.is_cell(s5, Lg.St.free(s5)) ==
        U32.is_zero(Lg.St.free(st)) || Lg.St.is_cell(st, Lg.St.free(st)) : Bool}},
    pr.fix_free(x, st, hfix))
  pr.mk_fix(x, s5, himg5, h2, h3, h4, h5, h6, h7, h8, h9, h10)

def pr.swap_part(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hd_v: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hmsp: {K.Mem(L, Lg.St.reg(st, Mc.R.sp())) == True{} : Bool}) ->
  {Hp.Part(x, pr.swap_st(st, hd_v), L) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +s5 = pr.swap_st(st, hd_v)
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +enx = pr.swap_st_next(st, hd_v)
  +ecells = pr.swap_st_cells(st, hd_v)
  +efr5 = pr.swap_st_free(st, hd_v)
  +vc = pr.swap_cell(st, hd_v)
  pr.part_elim(Hp.V.free(st), x, st, L, {Hp.Part(x, s5, L) == True{} : Bool}, hpart,
    F => efree => hnd => hown => hlen => (
      +hnmF = K.bool.case(K.Mem(F, sp), {K.Mem(F, sp) == False{} : Bool},
        ht => Empty.absurd({K.Mem(F, sp) == False{} : Bool}, pr.nodup_app_disj(L, F, sp, hnd, hmsp, ht)), hf => hf)
      +efree5 = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.free(s5), Hp.Free.list(U32.to_nat(Lg.St.next(st)), Cr.Cir.Cells.set(m, sp, vc), Lg.St.free(st)), Some{F},
        {(
          %Equal.sym(U32, Lg.St.next(s5), Lg.St.next(st), enx) :
            {Hp.Free.list(U32.to_nat(_), Lg.St.cells(s5), Lg.St.free(s5)) == Hp.Free.list(U32.to_nat(Lg.St.next(st)), Cr.Cir.Cells.set(m, sp, vc), Lg.St.free(st)) : Maybe<&2, List<&2, U32>>}
          %Equal.sym(Cr.Cir.Cells, Lg.St.cells(s5), Cr.Cir.Cells.set(m, sp, vc), ecells) :
            {Hp.Free.list(U32.to_nat(Lg.St.next(st)), _, Lg.St.free(s5)) == Hp.Free.list(U32.to_nat(Lg.St.next(st)), Cr.Cir.Cells.set(m, sp, vc), Lg.St.free(st)) : Maybe<&2, List<&2, U32>>}
          Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(U32.to_nat(Lg.St.next(st)), Cr.Cir.Cells.set(m, sp, vc), z),
            Lg.St.free(s5), Lg.St.free(st), efr5)) :
          {Hp.V.free(s5) == Hp.Free.list(U32.to_nat(Lg.St.next(st)), Cr.Cir.Cells.set(m, sp, vc), Lg.St.free(st)) : Maybe<&2, List<&2, U32>>}},
        pr.free_list_put_outside(U32.to_nat(Lg.St.next(st)), m, Lg.St.free(st), sp, vc, F, efree, hnmF))
      +hown5 = Equal.trans(Bool, Hp.V.all.own(List.append(&2, U32, L, F), x, s5), Hp.V.all.own(List.append(&2, U32, L, F), x, st), True{},
        pr.put_all_own_eq(List.append(&2, U32, L, F), x, st, s5, enx), hown)
      +hlen5 = Equal.trans(Bool, Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(Lg.St.next(s5)), U32.to_nat(Hp.Cx.fi(x)))),
        Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), True{},
        Equal.cong(U32, Bool, z => Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(z), U32.to_nat(Hp.Cx.fi(x)))),
          Lg.St.next(s5), Lg.St.next(st), enx), hlen)
      Equal.trans(Bool, Hp.Part.of(Hp.V.free(s5), x, s5, L), Hp.Part.of(Some{F}, x, s5, L), True{},
        Equal.cong(Maybe<&2, List<&2, U32>>, Bool, z => Hp.Part.of(z, x, s5, L), Hp.V.free(s5), Some{F}, efree5),
        K.bool.and_i(Hp.V.nodup(List.append(&2, U32, L, F)) && Hp.V.all.own(List.append(&2, U32, L, F), x, s5),
          Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(Lg.St.next(s5)), U32.to_nat(Hp.Cx.fi(x)))),
          K.bool.and_i(Hp.V.nodup(List.append(&2, U32, L, F)), Hp.V.all.own(List.append(&2, U32, L, F), x, s5), hnd, hown5), hlen5))))

def pr.swap_add_swap(+a: Nat, +b: Nat, +c: Nat, +d: Nat) ->
  {Nat.add(Nat.add(a, b), Nat.add(c, d)) == Nat.add(Nat.add(c, b), Nat.add(a, d)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, b), Nat.add(c, d)), Nat.add(a, Nat.add(b, Nat.add(c, d))), Nat.add(Nat.add(c, b), Nat.add(a, d)),
    pr.nat_add_assoc(a, b, Nat.add(c, d)),
    Equal.trans(Nat, Nat.add(a, Nat.add(b, Nat.add(c, d))), Nat.add(a, Nat.add(Nat.add(c, b), d)), Nat.add(Nat.add(c, b), Nat.add(a, d)),
      Equal.cong(Nat, Nat, z => Nat.add(a, z), Nat.add(b, Nat.add(c, d)), Nat.add(Nat.add(c, b), d),
        Equal.trans(Nat, Nat.add(b, Nat.add(c, d)), Nat.add(Nat.add(b, c), d), Nat.add(Nat.add(c, b), d),
          Equal.sym(Nat, Nat.add(Nat.add(b, c), d), Nat.add(b, Nat.add(c, d)), pr.nat_add_assoc(b, c, d)),
          Equal.cong(Nat, Nat, z => Nat.add(z, d), Nat.add(b, c), Nat.add(c, b), pr.nat_add_comm(b, c)))),
      Equal.trans(Nat, Nat.add(a, Nat.add(Nat.add(c, b), d)), Nat.add(Nat.add(a, Nat.add(c, b)), d), Nat.add(Nat.add(c, b), Nat.add(a, d)),
        Equal.sym(Nat, Nat.add(Nat.add(a, Nat.add(c, b)), d), Nat.add(a, Nat.add(Nat.add(c, b), d)), pr.nat_add_assoc(a, Nat.add(c, b), d)),
        Equal.trans(Nat, Nat.add(Nat.add(a, Nat.add(c, b)), d), Nat.add(Nat.add(Nat.add(c, b), a), d), Nat.add(Nat.add(c, b), Nat.add(a, d)),
          Equal.cong(Nat, Nat, z => Nat.add(z, d), Nat.add(a, Nat.add(c, b)), Nat.add(Nat.add(c, b), a), pr.nat_add_comm(a, Nat.add(c, b))),
          pr.nat_add_assoc(Nat.add(c, b), a, d)))))

def pr.swap_cnt(cs: List<&2, U32>, +m: Cr.Cir.Cells, +m5: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +sp: U32, +vc: Cr.Cir.Cell, +foc: U32, +ca: U32, +v: Bk.Term, +a1: Bk.Term,
  +ecells: {m5 == Cr.Cir.Cells.set(m, sp, vc) : Cr.Cir.Cells},
  +hsub: {R.Live.sub(cs, L) == True{} : Bool},
  +hmsp: {K.Mem(L, sp) == True{} : Bool},
  +hnm_L2: {K.Mem(pr.rm_u32(L, sp), sp) == False{} : Bool},
  +ep_old: {Hp.Ptrs(m, sp) == [ca] : List<&2, U32>},
  +ep_new: {Hp.Ptrs(m5, sp) == [foc] : List<&2, U32>},
  +hnc_sp: {Hp.V.counted(m5, sp) == False{} : Bool},
  +hcnt: {Hp.Cnt(m, L, Con{Hp.Rt{foc, 0n, v}, rs}) == True{} : Bool}) ->
  {Hp.Cnt.go(cs, m5, L, Con{Hp.Rt{ca, 0n, a1}, rs}) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      +L2 = pr.rm_u32(L, sp)
      +rs0 = {Con{Hp.Rt{foc, 0n, v}, rs} : List<&2, Hp.Rt>}
      +rs5 = {Con{Hp.Rt{ca, 0n, a1}, rs} : List<&2, Hp.Rt>}
      +hmq = K.bool.and_l(K.Mem(L, q), R.Live.sub(rest, L), hsub)
      +hsubr = K.bool.and_r(K.Mem(L, q), R.Live.sub(rest, L), hsub)
      +h1 = K.bool.case(U32.is_eq(sp, q),
        {Bool.not(Hp.V.counted(m5, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m5, q)), Nat.add(Hp.V.refs(L, m5, q), Hp.Rt.count(rs5, q))) == True{} : Bool},
        heq => (
          +esq = pr.u32_eq_ok(sp, q, heq)
          K.bool.or_l(Bool.not(Hp.V.counted(m5, q)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m5, q)), Nat.add(Hp.V.refs(L, m5, q), Hp.Rt.count(rs5, q))),
            Equal.cong(Bool, Bool, z => Bool.not(z), Hp.V.counted(m5, q), False{},
              Equal.trans(Bool, Hp.V.counted(m5, q), Hp.V.counted(m5, sp), False{},
                Equal.cong(U32, Bool, z => Hp.V.counted(m5, z), q, sp, Equal.sym(U32, sp, q, esq)), hnc_sp)))),
        hne => (
          +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m5, q), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, sp, vc), q), Cr.Cir.Cells.get(m, q),
            Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, q), m5, Cr.Cir.Cells.set(m, sp, vc), ecells),
            pr.cells_get_set_ne(m, sp, vc, q, hne))
          +ef0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m5, q), Cr.Cir.Cells.get(m, q), eg)
          +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m5, q), Cr.Cir.Cells.get(m, q), eg)
          +ect = Equal.cong(U32, Bool, z => U32.is_lt(U32.and(z, 63), 25) && Bool.not(U32.is_ne(U32.and(z, Mc.F.static()), 0)) && Bool.not(U32.is_ne(U32.and(z, Mc.F.build()), 0)),
            Hp.Fd(0n, m5, q), Hp.Fd(0n, m, q), ef0)
          +erefs5 = Equal.trans(Nat, Hp.V.refs(L, m5, q), Nat.add(Hp.V.occ(Hp.Ptrs(m5, sp), q), Hp.V.refs(L2, m5, q)),
            Nat.add(Bool.pick(Nat, U32.is_eq(foc, q), 1n, 0n), Hp.V.refs(L2, m, q)),
            pr.rm_refs(L, m5, sp, q, hmsp),
            {(
              %Equal.sym(List<&2, U32>, Hp.Ptrs(m5, sp), [foc], ep_new) :
                {Nat.add(Hp.V.occ(_, q), Hp.V.refs(L2, m5, q)) == Nat.add(Bool.pick(Nat, U32.is_eq(foc, q), 1n, 0n), Hp.V.refs(L2, m, q)) : Nat}
              %Equal.sym(Nat, Nat.add(Bool.pick(Nat, U32.is_eq(foc, q), 1n, 0n), 0n), Bool.pick(Nat, U32.is_eq(foc, q), 1n, 0n), N.add_zero(Bool.pick(Nat, U32.is_eq(foc, q), 1n, 0n))) :
                {Nat.add(_, Hp.V.refs(L2, m5, q)) == Nat.add(Bool.pick(Nat, U32.is_eq(foc, q), 1n, 0n), Hp.V.refs(L2, m, q)) : Nat}
              Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, U32.is_eq(foc, q), 1n, 0n), z),
                Hp.V.refs(L2, m5, q), Hp.V.refs(L2, m, q), pr.put_refs_eq(L2, m, m5, sp, vc, q, ecells, hnm_L2))) :
              {Nat.add(Hp.V.occ(Hp.Ptrs(m5, sp), q), Hp.V.refs(L2, m5, q)) == Nat.add(Bool.pick(Nat, U32.is_eq(foc, q), 1n, 0n), Hp.V.refs(L2, m, q)) : Nat}})
          +erefs0 = Equal.trans(Nat, Hp.V.refs(L, m, q), Nat.add(Hp.V.occ(Hp.Ptrs(m, sp), q), Hp.V.refs(L2, m, q)),
            Nat.add(Bool.pick(Nat, U32.is_eq(ca, q), 1n, 0n), Hp.V.refs(L2, m, q)),
            pr.rm_refs(L, m, sp, q, hmsp),
            {(
              %Equal.sym(List<&2, U32>, Hp.Ptrs(m, sp), [ca], ep_old) :
                {Nat.add(Hp.V.occ(_, q), Hp.V.refs(L2, m, q)) == Nat.add(Bool.pick(Nat, U32.is_eq(ca, q), 1n, 0n), Hp.V.refs(L2, m, q)) : Nat}
              Equal.cong(Nat, Nat, z => Nat.add(z, Hp.V.refs(L2, m, q)),
                Nat.add(Bool.pick(Nat, U32.is_eq(ca, q), 1n, 0n), 0n), Bool.pick(Nat, U32.is_eq(ca, q), 1n, 0n),
                N.add_zero(Bool.pick(Nat, U32.is_eq(ca, q), 1n, 0n)))) :
              {Nat.add(Hp.V.occ(Hp.Ptrs(m, sp), q), Hp.V.refs(L2, m, q)) == Nat.add(Bool.pick(Nat, U32.is_eq(ca, q), 1n, 0n), Hp.V.refs(L2, m, q)) : Nat}})
          +esum = Equal.trans(Nat, Nat.add(Hp.V.refs(L, m5, q), Hp.Rt.count(rs5, q)),
            Nat.add(Nat.add(Bool.pick(Nat, U32.is_eq(foc, q), 1n, 0n), Hp.V.refs(L2, m, q)), Nat.add(Bool.pick(Nat, U32.is_eq(ca, q), 1n, 0n), Hp.Rt.count(rs, q))),
            Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs0, q)),
            Equal.cong(Nat, Nat, z => Nat.add(z, Hp.Rt.count(rs5, q)), Hp.V.refs(L, m5, q), Nat.add(Bool.pick(Nat, U32.is_eq(foc, q), 1n, 0n), Hp.V.refs(L2, m, q)), erefs5),
            Equal.trans(Nat,
              Nat.add(Nat.add(Bool.pick(Nat, U32.is_eq(foc, q), 1n, 0n), Hp.V.refs(L2, m, q)), Nat.add(Bool.pick(Nat, U32.is_eq(ca, q), 1n, 0n), Hp.Rt.count(rs, q))),
              Nat.add(Nat.add(Bool.pick(Nat, U32.is_eq(ca, q), 1n, 0n), Hp.V.refs(L2, m, q)), Nat.add(Bool.pick(Nat, U32.is_eq(foc, q), 1n, 0n), Hp.Rt.count(rs, q))),
              Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs0, q)),
              pr.swap_add_swap(Bool.pick(Nat, U32.is_eq(foc, q), 1n, 0n), Hp.V.refs(L2, m, q), Bool.pick(Nat, U32.is_eq(ca, q), 1n, 0n), Hp.Rt.count(rs, q)),
              Equal.cong(Nat, Nat, z => Nat.add(z, Hp.Rt.count(rs0, q)),
                Nat.add(Bool.pick(Nat, U32.is_eq(ca, q), 1n, 0n), Hp.V.refs(L2, m, q)), Hp.V.refs(L, m, q),
                Equal.sym(Nat, Hp.V.refs(L, m, q), Nat.add(Bool.pick(Nat, U32.is_eq(ca, q), 1n, 0n), Hp.V.refs(L2, m, q)), erefs0))))
          Equal.trans(Bool,
            Bool.not(Hp.V.counted(m5, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m5, q)), Nat.add(Hp.V.refs(L, m5, q), Hp.Rt.count(rs5, q))),
            Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs0, q))), True{},
            {(
              %Equal.sym(Bool, Hp.V.counted(m5, q), Hp.V.counted(m, q), ect) :
                {Bool.not(_) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m5, q)), Nat.add(Hp.V.refs(L, m5, q), Hp.Rt.count(rs5, q))) ==
                  Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs0, q))) : Bool}
              %Equal.sym(U32, Hp.Fd(1n, m5, q), Hp.Fd(1n, m, q), ef1) :
                {Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(_), Nat.add(Hp.V.refs(L, m5, q), Hp.Rt.count(rs5, q))) ==
                  Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs0, q))) : Bool}
              Equal.cong(Nat, Bool, z => Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), z),
                Nat.add(Hp.V.refs(L, m5, q), Hp.Rt.count(rs5, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs0, q)), esum)) :
              {Bool.not(Hp.V.counted(m5, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m5, q)), Nat.add(Hp.V.refs(L, m5, q), Hp.Rt.count(rs5, q))) ==
                Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs0, q))) : Bool}},
            pr.cnt_go_mem(L, m, L, rs0, q, hcnt, hmq))))
      K.bool.and_i(Bool.not(Hp.V.counted(m5, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m5, q)), Nat.add(Hp.V.refs(L, m5, q), Hp.Rt.count(rs5, q))),
        Hp.Cnt.go(rest, m5, L, rs5), h1,
        pr.swap_cnt(rest, m, m5, L, rs, sp, vc, foc, ca, v, a1, ecells, hsubr, hmsp, hnm_L2, ep_old, ep_new, hnc_sp, hcnt))

def pr.put_v_in(+x: Hp.Cx, +st: Cr.Cir.State, +st5: Cr.Cir.State, +L: List<&2, U32>, +sp: U32, +vc: Cr.Cir.Cell, +c: U32,
  +ecells: {Lg.St.cells(st5) == Cr.Cir.Cells.set(Lg.St.cells(st), sp, vc) : Cr.Cir.Cells},
  +hlt: {U32.is_lt(Hp.Cx.im(x), sp) == True{} : Bool},
  +hin: {Hp.V.in(x, st, L, c) == True{} : Bool}) ->
  {Hp.V.in(x, st5, L, c) == True{} : Bool}:
  pr.or_elim(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c), {Hp.V.in(x, st5, L, c) == True{} : Bool}, hin,
    hm => K.bool.or_l(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st5), c), hm),
    hi => K.bool.or_r(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st5), c),
      Equal.trans(Bool, Hp.V.img(x, Lg.St.cells(st5), c), Hp.V.img(x, Lg.St.cells(st), c), True{},
        pr.put_img_eq(x, Lg.St.cells(st), Lg.St.cells(st5), sp, vc, c, ecells, hlt), hi)))

def pr.put_all_in(ps: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +st5: Cr.Cir.State, +L: List<&2, U32>, +sp: U32, +vc: Cr.Cir.Cell,
  +ecells: {Lg.St.cells(st5) == Cr.Cir.Cells.set(Lg.St.cells(st), sp, vc) : Cr.Cir.Cells},
  +hlt: {U32.is_lt(Hp.Cx.im(x), sp) == True{} : Bool},
  +hin: {Hp.V.all.in(ps, x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(ps, x, st5, L) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.in(x, st5, L, c), Hp.V.all.in(rest, x, st5, L),
        pr.put_v_in(x, st, st5, L, sp, vc, c, ecells, hlt, K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L), hin)),
        pr.put_all_in(rest, x, st, st5, L, sp, vc, ecells, hlt, K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L), hin)))

def pr.swap_clo(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +s5: Cr.Cir.State, +L: List<&2, U32>,
  +sp: U32, +vc: Cr.Cir.Cell, +foc: U32,
  +ecells: {Lg.St.cells(s5) == Cr.Cir.Cells.set(Lg.St.cells(st), sp, vc) : Cr.Cir.Cells},
  +hlt: {U32.is_lt(Hp.Cx.im(x), sp) == True{} : Bool},
  +hsub: {R.Live.sub(cs, L) == True{} : Bool},
  +ep_new: {Hp.Ptrs(Lg.St.cells(s5), sp) == [foc] : List<&2, U32>},
  +hin_foc: {Hp.V.in(x, st, L, foc) == True{} : Bool},
  +hclo: {Hp.Clo(x, st, L) == True{} : Bool}) ->
  {Hp.Clo.go(cs, x, s5, L) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      +m = Lg.St.cells(st)
      +m5 = Lg.St.cells(s5)
      +hmq = K.bool.and_l(K.Mem(L, q), R.Live.sub(rest, L), hsub)
      +hsubr = K.bool.and_r(K.Mem(L, q), R.Live.sub(rest, L), hsub)
      +h1 = K.bool.case(U32.is_eq(sp, q), {Hp.V.all.in(Hp.Ptrs(m5, q), x, s5, L) == True{} : Bool},
        heq => (
          +esq = pr.u32_eq_ok(sp, q, heq)
          +epq = Equal.trans(List<&2, U32>, Hp.Ptrs(m5, q), Hp.Ptrs(m5, sp), [foc],
            Equal.cong(U32, List<&2, U32>, z => Hp.Ptrs(m5, z), q, sp, Equal.sym(U32, sp, q, esq)), ep_new)
          Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(m5, q), x, s5, L), Hp.V.all.in([foc], x, s5, L), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s5, L), Hp.Ptrs(m5, q), [foc], epq),
            K.bool.and_i(Hp.V.in(x, s5, L, foc), True{}, pr.put_v_in(x, st, s5, L, sp, vc, foc, ecells, hlt, hin_foc), {==}))),
        hne => (
          +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m5, q), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, sp, vc), q), Cr.Cir.Cells.get(m, q),
            Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, q), m5, Cr.Cir.Cells.set(m, sp, vc), ecells),
            pr.cells_get_set_ne(m, sp, vc, q, hne))
          +ep = Equal.cong(Cr.Cir.Cell, List<&2, U32>, z => pr.cell_ptrs(z), Cr.Cir.Cells.get(m5, q), Cr.Cir.Cells.get(m, q), eg)
          Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(m5, q), x, s5, L), Hp.V.all.in(Hp.Ptrs(m, q), x, s5, L), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s5, L), Hp.Ptrs(m5, q), Hp.Ptrs(m, q), ep),
            pr.put_all_in(Hp.Ptrs(m, q), x, st, s5, L, sp, vc, ecells, hlt, pr.clo_go_mem(L, x, st, L, q, hclo, hmq)))))
      K.bool.and_i(Hp.V.all.in(Hp.Ptrs(m5, q), x, s5, L), Hp.Clo.go(rest, x, s5, L), h1,
        pr.swap_clo(rest, x, st, s5, L, sp, vc, foc, ecells, hlt, hsubr, ep_new, hin_foc, hclo))

def pr.swap_vstat_eq(cs: List<&2, U32>, +m: Cr.Cir.Cells, +m5: Cr.Cir.Cells, +sp: U32, +vc: Cr.Cir.Cell,
  +ecells: {m5 == Cr.Cir.Cells.set(m, sp, vc) : Cr.Cir.Cells},
  +hns0: {Hp.Fl(m, sp, Mc.F.static()) == False{} : Bool},
  +hns5: {Hp.Fl(m5, sp, Mc.F.static()) == False{} : Bool}) ->
  {Hp.V.stat(cs, m5) == Hp.V.stat(cs, m) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +efl = K.bool.case(U32.is_eq(sp, c), {Hp.Fl(m5, c, Mc.F.static()) == Hp.Fl(m, c, Mc.F.static()) : Bool},
        heq => (
          +esc = pr.u32_eq_ok(sp, c, heq)
          Equal.trans(Bool, Hp.Fl(m5, c, Mc.F.static()), False{}, Hp.Fl(m, c, Mc.F.static()),
            Equal.trans(Bool, Hp.Fl(m5, c, Mc.F.static()), Hp.Fl(m5, sp, Mc.F.static()), False{},
              Equal.cong(U32, Bool, z => Hp.Fl(m5, z, Mc.F.static()), c, sp, Equal.sym(U32, sp, c, esc)), hns5),
            Equal.sym(Bool, Hp.Fl(m, c, Mc.F.static()), False{},
              Equal.trans(Bool, Hp.Fl(m, c, Mc.F.static()), Hp.Fl(m, sp, Mc.F.static()), False{},
                Equal.cong(U32, Bool, z => Hp.Fl(m, z, Mc.F.static()), c, sp, Equal.sym(U32, sp, c, esc)), hns0)))),
        hne => (
          +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m5, c), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, sp, vc), c), Cr.Cir.Cells.get(m, c),
            Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, c), m5, Cr.Cir.Cells.set(m, sp, vc), ecells),
            pr.cells_get_set_ne(m, sp, vc, c, hne))
          Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0),
            Cr.Cir.Cells.get(m5, c), Cr.Cir.Cells.get(m, c), eg)))
      %Equal.sym(Bool, Hp.Fl(m5, c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), efl) :
        {Nat.add(Bool.pick(Nat, _, 1n, 0n), Hp.V.stat(rest, m5)) == Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m)) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), z),
        Hp.V.stat(rest, m5), Hp.V.stat(rest, m), pr.swap_vstat_eq(rest, m, m5, sp, vc, ecells, hns0, hns5))

def pr.swap_held_mem(+vf: List<&2, U32>, +vr: List<&2, U32>, +vc: List<&2, U32>, +vfr: List<&2, U32>, +vch: List<&2, U32>, +sp: U32, +q: U32,
  +hm: {K.Mem(List.append(&2, U32, List.append(&2, U32, vf, vr),
    List.append(&2, U32, Con{sp, List.append(&2, U32, List.append(&2, U32, vc, []), vfr)}, vch)), q) == True{} : Bool}) ->
  {K.Mem(List.append(&2, U32, List.append(&2, U32, vc, vr),
    List.append(&2, U32, Con{sp, List.append(&2, U32, List.append(&2, U32, vf, []), vfr)}, vch)), q) == True{} : Bool}:
  +dst = List.append(&2, U32, List.append(&2, U32, vc, vr), List.append(&2, U32, Con{sp, List.append(&2, U32, List.append(&2, U32, vf, []), vfr)}, vch))
  pr.mem_app_elim(List.append(&2, U32, vf, vr), List.append(&2, U32, Con{sp, List.append(&2, U32, List.append(&2, U32, vc, []), vfr)}, vch), q,
    {K.Mem(dst, q) == True{} : Bool}, hm,
    hfr => pr.mem_app_elim(vf, vr, q, {K.Mem(dst, q) == True{} : Bool}, hfr,
      hvf => pr.mem_app_r(List.append(&2, U32, vc, vr), List.append(&2, U32, Con{sp, List.append(&2, U32, List.append(&2, U32, vf, []), vfr)}, vch), q,
        pr.mem_app_l(Con{sp, List.append(&2, U32, List.append(&2, U32, vf, []), vfr)}, vch, q,
          K.bool.or_r(U32.is_eq(sp, q), K.Mem(List.append(&2, U32, List.append(&2, U32, vf, []), vfr), q),
            pr.mem_app_l(List.append(&2, U32, vf, []), vfr, q, pr.mem_app_l(vf, [], q, hvf))))),
      hvr => pr.mem_app_l(List.append(&2, U32, vc, vr), List.append(&2, U32, Con{sp, List.append(&2, U32, List.append(&2, U32, vf, []), vfr)}, vch), q,
        pr.mem_app_r(vc, vr, q, hvr))),
    hrest => pr.mem_app_elim(Con{sp, List.append(&2, U32, List.append(&2, U32, vc, []), vfr)}, vch, q, {K.Mem(dst, q) == True{} : Bool}, hrest,
      hsp => pr.or_elim(U32.is_eq(sp, q), K.Mem(List.append(&2, U32, List.append(&2, U32, vc, []), vfr), q), {K.Mem(dst, q) == True{} : Bool}, hsp,
        heq => pr.mem_app_r(List.append(&2, U32, vc, vr), List.append(&2, U32, Con{sp, List.append(&2, U32, List.append(&2, U32, vf, []), vfr)}, vch), q,
          pr.mem_app_l(Con{sp, List.append(&2, U32, List.append(&2, U32, vf, []), vfr)}, vch, q,
            K.bool.or_l(U32.is_eq(sp, q), K.Mem(List.append(&2, U32, List.append(&2, U32, vf, []), vfr), q), heq))),
        hcv => pr.mem_app_elim(List.append(&2, U32, vc, []), vfr, q, {K.Mem(dst, q) == True{} : Bool}, hcv,
          hvc0 => pr.mem_app_elim(vc, [], q, {K.Mem(dst, q) == True{} : Bool}, hvc0,
            hvc => pr.mem_app_l(List.append(&2, U32, vc, vr), List.append(&2, U32, Con{sp, List.append(&2, U32, List.append(&2, U32, vf, []), vfr)}, vch), q,
              pr.mem_app_l(vc, vr, q, hvc)),
            hnil => K.bool.ff({K.Mem(dst, q) == True{} : Bool}, hnil)),
          hvfr => pr.mem_app_r(List.append(&2, U32, vc, vr), List.append(&2, U32, Con{sp, List.append(&2, U32, List.append(&2, U32, vf, []), vfr)}, vch), q,
            pr.mem_app_l(Con{sp, List.append(&2, U32, List.append(&2, U32, vf, []), vfr)}, vch, q,
              K.bool.or_r(U32.is_eq(sp, q), K.Mem(List.append(&2, U32, List.append(&2, U32, vf, []), vfr), q),
                pr.mem_app_r(List.append(&2, U32, vf, []), vfr, q, hvfr)))))),
      hvch => pr.mem_app_r(List.append(&2, U32, vc, vr), List.append(&2, U32, Con{sp, List.append(&2, U32, List.append(&2, U32, vf, []), vfr)}, vch), q,
        pr.mem_app_r(Con{sp, List.append(&2, U32, List.append(&2, U32, vf, []), vfr)}, vch, q, hvch))))

def pr.swap_cov_go(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +m5: Cr.Cir.Cells, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fr: A.AF, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +sp: U32, +vc: Cr.Cir.Cell, +foc: U32, +ca: U32, +v: Bk.Term, +hs_new: List<&2, U32>,
  +ecells: {m5 == Cr.Cir.Cells.set(Lg.St.cells(st), sp, vc) : Cr.Cir.Cells},
  +ehs_old: {Hp.V.held(st, Con{Hp.Rt{foc, 0n, v}, rs}, Con{fr, fs}, chs) ==
    List.append(&2, U32, List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), foc), Hp.Rts.cells(rs, st)),
      List.append(&2, U32, Con{sp, List.append(&2, U32, List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca), []),
        Hp.Frs.cells(fs, st, Hp.Fd(1n, Lg.St.cells(st), sp)))}, Hp.Chs.cells(chs, st))) : List<&2, U32>},
  +ehs_new: {hs_new ==
    List.append(&2, U32, List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ca), Hp.Rts.cells(rs, st)),
      List.append(&2, U32, Con{sp, List.append(&2, U32, List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), foc), []),
        Hp.Frs.cells(fs, st, Hp.Fd(1n, Lg.St.cells(st), sp)))}, Hp.Chs.cells(chs, st))) : List<&2, U32>},
  +hsub: {R.Live.sub(cs, L) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, Con{Hp.Rt{foc, 0n, v}, rs}, Con{fr, fs}, chs)) == True{} : Bool},
  +hs: {Hp.H(x, st, L, Con{Hp.Rt{foc, 0n, v}, rs}, Con{fr, fs}, chs) == True{} : Bool},
  +hns_sp: {Hp.Fl(Lg.St.cells(st), sp, Mc.F.static()) == False{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool},
  +hnb_sp5: {Hp.Fl(m5, sp, Mc.F.build()) == False{} : Bool},
  +hns_sp5: {Hp.Fl(m5, sp, Mc.F.static()) == False{} : Bool}) ->
  {Hp.Cov.go(cs, m5, hs_new) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      +m = Lg.St.cells(st)
      +g = U32.to_nat(Lg.St.next(st))
      +nxt = Hp.Fd(1n, m, sp)
      +rs0 = {Con{Hp.Rt{foc, 0n, v}, rs} : List<&2, Hp.Rt>}
      +hs_old = Hp.V.held(st, rs0, Con{fr, fs}, chs)
      +hmq = K.bool.and_l(K.Mem(L, q), R.Live.sub(rest, L), hsub)
      +hsubr = K.bool.and_r(K.Mem(L, q), R.Live.sub(rest, L), hsub)
      +h1 = K.bool.case(U32.is_eq(sp, q),
        {Bool.not(Hp.Fl(m5, q, Mc.F.build())) && (Hp.Fl(m5, q, Mc.F.static()) || K.Mem(hs_new, q)) && Hp.V.st.ok(m5, q) == True{} : Bool},
        heq => (
          +esq = pr.u32_eq_ok(sp, q, heq)
          +hnbq = Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m5, q, Mc.F.build()), False{},
            Equal.trans(Bool, Hp.Fl(m5, q, Mc.F.build()), Hp.Fl(m5, sp, Mc.F.build()), False{},
              Equal.cong(U32, Bool, z => Hp.Fl(m5, z, Mc.F.build()), q, sp, Equal.sym(U32, sp, q, esq)), hnb_sp5))
          +hnsq = Equal.trans(Bool, Hp.Fl(m5, q, Mc.F.static()), Hp.Fl(m5, sp, Mc.F.static()), False{},
            Equal.cong(U32, Bool, z => Hp.Fl(m5, z, Mc.F.static()), q, sp, Equal.sym(U32, sp, q, esq)), hns_sp5)
          +hmq_n = Equal.trans(Bool, K.Mem(hs_new, q),
            K.Mem(List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, ca), Hp.Rts.cells(rs, st)),
              List.append(&2, U32, Con{sp, List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, foc), []), Hp.Frs.cells(fs, st, nxt))}, Hp.Chs.cells(chs, st))), q), True{},
            Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, q), hs_new,
              List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, ca), Hp.Rts.cells(rs, st)),
                List.append(&2, U32, Con{sp, List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, foc), []), Hp.Frs.cells(fs, st, nxt))}, Hp.Chs.cells(chs, st))), ehs_new),
            pr.mem_app_r(List.append(&2, U32, Hp.V.cells(g, m, ca), Hp.Rts.cells(rs, st)),
              List.append(&2, U32, Con{sp, List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, foc), []), Hp.Frs.cells(fs, st, nxt))}, Hp.Chs.cells(chs, st)), q,
              pr.mem_app_l(Con{sp, List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, foc), []), Hp.Frs.cells(fs, st, nxt))}, Hp.Chs.cells(chs, st), q,
                K.bool.or_l(U32.is_eq(sp, q), K.Mem(List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, foc), []), Hp.Frs.cells(fs, st, nxt)), q), heq))))
          +hstq = K.bool.or_l(Bool.not(Hp.Fl(m5, q, Mc.F.static())), Hp.V.all.static(Hp.Ptrs(m5, q), m5) && (Bool.not(U32.is_zero(Hp.Tg(m5, q))) || Bool.not(U32.is_zero(Hp.Fv(m5, q)))),
            Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m5, q, Mc.F.static()), False{}, hnsq))
          K.bool.and_i(Bool.not(Hp.Fl(m5, q, Mc.F.build())) && (Hp.Fl(m5, q, Mc.F.static()) || K.Mem(hs_new, q)), Hp.V.st.ok(m5, q),
            K.bool.and_i(Bool.not(Hp.Fl(m5, q, Mc.F.build())), Hp.Fl(m5, q, Mc.F.static()) || K.Mem(hs_new, q), hnbq, K.bool.or_r(Hp.Fl(m5, q, Mc.F.static()), K.Mem(hs_new, q), hmq_n)), hstq)),
        hne => (
          +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m5, q), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, sp, vc), q), Cr.Cir.Cells.get(m, q),
            Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, q), m5, Cr.Cir.Cells.set(m, sp, vc), ecells),
            pr.cells_get_set_ne(m, sp, vc, q, hne))
          +ef0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m5, q), Cr.Cir.Cells.get(m, q), eg)
          +hcq = pr.cov_go_mem(L, m, hs_old, q, hgo, hmq)
          +h12 = K.bool.and_l(Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs_old, q)), Hp.V.st.ok(m, q), hcq)
          +hnb = K.bool.and_l(Bool.not(Hp.Fl(m, q, Mc.F.build())), Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs_old, q), h12)
          +hor = K.bool.and_r(Bool.not(Hp.Fl(m, q, Mc.F.build())), Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs_old, q), h12)
          +hst = K.bool.and_r(Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs_old, q)), Hp.V.st.ok(m, q), hcq)
          +hnb5 = Equal.trans(Bool, Bool.not(Hp.Fl(m5, q, Mc.F.build())), Bool.not(Hp.Fl(m, q, Mc.F.build())), True{},
            Equal.cong(U32, Bool, z => Bool.not(U32.is_ne(U32.and(z, Mc.F.build()), 0)), Hp.Fd(0n, m5, q), Hp.Fd(0n, m, q), ef0), hnb)
          +hor5 = pr.or_elim(Hp.Fl(m, q, Mc.F.static()), K.Mem(hs_old, q), {Hp.Fl(m5, q, Mc.F.static()) || K.Mem(hs_new, q) == True{} : Bool}, hor,
            hfl => K.bool.or_l(Hp.Fl(m5, q, Mc.F.static()), K.Mem(hs_new, q),
              Equal.trans(Bool, Hp.Fl(m5, q, Mc.F.static()), Hp.Fl(m, q, Mc.F.static()), True{},
                Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m5, q), Hp.Fd(0n, m, q), ef0), hfl)),
            hmh => (
              +hm0 = Equal.trans(Bool,
                K.Mem(List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, foc), Hp.Rts.cells(rs, st)),
                  List.append(&2, U32, Con{sp, List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, ca), []), Hp.Frs.cells(fs, st, nxt))}, Hp.Chs.cells(chs, st))), q),
                K.Mem(hs_old, q), True{},
                Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, q),
                  List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, foc), Hp.Rts.cells(rs, st)),
                    List.append(&2, U32, Con{sp, List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, ca), []), Hp.Frs.cells(fs, st, nxt))}, Hp.Chs.cells(chs, st))),
                  hs_old, Equal.sym(List<&2, U32>, hs_old,
                    List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, foc), Hp.Rts.cells(rs, st)),
                      List.append(&2, U32, Con{sp, List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, ca), []), Hp.Frs.cells(fs, st, nxt))}, Hp.Chs.cells(chs, st))), ehs_old)), hmh)
              +hm1 = pr.swap_held_mem(Hp.V.cells(g, m, foc), Hp.Rts.cells(rs, st), Hp.V.cells(g, m, ca), Hp.Frs.cells(fs, st, nxt), Hp.Chs.cells(chs, st), sp, q, hm0)
              K.bool.or_r(Hp.Fl(m5, q, Mc.F.static()), K.Mem(hs_new, q),
                Equal.trans(Bool, K.Mem(hs_new, q),
                  K.Mem(List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, ca), Hp.Rts.cells(rs, st)),
                    List.append(&2, U32, Con{sp, List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, foc), []), Hp.Frs.cells(fs, st, nxt))}, Hp.Chs.cells(chs, st))), q), True{},
                  Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, q), hs_new,
                    List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, ca), Hp.Rts.cells(rs, st)),
                      List.append(&2, U32, Con{sp, List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, foc), []), Hp.Frs.cells(fs, st, nxt))}, Hp.Chs.cells(chs, st))), ehs_new), hm1))))
          +hst5 = pr.stok_put_out(m, m5, sp, vc, q, ecells, hne, pr.live_ptr_ne_sp(x, st, L, rs0, Con{fr, fs}, chs, q, sp, hs, hmq, hns_sp, hge25), hst)
          K.bool.and_i(Bool.not(Hp.Fl(m5, q, Mc.F.build())) && (Hp.Fl(m5, q, Mc.F.static()) || K.Mem(hs_new, q)), Hp.V.st.ok(m5, q),
            K.bool.and_i(Bool.not(Hp.Fl(m5, q, Mc.F.build())), Hp.Fl(m5, q, Mc.F.static()) || K.Mem(hs_new, q), hnb5, hor5), hst5)))
      K.bool.and_i(Bool.not(Hp.Fl(m5, q, Mc.F.build())) && (Hp.Fl(m5, q, Mc.F.static()) || K.Mem(hs_new, q)) && Hp.V.st.ok(m5, q),
        Hp.Cov.go(rest, m5, hs_new), h1,
        pr.swap_cov_go(rest, x, st, m5, L, rs, fr, fs, chs, sp, vc, foc, ca, v, hs_new, ecells, ehs_old, ehs_new, hsubr, hgo, hs, hns_sp, hge25, hnb_sp5, hns_sp5))

def pr.swap_ok_elim(fr: A.AF, fr2: A.AF, +v: Bk.Term, -G: Type,
  +hk: {R.Swap.ok(fr, fr2, v) == True{} : Bool},
  f: @+k1: A.FK -> @+q1: Bk.Quan -> @+kn1: Bool -> @+a1: Bk.Term -> @+b1: Bk.Term ->
     @+k2: A.FK -> @+q2: Bk.Quan -> @+kn2: Bool -> @+a2: Bk.Term -> @+b2: Bk.Term ->
     @+ef1: {fr == A.AF{k1, q1, kn1, a1, b1} : A.AF} ->
     @+ef2: {fr2 == A.AF{k2, q2, kn2, a2, b2} : A.AF} ->
     @+hk1: {R.Swap.kind(k1) == True{} : Bool} ->
     @+hk2: {R.Swap.kind(k2) == True{} : Bool} ->
     @+ea2: {a2 == v : Bk.Term} -> G) -> G:
  match fr fr2:
    case A.AF{+k1, +q1, +kn1, +a1, +b1} A.AF{+k2, +q2, +kn2, +a2, +b2}:
      +h12 = K.bool.and_l(R.Swap.kind(k1) && R.Swap.kind(k2), C.Term.is_eq(a2, v), hk)
      +heq = K.bool.and_r(R.Swap.kind(k1) && R.Swap.kind(k2), C.Term.is_eq(a2, v), hk)
      f(k1, q1, kn1, a1, b1, k2, q2, kn2, a2, b2, {==}, {==},
        K.bool.and_l(R.Swap.kind(k1), R.Swap.kind(k2), h12),
        K.bool.and_r(R.Swap.kind(k1), R.Swap.kind(k2), h12),
        C.term.is_eq_ok(a2, v, heq))

type pr.SwapProps<-st: Cr.Cir.State, -fr2: A.AF, -k2: A.FK, -q2: Bk.Quan, -kn2: Bool> is Data:
  pr.SwapProps{
    ef1: {Hp.Fd(1n, Lg.St.cells(pr.swap_st(st, R.Fr.header(fr2))), Lg.St.reg(st, Mc.R.sp())) == Hp.Fd(1n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())) : U32},
    ef2: {Hp.Fd(2n, Lg.St.cells(pr.swap_st(st, R.Fr.header(fr2))), Lg.St.reg(st, Mc.R.sp())) == Lg.St.reg(st, Mc.R.focus()) : U32},
    hns: {Hp.Fl(Lg.St.cells(pr.swap_st(st, R.Fr.header(fr2))), Lg.St.reg(st, Mc.R.sp()), Mc.F.static()) == False{} : Bool},
    hnb: {Hp.Fl(Lg.St.cells(pr.swap_st(st, R.Fr.header(fr2))), Lg.St.reg(st, Mc.R.sp()), Mc.F.build()) == False{} : Bool},
    etg: {Hp.Tg(Lg.St.cells(pr.swap_st(st, R.Fr.header(fr2))), Lg.St.reg(st, Mc.R.sp())) == A.FK.tag(k2) : U32},
    eqn: {Hp.Qn(Lg.St.cells(pr.swap_st(st, R.Fr.header(fr2))), Lg.St.reg(st, Mc.R.sp())) == Mc.Img.quan(q2) : U32},
    ekn: {Hp.Fl(Lg.St.cells(pr.swap_st(st, R.Fr.header(fr2))), Lg.St.reg(st, Mc.R.sp()), Mc.F.known()) == kn2 : Bool},
    ep:  {Hp.Ptrs(Lg.St.cells(pr.swap_st(st, R.Fr.header(fr2))), Lg.St.reg(st, Mc.R.sp())) == [Lg.St.reg(st, Mc.R.focus())] : List<&2, U32>},
    hnc: {Hp.V.counted(Lg.St.cells(pr.swap_st(st, R.Fr.header(fr2))), Lg.St.reg(st, Mc.R.sp())) == False{} : Bool}
  }

def pr.sp_ef1(+st: Cr.Cir.State, +fr2: A.AF, +k2: A.FK, +q2: Bk.Quan, +kn2: Bool, +pp: pr.SwapProps<st, fr2, k2, q2, kn2>) ->
  {Hp.Fd(1n, Lg.St.cells(pr.swap_st(st, R.Fr.header(fr2))), Lg.St.reg(st, Mc.R.sp())) == Hp.Fd(1n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())) : U32}:
  match pp:
    case pr.SwapProps{+v, _, _, _, _, _, _, _, _}: v

def pr.sp_hns(+st: Cr.Cir.State, +fr2: A.AF, +k2: A.FK, +q2: Bk.Quan, +kn2: Bool, +pp: pr.SwapProps<st, fr2, k2, q2, kn2>) ->
  {Hp.Fl(Lg.St.cells(pr.swap_st(st, R.Fr.header(fr2))), Lg.St.reg(st, Mc.R.sp()), Mc.F.static()) == False{} : Bool}:
  match pp:
    case pr.SwapProps{_, _, +v, _, _, _, _, _, _}: v

def pr.sp_hnb(+st: Cr.Cir.State, +fr2: A.AF, +k2: A.FK, +q2: Bk.Quan, +kn2: Bool, +pp: pr.SwapProps<st, fr2, k2, q2, kn2>) ->
  {Hp.Fl(Lg.St.cells(pr.swap_st(st, R.Fr.header(fr2))), Lg.St.reg(st, Mc.R.sp()), Mc.F.build()) == False{} : Bool}:
  match pp:
    case pr.SwapProps{_, _, _, +v, _, _, _, _, _}: v

def pr.sp_ep(+st: Cr.Cir.State, +fr2: A.AF, +k2: A.FK, +q2: Bk.Quan, +kn2: Bool, +pp: pr.SwapProps<st, fr2, k2, q2, kn2>) ->
  {Hp.Ptrs(Lg.St.cells(pr.swap_st(st, R.Fr.header(fr2))), Lg.St.reg(st, Mc.R.sp())) == [Lg.St.reg(st, Mc.R.focus())] : List<&2, U32>}:
  match pp:
    case pr.SwapProps{_, _, _, _, _, _, _, +v, _}: v

def pr.sp_hnc(+st: Cr.Cir.State, +fr2: A.AF, +k2: A.FK, +q2: Bk.Quan, +kn2: Bool, +pp: pr.SwapProps<st, fr2, k2, q2, kn2>) ->
  {Hp.V.counted(Lg.St.cells(pr.swap_st(st, R.Fr.header(fr2))), Lg.St.reg(st, Mc.R.sp())) == False{} : Bool}:
  match pp:
    case pr.SwapProps{_, _, _, _, _, _, _, _, +v}: v

def pr.swap_cell_props(+st: Cr.Cir.State, +fr2: A.AF, +k2: A.FK, +q2: Bk.Quan, +kn2: Bool, +a2: Bk.Term, +b2: Bk.Term,
  +ef2: {fr2 == A.AF{k2, q2, kn2, a2, b2} : A.AF},
  +hk2: {R.Swap.kind(k2) == True{} : Bool}) ->
  pr.SwapProps<st, fr2, k2, q2, kn2>:
  +m = Lg.St.cells(st)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +foc = Lg.St.reg(st, Mc.R.focus())
  +hd_v = R.Fr.header(fr2)
  +hd2 = R.Fr.header(A.AF{k2, q2, kn2, a2, b2})
  +ehd = Equal.cong(A.AF, U32, z => R.Fr.header(z), fr2, A.AF{k2, q2, kn2, a2, b2}, ef2)
  +vc = pr.swap_cell(st, hd_v)
  +m5 = Lg.St.cells(pr.swap_st(st, hd_v))
  +ecells = pr.swap_st_cells(st, hd_v)
  +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m5, sp), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, sp, vc), sp), vc,
    Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, sp), m5, Cr.Cir.Cells.set(m, sp, vc), ecells),
    pr.cells_get_set_same(m, sp, vc))
  +c0 = Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, sp), hd_v)
  +ef0 = Equal.trans(U32, Hp.Fd(0n, m5, sp), hd_v, hd2,
    Equal.trans(U32, Hp.Fd(0n, m5, sp), Cr.Cir.Cell.get(0n, vc), hd_v,
      Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m5, sp), vc, eg),
      Equal.trans(U32, Cr.Cir.Cell.get(0n, vc), Cr.Cir.Cell.get(0n, c0), hd_v,
        Lg.cell.get_set(2n, c0, foc, 0n, {==}, {==}), Lg.cell.get_set(0n, Cr.Cir.Cells.get(m, sp), hd_v, 0n, {==}, {==}))), ehd)
  +ef1 = Equal.trans(U32, Hp.Fd(1n, m5, sp), Cr.Cir.Cell.get(1n, vc), Hp.Fd(1n, m, sp),
    Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m5, sp), vc, eg),
    Equal.trans(U32, Cr.Cir.Cell.get(1n, vc), Cr.Cir.Cell.get(1n, c0), Hp.Fd(1n, m, sp),
      Lg.cell.get_set(2n, c0, foc, 1n, {==}, {==}), Lg.cell.get_set(0n, Cr.Cir.Cells.get(m, sp), hd_v, 1n, {==}, {==})))
  +ef2_s = Equal.trans(U32, Hp.Fd(2n, m5, sp), Cr.Cir.Cell.get(2n, vc), foc,
    Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m5, sp), vc, eg),
    Lg.cell.get_set(2n, c0, foc, 2n, {==}, {==}))
  +ht = pr.fk_lt64(k2)
  +hns = Equal.trans(Bool, Hp.Fl(m5, sp, Mc.F.static()), Hs.Hd.has(hd2, Mc.F.static()), False{},
    Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m5, sp), hd2, ef0), pr.hdr_not_static(A.FK.tag(k2), q2, kn2, ht))
  +hnb = Equal.trans(Bool, Hp.Fl(m5, sp, Mc.F.build()), Hs.Hd.has(hd2, Mc.F.build()), False{},
    Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.build()), 0), Hp.Fd(0n, m5, sp), hd2, ef0), pr.hdr_not_build(A.FK.tag(k2), q2, kn2, ht))
  +etg = Equal.trans(U32, Hp.Tg(m5, sp), Hs.Hd.tag(hd2), A.FK.tag(k2),
    Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m5, sp), hd2, ef0), pr.hdr_tag(A.FK.tag(k2), q2, kn2, ht))
  +eqn = Equal.trans(U32, Hp.Qn(m5, sp), Hs.Hd.q(hd2), Mc.Img.quan(q2),
    Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 6n), 3), Hp.Fd(0n, m5, sp), hd2, ef0), pr.hdr_q(A.FK.tag(k2), q2, kn2, ht))
  +ekn = Equal.trans(Bool, Hp.Fl(m5, sp, Mc.F.known()), Hs.Hd.has(hd2, Mc.F.known()), kn2,
    Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.known()), 0), Hp.Fd(0n, m5, sp), hd2, ef0), pr.hdr_known(A.FK.tag(k2), q2, kn2, ht))
  +ep = Equal.trans(List<&2, U32>, Hp.Ptrs(m5, sp), pr.fk_ptrs_vals(k2, foc, Hp.Fd(3n, m5, sp)), [foc],
    Equal.trans(List<&2, U32>, Hp.Ptrs(m5, sp), pr.fk_ptrs(k2, m5, sp), pr.fk_ptrs_vals(k2, foc, Hp.Fd(3n, m5, sp)),
      pr.frame_ptrs(k2, m5, sp, hnb, etg), pr.fk_ptrs_eq(k2, m5, sp, foc, Hp.Fd(3n, m5, sp), ef2_s, {==})),
    pr.swap_kind_ptrs_vals(k2, foc, Hp.Fd(3n, m5, sp), hk2))
  +hge25 = Equal.trans(Bool, U32.is_lt(Hp.Tg(m5, sp), 25), U32.is_lt(A.FK.tag(k2), 25), False{},
    Equal.cong(U32, Bool, z => U32.is_lt(z, 25), Hp.Tg(m5, sp), A.FK.tag(k2), etg), pr.fk_not_lt25(k2))
  +hnc = Equal.cong(Bool, Bool, z => z && Bool.not(Hp.Fl(m5, sp, Mc.F.static())) && Bool.not(Hp.Fl(m5, sp, Mc.F.build())),
    U32.is_lt(Hp.Tg(m5, sp), 25), False{}, hge25)
  pr.SwapProps{ef1, ef2_s, hns, hnb, etg, eqn, ekn, ep, hnc}

def pr.swap_h_frs(+x: Hp.Cx, +st: Cr.Cir.State, +fs: List<&2, A.AF>, +fr2: A.AF,
  +k2: A.FK, +q2: Bk.Quan, +kn2: Bool, +a2: Bk.Term, +b2: Bk.Term, +v: Bk.Term,
  +ef2: {fr2 == A.AF{k2, q2, kn2, a2, b2} : A.AF},
  +hk2: {R.Swap.kind(k2) == True{} : Bool},
  +ea2: {a2 == v : Bk.Term},
  +enr: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
  +hown_sp: {Hp.V.own(x, st, Lg.St.reg(st, Mc.R.sp())) == True{} : Bool},
  +hic_sp: {Lg.St.is_cell(st, Lg.St.reg(st, Mc.R.sp())) == True{} : Bool},
  +hfg_fs: {Hp.Frs.go(fs, x, st, Hp.Fd(1n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp()))) == True{} : Bool},
  +hfnd_all: {Hp.V.nodup(Con{Lg.St.reg(st, Mc.R.sp()), Hp.Frs.nodes(fs, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())))}) == True{} : Bool},
  +hnm_fs: {K.Mem(Hp.Frs.nodes(fs, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp()))), Lg.St.reg(st, Mc.R.sp())) == False{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), 25) == False{} : Bool},
  +hha_foc: {Hp.V.held.at(x, st, Lg.St.reg(st, Mc.R.focus()), 0n, v) == True{} : Bool},
  +pp: pr.SwapProps<st, fr2, k2, q2, kn2>) ->
  {Hp.Frs(Con{fr2, fs}, x, pr.swap_st(st, R.Fr.header(fr2))) == True{} : Bool}:
  match pp:
    case pr.SwapProps{+ef1_sp5, +ef2_sp5, +hns_sp5, _, +etg_sp5, +eqn_sp5, +ekn_sp5, _, _}:
      +m = Lg.St.cells(st)
      +sp = Lg.St.reg(st, Mc.R.sp())
      +nxt = Hp.Fd(1n, m, sp)
      +foc = Lg.St.reg(st, Mc.R.focus())
      +hd_v = R.Fr.header(fr2)
      +s5 = pr.swap_st(st, hd_v)
      +vc = pr.swap_cell(st, hd_v)
      +eim = pr.swap_st_image(st, hd_v)
      +efi = pr.swap_st_first(st, hd_v)
      +enx = pr.swap_st_next(st, hd_v)
      +ecells = pr.swap_st_cells(st, hd_v)
      +esp5 = pr.swap_st_reg_other(st, hd_v, Mc.R.sp(), enr, {==}, {==}, {==})
      +hha_foc5 = pr.put_held_at(x, st, s5, sp, vc, foc, 0n, v, enx, ecells, hge25, hha_foc)
      +hha_f2 = {(
        %Equal.sym(U32, Hp.Fd(2n, Lg.St.cells(s5), sp), foc, ef2_sp5) : {Hp.V.held.at(x, s5, _, Hp.V.FK.depth(k2), a2) == True{} : Bool}
        %Equal.sym(Nat, Hp.V.FK.depth(k2), 0n, pr.swap_kind_depth(k2, hk2)) : {Hp.V.held.at(x, s5, foc, _, a2) == True{} : Bool}
        %Equal.sym(Bk.Term, a2, v, ea2) : {Hp.V.held.at(x, s5, foc, 0n, _) == True{} : Bool}
        hha_foc5) : {Hp.V.held.at(x, s5, Hp.Fd(2n, Lg.St.cells(s5), sp), Hp.V.FK.depth(k2), a2) == True{} : Bool}}
      +hvfr5_a = K.bool.and_i(Bool.not(Hp.Fl(Lg.St.cells(s5), sp, Mc.F.static())), U32.is_eq(Hp.Tg(Lg.St.cells(s5), sp), A.FK.tag(k2)),
        Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(Lg.St.cells(s5), sp, Mc.F.static()), False{}, hns_sp5),
        Equal.trans(Bool, U32.is_eq(Hp.Tg(Lg.St.cells(s5), sp), A.FK.tag(k2)), U32.is_eq(A.FK.tag(k2), A.FK.tag(k2)), True{},
          Equal.cong(U32, Bool, z => U32.is_eq(z, A.FK.tag(k2)), Hp.Tg(Lg.St.cells(s5), sp), A.FK.tag(k2), etg_sp5), pr.u32_eq_refl(A.FK.tag(k2))))
      +hvfr5_b = K.bool.and_i(Bool.not(Hp.Fl(Lg.St.cells(s5), sp, Mc.F.static())) && U32.is_eq(Hp.Tg(Lg.St.cells(s5), sp), A.FK.tag(k2)),
        U32.is_eq(Hp.Qn(Lg.St.cells(s5), sp), Mc.Img.quan(q2)), hvfr5_a,
        Equal.trans(Bool, U32.is_eq(Hp.Qn(Lg.St.cells(s5), sp), Mc.Img.quan(q2)), U32.is_eq(Mc.Img.quan(q2), Mc.Img.quan(q2)), True{},
          Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.Img.quan(q2)), Hp.Qn(Lg.St.cells(s5), sp), Mc.Img.quan(q2), eqn_sp5), pr.u32_eq_refl(Mc.Img.quan(q2))))
      +hvfr5_c = K.bool.and_i(Bool.not(Hp.Fl(Lg.St.cells(s5), sp, Mc.F.static())) && U32.is_eq(Hp.Tg(Lg.St.cells(s5), sp), A.FK.tag(k2)) &&
        U32.is_eq(Hp.Qn(Lg.St.cells(s5), sp), Mc.Img.quan(q2)), Hp.V.beq(Hp.Fl(Lg.St.cells(s5), sp, Mc.F.known()), kn2), hvfr5_b,
        Equal.trans(Bool, Hp.V.beq(Hp.Fl(Lg.St.cells(s5), sp, Mc.F.known()), kn2), Hp.V.beq(kn2, kn2), True{},
          Equal.cong(Bool, Bool, z => Hp.V.beq(z, kn2), Hp.Fl(Lg.St.cells(s5), sp, Mc.F.known()), kn2, ekn_sp5), pr.beq_refl(kn2)))
      +hvfr5_d = K.bool.and_i(Bool.not(Hp.Fl(Lg.St.cells(s5), sp, Mc.F.static())) && U32.is_eq(Hp.Tg(Lg.St.cells(s5), sp), A.FK.tag(k2)) &&
        U32.is_eq(Hp.Qn(Lg.St.cells(s5), sp), Mc.Img.quan(q2)) && Hp.V.beq(Hp.Fl(Lg.St.cells(s5), sp, Mc.F.known()), kn2),
        Hp.V.held.at(x, s5, Hp.Fd(2n, Lg.St.cells(s5), sp), Hp.V.FK.depth(k2), a2), hvfr5_c, hha_f2)
      +hvfr5 = Equal.trans(Bool, Hp.V.frame(x, s5, sp, fr2), Hp.V.frame(x, s5, sp, A.AF{k2, q2, kn2, a2, b2}), True{},
        Equal.cong(A.AF, Bool, z => Hp.V.frame(x, s5, sp, z), fr2, A.AF{k2, q2, kn2, a2, b2}, ef2),
        K.bool.and_i(Bool.not(Hp.Fl(Lg.St.cells(s5), sp, Mc.F.static())) && U32.is_eq(Hp.Tg(Lg.St.cells(s5), sp), A.FK.tag(k2)) &&
          U32.is_eq(Hp.Qn(Lg.St.cells(s5), sp), Mc.Img.quan(q2)) && Hp.V.beq(Hp.Fl(Lg.St.cells(s5), sp, Mc.F.known()), kn2) &&
          Hp.V.held.at(x, s5, Hp.Fd(2n, Lg.St.cells(s5), sp), Hp.V.FK.depth(k2), a2),
          Hp.V.frame.b(k2, x, s5, Hp.Fd(3n, Lg.St.cells(s5), sp), b2), hvfr5_d, pr.swap_kind_frame_b(k2, x, s5, Hp.Fd(3n, Lg.St.cells(s5), sp), b2, hk2)))
      +hown_sp5 = Equal.trans(Bool, Hp.V.own(x, s5, sp), Hp.V.own(x, st, sp), True{}, pr.put_own_eq(x, st, s5, sp, enx), hown_sp)
      +hic_sp5 = Equal.trans(Bool, Lg.St.is_cell(s5, sp), Lg.St.is_cell(st, sp), True{}, pr.put_is_cell_eq(st, s5, sp, eim, efi, enx), hic_sp)
      +hfg_fs5 = Equal.trans(Bool, Hp.Frs.go(fs, x, s5, Hp.Fd(1n, Lg.St.cells(s5), sp)), Hp.Frs.go(fs, x, s5, nxt), True{},
        Equal.cong(U32, Bool, z => Hp.Frs.go(fs, x, s5, z), Hp.Fd(1n, Lg.St.cells(s5), sp), nxt, ef1_sp5),
        pr.put_frs_go(fs, x, st, s5, sp, vc, nxt, eim, efi, enx, ecells, hnm_fs, hge25, hfg_fs))
      +efnodes = Equal.trans(List<&2, U32>, Hp.Frs.nodes(fs, Lg.St.cells(s5), Hp.Fd(1n, Lg.St.cells(s5), sp)),
        Hp.Frs.nodes(fs, Lg.St.cells(s5), nxt), Hp.Frs.nodes(fs, m, nxt),
        Equal.cong(U32, List<&2, U32>, z => Hp.Frs.nodes(fs, Lg.St.cells(s5), z), Hp.Fd(1n, Lg.St.cells(s5), sp), nxt, ef1_sp5),
        pr.put_frs_nodes(fs, m, Lg.St.cells(s5), sp, vc, nxt, ecells, hnm_fs))
      K.bool.and_i(Hp.Frs.go(Con{fr2, fs}, x, s5, Lg.St.reg(s5, Mc.R.sp())),
        Hp.V.nodup(Hp.Frs.nodes(Con{fr2, fs}, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp()))),
        Equal.trans(Bool, Hp.Frs.go(Con{fr2, fs}, x, s5, Lg.St.reg(s5, Mc.R.sp())), Hp.Frs.go(Con{fr2, fs}, x, s5, sp), True{},
          Equal.cong(U32, Bool, z => Hp.Frs.go(Con{fr2, fs}, x, s5, z), Lg.St.reg(s5, Mc.R.sp()), sp, esp5),
          K.bool.and_i(Hp.V.own(x, s5, sp) && Lg.St.is_cell(s5, sp) && Hp.V.frame(x, s5, sp, fr2), Hp.Frs.go(fs, x, s5, Hp.Fd(1n, Lg.St.cells(s5), sp)),
            K.bool.and_i(Hp.V.own(x, s5, sp) && Lg.St.is_cell(s5, sp), Hp.V.frame(x, s5, sp, fr2),
              K.bool.and_i(Hp.V.own(x, s5, sp), Lg.St.is_cell(s5, sp), hown_sp5, hic_sp5), hvfr5), hfg_fs5)),
        Equal.trans(Bool, Hp.V.nodup(Hp.Frs.nodes(Con{fr2, fs}, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp()))),
          Hp.V.nodup(Con{sp, Hp.Frs.nodes(fs, m, nxt)}), True{},
          Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z),
            Hp.Frs.nodes(Con{fr2, fs}, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), Con{sp, Hp.Frs.nodes(fs, m, nxt)},
            Equal.trans(List<&2, U32>, Hp.Frs.nodes(Con{fr2, fs}, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())),
              Con{sp, Hp.Frs.nodes(fs, Lg.St.cells(s5), Hp.Fd(1n, Lg.St.cells(s5), sp))}, Con{sp, Hp.Frs.nodes(fs, m, nxt)},
              Equal.cong(U32, List<&2, U32>, z => Hp.Frs.nodes(Con{fr2, fs}, Lg.St.cells(s5), z), Lg.St.reg(s5, Mc.R.sp()), sp, esp5),
              Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{sp, z}, Hp.Frs.nodes(fs, Lg.St.cells(s5), Hp.Fd(1n, Lg.St.cells(s5), sp)), Hp.Frs.nodes(fs, m, nxt), efnodes))),
          hfnd_all))

def pr.swap_h_cov(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +fr: A.AF, +fr2: A.AF, +v: Bk.Term, +a1: Bk.Term,
  +hs: {Hp.H(x, st, L, Con{Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}, rs}, Con{fr, fs}, chs) == True{} : Bool},
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, Con{Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}, rs}, Con{fr, fs}, chs)) == True{} : Bool},
  +hin_held: {Hp.V.all.in(Hp.V.held(st, Con{Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}, rs}, Con{fr, fs}, chs), x, st, L) == True{} : Bool},
  +hstat: {Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n) == True{} : Bool},
  +hrt_rs: {Hp.Rts(rs, x, st) == True{} : Bool},
  +hha_foc: {Hp.V.held.at(x, st, Lg.St.reg(st, Mc.R.focus()), 0n, v) == True{} : Bool},
  +ha_ca: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), 0n, a1) == True{} : Bool},
  +hfg_fs: {Hp.Frs.go(fs, x, st, Hp.Fd(1n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp()))) == True{} : Bool},
  +hnm_fs: {K.Mem(Hp.Frs.nodes(fs, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp()))), Lg.St.reg(st, Mc.R.sp())) == False{} : Bool},
  +hca: {Hp.Chs.all(chs, x, st) == True{} : Bool},
  +hlt_sp: {U32.is_lt(Hp.Cx.im(x), Lg.St.reg(st, Mc.R.sp())) == True{} : Bool},
  +hns_sp: {Hp.Fl(Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp()), Mc.F.static()) == False{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), 25) == False{} : Bool},
  +hne_arg: {U32.is_eq(Hp.Tg(Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), Mc.K.arg()) == False{} : Bool},
  +ep_old: {Hp.Ptrs(Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())) == [Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp()))] : List<&2, U32>},
  +ef1_sp5: {Hp.Fd(1n, Lg.St.cells(pr.swap_st(st, R.Fr.header(fr2))), Lg.St.reg(st, Mc.R.sp())) == Hp.Fd(1n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())) : U32},
  +hns_sp5: {Hp.Fl(Lg.St.cells(pr.swap_st(st, R.Fr.header(fr2))), Lg.St.reg(st, Mc.R.sp()), Mc.F.static()) == False{} : Bool},
  +hnb_sp5: {Hp.Fl(Lg.St.cells(pr.swap_st(st, R.Fr.header(fr2))), Lg.St.reg(st, Mc.R.sp()), Mc.F.build()) == False{} : Bool},
  +ep_new: {Hp.Ptrs(Lg.St.cells(pr.swap_st(st, R.Fr.header(fr2))), Lg.St.reg(st, Mc.R.sp())) == [Lg.St.reg(st, Mc.R.focus())] : List<&2, U32>}) ->
  {Hp.Cov(x, pr.swap_st(st, R.Fr.header(fr2)), L, Con{Hp.Rt{Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), 0n, R.Fr.a(fr)}, rs}, Con{fr2, fs}, chs) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +g = U32.to_nat(Lg.St.next(st))
  +sp = Lg.St.reg(st, Mc.R.sp())
  +nxt = Hp.Fd(1n, m, sp)
  +ca = Hp.Fd(2n, m, sp)
  +foc = Lg.St.reg(st, Mc.R.focus())
  +hd_v = R.Fr.header(fr2)
  +s5 = pr.swap_st(st, hd_v)
  +vc = pr.swap_cell(st, hd_v)
  +rs0 = {Con{Hp.Rt{foc, 0n, v}, rs} : List<&2, Hp.Rt>}
  +rs5 = {Con{Hp.Rt{ca, 0n, R.Fr.a(fr)}, rs} : List<&2, Hp.Rt>}
  +enr = pr.fix_nregs(x, st, hfix)
  +enx = pr.swap_st_next(st, hd_v)
  +ecells = pr.swap_st_cells(st, hd_v)
  +esp5 = pr.swap_st_reg_other(st, hd_v, Mc.R.sp(), enr, {==}, {==}, {==})
  +hin_rt0 = pr.all_in_app_l(Hp.Rts.cells(rs0, st), List.append(&2, U32, Hp.Frs.cells(Con{fr, fs}, st, sp), Hp.Chs.cells(chs, st)), x, st, L, hin_held)
  +hin_fc = pr.all_in_app_r(Hp.Rts.cells(rs0, st), List.append(&2, U32, Hp.Frs.cells(Con{fr, fs}, st, sp), Hp.Chs.cells(chs, st)), x, st, L, hin_held)
  +hin_fr_all = pr.all_in_app_l(Hp.Frs.cells(Con{fr, fs}, st, sp), Hp.Chs.cells(chs, st), x, st, L, hin_fc)
  +hin_chs = pr.all_in_app_r(Hp.Frs.cells(Con{fr, fs}, st, sp), Hp.Chs.cells(chs, st), x, st, L, hin_fc)
  +hin_sp = K.bool.and_l(Hp.V.in(x, st, L, sp), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), Hp.Frs.cells(fs, st, nxt)), x, st, L), hin_fr_all)
  +hin_fr_tail = K.bool.and_r(Hp.V.in(x, st, L, sp), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), Hp.Frs.cells(fs, st, nxt)), x, st, L), hin_fr_all)
  +hin_fs = pr.all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), Hp.Frs.cells(fs, st, nxt), x, st, L, hin_fr_tail)
  +evc_ca = pr.put_vcells_eq(x, st, s5, sp, vc, ca, 0n, a1, enx, ecells, hge25, ha_ca)
  +evc_foc = pr.put_vcells_eq(x, st, s5, sp, vc, foc, 0n, v, enx, ecells, hge25, hha_foc)
  +ercs = pr.put_rts_cells(rs, x, st, s5, sp, vc, enx, ecells, hge25, hrt_rs)
  +efcs = Equal.trans(List<&2, U32>, Hp.Frs.cells(fs, s5, Hp.Fd(1n, Lg.St.cells(s5), sp)), Hp.Frs.cells(fs, s5, nxt), Hp.Frs.cells(fs, st, nxt),
    Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(fs, s5, z), Hp.Fd(1n, Lg.St.cells(s5), sp), nxt, ef1_sp5),
    pr.put_frs_cells(fs, x, st, s5, sp, vc, nxt, L, Hp.V.held(st, rs0, Con{fr, fs}, chs), enx, ecells, hfix, hgo, hfg_fs, hin_fs, hnm_fs, hge25))
  +eccs = pr.put_chs_cells(chs, x, st, s5, sp, vc, L, Hp.V.held(st, rs0, Con{fr, fs}, chs), enx, ecells, hfix, hgo, hca, hin_chs, hne_arg, hge25)
  +ehs_old = Equal.cong(List<&2, U32>, List<&2, U32>,
    z => List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, foc), Hp.Rts.cells(rs, st)),
      List.append(&2, U32, Con{sp, List.append(&2, U32, Hp.V.cells.ptrs(z, st), Hp.Frs.cells(fs, st, nxt))}, Hp.Chs.cells(chs, st))),
    Hp.Ptrs(m, sp), [ca], ep_old)
  +h_base = List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, ca), Hp.Rts.cells(rs, st)),
    List.append(&2, U32, Con{sp, List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, foc), []), Hp.Frs.cells(fs, st, nxt))}, Hp.Chs.cells(chs, st)))
  +eheld5 = {(
    %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(s5)), Lg.St.cells(s5), ca), Hp.V.cells(g, m, ca), evc_ca) :
      {List.append(&2, U32, List.append(&2, U32, _, Hp.Rts.cells(rs, s5)),
        List.append(&2, U32, Hp.Frs.cells(Con{fr2, fs}, s5, Lg.St.reg(s5, Mc.R.sp())), Hp.Chs.cells(chs, s5))) == h_base : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.Rts.cells(rs, s5), Hp.Rts.cells(rs, st), ercs) :
      {List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, ca), _),
        List.append(&2, U32, Hp.Frs.cells(Con{fr2, fs}, s5, Lg.St.reg(s5, Mc.R.sp())), Hp.Chs.cells(chs, s5))) == h_base : List<&2, U32>}
    %Equal.sym(U32, Lg.St.reg(s5, Mc.R.sp()), sp, esp5) :
      {List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, ca), Hp.Rts.cells(rs, st)),
        List.append(&2, U32, Hp.Frs.cells(Con{fr2, fs}, s5, _), Hp.Chs.cells(chs, s5))) == h_base : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.Ptrs(Lg.St.cells(s5), sp), [foc], ep_new) :
      {List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, ca), Hp.Rts.cells(rs, st)),
        List.append(&2, U32, Con{sp, List.append(&2, U32, Hp.V.cells.ptrs(_, s5), Hp.Frs.cells(fs, s5, Hp.Fd(1n, Lg.St.cells(s5), sp)))}, Hp.Chs.cells(chs, s5))) == h_base : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(s5)), Lg.St.cells(s5), foc), Hp.V.cells(g, m, foc), evc_foc) :
      {List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, ca), Hp.Rts.cells(rs, st)),
        List.append(&2, U32, Con{sp, List.append(&2, U32, List.append(&2, U32, _, []), Hp.Frs.cells(fs, s5, Hp.Fd(1n, Lg.St.cells(s5), sp)))}, Hp.Chs.cells(chs, s5))) == h_base : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.Frs.cells(fs, s5, Hp.Fd(1n, Lg.St.cells(s5), sp)), Hp.Frs.cells(fs, st, nxt), efcs) :
      {List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, ca), Hp.Rts.cells(rs, st)),
        List.append(&2, U32, Con{sp, List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, foc), []), _)}, Hp.Chs.cells(chs, s5))) == h_base : List<&2, U32>}
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, ca), Hp.Rts.cells(rs, st)),
      List.append(&2, U32, Con{sp, List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, foc), []), Hp.Frs.cells(fs, st, nxt))}, z)),
      Hp.Chs.cells(chs, s5), Hp.Chs.cells(chs, st), eccs)) :
    {Hp.V.held(s5, rs5, Con{fr2, fs}, chs) == h_base : List<&2, U32>}}
  +hgo5 = Equal.trans(Bool, Hp.Cov.go(L, Lg.St.cells(s5), Hp.V.held(s5, rs5, Con{fr2, fs}, chs)), Hp.Cov.go(L, Lg.St.cells(s5), h_base), True{},
    Equal.cong(List<&2, U32>, Bool, z => Hp.Cov.go(L, Lg.St.cells(s5), z), Hp.V.held(s5, rs5, Con{fr2, fs}, chs), h_base, eheld5),
    pr.swap_cov_go(L, x, st, Lg.St.cells(s5), L, rs, fr, fs, chs, sp, vc, foc, ca, v, h_base, ecells, ehs_old, {==}, pr.live_sub_refl(L), hgo, hs, hns_sp, hge25, hnb_sp5, hns_sp5))
  +hin_vca = pr.all_in_app_l(Hp.V.cells(g, m, ca), [], x, st, L,
    Equal.trans(Bool, Hp.V.all.in(List.append(&2, U32, Hp.V.cells(g, m, ca), []), x, st, L), Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), x, st, L), True{},
      Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(Hp.V.cells.ptrs(z, st), x, st, L), [ca], Hp.Ptrs(m, sp), Equal.sym(List<&2, U32>, Hp.Ptrs(m, sp), [ca], ep_old)),
      pr.all_in_app_l(Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), Hp.Frs.cells(fs, st, nxt), x, st, L, hin_fr_tail)))
  +hin_vfoc = pr.all_in_app_l(Hp.V.cells(g, m, foc), Hp.Rts.cells(rs, st), x, st, L, hin_rt0)
  +hin_rs = pr.all_in_app_r(Hp.V.cells(g, m, foc), Hp.Rts.cells(rs, st), x, st, L, hin_rt0)
  +hin_hb0 = pr.all_in_app_i(List.append(&2, U32, Hp.V.cells(g, m, ca), Hp.Rts.cells(rs, st)),
    List.append(&2, U32, Con{sp, List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, foc), []), Hp.Frs.cells(fs, st, nxt))}, Hp.Chs.cells(chs, st)), x, st, L,
    pr.all_in_app_i(Hp.V.cells(g, m, ca), Hp.Rts.cells(rs, st), x, st, L, hin_vca, hin_rs),
    pr.all_in_app_i(Con{sp, List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, foc), []), Hp.Frs.cells(fs, st, nxt))}, Hp.Chs.cells(chs, st), x, st, L,
      K.bool.and_i(Hp.V.in(x, st, L, sp), Hp.V.all.in(List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m, foc), []), Hp.Frs.cells(fs, st, nxt)), x, st, L), hin_sp,
        pr.all_in_app_i(List.append(&2, U32, Hp.V.cells(g, m, foc), []), Hp.Frs.cells(fs, st, nxt), x, st, L,
          pr.all_in_app_i(Hp.V.cells(g, m, foc), [], x, st, L, hin_vfoc, {==}), hin_fs)), hin_chs))
  +hin5 = Equal.trans(Bool, Hp.V.all.in(Hp.V.held(s5, rs5, Con{fr2, fs}, chs), x, s5, L), Hp.V.all.in(h_base, x, s5, L), True{},
    Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s5, L), Hp.V.held(s5, rs5, Con{fr2, fs}, chs), h_base, eheld5),
    pr.put_all_in(h_base, x, st, s5, L, sp, vc, ecells, hlt_sp, hin_hb0))
  +hstat5 = Equal.trans(Bool, Nat.is_le(Hp.V.stat(L, Lg.St.cells(s5)), 6144n), Nat.is_le(Hp.V.stat(L, m), 6144n), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(z, 6144n), Hp.V.stat(L, Lg.St.cells(s5)), Hp.V.stat(L, m),
      pr.swap_vstat_eq(L, m, Lg.St.cells(s5), sp, vc, ecells, hns_sp, hns_sp5)), hstat)
  pr.mk_cov(x, s5, L, rs5, Con{fr2, fs}, chs, hgo5, hin5, hstat5)

def pr.swap_h(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +fr: A.AF, +fr2: A.AF, +v: Bk.Term,
  +hs: {Hp.H(x, st, L, Con{Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}, rs}, Con{fr, fs}, chs) == True{} : Bool},
  +hk: {R.Swap.ok(fr, fr2, v) == True{} : Bool}) ->
  {Hp.H(x, pr.swap_st(st, R.Fr.header(fr2)), L, Con{Hp.Rt{Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), 0n, R.Fr.a(fr)}, rs}, Con{fr2, fs}, chs) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +g = U32.to_nat(Lg.St.next(st))
  +sp = Lg.St.reg(st, Mc.R.sp())
  +nxt = Hp.Fd(1n, m, sp)
  +ca = Hp.Fd(2n, m, sp)
  +foc = Lg.St.reg(st, Mc.R.focus())
  +hd_v = R.Fr.header(fr2)
  +s5 = pr.swap_st(st, hd_v)
  +vc = pr.swap_cell(st, hd_v)
  +rs0 = {Con{Hp.Rt{foc, 0n, v}, rs} : List<&2, Hp.Rt>}
  +rs5 = {Con{Hp.Rt{ca, 0n, R.Fr.a(fr)}, rs} : List<&2, Hp.Rt>}
  pr.h_elim(x, st, L, rs0, Con{fr, fs}, chs, {Hp.H(x, s5, L, rs5, Con{fr2, fs}, chs) == True{} : Bool}, hs,
    hroom => hcnt => hclo => hrts => hfrs => hchs => hcov =>
      pr.cov_elim(x, st, L, rs0, Con{fr, fs}, chs, {Hp.H(x, s5, L, rs5, Con{fr2, fs}, chs) == True{} : Bool}, hcov,
        hgo => hin_held => hstat =>
          pr.swap_ok_elim(fr, fr2, v, {Hp.H(x, s5, L, rs5, Con{fr2, fs}, chs) == True{} : Bool}, hk,
            k1 => q1 => kn1 => a1 => b1 => k2 => q2 => kn2 => a2 => b2 => ef1 => ef2 => hk1 => hk2 => ea2 => (
              +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
              +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
              +enr = pr.fix_nregs(x, st, hfix)
              +eim = pr.swap_st_image(st, hd_v)
              +efi = pr.swap_st_first(st, hd_v)
              +enx = pr.swap_st_next(st, hd_v)
              +ecells = pr.swap_st_cells(st, hd_v)
              +hfg_all = K.bool.and_l(Hp.Frs.go(Con{fr, fs}, x, st, sp), Hp.V.nodup(Hp.Frs.nodes(Con{fr, fs}, m, sp)), hfrs)
              +hfnd_all = K.bool.and_r(Hp.Frs.go(Con{fr, fs}, x, st, sp), Hp.V.nodup(Hp.Frs.nodes(Con{fr, fs}, m, sp)), hfrs)
              +hfr0 = K.bool.and_l(Hp.V.own(x, st, sp) && Lg.St.is_cell(st, sp) && Hp.V.frame(x, st, sp, fr), Hp.Frs.go(fs, x, st, nxt), hfg_all)
              +hfg_fs = K.bool.and_r(Hp.V.own(x, st, sp) && Lg.St.is_cell(st, sp) && Hp.V.frame(x, st, sp, fr), Hp.Frs.go(fs, x, st, nxt), hfg_all)
              +hown_sp = K.bool.and_l(Hp.V.own(x, st, sp), Lg.St.is_cell(st, sp), K.bool.and_l(Hp.V.own(x, st, sp) && Lg.St.is_cell(st, sp), Hp.V.frame(x, st, sp, fr), hfr0))
              +hic_sp = K.bool.and_r(Hp.V.own(x, st, sp), Lg.St.is_cell(st, sp), K.bool.and_l(Hp.V.own(x, st, sp) && Lg.St.is_cell(st, sp), Hp.V.frame(x, st, sp, fr), hfr0))
              +hvfr_sp = K.bool.and_r(Hp.V.own(x, st, sp) && Lg.St.is_cell(st, sp), Hp.V.frame(x, st, sp, fr), hfr0)
              +hnm_fs = K.bool.not_t(K.Mem(Hp.Frs.nodes(fs, m, nxt), sp),
                K.bool.and_l(Bool.not(K.Mem(Hp.Frs.nodes(fs, m, nxt), sp)), Hp.V.nodup(Hp.Frs.nodes(fs, m, nxt)), hfnd_all))
              +hlt_sp = pr.u32_lt_le_trans(Hp.Cx.im(x), Hp.Cx.fi(x), sp, pr.fix_im_lt_fi(x, st, hfix), K.bool.and_l(U32.is_le(Hp.Cx.fi(x), sp), U32.is_lt(sp, Lg.St.next(st)), hown_sp))
              +hin_rt0 = pr.all_in_app_l(Hp.Rts.cells(rs0, st), List.append(&2, U32, Hp.Frs.cells(Con{fr, fs}, st, sp), Hp.Chs.cells(chs, st)), x, st, L, hin_held)
              +hin_fc = pr.all_in_app_r(Hp.Rts.cells(rs0, st), List.append(&2, U32, Hp.Frs.cells(Con{fr, fs}, st, sp), Hp.Chs.cells(chs, st)), x, st, L, hin_held)
              +hin_fr_all = pr.all_in_app_l(Hp.Frs.cells(Con{fr, fs}, st, sp), Hp.Chs.cells(chs, st), x, st, L, hin_fc)
              +hin_sp = K.bool.and_l(Hp.V.in(x, st, L, sp), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, sp), st), Hp.Frs.cells(fs, st, nxt)), x, st, L), hin_fr_all)
              +hmsp = pr.own_in_live(x, st, L, sp, hfix, hown_sp, hin_sp)
              +hnd_L = pr.part_elim(Hp.V.free(st), x, st, L, {Hp.V.nodup(L) == True{} : Bool}, hpart, F => _ => hnd => _ => _ => pr.nodup_app_l(L, F, hnd))
              +hnm_L2 = pr.rm_not_mem(L, sp, hnd_L)
              +hnb_sp = K.bool.not_t(Hp.Fl(m, sp, Mc.F.build()), K.bool.and_l(Bool.not(Hp.Fl(m, sp, Mc.F.build())), Hp.Fl(m, sp, Mc.F.static()) || K.Mem(Hp.V.held(st, rs0, Con{fr, fs}, chs), sp),
                K.bool.and_l(Bool.not(Hp.Fl(m, sp, Mc.F.build())) && (Hp.Fl(m, sp, Mc.F.static()) || K.Mem(Hp.V.held(st, rs0, Con{fr, fs}, chs), sp)), Hp.V.st.ok(m, sp),
                  pr.cov_go_mem(L, m, Hp.V.held(st, rs0, Con{fr, fs}, chs), sp, hgo, hmsp))))
              +hvfr1 = Equal.trans(Bool, Hp.V.frame(x, st, sp, A.AF{k1, q1, kn1, a1, b1}), Hp.V.frame(x, st, sp, fr), True{},
                Equal.cong(A.AF, Bool, z => Hp.V.frame(x, st, sp, z), A.AF{k1, q1, kn1, a1, b1}, fr, Equal.sym(A.AF, fr, A.AF{k1, q1, kn1, a1, b1}, ef1)), hvfr_sp)
              +hns_sp = K.bool.not_t(Hp.Fl(m, sp, Mc.F.static()), K.bool.and_l(Bool.not(Hp.Fl(m, sp, Mc.F.static())), U32.is_eq(Hp.Tg(m, sp), A.FK.tag(k1)),
                K.bool.and_l(Bool.not(Hp.Fl(m, sp, Mc.F.static())) && U32.is_eq(Hp.Tg(m, sp), A.FK.tag(k1)), U32.is_eq(Hp.Qn(m, sp), Mc.Img.quan(q1)),
                  K.bool.and_l(Bool.not(Hp.Fl(m, sp, Mc.F.static())) && U32.is_eq(Hp.Tg(m, sp), A.FK.tag(k1)) && U32.is_eq(Hp.Qn(m, sp), Mc.Img.quan(q1)), Hp.V.beq(Hp.Fl(m, sp, Mc.F.known()), kn1),
                    K.bool.and_l(Bool.not(Hp.Fl(m, sp, Mc.F.static())) && U32.is_eq(Hp.Tg(m, sp), A.FK.tag(k1)) && U32.is_eq(Hp.Qn(m, sp), Mc.Img.quan(q1)) && Hp.V.beq(Hp.Fl(m, sp, Mc.F.known()), kn1),
                      Hp.V.held.at(x, st, ca, Hp.V.FK.depth(k1), a1),
                      K.bool.and_l(Bool.not(Hp.Fl(m, sp, Mc.F.static())) && U32.is_eq(Hp.Tg(m, sp), A.FK.tag(k1)) && U32.is_eq(Hp.Qn(m, sp), Mc.Img.quan(q1)) && Hp.V.beq(Hp.Fl(m, sp, Mc.F.known()), kn1) &&
                        Hp.V.held.at(x, st, ca, Hp.V.FK.depth(k1), a1), Hp.V.frame.b(k1, x, st, Hp.Fd(3n, m, sp), b1), hvfr1))))))
              +etg_sp = pr.u32_eq_ok(Hp.Tg(m, sp), A.FK.tag(k1), K.bool.and_r(Bool.not(Hp.Fl(m, sp, Mc.F.static())), U32.is_eq(Hp.Tg(m, sp), A.FK.tag(k1)),
                K.bool.and_l(Bool.not(Hp.Fl(m, sp, Mc.F.static())) && U32.is_eq(Hp.Tg(m, sp), A.FK.tag(k1)), U32.is_eq(Hp.Qn(m, sp), Mc.Img.quan(q1)),
                  K.bool.and_l(Bool.not(Hp.Fl(m, sp, Mc.F.static())) && U32.is_eq(Hp.Tg(m, sp), A.FK.tag(k1)) && U32.is_eq(Hp.Qn(m, sp), Mc.Img.quan(q1)), Hp.V.beq(Hp.Fl(m, sp, Mc.F.known()), kn1),
                    K.bool.and_l(Bool.not(Hp.Fl(m, sp, Mc.F.static())) && U32.is_eq(Hp.Tg(m, sp), A.FK.tag(k1)) && U32.is_eq(Hp.Qn(m, sp), Mc.Img.quan(q1)) && Hp.V.beq(Hp.Fl(m, sp, Mc.F.known()), kn1),
                      Hp.V.held.at(x, st, ca, Hp.V.FK.depth(k1), a1),
                      K.bool.and_l(Bool.not(Hp.Fl(m, sp, Mc.F.static())) && U32.is_eq(Hp.Tg(m, sp), A.FK.tag(k1)) && U32.is_eq(Hp.Qn(m, sp), Mc.Img.quan(q1)) && Hp.V.beq(Hp.Fl(m, sp, Mc.F.known()), kn1) &&
                        Hp.V.held.at(x, st, ca, Hp.V.FK.depth(k1), a1), Hp.V.frame.b(k1, x, st, Hp.Fd(3n, m, sp), b1), hvfr1))))))
              +ha_k1 = K.bool.and_r(Bool.not(Hp.Fl(m, sp, Mc.F.static())) && U32.is_eq(Hp.Tg(m, sp), A.FK.tag(k1)) && U32.is_eq(Hp.Qn(m, sp), Mc.Img.quan(q1)) && Hp.V.beq(Hp.Fl(m, sp, Mc.F.known()), kn1),
                Hp.V.held.at(x, st, ca, Hp.V.FK.depth(k1), a1),
                K.bool.and_l(Bool.not(Hp.Fl(m, sp, Mc.F.static())) && U32.is_eq(Hp.Tg(m, sp), A.FK.tag(k1)) && U32.is_eq(Hp.Qn(m, sp), Mc.Img.quan(q1)) && Hp.V.beq(Hp.Fl(m, sp, Mc.F.known()), kn1) &&
                  Hp.V.held.at(x, st, ca, Hp.V.FK.depth(k1), a1), Hp.V.frame.b(k1, x, st, Hp.Fd(3n, m, sp), b1), hvfr1))
              +ha_ca = Equal.trans(Bool, Hp.V.held.at(x, st, ca, 0n, a1), Hp.V.held.at(x, st, ca, Hp.V.FK.depth(k1), a1), True{},
                Equal.cong(Nat, Bool, z => Hp.V.held.at(x, st, ca, z, a1), 0n, Hp.V.FK.depth(k1), Equal.sym(Nat, Hp.V.FK.depth(k1), 0n, pr.swap_kind_depth(k1, hk1))), ha_k1)
              +hge25 = Equal.trans(Bool, U32.is_lt(Hp.Tg(m, sp), 25), U32.is_lt(A.FK.tag(k1), 25), False{},
                Equal.cong(U32, Bool, z => U32.is_lt(z, 25), Hp.Tg(m, sp), A.FK.tag(k1), etg_sp), pr.fk_not_lt25(k1))
              +hne_arg = Equal.trans(Bool, U32.is_eq(Hp.Tg(m, sp), Mc.K.arg()), U32.is_eq(A.FK.tag(k1), Mc.K.arg()), False{},
                Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.K.arg()), Hp.Tg(m, sp), A.FK.tag(k1), etg_sp), pr.fk_ne_arg(k1))
              +ep_old = Equal.trans(List<&2, U32>, Hp.Ptrs(m, sp), pr.fk_ptrs_vals(k1, ca, Hp.Fd(3n, m, sp)), [ca],
                Equal.trans(List<&2, U32>, Hp.Ptrs(m, sp), pr.fk_ptrs(k1, m, sp), pr.fk_ptrs_vals(k1, ca, Hp.Fd(3n, m, sp)),
                  pr.frame_ptrs(k1, m, sp, hnb_sp, etg_sp), pr.fk_ptrs_eq(k1, m, sp, ca, Hp.Fd(3n, m, sp), {==}, {==})),
                pr.swap_kind_ptrs_vals(k1, ca, Hp.Fd(3n, m, sp), hk1))
              +hrt_foc = K.bool.and_l((Hp.V.own(x, st, foc) || Hp.V.img(x, m, foc)) && Lg.St.is_cell(st, foc) && Hp.V.held.at(x, st, foc, 0n, v), Hp.Rts(rs, x, st), hrts)
              +hrt_rs = K.bool.and_r((Hp.V.own(x, st, foc) || Hp.V.img(x, m, foc)) && Lg.St.is_cell(st, foc) && Hp.V.held.at(x, st, foc, 0n, v), Hp.Rts(rs, x, st), hrts)
              +hha_foc = K.bool.and_r((Hp.V.own(x, st, foc) || Hp.V.img(x, m, foc)) && Lg.St.is_cell(st, foc), Hp.V.held.at(x, st, foc, 0n, v), hrt_foc)
              +hin_foc = pr.all_in_mem(Hp.V.cells(g, m, foc), x, st, L, foc,
                pr.all_in_app_l(Hp.V.cells(g, m, foc), Hp.Rts.cells(rs, st), x, st, L, hin_rt0),
                pr.vcells_head_mem(g, m, foc, pr.next_pos(x, st, hfix)))
              +hin_ca = K.bool.and_l(Hp.V.in(x, st, L, ca), True{},
                Equal.trans(Bool, Hp.V.all.in([ca], x, st, L), Hp.V.all.in(Hp.Ptrs(m, sp), x, st, L), True{},
                  Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st, L), [ca], Hp.Ptrs(m, sp), Equal.sym(List<&2, U32>, Hp.Ptrs(m, sp), [ca], ep_old)),
                  pr.clo_go_mem(L, x, st, L, sp, hclo, hmsp)))
              +hca = K.bool.and_l(Hp.Chs.all(chs, x, st), Hp.V.nodup(Hp.Chs.nodes(chs, m)), hchs)
              +hcnd = K.bool.and_r(Hp.Chs.all(chs, x, st), Hp.V.nodup(Hp.Chs.nodes(chs, m)), hchs)
              +hnm_chs = K.bool.case(K.Mem(Hp.Chs.nodes(chs, m), sp), {K.Mem(Hp.Chs.nodes(chs, m), sp) == False{} : Bool},
                ht => K.bool.tf2({K.Mem(Hp.Chs.nodes(chs, m), sp) == False{} : Bool}, U32.is_eq(Hp.Tg(m, sp), Mc.K.arg()),
                  Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.K.arg()), Hp.Tg(m, sp), Mc.K.arg(), pr.chs_nodes_arg_tag(chs, x, st, sp, hca, ht)), hne_arg), hf => hf)
              +hchs5 = K.bool.and_i(Hp.Chs.all(chs, x, s5), Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(s5))),
                pr.put_chs_all(chs, x, st, s5, sp, vc, eim, efi, enx, ecells, hne_arg, hge25, hca),
                Equal.trans(Bool, Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(s5))), Hp.V.nodup(Hp.Chs.nodes(chs, m)), True{},
                  Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z), Hp.Chs.nodes(chs, Lg.St.cells(s5)), Hp.Chs.nodes(chs, m),
                    pr.put_chs_nodes(chs, m, Lg.St.cells(s5), sp, vc, ecells, hnm_chs)), hcnd))
              +ea1_fr = Equal.cong(A.AF, Bk.Term, z => R.Fr.a(z), fr, A.AF{k1, q1, kn1, a1, b1}, ef1)
              +hrts5 = Equal.trans(Bool, Hp.Rts(rs5, x, s5), Hp.Rts(Con{Hp.Rt{ca, 0n, a1}, rs}, x, s5), True{},
                Equal.cong(Bk.Term, Bool, z => Hp.Rts(Con{Hp.Rt{ca, 0n, z}, rs}, x, s5), R.Fr.a(fr), a1, ea1_fr),
                K.bool.and_i((Hp.V.own(x, s5, ca) || Hp.V.img(x, Lg.St.cells(s5), ca)) && Lg.St.is_cell(s5, ca) && Hp.V.held.at(x, s5, ca, 0n, a1), Hp.Rts(rs, x, s5),
                  pr.pop_rt_one(x, st, s5, L, sp, vc, ca, 0n, a1, eim, efi, enx, ecells, hlt_sp, hge25, hroom, hin_ca, ha_ca),
                  pr.put_rts(rs, x, st, s5, sp, vc, eim, efi, enx, ecells, hlt_sp, hge25, hrt_rs)))
              +hroom5 = K.bool.and_i(Hp.Part(x, s5, L), Hp.Fix(x, s5), pr.swap_part(x, st, L, hd_v, hroom, hmsp), pr.swap_fix(x, st, hd_v, hfix, hlt_sp))
              +pp = pr.swap_cell_props(st, fr2, k2, q2, kn2, a2, b2, ef2, hk2)
              +ef1_sp5 = pr.sp_ef1(st, fr2, k2, q2, kn2, pp)
              +hns_sp5 = pr.sp_hns(st, fr2, k2, q2, kn2, pp)
              +hnb_sp5 = pr.sp_hnb(st, fr2, k2, q2, kn2, pp)
              +ep_new = pr.sp_ep(st, fr2, k2, q2, kn2, pp)
              +hnc_sp5 = pr.sp_hnc(st, fr2, k2, q2, kn2, pp)
              +hcnt5 = Equal.trans(Bool, Hp.Cnt(Lg.St.cells(s5), L, rs5), Hp.Cnt(Lg.St.cells(s5), L, Con{Hp.Rt{ca, 0n, a1}, rs}), True{},
                Equal.cong(Bk.Term, Bool, z => Hp.Cnt(Lg.St.cells(s5), L, Con{Hp.Rt{ca, 0n, z}, rs}), R.Fr.a(fr), a1, ea1_fr),
                pr.swap_cnt(L, m, Lg.St.cells(s5), L, rs, sp, vc, foc, ca, v, a1, ecells, pr.live_sub_refl(L), hmsp, hnm_L2, ep_old, ep_new, hnc_sp5, hcnt))
              +hclo5 = pr.swap_clo(L, x, st, s5, L, sp, vc, foc, ecells, hlt_sp, pr.live_sub_refl(L), ep_new, hin_foc, hclo)
              +hfrs5 = pr.swap_h_frs(x, st, fs, fr2, k2, q2, kn2, a2, b2, v, ef2, hk2, ea2, enr, hown_sp, hic_sp, hfg_fs, hfnd_all, hnm_fs, hge25, hha_foc, pp)
              +hcov5 = pr.swap_h_cov(x, st, L, rs, fs, chs, fr, fr2, v, a1, hs, hfix, hgo, hin_held, hstat, hrt_rs, hha_foc, ha_ca, hfg_fs, hnm_fs, hca,
                hlt_sp, hns_sp, hge25, hne_arg, ep_old, ef1_sp5, hns_sp5, hnb_sp5, ep_new)
              pr.mk_h(x, s5, L, rs5, Con{fr2, fs}, chs, hroom5, hcnt5, hclo5, hrts5, hfrs5, hchs5, hcov5)))))

def pr.swap_post(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +fr: A.AF, +fr2: A.AF, +v: Bk.Term,
  +hs: {Hp.H(x, st, L, Con{Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}, rs}, Con{fr, fs}, chs) == True{} : Bool},
  +hk: {R.Swap.ok(fr, fr2, v) == True{} : Bool},
  +hsame: {R.Same(st, pr.swap_st(st, R.Fr.header(fr2)), R.Swap.scr()) == True{} : Bool}) ->
  {Hp.H(x, pr.swap_st(st, R.Fr.header(fr2)), L, Con{Hp.Rt{Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), 0n, R.Fr.a(fr)}, rs}, Con{fr2, fs}, chs) &&
    I.Mb.is(Lg.Reg(pr.swap_st(st, R.Fr.header(fr2)), Mc.R.focus()), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp()))) &&
    I.Mb.is(Lg.Reg(pr.swap_st(st, R.Fr.header(fr2)), Mc.R.mode()), 0) &&
    R.Same(st, pr.swap_st(st, R.Fr.header(fr2)), R.Swap.scr()) &&
    U32.is_eq(Lg.St.next(pr.swap_st(st, R.Fr.header(fr2))), Lg.St.next(st)) &&
    Nat.is_le(R.Stat(pr.swap_st(st, R.Fr.header(fr2))), R.Stat(st)) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +ca = Hp.Fd(2n, m, sp)
  +hd_v = R.Fr.header(fr2)
  +s5 = pr.swap_st(st, hd_v)
  +vc = pr.swap_cell(st, hd_v)
  +rs0 = {Con{Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}, rs} : List<&2, Hp.Rt>}
  +rs5 = {Con{Hp.Rt{ca, 0n, R.Fr.a(fr)}, rs} : List<&2, Hp.Rt>}
  +hroom = pr.h_room(x, st, L, rs0, Con{fr, fs}, chs, hs)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +enr = pr.fix_nregs(x, st, hfix)
  +ecells = pr.swap_st_cells(st, hd_v)
  +hh5 = pr.swap_h(x, st, L, rs, fs, chs, fr, fr2, v, hs, hk)
  +hfoc5 = Equal.trans(Bool, I.Mb.is(Lg.Reg(s5, Mc.R.focus()), ca), U32.is_eq(ca, ca), True{},
    Equal.cong(Maybe<&2, U32>, Bool, z => I.Mb.is(z, ca), Lg.Reg(s5, Mc.R.focus()), Some{ca}, pr.swap_st_reg_focus(st, hd_v, enr)), pr.u32_eq_refl(ca))
  +hmode5 = Equal.cong(Maybe<&2, U32>, Bool, z => I.Mb.is(z, 0), Lg.Reg(s5, Mc.R.mode()), Some{0}, pr.swap_st_reg_mode(st, hd_v, enr))
  +hnx = Equal.trans(Bool, U32.is_eq(Lg.St.next(s5), Lg.St.next(st)), U32.is_eq(Lg.St.next(st), Lg.St.next(st)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Lg.St.next(st)), Lg.St.next(s5), Lg.St.next(st), pr.swap_st_next(st, hd_v)), pr.u32_eq_refl(Lg.St.next(st)))
  +hns_vc = pr.swap_ok_elim(fr, fr2, v, {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, vc), Mc.F.static()), 0) == False{} : Bool}, hk,
    _ => _ => _ => _ => _ => k2 => q2 => kn2 => a2 => b2 => _ => ef2 => _ => _ => _ => (
      +ef0 = Equal.trans(U32, Cr.Cir.Cell.get(0n, vc), Cr.Cir.Cell.get(0n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, sp), hd_v)), R.Fr.header(A.AF{k2, q2, kn2, a2, b2}),
        Lg.cell.get_set(2n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, sp), hd_v), Lg.St.reg(st, Mc.R.focus()), 0n, {==}, {==}),
        Equal.trans(U32, Cr.Cir.Cell.get(0n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, sp), hd_v)), hd_v, R.Fr.header(A.AF{k2, q2, kn2, a2, b2}),
          Lg.cell.get_set(0n, Cr.Cir.Cells.get(m, sp), hd_v, 0n, {==}, {==}),
          Equal.cong(A.AF, U32, z => R.Fr.header(z), fr2, A.AF{k2, q2, kn2, a2, b2}, ef2)))
      Equal.trans(Bool, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, vc), Mc.F.static()), 0), Hs.Hd.has(R.Fr.header(A.AF{k2, q2, kn2, a2, b2}), Mc.F.static()), False{},
        Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Cr.Cir.Cell.get(0n, vc), R.Fr.header(A.AF{k2, q2, kn2, a2, b2}), ef0),
        pr.hdr_not_static(A.FK.tag(k2), q2, kn2, pr.fk_lt64(k2)))))
  +estat5 = {(
    %Equal.sym(U32, Lg.St.next(s5), Lg.St.next(st), pr.swap_st_next(st, hd_v)) :
      {R.Stat.go(Nat.sub(U32.to_nat(_), U32.to_nat(Lg.St.first(s5))), Lg.St.cells(s5), Lg.St.first(s5)) == R.Stat.go(R.Mem.cells(st), Cr.Cir.Cells.set(m, sp, vc), Lg.St.first(st)) : Nat}
    %Equal.sym(U32, Lg.St.first(s5), Lg.St.first(st), pr.swap_st_first(st, hd_v)) :
      {R.Stat.go(Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(_)), Lg.St.cells(s5), _) == R.Stat.go(R.Mem.cells(st), Cr.Cir.Cells.set(m, sp, vc), Lg.St.first(st)) : Nat}
    Equal.cong(Cr.Cir.Cells, Nat, z => R.Stat.go(R.Mem.cells(st), z, Lg.St.first(st)), Lg.St.cells(s5), Cr.Cir.Cells.set(m, sp, vc), ecells)) :
    {R.Stat(s5) == R.Stat.go(R.Mem.cells(st), Cr.Cir.Cells.set(m, sp, vc), Lg.St.first(st)) : Nat}}
  +hstat = pr.fromT(Nat.is_le(R.Stat(s5), R.Stat(st)),
    N.le_rw_l(R.Stat.go(R.Mem.cells(st), Cr.Cir.Cells.set(m, sp, vc), Lg.St.first(st)), R.Stat(s5), R.Stat(st),
      Equal.sym(Nat, R.Stat(s5), R.Stat.go(R.Mem.cells(st), Cr.Cir.Cells.set(m, sp, vc), Lg.St.first(st)), estat5),
      pr.stat_go_le_put(R.Mem.cells(st), m, sp, vc, Lg.St.first(st), hns_vc)))
  +b2 = K.bool.and_i(Hp.H(x, s5, L, rs5, Con{fr2, fs}, chs), I.Mb.is(Lg.Reg(s5, Mc.R.focus()), ca), hh5, hfoc5)
  +b3 = K.bool.and_i(Hp.H(x, s5, L, rs5, Con{fr2, fs}, chs) && I.Mb.is(Lg.Reg(s5, Mc.R.focus()), ca), I.Mb.is(Lg.Reg(s5, Mc.R.mode()), 0), b2, hmode5)
  +b4 = K.bool.and_i(Hp.H(x, s5, L, rs5, Con{fr2, fs}, chs) && I.Mb.is(Lg.Reg(s5, Mc.R.focus()), ca) && I.Mb.is(Lg.Reg(s5, Mc.R.mode()), 0),
    R.Same(st, s5, R.Swap.scr()), b3, hsame)
  +b5 = K.bool.and_i(Hp.H(x, s5, L, rs5, Con{fr2, fs}, chs) && I.Mb.is(Lg.Reg(s5, Mc.R.focus()), ca) && I.Mb.is(Lg.Reg(s5, Mc.R.mode()), 0) &&
    R.Same(st, s5, R.Swap.scr()), U32.is_eq(Lg.St.next(s5), Lg.St.next(st)), b4, hnx)
  K.bool.and_i(Hp.H(x, s5, L, rs5, Con{fr2, fs}, chs) && I.Mb.is(Lg.Reg(s5, Mc.R.focus()), ca) && I.Mb.is(Lg.Reg(s5, Mc.R.mode()), 0) &&
    R.Same(st, s5, R.Swap.scr()) && U32.is_eq(Lg.St.next(s5), Lg.St.next(st)), Nat.is_le(R.Stat(s5), R.Stat(st)), b5, hstat)

def R.swap.spec(funcs, x, st, L, rs, fs, chs, fr, fr2, v, h, hs, hh, hk, he):
  +rs0 = {Con{Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}, rs} : List<&2, Hp.Rt>}
  +hroom = pr.h_room(x, st, L, rs0, Con{fr, fs}, chs, hs)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +enr = pr.fix_nregs(x, st, hfix)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +hd_v = R.Fr.header(fr2)
  +hfr_all = pr.h_elim(x, st, L, rs0, Con{fr, fs}, chs, {Hp.Frs(Con{fr, fs}, x, st) == True{} : Bool}, hs, _ => _ => _ => _ => hf => _ => _ => hf)
  +hic = K.bool.and_r(Hp.V.own(x, st, sp), Lg.St.is_cell(st, sp),
    K.bool.and_l(Hp.V.own(x, st, sp) && Lg.St.is_cell(st, sp), Hp.V.frame(x, st, sp, fr),
      K.bool.and_l(Hp.V.own(x, st, sp) && Lg.St.is_cell(st, sp) && Hp.V.frame(x, st, sp, fr), Hp.Frs.go(fs, x, st, Hp.Fd(1n, Lg.St.cells(st), sp)),
        K.bool.and_l(Hp.Frs.go(Con{fr, fs}, x, st, sp), Hp.V.nodup(Hp.Frs.nodes(Con{fr, fs}, Lg.St.cells(st), sp)), hfr_all))))
  tex = pr.swap_exec(funcs, x, st, L, h, hd_v, hroom, enr, hh, hic, he)
  tsm = pr.tot_same(funcs, Mc.M.swap(h), st, 0n, R.Swap.scr(), z => {z == pr.swap_st(st, hd_v) : Cr.Cir.State}, Lg.No, {==}, {==}, tex)
  Lg.tot.wk.go(funcs, False{}, Mc.M.swap(h), st, 0n, 0n,
    z => {z == pr.swap_st(st, hd_v) : Cr.Cir.State} & {R.Same(st, z, R.Swap.scr()) == True{} : Bool},
    st2 => {Hp.H(x, st2, L, Con{Hp.Rt{Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), 0n, R.Fr.a(fr)}, rs}, Con{fr2, fs}, chs) &&
      I.Mb.is(Lg.Reg(st2, Mc.R.focus()), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp()))) && I.Mb.is(Lg.Reg(st2, Mc.R.mode()), 0) &&
      R.Same(st, st2, R.Swap.scr()) && U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool},
    Lg.No, Lg.No, {==},
    st2 => p => pr.pair_elim_eq(Cr.Cir.State, st2, pr.swap_st(st, hd_v), {R.Same(st, st2, R.Swap.scr()) == True{} : Bool},
      {Hp.H(x, st2, L, Con{Hp.Rt{Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), 0n, R.Fr.a(fr)}, rs}, Con{fr2, fs}, chs) &&
        I.Mb.is(Lg.Reg(st2, Mc.R.focus()), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp()))) && I.Mb.is(Lg.Reg(st2, Mc.R.mode()), 0) &&
        R.Same(st, st2, R.Swap.scr()) && U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool},
      p, ez => hsm => (
        %Equal.sym(Cr.Cir.State, st2, pr.swap_st(st, hd_v), ez) :
          {Hp.H(x, _, L, Con{Hp.Rt{Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), 0n, R.Fr.a(fr)}, rs}, Con{fr2, fs}, chs) &&
            I.Mb.is(Lg.Reg(_, Mc.R.focus()), Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp()))) && I.Mb.is(Lg.Reg(_, Mc.R.mode()), 0) &&
            R.Same(st, _, R.Swap.scr()) && U32.is_eq(Lg.St.next(_), Lg.St.next(st)) && Nat.is_le(R.Stat(_), R.Stat(st)) == True{} : Bool}
        pr.swap_post(x, st, L, rs, fs, chs, fr, fr2, v, hs, hk,
          Equal.trans(Bool, R.Same(st, pr.swap_st(st, hd_v), R.Swap.scr()), R.Same(st, st2, R.Swap.scr()), True{},
            Equal.cong(Cr.Cir.State, Bool, w => R.Same(st, w, R.Swap.scr()), pr.swap_st(st, hd_v), st2, Equal.sym(Cr.Cir.State, st2, pr.swap_st(st, hd_v), ez)), hsm)))),
    k => z => h0 => h0, tsm)




