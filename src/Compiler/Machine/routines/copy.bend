# compiler: layer B4, the proof of copy.spec
# ==========================================
#
# One def per law (M.copy: one tot.while whose invariant is the root's partial
# view (a field still to copy reads as the canonical substitution of its
# source part; share: view.deeper with canon.subst_below, or view.closed with
# canon.subst_closed for a STATIC source; local: canon.lift; past the locals:
# a poison); the measure is the source nodes still to copy).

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
# Section 1: Basic Bool, Nat, Word/U32, List, Header/Bit helpers
# =============================================================================

def cp.tr(-A: Data, -P: A -> Type, -a: A, -b: A, +e: {a == b : A}, h: P(a)) -> P(b):
  %e : P(_)
  h

def cp.fromT(b: Bool, h: N.T(b)) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, h)

def cp.or_elim(a: Bool, b: Bool, -G: Type, +h: {Bool.or(a, b) == True{} : Bool},
  fa: @+ha: {a == True{} : Bool} -> G, fb: @+hb: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      fa({==})
    case False{}:
      fb(h)

def cp.or_fl(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      h

def cp.or_fr(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      K.bool.tf({b == False{} : Bool}, h)

def cp.not_f_inv(a: Bool, +h: {Bool.not(a) == False{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.bool.tf({False{} == True{} : Bool}, h)

def cp.not_t_inv(a: Bool, +h: {Bool.not(a) == True{} : Bool}) -> {a == False{} : Bool}:
  K.bool.not_t(a, h)

def cp.beq_ok(a: Bool, b: Bool, +h: {Hp.V.beq(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.bool.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.bool.ff({False{} == True{} : Bool}, h)

def cp.beq_refl(a: Bool) -> {Hp.V.beq(a, a) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def cp.some_eq(-A: Data, +a: A, +b: A, +e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, m => Maybe.default(&2, A, m, a), Some{a}, Some{b}, e)

def cp.none_ne_some(-A: Data, -G: Type, +a: A, +e: {None{} == Some{a} : Maybe<&2, A>}) -> G:
  Empty.absurd(G, (%e : K.maybe.T(A, _); Unit{}))

def cp.and_r_true(b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cp.and_r_false(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cp.or_r_false(b: Bool) -> {Bool.or(b, False{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cp.or_r_true(b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# Nat helpers
# -----------

def cp.nat_add_comm(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, N.add_zero(b))
    case 1n+p:
      %Equal.sym(Nat, Nat.add(p, b), Nat.add(b, p), cp.nat_add_comm(p, b)) : {1n+_ == Nat.add(b, 1n+p) : Nat}
      Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), N.add_succ_r(b, p))

def cp.nat_add_assoc(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), cp.nat_add_assoc(p, b, c))

def cp.nat_le_refl(+a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  cp.fromT(Nat.is_le(a, a), N.le_refl(a))

def cp.nat_le_trans(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_le(a, b) == True{} : Bool},
  +h2: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_le(a, c) == True{} : Bool}:
  cp.fromT(Nat.is_le(a, c), N.le_trans(a, b, c, N.toLe(a, b, h1), N.toLe(b, c, h2)))

def cp.nat_lt_of_le_succ(a: Nat, b: Nat, h: N.Le(1n+a, b)) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({False{} == True{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      Empty.absurd({False{} == True{} : Bool}, h)
    case 1n+p 1n+q:
      cp.nat_lt_of_le_succ(p, q, h)

def cp.nat_le_succ_of_lt(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> N.Le(1n+a, b):
  match a b:
    case 0n 0n:
      K.bool.ff(N.Le(1n, 0n), h)
    case 0n 1n+q:
      N.le_zero(q)
    case 1n+p 0n:
      K.bool.ff(N.Le(2n+p, 0n), h)
    case 1n+p 1n+q:
      cp.nat_le_succ_of_lt(p, q, h)

def cp.nat_le_of_lt(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  cp.fromT(Nat.is_le(a, b), N.weaken(a, b, cp.nat_le_succ_of_lt(a, b, h)))

def cp.nat_le_of_not_lt(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == False{} : Bool}) -> {Nat.is_le(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      K.bool.tf({Nat.is_le(1n+q, 0n) == True{} : Bool}, h)
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      cp.nat_le_of_not_lt(p, q, h)

def cp.nat_lt_of_not_le(a: Nat, b: Nat, +h: {Nat.is_le(a, b) == False{} : Bool}) -> {Nat.is_lt(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      K.bool.tf({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 0n 1n+q:
      K.bool.tf({Nat.is_lt(1n+q, 0n) == True{} : Bool}, h)
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      cp.nat_lt_of_not_le(p, q, h)

def cp.nat_sub_add(+a: Nat, +b: Nat, h: N.Le(a, b)) -> {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      Empty.absurd({1n+Nat.add(p, 0n) == 0n : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, Nat.sub(q, p)), q, cp.nat_sub_add(p, q, h))

def cp.nat_add_sub_cancel(+a: Nat, +b: Nat) -> {Nat.sub(Nat.add(a, b), a) == b : Nat}:
  match a:
    case 0n:
      match b:
        case 0n:
          {==}
        case 1n+_:
          {==}
    case 1n+p:
      cp.nat_add_sub_cancel(p, b)

def cp.nat_sub_zero(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def cp.nat_sub_succ_l(+a: Nat, +b: Nat, h: N.Le(a, b)) -> {Nat.sub(1n+b, a) == 1n+Nat.sub(b, a) : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      Empty.absurd({Nat.sub(0n, p) == 1n+0n : Nat}, h)
    case 1n+p 1n+q:
      cp.nat_sub_succ_l(p, q, h)

def cp.nat_le_add_both(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h1: N.Le(a, b), h2: N.Le(c, d)) ->
  N.Le(Nat.add(a, c), Nat.add(b, d)):
  N.add_mono(a, b, c, d, h1, h2)

def cp.nat_max_le_l(+a: Nat, +b: Nat) -> {Nat.is_le(a, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      cp.nat_le_refl(p)
    case 1n+p 1n+q:
      cp.nat_max_le_l(p, q)

def cp.nat_max_le_r(+a: Nat, +b: Nat) -> {Nat.is_le(b, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      cp.nat_le_refl(q)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      cp.nat_max_le_r(p, q)

def cp.nat_max_lub(+a: Nat, +b: Nat, +c: Nat, +ha: {Nat.is_le(a, c) == True{} : Bool},
  +hb: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_le(Nat.max(a, b), c) == True{} : Bool}:
  match a b:
    case 0n 0n:
      ha
    case 0n 1n+q:
      hb
    case 1n+p 0n:
      ha
    case 1n+p 1n+q:
      match c:
        case 0n:
          K.bool.ff({Nat.is_le(1n+Nat.max(p, q), 0n) == True{} : Bool}, ha)
        case 1n+r:
          cp.nat_max_lub(p, q, r, ha, hb)

# Word and U32 helpers
# --------------------

def cp.word_ones(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, cp.word_ones(p)}

def cp.word_and_zero(+n: Nat, +w: Word(n)) -> {Word.and(n, w, K.word.zero(n)) == K.word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{b, t}:
          %Equal.sym(Bool, Bool.and(b, False{}), False{}, cp.and_r_false(b)) :
            {WCon{_, Word.and(p, t, K.word.zero(p))} == WCon{False{}, K.word.zero(p)} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.and(p, t, K.word.zero(p)), K.word.zero(p), cp.word_and_zero(p, t))

def cp.word_and_ones(+n: Nat, +w: Word(n)) -> {Word.and(n, w, cp.word_ones(n)) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{b, t}:
          %Equal.sym(Bool, Bool.and(b, True{}), b, cp.and_r_true(b)) :
            {WCon{_, Word.and(p, t, cp.word_ones(p))} == WCon{b, t} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), z => WCon{b, z},
            Word.and(p, t, cp.word_ones(p)), t, cp.word_and_ones(p, t))

def cp.word_or_zero(+n: Nat, +w: Word(n)) -> {Word.or(n, w, K.word.zero(n)) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{b, t}:
          %Equal.sym(Bool, Bool.or(b, False{}), b, cp.or_r_false(b)) :
            {WCon{_, Word.or(p, t, K.word.zero(p))} == WCon{b, t} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), z => WCon{b, z},
            Word.or(p, t, K.word.zero(p)), t, cp.word_or_zero(p, t))

def cp.u32_and_ones(+x: U32) -> {U32.and(x, 4294967295) == x : U32}:
  match x:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, w, cp.word_ones(32n)), w, cp.word_and_ones(32n, w))

def cp.pick_val(+c: Bool, +a: U32, +b: U32) ->
  {U32.or(U32.and(a, U32.sub(0, Bool.to_u32(c))), U32.and(b, U32.sub(Bool.to_u32(c), 1))) == Bool.pick(U32, c, a, b) : U32}:
  match c:
    case True{}:
      %Equal.sym(U32, U32.and(a, 4294967295), a, cp.u32_and_ones(a)) :
        {U32.or(_, U32.and(b, 0)) == a : U32}
      %Equal.sym(U32, U32.and(b, 0), 0, Hs.mask.and_zero(b)) :
        {U32.or(a, _) == a : U32}
      Hs.mask.or_zero(a)
    case False{}:
      %Equal.sym(U32, U32.and(a, 0), 0, Hs.mask.and_zero(a)) :
        {U32.or(_, U32.and(b, 4294967295)) == b : U32}
      %Equal.sym(U32, U32.and(b, 4294967295), b, cp.u32_and_ones(b)) :
        {U32.or(0, _) == b : U32}
      Hs.mask.zero_or(b)

def cp.u32_and_255_w(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool,
  +rest: Word(24n)) ->
  {U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, rest}}}}}}}}}, 255) ==
    U32.or(U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, rest}}}}}}}}}, 63),
      U32.shln(U32.and(U32.shrn(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, rest}}}}}}}}}, 6n), 3), 6n)) : U32}:
  +e0 = cp.and_r_true(b0)
  +e1 = cp.and_r_true(b1)
  +e2 = cp.and_r_true(b2)
  +e3 = cp.and_r_true(b3)
  +e4 = cp.and_r_true(b4)
  +e5 = cp.and_r_true(b5)
  +e6 = cp.and_r_true(b6)
  +e7 = cp.and_r_true(b7)
  +f6 = cp.and_r_false(b6)
  +f7 = cp.and_r_false(b7)
  +o0 = cp.or_r_false(b0)
  +o1 = cp.or_r_false(b1)
  +o2 = cp.or_r_false(b2)
  +o3 = cp.or_r_false(b3)
  +o4 = cp.or_r_false(b4)
  +o5 = cp.or_r_false(b5)
  +ez = cp.word_and_zero(24n, rest)
  +ez2 = cp.word_and_zero(24n, Word.shr.pad(23n, Word.shr.pad(22n, Word.shr.pad(21n, Word.shr.pad(20n, Word.shr.pad(19n, Word.shr.pad(18n, rest)))))))
  %Equal.sym(Bool, Bool.and(b0, True{}), b0, e0) :
    {U32{WCon{_, WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, rest, K.word.zero(24n))}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), Word.and(24n, Word.shr.pad(23n, Word.shr.pad(22n, Word.shr.pad(21n, Word.shr.pad(20n, Word.shr.pad(19n, Word.shr.pad(18n, rest)))))), K.word.zero(24n)))}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b1, True{}), b1, e1) :
    {U32{WCon{b0, WCon{_, WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, rest, K.word.zero(24n))}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), Word.and(24n, Word.shr.pad(23n, Word.shr.pad(22n, Word.shr.pad(21n, Word.shr.pad(20n, Word.shr.pad(19n, Word.shr.pad(18n, rest)))))), K.word.zero(24n)))}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b2, True{}), b2, e2) :
    {U32{WCon{b0, WCon{b1, WCon{_, WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, rest, K.word.zero(24n))}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), Word.and(24n, Word.shr.pad(23n, Word.shr.pad(22n, Word.shr.pad(21n, Word.shr.pad(20n, Word.shr.pad(19n, Word.shr.pad(18n, rest)))))), K.word.zero(24n)))}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b3, True{}), b3, e3) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{_, WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, rest, K.word.zero(24n))}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), Word.and(24n, Word.shr.pad(23n, Word.shr.pad(22n, Word.shr.pad(21n, Word.shr.pad(20n, Word.shr.pad(19n, Word.shr.pad(18n, rest)))))), K.word.zero(24n)))}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b4, True{}), b4, e4) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{_, WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, rest, K.word.zero(24n))}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), Word.and(24n, Word.shr.pad(23n, Word.shr.pad(22n, Word.shr.pad(21n, Word.shr.pad(20n, Word.shr.pad(19n, Word.shr.pad(18n, rest)))))), K.word.zero(24n)))}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b5, True{}), b5, e5) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{_, WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, rest, K.word.zero(24n))}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), Word.and(24n, Word.shr.pad(23n, Word.shr.pad(22n, Word.shr.pad(21n, Word.shr.pad(20n, Word.shr.pad(19n, Word.shr.pad(18n, rest)))))), K.word.zero(24n)))}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b6, True{}), b6, e6) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{_, WCon{Bool.and(b7, True{}), Word.and(24n, rest, K.word.zero(24n))}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), Word.and(24n, Word.shr.pad(23n, Word.shr.pad(22n, Word.shr.pad(21n, Word.shr.pad(20n, Word.shr.pad(19n, Word.shr.pad(18n, rest)))))), K.word.zero(24n)))}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b7, True{}), b7, e7) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{_, Word.and(24n, rest, K.word.zero(24n))}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), Word.and(24n, Word.shr.pad(23n, Word.shr.pad(22n, Word.shr.pad(21n, Word.shr.pad(20n, Word.shr.pad(19n, Word.shr.pad(18n, rest)))))), K.word.zero(24n)))}}}}}}}}} : U32}
  %Equal.sym(Word(24n), Word.and(24n, rest, K.word.zero(24n)), K.word.zero(24n), ez) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, _}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, _, Word.and(24n, Word.shr.pad(23n, Word.shr.pad(22n, Word.shr.pad(21n, Word.shr.pad(20n, Word.shr.pad(19n, Word.shr.pad(18n, rest)))))), K.word.zero(24n)))}}}}}}}}} : U32}
  %Equal.sym(Word(24n), Word.and(24n, Word.shr.pad(23n, Word.shr.pad(22n, Word.shr.pad(21n, Word.shr.pad(20n, Word.shr.pad(19n, Word.shr.pad(18n, rest)))))), K.word.zero(24n)), K.word.zero(24n), ez2) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, K.word.zero(24n)}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, K.word.zero(24n), _)}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b0, True{}), b0, e0) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, K.word.zero(24n)}}}}}}}}} ==
     U32{WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), K.word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.or(b0, False{}), b0, o0) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, K.word.zero(24n)}}}}}}}}} ==
     U32{WCon{_, WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), K.word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b1, True{}), b1, e1) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, K.word.zero(24n)}}}}}}}}} ==
     U32{WCon{b0, WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), K.word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.or(b1, False{}), b1, o1) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, K.word.zero(24n)}}}}}}}}} ==
     U32{WCon{b0, WCon{_, WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), K.word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b2, True{}), b2, e2) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, K.word.zero(24n)}}}}}}}}} ==
     U32{WCon{b0, WCon{b1, WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), K.word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.or(b2, False{}), b2, o2) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, K.word.zero(24n)}}}}}}}}} ==
     U32{WCon{b0, WCon{b1, WCon{_, WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), K.word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b3, True{}), b3, e3) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, K.word.zero(24n)}}}}}}}}} ==
     U32{WCon{b0, WCon{b1, WCon{b2, WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), K.word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.or(b3, False{}), b3, o3) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, K.word.zero(24n)}}}}}}}}} ==
     U32{WCon{b0, WCon{b1, WCon{b2, WCon{_, WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), K.word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b4, True{}), b4, e4) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, K.word.zero(24n)}}}}}}}}} ==
     U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), K.word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.or(b4, False{}), b4, o4) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, K.word.zero(24n)}}}}}}}}} ==
     U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{_, WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), K.word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b5, True{}), b5, e5) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, K.word.zero(24n)}}}}}}}}} ==
     U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), K.word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.or(b5, False{}), b5, o5) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, K.word.zero(24n)}}}}}}}}} ==
     U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{_, WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), K.word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b6, False{}), False{}, f6) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, K.word.zero(24n)}}}}}}}}} ==
     U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{Bool.or(_, Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), K.word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b6, True{}), b6, e6) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, K.word.zero(24n)}}}}}}}}} ==
     U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{_, WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), K.word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b7, False{}), False{}, f7) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, K.word.zero(24n)}}}}}}}}} ==
     U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{Bool.or(_, Bool.and(b7, True{})), K.word.zero(24n)}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b7, True{}), b7, e7) :
    {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, K.word.zero(24n)}}}}}}}}} ==
     U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{_, K.word.zero(24n)}}}}}}}}} : U32}
  {==}

def cp.u32_and_255(+h: U32) ->
  {U32.and(h, 255) == U32.or(U32.and(h, 63), U32.shln(U32.and(U32.shrn(h, 6n), 3), 6n)) : U32}:
  match h:
    case U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, rest}}}}}}}}}:
      cp.u32_and_255_w(b0, b1, b2, b3, b4, b5, b6, b7, rest)

def cp.u32_and_512_b(b9: Bool) ->
  {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{Bool.and(b9, True{}), K.word.zero(22n)}}}}}}}}}}} ==
    Bool.pick(U32, U32.is_ne(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{Bool.and(b9, True{}), K.word.zero(22n)}}}}}}}}}}}, 0), 512, 0) : U32}:
  match b9:
    case True{}:
      {==}
    case False{}:
      {==}

def cp.u32_and_512_pick(+x: U32) ->
  {U32.and(x, 512) == Bool.pick(U32, U32.is_ne(U32.and(x, 512), 0), 512, 0) : U32}:
  match x:
    case U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{+b9, rest}}}}}}}}}}}:
      +f0 = cp.and_r_false(b0)
      +f1 = cp.and_r_false(b1)
      +f2 = cp.and_r_false(b2)
      +f3 = cp.and_r_false(b3)
      +f4 = cp.and_r_false(b4)
      +f5 = cp.and_r_false(b5)
      +f6 = cp.and_r_false(b6)
      +f7 = cp.and_r_false(b7)
      +f8 = cp.and_r_false(b8)
      +ez = cp.word_and_zero(22n, rest)
      +u = {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, rest}}}}}}}}}}} : U32}
      +w9 = {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{Bool.and(b9, True{}), K.word.zero(22n)}}}}}}}}}}} : U32}
      +ew = {Equal.cong(Word(22n), U32, z => U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{Bool.and(b9, True{}), z}}}}}}}}}}},
        Word.and(22n, rest, K.word.zero(22n)), K.word.zero(22n), ez) :
        {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{Bool.and(b9, True{}), Word.and(22n, rest, K.word.zero(22n))}}}}}}}}}}} == w9 : U32}}
      +eall = {(%Equal.sym(Bool, Bool.and(b0, False{}), False{}, f0) : {U32{WCon{_, WCon{Bool.and(b1, False{}), WCon{Bool.and(b2, False{}), WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, True{}), Word.and(22n, rest, K.word.zero(22n))}}}}}}}}}}} == w9 : U32};
        %Equal.sym(Bool, Bool.and(b1, False{}), False{}, f1) : {U32{WCon{False{}, WCon{_, WCon{Bool.and(b2, False{}), WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, True{}), Word.and(22n, rest, K.word.zero(22n))}}}}}}}}}}} == w9 : U32};
        %Equal.sym(Bool, Bool.and(b2, False{}), False{}, f2) : {U32{WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, True{}), Word.and(22n, rest, K.word.zero(22n))}}}}}}}}}}} == w9 : U32};
        %Equal.sym(Bool, Bool.and(b3, False{}), False{}, f3) : {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, True{}), Word.and(22n, rest, K.word.zero(22n))}}}}}}}}}}} == w9 : U32};
        %Equal.sym(Bool, Bool.and(b4, False{}), False{}, f4) : {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, True{}), Word.and(22n, rest, K.word.zero(22n))}}}}}}}}}}} == w9 : U32};
        %Equal.sym(Bool, Bool.and(b5, False{}), False{}, f5) : {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, True{}), Word.and(22n, rest, K.word.zero(22n))}}}}}}}}}}} == w9 : U32};
        %Equal.sym(Bool, Bool.and(b6, False{}), False{}, f6) : {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, True{}), Word.and(22n, rest, K.word.zero(22n))}}}}}}}}}}} == w9 : U32};
        %Equal.sym(Bool, Bool.and(b7, False{}), False{}, f7) : {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, True{}), Word.and(22n, rest, K.word.zero(22n))}}}}}}}}}}} == w9 : U32};
        %Equal.sym(Bool, Bool.and(b8, False{}), False{}, f8) : {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b9, True{}), Word.and(22n, rest, K.word.zero(22n))}}}}}}}}}}} == w9 : U32};
        ew) : {U32.and(u, 512) == w9 : U32}}
      %Equal.sym(U32, U32.and(u, 512), w9, eall) :
        {_ == Bool.pick(U32, U32.is_ne(_, 0), 512, 0) : U32}
      cp.u32_and_512_b(b9)

def cp.word_shr_pad1(+n: Nat, +w: Word(n)) -> {Word.to_nat(1n+n, Word.shr.pad(n, w)) == Word.to_nat(n, w) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(1n+p, Word.shr.pad(p, t)), Word.to_nat(p, t), cp.word_shr_pad1(p, t))
        case WCon{True{}, t}:
          Equal.cong(Nat, Nat, z => 1n+Nat.double(z), Word.to_nat(1n+p, Word.shr.pad(p, t)), Word.to_nat(p, t), cp.word_shr_pad1(p, t))

def cp.word_to_nat_lt(+n: Nat, +w: Word(n)) -> N.Le(1n+Word.to_nat(n, w), N.D(n, 1n)):
  match n:
    case 0n:
      match w:
        case WNil{}:
          Unit{}
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          +ih = cp.word_to_nat_lt(p, t)
          N.weaken(Nat.double(Word.to_nat(p, t)), Nat.double(N.D(p, 1n)),
            N.double_mono(1n+Word.to_nat(p, t), N.D(p, 1n), ih))
        case WCon{True{}, t}:
          +ih = cp.word_to_nat_lt(p, t)
          N.double_mono(1n+Word.to_nat(p, t), N.D(p, 1n), ih)

def cp.u32_shrn_13_lt_w(+w: Word(19n)) -> N.Le(1n+Word.to_nat(32n,
  Word.shr.pad(31n, Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n,
  Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, Word.shr.pad(23n, Word.shr.pad(22n,
  Word.shr.pad(21n, Word.shr.pad(20n, Word.shr.pad(19n, w)))))))))))))), N.D(19n, 1n)):
  +w1 = Word.shr.pad(19n, w)
  +w2 = Word.shr.pad(20n, w1)
  +w3 = Word.shr.pad(21n, w2)
  +w4 = Word.shr.pad(22n, w3)
  +w5 = Word.shr.pad(23n, w4)
  +w6 = Word.shr.pad(24n, w5)
  +w7 = Word.shr.pad(25n, w6)
  +w8 = Word.shr.pad(26n, w7)
  +w9 = Word.shr.pad(27n, w8)
  +w10 = Word.shr.pad(28n, w9)
  +w11 = Word.shr.pad(29n, w10)
  +w12 = Word.shr.pad(30n, w11)
  +w13 = Word.shr.pad(31n, w12)
  +e = Equal.trans(Nat, Word.to_nat(32n, w13), Word.to_nat(31n, w12), Word.to_nat(19n, w), cp.word_shr_pad1(31n, w12),
       Equal.trans(Nat, Word.to_nat(31n, w12), Word.to_nat(30n, w11), Word.to_nat(19n, w), cp.word_shr_pad1(30n, w11),
       Equal.trans(Nat, Word.to_nat(30n, w11), Word.to_nat(29n, w10), Word.to_nat(19n, w), cp.word_shr_pad1(29n, w10),
       Equal.trans(Nat, Word.to_nat(29n, w10), Word.to_nat(28n, w9), Word.to_nat(19n, w), cp.word_shr_pad1(28n, w9),
       Equal.trans(Nat, Word.to_nat(28n, w9), Word.to_nat(27n, w8), Word.to_nat(19n, w), cp.word_shr_pad1(27n, w8),
       Equal.trans(Nat, Word.to_nat(27n, w8), Word.to_nat(26n, w7), Word.to_nat(19n, w), cp.word_shr_pad1(26n, w7),
       Equal.trans(Nat, Word.to_nat(26n, w7), Word.to_nat(25n, w6), Word.to_nat(19n, w), cp.word_shr_pad1(25n, w6),
       Equal.trans(Nat, Word.to_nat(25n, w6), Word.to_nat(24n, w5), Word.to_nat(19n, w), cp.word_shr_pad1(24n, w5),
       Equal.trans(Nat, Word.to_nat(24n, w5), Word.to_nat(23n, w4), Word.to_nat(19n, w), cp.word_shr_pad1(23n, w4),
       Equal.trans(Nat, Word.to_nat(23n, w4), Word.to_nat(22n, w3), Word.to_nat(19n, w), cp.word_shr_pad1(22n, w3),
       Equal.trans(Nat, Word.to_nat(22n, w3), Word.to_nat(21n, w2), Word.to_nat(19n, w), cp.word_shr_pad1(21n, w2),
       Equal.trans(Nat, Word.to_nat(21n, w2), Word.to_nat(20n, w1), Word.to_nat(19n, w), cp.word_shr_pad1(20n, w1),
       cp.word_shr_pad1(19n, w)))))))))))))
  N.le_rw_l(1n+Word.to_nat(19n, w), 1n+Word.to_nat(32n, w13), N.D(19n, 1n),
    Equal.cong(Nat, Nat, z => 1n+z, Word.to_nat(19n, w), Word.to_nat(32n, w13), Equal.sym(Nat, Word.to_nat(32n, w13), Word.to_nat(19n, w), e)),
    cp.word_to_nat_lt(19n, w))

def cp.rel_lt(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), e: N.T(Cmp.is_lt(c))) -> N.Le(1n+x, y):
  match c:
    case LT{}:
      h
    case EQ{}:
      Empty.absurd(N.Le(1n+x, y), e)
    case GT{}:
      Empty.absurd(N.Le(1n+x, y), e)

def cp.rel_gt(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), e: N.T(Cmp.is_gt(c))) -> N.Le(1n+y, x):
  match c:
    case LT{}:
      Empty.absurd(N.Le(1n+y, x), e)
    case EQ{}:
      Empty.absurd(N.Le(1n+y, x), e)
    case GT{}:
      h

def cp.rel_ge(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), e: N.T(Cmp.is_ge(c))) -> N.Le(y, x):
  match c:
    case LT{}:
      Empty.absurd(N.Le(y, x), e)
    case EQ{}:
      N.le_rw_l(x, y, x, h, N.le_refl(x))
    case GT{}:
      N.weaken(y, x, h)

def cp.rel_of_lt(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), hl: N.Le(1n+x, y)) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_rw_r(1n+x, y, x, Equal.sym(Nat, x, y, h), hl)))
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_trans(1n+x, y, x, hl, N.weaken(y, x, h))))

def cp.rel_of_le(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), hl: N.Le(x, y)) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, h, hl)))

def cp.rel_of_eq(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), he: {x == y : Nat}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_rw_r(1n+x, y, x, Equal.sym(Nat, x, y, he), h)))
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_rw_r(1n+y, x, y, he, h)))

def cp.u32_lt_to_nat(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> N.Le(1n+U32.to_nat(a), U32.to_nat(b)):
  cp.rel_lt(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toT(U32.is_lt(a, b), h))

def cp.u32_le_to_nat(+a: U32, +b: U32, +h: {U32.is_le(a, b) == True{} : Bool}) -> N.Le(U32.to_nat(a), U32.to_nat(b)):
  N.rel_le(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toT(U32.is_le(a, b), h))

def cp.u32_eq_to_nat(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {U32.to_nat(a) == U32.to_nat(b) : Nat}:
  N.rel_eq(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toT(U32.is_eq(a, b), h))

def cp.u32_lt_of_nat(+a: U32, +b: U32, h: N.Le(1n+U32.to_nat(a), U32.to_nat(b))) -> {U32.is_lt(a, b) == True{} : Bool}:
  cp.rel_of_lt(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def cp.u32_le_of_nat(+a: U32, +b: U32, h: N.Le(U32.to_nat(a), U32.to_nat(b))) -> {U32.is_le(a, b) == True{} : Bool}:
  cp.rel_of_le(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def cp.u32_eq_of_nat(+a: U32, +b: U32, h: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {U32.is_eq(a, b) == True{} : Bool}:
  cp.rel_of_eq(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def cp.u32_eq_refl(+a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  cp.u32_eq_of_nat(a, a, {==})

def cp.u32_le_refl(+a: U32) -> {U32.is_le(a, a) == True{} : Bool}:
  cp.u32_le_of_nat(a, a, N.le_refl(U32.to_nat(a)))

def cp.cmp_eq_bit(ab: Bool, bb: Bool, c: Cmp, +h: {Cmp.is_eq(Word.cmp.fin(ab, bb, c)) == True{} : Bool}) ->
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

def cp.cmp_eq_tail(ab: Bool, bb: Bool, c: Cmp, +h: {Cmp.is_eq(Word.cmp.fin(ab, bb, c)) == True{} : Bool}) ->
  {Cmp.is_eq(c) == True{} : Bool}:
  match ab bb c:
    case _ _ LT{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case _ _ GT{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case _ _ EQ{}:
      {==}

def cp.word_is_eq_ok(+n: Nat, +a: Word(n), +b: Word(n), +h: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) ->
  {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          +eb = cp.cmp_eq_bit(ab, bb, Word.cmp(p, at, bt), h)
          +et = cp.word_is_eq_ok(p, at, bt, cp.cmp_eq_tail(ab, bb, Word.cmp(p, at, bt), h))
          %Equal.sym(Bool, ab, bb, eb) : {WCon{_, at} == WCon{bb, bt} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), z => WCon{bb, z}, at, bt, et)

def cp.u32_is_eq_ok(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{aw} U32{bw}:
      Equal.cong(Word(32n), U32, z => U32{z}, aw, bw, cp.word_is_eq_ok(32n, aw, bw, h))

def cp.u32_to_nat_inj(+a: U32, +b: U32, +h: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  cp.u32_is_eq_ok(a, b, cp.u32_eq_of_nat(a, b, h))

def cp.lit_524288() -> {524288 == U32{N.bit(32n, 19n)} : U32}:
  {==}

def cp.val_524288() -> {U32.to_nat(524288) == N.D(19n, 1n) : Nat}:
  %Equal.sym(U32, 524288, U32{N.bit(32n, 19n)}, cp.lit_524288()) : {U32.to_nat(_) == N.D(19n, 1n) : Nat}
  N.bit_val(32n, 19n, Unit{})

def cp.u32_shrn_13_lt(+h: U32) -> {U32.is_lt(U32.shrn(h, 13n), 524288) == True{} : Bool}:
  match h:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, +w}}}}}}}}}}}}}}:
      +hl = cp.u32_shrn_13_lt_w(w)
      +h2 = N.le_rw_r(1n+U32.to_nat(U32.shrn(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, w}}}}}}}}}}}}}}, 13n)),
        N.D(19n, 1n), U32.to_nat(524288), Equal.sym(Nat, U32.to_nat(524288), N.D(19n, 1n), cp.val_524288()), hl)
      cp.u32_lt_of_nat(U32.shrn(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, w}}}}}}}}}}}}}}, 13n), 524288, h2)

def cp.bool_and_comm(a: Bool, b: Bool) -> {Bool.and(a, b) == Bool.and(b, a) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def cp.word_and_comm(+n: Nat, +a: Word(n), +b: Word(n)) -> {Word.and(n, a, b) == Word.and(n, b, a) : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{ab, at} WCon{bb, bt}:
          %Equal.sym(Bool, Bool.and(ab, bb), Bool.and(bb, ab), cp.bool_and_comm(ab, bb)) :
            {WCon{_, Word.and(p, at, bt)} == WCon{Bool.and(bb, ab), Word.and(p, bt, at)} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), z => WCon{Bool.and(bb, ab), z},
            Word.and(p, at, bt), Word.and(p, bt, at), cp.word_and_comm(p, at, bt))

def cp.u32_and_comm(+a: U32, +b: U32) -> {U32.and(a, b) == U32.and(b, a) : U32}:
  match a b:
    case U32{aw} U32{bw}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, aw, bw), Word.and(32n, bw, aw), cp.word_and_comm(32n, aw, bw))

def cp.and_low_mask(+a: U32, +k: Nat, +m: U32, +h: {U32.is_lt(a, U32.shln(1, k)) == True{} : Bool},
  +hm: {U32.and(U32.sub(U32.shln(1, k), 1), m) == U32.sub(U32.shln(1, k), 1) : U32}) ->
  {U32.and(a, m) == a : U32}:
  +low = U32.sub(U32.shln(1, k), 1)
  +e1 = Hs.mask.and_low(a, k, h)
  Equal.trans(U32, U32.and(a, m), U32.and(U32.and(a, low), m), a,
    Equal.cong(U32, U32, z => U32.and(z, m), a, U32.and(a, low), Equal.sym(U32, U32.and(a, low), a, e1)),
    Equal.trans(U32, U32.and(U32.and(a, low), m), U32.and(a, U32.and(low, m)), a, Hs.mask.and_and(a, low, m),
      Equal.trans(U32, U32.and(a, U32.and(low, m)), U32.and(a, low), a,
        Equal.cong(U32, U32, z => U32.and(a, z), U32.and(low, m), low, hm), e1)))

def cp.and_low_disj(+a: U32, +k: Nat, +m: U32, +h: {U32.is_lt(a, U32.shln(1, k)) == True{} : Bool},
  +hm: {U32.and(U32.sub(U32.shln(1, k), 1), m) == 0 : U32}) ->
  {U32.and(a, m) == 0 : U32}:
  +low = U32.sub(U32.shln(1, k), 1)
  +e1 = Hs.mask.and_low(a, k, h)
  Equal.trans(U32, U32.and(a, m), U32.and(U32.and(a, low), m), 0,
    Equal.cong(U32, U32, z => U32.and(z, m), a, U32.and(a, low), Equal.sym(U32, U32.and(a, low), a, e1)),
    Equal.trans(U32, U32.and(U32.and(a, low), m), U32.and(a, U32.and(low, m)), 0, Hs.mask.and_and(a, low, m),
      Equal.trans(U32, U32.and(a, U32.and(low, m)), U32.and(a, 0), 0,
        Equal.cong(U32, U32, z => U32.and(a, z), U32.and(low, m), 0, hm), Hs.mask.and_zero(a))))

# for concrete bit in {1, 2, 4}, subtracting (bit << 13) from a BUILD header clears bit from td
def cp.sub_todo_bit(+tg: U32, +qn: U32, +td: U32, +bit: U32,
  +htg: {U32.is_lt(tg, 64) == True{} : Bool},
  +hqn: {U32.is_lt(qn, 4) == True{} : Bool},
  +hset: {U32.and(td, bit) == bit : U32},
  +hb1: {U32.and(63, U32.shln(bit, 13n)) == 0 : U32},
  +hb2: {U32.and(3, U32.shrn(U32.shln(bit, 13n), 6n)) == 0 : U32},
  +hb3: {U32.and(Mc.F.build(), U32.shln(bit, 13n)) == 0 : U32},
  +hb4: {U32.shrn(U32.shln(bit, 13n), 13n) == bit : U32},
  +hn1: {U32.and(63, U32.not(U32.shln(bit, 13n))) == 63 : U32},
  +hn2: {U32.and(3, U32.shrn(U32.not(U32.shln(bit, 13n)), 6n)) == 3 : U32},
  +hn3: {U32.and(Mc.F.build(), U32.not(U32.shln(bit, 13n))) == Mc.F.build() : U32},
  +hn4: {U32.shrn(U32.not(U32.shln(bit, 13n)), 13n) == U32.and(U32.not(bit), 524287) : U32},
  +htd: {U32.is_lt(td, 524288) == True{} : Bool}) ->
  {U32.sub(Mc.Img.header(tg, qn, Mc.F.build(), td), U32.shln(bit, 13n)) ==
    Mc.Img.header(tg, qn, Mc.F.build(), U32.and(td, U32.not(bit))) : U32}:
  +b = U32.shln(bit, 13n)
  +nb = U32.not(b)
  +h = Mc.Img.header(tg, qn, Mc.F.build(), td)
  # show h & b == b
  +etg = cp.and_low_disj(tg, 6n, b, htg, hb1)
  +eqn = Equal.trans(U32, U32.and(U32.shln(qn, 6n), b), U32.shln(U32.and(qn, U32.shrn(b, 6n)), 6n), 0,
    Hs.mask.and_shl(qn, 6n, b),
    Equal.cong(U32, U32, z => U32.shln(z, 6n), U32.and(qn, U32.shrn(b, 6n)), 0, cp.and_low_disj(qn, 2n, U32.shrn(b, 6n), hqn, hb2)))
  +etd = Equal.trans(U32, U32.and(U32.shln(td, 13n), b), U32.shln(U32.and(td, U32.shrn(b, 13n)), 13n), b,
    Hs.mask.and_shl(td, 13n, b),
    Equal.cong(U32, U32, z => U32.shln(z, 13n), U32.and(td, U32.shrn(b, 13n)), bit,
      Equal.trans(U32, U32.and(td, U32.shrn(b, 13n)), U32.and(td, bit), bit,
        Equal.cong(U32, U32, z => U32.and(td, z), U32.shrn(b, 13n), bit, hb4), hset)))
  +ehb = Equal.trans(U32, U32.and(h, b),
    U32.or(U32.and(U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()), b), U32.and(U32.shln(td, 13n), b)), b,
    Hs.mask.and_or(U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()), U32.shln(td, 13n), b),
    (%Equal.sym(U32, U32.and(U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()), b), 0,
      Equal.trans(U32, U32.and(U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()), b),
        U32.or(U32.and(U32.or(tg, U32.shln(qn, 6n)), b), U32.and(Mc.F.build(), b)), 0,
        Hs.mask.and_or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build(), b),
        (%Equal.sym(U32, U32.and(U32.or(tg, U32.shln(qn, 6n)), b), 0,
          Equal.trans(U32, U32.and(U32.or(tg, U32.shln(qn, 6n)), b), U32.or(U32.and(tg, b), U32.and(U32.shln(qn, 6n), b)), 0,
            Hs.mask.and_or(tg, U32.shln(qn, 6n), b),
            (%Equal.sym(U32, U32.and(tg, b), 0, etg) : {U32.or(_, U32.and(U32.shln(qn, 6n), b)) == 0 : U32};
             %Equal.sym(U32, U32.and(U32.shln(qn, 6n), b), 0, eqn) : {U32.or(0, _) == 0 : U32}; {==}))) :
          {U32.or(_, U32.and(Mc.F.build(), b)) == 0 : U32};
         %Equal.sym(U32, U32.and(Mc.F.build(), b), 0, hb3) : {U32.or(0, _) == 0 : U32}; {==}))) :
      {U32.or(_, U32.and(U32.shln(td, 13n), b)) == b : U32};
     %Equal.sym(U32, U32.and(U32.shln(td, 13n), b), b, etd) : {U32.or(0, _) == b : U32};
     Hs.mask.zero_or(b)))
  # now h - b == h & ~b
  +esub = Hs.mask.sub_bit(h, b, ehb)
  # show h & ~b == Img.header(tg, qn, F.build, td & ~bit)
  +ntg = cp.and_low_mask(tg, 6n, nb, htg, hn1)
  +nqn = Equal.trans(U32, U32.and(U32.shln(qn, 6n), nb), U32.shln(U32.and(qn, U32.shrn(nb, 6n)), 6n), U32.shln(qn, 6n),
    Hs.mask.and_shl(qn, 6n, nb),
    Equal.cong(U32, U32, z => U32.shln(z, 6n), U32.and(qn, U32.shrn(nb, 6n)), qn, cp.and_low_mask(qn, 2n, U32.shrn(nb, 6n), hqn, hn2)))
  +ntd = Equal.trans(U32, U32.and(U32.shln(td, 13n), nb), U32.shln(U32.and(td, U32.shrn(nb, 13n)), 13n), U32.shln(U32.and(td, U32.not(bit)), 13n),
    Hs.mask.and_shl(td, 13n, nb),
    Equal.cong(U32, U32, z => U32.shln(z, 13n), U32.and(td, U32.shrn(nb, 13n)), U32.and(td, U32.not(bit)),
      Equal.trans(U32, U32.and(td, U32.shrn(nb, 13n)), U32.and(td, U32.and(U32.not(bit), 524287)), U32.and(td, U32.not(bit)),
        Equal.cong(U32, U32, z => U32.and(td, z), U32.shrn(nb, 13n), U32.and(U32.not(bit), 524287), hn4),
        Equal.trans(U32, U32.and(td, U32.and(U32.not(bit), 524287)), U32.and(U32.and(td, U32.not(bit)), 524287), U32.and(td, U32.not(bit)),
          Equal.sym(U32, U32.and(U32.and(td, U32.not(bit)), 524287), U32.and(td, U32.and(U32.not(bit), 524287)), Hs.mask.and_and(td, U32.not(bit), 524287)),
          Equal.trans(U32, U32.and(U32.and(td, U32.not(bit)), 524287), U32.and(U32.and(td, 524287), U32.not(bit)), U32.and(td, U32.not(bit)),
            Equal.trans(U32, U32.and(U32.and(td, U32.not(bit)), 524287), U32.and(td, U32.and(U32.not(bit), 524287)), U32.and(U32.and(td, 524287), U32.not(bit)),
              Hs.mask.and_and(td, U32.not(bit), 524287),
              Equal.trans(U32, U32.and(td, U32.and(U32.not(bit), 524287)), U32.and(td, U32.and(524287, U32.not(bit))), U32.and(U32.and(td, 524287), U32.not(bit)),
                Equal.cong(U32, U32, z => U32.and(td, z), U32.and(U32.not(bit), 524287), U32.and(524287, U32.not(bit)), cp.u32_and_comm(U32.not(bit), 524287)),
                Equal.sym(U32, U32.and(U32.and(td, 524287), U32.not(bit)), U32.and(td, U32.and(524287, U32.not(bit))), Hs.mask.and_and(td, 524287, U32.not(bit))))),
            Equal.cong(U32, U32, z => U32.and(z, U32.not(bit)), U32.and(td, 524287), td, Hs.mask.and_low(td, 19n, htd)))))))
  Equal.trans(U32, U32.sub(h, b), U32.and(h, nb), Mc.Img.header(tg, qn, Mc.F.build(), U32.and(td, U32.not(bit))), esub,
    Equal.trans(U32, U32.and(h, nb),
      U32.or(U32.and(U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()), nb), U32.and(U32.shln(td, 13n), nb)),
      Mc.Img.header(tg, qn, Mc.F.build(), U32.and(td, U32.not(bit))),
      Hs.mask.and_or(U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()), U32.shln(td, 13n), nb),
      (%Equal.sym(U32, U32.and(U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()), nb), U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()),
        Equal.trans(U32, U32.and(U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()), nb),
          U32.or(U32.and(U32.or(tg, U32.shln(qn, 6n)), nb), U32.and(Mc.F.build(), nb)),
          U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()),
          Hs.mask.and_or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build(), nb),
          (%Equal.sym(U32, U32.and(U32.or(tg, U32.shln(qn, 6n)), nb), U32.or(tg, U32.shln(qn, 6n)),
            Equal.trans(U32, U32.and(U32.or(tg, U32.shln(qn, 6n)), nb), U32.or(U32.and(tg, nb), U32.and(U32.shln(qn, 6n), nb)), U32.or(tg, U32.shln(qn, 6n)),
              Hs.mask.and_or(tg, U32.shln(qn, 6n), nb),
              (%Equal.sym(U32, U32.and(tg, nb), tg, ntg) : {U32.or(_, U32.and(U32.shln(qn, 6n), nb)) == U32.or(tg, U32.shln(qn, 6n)) : U32};
               %Equal.sym(U32, U32.and(U32.shln(qn, 6n), nb), U32.shln(qn, 6n), nqn) : {U32.or(tg, _) == U32.or(tg, U32.shln(qn, 6n)) : U32}; {==}))) :
            {U32.or(_, U32.and(Mc.F.build(), nb)) == U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()) : U32};
           %Equal.sym(U32, U32.and(Mc.F.build(), nb), Mc.F.build(), hn3) : {U32.or(U32.or(tg, U32.shln(qn, 6n)), _) == U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()) : U32}; {==}))) :
        {U32.or(_, U32.and(U32.shln(td, 13n), nb)) == Mc.Img.header(tg, qn, Mc.F.build(), U32.and(td, U32.not(bit))) : U32};
       %Equal.sym(U32, U32.and(U32.shln(td, 13n), nb), U32.shln(U32.and(td, U32.not(bit)), 13n), ntd) :
        {U32.or(U32.or(U32.or(tg, U32.shln(qn, 6n)), Mc.F.build()), _) == Mc.Img.header(tg, qn, Mc.F.build(), U32.and(td, U32.not(bit))) : U32}; {==})))

def R.copy.spec(x, st, L, rs, fs, chs, wt, c, t, ce, es, hs, hc, he, hb):
  ?TODO
