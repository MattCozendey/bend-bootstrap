# compiler: layer B4, the proof of copy.spec
# ==========================================
#
# Proof of R.copy.spec for M.copy -> FN.copy -> FN.copy_slow (4-field cells,
# compact T.word/T.u32/T.nat/T.con, aux cells T.pair/T.rwt_pf, atomic
# make/release, Copy.cells(t) = Half(3 * size(t))).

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
import ./nth.bend as RN

# =============================================================================
# Section 1: Bool, Nat, Word/U32, List, Header/Bit, and Cell-Budget Helpers
# =============================================================================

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

# Nat helpers
# -----------

def cp.nat_add_1(+a: Nat) -> {Nat.add(a, 1n) == 1n+a : Nat}:
  Equal.trans(Nat, Nat.add(a, 1n), 1n+Nat.add(a, 0n), 1n+a, N.add_succ_r(a, 0n),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(a, 0n), a, N.add_zero(a)))

def cp.nat_add_2(+a: Nat) -> {Nat.add(a, 2n) == 2n+a : Nat}:
  Equal.trans(Nat, Nat.add(a, 2n), 1n+Nat.add(a, 1n), 2n+a, N.add_succ_r(a, 1n),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(a, 1n), 1n+a, cp.nat_add_1(a)))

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

def cp.nat_lt_false_of_le(a: Nat, b: Nat, +h: {Nat.is_le(b, a) == True{} : Bool}) -> {Nat.is_lt(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      K.bool.ff({True{} == False{} : Bool}, h)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      cp.nat_lt_false_of_le(p, q, h)

def cp.nat_lt_0_f(k: Nat) -> {Nat.is_lt(k, 0n) == False{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+_:
      {==}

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

def cp.nat_le_antisym(a: Nat, b: Nat, h1: N.Le(a, b), h2: N.Le(b, a)) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      Empty.absurd({0n == 1n+q : Nat}, h2)
    case 1n+p 0n:
      Empty.absurd({1n+p == 0n : Nat}, h1)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, p, q, cp.nat_le_antisym(p, q, h1, h2))

def cp.nat_le_zero_eq(x: Nat, h: N.Le(x, 0n)) -> {x == 0n : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      Empty.absurd({1n+p == 0n : Nat}, h)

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

def cp.nat_pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def cp.nat_succ_inj(+a: Nat, +b: Nat, +h: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, z => cp.nat_pred(z), 1n+a, 1n+b, h)

def cp.nat_add_cancel_r(+a: Nat, +b: Nat, +c: Nat, +h: {Nat.add(a, c) == Nat.add(b, c) : Nat}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      +h1 = N.le_rw_l(c, 1n+Nat.add(q, c), c, h, N.le_refl(c))
      Empty.absurd({0n == 1n+q : Nat}, N.not_succ_le(c, N.le_trans(1n+c, 1n+Nat.add(q, c), c, N.le_add_l(q, c), h1)))
    case 1n+p 0n:
      +h1 = N.le_rw_l(c, 1n+Nat.add(p, c), c, Equal.sym(Nat, 1n+Nat.add(p, c), c, h), N.le_refl(c))
      Empty.absurd({1n+p == 0n : Nat}, N.not_succ_le(c, N.le_trans(1n+c, 1n+Nat.add(p, c), c, N.le_add_l(p, c), h1)))
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, p, q, cp.nat_add_cancel_r(p, q, c, cp.nat_succ_inj(Nat.add(p, c), Nat.add(q, c), h)))

# Cell budget: cp.tcells(t) <= R.Copy.cells(t) = Half(3 * size(t))
# ----------------------------------------------------------------

def cp.tcells(t: Bk.Term) -> Nat:
  match t:
    case Bk.Term.Var{_}:
      1n
    case Bk.Term.Ref{_}:
      1n
    case Bk.Term.Ann{x, T}:
      1n+Nat.add(cp.tcells(x), cp.tcells(T))
    case Bk.Term.Let{_, v, f}:
      1n+Nat.add(cp.tcells(v), cp.tcells(f))
    case Bk.Term.Typ{q}:
      1n+cp.tcells(q)
    case Bk.Term.Min{a, b}:
      1n+Nat.add(cp.tcells(a), cp.tcells(b))
    case Bk.Term.All{_, A, B}:
      1n+Nat.add(cp.tcells(A), cp.tcells(B))
    case Bk.Term.Lam{_, f}:
      1n+cp.tcells(f)
    case Bk.Term.App{_, f, x}:
      1n+Nat.add(cp.tcells(f), cp.tcells(x))
    case Bk.Term.Sig{_, A, B}:
      1n+Nat.add(cp.tcells(A), cp.tcells(B))
    case Bk.Term.Tup{_, a, b}:
      1n+Nat.add(cp.tcells(a), cp.tcells(b))
    case Bk.Term.Prj{h}:
      1n+cp.tcells(h)
    case Bk.Term.Enu{_}:
      1n
    case Bk.Term.Lab{_}:
      1n
    case Bk.Term.Mat{_, h, m}:
      2n+Nat.add(cp.tcells(h), cp.tcells(m))
    case Bk.Term.Efq{}:
      1n
    case Bk.Term.Eql{a, b, T}:
      2n+Nat.add(cp.tcells(a), Nat.add(cp.tcells(b), cp.tcells(T)))
    case Bk.Term.Rfl{}:
      1n
    case Bk.Term.Rwt{e, P, f}:
      2n+Nat.add(cp.tcells(e), Nat.add(cp.tcells(P), cp.tcells(f)))

def cp.mul3_add(+a: Nat, +b: Nat) -> {Nat.mul(3n, Nat.add(a, b)) == Nat.add(Nat.mul(3n, a), Nat.mul(3n, b)) : Nat}:
  +e1 = N.add_zero(a)
  +e2 = N.add_zero(b)
  +e3 = N.add_zero(Nat.add(a, b))
  %Equal.sym(Nat, Nat.add(Nat.add(a, b), 0n), Nat.add(a, b), e3) :
    {Nat.add(Nat.add(a, b), Nat.add(Nat.add(a, b), _)) == Nat.add(Nat.add(a, Nat.add(a, Nat.add(a, 0n))), Nat.add(b, Nat.add(b, Nat.add(b, 0n)))) : Nat}
  %Equal.sym(Nat, Nat.add(a, 0n), a, e1) :
    {Nat.add(Nat.add(a, b), Nat.add(Nat.add(a, b), Nat.add(a, b))) == Nat.add(Nat.add(a, Nat.add(a, _)), Nat.add(b, Nat.add(b, Nat.add(b, 0n)))) : Nat}
  %Equal.sym(Nat, Nat.add(b, 0n), b, e2) :
    {Nat.add(Nat.add(a, b), Nat.add(Nat.add(a, b), Nat.add(a, b))) == Nat.add(Nat.add(a, Nat.add(a, a)), Nat.add(b, Nat.add(b, _))) : Nat}
  +s1 = Equal.trans(Nat, Nat.add(Nat.add(a, b), Nat.add(a, b)), Nat.add(a, Nat.add(b, Nat.add(a, b))), Nat.add(Nat.add(a, a), Nat.add(b, b)),
    Z.add.assoc(a, b, Nat.add(a, b)),
    Equal.trans(Nat, Nat.add(a, Nat.add(b, Nat.add(a, b))), Nat.add(a, Nat.add(a, Nat.add(b, b))), Nat.add(Nat.add(a, a), Nat.add(b, b)),
      Equal.cong(Nat, Nat, z => Nat.add(a, z), Nat.add(b, Nat.add(a, b)), Nat.add(a, Nat.add(b, b)),
        Equal.trans(Nat, Nat.add(b, Nat.add(a, b)), Nat.add(Nat.add(b, a), b), Nat.add(a, Nat.add(b, b)),
          Equal.sym(Nat, Nat.add(Nat.add(b, a), b), Nat.add(b, Nat.add(a, b)), Z.add.assoc(b, a, b)),
          Equal.trans(Nat, Nat.add(Nat.add(b, a), b), Nat.add(Nat.add(a, b), b), Nat.add(a, Nat.add(b, b)),
            Equal.cong(Nat, Nat, z => Nat.add(z, b), Nat.add(b, a), Nat.add(a, b), Z.add.comm(b, a)),
            Z.add.assoc(a, b, b)))),
      Equal.sym(Nat, Nat.add(Nat.add(a, a), Nat.add(b, b)), Nat.add(a, Nat.add(a, Nat.add(b, b))), Z.add.assoc(a, a, Nat.add(b, b)))))
  +s2 = Equal.trans(Nat, Nat.add(Nat.add(a, b), Nat.add(Nat.add(a, a), Nat.add(b, b))),
    Nat.add(a, Nat.add(b, Nat.add(Nat.add(a, a), Nat.add(b, b)))),
    Nat.add(Nat.add(a, Nat.add(a, a)), Nat.add(b, Nat.add(b, b))),
    Z.add.assoc(a, b, Nat.add(Nat.add(a, a), Nat.add(b, b))),
    Equal.trans(Nat, Nat.add(a, Nat.add(b, Nat.add(Nat.add(a, a), Nat.add(b, b)))),
      Nat.add(a, Nat.add(Nat.add(a, a), Nat.add(b, Nat.add(b, b)))),
      Nat.add(Nat.add(a, Nat.add(a, a)), Nat.add(b, Nat.add(b, b))),
      Equal.cong(Nat, Nat, z => Nat.add(a, z), Nat.add(b, Nat.add(Nat.add(a, a), Nat.add(b, b))),
        Nat.add(Nat.add(a, a), Nat.add(b, Nat.add(b, b))),
        Equal.trans(Nat, Nat.add(b, Nat.add(Nat.add(a, a), Nat.add(b, b))),
          Nat.add(Nat.add(b, Nat.add(a, a)), Nat.add(b, b)),
          Nat.add(Nat.add(a, a), Nat.add(b, Nat.add(b, b))),
          Equal.sym(Nat, Nat.add(Nat.add(b, Nat.add(a, a)), Nat.add(b, b)), Nat.add(b, Nat.add(Nat.add(a, a), Nat.add(b, b))),
            Z.add.assoc(b, Nat.add(a, a), Nat.add(b, b))),
          Equal.trans(Nat, Nat.add(Nat.add(b, Nat.add(a, a)), Nat.add(b, b)),
            Nat.add(Nat.add(Nat.add(a, a), b), Nat.add(b, b)),
            Nat.add(Nat.add(a, a), Nat.add(b, Nat.add(b, b))),
            Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(b, b)), Nat.add(b, Nat.add(a, a)), Nat.add(Nat.add(a, a), b), Z.add.comm(b, Nat.add(a, a))),
            Z.add.assoc(Nat.add(a, a), b, Nat.add(b, b))))),
      Equal.sym(Nat, Nat.add(Nat.add(a, Nat.add(a, a)), Nat.add(b, Nat.add(b, b))),
        Nat.add(a, Nat.add(Nat.add(a, a), Nat.add(b, Nat.add(b, b)))),
        Z.add.assoc(a, Nat.add(a, a), Nat.add(b, Nat.add(b, b))))))
  Equal.trans(Nat, Nat.add(Nat.add(a, b), Nat.add(Nat.add(a, b), Nat.add(a, b))),
    Nat.add(Nat.add(a, b), Nat.add(Nat.add(a, a), Nat.add(b, b))),
    Nat.add(Nat.add(a, Nat.add(a, a)), Nat.add(b, Nat.add(b, b))),
    Equal.cong(Nat, Nat, z => Nat.add(Nat.add(a, b), z), Nat.add(Nat.add(a, b), Nat.add(a, b)), Nat.add(Nat.add(a, a), Nat.add(b, b)), s1), s2)

def cp.mul3_succ(+a: Nat) -> {Nat.mul(3n, 1n+a) == 3n+Nat.mul(3n, a) : Nat}:
  Equal.trans(Nat, Nat.mul(3n, 1n+a), Nat.add(Nat.mul(3n, 1n), Nat.mul(3n, a)), 3n+Nat.mul(3n, a),
    cp.mul3_add(1n, a), {==})

def cp.tcells_unary(+ca: Nat, +sa: Nat, ha: N.Le(1n+Nat.double(ca), Nat.mul(3n, sa))) ->
  N.Le(1n+Nat.double(1n+ca), Nat.mul(3n, 1n+sa)):
  N.le_rw_r(3n+Nat.double(ca), 3n+Nat.mul(3n, sa), Nat.mul(3n, 1n+sa),
    Equal.sym(Nat, Nat.mul(3n, 1n+sa), 3n+Nat.mul(3n, sa), cp.mul3_succ(sa)),
    N.weaken(Nat.double(ca), Nat.mul(3n, sa), ha))

def cp.tcells_bin(+ca: Nat, +cb: Nat, +sa: Nat, +sb: Nat,
  ha: N.Le(1n+Nat.double(ca), Nat.mul(3n, sa)), hb: N.Le(1n+Nat.double(cb), Nat.mul(3n, sb))) ->
  N.Le(1n+Nat.double(1n+Nat.add(ca, cb)), Nat.mul(3n, 1n+Nat.add(sa, sb))):
  +hsum = N.add_mono(1n+Nat.double(ca), Nat.mul(3n, sa), 1n+Nat.double(cb), Nat.mul(3n, sb), ha, hb)
  +e1 = Equal.trans(Nat, Nat.add(1n+Nat.double(ca), 1n+Nat.double(cb)),
    1n+Nat.add(Nat.double(ca), 1n+Nat.double(cb)), 2n+Nat.double(Nat.add(ca, cb)),
    {==},
    Equal.trans(Nat, 1n+Nat.add(Nat.double(ca), 1n+Nat.double(cb)),
      2n+Nat.add(Nat.double(ca), Nat.double(cb)), 2n+Nat.double(Nat.add(ca, cb)),
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.double(ca), 1n+Nat.double(cb)), 1n+Nat.add(Nat.double(ca), Nat.double(cb)),
        N.add_succ_r(Nat.double(ca), Nat.double(cb))),
      Equal.cong(Nat, Nat, z => 2n+z, Nat.add(Nat.double(ca), Nat.double(cb)), Nat.double(Nat.add(ca, cb)), Z.H.dd(ca, cb))))
  +h1 = N.le_rw_l(Nat.add(1n+Nat.double(ca), 1n+Nat.double(cb)), 2n+Nat.double(Nat.add(ca, cb)),
    Nat.add(Nat.mul(3n, sa), Nat.mul(3n, sb)), e1, hsum)
  +h2 = N.le_rw_r(2n+Nat.double(Nat.add(ca, cb)), Nat.add(Nat.mul(3n, sa), Nat.mul(3n, sb)), Nat.mul(3n, Nat.add(sa, sb)),
    Equal.sym(Nat, Nat.mul(3n, Nat.add(sa, sb)), Nat.add(Nat.mul(3n, sa), Nat.mul(3n, sb)), cp.mul3_add(sa, sb)), h1)
  N.le_rw_r(3n+Nat.double(Nat.add(ca, cb)), 3n+Nat.mul(3n, Nat.add(sa, sb)), Nat.mul(3n, 1n+Nat.add(sa, sb)),
    Equal.sym(Nat, Nat.mul(3n, 1n+Nat.add(sa, sb)), 3n+Nat.mul(3n, Nat.add(sa, sb)), cp.mul3_succ(Nat.add(sa, sb))),
    N.weaken(Nat.double(Nat.add(ca, cb)), Nat.mul(3n, Nat.add(sa, sb)),
      N.weaken(1n+Nat.double(Nat.add(ca, cb)), Nat.mul(3n, Nat.add(sa, sb)), h2)))

def cp.tcells_mat(+ca: Nat, +cb: Nat, +sa: Nat, +sb: Nat,
  ha: N.Le(1n+Nat.double(ca), Nat.mul(3n, sa)), hb: N.Le(1n+Nat.double(cb), Nat.mul(3n, sb))) ->
  N.Le(1n+Nat.double(2n+Nat.add(ca, cb)), Nat.mul(3n, 1n+Nat.add(sa, sb))):
  +hsum = N.add_mono(1n+Nat.double(ca), Nat.mul(3n, sa), 1n+Nat.double(cb), Nat.mul(3n, sb), ha, hb)
  +e1 = Equal.trans(Nat, Nat.add(1n+Nat.double(ca), 1n+Nat.double(cb)),
    2n+Nat.add(Nat.double(ca), Nat.double(cb)), 2n+Nat.double(Nat.add(ca, cb)),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.double(ca), 1n+Nat.double(cb)), 1n+Nat.add(Nat.double(ca), Nat.double(cb)),
      N.add_succ_r(Nat.double(ca), Nat.double(cb))),
    Equal.cong(Nat, Nat, z => 2n+z, Nat.add(Nat.double(ca), Nat.double(cb)), Nat.double(Nat.add(ca, cb)), Z.H.dd(ca, cb)))
  +h1 = N.le_rw_l(Nat.add(1n+Nat.double(ca), 1n+Nat.double(cb)), 2n+Nat.double(Nat.add(ca, cb)),
    Nat.add(Nat.mul(3n, sa), Nat.mul(3n, sb)), e1, hsum)
  +h2 = N.le_rw_r(2n+Nat.double(Nat.add(ca, cb)), Nat.add(Nat.mul(3n, sa), Nat.mul(3n, sb)), Nat.mul(3n, Nat.add(sa, sb)),
    Equal.sym(Nat, Nat.mul(3n, Nat.add(sa, sb)), Nat.add(Nat.mul(3n, sa), Nat.mul(3n, sb)), cp.mul3_add(sa, sb)), h1)
  N.le_rw_r(5n+Nat.double(Nat.add(ca, cb)), 3n+Nat.mul(3n, Nat.add(sa, sb)), Nat.mul(3n, 1n+Nat.add(sa, sb)),
    Equal.sym(Nat, Nat.mul(3n, 1n+Nat.add(sa, sb)), 3n+Nat.mul(3n, Nat.add(sa, sb)), cp.mul3_succ(Nat.add(sa, sb))), h2)

def cp.tcells_tri(+ca: Nat, +cb: Nat, +cc: Nat, +sa: Nat, +sb: Nat, +sc: Nat,
  ha: N.Le(1n+Nat.double(ca), Nat.mul(3n, sa)),
  hb: N.Le(1n+Nat.double(cb), Nat.mul(3n, sb)),
  hc: N.Le(1n+Nat.double(cc), Nat.mul(3n, sc))) ->
  N.Le(1n+Nat.double(2n+Nat.add(ca, Nat.add(cb, cc))), Nat.mul(3n, 1n+Nat.add(sa, Nat.add(sb, sc)))):
  +hbc = N.add_mono(1n+Nat.double(cb), Nat.mul(3n, sb), 1n+Nat.double(cc), Nat.mul(3n, sc), hb, hc)
  +ebc = Equal.trans(Nat, Nat.add(1n+Nat.double(cb), 1n+Nat.double(cc)),
    2n+Nat.add(Nat.double(cb), Nat.double(cc)), 2n+Nat.double(Nat.add(cb, cc)),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.double(cb), 1n+Nat.double(cc)), 1n+Nat.add(Nat.double(cb), Nat.double(cc)),
      N.add_succ_r(Nat.double(cb), Nat.double(cc))),
    Equal.cong(Nat, Nat, z => 2n+z, Nat.add(Nat.double(cb), Nat.double(cc)), Nat.double(Nat.add(cb, cc)), Z.H.dd(cb, cc)))
  +hbc1 = N.le_rw_r(2n+Nat.double(Nat.add(cb, cc)), Nat.add(Nat.mul(3n, sb), Nat.mul(3n, sc)), Nat.mul(3n, Nat.add(sb, sc)),
    Equal.sym(Nat, Nat.mul(3n, Nat.add(sb, sc)), Nat.add(Nat.mul(3n, sb), Nat.mul(3n, sc)), cp.mul3_add(sb, sc)),
    N.le_rw_l(Nat.add(1n+Nat.double(cb), 1n+Nat.double(cc)), 2n+Nat.double(Nat.add(cb, cc)),
      Nat.add(Nat.mul(3n, sb), Nat.mul(3n, sc)), ebc, hbc))
  +habc = N.add_mono(1n+Nat.double(ca), Nat.mul(3n, sa), 2n+Nat.double(Nat.add(cb, cc)), Nat.mul(3n, Nat.add(sb, sc)), ha, hbc1)
  +eabc = Equal.trans(Nat, Nat.add(1n+Nat.double(ca), 2n+Nat.double(Nat.add(cb, cc))),
    3n+Nat.add(Nat.double(ca), Nat.double(Nat.add(cb, cc))), 3n+Nat.double(Nat.add(ca, Nat.add(cb, cc))),
    Equal.trans(Nat, 1n+Nat.add(Nat.double(ca), 2n+Nat.double(Nat.add(cb, cc))),
      2n+Nat.add(Nat.double(ca), 1n+Nat.double(Nat.add(cb, cc))),
      3n+Nat.add(Nat.double(ca), Nat.double(Nat.add(cb, cc))),
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.double(ca), 2n+Nat.double(Nat.add(cb, cc))),
        1n+Nat.add(Nat.double(ca), 1n+Nat.double(Nat.add(cb, cc))), N.add_succ_r(Nat.double(ca), 1n+Nat.double(Nat.add(cb, cc)))),
      Equal.cong(Nat, Nat, z => 2n+z, Nat.add(Nat.double(ca), 1n+Nat.double(Nat.add(cb, cc))),
        1n+Nat.add(Nat.double(ca), Nat.double(Nat.add(cb, cc))), N.add_succ_r(Nat.double(ca), Nat.double(Nat.add(cb, cc))))),
    Equal.cong(Nat, Nat, z => 3n+z, Nat.add(Nat.double(ca), Nat.double(Nat.add(cb, cc))),
      Nat.double(Nat.add(ca, Nat.add(cb, cc))), Z.H.dd(ca, Nat.add(cb, cc))))
  +h3 = N.le_rw_r(3n+Nat.double(Nat.add(ca, Nat.add(cb, cc))),
    Nat.add(Nat.mul(3n, sa), Nat.mul(3n, Nat.add(sb, sc))), Nat.mul(3n, Nat.add(sa, Nat.add(sb, sc))),
    Equal.sym(Nat, Nat.mul(3n, Nat.add(sa, Nat.add(sb, sc))), Nat.add(Nat.mul(3n, sa), Nat.mul(3n, Nat.add(sb, sc))),
      cp.mul3_add(sa, Nat.add(sb, sc))),
    N.le_rw_l(Nat.add(1n+Nat.double(ca), 2n+Nat.double(Nat.add(cb, cc))), 3n+Nat.double(Nat.add(ca, Nat.add(cb, cc))),
      Nat.add(Nat.mul(3n, sa), Nat.mul(3n, Nat.add(sb, sc))), eabc, habc))
  N.le_rw_r(5n+Nat.double(Nat.add(ca, Nat.add(cb, cc))), 3n+Nat.mul(3n, Nat.add(sa, Nat.add(sb, sc))),
    Nat.mul(3n, 1n+Nat.add(sa, Nat.add(sb, sc))),
    Equal.sym(Nat, Nat.mul(3n, 1n+Nat.add(sa, Nat.add(sb, sc))), 3n+Nat.mul(3n, Nat.add(sa, Nat.add(sb, sc))),
      cp.mul3_succ(Nat.add(sa, Nat.add(sb, sc)))),
    N.weaken(2n+Nat.double(Nat.add(ca, Nat.add(cb, cc))), Nat.mul(3n, Nat.add(sa, Nat.add(sb, sc))), h3))

def cp.tcells_bound(t: Bk.Term) -> N.Le(1n+Nat.double(cp.tcells(t)), Nat.mul(3n, Pg.Term.size(t))):
  match t:
    case Bk.Term.Var{_}:
      N.le_refl(3n)
    case Bk.Term.Ref{_}:
      N.le_refl(3n)
    case Bk.Term.Ann{+a, +b}:
      cp.tcells_bin(cp.tcells(a), cp.tcells(b), Pg.Term.size(a), Pg.Term.size(b), cp.tcells_bound(a), cp.tcells_bound(b))
    case Bk.Term.Let{_, +a, +b}:
      cp.tcells_bin(cp.tcells(a), cp.tcells(b), Pg.Term.size(a), Pg.Term.size(b), cp.tcells_bound(a), cp.tcells_bound(b))
    case Bk.Term.Typ{+a}:
      cp.tcells_unary(cp.tcells(a), Pg.Term.size(a), cp.tcells_bound(a))
    case Bk.Term.Min{+a, +b}:
      cp.tcells_bin(cp.tcells(a), cp.tcells(b), Pg.Term.size(a), Pg.Term.size(b), cp.tcells_bound(a), cp.tcells_bound(b))
    case Bk.Term.All{_, +a, +b}:
      cp.tcells_bin(cp.tcells(a), cp.tcells(b), Pg.Term.size(a), Pg.Term.size(b), cp.tcells_bound(a), cp.tcells_bound(b))
    case Bk.Term.Lam{_, +a}:
      cp.tcells_unary(cp.tcells(a), Pg.Term.size(a), cp.tcells_bound(a))
    case Bk.Term.App{_, +a, +b}:
      cp.tcells_bin(cp.tcells(a), cp.tcells(b), Pg.Term.size(a), Pg.Term.size(b), cp.tcells_bound(a), cp.tcells_bound(b))
    case Bk.Term.Sig{_, +a, +b}:
      cp.tcells_bin(cp.tcells(a), cp.tcells(b), Pg.Term.size(a), Pg.Term.size(b), cp.tcells_bound(a), cp.tcells_bound(b))
    case Bk.Term.Tup{_, +a, +b}:
      cp.tcells_bin(cp.tcells(a), cp.tcells(b), Pg.Term.size(a), Pg.Term.size(b), cp.tcells_bound(a), cp.tcells_bound(b))
    case Bk.Term.Prj{+a}:
      cp.tcells_unary(cp.tcells(a), Pg.Term.size(a), cp.tcells_bound(a))
    case Bk.Term.Enu{_}:
      N.le_refl(3n)
    case Bk.Term.Lab{_}:
      N.le_refl(3n)
    case Bk.Term.Mat{_, +h, +m}:
      cp.tcells_mat(cp.tcells(h), cp.tcells(m), Pg.Term.size(h), Pg.Term.size(m), cp.tcells_bound(h), cp.tcells_bound(m))
    case Bk.Term.Efq{}:
      N.le_refl(3n)
    case Bk.Term.Eql{+a, +b, +T}:
      cp.tcells_tri(cp.tcells(a), cp.tcells(b), cp.tcells(T), Pg.Term.size(a), Pg.Term.size(b), Pg.Term.size(T),
        cp.tcells_bound(a), cp.tcells_bound(b), cp.tcells_bound(T))
    case Bk.Term.Rfl{}:
      N.le_refl(3n)
    case Bk.Term.Rwt{+e, +P, +f}:
      cp.tcells_tri(cp.tcells(e), cp.tcells(P), cp.tcells(f), Pg.Term.size(e), Pg.Term.size(P), Pg.Term.size(f),
        cp.tcells_bound(e), cp.tcells_bound(P), cp.tcells_bound(f))

def cp.le_half(a: Nat, b: Nat, h: N.Le(Nat.double(a), b)) -> N.Le(a, R.Half(b)):
  match a b:
    case 0n _:
      N.le_zero(R.Half(b))
    case 1n+p 0n:
      Empty.absurd(N.Le(1n+p, 0n), h)
    case 1n+p 1n:
      Empty.absurd(N.Le(1n+p, 0n), h)
    case 1n+p 2n+q:
      cp.le_half(p, q, h)

def cp.tcells_le_copy(+t: Bk.Term) -> N.Le(cp.tcells(t), R.Copy.cells(t)):
  cp.le_half(cp.tcells(t), Nat.mul(3n, Pg.Term.size(t)), N.weaken(Nat.double(cp.tcells(t)), Nat.mul(3n, Pg.Term.size(t)), cp.tcells_bound(t)))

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

def cp.u32_and_ones(+x: U32) -> {U32.and(x, 4294967295) == x : U32}:
  match x:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, w, cp.word_ones(32n)), w, cp.word_and_ones(32n, w))

def cp.u32_and_comm(+a: U32, +b: U32) -> {U32.and(a, b) == U32.and(b, a) : U32}:
  match a b:
    case U32{aw} U32{bw}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, aw, bw), Word.and(32n, bw, aw), cp.word_and_comm(32n, aw, bw))

def cp.pick_val(+c: Bool, +a: U32, +b: U32) ->
  {U32.or(U32.and(a, U32.sub(0, Bool.to_u32(c))), U32.and(b, U32.sub(Bool.to_u32(c), 1))) == Bool.pick(U32, c, a, b) : U32}:
  match c:
    case True{}:
      %Equal.sym(U32, U32.and(a, 4294967295), a, cp.u32_and_ones(a)) : {U32.or(_, U32.and(b, 0)) == a : U32}
      %Equal.sym(U32, U32.and(b, 0), 0, Hs.mask.and_zero(b)) : {U32.or(a, _) == a : U32}
      Hs.mask.or_zero(a)
    case False{}:
      %Equal.sym(U32, U32.and(a, 0), 0, Hs.mask.and_zero(a)) : {U32.or(_, U32.and(b, 4294967295)) == b : U32}
      %Equal.sym(U32, U32.and(b, 4294967295), b, cp.u32_and_ones(b)) : {U32.or(0, _) == b : U32}
      Hs.mask.zero_or(b)

def cp.u32_and_255_b(+b: Bool) -> {Bool.or(Bool.and(b, True{}), False{}) == Bool.and(b, True{}) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cp.u32_and_255_hi(+b: Bool) -> {Bool.or(Bool.and(b, False{}), Bool.and(b, True{})) == Bool.and(b, True{}) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cp.u32_and_255_tail(+r: Word(24n)) ->
  {Word.and(24n, r, K.word.zero(24n)) == Word.or(24n, Word.and(24n, r, K.word.zero(24n)), K.word.zero(24n)) : Word(24n)}:
  +ez = cp.word_and_zero(24n, r)
  %Equal.sym(Word(24n), Word.and(24n, r, K.word.zero(24n)), K.word.zero(24n), ez) :
    {_ == Word.or(24n, _, K.word.zero(24n)) : Word(24n)}
  {==}

def cp.u32_and_255_shrn(+b6: Bool, +b7: Bool, +r30: Word(30n)) ->
  {U32.and(U32{WCon{b6, WCon{b7, r30}}}, 3) == U32{WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), K.word.zero(30n)}}} : U32}:
  Equal.cong(Word(30n), U32, z => U32{WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), z}}},
    Word.and(30n, r30, K.word.zero(30n)), K.word.zero(30n), cp.word_and_zero(30n, r30))

def cp.u32_and_255_w(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool,
  +rest: Word(24n)) ->
  {U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, rest}}}}}}}}}, 255) ==
    U32.or(U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, rest}}}}}}}}}, 63),
      U32.shln(U32.and(U32.shrn(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, rest}}}}}}}}}, 6n), 3), 6n)) : U32}:
  +h = {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, rest}}}}}}}}} : U32}
  +r30 = Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, rest))))))
  +es = cp.u32_and_255_shrn(b6, b7, r30)
  %Equal.sym(U32, U32.and(U32.shrn(h, 6n), 3), U32{WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), K.word.zero(30n)}}}, es) :
    {U32.and(h, 255) == U32.or(U32.and(h, 63), U32.shln(_, 6n)) : U32}
  %cp.u32_and_255_b(b0) :
    {U32{WCon{_, WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, rest, K.word.zero(24n))}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), K.word.zero(24n))}}}}}}}}} : U32}
  %cp.u32_and_255_b(b1) :
    {U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{_, WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, rest, K.word.zero(24n))}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), K.word.zero(24n))}}}}}}}}} : U32}
  %cp.u32_and_255_b(b2) :
    {U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{_, WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, rest, K.word.zero(24n))}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), K.word.zero(24n))}}}}}}}}} : U32}
  %cp.u32_and_255_b(b3) :
    {U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{_, WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, rest, K.word.zero(24n))}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), K.word.zero(24n))}}}}}}}}} : U32}
  %cp.u32_and_255_b(b4) :
    {U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{_, WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, rest, K.word.zero(24n))}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), K.word.zero(24n))}}}}}}}}} : U32}
  %cp.u32_and_255_b(b5) :
    {U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{_, WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, rest, K.word.zero(24n))}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), K.word.zero(24n))}}}}}}}}} : U32}
  %cp.u32_and_255_hi(b6) :
    {U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{_, WCon{Bool.and(b7, True{}), Word.and(24n, rest, K.word.zero(24n))}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), K.word.zero(24n))}}}}}}}}} : U32}
  %cp.u32_and_255_hi(b7) :
    {U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{_, Word.and(24n, rest, K.word.zero(24n))}}}}}}}}} ==
     U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), K.word.zero(24n))}}}}}}}}} : U32}
  Equal.cong(Word(24n), U32,
    z => U32{WCon{Bool.or(Bool.and(b0, True{}), False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, False{}), Bool.and(b6, True{})), WCon{Bool.or(Bool.and(b7, False{}), Bool.and(b7, True{})), z}}}}}}}}},
    Word.and(24n, rest, K.word.zero(24n)), Word.or(24n, Word.and(24n, rest, K.word.zero(24n)), K.word.zero(24n)),
    cp.u32_and_255_tail(rest))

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

# U32 comparison and arithmetic helpers (via Z)
# ---------------------------------------------

def cp.rel_gt(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), e: {Cmp.is_gt(c) == True{} : Bool}) -> N.Le(1n+y, x):
  match c:
    case LT{}:
      K.bool.ff(N.Le(1n+y, x), e)
    case EQ{}:
      K.bool.ff(N.Le(1n+y, x), e)
    case GT{}:
      h

def cp.rel_not_gt(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), e: {Cmp.is_gt(c) == False{} : Bool}) -> N.Le(x, y):
  match c:
    case LT{}:
      N.weaken(x, y, h)
    case EQ{}:
      N.le_rw_r(x, x, y, h, N.le_refl(x))
    case GT{}:
      K.bool.tf(N.Le(x, y), e)

def cp.rel_not_lt(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), e: {Cmp.is_lt(c) == False{} : Bool}) -> N.Le(y, x):
  match c:
    case LT{}:
      K.bool.tf(N.Le(y, x), e)
    case EQ{}:
      N.le_rw_l(x, y, x, h, N.le_refl(x))
    case GT{}:
      N.weaken(y, x, h)

def cp.rel_of_gt(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), hg: N.Le(1n+y, x)) -> {Cmp.is_gt(c) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, hg, N.weaken(x, y, h))))
    case EQ{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_rw_r(1n+y, x, y, h, hg)))
    case GT{}:
      {==}

def cp.rel_of_eq(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), he: {x == y : Nat}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_rw_r(1n+x, y, x, Equal.sym(Nat, x, y, he), h)))
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_rw_r(1n+y, x, y, he, h)))

def cp.u32_gt_to_nat(+a: U32, +b: U32, +h: {U32.is_gt(a, b) == True{} : Bool}) -> N.Le(1n+U32.to_nat(b), U32.to_nat(a)):
  cp.rel_gt(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def cp.u32_not_gt_le(+a: U32, +b: U32, +h: {U32.is_gt(a, b) == False{} : Bool}) -> N.Le(U32.to_nat(a), U32.to_nat(b)):
  cp.rel_not_gt(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def cp.u32_not_lt_le(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == False{} : Bool}) -> N.Le(U32.to_nat(b), U32.to_nat(a)):
  cp.rel_not_lt(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def cp.u32_gt_of_nat(+a: U32, +b: U32, h: N.Le(1n+U32.to_nat(b), U32.to_nat(a))) -> {U32.is_gt(a, b) == True{} : Bool}:
  cp.rel_of_gt(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def cp.u32_eq_of_nat(+a: U32, +b: U32, h: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {U32.is_eq(a, b) == True{} : Bool}:
  cp.rel_of_eq(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def cp.u32_eq_refl(+a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  cp.u32_eq_of_nat(a, a, {==})

def cp.u32_le_refl(+a: U32) -> {U32.is_le(a, a) == True{} : Bool}:
  Z.le.to(a, a, N.le_refl(U32.to_nat(a)))

def cp.u32_to_nat_inj(+a: U32, +b: U32, +h: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  Equal.trans(U32, a, U32.from_nat(U32.to_nat(a)), b,
    Equal.sym(U32, U32.from_nat(U32.to_nat(a)), a, Z.from.to(a)),
    Equal.trans(U32, U32.from_nat(U32.to_nat(a)), U32.from_nat(U32.to_nat(b)), b,
      Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(a), U32.to_nat(b), h), Z.from.to(b)))

def cp.u32_is_eq_ok(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  cp.u32_to_nat_inj(a, b, N.rel_eq(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toT(U32.is_eq(a, b), h)))

def cp.half_le_odd(a: Nat, b: Nat, h: N.Le(1n+Nat.double(a), Nat.double(b))) -> N.Le(1n+a, b):
  match a b:
    case 0n 0n:
      Empty.absurd(N.Le(1n, 0n), h)
    case 0n 1n+q:
      N.le_zero(q)
    case 1n+p 0n:
      Empty.absurd(N.Le(2n+p, 0n), h)
    case 1n+p 1n+q:
      cp.half_le_odd(p, q, h)

def cp.word_inc_exact(+n: Nat, +a: Word(n), h: N.Le(2n+Word.to_nat(n, a), N.D(n, 1n))) ->
  {Word.to_nat(n, Word.inc(n, a)) == 1n+Word.to_nat(n, a) : Nat}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          Empty.absurd({0n == 1n : Nat}, h)
    case 1n+p:
      match a:
        case WCon{False{}, +t}:
          {==}
        case WCon{True{}, +t}:
          +h1 = cp.half_le_odd(1n+Word.to_nat(p, t), N.D(p, 1n), h)
          +ih = cp.word_inc_exact(p, t, h1)
          Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(p, Word.inc(p, t)), 1n+Word.to_nat(p, t), ih)

def cp.u32_inc_exact(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  match a:
    case U32{+w}:
      cp.word_inc_exact(32n, w, N.le_trans(2n+Word.to_nat(32n, w), 1n+U32.to_nat(b), N.D(32n, 1n), Z.lt.of(U32{w}, b, h), Z.u32.lt(b)))

def cp.from_nat_to_nat(+n: Nat, +b: U32, +h: N.Le(n, U32.to_nat(b))) -> {U32.to_nat(U32.from_nat(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +ep = cp.from_nat_to_nat(p, b, N.weaken(p, U32.to_nat(b), h))
      +hl = N.le_rw_l(1n+p, 1n+U32.to_nat(U32.from_nat(p)), U32.to_nat(b),
        Equal.cong(Nat, Nat, z => 1n+z, p, U32.to_nat(U32.from_nat(p)), Equal.sym(Nat, U32.to_nat(U32.from_nat(p)), p, ep)), h)
      Equal.trans(Nat, U32.to_nat(U32.inc(U32.from_nat(p))), 1n+U32.to_nat(U32.from_nat(p)), 1n+p,
        cp.u32_inc_exact(U32.from_nat(p), b, Z.lt.to(U32.from_nat(p), b, hl)),
        Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(U32.from_nat(p)), p, ep))

def cp.word_adc_sub(+n: Nat, +a: Word(n), +b: Word(n), +c: Bool) ->
  {Word.adc(n, a, b, True{}, c) == Word.adc(n, a, Word.not(n, b), False{}, c) : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b c:
        case WCon{False{}, +at} WCon{False{}, +bt} False{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.adc(p, at, bt, True{}, False{}),
            Word.adc(p, at, Word.not(p, bt), False{}, False{}), cp.word_adc_sub(p, at, bt, False{}))
        case WCon{False{}, +at} WCon{False{}, +bt} True{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.adc(p, at, bt, True{}, True{}),
            Word.adc(p, at, Word.not(p, bt), False{}, True{}), cp.word_adc_sub(p, at, bt, True{}))
        case WCon{False{}, +at} WCon{True{}, +bt} False{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.adc(p, at, bt, True{}, False{}),
            Word.adc(p, at, Word.not(p, bt), False{}, False{}), cp.word_adc_sub(p, at, bt, False{}))
        case WCon{False{}, +at} WCon{True{}, +bt} True{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.adc(p, at, bt, True{}, False{}),
            Word.adc(p, at, Word.not(p, bt), False{}, False{}), cp.word_adc_sub(p, at, bt, False{}))
        case WCon{True{}, +at} WCon{False{}, +bt} False{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.adc(p, at, bt, True{}, True{}),
            Word.adc(p, at, Word.not(p, bt), False{}, True{}), cp.word_adc_sub(p, at, bt, True{}))
        case WCon{True{}, +at} WCon{False{}, +bt} True{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.adc(p, at, bt, True{}, True{}),
            Word.adc(p, at, Word.not(p, bt), False{}, True{}), cp.word_adc_sub(p, at, bt, True{}))
        case WCon{True{}, +at} WCon{True{}, +bt} False{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.adc(p, at, bt, True{}, False{}),
            Word.adc(p, at, Word.not(p, bt), False{}, False{}), cp.word_adc_sub(p, at, bt, False{}))
        case WCon{True{}, +at} WCon{True{}, +bt} True{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.adc(p, at, bt, True{}, True{}),
            Word.adc(p, at, Word.not(p, bt), False{}, True{}), cp.word_adc_sub(p, at, bt, True{}))

def cp.word_not_val(+n: Nat, +b: Word(n)) -> {1n+Nat.add(Word.to_nat(n, b), Word.to_nat(n, Word.not(n, b))) == Z.H.W(n) : Nat}:
  match n:
    case 0n:
      match b:
        case WNil{}:
          {==}
    case 1n+p:
      match b:
        case WCon{False{}, +bt}:
          +ih = cp.word_not_val(p, bt)
          +e1 = Equal.trans(Nat, 1n+Nat.add(Nat.double(Word.to_nat(p, bt)), 1n+Nat.double(Word.to_nat(p, Word.not(p, bt)))),
            2n+Nat.add(Nat.double(Word.to_nat(p, bt)), Nat.double(Word.to_nat(p, Word.not(p, bt)))),
            Nat.double(1n+Nat.add(Word.to_nat(p, bt), Word.to_nat(p, Word.not(p, bt)))),
            Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.double(Word.to_nat(p, bt)), 1n+Nat.double(Word.to_nat(p, Word.not(p, bt)))),
              1n+Nat.add(Nat.double(Word.to_nat(p, bt)), Nat.double(Word.to_nat(p, Word.not(p, bt)))),
              N.add_succ_r(Nat.double(Word.to_nat(p, bt)), Nat.double(Word.to_nat(p, Word.not(p, bt))))),
            Equal.cong(Nat, Nat, z => 2n+z, Nat.add(Nat.double(Word.to_nat(p, bt)), Nat.double(Word.to_nat(p, Word.not(p, bt)))),
              Nat.double(Nat.add(Word.to_nat(p, bt), Word.to_nat(p, Word.not(p, bt)))),
              Z.H.dd(Word.to_nat(p, bt), Word.to_nat(p, Word.not(p, bt)))))
          Equal.trans(Nat, 1n+Nat.add(Nat.double(Word.to_nat(p, bt)), 1n+Nat.double(Word.to_nat(p, Word.not(p, bt)))),
            Nat.double(1n+Nat.add(Word.to_nat(p, bt), Word.to_nat(p, Word.not(p, bt)))), Nat.double(Z.H.W(p)), e1,
            Equal.cong(Nat, Nat, z => Nat.double(z), 1n+Nat.add(Word.to_nat(p, bt), Word.to_nat(p, Word.not(p, bt))), Z.H.W(p), ih))
        case WCon{True{}, +bt}:
          +ih = cp.word_not_val(p, bt)
          +e1 = Equal.cong(Nat, Nat, z => 2n+z, Nat.add(Nat.double(Word.to_nat(p, bt)), Nat.double(Word.to_nat(p, Word.not(p, bt)))),
            Nat.double(Nat.add(Word.to_nat(p, bt), Word.to_nat(p, Word.not(p, bt)))),
            Z.H.dd(Word.to_nat(p, bt), Word.to_nat(p, Word.not(p, bt))))
          Equal.trans(Nat, 2n+Nat.add(Nat.double(Word.to_nat(p, bt)), Nat.double(Word.to_nat(p, Word.not(p, bt)))),
            Nat.double(1n+Nat.add(Word.to_nat(p, bt), Word.to_nat(p, Word.not(p, bt)))), Nat.double(Z.H.W(p)), e1,
            Equal.cong(Nat, Nat, z => Nat.double(z), 1n+Nat.add(Word.to_nat(p, bt), Word.to_nat(p, Word.not(p, bt))), Z.H.W(p), ih))

def cp.sub_cout_true(o: Bool, +n: Nat, +S: Nat, +A: Nat, +B: Nat,
  e: {Nat.add(Nat.add(S, N.D(n, Z.H.bn(o))), B) == Nat.add(A, Z.H.W(n)) : Nat},
  hS: N.Le(1n+S, Z.H.W(n)), hB: N.Le(B, A)) -> {Nat.add(S, B) == A : Nat}:
  match o:
    case True{}:
      +e1 = Equal.trans(Nat, Nat.add(Nat.add(S, B), Z.H.W(n)), Nat.add(Nat.add(S, Z.H.W(n)), B), Nat.add(A, Z.H.W(n)),
        Equal.trans(Nat, Nat.add(Nat.add(S, B), Z.H.W(n)), Nat.add(S, Nat.add(B, Z.H.W(n))), Nat.add(Nat.add(S, Z.H.W(n)), B),
          Z.add.assoc(S, B, Z.H.W(n)),
          Equal.trans(Nat, Nat.add(S, Nat.add(B, Z.H.W(n))), Nat.add(S, Nat.add(Z.H.W(n), B)), Nat.add(Nat.add(S, Z.H.W(n)), B),
            Equal.cong(Nat, Nat, z => Nat.add(S, z), Nat.add(B, Z.H.W(n)), Nat.add(Z.H.W(n), B), Z.add.comm(B, Z.H.W(n))),
            Equal.sym(Nat, Nat.add(Nat.add(S, Z.H.W(n)), B), Nat.add(S, Nat.add(Z.H.W(n), B)), Z.add.assoc(S, Z.H.W(n), B)))),
        e)
      cp.nat_add_cancel_r(Nat.add(S, B), A, Z.H.W(n), e1)
    case False{}:
      +ez = Equal.trans(Nat, Nat.add(S, B), Nat.add(Nat.add(S, N.D(n, 0n)), B), Nat.add(A, Z.H.W(n)),
        Equal.cong(Nat, Nat, z => Nat.add(z, B), S, Nat.add(S, N.D(n, 0n)), Z.H.noc.z(n, S)), e)
      +h1 = N.add_mono(1n+S, Z.H.W(n), B, A, hS, hB)
      +h2 = N.le_rw_r(1n+Nat.add(S, B), Nat.add(Z.H.W(n), A), Nat.add(A, Z.H.W(n)), Z.add.comm(Z.H.W(n), A), h1)
      Empty.absurd({Nat.add(S, B) == A : Nat},
        N.not_succ_le(Nat.add(A, Z.H.W(n)), N.le_rw_l(1n+Nat.add(S, B), 1n+Nat.add(A, Z.H.W(n)), Nat.add(A, Z.H.W(n)),
          Equal.cong(Nat, Nat, z => 1n+z, Nat.add(S, B), Nat.add(A, Z.H.W(n)), ez), h2)))

def cp.word_sub_exact(+n: Nat, +aw: Word(n), +bw: Word(n), h: N.Le(Word.to_nat(n, bw), Word.to_nat(n, aw))) ->
  {Nat.add(Word.to_nat(n, Word.adc(n, aw, bw, True{}, True{})), Word.to_nat(n, bw)) == Word.to_nat(n, aw) : Nat}:
  +S = Word.to_nat(n, Word.adc(n, aw, Word.not(n, bw), False{}, True{}))
  +o = Z.H.cout(n, aw, Word.not(n, bw), True{})
  +eadc = Z.H.adc(n, aw, Word.not(n, bw), True{})
  +enot = cp.word_not_val(n, bw)
  +e1 = Equal.trans(Nat, Nat.add(Nat.add(S, N.D(n, Z.H.bn(o))), Word.to_nat(n, bw)),
    Nat.add(1n+Nat.add(Word.to_nat(n, aw), Word.to_nat(n, Word.not(n, bw))), Word.to_nat(n, bw)),
    Nat.add(Word.to_nat(n, aw), Z.H.W(n)),
    Equal.cong(Nat, Nat, z => Nat.add(z, Word.to_nat(n, bw)), Nat.add(S, N.D(n, Z.H.bn(o))),
      1n+Nat.add(Word.to_nat(n, aw), Word.to_nat(n, Word.not(n, bw))), eadc),
    Equal.trans(Nat, 1n+Nat.add(Nat.add(Word.to_nat(n, aw), Word.to_nat(n, Word.not(n, bw))), Word.to_nat(n, bw)),
      Nat.add(Word.to_nat(n, aw), 1n+Nat.add(Word.to_nat(n, bw), Word.to_nat(n, Word.not(n, bw)))),
      Nat.add(Word.to_nat(n, aw), Z.H.W(n)),
      Equal.trans(Nat, 1n+Nat.add(Nat.add(Word.to_nat(n, aw), Word.to_nat(n, Word.not(n, bw))), Word.to_nat(n, bw)),
        1n+Nat.add(Word.to_nat(n, aw), Nat.add(Word.to_nat(n, Word.not(n, bw)), Word.to_nat(n, bw))),
        Nat.add(Word.to_nat(n, aw), 1n+Nat.add(Word.to_nat(n, bw), Word.to_nat(n, Word.not(n, bw)))),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(Word.to_nat(n, aw), Word.to_nat(n, Word.not(n, bw))), Word.to_nat(n, bw)),
          Nat.add(Word.to_nat(n, aw), Nat.add(Word.to_nat(n, Word.not(n, bw)), Word.to_nat(n, bw))),
          Z.add.assoc(Word.to_nat(n, aw), Word.to_nat(n, Word.not(n, bw)), Word.to_nat(n, bw))),
        Equal.trans(Nat, 1n+Nat.add(Word.to_nat(n, aw), Nat.add(Word.to_nat(n, Word.not(n, bw)), Word.to_nat(n, bw))),
          Nat.add(Word.to_nat(n, aw), 1n+Nat.add(Word.to_nat(n, Word.not(n, bw)), Word.to_nat(n, bw))),
          Nat.add(Word.to_nat(n, aw), 1n+Nat.add(Word.to_nat(n, bw), Word.to_nat(n, Word.not(n, bw)))),
          Equal.sym(Nat, Nat.add(Word.to_nat(n, aw), 1n+Nat.add(Word.to_nat(n, Word.not(n, bw)), Word.to_nat(n, bw))),
            1n+Nat.add(Word.to_nat(n, aw), Nat.add(Word.to_nat(n, Word.not(n, bw)), Word.to_nat(n, bw))),
            N.add_succ_r(Word.to_nat(n, aw), Nat.add(Word.to_nat(n, Word.not(n, bw)), Word.to_nat(n, bw)))),
          Equal.cong(Nat, Nat, z => Nat.add(Word.to_nat(n, aw), 1n+z),
            Nat.add(Word.to_nat(n, Word.not(n, bw)), Word.to_nat(n, bw)),
            Nat.add(Word.to_nat(n, bw), Word.to_nat(n, Word.not(n, bw))),
            Z.add.comm(Word.to_nat(n, Word.not(n, bw)), Word.to_nat(n, bw))))),
      Equal.cong(Nat, Nat, z => Nat.add(Word.to_nat(n, aw), z),
        1n+Nat.add(Word.to_nat(n, bw), Word.to_nat(n, Word.not(n, bw))), Z.H.W(n), enot)))
  +hS = N.le_rw_r(1n+S, N.D(n, 1n), Z.H.W(n), Equal.sym(Nat, Z.H.W(n), N.D(n, 1n), Z.w.d(n)),
    Z.word.lt(n, Word.adc(n, aw, Word.not(n, bw), False{}, True{})))
  +eres = cp.sub_cout_true(o, n, S, Word.to_nat(n, aw), Word.to_nat(n, bw), e1, hS, h)
  Equal.trans(Nat, Nat.add(Word.to_nat(n, Word.adc(n, aw, bw, True{}, True{})), Word.to_nat(n, bw)),
    Nat.add(S, Word.to_nat(n, bw)), Word.to_nat(n, aw),
    Equal.cong(Word(n), Nat, z => Nat.add(Word.to_nat(n, z), Word.to_nat(n, bw)),
      Word.adc(n, aw, bw, True{}, True{}), Word.adc(n, aw, Word.not(n, bw), False{}, True{}),
      cp.word_adc_sub(n, aw, bw, True{})), eres)

def cp.u32_sub_exact(+a: U32, +b: U32, h: N.Le(U32.to_nat(b), U32.to_nat(a))) ->
  {Nat.add(U32.to_nat(U32.sub(a, b)), U32.to_nat(b)) == U32.to_nat(a) : Nat}:
  match a b:
    case U32{+aw} U32{+bw}:
      cp.word_sub_exact(32n, aw, bw, h)

def cp.u32_sub_nat(+a: U32, +b: U32, h: N.Le(U32.to_nat(b), U32.to_nat(a))) ->
  {U32.to_nat(U32.sub(a, b)) == Nat.sub(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  +e = cp.u32_sub_exact(a, b, h)
  +e2 = Equal.trans(Nat, Nat.add(U32.to_nat(b), U32.to_nat(U32.sub(a, b))), Nat.add(U32.to_nat(U32.sub(a, b)), U32.to_nat(b)),
    U32.to_nat(a), Z.add.comm(U32.to_nat(b), U32.to_nat(U32.sub(a, b))), e)
  Equal.trans(Nat, U32.to_nat(U32.sub(a, b)), Nat.sub(Nat.add(U32.to_nat(b), U32.to_nat(U32.sub(a, b))), U32.to_nat(b)),
    Nat.sub(U32.to_nat(a), U32.to_nat(b)),
    Equal.sym(Nat, Nat.sub(Nat.add(U32.to_nat(b), U32.to_nat(U32.sub(a, b))), U32.to_nat(b)), U32.to_nat(U32.sub(a, b)),
      cp.nat_add_sub_cancel(U32.to_nat(b), U32.to_nat(U32.sub(a, b)))),
    Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(b)), Nat.add(U32.to_nat(b), U32.to_nat(U32.sub(a, b))), U32.to_nat(a), e2))

def cp.u32_max_of_le(+a: U32, +b: U32, +h: {U32.is_le(a, b) == True{} : Bool}) -> {U32.max(a, b) == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      K.bool.case(U32.is_lt(U32{x}, U32{y}),
        {Bool.pick(U32, U32.is_lt(U32{x}, U32{y}), U32{y}, U32{x}) == U32{y} : U32},
        ht => (%Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), True{}, ht) : {Bool.pick(U32, _, U32{y}, U32{x}) == U32{y} : U32}; {==}),
        hf => (
          %Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), False{}, hf) : {Bool.pick(U32, _, U32{y}, U32{x}) == U32{y} : U32}
          cp.u32_to_nat_inj(U32{x}, U32{y},
            cp.nat_le_antisym(U32.to_nat(U32{x}), U32.to_nat(U32{y}),
              Z.le.of(U32{x}, U32{y}, h), cp.u32_not_lt_le(U32{x}, U32{y}, hf)))))

def cp.u32_max_of_gt(+a: U32, +b: U32, +h: {U32.is_gt(a, b) == True{} : Bool}) -> {U32.max(a, b) == a : U32}:
  match a b:
    case U32{+x} U32{+y}:
      K.bool.case(U32.is_lt(U32{x}, U32{y}),
        {Bool.pick(U32, U32.is_lt(U32{x}, U32{y}), U32{y}, U32{x}) == U32{x} : U32},
        ht => (
          +h1 = Z.lt.of(U32{x}, U32{y}, ht)
          +h2 = cp.u32_gt_to_nat(U32{x}, U32{y}, h)
          Empty.absurd({Bool.pick(U32, U32.is_lt(U32{x}, U32{y}), U32{y}, U32{x}) == U32{x} : U32},
            N.not_succ_le(U32.to_nat(U32{x}), N.le_trans(1n+U32.to_nat(U32{x}), U32.to_nat(U32{y}), U32.to_nat(U32{x}),
              h1, N.weaken(U32.to_nat(U32{y}), U32.to_nat(U32{x}), h2))))),
        hf => (%Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), False{}, hf) : {Bool.pick(U32, _, U32{y}, U32{x}) == U32{x} : U32}; {==}))

def cp.u32_max_zero_l(+a: U32) -> {U32.max(0, a) == a : U32}:
  cp.u32_max_of_le(0, a, Z.le.to(0, a, N.le_zero(U32.to_nat(a))))

def cp.u32_max_zero_r(+a: U32) -> {U32.max(a, 0) == a : U32}:
  K.bool.case(U32.is_gt(a, 0), {U32.max(a, 0) == a : U32},
    ht => cp.u32_max_of_gt(a, 0, ht),
    hf => (
      +ez = cp.u32_to_nat_inj(a, 0, cp.nat_le_zero_eq(U32.to_nat(a), cp.u32_not_gt_le(a, 0, hf)))
      %Equal.sym(U32, a, 0, ez) : {U32.max(_, 0) == _ : U32}
      {==}))

def cp.u32_max_le_l(+a: U32, +b: U32) -> {U32.is_le(a, U32.max(a, b)) == True{} : Bool}:
  K.bool.case(U32.is_gt(a, b), {U32.is_le(a, U32.max(a, b)) == True{} : Bool},
    ht => (%Equal.sym(U32, U32.max(a, b), a, cp.u32_max_of_gt(a, b, ht)) : {U32.is_le(a, _) == True{} : Bool}; cp.u32_le_refl(a)),
    hf => (
      +hle = Z.le.to(a, b, cp.u32_not_gt_le(a, b, hf))
      %Equal.sym(U32, U32.max(a, b), b, cp.u32_max_of_le(a, b, hle)) : {U32.is_le(a, _) == True{} : Bool}
      hle))

def cp.u32_max_le_r(+a: U32, +b: U32) -> {U32.is_le(b, U32.max(a, b)) == True{} : Bool}:
  K.bool.case(U32.is_gt(a, b), {U32.is_le(b, U32.max(a, b)) == True{} : Bool},
    ht => (
      %Equal.sym(U32, U32.max(a, b), a, cp.u32_max_of_gt(a, b, ht)) : {U32.is_le(b, _) == True{} : Bool}
      Z.le.to(b, a, N.weaken(U32.to_nat(b), U32.to_nat(a), cp.u32_gt_to_nat(a, b, ht)))),
    hf => (
      +hle = Z.le.to(a, b, cp.u32_not_gt_le(a, b, hf))
      %Equal.sym(U32, U32.max(a, b), b, cp.u32_max_of_le(a, b, hle)) : {U32.is_le(b, _) == True{} : Bool}
      cp.u32_le_refl(b)))

def cp.u32_max_le_bound(+a: U32, +b: U32, +c: U32, +ha: {U32.is_le(a, c) == True{} : Bool},
  +hb: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_le(U32.max(a, b), c) == True{} : Bool}:
  K.bool.case(U32.is_gt(a, b), {U32.is_le(U32.max(a, b), c) == True{} : Bool},
    ht => (%Equal.sym(U32, U32.max(a, b), a, cp.u32_max_of_gt(a, b, ht)) : {U32.is_le(_, c) == True{} : Bool}; ha),
    hf => (%Equal.sym(U32, U32.max(a, b), b, cp.u32_max_of_le(a, b, Z.le.to(a, b, cp.u32_not_gt_le(a, b, hf)))) : {U32.is_le(_, c) == True{} : Bool}; hb))

def cp.lit_524288() -> {524288 == U32{N.bit(32n, 19n)} : U32}:
  {==}

def cp.val_524288() -> {U32.to_nat(524288) == N.D(19n, 1n) : Nat}:
  %Equal.sym(U32, 524288, U32{N.bit(32n, 19n)}, cp.lit_524288()) : {U32.to_nat(_) == N.D(19n, 1n) : Nat}
  N.bit_val(32n, 19n, Unit{})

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
  +e = Equal.trans(Nat, Word.to_nat(32n, w13), Word.to_nat(31n, w12), Word.to_nat(19n, w), Z.pad.val(31n, w12),
       Equal.trans(Nat, Word.to_nat(31n, w12), Word.to_nat(30n, w11), Word.to_nat(19n, w), Z.pad.val(30n, w11),
       Equal.trans(Nat, Word.to_nat(30n, w11), Word.to_nat(29n, w10), Word.to_nat(19n, w), Z.pad.val(29n, w10),
       Equal.trans(Nat, Word.to_nat(29n, w10), Word.to_nat(28n, w9), Word.to_nat(19n, w), Z.pad.val(28n, w9),
       Equal.trans(Nat, Word.to_nat(28n, w9), Word.to_nat(27n, w8), Word.to_nat(19n, w), Z.pad.val(27n, w8),
       Equal.trans(Nat, Word.to_nat(27n, w8), Word.to_nat(26n, w7), Word.to_nat(19n, w), Z.pad.val(26n, w7),
       Equal.trans(Nat, Word.to_nat(26n, w7), Word.to_nat(25n, w6), Word.to_nat(19n, w), Z.pad.val(25n, w6),
       Equal.trans(Nat, Word.to_nat(25n, w6), Word.to_nat(24n, w5), Word.to_nat(19n, w), Z.pad.val(24n, w5),
       Equal.trans(Nat, Word.to_nat(24n, w5), Word.to_nat(23n, w4), Word.to_nat(19n, w), Z.pad.val(23n, w4),
       Equal.trans(Nat, Word.to_nat(23n, w4), Word.to_nat(22n, w3), Word.to_nat(19n, w), Z.pad.val(22n, w3),
       Equal.trans(Nat, Word.to_nat(22n, w3), Word.to_nat(21n, w2), Word.to_nat(19n, w), Z.pad.val(21n, w2),
       Equal.trans(Nat, Word.to_nat(21n, w2), Word.to_nat(20n, w1), Word.to_nat(19n, w), Z.pad.val(20n, w1),
       Z.pad.val(19n, w)))))))))))))
  N.le_rw_l(1n+Word.to_nat(19n, w), 1n+Word.to_nat(32n, w13), N.D(19n, 1n),
    Equal.cong(Nat, Nat, z => 1n+z, Word.to_nat(19n, w), Word.to_nat(32n, w13), Equal.sym(Nat, Word.to_nat(32n, w13), Word.to_nat(19n, w), e)),
    Z.word.lt(19n, w))

def cp.u32_shrn_13_lt(+h: U32) -> {U32.is_lt(U32.shrn(h, 13n), 524288) == True{} : Bool}:
  match h:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, +w}}}}}}}}}}}}}}:
      +hl = cp.u32_shrn_13_lt_w(w)
      +h2 = N.le_rw_r(1n+U32.to_nat(U32.shrn(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, w}}}}}}}}}}}}}}, 13n)),
        N.D(19n, 1n), U32.to_nat(524288), Equal.sym(Nat, U32.to_nat(524288), N.D(19n, 1n), cp.val_524288()), hl)
      Z.lt.to(U32.shrn(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, w}}}}}}}}}}}}}}, 13n), 524288, h2)

def cp.lt_inc_le(+a: U32, +b: U32, +h1: {U32.is_lt(a, U32.inc(b)) == True{} : Bool},
  +h2: {U32.is_lt(b, U32.inc(b)) == True{} : Bool}) -> {U32.is_le(a, b) == True{} : Bool}:
  +hl = Z.lt.of(a, U32.inc(b), h1)
  +ei = cp.u32_inc_exact(b, U32.inc(b), h2)
  Z.le.to(a, b, N.le_rw_r(1n+U32.to_nat(a), U32.to_nat(U32.inc(b)), 1n+U32.to_nat(b), ei, hl))

def cp.u32_shrn_13_le_max(+h: U32) -> {U32.is_le(U32.shrn(h, 13n), 524287) == True{} : Bool}:
  cp.lt_inc_le(U32.shrn(h, 13n), 524287, cp.u32_shrn_13_lt(h), {==})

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
  +esub = Hs.mask.sub_bit(h, b, ehb)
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

def cp.or_pick_512(b: Bool) -> {U32.or(Bool.pick(U32, b, 512, 0), 512) == 512 : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cp.and_512_pick(b: Bool) -> {Bool.pick(U32, b, 512, 0) == U32.and(512, Bool.pick(U32, b, 512, 0)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cp.and_pick_512(b: Bool, a: Bool) ->
  {U32.and(Bool.pick(U32, b, 512, 0), Bool.pick(U32, a, 512, 0)) == Bool.pick(U32, Bool.and(a, b), 512, 0) : U32}:
  match b a:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def cp.data_of_val(+ha: U32, +hb: U32, +qn: U32) ->
  {U32.and(U32.and(hb, U32.or(ha, U32.sub(0, Bool.to_u32(U32.is_eq(qn, 0))))), 512) ==
    Bool.pick(U32, (U32.is_eq(qn, 0) || U32.is_ne(U32.and(ha, 512), 0)) && U32.is_ne(U32.and(hb, 512), 0), 512, 0) : U32}:
  +ea = cp.u32_and_512_pick(ha)
  +eb = cp.u32_and_512_pick(hb)
  K.bool.case(U32.is_eq(qn, 0),
    {U32.and(U32.and(hb, U32.or(ha, U32.sub(0, Bool.to_u32(U32.is_eq(qn, 0))))), 512) ==
      Bool.pick(U32, (U32.is_eq(qn, 0) || U32.is_ne(U32.and(ha, 512), 0)) && U32.is_ne(U32.and(hb, 512), 0), 512, 0) : U32},
    hq => (
      %Equal.sym(Bool, U32.is_eq(qn, 0), True{}, hq) :
        {U32.and(U32.and(hb, U32.or(ha, U32.sub(0, Bool.to_u32(_)))), 512) ==
         Bool.pick(U32, (_ || U32.is_ne(U32.and(ha, 512), 0)) && U32.is_ne(U32.and(hb, 512), 0), 512, 0) : U32}
      +e1 = Equal.trans(U32, U32.and(U32.and(hb, U32.or(ha, 4294967295)), 512),
        U32.and(hb, U32.and(U32.or(ha, 4294967295), 512)), U32.and(hb, 512),
        Hs.mask.and_and(hb, U32.or(ha, 4294967295), 512),
        Equal.cong(U32, U32, z => U32.and(hb, z), U32.and(U32.or(ha, 4294967295), 512), 512,
          Equal.trans(U32, U32.and(U32.or(ha, 4294967295), 512), U32.or(U32.and(ha, 512), 512), 512,
            Hs.mask.and_or(ha, 4294967295, 512),
            (%Equal.sym(U32, U32.and(ha, 512), Bool.pick(U32, U32.is_ne(U32.and(ha, 512), 0), 512, 0), ea) : {U32.or(_, 512) == 512 : U32};
             cp.or_pick_512(U32.is_ne(U32.and(ha, 512), 0))))))
      Equal.trans(U32, U32.and(U32.and(hb, U32.or(ha, 4294967295)), 512), U32.and(hb, 512),
        Bool.pick(U32, U32.is_ne(U32.and(hb, 512), 0), 512, 0), e1, eb)),
    hq => (
      %Equal.sym(Bool, U32.is_eq(qn, 0), False{}, hq) :
        {U32.and(U32.and(hb, U32.or(ha, U32.sub(0, Bool.to_u32(_)))), 512) ==
         Bool.pick(U32, (_ || U32.is_ne(U32.and(ha, 512), 0)) && U32.is_ne(U32.and(hb, 512), 0), 512, 0) : U32}
      %Equal.sym(U32, U32.or(ha, 0), ha, Hs.mask.or_zero(ha)) :
        {U32.and(U32.and(hb, _), 512) == Bool.pick(U32, U32.is_ne(U32.and(ha, 512), 0) && U32.is_ne(U32.and(hb, 512), 0), 512, 0) : U32}
      +e1 = Equal.trans(U32, U32.and(U32.and(hb, ha), 512), U32.and(hb, U32.and(ha, 512)),
        U32.and(U32.and(hb, 512), U32.and(ha, 512)),
        Hs.mask.and_and(hb, ha, 512),
        Equal.trans(U32, U32.and(hb, U32.and(ha, 512)), U32.and(hb, U32.and(512, U32.and(ha, 512))),
          U32.and(U32.and(hb, 512), U32.and(ha, 512)),
          Equal.cong(U32, U32, z => U32.and(hb, z), U32.and(ha, 512), U32.and(512, U32.and(ha, 512)),
            (%Equal.sym(U32, U32.and(ha, 512), Bool.pick(U32, U32.is_ne(U32.and(ha, 512), 0), 512, 0), ea) : {_ == U32.and(512, _) : U32};
             cp.and_512_pick(U32.is_ne(U32.and(ha, 512), 0)))),
          Equal.sym(U32, U32.and(U32.and(hb, 512), U32.and(ha, 512)), U32.and(hb, U32.and(512, U32.and(ha, 512))),
            Hs.mask.and_and(hb, 512, U32.and(ha, 512)))))
      %Equal.sym(U32, U32.and(U32.and(hb, ha), 512), U32.and(U32.and(hb, 512), U32.and(ha, 512)), e1) :
        {_ == Bool.pick(U32, U32.is_ne(U32.and(ha, 512), 0) && U32.is_ne(U32.and(hb, 512), 0), 512, 0) : U32}
      %Equal.sym(U32, U32.and(hb, 512), Bool.pick(U32, U32.is_ne(U32.and(hb, 512), 0), 512, 0), eb) :
        {U32.and(_, U32.and(ha, 512)) == Bool.pick(U32, U32.is_ne(U32.and(ha, 512), 0) && U32.is_ne(U32.and(hb, 512), 0), 512, 0) : U32}
      %Equal.sym(U32, U32.and(ha, 512), Bool.pick(U32, U32.is_ne(U32.and(ha, 512), 0), 512, 0), ea) :
        {U32.and(Bool.pick(U32, U32.is_ne(U32.and(hb, 512), 0), 512, 0), _) == Bool.pick(U32, U32.is_ne(U32.and(ha, 512), 0) && U32.is_ne(U32.and(hb, 512), 0), 512, 0) : U32}
      cp.and_pick_512(U32.is_ne(U32.and(hb, 512), 0), U32.is_ne(U32.and(ha, 512), 0))))

# =============================================================================
# Section 2: Canon, Subst, Vals-preservation, Compact Values, and View Helpers
# =============================================================================

# Pure Canon / Subst lemmas for Var and compact values
# ----------------------------------------------------

def cp.canon_subst_var_lt(+i: Nat, +es: List<&2, Bk.Term>, +d: Nat, +h: {Nat.is_lt(i, d) == True{} : Bool}) ->
  {C.Canon.term(El.Term.subst(Bk.Term.Var{i}, es, d), d) == Bk.Term.Var{i} : Bk.Term}:
  match d:
    case 0n:
      K.bool.ff({C.Canon.term(El.Term.subst(Bk.Term.Var{i}, es, 0n), 0n) == Bk.Term.Var{i} : Bk.Term},
        Equal.trans(Bool, False{}, Nat.is_lt(i, 0n), True{}, Equal.sym(Bool, Nat.is_lt(i, 0n), False{}, cp.nat_lt_0_f(i)), h))
    case 1n+p:
      %Equal.sym(Bool, Nat.is_lt(i, 1n+p), True{}, h) :
        {C.Canon.term(El.Term.lift.at(_, i, El.Term.shift(El.Env.sub(es, Nat.sub(i, 1n+p)), 1n+p, 0n)), 1n+p) == Bk.Term.Var{i} : Bk.Term}
      %Equal.sym(Bool, Nat.is_lt(i, 1n+p), True{}, h) :
        {Bk.Term.Var{C.Canon.var(_, i, 1n+p)} == Bk.Term.Var{i} : Bk.Term}
      {==}

def cp.canon_subst_var_local(+i: Nat, +es: List<&2, Bk.Term>, +d: Nat, +hle: {Nat.is_le(d, i) == True{} : Bool},
  +hc: {C.Canon.is(El.Env.sub(es, Nat.sub(i, d))) == True{} : Bool}) ->
  {C.Canon.term(El.Term.subst(Bk.Term.Var{i}, es, d), d) == El.Term.shift(El.Env.sub(es, Nat.sub(i, d)), d, 0n) : Bk.Term}:
  +e = cp.nat_sub_add(d, i, N.toLe(d, i, hle))
  %e : {C.Canon.term(El.Term.lift(es, d, _), d) == El.Term.shift(El.Env.sub(es, Nat.sub(i, d)), d, 0n) : Bk.Term}
  C.canon.lift(es, d, Nat.sub(i, d), hc)

def cp.env_sub_past(es: List<&2, Bk.Term>, j: Nat, +h: {Nat.is_le(List.length(&2, Bk.Term, es), j) == True{} : Bool}) ->
  {El.Env.sub(es, j) == Bk.Term.Var{Nat.sub(j, List.length(&2, Bk.Term, es))} : Bk.Term}:
  match es j:
    case Nil{} _:
      Equal.cong(Nat, Bk.Term, z => Bk.Term.Var{z}, j, Nat.sub(j, 0n), Equal.sym(Nat, Nat.sub(j, 0n), j, cp.nat_sub_zero(j)))
    case Con{hd, _} 0n:
      K.bool.ff({hd == Bk.Term.Var{0n} : Bk.Term}, h)
    case Con{_, rest} 1n+k:
      cp.env_sub_past(rest, k, h)

def cp.canon_var_zero(k: Nat) -> {C.Canon.term(Bk.Term.Var{k}, 0n) == Bk.Term.Var{0n} : Bk.Term}:
  match k:
    case 0n:
      {==}
    case 1n+_:
      {==}

def cp.canon_subst_var_poison(+i: Nat, +es: List<&2, Bk.Term>, +d: Nat, +hle: {Nat.is_le(d, i) == True{} : Bool},
  +hp: {Nat.is_le(List.length(&2, Bk.Term, es), Nat.sub(i, d)) == True{} : Bool}) ->
  {C.Canon.term(El.Term.subst(Bk.Term.Var{i}, es, d), d) == Bk.Term.Var{d} : Bk.Term}:
  match d:
    case 0n:
      +esub = cp.env_sub_past(es, Nat.sub(i, 0n), hp)
      %cp.nat_sub_zero(i) : {C.Canon.term(El.Env.sub(es, _), 0n) == Bk.Term.Var{0n} : Bk.Term}
      %Equal.sym(Bk.Term, El.Env.sub(es, Nat.sub(i, 0n)), Bk.Term.Var{Nat.sub(Nat.sub(i, 0n), List.length(&2, Bk.Term, es))}, esub) :
        {C.Canon.term(_, 0n) == Bk.Term.Var{0n} : Bk.Term}
      cp.canon_var_zero(Nat.sub(Nat.sub(i, 0n), List.length(&2, Bk.Term, es)))
    case 1n+p:
      +esub = cp.env_sub_past(es, Nat.sub(i, 1n+p), hp)
      +hnlt = cp.nat_lt_false_of_le(i, 1n+p, hle)
      %Equal.sym(Bool, Nat.is_lt(i, 1n+p), False{}, hnlt) :
        {C.Canon.term(El.Term.lift.at(_, i, El.Term.shift(El.Env.sub(es, Nat.sub(i, 1n+p)), 1n+p, 0n)), 1n+p) == Bk.Term.Var{1n+p} : Bk.Term}
      %Equal.sym(Bk.Term, El.Env.sub(es, Nat.sub(i, 1n+p)), Bk.Term.Var{Nat.sub(Nat.sub(i, 1n+p), List.length(&2, Bk.Term, es))}, esub) :
        {C.Canon.term(El.Term.shift(_, 1n+p, 0n), 1n+p) == Bk.Term.Var{1n+p} : Bk.Term}
      +k = Nat.sub(Nat.sub(i, 1n+p), List.length(&2, Bk.Term, es))
      +e0 = cp.nat_lt_0_f(k)
      %Equal.sym(Bool, Nat.is_lt(k, 0n), False{}, e0) :
        {C.Canon.term(Bk.Term.Var{El.Term.shift.at(_, k, 1n+p)}, 1n+p) == Bk.Term.Var{1n+p} : Bk.Term}
      +hnlt2 = cp.nat_lt_false_of_le(Nat.add(k, 1n+p), 1n+p, cp.fromT(Nat.is_le(1n+p, Nat.add(k, 1n+p)), N.le_add_l(k, 1n+p)))
      %Equal.sym(Bool, Nat.is_lt(Nat.add(k, 1n+p), 1n+p), False{}, hnlt2) :
        {Bk.Term.Var{C.Canon.var(_, Nat.add(k, 1n+p), 1n+p)} == Bk.Term.Var{1n+p} : Bk.Term}
      {==}

def cp.canon_word(n: Nat, +v: U32, +d: Nat) -> {C.Canon.term(Hp.V.word(n, v), d) == Hp.V.word(n, v) : Bk.Term}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +ih = cp.canon_word(p, U32.shrn(v, 1n), d)
      K.bool.case(U32.is_ne(U32.and(v, 1), 0),
        {C.Canon.term(Hp.V.word(1n+p, v), d) == Hp.V.word(1n+p, v) : Bk.Term},
        ht => (
          %Equal.sym(Bool, U32.is_ne(U32.and(v, 1), 0), True{}, ht) :
            {C.Canon.term(Pg.Program.ctor(Pg.Program.name.wcon(), [Pg.Program.bit(_), Hp.V.word(p, U32.shrn(v, 1n))]), d) ==
             Pg.Program.ctor(Pg.Program.name.wcon(), [Pg.Program.bit(_), Hp.V.word(p, U32.shrn(v, 1n))]) : Bk.Term}
          Equal.cong(Bk.Term, Bk.Term, z => Pg.Program.ctor(Pg.Program.name.wcon(), [Pg.Program.bit(True{}), z]),
            C.Canon.term(Hp.V.word(p, U32.shrn(v, 1n)), d), Hp.V.word(p, U32.shrn(v, 1n)), ih)),
        hf => (
          %Equal.sym(Bool, U32.is_ne(U32.and(v, 1), 0), False{}, hf) :
            {C.Canon.term(Pg.Program.ctor(Pg.Program.name.wcon(), [Pg.Program.bit(_), Hp.V.word(p, U32.shrn(v, 1n))]), d) ==
             Pg.Program.ctor(Pg.Program.name.wcon(), [Pg.Program.bit(_), Hp.V.word(p, U32.shrn(v, 1n))]) : Bk.Term}
          Equal.cong(Bk.Term, Bk.Term, z => Pg.Program.ctor(Pg.Program.name.wcon(), [Pg.Program.bit(False{}), z]),
            C.Canon.term(Hp.V.word(p, U32.shrn(v, 1n)), d), Hp.V.word(p, U32.shrn(v, 1n)), ih)))

def cp.canon_u32(+v: U32, +d: Nat) -> {C.Canon.term(Hp.V.u32(v), d) == Hp.V.u32(v) : Bk.Term}:
  Equal.cong(Bk.Term, Bk.Term, z => Pg.Program.ctor(Mc.Img.name.u32(), [z]),
    C.Canon.term(Hp.V.word(32n, v), d), Hp.V.word(32n, v), cp.canon_word(32n, v, d))

def cp.canon_nat(n: Nat, +d: Nat) -> {C.Canon.term(Hp.V.nat(n), d) == Hp.V.nat(n) : Bk.Term}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Bk.Term, Bk.Term, z => Pg.Program.ctor(Mc.Img.name.succ(), [z]),
        C.Canon.term(Hp.V.nat(p), d), Hp.V.nat(p), cp.canon_nat(p, d))

def cp.is_data_con(+h: Bk.Term, +tl: Bk.Term) ->
  {El.Term.is_data(Hp.V.con(h, tl)) == Bool.and(El.Term.is_data(h), El.Term.is_data(tl)) : Bool}:
  Equal.cong(Bool, Bool, z => Bool.and(El.Term.is_data(h), z), Bool.and(El.Term.is_data(tl), True{}), El.Term.is_data(tl),
    cp.and_r_true(El.Term.is_data(tl)))

# Preservation of Term.is_data and Eval.vals under Term.subst (for T.con VALUE)
# -----------------------------------------------------------------------------

def cp.is_data_subst(t: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat,
  +h: {El.Term.is_data(t) == True{} : Bool}) -> {El.Term.is_data(El.Term.subst(t, es, d)) == True{} : Bool}:
  match t:
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Tup{q, +a, +b}:
      match q:
        case Bk.Quan.Q0{}:
          cp.is_data_subst(b, es, d, K.bool.and_r(True{}, El.Term.is_data(b), h))
        case Bk.Quan.Q1{}:
          K.bool.and_i(El.Term.is_data(El.Term.subst(a, es, d)), El.Term.is_data(El.Term.subst(b, es, d)),
            cp.is_data_subst(a, es, d, K.bool.and_l(El.Term.is_data(a), El.Term.is_data(b), h)),
            cp.is_data_subst(b, es, d, K.bool.and_r(El.Term.is_data(a), El.Term.is_data(b), h)))
        case Bk.Quan.Q2{}:
          K.bool.and_i(El.Term.is_data(El.Term.subst(a, es, d)), El.Term.is_data(El.Term.subst(b, es, d)),
            cp.is_data_subst(a, es, d, K.bool.and_l(El.Term.is_data(a), El.Term.is_data(b), h)),
            cp.is_data_subst(b, es, d, K.bool.and_r(El.Term.is_data(a), El.Term.is_data(b), h)))
    case Bk.Term.Var{_}:
      K.bool.ff({El.Term.is_data(El.Term.subst(t, es, d)) == True{} : Bool}, h)
    case Bk.Term.Ref{_}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.Ann{_, _}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.Typ{_}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.Min{_, _}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.All{_, _, _}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.Lam{_, _}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.App{_, _, _}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.Prj{_}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.Enu{_}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.Efq{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff({False{} == True{} : Bool}, h)

def cp.SubstRel(+es: List<&2, Bk.Term>, +d: Nat, +x: Bk.Term, +y: Bk.Term) -> Bool:
  C.Term.is_eq(y, x) || C.Term.is_eq(y, El.Term.subst(x, es, d))

def cp.EnvRel(+es: List<&2, Bk.Term>, +d: Nat, e1: List<&2, Bk.Term>, e2: List<&2, Bk.Term>) -> Bool:
  match e1 e2:
    case Nil{} Nil{}:
      True{}
    case Con{x, r1} Con{y, r2}:
      cp.SubstRel(es, d, x, y) && cp.EnvRel(es, d, r1, r2)
    case _ _:
      False{}

def cp.ArgsRel(+es: List<&2, Bk.Term>, +d: Nat, xs1: List<&2, El.Arg>, xs2: List<&2, El.Arg>) -> Bool:
  match xs1 xs2:
    case Nil{} Nil{}:
      True{}
    case Con{El.Arg{q1, x}, r1} Con{El.Arg{q2, y}, r2}:
      C.Quan.is_eq(q1, q2) && cp.SubstRel(es, d, x, y) && cp.ArgsRel(es, d, r1, r2)
    case _ _:
      False{}

def cp.quan_eq_ok(p: Bk.Quan, q: Bk.Quan, +h: {C.Quan.is_eq(p, q) == True{} : Bool}) -> {p == q : Bk.Quan}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      K.bool.ff({Bk.Quan.Q0{} == Bk.Quan.Q1{} : Bk.Quan}, h)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      K.bool.ff({Bk.Quan.Q0{} == Bk.Quan.Q2{} : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.bool.ff({Bk.Quan.Q1{} == Bk.Quan.Q0{} : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      K.bool.ff({Bk.Quan.Q1{} == Bk.Quan.Q2{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.bool.ff({Bk.Quan.Q2{} == Bk.Quan.Q0{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      K.bool.ff({Bk.Quan.Q2{} == Bk.Quan.Q1{} : Bk.Quan}, h)

def cp.quan_eq_refl(p: Bk.Quan) -> {C.Quan.is_eq(p, p) == True{} : Bool}:
  match p:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def cp.subst_rel_is_data(+es: List<&2, Bk.Term>, +d: Nat, +x: Bk.Term, +y: Bk.Term,
  +hr: {cp.SubstRel(es, d, x, y) == True{} : Bool}, +hd: {El.Term.is_data(x) == True{} : Bool}) ->
  {El.Term.is_data(y) == True{} : Bool}:
  cp.or_elim(C.Term.is_eq(y, x), C.Term.is_eq(y, El.Term.subst(x, es, d)), {El.Term.is_data(y) == True{} : Bool}, hr,
    h1 => (%Equal.sym(Bk.Term, y, x, C.term.is_eq_ok(y, x, h1)) : {El.Term.is_data(_) == True{} : Bool}; hd),
    h2 => (%Equal.sym(Bk.Term, y, El.Term.subst(x, es, d), C.term.is_eq_ok(y, El.Term.subst(x, es, d), h2)) : {El.Term.is_data(_) == True{} : Bool};
      cp.is_data_subst(x, es, d, hd)))

def cp.subst_rel_binds(+es: List<&2, Bk.Term>, +d: Nat, p: Bk.Quan, +q: Bk.Quan, +x: Bk.Term, +y: Bk.Term,
  +hr: {cp.SubstRel(es, d, x, y) == True{} : Bool}, +hb: {El.Quan.binds(p, q, x) == True{} : Bool}) ->
  {El.Quan.binds(p, q, y) == True{} : Bool}:
  match p:
    case Bk.Quan.Q0{}:
      hb
    case Bk.Quan.Q1{}:
      hb
    case Bk.Quan.Q2{}:
      +h1 = K.bool.and_l(El.Quan.lives_as(Bk.Quan.Q2{}, q), El.Term.is_data(x), hb)
      +h2 = K.bool.and_r(El.Quan.lives_as(Bk.Quan.Q2{}, q), El.Term.is_data(x), hb)
      K.bool.and_i(El.Quan.lives_as(Bk.Quan.Q2{}, q), El.Term.is_data(y), h1, cp.subst_rel_is_data(es, d, x, y, hr, h2))

def cp.subst_rel_tup(+es: List<&2, Bk.Term>, +d: Nat, +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +y: Bk.Term,
  +hr: {cp.SubstRel(es, d, Bk.Term.Tup{r, a, b}, y) == True{} : Bool}) ->
  &a2:Bk.Term -> &b2:Bk.Term ->
    {y == Bk.Term.Tup{r, a2, b2} : Bk.Term} &
    ({cp.SubstRel(es, d, a, a2) == True{} : Bool} & {cp.SubstRel(es, d, b, b2) == True{} : Bool}):
  cp.or_elim(C.Term.is_eq(y, Bk.Term.Tup{r, a, b}), C.Term.is_eq(y, El.Term.subst(Bk.Term.Tup{r, a, b}, es, d)),
    &a2:Bk.Term -> &b2:Bk.Term ->
      {y == Bk.Term.Tup{r, a2, b2} : Bk.Term} &
      ({cp.SubstRel(es, d, a, a2) == True{} : Bool} & {cp.SubstRel(es, d, b, b2) == True{} : Bool}), hr,
    h1 => (a, (b, (C.term.is_eq_ok(y, Bk.Term.Tup{r, a, b}, h1),
      (K.bool.or_l(C.Term.is_eq(a, a), C.Term.is_eq(a, El.Term.subst(a, es, d)), C.term.is_eq_refl(a)),
       K.bool.or_l(C.Term.is_eq(b, b), C.Term.is_eq(b, El.Term.subst(b, es, d)), C.term.is_eq_refl(b)))))),
    h2 => (El.Term.subst(a, es, d), (El.Term.subst(b, es, d),
      (C.term.is_eq_ok(y, Bk.Term.Tup{r, El.Term.subst(a, es, d), El.Term.subst(b, es, d)}, h2),
       (K.bool.or_r(C.Term.is_eq(El.Term.subst(a, es, d), a), C.Term.is_eq(El.Term.subst(a, es, d), El.Term.subst(a, es, d)), C.term.is_eq_refl(El.Term.subst(a, es, d))),
        K.bool.or_r(C.Term.is_eq(El.Term.subst(b, es, d), b), C.Term.is_eq(El.Term.subst(b, es, d), El.Term.subst(b, es, d)), C.term.is_eq_refl(El.Term.subst(b, es, d))))))))

def cp.subst_rel_lab(+es: List<&2, Bk.Term>, +d: Nat, +j: List<&2, Word(8n)>, +y: Bk.Term,
  +hr: {cp.SubstRel(es, d, Bk.Term.Lab{j}, y) == True{} : Bool}) -> {y == Bk.Term.Lab{j} : Bk.Term}:
  cp.or_elim(C.Term.is_eq(y, Bk.Term.Lab{j}), C.Term.is_eq(y, Bk.Term.Lab{j}), {y == Bk.Term.Lab{j} : Bk.Term}, hr,
    h1 => C.term.is_eq_ok(y, Bk.Term.Lab{j}, h1),
    h2 => C.term.is_eq_ok(y, Bk.Term.Lab{j}, h2))

def cp.env_rel_sub(+es: List<&2, Bk.Term>, +d: Nat, e1: List<&2, Bk.Term>, e2: List<&2, Bk.Term>, +v: Nat,
  +he: {cp.EnvRel(es, d, e1, e2) == True{} : Bool}) ->
  {cp.SubstRel(es, d, El.Env.sub(e1, v), El.Env.sub(e2, v)) == True{} : Bool}:
  match e1 e2 v:
    case Nil{} Nil{} _:
      K.bool.or_l(C.Term.is_eq(Bk.Term.Var{v}, Bk.Term.Var{v}), C.Term.is_eq(Bk.Term.Var{v}, El.Term.subst(Bk.Term.Var{v}, es, d)),
        C.term.is_eq_refl(Bk.Term.Var{v}))
    case Con{+x, +r1} Con{+y, +r2} 0n:
      K.bool.and_l(cp.SubstRel(es, d, x, y), cp.EnvRel(es, d, r1, r2), he)
    case Con{+x, +r1} Con{+y, +r2} 1n+k:
      cp.env_rel_sub(es, d, r1, r2, k, K.bool.and_r(cp.SubstRel(es, d, x, y), cp.EnvRel(es, d, r1, r2), he))
    case Nil{} Con{+y, +r2} _:
      K.bool.ff({cp.SubstRel(es, d, El.Env.sub(Nil{}, v), El.Env.sub(Con{y, r2}, v)) == True{} : Bool}, he)
    case Con{+x, +r1} Nil{} _:
      K.bool.ff({cp.SubstRel(es, d, El.Env.sub(Con{x, r1}, v), El.Env.sub(Nil{}, v)) == True{} : Bool}, he)

def cp.walk_if_waits_b(b: Bool, r: Maybe<Maybe<Bk.Term>>, +h: {El.Eval.waits(El.Eval.walk.if(b, r)) == True{} : Bool}) ->
  {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def cp.walk_if_waits_r(b: Bool, r: Maybe<Maybe<Bk.Term>>, +h: {El.Eval.waits(El.Eval.walk.if(b, r)) == True{} : Bool}) ->
  {El.Eval.waits(r) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      K.bool.ff({El.Eval.waits(r) == True{} : Bool}, h)

def cp.walk_app_waits_b(nd: Bool, r: Maybe<Maybe<Bk.Term>>, u: Bk.Term,
  +h: {El.Eval.waits(El.Eval.walk.app(nd, r, u)) == True{} : Bool}) -> {nd == True{} : Bool}:
  match nd:
    case True{}:
      {==}
    case False{}:
      h

def cp.walk_app_waits_r(nd: Bool, r: Maybe<Maybe<Bk.Term>>, u: Bk.Term,
  +h: {El.Eval.waits(El.Eval.walk.app(nd, r, u)) == True{} : Bool}) -> {El.Eval.waits(r) == True{} : Bool}:
  match nd:
    case True{}:
      h
    case False{}:
      K.bool.ff({El.Eval.waits(r) == True{} : Bool}, h)

def cp.walk_leaf_waits_b(nd: Bool, xs: List<&2, El.Arg>, u: Bk.Term,
  +h: {El.Eval.waits(El.Eval.walk.leaf(nd, xs, u)) == True{} : Bool}) -> {nd == True{} : Bool}:
  match nd xs:
    case True{} Nil{}:
      {==}
    case True{} Con{_, _}:
      K.bool.ff({True{} == True{} : Bool}, h)
    case False{} _:
      h

def cp.walk_leaf_waits_nil(nd: Bool, xs: List<&2, El.Arg>, u: Bk.Term,
  +h: {El.Eval.waits(El.Eval.walk.leaf(nd, xs, u)) == True{} : Bool}) -> {xs == Nil{} : List<&2, El.Arg>}:
  match nd xs:
    case True{} Nil{}:
      {==}
    case True{} Con{a, r}:
      K.bool.ff({Con{a, r} == Nil{} : List<&2, El.Arg>}, h)
    case False{} _:
      K.bool.ff({xs == Nil{} : List<&2, El.Arg>}, h)

def cp.args_rel_nil(+es: List<&2, Bk.Term>, +d: Nat, xs2: List<&2, El.Arg>,
  +h: {cp.ArgsRel(es, d, Nil{}, xs2) == True{} : Bool}) -> {xs2 == Nil{} : List<&2, El.Arg>}:
  match xs2:
    case Nil{}:
      {==}
    case Con{_, _}:
      K.bool.ff({xs2 == Nil{} : List<&2, El.Arg>}, h)

def cp.walk_waits_tup(+h: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat,
  +e1: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +q1: Bk.Quan, +q2: Bk.Quan, +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +y: Bk.Term, +r1: List<&2, El.Arg>, +r2: List<&2, El.Arg>,
  +he: {cp.EnvRel(es, d, e1, e2) == True{} : Bool},
  +hq: {q1 == q2 : Bk.Quan},
  +hr: {cp.ArgsRel(es, d, r1, r2) == True{} : Bool},
  +hl1: {El.Quan.live(q1) == True{} : Bool},
  +hw1: {El.Eval.waits(El.Eval.walk(h, e1, Con{El.Arg{El.Quan.fld(r, q1), a}, Con{El.Arg{q1, b}, r1}})) == True{} : Bool},
  yt: &a2:Bk.Term -> &b2:Bk.Term ->
    {y == Bk.Term.Tup{r, a2, b2} : Bk.Term} &
    ({cp.SubstRel(es, d, a, a2) == True{} : Bool} & {cp.SubstRel(es, d, b, b2) == True{} : Bool}),
  rec: @+xs1: List<&2, El.Arg> -> @+xs2: List<&2, El.Arg> ->
    @+hx: {cp.ArgsRel(es, d, xs1, xs2) == True{} : Bool} ->
    @+hw: {El.Eval.waits(El.Eval.walk(h, e1, xs1)) == True{} : Bool} ->
    {El.Eval.waits(El.Eval.walk(h, e2, xs2)) == True{} : Bool}) ->
  {El.Eval.waits(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}:
  match yt:
    case Tuple{+a2, Tuple{+b2, Tuple{ey, Tuple{ha2, hb2}}}}:
      %Equal.sym(Bk.Term, y, Bk.Term.Tup{r, a2, b2}, ey) :
        {El.Eval.waits(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, _}, r2})) == True{} : Bool}
      %Equal.sym(Bool, El.Quan.live(q2), True{}, (%hq : {El.Quan.live(_) == True{} : Bool}; hl1)) :
        {El.Eval.waits(El.Eval.walk.if(_, El.Eval.walk(h, e2, Con{El.Arg{El.Quan.fld(r, q2), a2}, Con{El.Arg{q2, b2}, r2}}))) == True{} : Bool}
      +hx2 = K.bool.and_i(C.Quan.is_eq(El.Quan.fld(r, q1), El.Quan.fld(r, q2)) && cp.SubstRel(es, d, a, a2),
        cp.ArgsRel(es, d, Con{El.Arg{q1, b}, r1}, Con{El.Arg{q2, b2}, r2}),
        K.bool.and_i(C.Quan.is_eq(El.Quan.fld(r, q1), El.Quan.fld(r, q2)), cp.SubstRel(es, d, a, a2),
          (%hq : {C.Quan.is_eq(El.Quan.fld(r, q1), El.Quan.fld(r, _)) == True{} : Bool}; cp.quan_eq_refl(El.Quan.fld(r, q1))), ha2),
        K.bool.and_i(C.Quan.is_eq(q1, q2) && cp.SubstRel(es, d, b, b2), cp.ArgsRel(es, d, r1, r2),
          K.bool.and_i(C.Quan.is_eq(q1, q2), cp.SubstRel(es, d, b, b2), (%hq : {C.Quan.is_eq(q1, _) == True{} : Bool}; cp.quan_eq_refl(q1)), hb2), hr))
      rec(Con{El.Arg{El.Quan.fld(r, q1), a}, Con{El.Arg{q1, b}, r1}}, Con{El.Arg{El.Quan.fld(r, q2), a2}, Con{El.Arg{q2, b2}, r2}}, hx2, hw1)

def cp.walk_waits_app(a: Bk.Term, +q: Bk.Quan, +f: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat,
  +e1: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +ys1: List<&2, El.Arg>, +ys2: List<&2, El.Arg>,
  +he: {cp.EnvRel(es, d, e1, e2) == True{} : Bool},
  +hx: {cp.ArgsRel(es, d, ys1, ys2) == True{} : Bool},
  +hw: {El.Eval.waits(El.Eval.walk(Bk.Term.App{q, f, a}, e1, ys1)) == True{} : Bool},
  rec: @+xs1: List<&2, El.Arg> -> @+xs2: List<&2, El.Arg> ->
    @+hxa: {cp.ArgsRel(es, d, xs1, xs2) == True{} : Bool} ->
    @+hwa: {El.Eval.waits(El.Eval.walk(f, e1, xs1)) == True{} : Bool} ->
    {El.Eval.waits(El.Eval.walk(f, e2, xs2)) == True{} : Bool}) ->
  {El.Eval.waits(El.Eval.walk(Bk.Term.App{q, f, a}, e2, ys2)) == True{} : Bool}:
  match a:
    case Bk.Term.Var{+v}:
      +hnd = cp.walk_app_waits_b(El.Term.takes(El.Term.head(f)), El.Eval.walk(f, e1, Con{El.Arg{q, El.Env.sub(e1, v)}, ys1}),
        El.Term.spine(ys1, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e1, 0n)), hw)
      +hw1 = cp.walk_app_waits_r(El.Term.takes(El.Term.head(f)), El.Eval.walk(f, e1, Con{El.Arg{q, El.Env.sub(e1, v)}, ys1}),
        El.Term.spine(ys1, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e1, 0n)), hw)
      %Equal.sym(Bool, El.Term.takes(El.Term.head(f)), True{}, hnd) :
        {El.Eval.waits(El.Eval.walk.app(_, El.Eval.walk(f, e2, Con{El.Arg{q, El.Env.sub(e2, v)}, ys2}),
          El.Term.spine(ys2, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e2, 0n)))) == True{} : Bool}
      +hx2 = K.bool.and_i(C.Quan.is_eq(q, q) && cp.SubstRel(es, d, El.Env.sub(e1, v), El.Env.sub(e2, v)),
        cp.ArgsRel(es, d, ys1, ys2),
        K.bool.and_i(C.Quan.is_eq(q, q), cp.SubstRel(es, d, El.Env.sub(e1, v), El.Env.sub(e2, v)),
          cp.quan_eq_refl(q), cp.env_rel_sub(es, d, e1, e2, v, he)), hx)
      rec(Con{El.Arg{q, El.Env.sub(e1, v)}, ys1}, Con{El.Arg{q, El.Env.sub(e2, v)}, ys2}, hx2, hw1)
    case Bk.Term.Ref{_}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Ann{_, _}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Typ{_}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Min{_, _}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.All{_, _, _}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Lam{_, _}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.App{_, _, _}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Tup{_, _, _}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Prj{_}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Enu{_}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Lab{_}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Efq{}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Rfl{}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff({False{} == True{} : Bool}, hw)

def cp.walk_waits_prj(x: Bk.Term, +h: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat,
  +e1: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +q1: Bk.Quan, +q2: Bk.Quan, +y: Bk.Term,
  +r1: List<&2, El.Arg>, +r2: List<&2, El.Arg>,
  +he: {cp.EnvRel(es, d, e1, e2) == True{} : Bool},
  +hx: {cp.ArgsRel(es, d, Con{El.Arg{q1, x}, r1}, Con{El.Arg{q2, y}, r2}) == True{} : Bool},
  +hw: {El.Eval.waits(El.Eval.walk(Bk.Term.Prj{h}, e1, Con{El.Arg{q1, x}, r1})) == True{} : Bool},
  rec: @+xs1: List<&2, El.Arg> -> @+xs2: List<&2, El.Arg> ->
    @+hxa: {cp.ArgsRel(es, d, xs1, xs2) == True{} : Bool} ->
    @+hwa: {El.Eval.waits(El.Eval.walk(h, e1, xs1)) == True{} : Bool} ->
    {El.Eval.waits(El.Eval.walk(h, e2, xs2)) == True{} : Bool}) ->
  {El.Eval.waits(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}:
  match x:
    case Bk.Term.Tup{+r, +a, +b}:
      +hq = cp.quan_eq_ok(q1, q2, K.bool.and_l(C.Quan.is_eq(q1, q2), cp.SubstRel(es, d, Bk.Term.Tup{r, a, b}, y),
        K.bool.and_l(C.Quan.is_eq(q1, q2) && cp.SubstRel(es, d, Bk.Term.Tup{r, a, b}, y), cp.ArgsRel(es, d, r1, r2), hx)))
      +hxy = K.bool.and_r(C.Quan.is_eq(q1, q2), cp.SubstRel(es, d, Bk.Term.Tup{r, a, b}, y),
        K.bool.and_l(C.Quan.is_eq(q1, q2) && cp.SubstRel(es, d, Bk.Term.Tup{r, a, b}, y), cp.ArgsRel(es, d, r1, r2), hx))
      +hr = K.bool.and_r(C.Quan.is_eq(q1, q2) && cp.SubstRel(es, d, Bk.Term.Tup{r, a, b}, y), cp.ArgsRel(es, d, r1, r2), hx)
      +hl1 = cp.walk_if_waits_b(El.Quan.live(q1), El.Eval.walk(h, e1, Con{El.Arg{El.Quan.fld(r, q1), a}, Con{El.Arg{q1, b}, r1}}), hw)
      +hw1 = cp.walk_if_waits_r(El.Quan.live(q1), El.Eval.walk(h, e1, Con{El.Arg{El.Quan.fld(r, q1), a}, Con{El.Arg{q1, b}, r1}}), hw)
      cp.walk_waits_tup(h, es, d, e1, e2, q1, q2, r, a, b, y, r1, r2, he, hq, hr, hl1, hw1, cp.subst_rel_tup(es, d, r, a, b, y, hxy), rec)
    case Bk.Term.Var{_}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Ref{_}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Ann{_, _}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Typ{_}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Min{_, _}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.All{_, _, _}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Lam{_, _}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.App{_, _, _}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Prj{_}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Enu{_}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Lab{_}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Efq{}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Rfl{}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)

def cp.walk_waits_mat(x: Bk.Term, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat,
  +e1: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +q1: Bk.Quan, +q2: Bk.Quan, +y: Bk.Term,
  +r1: List<&2, El.Arg>, +r2: List<&2, El.Arg>,
  +he: {cp.EnvRel(es, d, e1, e2) == True{} : Bool},
  +hx: {cp.ArgsRel(es, d, Con{El.Arg{q1, x}, r1}, Con{El.Arg{q2, y}, r2}) == True{} : Bool},
  +hw: {El.Eval.waits(El.Eval.walk(Bk.Term.Mat{k, h, m}, e1, Con{El.Arg{q1, x}, r1})) == True{} : Bool},
  rech: @+xs1: List<&2, El.Arg> -> @+xs2: List<&2, El.Arg> ->
    @+hxa: {cp.ArgsRel(es, d, xs1, xs2) == True{} : Bool} ->
    @+hwa: {El.Eval.waits(El.Eval.walk(h, e1, xs1)) == True{} : Bool} ->
    {El.Eval.waits(El.Eval.walk(h, e2, xs2)) == True{} : Bool},
  recm: @+xs1: List<&2, El.Arg> -> @+xs2: List<&2, El.Arg> ->
    @+hxa: {cp.ArgsRel(es, d, xs1, xs2) == True{} : Bool} ->
    @+hwa: {El.Eval.waits(El.Eval.walk(m, e1, xs1)) == True{} : Bool} ->
    {El.Eval.waits(El.Eval.walk(m, e2, xs2)) == True{} : Bool}) ->
  {El.Eval.waits(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}:
  match x:
    case Bk.Term.Lab{+j}:
      +hq = cp.quan_eq_ok(q1, q2, K.bool.and_l(C.Quan.is_eq(q1, q2), cp.SubstRel(es, d, Bk.Term.Lab{j}, y),
        K.bool.and_l(C.Quan.is_eq(q1, q2) && cp.SubstRel(es, d, Bk.Term.Lab{j}, y), cp.ArgsRel(es, d, r1, r2), hx)))
      +hxy = K.bool.and_r(C.Quan.is_eq(q1, q2), cp.SubstRel(es, d, Bk.Term.Lab{j}, y),
        K.bool.and_l(C.Quan.is_eq(q1, q2) && cp.SubstRel(es, d, Bk.Term.Lab{j}, y), cp.ArgsRel(es, d, r1, r2), hx))
      +hr = K.bool.and_r(C.Quan.is_eq(q1, q2) && cp.SubstRel(es, d, Bk.Term.Lab{j}, y), cp.ArgsRel(es, d, r1, r2), hx)
      +ey = cp.subst_rel_lab(es, d, j, y, hxy)
      +hl1 = cp.walk_if_waits_b(El.Quan.live(q1),
        El.Eval.walk.pick(Sd.Name.is_eq(j, k), El.Eval.walk(h, e1, r1), El.Eval.walk(m, e1, Con{El.Arg{q1, Bk.Term.Lab{j}}, r1})), hw)
      +hw1 = cp.walk_if_waits_r(El.Quan.live(q1),
        El.Eval.walk.pick(Sd.Name.is_eq(j, k), El.Eval.walk(h, e1, r1), El.Eval.walk(m, e1, Con{El.Arg{q1, Bk.Term.Lab{j}}, r1})), hw)
      %Equal.sym(Bk.Term, y, Bk.Term.Lab{j}, ey) :
        {El.Eval.waits(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, _}, r2})) == True{} : Bool}
      %Equal.sym(Bool, El.Quan.live(q2), True{}, (%hq : {El.Quan.live(_) == True{} : Bool}; hl1)) :
        {El.Eval.waits(El.Eval.walk.if(_, El.Eval.walk.pick(Sd.Name.is_eq(j, k), El.Eval.walk(h, e2, r2), El.Eval.walk(m, e2, Con{El.Arg{q2, Bk.Term.Lab{j}}, r2})))) == True{} : Bool}
      K.bool.case(Sd.Name.is_eq(j, k),
        {El.Eval.waits(El.Eval.walk.pick(Sd.Name.is_eq(j, k), El.Eval.walk(h, e2, r2), El.Eval.walk(m, e2, Con{El.Arg{q2, Bk.Term.Lab{j}}, r2}))) == True{} : Bool},
        ht => (
          %Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, ht) :
            {El.Eval.waits(El.Eval.walk.pick(_, El.Eval.walk(h, e2, r2), El.Eval.walk(m, e2, Con{El.Arg{q2, Bk.Term.Lab{j}}, r2}))) == True{} : Bool}
          +hw2 = {(%ht : {El.Eval.waits(El.Eval.walk.pick(_, El.Eval.walk(h, e1, r1), El.Eval.walk(m, e1, Con{El.Arg{q1, Bk.Term.Lab{j}}, r1}))) == True{} : Bool}; hw1) :
            {El.Eval.waits(El.Eval.walk(h, e1, r1)) == True{} : Bool}}
          rech(r1, r2, hr, hw2)),
        hf => (
          %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, hf) :
            {El.Eval.waits(El.Eval.walk.pick(_, El.Eval.walk(h, e2, r2), El.Eval.walk(m, e2, Con{El.Arg{q2, Bk.Term.Lab{j}}, r2}))) == True{} : Bool}
          +hw2 = {(%hf : {El.Eval.waits(El.Eval.walk.pick(_, El.Eval.walk(h, e1, r1), El.Eval.walk(m, e1, Con{El.Arg{q1, Bk.Term.Lab{j}}, r1}))) == True{} : Bool}; hw1) :
            {El.Eval.waits(El.Eval.walk(m, e1, Con{El.Arg{q1, Bk.Term.Lab{j}}, r1})) == True{} : Bool}}
          recm(Con{El.Arg{q1, Bk.Term.Lab{j}}, r1}, Con{El.Arg{q2, Bk.Term.Lab{j}}, r2},
            (%ey : {cp.ArgsRel(es, d, Con{El.Arg{q1, Bk.Term.Lab{j}}, r1}, Con{El.Arg{q2, _}, r2}) == True{} : Bool}; hx), hw2)))
    case Bk.Term.Var{_}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Ref{_}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Ann{_, _}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Typ{_}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Min{_, _}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.All{_, _, _}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Lam{_, _}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.App{_, _, _}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Tup{_, _, _}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Prj{_}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Enu{_}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Efq{}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Rfl{}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hw)

def cp.walk_waits_rel(ct: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat,
  +e1: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, xs1: List<&2, El.Arg>, xs2: List<&2, El.Arg>,
  +he: {cp.EnvRel(es, d, e1, e2) == True{} : Bool},
  +hx: {cp.ArgsRel(es, d, xs1, xs2) == True{} : Bool},
  +hw: {El.Eval.waits(El.Eval.walk(ct, e1, xs1)) == True{} : Bool}) ->
  {El.Eval.waits(El.Eval.walk(ct, e2, xs2)) == True{} : Bool}:
  match ct xs1 xs2:
    case Bk.Term.App{+q, +f, +a} +ys1 +ys2:
      cp.walk_waits_app(a, q, f, es, d, e1, e2, ys1, ys2, he, hx, hw,
        xs1a => xs2a => hxa => hwa => cp.walk_waits_rel(f, es, d, e1, e2, xs1a, xs2a, he, hxa, hwa))
    case +u Nil{} Con{El.Arg{+q2, +y}, +r2}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(u, e2, Con{El.Arg{q2, y}, r2})) == True{} : Bool}, hx)
    case +u Con{El.Arg{_, _}, _} Nil{}:
      K.bool.ff({El.Eval.waits(El.Eval.walk(u, e2, Nil{})) == True{} : Bool}, hx)
    case Bk.Term.Lam{_, _} Nil{} Nil{}:
      {==}
    case Bk.Term.Prj{_} Nil{} Nil{}:
      {==}
    case Bk.Term.Mat{_, _, _} Nil{} Nil{}:
      {==}
    case Bk.Term.Efq{} Nil{} Nil{}:
      {==}
    case Bk.Term.Lam{+p, +f} Con{El.Arg{+q1, +x}, +r1} Con{El.Arg{+q2, +y}, +r2}:
      +hq = cp.quan_eq_ok(q1, q2, K.bool.and_l(C.Quan.is_eq(q1, q2), cp.SubstRel(es, d, x, y),
        K.bool.and_l(C.Quan.is_eq(q1, q2) && cp.SubstRel(es, d, x, y), cp.ArgsRel(es, d, r1, r2), hx)))
      +hxy = K.bool.and_r(C.Quan.is_eq(q1, q2), cp.SubstRel(es, d, x, y),
        K.bool.and_l(C.Quan.is_eq(q1, q2) && cp.SubstRel(es, d, x, y), cp.ArgsRel(es, d, r1, r2), hx))
      +hr = K.bool.and_r(C.Quan.is_eq(q1, q2) && cp.SubstRel(es, d, x, y), cp.ArgsRel(es, d, r1, r2), hx)
      +hb1 = cp.walk_if_waits_b(El.Quan.binds(p, q1, x), El.Eval.walk(f, Con{x, e1}, r1), hw)
      +hw1 = cp.walk_if_waits_r(El.Quan.binds(p, q1, x), El.Eval.walk(f, Con{x, e1}, r1), hw)
      +hb2 = cp.subst_rel_binds(es, d, p, q2, x, y, hxy, (%hq : {El.Quan.binds(p, _, x) == True{} : Bool}; hb1))
      %Equal.sym(Bool, El.Quan.binds(p, q2, y), True{}, hb2) :
        {El.Eval.waits(El.Eval.walk.if(_, El.Eval.walk(f, Con{y, e2}, r2))) == True{} : Bool}
      cp.walk_waits_rel(f, es, d, Con{x, e1}, Con{y, e2}, r1, r2,
        K.bool.and_i(cp.SubstRel(es, d, x, y), cp.EnvRel(es, d, e1, e2), hxy, he), hr, hw1)
    case Bk.Term.Prj{+h} Con{El.Arg{+q1, +x}, +r1} Con{El.Arg{+q2, +y}, +r2}:
      cp.walk_waits_prj(x, h, es, d, e1, e2, q1, q2, y, r1, r2, he, hx, hw,
        xs1a => xs2a => hxa => hwa => cp.walk_waits_rel(h, es, d, e1, e2, xs1a, xs2a, he, hxa, hwa))
    case Bk.Term.Mat{+k, +h, +m} Con{El.Arg{+q1, +x}, +r1} Con{El.Arg{+q2, +y}, +r2}:
      cp.walk_waits_mat(x, k, h, m, es, d, e1, e2, q1, q2, y, r1, r2, he, hx, hw,
        xs1a => xs2a => hxa => hwa => cp.walk_waits_rel(h, es, d, e1, e2, xs1a, xs2a, he, hxa, hwa),
        xs1a => xs2a => hxa => hwa => cp.walk_waits_rel(m, es, d, e1, e2, xs1a, xs2a, he, hxa, hwa))
    case Bk.Term.Efq{} Con{_, _} Con{_, _}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Var{_} _ _:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Ref{_} _ _:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Ann{_, _} _ _:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Let{_, _, _} _ _:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Typ{_} _ _:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Min{_, _} _ _:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.All{_, _, _} _ _:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Sig{_, _, _} _ _:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Tup{_, _, _} _ _:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Enu{_} _ _:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Lab{_} _ _:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Eql{_, _, _} _ _:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Rfl{} _ _:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Rwt{_, _, _} _ _:
      K.bool.ff({False{} == True{} : Bool}, hw)

def cp.term_head_subst(+ds: List<&2, Bk.Def>, t: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat,
  +h: {El.Eval.vals(ds, t, True{}) == True{} : Bool}) ->
  {El.Term.head(El.Term.subst(t, es, d)) == El.Term.head(t) : Bk.Term}:
  match t:
    case Bk.Term.App{q, +f, +x}:
      cp.term_head_subst(ds, f, es, d, K.bool.and_l(El.Eval.vals(ds, f, True{}), Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}), h))
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Var{_}:
      K.bool.ff({El.Term.head(El.Term.subst(t, es, d)) == El.Term.head(t) : Bk.Term}, h)
    case Bk.Term.Tup{_, _, _}:
      K.bool.ff({El.Term.head(El.Term.subst(t, es, d)) == El.Term.head(t) : Bk.Term}, h)
    case Bk.Term.Ann{_, _}:
      K.bool.ff({El.Term.head(El.Term.subst(t, es, d)) == El.Term.head(t) : Bk.Term}, h)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff({El.Term.head(El.Term.subst(t, es, d)) == El.Term.head(t) : Bk.Term}, h)
    case Bk.Term.Typ{_}:
      K.bool.ff({El.Term.head(El.Term.subst(t, es, d)) == El.Term.head(t) : Bk.Term}, h)
    case Bk.Term.Min{_, _}:
      K.bool.ff({El.Term.head(El.Term.subst(t, es, d)) == El.Term.head(t) : Bk.Term}, h)
    case Bk.Term.All{_, _, _}:
      K.bool.ff({El.Term.head(El.Term.subst(t, es, d)) == El.Term.head(t) : Bk.Term}, h)
    case Bk.Term.Lam{_, _}:
      K.bool.ff({El.Term.head(El.Term.subst(t, es, d)) == El.Term.head(t) : Bk.Term}, h)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff({El.Term.head(El.Term.subst(t, es, d)) == El.Term.head(t) : Bk.Term}, h)
    case Bk.Term.Prj{_}:
      K.bool.ff({El.Term.head(El.Term.subst(t, es, d)) == El.Term.head(t) : Bk.Term}, h)
    case Bk.Term.Enu{_}:
      K.bool.ff({El.Term.head(El.Term.subst(t, es, d)) == El.Term.head(t) : Bk.Term}, h)
    case Bk.Term.Lab{_}:
      K.bool.ff({El.Term.head(El.Term.subst(t, es, d)) == El.Term.head(t) : Bk.Term}, h)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff({El.Term.head(El.Term.subst(t, es, d)) == El.Term.head(t) : Bk.Term}, h)
    case Bk.Term.Efq{}:
      K.bool.ff({El.Term.head(El.Term.subst(t, es, d)) == El.Term.head(t) : Bk.Term}, h)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff({El.Term.head(El.Term.subst(t, es, d)) == El.Term.head(t) : Bk.Term}, h)
    case Bk.Term.Rfl{}:
      K.bool.ff({El.Term.head(El.Term.subst(t, es, d)) == El.Term.head(t) : Bk.Term}, h)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff({El.Term.head(El.Term.subst(t, es, d)) == El.Term.head(t) : Bk.Term}, h)

def cp.term_args_subst(+ds: List<&2, Bk.Def>, t: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat,
  +acc1: List<&2, El.Arg>, +acc2: List<&2, El.Arg>,
  +ha: {cp.ArgsRel(es, d, acc1, acc2) == True{} : Bool},
  +h: {El.Eval.vals(ds, t, True{}) == True{} : Bool}) ->
  {cp.ArgsRel(es, d, El.Term.args(t, acc1), El.Term.args(El.Term.subst(t, es, d), acc2)) == True{} : Bool}:
  match t:
    case Bk.Term.App{+q, +f, +x}:
      +hf = K.bool.and_l(El.Eval.vals(ds, f, True{}), Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}), h)
      +hrel = K.bool.and_i(C.Quan.is_eq(q, q) && cp.SubstRel(es, d, x, El.Term.subst(x, es, d)),
        cp.ArgsRel(es, d, acc1, acc2),
        K.bool.and_i(C.Quan.is_eq(q, q), cp.SubstRel(es, d, x, El.Term.subst(x, es, d)),
          cp.quan_eq_refl(q),
          K.bool.or_r(C.Term.is_eq(El.Term.subst(x, es, d), x), C.Term.is_eq(El.Term.subst(x, es, d), El.Term.subst(x, es, d)),
            C.term.is_eq_refl(El.Term.subst(x, es, d)))), ha)
      cp.term_args_subst(ds, f, es, d, Con{El.Arg{q, x}, acc1}, Con{El.Arg{q, El.Term.subst(x, es, d)}, acc2}, hrel, hf)
    case Bk.Term.Ref{_}:
      ha
    case Bk.Term.Var{_}:
      K.bool.ff({cp.ArgsRel(es, d, El.Term.args(t, acc1), El.Term.args(El.Term.subst(t, es, d), acc2)) == True{} : Bool}, h)
    case Bk.Term.Tup{_, _, _}:
      K.bool.ff({cp.ArgsRel(es, d, El.Term.args(t, acc1), El.Term.args(El.Term.subst(t, es, d), acc2)) == True{} : Bool}, h)
    case Bk.Term.Ann{_, _}:
      K.bool.ff({cp.ArgsRel(es, d, El.Term.args(t, acc1), El.Term.args(El.Term.subst(t, es, d), acc2)) == True{} : Bool}, h)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff({cp.ArgsRel(es, d, El.Term.args(t, acc1), El.Term.args(El.Term.subst(t, es, d), acc2)) == True{} : Bool}, h)
    case Bk.Term.Typ{_}:
      K.bool.ff({cp.ArgsRel(es, d, El.Term.args(t, acc1), El.Term.args(El.Term.subst(t, es, d), acc2)) == True{} : Bool}, h)
    case Bk.Term.Min{_, _}:
      K.bool.ff({cp.ArgsRel(es, d, El.Term.args(t, acc1), El.Term.args(El.Term.subst(t, es, d), acc2)) == True{} : Bool}, h)
    case Bk.Term.All{_, _, _}:
      K.bool.ff({cp.ArgsRel(es, d, El.Term.args(t, acc1), El.Term.args(El.Term.subst(t, es, d), acc2)) == True{} : Bool}, h)
    case Bk.Term.Lam{_, _}:
      K.bool.ff({cp.ArgsRel(es, d, El.Term.args(t, acc1), El.Term.args(El.Term.subst(t, es, d), acc2)) == True{} : Bool}, h)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff({cp.ArgsRel(es, d, El.Term.args(t, acc1), El.Term.args(El.Term.subst(t, es, d), acc2)) == True{} : Bool}, h)
    case Bk.Term.Prj{_}:
      K.bool.ff({cp.ArgsRel(es, d, El.Term.args(t, acc1), El.Term.args(El.Term.subst(t, es, d), acc2)) == True{} : Bool}, h)
    case Bk.Term.Enu{_}:
      K.bool.ff({cp.ArgsRel(es, d, El.Term.args(t, acc1), El.Term.args(El.Term.subst(t, es, d), acc2)) == True{} : Bool}, h)
    case Bk.Term.Lab{_}:
      K.bool.ff({cp.ArgsRel(es, d, El.Term.args(t, acc1), El.Term.args(El.Term.subst(t, es, d), acc2)) == True{} : Bool}, h)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff({cp.ArgsRel(es, d, El.Term.args(t, acc1), El.Term.args(El.Term.subst(t, es, d), acc2)) == True{} : Bool}, h)
    case Bk.Term.Efq{}:
      K.bool.ff({cp.ArgsRel(es, d, El.Term.args(t, acc1), El.Term.args(El.Term.subst(t, es, d), acc2)) == True{} : Bool}, h)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff({cp.ArgsRel(es, d, El.Term.args(t, acc1), El.Term.args(El.Term.subst(t, es, d), acc2)) == True{} : Bool}, h)
    case Bk.Term.Rfl{}:
      K.bool.ff({cp.ArgsRel(es, d, El.Term.args(t, acc1), El.Term.args(El.Term.subst(t, es, d), acc2)) == True{} : Bool}, h)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff({cp.ArgsRel(es, d, El.Term.args(t, acc1), El.Term.args(El.Term.subst(t, es, d), acc2)) == True{} : Bool}, h)

def cp.callwalk_def_waits(md: Maybe<Bk.Def>, +es: List<&2, Bk.Term>, +d: Nat, +xs1: List<&2, El.Arg>, +xs2: List<&2, El.Arg>,
  +hx: {cp.ArgsRel(es, d, xs1, xs2) == True{} : Bool},
  +hw: {El.Eval.waits(El.Eval.callWalk.def(md, xs1)) == True{} : Bool}) ->
  {El.Eval.waits(El.Eval.callWalk.def(md, xs2)) == True{} : Bool}:
  match md:
    case None{}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Some{Bk.Def{_, _, v, _}}:
      cp.walk_waits_rel(v, es, d, Nil{}, Nil{}, xs1, xs2, {==}, hx, hw)

def cp.callwalk_head_waits(+ds: List<&2, Bk.Def>, hd: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat,
  +xs1: List<&2, El.Arg>, +xs2: List<&2, El.Arg>,
  +hx: {cp.ArgsRel(es, d, xs1, xs2) == True{} : Bool},
  +hw: {El.Eval.waits(El.Eval.callWalk.head(ds, hd, xs1)) == True{} : Bool}) ->
  {El.Eval.waits(El.Eval.callWalk.head(ds, hd, xs2)) == True{} : Bool}:
  match hd:
    case Bk.Term.Ref{k}:
      cp.callwalk_def_waits(El.Book.get(ds, k), es, d, xs1, xs2, hx, hw)
    case Bk.Term.Var{_}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Ann{_, _}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Typ{_}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Min{_, _}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.All{_, _, _}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Lam{_, _}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.App{_, _, _}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Tup{_, _, _}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Prj{_}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Enu{_}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Lab{_}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Efq{}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Rfl{}:
      K.bool.ff({False{} == True{} : Bool}, hw)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff({False{} == True{} : Bool}, hw)

def cp.vals_other_false(as_args: Bool, +h: {El.Eval.vals.other(as_args, False{}) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match as_args:
    case True{}:
      h
    case False{}:
      h

def cp.vals_subst(+ds: List<&2, Bk.Def>, t: Bk.Term, as_args: Bool, +es: List<&2, Bk.Term>, +d: Nat,
  +h: {El.Eval.vals(ds, t, as_args) == True{} : Bool}) ->
  {El.Eval.vals(ds, El.Term.subst(t, es, d), as_args) == True{} : Bool}:
  match t as_args:
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, +b} False{}:
      cp.vals_subst(ds, b, False{}, es, d, K.bool.and_r(True{}, El.Eval.vals(ds, b, False{}), h))
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b} False{}:
      K.bool.and_i(El.Eval.vals(ds, El.Term.subst(a, es, d), False{}), El.Eval.vals(ds, El.Term.subst(b, es, d), False{}),
        cp.vals_subst(ds, a, False{}, es, d, K.bool.and_l(El.Eval.vals(ds, a, False{}), El.Eval.vals(ds, b, False{}), h)),
        cp.vals_subst(ds, b, False{}, es, d, K.bool.and_r(El.Eval.vals(ds, a, False{}), El.Eval.vals(ds, b, False{}), h)))
    case Bk.Term.Tup{Bk.Quan.Q2{}, +a, +b} False{}:
      K.bool.and_i(El.Eval.vals(ds, El.Term.subst(a, es, d), False{}), El.Eval.vals(ds, El.Term.subst(b, es, d), False{}),
        cp.vals_subst(ds, a, False{}, es, d, K.bool.and_l(El.Eval.vals(ds, a, False{}), El.Eval.vals(ds, b, False{}), h)),
        cp.vals_subst(ds, b, False{}, es, d, K.bool.and_r(El.Eval.vals(ds, a, False{}), El.Eval.vals(ds, b, False{}), h)))
    case Bk.Term.Tup{_, _, _} True{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.App{Bk.Quan.Q0{}, +f, _} True{}:
      K.bool.and_i(El.Eval.vals(ds, El.Term.subst(f, es, d), True{}), True{},
        cp.vals_subst(ds, f, True{}, es, d, K.bool.and_l(El.Eval.vals(ds, f, True{}), True{}, h)), {==})
    case Bk.Term.App{Bk.Quan.Q1{}, +f, +x} True{}:
      K.bool.and_i(El.Eval.vals(ds, El.Term.subst(f, es, d), True{}), El.Eval.vals(ds, El.Term.subst(x, es, d), False{}),
        cp.vals_subst(ds, f, True{}, es, d, K.bool.and_l(El.Eval.vals(ds, f, True{}), El.Eval.vals(ds, x, False{}), h)),
        cp.vals_subst(ds, x, False{}, es, d, K.bool.and_r(El.Eval.vals(ds, f, True{}), El.Eval.vals(ds, x, False{}), h)))
    case Bk.Term.App{Bk.Quan.Q2{}, +f, +x} True{}:
      K.bool.and_i(El.Eval.vals(ds, El.Term.subst(f, es, d), True{}), El.Eval.vals(ds, El.Term.subst(x, es, d), False{}),
        cp.vals_subst(ds, f, True{}, es, d, K.bool.and_l(El.Eval.vals(ds, f, True{}), El.Eval.vals(ds, x, False{}), h)),
        cp.vals_subst(ds, x, False{}, es, d, K.bool.and_r(El.Eval.vals(ds, f, True{}), El.Eval.vals(ds, x, False{}), h)))
    case Bk.Term.App{Bk.Quan.Q0{}, +f, +x} False{}:
      +ht = K.bool.and_l(El.Eval.vals(ds, f, True{}) && True{},
        El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{Bk.Quan.Q0{}, f, x})), h)
      +hw = K.bool.and_r(El.Eval.vals(ds, f, True{}) && True{},
        El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{Bk.Quan.Q0{}, f, x})), h)
      +ht2 = K.bool.and_i(El.Eval.vals(ds, El.Term.subst(f, es, d), True{}), True{},
        cp.vals_subst(ds, f, True{}, es, d, K.bool.and_l(El.Eval.vals(ds, f, True{}), True{}, ht)), {==})
      +eh = cp.term_head_subst(ds, Bk.Term.App{Bk.Quan.Q0{}, f, x}, es, d, ht)
      +ea = cp.term_args_subst(ds, Bk.Term.App{Bk.Quan.Q0{}, f, x}, es, d, Nil{}, Nil{}, {==}, ht)
      +hw2 = {(%Equal.sym(Bk.Term, El.Term.head(El.Term.subst(Bk.Term.App{Bk.Quan.Q0{}, f, x}, es, d)), El.Term.head(Bk.Term.App{Bk.Quan.Q0{}, f, x}), eh) :
        {El.Eval.waits(El.Eval.callWalk.head(ds, _, El.Term.args(El.Term.subst(Bk.Term.App{Bk.Quan.Q0{}, f, x}, es, d), Nil{}))) == True{} : Bool};
        cp.callwalk_head_waits(ds, El.Term.head(Bk.Term.App{Bk.Quan.Q0{}, f, x}), es, d,
          El.Term.args(Bk.Term.App{Bk.Quan.Q0{}, f, x}, Nil{}), El.Term.args(El.Term.subst(Bk.Term.App{Bk.Quan.Q0{}, f, x}, es, d), Nil{}), ea, hw)) :
        {El.Eval.waits(El.Eval.callWalk(ds, El.Term.subst(Bk.Term.App{Bk.Quan.Q0{}, f, x}, es, d))) == True{} : Bool}}
      K.bool.and_i(El.Eval.vals(ds, El.Term.subst(f, es, d), True{}) && True{},
        El.Eval.waits(El.Eval.callWalk(ds, El.Term.subst(Bk.Term.App{Bk.Quan.Q0{}, f, x}, es, d))), ht2, hw2)
    case Bk.Term.App{Bk.Quan.Q1{}, +f, +x} False{}:
      +ht = K.bool.and_l(El.Eval.vals(ds, f, True{}) && El.Eval.vals(ds, x, False{}),
        El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x})), h)
      +hw = K.bool.and_r(El.Eval.vals(ds, f, True{}) && El.Eval.vals(ds, x, False{}),
        El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x})), h)
      +ht2 = K.bool.and_i(El.Eval.vals(ds, El.Term.subst(f, es, d), True{}), El.Eval.vals(ds, El.Term.subst(x, es, d), False{}),
        cp.vals_subst(ds, f, True{}, es, d, K.bool.and_l(El.Eval.vals(ds, f, True{}), El.Eval.vals(ds, x, False{}), ht)),
        cp.vals_subst(ds, x, False{}, es, d, K.bool.and_r(El.Eval.vals(ds, f, True{}), El.Eval.vals(ds, x, False{}), ht)))
      +eh = cp.term_head_subst(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x}, es, d, ht)
      +ea = cp.term_args_subst(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x}, es, d, Nil{}, Nil{}, {==}, ht)
      +hw2 = {(%Equal.sym(Bk.Term, El.Term.head(El.Term.subst(Bk.Term.App{Bk.Quan.Q1{}, f, x}, es, d)), El.Term.head(Bk.Term.App{Bk.Quan.Q1{}, f, x}), eh) :
        {El.Eval.waits(El.Eval.callWalk.head(ds, _, El.Term.args(El.Term.subst(Bk.Term.App{Bk.Quan.Q1{}, f, x}, es, d), Nil{}))) == True{} : Bool};
        cp.callwalk_head_waits(ds, El.Term.head(Bk.Term.App{Bk.Quan.Q1{}, f, x}), es, d,
          El.Term.args(Bk.Term.App{Bk.Quan.Q1{}, f, x}, Nil{}), El.Term.args(El.Term.subst(Bk.Term.App{Bk.Quan.Q1{}, f, x}, es, d), Nil{}), ea, hw)) :
        {El.Eval.waits(El.Eval.callWalk(ds, El.Term.subst(Bk.Term.App{Bk.Quan.Q1{}, f, x}, es, d))) == True{} : Bool}}
      K.bool.and_i(El.Eval.vals(ds, El.Term.subst(f, es, d), True{}) && El.Eval.vals(ds, El.Term.subst(x, es, d), False{}),
        El.Eval.waits(El.Eval.callWalk(ds, El.Term.subst(Bk.Term.App{Bk.Quan.Q1{}, f, x}, es, d))), ht2, hw2)
    case Bk.Term.App{Bk.Quan.Q2{}, +f, +x} False{}:
      +ht = K.bool.and_l(El.Eval.vals(ds, f, True{}) && El.Eval.vals(ds, x, False{}),
        El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x})), h)
      +hw = K.bool.and_r(El.Eval.vals(ds, f, True{}) && El.Eval.vals(ds, x, False{}),
        El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x})), h)
      +ht2 = K.bool.and_i(El.Eval.vals(ds, El.Term.subst(f, es, d), True{}), El.Eval.vals(ds, El.Term.subst(x, es, d), False{}),
        cp.vals_subst(ds, f, True{}, es, d, K.bool.and_l(El.Eval.vals(ds, f, True{}), El.Eval.vals(ds, x, False{}), ht)),
        cp.vals_subst(ds, x, False{}, es, d, K.bool.and_r(El.Eval.vals(ds, f, True{}), El.Eval.vals(ds, x, False{}), ht)))
      +eh = cp.term_head_subst(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x}, es, d, ht)
      +ea = cp.term_args_subst(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x}, es, d, Nil{}, Nil{}, {==}, ht)
      +hw2 = {(%Equal.sym(Bk.Term, El.Term.head(El.Term.subst(Bk.Term.App{Bk.Quan.Q2{}, f, x}, es, d)), El.Term.head(Bk.Term.App{Bk.Quan.Q2{}, f, x}), eh) :
        {El.Eval.waits(El.Eval.callWalk.head(ds, _, El.Term.args(El.Term.subst(Bk.Term.App{Bk.Quan.Q2{}, f, x}, es, d), Nil{}))) == True{} : Bool};
        cp.callwalk_head_waits(ds, El.Term.head(Bk.Term.App{Bk.Quan.Q2{}, f, x}), es, d,
          El.Term.args(Bk.Term.App{Bk.Quan.Q2{}, f, x}, Nil{}), El.Term.args(El.Term.subst(Bk.Term.App{Bk.Quan.Q2{}, f, x}, es, d), Nil{}), ea, hw)) :
        {El.Eval.waits(El.Eval.callWalk(ds, El.Term.subst(Bk.Term.App{Bk.Quan.Q2{}, f, x}, es, d))) == True{} : Bool}}
      K.bool.and_i(El.Eval.vals(ds, El.Term.subst(f, es, d), True{}) && El.Eval.vals(ds, El.Term.subst(x, es, d), False{}),
        El.Eval.waits(El.Eval.callWalk(ds, El.Term.subst(Bk.Term.App{Bk.Quan.Q2{}, f, x}, es, d))), ht2, hw2)
    case Bk.Term.Ref{_} True{}:
      h
    case Bk.Term.Ref{_} False{}:
      h
    case Bk.Term.Typ{_} False{}:
      {==}
    case Bk.Term.All{_, _, _} False{}:
      {==}
    case Bk.Term.Sig{_, _, _} False{}:
      {==}
    case Bk.Term.Lam{_, _} False{}:
      {==}
    case Bk.Term.Prj{_} False{}:
      {==}
    case Bk.Term.Enu{_} False{}:
      {==}
    case Bk.Term.Lab{_} False{}:
      {==}
    case Bk.Term.Mat{_, _, _} False{}:
      {==}
    case Bk.Term.Efq{} False{}:
      {==}
    case Bk.Term.Eql{_, _, _} False{}:
      {==}
    case Bk.Term.Rfl{} False{}:
      {==}
    case Bk.Term.Rwt{_, _, _} False{}:
      h
    case Bk.Term.Var{_} _:
      K.bool.ff({El.Eval.vals(ds, El.Term.subst(t, es, d), as_args) == True{} : Bool}, cp.vals_other_false(as_args, h))
    case Bk.Term.Ann{_, _} _:
      K.bool.ff({El.Eval.vals(ds, El.Term.subst(t, es, d), as_args) == True{} : Bool}, cp.vals_other_false(as_args, h))
    case Bk.Term.Let{_, _, _} _:
      K.bool.ff({El.Eval.vals(ds, El.Term.subst(t, es, d), as_args) == True{} : Bool}, cp.vals_other_false(as_args, h))
    case Bk.Term.Min{_, _} _:
      K.bool.ff({El.Eval.vals(ds, El.Term.subst(t, es, d), as_args) == True{} : Bool}, cp.vals_other_false(as_args, h))
    case Bk.Term.Typ{_} True{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.All{_, _, _} True{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.Sig{_, _, _} True{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.Lam{_, _} True{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.Prj{_} True{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.Enu{_} True{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.Lab{_} True{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.Mat{_, _, _} True{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.Efq{} True{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.Eql{_, _, _} True{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.Rfl{} True{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Bk.Term.Rwt{_, _, _} True{}:
      K.bool.ff({False{} == True{} : Bool}, h)

def cp.vals_canon_subst(+ds: List<&2, Bk.Def>, +t: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat,
  +h: {El.Eval.vals(ds, t, False{}) == True{} : Bool}) ->
  {El.Eval.vals(ds, C.Canon.term(El.Term.subst(t, es, d), d), False{}) == True{} : Bool}:
  Equal.trans(Bool, El.Eval.vals(ds, C.Canon.term(El.Term.subst(t, es, d), d), False{}),
    El.Eval.vals(ds, El.Term.subst(t, es, d), False{}), True{},
    C.canon.vals(ds, El.Term.subst(t, es, d), d, False{}), cp.vals_subst(ds, t, False{}, es, d, h))

# Section 2B: View canon-down, sharing (term & aux), poison, and finish view
# --------------------------------------------------------------------------

def cp.vkeep_inv(z: Bool, r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, -G: Type,
  +e: {Hp.V.keep(z, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  k: @+hz: {z == False{} : Bool} -> @+hr: {r == Some{t} : Maybe<&2, Bk.Term>} -> @+hc: {Hp.V.chk(x, m, c, d, t) == True{} : Bool} -> G) -> G:
  match z r:
    case False{} Some{+u}:
      K.bool.case(Hp.V.chk(x, m, c, d, u), G,
        ht => (
          +eu = cp.some_eq(Bk.Term, u, t, (%ht : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; e))
          k({==}, Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, w => Some{w}, u, t, eu),
            (%eu : {Hp.V.chk(x, m, c, d, _) == True{} : Bool}; ht))),
        hf => cp.none_ne_some(Bk.Term, G, t, (%hf : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; e)))
    case True{} _:
      cp.none_ne_some(Bk.Term, G, t, e)
    case False{} None{}:
      cp.none_ne_some(Bk.Term, G, t, e)

def cp.vkeep_intro(+z: Bool, +r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hz: {z == False{} : Bool}, +hr: {r == Some{t} : Maybe<&2, Bk.Term>}, +hc: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Hp.V.keep(z, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  %Equal.sym(Bool, z, False{}, hz) : {Hp.V.keep(_, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Maybe<&2, Bk.Term>, r, Some{t}, hr) : {Hp.V.keep(False{}, _, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Bool, Hp.V.chk(x, m, c, d, t), True{}, hc) : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
  {==}

def cp.q_ok_canon(+q: U32, t: Bk.Term, +d: Nat) -> {Hp.V.q.ok(q, C.Canon.term(t, d)) == Hp.V.q.ok(q, t) : Bool}:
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

def cp.leaf_ok_canon(+x: Hp.Cx, +z: Bool, +n: U32, +n3: U32, +d1: Nat, +d2: Nat, t: Bk.Term,
  +hle: {Nat.is_le(d2, d1) == True{} : Bool},
  +hrv: {Bool.or(z, Nat.is_lt(U32.to_nat(n), d2)) == True{} : Bool},
  +hl: {Hp.V.leaf.ok(x, z, n, n3, d1, t) == True{} : Bool}) ->
  {Hp.V.leaf.ok(x, z, n, n3, d2, C.Canon.term(t, d2)) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      match z:
        case True{}:
          +ei = K.nat.is_eq_ok(i, d1, hl)
          +hnl = cp.nat_lt_false_of_le(d1, d2, hle)
          %Equal.sym(Nat, i, d1, ei) : {Nat.is_eq(C.Canon.var(Nat.is_lt(_, d2), _, d2), d2) == True{} : Bool}
          %Equal.sym(Bool, Nat.is_lt(d1, d2), False{}, hnl) : {Nat.is_eq(C.Canon.var(_, d1, d2), d2) == True{} : Bool}
          K.nat.is_eq_refl(d2)
        case False{}:
          +ei = K.nat.is_eq_ok(i, U32.to_nat(n), hl)
          %Equal.sym(Nat, i, U32.to_nat(n), ei) : {Nat.is_eq(C.Canon.var(Nat.is_lt(_, d2), _, d2), U32.to_nat(n)) == True{} : Bool}
          %Equal.sym(Bool, Nat.is_lt(U32.to_nat(n), d2), True{}, hrv) : {Nat.is_eq(C.Canon.var(_, U32.to_nat(n), d2), U32.to_nat(n)) == True{} : Bool}
          K.nat.is_eq_refl(U32.to_nat(n))
    case Bk.Term.Ref{_}:
      hl
    case Bk.Term.Lab{_}:
      hl
    case Bk.Term.Mat{_, _, _}:
      hl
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
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def cp.chk_canon(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d1: Nat, +d2: Nat, +t: Bk.Term,
  +hle: {Nat.is_le(d2, d1) == True{} : Bool},
  +hrv: {Bool.or(U32.is_zero(Hp.Fv(m, c)), Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2)) == True{} : Bool},
  +hc: {Hp.V.chk(x, m, c, d1, t) == True{} : Bool}) ->
  {Hp.V.chk(x, m, c, d2, C.Canon.term(t, d2)) == True{} : Bool}:
  +t2 = C.Canon.term(t, d2)
  +h7 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d1, t) && Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c), hc)
  +hst = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d1, t) && Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c), hc)
  +h6 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d1, t), Hp.V.fv.ok(m, c), h7)
  +hfv = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d1, t), Hp.V.fv.ok(m, c), h7)
  +h5 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t),
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d1, t), h6)
  +hlf = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t),
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d1, t), h6)
  +h4 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())), Hp.V.q.ok(Hp.Qn(m, c), t), h5)
  +hq = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())), Hp.V.q.ok(Hp.Qn(m, c), t), h5)
  +h3 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})),
    Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value()), h4)
  +hcv = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})),
    Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value()), h4)
  +h2 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)),
    Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}), h3)
  +hv = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)),
    Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}), h3)
  +hb = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)), h2)
  +hd = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)), h2)
  +hd2 = Equal.trans(Bool, Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t2)), Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)), True{},
    Equal.cong(Bool, Bool, z => Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), z), El.Term.is_data(t2), El.Term.is_data(t), C.canon.data(t, d2)), hd)
  +hv2 = Equal.trans(Bool, Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t2, False{}),
    Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}), True{},
    Equal.cong(Bool, Bool, z => Bool.not(Hp.Fl(m, c, Mc.F.value())) || z, El.Eval.vals(Hp.Cx.ds(x), t2, False{}), El.Eval.vals(Hp.Cx.ds(x), t, False{}),
      C.canon.vals(Hp.Cx.ds(x), t, d2, False{})), hv)
  +hq2 = Equal.trans(Bool, Hp.V.q.ok(Hp.Qn(m, c), t2), Hp.V.q.ok(Hp.Qn(m, c), t), True{}, cp.q_ok_canon(Hp.Qn(m, c), t, d2), hq)
  +hl2 = cp.leaf_ok_canon(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d1, d2, t, hle, hrv, hlf)
  K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t2)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t2, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t2) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d2, t2) && Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c),
    K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t2)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t2, False{})) &&
      (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t2) &&
      Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d2, t2), Hp.V.fv.ok(m, c),
      K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t2)) &&
        (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t2, False{})) &&
        (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t2),
        Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d2, t2),
        K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t2)) &&
          (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t2, False{})) &&
          (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())), Hp.V.q.ok(Hp.Qn(m, c), t2),
          K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t2)) &&
            (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t2, False{})),
            Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value()),
            K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t2)),
              Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t2, False{}),
              K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t2)), hb, hd2), hv2), hcv), hq2), hl2), hfv), hst)

def cp.mk1_canon(k: Bk.Term -> Bk.Term, r: Maybe<&2, Bk.Term>, +s: Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat, +d1: Nat,
  hc: @a: Bk.Term -> {C.Canon.term(k(a), d) == k(C.Canon.term(a, d1)) : Bk.Term},
  ih: @a: Bk.Term -> {r == Some{a} : Maybe<&2, Bk.Term>} -> {s == Some{C.Canon.term(a, d1)} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.mk1(k, r) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mk1(k, s) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}:
  match r:
    case Some{+a}:
      +et = cp.some_eq(Bk.Term, k(a), t, e)
      %et : {Hp.V.mk1(k, s) == Some{C.Canon.term(_, d)} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bk.Term, C.Canon.term(k(a), d), k(C.Canon.term(a, d1)), hc(a)) : {Hp.V.mk1(k, s) == Some{_} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s, Some{C.Canon.term(a, d1)}, ih(a, {==})) : {Hp.V.mk1(k, _) == Some{k(C.Canon.term(a, d1))} : Maybe<&2, Bk.Term>}
      {==}
    case None{}:
      cp.none_ne_some(Bk.Term, {Hp.V.mk1(k, s) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)

def cp.mk2_canon(k: Bk.Term -> Bk.Term -> Bk.Term, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>,
  +s1: Maybe<&2, Bk.Term>, +s2: Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat, +d1: Nat, +d2: Nat,
  hc: @a: Bk.Term -> @b: Bk.Term -> {C.Canon.term(k(a, b), d) == k(C.Canon.term(a, d1), C.Canon.term(b, d2)) : Bk.Term},
  ih1: @a: Bk.Term -> {r1 == Some{a} : Maybe<&2, Bk.Term>} -> {s1 == Some{C.Canon.term(a, d1)} : Maybe<&2, Bk.Term>},
  ih2: @b: Bk.Term -> {r2 == Some{b} : Maybe<&2, Bk.Term>} -> {s2 == Some{C.Canon.term(b, d2)} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.mk2(k, r1, r2) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mk2(k, s1, s2) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}:
  match r1 r2:
    case Some{+a} Some{+b}:
      +et = cp.some_eq(Bk.Term, k(a, b), t, e)
      %et : {Hp.V.mk2(k, s1, s2) == Some{C.Canon.term(_, d)} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bk.Term, C.Canon.term(k(a, b), d), k(C.Canon.term(a, d1), C.Canon.term(b, d2)), hc(a, b)) :
        {Hp.V.mk2(k, s1, s2) == Some{_} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s1, Some{C.Canon.term(a, d1)}, ih1(a, {==})) :
        {Hp.V.mk2(k, _, s2) == Some{k(C.Canon.term(a, d1), C.Canon.term(b, d2))} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s2, Some{C.Canon.term(b, d2)}, ih2(b, {==})) :
        {Hp.V.mk2(k, Some{C.Canon.term(a, d1)}, _) == Some{k(C.Canon.term(a, d1), C.Canon.term(b, d2))} : Maybe<&2, Bk.Term>}
      {==}
    case None{} _:
      cp.none_ne_some(Bk.Term, {Hp.V.mk2(k, s1, s2) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Some{_} None{}:
      cp.none_ne_some(Bk.Term, {Hp.V.mk2(k, s1, s2) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)

def cp.aux_canon(+m: Cr.Cir.Cells, +p: U32, +tg: U32, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>,
  +s1: Maybe<&2, Bk.Term>, +s2: Maybe<&2, Bk.Term>,
  k: Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat, +d1: Nat, +d2: Nat,
  hk: @a: Bk.Term -> @b: Bk.Term -> {k(a, b) == Some{t} : Maybe<&2, Bk.Term>} ->
    {k(C.Canon.term(a, d1), C.Canon.term(b, d2)) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>},
  ih1: @a: Bk.Term -> {r1 == Some{a} : Maybe<&2, Bk.Term>} -> {s1 == Some{C.Canon.term(a, d1)} : Maybe<&2, Bk.Term>},
  ih2: @b: Bk.Term -> {r2 == Some{b} : Maybe<&2, Bk.Term>} -> {s2 == Some{C.Canon.term(b, d2)} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.aux(m, p, tg, r1, r2, k) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.aux(m, p, tg, s1, s2, k) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}:
  match r1 r2:
    case Some{+a} Some{+b}:
      K.bool.case(Hp.V.aux.chk(m, p, tg),
        {Hp.V.aux(m, p, tg, s1, s2, k) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>},
        ht => (
          +ek = {(%ht : {Bool.pick(Maybe<&2, Bk.Term>, _, k(a, b), None{}) == Some{t} : Maybe<&2, Bk.Term>}; e) : {k(a, b) == Some{t} : Maybe<&2, Bk.Term>}}
          %Equal.sym(Maybe<&2, Bk.Term>, s1, Some{C.Canon.term(a, d1)}, ih1(a, {==})) :
            {Hp.V.aux(m, p, tg, _, s2, k) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}
          %Equal.sym(Maybe<&2, Bk.Term>, s2, Some{C.Canon.term(b, d2)}, ih2(b, {==})) :
            {Hp.V.aux(m, p, tg, Some{C.Canon.term(a, d1)}, _, k) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}
          %Equal.sym(Bool, Hp.V.aux.chk(m, p, tg), True{}, ht) :
            {Bool.pick(Maybe<&2, Bk.Term>, _, k(C.Canon.term(a, d1), C.Canon.term(b, d2)), None{}) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}
          hk(a, b, ek)),
        hf => cp.none_ne_some(Bk.Term, {Hp.V.aux(m, p, tg, s1, s2, k) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t,
          (%hf : {Bool.pick(Maybe<&2, Bk.Term>, _, k(a, b), None{}) == Some{t} : Maybe<&2, Bk.Term>}; e)))
    case None{} _:
      cp.none_ne_some(Bk.Term, {Hp.V.aux(m, p, tg, s1, s2, k) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Some{_} None{}:
      cp.none_ne_some(Bk.Term, {Hp.V.aux(m, p, tg, s1, s2, k) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)

def cp.vmat_canon(n: Maybe<&2, List<&2, Word(8n)>>, +a: Bk.Term, +b: Bk.Term, +t: Bk.Term, +d: Nat,
  +e: {Hp.V.mat(n, Some{a}, Some{b}) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mat(n, Some{C.Canon.term(a, d)}, Some{C.Canon.term(b, d)}) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}:
  match n:
    case Some{+k}:
      +et = cp.some_eq(Bk.Term, Bk.Term.Mat{k, a, b}, t, e)
      %et : {Some{Bk.Term.Mat{k, C.Canon.term(a, d), C.Canon.term(b, d)}} == Some{C.Canon.term(_, d)} : Maybe<&2, Bk.Term>}
      {==}
    case None{}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)

def cp.vbind_canon(r: Maybe<&2, Bk.Term>, +s: Maybe<&2, Bk.Term>,
  k1: Bk.Term -> Maybe<&2, Bk.Term>, k2: Bk.Term -> Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat, +d1: Nat,
  ih: @a: Bk.Term -> {r == Some{a} : Maybe<&2, Bk.Term>} -> {s == Some{C.Canon.term(a, d1)} : Maybe<&2, Bk.Term>},
  hk: @a: Bk.Term -> {k1(a) == Some{t} : Maybe<&2, Bk.Term>} -> {k2(C.Canon.term(a, d1)) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.bind(r, k1) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.bind(s, k2) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}:
  match r:
    case Some{+a}:
      %Equal.sym(Maybe<&2, Bk.Term>, s, Some{C.Canon.term(a, d1)}, ih(a, {==})) :
        {Hp.V.bind(_, k2) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}
      hk(a, e)
    case None{}:
      cp.none_ne_some(Bk.Term, {Hp.V.bind(s, k2) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)

def cp.vref_canon(inside: Bool, r: Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat,
  +e: {Hp.V.ref(inside, r) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.ref(inside, r) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}:
  match inside r:
    case True{} Some{Bk.Term.Ref{+k}}:
      +et = cp.some_eq(Bk.Term, Bk.Term.Ref{k}, t, e)
      %et : {Some{Bk.Term.Ref{k}} == Some{C.Canon.term(_, d)} : Maybe<&2, Bk.Term>}
      {==}
    case _ _:
      cp.none_ne_some(Bk.Term, {Hp.V.ref(inside, r) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)

def cp.venu_canon(inside: Bool, r: Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat,
  +e: {Hp.V.enu(inside, r) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.enu(inside, r) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}:
  match inside r:
    case True{} Some{Bk.Term.Enu{+ks}}:
      +et = cp.some_eq(Bk.Term, Bk.Term.Enu{ks}, t, e)
      %et : {Some{Bk.Term.Enu{ks}} == Some{C.Canon.term(_, d)} : Maybe<&2, Bk.Term>}
      {==}
    case _ _:
      cp.none_ne_some(Bk.Term, {Hp.V.enu(inside, r) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)

def cp.vlab_canon(n: Maybe<&2, List<&2, Word(8n)>>, +t: Bk.Term, +d: Nat,
  +e: {Hp.V.lab(n) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.lab(n) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}:
  match n:
    case Some{+k}:
      +et = cp.some_eq(Bk.Term, Bk.Term.Lab{k}, t, e)
      %et : {Some{Bk.Term.Lab{k}} == Some{C.Canon.term(_, d)} : Maybe<&2, Bk.Term>}
      {==}
    case None{}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)

def cp.vword_canon(ok: Bool, +w: U32, +v: U32, +t: Bk.Term, +d: Nat,
  +e: {Bool.pick(Maybe<&2, Bk.Term>, ok, Some{Hp.V.word(U32.to_nat(w), v)}, None{}) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Bool.pick(Maybe<&2, Bk.Term>, ok, Some{Hp.V.word(U32.to_nat(w), v)}, None{}) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}:
  match ok:
    case True{}:
      +et = cp.some_eq(Bk.Term, Hp.V.word(U32.to_nat(w), v), t, e)
      %et : {Some{Hp.V.word(U32.to_nat(w), v)} == Some{C.Canon.term(_, d)} : Maybe<&2, Bk.Term>}
      Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, Hp.V.word(U32.to_nat(w), v), C.Canon.term(Hp.V.word(U32.to_nat(w), v), d),
        Equal.sym(Bk.Term, C.Canon.term(Hp.V.word(U32.to_nat(w), v), d), Hp.V.word(U32.to_nat(w), v), cp.canon_word(U32.to_nat(w), v, d)))
    case False{}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)

def cp.tg_eq_from_nat(+tg: U32, +k: U32, +e: {U32.to_nat(tg) == U32.to_nat(k) : Nat}) -> {tg == k : U32}:
  cp.u32_to_nat_inj(tg, k, e)

def cp.rc_unfold_nonvar(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +tg: U32,
  +etg: {Hp.Tg(m, c) == tg : U32}, +hnz: {U32.is_zero(tg) == False{} : Bool},
  +hnb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
  +hr: {Hp.V.rc(1n+f, m, c, d) == True{} : Bool}) ->
  {Hp.V.rc.kid(U32.and(Hs.Tbl.mask(tg), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(tg, 2n)))) &&
   Hp.V.rc.kid(U32.and(Hs.Tbl.mask(tg), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(tg, 3n)))) == True{} : Bool}:
  +emk = {(%Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hnb) :
    {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))) == Hs.Tbl.mask(tg) : U32};
    Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), tg, etg)) : {Hp.V.mask(m, c) == Hs.Tbl.mask(tg) : U32}}
  +e0 = Equal.trans(Bool, U32.is_zero(Hp.Tg(m, c)), U32.is_zero(tg), False{}, Equal.cong(U32, Bool, z => U32.is_zero(z), Hp.Tg(m, c), tg, etg), hnz)
  +h1 = {(%e0 : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}; hr) :
    {Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
     Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}}
  %emk : {Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(tg, 2n)))) &&
    Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(tg, 3n)))) == True{} : Bool}
  %etg : {Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n)))) &&
    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n)))) == True{} : Bool}
  h1

def cp.chk_not_build(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hc: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}:
  K.bool.not_t(Hp.Fl(m, c, Mc.F.build()),
    K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)),
      K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)),
        Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}),
        K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
          (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})),
          Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value()),
          K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
            (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
            (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())), Hp.V.q.ok(Hp.Qn(m, c), t),
            K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
              (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
              (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t),
              Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t),
              K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
                (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
                (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
                Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t), Hp.V.fv.ok(m, c),
                K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
                  (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
                  (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
                  Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) && Hp.V.fv.ok(m, c),
                  Hp.V.st.ok(m, c), hc))))))))

def cp.aux_chk_tg(+m: Cr.Cir.Cells, +p: U32, +tg: U32, +ha: {Hp.V.aux.chk(m, p, tg) == True{} : Bool}) ->
  {Hp.Tg(m, p) == tg : U32}:
  cp.u32_is_eq_ok(Hp.Tg(m, p), tg,
    K.bool.and_r(Bool.not(U32.is_zero(p)), U32.is_eq(Hp.Tg(m, p), tg),
      K.bool.and_l(Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), tg), Bool.not(Hp.Fl(m, p, Mc.F.build())),
        K.bool.and_l(Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), tg) && Bool.not(Hp.Fl(m, p, Mc.F.build())), Hp.V.fv.ok(m, p),
          K.bool.and_l(Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), tg) && Bool.not(Hp.Fl(m, p, Mc.F.build())) && Hp.V.fv.ok(m, p),
            Hp.V.st.ok(m, p), ha)))))

def cp.aux_chk_nb(+m: Cr.Cir.Cells, +p: U32, +tg: U32, +ha: {Hp.V.aux.chk(m, p, tg) == True{} : Bool}) ->
  {Hp.Fl(m, p, Mc.F.build()) == False{} : Bool}:
  K.bool.not_t(Hp.Fl(m, p, Mc.F.build()),
    K.bool.and_r(Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), tg), Bool.not(Hp.Fl(m, p, Mc.F.build())),
      K.bool.and_l(Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), tg) && Bool.not(Hp.Fl(m, p, Mc.F.build())), Hp.V.fv.ok(m, p),
        K.bool.and_l(Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), tg) && Bool.not(Hp.Fl(m, p, Mc.F.build())) && Hp.V.fv.ok(m, p),
          Hp.V.st.ok(m, p), ha))))

def cp.aux_chk_fv(+m: Cr.Cir.Cells, +p: U32, +tg: U32, +ha: {Hp.V.aux.chk(m, p, tg) == True{} : Bool}) ->
  {Hp.V.fv.ok(m, p) == True{} : Bool}:
  K.bool.and_r(Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), tg) && Bool.not(Hp.Fl(m, p, Mc.F.build())), Hp.V.fv.ok(m, p),
    K.bool.and_l(Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), tg) && Bool.not(Hp.Fl(m, p, Mc.F.build())) && Hp.V.fv.ok(m, p),
      Hp.V.st.ok(m, p), ha))

def cp.aux_chk_st(+m: Cr.Cir.Cells, +p: U32, +tg: U32, +ha: {Hp.V.aux.chk(m, p, tg) == True{} : Bool}) ->
  {Hp.V.st.ok(m, p) == True{} : Bool}:
  K.bool.and_r(Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), tg) && Bool.not(Hp.Fl(m, p, Mc.F.build())) && Hp.V.fv.ok(m, p),
    Hp.V.st.ok(m, p), ha)

def cp.vbuild_canon_1(tag: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d1: Nat, +d2: Nat, +t: Bk.Term,
  +etg: {U32.to_nat(Hp.Tg(m, c)) == tag : Nat},
  +hle: {Nat.is_le(d2, d1) == True{} : Bool},
  +hrc: {Hp.V.rc(1n, m, c, d2) == True{} : Bool},
  +eb: {Hp.V.build(tag, x, m, c, d1, Hp.V.quan(Hp.Qn(m, c)), e => None{}, e => None{}, tg => a => b => k => None{}) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.build(tag, x, m, c, d2, Hp.V.quan(Hp.Qn(m, c)), e => None{}, e => None{}, tg => a => b => k => None{}) == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>}:
  match tag:
    case 0n:
      +et0 = cp.tg_eq_from_nat(Hp.Tg(m, c), 0, etg)
      +hrv = {(%et0 : {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2),
        Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(0n, m, Hp.Fd(2n, m, c), Nat.add(d2, Hs.Tbl.bind(_, 2n)))) &&
        Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(0n, m, Hp.Fd(3n, m, c), Nat.add(d2, Hs.Tbl.bind(_, 3n))))) == True{} : Bool}; hrc) :
        {U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2) == True{} : Bool}}
      +et = cp.some_eq(Bk.Term, Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d1, U32.to_nat(Hp.Fd(2n, m, c)))}, t, eb)
      %et : {Some{Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d2, U32.to_nat(Hp.Fd(2n, m, c)))}} == Some{C.Canon.term(_, d2)} : Maybe<&2, Bk.Term>}
      K.bool.case(U32.is_zero(Hp.Fv(m, c)),
        {Some{Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d2, U32.to_nat(Hp.Fd(2n, m, c)))}} ==
         Some{C.Canon.term(Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d1, U32.to_nat(Hp.Fd(2n, m, c)))}, d2)} : Maybe<&2, Bk.Term>},
        hz => (
          %Equal.sym(Bool, U32.is_zero(Hp.Fv(m, c)), True{}, hz) :
            {Some{Bk.Term.Var{Bool.pick(Nat, _, d2, U32.to_nat(Hp.Fd(2n, m, c)))}} ==
             Some{C.Canon.term(Bk.Term.Var{Bool.pick(Nat, _, d1, U32.to_nat(Hp.Fd(2n, m, c)))}, d2)} : Maybe<&2, Bk.Term>}
          %Equal.sym(Bool, Nat.is_lt(d1, d2), False{}, cp.nat_lt_false_of_le(d1, d2, hle)) :
            {Some{Bk.Term.Var{d2}} == Some{Bk.Term.Var{C.Canon.var(_, d1, d2)}} : Maybe<&2, Bk.Term>}
          {==}),
        hnz => (
          +hlt = {(%hnz : {Bool.or(_, Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2)) == True{} : Bool}; hrv) :
            {Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2) == True{} : Bool}}
          %Equal.sym(Bool, U32.is_zero(Hp.Fv(m, c)), False{}, hnz) :
            {Some{Bk.Term.Var{Bool.pick(Nat, _, d2, U32.to_nat(Hp.Fd(2n, m, c)))}} ==
             Some{C.Canon.term(Bk.Term.Var{Bool.pick(Nat, _, d1, U32.to_nat(Hp.Fd(2n, m, c)))}, d2)} : Maybe<&2, Bk.Term>}
          %Equal.sym(Bool, Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2), True{}, hlt) :
            {Some{Bk.Term.Var{U32.to_nat(Hp.Fd(2n, m, c))}} == Some{Bk.Term.Var{C.Canon.var(_, U32.to_nat(Hp.Fd(2n, m, c)), d2)}} : Maybe<&2, Bk.Term>}
          {==}))
    case 1n:
      cp.vref_canon(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), t, d2, eb)
    case 2n:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>}, t, eb)
    case 3n:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>}, t, eb)
    case 4n:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>}, t, eb)
    case 5n:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>}, t, eb)
    case 6n:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>}, t, eb)
    case 7n:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>}, t, eb)
    case 8n:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>}, t, eb)
    case 9n:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>}, t, eb)
    case 10n:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>}, t, eb)
    case 11n:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>}, t, eb)
    case 12n:
      cp.venu_canon(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), t, d2, eb)
    case 13n:
      cp.vlab_canon(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), t, d2, eb)
    case 14n:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>}, t, eb)
    case 15n:
      +et = cp.some_eq(Bk.Term, Bk.Term.Efq{}, t, eb)
      %et : {Some{Bk.Term.Efq{}} == Some{C.Canon.term(_, d2)} : Maybe<&2, Bk.Term>}
      {==}
    case 16n:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>}, t, eb)
    case 17n:
      +et = cp.some_eq(Bk.Term, Bk.Term.Rfl{}, t, eb)
      %et : {Some{Bk.Term.Rfl{}} == Some{C.Canon.term(_, d2)} : Maybe<&2, Bk.Term>}
      {==}
    case 18n:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>}, t, eb)
    case 19n:
      cp.vword_canon(Hp.V.word.ok(Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), t, d2, eb)
    case 20n:
      +et = cp.some_eq(Bk.Term, Hp.V.u32(Hp.Fd(2n, m, c)), t, eb)
      %et : {Some{Hp.V.u32(Hp.Fd(2n, m, c))} == Some{C.Canon.term(_, d2)} : Maybe<&2, Bk.Term>}
      Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, Hp.V.u32(Hp.Fd(2n, m, c)), C.Canon.term(Hp.V.u32(Hp.Fd(2n, m, c)), d2),
        Equal.sym(Bk.Term, C.Canon.term(Hp.V.u32(Hp.Fd(2n, m, c)), d2), Hp.V.u32(Hp.Fd(2n, m, c)), cp.canon_u32(Hp.Fd(2n, m, c), d2)))
    case 21n:
      +et = cp.some_eq(Bk.Term, Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c))), t, eb)
      %et : {Some{Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c)))} == Some{C.Canon.term(_, d2)} : Maybe<&2, Bk.Term>}
      Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c))), C.Canon.term(Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c))), d2),
        Equal.sym(Bk.Term, C.Canon.term(Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c))), d2), Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c))), cp.canon_nat(U32.to_nat(Hp.Fd(2n, m, c)), d2)))
    case 22n:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>}, t, eb)
    case 23n+_:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>}, t, eb)

def cp.vbuild_canon_2(tag: Nat, +f2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d1: Nat, +d2: Nat, +t: Bk.Term,
  +etg: {U32.to_nat(Hp.Tg(m, c)) == tag : Nat},
  +hnb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
  +hle: {Nat.is_le(d2, d1) == True{} : Bool},
  +hrc: {Hp.V.rc(2n+f2, m, c, d2) == True{} : Bool},
  ih1: @+u: U32 -> @+a1: Nat -> @+a2: Nat -> @+tm: Bk.Term ->
    @+hl: {Nat.is_le(a2, a1) == True{} : Bool} ->
    @+hr: {Hp.V.rc(1n+f2, m, u, a2) == True{} : Bool} ->
    @+ev: {Hp.V.tm(1n+f2, x, m, u, a1) == Some{tm} : Maybe<&2, Bk.Term>} ->
    {Hp.V.tm(1n+f2, x, m, u, a2) == Some{C.Canon.term(tm, a2)} : Maybe<&2, Bk.Term>},
  ih2: @+u: U32 -> @+a1: Nat -> @+a2: Nat -> @+tm: Bk.Term ->
    @+hl: {Nat.is_le(a2, a1) == True{} : Bool} ->
    @+hr: {Hp.V.rc(f2, m, u, a2) == True{} : Bool} ->
    @+ev: {Hp.V.tm(f2, x, m, u, a1) == Some{tm} : Maybe<&2, Bk.Term>} ->
    {Hp.V.tm(f2, x, m, u, a2) == Some{C.Canon.term(tm, a2)} : Maybe<&2, Bk.Term>},
  +eb: {Hp.V.build(tag, x, m, c, d1, Hp.V.quan(Hp.Qn(m, c)),
    e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
    e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), e),
    tg => e1 => e2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), e1),
      Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), e2), k)) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.build(tag, x, m, c, d2, Hp.V.quan(Hp.Qn(m, c)),
    e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
    e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), e),
    tg => e1 => e2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), e1),
      Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), e2), k)) == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>}:
  match tag:
    case 0n:
      +et0 = cp.tg_eq_from_nat(Hp.Tg(m, c), 0, etg)
      +hrv = {(%et0 : {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2),
        Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, Hs.Tbl.bind(_, 2n)))) &&
        Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, Hs.Tbl.bind(_, 3n))))) == True{} : Bool}; hrc) :
        {U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2) == True{} : Bool}}
      +et = cp.some_eq(Bk.Term, Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d1, U32.to_nat(Hp.Fd(2n, m, c)))}, t, eb)
      %et : {Some{Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d2, U32.to_nat(Hp.Fd(2n, m, c)))}} == Some{C.Canon.term(_, d2)} : Maybe<&2, Bk.Term>}
      K.bool.case(U32.is_zero(Hp.Fv(m, c)),
        {Some{Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d2, U32.to_nat(Hp.Fd(2n, m, c)))}} ==
         Some{C.Canon.term(Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d1, U32.to_nat(Hp.Fd(2n, m, c)))}, d2)} : Maybe<&2, Bk.Term>},
        hz => (
          %Equal.sym(Bool, U32.is_zero(Hp.Fv(m, c)), True{}, hz) :
            {Some{Bk.Term.Var{Bool.pick(Nat, _, d2, U32.to_nat(Hp.Fd(2n, m, c)))}} ==
             Some{C.Canon.term(Bk.Term.Var{Bool.pick(Nat, _, d1, U32.to_nat(Hp.Fd(2n, m, c)))}, d2)} : Maybe<&2, Bk.Term>}
          %Equal.sym(Bool, Nat.is_lt(d1, d2), False{}, cp.nat_lt_false_of_le(d1, d2, hle)) :
            {Some{Bk.Term.Var{d2}} == Some{Bk.Term.Var{C.Canon.var(_, d1, d2)}} : Maybe<&2, Bk.Term>}
          {==}),
        hnz => (
          +hlt = {(%hnz : {Bool.or(_, Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2)) == True{} : Bool}; hrv) :
            {Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2) == True{} : Bool}}
          %Equal.sym(Bool, U32.is_zero(Hp.Fv(m, c)), False{}, hnz) :
            {Some{Bk.Term.Var{Bool.pick(Nat, _, d2, U32.to_nat(Hp.Fd(2n, m, c)))}} ==
             Some{C.Canon.term(Bk.Term.Var{Bool.pick(Nat, _, d1, U32.to_nat(Hp.Fd(2n, m, c)))}, d2)} : Maybe<&2, Bk.Term>}
          %Equal.sym(Bool, Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2), True{}, hlt) :
            {Some{Bk.Term.Var{U32.to_nat(Hp.Fd(2n, m, c))}} == Some{Bk.Term.Var{C.Canon.var(_, U32.to_nat(Hp.Fd(2n, m, c)), d2)}} : Maybe<&2, Bk.Term>}
          {==}))
    case 1n:
      cp.vref_canon(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), t, d2, eb)
    case 2n:
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 2, cp.tg_eq_from_nat(Hp.Tg(m, c), 2, etg), {==}, hnb, hrc)
      +hr2 = (%N.add_zero(d2) : {Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), _) == True{} : Bool};
        K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 0n)), hu))
      +hr3 = (%N.add_zero(d2) : {Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), _) == True{} : Bool};
        K.bool.and_r(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 0n)), hu))
      cp.mk2_canon(a => b => Bk.Term.Ann{a, b}, Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), d1),
        Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d2), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), d2), t, d2, d2, d2,
        a => b => {==}, a => ev => ih1(Hp.Fd(2n, m, c), d1, d2, a, hle, hr2, ev), b => ev => ih1(Hp.Fd(3n, m, c), d1, d2, b, hle, hr3, ev), eb)
    case 3n:
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 3, cp.tg_eq_from_nat(Hp.Tg(m, c), 3, etg), {==}, hnb, hrc)
      +hr2 = (%N.add_zero(d2) : {Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), _) == True{} : Bool};
        K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 1n)), hu))
      +hr3 = (%cp.nat_add_1(d2) : {Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), _) == True{} : Bool};
        K.bool.and_r(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 1n)), hu))
      cp.mk2_canon(a => b => Bk.Term.Let{Hp.V.quan(Hp.Qn(m, c)), a, b}, Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), 1n+d1),
        Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d2), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), 1n+d2), t, d2, d2, 1n+d2,
        a => b => {==}, a => ev => ih1(Hp.Fd(2n, m, c), d1, d2, a, hle, hr2, ev), b => ev => ih1(Hp.Fd(3n, m, c), 1n+d1, 1n+d2, b, hle, hr3, ev), eb)
    case 4n:
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 4, cp.tg_eq_from_nat(Hp.Tg(m, c), 4, etg), {==}, hnb, hrc)
      +hr2 = (%N.add_zero(d2) : {Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), _) == True{} : Bool};
        K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), True{}, hu))
      cp.mk1_canon(a => Bk.Term.Typ{a}, Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d2), t, d2, d2,
        a => {==}, a => ev => ih1(Hp.Fd(2n, m, c), d1, d2, a, hle, hr2, ev), eb)
    case 5n:
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 5, cp.tg_eq_from_nat(Hp.Tg(m, c), 5, etg), {==}, hnb, hrc)
      +hr2 = (%N.add_zero(d2) : {Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), _) == True{} : Bool};
        K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 0n)), hu))
      +hr3 = (%N.add_zero(d2) : {Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), _) == True{} : Bool};
        K.bool.and_r(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 0n)), hu))
      cp.mk2_canon(a => b => Bk.Term.Min{a, b}, Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), d1),
        Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d2), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), d2), t, d2, d2, d2,
        a => b => {==}, a => ev => ih1(Hp.Fd(2n, m, c), d1, d2, a, hle, hr2, ev), b => ev => ih1(Hp.Fd(3n, m, c), d1, d2, b, hle, hr3, ev), eb)
    case 6n:
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 6, cp.tg_eq_from_nat(Hp.Tg(m, c), 6, etg), {==}, hnb, hrc)
      +hr2 = (%N.add_zero(d2) : {Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), _) == True{} : Bool};
        K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 1n)), hu))
      +hr3 = (%cp.nat_add_1(d2) : {Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), _) == True{} : Bool};
        K.bool.and_r(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 1n)), hu))
      cp.mk2_canon(a => b => Bk.Term.All{Hp.V.quan(Hp.Qn(m, c)), a, b}, Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), 1n+d1),
        Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d2), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), 1n+d2), t, d2, d2, 1n+d2,
        a => b => {==}, a => ev => ih1(Hp.Fd(2n, m, c), d1, d2, a, hle, hr2, ev), b => ev => ih1(Hp.Fd(3n, m, c), 1n+d1, 1n+d2, b, hle, hr3, ev), eb)
    case 7n:
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 7, cp.tg_eq_from_nat(Hp.Tg(m, c), 7, etg), {==}, hnb, hrc)
      +hr2 = (%cp.nat_add_1(d2) : {Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), _) == True{} : Bool};
        K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 1n)), True{}, hu))
      cp.mk1_canon(a => Bk.Term.Lam{Hp.V.quan(Hp.Qn(m, c)), a}, Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), 1n+d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), 1n+d2), t, d2, 1n+d2,
        a => {==}, a => ev => ih1(Hp.Fd(2n, m, c), 1n+d1, 1n+d2, a, hle, hr2, ev), eb)
    case 8n:
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 8, cp.tg_eq_from_nat(Hp.Tg(m, c), 8, etg), {==}, hnb, hrc)
      +hr2 = (%N.add_zero(d2) : {Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), _) == True{} : Bool};
        K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 0n)), hu))
      +hr3 = (%N.add_zero(d2) : {Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), _) == True{} : Bool};
        K.bool.and_r(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 0n)), hu))
      cp.mk2_canon(a => b => Bk.Term.App{Hp.V.quan(Hp.Qn(m, c)), a, b}, Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), d1),
        Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d2), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), d2), t, d2, d2, d2,
        a => b => {==}, a => ev => ih1(Hp.Fd(2n, m, c), d1, d2, a, hle, hr2, ev), b => ev => ih1(Hp.Fd(3n, m, c), d1, d2, b, hle, hr3, ev), eb)
    case 9n:
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 9, cp.tg_eq_from_nat(Hp.Tg(m, c), 9, etg), {==}, hnb, hrc)
      +hr2 = (%N.add_zero(d2) : {Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), _) == True{} : Bool};
        K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 1n)), hu))
      +hr3 = (%cp.nat_add_1(d2) : {Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), _) == True{} : Bool};
        K.bool.and_r(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 1n)), hu))
      cp.mk2_canon(a => b => Bk.Term.Sig{Hp.V.quan(Hp.Qn(m, c)), a, b}, Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), 1n+d1),
        Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d2), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), 1n+d2), t, d2, d2, 1n+d2,
        a => b => {==}, a => ev => ih1(Hp.Fd(2n, m, c), d1, d2, a, hle, hr2, ev), b => ev => ih1(Hp.Fd(3n, m, c), 1n+d1, 1n+d2, b, hle, hr3, ev), eb)
    case 10n:
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 10, cp.tg_eq_from_nat(Hp.Tg(m, c), 10, etg), {==}, hnb, hrc)
      +hr2 = (%N.add_zero(d2) : {Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), _) == True{} : Bool};
        K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 0n)), hu))
      +hr3 = (%N.add_zero(d2) : {Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), _) == True{} : Bool};
        K.bool.and_r(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 0n)), hu))
      cp.mk2_canon(a => b => Bk.Term.Tup{Hp.V.quan(Hp.Qn(m, c)), a, b}, Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), d1),
        Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d2), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), d2), t, d2, d2, d2,
        a => b => {==}, a => ev => ih1(Hp.Fd(2n, m, c), d1, d2, a, hle, hr2, ev), b => ev => ih1(Hp.Fd(3n, m, c), d1, d2, b, hle, hr3, ev), eb)
    case 11n:
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 11, cp.tg_eq_from_nat(Hp.Tg(m, c), 11, etg), {==}, hnb, hrc)
      +hr2 = (%N.add_zero(d2) : {Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), _) == True{} : Bool};
        K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), True{}, hu))
      cp.mk1_canon(a => Bk.Term.Prj{a}, Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d2), t, d2, d2,
        a => {==}, a => ev => ih1(Hp.Fd(2n, m, c), d1, d2, a, hle, hr2, ev), eb)
    case 12n:
      cp.venu_canon(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), t, d2, eb)
    case 13n:
      cp.vlab_canon(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), t, d2, eb)
    case 14n:
      +p = Hp.Fd(3n, m, c)
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 14, cp.tg_eq_from_nat(Hp.Tg(m, c), 14, etg), {==}, hnb, hrc)
      +hrp = (%N.add_zero(d2) : {Hp.V.rc(1n+f2, m, p, _) == True{} : Bool};
        K.bool.and_r(True{}, Hp.V.rc(1n+f2, m, p, Nat.add(d2, 0n)), hu))
      K.bool.case(Hp.V.aux.chk(m, p, Mc.T.pair()),
        {Hp.V.aux(m, p, Mc.T.pair(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d2), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2),
          h => ml => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Some{h}, Some{ml})) == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>},
        hac => (
          +hup = cp.rc_unfold_nonvar(f2, m, p, d2, Mc.T.pair(), cp.aux_chk_tg(m, p, Mc.T.pair(), hac), {==}, cp.aux_chk_nb(m, p, Mc.T.pair(), hac), hrp)
          +hp2 = (%N.add_zero(d2) : {Hp.V.rc(f2, m, Hp.Fd(2n, m, p), _) == True{} : Bool};
            K.bool.and_l(Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d2, 0n)), Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d2, 0n)), hup))
          +hp3 = (%N.add_zero(d2) : {Hp.V.rc(f2, m, Hp.Fd(3n, m, p), _) == True{} : Bool};
            K.bool.and_r(Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d2, 0n)), Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d2, 0n)), hup))
          cp.aux_canon(m, p, Mc.T.pair(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d1),
            Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d2), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2),
            h => ml => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Some{h}, Some{ml}), t, d2, d2, d2,
            h => ml => ek => cp.vmat_canon(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), h, ml, t, d2, ek),
            h => ev => ih2(Hp.Fd(2n, m, p), d1, d2, h, hle, hp2, ev),
            ml => ev => ih2(Hp.Fd(3n, m, p), d1, d2, ml, hle, hp3, ev), eb)),
        hfac => cp.aux_canon(m, p, Mc.T.pair(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d1),
          Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d2), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2),
          h => ml => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Some{h}, Some{ml}), t, d2, d2, d2,
          h => ml => ek => cp.vmat_canon(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), h, ml, t, d2, ek),
          h => ev => K.bool.tf({Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d2) == Some{C.Canon.term(h, d2)} : Maybe<&2, Bk.Term>},
            cp.none_ne_some(Bk.Term, {True{} == False{} : Bool}, t,
              (%ev : {Hp.V.aux(m, p, Mc.T.pair(), _, Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d1), h0 => ml0 => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Some{h0}, Some{ml0})) == Some{t} : Maybe<&2, Bk.Term>};
               cp.aux_false_none(m, p, Mc.T.pair(), h, Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d1), h0 => ml0 => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Some{h0}, Some{ml0}), hfac, eb)))),
          ml => ev => K.bool.tf({Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2) == Some{C.Canon.term(ml, d2)} : Maybe<&2, Bk.Term>},
            cp.none_ne_some(Bk.Term, {True{} == False{} : Bool}, t,
              cp.aux_false_none_r(m, p, Mc.T.pair(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), ml, h0 => ml0 => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Some{h0}, Some{ml0}), hfac,
                (%ev : {Hp.V.aux(m, p, Mc.T.pair(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), _, h0 => ml0 => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Some{h0}, Some{ml0})) == Some{t} : Maybe<&2, Bk.Term>}; eb)))), eb))
    case 15n:
      +et = cp.some_eq(Bk.Term, Bk.Term.Efq{}, t, eb)
      %et : {Some{Bk.Term.Efq{}} == Some{C.Canon.term(_, d2)} : Maybe<&2, Bk.Term>}
      {==}
    case 16n:
      +p = Hp.Fd(3n, m, c)
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 16, cp.tg_eq_from_nat(Hp.Tg(m, c), 16, etg), {==}, hnb, hrc)
      +hr2 = (%N.add_zero(d2) : {Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), _) == True{} : Bool};
        K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, p, Nat.add(d2, 0n)), hu))
      +hrp = (%N.add_zero(d2) : {Hp.V.rc(1n+f2, m, p, _) == True{} : Bool};
        K.bool.and_r(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, p, Nat.add(d2, 0n)), hu))
      cp.vbind_canon(Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d2),
        a => Hp.V.aux(m, p, Mc.T.pair(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d1), b => u => Some{Bk.Term.Eql{a, b, u}}),
        a => Hp.V.aux(m, p, Mc.T.pair(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d2), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), b => u => Some{Bk.Term.Eql{a, b, u}}),
        t, d2, d2,
        a => ev => ih1(Hp.Fd(2n, m, c), d1, d2, a, hle, hr2, ev),
        a => ea => K.bool.case(Hp.V.aux.chk(m, p, Mc.T.pair()),
          {Hp.V.aux(m, p, Mc.T.pair(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d2), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2),
            b => u => Some{Bk.Term.Eql{C.Canon.term(a, d2), b, u}}) == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>},
          hac => (
            +hup = cp.rc_unfold_nonvar(f2, m, p, d2, Mc.T.pair(), cp.aux_chk_tg(m, p, Mc.T.pair(), hac), {==}, cp.aux_chk_nb(m, p, Mc.T.pair(), hac), hrp)
            +hp2 = (%N.add_zero(d2) : {Hp.V.rc(f2, m, Hp.Fd(2n, m, p), _) == True{} : Bool};
              K.bool.and_l(Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d2, 0n)), Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d2, 0n)), hup))
            +hp3 = (%N.add_zero(d2) : {Hp.V.rc(f2, m, Hp.Fd(3n, m, p), _) == True{} : Bool};
              K.bool.and_r(Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d2, 0n)), Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d2, 0n)), hup))
            cp.aux_canon_eq(m, p, Mc.T.pair(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d1),
              Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d2), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2),
              b => u => Some{Bk.Term.Eql{a, b, u}}, b => u => Some{Bk.Term.Eql{C.Canon.term(a, d2), b, u}}, t, d2, d2, d2,
              b => u => ek => (%cp.some_eq(Bk.Term, Bk.Term.Eql{a, b, u}, t, ek) : {Some{Bk.Term.Eql{C.Canon.term(a, d2), C.Canon.term(b, d2), C.Canon.term(u, d2)}} == Some{C.Canon.term(_, d2)} : Maybe<&2, Bk.Term>}; {==}),
              b => ev => ih2(Hp.Fd(2n, m, p), d1, d2, b, hle, hp2, ev),
              u => ev => ih2(Hp.Fd(3n, m, p), d1, d2, u, hle, hp3, ev), ea)),
          hfac => cp.none_ne_some(Bk.Term,
            {Hp.V.aux(m, p, Mc.T.pair(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d2), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2),
              b => u => Some{Bk.Term.Eql{C.Canon.term(a, d2), b, u}}) == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>},
            t, cp.aux_chk_false_none(m, p, Mc.T.pair(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d1),
              b => u => Some{Bk.Term.Eql{a, b, u}}, hfac, ea))), eb)
    case 17n:
      +et = cp.some_eq(Bk.Term, Bk.Term.Rfl{}, t, eb)
      %et : {Some{Bk.Term.Rfl{}} == Some{C.Canon.term(_, d2)} : Maybe<&2, Bk.Term>}
      {==}
    case 18n:
      +p = Hp.Fd(3n, m, c)
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 18, cp.tg_eq_from_nat(Hp.Tg(m, c), 18, etg), {==}, hnb, hrc)
      +hr2 = (%N.add_zero(d2) : {Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), _) == True{} : Bool};
        K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, p, Nat.add(d2, 0n)), hu))
      +hrp = (%N.add_zero(d2) : {Hp.V.rc(1n+f2, m, p, _) == True{} : Bool};
        K.bool.and_r(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, p, Nat.add(d2, 0n)), hu))
      cp.vbind_canon(Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d2),
        e => Hp.V.aux(m, p, Mc.T.rwt_pf(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), 2n+d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d1), P => f => Some{Bk.Term.Rwt{e, P, f}}),
        e => Hp.V.aux(m, p, Mc.T.rwt_pf(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), 2n+d2), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), P => f => Some{Bk.Term.Rwt{e, P, f}}),
        t, d2, d2,
        e => ev => ih1(Hp.Fd(2n, m, c), d1, d2, e, hle, hr2, ev),
        e => ea => K.bool.case(Hp.V.aux.chk(m, p, Mc.T.rwt_pf()),
          {Hp.V.aux(m, p, Mc.T.rwt_pf(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), 2n+d2), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2),
            P => f => Some{Bk.Term.Rwt{C.Canon.term(e, d2), P, f}}) == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>},
          hac => (
            +hup = cp.rc_unfold_nonvar(f2, m, p, d2, Mc.T.rwt_pf(), cp.aux_chk_tg(m, p, Mc.T.rwt_pf(), hac), {==}, cp.aux_chk_nb(m, p, Mc.T.rwt_pf(), hac), hrp)
            +hp2 = (%cp.nat_add_2(d2) : {Hp.V.rc(f2, m, Hp.Fd(2n, m, p), _) == True{} : Bool};
              K.bool.and_l(Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d2, 2n)), Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d2, 0n)), hup))
            +hp3 = (%N.add_zero(d2) : {Hp.V.rc(f2, m, Hp.Fd(3n, m, p), _) == True{} : Bool};
              K.bool.and_r(Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d2, 2n)), Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d2, 0n)), hup))
            cp.aux_canon_eq(m, p, Mc.T.rwt_pf(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), 2n+d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d1),
              Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), 2n+d2), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2),
              P => f => Some{Bk.Term.Rwt{e, P, f}}, P => f => Some{Bk.Term.Rwt{C.Canon.term(e, d2), P, f}}, t, d2, 2n+d2, d2,
              P => f => ek => (%cp.some_eq(Bk.Term, Bk.Term.Rwt{e, P, f}, t, ek) : {Some{Bk.Term.Rwt{C.Canon.term(e, d2), C.Canon.term(P, 2n+d2), C.Canon.term(f, d2)}} == Some{C.Canon.term(_, d2)} : Maybe<&2, Bk.Term>}; {==}),
              P => ev => ih2(Hp.Fd(2n, m, p), 2n+d1, 2n+d2, P, hle, hp2, ev),
              f => ev => ih2(Hp.Fd(3n, m, p), d1, d2, f, hle, hp3, ev), ea)),
          hfac => cp.none_ne_some(Bk.Term,
            {Hp.V.aux(m, p, Mc.T.rwt_pf(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), 2n+d2), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2),
              P => f => Some{Bk.Term.Rwt{C.Canon.term(e, d2), P, f}}) == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>},
            t, cp.aux_chk_false_none(m, p, Mc.T.rwt_pf(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), 2n+d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d1),
              P => f => Some{Bk.Term.Rwt{e, P, f}}, hfac, ea))), eb)
    case 19n:
      cp.vword_canon(Hp.V.word.ok(Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), t, d2, eb)
    case 20n:
      +et = cp.some_eq(Bk.Term, Hp.V.u32(Hp.Fd(2n, m, c)), t, eb)
      %et : {Some{Hp.V.u32(Hp.Fd(2n, m, c))} == Some{C.Canon.term(_, d2)} : Maybe<&2, Bk.Term>}
      Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, Hp.V.u32(Hp.Fd(2n, m, c)), C.Canon.term(Hp.V.u32(Hp.Fd(2n, m, c)), d2),
        Equal.sym(Bk.Term, C.Canon.term(Hp.V.u32(Hp.Fd(2n, m, c)), d2), Hp.V.u32(Hp.Fd(2n, m, c)), cp.canon_u32(Hp.Fd(2n, m, c), d2)))
    case 21n:
      +et = cp.some_eq(Bk.Term, Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c))), t, eb)
      %et : {Some{Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c)))} == Some{C.Canon.term(_, d2)} : Maybe<&2, Bk.Term>}
      Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c))), C.Canon.term(Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c))), d2),
        Equal.sym(Bk.Term, C.Canon.term(Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c))), d2), Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c))), cp.canon_nat(U32.to_nat(Hp.Fd(2n, m, c)), d2)))
    case 22n:
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 22, cp.tg_eq_from_nat(Hp.Tg(m, c), 22, etg), {==}, hnb, hrc)
      +hr2 = (%N.add_zero(d2) : {Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), _) == True{} : Bool};
        K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 0n)), hu))
      +hr3 = (%N.add_zero(d2) : {Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), _) == True{} : Bool};
        K.bool.and_r(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 0n)), hu))
      cp.mk2_canon(h => tl => Hp.V.con(h, tl), Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), d1),
        Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d2), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), d2), t, d2, d2, d2,
        h => tl => {==}, h => ev => ih1(Hp.Fd(2n, m, c), d1, d2, h, hle, hr2, ev), tl => ev => ih1(Hp.Fd(3n, m, c), d1, d2, tl, hle, hr3, ev), eb)
    case 23n+_:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>}, t, eb)

def cp.aux_chk_false_none(+m: Cr.Cir.Cells, +p: U32, +tg: U32, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>,
  k: Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>, +hfac: {Hp.V.aux.chk(m, p, tg) == False{} : Bool},
  +e: {Hp.V.aux(m, p, tg, r1, r2, k) == Some{t} : Maybe<&2, Bk.Term>}, -t: Bk.Term) -> {None{} == Some{t} : Maybe<&2, Bk.Term>}:
  match r1 r2:
    case Some{a} Some{b}:
      %hfac : {Bool.pick(Maybe<&2, Bk.Term>, _, k(a, b), None{}) == Some{t} : Maybe<&2, Bk.Term>}
      e
    case None{} _:
      e
    case Some{_} None{}:
      e

def cp.aux_canon_eq(+m: Cr.Cir.Cells, +p: U32, +tg: U32, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>,
  +s1: Maybe<&2, Bk.Term>, +s2: Maybe<&2, Bk.Term>,
  k1: Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>, k2: Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>,
  +t: Bk.Term, +d: Nat, +d1: Nat, +d2: Nat,
  hk: @a: Bk.Term -> @b: Bk.Term -> {k1(a, b) == Some{t} : Maybe<&2, Bk.Term>} ->
    {k2(C.Canon.term(a, d1), C.Canon.term(b, d2)) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>},
  ih1: @a: Bk.Term -> {r1 == Some{a} : Maybe<&2, Bk.Term>} -> {s1 == Some{C.Canon.term(a, d1)} : Maybe<&2, Bk.Term>},
  ih2: @b: Bk.Term -> {r2 == Some{b} : Maybe<&2, Bk.Term>} -> {s2 == Some{C.Canon.term(b, d2)} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.aux(m, p, tg, r1, r2, k1) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.aux(m, p, tg, s1, s2, k2) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}:
  match r1 r2:
    case Some{+a} Some{+b}:
      K.bool.case(Hp.V.aux.chk(m, p, tg),
        {Hp.V.aux(m, p, tg, s1, s2, k2) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>},
        ht => (
          +ek = {(%ht : {Bool.pick(Maybe<&2, Bk.Term>, _, k1(a, b), None{}) == Some{t} : Maybe<&2, Bk.Term>}; e) : {k1(a, b) == Some{t} : Maybe<&2, Bk.Term>}}
          %Equal.sym(Maybe<&2, Bk.Term>, s1, Some{C.Canon.term(a, d1)}, ih1(a, {==})) :
            {Hp.V.aux(m, p, tg, _, s2, k2) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}
          %Equal.sym(Maybe<&2, Bk.Term>, s2, Some{C.Canon.term(b, d2)}, ih2(b, {==})) :
            {Hp.V.aux(m, p, tg, Some{C.Canon.term(a, d1)}, _, k2) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}
          %Equal.sym(Bool, Hp.V.aux.chk(m, p, tg), True{}, ht) :
            {Bool.pick(Maybe<&2, Bk.Term>, _, k2(C.Canon.term(a, d1), C.Canon.term(b, d2)), None{}) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}
          hk(a, b, ek)),
        hf => cp.none_ne_some(Bk.Term, {Hp.V.aux(m, p, tg, s1, s2, k2) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t,
          (%hf : {Bool.pick(Maybe<&2, Bk.Term>, _, k1(a, b), None{}) == Some{t} : Maybe<&2, Bk.Term>}; e)))
    case None{} _:
      cp.none_ne_some(Bk.Term, {Hp.V.aux(m, p, tg, s1, s2, k2) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Some{_} None{}:
      cp.none_ne_some(Bk.Term, {Hp.V.aux(m, p, tg, s1, s2, k2) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)

def cp.rc_var_or(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +d2: Nat, +t: Bk.Term,
  +et: {Hp.V.tag.of(Hp.Tg(m, c)) == Hp.V.tag(t) : U32},
  +hr: {Hp.V.rc(1n+f, m, c, d2) == True{} : Bool}) ->
  {Bool.or(U32.is_zero(Hp.Fv(m, c)), Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2)) == True{} : Bool}:
  K.bool.case(U32.is_zero(Hp.Tg(m, c)),
    {Bool.or(U32.is_zero(Hp.Fv(m, c)), Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2)) == True{} : Bool},
    ht => (%ht : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2),
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}; hr),
    hf => K.bool.case(U32.is_zero(Hp.Fv(m, c)),
      {Bool.or(U32.is_zero(Hp.Fv(m, c)), Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2)) == True{} : Bool},
      hz => K.bool.or_l(U32.is_zero(Hp.Fv(m, c)), Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2), hz),
      hnz => cp.rc_var_or_nonvar(t, Hp.Tg(m, c), et, hf,
        {Bool.or(U32.is_zero(Hp.Fv(m, c)), Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2)) == True{} : Bool})))

def cp.rc_var_or_nonvar(t: Bk.Term, +tg: U32, +et: {Hp.V.tag.of(tg) == Hp.V.tag(t) : U32},
  +hf: {U32.is_zero(tg) == False{} : Bool}, -G: Type) -> G:
  TODO

def cp.view_canon_down(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d1: Nat, +d2: Nat, +t: Bk.Term,
  +hle: {Nat.is_le(d2, d1) == True{} : Bool},
  +hrc: {Hp.V.rc(g, m, c, d2) == True{} : Bool},
  +ev: {Hp.V.tm(g, x, m, c, d1) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.tm(g, x, m, c, d2) == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>}:
  match g:
    case 0n:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>}, t, ev)
    case 1n:
      cp.vkeep_inv(U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d1, Hp.V.quan(Hp.Qn(m, c)), e => None{}, e => None{}, tg => a => b => k => None{}),
        x, m, c, d1, t, {Hp.V.tm(1n, x, m, c, d2) == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>}, ev,
        hz => eb => hc => (
          +eb2 = cp.vbuild_canon_1(U32.to_nat(Hp.Tg(m, c)), x, m, c, d1, d2, t, {==}, hle, hrc, eb)
          +hc2 = cp.chk_canon_full(1n, x, m, c, d1, d2, t, hle, hrc, hc, ev)
          cp.vkeep_intro(U32.is_zero(c),
            Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d2, Hp.V.quan(Hp.Qn(m, c)), e => None{}, e => None{}, tg => a => b => k => None{}),
            x, m, c, d2, C.Canon.term(t, d2), hz, eb2, hc2)))
    case 2n++f2:
      cp.vkeep_inv(U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d1, Hp.V.quan(Hp.Qn(m, c)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), e),
          tg => e1 => e2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), e1),
            Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), e2), k)),
        x, m, c, d1, t, {Hp.V.tm(2n+f2, x, m, c, d2) == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>}, ev,
        hz => eb => hc => (
          +eb2 = cp.vbuild_canon_2(U32.to_nat(Hp.Tg(m, c)), f2, x, m, c, d1, d2, t, {==}, cp.chk_not_build(x, m, c, d1, t, hc), hle, hrc,
            u => a1 => a2 => tm => hl => hr => ev1 => cp.view_canon_down(1n+f2, x, m, u, a1, a2, tm, hl, hr, ev1),
            u => a1 => a2 => tm => hl => hr => ev2 => cp.view_canon_down(f2, x, m, u, a1, a2, tm, hl, hr, ev2), eb)
          +hc2 = cp.chk_canon_full(2n+f2, x, m, c, d1, d2, t, hle, hrc, hc, ev)
          cp.vkeep_intro(U32.is_zero(c),
            Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d2, Hp.V.quan(Hp.Qn(m, c)),
              e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
              e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), e),
              tg => e1 => e2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), e1),
                Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), e2), k)),
            x, m, c, d2, C.Canon.term(t, d2), hz, eb2, hc2)))

# Sharing lemma (for both Fn.copy fast path 1 and Fn.copy.part)
# ------------------------------------------------------------

def cp.ag_terms_len(es: List<&2, A.Ag>) -> {List.length(&2, Bk.Term, A.Ag.terms(es)) == List.length(&2, A.Ag, es) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{A.Ag{_, _, _}, rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Bk.Term, A.Ag.terms(rest)), List.length(&2, A.Ag, rest), cp.ag_terms_len(rest))

def cp.share_view(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d0: Nat, +cj: Nat, +u: Bk.Term, +es: List<&2, A.Ag>,
  +hfv: {U32.is_lt(Hp.Fv(m, c), 524287) == True{} : Bool},
  +hle: {Nat.is_le(U32.to_nat(Hp.Fv(m, c)), cj) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, es), d0) || Hp.Fl(m, c, Mc.F.static()) == True{} : Bool},
  +ev: {Hp.V.tm(g, x, m, c, Nat.add(d0, cj)) == Some{u} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.tm(g, x, m, c, cj) == Some{C.Canon.term(El.Term.subst(u, A.Ag.terms(es), cj), cj)} : Maybe<&2, Bk.Term>}:
  +hrc = Hp.view.rc_fv(g, x, m, c, cj, Nat.add(d0, cj), u, hfv, hle, ev)
  +ts = A.Ag.terms(es)
  cp.or_elim(Nat.is_le(List.length(&2, A.Ag, es), d0), Hp.Fl(m, c, Mc.F.static()),
    {Hp.V.tm(g, x, m, c, cj) == Some{C.Canon.term(El.Term.subst(u, ts, cj), cj)} : Maybe<&2, Bk.Term>}, hds,
    hd => (
      +eu = cp.view_canon_down(g, x, m, c, Nat.add(d0, cj), cj, u,
        cp.fromT(Nat.is_le(cj, Nat.add(d0, cj)), N.le_add_l(d0, cj)), hrc, ev)
      +u1 = C.Canon.term(u, cj)
      +hcan = Hp.view.canon(g, x, m, c, cj, u1, hrc, eu)
      +esh = Hp.view.deeper(g, x, m, c, cj, d0, u1, hrc, eu)
      +esh2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, c, Nat.add(d0, cj)), Hp.V.tm(g, x, m, c, Nat.add(cj, d0)), Some{El.Term.shift(u1, d0, cj)},
        Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(g, x, m, c, z), Nat.add(d0, cj), Nat.add(cj, d0), Z.add.comm(d0, cj)), esh)
      +eq_u = cp.some_eq(Bk.Term, u, El.Term.shift(u1, d0, cj), Equal.trans(Maybe<&2, Bk.Term>, Some{u}, Hp.V.tm(g, x, m, c, Nat.add(d0, cj)), Some{El.Term.shift(u1, d0, cj)},
        Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, c, Nat.add(d0, cj)), Some{u}, ev), esh2))
      +hts = Equal.trans(Bool, Nat.is_le(List.length(&2, Bk.Term, ts), d0), Nat.is_le(List.length(&2, A.Ag, es), d0), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(z, d0), List.length(&2, Bk.Term, ts), List.length(&2, A.Ag, es), cp.ag_terms_len(es)), hd)
      +esub = Equal.trans(Bk.Term, C.Canon.term(El.Term.subst(u, ts, cj), cj), C.Canon.term(El.Term.subst(El.Term.shift(u1, d0, cj), ts, cj), cj), u1,
        Equal.cong(Bk.Term, Bk.Term, z => C.Canon.term(El.Term.subst(z, ts, cj), cj), u, El.Term.shift(u1, d0, cj), eq_u),
        C.canon.subst_below(u1, ts, d0, cj, hcan, hts))
      Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, c, cj), Some{u1}, Some{C.Canon.term(El.Term.subst(u, ts, cj), cj)},
        eu, Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, u1, C.Canon.term(El.Term.subst(u, ts, cj), cj),
          Equal.sym(Bk.Term, C.Canon.term(El.Term.subst(u, ts, cj), cj), u1, esub)))),
    hs => (
      +ev2 = Hp.view.static(g, x, m, c, Nat.add(d0, cj), cj, u, hs, ev)
      +hcl = Hp.view.closed(g, x, m, c, Nat.add(d0, cj), cj, u, hs, hrc, ev)
      +esub = C.canon.subst_closed(u, ts, cj, hcl)
      Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, c, cj), Some{u}, Some{C.Canon.term(El.Term.subst(u, ts, cj), cj)},
        ev2, Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, u, C.Canon.term(El.Term.subst(u, ts, cj), cj),
          Equal.sym(Bk.Term, C.Canon.term(El.Term.subst(u, ts, cj), cj), u, esub)))))

# =============================================================================
# Section 3: Helper-Function Execution & with_regs Combinators
# =============================================================================

def cp.with_regs(st: Cr.Cir.State, +regs: List<&2, U32>) -> Cr.Cir.State:
  match st:
    case Cr.Cir.State{_, cells, free, next, first, image, pages, limit, input, out, outn}:
      Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}

def cp.with_regs_self(st: Cr.Cir.State) -> {cp.with_regs(st, Lg.St.regs(st)) == st : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def cp.with_regs_set(st: Cr.Cir.State, +r: Nat, +v: U32, +regs: List<&2, U32>) ->
  {cp.with_regs(Lg.St.set(st, r, v), regs) == cp.with_regs(st, regs) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def cp.with_regs_store(st: Cr.Cir.State, +k: Nat, +c: U32, +v: U32, +regs: List<&2, U32>) ->
  {cp.with_regs(Lg.St.store(st, k, c, v), regs) == Lg.St.store(cp.with_regs(st, regs), k, c, v) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def cp.with_regs_release(st: Cr.Cir.State, +c: U32, +regs: List<&2, U32>) ->
  {cp.with_regs(Lg.St.release(st, c), regs) == Lg.St.release(cp.with_regs(st, regs), c) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def cp.with_regs_cells(st: Cr.Cir.State, +regs: List<&2, U32>) -> {Lg.St.cells(cp.with_regs(st, regs)) == Lg.St.cells(st) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def cp.with_regs_free(st: Cr.Cir.State, +regs: List<&2, U32>) -> {Lg.St.free(cp.with_regs(st, regs)) == Lg.St.free(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def cp.with_regs_next(st: Cr.Cir.State, +regs: List<&2, U32>) -> {Lg.St.next(cp.with_regs(st, regs)) == Lg.St.next(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def cp.with_regs_is_cell(st: Cr.Cir.State, +c: U32, +regs: List<&2, U32>) ->
  {Lg.St.is_cell(cp.with_regs(st, regs), c) == Lg.St.is_cell(st, c) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def cp.with_regs_lim(st: Cr.Cir.State, +regs: List<&2, U32>) -> {Lg.Lim(cp.with_regs(st, regs)) == Lg.Lim(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def cp.with_regs_stat(st: Cr.Cir.State, +regs: List<&2, U32>) -> {R.Stat(cp.with_regs(st, regs)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def cp.with_regs_fixed(st: Cr.Cir.State, +regs: List<&2, U32>) -> {Lg.St.fixed(cp.with_regs(st, regs)) == Lg.St.fixed(st) : Lg.St.Fixed}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

# Generic Cir.Stmt.call lifting rule for Lg.Tot.go (handles FN.copy and FN.copy_slow)
# -----------------------------------------------------------------------------------

def cp.tot_call_out(r: Cr.Cir.Out, +ret: List<&2, Cr.Cir.Expr>, +oom: List<&2, U32>,
  +caller_regs: List<&2, U32>, +dsts: List<&2, Nat>, +oom_zero: Bool, +lim: Nat, +b: Nat,
  -Q_body: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type,
  +hoom_ok: {oom_zero && Nat.is_eq(List.length(&2, U32, oom), List.length(&2, Nat, dsts)) &&
    Cr.Cir.call.is_oom_vals(True{}, oom) && Cr.Cir.regs.all_in(List.length(&2, U32, caller_regs), dsts) == True{} : Bool},
  hret: @+st2: Cr.Cir.State -> Q_body(st2) ->
    &vs:List<&2, U32> -> &regs2:List<&2, U32> ->
      {Cr.Cir.eval.many(True{}, ret, st2) == Some{vs} : Maybe<&2, List<&2, U32>>} &
      ({Cr.Cir.regs.set_many(caller_regs, dsts, vs) == Some{regs2} : Maybe<&2, List<&2, U32>>} &
       ({Cr.Cir.call.is_oom_vals(oom_zero, vs) == False{} : Bool} & Q(cp.with_regs(st2, regs2)))),
  hok: Lg.Ok(r, lim, b, Q_body, Lg.No)) ->
  Lg.Ok(Cr.Cir.exec.call.done(r, ret, oom, caller_regs, dsts, oom_zero), lim, b, Q, Lg.No):
  match r:
    case Cr.Cir.Out.next{+st2}:
      cp.tot_call_ret_step(st2, ret, caller_regs, dsts, oom_zero, lim, b, Q, hret(st2, hok))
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

def cp.tot_call_ret_step(st2: Cr.Cir.State, +ret: List<&2, Cr.Cir.Expr>, +caller_regs: List<&2, U32>,
  +dsts: List<&2, Nat>, +oom_zero: Bool, +lim: Nat, +b: Nat, -Q: Cr.Cir.State -> Type,
  p: &vs:List<&2, U32> -> &regs2:List<&2, U32> ->
    {Cr.Cir.eval.many(True{}, ret, st2) == Some{vs} : Maybe<&2, List<&2, U32>>} &
    ({Cr.Cir.regs.set_many(caller_regs, dsts, vs) == Some{regs2} : Maybe<&2, List<&2, U32>>} &
     ({Cr.Cir.call.is_oom_vals(oom_zero, vs) == False{} : Bool} & Q(cp.with_regs(st2, regs2))))) ->
  Lg.Ok(Cr.Cir.exec.call.ret(Cr.Cir.eval.many(True{}, ret, st2), caller_regs, dsts, oom_zero, st2), lim, b, Q, Lg.No):
  match st2 p:
    case Cr.Cir.State{_, cells2, free2, next2, first2, image2, pages2, limit2, input2, out2, outn2} Tuple{+vs, Tuple{+regs2, Tuple{ev, Tuple{eset, Tuple{enoom, hq}}}}}:
      +s2 = {Cr.Cir.State{Lg.St.regs(st2), cells2, free2, next2, first2, image2, pages2, limit2, input2, out2, outn2} : Cr.Cir.State}
      %Equal.sym(Maybe<&2, List<&2, U32>>, Cr.Cir.eval.many(True{}, ret, st2), Some{vs}, ev) :
        Lg.Ok(Cr.Cir.exec.call.ret(_, caller_regs, dsts, oom_zero, st2), lim, b, Q, Lg.No)
      %Equal.sym(Maybe<&2, List<&2, U32>>, Cr.Cir.regs.set_many(caller_regs, dsts, vs), Some{regs2}, eset) :
        Lg.Ok(Cr.Cir.exec.call.store(_, oom_zero, vs, st2), lim, b, Q, Lg.No)
      %Equal.sym(Bool, Cr.Cir.call.is_oom_vals(oom_zero, vs), False{}, enoom) :
        Lg.Ok(Cr.Cir.exec.call.oom_check(_, Cr.Cir.State{regs2, cells2, free2, next2, first2, image2, pages2, limit2, input2, out2, outn2}), lim, b, Q, Lg.No)
      hq

def cp.tot_call(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +fn: U32, +args: List<&2, Cr.Cir.Expr>,
  +dsts: List<&2, Nat>, +oom_zero: Bool, st: Cr.Cir.State, +b: Nat,
  +p: Nat, +regs: Nat, +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>, +oom: List<&2, U32>, +vals: List<&2, U32>,
  -Q_body: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type,
  +hfn: {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)) == Some{Cr.Cir.Func{p, regs, body, ret, oom}} : Maybe<&2, Cr.Cir.Func>},
  +heval: {Cr.Cir.eval.many(in_func, args, st) == Some{vals} : Maybe<&2, List<&2, U32>>},
  +hok_sig: {Nat.is_eq(List.length(&2, U32, vals), p) && Nat.is_le(p, regs) &&
    Nat.is_eq(List.length(&2, Cr.Cir.Expr, ret), List.length(&2, Nat, dsts)) == True{} : Bool},
  +hoom_ok: {oom_zero && Nat.is_eq(List.length(&2, U32, oom), List.length(&2, Nat, dsts)) &&
    Cr.Cir.call.is_oom_vals(True{}, oom) && Cr.Cir.regs.all_in(Lg.St.nregs(st), dsts) == True{} : Bool},
  tbody: Lg.Tot.go(funcs, True{}, body, cp.with_regs(st, List.append(&2, U32, vals, List.replicate(U32, Nat.sub(regs, p), 0))), b, Q_body, Lg.No),
  hret: @+st2: Cr.Cir.State -> Q_body(st2) ->
    &vs:List<&2, U32> -> &regs2:List<&2, U32> ->
      {Cr.Cir.eval.many(True{}, ret, st2) == Some{vs} : Maybe<&2, List<&2, U32>>} &
      ({Cr.Cir.regs.set_many(Lg.St.regs(st), dsts, vs) == Some{regs2} : Maybe<&2, List<&2, U32>>} &
       ({Cr.Cir.call.is_oom_vals(oom_zero, vs) == False{} : Bool} & Q(cp.with_regs(st2, regs2))))) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.call{fn, args, dsts, oom_zero}, st, b, Q, Lg.No):
  match st tbody:
    case Cr.Cir.State{+caller_regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn} Tuple{+fb, hokb}:
      +s0 = {Cr.Cir.State{caller_regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +callee_regs = List.append(&2, U32, vals, List.replicate(U32, Nat.sub(regs, p), 0))
      +callee_st = {Cr.Cir.State{callee_regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +res = {(%Equal.sym(Maybe<&2, Cr.Cir.Func>, List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)), Some{Cr.Cir.Func{p, regs, body, ret, oom}}, hfn) :
        Lg.Ok(Cr.Cir.exec.call.of(_, Cr.Cir.eval.many(in_func, args, s0), dsts, oom_zero, s0, bd => cst => Cr.Cir.exec.go(fb, funcs, True{}, bd, cst)), Lg.Lim(s0), b, Q, Lg.No);
        %Equal.sym(Maybe<&2, List<&2, U32>>, Cr.Cir.eval.many(in_func, args, s0), Some{vals}, heval) :
        Lg.Ok(Cr.Cir.exec.call.of(Some{Cr.Cir.Func{p, regs, body, ret, oom}}, _, dsts, oom_zero, s0, bd => cst => Cr.Cir.exec.go(fb, funcs, True{}, bd, cst)), Lg.Lim(s0), b, Q, Lg.No);
        %Equal.sym(Bool, Nat.is_eq(List.length(&2, U32, vals), p) && Nat.is_le(p, regs) && Nat.is_eq(List.length(&2, Cr.Cir.Expr, ret), List.length(&2, Nat, dsts)), True{}, hok_sig) :
        Lg.Ok(Cr.Cir.exec.call.run(_, p, regs, body, ret, oom, vals, dsts, oom_zero, s0, bd => cst => Cr.Cir.exec.go(fb, funcs, True{}, bd, cst)), Lg.Lim(s0), b, Q, Lg.No);
        cp.tot_call_out(Cr.Cir.exec.go(fb, funcs, True{}, body, callee_st), ret, oom, caller_regs, dsts, oom_zero, Lg.Lim(s0), b, Q_body, Q, hoom_ok, hret, hokb)) :
        Lg.Ok(Cr.Cir.exec.go(1n+fb, funcs, in_func, Cr.Cir.Stmt.call{fn, args, dsts, oom_zero}, s0), Lg.Lim(s0), b, Q, Lg.No)}
      (1n+fb, res)

# Direct WP steppers for in_func = True (set, store, make, release, if, when)
# ---------------------------------------------------------------------------

def cp.wp_set(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +r: Nat, +e: Cr.Cir.Expr, st: Cr.Cir.State, +b: Nat,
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

def cp.wp_store(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +k: Nat, +ec: Cr.Cir.Expr, +ev: Cr.Cir.Expr, st: Cr.Cir.State, +b: Nat,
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

# placeholder for incremental check
def R.copy.spec(extra, x, st, L, rs, fs, chs, wt, c, t, ce, es, hs, hc, he, hb):
  TODO
