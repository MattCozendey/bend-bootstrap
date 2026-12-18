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
import ../image/impl.bend as IP
import ./nth.bend as RN
import ./prims.bend as PR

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

# Gives both parts of a computed pair to k, each reusable (a match cannot scrutinize a computed value).
def cp.pair_use(-A: Data, -B: Data, -G: Type, p: A & B, k: @+a: A -> @+b: B -> G) -> G:
  match p:
    case Tuple{+a, +b}:
      k(a, b)

# Gives the three parts of a computed triple to k, each reusable.
def cp.triple_use(-A: Data, -B: Data, -C: Data, -G: Type, p: A & (B & C), k: @+a: A -> @+b: B -> @+c: C -> G) -> G:
  match p:
    case Tuple{+a, r}:
      cp.pair_use(B, C, G, r, b => c => k(a, b, c))

# The first part of a computed pair.
def cp.fst(-A: Data, -B: Data, p: A & B) -> A:
  match p:
    case Tuple{+a, _}:
      a

# The second part of a computed pair.
def cp.snd(-A: Data, -B: Data, p: A & B) -> B:
  match p:
    case Tuple{_, +b}:
      b

# The parts of a computed triple.
def cp.fst3(-A: Data, -B: Data, -C: Data, p: A & (B & C)) -> A:
  match p:
    case Tuple{+a, _}:
      a

def cp.snd3(-A: Data, -B: Data, -C: Data, p: A & (B & C)) -> B:
  match p:
    case Tuple{_, r}:
      cp.fst(B, C, r)

def cp.thd3(-A: Data, -B: Data, -C: Data, p: A & (B & C)) -> C:
  match p:
    case Tuple{_, r}:
      cp.snd(B, C, r)

# Gives the witness of a computed `Some` and its equation to k.
def cp.some_use(-r: Maybe<&2, Bk.Term>, -G: Type, p: (&u:Bk.Term -> {r == Some{u} : Maybe<&2, Bk.Term>}),
  k: @+u: Bk.Term -> @+eu: {r == Some{u} : Maybe<&2, Bk.Term>} -> G) -> G:
  match p:
    case Tuple{u, eu}:
      k(u, eu)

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

def cp.leaf_ok_canon(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d1: Nat, +d2: Nat, t: Bk.Term,
  +hle: {Nat.is_le(d2, d1) == True{} : Bool},
  hrv: @+i: Nat -> {t == Bk.Term.Var{i} : Bk.Term} ->
    {Bool.or(U32.is_zero(Hp.Fv(m, c)), Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2)) == True{} : Bool},
  +hl: {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d1, t) == True{} : Bool}) ->
  {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d2, C.Canon.term(t, d2)) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      +hrv0 = hrv(i, {==})
      K.bool.case(U32.is_zero(Hp.Fv(m, c)),
        {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d2, C.Canon.term(Bk.Term.Var{i}, d2)) == True{} : Bool},
        hz => (
          +hlz = {(%hz : {Bool.pick(Bool, _, Nat.is_eq(i, d1), Nat.is_eq(i, U32.to_nat(Hp.Fd(2n, m, c)))) == True{} : Bool}; hl) : {Nat.is_eq(i, d1) == True{} : Bool}}
          +ei = K.nat.is_eq_ok(i, d1, hlz)
          +hnl = cp.nat_lt_false_of_le(d1, d2, hle)
          %Equal.sym(Bool, U32.is_zero(Hp.Fv(m, c)), True{}, hz) :
            {Bool.pick(Bool, _, Nat.is_eq(C.Canon.var(Nat.is_lt(i, d2), i, d2), d2), Nat.is_eq(C.Canon.var(Nat.is_lt(i, d2), i, d2), U32.to_nat(Hp.Fd(2n, m, c)))) == True{} : Bool}
          %Equal.sym(Nat, i, d1, ei) : {Nat.is_eq(C.Canon.var(Nat.is_lt(_, d2), _, d2), d2) == True{} : Bool}
          %Equal.sym(Bool, Nat.is_lt(d1, d2), False{}, hnl) : {Nat.is_eq(C.Canon.var(_, d1, d2), d2) == True{} : Bool}
          K.nat.is_eq_refl(d2)),
        hnz => (
          +hlz = {(%hnz : {Bool.pick(Bool, _, Nat.is_eq(i, d1), Nat.is_eq(i, U32.to_nat(Hp.Fd(2n, m, c)))) == True{} : Bool}; hl) : {Nat.is_eq(i, U32.to_nat(Hp.Fd(2n, m, c))) == True{} : Bool}}
          +ei = K.nat.is_eq_ok(i, U32.to_nat(Hp.Fd(2n, m, c)), hlz)
          +hlt = {(%hnz : {Bool.or(_, Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2)) == True{} : Bool}; hrv0) : {Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2) == True{} : Bool}}
          %Equal.sym(Bool, U32.is_zero(Hp.Fv(m, c)), False{}, hnz) :
            {Bool.pick(Bool, _, Nat.is_eq(C.Canon.var(Nat.is_lt(i, d2), i, d2), d2), Nat.is_eq(C.Canon.var(Nat.is_lt(i, d2), i, d2), U32.to_nat(Hp.Fd(2n, m, c)))) == True{} : Bool}
          %Equal.sym(Nat, i, U32.to_nat(Hp.Fd(2n, m, c)), ei) : {Nat.is_eq(C.Canon.var(Nat.is_lt(_, d2), _, d2), U32.to_nat(Hp.Fd(2n, m, c))) == True{} : Bool}
          %Equal.sym(Bool, Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2), True{}, hlt) : {Nat.is_eq(C.Canon.var(_, U32.to_nat(Hp.Fd(2n, m, c)), d2), U32.to_nat(Hp.Fd(2n, m, c))) == True{} : Bool}
          K.nat.is_eq_refl(U32.to_nat(Hp.Fd(2n, m, c)))))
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

def cp.vtag_of_zero(+tg: U32, +e: {Hp.V.tag.of(tg) == 0 : U32}) -> {tg == 0 : U32}:
  K.bool.case(U32.is_le(19, tg) && U32.is_le(tg, 22), {tg == 0 : U32},
    ht => (
      +e10 = {(%ht : {Bool.pick(U32, _, 10, tg) == 0 : U32}; e) : {10 == 0 : U32}}
      K.bool.tf({tg == 0 : U32}, Equal.cong(U32, Bool, z => U32.is_eq(z, 10), 10, 0, e10))),
    hf => (%hf : {Bool.pick(U32, _, 10, tg) == 0 : U32}; e))

def cp.chk_canon_full(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d1: Nat, +d2: Nat, +t: Bk.Term,
  +hle: {Nat.is_le(d2, d1) == True{} : Bool},
  +hrc: {Hp.V.rc(1n+f, m, c, d2) == True{} : Bool},
  +hc: {Hp.V.chk(x, m, c, d1, t) == True{} : Bool},
  +ev: {Hp.V.tm(1n+f, x, m, c, d1) == Some{t} : Maybe<&2, Bk.Term>}) ->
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
  +hl2 = cp.leaf_ok_canon(x, m, c, d1, d2, t, hle,
    i => evar => (
      +et0 = cp.vtag_of_zero(Hp.Tg(m, c),
        Equal.trans(U32, Hp.V.tag.of(Hp.Tg(m, c)), Hp.V.tag(t), 0,
          Hp.view.tag(1n+f, x, m, c, d1, t, ev), Equal.cong(Bk.Term, U32, z => Hp.V.tag(z), t, Bk.Term.Var{i}, evar)))
      (%et0 : {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2),
        Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d2, Hs.Tbl.bind(_, 2n)))) &&
        Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d2, Hs.Tbl.bind(_, 3n))))) == True{} : Bool}; hrc)),
    hlf)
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

def cp.aux_chk_false_none(+m: Cr.Cir.Cells, +p: U32, +tg: U32, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>,
  k: Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>, -t: Bk.Term, +hfac: {Hp.V.aux.chk(m, p, tg) == False{} : Bool},
  +e: {Hp.V.aux(m, p, tg, r1, r2, k) == Some{t} : Maybe<&2, Bk.Term>}) -> {None{} == Some{t} : Maybe<&2, Bk.Term>}:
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
  ih: @+a: Bk.Term -> @+e1: {r == Some{a} : Maybe<&2, Bk.Term>} -> {s == Some{C.Canon.term(a, d1)} : Maybe<&2, Bk.Term>},
  hk: @+a: Bk.Term -> @+e2: {k1(a) == Some{t} : Maybe<&2, Bk.Term>} -> {k2(C.Canon.term(a, d1)) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.bind(r, k1) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.bind(s, k2) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}:
  match r:
    case Some{+a}:
      %Equal.sym(Maybe<&2, Bk.Term>, s, Some{C.Canon.term(a, d1)}, ih(a, {==})) :
        {Hp.V.bind(_, k2) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}
      hk(a, e)
    case None{}:
      cp.none_ne_some(Bk.Term, {Hp.V.bind(s, k2) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)

def cp.vref_term_canon(u: Bk.Term, +t: Bk.Term, +d: Nat,
  +e: {Hp.V.ref(True{}, Some{u}) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.ref(True{}, Some{u}) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}:
  match u:
    case Bk.Term.Ref{+k}:
      +et = cp.some_eq(Bk.Term, Bk.Term.Ref{k}, t, e)
      %et : {Some{Bk.Term.Ref{k}} == Some{C.Canon.term(_, d)} : Maybe<&2, Bk.Term>}
      {==}
    case Bk.Term.Var{_}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Ann{_, _}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Let{_, _, _}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Typ{_}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Min{_, _}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.All{_, _, _}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Lam{_, _}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.App{_, _, _}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Sig{_, _, _}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Tup{_, _, _}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Prj{_}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Enu{_}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Lab{_}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Mat{_, _, _}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Efq{}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Eql{_, _, _}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Rfl{}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Rwt{_, _, _}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)

def cp.vref_canon(inside: Bool, r: Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat,
  +e: {Hp.V.ref(inside, r) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.ref(inside, r) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}:
  match inside r:
    case True{} Some{u}:
      cp.vref_term_canon(u, t, d, e)
    case True{} None{}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case False{} _:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)

def cp.venu_term_canon(u: Bk.Term, +t: Bk.Term, +d: Nat,
  +e: {Hp.V.enu(True{}, Some{u}) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.enu(True{}, Some{u}) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}:
  match u:
    case Bk.Term.Enu{+ks}:
      +et = cp.some_eq(Bk.Term, Bk.Term.Enu{ks}, t, e)
      %et : {Some{Bk.Term.Enu{ks}} == Some{C.Canon.term(_, d)} : Maybe<&2, Bk.Term>}
      {==}
    case Bk.Term.Var{_}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Ref{_}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Ann{_, _}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Let{_, _, _}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Typ{_}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Min{_, _}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.All{_, _, _}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Lam{_, _}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.App{_, _, _}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Sig{_, _, _}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Tup{_, _, _}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Prj{_}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Lab{_}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Mat{_, _, _}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Efq{}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Eql{_, _, _}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Rfl{}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Bk.Term.Rwt{_, _, _}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)

def cp.venu_canon(inside: Bool, r: Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat,
  +e: {Hp.V.enu(inside, r) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.enu(inside, r) == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}:
  match inside r:
    case True{} Some{u}:
      cp.venu_term_canon(u, t, d, e)
    case True{} None{}:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case False{} _:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d)} : Maybe<&2, Bk.Term>}, t, e)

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

def cp.rc_add0(+f: Nat, +m: Cr.Cir.Cells, +u: U32, +d: Nat,
  +h: {Hp.V.rc(f, m, u, Nat.add(d, 0n)) == True{} : Bool}) -> {Hp.V.rc(f, m, u, d) == True{} : Bool}:
  %N.add_zero(d) : {Hp.V.rc(f, m, u, _) == True{} : Bool}
  h

def cp.rc_add1(+f: Nat, +m: Cr.Cir.Cells, +u: U32, +d: Nat,
  +h: {Hp.V.rc(f, m, u, Nat.add(d, 1n)) == True{} : Bool}) -> {Hp.V.rc(f, m, u, 1n+d) == True{} : Bool}:
  %cp.nat_add_1(d) : {Hp.V.rc(f, m, u, _) == True{} : Bool}
  h

def cp.rc_add2(+f: Nat, +m: Cr.Cir.Cells, +u: U32, +d: Nat,
  +h: {Hp.V.rc(f, m, u, Nat.add(d, 2n)) == True{} : Bool}) -> {Hp.V.rc(f, m, u, 2n+d) == True{} : Bool}:
  %cp.nat_add_2(d) : {Hp.V.rc(f, m, u, _) == True{} : Bool}
  h

def cp.vbuild_canon_2(tag: Nat, +f2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d1: Nat, +d2: Nat, +t: Bk.Term,
  +etg: {U32.to_nat(Hp.Tg(m, c)) == tag : Nat},
  +hnb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
  +hle: {Nat.is_le(d2, d1) == True{} : Bool},
  +hrc: {Hp.V.rc(2n+f2, m, c, d2) == True{} : Bool},
  ih1a: @+u: U32 -> @+a1: Nat -> @+a2: Nat -> @+tm: Bk.Term ->
    @+hl: {Nat.is_le(a2, a1) == True{} : Bool} ->
    @+hr: {Hp.V.rc(1n+f2, m, u, a2) == True{} : Bool} ->
    @+ev: {Hp.V.tm(1n+f2, x, m, u, a1) == Some{tm} : Maybe<&2, Bk.Term>} ->
    {Hp.V.tm(1n+f2, x, m, u, a2) == Some{C.Canon.term(tm, a2)} : Maybe<&2, Bk.Term>},
  ih1b: @+u: U32 -> @+a1: Nat -> @+a2: Nat -> @+tm: Bk.Term ->
    @+hl: {Nat.is_le(a2, a1) == True{} : Bool} ->
    @+hr: {Hp.V.rc(1n+f2, m, u, a2) == True{} : Bool} ->
    @+ev: {Hp.V.tm(1n+f2, x, m, u, a1) == Some{tm} : Maybe<&2, Bk.Term>} ->
    {Hp.V.tm(1n+f2, x, m, u, a2) == Some{C.Canon.term(tm, a2)} : Maybe<&2, Bk.Term>},
  ih2a: @+u: U32 -> @+a1: Nat -> @+a2: Nat -> @+tm: Bk.Term ->
    @+hl: {Nat.is_le(a2, a1) == True{} : Bool} ->
    @+hr: {Hp.V.rc(f2, m, u, a2) == True{} : Bool} ->
    @+ev: {Hp.V.tm(f2, x, m, u, a1) == Some{tm} : Maybe<&2, Bk.Term>} ->
    {Hp.V.tm(f2, x, m, u, a2) == Some{C.Canon.term(tm, a2)} : Maybe<&2, Bk.Term>},
  ih2b: @+u: U32 -> @+a1: Nat -> @+a2: Nat -> @+tm: Bk.Term ->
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
      +hr2 = cp.rc_add0(1n+f2, m, Hp.Fd(2n, m, c), d2, K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 0n)), hu))
      +hr3 = cp.rc_add0(1n+f2, m, Hp.Fd(3n, m, c), d2, K.bool.and_r(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 0n)), hu))
      cp.mk2_canon(a => b => Bk.Term.Ann{a, b}, Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), d1),
        Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d2), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), d2), t, d2, d2, d2,
        a => b => {==}, a => ev => ih1a(Hp.Fd(2n, m, c), d1, d2, a, hle, hr2, ev), b => ev => ih1b(Hp.Fd(3n, m, c), d1, d2, b, hle, hr3, ev), eb)
    case 3n:
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 3, cp.tg_eq_from_nat(Hp.Tg(m, c), 3, etg), {==}, hnb, hrc)
      +hr2 = cp.rc_add0(1n+f2, m, Hp.Fd(2n, m, c), d2, K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 1n)), hu))
      +hr3 = cp.rc_add1(1n+f2, m, Hp.Fd(3n, m, c), d2, K.bool.and_r(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 1n)), hu))
      cp.mk2_canon(a => b => Bk.Term.Let{Hp.V.quan(Hp.Qn(m, c)), a, b}, Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), 1n+d1),
        Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d2), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), 1n+d2), t, d2, d2, 1n+d2,
        a => b => {==}, a => ev => ih1a(Hp.Fd(2n, m, c), d1, d2, a, hle, hr2, ev), b => ev => ih1b(Hp.Fd(3n, m, c), 1n+d1, 1n+d2, b, hle, hr3, ev), eb)
    case 4n:
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 4, cp.tg_eq_from_nat(Hp.Tg(m, c), 4, etg), {==}, hnb, hrc)
      +hr2 = cp.rc_add0(1n+f2, m, Hp.Fd(2n, m, c), d2, K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), True{}, hu))
      cp.mk1_canon(a => Bk.Term.Typ{a}, Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d2), t, d2, d2,
        a => {==}, a => ev => ih1a(Hp.Fd(2n, m, c), d1, d2, a, hle, hr2, ev), eb)
    case 5n:
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 5, cp.tg_eq_from_nat(Hp.Tg(m, c), 5, etg), {==}, hnb, hrc)
      +hr2 = cp.rc_add0(1n+f2, m, Hp.Fd(2n, m, c), d2, K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 0n)), hu))
      +hr3 = cp.rc_add0(1n+f2, m, Hp.Fd(3n, m, c), d2, K.bool.and_r(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 0n)), hu))
      cp.mk2_canon(a => b => Bk.Term.Min{a, b}, Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), d1),
        Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d2), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), d2), t, d2, d2, d2,
        a => b => {==}, a => ev => ih1a(Hp.Fd(2n, m, c), d1, d2, a, hle, hr2, ev), b => ev => ih1b(Hp.Fd(3n, m, c), d1, d2, b, hle, hr3, ev), eb)
    case 6n:
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 6, cp.tg_eq_from_nat(Hp.Tg(m, c), 6, etg), {==}, hnb, hrc)
      +hr2 = cp.rc_add0(1n+f2, m, Hp.Fd(2n, m, c), d2, K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 1n)), hu))
      +hr3 = cp.rc_add1(1n+f2, m, Hp.Fd(3n, m, c), d2, K.bool.and_r(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 1n)), hu))
      cp.mk2_canon(a => b => Bk.Term.All{Hp.V.quan(Hp.Qn(m, c)), a, b}, Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), 1n+d1),
        Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d2), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), 1n+d2), t, d2, d2, 1n+d2,
        a => b => {==}, a => ev => ih1a(Hp.Fd(2n, m, c), d1, d2, a, hle, hr2, ev), b => ev => ih1b(Hp.Fd(3n, m, c), 1n+d1, 1n+d2, b, hle, hr3, ev), eb)
    case 7n:
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 7, cp.tg_eq_from_nat(Hp.Tg(m, c), 7, etg), {==}, hnb, hrc)
      +hr2 = cp.rc_add1(1n+f2, m, Hp.Fd(2n, m, c), d2, K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 1n)), True{}, hu))
      cp.mk1_canon(a => Bk.Term.Lam{Hp.V.quan(Hp.Qn(m, c)), a}, Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), 1n+d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), 1n+d2), t, d2, 1n+d2,
        a => {==}, a => ev => ih1a(Hp.Fd(2n, m, c), 1n+d1, 1n+d2, a, hle, hr2, ev), eb)
    case 8n:
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 8, cp.tg_eq_from_nat(Hp.Tg(m, c), 8, etg), {==}, hnb, hrc)
      +hr2 = cp.rc_add0(1n+f2, m, Hp.Fd(2n, m, c), d2, K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 0n)), hu))
      +hr3 = cp.rc_add0(1n+f2, m, Hp.Fd(3n, m, c), d2, K.bool.and_r(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 0n)), hu))
      cp.mk2_canon(a => b => Bk.Term.App{Hp.V.quan(Hp.Qn(m, c)), a, b}, Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), d1),
        Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d2), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), d2), t, d2, d2, d2,
        a => b => {==}, a => ev => ih1a(Hp.Fd(2n, m, c), d1, d2, a, hle, hr2, ev), b => ev => ih1b(Hp.Fd(3n, m, c), d1, d2, b, hle, hr3, ev), eb)
    case 9n:
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 9, cp.tg_eq_from_nat(Hp.Tg(m, c), 9, etg), {==}, hnb, hrc)
      +hr2 = cp.rc_add0(1n+f2, m, Hp.Fd(2n, m, c), d2, K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 1n)), hu))
      +hr3 = cp.rc_add1(1n+f2, m, Hp.Fd(3n, m, c), d2, K.bool.and_r(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 1n)), hu))
      cp.mk2_canon(a => b => Bk.Term.Sig{Hp.V.quan(Hp.Qn(m, c)), a, b}, Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), 1n+d1),
        Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d2), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), 1n+d2), t, d2, d2, 1n+d2,
        a => b => {==}, a => ev => ih1a(Hp.Fd(2n, m, c), d1, d2, a, hle, hr2, ev), b => ev => ih1b(Hp.Fd(3n, m, c), 1n+d1, 1n+d2, b, hle, hr3, ev), eb)
    case 10n:
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 10, cp.tg_eq_from_nat(Hp.Tg(m, c), 10, etg), {==}, hnb, hrc)
      +hr2 = cp.rc_add0(1n+f2, m, Hp.Fd(2n, m, c), d2, K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 0n)), hu))
      +hr3 = cp.rc_add0(1n+f2, m, Hp.Fd(3n, m, c), d2, K.bool.and_r(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 0n)), hu))
      cp.mk2_canon(a => b => Bk.Term.Tup{Hp.V.quan(Hp.Qn(m, c)), a, b}, Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), d1),
        Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d2), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), d2), t, d2, d2, d2,
        a => b => {==}, a => ev => ih1a(Hp.Fd(2n, m, c), d1, d2, a, hle, hr2, ev), b => ev => ih1b(Hp.Fd(3n, m, c), d1, d2, b, hle, hr3, ev), eb)
    case 11n:
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 11, cp.tg_eq_from_nat(Hp.Tg(m, c), 11, etg), {==}, hnb, hrc)
      +hr2 = cp.rc_add0(1n+f2, m, Hp.Fd(2n, m, c), d2, K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), True{}, hu))
      cp.mk1_canon(a => Bk.Term.Prj{a}, Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d2), t, d2, d2,
        a => {==}, a => ev => ih1a(Hp.Fd(2n, m, c), d1, d2, a, hle, hr2, ev), eb)
    case 12n:
      cp.venu_canon(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), t, d2, eb)
    case 13n:
      cp.vlab_canon(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), t, d2, eb)
    case 14n:
      +p = Hp.Fd(3n, m, c)
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 14, cp.tg_eq_from_nat(Hp.Tg(m, c), 14, etg), {==}, hnb, hrc)
      +hrp = cp.rc_add0(1n+f2, m, p, d2, K.bool.and_r(True{}, Hp.V.rc(1n+f2, m, p, Nat.add(d2, 0n)), hu))
      K.bool.case(Hp.V.aux.chk(m, p, Mc.T.pair()),
        {Hp.V.aux(m, p, Mc.T.pair(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d2), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2),
          h => ml => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Some{h}, Some{ml})) == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>},
        hac => (
          +hup = cp.rc_unfold_nonvar(f2, m, p, d2, Mc.T.pair(), cp.aux_chk_tg(m, p, Mc.T.pair(), hac), {==}, cp.aux_chk_nb(m, p, Mc.T.pair(), hac), hrp)
          +hp2 = cp.rc_add0(f2, m, Hp.Fd(2n, m, p), d2, K.bool.and_l(Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d2, 0n)), Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d2, 0n)), hup))
          +hp3 = cp.rc_add0(f2, m, Hp.Fd(3n, m, p), d2, K.bool.and_r(Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d2, 0n)), Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d2, 0n)), hup))
          cp.aux_canon(m, p, Mc.T.pair(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d1),
            Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d2), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2),
            h => ml => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Some{h}, Some{ml}), t, d2, d2, d2,
            h => ml => ek => cp.vmat_canon(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), h, ml, t, d2, ek),
            h => ev => ih2a(Hp.Fd(2n, m, p), d1, d2, h, hle, hp2, ev),
            ml => ev => ih2b(Hp.Fd(3n, m, p), d1, d2, ml, hle, hp3, ev), eb)),
        hfac => cp.none_ne_some(Bk.Term,
          {Hp.V.aux(m, p, Mc.T.pair(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d2), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2),
            h => ml => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Some{h}, Some{ml})) == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>},
          t, cp.aux_chk_false_none(m, p, Mc.T.pair(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d1),
            h => ml => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Some{h}, Some{ml}), t, hfac, eb)))
    case 15n:
      +et = cp.some_eq(Bk.Term, Bk.Term.Efq{}, t, eb)
      %et : {Some{Bk.Term.Efq{}} == Some{C.Canon.term(_, d2)} : Maybe<&2, Bk.Term>}
      {==}
    case 16n:
      +p = Hp.Fd(3n, m, c)
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 16, cp.tg_eq_from_nat(Hp.Tg(m, c), 16, etg), {==}, hnb, hrc)
      +hr2 = cp.rc_add0(1n+f2, m, Hp.Fd(2n, m, c), d2, K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, p, Nat.add(d2, 0n)), hu))
      +hrp = cp.rc_add0(1n+f2, m, p, d2, K.bool.and_r(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, p, Nat.add(d2, 0n)), hu))
      cp.vbind_canon(Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d2),
        a => Hp.V.aux(m, p, Mc.T.pair(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d1), b => u => Some{Bk.Term.Eql{a, b, u}}),
        a => Hp.V.aux(m, p, Mc.T.pair(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d2), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), b => u => Some{Bk.Term.Eql{a, b, u}}),
        t, d2, d2,
        a => ev => ih1a(Hp.Fd(2n, m, c), d1, d2, a, hle, hr2, ev),
        a => ea => K.bool.case(Hp.V.aux.chk(m, p, Mc.T.pair()),
          {Hp.V.aux(m, p, Mc.T.pair(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d2), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2),
            b => u => Some{Bk.Term.Eql{C.Canon.term(a, d2), b, u}}) == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>},
          hac => (
            +hup = cp.rc_unfold_nonvar(f2, m, p, d2, Mc.T.pair(), cp.aux_chk_tg(m, p, Mc.T.pair(), hac), {==}, cp.aux_chk_nb(m, p, Mc.T.pair(), hac), hrp)
            +hp2 = cp.rc_add0(f2, m, Hp.Fd(2n, m, p), d2, K.bool.and_l(Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d2, 0n)), Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d2, 0n)), hup))
            +hp3 = cp.rc_add0(f2, m, Hp.Fd(3n, m, p), d2, K.bool.and_r(Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d2, 0n)), Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d2, 0n)), hup))
            cp.aux_canon_eq(m, p, Mc.T.pair(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d1),
              Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d2), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2),
              b => u => Some{Bk.Term.Eql{a, b, u}}, b => u => Some{Bk.Term.Eql{C.Canon.term(a, d2), b, u}}, t, d2, d2, d2,
              b => u => ek => (%cp.some_eq(Bk.Term, Bk.Term.Eql{a, b, u}, t, ek) : {Some{Bk.Term.Eql{C.Canon.term(a, d2), C.Canon.term(b, d2), C.Canon.term(u, d2)}} == Some{C.Canon.term(_, d2)} : Maybe<&2, Bk.Term>}; {==}),
              b => ev => ih2a(Hp.Fd(2n, m, p), d1, d2, b, hle, hp2, ev),
              u => ev => ih2b(Hp.Fd(3n, m, p), d1, d2, u, hle, hp3, ev), ea)),
          hfac => cp.none_ne_some(Bk.Term,
            {Hp.V.aux(m, p, Mc.T.pair(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d2), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2),
              b => u => Some{Bk.Term.Eql{C.Canon.term(a, d2), b, u}}) == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>},
            t, cp.aux_chk_false_none(m, p, Mc.T.pair(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d1),
              b => u => Some{Bk.Term.Eql{a, b, u}}, t, hfac, ea))), eb)
    case 17n:
      +et = cp.some_eq(Bk.Term, Bk.Term.Rfl{}, t, eb)
      %et : {Some{Bk.Term.Rfl{}} == Some{C.Canon.term(_, d2)} : Maybe<&2, Bk.Term>}
      {==}
    case 18n:
      +p = Hp.Fd(3n, m, c)
      +hu = cp.rc_unfold_nonvar(1n+f2, m, c, d2, 18, cp.tg_eq_from_nat(Hp.Tg(m, c), 18, etg), {==}, hnb, hrc)
      +hr2 = cp.rc_add0(1n+f2, m, Hp.Fd(2n, m, c), d2, K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, p, Nat.add(d2, 0n)), hu))
      +hrp = cp.rc_add0(1n+f2, m, p, d2, K.bool.and_r(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, p, Nat.add(d2, 0n)), hu))
      cp.vbind_canon(Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d2),
        e => Hp.V.aux(m, p, Mc.T.rwt_pf(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), 2n+d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d1), P => f => Some{Bk.Term.Rwt{e, P, f}}),
        e => Hp.V.aux(m, p, Mc.T.rwt_pf(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), 2n+d2), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), P => f => Some{Bk.Term.Rwt{e, P, f}}),
        t, d2, d2,
        e => ev => ih1a(Hp.Fd(2n, m, c), d1, d2, e, hle, hr2, ev),
        e => ea => K.bool.case(Hp.V.aux.chk(m, p, Mc.T.rwt_pf()),
          {Hp.V.aux(m, p, Mc.T.rwt_pf(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), 2n+d2), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2),
            P => f => Some{Bk.Term.Rwt{C.Canon.term(e, d2), P, f}}) == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>},
          hac => (
            +hup = cp.rc_unfold_nonvar(f2, m, p, d2, Mc.T.rwt_pf(), cp.aux_chk_tg(m, p, Mc.T.rwt_pf(), hac), {==}, cp.aux_chk_nb(m, p, Mc.T.rwt_pf(), hac), hrp)
            +hp2 = cp.rc_add2(f2, m, Hp.Fd(2n, m, p), d2, K.bool.and_l(Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d2, 2n)), Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d2, 0n)), hup))
            +hp3 = cp.rc_add0(f2, m, Hp.Fd(3n, m, p), d2, K.bool.and_r(Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d2, 2n)), Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d2, 0n)), hup))
            cp.aux_canon_eq(m, p, Mc.T.rwt_pf(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), 2n+d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d1),
              Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), 2n+d2), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2),
              P => f => Some{Bk.Term.Rwt{e, P, f}}, P => f => Some{Bk.Term.Rwt{C.Canon.term(e, d2), P, f}}, t, d2, 2n+d2, d2,
              P => f => ek => (%cp.some_eq(Bk.Term, Bk.Term.Rwt{e, P, f}, t, ek) : {Some{Bk.Term.Rwt{C.Canon.term(e, d2), C.Canon.term(P, 2n+d2), C.Canon.term(f, d2)}} == Some{C.Canon.term(_, d2)} : Maybe<&2, Bk.Term>}; {==}),
              P => ev => ih2a(Hp.Fd(2n, m, p), 2n+d1, 2n+d2, P, hle, hp2, ev),
              f => ev => ih2b(Hp.Fd(3n, m, p), d1, d2, f, hle, hp3, ev), ea)),
          hfac => cp.none_ne_some(Bk.Term,
            {Hp.V.aux(m, p, Mc.T.rwt_pf(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), 2n+d2), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2),
              P => f => Some{Bk.Term.Rwt{C.Canon.term(e, d2), P, f}}) == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>},
            t, cp.aux_chk_false_none(m, p, Mc.T.rwt_pf(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), 2n+d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d1),
              P => f => Some{Bk.Term.Rwt{e, P, f}}, t, hfac, ea))), eb)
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
      +hr2 = cp.rc_add0(1n+f2, m, Hp.Fd(2n, m, c), d2, K.bool.and_l(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 0n)), hu))
      +hr3 = cp.rc_add0(1n+f2, m, Hp.Fd(3n, m, c), d2, K.bool.and_r(Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, c), Nat.add(d2, 0n)), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, c), Nat.add(d2, 0n)), hu))
      cp.mk2_canon(h => tl => Hp.V.con(h, tl), Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d1), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), d1),
        Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), d2), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), d2), t, d2, d2, d2,
        h => tl => {==}, h => ev => ih1a(Hp.Fd(2n, m, c), d1, d2, h, hle, hr2, ev), tl => ev => ih1b(Hp.Fd(3n, m, c), d1, d2, tl, hle, hr3, ev), eb)
    case 23n+_:
      cp.none_ne_some(Bk.Term, {None{} == Some{C.Canon.term(t, d2)} : Maybe<&2, Bk.Term>}, t, eb)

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
          +hc2 = cp.chk_canon_full(0n, x, m, c, d1, d2, t, hle, hrc, hc, ev)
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
            u => a1 => a2 => tm => hl => hr => ev1 => cp.view_canon_down(1n+f2, x, m, u, a1, a2, tm, hl, hr, ev1),
            u => a1 => a2 => tm => hl => hr => ev2 => cp.view_canon_down(f2, x, m, u, a1, a2, tm, hl, hr, ev2),
            u => a1 => a2 => tm => hl => hr => ev2 => cp.view_canon_down(f2, x, m, u, a1, a2, tm, hl, hr, ev2), eb)
          +hc2 = cp.chk_canon_full(1n+f2, x, m, c, d1, d2, t, hle, hrc, hc, ev)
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

def cp.view_poison(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +hnz: {U32.is_zero(c) == False{} : Bool},
  +hf0: {Hp.Fd(0n, m, c) == 0 : U32},
  +hf2: {Hp.Fd(2n, m, c) == 0 : U32},
  +hf3: {Hp.Fd(3n, m, c) == 0 : U32}) ->
  Pair({Hp.V.tm(1n+f, x, m, c, d) == Some{Bk.Term.Var{d}} : Maybe<&2, Bk.Term>},
       {Hp.V.rc(1n+f, m, c, d) == True{} : Bool}):
  +hrc = {(%Equal.sym(U32, Hp.Fd(0n, m, c), 0, hf0) :
    {Bool.pick(Bool, U32.is_zero(U32.and(_, 63)), U32.is_zero(U32.shrn(_, 13n)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(U32.and(_, 63), 2n)))) &&
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(U32.and(_, 63), 3n))))) == True{} : Bool};
    {==}) : {Hp.V.rc(1n+f, m, c, d) == True{} : Bool}}
  +hchk = {(%Equal.sym(U32, Hp.Fd(0n, m, c), 0, hf0) :
    {Bool.not(U32.is_ne(U32.and(_, Mc.F.build()), 0)) && Hp.V.beq(U32.is_ne(U32.and(_, Mc.F.data()), 0), False{}) &&
     (Bool.not(U32.is_ne(U32.and(_, Mc.F.value()), 0)) || False{}) &&
     (Bool.not(U32.is_eq(U32.and(_, 63), Mc.T.con())) || U32.is_ne(U32.and(_, Mc.F.value()), 0)) && True{} &&
     Hp.V.leaf.ok(x, U32.is_zero(U32.shrn(_, 13n)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, Bk.Term.Var{d}) &&
     Bool.pick(Bool, U32.is_zero(U32.and(_, 63)),
       U32.is_zero(U32.shrn(_, 13n)) || U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.var(Hp.Fd(2n, m, c))),
       U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.kids(m, c))) &&
     (Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) ||
       (Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(U32.and(_, 63))) || Bool.not(U32.is_zero(U32.shrn(_, 13n)))))) == True{} : Bool};
    K.bool.and_i(Nat.is_eq(d, d) && True{}, True{}, K.bool.and_i(Nat.is_eq(d, d), True{}, K.nat.is_eq_refl(d), {==}), {==})) :
    {Hp.V.chk(x, m, c, d, Bk.Term.Var{d}) == True{} : Bool}}
  +etm1 = {(%Equal.sym(U32, Hp.Fd(0n, m, c), 0, hf0) :
    {Hp.V.keep(U32.is_zero(c),
      Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, c, d, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)), e => None{}, e => None{}, tg => a => b => k => None{}),
      x, m, c, d) == Some{Bk.Term.Var{d}} : Maybe<&2, Bk.Term>};
    %Equal.sym(U32, Hp.Fd(0n, m, c), 0, hf0) :
    {Hp.V.keep(U32.is_zero(c),
      Some{Bk.Term.Var{Bool.pick(Nat, U32.is_zero(U32.shrn(_, 13n)), d, U32.to_nat(Hp.Fd(2n, m, c)))}},
      x, m, c, d) == Some{Bk.Term.Var{d}} : Maybe<&2, Bk.Term>};
    cp.vkeep_intro(U32.is_zero(c), Some{Bk.Term.Var{d}}, x, m, c, d, Bk.Term.Var{d}, hnz, {==}, hchk)) :
    {Hp.V.tm(1n, x, m, c, d) == Some{Bk.Term.Var{d}} : Maybe<&2, Bk.Term>}}
  +etm = Hp.view.more(1n, f, x, m, c, d, Bk.Term.Var{d}, etm1)
  (etm, hrc)

def cp.cmp_lt_of_not_ge(c: Cmp, +h: {Cmp.is_ge(c) == False{} : Bool}) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      K.bool.tf({False{} == True{} : Bool}, h)
    case GT{}:
      K.bool.tf({False{} == True{} : Bool}, h)

def cp.cmp_ne_of_lt(c: Cmp, +h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_eq(c) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      K.bool.ff({True{} == False{} : Bool}, h)
    case GT{}:
      {==}

def cp.cmp_lt_of_le_ne(c: Cmp, +h1: {Cmp.is_le(c) == True{} : Bool}, +h2: {Cmp.is_eq(c) == False{} : Bool}) ->
  {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      K.bool.tf({False{} == True{} : Bool}, h2)
    case GT{}:
      K.bool.ff({False{} == True{} : Bool}, h1)

def cp.rel_ge(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), +hg: {Cmp.is_ge(c) == True{} : Bool}) -> N.Le(y, x):
  match c:
    case LT{}:
      K.bool.ff(N.Le(y, x), hg)
    case EQ{}:
      N.le_rw_r(y, y, x, Equal.sym(Nat, x, y, h), N.le_refl(y))
    case GT{}:
      N.weaken(y, x, h)

def cp.u32_le_of_ge(+a: U32, +b: U32, +h: {U32.is_ge(a, b) == True{} : Bool}) -> {U32.is_le(b, a) == True{} : Bool}:
  Z.le.to(b, a, cp.rel_ge(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h))

def cp.nat_is_eq_sym_f(a: Nat, b: Nat, +h: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_eq(b, a) == False{} : Bool}:
  match a b:
    case 0n 0n:
      h
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      cp.nat_is_eq_sym_f(p, q, h)

def cp.u32_le_to_nat(+a: U32, +b: U32, +h: {U32.is_le(a, b) == True{} : Bool}) -> N.Le(U32.to_nat(a), U32.to_nat(b)):
  Z.le.of(a, b, h)

def cp.u32_le_max_l(a: U32, b: U32) -> {U32.is_le(a, U32.max(a, b)) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      K.bool.case(U32.is_lt(U32{x}, U32{y}), {U32.is_le(U32{x}, Bool.pick(U32, U32.is_lt(U32{x}, U32{y}), U32{y}, U32{x})) == True{} : Bool},
        ht => (%Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), True{}, ht) : {U32.is_le(U32{x}, Bool.pick(U32, _, U32{y}, U32{x})) == True{} : Bool};
          Z.le.to(U32{x}, U32{y}, N.weaken(U32.to_nat(U32{x}), U32.to_nat(U32{y}), Z.lt.of(U32{x}, U32{y}, ht)))),
        hf => (%Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), False{}, hf) : {U32.is_le(U32{x}, Bool.pick(U32, _, U32{y}, U32{x})) == True{} : Bool};
          cp.u32_le_refl(U32{x})))

def cp.u32_le_max_r(a: U32, b: U32) -> {U32.is_le(b, U32.max(a, b)) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      K.bool.case(U32.is_lt(U32{x}, U32{y}), {U32.is_le(U32{y}, Bool.pick(U32, U32.is_lt(U32{x}, U32{y}), U32{y}, U32{x})) == True{} : Bool},
        ht => (%Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), True{}, ht) : {U32.is_le(U32{y}, Bool.pick(U32, _, U32{y}, U32{x})) == True{} : Bool};
          cp.u32_le_refl(U32{y})),
        hf => (%Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), False{}, hf) : {U32.is_le(U32{y}, Bool.pick(U32, _, U32{y}, U32{x})) == True{} : Bool};
          Z.le.to(U32{y}, U32{x}, cp.u32_not_lt_le(U32{x}, U32{y}, hf))))

def cp.u32_lt_of_le_lt(+a: U32, +b: U32, +c: U32, +h1: {U32.is_le(a, b) == True{} : Bool},
  +h2: {U32.is_lt(b, c) == True{} : Bool}) -> {U32.is_lt(a, c) == True{} : Bool}:
  Z.lt.to(a, c, N.le_trans(1n+U32.to_nat(a), 1n+U32.to_nat(b), U32.to_nat(c), Z.le.of(a, b, h1), Z.lt.of(b, c, h2)))

def cp.down_lt_max_inv(+v: U32, +k: U32, +h: {U32.is_lt(Mc.Img.down(v, k), 524287) == True{} : Bool},
  +hle: {U32.is_le(v, 524287) == True{} : Bool}) ->
  {U32.is_lt(v, 524287) == True{} : Bool}:
  K.bool.case(U32.is_eq(v, 524287), {U32.is_lt(v, 524287) == True{} : Bool},
    heq => K.bool.ff({U32.is_lt(v, 524287) == True{} : Bool},
      (%heq : {U32.is_lt(Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(v, k), U32.sub(v, k), 0)), 524287) == True{} : Bool}; h)),
    hne => cp.cmp_lt_of_le_ne(U32.cmp(v, 524287), hle, hne))

def cp.le_add_r_same(a: Nat, b: Nat, +c: Nat, h: N.Le(a, b)) -> N.Le(Nat.add(a, c), Nat.add(b, c)):
  match a b:
    case 0n _:
      N.le_add_l(b, c)
    case 1n+p 0n:
      Empty.absurd(N.Le(1n+Nat.add(p, c), c), h)
    case 1n+p 1n+q:
      cp.le_add_r_same(p, q, c, h)

def cp.down_le_inv(+v: U32, +k: U32, +cj: Nat, +kn: Nat,
  +ek: {U32.to_nat(k) == kn : Nat},
  +hlt: {U32.is_lt(v, 524287) == True{} : Bool},
  +hle: {Nat.is_le(U32.to_nat(Mc.Img.down(v, k)), cj) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(v), Nat.add(cj, kn)) == True{} : Bool}:
  +hne = cp.cmp_ne_of_lt(U32.cmp(v, 524287), hlt)
  +hd = {(%hne : {Nat.is_le(U32.to_nat(Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(v, k), U32.sub(v, k), 0))), cj) == True{} : Bool}; hle) :
    {Nat.is_le(U32.to_nat(Bool.pick(U32, U32.is_gt(v, k), U32.sub(v, k), 0)), cj) == True{} : Bool}}
  K.bool.case(U32.is_gt(v, k), {Nat.is_le(U32.to_nat(v), Nat.add(cj, kn)) == True{} : Bool},
    hgt => (
      +hsub = {(%hgt : {Nat.is_le(U32.to_nat(Bool.pick(U32, _, U32.sub(v, k), 0)), cj) == True{} : Bool}; hd) :
        {Nat.is_le(U32.to_nat(U32.sub(v, k)), cj) == True{} : Bool}}
      +hkv = N.weaken(U32.to_nat(k), U32.to_nat(v), cp.u32_gt_to_nat(v, k, hgt))
      +esub = cp.u32_sub_nat(v, k, hkv)
      +hsub2 = {(%esub : {Nat.is_le(_, cj) == True{} : Bool}; hsub) : {Nat.is_le(Nat.sub(U32.to_nat(v), U32.to_nat(k)), cj) == True{} : Bool}}
      +hadd = cp.le_add_r_same(Nat.sub(U32.to_nat(v), U32.to_nat(k)), cj, U32.to_nat(k),
        N.toLe(Nat.sub(U32.to_nat(v), U32.to_nat(k)), cj, hsub2))
      +eqv = Equal.trans(Nat, Nat.add(Nat.sub(U32.to_nat(v), U32.to_nat(k)), U32.to_nat(k)),
        Nat.add(U32.to_nat(k), Nat.sub(U32.to_nat(v), U32.to_nat(k))), U32.to_nat(v),
        Z.add.comm(Nat.sub(U32.to_nat(v), U32.to_nat(k)), U32.to_nat(k)),
        cp.nat_sub_add(U32.to_nat(k), U32.to_nat(v), hkv))
      cp.fromT(Nat.is_le(U32.to_nat(v), Nat.add(cj, kn)),
        (%ek : N.Le(U32.to_nat(v), Nat.add(cj, _));
         %eqv : N.Le(_, Nat.add(cj, U32.to_nat(k))); hadd))),
    hngt => (
      +h1 = cp.u32_not_gt_le(v, k, hngt)
      +h2 = {(%ek : N.Le(U32.to_nat(v), _); h1) : N.Le(U32.to_nat(v), kn)}
      cp.fromT(Nat.is_le(U32.to_nat(v), Nat.add(cj, kn)),
        N.le_trans(U32.to_nat(v), kn, Nat.add(cj, kn), h2, N.le_add_l(cj, kn)))))

def cp.share_aux_view(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +p: U32, +tg: U32, +d0: Nat, +cj: Nat,
  +a: Bk.Term, +b: Bk.Term, +es: List<&2, A.Ag>,
  +htg: {Bool.or(U32.is_eq(tg, Mc.T.pair()), U32.is_eq(tg, Mc.T.rwt_pf())) == True{} : Bool},
  +hac: {Hp.V.aux.chk(m, p, tg) == True{} : Bool},
  +hfv: {U32.is_lt(Hp.Fv(m, p), 524287) == True{} : Bool},
  +hle: {Nat.is_le(U32.to_nat(Hp.Fv(m, p)), cj) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, es), d0) || Hp.Fl(m, p, Mc.F.static()) == True{} : Bool},
  +ea: {Hp.V.tm(g, x, m, Hp.Fd(2n, m, p), Nat.add(d0, Nat.add(cj, Hs.Tbl.bind(tg, 2n)))) == Some{a} : Maybe<&2, Bk.Term>},
  +eb: {Hp.V.tm(g, x, m, Hp.Fd(3n, m, p), Nat.add(d0, cj)) == Some{b} : Maybe<&2, Bk.Term>}) ->
  Pair({Hp.V.tm(g, x, m, Hp.Fd(2n, m, p), Nat.add(cj, Hs.Tbl.bind(tg, 2n))) ==
        Some{C.Canon.term(El.Term.subst(a, A.Ag.terms(es), Nat.add(cj, Hs.Tbl.bind(tg, 2n))), Nat.add(cj, Hs.Tbl.bind(tg, 2n)))} : Maybe<&2, Bk.Term>},
       {Hp.V.tm(g, x, m, Hp.Fd(3n, m, p), cj) ==
        Some{C.Canon.term(El.Term.subst(b, A.Ag.terms(es), cj), cj)} : Maybe<&2, Bk.Term>}):
  +etg = cp.aux_chk_tg(m, p, tg, hac)
  +hnb = cp.aux_chk_nb(m, p, tg, hac)
  +hfvok = cp.aux_chk_fv(m, p, tg, hac)
  +hstok = cp.aux_chk_st(m, p, tg, hac)
  +hnz = cp.or_elim(U32.is_eq(tg, Mc.T.pair()), U32.is_eq(tg, Mc.T.rwt_pf()), {U32.is_zero(tg) == False{} : Bool}, htg,
    h1 => (%Equal.sym(U32, tg, Mc.T.pair(), cp.u32_is_eq_ok(tg, Mc.T.pair(), h1)) : {U32.is_zero(_) == False{} : Bool}; {==}),
    h2 => (%Equal.sym(U32, tg, Mc.T.rwt_pf(), cp.u32_is_eq_ok(tg, Mc.T.rwt_pf(), h2)) : {U32.is_zero(_) == False{} : Bool}; {==}))
  +e0 = Equal.trans(Bool, U32.is_zero(Hp.Tg(m, p)), U32.is_zero(tg), False{}, Equal.cong(U32, Bool, z => U32.is_zero(z), Hp.Tg(m, p), tg, etg), hnz)
  +efv = cp.u32_is_eq_ok(Hp.Fv(m, p), Hp.V.fv.kids(m, p),
    (%e0 : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, p)) || U32.is_eq(Hp.Fv(m, p), Hp.V.fv.var(Hp.Fd(2n, m, p))), U32.is_eq(Hp.Fv(m, p), Hp.V.fv.kids(m, p))) == True{} : Bool}; hfvok))
  +emk = cp.or_elim(U32.is_eq(tg, Mc.T.pair()), U32.is_eq(tg, Mc.T.rwt_pf()), {Hs.Tbl.mask(tg) == 3 : U32}, htg,
    h1 => (%Equal.sym(U32, tg, Mc.T.pair(), cp.u32_is_eq_ok(tg, Mc.T.pair(), h1)) : {Hs.Tbl.mask(_) == 3 : U32}; {==}),
    h2 => (%Equal.sym(U32, tg, Mc.T.rwt_pf(), cp.u32_is_eq_ok(tg, Mc.T.rwt_pf(), h2)) : {Hs.Tbl.mask(_) == 3 : U32}; {==}))
  +eb3 = cp.or_elim(U32.is_eq(tg, Mc.T.pair()), U32.is_eq(tg, Mc.T.rwt_pf()), {Hs.Tbl.bind(tg, 3n) == 0n : Nat}, htg,
    h1 => (%Equal.sym(U32, tg, Mc.T.pair(), cp.u32_is_eq_ok(tg, Mc.T.pair(), h1)) : {Hs.Tbl.bind(_, 3n) == 0n : Nat}; {==}),
    h2 => (%Equal.sym(U32, tg, Mc.T.rwt_pf(), cp.u32_is_eq_ok(tg, Mc.T.rwt_pf(), h2)) : {Hs.Tbl.bind(_, 3n) == 0n : Nat}; {==}))
  +bk2 = Hs.Tbl.bind(tg, 2n)
  +ek2 = {(%Equal.sym(U32, Hp.Tg(m, p), tg, etg) :
    {Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, p)), U32.from_nat(Hs.Tbl.bind(_, 2n)))) == Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, p)), U32.from_nat(bk2)) : U32};
    %Equal.sym(U32, Hs.Tbl.mask(tg), 3, emk) :
    {Bool.pick(U32, U32.is_zero(U32.and(_, 1)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, p)), U32.from_nat(bk2))) == Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, p)), U32.from_nat(bk2)) : U32};
    {==}) : {Hp.V.fv.kid(m, p, 2n, 1) == Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, p)), U32.from_nat(bk2)) : U32}}
  +ek3 = {(%Equal.sym(U32, Hp.Tg(m, p), tg, etg) :
    {Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, p)), U32.from_nat(Hs.Tbl.bind(_, 3n)))) == Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, p)), 0) : U32};
    %Equal.sym(U32, Hs.Tbl.mask(tg), 3, emk) :
    {Bool.pick(U32, U32.is_zero(U32.and(_, 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, p)), U32.from_nat(Hs.Tbl.bind(tg, 3n)))) == Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, p)), 0) : U32};
    %Equal.sym(Nat, Hs.Tbl.bind(tg, 3n), 0n, eb3) :
    {Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, p)), U32.from_nat(_)) == Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, p)), 0) : U32};
    {==}) : {Hp.V.fv.kid(m, p, 3n, 2) == Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, p)), 0) : U32}}
  +k2 = Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, p)), U32.from_nat(bk2))
  +k3 = Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, p)), 0)
  +efv2 = Equal.trans(U32, Hp.Fv(m, p), U32.max(Hp.V.fv.kid(m, p, 2n, 1), Hp.V.fv.kid(m, p, 3n, 2)), U32.max(k2, k3),
    efv, Equal.trans(U32, U32.max(Hp.V.fv.kid(m, p, 2n, 1), Hp.V.fv.kid(m, p, 3n, 2)), U32.max(k2, Hp.V.fv.kid(m, p, 3n, 2)), U32.max(k2, k3),
      Equal.cong(U32, U32, z => U32.max(z, Hp.V.fv.kid(m, p, 3n, 2)), Hp.V.fv.kid(m, p, 2n, 1), k2, ek2),
      Equal.cong(U32, U32, z => U32.max(k2, z), Hp.V.fv.kid(m, p, 3n, 2), k3, ek3)))
  +hmax_lt = {(%efv2 : {U32.is_lt(_, 524287) == True{} : Bool}; hfv) : {U32.is_lt(U32.max(k2, k3), 524287) == True{} : Bool}}
  +hmax_le = {(%Equal.cong(U32, Nat, z => U32.to_nat(z), Hp.Fv(m, p), U32.max(k2, k3), efv2) : {Nat.is_le(_, cj) == True{} : Bool}; hle) :
    {Nat.is_le(U32.to_nat(U32.max(k2, k3)), cj) == True{} : Bool}}
  +hk2_le_max = cp.u32_le_max_l(k2, k3)
  +hk3_le_max = cp.u32_le_max_r(k2, k3)
  +hk2_lt = cp.u32_lt_of_le_lt(k2, U32.max(k2, k3), 524287, hk2_le_max, hmax_lt)
  +hk3_lt = cp.u32_lt_of_le_lt(k3, U32.max(k2, k3), 524287, hk3_le_max, hmax_lt)
  +hk2_le = cp.fromT(Nat.is_le(U32.to_nat(k2), cj), N.le_trans(U32.to_nat(k2), U32.to_nat(U32.max(k2, k3)), cj,
    cp.u32_le_to_nat(k2, U32.max(k2, k3), hk2_le_max), N.toLe(U32.to_nat(U32.max(k2, k3)), cj, hmax_le)))
  +hk3_le = cp.fromT(Nat.is_le(U32.to_nat(k3), cj), N.le_trans(U32.to_nat(k3), U32.to_nat(U32.max(k2, k3)), cj,
    cp.u32_le_to_nat(k3, U32.max(k2, k3), hk3_le_max), N.toLe(U32.to_nat(U32.max(k2, k3)), cj, hmax_le)))
  +hbk2_sm = cp.or_elim(U32.is_eq(tg, Mc.T.pair()), U32.is_eq(tg, Mc.T.rwt_pf()),
    {U32.to_nat(U32.from_nat(bk2)) == bk2 : Nat}, htg,
    h1 => (%Equal.sym(U32, tg, Mc.T.pair(), cp.u32_is_eq_ok(tg, Mc.T.pair(), h1)) : {U32.to_nat(U32.from_nat(Hs.Tbl.bind(_, 2n))) == Hs.Tbl.bind(_, 2n) : Nat}; {==}),
    h2 => (%Equal.sym(U32, tg, Mc.T.rwt_pf(), cp.u32_is_eq_ok(tg, Mc.T.rwt_pf(), h2)) : {U32.to_nat(U32.from_nat(Hs.Tbl.bind(_, 2n))) == Hs.Tbl.bind(_, 2n) : Nat}; {==}))
  +hfv2_lt = cp.down_lt_max_inv(Hp.Fv(m, Hp.Fd(2n, m, p)), U32.from_nat(bk2), hk2_lt, cp.u32_shrn_13_le_max(Hp.Fd(0n, m, Hp.Fd(2n, m, p))))
  +hfv3_lt = cp.down_lt_max_inv(Hp.Fv(m, Hp.Fd(3n, m, p)), 0, hk3_lt, cp.u32_shrn_13_le_max(Hp.Fd(0n, m, Hp.Fd(3n, m, p))))
  +hfv2_le = cp.down_le_inv(Hp.Fv(m, Hp.Fd(2n, m, p)), U32.from_nat(bk2), cj, bk2, hbk2_sm, hfv2_lt, hk2_le)
  +hfv3_le = {(%N.add_zero(cj) : {Nat.is_le(U32.to_nat(Hp.Fv(m, Hp.Fd(3n, m, p))), _) == True{} : Bool};
    cp.down_le_inv(Hp.Fv(m, Hp.Fd(3n, m, p)), 0, cj, 0n, {==}, hfv3_lt, hk3_le)) :
    {Nat.is_le(U32.to_nat(Hp.Fv(m, Hp.Fd(3n, m, p))), cj) == True{} : Bool}}
  cp.or_elim(Nat.is_le(List.length(&2, A.Ag, es), d0), Hp.Fl(m, p, Mc.F.static()),
    Pair({Hp.V.tm(g, x, m, Hp.Fd(2n, m, p), Nat.add(cj, bk2)) ==
          Some{C.Canon.term(El.Term.subst(a, A.Ag.terms(es), Nat.add(cj, bk2)), Nat.add(cj, bk2))} : Maybe<&2, Bk.Term>},
         {Hp.V.tm(g, x, m, Hp.Fd(3n, m, p), cj) ==
          Some{C.Canon.term(El.Term.subst(b, A.Ag.terms(es), cj), cj)} : Maybe<&2, Bk.Term>}), hds,
    hd => (
      cp.share_view(g, x, m, Hp.Fd(2n, m, p), d0, Nat.add(cj, bk2), a, es, hfv2_lt, hfv2_le,
        K.bool.or_l(Nat.is_le(List.length(&2, A.Ag, es), d0), Hp.Fl(m, Hp.Fd(2n, m, p), Mc.F.static()), hd), ea),
      cp.share_view(g, x, m, Hp.Fd(3n, m, p), d0, cj, b, es, hfv3_lt, hfv3_le,
        K.bool.or_l(Nat.is_le(List.length(&2, A.Ag, es), d0), Hp.Fl(m, Hp.Fd(3n, m, p), Mc.F.static()), hd), eb)),
    hs => (
      +hptrs = {(%Equal.sym(Bool, Hp.Fl(m, p, Mc.F.build()), False{}, hnb) :
        {Hp.V.opt(U32.and(Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, p)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, p), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(m, p))), 1), Hp.Fd(2n, m, p),
          Hp.V.opt(U32.and(Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, p)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, p), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(m, p))), 2), Hp.Fd(3n, m, p), [])) == [Hp.Fd(2n, m, p), Hp.Fd(3n, m, p)] : List<&2, U32>};
        %Equal.sym(U32, Hp.Tg(m, p), tg, etg) :
        {Hp.V.opt(U32.and(Hs.Tbl.mask(_), 1), Hp.Fd(2n, m, p), Hp.V.opt(U32.and(Hs.Tbl.mask(_), 2), Hp.Fd(3n, m, p), [])) == [Hp.Fd(2n, m, p), Hp.Fd(3n, m, p)] : List<&2, U32>};
        %Equal.sym(U32, Hs.Tbl.mask(tg), 3, emk) :
        {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, p), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, p), [])) == [Hp.Fd(2n, m, p), Hp.Fd(3n, m, p)] : List<&2, U32>};
        {==}) : {Hp.Ptrs(m, p) == [Hp.Fd(2n, m, p), Hp.Fd(3n, m, p)] : List<&2, U32>}}
      +hall0 = K.bool.and_l(Hp.V.all.static(Hp.Ptrs(m, p), m), Bool.not(U32.is_zero(Hp.Tg(m, p))) || Bool.not(U32.is_zero(Hp.Fv(m, p))),
        (%hs : {Bool.not(_) || (Hp.V.all.static(Hp.Ptrs(m, p), m) && (Bool.not(U32.is_zero(Hp.Tg(m, p))) || Bool.not(U32.is_zero(Hp.Fv(m, p))))) == True{} : Bool}; hstok))
      +hall = {(%hptrs : {Hp.V.all.static(_, m) == True{} : Bool}; hall0) :
        {Hp.Fl(m, Hp.Fd(2n, m, p), Mc.F.static()) && (Hp.Fl(m, Hp.Fd(3n, m, p), Mc.F.static()) && True{}) == True{} : Bool}}
      +hs2 = K.bool.and_l(Hp.Fl(m, Hp.Fd(2n, m, p), Mc.F.static()), Hp.Fl(m, Hp.Fd(3n, m, p), Mc.F.static()) && True{}, hall)
      +hs3 = K.bool.and_l(Hp.Fl(m, Hp.Fd(3n, m, p), Mc.F.static()), True{},
        K.bool.and_r(Hp.Fl(m, Hp.Fd(2n, m, p), Mc.F.static()), Hp.Fl(m, Hp.Fd(3n, m, p), Mc.F.static()) && True{}, hall))
      (cp.share_view(g, x, m, Hp.Fd(2n, m, p), d0, Nat.add(cj, bk2), a, es, hfv2_lt, hfv2_le,
        K.bool.or_r(Nat.is_le(List.length(&2, A.Ag, es), d0), Hp.Fl(m, Hp.Fd(2n, m, p), Mc.F.static()), hs2), ea),
       cp.share_view(g, x, m, Hp.Fd(3n, m, p), d0, cj, b, es, hfv3_lt, hfv3_le,
        K.bool.or_r(Nat.is_le(List.length(&2, A.Ag, es), d0), Hp.Fl(m, Hp.Fd(3n, m, p), Mc.F.static()), hs3), eb))))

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

def cp.tot_call_ret_step(st2: Cr.Cir.State, +ret: List<&2, Cr.Cir.Expr>, +caller_regs: List<&2, U32>,
  +dsts: List<&2, Nat>, +oom_zero: Bool, +lim: Nat, +b: Nat, -Q: Cr.Cir.State -> Type,
  p: &vs:List<&2, U32> -> &regs2:List<&2, U32> ->
    {Cr.Cir.eval.many(True{}, ret, st2) == Some{vs} : Maybe<&2, List<&2, U32>>} &
    ({Cr.Cir.regs.set_many(caller_regs, dsts, vs) == Some{regs2} : Maybe<&2, List<&2, U32>>} &
     ({Cr.Cir.call.is_oom_vals(oom_zero, vs) == False{} : Bool} & Q(cp.with_regs(st2, regs2))))) ->
  Lg.Ok(Cr.Cir.exec.call.ret(Cr.Cir.eval.many(True{}, ret, st2), caller_regs, dsts, oom_zero, st2), lim, b, Q, Lg.No):
  match st2 p:
    case Cr.Cir.State{_, cells2, free2, next2, first2, image2, pages2, limit2, input2, out2, outn2} Tuple{+vs, Tuple{+regs2, Tuple{ev, Tuple{eset, Tuple{enoom, hq}}}}}:
      %Equal.sym(Maybe<&2, List<&2, U32>>, Cr.Cir.eval.many(True{}, ret, st2), Some{vs}, ev) :
        Lg.Ok(Cr.Cir.exec.call.ret(_, caller_regs, dsts, oom_zero, st2), lim, b, Q, Lg.No)
      %Equal.sym(Maybe<&2, List<&2, U32>>, Cr.Cir.regs.set_many(caller_regs, dsts, vs), Some{regs2}, eset) :
        Lg.Ok(Cr.Cir.exec.call.store(_, oom_zero, vs, st2), lim, b, Q, Lg.No)
      %Equal.sym(Bool, Cr.Cir.call.is_oom_vals(oom_zero, vs), False{}, enoom) :
        Lg.Ok(Cr.Cir.exec.call.oom_check(_, Cr.Cir.State{regs2, cells2, free2, next2, first2, image2, pages2, limit2, input2, out2, outn2}), lim, b, Q, Lg.No)
      hq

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
      res = {(%Equal.sym(Maybe<&2, Cr.Cir.Func>, List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)), Some{Cr.Cir.Func{p, regs, body, ret, oom}}, hfn) :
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

def cp.wp_if(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat,
  -K0: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H0: U32 -> Cr.Cir.State -> Type,
  +v: U32, +hc: {Cr.Cir.eval.in(in_func, c, st) == Some{v} : Maybe<&2, U32>},
  hy: @+hnz: {U32.is_zero(v) == False{} : Bool} -> Lg.WP.go(funcs, in_func, y, b, q => x => K0(q, x), j => u => H0(j, u), st),
  hn: @+hz: {U32.is_zero(v) == True{} : Bool} -> Lg.WP.go(funcs, in_func, n, b, q => x => K0(q, x), j => u => H0(j, u), st)) ->
  Lg.WP.go(funcs, in_func, Cr.Cir.Stmt.if{c, y, n}, b, K0, H0, st):
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, c, st), Some{v}, hc) :
    Lg.WP.if(_, k => h => Lg.WP.go(funcs, in_func, y, b, q => x => k(q, x), j => u => h(j, u), st),
      k => h => Lg.WP.go(funcs, in_func, n, b, q => x => k(q, x), j => u => h(j, u), st), K0, H0)
  K.bool.case(U32.is_zero(v),
    Lg.WP.pick(U32.is_zero(v),
      k => h => Lg.WP.go(funcs, in_func, y, b, q => x => k(q, x), j => u => h(j, u), st),
      k => h => Lg.WP.go(funcs, in_func, n, b, q => x => k(q, x), j => u => h(j, u), st), K0, H0),
    hz => (%Equal.sym(Bool, U32.is_zero(v), True{}, hz) :
      Lg.WP.pick(_, k => h => Lg.WP.go(funcs, in_func, y, b, q => x => k(q, x), j => u => h(j, u), st),
        k => h => Lg.WP.go(funcs, in_func, n, b, q => x => k(q, x), j => u => h(j, u), st), K0, H0); hn(hz)),
    hnz => (%Equal.sym(Bool, U32.is_zero(v), False{}, hnz) :
      Lg.WP.pick(_, k => h => Lg.WP.go(funcs, in_func, y, b, q => x => k(q, x), j => u => h(j, u), st),
        k => h => Lg.WP.go(funcs, in_func, n, b, q => x => k(q, x), j => u => h(j, u), st), K0, H0); hy(hnz)))

def cp.wp_when(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat,
  -K0: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H0: U32 -> Cr.Cir.State -> Type,
  +v: U32, +hc: {Cr.Cir.eval.in(in_func, c, st) == Some{v} : Maybe<&2, U32>},
  hy: @+hnz: {U32.is_zero(v) == False{} : Bool} -> Lg.WP.go(funcs, in_func, y, b, q => x => K0(q, x), j => u => H0(j, u), st),
  hn: @+hz: {U32.is_zero(v) == True{} : Bool} -> K0(H0, st)) ->
  Lg.WP.go(funcs, in_func, Mc.M.when(c, y), b, K0, H0, st):
  cp.wp_if(funcs, in_func, c, y, Cr.Cir.Stmt.nop{}, st, b, K0, H0, v, hc, hy, hz => hn(hz))

def cp.eval_op(+in_func: Bool, +o: Cr.Cir.Op, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, +va: U32, +vb: U32,
  +ha: {Cr.Cir.eval.in(in_func, a, st) == Some{va} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval.in(in_func, b, st) == Some{vb} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(in_func, Cr.Cir.Expr.op{o, a, b}, st) == Some{Cr.Cir.op.eval(o, va, vb)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, a, st), Some{va}, ha) :
    {Cr.Cir.eval.op(o, _, Cr.Cir.eval.in(in_func, b, st)) == Some{Cr.Cir.op.eval(o, va, vb)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, b, st), Some{vb}, hb) :
    {Cr.Cir.eval.op(o, Some{va}, _) == Some{Cr.Cir.op.eval(o, va, vb)} : Maybe<&2, U32>}
  {==}

def cp.eval_eqz(+in_func: Bool, +a: Cr.Cir.Expr, +st: Cr.Cir.State, +va: U32,
  +ha: {Cr.Cir.eval.in(in_func, a, st) == Some{va} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(in_func, Cr.Cir.Expr.eqz{a}, st) == Some{Bool.to_u32(U32.is_zero(va))} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, a, st), Some{va}, ha) :
    {Cr.Cir.eval.eqz(_) == Some{Bool.to_u32(U32.is_zero(va))} : Maybe<&2, U32>}
  {==}

def cp.eval_field(+in_func: Bool, +k: Nat, +ec: Cr.Cir.Expr, st: Cr.Cir.State, +c: U32,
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

def cp.eval_pick(+in_func: Bool, +c: Cr.Cir.Expr, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, +bc: Bool, +va: U32, +vb: U32,
  +hc: {Cr.Cir.eval.in(in_func, c, st) == Some{Bool.to_u32(bc)} : Maybe<&2, U32>},
  +ha: {Cr.Cir.eval.in(in_func, a, st) == Some{va} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval.in(in_func, b, st) == Some{vb} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(in_func, Mc.M.pick(c, a, b), st) == Some{Bool.pick(U32, bc, va, vb)} : Maybe<&2, U32>}:
  +vc = Bool.to_u32(bc)
  +e1 = cp.eval_op(in_func, Cr.Cir.Op.sub{}, Mc.M.c(0), c, st, 0, vc, {==}, hc)
  +e2 = cp.eval_op(in_func, Cr.Cir.Op.and{}, a, Mc.M.sub(Mc.M.c(0), c), st, va, U32.sub(0, vc), ha, e1)
  +e3 = cp.eval_op(in_func, Cr.Cir.Op.sub{}, c, Mc.M.c(1), st, vc, 1, hc, {==})
  +e4 = cp.eval_op(in_func, Cr.Cir.Op.and{}, b, Mc.M.sub(c, Mc.M.c(1)), st, vb, U32.sub(vc, 1), hb, e3)
  +e5 = cp.eval_op(in_func, Cr.Cir.Op.or{}, Mc.M.and(a, Mc.M.sub(Mc.M.c(0), c)), Mc.M.and(b, Mc.M.sub(c, Mc.M.c(1))),
    st, U32.and(va, U32.sub(0, vc)), U32.and(vb, U32.sub(vc, 1)), e2, e4)
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, Mc.M.pick(c, a, b), st),
    Some{U32.or(U32.and(va, U32.sub(0, vc)), U32.and(vb, U32.sub(vc, 1)))},
    Some{Bool.pick(U32, bc, va, vb)},
    e5, Equal.cong(U32, Maybe<&2, U32>, z => Some{z},
      U32.or(U32.and(va, U32.sub(0, vc)), U32.and(vb, U32.sub(vc, 1))),
      Bool.pick(U32, bc, va, vb), cp.pick_val(bc, va, vb)))

def cp.nat_sub_self(a: Nat) -> {Nat.sub(a, a) == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      cp.nat_sub_self(p)

def cp.nat_lt_of_le_ne(a: Nat, b: Nat, +hle: {Nat.is_le(a, b) == True{} : Bool}, +hne: {Nat.is_eq(a, b) == False{} : Bool}) ->
  {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      K.bool.tf({False{} == True{} : Bool}, hne)
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      K.bool.ff({False{} == True{} : Bool}, hle)
    case 1n+p 1n+q:
      cp.nat_lt_of_le_ne(p, q, hle, hne)

def cp.nat_sub_succ_pred(r: Nat, i: Nat, +hlt: {Nat.is_lt(i, r) == True{} : Bool}) ->
  {Nat.sub(r, i) == 1n+Nat.sub(r, 1n+i) : Nat}:
  match r i:
    case 0n _:
      K.bool.ff({0n == 1n : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(i, 0n), True{}, Equal.sym(Bool, Nat.is_lt(i, 0n), False{}, cp.nat_lt_0_f(i)), hlt))
    case 1n+p 0n:
      Equal.cong(Nat, Nat, z => 1n+z, p, Nat.sub(p, 0n), Equal.sym(Nat, Nat.sub(p, 0n), p, cp.nat_sub_zero(p)))
    case 1n+p 1n+q:
      cp.nat_sub_succ_pred(p, q, hlt)

def cp.byte_is_eq_refl(+b: Word(8n)) -> {Sd.Byte.is_eq(b, b) == True{} : Bool}:
  cp.rel_of_eq(Word.cmp(8n, b, b), Word.to_nat(8n, b), Word.to_nat(8n, b), N.Word.rel(8n, b, b), {==})

def cp.name_eq_refl(bs: List<&2, Word(8n)>) -> {Sd.Name.is_eq(bs, bs) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K.bool.and_i(Sd.Byte.is_eq(b, b), Sd.Name.is_eq(rest, rest), cp.byte_is_eq_refl(b), cp.name_eq_refl(rest))

def cp.regs_kept_refl(rs: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat) ->
  {Lg.Regs.kept(rs, rs, ws, i) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+x, +xr}:
      K.bool.and_i(K.Has(ws, i) || U32.is_eq(x, x), Lg.Regs.kept(xr, xr, ws, 1n+i),
        K.bool.or_r(K.Has(ws, i), U32.is_eq(x, x), cp.u32_eq_refl(x)),
        cp.regs_kept_refl(xr, ws, 1n+i))

def cp.fixed_lim(f: Lg.St.Fixed) -> U32:
  match f:
    case Lg.St.Fixed{lim, _, _, _}:
      lim

def cp.fixed_in(f: Lg.St.Fixed) -> List<&2, Word(8n)>:
  match f:
    case Lg.St.Fixed{_, inp, _, _}:
      inp

def cp.fixed_fi(f: Lg.St.Fixed) -> U32:
  match f:
    case Lg.St.Fixed{_, _, fi, _}:
      fi

def cp.fixed_im(f: Lg.St.Fixed) -> U32:
  match f:
    case Lg.St.Fixed{_, _, _, im}:
      im

def cp.regs_kept_set_zero(rs: List<&2, U32>, +r: Nat, +v: U32, +i: Nat,
  +h: {Nat.is_le(i, r) == True{} : Bool}) ->
  {Lg.Regs.kept(rs, List.set(&2, U32, rs, Nat.sub(r, i), v), [r], i) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+x, +xr}:
      K.bool.case(Nat.is_eq(r, i),
        {Lg.Regs.kept(Con{x, xr}, List.set(&2, U32, Con{x, xr}, Nat.sub(r, i), v), [r], i) == True{} : Bool},
        heq => (
          +er = K.nat.is_eq_ok(r, i, heq)
          +es0 = {(%Equal.sym(Nat, r, i, er) : {Nat.sub(_, i) == 0n : Nat}; cp.nat_sub_self(i)) : {Nat.sub(r, i) == 0n : Nat}}
          %Equal.sym(Nat, Nat.sub(r, i), 0n, es0) :
            {Lg.Regs.kept(Con{x, xr}, List.set(&2, U32, Con{x, xr}, _, v), [r], i) == True{} : Bool}
          %Equal.sym(Bool, Nat.is_eq(r, i), True{}, heq) :
            {((_ || False{}) || U32.is_eq(x, v)) && Lg.Regs.kept(xr, xr, [r], 1n+i) == True{} : Bool}
          cp.regs_kept_refl(xr, [r], 1n+i)),
        hne => (
          +hlt = cp.nat_lt_of_le_ne(i, r, h, cp.nat_is_eq_sym_f(r, i, hne))
          +ep = cp.nat_sub_succ_pred(r, i, hlt)
          %Equal.sym(Nat, Nat.sub(r, i), 1n+Nat.sub(r, 1n+i), ep) :
            {Lg.Regs.kept(Con{x, xr}, List.set(&2, U32, Con{x, xr}, _, v), [r], i) == True{} : Bool}
          K.bool.and_i(K.Has([r], i) || U32.is_eq(x, x), Lg.Regs.kept(xr, List.set(&2, U32, xr, Nat.sub(r, 1n+i), v), [r], 1n+i),
            K.bool.or_r(K.Has([r], i), U32.is_eq(x, x), cp.u32_eq_refl(x)),
            cp.regs_kept_set_zero(xr, r, v, 1n+i, cp.fromT(Nat.is_le(1n+i, r), cp.nat_le_succ_of_lt(i, r, hlt))))))

def cp.same_of_call(st: Cr.Cir.State, st2: Cr.Cir.State, +r: Nat, +v: U32,
  +hfix: {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed},
  +hout: {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(st2) == Lg.St.outn(st) : U32}) ->
  {R.Same(st, Lg.St.set(cp.with_regs(st2, Lg.St.regs(st)), r, v), [r]) == True{} : Bool}:
  match st st2:
    case Cr.Cir.State{+regs1, _, _, _, +fi1, +im1, _, +lim1, +in1, +out1, +outn1} Cr.Cir.State{_, _, _, _, +fi2, +im2, _, +lim2, +in2, +out2, +outn2}:
      +elim = Equal.cong(Lg.St.Fixed, U32, f => cp.fixed_lim(f), Lg.St.Fixed{lim2, in2, fi2, im2}, Lg.St.Fixed{lim1, in1, fi1, im1}, hfix)
      +ein = Equal.cong(Lg.St.Fixed, List<&2, Word(8n)>, f => cp.fixed_in(f), Lg.St.Fixed{lim2, in2, fi2, im2}, Lg.St.Fixed{lim1, in1, fi1, im1}, hfix)
      +efi = Equal.cong(Lg.St.Fixed, U32, f => cp.fixed_fi(f), Lg.St.Fixed{lim2, in2, fi2, im2}, Lg.St.Fixed{lim1, in1, fi1, im1}, hfix)
      +eim = Equal.cong(Lg.St.Fixed, U32, f => cp.fixed_im(f), Lg.St.Fixed{lim2, in2, fi2, im2}, Lg.St.Fixed{lim1, in1, fi1, im1}, hfix)
      %Equal.sym(U32, lim2, lim1, elim) : {Lg.Regs.kept(regs1, List.set(&2, U32, regs1, r, v), [r], 0n) && U32.is_eq(_, lim1) && Sd.Name.is_eq(in2, in1) && U32.is_eq(fi2, fi1) && U32.is_eq(im2, im1) && U32.is_eq(outn2, outn1) && Sd.Name.is_eq(out2, out1) == True{} : Bool}
      %Equal.sym(List<&2, Word(8n)>, in2, in1, ein) : {Lg.Regs.kept(regs1, List.set(&2, U32, regs1, r, v), [r], 0n) && U32.is_eq(lim1, lim1) && Sd.Name.is_eq(_, in1) && U32.is_eq(fi2, fi1) && U32.is_eq(im2, im1) && U32.is_eq(outn2, outn1) && Sd.Name.is_eq(out2, out1) == True{} : Bool}
      %Equal.sym(U32, fi2, fi1, efi) : {Lg.Regs.kept(regs1, List.set(&2, U32, regs1, r, v), [r], 0n) && U32.is_eq(lim1, lim1) && Sd.Name.is_eq(in1, in1) && U32.is_eq(_, fi1) && U32.is_eq(im2, im1) && U32.is_eq(outn2, outn1) && Sd.Name.is_eq(out2, out1) == True{} : Bool}
      %Equal.sym(U32, im2, im1, eim) : {Lg.Regs.kept(regs1, List.set(&2, U32, regs1, r, v), [r], 0n) && U32.is_eq(lim1, lim1) && Sd.Name.is_eq(in1, in1) && U32.is_eq(fi1, fi1) && U32.is_eq(_, im1) && U32.is_eq(outn2, outn1) && Sd.Name.is_eq(out2, out1) == True{} : Bool}
      %Equal.sym(U32, outn2, outn1, houtn) : {Lg.Regs.kept(regs1, List.set(&2, U32, regs1, r, v), [r], 0n) && U32.is_eq(lim1, lim1) && Sd.Name.is_eq(in1, in1) && U32.is_eq(fi1, fi1) && U32.is_eq(im1, im1) && U32.is_eq(_, outn1) && Sd.Name.is_eq(out2, out1) == True{} : Bool}
      %Equal.sym(List<&2, Word(8n)>, out2, out1, hout) : {Lg.Regs.kept(regs1, List.set(&2, U32, regs1, r, v), [r], 0n) && U32.is_eq(lim1, lim1) && Sd.Name.is_eq(in1, in1) && U32.is_eq(fi1, fi1) && U32.is_eq(im1, im1) && U32.is_eq(outn1, outn1) && Sd.Name.is_eq(_, out1) == True{} : Bool}
      +hkept = {(%cp.nat_sub_zero(r) : {Lg.Regs.kept(regs1, List.set(&2, U32, regs1, _, v), [r], 0n) == True{} : Bool};
        cp.regs_kept_set_zero(regs1, r, v, 0n, cp.fromT(Nat.is_le(0n, r), N.le_zero(r)))) : {Lg.Regs.kept(regs1, List.set(&2, U32, regs1, r, v), [r], 0n) == True{} : Bool}}
      K.bool.and_i(Lg.Regs.kept(regs1, List.set(&2, U32, regs1, r, v), [r], 0n) && U32.is_eq(lim1, lim1) && Sd.Name.is_eq(in1, in1) && U32.is_eq(fi1, fi1) && U32.is_eq(im1, im1) && U32.is_eq(outn1, outn1), Sd.Name.is_eq(out1, out1),
        K.bool.and_i(Lg.Regs.kept(regs1, List.set(&2, U32, regs1, r, v), [r], 0n) && U32.is_eq(lim1, lim1) && Sd.Name.is_eq(in1, in1) && U32.is_eq(fi1, fi1) && U32.is_eq(im1, im1), U32.is_eq(outn1, outn1),
          K.bool.and_i(Lg.Regs.kept(regs1, List.set(&2, U32, regs1, r, v), [r], 0n) && U32.is_eq(lim1, lim1) && Sd.Name.is_eq(in1, in1) && U32.is_eq(fi1, fi1), U32.is_eq(im1, im1),
            K.bool.and_i(Lg.Regs.kept(regs1, List.set(&2, U32, regs1, r, v), [r], 0n) && U32.is_eq(lim1, lim1) && Sd.Name.is_eq(in1, in1), U32.is_eq(fi1, fi1),
              K.bool.and_i(Lg.Regs.kept(regs1, List.set(&2, U32, regs1, r, v), [r], 0n) && U32.is_eq(lim1, lim1), Sd.Name.is_eq(in1, in1),
                K.bool.and_i(Lg.Regs.kept(regs1, List.set(&2, U32, regs1, r, v), [r], 0n), U32.is_eq(lim1, lim1), hkept, cp.u32_eq_refl(lim1)),
                cp.name_eq_refl(in1)), cp.u32_eq_refl(fi1)), cp.u32_eq_refl(im1)), cp.u32_eq_refl(outn1)), cp.name_eq_refl(out1))

# =============================================================================
# Section 4: Heap, Room, Chain, and Atomic Operation Preservation
# =============================================================================

# Section 4A: Fix, Room, Image, Free-list, Stat, and Count helpers
# ----------------------------------------------------------------

def cp.fix_img_ok(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), HpC.cnt.fix.p2(x, st, h))

def cp.fix_im_lt_fi(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)),
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), HpC.cnt.fix.p4(x, st, h))

def cp.fix_outn(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_zero(Lg.St.outn(st)) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), HpC.cnt.fix.p8(x, st, h))

def cp.fix_out(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.V.no_out(Lg.St.out(st)) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)), Hp.V.no_out(Lg.St.out(st)), HpC.cnt.fix.p9(x, st, h))

def cp.fix_free_cell(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), h)

def cp.fix_mk(+x: Hp.Cx, +st: Cr.Cir.State,
  +h1: {Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool},
  +h2: {U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) == True{} : Bool},
  +h3: {U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) == True{} : Bool},
  +h4: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +h5: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool},
  +h6: {U32.is_le(Lg.St.next(st), 268435456) == True{} : Bool},
  +h7: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
  +h8: {U32.is_zero(Lg.St.outn(st)) == True{} : Bool},
  +h9: {Hp.V.no_out(Lg.St.out(st)) == True{} : Bool},
  +h10: {U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) == True{} : Bool}) ->
  {Hp.Fix(x, st) == True{} : Bool}:
  +h7b = {(%Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), h7) : {Nat.is_eq(_, Mc.Mach.regs()) == True{} : Bool}; {==}) :
    {Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) == True{} : Bool}}
  +p2 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), h1, h2)
  +p3 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), p2, h3)
  +p4 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)),
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), p3, h4)
  +p5 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), p4, h5)
  +p6 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 268435456), p5, h6)
  +p7 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456),
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), p6, h7b)
  +p8 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), p7, h8)
  +p9 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)), Hp.V.no_out(Lg.St.out(st)), p8, h9)
  K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), p9, h10)

def cp.fix_im_ge_307(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool}:
  +him = cp.fix_img_ok(x, st, h)
  K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)), Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st)),
    K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st)),
      Hp.ImgOK.bytes(256n, 0, Lg.St.cells(st)),
      K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st)) &&
        Hp.ImgOK.bytes(256n, 0, Lg.St.cells(st)), Hp.ImgOK.table(Mc.Img.table([]), Lg.St.cells(st), Mc.I.table()),
        K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st)) &&
          Hp.ImgOK.bytes(256n, 0, Lg.St.cells(st)) && Hp.ImgOK.table(Mc.Img.table([]), Lg.St.cells(st), Mc.I.table()),
          Hp.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st), Mc.I.book()), Hp.ImgOK.unf(x, Lg.St.cells(st), him)))))

def cp.cmp_ne_of_gt(c: Cmp, +h: {Cmp.is_gt(c) == True{} : Bool}) -> {Cmp.is_eq(c) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      K.bool.ff({True{} == False{} : Bool}, h)
    case GT{}:
      {==}

def cp.fix_fi_nz(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_zero(Hp.Cx.fi(x)) == False{} : Bool}:
  +h1 = Z.le.of(307, Hp.Cx.im(x), cp.fix_im_ge_307(x, st, h))
  +h2 = Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), cp.fix_im_lt_fi(x, st, h))
  +h3 = N.le_trans(308n, 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), h1, h2)
  +hgt = cp.u32_gt_of_nat(Hp.Cx.fi(x), 0, N.le_trans(1n, 308n, U32.to_nat(Hp.Cx.fi(x)), Unit{}, h3))
  cp.cmp_ne_of_gt(U32.cmp(Hp.Cx.fi(x), 0), hgt)

def cp.fix_next_nz(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_zero(Lg.St.next(st)) == False{} : Bool}:
  +h1 = Z.le.of(307, Hp.Cx.im(x), cp.fix_im_ge_307(x, st, h))
  +h2 = Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), cp.fix_im_lt_fi(x, st, h))
  +h3 = Z.le.of(Hp.Cx.fi(x), Lg.St.next(st), HpC.cnt.fix.fi_le_nx(x, st, h))
  +h4 = N.le_trans(308n, U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)),
    N.le_trans(308n, 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), h1, h2), h3)
  cp.cmp_ne_of_gt(U32.cmp(Lg.St.next(st), 0), cp.u32_gt_of_nat(Lg.St.next(st), 0, N.le_trans(1n, 308n, U32.to_nat(Lg.St.next(st)), Unit{}, h4)))

def cp.fix_own_nz(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +hf: {Hp.Fix(x, st) == True{} : Bool},
  +ho: {Hp.V.own(x, st, c) == True{} : Bool}) -> {U32.is_zero(c) == False{} : Bool}:
  +h1 = Z.le.of(307, Hp.Cx.im(x), cp.fix_im_ge_307(x, st, hf))
  +h2 = Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), cp.fix_im_lt_fi(x, st, hf))
  +h3 = Z.le.of(Hp.Cx.fi(x), c, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), ho))
  +h4 = N.le_trans(308n, U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(c),
    N.le_trans(308n, 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), h1, h2), h3)
  cp.cmp_ne_of_gt(U32.cmp(c, 0), cp.u32_gt_of_nat(c, 0, N.le_trans(1n, 308n, U32.to_nat(c), Unit{}, h4)))

def cp.fix_is_cell_own(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +hf: {Hp.Fix(x, st) == True{} : Bool},
  +ho: {Hp.V.own(x, st, c) == True{} : Bool}) -> {Lg.St.is_cell(st, c) == True{} : Bool}:
  +efi = HpC.cnt.fix.fi(x, st, hf)
  +h2 = {(%efi : {U32.is_le(_, c) && U32.is_lt(c, Lg.St.next(st)) == True{} : Bool}; ho) :
    {U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)) == True{} : Bool}}
  K.bool.or_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)), U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)), h2)

def cp.fix_is_cell_img(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hi: {Hp.V.img(x, Lg.St.cells(st), c) == True{} : Bool}) -> {Lg.St.is_cell(st, c) == True{} : Bool}:
  +eim = HpC.cnt.fix.im(x, st, hf)
  +h1 = K.bool.and_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), hi)
  +h2 = {(%eim : {Bool.not(U32.is_zero(c)) && U32.is_le(c, _) == True{} : Bool}; h1) :
    {Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)) == True{} : Bool}}
  K.bool.or_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)), U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)), h2)

def cp.part_mem_own(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hp: {Hp.Part.of(r, x, st, L) == True{} : Bool}, +hm: {K.Mem(L, c) == True{} : Bool}) ->
  {Hp.V.own(x, st, c) == True{} : Bool}:
  match r:
    case None{}:
      K.bool.ff({Hp.V.own(x, st, c) == True{} : Bool}, hp)
    case Some{+F}:
      +ha = HpV.view.bool.and3_2(Hp.V.nodup(List.append(&2, U32, L, F)), Hp.V.all.own(List.append(&2, U32, L, F), x, st),
        Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp)
      +hl = HpC.cnt.all_own.append_l(L, F, x, st, ha)
      HpC.cnt.all_own.mem(L, x, st, c, hl, hm)

def cp.room_mem_own(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hr: {Hp.Room(x, st, L) == True{} : Bool}, +hm: {K.Mem(L, c) == True{} : Bool}) ->
  {Hp.V.own(x, st, c) == True{} : Bool}:
  +hp = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hr)
  cp.part_mem_own(Hp.V.free(st), x, st, L, c, hp, hm)

def cp.room_is_cell_in(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hr: {Hp.Room(x, st, L) == True{} : Bool}, +hi: {Hp.V.in(x, st, L, c) == True{} : Bool}) ->
  {Lg.St.is_cell(st, c) == True{} : Bool}:
  +hf = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hr)
  cp.or_elim(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c), {Lg.St.is_cell(st, c) == True{} : Bool}, hi,
    hm => cp.fix_is_cell_own(x, st, c, hf, cp.room_mem_own(x, st, L, c, hr, hm)),
    hg => cp.fix_is_cell_img(x, st, c, hf, hg))

def cp.room_in_nz(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hr: {Hp.Room(x, st, L) == True{} : Bool}, +hi: {Hp.V.in(x, st, L, c) == True{} : Bool}) ->
  {U32.is_zero(c) == False{} : Bool}:
  +hf = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hr)
  cp.or_elim(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c), {U32.is_zero(c) == False{} : Bool}, hi,
    hm => cp.fix_own_nz(x, st, c, hf, cp.room_mem_own(x, st, L, c, hr, hm)),
    hg => K.bool.not_t(U32.is_zero(c), HpV.view.bool.and3_1(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), hg)))

def cp.cnt_lt_half(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +c: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hcnt: {Hp.Cnt(Lg.St.cells(st), L, rs) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +hm: {K.Mem(L, c) == True{} : Bool},
  +hctd: {Hp.V.counted(Lg.St.cells(st), c) == True{} : Bool}) ->
  {U32.is_lt(Hp.Fd(1n, Lg.St.cells(st), c), 2147483648) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +ef1 = HpC.cnt.cnt_go.at(L, m, L, rs, c, hcnt, hm, hctd)
  +hnx = N.le_rw_r(U32.to_nat(Lg.St.next(st)), U32.to_nat(268435456), N.D(28n, 1n), HpC.cnt.val_268435456(),
    HpV.view.u32.le_to_nat(Lg.St.next(st), 268435456, HpC.cnt.fix.nx_le(x, st, hfix)))
  +hlen = N.le_trans(List.length(&2, U32, L), U32.to_nat(Lg.St.next(st)), N.D(28n, 1n),
    HpC.cnt.part.len_le(Hp.V.free(st), x, st, L, hpart), hnx)
  +hrefs = N.le_trans(Hp.V.refs(L, m, c), HpC.cnt.triple(List.length(&2, U32, L)), HpC.cnt.triple(N.D(28n, 1n)),
    HpC.cnt.refs.le(L, m, c), HpC.cnt.triple_mono(List.length(&2, U32, L), N.D(28n, 1n), hlen))
  +hrt0 = N.le_trans(Hp.Rt.count(rs, c), List.length(&2, Hp.Rt, rs), 64n,
    HpC.cnt.rt_count.le(rs, c), HpV.view.nat.le_to_T(List.length(&2, Hp.Rt, rs), 64n, hb))
  +hrt = HpC.cnt.le_to_D(Hp.Rt.count(rs, c), 28n, hrt0, Unit{})
  +hsum4 = HpC.cnt.bound_step(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c), 28n, hrefs, hrt)
  +hsum5 = N.le_rw_r(1n+Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)), N.D(31n, 1n), U32.to_nat(2147483648),
    Equal.sym(Nat, U32.to_nat(2147483648), N.D(31n, 1n), HpC.cnt.val_2147483648()), hsum4)
  +hlt = N.le_rw_l(1n+Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)), 1n+U32.to_nat(Hp.Fd(1n, m, c)), U32.to_nat(2147483648),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)), U32.to_nat(Hp.Fd(1n, m, c)),
      Equal.sym(Nat, U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)), ef1)),
    hsum5)
  HpV.view.u32.of_nat_lt(Hp.Fd(1n, m, c), 2147483648, hlt)

# Image, Free-list, Stat, and Hw preservation helpers
# ---------------------------------------------------

def cp.imgok_put_own(+x: Hp.Cx, +st: Cr.Cir.State, +o: U32, +cell: Cr.Cir.Cell,
  +hf: {Hp.Fix(x, st) == True{} : Bool}, +ho: {U32.is_le(Hp.Cx.fi(x), o) == True{} : Bool}) ->
  {Hp.ImgOK(x, Cr.Cir.Cells.set(Lg.St.cells(st), o, cell)) == True{} : Bool}:
  +him = cp.fix_img_ok(x, st, hf)
  +hlt = Z.lt.to(Hp.Cx.im(x), o, N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(o),
    Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), cp.fix_im_lt_fi(x, st, hf)), Z.le.of(Hp.Cx.fi(x), o, ho)))
  I.img.frame(x, Lg.St.cells(st), Cr.Cir.Cells.set(Lg.St.cells(st), o, cell), him, I.img.put(x, Lg.St.cells(st), o, cell, hlt))

def cp.imgok_store_own(+x: Hp.Cx, +st: Cr.Cir.State, +o: U32, +k: Nat, +v: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool}, +ho: {U32.is_le(Hp.Cx.fi(x), o) == True{} : Bool}) ->
  {Hp.ImgOK(x, Cr.Cir.Cells.set(Lg.St.cells(st), o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(Lg.St.cells(st), o), v))) == True{} : Bool}:
  +him = cp.fix_img_ok(x, st, hf)
  +hlt = Z.lt.to(Hp.Cx.im(x), o, N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(o),
    Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), cp.fix_im_lt_fi(x, st, hf)), Z.le.of(Hp.Cx.fi(x), o, ho)))
  +hout = K.bool.or_l(U32.is_lt(Hp.Cx.im(x), o), Nat.is_eq(k, 1n) && (U32.is_lt(o, Mc.I.table()) || U32.is_le(Mc.I.book(), o)), hlt)
  I.img.frame(x, Lg.St.cells(st), Cr.Cir.Cells.set(Lg.St.cells(st), o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(Lg.St.cells(st), o), v)),
    him, I.img.store(x, Lg.St.cells(st), o, k, v, hout))

def cp.u32_add_nat(+a: U32, +b: U32, +bnd: U32, h: N.Le(Nat.add(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(bnd))) ->
  {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  +e1 = Equal.trans(U32, U32.add(a, b), U32.add(U32.from_nat(U32.to_nat(a)), U32.from_nat(U32.to_nat(b))),
    U32.from_nat(Nat.add(U32.to_nat(a), U32.to_nat(b))),
    Equal.trans(U32, U32.add(a, b), U32.add(U32.from_nat(U32.to_nat(a)), b),
      U32.add(U32.from_nat(U32.to_nat(a)), U32.from_nat(U32.to_nat(b))),
      Equal.cong(U32, U32, z => U32.add(z, b), a, U32.from_nat(U32.to_nat(a)), Equal.sym(U32, U32.from_nat(U32.to_nat(a)), a, Z.from.to(a))),
      Equal.cong(U32, U32, z => U32.add(U32.from_nat(U32.to_nat(a)), z), b, U32.from_nat(U32.to_nat(b)), Equal.sym(U32, U32.from_nat(U32.to_nat(b)), b, Z.from.to(b)))),
    Z.add.from(U32.to_nat(a), U32.to_nat(b)))
  Equal.trans(Nat, U32.to_nat(U32.add(a, b)), U32.to_nat(U32.from_nat(Nat.add(U32.to_nat(a), U32.to_nat(b)))),
    Nat.add(U32.to_nat(a), U32.to_nat(b)),
    Equal.cong(U32, Nat, z => U32.to_nat(z), U32.add(a, b), U32.from_nat(Nat.add(U32.to_nat(a), U32.to_nat(b))), e1),
    cp.from_nat_to_nat(Nat.add(U32.to_nat(a), U32.to_nat(b)), bnd, h))

def cp.le_add_283(+a: Nat, h: N.Le(1n+a, 25n)) -> N.Le(Nat.add(283n, a), 307n):
  N.le_trans(Nat.add(283n, a), Nat.add(283n, 24n), 307n,
    N.add_mono(283n, 283n, a, 24n, N.le_refl(283n), h), Unit{})

def cp.imgok_table_cell(+x: Hp.Cx, +st: Cr.Cir.State, +tg: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool}, +ht: {U32.is_lt(tg, 25) == True{} : Bool}) ->
  {Lg.St.is_cell(st, U32.add(Mc.I.table(), tg)) == True{} : Bool}:
  +htn = Z.lt.of(tg, 25, ht)
  +hsum = cp.le_add_283(U32.to_nat(tg), htn)
  +eadd = cp.u32_add_nat(283, tg, 307, hsum)
  +c = U32.add(Mc.I.table(), tg)
  +hgt0 = cp.u32_gt_of_nat(c, 0, N.le_rw_r(1n, Nat.add(283n, U32.to_nat(tg)), U32.to_nat(c), Equal.sym(Nat, U32.to_nat(c), Nat.add(283n, U32.to_nat(tg)), eadd), Unit{}))
  +hnz = K.bool.not_f(U32.is_zero(c), cp.cmp_ne_of_gt(U32.cmp(c, 0), hgt0))
  +hle307 = Z.le.to(c, 307, N.le_rw_l(Nat.add(283n, U32.to_nat(tg)), U32.to_nat(c), 307n,
    Equal.sym(Nat, U32.to_nat(c), Nat.add(283n, U32.to_nat(tg)), eadd), hsum))
  +hleim = Z.le.to(c, Hp.Cx.im(x), N.le_trans(U32.to_nat(c), 307n, U32.to_nat(Hp.Cx.im(x)), Z.le.of(c, 307, hle307), Z.le.of(307, Hp.Cx.im(x), cp.fix_im_ge_307(x, st, hf))))
  +eim = HpC.cnt.fix.im(x, st, hf)
  +hleim2 = {(%eim : {U32.is_le(c, _) == True{} : Bool}; hleim) : {U32.is_le(c, Lg.St.image(st)) == True{} : Bool}}
  K.bool.or_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)), U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)),
    K.bool.and_i(Bool.not(U32.is_zero(c)), U32.is_le(c, Lg.St.image(st)), hnz, hleim2))

def cp.u32_is_eq_sym_f(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == False{} : Bool}) -> {U32.is_eq(b, a) == False{} : Bool}:
  K.bool.case(U32.is_eq(b, a), {U32.is_eq(b, a) == False{} : Bool},
    ht => (
      +eq = cp.u32_is_eq_ok(b, a, ht)
      K.bool.tf({U32.is_eq(b, a) == False{} : Bool}, Equal.trans(Bool, True{}, U32.is_eq(a, b), False{},
        Equal.sym(Bool, U32.is_eq(a, b), True{}, (%eq : {U32.is_eq(_, b) == True{} : Bool}; cp.u32_eq_refl(b))), h))),
    hf => hf)

def cp.vcons_inv(+c: U32, r: Maybe<&2, List<&2, U32>>, +F: List<&2, U32>, -G: Type,
  +e: {Hp.V.cons(c, r) == Some{F} : Maybe<&2, List<&2, U32>>},
  k: @+F2: List<&2, U32> -> @+ef: {F == Con{c, F2} : List<&2, U32>} -> @+er: {r == Some{F2} : Maybe<&2, List<&2, U32>>} -> G) -> G:
  match r:
    case Some{+F2}:
      k(F2, Equal.sym(List<&2, U32>, Con{c, F2}, F, cp.some_eq(List<&2, U32>, Con{c, F2}, F, e)), {==})
    case None{}:
      cp.none_ne_some(List<&2, U32>, G, F, e)

def cp.free_list_zero(n: Nat, +m: Cr.Cir.Cells) -> {Hp.Free.list(n, m, 0) == Some{[]} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def cp.free_list_more(n: Nat, +m: Cr.Cir.Cells, +c: U32, +F: List<&2, U32>,
  +e: {Hp.Free.list(n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}) ->
  {Hp.Free.list(1n+n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      K.bool.case(U32.is_zero(c), {Hp.Free.list(1n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
        hz => (
          +ef = cp.some_eq(List<&2, U32>, [], F, (%hz : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}; e))
          %Equal.sym(Bool, U32.is_zero(c), True{}, hz) : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(0n, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
          Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, z => Some{z}, [], F, ef)),
        hnz => cp.none_ne_some(List<&2, U32>, {Hp.Free.list(1n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}, F,
          (%hnz : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}; e)))
    case 1n++k:
      K.bool.case(U32.is_zero(c), {Hp.Free.list(2n+k, m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
        hz => (
          +ef = cp.some_eq(List<&2, U32>, [], F, (%hz : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; e))
          %Equal.sym(Bool, U32.is_zero(c), True{}, hz) : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(1n+k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
          Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, z => Some{z}, [], F, ef)),
        hnz => K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()), {Hp.Free.list(2n+k, m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
          hfr => (
            +e1 = {(%hfr : {Hp.V.free.step(False{}, _, c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>};
              (%hnz : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; e)) :
              {Hp.V.cons(c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}}
            cp.vcons_inv(c, Hp.Free.list(k, m, Hp.Fd(1n, m, c)), F, {Hp.Free.list(2n+k, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}, e1,
              F2 => ef => er => (
                +ih = cp.free_list_more(k, m, Hp.Fd(1n, m, c), F2, er)
                %Equal.sym(Bool, U32.is_zero(c), False{}, hnz) :
                  {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(1n+k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
                %Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), True{}, hfr) :
                  {Hp.V.free.step(False{}, _, c, Hp.Free.list(1n+k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
                %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.Free.list(1n+k, m, Hp.Fd(1n, m, c)), Some{F2}, ih) :
                  {Hp.V.cons(c, _) == Some{F} : Maybe<&2, List<&2, U32>>}
                Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, z => Some{z}, Con{c, F2}, F, Equal.sym(List<&2, U32>, F, Con{c, F2}, ef))))),
          hnfr => cp.none_ne_some(List<&2, U32>, {Hp.Free.list(2n+k, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}, F,
            (%hnfr : {Hp.V.free.step(False{}, _, c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>};
             (%hnz : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; e)))))

def cp.free_list_set_not_in(n: Nat, +m: Cr.Cir.Cells, +c: U32, +F: List<&2, U32>, +o: U32, +cell: Cr.Cir.Cell,
  +e: {Hp.Free.list(n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
  +hn: {K.Mem(F, o) == False{} : Bool}) ->
  {Hp.Free.list(n, Cr.Cir.Cells.set(m, o, cell), c) == Some{F} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      e
    case 1n++k:
      +m2 = Cr.Cir.Cells.set(m, o, cell)
      K.bool.case(U32.is_zero(c), {Hp.Free.list(1n+k, m2, c) == Some{F} : Maybe<&2, List<&2, U32>>},
        hz => (
          +ef = cp.some_eq(List<&2, U32>, [], F, (%hz : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; e))
          %Equal.sym(Bool, U32.is_zero(c), True{}, hz) : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m2, c), Mc.K.free()), c, Hp.Free.list(k, m2, Hp.Fd(1n, m2, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
          Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, z => Some{z}, [], F, ef)),
        hnz => K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()), {Hp.Free.list(1n+k, m2, c) == Some{F} : Maybe<&2, List<&2, U32>>},
          hfr => (
            +e1 = {(%hfr : {Hp.V.free.step(False{}, _, c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>};
              (%hnz : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; e)) :
              {Hp.V.cons(c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}}
            cp.vcons_inv(c, Hp.Free.list(k, m, Hp.Fd(1n, m, c)), F, {Hp.Free.list(1n+k, m2, c) == Some{F} : Maybe<&2, List<&2, U32>>}, e1,
              F2 => ef => er => (
                +hn2 = {(%ef : {K.Mem(_, o) == False{} : Bool}; hn) : {Bool.or(U32.is_eq(c, o), K.Mem(F2, o)) == False{} : Bool}}
                +hne_co = cp.or_fl(U32.is_eq(c, o), K.Mem(F2, o), hn2)
                +hne_oc = cp.u32_is_eq_sym_f(c, o, hne_co)
                +hnF2 = cp.or_fr(U32.is_eq(c, o), K.Mem(F2, o), hn2)
                +ecell = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c),
                  Bool.pick(Cr.Cir.Cell, U32.is_eq(o, c), cell, Cr.Cir.Cells.get(m, c)), Cr.Cir.Cells.get(m, c),
                  Lg.cells.get_set(m, o, cell, c),
                  (%Equal.sym(Bool, U32.is_eq(o, c), False{}, hne_oc) : {Bool.pick(Cr.Cir.Cell, _, cell, Cr.Cir.Cells.get(m, c)) == Cr.Cir.Cells.get(m, c) : Cr.Cir.Cell}; {==}))
                +ef0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), ecell)
                +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), ecell)
                +ih = cp.free_list_set_not_in(k, m, Hp.Fd(1n, m, c), F2, o, cell, er, hnF2)
                %Equal.sym(Bool, U32.is_zero(c), False{}, hnz) :
                  {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m2, c), Mc.K.free()), c, Hp.Free.list(k, m2, Hp.Fd(1n, m2, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
                %Equal.sym(U32, Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef0) :
                  {Hp.V.free.step(False{}, U32.is_eq(U32.and(_, 63), Mc.K.free()), c, Hp.Free.list(k, m2, Hp.Fd(1n, m2, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
                %Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), True{}, hfr) :
                  {Hp.V.free.step(False{}, _, c, Hp.Free.list(k, m2, Hp.Fd(1n, m2, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
                %Equal.sym(U32, Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), ef1) :
                  {Hp.V.cons(c, Hp.Free.list(k, m2, _)) == Some{F} : Maybe<&2, List<&2, U32>>}
                %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.Free.list(k, m2, Hp.Fd(1n, m, c)), Some{F2}, ih) :
                  {Hp.V.cons(c, _) == Some{F} : Maybe<&2, List<&2, U32>>}
                Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, z => Some{z}, Con{c, F2}, F, Equal.sym(List<&2, U32>, F, Con{c, F2}, ef))))),
          hnfr => cp.none_ne_some(List<&2, U32>, {Hp.Free.list(1n+k, m2, c) == Some{F} : Maybe<&2, List<&2, U32>>}, F,
            (%hnfr : {Hp.V.free.step(False{}, _, c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>};
             (%hnz : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; e)))))

def cp.free_list_nz_inv(n: Nat, +m: Cr.Cir.Cells, +c: U32, +F: List<&2, U32>, -G: Type,
  +e: {Hp.Free.list(n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
  +hnz: {U32.is_zero(c) == False{} : Bool},
  k: @+F2: List<&2, U32> -> @+ef: {F == Con{c, F2} : List<&2, U32>} ->
     @+er: {Hp.Free.list(n, m, Hp.Fd(1n, m, c)) == Some{F2} : Maybe<&2, List<&2, U32>>} -> G) -> G:
  match n:
    case 0n:
      cp.none_ne_some(List<&2, U32>, G, F, (%hnz : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}; e))
    case 1n++j:
      K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()), G,
        hfr => (
          +e1 = {(%hfr : {Hp.V.free.step(False{}, _, c, Hp.Free.list(j, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>};
            (%hnz : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(j, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; e)) :
            {Hp.V.cons(c, Hp.Free.list(j, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}}
          cp.vcons_inv(c, Hp.Free.list(j, m, Hp.Fd(1n, m, c)), F, G, e1,
            F2 => ef => er => k(F2, ef, cp.free_list_more(j, m, Hp.Fd(1n, m, c), F2, er)))),
        hnfr => cp.none_ne_some(List<&2, U32>, G, F,
          (%hnfr : {Hp.V.free.step(False{}, _, c, Hp.Free.list(j, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>};
           (%hnz : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(j, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; e))))

def cp.stat_go_set_nonstatic(n: Nat, +m: Cr.Cir.Cells, +s: U32, +o: U32, +cell: Cr.Cir.Cell,
  +hns: {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, cell), Mc.F.static()), 0) == False{} : Bool}) ->
  N.Le(R.Stat.go(n, Cr.Cir.Cells.set(m, o, cell), s), R.Stat.go(n, m, s)):
  match n:
    case 0n:
      Unit{}
    case 1n++k:
      +m2 = Cr.Cir.Cells.set(m, o, cell)
      +ih = cp.stat_go_set_nonstatic(k, m, U32.inc(s), o, cell, hns)
      K.bool.case(U32.is_eq(o, s),
        N.Le(Nat.add(Bool.pick(Nat, Hp.Fl(m2, s, Mc.F.static()), 1n, 0n), R.Stat.go(k, m2, U32.inc(s))),
             Nat.add(Bool.pick(Nat, Hp.Fl(m, s, Mc.F.static()), 1n, 0n), R.Stat.go(k, m, U32.inc(s)))),
        heq => (
          +ec = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, s), Bool.pick(Cr.Cir.Cell, U32.is_eq(o, s), cell, Cr.Cir.Cells.get(m, s)), cell,
            Lg.cells.get_set(m, o, cell, s), (%Equal.sym(Bool, U32.is_eq(o, s), True{}, heq) : {Bool.pick(Cr.Cir.Cell, _, cell, Cr.Cir.Cells.get(m, s)) == cell : Cr.Cir.Cell}; {==}))
          +ef = Equal.trans(Bool, Hp.Fl(m2, s, Mc.F.static()), U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, cell), Mc.F.static()), 0), False{},
            Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0), Cr.Cir.Cells.get(m2, s), cell, ec), hns)
          %Equal.sym(Bool, Hp.Fl(m2, s, Mc.F.static()), False{}, ef) :
            N.Le(Nat.add(Bool.pick(Nat, _, 1n, 0n), R.Stat.go(k, m2, U32.inc(s))),
                 Nat.add(Bool.pick(Nat, Hp.Fl(m, s, Mc.F.static()), 1n, 0n), R.Stat.go(k, m, U32.inc(s))))
          N.le_trans(R.Stat.go(k, m2, U32.inc(s)), R.Stat.go(k, m, U32.inc(s)),
            Nat.add(Bool.pick(Nat, Hp.Fl(m, s, Mc.F.static()), 1n, 0n), R.Stat.go(k, m, U32.inc(s))),
            ih, N.le_add_l(Bool.pick(Nat, Hp.Fl(m, s, Mc.F.static()), 1n, 0n), R.Stat.go(k, m, U32.inc(s))))),
        hne => (
          +ec = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, s), Bool.pick(Cr.Cir.Cell, U32.is_eq(o, s), cell, Cr.Cir.Cells.get(m, s)), Cr.Cir.Cells.get(m, s),
            Lg.cells.get_set(m, o, cell, s), (%Equal.sym(Bool, U32.is_eq(o, s), False{}, hne) : {Bool.pick(Cr.Cir.Cell, _, cell, Cr.Cir.Cells.get(m, s)) == Cr.Cir.Cells.get(m, s) : Cr.Cir.Cell}; {==}))
          +ef = Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0), Cr.Cir.Cells.get(m2, s), Cr.Cir.Cells.get(m, s), ec)
          %Equal.sym(Bool, Hp.Fl(m2, s, Mc.F.static()), Hp.Fl(m, s, Mc.F.static()), ef) :
            N.Le(Nat.add(Bool.pick(Nat, _, 1n, 0n), R.Stat.go(k, m2, U32.inc(s))),
                 Nat.add(Bool.pick(Nat, Hp.Fl(m, s, Mc.F.static()), 1n, 0n), R.Stat.go(k, m, U32.inc(s))))
          N.add_mono(Bool.pick(Nat, Hp.Fl(m, s, Mc.F.static()), 1n, 0n), Bool.pick(Nat, Hp.Fl(m, s, Mc.F.static()), 1n, 0n),
            R.Stat.go(k, m2, U32.inc(s)), R.Stat.go(k, m, U32.inc(s)),
            N.le_refl(Bool.pick(Nat, Hp.Fl(m, s, Mc.F.static()), 1n, 0n)), ih)))

def cp.stat_go_store1(n: Nat, +m: Cr.Cir.Cells, +s: U32, +o: U32, +v: U32) ->
  {R.Stat.go(n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), s) == R.Stat.go(n, m, s) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++k:
      +cell = Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)
      +m2 = Cr.Cir.Cells.set(m, o, cell)
      +ih = cp.stat_go_store1(k, m, U32.inc(s), o, v)
      +ef = K.bool.case(U32.is_eq(o, s), {Hp.Fl(m2, s, Mc.F.static()) == Hp.Fl(m, s, Mc.F.static()) : Bool},
        heq => (
          +eos = cp.u32_is_eq_ok(o, s, heq)
          +ec = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, s), Bool.pick(Cr.Cir.Cell, U32.is_eq(o, s), cell, Cr.Cir.Cells.get(m, s)), cell,
            Lg.cells.get_set(m, o, cell, s), (%Equal.sym(Bool, U32.is_eq(o, s), True{}, heq) : {Bool.pick(Cr.Cir.Cell, _, cell, Cr.Cir.Cells.get(m, s)) == cell : Cr.Cir.Cell}; {==}))
          +ef0 = Equal.trans(U32, Hp.Fd(0n, m2, s), Cr.Cir.Cell.get(0n, cell), Hp.Fd(0n, m, s),
            Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, s), cell, ec),
            Equal.trans(U32, Cr.Cir.Cell.get(0n, cell), Hp.Fd(0n, m, o), Hp.Fd(0n, m, s),
              Lg.cell.get_set(1n, Cr.Cir.Cells.get(m, o), v, 0n, {==}, {==}),
              Equal.cong(U32, U32, z => Hp.Fd(0n, m, z), o, s, eos)))
          Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, s), Hp.Fd(0n, m, s), ef0)),
        hne => (
          +ec = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, s), Bool.pick(Cr.Cir.Cell, U32.is_eq(o, s), cell, Cr.Cir.Cells.get(m, s)), Cr.Cir.Cells.get(m, s),
            Lg.cells.get_set(m, o, cell, s), (%Equal.sym(Bool, U32.is_eq(o, s), False{}, hne) : {Bool.pick(Cr.Cir.Cell, _, cell, Cr.Cir.Cells.get(m, s)) == Cr.Cir.Cells.get(m, s) : Cr.Cir.Cell}; {==}))
          Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0), Cr.Cir.Cells.get(m2, s), Cr.Cir.Cells.get(m, s), ec)))
      %Equal.sym(Bool, Hp.Fl(m2, s, Mc.F.static()), Hp.Fl(m, s, Mc.F.static()), ef) :
        {Nat.add(Bool.pick(Nat, _, 1n, 0n), R.Stat.go(k, m2, U32.inc(s))) == Nat.add(Bool.pick(Nat, Hp.Fl(m, s, Mc.F.static()), 1n, 0n), R.Stat.go(k, m, U32.inc(s))) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m, s, Mc.F.static()), 1n, 0n), z),
        R.Stat.go(k, m2, U32.inc(s)), R.Stat.go(k, m, U32.inc(s)), ih)

def cp.stat_go_add(a: Nat, +b: Nat, +m: Cr.Cir.Cells, +s: U32, +e: U32, +bnd: U32,
  +hadd: {Nat.add(U32.to_nat(s), a) == U32.to_nat(e) : Nat},
  +hle: N.Le(U32.to_nat(e), U32.to_nat(bnd))) ->
  {R.Stat.go(Nat.add(a, b), m, s) == Nat.add(R.Stat.go(a, m, s), R.Stat.go(b, m, e)) : Nat}:
  match a:
    case 0n:
      +es = cp.u32_to_nat_inj(s, e, Equal.trans(Nat, U32.to_nat(s), Nat.add(U32.to_nat(s), 0n), U32.to_nat(e),
        Equal.sym(Nat, Nat.add(U32.to_nat(s), 0n), U32.to_nat(s), N.add_zero(U32.to_nat(s))), hadd))
      Equal.cong(U32, Nat, z => R.Stat.go(b, m, z), s, e, es)
    case 1n++p:
      +hs_lt = Z.lt.to(s, bnd, N.le_trans(1n+U32.to_nat(s), U32.to_nat(e), U32.to_nat(bnd),
        N.le_rw_r(1n+U32.to_nat(s), Nat.add(U32.to_nat(s), 1n+p), U32.to_nat(e), hadd,
          N.le_rw_l(Nat.add(U32.to_nat(s), 1n), 1n+U32.to_nat(s), Nat.add(U32.to_nat(s), 1n+p), cp.nat_add_1(U32.to_nat(s)),
            N.add_mono(U32.to_nat(s), U32.to_nat(s), 1n, 1n+p, N.le_refl(U32.to_nat(s)), N.le_zero(p)))), hle))
      +einc = cp.u32_inc_exact(s, bnd, hs_lt)
      +hadd2 = Equal.trans(Nat, Nat.add(U32.to_nat(U32.inc(s)), p), Nat.add(1n+U32.to_nat(s), p), U32.to_nat(e),
        Equal.cong(Nat, Nat, z => Nat.add(z, p), U32.to_nat(U32.inc(s)), 1n+U32.to_nat(s), einc),
        Equal.trans(Nat, 1n+Nat.add(U32.to_nat(s), p), Nat.add(U32.to_nat(s), 1n+p), U32.to_nat(e),
          Equal.sym(Nat, Nat.add(U32.to_nat(s), 1n+p), 1n+Nat.add(U32.to_nat(s), p), N.add_succ_r(U32.to_nat(s), p)), hadd))
      +ih = cp.stat_go_add(p, b, m, U32.inc(s), e, bnd, hadd2, hle)
      +x0 = Bool.pick(Nat, Hp.Fl(m, s, Mc.F.static()), 1n, 0n)
      Equal.trans(Nat, Nat.add(x0, R.Stat.go(Nat.add(p, b), m, U32.inc(s))),
        Nat.add(x0, Nat.add(R.Stat.go(p, m, U32.inc(s)), R.Stat.go(b, m, e))),
        Nat.add(Nat.add(x0, R.Stat.go(p, m, U32.inc(s))), R.Stat.go(b, m, e)),
        Equal.cong(Nat, Nat, z => Nat.add(x0, z), R.Stat.go(Nat.add(p, b), m, U32.inc(s)), Nat.add(R.Stat.go(p, m, U32.inc(s)), R.Stat.go(b, m, e)), ih),
        Equal.sym(Nat, Nat.add(Nat.add(x0, R.Stat.go(p, m, U32.inc(s))), R.Stat.go(b, m, e)),
          Nat.add(x0, Nat.add(R.Stat.go(p, m, U32.inc(s)), R.Stat.go(b, m, e))), HpC.cnt.nat.add_assoc(x0, R.Stat.go(p, m, U32.inc(s)), R.Stat.go(b, m, e))))

# Section 4B: Chain helpers (chs_head_ok, chs_len_le_max, nth_chain_elem)
# -----------------------------------------------------------------------

def cp.chs_go_with_regs(as: List<&2, A.Ag>, +x: Hp.Cx, st: Cr.Cir.State, +regs: List<&2, U32>, +c: U32) ->
  {Hp.Chs.go(as, x, cp.with_regs(st, regs), c) == Hp.Chs.go(as, x, st, c) : Bool}:
  match as st:
    case Nil{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case Con{+ag, +rest} Cr.Cir.State{+r0, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s1 = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +s0 = {Cr.Cir.State{r0, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +ih = cp.chs_go_with_regs(rest, x, s0, regs, Hp.Fd(1n, cells, c))
      Equal.cong(Bool, Bool, z => (Hp.V.own(x, s0, c) && Cr.Cir.is_cell(c, image, first, next) &&
        Bool.not(Hp.Fl(cells, c, Mc.F.static())) && U32.is_eq(Hp.Tg(cells, c), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(cells, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(cells, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
        Hp.V.held.at(x, s0, Hp.Fd(2n, cells, c), 0n, Hp.V.ag.t(ag))) && z,
        Hp.Chs.go(rest, x, s1, Hp.Fd(1n, cells, c)), Hp.Chs.go(rest, x, s0, Hp.Fd(1n, cells, c)), ih)

def cp.chs_all_with_regs(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +regs: List<&2, U32>) ->
  {Hp.Chs.all(chs, x, cp.with_regs(st, regs)) == Hp.Chs.all(chs, x, st) : Bool}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      +e1 = cp.chs_go_with_regs(as, x, st, regs, c)
      +e2 = cp.chs_all_with_regs(rest, x, st, regs)
      Equal.trans(Bool, Hp.Chs.go(as, x, cp.with_regs(st, regs), c) && Hp.Chs.all(rest, x, cp.with_regs(st, regs)),
        Hp.Chs.go(as, x, st, c) && Hp.Chs.all(rest, x, cp.with_regs(st, regs)),
        Hp.Chs.go(as, x, st, c) && Hp.Chs.all(rest, x, st),
        Equal.cong(Bool, Bool, z => z && Hp.Chs.all(rest, x, cp.with_regs(st, regs)), Hp.Chs.go(as, x, cp.with_regs(st, regs), c), Hp.Chs.go(as, x, st, c), e1),
        Equal.cong(Bool, Bool, z => Hp.Chs.go(as, x, st, c) && z, Hp.Chs.all(rest, x, cp.with_regs(st, regs)), Hp.Chs.all(rest, x, st), e2))

def cp.chs_with_regs(+chs: List<&2, Hp.Ch>, +x: Hp.Cx, st: Cr.Cir.State, +regs: List<&2, U32>) ->
  {Hp.Chs(chs, x, cp.with_regs(st, regs)) == Hp.Chs(chs, x, st) : Bool}:
  match st:
    case Cr.Cir.State{+r0, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{r0, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      Equal.cong(Bool, Bool, z => z && Hp.V.nodup(Hp.Chs.nodes(chs, cells)),
        Hp.Chs.all(chs, x, cp.with_regs(s0, regs)), Hp.Chs.all(chs, x, s0), cp.chs_all_with_regs(chs, x, s0, regs))

def cp.list_append_nil(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, []) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +xr}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z}, List.append(&2, A, xr, []), xr, cp.list_append_nil(A, xr))

def cp.chs_head_ok(+ce: U32, +es: List<&2, A.Ag>, +chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State,
  +hc: {Hp.Chs(Con{Hp.Ch{ce, es}, chs}, x, st) == True{} : Bool}) ->
  {Hp.Chs([Hp.Ch{ce, es}], x, st) == True{} : Bool}:
  +hall = K.bool.and_l(Hp.Chs.all(Con{Hp.Ch{ce, es}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ce, es}, chs}, Lg.St.cells(st))), hc)
  +hnd = K.bool.and_r(Hp.Chs.all(Con{Hp.Ch{ce, es}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ce, es}, chs}, Lg.St.cells(st))), hc)
  +hgo = K.bool.and_l(Hp.Chs.go(es, x, st, ce), Hp.Chs.all(chs, x, st), hall)
  +hnd1 = HpC.cnt.nodup.append_l(Hp.Chs.nodes.go(es, Lg.St.cells(st), ce), Hp.Chs.nodes(chs, Lg.St.cells(st)), hnd)
  +eapp = cp.list_append_nil(U32, Hp.Chs.nodes.go(es, Lg.St.cells(st), ce))
  +hnd2 = {(%Equal.sym(List<&2, U32>, List.append(&2, U32, Hp.Chs.nodes.go(es, Lg.St.cells(st), ce), []), Hp.Chs.nodes.go(es, Lg.St.cells(st), ce), eapp) :
    {Hp.V.nodup(_) == True{} : Bool}; hnd1) : {Hp.V.nodup(Hp.Chs.nodes([Hp.Ch{ce, es}], Lg.St.cells(st))) == True{} : Bool}}
  K.bool.and_i(Hp.Chs.go(es, x, st, ce) && True{}, Hp.V.nodup(Hp.Chs.nodes([Hp.Ch{ce, es}], Lg.St.cells(st))),
    K.bool.and_i(Hp.Chs.go(es, x, st, ce), True{}, hgo, {==}), hnd2)

def cp.chs_nodes_len(es: List<&2, A.Ag>, +m: Cr.Cir.Cells, +ce: U32) ->
  {List.length(&2, U32, Hp.Chs.nodes.go(es, m, ce)) == List.length(&2, A.Ag, es) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, ce))),
        List.length(&2, A.Ag, rest), cp.chs_nodes_len(rest, m, Hp.Fd(1n, m, ce)))

def cp.own_not_img(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool}, +ho: {Hp.V.own(x, st, c) == True{} : Bool}) ->
  {Hp.V.img(x, Lg.St.cells(st), c) == False{} : Bool}:
  +h1 = Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), cp.fix_im_lt_fi(x, st, hf))
  +h2 = Z.le.of(Hp.Cx.fi(x), c, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), ho))
  +hgt = N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(c), h1, h2)
  +hnl = HpC.cnt.u32.le_false_of_lt(c, Hp.Cx.im(x), hgt)
  HpC.cnt.bool.and_f_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), c, Mc.F.static()),
    HpC.cnt.bool.and_f_r(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), hnl))

def cp.mem_of_own_in(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool}, +ho: {Hp.V.own(x, st, c) == True{} : Bool},
  +hi: {Hp.V.in(x, st, L, c) == True{} : Bool}) -> {K.Mem(L, c) == True{} : Bool}:
  +hni = cp.own_not_img(x, st, c, hf, ho)
  (%cp.or_r_false(K.Mem(L, c)) : {_ == True{} : Bool};
   (%hni : {Bool.or(K.Mem(L, c), _) == True{} : Bool}; hi))

def cp.all_in_mem(ps: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +ha: {Hp.V.all.in(ps, x, st, L) == True{} : Bool}, +hm: {K.Mem(ps, c) == True{} : Bool}) ->
  {Hp.V.in(x, st, L, c) == True{} : Bool}:
  match ps:
    case Nil{}:
      K.bool.ff({Hp.V.in(x, st, L, c) == True{} : Bool}, hm)
    case Con{+p, +rest}:
      +h1 = K.bool.and_l(Hp.V.in(x, st, L, p), Hp.V.all.in(rest, x, st, L), ha)
      +h2 = K.bool.and_r(Hp.V.in(x, st, L, p), Hp.V.all.in(rest, x, st, L), ha)
      cp.or_elim(U32.is_eq(p, c), K.Mem(rest, c), {Hp.V.in(x, st, L, c) == True{} : Bool}, hm,
        heq => (%cp.u32_is_eq_ok(p, c, heq) : {Hp.V.in(x, st, L, _) == True{} : Bool}; h1),
        hr => cp.all_in_mem(rest, x, st, L, c, h2, hr))

def cp.all_in_append_r(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +ha: {Hp.V.all.in(List.append(&2, U32, xs, ys), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(ys, x, st, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      ha
    case Con{+p, +xr}:
      cp.all_in_append_r(xr, ys, x, st, L, K.bool.and_r(Hp.V.in(x, st, L, p), Hp.V.all.in(List.append(&2, U32, xr, ys), x, st, L), ha))

def cp.all_in_append_l(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +ha: {Hp.V.all.in(List.append(&2, U32, xs, ys), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(xs, x, st, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+p, +xr}:
      K.bool.and_i(Hp.V.in(x, st, L, p), Hp.V.all.in(xr, x, st, L),
        K.bool.and_l(Hp.V.in(x, st, L, p), Hp.V.all.in(List.append(&2, U32, xr, ys), x, st, L), ha),
        cp.all_in_append_l(xr, ys, x, st, L, K.bool.and_r(Hp.V.in(x, st, L, p), Hp.V.all.in(List.append(&2, U32, xr, ys), x, st, L), ha)))

def cp.chs_nodes_sub_L(es: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +ce: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hgo: {Hp.Chs.go(es, x, st, ce) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(es, st, ce), x, st, L) == True{} : Bool}) ->
  {HpC.cnt.sub(Hp.Chs.nodes.go(es, Lg.St.cells(st), ce), L) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{+ag, +rest}:
      +m = Lg.St.cells(st)
      +h1 = K.bool.and_l(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        Bool.not(Hp.Fl(m, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m, ce), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, ce, Mc.F.known()), Hp.V.ag.k(ag)) &&
        Hp.V.held.at(x, st, Hp.Fd(2n, m, ce), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, ce)), hgo)
      +hrest = K.bool.and_r(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        Bool.not(Hp.Fl(m, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m, ce), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, ce, Mc.F.known()), Hp.V.ag.k(ag)) &&
        Hp.V.held.at(x, st, Hp.Fd(2n, m, ce), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, ce)), hgo)
      +ho = K.bool.and_l(Hp.V.own(x, st, ce), Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        K.bool.and_l(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
          Bool.not(Hp.Fl(m, ce, Mc.F.static())),
          K.bool.and_l(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && Bool.not(Hp.Fl(m, ce, Mc.F.static())),
            U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()),
            K.bool.and_l(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && Bool.not(Hp.Fl(m, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()),
              U32.is_eq(Hp.Qn(m, ce), Mc.Img.quan(Hp.V.ag.q(ag))),
              K.bool.and_l(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && Bool.not(Hp.Fl(m, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, ce), Mc.Img.quan(Hp.V.ag.q(ag))),
                Hp.V.beq(Hp.Fl(m, ce, Mc.F.known()), Hp.V.ag.k(ag)),
                K.bool.and_l(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && Bool.not(Hp.Fl(m, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, ce), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, ce, Mc.F.known()), Hp.V.ag.k(ag)),
                  Hp.V.held.at(x, st, Hp.Fd(2n, m, ce), 0n, Hp.V.ag.t(ag)), h1))))))
      +hce_in = K.bool.and_l(Hp.V.in(x, st, L, ce),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, ce), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, ce))), x, st, L), hin)
      +htl_in = cp.all_in_append_r(Hp.V.cells.ptrs(Hp.Ptrs(m, ce), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, ce)), x, st, L,
        K.bool.and_r(Hp.V.in(x, st, L, ce),
          Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, ce), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, ce))), x, st, L), hin))
      K.bool.and_i(K.Mem(L, ce), HpC.cnt.sub(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, ce)), L),
        cp.mem_of_own_in(x, st, L, ce, hf, ho, hce_in),
        cp.chs_nodes_sub_L(rest, x, st, L, Hp.Fd(1n, m, ce), hf, hrest, htl_in))

def cp.part_nodup_L_of(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {Hp.Part.of(r, x, st, L) == True{} : Bool}) -> {Hp.V.nodup(L) == True{} : Bool}:
  match r:
    case None{}:
      K.bool.ff({Hp.V.nodup(L) == True{} : Bool}, hp)
    case Some{+F}:
      HpC.cnt.nodup.append_l(L, F,
        HpV.view.bool.and3_1(Hp.V.nodup(List.append(&2, U32, L, F)), Hp.V.all.own(List.append(&2, U32, L, F), x, st),
          Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp))

def cp.chs_len_le_next(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +ce: U32, +es: List<&2, A.Ag>, +chs: List<&2, Hp.Ch>,
  +hh: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}) == True{} : Bool}) ->
  N.Le(List.length(&2, A.Ag, es), U32.to_nat(Lg.St.next(st))):
  +m = Lg.St.cells(st)
  +hroom = HpC.cnt.h.room(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}, hh)
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hchs = HpC.cnt.h.chs(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}, hh)
  +hcov = HpC.cnt.h.cov(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}, hh)
  +hall_in = HpV.view.bool.and3_2(Hp.Cov.go(L, m, Hp.V.held(st, rs, fs, Con{Hp.Ch{ce, es}, chs})),
    Hp.V.all.in(Hp.V.held(st, rs, fs, Con{Hp.Ch{ce, es}, chs}), x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
  +hchs_in = cp.all_in_append_r(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(Con{Hp.Ch{ce, es}, chs}, st), x, st, L,
    cp.all_in_append_r(Hp.Rts.cells(rs, st), List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(Con{Hp.Ch{ce, es}, chs}, st)), x, st, L, hall_in))
  +hes_in = cp.all_in_append_l(Hp.Chs.cells.go(es, st, ce), Hp.Chs.cells(chs, st), x, st, L, hchs_in)
  +hgo = K.bool.and_l(Hp.Chs.go(es, x, st, ce), Hp.Chs.all(chs, x, st),
    K.bool.and_l(Hp.Chs.all(Con{Hp.Ch{ce, es}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ce, es}, chs}, m)), hchs))
  +hnd = HpC.cnt.nodup.append_l(Hp.Chs.nodes.go(es, m, ce), Hp.Chs.nodes(chs, m),
    K.bool.and_r(Hp.Chs.all(Con{Hp.Ch{ce, es}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ce, es}, chs}, m)), hchs))
  +hndL = cp.part_nodup_L_of(Hp.V.free(st), x, st, L, hpart)
  +hsub = cp.chs_nodes_sub_L(es, x, st, L, ce, hfix, hgo, hes_in)
  +hleL = N.le_rw_l(List.length(&2, U32, Hp.Chs.nodes.go(es, m, ce)), List.length(&2, A.Ag, es), List.length(&2, U32, L),
    cp.chs_nodes_len(es, m, ce), HpC.cnt.nodup.sub_le(Hp.Chs.nodes.go(es, m, ce), L, hnd, hndL, hsub))
  +hLnx = HpC.cnt.part.len_le(Hp.V.free(st), x, st, L, hpart)
  N.le_trans(List.length(&2, A.Ag, es), List.length(&2, U32, L), U32.to_nat(Lg.St.next(st)), hleL, hLnx)

def cp.arg_ptrs(+m: Cr.Cir.Cells, +c: U32, +htg: {Hp.Tg(m, c) == Mc.K.arg() : U32},
  +hnb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}) ->
  {Hp.Ptrs(m, c) == [Hp.Fd(2n, m, c)] : List<&2, U32>}:
  %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hnb) :
    {Hp.V.opt(U32.and(Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))), 1), Hp.Fd(2n, m, c),
      Hp.V.opt(U32.and(Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))), 2), Hp.Fd(3n, m, c), [])) == [Hp.Fd(2n, m, c)] : List<&2, U32>}
  %Equal.sym(U32, Hp.Tg(m, c), Mc.K.arg(), htg) :
    {Hp.V.opt(U32.and(Hs.Tbl.mask(_), 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(Hs.Tbl.mask(_), 2), Hp.Fd(3n, m, c), [])) == [Hp.Fd(2n, m, c)] : List<&2, U32>}
  {==}

def cp.all_not_build(cs: List<&2, U32>, +m: Cr.Cir.Cells) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{c, rest}:
      Bool.not(Hp.Fl(m, c, Mc.F.build())) && cp.all_not_build(rest, m)

def cp.all_not_build_of_cov(cs: List<&2, U32>, +L: List<&2, U32>, +m: Cr.Cir.Cells, +hs: List<&2, U32>,
  +hsub: {HpC.cnt.sub(cs, L) == True{} : Bool}, +hcov: {Hp.Cov.go(L, m, hs) == True{} : Bool}) ->
  {cp.all_not_build(cs, m) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +hm = K.bool.and_l(K.Mem(L, c), HpC.cnt.sub(rest, L), hsub)
      +hr = K.bool.and_r(K.Mem(L, c), HpC.cnt.sub(rest, L), hsub)
      +hc = HpC.cnt.cov_go.mem(L, m, hs, c, hcov, hm)
      +hnb = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c),
        K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)), Hp.V.st.ok(m, c), hc))
      K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.build())), cp.all_not_build(rest, m), hnb,
        cp.all_not_build_of_cov(rest, L, m, hs, hr, hcov))

def cp.vcells_head_in(g: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +u: Bk.Term,
  +his: {Hp.V.is(Hp.V.tm(g, x, Lg.St.cells(st), c, 0n), u) == True{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(g, Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  {Hp.V.in(x, st, L, c) == True{} : Bool}:
  match g:
    case 0n:
      K.bool.ff({Hp.V.in(x, st, L, c) == True{} : Bool}, his)
    case 1n++f:
      K.bool.and_l(Hp.V.in(x, st, L, c),
        Hp.V.all.in(Hp.V.app(U32.and(Hp.V.mask(Lg.St.cells(st), c), 1), Hp.V.cells(f, Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)),
          Hp.V.app(U32.and(Hp.V.mask(Lg.St.cells(st), c), 2), Hp.V.cells(f, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), [])), x, st, L),
        hall)

def cp.nth_chain_elem(es: List<&2, A.Ag>, +j: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +ce: U32,
  +hgo: {Hp.Chs.go(es, x, st, ce) == True{} : Bool},
  +hnb: {cp.all_not_build(Hp.Chs.nodes.go(es, Lg.St.cells(st), ce), Lg.St.cells(st)) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(es, st, ce), x, st, L) == True{} : Bool},
  +hj: {Nat.is_lt(j, List.length(&2, A.Ag, es)) == True{} : Bool}) ->
  &u:Bk.Term ->
    {List.get(&2, Bk.Term, A.Ag.terms(es), j) == Some{u} : Maybe<&2, Bk.Term>} &
    ({Hp.V.own(x, st, R.Nth(j, Lg.St.cells(st), ce)) == True{} : Bool} &
     ({Lg.St.is_cell(st, R.Nth(j, Lg.St.cells(st), ce)) == True{} : Bool} &
      ({Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), R.Nth(j, Lg.St.cells(st), ce)), 0n, u) == True{} : Bool} &
       ({Hp.V.in(x, st, L, Hp.Fd(2n, Lg.St.cells(st), R.Nth(j, Lg.St.cells(st), ce))) == True{} : Bool} &
        {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), R.Nth(j, Lg.St.cells(st), ce))), x, st, L) == True{} : Bool})))):
  match es j:
    case Nil{} _:
      K.bool.ff(&u:Bk.Term ->
        {List.get(&2, Bk.Term, [], j) == Some{u} : Maybe<&2, Bk.Term>} &
        ({Hp.V.own(x, st, R.Nth(j, Lg.St.cells(st), ce)) == True{} : Bool} &
         ({Lg.St.is_cell(st, R.Nth(j, Lg.St.cells(st), ce)) == True{} : Bool} &
          ({Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), R.Nth(j, Lg.St.cells(st), ce)), 0n, u) == True{} : Bool} &
           ({Hp.V.in(x, st, L, Hp.Fd(2n, Lg.St.cells(st), R.Nth(j, Lg.St.cells(st), ce))) == True{} : Bool} &
            {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), R.Nth(j, Lg.St.cells(st), ce))), x, st, L) == True{} : Bool})))),
        Equal.trans(Bool, False{}, Nat.is_lt(j, 0n), True{}, Equal.sym(Bool, Nat.is_lt(j, 0n), False{}, cp.nat_lt_0_f(j)), hj))
    case Con{A.Ag{+q, +k, +u}, +rest} 0n:
      +m = Lg.St.cells(st)
      +h1 = K.bool.and_l(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        Bool.not(Hp.Fl(m, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m, ce), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, ce, Mc.F.known()), k) &&
        Hp.V.held.at(x, st, Hp.Fd(2n, m, ce), 0n, u), Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, ce)), hgo)
      +hheld = K.bool.and_r(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        Bool.not(Hp.Fl(m, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m, ce), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, ce, Mc.F.known()), k),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, ce), 0n, u), h1)
      +h6 = K.bool.and_l(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        Bool.not(Hp.Fl(m, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m, ce), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, ce, Mc.F.known()), k),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, ce), 0n, u), h1)
      +h5 = K.bool.and_l(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        Bool.not(Hp.Fl(m, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m, ce), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m, ce, Mc.F.known()), k), h6)
      +h4 = K.bool.and_l(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        Bool.not(Hp.Fl(m, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()), U32.is_eq(Hp.Qn(m, ce), Mc.Img.quan(q)), h5)
      +htg = cp.u32_is_eq_ok(Hp.Tg(m, ce), Mc.K.arg(),
        K.bool.and_r(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && Bool.not(Hp.Fl(m, ce, Mc.F.static())),
          U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()), h4))
      +h2 = K.bool.and_l(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), Bool.not(Hp.Fl(m, ce, Mc.F.static())),
        K.bool.and_l(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && Bool.not(Hp.Fl(m, ce, Mc.F.static())),
          U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()), h4))
      +ho = K.bool.and_l(Hp.V.own(x, st, ce), Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), h2)
      +hcell = K.bool.and_r(Hp.V.own(x, st, ce), Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), h2)
      +hnb0 = K.bool.not_t(Hp.Fl(m, ce, Mc.F.build()),
        K.bool.and_l(Bool.not(Hp.Fl(m, ce, Mc.F.build())), cp.all_not_build(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, ce)), m), hnb))
      +eptrs = cp.arg_ptrs(m, ce, htg, hnb0)
      +hin_ptrs0 = cp.all_in_append_l(Hp.V.cells.ptrs(Hp.Ptrs(m, ce), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, ce)), x, st, L,
        K.bool.and_r(Hp.V.in(x, st, L, ce),
          Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, ce), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, ce))), x, st, L), hin))
      +hin_ptrs1 = {(%eptrs : {Hp.V.all.in(Hp.V.cells.ptrs(_, st), x, st, L) == True{} : Bool}; hin_ptrs0) :
        {Hp.V.all.in(List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, ce)), []), x, st, L) == True{} : Bool}}
      +hin_cells = {(%cp.list_append_nil(U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, ce))) : {Hp.V.all.in(_, x, st, L) == True{} : Bool}; hin_ptrs1) :
        {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, ce)), x, st, L) == True{} : Bool}}
      +hval_in = cp.vcells_head_in(U32.to_nat(Lg.St.next(st)), x, st, L, Hp.Fd(2n, m, ce), u,
        K.bool.and_l(Hp.V.is(Hp.V.at(x, st, Hp.Fd(2n, m, ce), 0n), u), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, ce), 0n), hheld),
        hin_cells)
      (u, ({==}, (ho, (hcell, (hheld, (hval_in, hin_cells))))))
    case Con{A.Ag{+q, +k, +u}, +rest} 1n++p:
      +m = Lg.St.cells(st)
      +hrest = K.bool.and_r(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        Bool.not(Hp.Fl(m, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m, ce), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, ce, Mc.F.known()), k) &&
        Hp.V.held.at(x, st, Hp.Fd(2n, m, ce), 0n, u), Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, ce)), hgo)
      +hnbr = K.bool.and_r(Bool.not(Hp.Fl(m, ce, Mc.F.build())), cp.all_not_build(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, ce)), m), hnb)
      +hinr = cp.all_in_append_r(Hp.V.cells.ptrs(Hp.Ptrs(m, ce), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, ce)), x, st, L,
        K.bool.and_r(Hp.V.in(x, st, L, ce),
          Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, ce), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, ce))), x, st, L), hin))
      cp.nth_chain_elem(rest, p, x, st, L, Hp.Fd(1n, m, ce), hrest, hnbr, hinr, hj)

# Section 4C: Atomic WP/Room/Heap Preservation (inc, make, store, release)
# ------------------------------------------------------------------------

def cp.with_regs_make_bump(st: Cr.Cir.State, +r: Nat, +cell: Cr.Cir.Cell, +p: U32, +regs: List<&2, U32>) ->
  {cp.with_regs(Lg.St.make.bump(st, r, cell, p), regs) ==
   Cr.Cir.State{regs, Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), cell), 0, U32.inc(Lg.St.next(st)),
     Lg.St.first(st), Lg.St.image(st), p, Lg.St.limit(st), Lg.St.input(st), Lg.St.out(st), Lg.St.outn(st)} : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def cp.with_regs_make_pop(st: Cr.Cir.State, +r: Nat, +cell: Cr.Cir.Cell, +regs: List<&2, U32>) ->
  {cp.with_regs(Lg.St.make.pop(st, r, cell), regs) ==
   Cr.Cir.State{regs, Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.free(st), cell),
     Hp.Fd(1n, Lg.St.cells(st), Lg.St.free(st)), Lg.St.next(st),
     Lg.St.first(st), Lg.St.image(st), Lg.St.pages(st), Lg.St.limit(st), Lg.St.input(st), Lg.St.out(st), Lg.St.outn(st)} : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def cp.eval_reg_eq(+in_func: Bool, +r: Nat, st: Cr.Cir.State, +v: U32,
  +h: {Lg.Reg(st, r) == Some{v} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(in_func, Mc.M.g(r), st) == Some{v} : Maybe<&2, U32>}:
  h

def cp.eval_flag(+in_func: Bool, +e: Cr.Cir.Expr, +bit: U32, +st: Cr.Cir.State, +c: U32,
  +he: {Cr.Cir.eval.in(in_func, e, st) == Some{c} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(in_func, Mc.M.flag(e, bit), st) == Some{Bool.to_u32(Hp.Fl(Lg.St.cells(st), c, bit))} : Maybe<&2, U32>}:
  +ef0 = cp.eval_field(in_func, 0n, e, st, c, he, hi)
  +eand = cp.eval_op(in_func, Cr.Cir.Op.and{}, Mc.M.f(0n, e), Mc.M.c(bit), st, Hp.Fd(0n, Lg.St.cells(st), c), bit, ef0, {==})
  cp.eval_op(in_func, Cr.Cir.Op.ne{}, Mc.M.and(Mc.M.f(0n, e), Mc.M.c(bit)), Mc.M.c(0), st,
    U32.and(Hp.Fd(0n, Lg.St.cells(st), c), bit), 0, eand, {==})

def cp.bool_to_u32_is_zero(b: Bool) -> {U32.is_zero(Bool.to_u32(b)) == Bool.not(b) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cp.wp_inc_in(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +st: Cr.Cir.State, +b: Nat, +c: U32,
  -K0: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H0: U32 -> Cr.Cir.State -> Type,
  +hreg: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hnz: {U32.is_zero(c) == False{} : Bool},
  +hcell: {Lg.St.is_cell(st, c) == True{} : Bool},
  q_st: @+hs: {Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == True{} : Bool} -> K0(H0, st),
  q_dyn: @+hns: {Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == False{} : Bool} ->
    K0(H0, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)))) ->
  Lg.WP.go(funcs, True{}, Mc.M.inc(r), b, K0, H0, st):
  +ene = cp.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.g(r), Mc.M.c(0), st, c, 0, hreg, {==})
  +ene_nz = Equal.trans(Bool, U32.is_zero(Bool.to_u32(U32.is_ne(c, 0))), Bool.not(Bool.not(U32.is_zero(c))), False{},
    cp.bool_to_u32_is_zero(U32.is_ne(c, 0)),
    (%Equal.sym(Bool, U32.is_zero(c), False{}, hnz) : {Bool.not(Bool.not(_)) == False{} : Bool}; {==}))
  cp.wp_when(funcs, True{}, Mc.M.ne(Mc.M.g(r), Mc.M.c(0)),
    Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))),
    st, b, K0, H0, Bool.to_u32(U32.is_ne(c, 0)), ene,
    _ => (
      +efl = cp.eval_flag(True{}, Mc.M.g(r), Mc.F.static(), st, c, hreg, hcell)
      +enot = cp.eval_eqz(True{}, Mc.M.flag(Mc.M.g(r), Mc.F.static()), st, Bool.to_u32(Hp.Fl(Lg.St.cells(st), c, Mc.F.static())), efl)
      +ev = Bool.to_u32(U32.is_zero(Bool.to_u32(Hp.Fl(Lg.St.cells(st), c, Mc.F.static()))))
      cp.wp_when(funcs, True{}, Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
        Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))),
        st, b, q => u => K0(q, u), j => u => H0(j, u), ev, enot,
        hnz2 => (
          +hns = K.bool.case(Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), {Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == False{} : Bool},
            ht => K.bool.tf({Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == False{} : Bool}, (%ht : {U32.is_zero(Bool.to_u32(U32.is_zero(Bool.to_u32(_)))) == False{} : Bool}; hnz2)),
            hf => hf)
          +ef1 = cp.eval_field(True{}, 1n, Mc.M.g(r), st, c, hreg, hcell)
          +eadd = cp.eval_op(True{}, Cr.Cir.Op.add{}, Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1), st, Hp.Fd(1n, Lg.St.cells(st), c), 1, ef1, {==})
          cp.wp_store(funcs, True{}, 1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)), st, b,
            q => u => K0(q, u), j => u => H0(j, u), c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1), hreg, eadd, hcell, q_dyn(hns))),
        hz2 => (
          +hs = K.bool.case(Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), {Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == True{} : Bool},
            ht => ht,
            hf => K.bool.ff({Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == True{} : Bool}, (%hf : {U32.is_zero(Bool.to_u32(U32.is_zero(Bool.to_u32(_)))) == True{} : Bool}; hz2)))
          q_st(hs)))),
    hz => K.bool.tf(K0(H0, st), Equal.trans(Bool, True{}, U32.is_zero(Bool.to_u32(U32.is_ne(c, 0))), False{},
      Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_ne(c, 0))), True{}, hz), ene_nz)))

def cp.is_oom(o: Cr.Cir.Out) -> Data:
  match o:
    case Cr.Cir.Out.out_of_memory{}:
      Unit
    case _:
      Empty

def cp.oom_ne_next(-G: Type, +st: Cr.Cir.State, +e: {Cr.Cir.Out.out_of_memory{} == Cr.Cir.Out.next{st} : Cr.Cir.Out}) -> G:
  Empty.absurd(G, (%e : cp.is_oom(_); Unit{}))

def cp.lim_lt_bump_oom_go(+cells: Cr.Cir.Cells, +limit: U32, +next: U32, +b: Nat,
  res: Or(&p:U32 -> {Cr.Cir.Out.out_of_memory{} == Cr.Cir.Out.next{Lg.St.make.bump(Cr.Cir.State{[0], cells, 0, next, 0, 0, 0, limit, [], [], 0}, 0n, Cr.Cir.Cell.zero(), p)} : Cr.Cir.Out},
          {Cr.Cir.Out.out_of_memory{} == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
          {Nat.is_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.mul(16n, Nat.add(U32.to_nat(next), 1n))) == True{} : Bool}),
  +hb: {Nat.is_le(Nat.mul(16n, Nat.add(U32.to_nat(next), 1n)), b) == True{} : Bool}) ->
  {Nat.is_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), b) == True{} : Bool}:
  match res:
    case Inl{Tuple{p, e}}:
      cp.oom_ne_next({Nat.is_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), b) == True{} : Bool},
        Lg.St.make.bump(Cr.Cir.State{[0], cells, 0, next, 0, 0, 0, limit, [], [], 0}, 0n, Cr.Cir.Cell.zero(), p), e)
    case Inr{Tuple{_, hlt}}:
      HpV.view.nat.lt_le(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.mul(16n, Nat.add(U32.to_nat(next), 1n)), b, hlt, hb)

# Helper: Lim(st) < 16*(next+1) <= b when next >= 268435456 (delegating to LgP.lg.alloc.bump)
def cp.lim_lt_bump_oom(+cells: Cr.Cir.Cells, +limit: U32, +next: U32, +b: Nat,
  +hnfit: {U32.is_lt(next, 268435456) == False{} : Bool},
  +hb: {Nat.is_le(Nat.mul(16n, Nat.add(U32.to_nat(next), 1n)), b) == True{} : Bool}) ->
  {Nat.is_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), b) == True{} : Bool}:
  cp.lim_lt_bump_oom_go(cells, limit, next, b,
    LgP.lg.alloc.bump(False{}, 0n, Cr.Cir.Cell.zero(), [0], cells, 0, next, 0, 0, 0, limit, [], [], 0, {==}, hnfit), hb)

def cp.u32_inc_le_of_lt(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) ->
  {U32.is_le(U32.inc(a), b) == True{} : Bool}:
  +einc = cp.u32_inc_exact(a, b, h)
  Z.le.to(U32.inc(a), b, N.le_rw_l(1n+U32.to_nat(a), U32.to_nat(U32.inc(a)), U32.to_nat(b),
    Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), einc), Z.lt.of(a, b, h)))

def cp.all_own_bump(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +enx: {Lg.St.next(st2) == U32.inc(Lg.St.next(st)) : U32},
  +hlt: {U32.is_lt(Lg.St.next(st), 268435456) == True{} : Bool},
  +ho: {Hp.V.all.own(cs, x, st) == True{} : Bool}) ->
  {Hp.V.all.own(cs, x, st2) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +hc = K.bool.and_l(Hp.V.own(x, st, c), Hp.V.all.own(rest, x, st), ho)
      +hr = K.bool.and_r(Hp.V.own(x, st, c), Hp.V.all.own(rest, x, st), ho)
      +h1 = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hc)
      +h2 = K.bool.and_r(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hc)
      +einc = cp.u32_inc_exact(Lg.St.next(st), 268435456, hlt)
      +hlt2 = Z.lt.to(c, U32.inc(Lg.St.next(st)),
        N.le_rw_r(1n+U32.to_nat(c), 1n+U32.to_nat(Lg.St.next(st)), U32.to_nat(U32.inc(Lg.St.next(st))),
          Equal.sym(Nat, U32.to_nat(U32.inc(Lg.St.next(st))), 1n+U32.to_nat(Lg.St.next(st)), einc),
          N.le_succ(1n+U32.to_nat(c), U32.to_nat(Lg.St.next(st)), Z.lt.of(c, Lg.St.next(st), h2))))
      +hc2 = K.bool.and_i(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st2)), h1,
        (%Equal.sym(U32, Lg.St.next(st2), U32.inc(Lg.St.next(st)), enx) : {U32.is_lt(c, _) == True{} : Bool}; hlt2))
      K.bool.and_i(Hp.V.own(x, st2, c), Hp.V.all.own(rest, x, st2), hc2, cp.all_own_bump(rest, x, st, st2, enx, hlt, hr))

def cp.all_own_not_mem_next(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State,
  +ho: {Hp.V.all.own(cs, x, st) == True{} : Bool}) ->
  {K.Mem(cs, Lg.St.next(st)) == False{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +hc = K.bool.and_l(Hp.V.own(x, st, c), Hp.V.all.own(rest, x, st), ho)
      +hr = K.bool.and_r(Hp.V.own(x, st, c), Hp.V.all.own(rest, x, st), ho)
      +hlt = K.bool.and_r(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hc)
      K.bool.or_f(U32.is_eq(c, Lg.St.next(st)), K.Mem(rest, Lg.St.next(st)),
        cp.cmp_ne_of_lt(U32.cmp(c, Lg.St.next(st)), hlt),
        cp.all_own_not_mem_next(rest, x, st, hr))

def cp.all_own_same_nx(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +enx: {Lg.St.next(st2) == Lg.St.next(st) : U32},
  +ho: {Hp.V.all.own(cs, x, st) == True{} : Bool}) ->
  {Hp.V.all.own(cs, x, st2) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +hc = K.bool.and_l(Hp.V.own(x, st, c), Hp.V.all.own(rest, x, st), ho)
      +hr = K.bool.and_r(Hp.V.own(x, st, c), Hp.V.all.own(rest, x, st), ho)
      +hc2 = {(%Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st), enx) : {U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, _) == True{} : Bool}; hc) :
        {Hp.V.own(x, st2, c) == True{} : Bool}}
      K.bool.and_i(Hp.V.own(x, st2, c), Hp.V.all.own(rest, x, st2), hc2, cp.all_own_same_nx(rest, x, st, st2, enx, hr))

def cp.free_head_is_cell(+n: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +F2: List<&2, U32>,
  +efi: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +e: {Hp.Free.list(n, Lg.St.cells(st), c) == Some{F2} : Maybe<&2, List<&2, U32>>},
  +ho: {Hp.V.all.own(F2, x, st) == True{} : Bool}) ->
  {U32.is_zero(c) || Lg.St.is_cell(st, c) == True{} : Bool}:
  K.bool.case(U32.is_zero(c), {U32.is_zero(c) || Lg.St.is_cell(st, c) == True{} : Bool},
    hz => K.bool.or_l(U32.is_zero(c), Lg.St.is_cell(st, c), hz),
    hnz => cp.free_list_nz_inv(n, Lg.St.cells(st), c, F2, {U32.is_zero(c) || Lg.St.is_cell(st, c) == True{} : Bool}, e, hnz,
      F3 => ef => _ => (
        +ho2 = {(%ef : {Hp.V.all.own(_, x, st) == True{} : Bool}; ho) : {Hp.V.own(x, st, c) && Hp.V.all.own(F3, x, st) == True{} : Bool}}
        +hoc = K.bool.and_l(Hp.V.own(x, st, c), Hp.V.all.own(F3, x, st), ho2)
        +h2 = {(%efi : {U32.is_le(_, c) && U32.is_lt(c, Lg.St.next(st)) == True{} : Bool}; hoc) :
          {U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)) == True{} : Bool}}
        K.bool.or_r(U32.is_zero(c), Lg.St.is_cell(st, c),
          K.bool.or_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)), U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)), h2)))))

def cp.free_list_shrink(+n: Nat, +m: Cr.Cir.Cells, +c: U32, +F: List<&2, U32>, +k: Nat,
  +e: {Hp.Free.list(n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
  +hl: N.Le(List.length(&2, U32, F), k)) ->
  {Hp.Free.list(k, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}:
  match n k:
    case 0n _:
      K.bool.case(U32.is_zero(c), {Hp.Free.list(k, m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
        hz => (
          +ef = cp.some_eq(List<&2, U32>, [], F, (%hz : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}; e))
          +ez = cp.free_list_zero(k, m)
          +ec0 = cp.u32_is_eq_ok(c, 0, hz)
          %Equal.sym(U32, c, 0, ec0) : {Hp.Free.list(k, m, _) == Some{F} : Maybe<&2, List<&2, U32>>}
          Equal.trans(Maybe<&2, List<&2, U32>>, Hp.Free.list(k, m, 0), Some{[]}, Some{F}, ez, Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, z => Some{z}, [], F, ef))),
        hnz => cp.none_ne_some(List<&2, U32>, {Hp.Free.list(k, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}, F,
          (%hnz : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}; e)))
    case 1n++p 0n:
      K.bool.case(U32.is_zero(c), {Hp.Free.list(0n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
        hz => (
          +ef = cp.some_eq(List<&2, U32>, [], F, (%hz : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(p, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; e))
          %Equal.sym(Bool, U32.is_zero(c), True{}, hz) : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}
          Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, z => Some{z}, [], F, ef)),
        hnz => cp.free_list_nz_inv(1n+p, m, c, F, {Hp.Free.list(0n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}, e, hnz,
          F2 => ef => _ => Empty.absurd({Hp.Free.list(0n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
            N.le_rw_l(List.length(&2, U32, F), 1n+List.length(&2, U32, F2), 0n, Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), F, Con{c, F2}, ef), hl))))
    case 1n++p 1n++q:
      K.bool.case(U32.is_zero(c), {Hp.Free.list(1n+q, m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
        hz => (
          +ef = cp.some_eq(List<&2, U32>, [], F, (%hz : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(p, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; e))
          %Equal.sym(Bool, U32.is_zero(c), True{}, hz) : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(q, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
          Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, z => Some{z}, [], F, ef)),
        hnz => K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()), {Hp.Free.list(1n+q, m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
          hfr => (
            +e1 = {(%hfr : {Hp.V.free.step(False{}, _, c, Hp.Free.list(p, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>};
              (%hnz : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(p, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; e)) :
              {Hp.V.cons(c, Hp.Free.list(p, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}}
            cp.vcons_inv(c, Hp.Free.list(p, m, Hp.Fd(1n, m, c)), F, {Hp.Free.list(1n+q, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}, e1,
              F2 => ef => er => (
                +hl2 = N.le_rw_l(List.length(&2, U32, F), 1n+List.length(&2, U32, F2), 1n+q,
                  Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), F, Con{c, F2}, ef), hl)
                +ih = cp.free_list_shrink(p, m, Hp.Fd(1n, m, c), F2, q, er, hl2)
                %Equal.sym(Bool, U32.is_zero(c), False{}, hnz) :
                  {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(q, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
                %Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), True{}, hfr) :
                  {Hp.V.free.step(False{}, _, c, Hp.Free.list(q, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
                %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.Free.list(q, m, Hp.Fd(1n, m, c)), Some{F2}, ih) :
                  {Hp.V.cons(c, _) == Some{F} : Maybe<&2, List<&2, U32>>}
                Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, z => Some{z}, Con{c, F2}, F, Equal.sym(List<&2, U32>, F, Con{c, F2}, ef))))),
          hnfr => cp.none_ne_some(List<&2, U32>, {Hp.Free.list(1n+q, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}, F,
            (%hnfr : {Hp.V.free.step(False{}, _, c, Hp.Free.list(p, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>};
             (%hnz : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(p, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; e)))))

def cp.with_regs_outn_eq(st: Cr.Cir.State, +regs: List<&2, U32>,
  +h: {U32.is_zero(Lg.St.outn(cp.with_regs(st, regs))) == True{} : Bool}) -> {U32.is_zero(Lg.St.outn(st)) == True{} : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h

def cp.with_regs_is_cell_eq(st: Cr.Cir.State, +regs: List<&2, U32>, +c: U32,
  +h: {Lg.St.is_cell(cp.with_regs(st, regs), c) == True{} : Bool}) -> {Lg.St.is_cell(st, c) == True{} : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h

def cp.nat_sub_succ_l(+a: Nat, +b: Nat, h: N.Le(b, a)) -> {Nat.sub(1n+a, b) == 1n+Nat.sub(a, b) : Nat}:
  match a b:
    case _ 0n:
      Equal.cong(Nat, Nat, z => 1n+z, a, Nat.sub(a, 0n), Equal.sym(Nat, Nat.sub(a, 0n), a, cp.nat_sub_zero(a)))
    case 0n 1n++q:
      Empty.absurd({Nat.sub(1n, 1n+q) == 1n+Nat.sub(0n, 1n+q) : Nat}, h)
    case 1n++p 1n++q:
      cp.nat_sub_succ_l(p, q, h)

def cp.wp_make_room_oom(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +f0: Cr.Cir.Expr, +f1: Cr.Cir.Expr, +f2: Cr.Cir.Expr, +f3: Cr.Cir.Expr,
  +x: Hp.Cx, st: Cr.Cir.State, +caller_regs: List<&2, U32>, +L: List<&2, U32>, +b: Nat,
  -K0: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H0: U32 -> Cr.Cir.State -> Type,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32,
  +h0: {Cr.Cir.eval.in(True{}, f0, st) == Some{v0} : Maybe<&2, U32>},
  +h1: {Cr.Cir.eval.in(True{}, f1, st) == Some{v1} : Maybe<&2, U32>},
  +h2: {Cr.Cir.eval.in(True{}, f2, st) == Some{v2} : Maybe<&2, U32>},
  +h3: {Cr.Cir.eval.in(True{}, f3, st) == Some{v3} : Maybe<&2, U32>},
  +hfz: {U32.is_zero(Lg.St.free(st)) == True{} : Bool},
  +hnx_nz: {U32.is_zero(Lg.St.next(st)) == False{} : Bool},
  +houtn0: {Lg.St.outn(st) == 0 : U32},
  +hfix0: {Hp.Fix(x, cp.with_regs(st, caller_regs)) == True{} : Bool},
  +hb_bump: {Nat.is_le(Nat.mul(16n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n)), b) == True{} : Bool},
  +hnfit: {U32.is_lt(Lg.St.next(st), 268435456) == False{} : Bool}) ->
  Lg.WP.go(funcs, True{}, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, b, K0, H0, st):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +cell = {Cr.Cir.Cell{v0, v1, v2, v3} : Cr.Cir.Cell}
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, f0, s), Some{v0}, h0) :
        Lg.WP.ok(Cr.Cir.exec.make(r, _, Cr.Cir.eval.in(True{}, f1, s), Cr.Cir.eval.in(True{}, f2, s), Cr.Cir.eval.in(True{}, f3, s), s), Lg.Lim(s), b, K0, H0)
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, f1, s), Some{v1}, h1) :
        Lg.WP.ok(Cr.Cir.exec.make(r, Some{v0}, _, Cr.Cir.eval.in(True{}, f2, s), Cr.Cir.eval.in(True{}, f3, s), s), Lg.Lim(s), b, K0, H0)
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, f2, s), Some{v2}, h2) :
        Lg.WP.ok(Cr.Cir.exec.make(r, Some{v0}, Some{v1}, _, Cr.Cir.eval.in(True{}, f3, s), s), Lg.Lim(s), b, K0, H0)
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, f3, s), Some{v3}, h3) :
        Lg.WP.ok(Cr.Cir.exec.make(r, Some{v0}, Some{v1}, Some{v2}, _, s), Lg.Lim(s), b, K0, H0)
      %Equal.sym(Bool, U32.is_zero(free), True{}, hfz) :
        Lg.WP.ok(Cr.Cir.exec.take(_, r, cell, Some{cell}, s), Lg.Lim(s), b, K0, H0)
      %Equal.sym(U32, outn, 0, houtn0) :
        Lg.WP.ok(Cr.Cir.exec.bump(U32.is_zero(_) && Bool.not(U32.is_zero(next)), r, cell, s), Lg.Lim(s), b, K0, H0)
      %Equal.sym(Bool, U32.is_zero(next), False{}, hnx_nz) :
        Lg.WP.ok(Cr.Cir.exec.bump(Bool.not(_), r, cell, s), Lg.Lim(s), b, K0, H0)
      %Equal.sym(Bool, U32.is_lt(next, 268435456), False{}, hnfit) :
        Lg.WP.ok(Cr.Cir.exec.bump.if(_, r, cell, next, pages, limit, s), Lg.Lim(s), b, K0, H0)
      # Now goal is {Nat.is_lt(Lg.Lim(s), b) == True{} : Bool}
      cp.lim_lt_bump_oom(cells, limit, next, b, hnfit, hb_bump)

def cp.wp_make_room_bump_k(+r: Nat, +x: Hp.Cx, st: Cr.Cir.State, +caller_regs: List<&2, U32>, +L: List<&2, U32>, +b: Nat,
  -K0: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H0: U32 -> Cr.Cir.State -> Type,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32, +p: U32,
  +hfix0: {Hp.Fix(x, cp.with_regs(st, caller_regs)) == True{} : Bool},
  +hndL: {Hp.V.nodup(L) == True{} : Bool},
  +hoL: {Hp.V.all.own(L, x, cp.with_regs(st, caller_regs)) == True{} : Bool},
  +elenL: {List.length(&2, U32, L) == Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))) : Nat},
  +enx_eq: {Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)) == U32.to_nat(Lg.St.next(st)) : Nat},
  +hns: {U32.is_ne(U32.and(v0, Mc.F.static()), 0) == False{} : Bool},
  +hfit: {U32.is_lt(Lg.St.next(st), 268435456) == True{} : Bool},
  +hfz: {U32.is_zero(Lg.St.free(st)) == True{} : Bool},
  q: @+st2: Cr.Cir.State -> @+nc: U32 ->
    @+hregs: {Lg.St.regs(st2) == List.set(&2, U32, Lg.St.regs(st), r, nc) : List<&2, U32>} ->
    @+hcells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), nc, Cr.Cir.Cell{v0, v1, v2, v3}) : Cr.Cir.Cells} ->
    @+hroom2: {Hp.Room(x, cp.with_regs(st2, caller_regs), Con{nc, L}) == True{} : Bool} ->
    @+hfresh: {K.Mem(L, nc) == False{} : Bool} ->
    @+hown: {Hp.V.own(x, cp.with_regs(st2, caller_regs), nc) == True{} : Bool} ->
    @+hagr: {Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} ->
    @+hnx: {U32.is_le(Lg.St.next(st), Lg.St.next(st2)) == True{} : Bool} ->
    @+hhw: {R.Hw(st, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool} ->
    @+hstat: {Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool} ->
    @+hfix: {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed} ->
    @+hout: {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} ->
    @+houtn: {Lg.St.outn(st2) == Lg.St.outn(st) : U32} ->
    @+hnc: {nc == R.Alloc.cell(st) : U32} ->
    @+hfree2: {Lg.St.free(st2) == R.Alloc.free(st) : U32} ->
    @+hnext2: {Lg.St.next(st2) == Bool.pick(U32, U32.is_zero(Lg.St.free(st)), U32.inc(Lg.St.next(st)), Lg.St.next(st)) : U32} ->
    K0(H0, st2)) ->
  K0(H0, Lg.St.make.bump(st, r, Cr.Cir.Cell{v0, v1, v2, v3}, p)):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +sw = {Cr.Cir.State{caller_regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +cell = {Cr.Cir.Cell{v0, v1, v2, v3} : Cr.Cir.Cell}
      +m2 = Cr.Cir.Cells.set(cells, next, cell)
      +nx2 = U32.inc(next)
      +s2 = {Cr.Cir.State{List.set(&2, U32, regs, r, next), m2, 0, nx2, first, image, p, limit, input, out, outn} : Cr.Cir.State}
      +s2w = {Cr.Cir.State{caller_regs, m2, 0, nx2, first, image, p, limit, input, out, outn} : Cr.Cir.State}
      +einc = cp.u32_inc_exact(next, 268435456, hfit)
      +hfresh = cp.all_own_not_mem_next(L, x, sw, hoL)
      +hfi_le = HpC.cnt.fix.fi_le_nx(x, sw, hfix0)
      +hnx_le_nx2 = Z.le.to(next, nx2, N.le_rw_r(U32.to_nat(next), 1n+U32.to_nat(next), U32.to_nat(nx2),
        Equal.sym(Nat, U32.to_nat(nx2), 1n+U32.to_nat(next), einc), N.le_succ(U32.to_nat(next), U32.to_nat(next), N.le_refl(U32.to_nat(next)))))
      +hnx_lt_nx2 = Z.lt.to(next, nx2, N.le_rw_r(1n+U32.to_nat(next), 1n+U32.to_nat(next), U32.to_nat(nx2),
        Equal.sym(Nat, U32.to_nat(nx2), 1n+U32.to_nat(next), einc), N.le_refl(1n+U32.to_nat(next))))
      +hown_nc = K.bool.and_i(U32.is_le(Hp.Cx.fi(x), next), U32.is_lt(next, nx2), hfi_le, hnx_lt_nx2)
      +hnd2 = K.bool.and_i(Bool.not(K.Mem(L, next)), Hp.V.nodup(L), K.bool.not_f(K.Mem(L, next), hfresh), hndL)
      +hoL2 = cp.all_own_bump(L, x, sw, s2w, {==}, hfit, hoL)
      +ho2 = K.bool.and_i(Hp.V.own(x, s2w, next), Hp.V.all.own(L, x, s2w), hown_nc, hoL2)
      +elen2 = Equal.trans(Nat, 1n+List.length(&2, U32, L), 1n+Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))),
        Nat.sub(U32.to_nat(nx2), U32.to_nat(Hp.Cx.fi(x))),
        Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, L), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))), elenL),
        Equal.trans(Nat, 1n+Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))), Nat.sub(1n+U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))),
          Nat.sub(U32.to_nat(nx2), U32.to_nat(Hp.Cx.fi(x))),
          Equal.sym(Nat, Nat.sub(1n+U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))), 1n+Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))),
            cp.nat_sub_succ_l(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)), Z.le.of(Hp.Cx.fi(x), next, hfi_le))),
          Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(Hp.Cx.fi(x))), 1n+U32.to_nat(next), U32.to_nat(nx2),
            Equal.sym(Nat, U32.to_nat(nx2), 1n+U32.to_nat(next), einc))))
      +evf2 = cp.free_list_zero(U32.to_nat(nx2), m2)
      +eapp2 = cp.list_append_nil(U32, Con{next, L})
      +hpart2 = {(%Equal.sym(Maybe<&2, List<&2, U32>>, Hp.Free.list(U32.to_nat(nx2), m2, 0), Some{[]}, evf2) :
        {Hp.Part.of(_, x, s2w, Con{next, L}) == True{} : Bool};
        %Equal.sym(List<&2, U32>, List.append(&2, U32, Con{next, L}, []), Con{next, L}, eapp2) :
        {Hp.V.nodup(_) && Hp.V.all.own(_, x, s2w) && Nat.is_eq(List.length(&2, U32, _), Nat.sub(U32.to_nat(nx2), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool};
        HpV.view.bool.and3_i(Hp.V.nodup(Con{next, L}), Hp.V.all.own(Con{next, L}, x, s2w),
          Nat.is_eq(1n+List.length(&2, U32, L), Nat.sub(U32.to_nat(nx2), U32.to_nat(Hp.Cx.fi(x)))),
          hnd2, ho2, (%Equal.sym(Nat, 1n+List.length(&2, U32, L), Nat.sub(U32.to_nat(nx2), U32.to_nat(Hp.Cx.fi(x))), elen2) :
            {Nat.is_eq(_, Nat.sub(U32.to_nat(nx2), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}; K.nat.is_eq_refl(Nat.sub(U32.to_nat(nx2), U32.to_nat(Hp.Cx.fi(x))))))) :
        {Hp.Part(x, s2w, Con{next, L}) == True{} : Bool}}
      +himg2 = cp.imgok_put_own(x, sw, next, cell, hfix0, hfi_le)
      +hfi_le2 = Z.le.to(Hp.Cx.fi(x), nx2, N.le_trans(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(next), U32.to_nat(nx2),
        Z.le.of(Hp.Cx.fi(x), next, hfi_le), Z.le.of(next, nx2, hnx_le_nx2)))
      +hnx2_le = cp.u32_inc_le_of_lt(next, 268435456, hfit)
      +hfix2 = cp.fix_mk(x, s2w, himg2,
        K.bool.and_r(Hp.ImgOK(x, cells), U32.is_eq(Hp.Cx.im(x), image), HpC.cnt.fix.p2(x, sw, hfix0)),
        K.bool.and_r(Hp.ImgOK(x, cells) && U32.is_eq(Hp.Cx.im(x), image), U32.is_eq(Hp.Cx.fi(x), first), HpC.cnt.fix.p3(x, sw, hfix0)),
        cp.fix_im_lt_fi(x, sw, hfix0), hfi_le2, hnx2_le, HpC.cnt.fix.nregs(x, sw, hfix0),
        cp.fix_outn(x, sw, hfix0), cp.fix_out(x, sw, hfix0), {==})
      +hroom2 = K.bool.and_i(Hp.Part(x, s2w, Con{next, L}), Hp.Fix(x, s2w), hpart2, hfix2)
      +hagr = Hp.agree.put(L, cells, next, cell, hfresh)
      +enx2_fi = Equal.trans(Nat, U32.to_nat(nx2), 1n+U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
        einc, Equal.trans(Nat, 1n+U32.to_nat(next), 1n+Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
          Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
          Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
            Equal.sym(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)), U32.to_nat(next), enx_eq)),
          Equal.sym(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)), 1n+Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
            N.add_succ_r(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)))))
      +hhw = {(%Equal.sym(Nat, U32.to_nat(nx2), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)), enx2_fi) :
        {Nat.is_le(_, Nat.max(U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) == True{} : Bool};
        cp.nat_max_le_r(U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) :
        {R.Hw(s, s2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool}}
      +efi = HpC.cnt.fix.fi(x, sw, hfix0)
      +hfi_le_f = {(%efi : {U32.is_le(_, next) == True{} : Bool}; hfi_le) : {U32.is_le(first, next) == True{} : Bool}}
      +esub_nx = Equal.trans(Nat, Nat.sub(U32.to_nat(nx2), U32.to_nat(first)), Nat.sub(1n+U32.to_nat(next), U32.to_nat(first)),
        Nat.add(Nat.sub(U32.to_nat(next), U32.to_nat(first)), 1n),
        Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(first)), U32.to_nat(nx2), 1n+U32.to_nat(next), einc),
        Equal.trans(Nat, Nat.sub(1n+U32.to_nat(next), U32.to_nat(first)), 1n+Nat.sub(U32.to_nat(next), U32.to_nat(first)),
          Nat.add(Nat.sub(U32.to_nat(next), U32.to_nat(first)), 1n),
          cp.nat_sub_succ_l(U32.to_nat(next), U32.to_nat(first), Z.le.of(first, next, hfi_le_f)),
          Equal.sym(Nat, Nat.add(Nat.sub(U32.to_nat(next), U32.to_nat(first)), 1n), 1n+Nat.sub(U32.to_nat(next), U32.to_nat(first)),
            cp.nat_add_1(Nat.sub(U32.to_nat(next), U32.to_nat(first))))))
      +espl = cp.stat_go_add(Nat.sub(U32.to_nat(next), U32.to_nat(first)), 1n, m2, first, next, nx2,
        cp.nat_sub_add(U32.to_nat(first), U32.to_nat(next), Z.le.of(first, next, hfi_le_f)),
        Z.le.of(next, nx2, hnx_le_nx2))
      +ec_at = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, next), Bool.pick(Cr.Cir.Cell, U32.is_eq(next, next), cell, Cr.Cir.Cells.get(cells, next)), cell,
        Lg.cells.get_set(cells, next, cell, next),
        (%Equal.sym(Bool, U32.is_eq(next, next), True{}, cp.u32_eq_refl(next)) : {Bool.pick(Cr.Cir.Cell, _, cell, Cr.Cir.Cells.get(cells, next)) == cell : Cr.Cir.Cell}; {==}))
      +efl_at = Equal.trans(Bool, Hp.Fl(m2, next, Mc.F.static()), U32.is_ne(U32.and(v0, Mc.F.static()), 0), False{},
        Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0), Cr.Cir.Cells.get(m2, next), cell, ec_at), hns)
      +estat1 = {(%Equal.sym(Bool, Hp.Fl(m2, next, Mc.F.static()), False{}, efl_at) : {Nat.add(Bool.pick(Nat, _, 1n, 0n), 0n) == 0n : Nat}; {==}) :
        {R.Stat.go(1n, m2, next) == 0n : Nat}}
      +estat2 = Equal.trans(Nat, R.Stat(s2), R.Stat.go(Nat.add(Nat.sub(U32.to_nat(next), U32.to_nat(first)), 1n), m2, first),
        R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m2, first),
        Equal.cong(Nat, Nat, z => R.Stat.go(z, m2, first), Nat.sub(U32.to_nat(nx2), U32.to_nat(first)), Nat.add(Nat.sub(U32.to_nat(next), U32.to_nat(first)), 1n), esub_nx),
        Equal.trans(Nat, R.Stat.go(Nat.add(Nat.sub(U32.to_nat(next), U32.to_nat(first)), 1n), m2, first),
          Nat.add(R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m2, first), R.Stat.go(1n, m2, next)),
          R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m2, first),
          espl,
          Equal.trans(Nat, Nat.add(R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m2, first), R.Stat.go(1n, m2, next)),
            Nat.add(R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m2, first), 0n),
            R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m2, first),
            Equal.cong(Nat, Nat, z => Nat.add(R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m2, first), z), R.Stat.go(1n, m2, next), 0n, estat1),
            N.add_zero(R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m2, first)))))
      +hstat = cp.fromT(Nat.is_le(R.Stat(s2), R.Stat(s)),
        N.le_rw_l(R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m2, first), R.Stat(s2), R.Stat(s),
          Equal.sym(Nat, R.Stat(s2), R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m2, first), estat2),
          cp.stat_go_set_nonstatic(Nat.sub(U32.to_nat(next), U32.to_nat(first)), cells, first, next, cell, hns)))
      +hnc = {(%Equal.sym(Bool, U32.is_zero(free), True{}, hfz) : {next == Bool.pick(U32, _, next, free) : U32}; {==}) : {next == R.Alloc.cell(st) : U32}}
      +hfree2 = {(%Equal.sym(Bool, U32.is_zero(free), True{}, hfz) : {0 == Bool.pick(U32, _, 0, Hp.Fd(1n, cells, free)) : U32}; {==}) : {0 == R.Alloc.free(st) : U32}}
      +hnext2 = {(%Equal.sym(Bool, U32.is_zero(free), True{}, hfz) : {U32.inc(next) == Bool.pick(U32, _, U32.inc(next), next) : U32}; {==}) : {U32.inc(next) == Bool.pick(U32, U32.is_zero(Lg.St.free(st)), U32.inc(Lg.St.next(st)), Lg.St.next(st)) : U32}}
      q(s2, next, {==}, {==}, hroom2, hfresh, hown_nc, hagr, hnx_le_nx2, hhw, hstat, {==}, {==}, {==}, hnc, hfree2, hnext2)

def cp.wp_make_room_pop_of(r_free: Maybe<&2, List<&2, U32>>, +r: Nat, +x: Hp.Cx, st: Cr.Cir.State, +caller_regs: List<&2, U32>,
  +L: List<&2, U32>, +b: Nat,
  -K0: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H0: U32 -> Cr.Cir.State -> Type,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32,
  +evf: {Hp.V.free(cp.with_regs(st, caller_regs)) == r_free : Maybe<&2, List<&2, U32>>},
  +hpart: {Hp.Part.of(r_free, x, cp.with_regs(st, caller_regs), L) == True{} : Bool},
  +hfix0: {Hp.Fix(x, cp.with_regs(st, caller_regs)) == True{} : Bool},
  +hfnz: {U32.is_zero(Lg.St.free(st)) == False{} : Bool},
  +hns: {U32.is_ne(U32.and(v0, Mc.F.static()), 0) == False{} : Bool},
  q: @+st2: Cr.Cir.State -> @+nc: U32 ->
    @+hregs: {Lg.St.regs(st2) == List.set(&2, U32, Lg.St.regs(st), r, nc) : List<&2, U32>} ->
    @+hcells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), nc, Cr.Cir.Cell{v0, v1, v2, v3}) : Cr.Cir.Cells} ->
    @+hroom2: {Hp.Room(x, cp.with_regs(st2, caller_regs), Con{nc, L}) == True{} : Bool} ->
    @+hfresh: {K.Mem(L, nc) == False{} : Bool} ->
    @+hown: {Hp.V.own(x, cp.with_regs(st2, caller_regs), nc) == True{} : Bool} ->
    @+hagr: {Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} ->
    @+hnx: {U32.is_le(Lg.St.next(st), Lg.St.next(st2)) == True{} : Bool} ->
    @+hhw: {R.Hw(st, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool} ->
    @+hstat: {Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool} ->
    @+hfix: {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed} ->
    @+hout: {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} ->
    @+houtn: {Lg.St.outn(st2) == Lg.St.outn(st) : U32} ->
    @+hnc: {nc == R.Alloc.cell(st) : U32} ->
    @+hfree2: {Lg.St.free(st2) == R.Alloc.free(st) : U32} ->
    @+hnext2: {Lg.St.next(st2) == Bool.pick(U32, U32.is_zero(Lg.St.free(st)), U32.inc(Lg.St.next(st)), Lg.St.next(st)) : U32} ->
    K0(H0, st2)) ->
  K0(H0, Lg.St.make.pop(st, r, Cr.Cir.Cell{v0, v1, v2, v3})):
  match r_free st:
    case None{} _:
      K.bool.ff(K0(H0, Lg.St.make.pop(st, r, Cr.Cir.Cell{v0, v1, v2, v3})), hpart)
    case Some{+F} Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +sw = {Cr.Cir.State{caller_regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +cell = {Cr.Cir.Cell{v0, v1, v2, v3} : Cr.Cir.Cell}
      +m2 = Cr.Cir.Cells.set(cells, free, cell)
      +nf = Hp.Fd(1n, cells, free)
      +s2 = {Cr.Cir.State{List.set(&2, U32, regs, r, free), m2, nf, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +s2w = {Cr.Cir.State{caller_regs, m2, nf, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      cp.free_list_nz_inv(U32.to_nat(next), cells, free, F, K0(H0, s2), evf, hfnz,
        F2 => ef => er => (
          +hpart1 = {(%ef : {Hp.V.nodup(List.append(&2, U32, L, _)) && Hp.V.all.own(List.append(&2, U32, L, _), x, sw) &&
            Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, _)), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}; hpart) :
            {Hp.V.nodup(List.append(&2, U32, L, Con{free, F2})) && Hp.V.all.own(List.append(&2, U32, L, Con{free, F2}), x, sw) &&
             Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, Con{free, F2})), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}}
          +hnd0 = HpV.view.bool.and3_1(Hp.V.nodup(List.append(&2, U32, L, Con{free, F2})), Hp.V.all.own(List.append(&2, U32, L, Con{free, F2}), x, sw),
            Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, Con{free, F2})), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))), hpart1)
          +ho0 = HpV.view.bool.and3_2(Hp.V.nodup(List.append(&2, U32, L, Con{free, F2})), Hp.V.all.own(List.append(&2, U32, L, Con{free, F2}), x, sw),
            Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, Con{free, F2})), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))), hpart1)
          +hlen0 = HpV.view.bool.and3_3(Hp.V.nodup(List.append(&2, U32, L, Con{free, F2})), Hp.V.all.own(List.append(&2, U32, L, Con{free, F2}), x, sw),
            Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, Con{free, F2})), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))), hpart1)
          +hndL = HpC.cnt.nodup.append_l(L, Con{free, F2}, hnd0)
          +hndcF = HpC.cnt.nodup.append_r(L, Con{free, F2}, hnd0)
          +hdj = HpC.cnt.nodup.append_disj(L, Con{free, F2}, hnd0)
          +hfresh = HpC.cnt.disj.mem(Con{free, F2}, L, free, HpC.cnt.disj.sym(L, Con{free, F2}, hdj), K.bool.or_l(U32.is_eq(free, free), K.Mem(F2, free), cp.u32_eq_refl(free)))
          +hnF2 = K.bool.not_t(K.Mem(F2, free), K.bool.and_l(Bool.not(K.Mem(F2, free)), Hp.V.nodup(F2), hndcF))
          +hndF2 = K.bool.and_r(Bool.not(K.Mem(F2, free)), Hp.V.nodup(F2), hndcF)
          +hdjF2 = HpC.cnt.disj.app_r(L, [free], F2, hdj)
          +hnd_LF2 = HpC.cnt.nodup.append_of(L, F2, hndL, hndF2, hdjF2)
          +hn_app = {(%Equal.sym(Bool, K.Mem(List.append(&2, U32, L, F2), free), Bool.or(K.Mem(L, free), K.Mem(F2, free)), HpC.cnt.mem.append(L, F2, free)) :
            {_ == False{} : Bool}; K.bool.or_f(K.Mem(L, free), K.Mem(F2, free), hfresh, hnF2)) : {K.Mem(List.append(&2, U32, L, F2), free) == False{} : Bool}}
          +hnd2 = K.bool.and_i(Bool.not(K.Mem(List.append(&2, U32, L, F2), free)), Hp.V.nodup(List.append(&2, U32, L, F2)),
            K.bool.not_f(K.Mem(List.append(&2, U32, L, F2), free), hn_app), hnd_LF2)
          +hoL = HpC.cnt.all_own.append_l(L, Con{free, F2}, x, sw, ho0)
          +hocF = HpC.cnt.all_own.append_r(L, Con{free, F2}, x, sw, ho0)
          +ho_free = K.bool.and_l(Hp.V.own(x, sw, free), Hp.V.all.own(F2, x, sw), hocF)
          +ho_F2 = K.bool.and_r(Hp.V.own(x, sw, free), Hp.V.all.own(F2, x, sw), hocF)
          +ho2 = K.bool.and_i(Hp.V.own(x, s2w, free), Hp.V.all.own(List.append(&2, U32, L, F2), x, s2w),
            ho_free, HpC.cnt.all_own.append(L, F2, x, s2w, cp.all_own_same_nx(L, x, sw, s2w, {==}, hoL), cp.all_own_same_nx(F2, x, sw, s2w, {==}, ho_F2)))
          +elen_eq = Equal.trans(Nat, 1n+List.length(&2, U32, List.append(&2, U32, L, F2)),
            1n+Nat.add(List.length(&2, U32, L), List.length(&2, U32, F2)),
            List.length(&2, U32, List.append(&2, U32, L, Con{free, F2})),
            Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, List.append(&2, U32, L, F2)),
              Nat.add(List.length(&2, U32, L), List.length(&2, U32, F2)), HpC.cnt.list.len_append(U32, L, F2)),
            Equal.trans(Nat, 1n+Nat.add(List.length(&2, U32, L), List.length(&2, U32, F2)),
              Nat.add(List.length(&2, U32, L), 1n+List.length(&2, U32, F2)),
              List.length(&2, U32, List.append(&2, U32, L, Con{free, F2})),
              Equal.sym(Nat, Nat.add(List.length(&2, U32, L), 1n+List.length(&2, U32, F2)),
                1n+Nat.add(List.length(&2, U32, L), List.length(&2, U32, F2)), N.add_succ_r(List.length(&2, U32, L), List.length(&2, U32, F2))),
              Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, L, Con{free, F2})),
                Nat.add(List.length(&2, U32, L), 1n+List.length(&2, U32, F2)), HpC.cnt.list.len_append(U32, L, Con{free, F2}))))
          +hlen2 = {(%Equal.sym(Nat, 1n+List.length(&2, U32, List.append(&2, U32, L, F2)),
            List.length(&2, U32, List.append(&2, U32, L, Con{free, F2})), elen_eq) :
            {Nat.is_eq(_, Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}; hlen0) :
            {Nat.is_eq(List.length(&2, U32, List.append(&2, U32, Con{free, L}, F2)), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}}
          +evf2 = cp.free_list_set_not_in(U32.to_nat(next), cells, nf, F2, free, cell, er, hnF2)
          +hpart2 = {(%Equal.sym(Maybe<&2, List<&2, U32>>, Hp.Free.list(U32.to_nat(next), m2, nf), Some{F2}, evf2) :
            {Hp.Part.of(_, x, s2w, Con{free, L}) == True{} : Bool};
            HpV.view.bool.and3_i(Hp.V.nodup(List.append(&2, U32, Con{free, L}, F2)),
              Hp.V.all.own(List.append(&2, U32, Con{free, L}, F2), x, s2w),
              Nat.is_eq(List.length(&2, U32, List.append(&2, U32, Con{free, L}, F2)), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))),
              hnd2, ho2, hlen2)) : {Hp.Part(x, s2w, Con{free, L}) == True{} : Bool}}
          +himg2 = cp.imgok_put_own(x, sw, free, cell, hfix0, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), free), U32.is_lt(free, next), ho_free))
          +hfree2_cell = cp.free_head_is_cell(U32.to_nat(next), x, s2w, nf, F2,
            HpC.cnt.fix.fi(x, sw, hfix0), evf2, cp.all_own_same_nx(F2, x, sw, s2w, {==}, ho_F2))
          +hfix2 = cp.fix_mk(x, s2w, himg2,
            K.bool.and_r(Hp.ImgOK(x, cells), U32.is_eq(Hp.Cx.im(x), image), HpC.cnt.fix.p2(x, sw, hfix0)),
            K.bool.and_r(Hp.ImgOK(x, cells) && U32.is_eq(Hp.Cx.im(x), image), U32.is_eq(Hp.Cx.fi(x), first), HpC.cnt.fix.p3(x, sw, hfix0)),
            cp.fix_im_lt_fi(x, sw, hfix0), HpC.cnt.fix.fi_le_nx(x, sw, hfix0), HpC.cnt.fix.nx_le(x, sw, hfix0),
            HpC.cnt.fix.nregs(x, sw, hfix0), cp.fix_outn(x, sw, hfix0), cp.fix_out(x, sw, hfix0), hfree2_cell)
          +hroom2 = K.bool.and_i(Hp.Part(x, s2w, Con{free, L}), Hp.Fix(x, s2w), hpart2, hfix2)
          +hagr = Hp.agree.put(L, cells, free, cell, hfresh)
          +hhw = cp.nat_max_le_l(U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))
          +hstat = cp.fromT(Nat.is_le(R.Stat(s2), R.Stat(s)),
            cp.stat_go_set_nonstatic(Nat.sub(U32.to_nat(next), U32.to_nat(first)), cells, first, free, cell, hns))
          +hnc = {(%Equal.sym(Bool, U32.is_zero(free), False{}, hfnz) : {free == Bool.pick(U32, _, next, free) : U32}; {==}) : {free == R.Alloc.cell(st) : U32}}
          +hfree2 = {(%Equal.sym(Bool, U32.is_zero(free), False{}, hfnz) : {nf == Bool.pick(U32, _, 0, Hp.Fd(1n, cells, free)) : U32}; {==}) : {nf == R.Alloc.free(st) : U32}}
          +hnext2 = {(%Equal.sym(Bool, U32.is_zero(free), False{}, hfnz) : {next == Bool.pick(U32, _, U32.inc(next), next) : U32}; {==}) : {next == Bool.pick(U32, U32.is_zero(Lg.St.free(st)), U32.inc(Lg.St.next(st)), Lg.St.next(st)) : U32}}
          q(s2, free, {==}, {==}, hroom2, hfresh, ho_free, hagr, cp.u32_le_refl(next), hhw, hstat, {==}, {==}, {==}, hnc, hfree2, hnext2)))

def cp.wp_make_room_pop_k(+r: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +caller_regs: List<&2, U32>,
  +L: List<&2, U32>, +b: Nat,
  -K0: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H0: U32 -> Cr.Cir.State -> Type,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32,
  +hpart: {Hp.Part(x, cp.with_regs(st, caller_regs), L) == True{} : Bool},
  +hfix0: {Hp.Fix(x, cp.with_regs(st, caller_regs)) == True{} : Bool},
  +hfnz: {U32.is_zero(Lg.St.free(st)) == False{} : Bool},
  +hns: {U32.is_ne(U32.and(v0, Mc.F.static()), 0) == False{} : Bool},
  q: @+st2: Cr.Cir.State -> @+nc: U32 ->
    @+hregs: {Lg.St.regs(st2) == List.set(&2, U32, Lg.St.regs(st), r, nc) : List<&2, U32>} ->
    @+hcells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), nc, Cr.Cir.Cell{v0, v1, v2, v3}) : Cr.Cir.Cells} ->
    @+hroom2: {Hp.Room(x, cp.with_regs(st2, caller_regs), Con{nc, L}) == True{} : Bool} ->
    @+hfresh: {K.Mem(L, nc) == False{} : Bool} ->
    @+hown: {Hp.V.own(x, cp.with_regs(st2, caller_regs), nc) == True{} : Bool} ->
    @+hagr: {Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} ->
    @+hnx: {U32.is_le(Lg.St.next(st), Lg.St.next(st2)) == True{} : Bool} ->
    @+hhw: {R.Hw(st, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool} ->
    @+hstat: {Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool} ->
    @+hfix: {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed} ->
    @+hout: {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} ->
    @+houtn: {Lg.St.outn(st2) == Lg.St.outn(st) : U32} ->
    @+hnc: {nc == R.Alloc.cell(st) : U32} ->
    @+hfree2: {Lg.St.free(st2) == R.Alloc.free(st) : U32} ->
    @+hnext2: {Lg.St.next(st2) == Bool.pick(U32, U32.is_zero(Lg.St.free(st)), U32.inc(Lg.St.next(st)), Lg.St.next(st)) : U32} ->
    K0(H0, st2)) ->
  K0(H0, Lg.St.make.pop(st, r, Cr.Cir.Cell{v0, v1, v2, v3})):
  cp.wp_make_room_pop_of(Hp.V.free(cp.with_regs(st, caller_regs)), r, x, st, caller_regs, L, b, K0, H0,
    v0, v1, v2, v3, {==}, hpart, hfix0, hfnz, hns, q)

def cp.wp_make_room_if(fz: Bool, fit: Bool, +funcs: List<&2, Cr.Cir.Func>, +r: Nat, +f0: Cr.Cir.Expr, +f1: Cr.Cir.Expr, +f2: Cr.Cir.Expr, +f3: Cr.Cir.Expr,
  +x: Hp.Cx, +st: Cr.Cir.State, +caller_regs: List<&2, U32>, +L: List<&2, U32>, +b: Nat,
  -K0: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H0: U32 -> Cr.Cir.State -> Type,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32,
  +efz: {U32.is_zero(Lg.St.free(st)) == fz : Bool},
  +efit: {U32.is_lt(Lg.St.next(st), 268435456) == fit : Bool},
  +h0: {Cr.Cir.eval.in(True{}, f0, st) == Some{v0} : Maybe<&2, U32>},
  +h1: {Cr.Cir.eval.in(True{}, f1, st) == Some{v1} : Maybe<&2, U32>},
  +h2: {Cr.Cir.eval.in(True{}, f2, st) == Some{v2} : Maybe<&2, U32>},
  +h3: {Cr.Cir.eval.in(True{}, f3, st) == Some{v3} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hroom: {Hp.Room(x, cp.with_regs(st, caller_regs), L) == True{} : Bool},
  +hns: {U32.is_ne(U32.and(v0, Mc.F.static()), 0) == False{} : Bool},
  +hb: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), b) == True{} : Bool},
  q: @+st2: Cr.Cir.State -> @+nc: U32 ->
    @+hregs: {Lg.St.regs(st2) == List.set(&2, U32, Lg.St.regs(st), r, nc) : List<&2, U32>} ->
    @+hcells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), nc, Cr.Cir.Cell{v0, v1, v2, v3}) : Cr.Cir.Cells} ->
    @+hroom2: {Hp.Room(x, cp.with_regs(st2, caller_regs), Con{nc, L}) == True{} : Bool} ->
    @+hfresh: {K.Mem(L, nc) == False{} : Bool} ->
    @+hown: {Hp.V.own(x, cp.with_regs(st2, caller_regs), nc) == True{} : Bool} ->
    @+hagr: {Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} ->
    @+hnx: {U32.is_le(Lg.St.next(st), Lg.St.next(st2)) == True{} : Bool} ->
    @+hhw: {R.Hw(st, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool} ->
    @+hstat: {Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool} ->
    @+hfix: {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed} ->
    @+hout: {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} ->
    @+houtn: {Lg.St.outn(st2) == Lg.St.outn(st) : U32} ->
    @+hnc: {nc == R.Alloc.cell(st) : U32} ->
    @+hfree2: {Lg.St.free(st2) == R.Alloc.free(st) : U32} ->
    @+hnext2: {Lg.St.next(st2) == Bool.pick(U32, U32.is_zero(Lg.St.free(st)), U32.inc(Lg.St.next(st)), Lg.St.next(st)) : U32} ->
    K0(H0, st2)) ->
  Lg.WP.go(funcs, True{}, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, b, K0, H0, st):
  match fz fit:
    case True{} True{}:
      +stw = cp.with_regs(st, caller_regs)
      +hpart = K.bool.and_l(Hp.Part(x, stw, L), Hp.Fix(x, stw), hroom)
      +hfix0 = K.bool.and_r(Hp.Part(x, stw, L), Hp.Fix(x, stw), hroom)
      +hfree_eq = cp.with_regs_free(st, caller_regs)
      +hnx_eq = cp.with_regs_next(st, caller_regs)
      +ef0 = cp.u32_is_eq_ok(Lg.St.free(st), 0, efz)
      +efw = Equal.trans(U32, Lg.St.free(stw), Lg.St.free(st), 0, hfree_eq, ef0)
      +evf = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.free(stw), Hp.Free.list(U32.to_nat(Lg.St.next(stw)), Lg.St.cells(stw), 0), Some{[]},
        Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(U32.to_nat(Lg.St.next(stw)), Lg.St.cells(stw), z), Lg.St.free(stw), 0, efw),
        cp.free_list_zero(U32.to_nat(Lg.St.next(stw)), Lg.St.cells(stw)))
      +hp0 = {(%evf : {Hp.Part.of(_, x, stw, L) == True{} : Bool}; hpart) :
        {Hp.V.nodup(List.append(&2, U32, L, [])) && Hp.V.all.own(List.append(&2, U32, L, []), x, stw) &&
         Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, [])), Nat.sub(U32.to_nat(Lg.St.next(stw)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}}
      +eapp = cp.list_append_nil(U32, L)
      +hp1 = {(%eapp : {Hp.V.nodup(_) && Hp.V.all.own(_, x, stw) && Nat.is_eq(List.length(&2, U32, _), Nat.sub(U32.to_nat(Lg.St.next(stw)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}; hp0) :
        {Hp.V.nodup(L) && Hp.V.all.own(L, x, stw) && Nat.is_eq(List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(stw)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}}
      +hndL = HpV.view.bool.and3_1(Hp.V.nodup(L), Hp.V.all.own(L, x, stw), Nat.is_eq(List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(stw)), U32.to_nat(Hp.Cx.fi(x)))), hp1)
      +hoL = HpV.view.bool.and3_2(Hp.V.nodup(L), Hp.V.all.own(L, x, stw), Nat.is_eq(List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(stw)), U32.to_nat(Hp.Cx.fi(x)))), hp1)
      +elenL0 = K.nat.is_eq_ok(List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(stw)), U32.to_nat(Hp.Cx.fi(x))),
        HpV.view.bool.and3_3(Hp.V.nodup(L), Hp.V.all.own(L, x, stw), Nat.is_eq(List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(stw)), U32.to_nat(Hp.Cx.fi(x)))), hp1))
      +elenL = Equal.trans(Nat, List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(stw)), U32.to_nat(Hp.Cx.fi(x))),
        Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), elenL0,
        Equal.cong(U32, Nat, z => Nat.sub(U32.to_nat(z), U32.to_nat(Hp.Cx.fi(x))), Lg.St.next(stw), Lg.St.next(st), hnx_eq))
      +hfi_le_nx = Z.le.of(Hp.Cx.fi(x), Lg.St.next(st),
        (%hnx_eq : {U32.is_le(Hp.Cx.fi(x), _) == True{} : Bool}; HpC.cnt.fix.fi_le_nx(x, stw, hfix0)))
      +enx_eq = Equal.trans(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
        Nat.add(U32.to_nat(Hp.Cx.fi(x)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), U32.to_nat(Lg.St.next(st)),
        Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(Hp.Cx.fi(x)), z), List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), elenL),
        cp.nat_sub_add(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)), hfi_le_nx))
      +ebytes = Equal.trans(Nat, Nat.mul(16n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n)),
        Nat.mul(16n, Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L))),
        I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
        Equal.cong(Nat, Nat, z => Nat.mul(16n, z), Nat.add(U32.to_nat(Lg.St.next(st)), 1n), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
          Equal.trans(Nat, Nat.add(U32.to_nat(Lg.St.next(st)), 1n), 1n+U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
            cp.nat_add_1(U32.to_nat(Lg.St.next(st))),
            Equal.trans(Nat, 1n+U32.to_nat(Lg.St.next(st)), 1n+Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
              Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
                Equal.sym(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)), U32.to_nat(Lg.St.next(st)), enx_eq)),
              Equal.sym(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)), 1n+Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
                N.add_succ_r(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)))))), {==})
      +hb_bump = {(%Equal.sym(Nat, Nat.mul(16n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n)), I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), ebytes) :
        {Nat.is_le(_, b) == True{} : Bool}; hb) : {Nat.is_le(Nat.mul(16n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n)), b) == True{} : Bool}}
      +hnx_nz = {(%hnx_eq : {U32.is_zero(_) == False{} : Bool}; cp.fix_next_nz(x, stw, hfix0)) : {U32.is_zero(Lg.St.next(st)) == False{} : Bool}}
      +houtn0 = cp.u32_is_eq_ok(Lg.St.outn(st), 0, cp.with_regs_outn_eq(st, caller_regs, cp.fix_outn(x, stw, hfix0)))
      Lg.wp.make.bump(funcs, True{}, r, f0, f1, f2, f3, st, b, K0, H0, v0, v1, v2, v3, h0, h1, h2, h3, hr, ef0, hnx_nz, houtn0, hb_bump,
        p => cp.wp_make_room_bump_k(r, x, st, caller_regs, L, b, K0, H0, v0, v1, v2, v3, p, hfix0, hndL, hoL, elenL, enx_eq, hns, efit, efz, q))
    case True{} False{}:
      +stw = cp.with_regs(st, caller_regs)
      +hpart = K.bool.and_l(Hp.Part(x, stw, L), Hp.Fix(x, stw), hroom)
      +hfix0 = K.bool.and_r(Hp.Part(x, stw, L), Hp.Fix(x, stw), hroom)
      +hfree_eq = cp.with_regs_free(st, caller_regs)
      +hnx_eq = cp.with_regs_next(st, caller_regs)
      +ef0 = cp.u32_is_eq_ok(Lg.St.free(st), 0, efz)
      +efw = Equal.trans(U32, Lg.St.free(stw), Lg.St.free(st), 0, hfree_eq, ef0)
      +evf = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.free(stw), Hp.Free.list(U32.to_nat(Lg.St.next(stw)), Lg.St.cells(stw), 0), Some{[]},
        Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(U32.to_nat(Lg.St.next(stw)), Lg.St.cells(stw), z), Lg.St.free(stw), 0, efw),
        cp.free_list_zero(U32.to_nat(Lg.St.next(stw)), Lg.St.cells(stw)))
      +hp0 = {(%evf : {Hp.Part.of(_, x, stw, L) == True{} : Bool}; hpart) :
        {Hp.V.nodup(List.append(&2, U32, L, [])) && Hp.V.all.own(List.append(&2, U32, L, []), x, stw) &&
         Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, [])), Nat.sub(U32.to_nat(Lg.St.next(stw)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}}
      +eapp = cp.list_append_nil(U32, L)
      +hp1 = {(%eapp : {Hp.V.nodup(_) && Hp.V.all.own(_, x, stw) && Nat.is_eq(List.length(&2, U32, _), Nat.sub(U32.to_nat(Lg.St.next(stw)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}; hp0) :
        {Hp.V.nodup(L) && Hp.V.all.own(L, x, stw) && Nat.is_eq(List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(stw)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}}
      +elenL0 = K.nat.is_eq_ok(List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(stw)), U32.to_nat(Hp.Cx.fi(x))),
        HpV.view.bool.and3_3(Hp.V.nodup(L), Hp.V.all.own(L, x, stw), Nat.is_eq(List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(stw)), U32.to_nat(Hp.Cx.fi(x)))), hp1))
      +elenL = Equal.trans(Nat, List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(stw)), U32.to_nat(Hp.Cx.fi(x))),
        Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), elenL0,
        Equal.cong(U32, Nat, z => Nat.sub(U32.to_nat(z), U32.to_nat(Hp.Cx.fi(x))), Lg.St.next(stw), Lg.St.next(st), hnx_eq))
      +hfi_le_nx = Z.le.of(Hp.Cx.fi(x), Lg.St.next(st),
        (%hnx_eq : {U32.is_le(Hp.Cx.fi(x), _) == True{} : Bool}; HpC.cnt.fix.fi_le_nx(x, stw, hfix0)))
      +enx_eq = Equal.trans(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
        Nat.add(U32.to_nat(Hp.Cx.fi(x)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), U32.to_nat(Lg.St.next(st)),
        Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(Hp.Cx.fi(x)), z), List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), elenL),
        cp.nat_sub_add(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)), hfi_le_nx))
      +ebytes = Equal.trans(Nat, Nat.mul(16n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n)),
        Nat.mul(16n, Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L))),
        I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
        Equal.cong(Nat, Nat, z => Nat.mul(16n, z), Nat.add(U32.to_nat(Lg.St.next(st)), 1n), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
          Equal.trans(Nat, Nat.add(U32.to_nat(Lg.St.next(st)), 1n), 1n+U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
            cp.nat_add_1(U32.to_nat(Lg.St.next(st))),
            Equal.trans(Nat, 1n+U32.to_nat(Lg.St.next(st)), 1n+Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
              Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
                Equal.sym(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)), U32.to_nat(Lg.St.next(st)), enx_eq)),
              Equal.sym(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)), 1n+Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
                N.add_succ_r(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)))))), {==})
      +hb_bump = {(%Equal.sym(Nat, Nat.mul(16n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n)), I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), ebytes) :
        {Nat.is_le(_, b) == True{} : Bool}; hb) : {Nat.is_le(Nat.mul(16n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n)), b) == True{} : Bool}}
      +hnx_nz = {(%hnx_eq : {U32.is_zero(_) == False{} : Bool}; cp.fix_next_nz(x, stw, hfix0)) : {U32.is_zero(Lg.St.next(st)) == False{} : Bool}}
      +houtn0 = cp.u32_is_eq_ok(Lg.St.outn(st), 0, cp.with_regs_outn_eq(st, caller_regs, cp.fix_outn(x, stw, hfix0)))
      cp.wp_make_room_oom(funcs, r, f0, f1, f2, f3, x, st, caller_regs, L, b, K0, H0, v0, v1, v2, v3, h0, h1, h2, h3, efz, hnx_nz, houtn0, hfix0, hb_bump, efit)
    case False{} _:
      +stw = cp.with_regs(st, caller_regs)
      +hpart = K.bool.and_l(Hp.Part(x, stw, L), Hp.Fix(x, stw), hroom)
      +hfix0 = K.bool.and_r(Hp.Part(x, stw, L), Hp.Fix(x, stw), hroom)
      +hfree_eq = cp.with_regs_free(st, caller_regs)
      +hfcell = cp.with_regs_is_cell_eq(st, caller_regs, Lg.St.free(st),
        (%hfree_eq : {Lg.St.is_cell(stw, _) == True{} : Bool};
         (%efz : {Bool.or(_, Lg.St.is_cell(stw, Lg.St.free(stw))) == True{} : Bool};
          (%hfree_eq : {U32.is_zero(_) || Lg.St.is_cell(stw, Lg.St.free(stw)) == True{} : Bool}; cp.fix_free_cell(x, stw, hfix0)))))
      Lg.wp.make.pop(funcs, True{}, r, f0, f1, f2, f3, st, b, K0, H0, v0, v1, v2, v3, h0, h1, h2, h3, hr, efz, hfcell,
        cp.wp_make_room_pop_k(r, x, st, caller_regs, L, b, K0, H0, v0, v1, v2, v3, hpart, hfix0, efz, hns, q))

def cp.wp_make_room(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +f0: Cr.Cir.Expr, +f1: Cr.Cir.Expr, +f2: Cr.Cir.Expr, +f3: Cr.Cir.Expr,
  +x: Hp.Cx, +st: Cr.Cir.State, +caller_regs: List<&2, U32>, +L: List<&2, U32>, +b: Nat,
  -K0: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H0: U32 -> Cr.Cir.State -> Type,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32,
  +h0: {Cr.Cir.eval.in(True{}, f0, st) == Some{v0} : Maybe<&2, U32>},
  +h1: {Cr.Cir.eval.in(True{}, f1, st) == Some{v1} : Maybe<&2, U32>},
  +h2: {Cr.Cir.eval.in(True{}, f2, st) == Some{v2} : Maybe<&2, U32>},
  +h3: {Cr.Cir.eval.in(True{}, f3, st) == Some{v3} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hroom: {Hp.Room(x, cp.with_regs(st, caller_regs), L) == True{} : Bool},
  +hns: {U32.is_ne(U32.and(v0, Mc.F.static()), 0) == False{} : Bool},
  +hb: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), b) == True{} : Bool},
  q: @+st2: Cr.Cir.State -> @+nc: U32 ->
    @+hregs: {Lg.St.regs(st2) == List.set(&2, U32, Lg.St.regs(st), r, nc) : List<&2, U32>} ->
    @+hcells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), nc, Cr.Cir.Cell{v0, v1, v2, v3}) : Cr.Cir.Cells} ->
    @+hroom2: {Hp.Room(x, cp.with_regs(st2, caller_regs), Con{nc, L}) == True{} : Bool} ->
    @+hfresh: {K.Mem(L, nc) == False{} : Bool} ->
    @+hown: {Hp.V.own(x, cp.with_regs(st2, caller_regs), nc) == True{} : Bool} ->
    @+hagr: {Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} ->
    @+hnx: {U32.is_le(Lg.St.next(st), Lg.St.next(st2)) == True{} : Bool} ->
    @+hhw: {R.Hw(st, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool} ->
    @+hstat: {Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool} ->
    @+hfix: {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed} ->
    @+hout: {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} ->
    @+houtn: {Lg.St.outn(st2) == Lg.St.outn(st) : U32} ->
    @+hnc: {nc == R.Alloc.cell(st) : U32} ->
    @+hfree2: {Lg.St.free(st2) == R.Alloc.free(st) : U32} ->
    @+hnext2: {Lg.St.next(st2) == Bool.pick(U32, U32.is_zero(Lg.St.free(st)), U32.inc(Lg.St.next(st)), Lg.St.next(st)) : U32} ->
    K0(H0, st2)) ->
  Lg.WP.go(funcs, True{}, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, b, K0, H0, st):
  cp.wp_make_room_if(U32.is_zero(Lg.St.free(st)), U32.is_lt(Lg.St.next(st), 268435456),
    funcs, r, f0, f1, f2, f3, x, st, caller_regs, L, b, K0, H0, v0, v1, v2, v3,
    {==}, {==}, h0, h1, h2, h3, hr, hroom, hns, hb, q)

def cp.room_store_live_of(r_free: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>,
  +o: U32, +k: Nat, +v: U32,
  +evf: {Hp.V.free(st) == r_free : Maybe<&2, List<&2, U32>>},
  +hpart: {Hp.Part.of(r_free, x, st, L) == True{} : Bool},
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hm: {K.Mem(L, o) == True{} : Bool}) ->
  {Hp.Room(x, Lg.St.store(st, k, o, v), L) == True{} : Bool}:
  match r_free st:
    case None{} _:
      K.bool.ff({Hp.Room(x, Lg.St.store(st, k, o, v), L) == True{} : Bool}, hpart)
    case Some{+F} Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +cell = Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cells, o), v)
      +m2 = Cr.Cir.Cells.set(cells, o, cell)
      +s2 = {Cr.Cir.State{regs, m2, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +hnd0 = HpV.view.bool.and3_1(Hp.V.nodup(List.append(&2, U32, L, F)), Hp.V.all.own(List.append(&2, U32, L, F), x, s),
        Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))), hpart)
      +ho0 = HpV.view.bool.and3_2(Hp.V.nodup(List.append(&2, U32, L, F)), Hp.V.all.own(List.append(&2, U32, L, F), x, s),
        Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))), hpart)
      +hlen0 = HpV.view.bool.and3_3(Hp.V.nodup(List.append(&2, U32, L, F)), Hp.V.all.own(List.append(&2, U32, L, F), x, s),
        Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))), hpart)
      +hdj = HpC.cnt.nodup.append_disj(L, F, hnd0)
      +hnF = HpC.cnt.disj.mem(L, F, o, hdj, hm)
      +evf2 = cp.free_list_set_not_in(U32.to_nat(next), cells, free, F, o, cell, evf, hnF)
      +hpart2 = {(%Equal.sym(Maybe<&2, List<&2, U32>>, Hp.Free.list(U32.to_nat(next), m2, free), Some{F}, evf2) :
        {Hp.Part.of(_, x, s2, L) == True{} : Bool};
        HpV.view.bool.and3_i(Hp.V.nodup(List.append(&2, U32, L, F)), Hp.V.all.own(List.append(&2, U32, L, F), x, s2),
          Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))),
          hnd0, cp.all_own_same_nx(List.append(&2, U32, L, F), x, s, s2, {==}, ho0), hlen0)) :
        {Hp.Part(x, s2, L) == True{} : Bool}}
      +hoL = HpC.cnt.all_own.append_l(L, F, x, s, ho0)
      +hoo = HpC.cnt.all_own.mem(L, x, s, o, hoL, hm)
      +himg2 = cp.imgok_store_own(x, s, o, k, v, hfix, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), o), U32.is_lt(o, next), hoo))
      +hfix2 = cp.fix_mk(x, s2, himg2,
        K.bool.and_r(Hp.ImgOK(x, cells), U32.is_eq(Hp.Cx.im(x), image), HpC.cnt.fix.p2(x, s, hfix)),
        K.bool.and_r(Hp.ImgOK(x, cells) && U32.is_eq(Hp.Cx.im(x), image), U32.is_eq(Hp.Cx.fi(x), first), HpC.cnt.fix.p3(x, s, hfix)),
        cp.fix_im_lt_fi(x, s, hfix), HpC.cnt.fix.fi_le_nx(x, s, hfix), HpC.cnt.fix.nx_le(x, s, hfix),
        HpC.cnt.fix.nregs(x, s, hfix), cp.fix_outn(x, s, hfix), cp.fix_out(x, s, hfix), cp.fix_free_cell(x, s, hfix))
      K.bool.and_i(Hp.Part(x, s2, L), Hp.Fix(x, s2), hpart2, hfix2)

def cp.room_store_live(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +o: U32, +k: Nat, +v: U32,
  +hr: {Hp.Room(x, st, L) == True{} : Bool}, +hm: {K.Mem(L, o) == True{} : Bool}) ->
  {Hp.Room(x, Lg.St.store(st, k, o, v), L) == True{} : Bool}:
  cp.room_store_live_of(Hp.V.free(st), x, st, L, o, k, v, {==},
    K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hr),
    K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hr), hm)

def cp.rem_sub_self(xs: List<&2, U32>, +c: U32, +hnd: {Hp.V.nodup(xs) == True{} : Bool}) ->
  {HpC.cnt.sub(HpC.cnt.rem(xs, c), xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +hnd_r = K.bool.and_r(Bool.not(K.Mem(rest, x)), Hp.V.nodup(rest), hnd)
      K.bool.case(U32.is_eq(x, c), {HpC.cnt.sub(Bool.pick(List<&2, U32>, U32.is_eq(x, c), rest, Con{x, HpC.cnt.rem(rest, c)}), Con{x, rest}) == True{} : Bool},
        heq => (
          %Equal.sym(Bool, U32.is_eq(x, c), True{}, heq) : {HpC.cnt.sub(Bool.pick(List<&2, U32>, _, rest, Con{x, HpC.cnt.rem(rest, c)}), Con{x, rest}) == True{} : Bool}
          HpC.cnt.sub.cons_r(rest, x, rest, HpC.cnt.sub.refl(rest))),
        hne => (
          %Equal.sym(Bool, U32.is_eq(x, c), False{}, hne) : {HpC.cnt.sub(Bool.pick(List<&2, U32>, _, rest, Con{x, HpC.cnt.rem(rest, c)}), Con{x, rest}) == True{} : Bool}
          K.bool.and_i(U32.is_eq(x, x) || K.Mem(rest, x), HpC.cnt.sub(HpC.cnt.rem(rest, c), Con{x, rest}),
            K.bool.or_l(U32.is_eq(x, x), K.Mem(rest, x), cp.u32_eq_refl(x)),
            HpC.cnt.sub.cons_r(HpC.cnt.rem(rest, c), x, rest, cp.rem_sub_self(rest, c, hnd_r)))))

def cp.nat_sub_anti(+nx: Nat, +a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(Nat.sub(nx, b), Nat.sub(nx, a)):
  match nx a b:
    case 0n _ _:
      Unit{}
    case 1n++p 0n _:
      HpC.cnt.nat.sub_le(1n+p, b)
    case 1n++p 1n++q 0n:
      Empty.absurd(N.Le(Nat.sub(1n+p, 0n), Nat.sub(1n+p, 1n+q)), h)
    case 1n++p 1n++q 1n++r:
      cp.nat_sub_anti(p, q, r, h)

def cp.le_sub_pred(+a: Nat, +nx: Nat, +fi: Nat, h1: N.Le(1n, fi), h: N.Le(a, Nat.sub(nx, fi))) ->
  N.Le(a, Nat.sub(nx, 1n)):
  N.le_trans(a, Nat.sub(nx, fi), Nat.sub(nx, 1n), h, cp.nat_sub_anti(nx, 1n, fi, h1))

def cp.free_list_cons_step(n: Nat, +m: Cr.Cir.Cells, +c: U32, +free: U32, +F: List<&2, U32>,
  hn: N.Le(1n, n), +hnz: {U32.is_zero(c) == False{} : Bool},
  +ef0: {Hp.Fd(0n, m, c) == 46 : U32}, +ef1: {Hp.Fd(1n, m, c) == free : U32},
  +evf: {Hp.Free.list(Nat.sub(n, 1n), m, free) == Some{F} : Maybe<&2, List<&2, U32>>}) ->
  {Hp.Free.list(n, m, c) == Some{Con{c, F}} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      Empty.absurd({Hp.Free.list(0n, m, c) == Some{Con{c, F}} : Maybe<&2, List<&2, U32>>}, hn)
    case 1n++k:
      %Equal.sym(Bool, U32.is_zero(c), False{}, hnz) :
        {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{Con{c, F}} : Maybe<&2, List<&2, U32>>}
      %Equal.sym(U32, Hp.Fd(0n, m, c), 46, ef0) :
        {Hp.V.free.step(False{}, U32.is_eq(U32.and(_, 63), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{Con{c, F}} : Maybe<&2, List<&2, U32>>}
      %Equal.sym(U32, Hp.Fd(1n, m, c), free, ef1) :
        {Hp.V.cons(c, Hp.Free.list(k, m, _)) == Some{Con{c, F}} : Maybe<&2, List<&2, U32>>}
      %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.Free.list(k, m, free), Some{F},
        (%cp.nat_sub_zero(k) : {Hp.Free.list(_, m, free) == Some{F} : Maybe<&2, List<&2, U32>>}; evf)) :
        {Hp.V.cons(c, _) == Some{Con{c, F}} : Maybe<&2, List<&2, U32>>}
      {==}

def cp.room_release_of(r_free: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +evf: {Hp.V.free(st) == r_free : Maybe<&2, List<&2, U32>>},
  +hpart: {Hp.Part.of(r_free, x, st, L) == True{} : Bool},
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hm: {K.Mem(L, c) == True{} : Bool}) ->
  Pair({Hp.Room(x, Lg.St.release(st, c), HpC.cnt.rem(L, c)) == True{} : Bool},
       Pair({Hp.Agree(HpC.cnt.rem(L, c), Lg.St.cells(st), Lg.St.cells(Lg.St.release(st, c))) == True{} : Bool},
            {Nat.is_le(R.Stat(Lg.St.release(st, c)), R.Stat(st)) == True{} : Bool})):
  match r_free st:
    case None{} _:
      K.bool.ff(Pair({Hp.Room(x, Lg.St.release(st, c), HpC.cnt.rem(L, c)) == True{} : Bool},
        Pair({Hp.Agree(HpC.cnt.rem(L, c), Lg.St.cells(st), Lg.St.cells(Lg.St.release(st, c))) == True{} : Bool},
             {Nat.is_le(R.Stat(Lg.St.release(st, c)), R.Stat(st)) == True{} : Bool})), hpart)
    case Some{+F} Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +cell2 = Cr.Cir.Cell.set(1n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(cells, c), 46), free)
      +m2 = Cr.Cir.Cells.set(cells, c, cell2)
      +s2 = {Cr.Cir.State{regs, m2, c, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +L2 = HpC.cnt.rem(L, c)
      +hnd0 = HpV.view.bool.and3_1(Hp.V.nodup(List.append(&2, U32, L, F)), Hp.V.all.own(List.append(&2, U32, L, F), x, s),
        Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))), hpart)
      +ho0 = HpV.view.bool.and3_2(Hp.V.nodup(List.append(&2, U32, L, F)), Hp.V.all.own(List.append(&2, U32, L, F), x, s),
        Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))), hpart)
      +hlen0 = HpV.view.bool.and3_3(Hp.V.nodup(List.append(&2, U32, L, F)), Hp.V.all.own(List.append(&2, U32, L, F), x, s),
        Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))), hpart)
      +hndL = HpC.cnt.nodup.append_l(L, F, hnd0)
      +hndF = HpC.cnt.nodup.append_r(L, F, hnd0)
      +hdj = HpC.cnt.nodup.append_disj(L, F, hnd0)
      +hnF = HpC.cnt.disj.mem(L, F, c, hdj, hm)
      +hnc_L2 = {(%Equal.sym(Bool, K.Mem(L2, c), Bool.not(U32.is_eq(c, c)) && K.Mem(L, c), HpC.cnt.rem.mem(L, c, c, hndL)) : {_ == False{} : Bool};
        %Equal.sym(Bool, U32.is_eq(c, c), True{}, cp.u32_eq_refl(c)) : {Bool.not(_) && K.Mem(L, c) == False{} : Bool}; {==}) : {K.Mem(L2, c) == False{} : Bool}}
      +hndL2 = HpC.cnt.rem.nodup(L, c, hndL)
      +hndcF = K.bool.and_i(Bool.not(K.Mem(F, c)), Hp.V.nodup(F), K.bool.not_f(K.Mem(F, c), hnF), hndF)
      +hsubL2 = cp.rem_sub_self(L, c, hndL)
      +hdj2 = HpC.cnt.disj.sym(Con{c, F}, L2,
        K.bool.and_i(Bool.not(K.Mem(L2, c)), HpC.cnt.disj(F, L2),
          K.bool.not_f(K.Mem(L2, c), hnc_L2),
          HpC.cnt.disj.sym(L2, F, HpC.cnt.disj.sub(L2, L, F, hsubL2, hdj))))
      +hnd2 = HpC.cnt.nodup.append_of(L2, Con{c, F}, hndL2, hndcF, hdj2)
      +hoL = HpC.cnt.all_own.append_l(L, F, x, s, ho0)
      +hoF = HpC.cnt.all_own.append_r(L, F, x, s, ho0)
      +hoc = HpC.cnt.all_own.mem(L, x, s, c, hoL, hm)
      +hoL2 = HpC.cnt.all_own.sub(L2, L, x, s, hoL, hsubL2)
      +ho2 = HpC.cnt.all_own.append(L2, Con{c, F}, x, s2, cp.all_own_same_nx(L2, x, s, s2, {==}, hoL2),
        K.bool.and_i(Hp.V.own(x, s2, c), Hp.V.all.own(F, x, s2), hoc, cp.all_own_same_nx(F, x, s, s2, {==}, hoF)))
      +elen_rem = HpC.cnt.rem.len(L, c, hm)
      +elen_eq = Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, L2, Con{c, F})),
        Nat.add(List.length(&2, U32, L2), 1n+List.length(&2, U32, F)),
        List.length(&2, U32, List.append(&2, U32, L, F)),
        HpC.cnt.list.len_append(U32, L2, Con{c, F}),
        Equal.trans(Nat, Nat.add(List.length(&2, U32, L2), 1n+List.length(&2, U32, F)),
          Nat.add(1n+List.length(&2, U32, L2), List.length(&2, U32, F)),
          List.length(&2, U32, List.append(&2, U32, L, F)),
          N.add_succ_r(List.length(&2, U32, L2), List.length(&2, U32, F)),
          Equal.trans(Nat, Nat.add(1n+List.length(&2, U32, L2), List.length(&2, U32, F)),
            Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)),
            List.length(&2, U32, List.append(&2, U32, L, F)),
            Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, U32, F)), 1n+List.length(&2, U32, L2), List.length(&2, U32, L), elen_rem),
            Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, L, F)),
              Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)), HpC.cnt.list.len_append(U32, L, F)))))
      +hlen2 = {(%Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, L2, Con{c, F})),
        List.length(&2, U32, List.append(&2, U32, L, F)), elen_eq) :
        {Nat.is_eq(_, Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}; hlen0) :
        {Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L2, Con{c, F})), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}}
      # V.free(s2) == Some{Con{c, F}}: |F| < next (since |F| <= next - fi and fi >= 308 >= 1)
      +hF_le = N.le_rw_r(List.length(&2, U32, F), List.length(&2, U32, List.append(&2, U32, L, F)),
        Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))),
        K.nat.is_eq_ok(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))), hlen0),
        N.le_rw_r(List.length(&2, U32, F), Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)), List.length(&2, U32, List.append(&2, U32, L, F)),
          Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, L, F)), Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)), HpC.cnt.list.len_append(U32, L, F)),
          N.le_add_l(List.length(&2, U32, L), List.length(&2, U32, F))))
      +hfi1 = N.le_trans(1n, 308n, U32.to_nat(Hp.Cx.fi(x)), Unit{},
        N.le_trans(308n, 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)),
          Z.le.of(307, Hp.Cx.im(x), cp.fix_im_ge_307(x, s, hfix)), Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), cp.fix_im_lt_fi(x, s, hfix))))
      +hnx_gt0 = N.le_trans(1n, U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(next), hfi1, Z.le.of(Hp.Cx.fi(x), next, HpC.cnt.fix.fi_le_nx(x, s, hfix)))
      +hF_le_p = cp.le_sub_pred(List.length(&2, U32, F), U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)), hfi1, hF_le)
      +evf_m2 = cp.free_list_set_not_in(U32.to_nat(next), cells, free, F, c, cell2, evf, hnF)
      +evf_p = cp.free_list_shrink(U32.to_nat(next), m2, free, F, Nat.sub(U32.to_nat(next), 1n), evf_m2, hF_le_p)
      +ec_nz = cp.fix_own_nz(x, s, c, hfix, hoc)
      +ec_get = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Bool.pick(Cr.Cir.Cell, U32.is_eq(c, c), cell2, Cr.Cir.Cells.get(cells, c)), cell2,
        Lg.cells.get_set(cells, c, cell2, c),
        (%Equal.sym(Bool, U32.is_eq(c, c), True{}, cp.u32_eq_refl(c)) : {Bool.pick(Cr.Cir.Cell, _, cell2, Cr.Cir.Cells.get(cells, c)) == cell2 : Cr.Cir.Cell}; {==}))
      +ef0_c = Equal.trans(U32, Hp.Fd(0n, m2, c), Cr.Cir.Cell.get(0n, cell2), 46,
        Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, c), cell2, ec_get),
        Equal.trans(U32, Cr.Cir.Cell.get(0n, cell2), Cr.Cir.Cell.get(0n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(cells, c), 46)), 46,
          Lg.cell.get_set(1n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(cells, c), 46), free, 0n, {==}, {==}),
          Lg.cell.get_set(0n, Cr.Cir.Cells.get(cells, c), 46, 0n, {==}, {==})))
      +ef1_c = Equal.trans(U32, Hp.Fd(1n, m2, c), Cr.Cir.Cell.get(1n, cell2), free,
        Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, c), cell2, ec_get),
        Lg.cell.get_set(1n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(cells, c), 46), free, 1n, {==}, {==}))
      +evf2 = cp.free_list_cons_step(U32.to_nat(next), m2, c, free, F, hnx_gt0, ec_nz, ef0_c, ef1_c, evf_p)
      +hpart2 = {(%Equal.sym(Maybe<&2, List<&2, U32>>, Hp.Free.list(U32.to_nat(next), m2, c), Some{Con{c, F}}, evf2) :
        {Hp.Part.of(_, x, s2, L2) == True{} : Bool};
        HpV.view.bool.and3_i(Hp.V.nodup(List.append(&2, U32, L2, Con{c, F})),
          Hp.V.all.own(List.append(&2, U32, L2, Con{c, F}), x, s2),
          Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L2, Con{c, F})), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))),
          hnd2, ho2, hlen2)) : {Hp.Part(x, s2, L2) == True{} : Bool}}
      +himg2 = cp.imgok_put_own(x, s, c, cell2, hfix, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, next), hoc))
      +hfix2 = cp.fix_mk(x, s2, himg2,
        K.bool.and_r(Hp.ImgOK(x, cells), U32.is_eq(Hp.Cx.im(x), image), HpC.cnt.fix.p2(x, s, hfix)),
        K.bool.and_r(Hp.ImgOK(x, cells) && U32.is_eq(Hp.Cx.im(x), image), U32.is_eq(Hp.Cx.fi(x), first), HpC.cnt.fix.p3(x, s, hfix)),
        cp.fix_im_lt_fi(x, s, hfix), HpC.cnt.fix.fi_le_nx(x, s, hfix), HpC.cnt.fix.nx_le(x, s, hfix),
        HpC.cnt.fix.nregs(x, s, hfix), cp.fix_outn(x, s, hfix), cp.fix_out(x, s, hfix),
        K.bool.or_r(U32.is_zero(c), Lg.St.is_cell(s2, c), cp.fix_is_cell_own(x, s, c, hfix, hoc)))
      +hroom2 = K.bool.and_i(Hp.Part(x, s2, L2), Hp.Fix(x, s2), hpart2, hfix2)
      +hagr = Hp.agree.put(L2, cells, c, cell2, hnc_L2)
      +hns_c2 = {(%Equal.sym(U32, Cr.Cir.Cell.get(0n, cell2), 46,
        Equal.trans(U32, Cr.Cir.Cell.get(0n, cell2), Cr.Cir.Cell.get(0n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(cells, c), 46)), 46,
          Lg.cell.get_set(1n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(cells, c), 46), free, 0n, {==}, {==}),
          Lg.cell.get_set(0n, Cr.Cir.Cells.get(cells, c), 46, 0n, {==}, {==}))) :
        {U32.is_ne(U32.and(_, Mc.F.static()), 0) == False{} : Bool}; {==}) :
        {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, cell2), Mc.F.static()), 0) == False{} : Bool}}
      +hstat = cp.fromT(Nat.is_le(R.Stat(s2), R.Stat(s)),
        cp.stat_go_set_nonstatic(Nat.sub(U32.to_nat(next), U32.to_nat(first)), cells, first, c, cell2, hns_c2))
      (hroom2, (hagr, hstat))

def cp.room_release(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hr: {Hp.Room(x, st, L) == True{} : Bool}, +hm: {K.Mem(L, c) == True{} : Bool}) ->
  Pair({Hp.Room(x, Lg.St.release(st, c), HpC.cnt.rem(L, c)) == True{} : Bool},
       Pair({Hp.Agree(HpC.cnt.rem(L, c), Lg.St.cells(st), Lg.St.cells(Lg.St.release(st, c))) == True{} : Bool},
            {Nat.is_le(R.Stat(Lg.St.release(st, c)), R.Stat(st)) == True{} : Bool})):
  cp.room_release_of(Hp.V.free(st), x, st, L, c, {==},
    K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hr),
    K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hr), hm)

# Section 4D-1: Frame Preservation (SameIn, SameF1, vcells_frame, vcells_more, preserve_outer)
# --------------------------------------------------------------------------------------------

def cp.cmp_eq_refl(c: Cmp, +x: Nat, r: N.Rel(c, x, x)) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, r))
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, r))

def cp.u32_is_eq_refl(+a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  cp.cmp_eq_refl(U32.cmp(a, a), U32.to_nat(a), N.U32.rel(a, a))

def cp.u32_is_eq_of(+a: U32, +b: U32, +e: {a == b : U32}) -> {U32.is_eq(a, b) == True{} : Bool}:
  %e : {U32.is_eq(a, _) == True{} : Bool}
  cp.u32_is_eq_refl(a)

# the cells 0 to n, highest first
def cp.upto(n: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      [U32.from_nat(0n)]
    case 1n++p:
      Con{U32.from_nat(1n+p), cp.upto(p)}

def cp.upto_head(+i: Nat) -> {K.Mem(cp.upto(i), U32.from_nat(i)) == True{} : Bool}:
  match i:
    case 0n:
      {==}
    case 1n++p:
      K.bool.or_l(U32.is_eq(U32.from_nat(1n+p), U32.from_nat(1n+p)), K.Mem(cp.upto(p), U32.from_nat(1n+p)),
        cp.u32_is_eq_refl(U32.from_nat(1n+p)))

def cp.upto_mem_add(d: Nat, +i: Nat) -> {K.Mem(cp.upto(Nat.add(d, i)), U32.from_nat(i)) == True{} : Bool}:
  match d:
    case 0n:
      cp.upto_head(i)
    case 1n++e:
      K.bool.or_r(U32.is_eq(U32.from_nat(1n+Nat.add(e, i)), U32.from_nat(i)), K.Mem(cp.upto(Nat.add(e, i)), U32.from_nat(i)),
        cp.upto_mem_add(e, i))

# a cell at most im is among cp.upto(im)
def cp.upto_mem(+im: U32, +z: U32, +hle: {U32.is_le(z, im) == True{} : Bool}) ->
  {K.Mem(cp.upto(U32.to_nat(im)), z) == True{} : Bool}:
  +i = U32.to_nat(z)
  +n = U32.to_nat(im)
  +h2 = {(%Z.sub.add(n, i, Z.le.of(z, im, hle)) : {K.Mem(cp.upto(_), U32.from_nat(i)) == True{} : Bool}; cp.upto_mem_add(Nat.sub(n, i), i)) :
    {K.Mem(cp.upto(n), U32.from_nat(i)) == True{} : Bool}}
  %Z.from.to(z) : {K.Mem(cp.upto(n), _) == True{} : Bool}
  h2

# the cell k is not o when o is above k
def cp.u32_ne_small(+k: Nat, +o: U32, +h: N.Le(1n+k, U32.to_nat(o))) -> {U32.is_eq(U32.from_nat(k), o) == False{} : Bool}:
  K.bool.case(U32.is_eq(U32.from_nat(k), o), {U32.is_eq(U32.from_nat(k), o) == False{} : Bool},
    ht => (
      +e = cp.u32_is_eq_ok(U32.from_nat(k), o, ht)
      +ek = cp.from_nat_to_nat(k, o, N.weaken(k, U32.to_nat(o), h))
      +eo = Equal.trans(Nat, U32.to_nat(o), U32.to_nat(U32.from_nat(k)), k,
        Equal.cong(U32, Nat, w => U32.to_nat(w), o, U32.from_nat(k), Equal.sym(U32, U32.from_nat(k), o, e)), ek)
      Empty.absurd({U32.is_eq(U32.from_nat(k), o) == False{} : Bool}, N.not_succ_le(k, (%eo : N.Le(1n+k, _); h)))),
    hf => hf)

# a cell above n is not among cp.upto(n)
def cp.upto_not_mem(n: Nat, +o: U32, +h: N.Le(1n+n, U32.to_nat(o))) -> {K.Mem(cp.upto(n), o) == False{} : Bool}:
  match n:
    case 0n:
      K.bool.or_f(U32.is_eq(U32.from_nat(0n), o), False{}, cp.u32_ne_small(0n, o, h), {==})
    case 1n++p:
      K.bool.or_f(U32.is_eq(U32.from_nat(1n+p), o), K.Mem(cp.upto(p), o), cp.u32_ne_small(1n+p, o, h),
        cp.upto_not_mem(p, o, N.weaken(1n+p, U32.to_nat(o), h)))

# the cells that a copy keeps: those of L0, and those of the image (up to im)
def cp.in_cells(+L0: List<&2, U32>, +x: Hp.Cx) -> List<&2, U32>:
  List.append(&2, U32, L0, cp.upto(U32.to_nat(Hp.Cx.im(x))))

def cp.in_cells_mem(+L0: List<&2, U32>, +x: Hp.Cx, +z: U32,
  +h: {K.Mem(L0, z) || U32.is_le(z, Hp.Cx.im(x)) == True{} : Bool}) -> {K.Mem(cp.in_cells(L0, x), z) == True{} : Bool}:
  +up = cp.upto(U32.to_nat(Hp.Cx.im(x)))
  %Equal.sym(Bool, K.Mem(List.append(&2, U32, L0, up), z), Bool.or(K.Mem(L0, z), K.Mem(up, z)), HpC.cnt.mem.append(L0, up, z)) :
    {_ == True{} : Bool}
  cp.or_elim(K.Mem(L0, z), U32.is_le(z, Hp.Cx.im(x)), {Bool.or(K.Mem(L0, z), K.Mem(up, z)) == True{} : Bool}, h,
    hm => K.bool.or_l(K.Mem(L0, z), K.Mem(up, z), hm),
    hle => K.bool.or_r(K.Mem(L0, z), K.Mem(up, z), cp.upto_mem(Hp.Cx.im(x), z, hle)))

# a cell of cs keeps fields 0, 2, 3 when cs agrees
def cp.agree_mem(cs: List<&2, U32>, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +z: U32,
  +ha: {Hp.Agree(cs, m0, m) == True{} : Bool}, +hm: {K.Mem(cs, z) == True{} : Bool}) -> {Hp.V.same(m0, m, z) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({Hp.V.same(m0, m, z) == True{} : Bool}, hm)
    case Con{+c, +rest}:
      +h1 = K.bool.and_l(Hp.V.same(m0, m, c), Hp.Agree(rest, m0, m), ha)
      +h2 = K.bool.and_r(Hp.V.same(m0, m, c), Hp.Agree(rest, m0, m), ha)
      cp.or_elim(U32.is_eq(c, z), K.Mem(rest, z), {Hp.V.same(m0, m, z) == True{} : Bool}, hm,
        heq => (%cp.u32_is_eq_ok(c, z, heq) : {Hp.V.same(m0, m, _) == True{} : Bool}; h1),
        hr => cp.agree_mem(rest, m0, m, z, h2, hr))

# m0 and m agree on the cells of L0 and of the image
def cp.SameIn(+L0: List<&2, U32>, +x: Hp.Cx, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells) -> Data:
  {Hp.Agree(cp.in_cells(L0, x), m0, m) == True{} : Bool}

# what cp.SameIn says of one cell
def cp.same_in_at(+L0: List<&2, U32>, +x: Hp.Cx, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +hs: cp.SameIn(L0, x, m0, m), +z: U32,
  +h: {K.Mem(L0, z) || U32.is_le(z, Hp.Cx.im(x)) == True{} : Bool}) -> {Hp.V.same(m0, m, z) == True{} : Bool}:
  cp.agree_mem(cp.in_cells(L0, x), m0, m, z, hs, cp.in_cells_mem(L0, x, z, h))

def cp.same_in_refl(+L0: List<&2, U32>, +x: Hp.Cx, +m0: Cr.Cir.Cells) -> cp.SameIn(L0, x, m0, m0):
  Hp.agree.refl(cp.in_cells(L0, x), m0)

def cp.same_in_trans(+L0: List<&2, U32>, +x: Hp.Cx, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +s1: cp.SameIn(L0, x, m0, m1), +s2: cp.SameIn(L0, x, m1, m2)) -> cp.SameIn(L0, x, m0, m2):
  Hp.agree.trans(cp.in_cells(L0, x), m0, m1, m2, s1, s2)

def cp.same_store1(+m: Cr.Cir.Cells, +o: U32, +v: U32, +z: U32) ->
  {Hp.V.same(m, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), z) == True{} : Bool}:
  K.bool.and_l(Hp.V.same(m, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), z), True{},
    Hp.agree.store1([z], m, o, v))

def cp.same_in_store1(+L0: List<&2, U32>, +x: Hp.Cx, +m: Cr.Cir.Cells, +o: U32, +v: U32) ->
  cp.SameIn(L0, x, m, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))):
  Hp.agree.store1(cp.in_cells(L0, x), m, o, v)

def cp.same_put_ne(+m: Cr.Cir.Cells, +o: U32, +cell: Cr.Cir.Cell, +z: U32, +hne: {U32.is_eq(z, o) == False{} : Bool}) ->
  {Hp.V.same(m, Cr.Cir.Cells.set(m, o, cell), z) == True{} : Bool}:
  +hnm = K.bool.or_f(U32.is_eq(z, o), False{}, hne, {==})
  K.bool.and_l(Hp.V.same(m, Cr.Cir.Cells.set(m, o, cell), z), True{}, Hp.agree.put([z], m, o, cell, hnm))

def cp.same_in_put_fresh(+L0: List<&2, U32>, +x: Hp.Cx, +m: Cr.Cir.Cells, +o: U32, +cell: Cr.Cir.Cell,
  +hlt: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hfi: {U32.is_le(Hp.Cx.fi(x), o) == True{} : Bool},
  +hfresh: {K.Mem(L0, o) == False{} : Bool}) ->
  cp.SameIn(L0, x, m, Cr.Cir.Cells.set(m, o, cell)):
  +up = cp.upto(U32.to_nat(Hp.Cx.im(x)))
  +hgt = N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(o),
    Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), hlt), Z.le.of(Hp.Cx.fi(x), o, hfi))
  +hnm = {(%Equal.sym(Bool, K.Mem(List.append(&2, U32, L0, up), o), Bool.or(K.Mem(L0, o), K.Mem(up, o)), HpC.cnt.mem.append(L0, up, o)) :
    {_ == False{} : Bool}; K.bool.or_f(K.Mem(L0, o), K.Mem(up, o), hfresh, cp.upto_not_mem(U32.to_nat(Hp.Cx.im(x)), o, hgt))) :
    {K.Mem(cp.in_cells(L0, x), o) == False{} : Bool}}
  Hp.agree.put(cp.in_cells(L0, x), m, o, cell, hnm)

def cp.same_in_store_fresh(+L0: List<&2, U32>, +x: Hp.Cx, +m: Cr.Cir.Cells, +o: U32, +k: Nat, +v: U32,
  +hlt: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hfi: {U32.is_le(Hp.Cx.fi(x), o) == True{} : Bool},
  +hfresh: {K.Mem(L0, o) == False{} : Bool}) ->
  cp.SameIn(L0, x, m, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))):
  cp.same_in_put_fresh(L0, x, m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v), hlt, hfi, hfresh)

def cp.in_to_mem_or_im(+x: Hp.Cx, +st0: Cr.Cir.State, +L0: List<&2, U32>, +z: U32,
  +hin: {Hp.V.in(x, st0, L0, z) == True{} : Bool}) -> {K.Mem(L0, z) || U32.is_le(z, Hp.Cx.im(x)) == True{} : Bool}:
  cp.or_elim(K.Mem(L0, z), Hp.V.img(x, Lg.St.cells(st0), z), {K.Mem(L0, z) || U32.is_le(z, Hp.Cx.im(x)) == True{} : Bool}, hin,
    hm => K.bool.or_l(K.Mem(L0, z), U32.is_le(z, Hp.Cx.im(x)), hm),
    himg => (
      +h1 = K.bool.and_l(Bool.not(U32.is_zero(z)) && U32.is_le(z, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st0), z, Mc.F.static()), himg)
      +h2 = K.bool.and_r(Bool.not(U32.is_zero(z)), U32.is_le(z, Hp.Cx.im(x)), h1)
      K.bool.or_r(K.Mem(L0, z), U32.is_le(z, Hp.Cx.im(x)), h2)))

def cp.agree_of_same_in_sub(cs: List<&2, U32>, +L0: List<&2, U32>, +x: Hp.Cx, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells,
  +hsub: {HpC.cnt.sub(cs, L0) == True{} : Bool}, +hs: cp.SameIn(L0, x, m0, m)) ->
  {Hp.Agree(cs, m0, m) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+z, +rest}:
      +hm = K.bool.and_l(K.Mem(L0, z), HpC.cnt.sub(rest, L0), hsub)
      +hr = K.bool.and_r(K.Mem(L0, z), HpC.cnt.sub(rest, L0), hsub)
      +hs1 = cp.same_in_at(L0, x, m0, m, hs, z, K.bool.or_l(K.Mem(L0, z), U32.is_le(z, Hp.Cx.im(x)), hm))
      K.bool.and_i(Hp.V.same(m0, m, z), Hp.Agree(rest, m0, m), hs1, cp.agree_of_same_in_sub(rest, L0, x, m0, m, hr, hs))

def cp.agree_L0_of_same_in(+L0: List<&2, U32>, +x: Hp.Cx, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells,
  +hs: cp.SameIn(L0, x, m0, m)) -> {Hp.Agree(L0, m0, m) == True{} : Bool}:
  cp.agree_of_same_in_sub(L0, L0, x, m0, m, HpC.cnt.sub.refl(L0), hs)

def cp.agree_of_same_in(cs: List<&2, U32>, +L0: List<&2, U32>, +x: Hp.Cx, +st0: Cr.Cir.State, +m: Cr.Cir.Cells,
  +hall: {Hp.V.all.in(cs, x, st0, L0) == True{} : Bool}, +hs: cp.SameIn(L0, x, Lg.St.cells(st0), m)) ->
  {Hp.Agree(cs, Lg.St.cells(st0), m) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+z, +rest}:
      +h1 = K.bool.and_l(Hp.V.in(x, st0, L0, z), Hp.V.all.in(rest, x, st0, L0), hall)
      +h2 = K.bool.and_r(Hp.V.in(x, st0, L0, z), Hp.V.all.in(rest, x, st0, L0), hall)
      K.bool.and_i(Hp.V.same(Lg.St.cells(st0), m, z), Hp.Agree(rest, Lg.St.cells(st0), m),
        cp.same_in_at(L0, x, Lg.St.cells(st0), m, hs, z, cp.in_to_mem_or_im(x, st0, L0, z, h1)),
        cp.agree_of_same_in(rest, L0, x, st0, m, h2, hs))

def cp.vimg_of_same_in(+L0: List<&2, U32>, +x: Hp.Cx, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +c: U32,
  +hs: cp.SameIn(L0, x, m0, m), +himg: {Hp.V.img(x, m0, c) == True{} : Bool}) ->
  {Hp.V.img(x, m, c) == True{} : Bool}:
  +h1 = K.bool.and_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(m0, c, Mc.F.static()), himg)
  +hfl = K.bool.and_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(m0, c, Mc.F.static()), himg)
  +hle = K.bool.and_r(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), h1)
  +ef0 = HpV.agree.same.f0(m0, m, c, cp.same_in_at(L0, x, m0, m, hs, c, K.bool.or_r(K.Mem(L0, c), U32.is_le(c, Hp.Cx.im(x)), hle)))
  +hfl2 = {(%Equal.sym(U32, Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c), ef0) : {U32.is_ne(U32.and(_, Mc.F.static()), 0) == True{} : Bool}; hfl) :
    {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool}}
  K.bool.and_i(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(m, c, Mc.F.static()), h1, hfl2)

def cp.sub_mem(xs: List<&2, U32>, +ys: List<&2, U32>, +z: U32,
  +hsub: {HpC.cnt.sub(xs, ys) == True{} : Bool}, +hm: {K.Mem(xs, z) == True{} : Bool}) ->
  {K.Mem(ys, z) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({K.Mem(ys, z) == True{} : Bool}, hm)
    case Con{+x, +rest}:
      +h1 = K.bool.and_l(K.Mem(ys, x), HpC.cnt.sub(rest, ys), hsub)
      +h2 = K.bool.and_r(K.Mem(ys, x), HpC.cnt.sub(rest, ys), hsub)
      cp.or_elim(U32.is_eq(x, z), K.Mem(rest, z), {K.Mem(ys, z) == True{} : Bool}, hm,
        heq => (%cp.u32_is_eq_ok(x, z, heq) : {K.Mem(ys, _) == True{} : Bool}; h1),
        hr => cp.sub_mem(rest, ys, z, h2, hr))

def cp.vin_mono(+L0: List<&2, U32>, +L2: List<&2, U32>, +x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State, +c: U32,
  +hsub: {HpC.cnt.sub(L0, L2) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), Lg.St.cells(st)),
  +hin: {Hp.V.in(x, st0, L0, c) == True{} : Bool}) -> {Hp.V.in(x, st, L2, c) == True{} : Bool}:
  cp.or_elim(K.Mem(L0, c), Hp.V.img(x, Lg.St.cells(st0), c), {Hp.V.in(x, st, L2, c) == True{} : Bool}, hin,
    hm => K.bool.or_l(K.Mem(L2, c), Hp.V.img(x, Lg.St.cells(st), c), cp.sub_mem(L0, L2, c, hsub, hm)),
    himg => K.bool.or_r(K.Mem(L2, c), Hp.V.img(x, Lg.St.cells(st), c), cp.vimg_of_same_in(L0, x, Lg.St.cells(st0), Lg.St.cells(st), c, hs, himg)))

def cp.all_in_mono(cs: List<&2, U32>, +L0: List<&2, U32>, +L2: List<&2, U32>, +x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State,
  +hsub: {HpC.cnt.sub(L0, L2) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), Lg.St.cells(st)),
  +hall: {Hp.V.all.in(cs, x, st0, L0) == True{} : Bool}) -> {Hp.V.all.in(cs, x, st, L2) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +h1 = K.bool.and_l(Hp.V.in(x, st0, L0, c), Hp.V.all.in(rest, x, st0, L0), hall)
      +h2 = K.bool.and_r(Hp.V.in(x, st0, L0, c), Hp.V.all.in(rest, x, st0, L0), hall)
      K.bool.and_i(Hp.V.in(x, st, L2, c), Hp.V.all.in(rest, x, st, L2),
        cp.vin_mono(L0, L2, x, st0, st, c, hsub, hs, h1),
        cp.all_in_mono(rest, L0, L2, x, st0, st, hsub, hs, h2))

def cp.vmask_of_f0(+m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +ef0: {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m1, c) : U32}) ->
  {Hp.V.mask(m2, c) == Hp.V.mask(m1, c) : U32}:
  Equal.cong(U32, U32, z => Bool.pick(U32, U32.is_ne(U32.and(z, Mc.F.build()), 0),
    U32.and(Hs.Tbl.mask(U32.and(z, 63)), U32.not(U32.shrn(U32.and(z, 24576), 13n))),
    Hs.Tbl.mask(U32.and(z, 63))), Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c), ef0)

def cp.vcells_frame(g: Nat, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {Hp.Agree(Hp.V.cells(g, m, c), m, m2) == True{} : Bool}) ->
  {Hp.V.cells(g, m2, c) == Hp.V.cells(g, m, c) : List<&2, U32>}:
  match g:
    case 0n:
      {==}
    case 1n++f:
      +mk = Hp.V.mask(m, c)
      +c2 = Hp.Fd(2n, m, c)
      +c3 = Hp.Fd(3n, m, c)
      +xs2 = Hp.V.cells(f, m, c2)
      +xs3 = Hp.V.cells(f, m, c3)
      +hs = K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(Hp.V.app(U32.and(mk, 1), xs2, Hp.V.app(U32.and(mk, 2), xs3, [])), m, m2), ha)
      +hr = K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(Hp.V.app(U32.and(mk, 1), xs2, Hp.V.app(U32.and(mk, 2), xs3, [])), m, m2), ha)
      +ef0 = HpV.agree.same.f0(m, m2, c, hs)
      +ef2 = HpV.agree.same.f2(m, m2, c, hs)
      +ef3 = HpV.agree.same.f3(m, m2, c, hs)
      +emk = cp.vmask_of_f0(m, m2, c, ef0)
      +hrest3 = HpV.agree.app.r(U32.and(mk, 1), xs2, Hp.V.app(U32.and(mk, 2), xs3, []), m, m2, hr)
      +e3 = K.bool.case(U32.is_zero(U32.and(mk, 2)),
        {Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, c3), []) == Hp.V.app(U32.and(mk, 2), xs3, []) : List<&2, U32>},
        hz => (
          %Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), True{}, hz) :
            {Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(f, m2, c3), [])) == Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, xs3, [])) : List<&2, U32>}
          {==}),
        hnz => (
          +ha3 = HpV.agree.app.l(U32.and(mk, 2), xs3, [], m, m2, hnz, hrest3)
          +ih3 = cp.vcells_frame(f, m, m2, c3, ha3)
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(mk, 2), z, []), Hp.V.cells(f, m2, c3), xs3, ih3)))
      +e2 = K.bool.case(U32.is_zero(U32.and(mk, 1)),
        {Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, c2), Hp.V.app(U32.and(mk, 2), xs3, [])) ==
         Hp.V.app(U32.and(mk, 1), xs2, Hp.V.app(U32.and(mk, 2), xs3, [])) : List<&2, U32>},
        hz => (
          %Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), True{}, hz) :
            {Bool.pick(List<&2, U32>, _, Hp.V.app(U32.and(mk, 2), xs3, []), List.append(&2, U32, Hp.V.cells(f, m2, c2), Hp.V.app(U32.and(mk, 2), xs3, []))) ==
             Bool.pick(List<&2, U32>, _, Hp.V.app(U32.and(mk, 2), xs3, []), List.append(&2, U32, xs2, Hp.V.app(U32.and(mk, 2), xs3, []))) : List<&2, U32>}
          {==}),
        hnz => (
          +ha2 = HpV.agree.app.l(U32.and(mk, 1), xs2, Hp.V.app(U32.and(mk, 2), xs3, []), m, m2, hnz, hr)
          +ih2 = cp.vcells_frame(f, m, m2, c2, ha2)
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(mk, 1), z, Hp.V.app(U32.and(mk, 2), xs3, [])), Hp.V.cells(f, m2, c2), xs2, ih2)))
      %Equal.sym(U32, Hp.V.mask(m2, c), mk, emk) :
        {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m2, c)), Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)), []))} ==
         Con{c, Hp.V.app(U32.and(mk, 1), xs2, Hp.V.app(U32.and(mk, 2), xs3, []))} : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(2n, m2, c), c2, ef2) :
        {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, _), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)), []))} ==
         Con{c, Hp.V.app(U32.and(mk, 1), xs2, Hp.V.app(U32.and(mk, 2), xs3, []))} : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(3n, m2, c), c3, ef3) :
        {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, c2), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, _), []))} ==
         Con{c, Hp.V.app(U32.and(mk, 1), xs2, Hp.V.app(U32.and(mk, 2), xs3, []))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, c2), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, c3), [])),
        Hp.V.app(U32.and(mk, 1), xs2, Hp.V.app(U32.and(mk, 2), xs3, [])),
        Equal.trans(List<&2, U32>,
          Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, c2), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, c3), [])),
          Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, c2), Hp.V.app(U32.and(mk, 2), xs3, [])),
          Hp.V.app(U32.and(mk, 1), xs2, Hp.V.app(U32.and(mk, 2), xs3, [])),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, c2), z),
            Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, c3), []), Hp.V.app(U32.and(mk, 2), xs3, []), e3),
          e2))

def cp.vmask_not_build(+m: Cr.Cir.Cells, +c: U32, +hnb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}) ->
  {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}:
  %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hnb) :
    {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}
  {==}

def cp.vtm_not_build(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}:
  +hc = Hp.view.chk(g, x, m, c, d, t, e)
  +h1 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)),
    K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)),
      Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}),
      K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) && (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})),
        Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value()),
        K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) && (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())),
          Hp.V.q.ok(Hp.Qn(m, c), t),
          K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) && (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t),
            Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t),
            K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) && (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) && Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t),
              Hp.V.fv.ok(m, c),
              K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) && (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) && Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) && Hp.V.fv.ok(m, c),
                Hp.V.st.ok(m, c), hc)))))))
  K.bool.not_t(Hp.Fl(m, c, Mc.F.build()), h1)

def cp.vaux_chk_not_build(+m: Cr.Cir.Cells, +p: U32, +tg: U32,
  +h: {Hp.V.aux.chk(m, p, tg) == True{} : Bool}) ->
  Pair({Hp.Tg(m, p) == tg : U32}, {Hp.Fl(m, p, Mc.F.build()) == False{} : Bool}):
  +h3 = K.bool.and_l(Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), tg) && Bool.not(Hp.Fl(m, p, Mc.F.build())),
    Hp.V.fv.ok(m, p),
    K.bool.and_l(Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), tg) && Bool.not(Hp.Fl(m, p, Mc.F.build())) && Hp.V.fv.ok(m, p),
      Hp.V.st.ok(m, p), h))
  +hnb = K.bool.not_t(Hp.Fl(m, p, Mc.F.build()), K.bool.and_r(Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), tg), Bool.not(Hp.Fl(m, p, Mc.F.build())), h3))
  +htg = cp.u32_is_eq_ok(Hp.Tg(m, p), tg, K.bool.and_r(Bool.not(U32.is_zero(p)), U32.is_eq(Hp.Tg(m, p), tg),
    K.bool.and_l(Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), tg), Bool.not(Hp.Fl(m, p, Mc.F.build())), h3)))
  (htg, hnb)

def cp.vaux_tag_mask(+t: Bk.Term) -> {Hs.Tbl.mask(Hp.V.aux.tag(t)) == 3 : U32}:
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

def cp.vcells_more_kid(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: Nat, +t: Bk.Term,
  +e: {Hp.V.tm(1n+g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), Hp.V.bit(k))) == False{} : Bool},
  +hncon: {U32.is_eq(Hp.Tg(m, c), Mc.T.con()) == False{} : Bool},
  +hnaux: {Nat.is_eq(k, 3n) && Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool}) ->
  &u:Bk.Term -> {Hp.V.tm(g, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == Some{u} : Maybe<&2, Bk.Term>}:
  +etg = Equal.trans(U32, Hp.Tg(m, c), Hp.V.tag.of(Hp.Tg(m, c)), Hp.V.tag(t),
    Equal.sym(U32, Hp.V.tag.of(Hp.Tg(m, c)), Hp.Tg(m, c), HpV.view.tag_of.non_compact(Hp.Tg(m, c), Hp.V.bit(k), hk, hncon)),
    Hp.view.tag(1n+g, x, m, c, d, t, e))
  +hk_t = {(%etg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), Hp.V.bit(k))) == False{} : Bool}; hk) :
    {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), Hp.V.bit(k))) == False{} : Bool}}
  +hna_t = K.bool.not_f(Nat.is_eq(k, 3n) && Hp.V.has_aux(Hp.V.tag(t)),
    (%etg : {Nat.is_eq(k, 3n) && Hp.V.has_aux(_) == False{} : Bool}; hnaux))
  +ekid = Hp.view.kid(g, x, m, c, d, k, t, e, hk,
    K.bool.and_i(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), Bool.not(Nat.is_eq(k, 3n) && Hp.V.has_aux(Hp.Tg(m, c))),
      K.bool.not_f(U32.is_eq(Hp.Tg(m, c), Mc.T.con()), hncon), K.bool.not_f(Nat.is_eq(k, 3n) && Hp.V.has_aux(Hp.Tg(m, c)), hnaux)))
  cp.some_use(Hp.V.kid(t, k),
    &u:Bk.Term -> {Hp.V.tm(g, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == Some{u} : Maybe<&2, Bk.Term>},
    HpV.view.kid.some(k, t, hk_t, hna_t),
    u => eu => (u, Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))), Hp.V.kid(t, k), Some{u}, ekid, eu)))

def cp.vcells_more_kid_use(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: Nat, +t: Bk.Term, -G: Type,
  p: &u:Bk.Term -> {Hp.V.tm(g, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == Some{u} : Maybe<&2, Bk.Term>},
  q: @+u: Bk.Term -> @+eu: {Hp.V.tm(g, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == Some{u} : Maybe<&2, Bk.Term>} -> G) -> G:
  match p:
    case Tuple{u, eu}:
      q(u, eu)

def cp.vcells_more_con_use(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, -G: Type,
  p: &h:Bk.Term -> &tl:Bk.Term -> Pair({t == Hp.V.con(h, tl) : Bk.Term}, Pair({Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), d) == Some{h} : Maybe<&2, Bk.Term>}, {Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), d) == Some{tl} : Maybe<&2, Bk.Term>})),
  q: @+h: Bk.Term -> @+tl: Bk.Term -> @+eh: {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), d) == Some{h} : Maybe<&2, Bk.Term>} -> @+etl: {Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), d) == Some{tl} : Maybe<&2, Bk.Term>} -> G) -> G:
  match p:
    case Tuple{h, Tuple{tl, Tuple{_, Tuple{eh, etl}}}}:
      q(h, tl, eh, etl)

def cp.vcells_more_aux_use(+t: Bk.Term, -G: Type,
  p: &a:Bk.Term -> &b:Bk.Term -> Pair({Hp.V.aux.a(t) == Some{a} : Maybe<&2, Bk.Term>}, {Hp.V.aux.b(t) == Some{b} : Maybe<&2, Bk.Term>}),
  q: @+a: Bk.Term -> @+b: Bk.Term -> @+ea: {Hp.V.aux.a(t) == Some{a} : Maybe<&2, Bk.Term>} -> @+eb: {Hp.V.aux.b(t) == Some{b} : Maybe<&2, Bk.Term>} -> G) -> G:
  match p:
    case Tuple{a, Tuple{b, Tuple{ea, eb}}}:
      q(a, b, ea, eb)

def cp.vcells_more(+g: Nat, +h: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.cells(Nat.add(g, h), m, c) == Hp.V.cells(g, m, c) : List<&2, U32>}:
  match g:
    case 0n:
      cp.none_ne_some(Bk.Term, {Hp.V.cells(Nat.add(0n, h), m, c) == Hp.V.cells(0n, m, c) : List<&2, U32>}, t, e)
    case 1n:
      +hnb = cp.vtm_not_build(1n, x, m, c, d, t, e)
      +emk = cp.vmask_not_build(m, c, hnb)
      +hz1 = K.bool.case(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)), {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == True{} : Bool},
        ht => ht,
        hf => K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()), {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == True{} : Bool},
          hcon => cp.vcells_more_con_use(0n, x, m, c, d, t, {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == True{} : Bool},
            Hp.view.con(0n, x, m, c, d, t, e, cp.u32_is_eq_ok(Hp.Tg(m, c), Mc.T.con(), hcon)),
            h0 => _ => eh => _ => cp.none_ne_some(Bk.Term, {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == True{} : Bool}, h0, eh)),
          hncon => cp.vcells_more_kid_use(0n, x, m, c, d, 2n, t, {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == True{} : Bool},
            cp.vcells_more_kid(0n, x, m, c, d, 2n, t, e, hf, hncon, {==}),
            u => eu => cp.none_ne_some(Bk.Term, {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == True{} : Bool}, u, eu))))
      +hz2 = K.bool.case(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)), {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == True{} : Bool},
        ht => ht,
        hf => K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()), {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == True{} : Bool},
          hcon => cp.vcells_more_con_use(0n, x, m, c, d, t, {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == True{} : Bool},
            Hp.view.con(0n, x, m, c, d, t, e, cp.u32_is_eq_ok(Hp.Tg(m, c), Mc.T.con(), hcon)),
            h0 => _ => eh => _ => cp.none_ne_some(Bk.Term, {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == True{} : Bool}, h0, eh)),
          hncon => K.bool.case(Hp.V.has_aux(Hp.Tg(m, c)), {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == True{} : Bool},
            haux => Empty.absurd({U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == True{} : Bool}, Hp.view.aux_deep(x, m, c, d, t, e, haux)),
            hnaux => cp.vcells_more_kid_use(0n, x, m, c, d, 3n, t, {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == True{} : Bool},
              cp.vcells_more_kid(0n, x, m, c, d, 3n, t, e, hf, hncon, hnaux),
              u => eu => cp.none_ne_some(Bk.Term, {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == True{} : Bool}, u, eu)))))
      %Equal.sym(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), emk) :
        {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(h, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(_, 2), Hp.V.cells(h, m, Hp.Fd(3n, m, c)), []))} ==
         Con{c, Hp.V.app(U32.and(_, 1), [], Hp.V.app(U32.and(_, 2), [], []))} : List<&2, U32>}
      %Equal.sym(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)), True{}, hz1) :
        {Con{c, Bool.pick(List<&2, U32>, _, Hp.V.app(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2), Hp.V.cells(h, m, Hp.Fd(3n, m, c)), []), List.append(&2, U32, Hp.V.cells(h, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2), Hp.V.cells(h, m, Hp.Fd(3n, m, c)), [])))} ==
         Con{c, Bool.pick(List<&2, U32>, _, Hp.V.app(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2), [], []), List.append(&2, U32, [], Hp.V.app(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2), [], [])))} : List<&2, U32>}
      %Equal.sym(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)), True{}, hz2) :
        {Con{c, Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(h, m, Hp.Fd(3n, m, c)), []))} ==
         Con{c, Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, [], []))} : List<&2, U32>}
      {==}
    case 2n++f2:
      +hnb = cp.vtm_not_build(2n+f2, x, m, c, d, t, e)
      +emk = cp.vmask_not_build(m, c, hnb)
      +mk = Hs.Tbl.mask(Hp.Tg(m, c))
      +e2 = K.bool.case(U32.is_zero(U32.and(mk, 1)),
        {Hp.V.app(U32.and(mk, 1), Hp.V.cells(Nat.add(1n+f2, h), m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)), [])) ==
         Hp.V.app(U32.and(mk, 1), Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)), [])) : List<&2, U32>},
        hz => (
          %Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), True{}, hz) :
            {Bool.pick(List<&2, U32>, _, Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)), []), List.append(&2, U32, Hp.V.cells(Nat.add(1n+f2, h), m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)), []))) ==
             Bool.pick(List<&2, U32>, _, Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)), []), List.append(&2, U32, Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)), []))) : List<&2, U32>}
          {==}),
        hnz => (
          +ec2 = K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()),
            {Hp.V.cells(Nat.add(1n+f2, h), m, Hp.Fd(2n, m, c)) == Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, c)) : List<&2, U32>},
            hcon => cp.vcells_more_con_use(1n+f2, x, m, c, d, t,
              {Hp.V.cells(Nat.add(1n+f2, h), m, Hp.Fd(2n, m, c)) == Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, c)) : List<&2, U32>},
              Hp.view.con(1n+f2, x, m, c, d, t, e, cp.u32_is_eq_ok(Hp.Tg(m, c), Mc.T.con(), hcon)),
              h0 => _ => eh => _ => cp.vcells_more(1n+f2, h, x, m, Hp.Fd(2n, m, c), d, h0, eh)),
            hncon => cp.vcells_more_kid_use(1n+f2, x, m, c, d, 2n, t,
              {Hp.V.cells(Nat.add(1n+f2, h), m, Hp.Fd(2n, m, c)) == Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, c)) : List<&2, U32>},
              cp.vcells_more_kid(1n+f2, x, m, c, d, 2n, t, e, hnz, hncon, {==}),
              u => eu => cp.vcells_more(1n+f2, h, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), u, eu)))
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(mk, 1), z, Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)), [])),
            Hp.V.cells(Nat.add(1n+f2, h), m, Hp.Fd(2n, m, c)), Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, c)), ec2)))
      +e3 = K.bool.case(U32.is_zero(U32.and(mk, 2)),
        {Hp.V.app(U32.and(mk, 2), Hp.V.cells(Nat.add(1n+f2, h), m, Hp.Fd(3n, m, c)), []) ==
         Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)), []) : List<&2, U32>},
        hz => (
          %Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), True{}, hz) :
            {Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(Nat.add(1n+f2, h), m, Hp.Fd(3n, m, c)), [])) ==
             Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)), [])) : List<&2, U32>}
          {==}),
        hnz => (
          +ec3 = K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()),
            {Hp.V.cells(Nat.add(1n+f2, h), m, Hp.Fd(3n, m, c)) == Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)) : List<&2, U32>},
            hcon => cp.vcells_more_con_use(1n+f2, x, m, c, d, t,
              {Hp.V.cells(Nat.add(1n+f2, h), m, Hp.Fd(3n, m, c)) == Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)) : List<&2, U32>},
              Hp.view.con(1n+f2, x, m, c, d, t, e, cp.u32_is_eq_ok(Hp.Tg(m, c), Mc.T.con(), hcon)),
              _ => tl0 => _ => etl => cp.vcells_more(1n+f2, h, x, m, Hp.Fd(3n, m, c), d, tl0, etl)),
            hncon => K.bool.case(Hp.V.has_aux(Hp.Tg(m, c)),
              {Hp.V.cells(Nat.add(1n+f2, h), m, Hp.Fd(3n, m, c)) == Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)) : List<&2, U32>},
              haux => (
                +p = Hp.Fd(3n, m, c)
                +etg = Equal.trans(U32, Hp.Tg(m, c), Hp.V.tag.of(Hp.Tg(m, c)), Hp.V.tag(t),
                  Equal.sym(U32, Hp.V.tag.of(Hp.Tg(m, c)), Hp.Tg(m, c), HpV.view.tag_of.non_compact(Hp.Tg(m, c), 2, hnz, hncon)),
                  Hp.view.tag(2n+f2, x, m, c, d, t, e))
                +haux_t = {(%etg : {Hp.V.has_aux(_) == True{} : Bool}; haux) : {Hp.V.has_aux(Hp.V.tag(t)) == True{} : Bool}}
                cp.triple_use({Hp.V.aux.chk(m, Hp.Fd(3n, m, c), Hp.V.aux.tag(t)) == True{} : Bool},
                  {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.aux.a(t) : Maybe<&2, Bk.Term>},
                  {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Hp.V.aux.b(t) : Maybe<&2, Bk.Term>},
                  {Hp.V.cells(Nat.add(1n+f2, h), m, Hp.Fd(3n, m, c)) == Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)) : List<&2, U32>},
                  Hp.view.aux(f2, x, m, c, d, t, e, haux),
                  hachk => ea0 => eb0 =>
                    cp.pair_use({Hp.Tg(m, Hp.Fd(3n, m, c)) == Hp.V.aux.tag(t) : U32}, {Hp.Fl(m, Hp.Fd(3n, m, c), Mc.F.build()) == False{} : Bool},
                      {Hp.V.cells(Nat.add(1n+f2, h), m, Hp.Fd(3n, m, c)) == Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)) : List<&2, U32>},
                      cp.vaux_chk_not_build(m, p, Hp.V.aux.tag(t), hachk),
                      ep_tg => ep_nb => (
                        +ep_mk = Equal.trans(U32, Hp.V.mask(m, p), Hs.Tbl.mask(Hp.Tg(m, p)), 3,
                          cp.vmask_not_build(m, p, ep_nb),
                          Equal.trans(U32, Hs.Tbl.mask(Hp.Tg(m, p)), Hs.Tbl.mask(Hp.V.aux.tag(t)), 3,
                            Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, p), Hp.V.aux.tag(t), ep_tg), cp.vaux_tag_mask(t)))
                        cp.vcells_more_aux_use(t,
                          {Hp.V.cells(Nat.add(1n+f2, h), m, p) == Hp.V.cells(1n+f2, m, p) : List<&2, U32>},
                          HpV.view.aux.some(t, haux_t),
                          a => b => ea => eb => (
                            +iha = cp.vcells_more(f2, h, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n)), a,
                              Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))), Hp.V.aux.a(t), Some{a}, ea0, ea))
                            +ihb = cp.vcells_more(f2, h, x, m, Hp.Fd(3n, m, p), d, b,
                              Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d), Hp.V.aux.b(t), Some{b}, eb0, eb))
                            %Equal.sym(U32, Hp.V.mask(m, p), 3, ep_mk) :
                              {Con{p, Hp.V.app(U32.and(_, 1), Hp.V.cells(Nat.add(f2, h), m, Hp.Fd(2n, m, p)), Hp.V.app(U32.and(_, 2), Hp.V.cells(Nat.add(f2, h), m, Hp.Fd(3n, m, p)), []))} ==
                               Con{p, Hp.V.app(U32.and(_, 1), Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), Hp.V.app(U32.and(_, 2), Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), []))} : List<&2, U32>}
                            Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{p, z},
                              List.append(&2, U32, Hp.V.cells(Nat.add(f2, h), m, Hp.Fd(2n, m, p)), List.append(&2, U32, Hp.V.cells(Nat.add(f2, h), m, Hp.Fd(3n, m, p)), [])),
                              List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), [])),
                              Equal.trans(List<&2, U32>,
                                List.append(&2, U32, Hp.V.cells(Nat.add(f2, h), m, Hp.Fd(2n, m, p)), List.append(&2, U32, Hp.V.cells(Nat.add(f2, h), m, Hp.Fd(3n, m, p)), [])),
                                List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), List.append(&2, U32, Hp.V.cells(Nat.add(f2, h), m, Hp.Fd(3n, m, p)), [])),
                                List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), [])),
                                Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, List.append(&2, U32, Hp.V.cells(Nat.add(f2, h), m, Hp.Fd(3n, m, p)), [])),
                                  Hp.V.cells(Nat.add(f2, h), m, Hp.Fd(2n, m, p)), Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), iha),
                                Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), List.append(&2, U32, z, [])),
                                  Hp.V.cells(Nat.add(f2, h), m, Hp.Fd(3n, m, p)), Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), ihb))))))))),
              hnaux => cp.vcells_more_kid_use(1n+f2, x, m, c, d, 3n, t,
                {Hp.V.cells(Nat.add(1n+f2, h), m, Hp.Fd(3n, m, c)) == Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)) : List<&2, U32>},
                cp.vcells_more_kid(1n+f2, x, m, c, d, 3n, t, e, hnz, hncon, hnaux),
                u => eu => cp.vcells_more(1n+f2, h, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), u, eu))))
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(mk, 2), z, []),
            Hp.V.cells(Nat.add(1n+f2, h), m, Hp.Fd(3n, m, c)), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)), ec3)))
      %Equal.sym(U32, Hp.V.mask(m, c), mk, emk) :
        {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(Nat.add(1n+f2, h), m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(_, 2), Hp.V.cells(Nat.add(1n+f2, h), m, Hp.Fd(3n, m, c)), []))} ==
         Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(_, 2), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)), []))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.V.app(U32.and(mk, 1), Hp.V.cells(Nat.add(1n+f2, h), m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(Nat.add(1n+f2, h), m, Hp.Fd(3n, m, c)), [])),
        Hp.V.app(U32.and(mk, 1), Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)), [])),
        Equal.trans(List<&2, U32>,
          Hp.V.app(U32.and(mk, 1), Hp.V.cells(Nat.add(1n+f2, h), m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(Nat.add(1n+f2, h), m, Hp.Fd(3n, m, c)), [])),
          Hp.V.app(U32.and(mk, 1), Hp.V.cells(Nat.add(1n+f2, h), m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)), [])),
          Hp.V.app(U32.and(mk, 1), Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)), [])),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(mk, 1), Hp.V.cells(Nat.add(1n+f2, h), m, Hp.Fd(2n, m, c)), z),
            Hp.V.app(U32.and(mk, 2), Hp.V.cells(Nat.add(1n+f2, h), m, Hp.Fd(3n, m, c)), []),
            Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)), []), e3),
          e2))

def cp.vis_inv(r: Maybe<&2, Bk.Term>, +t: Bk.Term, -G: Type,
  +h: {Hp.V.is(r, t) == True{} : Bool},
  q: @+u: Bk.Term -> @+er: {r == Some{u} : Maybe<&2, Bk.Term>} -> @+eu: {u == t : Bk.Term} -> G) -> G:
  match r:
    case None{}:
      K.bool.ff(G, h)
    case Some{+u}:
      q(u, {==}, C.term.is_eq_ok(u, t, h))

def cp.held_at_mono(+x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State, +L0: List<&2, U32>, +c: U32, +d: Nat, +t: Bk.Term,
  +hnx: {U32.is_le(Lg.St.next(st0), Lg.St.next(st)) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), Lg.St.cells(st)),
  +hin: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c), x, st0, L0) == True{} : Bool},
  +hh: {Hp.V.held.at(x, st0, c, d, t) == True{} : Bool}) ->
  Pair({Hp.V.held.at(x, st, c, d, t) == True{} : Bool},
       {Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c) == Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c) : List<&2, U32>}):
  +g0 = U32.to_nat(Lg.St.next(st0))
  +g1 = U32.to_nat(Lg.St.next(st))
  +m0 = Lg.St.cells(st0)
  +m1 = Lg.St.cells(st)
  +his = K.bool.and_l(Hp.V.is(Hp.V.at(x, st0, c, d), t), Hp.V.rc(g0, m0, c, d), hh)
  +hrc = K.bool.and_r(Hp.V.is(Hp.V.at(x, st0, c, d), t), Hp.V.rc(g0, m0, c, d), hh)
  +hagr = cp.agree_of_same_in(Hp.V.cells(g0, m0, c), L0, x, st0, m1, hin, hs)
  +ediff = cp.nat_sub_add(g0, g1, Z.le.of(Lg.St.next(st0), Lg.St.next(st), hnx))
  +df = Nat.sub(g1, g0)
  cp.vis_inv(Hp.V.tm(g0, x, m0, c, d), t,
    Pair({Hp.V.held.at(x, st, c, d, t) == True{} : Bool}, {Hp.V.cells(g1, m1, c) == Hp.V.cells(g0, m0, c) : List<&2, U32>}), his,
    u => er => eu => (
      +etm0 = {(%eu : {Hp.V.tm(g0, x, m0, c, d) == Some{_} : Maybe<&2, Bk.Term>}; er) : {Hp.V.tm(g0, x, m0, c, d) == Some{t} : Maybe<&2, Bk.Term>}}
      +etm1 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g0, x, m1, c, d), Hp.V.tm(g0, x, m0, c, d), Some{t},
        Hp.view.frame(g0, x, m0, m1, c, d, hagr), etm0)
      +etm2 = {(%ediff : {Hp.V.tm(_, x, m1, c, d) == Some{t} : Maybe<&2, Bk.Term>}; Hp.view.more(g0, df, x, m1, c, d, t, etm1)) :
        {Hp.V.tm(g1, x, m1, c, d) == Some{t} : Maybe<&2, Bk.Term>}}
      +his2 = {(%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g1, x, m1, c, d), Some{t}, etm2) : {Hp.V.is(_, t) == True{} : Bool}; C.term.is_eq_refl(t)) :
        {Hp.V.is(Hp.V.at(x, st, c, d), t) == True{} : Bool}}
      +hrc1 = Equal.trans(Bool, Hp.V.rc(g0, m1, c, d), Hp.V.rc(g0, m0, c, d), True{}, Hp.view.rc_frame(g0, m0, m1, c, d, hagr), hrc)
      +hrc2 = {(%ediff : {Hp.V.rc(_, m1, c, d) == True{} : Bool}; Hp.view.rc_more(g0, df, m1, c, d, hrc1)) : {Hp.V.rc(g1, m1, c, d) == True{} : Bool}}
      +ec1 = cp.vcells_frame(g0, m0, m1, c, hagr)
      +ec2 = {(%ediff : {Hp.V.cells(_, m1, c) == Hp.V.cells(g0, m1, c) : List<&2, U32>}; cp.vcells_more(g0, df, x, m1, c, d, t, etm1)) :
        {Hp.V.cells(g1, m1, c) == Hp.V.cells(g0, m1, c) : List<&2, U32>}}
      (K.bool.and_i(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(g1, m1, c, d), his2, hrc2),
       Equal.trans(List<&2, U32>, Hp.V.cells(g1, m1, c), Hp.V.cells(g0, m1, c), Hp.V.cells(g0, m0, c), ec2, ec1))))

# The first part of cp.held_at_mono.
def cp.held_at_mono.p1(+x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State, +L0: List<&2, U32>, +c: U32, +d: Nat, +t: Bk.Term,
  +hnx: {U32.is_le(Lg.St.next(st0), Lg.St.next(st)) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), Lg.St.cells(st)),
  +hin: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c), x, st0, L0) == True{} : Bool},
  +hh: {Hp.V.held.at(x, st0, c, d, t) == True{} : Bool}) ->
  {Hp.V.held.at(x, st, c, d, t) == True{} : Bool}:
  cp.fst({Hp.V.held.at(x, st, c, d, t) == True{} : Bool}, {Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c) == Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c) : List<&2, U32>}, cp.held_at_mono(x, st0, st, L0, c, d, t, hnx, hs, hin, hh))

# The second part of cp.held_at_mono.
def cp.held_at_mono.p2(+x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State, +L0: List<&2, U32>, +c: U32, +d: Nat, +t: Bk.Term,
  +hnx: {U32.is_le(Lg.St.next(st0), Lg.St.next(st)) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), Lg.St.cells(st)),
  +hin: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c), x, st0, L0) == True{} : Bool},
  +hh: {Hp.V.held.at(x, st0, c, d, t) == True{} : Bool}) ->
  {Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c) == Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c) : List<&2, U32>}:
  cp.snd({Hp.V.held.at(x, st, c, d, t) == True{} : Bool}, {Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c) == Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c) : List<&2, U32>}, cp.held_at_mono(x, st0, st, L0, c, d, t, hnx, hs, hin, hh))

# m and m0 agree on field 1 of each cell of ns
def cp.same_f1(ns: List<&2, U32>, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells) -> Bool:
  match ns:
    case Nil{}:
      True{}
    case Con{+z, rest}:
      U32.is_eq(Hp.Fd(1n, m, z), Hp.Fd(1n, m0, z)) && cp.same_f1(rest, m0, m)

def cp.SameF1(+ns: List<&2, U32>, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells) -> Data:
  {cp.same_f1(ns, m0, m) == True{} : Bool}

# what cp.SameF1 says of one cell
def cp.same_f1_at(ns: List<&2, U32>, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +h: cp.SameF1(ns, m0, m), +z: U32,
  +hm: {K.Mem(ns, z) == True{} : Bool}) -> {Hp.Fd(1n, m, z) == Hp.Fd(1n, m0, z) : U32}:
  match ns:
    case Nil{}:
      K.bool.ff({Hp.Fd(1n, m, z) == Hp.Fd(1n, m0, z) : U32}, hm)
    case Con{+c, +rest}:
      +h1 = K.bool.and_l(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m0, c)), cp.same_f1(rest, m0, m), h)
      +h2 = K.bool.and_r(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m0, c)), cp.same_f1(rest, m0, m), h)
      cp.or_elim(U32.is_eq(c, z), K.Mem(rest, z), {Hp.Fd(1n, m, z) == Hp.Fd(1n, m0, z) : U32}, hm,
        heq => (%cp.u32_is_eq_ok(c, z, heq) : {Hp.Fd(1n, m, _) == Hp.Fd(1n, m0, _) : U32};
          cp.u32_is_eq_ok(Hp.Fd(1n, m, c), Hp.Fd(1n, m0, c), h1)),
        hr => cp.same_f1_at(rest, m0, m, h2, z, hr))

def cp.same_f1_refl(ns: List<&2, U32>, +m0: Cr.Cir.Cells) -> cp.SameF1(ns, m0, m0):
  match ns:
    case Nil{}:
      {==}
    case Con{+z, +rest}:
      K.bool.and_i(U32.is_eq(Hp.Fd(1n, m0, z), Hp.Fd(1n, m0, z)), cp.same_f1(rest, m0, m0),
        cp.u32_is_eq_refl(Hp.Fd(1n, m0, z)), cp.same_f1_refl(rest, m0))

def cp.same_f1_trans(ns: List<&2, U32>, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +s1: cp.SameF1(ns, m0, m1), +s2: cp.SameF1(ns, m1, m2)) -> cp.SameF1(ns, m0, m2):
  match ns:
    case Nil{}:
      {==}
    case Con{+z, +rest}:
      +e1 = cp.u32_is_eq_ok(Hp.Fd(1n, m1, z), Hp.Fd(1n, m0, z), K.bool.and_l(U32.is_eq(Hp.Fd(1n, m1, z), Hp.Fd(1n, m0, z)), cp.same_f1(rest, m0, m1), s1))
      +e2 = cp.u32_is_eq_ok(Hp.Fd(1n, m2, z), Hp.Fd(1n, m1, z), K.bool.and_l(U32.is_eq(Hp.Fd(1n, m2, z), Hp.Fd(1n, m1, z)), cp.same_f1(rest, m1, m2), s2))
      K.bool.and_i(U32.is_eq(Hp.Fd(1n, m2, z), Hp.Fd(1n, m0, z)), cp.same_f1(rest, m0, m2),
        cp.u32_is_eq_of(Hp.Fd(1n, m2, z), Hp.Fd(1n, m0, z), Equal.trans(U32, Hp.Fd(1n, m2, z), Hp.Fd(1n, m1, z), Hp.Fd(1n, m0, z), e2, e1)),
        cp.same_f1_trans(rest, m0, m1, m2,
          K.bool.and_r(U32.is_eq(Hp.Fd(1n, m1, z), Hp.Fd(1n, m0, z)), cp.same_f1(rest, m0, m1), s1),
          K.bool.and_r(U32.is_eq(Hp.Fd(1n, m2, z), Hp.Fd(1n, m1, z)), cp.same_f1(rest, m1, m2), s2)))

# field 1 of a cell z other than o is kept by a put to o
def cp.f1_put_ne(+m: Cr.Cir.Cells, +o: U32, +cell: Cr.Cir.Cell, +z: U32, +hne: {U32.is_eq(o, z) == False{} : Bool}) ->
  {Hp.Fd(1n, Cr.Cir.Cells.set(m, o, cell), z) == Hp.Fd(1n, m, z) : U32}:
  +ec = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, cell), z),
    Bool.pick(Cr.Cir.Cell, U32.is_eq(o, z), cell, Cr.Cir.Cells.get(m, z)), Cr.Cir.Cells.get(m, z),
    Lg.cells.get_set(m, o, cell, z),
    (%Equal.sym(Bool, U32.is_eq(o, z), False{}, hne) : {Bool.pick(Cr.Cir.Cell, _, cell, Cr.Cir.Cells.get(m, z)) == Cr.Cir.Cells.get(m, z) : Cr.Cir.Cell}; {==}))
  Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(1n, w), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, cell), z), Cr.Cir.Cells.get(m, z), ec)

def cp.same_f1_put_not_mem(ns: List<&2, U32>, +m: Cr.Cir.Cells, +o: U32, +cell: Cr.Cir.Cell,
  +hnm: {K.Mem(ns, o) == False{} : Bool}) -> cp.SameF1(ns, m, Cr.Cir.Cells.set(m, o, cell)):
  match ns:
    case Nil{}:
      {==}
    case Con{+z, +rest}:
      +hne = cp.u32_is_eq_sym_f(z, o, cp.or_fl(U32.is_eq(z, o), K.Mem(rest, o), hnm))
      K.bool.and_i(U32.is_eq(Hp.Fd(1n, Cr.Cir.Cells.set(m, o, cell), z), Hp.Fd(1n, m, z)), cp.same_f1(rest, m, Cr.Cir.Cells.set(m, o, cell)),
        cp.u32_is_eq_of(Hp.Fd(1n, Cr.Cir.Cells.set(m, o, cell), z), Hp.Fd(1n, m, z), cp.f1_put_ne(m, o, cell, z, hne)),
        cp.same_f1_put_not_mem(rest, m, o, cell, cp.or_fr(U32.is_eq(z, o), K.Mem(rest, o), hnm)))

def cp.all_tg_ge25(ns: List<&2, U32>, +m: Cr.Cir.Cells) -> Bool:
  match ns:
    case Nil{}:
      True{}
    case Con{z, rest}:
      Bool.not(U32.is_lt(Hp.Tg(m, z), 25)) && cp.all_tg_ge25(rest, m)

def cp.all_tg_ge25_mem(ns: List<&2, U32>, +m: Cr.Cir.Cells, +z: U32,
  +ha: {cp.all_tg_ge25(ns, m) == True{} : Bool}, +hm: {K.Mem(ns, z) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(m, z), 25) == False{} : Bool}:
  match ns:
    case Nil{}:
      K.bool.ff({U32.is_lt(Hp.Tg(m, z), 25) == False{} : Bool}, hm)
    case Con{+x, +rest}:
      +h1 = K.bool.not_t(U32.is_lt(Hp.Tg(m, x), 25), K.bool.and_l(Bool.not(U32.is_lt(Hp.Tg(m, x), 25)), cp.all_tg_ge25(rest, m), ha))
      +h2 = K.bool.and_r(Bool.not(U32.is_lt(Hp.Tg(m, x), 25)), cp.all_tg_ge25(rest, m), ha)
      cp.or_elim(U32.is_eq(x, z), K.Mem(rest, z), {U32.is_lt(Hp.Tg(m, z), 25) == False{} : Bool}, hm,
        heq => (%cp.u32_is_eq_ok(x, z, heq) : {U32.is_lt(Hp.Tg(m, _), 25) == False{} : Bool}; h1),
        hr => cp.all_tg_ge25_mem(rest, m, z, h2, hr))

# field 1 of a cell z of ns (in L0, its tag at least 25) is kept by a store to field 1 of a cell o of tag below 25
def cp.f1_store1_term_at(+L0: List<&2, U32>, +x: Hp.Cx, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells,
  +o: U32, +v: U32, +z: U32,
  +hs: cp.SameIn(L0, x, m0, m),
  +hmL0: {K.Mem(L0, z) == True{} : Bool},
  +hge: {U32.is_lt(Hp.Tg(m0, z), 25) == False{} : Bool},
  +hlt: {U32.is_lt(Hp.Tg(m, o), 25) == True{} : Bool}) ->
  {Hp.Fd(1n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), z) == Hp.Fd(1n, m, z) : U32}:
  +ef0 = HpV.agree.same.f0(m0, m, z, cp.same_in_at(L0, x, m0, m, hs, z, K.bool.or_l(K.Mem(L0, z), U32.is_le(z, Hp.Cx.im(x)), hmL0)))
  +hz_ge = {(%Equal.sym(U32, Hp.Fd(0n, m, z), Hp.Fd(0n, m0, z), ef0) : {U32.is_lt(U32.and(_, 63), 25) == False{} : Bool}; hge) :
    {U32.is_lt(Hp.Tg(m, z), 25) == False{} : Bool}}
  +hne = K.bool.case(U32.is_eq(o, z), {U32.is_eq(o, z) == False{} : Bool},
    heq => K.bool.tf({U32.is_eq(o, z) == False{} : Bool},
      Equal.trans(Bool, True{}, U32.is_lt(Hp.Tg(m, z), 25), False{},
        Equal.sym(Bool, U32.is_lt(Hp.Tg(m, z), 25), True{}, (%cp.u32_is_eq_ok(o, z, heq) : {U32.is_lt(Hp.Tg(m, _), 25) == True{} : Bool}; hlt)), hz_ge)),
    hf => hf)
  cp.f1_put_ne(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v), z, hne)

def cp.same_f1_store1_term(+L0: List<&2, U32>, +x: Hp.Cx, ns: List<&2, U32>, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells,
  +o: U32, +v: U32,
  +hs: cp.SameIn(L0, x, m0, m),
  +hsub: {HpC.cnt.sub(ns, L0) == True{} : Bool},
  +hge: {cp.all_tg_ge25(ns, m0) == True{} : Bool},
  +hlt: {U32.is_lt(Hp.Tg(m, o), 25) == True{} : Bool}) ->
  cp.SameF1(ns, m, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))):
  match ns:
    case Nil{}:
      {==}
    case Con{+z, +rest}:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
      +hm = K.bool.and_l(K.Mem(L0, z), HpC.cnt.sub(rest, L0), hsub)
      +hr = K.bool.and_r(K.Mem(L0, z), HpC.cnt.sub(rest, L0), hsub)
      +hg = K.bool.not_t(U32.is_lt(Hp.Tg(m0, z), 25), K.bool.and_l(Bool.not(U32.is_lt(Hp.Tg(m0, z), 25)), cp.all_tg_ge25(rest, m0), hge))
      +hgr = K.bool.and_r(Bool.not(U32.is_lt(Hp.Tg(m0, z), 25)), cp.all_tg_ge25(rest, m0), hge)
      K.bool.and_i(U32.is_eq(Hp.Fd(1n, m2, z), Hp.Fd(1n, m, z)), cp.same_f1(rest, m, m2),
        cp.u32_is_eq_of(Hp.Fd(1n, m2, z), Hp.Fd(1n, m, z), cp.f1_store1_term_at(L0, x, m0, m, o, v, z, hs, hm, hg, hlt)),
        cp.same_f1_store1_term(L0, x, rest, m0, m, o, v, hs, hr, hgr, hlt))

def cp.fk_tag_ge25(k: A.FK) -> {U32.is_lt(A.FK.tag(k), 25) == False{} : Bool}:
  match k:
    case A.FK.arg{}: {==}
    case A.FK.val{}: {==}
    case A.FK.fun{}: {==}
    case A.FK.let{}: {==}
    case A.FK.tupb{}: {==}
    case A.FK.tupa{}: {==}
    case A.FK.rwt{}: {==}
    case A.FK.minb{}: {==}
    case A.FK.mina{}: {==}

def cp.frs_nodes_info(fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hgo: {Hp.Frs.go(fs, x, st, c) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Frs.cells(fs, st, c), x, st, L) == True{} : Bool}) ->
  Pair({HpC.cnt.sub(Hp.Frs.nodes(fs, Lg.St.cells(st), c), L) == True{} : Bool},
       {cp.all_tg_ge25(Hp.Frs.nodes(fs, Lg.St.cells(st), c), Lg.St.cells(st)) == True{} : Bool}):
  match fs:
    case Nil{}:
      ({==}, {==})
    case Con{A.AF{+kind, +q, +k, +a, +b}, +rest}:
      +m = Lg.St.cells(st)
      +h1 = K.bool.and_l(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && Hp.V.frame(x, st, c, A.AF{kind, q, k, a, b}),
        Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)), hgo)
      +hrest = K.bool.and_r(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && Hp.V.frame(x, st, c, A.AF{kind, q, k, a, b}),
        Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)), hgo)
      +ho = K.bool.and_l(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        K.bool.and_l(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), Hp.V.frame(x, st, c, A.AF{kind, q, k, a, b}), h1))
      +hfr = K.bool.and_r(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), Hp.V.frame(x, st, c, A.AF{kind, q, k, a, b}), h1)
      +htg_eq = cp.u32_is_eq_ok(Hp.Tg(m, c), A.FK.tag(kind),
        K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)),
          K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)), U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)),
            K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)),
              Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k),
              K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k),
                Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a),
                K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k) && Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a),
                  Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, c), b), hfr))))))
      +hge = K.bool.not_f(U32.is_lt(Hp.Tg(m, c), 25),
        (%Equal.sym(U32, Hp.Tg(m, c), A.FK.tag(kind), htg_eq) : {U32.is_lt(_, 25) == False{} : Bool}; cp.fk_tag_ge25(kind)))
      +hc_in = K.bool.and_l(Hp.V.in(x, st, L, c),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
      +htl_in = cp.all_in_append_r(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c)), x, st, L,
        K.bool.and_r(Hp.V.in(x, st, L, c),
          Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin))
      cp.pair_use({HpC.cnt.sub(Hp.Frs.nodes(rest, Lg.St.cells(st), Hp.Fd(1n, m, c)), L) == True{} : Bool}, {cp.all_tg_ge25(Hp.Frs.nodes(rest, Lg.St.cells(st), Hp.Fd(1n, m, c)), Lg.St.cells(st)) == True{} : Bool}, Pair({HpC.cnt.sub(Hp.Frs.nodes(Con{A.AF{kind, q, k, a, b}, rest}, Lg.St.cells(st), c), L) == True{} : Bool}, {cp.all_tg_ge25(Hp.Frs.nodes(Con{A.AF{kind, q, k, a, b}, rest}, Lg.St.cells(st), c), Lg.St.cells(st)) == True{} : Bool}),
        cp.frs_nodes_info(rest, x, st, L, Hp.Fd(1n, m, c), hf, hrest, htl_in),
        hsub_r => hge_r => (
          (K.bool.and_i(K.Mem(L, c), HpC.cnt.sub(Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)), L), cp.mem_of_own_in(x, st, L, c, hf, ho, hc_in), hsub_r),
           K.bool.and_i(Bool.not(U32.is_lt(Hp.Tg(m, c), 25)), cp.all_tg_ge25(Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)), m), hge, hge_r))))

# The first part of cp.frs_nodes_info.
def cp.frs_nodes_info.p1(fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hgo: {Hp.Frs.go(fs, x, st, c) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Frs.cells(fs, st, c), x, st, L) == True{} : Bool}) ->
  {HpC.cnt.sub(Hp.Frs.nodes(fs, Lg.St.cells(st), c), L) == True{} : Bool}:
  cp.fst({HpC.cnt.sub(Hp.Frs.nodes(fs, Lg.St.cells(st), c), L) == True{} : Bool}, {cp.all_tg_ge25(Hp.Frs.nodes(fs, Lg.St.cells(st), c), Lg.St.cells(st)) == True{} : Bool}, cp.frs_nodes_info(fs, x, st, L, c, hf, hgo, hin))

# The second part of cp.frs_nodes_info.
def cp.frs_nodes_info.p2(fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hgo: {Hp.Frs.go(fs, x, st, c) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Frs.cells(fs, st, c), x, st, L) == True{} : Bool}) ->
  {cp.all_tg_ge25(Hp.Frs.nodes(fs, Lg.St.cells(st), c), Lg.St.cells(st)) == True{} : Bool}:
  cp.snd({HpC.cnt.sub(Hp.Frs.nodes(fs, Lg.St.cells(st), c), L) == True{} : Bool}, {cp.all_tg_ge25(Hp.Frs.nodes(fs, Lg.St.cells(st), c), Lg.St.cells(st)) == True{} : Bool}, cp.frs_nodes_info(fs, x, st, L, c, hf, hgo, hin))

def cp.chs_go_tg_ge25(es: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +ce: U32,
  +hgo: {Hp.Chs.go(es, x, st, ce) == True{} : Bool}) ->
  {cp.all_tg_ge25(Hp.Chs.nodes.go(es, Lg.St.cells(st), ce), Lg.St.cells(st)) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{+ag, +rest}:
      +m = Lg.St.cells(st)
      +h1 = K.bool.and_l(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        Bool.not(Hp.Fl(m, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m, ce), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, ce, Mc.F.known()), Hp.V.ag.k(ag)) &&
        Hp.V.held.at(x, st, Hp.Fd(2n, m, ce), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, ce)), hgo)
      +hrest = K.bool.and_r(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        Bool.not(Hp.Fl(m, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m, ce), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, ce, Mc.F.known()), Hp.V.ag.k(ag)) &&
        Hp.V.held.at(x, st, Hp.Fd(2n, m, ce), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, ce)), hgo)
      +h4 = K.bool.and_l(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && Bool.not(Hp.Fl(m, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()),
        U32.is_eq(Hp.Qn(m, ce), Mc.Img.quan(Hp.V.ag.q(ag))),
        K.bool.and_l(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && Bool.not(Hp.Fl(m, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, ce), Mc.Img.quan(Hp.V.ag.q(ag))),
          Hp.V.beq(Hp.Fl(m, ce, Mc.F.known()), Hp.V.ag.k(ag)),
          K.bool.and_l(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && Bool.not(Hp.Fl(m, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, ce), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, ce, Mc.F.known()), Hp.V.ag.k(ag)),
            Hp.V.held.at(x, st, Hp.Fd(2n, m, ce), 0n, Hp.V.ag.t(ag)), h1)))
      +htg = cp.u32_is_eq_ok(Hp.Tg(m, ce), Mc.K.arg(),
        K.bool.and_r(Hp.V.own(x, st, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && Bool.not(Hp.Fl(m, ce, Mc.F.static())),
          U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()), h4))
      +hge = K.bool.not_f(U32.is_lt(Hp.Tg(m, ce), 25), (%Equal.sym(U32, Hp.Tg(m, ce), Mc.K.arg(), htg) : {U32.is_lt(_, 25) == False{} : Bool}; {==}))
      K.bool.and_i(Bool.not(U32.is_lt(Hp.Tg(m, ce), 25)), cp.all_tg_ge25(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, ce)), m), hge,
        cp.chs_go_tg_ge25(rest, x, st, Hp.Fd(1n, m, ce), hrest))

def cp.all_tg_ge25_append(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells,
  +hx: {cp.all_tg_ge25(xs, m) == True{} : Bool}, +hy: {cp.all_tg_ge25(ys, m) == True{} : Bool}) ->
  {cp.all_tg_ge25(List.append(&2, U32, xs, ys), m) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+x, +xr}:
      K.bool.and_i(Bool.not(U32.is_lt(Hp.Tg(m, x), 25)), cp.all_tg_ge25(List.append(&2, U32, xr, ys), m),
        K.bool.and_l(Bool.not(U32.is_lt(Hp.Tg(m, x), 25)), cp.all_tg_ge25(xr, m), hx),
        cp.all_tg_ge25_append(xr, ys, m, K.bool.and_r(Bool.not(U32.is_lt(Hp.Tg(m, x), 25)), cp.all_tg_ge25(xr, m), hx), hy))

def cp.sub_append(xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>,
  +hx: {HpC.cnt.sub(xs, zs) == True{} : Bool}, +hy: {HpC.cnt.sub(ys, zs) == True{} : Bool}) ->
  {HpC.cnt.sub(List.append(&2, U32, xs, ys), zs) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+x, +xr}:
      K.bool.and_i(K.Mem(zs, x), HpC.cnt.sub(List.append(&2, U32, xr, ys), zs),
        K.bool.and_l(K.Mem(zs, x), HpC.cnt.sub(xr, zs), hx),
        cp.sub_append(xr, ys, zs, K.bool.and_r(K.Mem(zs, x), HpC.cnt.sub(xr, zs), hx), hy))

def cp.chs_all_info(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hall: {Hp.Chs.all(chs, x, st) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L) == True{} : Bool}) ->
  Pair({HpC.cnt.sub(Hp.Chs.nodes(chs, Lg.St.cells(st)), L) == True{} : Bool},
       {cp.all_tg_ge25(Hp.Chs.nodes(chs, Lg.St.cells(st)), Lg.St.cells(st)) == True{} : Bool}):
  match chs:
    case Nil{}:
      ({==}, {==})
    case Con{Hp.Ch{+ce, +es}, +rest}:
      +hgo = K.bool.and_l(Hp.Chs.go(es, x, st, ce), Hp.Chs.all(rest, x, st), hall)
      +hrest = K.bool.and_r(Hp.Chs.go(es, x, st, ce), Hp.Chs.all(rest, x, st), hall)
      +hin1 = cp.all_in_append_l(Hp.Chs.cells.go(es, st, ce), Hp.Chs.cells(rest, st), x, st, L, hin)
      +hin2 = cp.all_in_append_r(Hp.Chs.cells.go(es, st, ce), Hp.Chs.cells(rest, st), x, st, L, hin)
      +hsub1 = cp.chs_nodes_sub_L(es, x, st, L, ce, hf, hgo, hin1)
      +hge1 = cp.chs_go_tg_ge25(es, x, st, ce, hgo)
      cp.pair_use({HpC.cnt.sub(Hp.Chs.nodes(rest, Lg.St.cells(st)), L) == True{} : Bool}, {cp.all_tg_ge25(Hp.Chs.nodes(rest, Lg.St.cells(st)), Lg.St.cells(st)) == True{} : Bool}, Pair({HpC.cnt.sub(Hp.Chs.nodes(Con{Hp.Ch{ce, es}, rest}, Lg.St.cells(st)), L) == True{} : Bool}, {cp.all_tg_ge25(Hp.Chs.nodes(Con{Hp.Ch{ce, es}, rest}, Lg.St.cells(st)), Lg.St.cells(st)) == True{} : Bool}),
        cp.chs_all_info(rest, x, st, L, hf, hrest, hin2),
        hsub2 => hge2 => (
          (cp.sub_append(Hp.Chs.nodes.go(es, Lg.St.cells(st), ce), Hp.Chs.nodes(rest, Lg.St.cells(st)), L, hsub1, hsub2),
           cp.all_tg_ge25_append(Hp.Chs.nodes.go(es, Lg.St.cells(st), ce), Hp.Chs.nodes(rest, Lg.St.cells(st)), Lg.St.cells(st), hge1, hge2))))

# The first part of cp.chs_all_info.
def cp.chs_all_info.p1(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hall: {Hp.Chs.all(chs, x, st) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L) == True{} : Bool}) ->
  {HpC.cnt.sub(Hp.Chs.nodes(chs, Lg.St.cells(st)), L) == True{} : Bool}:
  cp.fst({HpC.cnt.sub(Hp.Chs.nodes(chs, Lg.St.cells(st)), L) == True{} : Bool}, {cp.all_tg_ge25(Hp.Chs.nodes(chs, Lg.St.cells(st)), Lg.St.cells(st)) == True{} : Bool}, cp.chs_all_info(chs, x, st, L, hf, hall, hin))

# The second part of cp.chs_all_info.
def cp.chs_all_info.p2(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hall: {Hp.Chs.all(chs, x, st) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L) == True{} : Bool}) ->
  {cp.all_tg_ge25(Hp.Chs.nodes(chs, Lg.St.cells(st)), Lg.St.cells(st)) == True{} : Bool}:
  cp.snd({HpC.cnt.sub(Hp.Chs.nodes(chs, Lg.St.cells(st)), L) == True{} : Bool}, {cp.all_tg_ge25(Hp.Chs.nodes(chs, Lg.St.cells(st)), Lg.St.cells(st)) == True{} : Bool}, cp.chs_all_info(chs, x, st, L, hf, hall, hin))

def cp.own_mono(+x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State, +c: U32,
  +hnx: {U32.is_le(Lg.St.next(st0), Lg.St.next(st)) == True{} : Bool},
  +ho: {Hp.V.own(x, st0, c) == True{} : Bool}) -> {Hp.V.own(x, st, c) == True{} : Bool}:
  +h1 = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st0)), ho)
  +h2 = K.bool.and_r(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st0)), ho)
  +h2b = Z.lt.to(c, Lg.St.next(st), N.le_trans(1n+U32.to_nat(c), U32.to_nat(Lg.St.next(st0)), U32.to_nat(Lg.St.next(st)),
    Z.lt.of(c, Lg.St.next(st0), h2), Z.le.of(Lg.St.next(st0), Lg.St.next(st), hnx)))
  K.bool.and_i(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), h1, h2b)

def cp.preserve_rts(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State, +L0: List<&2, U32>,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(st0), Lg.St.next(st)) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), Lg.St.cells(st)),
  +hrts: {Hp.Rts(rs, x, st0) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Rts.cells(rs, st0), x, st0, L0) == True{} : Bool}) ->
  Pair({Hp.Rts(rs, x, st) == True{} : Bool}, {Hp.Rts.cells(rs, st) == Hp.Rts.cells(rs, st0) : List<&2, U32>}):
  match rs:
    case Nil{}:
      ({==}, {==})
    case Con{Hp.Rt{+c, +d, +t}, +rest}:
      +h1 = K.bool.and_l((Hp.V.own(x, st0, c) || Hp.V.img(x, Lg.St.cells(st0), c)) && Cr.Cir.is_cell(c, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0)) && Hp.V.held.at(x, st0, c, d, t),
        Hp.Rts(rest, x, st0), hrts)
      +hrest = K.bool.and_r((Hp.V.own(x, st0, c) || Hp.V.img(x, Lg.St.cells(st0), c)) && Cr.Cir.is_cell(c, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0)) && Hp.V.held.at(x, st0, c, d, t),
        Hp.Rts(rest, x, st0), hrts)
      +hoi = K.bool.and_l(Hp.V.own(x, st0, c) || Hp.V.img(x, Lg.St.cells(st0), c), Cr.Cir.is_cell(c, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0)),
        K.bool.and_l((Hp.V.own(x, st0, c) || Hp.V.img(x, Lg.St.cells(st0), c)) && Cr.Cir.is_cell(c, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0)),
          Hp.V.held.at(x, st0, c, d, t), h1))
      +hheld = K.bool.and_r((Hp.V.own(x, st0, c) || Hp.V.img(x, Lg.St.cells(st0), c)) && Cr.Cir.is_cell(c, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0)),
        Hp.V.held.at(x, st0, c, d, t), h1)
      +hin1 = cp.all_in_append_l(Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c), Hp.Rts.cells(rest, st0), x, st0, L0, hin)
      +hin2 = cp.all_in_append_r(Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c), Hp.Rts.cells(rest, st0), x, st0, L0, hin)
      +hoi2 = cp.or_elim(Hp.V.own(x, st0, c), Hp.V.img(x, Lg.St.cells(st0), c),
        {Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c) == True{} : Bool}, hoi,
        ho => K.bool.or_l(Hp.V.own(x, st, c), Hp.V.img(x, Lg.St.cells(st), c), cp.own_mono(x, st0, st, c, hnx, ho)),
        hi => K.bool.or_r(Hp.V.own(x, st, c), Hp.V.img(x, Lg.St.cells(st), c), cp.vimg_of_same_in(L0, x, Lg.St.cells(st0), Lg.St.cells(st), c, hs, hi)))
      +hcell2 = cp.or_elim(Hp.V.own(x, st, c), Hp.V.img(x, Lg.St.cells(st), c), {Lg.St.is_cell(st, c) == True{} : Bool}, hoi2,
        ho => cp.fix_is_cell_own(x, st, c, hf, ho),
        hi => cp.fix_is_cell_img(x, st, c, hf, hi))
      +hheld2 = cp.held_at_mono.p1(x, st0, st, L0, c, d, t, hnx, hs, hin1, hheld)
      +ec1 = cp.held_at_mono.p2(x, st0, st, L0, c, d, t, hnx, hs, hin1, hheld)
      cp.pair_use({Hp.Rts(rest, x, st) == True{} : Bool}, {Hp.Rts.cells(rest, st) == Hp.Rts.cells(rest, st0) : List<&2, U32>}, Pair({Hp.Rts(Con{Hp.Rt{c, d, t}, rest}, x, st) == True{} : Bool}, {Hp.Rts.cells(Con{Hp.Rt{c, d, t}, rest}, st) == Hp.Rts.cells(Con{Hp.Rt{c, d, t}, rest}, st0) : List<&2, U32>}),
        cp.preserve_rts(rest, x, st0, st, L0, hf, hnx, hs, hrest, hin2),
        hr2 => ec2 => (
          (K.bool.and_i((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, d, t),
            Hp.Rts(rest, x, st),
            K.bool.and_i((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Lg.St.is_cell(st, c), Hp.V.held.at(x, st, c, d, t),
              K.bool.and_i(Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c), Lg.St.is_cell(st, c), hoi2, hcell2), hheld2),
            hr2),
           Equal.trans(List<&2, U32>,
             List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.Rts.cells(rest, st)),
             List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c), Hp.Rts.cells(rest, st)),
             List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c), Hp.Rts.cells(rest, st0)),
             Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Rts.cells(rest, st)),
               Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c), ec1),
             Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c), z),
               Hp.Rts.cells(rest, st), Hp.Rts.cells(rest, st0), ec2)))))

# The first part of cp.preserve_rts.
def cp.preserve_rts.p1(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State, +L0: List<&2, U32>,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(st0), Lg.St.next(st)) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), Lg.St.cells(st)),
  +hrts: {Hp.Rts(rs, x, st0) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Rts.cells(rs, st0), x, st0, L0) == True{} : Bool}) ->
  {Hp.Rts(rs, x, st) == True{} : Bool}:
  cp.fst({Hp.Rts(rs, x, st) == True{} : Bool}, {Hp.Rts.cells(rs, st) == Hp.Rts.cells(rs, st0) : List<&2, U32>}, cp.preserve_rts(rs, x, st0, st, L0, hf, hnx, hs, hrts, hin))

# The second part of cp.preserve_rts.
def cp.preserve_rts.p2(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State, +L0: List<&2, U32>,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(st0), Lg.St.next(st)) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), Lg.St.cells(st)),
  +hrts: {Hp.Rts(rs, x, st0) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Rts.cells(rs, st0), x, st0, L0) == True{} : Bool}) ->
  {Hp.Rts.cells(rs, st) == Hp.Rts.cells(rs, st0) : List<&2, U32>}:
  cp.snd({Hp.Rts(rs, x, st) == True{} : Bool}, {Hp.Rts.cells(rs, st) == Hp.Rts.cells(rs, st0) : List<&2, U32>}, cp.preserve_rts(rs, x, st0, st, L0, hf, hnx, hs, hrts, hin))

def cp.ptrs_of_same(+m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +c: U32, +hs: {Hp.V.same(m0, m, c) == True{} : Bool}) ->
  {Hp.Ptrs(m, c) == Hp.Ptrs(m0, c) : List<&2, U32>}:
  +ef0 = HpV.agree.same.f0(m0, m, c, hs)
  +ef2 = HpV.agree.same.f2(m0, m, c, hs)
  +ef3 = HpV.agree.same.f3(m0, m, c, hs)
  +emk = cp.vmask_of_f0(m0, m, c, ef0)
  %Equal.sym(U32, Hp.V.mask(m, c), Hp.V.mask(m0, c), emk) :
    {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, c), [])) ==
     Hp.V.opt(U32.and(Hp.V.mask(m0, c), 1), Hp.Fd(2n, m0, c), Hp.V.opt(U32.and(Hp.V.mask(m0, c), 2), Hp.Fd(3n, m0, c), [])) : List<&2, U32>}
  %Equal.sym(U32, Hp.Fd(2n, m, c), Hp.Fd(2n, m0, c), ef2) :
    {Hp.V.opt(U32.and(Hp.V.mask(m0, c), 1), _, Hp.V.opt(U32.and(Hp.V.mask(m0, c), 2), Hp.Fd(3n, m, c), [])) ==
     Hp.V.opt(U32.and(Hp.V.mask(m0, c), 1), Hp.Fd(2n, m0, c), Hp.V.opt(U32.and(Hp.V.mask(m0, c), 2), Hp.Fd(3n, m0, c), [])) : List<&2, U32>}
  %Equal.sym(U32, Hp.Fd(3n, m, c), Hp.Fd(3n, m0, c), ef3) :
    {Hp.V.opt(U32.and(Hp.V.mask(m0, c), 1), Hp.Fd(2n, m0, c), Hp.V.opt(U32.and(Hp.V.mask(m0, c), 2), _, [])) ==
     Hp.V.opt(U32.and(Hp.V.mask(m0, c), 1), Hp.Fd(2n, m0, c), Hp.V.opt(U32.and(Hp.V.mask(m0, c), 2), Hp.Fd(3n, m0, c), [])) : List<&2, U32>}
  {==}

# The pointers of a frame cell of the kind `kind`, by its tag's mask.
def cp.frame_ptrs_kind(kind: A.FK, +m: Cr.Cir.Cells, +c: U32) ->
  {Hp.V.opt(U32.and(Hs.Tbl.mask(A.FK.tag(kind)), 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(Hs.Tbl.mask(A.FK.tag(kind)), 2), Hp.Fd(3n, m, c), [])) ==
   Bool.pick(List<&2, U32>, U32.is_eq(A.FK.tag(kind), 38), [Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)], [Hp.Fd(2n, m, c)]) : List<&2, U32>}:
  match kind:
    case A.FK.arg{}: {==}
    case A.FK.val{}: {==}
    case A.FK.fun{}: {==}
    case A.FK.let{}: {==}
    case A.FK.tupb{}: {==}
    case A.FK.tupa{}: {==}
    case A.FK.rwt{}: {==}
    case A.FK.minb{}: {==}
    case A.FK.mina{}: {==}

def cp.frame_ptrs_eq(kind: A.FK, +m: Cr.Cir.Cells, +c: U32,
  +htg: {Hp.Tg(m, c) == A.FK.tag(kind) : U32}, +hnb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}) ->
  {Hp.Ptrs(m, c) == Bool.pick(List<&2, U32>, U32.is_eq(A.FK.tag(kind), 38), [Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)], [Hp.Fd(2n, m, c)]) : List<&2, U32>}:
  +emk = cp.vmask_not_build(m, c, hnb)
  %Equal.sym(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), emk) :
    {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, c), [])) ==
     Bool.pick(List<&2, U32>, U32.is_eq(A.FK.tag(kind), 38), [Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)], [Hp.Fd(2n, m, c)]) : List<&2, U32>}
  %Equal.sym(U32, Hp.Tg(m, c), A.FK.tag(kind), htg) :
    {Hp.V.opt(U32.and(Hs.Tbl.mask(_), 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(Hs.Tbl.mask(_), 2), Hp.Fd(3n, m, c), [])) ==
     Bool.pick(List<&2, U32>, U32.is_eq(A.FK.tag(kind), 38), [Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)], [Hp.Fd(2n, m, c)]) : List<&2, U32>}
  cp.frame_ptrs_kind(kind, m, c)

# The step of cp.preserve_frs_go for a frame cell of a kind other than Rwt (one pointer).
def cp.preserve_frs_one(+kind: A.FK, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term, +rest: List<&2, A.AF>,
  +x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State, +L0: List<&2, U32>, +c: U32,
  +hnx: {U32.is_le(Lg.St.next(st0), Lg.St.next(st)) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), Lg.St.cells(st)),
  +hptrs_in_k: {Hp.V.all.in(Hp.V.cells.ptrs([Hp.Fd(2n, Lg.St.cells(st0), c)], st0), x, st0, L0) == True{} : Bool},
  +eptrs_k: {Hp.Ptrs(Lg.St.cells(st0), c) == [Hp.Fd(2n, Lg.St.cells(st0), c)] : List<&2, U32>},
  +eptrs: {Hp.Ptrs(Lg.St.cells(st), c) == Hp.Ptrs(Lg.St.cells(st0), c) : List<&2, U32>},
  +hf_a: {Hp.V.held.at(x, st0, Hp.Fd(2n, Lg.St.cells(st0), c), Hp.V.FK.depth(kind), a) == True{} : Bool},
  +hfb: {Hp.V.frame.b(kind, x, st, Hp.Fd(3n, Lg.St.cells(st), c), b) == True{} : Bool},
  +hf_4b: {Bool.not(Hp.Fl(Lg.St.cells(st), c, Mc.F.static())) && U32.is_eq(Hp.Tg(Lg.St.cells(st), c), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(Lg.St.cells(st), c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(Lg.St.cells(st), c, Mc.F.known()), k) == True{} : Bool},
  +ef2: {Hp.Fd(2n, Lg.St.cells(st), c) == Hp.Fd(2n, Lg.St.cells(st0), c) : U32},
  +ef3: {Hp.Fd(3n, Lg.St.cells(st), c) == Hp.Fd(3n, Lg.St.cells(st0), c) : U32},
  +ef1: {Hp.Fd(1n, Lg.St.cells(st), c) == Hp.Fd(1n, Lg.St.cells(st0), c) : U32},
  +ho1: {Hp.V.own(x, st, c) == True{} : Bool},
  +hcell1: {Lg.St.is_cell(st, c) == True{} : Bool},
  +hgo_r: {Hp.Frs.go(rest, x, st, Hp.Fd(1n, Lg.St.cells(st0), c)) == True{} : Bool},
  +enodes_r: {Hp.Frs.nodes(rest, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st0), c)) == Hp.Frs.nodes(rest, Lg.St.cells(st0), Hp.Fd(1n, Lg.St.cells(st0), c)) : List<&2, U32>},
  +ecells_r: {Hp.Frs.cells(rest, st, Hp.Fd(1n, Lg.St.cells(st0), c)) == Hp.Frs.cells(rest, st0, Hp.Fd(1n, Lg.St.cells(st0), c)) : List<&2, U32>}) ->
  Pair({Hp.Frs.go(Con{A.AF{kind, q, k, a, b}, rest}, x, st, c) == True{} : Bool},
       Pair({Hp.Frs.nodes(Con{A.AF{kind, q, k, a, b}, rest}, Lg.St.cells(st), c) == Hp.Frs.nodes(Con{A.AF{kind, q, k, a, b}, rest}, Lg.St.cells(st0), c) : List<&2, U32>},
            {Hp.Frs.cells(Con{A.AF{kind, q, k, a, b}, rest}, st, c) == Hp.Frs.cells(Con{A.AF{kind, q, k, a, b}, rest}, st0, c) : List<&2, U32>})):
  +m0 = Lg.St.cells(st0)
  +m = Lg.St.cells(st)
  +ha_in = cp.all_in_append_l(Hp.V.cells(U32.to_nat(Lg.St.next(st0)), m0, Hp.Fd(2n, m0, c)), [], x, st0, L0, hptrs_in_k)
  +hha = cp.held_at_mono.p1(x, st0, st, L0, Hp.Fd(2n, m0, c), Hp.V.FK.depth(kind), a, hnx, hs, ha_in, hf_a)
  +eca = cp.held_at_mono.p2(x, st0, st, L0, Hp.Fd(2n, m0, c), Hp.V.FK.depth(kind), a, hnx, hs, ha_in, hf_a)
  +hfr1 = K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k) && Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a),
    Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, c), b),
    K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k),
      Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), hf_4b,
      (%Equal.sym(U32, Hp.Fd(2n, m, c), Hp.Fd(2n, m0, c), ef2) : {Hp.V.held.at(x, st, _, Hp.V.FK.depth(kind), a) == True{} : Bool}; hha)),
    hfb)
  +ep_cells = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st),
    Hp.V.cells.ptrs([Hp.Fd(2n, m0, c)], st), Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st0),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st), Hp.Ptrs(m, c), [Hp.Fd(2n, m0, c)],
      Equal.trans(List<&2, U32>, Hp.Ptrs(m, c), Hp.Ptrs(m0, c), [Hp.Fd(2n, m0, c)], eptrs, eptrs_k)),
    Equal.trans(List<&2, U32>,
      List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m0, c)), []),
      List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st0)), m0, Hp.Fd(2n, m0, c)), []),
      Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st0),
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, []),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m0, c)), Hp.V.cells(U32.to_nat(Lg.St.next(st0)), m0, Hp.Fd(2n, m0, c)), eca),
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st0), [Hp.Fd(2n, m0, c)], Hp.Ptrs(m0, c),
        Equal.sym(List<&2, U32>, Hp.Ptrs(m0, c), [Hp.Fd(2n, m0, c)], eptrs_k))))
  +hgo1 = K.bool.and_i(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Hp.V.frame(x, st, c, A.AF{kind, q, k, a, b}),
    Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)),
    K.bool.and_i(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c), Hp.V.frame(x, st, c, A.AF{kind, q, k, a, b}),
      K.bool.and_i(Hp.V.own(x, st, c), Lg.St.is_cell(st, c), ho1, hcell1), hfr1),
    (%Equal.sym(U32, Hp.Fd(1n, m, c), Hp.Fd(1n, m0, c), ef1) : {Hp.Frs.go(rest, x, st, _) == True{} : Bool}; hgo_r))
  +enodes = Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z}, Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)), Hp.Frs.nodes(rest, m0, Hp.Fd(1n, m0, c)),
    Equal.trans(List<&2, U32>, Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)), Hp.Frs.nodes(rest, m, Hp.Fd(1n, m0, c)), Hp.Frs.nodes(rest, m0, Hp.Fd(1n, m0, c)),
      Equal.cong(U32, List<&2, U32>, z => Hp.Frs.nodes(rest, m, z), Hp.Fd(1n, m, c), Hp.Fd(1n, m0, c), ef1), enodes_r))
  +ecells = Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
    List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))),
    List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st0), Hp.Frs.cells(rest, st0, Hp.Fd(1n, m0, c))),
    Equal.trans(List<&2, U32>,
      List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))),
      List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st0), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))),
      List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st0), Hp.Frs.cells(rest, st0, Hp.Fd(1n, m0, c))),
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))),
        Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st0), ep_cells),
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st0), z),
        Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c)), Hp.Frs.cells(rest, st0, Hp.Fd(1n, m0, c)),
        Equal.trans(List<&2, U32>, Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c)), Hp.Frs.cells(rest, st, Hp.Fd(1n, m0, c)), Hp.Frs.cells(rest, st0, Hp.Fd(1n, m0, c)),
          Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(rest, st, z), Hp.Fd(1n, m, c), Hp.Fd(1n, m0, c), ef1), ecells_r))))
  (hgo1, (enodes, ecells))

# The step of cp.preserve_frs_go for a frame cell, by its kind.
def cp.preserve_frs_kind(kind: A.FK, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term, +rest: List<&2, A.AF>,
  +x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State, +L0: List<&2, U32>, +c: U32,
  +hnx: {U32.is_le(Lg.St.next(st0), Lg.St.next(st)) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), Lg.St.cells(st)),
  +hptrs_in_k: {Hp.V.all.in(Hp.V.cells.ptrs(Bool.pick(List<&2, U32>, U32.is_eq(A.FK.tag(kind), 38), [Hp.Fd(2n, Lg.St.cells(st0), c), Hp.Fd(3n, Lg.St.cells(st0), c)], [Hp.Fd(2n, Lg.St.cells(st0), c)]), st0), x, st0, L0) == True{} : Bool},
  +eptrs_k: {Hp.Ptrs(Lg.St.cells(st0), c) == Bool.pick(List<&2, U32>, U32.is_eq(A.FK.tag(kind), 38), [Hp.Fd(2n, Lg.St.cells(st0), c), Hp.Fd(3n, Lg.St.cells(st0), c)], [Hp.Fd(2n, Lg.St.cells(st0), c)]) : List<&2, U32>},
  +eptrs: {Hp.Ptrs(Lg.St.cells(st), c) == Hp.Ptrs(Lg.St.cells(st0), c) : List<&2, U32>},
  +hf_a: {Hp.V.held.at(x, st0, Hp.Fd(2n, Lg.St.cells(st0), c), Hp.V.FK.depth(kind), a) == True{} : Bool},
  +hf_b: {Hp.V.frame.b(kind, x, st0, Hp.Fd(3n, Lg.St.cells(st0), c), b) == True{} : Bool},
  +hf_4b: {Bool.not(Hp.Fl(Lg.St.cells(st), c, Mc.F.static())) && U32.is_eq(Hp.Tg(Lg.St.cells(st), c), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(Lg.St.cells(st), c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(Lg.St.cells(st), c, Mc.F.known()), k) == True{} : Bool},
  +ef2: {Hp.Fd(2n, Lg.St.cells(st), c) == Hp.Fd(2n, Lg.St.cells(st0), c) : U32},
  +ef3: {Hp.Fd(3n, Lg.St.cells(st), c) == Hp.Fd(3n, Lg.St.cells(st0), c) : U32},
  +ef1: {Hp.Fd(1n, Lg.St.cells(st), c) == Hp.Fd(1n, Lg.St.cells(st0), c) : U32},
  +ho1: {Hp.V.own(x, st, c) == True{} : Bool},
  +hcell1: {Lg.St.is_cell(st, c) == True{} : Bool},
  +hgo_r: {Hp.Frs.go(rest, x, st, Hp.Fd(1n, Lg.St.cells(st0), c)) == True{} : Bool},
  +enodes_r: {Hp.Frs.nodes(rest, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st0), c)) == Hp.Frs.nodes(rest, Lg.St.cells(st0), Hp.Fd(1n, Lg.St.cells(st0), c)) : List<&2, U32>},
  +ecells_r: {Hp.Frs.cells(rest, st, Hp.Fd(1n, Lg.St.cells(st0), c)) == Hp.Frs.cells(rest, st0, Hp.Fd(1n, Lg.St.cells(st0), c)) : List<&2, U32>}) ->
  Pair({Hp.Frs.go(Con{A.AF{kind, q, k, a, b}, rest}, x, st, c) == True{} : Bool},
       Pair({Hp.Frs.nodes(Con{A.AF{kind, q, k, a, b}, rest}, Lg.St.cells(st), c) == Hp.Frs.nodes(Con{A.AF{kind, q, k, a, b}, rest}, Lg.St.cells(st0), c) : List<&2, U32>},
            {Hp.Frs.cells(Con{A.AF{kind, q, k, a, b}, rest}, st, c) == Hp.Frs.cells(Con{A.AF{kind, q, k, a, b}, rest}, st0, c) : List<&2, U32>})):
  match kind:
    case A.FK.rwt{}:
      +m0 = Lg.St.cells(st0)
      +m = Lg.St.cells(st)
      +ha_in = cp.all_in_append_l(Hp.V.cells(U32.to_nat(Lg.St.next(st0)), m0, Hp.Fd(2n, m0, c)),
        List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st0)), m0, Hp.Fd(3n, m0, c)), []), x, st0, L0, hptrs_in_k)
      +hb_in = cp.all_in_append_l(Hp.V.cells(U32.to_nat(Lg.St.next(st0)), m0, Hp.Fd(3n, m0, c)), [], x, st0, L0,
        cp.all_in_append_r(Hp.V.cells(U32.to_nat(Lg.St.next(st0)), m0, Hp.Fd(2n, m0, c)),
          List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st0)), m0, Hp.Fd(3n, m0, c)), []), x, st0, L0, hptrs_in_k))
      +hha = cp.held_at_mono.p1(x, st0, st, L0, Hp.Fd(2n, m0, c), 2n, a, hnx, hs, ha_in, hf_a)
      +eca = cp.held_at_mono.p2(x, st0, st, L0, Hp.Fd(2n, m0, c), 2n, a, hnx, hs, ha_in, hf_a)
      +hhb = cp.held_at_mono.p1(x, st0, st, L0, Hp.Fd(3n, m0, c), 0n, b, hnx, hs, hb_in, hf_b)
      +ecb = cp.held_at_mono.p2(x, st0, st, L0, Hp.Fd(3n, m0, c), 0n, b, hnx, hs, hb_in, hf_b)
      +hfr1 = K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(A.FK.rwt{})) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k) && Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 2n, a),
        Hp.V.held.at(x, st, Hp.Fd(3n, m, c), 0n, b),
        K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(A.FK.rwt{})) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k),
          Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 2n, a), hf_4b,
          (%Equal.sym(U32, Hp.Fd(2n, m, c), Hp.Fd(2n, m0, c), ef2) : {Hp.V.held.at(x, st, _, 2n, a) == True{} : Bool}; hha)),
        (%Equal.sym(U32, Hp.Fd(3n, m, c), Hp.Fd(3n, m0, c), ef3) : {Hp.V.held.at(x, st, _, 0n, b) == True{} : Bool}; hhb))
      +ep_cells = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st),
        Hp.V.cells.ptrs([Hp.Fd(2n, m0, c), Hp.Fd(3n, m0, c)], st), Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st0),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st), Hp.Ptrs(m, c), [Hp.Fd(2n, m0, c), Hp.Fd(3n, m0, c)],
          Equal.trans(List<&2, U32>, Hp.Ptrs(m, c), Hp.Ptrs(m0, c), [Hp.Fd(2n, m0, c), Hp.Fd(3n, m0, c)], eptrs, eptrs_k)),
        Equal.trans(List<&2, U32>,
          List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m0, c)), List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(3n, m0, c)), [])),
          List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st0)), m0, Hp.Fd(2n, m0, c)), List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st0)), m0, Hp.Fd(3n, m0, c)), [])),
          Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st0),
          Equal.trans(List<&2, U32>,
            List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m0, c)), List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(3n, m0, c)), [])),
            List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st0)), m0, Hp.Fd(2n, m0, c)), List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(3n, m0, c)), [])),
            List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st0)), m0, Hp.Fd(2n, m0, c)), List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st0)), m0, Hp.Fd(3n, m0, c)), [])),
            Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(3n, m0, c)), [])),
              Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m0, c)), Hp.V.cells(U32.to_nat(Lg.St.next(st0)), m0, Hp.Fd(2n, m0, c)), eca),
            Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st0)), m0, Hp.Fd(2n, m0, c)), List.append(&2, U32, z, [])),
              Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(3n, m0, c)), Hp.V.cells(U32.to_nat(Lg.St.next(st0)), m0, Hp.Fd(3n, m0, c)), ecb)),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st0), [Hp.Fd(2n, m0, c), Hp.Fd(3n, m0, c)], Hp.Ptrs(m0, c),
            Equal.sym(List<&2, U32>, Hp.Ptrs(m0, c), [Hp.Fd(2n, m0, c), Hp.Fd(3n, m0, c)], eptrs_k))))
      +hgo1 = K.bool.and_i(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Hp.V.frame(x, st, c, A.AF{A.FK.rwt{}, q, k, a, b}),
        Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)),
        K.bool.and_i(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c), Hp.V.frame(x, st, c, A.AF{A.FK.rwt{}, q, k, a, b}),
          K.bool.and_i(Hp.V.own(x, st, c), Lg.St.is_cell(st, c), ho1, hcell1), hfr1),
        (%Equal.sym(U32, Hp.Fd(1n, m, c), Hp.Fd(1n, m0, c), ef1) : {Hp.Frs.go(rest, x, st, _) == True{} : Bool}; hgo_r))
      +enodes = Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z}, Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)), Hp.Frs.nodes(rest, m0, Hp.Fd(1n, m0, c)),
        Equal.trans(List<&2, U32>, Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)), Hp.Frs.nodes(rest, m, Hp.Fd(1n, m0, c)), Hp.Frs.nodes(rest, m0, Hp.Fd(1n, m0, c)),
          Equal.cong(U32, List<&2, U32>, z => Hp.Frs.nodes(rest, m, z), Hp.Fd(1n, m, c), Hp.Fd(1n, m0, c), ef1), enodes_r))
      +ecells = Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))),
        List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st0), Hp.Frs.cells(rest, st0, Hp.Fd(1n, m0, c))),
        Equal.trans(List<&2, U32>,
          List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))),
          List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st0), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))),
          List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st0), Hp.Frs.cells(rest, st0, Hp.Fd(1n, m0, c))),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))),
            Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st0), ep_cells),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st0), z),
            Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c)), Hp.Frs.cells(rest, st0, Hp.Fd(1n, m0, c)),
            Equal.trans(List<&2, U32>, Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c)), Hp.Frs.cells(rest, st, Hp.Fd(1n, m0, c)), Hp.Frs.cells(rest, st0, Hp.Fd(1n, m0, c)),
              Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(rest, st, z), Hp.Fd(1n, m, c), Hp.Fd(1n, m0, c), ef1), ecells_r))))
      (hgo1, (enodes, ecells))
    case A.FK.arg{}:
      cp.preserve_frs_one(A.FK.arg{}, q, k, a, b, rest, x, st0, st, L0, c, hnx, hs, hptrs_in_k, eptrs_k, eptrs, hf_a, {==}, hf_4b, ef2, ef3, ef1, ho1, hcell1, hgo_r, enodes_r, ecells_r)
    case A.FK.val{}:
      cp.preserve_frs_one(A.FK.val{}, q, k, a, b, rest, x, st0, st, L0, c, hnx, hs, hptrs_in_k, eptrs_k, eptrs, hf_a, {==}, hf_4b, ef2, ef3, ef1, ho1, hcell1, hgo_r, enodes_r, ecells_r)
    case A.FK.fun{}:
      cp.preserve_frs_one(A.FK.fun{}, q, k, a, b, rest, x, st0, st, L0, c, hnx, hs, hptrs_in_k, eptrs_k, eptrs, hf_a, {==}, hf_4b, ef2, ef3, ef1, ho1, hcell1, hgo_r, enodes_r, ecells_r)
    case A.FK.let{}:
      cp.preserve_frs_one(A.FK.let{}, q, k, a, b, rest, x, st0, st, L0, c, hnx, hs, hptrs_in_k, eptrs_k, eptrs, hf_a, {==}, hf_4b, ef2, ef3, ef1, ho1, hcell1, hgo_r, enodes_r, ecells_r)
    case A.FK.tupb{}:
      cp.preserve_frs_one(A.FK.tupb{}, q, k, a, b, rest, x, st0, st, L0, c, hnx, hs, hptrs_in_k, eptrs_k, eptrs, hf_a, {==}, hf_4b, ef2, ef3, ef1, ho1, hcell1, hgo_r, enodes_r, ecells_r)
    case A.FK.tupa{}:
      cp.preserve_frs_one(A.FK.tupa{}, q, k, a, b, rest, x, st0, st, L0, c, hnx, hs, hptrs_in_k, eptrs_k, eptrs, hf_a, {==}, hf_4b, ef2, ef3, ef1, ho1, hcell1, hgo_r, enodes_r, ecells_r)
    case A.FK.minb{}:
      cp.preserve_frs_one(A.FK.minb{}, q, k, a, b, rest, x, st0, st, L0, c, hnx, hs, hptrs_in_k, eptrs_k, eptrs, hf_a, {==}, hf_4b, ef2, ef3, ef1, ho1, hcell1, hgo_r, enodes_r, ecells_r)
    case A.FK.mina{}:
      cp.preserve_frs_one(A.FK.mina{}, q, k, a, b, rest, x, st0, st, L0, c, hnx, hs, hptrs_in_k, eptrs_k, eptrs, hf_a, {==}, hf_4b, ef2, ef3, ef1, ho1, hcell1, hgo_r, enodes_r, ecells_r)

def cp.preserve_frs_go(fs: List<&2, A.AF>, +x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State, +L0: List<&2, U32>,
  +ns: List<&2, U32>, +c: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hf0: {Hp.Fix(x, st0) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(st0), Lg.St.next(st)) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), Lg.St.cells(st)),
  +hf1: cp.SameF1(ns, Lg.St.cells(st0), Lg.St.cells(st)),
  +hsub_ns: {HpC.cnt.sub(Hp.Frs.nodes(fs, Lg.St.cells(st0), c), ns) == True{} : Bool},
  +hgo: {Hp.Frs.go(fs, x, st0, c) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Frs.cells(fs, st0, c), x, st0, L0) == True{} : Bool},
  +hnb: {cp.all_not_build(Hp.Frs.nodes(fs, Lg.St.cells(st0), c), Lg.St.cells(st0)) == True{} : Bool}) ->
  Pair({Hp.Frs.go(fs, x, st, c) == True{} : Bool},
       Pair({Hp.Frs.nodes(fs, Lg.St.cells(st), c) == Hp.Frs.nodes(fs, Lg.St.cells(st0), c) : List<&2, U32>},
            {Hp.Frs.cells(fs, st, c) == Hp.Frs.cells(fs, st0, c) : List<&2, U32>})):
  match fs:
    case Nil{}:
      (hgo, ({==}, {==}))
    case Con{A.AF{+kind, +q, +k, +a, +b}, +rest}:
      +m0 = Lg.St.cells(st0)
      +m = Lg.St.cells(st)
      +h1 = K.bool.and_l(Hp.V.own(x, st0, c) && Cr.Cir.is_cell(c, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0)) && Hp.V.frame(x, st0, c, A.AF{kind, q, k, a, b}),
        Hp.Frs.go(rest, x, st0, Hp.Fd(1n, m0, c)), hgo)
      +hrest = K.bool.and_r(Hp.V.own(x, st0, c) && Cr.Cir.is_cell(c, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0)) && Hp.V.frame(x, st0, c, A.AF{kind, q, k, a, b}),
        Hp.Frs.go(rest, x, st0, Hp.Fd(1n, m0, c)), hgo)
      +ho0 = K.bool.and_l(Hp.V.own(x, st0, c), Cr.Cir.is_cell(c, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0)),
        K.bool.and_l(Hp.V.own(x, st0, c) && Cr.Cir.is_cell(c, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0)), Hp.V.frame(x, st0, c, A.AF{kind, q, k, a, b}), h1))
      +hfr0 = K.bool.and_r(Hp.V.own(x, st0, c) && Cr.Cir.is_cell(c, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0)), Hp.V.frame(x, st0, c, A.AF{kind, q, k, a, b}), h1)
      +hc_in = K.bool.and_l(Hp.V.in(x, st0, L0, c),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st0), Hp.Frs.cells(rest, st0, Hp.Fd(1n, m0, c))), x, st0, L0), hin)
      +hptrs_in = cp.all_in_append_l(Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st0), Hp.Frs.cells(rest, st0, Hp.Fd(1n, m0, c)), x, st0, L0,
        K.bool.and_r(Hp.V.in(x, st0, L0, c),
          Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st0), Hp.Frs.cells(rest, st0, Hp.Fd(1n, m0, c))), x, st0, L0), hin))
      +htl_in = cp.all_in_append_r(Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st0), Hp.Frs.cells(rest, st0, Hp.Fd(1n, m0, c)), x, st0, L0,
        K.bool.and_r(Hp.V.in(x, st0, L0, c),
          Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st0), Hp.Frs.cells(rest, st0, Hp.Fd(1n, m0, c))), x, st0, L0), hin))
      +hm_L0 = cp.mem_of_own_in(x, st0, L0, c, hf0, ho0, hc_in)
      +hs_c = cp.same_in_at(L0, x, m0, m, hs, c, K.bool.or_l(K.Mem(L0, c), U32.is_le(c, Hp.Cx.im(x)), hm_L0))
      +ef0 = HpV.agree.same.f0(m0, m, c, hs_c)
      +ef2 = HpV.agree.same.f2(m0, m, c, hs_c)
      +ef3 = HpV.agree.same.f3(m0, m, c, hs_c)
      +eptrs = cp.ptrs_of_same(m0, m, c, hs_c)
      +hm_ns = K.bool.and_l(K.Mem(ns, c), HpC.cnt.sub(Hp.Frs.nodes(rest, m0, Hp.Fd(1n, m0, c)), ns), hsub_ns)
      +hsub_r = K.bool.and_r(K.Mem(ns, c), HpC.cnt.sub(Hp.Frs.nodes(rest, m0, Hp.Fd(1n, m0, c)), ns), hsub_ns)
      +ef1 = cp.same_f1_at(ns, m0, m, hf1, c, hm_ns)
      +hnb_c = K.bool.not_t(Hp.Fl(m0, c, Mc.F.build()), K.bool.and_l(Bool.not(Hp.Fl(m0, c, Mc.F.build())), cp.all_not_build(Hp.Frs.nodes(rest, m0, Hp.Fd(1n, m0, c)), m0), hnb))
      +hnb_r = K.bool.and_r(Bool.not(Hp.Fl(m0, c, Mc.F.build())), cp.all_not_build(Hp.Frs.nodes(rest, m0, Hp.Fd(1n, m0, c)), m0), hnb)
      +hf_b = K.bool.and_r(Bool.not(Hp.Fl(m0, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m0, c), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m0, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m0, c, Mc.F.known()), k) && Hp.V.held.at(x, st0, Hp.Fd(2n, m0, c), Hp.V.FK.depth(kind), a),
        Hp.V.frame.b(kind, x, st0, Hp.Fd(3n, m0, c), b), hfr0)
      +hf_5 = K.bool.and_l(Bool.not(Hp.Fl(m0, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m0, c), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m0, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m0, c, Mc.F.known()), k) && Hp.V.held.at(x, st0, Hp.Fd(2n, m0, c), Hp.V.FK.depth(kind), a),
        Hp.V.frame.b(kind, x, st0, Hp.Fd(3n, m0, c), b), hfr0)
      +hf_a = K.bool.and_r(Bool.not(Hp.Fl(m0, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m0, c), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m0, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m0, c, Mc.F.known()), k),
        Hp.V.held.at(x, st0, Hp.Fd(2n, m0, c), Hp.V.FK.depth(kind), a), hf_5)
      +hf_4 = K.bool.and_l(Bool.not(Hp.Fl(m0, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m0, c), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m0, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m0, c, Mc.F.known()), k),
        Hp.V.held.at(x, st0, Hp.Fd(2n, m0, c), Hp.V.FK.depth(kind), a), hf_5)
      +htg_eq = cp.u32_is_eq_ok(Hp.Tg(m0, c), A.FK.tag(kind),
        K.bool.and_r(Bool.not(Hp.Fl(m0, c, Mc.F.static())), U32.is_eq(Hp.Tg(m0, c), A.FK.tag(kind)),
          K.bool.and_l(Bool.not(Hp.Fl(m0, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m0, c), A.FK.tag(kind)), U32.is_eq(Hp.Qn(m0, c), Mc.Img.quan(q)),
            K.bool.and_l(Bool.not(Hp.Fl(m0, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m0, c), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m0, c), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m0, c, Mc.F.known()), k), hf_4))))
      +eptrs_k = cp.frame_ptrs_eq(kind, m0, c, htg_eq, hnb_c)
      +ho1 = cp.own_mono(x, st0, st, c, hnx, ho0)
      +hcell1 = cp.fix_is_cell_own(x, st, c, hf, ho1)
      +hf_4b = {(%Equal.sym(U32, Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c), ef0) :
        {Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) && U32.is_eq(U32.and(_, 63), A.FK.tag(kind)) &&
         U32.is_eq(U32.and(U32.shrn(_, 6n), 3), Mc.Img.quan(q)) && Hp.V.beq(U32.is_ne(U32.and(_, Mc.F.known()), 0), k) == True{} : Bool}; hf_4) :
        {Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k) == True{} : Bool}}
      cp.triple_use({Hp.Frs.go(rest, x, st, Hp.Fd(1n, m0, c)) == True{} : Bool}, {Hp.Frs.nodes(rest, Lg.St.cells(st), Hp.Fd(1n, m0, c)) == Hp.Frs.nodes(rest, Lg.St.cells(st0), Hp.Fd(1n, m0, c)) : List<&2, U32>}, {Hp.Frs.cells(rest, st, Hp.Fd(1n, m0, c)) == Hp.Frs.cells(rest, st0, Hp.Fd(1n, m0, c)) : List<&2, U32>}, Pair({Hp.Frs.go(Con{A.AF{kind, q, k, a, b}, rest}, x, st, c) == True{} : Bool}, Pair({Hp.Frs.nodes(Con{A.AF{kind, q, k, a, b}, rest}, Lg.St.cells(st), c) == Hp.Frs.nodes(Con{A.AF{kind, q, k, a, b}, rest}, Lg.St.cells(st0), c) : List<&2, U32>}, {Hp.Frs.cells(Con{A.AF{kind, q, k, a, b}, rest}, st, c) == Hp.Frs.cells(Con{A.AF{kind, q, k, a, b}, rest}, st0, c) : List<&2, U32>})),
        cp.preserve_frs_go(rest, x, st0, st, L0, ns, Hp.Fd(1n, m0, c), hf, hf0, hnx, hs, hf1, hsub_r, hrest, htl_in, hnb_r),
        hgo_r => enodes_r => ecells_r => (
          +hptrs_in_k = {(%eptrs_k : {Hp.V.all.in(Hp.V.cells.ptrs(_, st0), x, st0, L0) == True{} : Bool}; hptrs_in) :
            {Hp.V.all.in(Hp.V.cells.ptrs(Bool.pick(List<&2, U32>, U32.is_eq(A.FK.tag(kind), 38), [Hp.Fd(2n, m0, c), Hp.Fd(3n, m0, c)], [Hp.Fd(2n, m0, c)]), st0), x, st0, L0) == True{} : Bool}}
          cp.preserve_frs_kind(kind, q, k, a, b, rest, x, st0, st, L0, c, hnx, hs, hptrs_in_k, eptrs_k, eptrs, hf_a, hf_b, hf_4b, ef2, ef3, ef1, ho1, hcell1, hgo_r, enodes_r, ecells_r)))

# The first part of cp.preserve_frs_go.
def cp.preserve_frs_go.p1(fs: List<&2, A.AF>, +x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State, +L0: List<&2, U32>,
  +ns: List<&2, U32>, +c: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hf0: {Hp.Fix(x, st0) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(st0), Lg.St.next(st)) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), Lg.St.cells(st)),
  +hf1: cp.SameF1(ns, Lg.St.cells(st0), Lg.St.cells(st)),
  +hsub_ns: {HpC.cnt.sub(Hp.Frs.nodes(fs, Lg.St.cells(st0), c), ns) == True{} : Bool},
  +hgo: {Hp.Frs.go(fs, x, st0, c) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Frs.cells(fs, st0, c), x, st0, L0) == True{} : Bool},
  +hnb: {cp.all_not_build(Hp.Frs.nodes(fs, Lg.St.cells(st0), c), Lg.St.cells(st0)) == True{} : Bool}) ->
  {Hp.Frs.go(fs, x, st, c) == True{} : Bool}:
  cp.fst3({Hp.Frs.go(fs, x, st, c) == True{} : Bool}, {Hp.Frs.nodes(fs, Lg.St.cells(st), c) == Hp.Frs.nodes(fs, Lg.St.cells(st0), c) : List<&2, U32>}, {Hp.Frs.cells(fs, st, c) == Hp.Frs.cells(fs, st0, c) : List<&2, U32>}, cp.preserve_frs_go(fs, x, st0, st, L0, ns, c, hf, hf0, hnx, hs, hf1, hsub_ns, hgo, hin, hnb))

# The second part of cp.preserve_frs_go.
def cp.preserve_frs_go.p2(fs: List<&2, A.AF>, +x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State, +L0: List<&2, U32>,
  +ns: List<&2, U32>, +c: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hf0: {Hp.Fix(x, st0) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(st0), Lg.St.next(st)) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), Lg.St.cells(st)),
  +hf1: cp.SameF1(ns, Lg.St.cells(st0), Lg.St.cells(st)),
  +hsub_ns: {HpC.cnt.sub(Hp.Frs.nodes(fs, Lg.St.cells(st0), c), ns) == True{} : Bool},
  +hgo: {Hp.Frs.go(fs, x, st0, c) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Frs.cells(fs, st0, c), x, st0, L0) == True{} : Bool},
  +hnb: {cp.all_not_build(Hp.Frs.nodes(fs, Lg.St.cells(st0), c), Lg.St.cells(st0)) == True{} : Bool}) ->
  {Hp.Frs.nodes(fs, Lg.St.cells(st), c) == Hp.Frs.nodes(fs, Lg.St.cells(st0), c) : List<&2, U32>}:
  cp.snd3({Hp.Frs.go(fs, x, st, c) == True{} : Bool}, {Hp.Frs.nodes(fs, Lg.St.cells(st), c) == Hp.Frs.nodes(fs, Lg.St.cells(st0), c) : List<&2, U32>}, {Hp.Frs.cells(fs, st, c) == Hp.Frs.cells(fs, st0, c) : List<&2, U32>}, cp.preserve_frs_go(fs, x, st0, st, L0, ns, c, hf, hf0, hnx, hs, hf1, hsub_ns, hgo, hin, hnb))

# The third part of cp.preserve_frs_go.
def cp.preserve_frs_go.p3(fs: List<&2, A.AF>, +x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State, +L0: List<&2, U32>,
  +ns: List<&2, U32>, +c: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hf0: {Hp.Fix(x, st0) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(st0), Lg.St.next(st)) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), Lg.St.cells(st)),
  +hf1: cp.SameF1(ns, Lg.St.cells(st0), Lg.St.cells(st)),
  +hsub_ns: {HpC.cnt.sub(Hp.Frs.nodes(fs, Lg.St.cells(st0), c), ns) == True{} : Bool},
  +hgo: {Hp.Frs.go(fs, x, st0, c) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Frs.cells(fs, st0, c), x, st0, L0) == True{} : Bool},
  +hnb: {cp.all_not_build(Hp.Frs.nodes(fs, Lg.St.cells(st0), c), Lg.St.cells(st0)) == True{} : Bool}) ->
  {Hp.Frs.cells(fs, st, c) == Hp.Frs.cells(fs, st0, c) : List<&2, U32>}:
  cp.thd3({Hp.Frs.go(fs, x, st, c) == True{} : Bool}, {Hp.Frs.nodes(fs, Lg.St.cells(st), c) == Hp.Frs.nodes(fs, Lg.St.cells(st0), c) : List<&2, U32>}, {Hp.Frs.cells(fs, st, c) == Hp.Frs.cells(fs, st0, c) : List<&2, U32>}, cp.preserve_frs_go(fs, x, st0, st, L0, ns, c, hf, hf0, hnx, hs, hf1, hsub_ns, hgo, hin, hnb))

def cp.preserve_chs_go(es: List<&2, A.Ag>, +x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State, +L0: List<&2, U32>,
  +ns: List<&2, U32>, +ce: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hf0: {Hp.Fix(x, st0) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(st0), Lg.St.next(st)) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), Lg.St.cells(st)),
  +hf1: cp.SameF1(ns, Lg.St.cells(st0), Lg.St.cells(st)),
  +hsub_ns: {HpC.cnt.sub(Hp.Chs.nodes.go(es, Lg.St.cells(st0), ce), ns) == True{} : Bool},
  +hgo: {Hp.Chs.go(es, x, st0, ce) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(es, st0, ce), x, st0, L0) == True{} : Bool},
  +hnb: {cp.all_not_build(Hp.Chs.nodes.go(es, Lg.St.cells(st0), ce), Lg.St.cells(st0)) == True{} : Bool}) ->
  Pair({Hp.Chs.go(es, x, st, ce) == True{} : Bool},
       Pair({Hp.Chs.nodes.go(es, Lg.St.cells(st), ce) == Hp.Chs.nodes.go(es, Lg.St.cells(st0), ce) : List<&2, U32>},
            {Hp.Chs.cells.go(es, st, ce) == Hp.Chs.cells.go(es, st0, ce) : List<&2, U32>})):
  match es:
    case Nil{}:
      (hgo, ({==}, {==}))
    case Con{A.Ag{+q, +k, +t}, +rest}:
      +m0 = Lg.St.cells(st0)
      +m = Lg.St.cells(st)
      +h1 = K.bool.and_l(Hp.V.own(x, st0, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0)) &&
        Bool.not(Hp.Fl(m0, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m0, ce), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m0, ce), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m0, ce, Mc.F.known()), k) &&
        Hp.V.held.at(x, st0, Hp.Fd(2n, m0, ce), 0n, t), Hp.Chs.go(rest, x, st0, Hp.Fd(1n, m0, ce)), hgo)
      +hrest = K.bool.and_r(Hp.V.own(x, st0, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0)) &&
        Bool.not(Hp.Fl(m0, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m0, ce), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m0, ce), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m0, ce, Mc.F.known()), k) &&
        Hp.V.held.at(x, st0, Hp.Fd(2n, m0, ce), 0n, t), Hp.Chs.go(rest, x, st0, Hp.Fd(1n, m0, ce)), hgo)
      +ht0 = K.bool.and_r(Hp.V.own(x, st0, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0)) &&
        Bool.not(Hp.Fl(m0, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m0, ce), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m0, ce), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m0, ce, Mc.F.known()), k),
        Hp.V.held.at(x, st0, Hp.Fd(2n, m0, ce), 0n, t), h1)
      +h6 = K.bool.and_l(Hp.V.own(x, st0, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0)) &&
        Bool.not(Hp.Fl(m0, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m0, ce), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(m0, ce), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m0, ce, Mc.F.known()), k),
        Hp.V.held.at(x, st0, Hp.Fd(2n, m0, ce), 0n, t), h1)
      +hk_ok = K.bool.and_r(Hp.V.own(x, st0, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0)) && Bool.not(Hp.Fl(m0, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m0, ce), Mc.K.arg()) && U32.is_eq(Hp.Qn(m0, ce), Mc.Img.quan(q)),
        Hp.V.beq(Hp.Fl(m0, ce, Mc.F.known()), k), h6)
      +h5 = K.bool.and_l(Hp.V.own(x, st0, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0)) && Bool.not(Hp.Fl(m0, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m0, ce), Mc.K.arg()) && U32.is_eq(Hp.Qn(m0, ce), Mc.Img.quan(q)),
        Hp.V.beq(Hp.Fl(m0, ce, Mc.F.known()), k), h6)
      +hq_ok = K.bool.and_r(Hp.V.own(x, st0, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0)) && Bool.not(Hp.Fl(m0, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m0, ce), Mc.K.arg()),
        U32.is_eq(Hp.Qn(m0, ce), Mc.Img.quan(q)), h5)
      +h4 = K.bool.and_l(Hp.V.own(x, st0, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0)) && Bool.not(Hp.Fl(m0, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m0, ce), Mc.K.arg()),
        U32.is_eq(Hp.Qn(m0, ce), Mc.Img.quan(q)), h5)
      +htg_b = K.bool.and_r(Hp.V.own(x, st0, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0)) && Bool.not(Hp.Fl(m0, ce, Mc.F.static())),
        U32.is_eq(Hp.Tg(m0, ce), Mc.K.arg()), h4)
      +h3 = K.bool.and_l(Hp.V.own(x, st0, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0)) && Bool.not(Hp.Fl(m0, ce, Mc.F.static())),
        U32.is_eq(Hp.Tg(m0, ce), Mc.K.arg()), h4)
      +hns_b = K.bool.and_r(Hp.V.own(x, st0, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0)), Bool.not(Hp.Fl(m0, ce, Mc.F.static())), h3)
      +ho0 = K.bool.and_l(Hp.V.own(x, st0, ce), Cr.Cir.is_cell(ce, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0)),
        K.bool.and_l(Hp.V.own(x, st0, ce) && Cr.Cir.is_cell(ce, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0)), Bool.not(Hp.Fl(m0, ce, Mc.F.static())), h3))
      +hc_in = K.bool.and_l(Hp.V.in(x, st0, L0, ce),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m0, ce), st0), Hp.Chs.cells.go(rest, st0, Hp.Fd(1n, m0, ce))), x, st0, L0), hin)
      +hptrs_in = cp.all_in_append_l(Hp.V.cells.ptrs(Hp.Ptrs(m0, ce), st0), Hp.Chs.cells.go(rest, st0, Hp.Fd(1n, m0, ce)), x, st0, L0,
        K.bool.and_r(Hp.V.in(x, st0, L0, ce),
          Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m0, ce), st0), Hp.Chs.cells.go(rest, st0, Hp.Fd(1n, m0, ce))), x, st0, L0), hin))
      +htl_in = cp.all_in_append_r(Hp.V.cells.ptrs(Hp.Ptrs(m0, ce), st0), Hp.Chs.cells.go(rest, st0, Hp.Fd(1n, m0, ce)), x, st0, L0,
        K.bool.and_r(Hp.V.in(x, st0, L0, ce),
          Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m0, ce), st0), Hp.Chs.cells.go(rest, st0, Hp.Fd(1n, m0, ce))), x, st0, L0), hin))
      +hm_L0 = cp.mem_of_own_in(x, st0, L0, ce, hf0, ho0, hc_in)
      +hs_c = cp.same_in_at(L0, x, m0, m, hs, ce, K.bool.or_l(K.Mem(L0, ce), U32.is_le(ce, Hp.Cx.im(x)), hm_L0))
      +ef0 = HpV.agree.same.f0(m0, m, ce, hs_c)
      +ef2 = HpV.agree.same.f2(m0, m, ce, hs_c)
      +eptrs = cp.ptrs_of_same(m0, m, ce, hs_c)
      +hm_ns = K.bool.and_l(K.Mem(ns, ce), HpC.cnt.sub(Hp.Chs.nodes.go(rest, m0, Hp.Fd(1n, m0, ce)), ns), hsub_ns)
      +hsub_r = K.bool.and_r(K.Mem(ns, ce), HpC.cnt.sub(Hp.Chs.nodes.go(rest, m0, Hp.Fd(1n, m0, ce)), ns), hsub_ns)
      +ef1 = cp.same_f1_at(ns, m0, m, hf1, ce, hm_ns)
      +hnb_c = K.bool.not_t(Hp.Fl(m0, ce, Mc.F.build()), K.bool.and_l(Bool.not(Hp.Fl(m0, ce, Mc.F.build())), cp.all_not_build(Hp.Chs.nodes.go(rest, m0, Hp.Fd(1n, m0, ce)), m0), hnb))
      +hnb_r = K.bool.and_r(Bool.not(Hp.Fl(m0, ce, Mc.F.build())), cp.all_not_build(Hp.Chs.nodes.go(rest, m0, Hp.Fd(1n, m0, ce)), m0), hnb)
      +eptrs_arg = cp.arg_ptrs(m0, ce, cp.u32_is_eq_ok(Hp.Tg(m0, ce), Mc.K.arg(), htg_b), hnb_c)
      +ht_in = cp.all_in_append_l(Hp.V.cells(U32.to_nat(Lg.St.next(st0)), m0, Hp.Fd(2n, m0, ce)), [], x, st0, L0,
        (%eptrs_arg : {Hp.V.all.in(Hp.V.cells.ptrs(_, st0), x, st0, L0) == True{} : Bool}; hptrs_in))
      +ho1 = cp.own_mono(x, st0, st, ce, hnx, ho0)
      +hcell1 = cp.fix_is_cell_own(x, st, ce, hf, ho1)
      +hht = cp.held_at_mono.p1(x, st0, st, L0, Hp.Fd(2n, m0, ce), 0n, t, hnx, hs, ht_in, ht0)
      +ect = cp.held_at_mono.p2(x, st0, st, L0, Hp.Fd(2n, m0, ce), 0n, t, hnx, hs, ht_in, ht0)
      cp.triple_use({Hp.Chs.go(rest, x, st, Hp.Fd(1n, m0, ce)) == True{} : Bool}, {Hp.Chs.nodes.go(rest, Lg.St.cells(st), Hp.Fd(1n, m0, ce)) == Hp.Chs.nodes.go(rest, Lg.St.cells(st0), Hp.Fd(1n, m0, ce)) : List<&2, U32>}, {Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m0, ce)) == Hp.Chs.cells.go(rest, st0, Hp.Fd(1n, m0, ce)) : List<&2, U32>}, Pair({Hp.Chs.go(Con{A.Ag{q, k, t}, rest}, x, st, ce) == True{} : Bool}, Pair({Hp.Chs.nodes.go(Con{A.Ag{q, k, t}, rest}, Lg.St.cells(st), ce) == Hp.Chs.nodes.go(Con{A.Ag{q, k, t}, rest}, Lg.St.cells(st0), ce) : List<&2, U32>}, {Hp.Chs.cells.go(Con{A.Ag{q, k, t}, rest}, st, ce) == Hp.Chs.cells.go(Con{A.Ag{q, k, t}, rest}, st0, ce) : List<&2, U32>})),
        cp.preserve_chs_go(rest, x, st0, st, L0, ns, Hp.Fd(1n, m0, ce), hf, hf0, hnx, hs, hf1, hsub_r, hrest, htl_in, hnb_r),
        hgo_r => enodes_r => ecells_r => (
          +hc2 = K.bool.and_i(Hp.V.own(x, st, ce), Lg.St.is_cell(st, ce), ho1, hcell1)
          +hc3 = K.bool.and_i(Hp.V.own(x, st, ce) && Lg.St.is_cell(st, ce), Bool.not(Hp.Fl(m, ce, Mc.F.static())), hc2,
            (%Equal.sym(U32, Hp.Fd(0n, m, ce), Hp.Fd(0n, m0, ce), ef0) : {Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) == True{} : Bool}; hns_b))
          +hc4 = K.bool.and_i(Hp.V.own(x, st, ce) && Lg.St.is_cell(st, ce) && Bool.not(Hp.Fl(m, ce, Mc.F.static())), U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()), hc3,
            (%Equal.sym(U32, Hp.Fd(0n, m, ce), Hp.Fd(0n, m0, ce), ef0) : {U32.is_eq(U32.and(_, 63), Mc.K.arg()) == True{} : Bool}; htg_b))
          +hc5 = K.bool.and_i(Hp.V.own(x, st, ce) && Lg.St.is_cell(st, ce) && Bool.not(Hp.Fl(m, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()),
            U32.is_eq(Hp.Qn(m, ce), Mc.Img.quan(q)), hc4,
            (%Equal.sym(U32, Hp.Fd(0n, m, ce), Hp.Fd(0n, m0, ce), ef0) : {U32.is_eq(U32.and(U32.shrn(_, 6n), 3), Mc.Img.quan(q)) == True{} : Bool}; hq_ok))
          +hc6 = K.bool.and_i(Hp.V.own(x, st, ce) && Lg.St.is_cell(st, ce) && Bool.not(Hp.Fl(m, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, ce), Mc.Img.quan(q)),
            Hp.V.beq(Hp.Fl(m, ce, Mc.F.known()), k), hc5,
            (%Equal.sym(U32, Hp.Fd(0n, m, ce), Hp.Fd(0n, m0, ce), ef0) : {Hp.V.beq(U32.is_ne(U32.and(_, Mc.F.known()), 0), k) == True{} : Bool}; hk_ok))
          +hc7 = K.bool.and_i(Hp.V.own(x, st, ce) && Lg.St.is_cell(st, ce) && Bool.not(Hp.Fl(m, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, ce), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, ce, Mc.F.known()), k),
            Hp.V.held.at(x, st, Hp.Fd(2n, m, ce), 0n, t), hc6,
            (%Equal.sym(U32, Hp.Fd(2n, m, ce), Hp.Fd(2n, m0, ce), ef2) : {Hp.V.held.at(x, st, _, 0n, t) == True{} : Bool}; hht))
          +hgo1 = K.bool.and_i(Hp.V.own(x, st, ce) && Lg.St.is_cell(st, ce) && Bool.not(Hp.Fl(m, ce, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ce), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, ce), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, ce, Mc.F.known()), k) && Hp.V.held.at(x, st, Hp.Fd(2n, m, ce), 0n, t),
            Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, ce)), hc7,
            (%Equal.sym(U32, Hp.Fd(1n, m, ce), Hp.Fd(1n, m0, ce), ef1) : {Hp.Chs.go(rest, x, st, _) == True{} : Bool}; hgo_r))
          +ep_cells = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m, ce), st),
            Hp.V.cells.ptrs([Hp.Fd(2n, m0, ce)], st), Hp.V.cells.ptrs(Hp.Ptrs(m0, ce), st0),
            Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st), Hp.Ptrs(m, ce), [Hp.Fd(2n, m0, ce)],
              Equal.trans(List<&2, U32>, Hp.Ptrs(m, ce), Hp.Ptrs(m0, ce), [Hp.Fd(2n, m0, ce)], eptrs, eptrs_arg)),
            Equal.trans(List<&2, U32>,
              List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m0, ce)), []),
              List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st0)), m0, Hp.Fd(2n, m0, ce)), []),
              Hp.V.cells.ptrs(Hp.Ptrs(m0, ce), st0),
              Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, []),
                Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m0, ce)), Hp.V.cells(U32.to_nat(Lg.St.next(st0)), m0, Hp.Fd(2n, m0, ce)), ect),
              Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st0), [Hp.Fd(2n, m0, ce)], Hp.Ptrs(m0, ce),
                Equal.sym(List<&2, U32>, Hp.Ptrs(m0, ce), [Hp.Fd(2n, m0, ce)], eptrs_arg))))
          +enodes = Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{ce, z}, Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, ce)), Hp.Chs.nodes.go(rest, m0, Hp.Fd(1n, m0, ce)),
            Equal.trans(List<&2, U32>, Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, ce)), Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m0, ce)), Hp.Chs.nodes.go(rest, m0, Hp.Fd(1n, m0, ce)),
              Equal.cong(U32, List<&2, U32>, z => Hp.Chs.nodes.go(rest, m, z), Hp.Fd(1n, m, ce), Hp.Fd(1n, m0, ce), ef1), enodes_r))
          +ecells = Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{ce, z},
            List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, ce), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, ce))),
            List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m0, ce), st0), Hp.Chs.cells.go(rest, st0, Hp.Fd(1n, m0, ce))),
            Equal.trans(List<&2, U32>,
              List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, ce), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, ce))),
              List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m0, ce), st0), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, ce))),
              List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m0, ce), st0), Hp.Chs.cells.go(rest, st0, Hp.Fd(1n, m0, ce))),
              Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, ce))),
                Hp.V.cells.ptrs(Hp.Ptrs(m, ce), st), Hp.V.cells.ptrs(Hp.Ptrs(m0, ce), st0), ep_cells),
              Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m0, ce), st0), z),
                Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, ce)), Hp.Chs.cells.go(rest, st0, Hp.Fd(1n, m0, ce)),
                Equal.trans(List<&2, U32>, Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, ce)), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m0, ce)), Hp.Chs.cells.go(rest, st0, Hp.Fd(1n, m0, ce)),
                  Equal.cong(U32, List<&2, U32>, z => Hp.Chs.cells.go(rest, st, z), Hp.Fd(1n, m, ce), Hp.Fd(1n, m0, ce), ef1), ecells_r))))
          (hgo1, (enodes, ecells))))

# The first part of cp.preserve_chs_go.
def cp.preserve_chs_go.p1(es: List<&2, A.Ag>, +x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State, +L0: List<&2, U32>,
  +ns: List<&2, U32>, +ce: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hf0: {Hp.Fix(x, st0) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(st0), Lg.St.next(st)) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), Lg.St.cells(st)),
  +hf1: cp.SameF1(ns, Lg.St.cells(st0), Lg.St.cells(st)),
  +hsub_ns: {HpC.cnt.sub(Hp.Chs.nodes.go(es, Lg.St.cells(st0), ce), ns) == True{} : Bool},
  +hgo: {Hp.Chs.go(es, x, st0, ce) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(es, st0, ce), x, st0, L0) == True{} : Bool},
  +hnb: {cp.all_not_build(Hp.Chs.nodes.go(es, Lg.St.cells(st0), ce), Lg.St.cells(st0)) == True{} : Bool}) ->
  {Hp.Chs.go(es, x, st, ce) == True{} : Bool}:
  cp.fst3({Hp.Chs.go(es, x, st, ce) == True{} : Bool}, {Hp.Chs.nodes.go(es, Lg.St.cells(st), ce) == Hp.Chs.nodes.go(es, Lg.St.cells(st0), ce) : List<&2, U32>}, {Hp.Chs.cells.go(es, st, ce) == Hp.Chs.cells.go(es, st0, ce) : List<&2, U32>}, cp.preserve_chs_go(es, x, st0, st, L0, ns, ce, hf, hf0, hnx, hs, hf1, hsub_ns, hgo, hin, hnb))

# The second part of cp.preserve_chs_go.
def cp.preserve_chs_go.p2(es: List<&2, A.Ag>, +x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State, +L0: List<&2, U32>,
  +ns: List<&2, U32>, +ce: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hf0: {Hp.Fix(x, st0) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(st0), Lg.St.next(st)) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), Lg.St.cells(st)),
  +hf1: cp.SameF1(ns, Lg.St.cells(st0), Lg.St.cells(st)),
  +hsub_ns: {HpC.cnt.sub(Hp.Chs.nodes.go(es, Lg.St.cells(st0), ce), ns) == True{} : Bool},
  +hgo: {Hp.Chs.go(es, x, st0, ce) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(es, st0, ce), x, st0, L0) == True{} : Bool},
  +hnb: {cp.all_not_build(Hp.Chs.nodes.go(es, Lg.St.cells(st0), ce), Lg.St.cells(st0)) == True{} : Bool}) ->
  {Hp.Chs.nodes.go(es, Lg.St.cells(st), ce) == Hp.Chs.nodes.go(es, Lg.St.cells(st0), ce) : List<&2, U32>}:
  cp.snd3({Hp.Chs.go(es, x, st, ce) == True{} : Bool}, {Hp.Chs.nodes.go(es, Lg.St.cells(st), ce) == Hp.Chs.nodes.go(es, Lg.St.cells(st0), ce) : List<&2, U32>}, {Hp.Chs.cells.go(es, st, ce) == Hp.Chs.cells.go(es, st0, ce) : List<&2, U32>}, cp.preserve_chs_go(es, x, st0, st, L0, ns, ce, hf, hf0, hnx, hs, hf1, hsub_ns, hgo, hin, hnb))

# The third part of cp.preserve_chs_go.
def cp.preserve_chs_go.p3(es: List<&2, A.Ag>, +x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State, +L0: List<&2, U32>,
  +ns: List<&2, U32>, +ce: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hf0: {Hp.Fix(x, st0) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(st0), Lg.St.next(st)) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), Lg.St.cells(st)),
  +hf1: cp.SameF1(ns, Lg.St.cells(st0), Lg.St.cells(st)),
  +hsub_ns: {HpC.cnt.sub(Hp.Chs.nodes.go(es, Lg.St.cells(st0), ce), ns) == True{} : Bool},
  +hgo: {Hp.Chs.go(es, x, st0, ce) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(es, st0, ce), x, st0, L0) == True{} : Bool},
  +hnb: {cp.all_not_build(Hp.Chs.nodes.go(es, Lg.St.cells(st0), ce), Lg.St.cells(st0)) == True{} : Bool}) ->
  {Hp.Chs.cells.go(es, st, ce) == Hp.Chs.cells.go(es, st0, ce) : List<&2, U32>}:
  cp.thd3({Hp.Chs.go(es, x, st, ce) == True{} : Bool}, {Hp.Chs.nodes.go(es, Lg.St.cells(st), ce) == Hp.Chs.nodes.go(es, Lg.St.cells(st0), ce) : List<&2, U32>}, {Hp.Chs.cells.go(es, st, ce) == Hp.Chs.cells.go(es, st0, ce) : List<&2, U32>}, cp.preserve_chs_go(es, x, st0, st, L0, ns, ce, hf, hf0, hnx, hs, hf1, hsub_ns, hgo, hin, hnb))

def cp.sub_append_l(xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>,
  +h: {HpC.cnt.sub(List.append(&2, U32, xs, ys), zs) == True{} : Bool}) -> {HpC.cnt.sub(xs, zs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +xr}:
      K.bool.and_i(K.Mem(zs, x), HpC.cnt.sub(xr, zs),
        K.bool.and_l(K.Mem(zs, x), HpC.cnt.sub(List.append(&2, U32, xr, ys), zs), h),
        cp.sub_append_l(xr, ys, zs, K.bool.and_r(K.Mem(zs, x), HpC.cnt.sub(List.append(&2, U32, xr, ys), zs), h)))

def cp.sub_append_r(xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>,
  +h: {HpC.cnt.sub(List.append(&2, U32, xs, ys), zs) == True{} : Bool}) -> {HpC.cnt.sub(ys, zs) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+x, +xr}:
      cp.sub_append_r(xr, ys, zs, K.bool.and_r(K.Mem(zs, x), HpC.cnt.sub(List.append(&2, U32, xr, ys), zs), h))

def cp.all_not_build_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells,
  +h: {cp.all_not_build(List.append(&2, U32, xs, ys), m) == True{} : Bool}) -> {cp.all_not_build(xs, m) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +xr}:
      K.bool.and_i(Bool.not(Hp.Fl(m, x, Mc.F.build())), cp.all_not_build(xr, m),
        K.bool.and_l(Bool.not(Hp.Fl(m, x, Mc.F.build())), cp.all_not_build(List.append(&2, U32, xr, ys), m), h),
        cp.all_not_build_app_l(xr, ys, m, K.bool.and_r(Bool.not(Hp.Fl(m, x, Mc.F.build())), cp.all_not_build(List.append(&2, U32, xr, ys), m), h)))

def cp.all_not_build_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells,
  +h: {cp.all_not_build(List.append(&2, U32, xs, ys), m) == True{} : Bool}) -> {cp.all_not_build(ys, m) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+x, +xr}:
      cp.all_not_build_app_r(xr, ys, m, K.bool.and_r(Bool.not(Hp.Fl(m, x, Mc.F.build())), cp.all_not_build(List.append(&2, U32, xr, ys), m), h))

def cp.preserve_chs_all(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State, +L0: List<&2, U32>,
  +ns: List<&2, U32>,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hf0: {Hp.Fix(x, st0) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(st0), Lg.St.next(st)) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), Lg.St.cells(st)),
  +hf1: cp.SameF1(ns, Lg.St.cells(st0), Lg.St.cells(st)),
  +hsub_ns: {HpC.cnt.sub(Hp.Chs.nodes(chs, Lg.St.cells(st0)), ns) == True{} : Bool},
  +hall: {Hp.Chs.all(chs, x, st0) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells(chs, st0), x, st0, L0) == True{} : Bool},
  +hnb: {cp.all_not_build(Hp.Chs.nodes(chs, Lg.St.cells(st0)), Lg.St.cells(st0)) == True{} : Bool}) ->
  Pair({Hp.Chs.all(chs, x, st) == True{} : Bool},
       Pair({Hp.Chs.nodes(chs, Lg.St.cells(st)) == Hp.Chs.nodes(chs, Lg.St.cells(st0)) : List<&2, U32>},
            {Hp.Chs.cells(chs, st) == Hp.Chs.cells(chs, st0) : List<&2, U32>})):
  match chs:
    case Nil{}:
      ({==}, ({==}, {==}))
    case Con{Hp.Ch{+ce, +es}, +rest}:
      +m0 = Lg.St.cells(st0)
      +m = Lg.St.cells(st)
      +hgo = K.bool.and_l(Hp.Chs.go(es, x, st0, ce), Hp.Chs.all(rest, x, st0), hall)
      +hrest = K.bool.and_r(Hp.Chs.go(es, x, st0, ce), Hp.Chs.all(rest, x, st0), hall)
      +hsub1 = cp.sub_append_l(Hp.Chs.nodes.go(es, m0, ce), Hp.Chs.nodes(rest, m0), ns, hsub_ns)
      +hsub2 = cp.sub_append_r(Hp.Chs.nodes.go(es, m0, ce), Hp.Chs.nodes(rest, m0), ns, hsub_ns)
      +hin1 = cp.all_in_append_l(Hp.Chs.cells.go(es, st0, ce), Hp.Chs.cells(rest, st0), x, st0, L0, hin)
      +hin2 = cp.all_in_append_r(Hp.Chs.cells.go(es, st0, ce), Hp.Chs.cells(rest, st0), x, st0, L0, hin)
      +hnb1 = cp.all_not_build_app_l(Hp.Chs.nodes.go(es, m0, ce), Hp.Chs.nodes(rest, m0), m0, hnb)
      +hnb2 = cp.all_not_build_app_r(Hp.Chs.nodes.go(es, m0, ce), Hp.Chs.nodes(rest, m0), m0, hnb)
      +hgo1 = cp.preserve_chs_go.p1(es, x, st0, st, L0, ns, ce, hf, hf0, hnx, hs, hf1, hsub1, hgo, hin1, hnb1)
      +en1 = cp.preserve_chs_go.p2(es, x, st0, st, L0, ns, ce, hf, hf0, hnx, hs, hf1, hsub1, hgo, hin1, hnb1)
      +ec1 = cp.preserve_chs_go.p3(es, x, st0, st, L0, ns, ce, hf, hf0, hnx, hs, hf1, hsub1, hgo, hin1, hnb1)
      cp.triple_use({Hp.Chs.all(rest, x, st) == True{} : Bool}, {Hp.Chs.nodes(rest, Lg.St.cells(st)) == Hp.Chs.nodes(rest, Lg.St.cells(st0)) : List<&2, U32>}, {Hp.Chs.cells(rest, st) == Hp.Chs.cells(rest, st0) : List<&2, U32>}, Pair({Hp.Chs.all(Con{Hp.Ch{ce, es}, rest}, x, st) == True{} : Bool}, Pair({Hp.Chs.nodes(Con{Hp.Ch{ce, es}, rest}, Lg.St.cells(st)) == Hp.Chs.nodes(Con{Hp.Ch{ce, es}, rest}, Lg.St.cells(st0)) : List<&2, U32>}, {Hp.Chs.cells(Con{Hp.Ch{ce, es}, rest}, st) == Hp.Chs.cells(Con{Hp.Ch{ce, es}, rest}, st0) : List<&2, U32>})),
        cp.preserve_chs_all(rest, x, st0, st, L0, ns, hf, hf0, hnx, hs, hf1, hsub2, hrest, hin2, hnb2),
        hall2 => en2 => ec2 => (
          (K.bool.and_i(Hp.Chs.go(es, x, st, ce), Hp.Chs.all(rest, x, st), hgo1, hall2),
           (Equal.trans(List<&2, U32>,
              List.append(&2, U32, Hp.Chs.nodes.go(es, m, ce), Hp.Chs.nodes(rest, m)),
              List.append(&2, U32, Hp.Chs.nodes.go(es, m0, ce), Hp.Chs.nodes(rest, m)),
              List.append(&2, U32, Hp.Chs.nodes.go(es, m0, ce), Hp.Chs.nodes(rest, m0)),
              Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Chs.nodes(rest, m)), Hp.Chs.nodes.go(es, m, ce), Hp.Chs.nodes.go(es, m0, ce), en1),
              Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.nodes.go(es, m0, ce), z), Hp.Chs.nodes(rest, m), Hp.Chs.nodes(rest, m0), en2)),
            Equal.trans(List<&2, U32>,
              List.append(&2, U32, Hp.Chs.cells.go(es, st, ce), Hp.Chs.cells(rest, st)),
              List.append(&2, U32, Hp.Chs.cells.go(es, st0, ce), Hp.Chs.cells(rest, st)),
              List.append(&2, U32, Hp.Chs.cells.go(es, st0, ce), Hp.Chs.cells(rest, st0)),
              Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Chs.cells(rest, st)), Hp.Chs.cells.go(es, st, ce), Hp.Chs.cells.go(es, st0, ce), ec1),
              Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.cells.go(es, st0, ce), z), Hp.Chs.cells(rest, st), Hp.Chs.cells(rest, st0), ec2))))))

# The first part of cp.preserve_chs_all.
def cp.preserve_chs_all.p1(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State, +L0: List<&2, U32>,
  +ns: List<&2, U32>,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hf0: {Hp.Fix(x, st0) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(st0), Lg.St.next(st)) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), Lg.St.cells(st)),
  +hf1: cp.SameF1(ns, Lg.St.cells(st0), Lg.St.cells(st)),
  +hsub_ns: {HpC.cnt.sub(Hp.Chs.nodes(chs, Lg.St.cells(st0)), ns) == True{} : Bool},
  +hall: {Hp.Chs.all(chs, x, st0) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells(chs, st0), x, st0, L0) == True{} : Bool},
  +hnb: {cp.all_not_build(Hp.Chs.nodes(chs, Lg.St.cells(st0)), Lg.St.cells(st0)) == True{} : Bool}) ->
  {Hp.Chs.all(chs, x, st) == True{} : Bool}:
  cp.fst3({Hp.Chs.all(chs, x, st) == True{} : Bool}, {Hp.Chs.nodes(chs, Lg.St.cells(st)) == Hp.Chs.nodes(chs, Lg.St.cells(st0)) : List<&2, U32>}, {Hp.Chs.cells(chs, st) == Hp.Chs.cells(chs, st0) : List<&2, U32>}, cp.preserve_chs_all(chs, x, st0, st, L0, ns, hf, hf0, hnx, hs, hf1, hsub_ns, hall, hin, hnb))

# The second part of cp.preserve_chs_all.
def cp.preserve_chs_all.p2(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State, +L0: List<&2, U32>,
  +ns: List<&2, U32>,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hf0: {Hp.Fix(x, st0) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(st0), Lg.St.next(st)) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), Lg.St.cells(st)),
  +hf1: cp.SameF1(ns, Lg.St.cells(st0), Lg.St.cells(st)),
  +hsub_ns: {HpC.cnt.sub(Hp.Chs.nodes(chs, Lg.St.cells(st0)), ns) == True{} : Bool},
  +hall: {Hp.Chs.all(chs, x, st0) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells(chs, st0), x, st0, L0) == True{} : Bool},
  +hnb: {cp.all_not_build(Hp.Chs.nodes(chs, Lg.St.cells(st0)), Lg.St.cells(st0)) == True{} : Bool}) ->
  {Hp.Chs.nodes(chs, Lg.St.cells(st)) == Hp.Chs.nodes(chs, Lg.St.cells(st0)) : List<&2, U32>}:
  cp.snd3({Hp.Chs.all(chs, x, st) == True{} : Bool}, {Hp.Chs.nodes(chs, Lg.St.cells(st)) == Hp.Chs.nodes(chs, Lg.St.cells(st0)) : List<&2, U32>}, {Hp.Chs.cells(chs, st) == Hp.Chs.cells(chs, st0) : List<&2, U32>}, cp.preserve_chs_all(chs, x, st0, st, L0, ns, hf, hf0, hnx, hs, hf1, hsub_ns, hall, hin, hnb))

# The third part of cp.preserve_chs_all.
def cp.preserve_chs_all.p3(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State, +L0: List<&2, U32>,
  +ns: List<&2, U32>,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hf0: {Hp.Fix(x, st0) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(st0), Lg.St.next(st)) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), Lg.St.cells(st)),
  +hf1: cp.SameF1(ns, Lg.St.cells(st0), Lg.St.cells(st)),
  +hsub_ns: {HpC.cnt.sub(Hp.Chs.nodes(chs, Lg.St.cells(st0)), ns) == True{} : Bool},
  +hall: {Hp.Chs.all(chs, x, st0) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells(chs, st0), x, st0, L0) == True{} : Bool},
  +hnb: {cp.all_not_build(Hp.Chs.nodes(chs, Lg.St.cells(st0)), Lg.St.cells(st0)) == True{} : Bool}) ->
  {Hp.Chs.cells(chs, st) == Hp.Chs.cells(chs, st0) : List<&2, U32>}:
  cp.thd3({Hp.Chs.all(chs, x, st) == True{} : Bool}, {Hp.Chs.nodes(chs, Lg.St.cells(st)) == Hp.Chs.nodes(chs, Lg.St.cells(st0)) : List<&2, U32>}, {Hp.Chs.cells(chs, st) == Hp.Chs.cells(chs, st0) : List<&2, U32>}, cp.preserve_chs_all(chs, x, st0, st, L0, ns, hf, hf0, hnx, hs, hf1, hsub_ns, hall, hin, hnb))

def cp.all_static_of_same(ps: List<&2, U32>, +L0: List<&2, U32>, +x: Hp.Cx, +st0: Cr.Cir.State, +m: Cr.Cir.Cells,
  +hin: {Hp.V.all.in(ps, x, st0, L0) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), m),
  +has: {Hp.V.all.static(ps, Lg.St.cells(st0)) == True{} : Bool}) ->
  {Hp.V.all.static(ps, m) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +h1 = K.bool.and_l(Hp.V.in(x, st0, L0, p), Hp.V.all.in(rest, x, st0, L0), hin)
      +h2 = K.bool.and_r(Hp.V.in(x, st0, L0, p), Hp.V.all.in(rest, x, st0, L0), hin)
      +hs1 = K.bool.and_l(Hp.Fl(Lg.St.cells(st0), p, Mc.F.static()), Hp.V.all.static(rest, Lg.St.cells(st0)), has)
      +hs2 = K.bool.and_r(Hp.Fl(Lg.St.cells(st0), p, Mc.F.static()), Hp.V.all.static(rest, Lg.St.cells(st0)), has)
      +ef0 = HpV.agree.same.f0(Lg.St.cells(st0), m, p, cp.same_in_at(L0, x, Lg.St.cells(st0), m, hs, p, cp.in_to_mem_or_im(x, st0, L0, p, h1)))
      +hs1b = {(%Equal.sym(U32, Hp.Fd(0n, m, p), Hp.Fd(0n, Lg.St.cells(st0), p), ef0) : {U32.is_ne(U32.and(_, Mc.F.static()), 0) == True{} : Bool}; hs1) :
        {Hp.Fl(m, p, Mc.F.static()) == True{} : Bool}}
      K.bool.and_i(Hp.Fl(m, p, Mc.F.static()), Hp.V.all.static(rest, m), hs1b, cp.all_static_of_same(rest, L0, x, st0, m, h2, hs, hs2))

def cp.preserve_cov_L0(cs: List<&2, U32>, +L0: List<&2, U32>, +x: Hp.Cx, +st0: Cr.Cir.State, +m: Cr.Cir.Cells,
  +hs_list: List<&2, U32>,
  +hsub: {HpC.cnt.sub(cs, L0) == True{} : Bool},
  +hclo0: {Hp.Clo(x, st0, L0) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), m),
  +hcov: {Hp.Cov.go(cs, Lg.St.cells(st0), hs_list) == True{} : Bool}) ->
  Pair({Hp.Cov.go(cs, m, hs_list) == True{} : Bool}, {Hp.V.stat(cs, m) == Hp.V.stat(cs, Lg.St.cells(st0)) : Nat}):
  match cs:
    case Nil{}:
      ({==}, {==})
    case Con{+c, +rest}:
      +m0 = Lg.St.cells(st0)
      +hm = K.bool.and_l(K.Mem(L0, c), HpC.cnt.sub(rest, L0), hsub)
      +hr = K.bool.and_r(K.Mem(L0, c), HpC.cnt.sub(rest, L0), hsub)
      +h1 = K.bool.and_l(Bool.not(Hp.Fl(m0, c, Mc.F.build())) && (Hp.Fl(m0, c, Mc.F.static()) || K.Mem(hs_list, c)) && Hp.V.st.ok(m0, c),
        Hp.Cov.go(rest, m0, hs_list), hcov)
      +hrest = K.bool.and_r(Bool.not(Hp.Fl(m0, c, Mc.F.build())) && (Hp.Fl(m0, c, Mc.F.static()) || K.Mem(hs_list, c)) && Hp.V.st.ok(m0, c),
        Hp.Cov.go(rest, m0, hs_list), hcov)
      +hnb = K.bool.and_l(Bool.not(Hp.Fl(m0, c, Mc.F.build())), Hp.Fl(m0, c, Mc.F.static()) || K.Mem(hs_list, c),
        K.bool.and_l(Bool.not(Hp.Fl(m0, c, Mc.F.build())) && (Hp.Fl(m0, c, Mc.F.static()) || K.Mem(hs_list, c)), Hp.V.st.ok(m0, c), h1))
      +hsh = K.bool.and_r(Bool.not(Hp.Fl(m0, c, Mc.F.build())), Hp.Fl(m0, c, Mc.F.static()) || K.Mem(hs_list, c),
        K.bool.and_l(Bool.not(Hp.Fl(m0, c, Mc.F.build())) && (Hp.Fl(m0, c, Mc.F.static()) || K.Mem(hs_list, c)), Hp.V.st.ok(m0, c), h1))
      +hst = K.bool.and_r(Bool.not(Hp.Fl(m0, c, Mc.F.build())) && (Hp.Fl(m0, c, Mc.F.static()) || K.Mem(hs_list, c)), Hp.V.st.ok(m0, c), h1)
      +hs_c = cp.same_in_at(L0, x, m0, m, hs, c, K.bool.or_l(K.Mem(L0, c), U32.is_le(c, Hp.Cx.im(x)), hm))
      +ef0 = HpV.agree.same.f0(m0, m, c, hs_c)
      +eptrs = cp.ptrs_of_same(m0, m, c, hs_c)
      +hnb2 = {(%Equal.sym(U32, Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c), ef0) : {Bool.not(U32.is_ne(U32.and(_, Mc.F.build()), 0)) == True{} : Bool}; hnb) :
        {Bool.not(Hp.Fl(m, c, Mc.F.build())) == True{} : Bool}}
      +hsh2 = {(%Equal.sym(U32, Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c), ef0) : {U32.is_ne(U32.and(_, Mc.F.static()), 0) || K.Mem(hs_list, c) == True{} : Bool}; hsh) :
        {Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs_list, c) == True{} : Bool}}
      +hptrs_in = HpC.cnt.clo_go.mem(L0, x, st0, L0, c, hclo0, hm)
      +hst2 = cp.or_elim(Bool.not(Hp.Fl(m0, c, Mc.F.static())),
        Hp.V.all.static(Hp.Ptrs(m0, c), m0) && (Bool.not(U32.is_zero(Hp.Tg(m0, c))) || Bool.not(U32.is_zero(Hp.Fv(m0, c)))),
        {Hp.V.st.ok(m, c) == True{} : Bool}, hst,
        hns => K.bool.or_l(Bool.not(Hp.Fl(m, c, Mc.F.static())),
          Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c)))),
          (%Equal.sym(U32, Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c), ef0) : {Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) == True{} : Bool}; hns)),
        has => K.bool.or_r(Bool.not(Hp.Fl(m, c, Mc.F.static())),
          Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c)))),
          K.bool.and_i(Hp.V.all.static(Hp.Ptrs(m, c), m), Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))),
            (%Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), Hp.Ptrs(m0, c), eptrs) : {Hp.V.all.static(_, m) == True{} : Bool};
             cp.all_static_of_same(Hp.Ptrs(m0, c), L0, x, st0, m, hptrs_in, hs,
               K.bool.and_l(Hp.V.all.static(Hp.Ptrs(m0, c), m0), Bool.not(U32.is_zero(Hp.Tg(m0, c))) || Bool.not(U32.is_zero(Hp.Fv(m0, c))), has))),
            (%Equal.sym(U32, Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c), ef0) :
              {Bool.not(U32.is_zero(U32.and(_, 63))) || Bool.not(U32.is_zero(U32.shrn(_, 13n))) == True{} : Bool};
             K.bool.and_r(Hp.V.all.static(Hp.Ptrs(m0, c), m0), Bool.not(U32.is_zero(Hp.Tg(m0, c))) || Bool.not(U32.is_zero(Hp.Fv(m0, c))), has)))))
      +efl = Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c), ef0)
      cp.pair_use({Hp.Cov.go(rest, m, hs_list) == True{} : Bool}, {Hp.V.stat(rest, m) == Hp.V.stat(rest, Lg.St.cells(st0)) : Nat}, Pair({Hp.Cov.go(Con{c, rest}, m, hs_list) == True{} : Bool}, {Hp.V.stat(Con{c, rest}, m) == Hp.V.stat(Con{c, rest}, Lg.St.cells(st0)) : Nat}),
        cp.preserve_cov_L0(rest, L0, x, st0, m, hs_list, hr, hclo0, hs, hrest),
        hcov_r => estat_r => (
          (K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs_list, c)) && Hp.V.st.ok(m, c),
             Hp.Cov.go(rest, m, hs_list),
             K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs_list, c)), Hp.V.st.ok(m, c),
               K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs_list, c), hnb2, hsh2), hst2),
             hcov_r),
           Equal.trans(Nat, Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m)),
             Nat.add(Bool.pick(Nat, Hp.Fl(m0, c, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m)),
             Nat.add(Bool.pick(Nat, Hp.Fl(m0, c, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m0)),
             Equal.cong(Bool, Nat, z => Nat.add(Bool.pick(Nat, z, 1n, 0n), Hp.V.stat(rest, m)), Hp.Fl(m, c, Mc.F.static()), Hp.Fl(m0, c, Mc.F.static()), efl),
             Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m0, c, Mc.F.static()), 1n, 0n), z), Hp.V.stat(rest, m), Hp.V.stat(rest, m0), estat_r)))))

# The first part of cp.preserve_cov_L0.
def cp.preserve_cov_L0.p1(cs: List<&2, U32>, +L0: List<&2, U32>, +x: Hp.Cx, +st0: Cr.Cir.State, +m: Cr.Cir.Cells,
  +hs_list: List<&2, U32>,
  +hsub: {HpC.cnt.sub(cs, L0) == True{} : Bool},
  +hclo0: {Hp.Clo(x, st0, L0) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), m),
  +hcov: {Hp.Cov.go(cs, Lg.St.cells(st0), hs_list) == True{} : Bool}) ->
  {Hp.Cov.go(cs, m, hs_list) == True{} : Bool}:
  cp.fst({Hp.Cov.go(cs, m, hs_list) == True{} : Bool}, {Hp.V.stat(cs, m) == Hp.V.stat(cs, Lg.St.cells(st0)) : Nat}, cp.preserve_cov_L0(cs, L0, x, st0, m, hs_list, hsub, hclo0, hs, hcov))

# The second part of cp.preserve_cov_L0.
def cp.preserve_cov_L0.p2(cs: List<&2, U32>, +L0: List<&2, U32>, +x: Hp.Cx, +st0: Cr.Cir.State, +m: Cr.Cir.Cells,
  +hs_list: List<&2, U32>,
  +hsub: {HpC.cnt.sub(cs, L0) == True{} : Bool},
  +hclo0: {Hp.Clo(x, st0, L0) == True{} : Bool},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), m),
  +hcov: {Hp.Cov.go(cs, Lg.St.cells(st0), hs_list) == True{} : Bool}) ->
  {Hp.V.stat(cs, m) == Hp.V.stat(cs, Lg.St.cells(st0)) : Nat}:
  cp.snd({Hp.Cov.go(cs, m, hs_list) == True{} : Bool}, {Hp.V.stat(cs, m) == Hp.V.stat(cs, Lg.St.cells(st0)) : Nat}, cp.preserve_cov_L0(cs, L0, x, st0, m, hs_list, hsub, hclo0, hs, hcov))

def cp.outer_nodes(+fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State) -> List<&2, U32>:
  List.append(&2, U32, Hp.Frs.nodes(fs, Lg.St.cells(st0), Lg.St.reg(st0, Mc.R.sp())), Hp.Chs.nodes(chs, Lg.St.cells(st0)))

def cp.outer_nodes_info(+x: Hp.Cx, +st0: Cr.Cir.State, +L0: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hh: {Hp.H(x, st0, L0, rs, fs, chs) == True{} : Bool}) ->
  Pair({HpC.cnt.sub(cp.outer_nodes(fs, chs, st0), L0) == True{} : Bool},
       {cp.all_tg_ge25(cp.outer_nodes(fs, chs, st0), Lg.St.cells(st0)) == True{} : Bool}):
  +m0 = Lg.St.cells(st0)
  +hf0 = K.bool.and_r(Hp.Part(x, st0, L0), Hp.Fix(x, st0), HpC.cnt.h.room(x, st0, L0, rs, fs, chs, hh))
  +hfrs0 = HpC.cnt.h.frs(x, st0, L0, rs, fs, chs, hh)
  +hchs0 = HpC.cnt.h.chs(x, st0, L0, rs, fs, chs, hh)
  +hcov0 = HpC.cnt.h.cov(x, st0, L0, rs, fs, chs, hh)
  +hall_in = HpV.view.bool.and3_2(Hp.Cov.go(L0, m0, Hp.V.held(st0, rs, fs, chs)),
    Hp.V.all.in(Hp.V.held(st0, rs, fs, chs), x, st0, L0), Nat.is_le(Hp.V.stat(L0, m0), 6144n), hcov0)
  +hfc_in = cp.all_in_append_r(Hp.Rts.cells(rs, st0), List.append(&2, U32, Hp.Frs.cells(fs, st0, Lg.St.reg(st0, Mc.R.sp())), Hp.Chs.cells(chs, st0)), x, st0, L0, hall_in)
  +hfrs_in = cp.all_in_append_l(Hp.Frs.cells(fs, st0, Lg.St.reg(st0, Mc.R.sp())), Hp.Chs.cells(chs, st0), x, st0, L0, hfc_in)
  +hchs_in = cp.all_in_append_r(Hp.Frs.cells(fs, st0, Lg.St.reg(st0, Mc.R.sp())), Hp.Chs.cells(chs, st0), x, st0, L0, hfc_in)
  +hsub_f = cp.frs_nodes_info.p1(fs, x, st0, L0, Lg.St.reg(st0, Mc.R.sp()), hf0, K.bool.and_l(Hp.Frs.go(fs, x, st0, Lg.St.reg(st0, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m0, Lg.St.reg(st0, Mc.R.sp()))), hfrs0), hfrs_in)
  +hge_f = cp.frs_nodes_info.p2(fs, x, st0, L0, Lg.St.reg(st0, Mc.R.sp()), hf0, K.bool.and_l(Hp.Frs.go(fs, x, st0, Lg.St.reg(st0, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m0, Lg.St.reg(st0, Mc.R.sp()))), hfrs0), hfrs_in)
  +hsub_c = cp.chs_all_info.p1(chs, x, st0, L0, hf0, K.bool.and_l(Hp.Chs.all(chs, x, st0), Hp.V.nodup(Hp.Chs.nodes(chs, m0)), hchs0), hchs_in)
  +hge_c = cp.chs_all_info.p2(chs, x, st0, L0, hf0, K.bool.and_l(Hp.Chs.all(chs, x, st0), Hp.V.nodup(Hp.Chs.nodes(chs, m0)), hchs0), hchs_in)
  (cp.sub_append(Hp.Frs.nodes(fs, m0, Lg.St.reg(st0, Mc.R.sp())), Hp.Chs.nodes(chs, m0), L0, hsub_f, hsub_c),
   cp.all_tg_ge25_append(Hp.Frs.nodes(fs, m0, Lg.St.reg(st0, Mc.R.sp())), Hp.Chs.nodes(chs, m0), m0, hge_f, hge_c))

# The first part of cp.outer_nodes_info.
def cp.outer_nodes_info.p1(+x: Hp.Cx, +st0: Cr.Cir.State, +L0: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hh: {Hp.H(x, st0, L0, rs, fs, chs) == True{} : Bool}) ->
  {HpC.cnt.sub(cp.outer_nodes(fs, chs, st0), L0) == True{} : Bool}:
  cp.fst({HpC.cnt.sub(cp.outer_nodes(fs, chs, st0), L0) == True{} : Bool}, {cp.all_tg_ge25(cp.outer_nodes(fs, chs, st0), Lg.St.cells(st0)) == True{} : Bool}, cp.outer_nodes_info(x, st0, L0, rs, fs, chs, hh))

def cp.preserve_outer(+x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State, +L0: List<&2, U32>, +L2: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hh: {Hp.H(x, st0, L0, rs, fs, chs) == True{} : Bool},
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hsub: {HpC.cnt.sub(L0, L2) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(st0), Lg.St.next(st)) == True{} : Bool},
  +esp: {Lg.St.reg(st, Mc.R.sp()) == Lg.St.reg(st0, Mc.R.sp()) : U32},
  +hs: cp.SameIn(L0, x, Lg.St.cells(st0), Lg.St.cells(st)),
  +hf1: cp.SameF1(cp.outer_nodes(fs, chs, st0), Lg.St.cells(st0), Lg.St.cells(st))) ->
  Pair({Hp.Rts(rs, x, st) == True{} : Bool},
    Pair({Hp.Frs(fs, x, st) == True{} : Bool},
      Pair({Hp.Chs(chs, x, st) == True{} : Bool},
        Pair({Hp.V.held(st, rs, fs, chs) == Hp.V.held(st0, rs, fs, chs) : List<&2, U32>},
          Pair({Hp.Cov.go(L0, Lg.St.cells(st), Hp.V.held(st0, rs, fs, chs)) == True{} : Bool},
            Pair({Hp.V.all.in(Hp.V.held(st0, rs, fs, chs), x, st, L2) == True{} : Bool},
                 {Hp.V.stat(L0, Lg.St.cells(st)) == Hp.V.stat(L0, Lg.St.cells(st0)) : Nat})))))):
  +m0 = Lg.St.cells(st0)
  +m = Lg.St.cells(st)
  +sp0 = Lg.St.reg(st0, Mc.R.sp())
  +ns = cp.outer_nodes(fs, chs, st0)
  +hf0 = K.bool.and_r(Hp.Part(x, st0, L0), Hp.Fix(x, st0), HpC.cnt.h.room(x, st0, L0, rs, fs, chs, hh))
  +hclo0 = HpC.cnt.h.clo(x, st0, L0, rs, fs, chs, hh)
  +hrts0 = HpC.cnt.h.rts(x, st0, L0, rs, fs, chs, hh)
  +hfrs0 = HpC.cnt.h.frs(x, st0, L0, rs, fs, chs, hh)
  +hchs0 = HpC.cnt.h.chs(x, st0, L0, rs, fs, chs, hh)
  +hcov0 = HpC.cnt.h.cov(x, st0, L0, rs, fs, chs, hh)
  +hcov_go0 = HpV.view.bool.and3_1(Hp.Cov.go(L0, m0, Hp.V.held(st0, rs, fs, chs)),
    Hp.V.all.in(Hp.V.held(st0, rs, fs, chs), x, st0, L0), Nat.is_le(Hp.V.stat(L0, m0), 6144n), hcov0)
  +hall_in0 = HpV.view.bool.and3_2(Hp.Cov.go(L0, m0, Hp.V.held(st0, rs, fs, chs)),
    Hp.V.all.in(Hp.V.held(st0, rs, fs, chs), x, st0, L0), Nat.is_le(Hp.V.stat(L0, m0), 6144n), hcov0)
  +hrts_in = cp.all_in_append_l(Hp.Rts.cells(rs, st0), List.append(&2, U32, Hp.Frs.cells(fs, st0, sp0), Hp.Chs.cells(chs, st0)), x, st0, L0, hall_in0)
  +hfc_in = cp.all_in_append_r(Hp.Rts.cells(rs, st0), List.append(&2, U32, Hp.Frs.cells(fs, st0, sp0), Hp.Chs.cells(chs, st0)), x, st0, L0, hall_in0)
  +hfrs_in = cp.all_in_append_l(Hp.Frs.cells(fs, st0, sp0), Hp.Chs.cells(chs, st0), x, st0, L0, hfc_in)
  +hchs_in = cp.all_in_append_r(Hp.Frs.cells(fs, st0, sp0), Hp.Chs.cells(chs, st0), x, st0, L0, hfc_in)
  +hsub_ns = HpC.cnt.sub.refl(ns)
  +hsub_f = cp.sub_append_l(Hp.Frs.nodes(fs, m0, sp0), Hp.Chs.nodes(chs, m0), ns, hsub_ns)
  +hsub_c = cp.sub_append_r(Hp.Frs.nodes(fs, m0, sp0), Hp.Chs.nodes(chs, m0), ns, hsub_ns)
  +hsub_L0 = cp.outer_nodes_info.p1(x, st0, L0, rs, fs, chs, hh)
  +hnb_ns = cp.all_not_build_of_cov(ns, L0, m0, Hp.V.held(st0, rs, fs, chs), hsub_L0, hcov_go0)
  +hnb_f = cp.all_not_build_app_l(Hp.Frs.nodes(fs, m0, sp0), Hp.Chs.nodes(chs, m0), m0, hnb_ns)
  +hnb_c = cp.all_not_build_app_r(Hp.Frs.nodes(fs, m0, sp0), Hp.Chs.nodes(chs, m0), m0, hnb_ns)
  +hrts1 = cp.preserve_rts.p1(rs, x, st0, st, L0, hf, hnx, hs, hrts0, hrts_in)
  +erts_c = cp.preserve_rts.p2(rs, x, st0, st, L0, hf, hnx, hs, hrts0, hrts_in)
  +hfrs_go1 = cp.preserve_frs_go.p1(fs, x, st0, st, L0, ns, sp0, hf, hf0, hnx, hs, hf1, hsub_f, K.bool.and_l(Hp.Frs.go(fs, x, st0, sp0), Hp.V.nodup(Hp.Frs.nodes(fs, m0, sp0)), hfrs0), hfrs_in, hnb_f)
  +efrs_n = cp.preserve_frs_go.p2(fs, x, st0, st, L0, ns, sp0, hf, hf0, hnx, hs, hf1, hsub_f, K.bool.and_l(Hp.Frs.go(fs, x, st0, sp0), Hp.V.nodup(Hp.Frs.nodes(fs, m0, sp0)), hfrs0), hfrs_in, hnb_f)
  +efrs_c = cp.preserve_frs_go.p3(fs, x, st0, st, L0, ns, sp0, hf, hf0, hnx, hs, hf1, hsub_f, K.bool.and_l(Hp.Frs.go(fs, x, st0, sp0), Hp.V.nodup(Hp.Frs.nodes(fs, m0, sp0)), hfrs0), hfrs_in, hnb_f)
  +hchs_all1 = cp.preserve_chs_all.p1(chs, x, st0, st, L0, ns, hf, hf0, hnx, hs, hf1, hsub_c, K.bool.and_l(Hp.Chs.all(chs, x, st0), Hp.V.nodup(Hp.Chs.nodes(chs, m0)), hchs0), hchs_in, hnb_c)
  +echs_n = cp.preserve_chs_all.p2(chs, x, st0, st, L0, ns, hf, hf0, hnx, hs, hf1, hsub_c, K.bool.and_l(Hp.Chs.all(chs, x, st0), Hp.V.nodup(Hp.Chs.nodes(chs, m0)), hchs0), hchs_in, hnb_c)
  +echs_c = cp.preserve_chs_all.p3(chs, x, st0, st, L0, ns, hf, hf0, hnx, hs, hf1, hsub_c, K.bool.and_l(Hp.Chs.all(chs, x, st0), Hp.V.nodup(Hp.Chs.nodes(chs, m0)), hchs0), hchs_in, hnb_c)
  +hcov1 = cp.preserve_cov_L0.p1(L0, L0, x, st0, m, Hp.V.held(st0, rs, fs, chs), HpC.cnt.sub.refl(L0), hclo0, hs, hcov_go0)
  +estat1 = cp.preserve_cov_L0.p2(L0, L0, x, st0, m, Hp.V.held(st0, rs, fs, chs), HpC.cnt.sub.refl(L0), hclo0, hs, hcov_go0)
  +hfrs_nd = {(%Equal.sym(List<&2, U32>, Hp.Frs.nodes(fs, m, sp0), Hp.Frs.nodes(fs, m0, sp0), efrs_n) : {Hp.V.nodup(_) == True{} : Bool};
    K.bool.and_r(Hp.Frs.go(fs, x, st0, sp0), Hp.V.nodup(Hp.Frs.nodes(fs, m0, sp0)), hfrs0)) : {Hp.V.nodup(Hp.Frs.nodes(fs, m, sp0)) == True{} : Bool}}
  +hfrs1 = {(%Equal.sym(U32, Lg.St.reg(st, Mc.R.sp()), sp0, esp) : {Hp.Frs.go(fs, x, st, _) && Hp.V.nodup(Hp.Frs.nodes(fs, m, _)) == True{} : Bool};
    K.bool.and_i(Hp.Frs.go(fs, x, st, sp0), Hp.V.nodup(Hp.Frs.nodes(fs, m, sp0)), hfrs_go1, hfrs_nd)) : {Hp.Frs(fs, x, st) == True{} : Bool}}
  +hchs_nd = {(%Equal.sym(List<&2, U32>, Hp.Chs.nodes(chs, m), Hp.Chs.nodes(chs, m0), echs_n) : {Hp.V.nodup(_) == True{} : Bool};
    K.bool.and_r(Hp.Chs.all(chs, x, st0), Hp.V.nodup(Hp.Chs.nodes(chs, m0)), hchs0)) : {Hp.V.nodup(Hp.Chs.nodes(chs, m)) == True{} : Bool}}
  +hchs1 = K.bool.and_i(Hp.Chs.all(chs, x, st), Hp.V.nodup(Hp.Chs.nodes(chs, m)), hchs_all1, hchs_nd)
  +efrs_c_sp = Equal.trans(List<&2, U32>, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Frs.cells(fs, st, sp0), Hp.Frs.cells(fs, st0, sp0),
    Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(fs, st, z), Lg.St.reg(st, Mc.R.sp()), sp0, esp), efrs_c)
  +efc = Equal.trans(List<&2, U32>,
    List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)),
    List.append(&2, U32, Hp.Frs.cells(fs, st0, sp0), Hp.Chs.cells(chs, st)),
    List.append(&2, U32, Hp.Frs.cells(fs, st0, sp0), Hp.Chs.cells(chs, st0)),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Chs.cells(chs, st)),
      Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Frs.cells(fs, st0, sp0), efrs_c_sp),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Frs.cells(fs, st0, sp0), z),
      Hp.Chs.cells(chs, st), Hp.Chs.cells(chs, st0), echs_c))
  +eheld = Equal.trans(List<&2, U32>,
    Hp.V.held(st, rs, fs, chs),
    List.append(&2, U32, Hp.Rts.cells(rs, st0), List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st))),
    Hp.V.held(st0, rs, fs, chs),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st))),
      Hp.Rts.cells(rs, st), Hp.Rts.cells(rs, st0), erts_c),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Rts.cells(rs, st0), z),
      List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)),
      List.append(&2, U32, Hp.Frs.cells(fs, st0, sp0), Hp.Chs.cells(chs, st0)), efc))
  +hall_in1 = cp.all_in_mono(Hp.V.held(st0, rs, fs, chs), L0, L2, x, st0, st, hsub, hs, hall_in0)
  (hrts1, (hfrs1, (hchs1, (eheld, (hcov1, (hall_in1, estat1))))))

# =============================================================================
# Section 5: The call of FN.copy from the machine's frame
# =============================================================================
#
# The helper functions run in their own frames. Their invariants speak of the
# heap with the caller's registers in place (cp.with_regs(st2, regs of st)).

def cp.and6_i(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, f: Bool,
  +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}, +hc: {c == True{} : Bool},
  +hd: {d == True{} : Bool}, +he: {e == True{} : Bool}, +hf: {f == True{} : Bool}) ->
  {a && b && c && d && e && f == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {_ && b && c && d && e && f == True{} : Bool}
  %Equal.sym(Bool, b, True{}, hb) : {True{} && _ && c && d && e && f == True{} : Bool}
  %Equal.sym(Bool, c, True{}, hc) : {True{} && True{} && _ && d && e && f == True{} : Bool}
  %Equal.sym(Bool, d, True{}, hd) : {True{} && True{} && True{} && _ && e && f == True{} : Bool}
  %Equal.sym(Bool, e, True{}, he) : {True{} && True{} && True{} && True{} && _ && f == True{} : Bool}
  %Equal.sym(Bool, f, True{}, hf) : {True{} && True{} && True{} && True{} && True{} && _ == True{} : Bool}
  {==}

def cp.and6_e(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, f: Bool,
  +h: {a && b && c && d && e && f == True{} : Bool}, -G: Type,
  k: @+ha: {a == True{} : Bool} -> @+hb: {b == True{} : Bool} -> @+hc: {c == True{} : Bool} ->
    @+hd: {d == True{} : Bool} -> @+he: {e == True{} : Bool} -> @+hf: {f == True{} : Bool} -> G) -> G:
  match a:
    case False{}:
      K.bool.ff(G, h)
    case True{}:
      match b:
        case False{}:
          K.bool.ff(G, h)
        case True{}:
          match c:
            case False{}:
              K.bool.ff(G, h)
            case True{}:
              match d:
                case False{}:
                  K.bool.ff(G, h)
                case True{}:
                  match e:
                    case False{}:
                      K.bool.ff(G, h)
                    case True{}:
                      match f:
                        case False{}:
                          K.bool.ff(G, h)
                        case True{}:
                          k({==}, {==}, {==}, {==}, {==}, {==})

def cp.fn_body(f: Cr.Cir.Func) -> Cr.Cir.Stmt:
  match f:
    case Cr.Cir.Func{_, _, b, _, _}:
      b

# the law's post, of the machine's state st2
def cp.CopyQ(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +t: Bk.Term, +ce: U32, +es: List<&2, A.Ag>, +st2: Cr.Cir.State) -> Type:
  &n:U32 -> &L2:List<&2, U32> -> {I.Mb.is(Lg.Reg(st2, Mc.R.n()), n) &&
    Hp.H(x, st2, L2, Con{Hp.Rt{n, 0n, A.AM.copy(t, es)}, rs}, fs, Con{Hp.Ch{ce, es}, chs}) &&
    R.Kept(st, st2, L, [Mc.R.n()]) &&
    Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L), R.Copy.cells(t))) &&
    R.Hw(st, st2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), Nat.add(1n, R.Copy.cells(t)))) &&
    Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool}

# the end of a helper's body, in the state st2 of its frame, with st the
# machine's state at the call: the result n (nonzero) and H with the new root,
# under the machine's registers
def cp.FOk(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +n: U32, +L: List<&2, U32>, +L2: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +t: Bk.Term, +ce: U32, +es: List<&2, A.Ag>) -> Bool:
  Bool.not(U32.is_zero(n)) &&
    Hp.H(x, cp.with_regs(st2, Lg.St.regs(st)), L2, Con{Hp.Rt{n, 0n, A.AM.copy(t, es)}, rs}, fs, Con{Hp.Ch{ce, es}, chs}) &&
    Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(st2)) &&
    Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L), R.Copy.cells(t))) &&
    R.Hw(st, st2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), Nat.add(1n, R.Copy.cells(t)))) &&
    Nat.is_le(R.Stat(st2), R.Stat(st))

# FOk, with the result in register 3 and the fixed parts and output of st
def cp.FPost(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +t: Bk.Term, +ce: U32, +es: List<&2, A.Ag>, +st2: Cr.Cir.State) -> Type:
  &n:U32 -> &L2:List<&2, U32> -> {Lg.Reg(st2, 3n) == Some{n} : Maybe<&2, U32>} &
    ({Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed} & ({Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} &
      ({Lg.St.outn(st2) == Lg.St.outn(st) : U32} & {cp.FOk(x, st, st2, n, L, L2, rs, fs, chs, t, ce, es) == True{} : Bool})))

def cp.copy_outer_ret(+x: Hp.Cx, +st: Cr.Cir.State, st2: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +t: Bk.Term, +ce: U32, +es: List<&2, A.Ag>,
  +hn: {Nat.is_lt(Mc.R.n(), Lg.St.nregs(st)) == True{} : Bool},
  q: cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2)) ->
  &vs:List<&2, U32> -> &regs2:List<&2, U32> ->
    {Cr.Cir.eval.many(True{}, [Mc.M.g(3n)], st2) == Some{vs} : Maybe<&2, List<&2, U32>>} &
    ({Cr.Cir.regs.set_many(Lg.St.regs(st), [Mc.R.n()], vs) == Some{regs2} : Maybe<&2, List<&2, U32>>} &
     ({Cr.Cir.call.is_oom_vals(True{}, vs) == False{} : Bool} &
      cp.CopyQ(x, st, L, rs, fs, chs, t, ce, es, cp.with_regs(st2, regs2)))):
  match st2 q:
    case Cr.Cir.State{+r2, +cells2, +free2, +next2, +first2, +image2, +pages2, +limit2, +input2, +out2, +outn2} Tuple{+n, Tuple{+L2, Tuple{hreg, Tuple{hfix, Tuple{hout, Tuple{houtn, hok}}}}}}:
      +s2 = {Cr.Cir.State{r2, cells2, free2, next2, first2, image2, pages2, limit2, input2, out2, outn2} : Cr.Cir.State}
      +regs2 = List.set(&2, U32, Lg.St.regs(st), Mc.R.n(), n)
      +rts : List<&2, Hp.Rt> = Con{Hp.Rt{n, 0n, A.AM.copy(t, es)}, rs}
      +chs2 : List<&2, Hp.Ch> = Con{Hp.Ch{ce, es}, chs}
      +ev = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(s2, 3n), Some{n}, hreg) :
          {Cr.Cir.eval.many.cons(_, Some{[]}) == Some{[n]} : Maybe<&2, List<&2, U32>>}; {==}) :
        {Cr.Cir.eval.many(True{}, [Mc.M.g(3n)], s2) == Some{[n]} : Maybe<&2, List<&2, U32>>}}
      +eset = {(%Equal.sym(Bool, Nat.is_lt(Mc.R.n(), Lg.St.nregs(st)), True{}, hn) :
          {Cr.Cir.regs.set.if(_, Lg.St.regs(st), Mc.R.n(), n) == Some{regs2} : Maybe<&2, List<&2, U32>>}; {==}) :
        {Cr.Cir.regs.set_many(Lg.St.regs(st), [Mc.R.n()], [n]) == Some{regs2} : Maybe<&2, List<&2, U32>>}}
      cp.and6_e(Bool.not(U32.is_zero(n)), Hp.H(x, cp.with_regs(s2, Lg.St.regs(st)), L2, rts, fs, chs2),
        Hp.Agree(L, Lg.St.cells(st), cells2),
        Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L), R.Copy.cells(t))),
        R.Hw(st, s2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), Nat.add(1n, R.Copy.cells(t)))),
        Nat.is_le(R.Stat(s2), R.Stat(st)), hok,
        &vs:List<&2, U32> -> &regs3:List<&2, U32> ->
          {Cr.Cir.eval.many(True{}, [Mc.M.g(3n)], s2) == Some{vs} : Maybe<&2, List<&2, U32>>} &
          ({Cr.Cir.regs.set_many(Lg.St.regs(st), [Mc.R.n()], vs) == Some{regs3} : Maybe<&2, List<&2, U32>>} &
           ({Cr.Cir.call.is_oom_vals(True{}, vs) == False{} : Bool} &
            cp.CopyQ(x, st, L, rs, fs, chs, t, ce, es, cp.with_regs(s2, regs3)))),
        hnz => hh => hag => hlen => hhw => hstat => (
          +s3 = Lg.St.set(cp.with_regs(s2, Lg.St.regs(st)), Mc.R.n(), n)
          +hmb = {(%Equal.sym(Maybe<&2, U32>, List.get(&2, U32, regs2, Mc.R.n()),
              Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.n(), Mc.R.n()), Some{n}, List.get(&2, U32, Lg.St.regs(st), Mc.R.n())),
              K.list.get_set(U32, Lg.St.regs(st), Mc.R.n(), n, Mc.R.n(), hn)) :
              {I.Mb.is(_, n) == True{} : Bool}; cp.u32_eq_refl(n)) :
            {I.Mb.is(Lg.Reg(s3, Mc.R.n()), n) == True{} : Bool}}
          +hh3 = Hp.h.set(x, cp.with_regs(s2, Lg.St.regs(st)), L2, rts, fs, chs2, Mc.R.n(), n, hh, {==})
          +hsame = cp.same_of_call(st, s2, Mc.R.n(), n, hfix, hout, houtn)
          +hkept = K.bool.and_i(Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(s3)), R.Same(st, s3, [Mc.R.n()]), hag, hsame)
          ([n], (regs2, (ev, (eset, (K.bool.not_t(U32.is_zero(n), hnz),
            (n, (L2, cp.and6_i(I.Mb.is(Lg.Reg(s3, Mc.R.n()), n), Hp.H(x, s3, L2, rts, fs, chs2), R.Kept(st, s3, L, [Mc.R.n()]),
              Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L), R.Copy.cells(t))),
              R.Hw(st, s3, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), Nat.add(1n, R.Copy.cells(t)))),
              Nat.is_le(R.Stat(s3), R.Stat(st)), hmb, hh3, hkept, hlen, hhw, hstat))))))))))

# M.copy, from the body of FN.copy: the call, its arguments and its result
def cp.copy_outer(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +wt: Bool, +c: U32, +t: Bk.Term, +ce: U32,
  +es: List<&2, A.Ag>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}) == True{} : Bool},
  +hr: {Lg.Reg(st, R.Copy.src(wt)) == Some{c} : Maybe<&2, U32>},
  +hce: {Lg.Reg(st, Mc.R.cenv()) == Some{ce} : Maybe<&2, U32>},
  +hcl: {Lg.Reg(st, Mc.R.clen()) == Some{U32.from_nat(List.length(&2, A.Ag, es))} : Maybe<&2, U32>},
  hbody: Lg.Tot.go(R.Funcs(extra), True{}, cp.fn_body(Mc.Fn.copy()),
    cp.with_regs(st, [c, ce, U32.from_nat(List.length(&2, A.Ag, es)), 0]), R.Copy.budget(x, L, t, es),
    st2 => cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No)) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.copy(Mc.R.n(), R.Copy.src(wt)), st, R.Copy.budget(x, L, t, es),
    st2 => cp.CopyQ(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No):
  +cl = U32.from_nat(List.length(&2, A.Ag, es))
  +hnr = HpC.cnt.fix.nregs(x, st, K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st),
    HpC.cnt.h.room(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}, hs)))
  +hn = {(%Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), hnr) : {Nat.is_lt(Mc.R.n(), _) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.n(), Lg.St.nregs(st)) == True{} : Bool}}
  +heval = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(st, R.Copy.src(wt)), Some{c}, hr) :
      {Cr.Cir.eval.many.cons(_, Cr.Cir.eval.many.cons(Lg.Reg(st, Mc.R.cenv()),
        Cr.Cir.eval.many.cons(Lg.Reg(st, Mc.R.clen()), Some{[]}))) == Some{[c, ce, cl]} : Maybe<&2, List<&2, U32>>};
    %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, Mc.R.cenv()), Some{ce}, hce) :
      {Cr.Cir.eval.many.cons(Some{c}, Cr.Cir.eval.many.cons(_,
        Cr.Cir.eval.many.cons(Lg.Reg(st, Mc.R.clen()), Some{[]}))) == Some{[c, ce, cl]} : Maybe<&2, List<&2, U32>>};
    %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, Mc.R.clen()), Some{cl}, hcl) :
      {Cr.Cir.eval.many.cons(Some{c}, Cr.Cir.eval.many.cons(Some{ce},
        Cr.Cir.eval.many.cons(_, Some{[]}))) == Some{[c, ce, cl]} : Maybe<&2, List<&2, U32>>};
    {==}) :
    {Cr.Cir.eval.many(False{}, [Mc.M.g(R.Copy.src(wt)), Mc.M.g(Mc.R.cenv()), Mc.M.g(Mc.R.clen())], st) == Some{[c, ce, cl]} :
      Maybe<&2, List<&2, U32>>}}
  +hoom = {(%Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), hnr) :
      {True{} && Nat.is_eq(List.length(&2, U32, [0]), List.length(&2, Nat, [Mc.R.n()])) &&
        Cr.Cir.call.is_oom_vals(True{}, [0]) && Cr.Cir.regs.all_in(_, [Mc.R.n()]) == True{} : Bool}; {==}) :
    {True{} && Nat.is_eq(List.length(&2, U32, [0]), List.length(&2, Nat, [Mc.R.n()])) &&
      Cr.Cir.call.is_oom_vals(True{}, [0]) && Cr.Cir.regs.all_in(Lg.St.nregs(st), [Mc.R.n()]) == True{} : Bool}}
  cp.tot_call(R.Funcs(extra), False{}, Mc.FN.copy(), [Mc.M.g(R.Copy.src(wt)), Mc.M.g(Mc.R.cenv()), Mc.M.g(Mc.R.clen())],
    [Mc.R.n()], True{}, st, R.Copy.budget(x, L, t, es),
    3n, 4n, cp.fn_body(Mc.Fn.copy()), [Mc.M.g(3n)], [0], [c, ce, cl],
    st2 => cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2), st2 => cp.CopyQ(x, st, L, rs, fs, chs, t, ce, es, st2),
    {==}, heval, {==}, hoom, hbody,
    st2 => q => cp.copy_outer_ret(x, st, st2, L, rs, fs, chs, t, ce, es, hn, q))

def cp.and4_i(a: Bool, b: Bool, c: Bool, d: Bool,
  +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}, +hc: {c == True{} : Bool}, +hd: {d == True{} : Bool}) ->
  {a && b && c && d == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {_ && b && c && d == True{} : Bool}
  %Equal.sym(Bool, b, True{}, hb) : {True{} && _ && c && d == True{} : Bool}
  %Equal.sym(Bool, c, True{}, hc) : {True{} && True{} && _ && d == True{} : Bool}
  %Equal.sym(Bool, d, True{}, hd) : {True{} && True{} && True{} && _ == True{} : Bool}
  {==}


# M.inc in a helper's frame sv, whose heap H reads with the machine's
# registers R0 in place: the cell c in r gains a pointer and is one more root
def cp.IncOk(+x: Hp.Cx, +R0: List<&2, U32>, +sv: Cr.Cir.State, +sv2: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +d: Nat, +u: Bk.Term) -> Bool:
  Hp.H(x, cp.with_regs(sv2, R0), L, Con{Hp.Rt{c, d, u}, rs}, fs, chs) && Hp.Agree(L, Lg.St.cells(sv), Lg.St.cells(sv2)) &&
    U32.is_eq(Lg.St.next(sv2), Lg.St.next(sv)) && Nat.is_le(R.Stat(sv2), R.Stat(sv))

def cp.IncPost(+x: Hp.Cx, +R0: List<&2, U32>, +sv: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +d: Nat, +u: Bk.Term, +sv2: Cr.Cir.State) -> Type:
  {Lg.St.regs(sv2) == Lg.St.regs(sv) : List<&2, U32>} & ({Lg.St.fixed(sv2) == Lg.St.fixed(sv) : Lg.St.Fixed} &
    ({Lg.St.out(sv2) == Lg.St.out(sv) : List<&2, Word(8n)>} & ({Lg.St.outn(sv2) == Lg.St.outn(sv) : U32} &
      {cp.IncOk(x, R0, sv, sv2, L, rs, fs, chs, c, d, u) == True{} : Bool})))

def cp.tot_nop(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  q: Q(st)) -> Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.nop{}, st, b, Q, Lg.No):
  Lg.tot.of_wp.go(funcs, in_func, Cr.Cir.Stmt.nop{}, st, b, h => y => Q(y), Lg.No, q)

def cp.tot_inc_in(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +R0: List<&2, U32>, sv: Cr.Cir.State, +b: Nat,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +r: Nat, +c: U32, +d: Nat,
  +u: Bk.Term,
  +hs: {Hp.H(x, cp.with_regs(sv, R0), L, rs, fs, chs) == True{} : Bool},
  +hr: {Lg.Reg(sv, r) == Some{c} : Maybe<&2, U32>},
  +hn: {Hp.V.Held(x, cp.with_regs(sv, R0), L, c, d, u) && Hp.V.rc(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), c, d) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), c), x, cp.with_regs(sv, R0), L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  -Q: Cr.Cir.State -> Type,
  k: @sv2: Cr.Cir.State -> cp.IncPost(x, R0, sv, L, rs, fs, chs, c, d, u, sv2) -> Q(sv2)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.inc(r), sv, b, Q, Lg.No):
  match sv:
    case Cr.Cir.State{+rv, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{rv, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +w = {Cr.Cir.State{R0, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +hroom = PR.pr.h_room(x, w, L, rs, fs, chs, hs)
      +h12 = K.bool.and_l(Hp.V.Held(x, w, L, c, d, u) && Hp.V.rc(U32.to_nat(next), cells, c, d),
        Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, c), x, w, L), hn)
      +hheld = K.bool.and_l(Hp.V.Held(x, w, L, c, d, u), Hp.V.rc(U32.to_nat(next), cells, c, d), h12)
      +hin_c = K.bool.and_l(Hp.V.in(x, w, L, c), Hp.V.is(Hp.V.at(x, w, c, d), u), hheld)
      +hvis = K.bool.and_r(Hp.V.in(x, w, L, c), Hp.V.is(Hp.V.at(x, w, c, d), u), hheld)
      +hnz = PR.pr.vis_elim(Hp.V.at(x, w, c, d), u, {U32.is_zero(c) == False{} : Bool}, hvis,
        etm => PR.pr.vtm_nonzero(U32.to_nat(next), x, cells, c, d, u, etm))
      +hc = PR.pr.in_is_cell(x, w, L, c, hroom, hin_c)
      +inner = Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))))
      t_inner = K.bool.case(Hp.Fl(cells, c, Mc.F.static()),
        @kk: (@sv2: Cr.Cir.State -> cp.IncPost(x, R0, s, L, rs, fs, chs, c, d, u, sv2) -> Q(sv2)) -> Lg.Tot.go(funcs, True{}, inner, s, b, Q, Lg.No),
        hst => kk => (
          +ec = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), s),
            Some{Bool.pick(U32, Hp.Fl(cells, c, Mc.F.static()), 0, 1)}, Some{0},
            PR.pr.inc_eval_nstat(r, s, c, hr, hc),
            Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.pick(U32, z, 0, 1)}, Hp.Fl(cells, c, Mc.F.static()), True{}, hst))
          +hh = PR.pr.inc_h_static(x, w, L, rs, fs, chs, c, d, u, hs, hn, hst)
          +ok = cp.and4_i(Hp.H(x, w, L, Con{Hp.Rt{c, d, u}, rs}, fs, chs), Hp.Agree(L, cells, cells),
            U32.is_eq(next, next), Nat.is_le(R.Stat(s), R.Stat(s)),
            hh, Hp.agree.refl(L, cells), PR.pr.u32_eq_refl(next), PR.pr.nat_le_refl(R.Stat(s)))
          Lg.tot.if.go(funcs, True{}, Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
            Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))), Cr.Cir.Stmt.nop{},
            s, b, Q, Lg.No, 0, ec,
            cp.tot_nop(funcs, True{}, s, b, Q, kk(s, ({==}, ({==}, ({==}, ({==}, ok)))))))),
        hns => kk => (
          +ec = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), s),
            Some{Bool.pick(U32, Hp.Fl(cells, c, Mc.F.static()), 0, 1)}, Some{1},
            PR.pr.inc_eval_nstat(r, s, c, hr, hc),
            Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.pick(U32, z, 0, 1)}, Hp.Fl(cells, c, Mc.F.static()), False{}, hns))
          +v = U32.add(Hp.Fd(1n, cells, c), 1)
          +s2 = Lg.St.store(s, 1n, c, v)
          +hh = PR.pr.inc_h_nonstatic(x, w, L, rs, fs, chs, c, d, u, hs, hn, hb, hns)
          +estat = PR.pr.store1_stat_go(R.Mem.cells(s), cells, c, v, first)
          +hst = Equal.trans(Bool, Nat.is_le(R.Stat(s2), R.Stat(s)), Nat.is_le(R.Stat(s), R.Stat(s)), True{},
            Equal.cong(Nat, Bool, z => Nat.is_le(z, R.Stat(s)), R.Stat(s2), R.Stat(s), estat), PR.pr.nat_le_refl(R.Stat(s)))
          +ok = cp.and4_i(Hp.H(x, cp.with_regs(s2, R0), L, Con{Hp.Rt{c, d, u}, rs}, fs, chs), Hp.Agree(L, cells, Lg.St.cells(s2)),
            U32.is_eq(Lg.St.next(s2), next), Nat.is_le(R.Stat(s2), R.Stat(s)),
            hh, Hp.agree.store1(L, cells, c, v), PR.pr.u32_eq_refl(next), hst)
          Lg.tot.if.go(funcs, True{}, Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
            Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))), Cr.Cir.Stmt.nop{},
            s, b, Q, Lg.No, 1, ec,
            Lg.tot.of_wp.go(funcs, True{}, Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))), s, b,
              h => y => Q(y), Lg.No,
              cp.wp_store(funcs, True{}, 1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)), s, b,
                h => y => Q(y), Lg.No, c, v, hr, PR.pr.inc_eval_add1(r, s, c, hr, hc), hc,
                kk(s2, ({==}, ({==}, ({==}, ({==}, ok))))))))))
      Lg.tot.if.go(funcs, True{}, Mc.M.ne(Mc.M.g(r), Mc.M.c(0)), inner, Cr.Cir.Stmt.nop{}, s, b, Q, Lg.No, 1,
        PR.pr.inc_eval_ne(r, s, c, hr, hnz), t_inner(k))

def cp.and4_e(a: Bool, b: Bool, c: Bool, d: Bool, +h: {a && b && c && d == True{} : Bool}, -G: Type,
  k: @+ha: {a == True{} : Bool} -> @+hb: {b == True{} : Bool} -> @+hc: {c == True{} : Bool} ->
    @+hd: {d == True{} : Bool} -> G) -> G:
  match a:
    case False{}:
      K.bool.ff(G, h)
    case True{}:
      match b:
        case False{}:
          K.bool.ff(G, h)
        case True{}:
          match c:
            case False{}:
              K.bool.ff(G, h)
            case True{}:
              match d:
                case False{}:
                  K.bool.ff(G, h)
                case True{}:
                  k({==}, {==}, {==}, {==})

# FN.copy shares the cell c, the result in register 3, after an inc in the
# frame of the registers R1 (c is the copy's result: a new root of AM.copy)
def cp.fpost_share(+x: Hp.Cx, st: Cr.Cir.State, s1: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +t: Bk.Term, +ce: U32, +es: List<&2, A.Ag>, +c: U32, +R1: List<&2, U32>,
  +hl3: {Nat.is_lt(3n, List.length(&2, U32, R1)) == True{} : Bool},
  +hnz: {U32.is_zero(c) == False{} : Bool},
  p: cp.IncPost(x, Lg.St.regs(st), cp.with_regs(st, R1), L, rs, fs, Con{Hp.Ch{ce, es}, chs}, c, 0n, A.AM.copy(t, es), s1)) ->
  cp.FPost(x, st, L, rs, fs, chs, t, ce, es, Lg.St.set(s1, 3n, c)):
  match st s1 p:
    case Cr.Cir.State{+r0, +cells0, +free0, +next0, +first0, +image0, +pages0, +limit0, +input0, +out0, +outn0} Cr.Cir.State{+r1, +cells1, +free1, +next1, +first1, +image1, +pages1, +limit1, +input1, +out1, +outn1} Tuple{ereg, Tuple{efix, Tuple{eout, Tuple{eoutn, hok}}}}:
      +s0 = {Cr.Cir.State{r0, cells0, free0, next0, first0, image0, pages0, limit0, input0, out0, outn0} : Cr.Cir.State}
      +sb = {Cr.Cir.State{r1, cells1, free1, next1, first1, image1, pages1, limit1, input1, out1, outn1} : Cr.Cir.State}
      +S = Lg.St.set(sb, 3n, c)
      +rts : List<&2, Hp.Rt> = Con{Hp.Rt{c, 0n, A.AM.copy(t, es)}, rs}
      +chs2 : List<&2, Hp.Ch> = Con{Hp.Ch{ce, es}, chs}
      +hl = {(%Equal.sym(List<&2, U32>, r1, R1, ereg) : {Nat.is_lt(3n, List.length(&2, U32, _)) == True{} : Bool}; hl3) :
        {Nat.is_lt(3n, List.length(&2, U32, r1)) == True{} : Bool}}
      +hreg = {(%Equal.sym(Maybe<&2, U32>, List.get(&2, U32, List.set(&2, U32, r1, 3n, c), 3n),
          Bool.pick(Maybe<&2, U32>, Nat.is_eq(3n, 3n), Some{c}, List.get(&2, U32, r1, 3n)),
          K.list.get_set(U32, r1, 3n, c, 3n, hl)) : {_ == Some{c} : Maybe<&2, U32>}; {==}) :
        {Lg.Reg(S, 3n) == Some{c} : Maybe<&2, U32>}}
      +X = Nat.add(List.length(&2, U32, L), Nat.add(1n, R.Copy.cells(t)))
      cp.and4_e(Hp.H(x, cp.with_regs(sb, r0), L, rts, fs, chs2), Hp.Agree(L, cells0, cells1),
        U32.is_eq(next1, next0), Nat.is_le(R.Stat(sb), R.Stat(s0)), hok,
        cp.FPost(x, s0, L, rs, fs, chs, t, ce, es, S),
        hh => hag => hnx => hst => (
          +enx = HpV.agree.u32.cmp.eq(next1, next0, hnx)
          +hhw = {(%Equal.sym(U32, next1, next0, enx) :
              {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(next0), Nat.add(U32.to_nat(Hp.Cx.fi(x)), X))) == True{} : Bool};
              cp.nat_max_le_l(U32.to_nat(next0), Nat.add(U32.to_nat(Hp.Cx.fi(x)), X))) :
            {R.Hw(s0, S, Hp.Cx.fi(x), X) == True{} : Bool}}
          +ok = cp.and6_i(Bool.not(U32.is_zero(c)), Hp.H(x, cp.with_regs(S, r0), L, rts, fs, chs2),
            Hp.Agree(L, cells0, cells1),
            Nat.is_le(List.length(&2, U32, L), Nat.add(List.length(&2, U32, L), R.Copy.cells(t))),
            R.Hw(s0, S, Hp.Cx.fi(x), X), Nat.is_le(R.Stat(S), R.Stat(s0)),
            K.bool.not_f(U32.is_zero(c), hnz), hh, hag,
            cp.fromT(Nat.is_le(List.length(&2, U32, L), Nat.add(List.length(&2, U32, L), R.Copy.cells(t))),
              N.le_add_r(List.length(&2, U32, L), R.Copy.cells(t))),
            hhw, hst)
          (c, (L, (hreg, (efix, (eout, (eoutn, ok))))))))


def cp.reg_regs(s: Cr.Cir.State, +r: Nat) -> {Lg.Reg(s, r) == List.get(&2, U32, Lg.St.regs(s), r) : Maybe<&2, U32>}:
  match s:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

# after the inc of the shared cell: register 3 gets it
def cp.fn_share_set(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, st: Cr.Cir.State, +s1: Cr.Cir.State, +b: Nat,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +t: Bk.Term, +ce: U32,
  +es: List<&2, A.Ag>, +c: U32,
  +hnz: {U32.is_zero(c) == False{} : Bool},
  p: cp.IncPost(x, Lg.St.regs(st), cp.with_regs(st, [c, ce, U32.from_nat(List.length(&2, A.Ag, es)), 0]), L, rs, fs,
    Con{Hp.Ch{ce, es}, chs}, c, 0n, A.AM.copy(t, es), s1)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.do([Mc.M.set(3n, Mc.M.g(0n))]), s1, b,
    st2 => cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No):
  match st p:
    case Cr.Cir.State{+r0, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn} Tuple{+ereg, rest}:
      +R1 : List<&2, U32> = [c, ce, U32.from_nat(List.length(&2, A.Ag, es)), 0]
      +he = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.g(0n), s1), List.get(&2, U32, Lg.St.regs(s1), 0n), Some{c},
        cp.reg_regs(s1, 0n),
        {(%Equal.sym(List<&2, U32>, Lg.St.regs(s1), Lg.St.regs(cp.with_regs(st, R1)), ereg) :
          {List.get(&2, U32, _, 0n) == Some{c} : Maybe<&2, U32>}; {==}) :
        {List.get(&2, U32, Lg.St.regs(s1), 0n) == Some{c} : Maybe<&2, U32>}})
      +hr = {(%Equal.sym(List<&2, U32>, Lg.St.regs(s1), Lg.St.regs(cp.with_regs(st, R1)), ereg) :
          {Nat.is_lt(3n, List.length(&2, U32, _)) == True{} : Bool}; {==}) :
        {Nat.is_lt(3n, Lg.St.nregs(s1)) == True{} : Bool}}
      Lg.tot.seq.go(funcs, True{}, Mc.M.set(3n, Mc.M.g(0n)), Cr.Cir.Stmt.nop{}, s1, b,
        st2 => cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No,
        Lg.tot.of_wp.go(funcs, True{}, Mc.M.set(3n, Mc.M.g(0n)), s1, b,
          h => y => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, y, b, st2 => cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No),
          Lg.No,
          cp.wp_set(funcs, True{}, 3n, Mc.M.g(0n), s1, b,
            h => y => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, y, b, st2 => cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No),
            Lg.No, c, he, hr,
            cp.tot_nop(funcs, True{}, Lg.St.set(s1, 3n, c), b, st2 => cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2),
              cp.fpost_share(x, st, s1, L, rs, fs, chs, t, ce, es, c, R1, {==}, hnz, (ereg, rest))))))

# FN.copy's first case: the source's fv is 0 (no free variable, or a poison):
# it is shared
def cp.fn_share(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +t: Bk.Term, +ce: U32, +es: List<&2, A.Ag>, +c: U32, +d0: Nat, +b: Nat,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}) == True{} : Bool},
  +hheld: {Hp.V.Held(x, st, L, c, d0, t) == True{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, es), d0) || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +hfv: {Hp.Fv(Lg.St.cells(st), c) == 0 : U32}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.do([Mc.M.inc(0n), Mc.M.set(3n, Mc.M.g(0n))]),
    cp.with_regs(st, [c, ce, U32.from_nat(List.length(&2, A.Ag, es)), 0]), b,
    st2 => cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No):
  match st:
    case Cr.Cir.State{+r0, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{r0, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +R1 : List<&2, U32> = [c, ce, U32.from_nat(List.length(&2, A.Ag, es)), 0]
      +s0 = {Cr.Cir.State{R1, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +g = U32.to_nat(next)
      +u = A.AM.copy(t, es)
      +chs2 : List<&2, Hp.Ch> = Con{Hp.Ch{ce, es}, chs}
      +hin = K.bool.and_l(Hp.V.in(x, s, L, c), Hp.V.is(Hp.V.at(x, s, c, d0), t), hheld)
      +hvis = K.bool.and_r(Hp.V.in(x, s, L, c), Hp.V.is(Hp.V.at(x, s, c, d0), t), hheld)
      PR.pr.vis_elim(Hp.V.at(x, s, c, d0), t,
        Lg.Tot.go(funcs, True{}, Mc.M.do([Mc.M.inc(0n), Mc.M.set(3n, Mc.M.g(0n))]), s0, b,
          st2 => cp.FPost(x, s, L, rs, fs, chs, t, ce, es, st2), Lg.No), hvis,
        etm => (
          +hnz = PR.pr.vtm_nonzero(g, x, cells, c, d0, t, etm)
          +hlt = {(%Equal.sym(U32, Hp.Fv(cells, c), 0, hfv) : {U32.is_lt(_, 524287) == True{} : Bool}; {==}) :
            {U32.is_lt(Hp.Fv(cells, c), 524287) == True{} : Bool}}
          +hle0 = {(%Equal.sym(U32, Hp.Fv(cells, c), 0, hfv) : {Nat.is_le(U32.to_nat(_), 0n) == True{} : Bool}; {==}) :
            {Nat.is_le(U32.to_nat(Hp.Fv(cells, c)), 0n) == True{} : Bool}}
          +etm0 = {(%Equal.sym(Nat, Nat.add(d0, 0n), d0, N.add_zero(d0)) :
              {Hp.V.tm(g, x, cells, c, _) == Some{t} : Maybe<&2, Bk.Term>}; etm) :
            {Hp.V.tm(g, x, cells, c, Nat.add(d0, 0n)) == Some{t} : Maybe<&2, Bk.Term>}}
          +ev0 = cp.share_view(g, x, cells, c, d0, 0n, t, es, hlt, hle0, hds, etm0)
          +hrc0 = Hp.view.rc_fv(g, x, cells, c, 0n, d0, t, hlt, hle0, etm)
          +hvis0 = {(%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, cells, c, 0n), Some{u}, ev0) :
              {Hp.V.is(_, u) == True{} : Bool}; C.term.is_eq_refl(u)) :
            {Hp.V.is(Hp.V.at(x, s, c, 0n), u) == True{} : Bool}}
          +hn1 = K.bool.and_i(Hp.V.in(x, s, L, c), Hp.V.is(Hp.V.at(x, s, c, 0n), u), hin, hvis0)
          +hn2 = K.bool.and_i(Hp.V.Held(x, s, L, c, 0n, u), Hp.V.rc(g, cells, c, 0n), hn1, hrc0)
          +hn = K.bool.and_i(Hp.V.Held(x, s, L, c, 0n, u) && Hp.V.rc(g, cells, c, 0n),
            Hp.V.all.in(Hp.V.cells(g, cells, c), x, s, L), hn2, hall)
          Lg.tot.seq.go(funcs, True{}, Mc.M.inc(0n), Mc.M.do([Mc.M.set(3n, Mc.M.g(0n))]), s0, b,
            st2 => cp.FPost(x, s, L, rs, fs, chs, t, ce, es, st2), Lg.No,
            cp.tot_inc_in(funcs, x, r0, s0, b, L, rs, fs, chs2, 0n, c, 0n, u, hs, {==}, hn, hb,
              y => Lg.Tot.go(funcs, True{}, Mc.M.do([Mc.M.set(3n, Mc.M.g(0n))]), y, b,
                st2 => cp.FPost(x, s, L, rs, fs, chs, t, ce, es, st2), Lg.No),
              s1 => p => cp.fn_share_set(funcs, x, s, s1, b, L, rs, fs, chs, t, ce, es, c, hnz, p)))))


# the parts of FN.copy's body: if c1 then A, else if c2 then B, else C
def cp.fc.c1() -> Cr.Cir.Expr:
  Mc.M.eq(Mc.M.fv(Mc.M.g(0n)), Mc.M.c(0))

def cp.fc.A() -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.inc(0n), Mc.M.set(3n, Mc.M.g(0n))])

def cp.fc.c2() -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(0n)), Mc.M.c(Mc.T.var())),
    Mc.M.and(Mc.M.eq(Mc.M.f(2n, Mc.M.g(0n)), Mc.M.c(0)), Mc.M.ne(Mc.M.g(2n), Mc.M.c(0))))

def cp.fc.B() -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(3n, Mc.M.f(2n, Mc.M.g(1n))), Mc.M.inc(3n)])

def cp.fc.C() -> Cr.Cir.Stmt:
  Mc.M.fn_call(Mc.FN.copy_slow(), [Mc.M.g(0n), Mc.M.g(1n), Mc.M.g(2n)], [3n], True{})

# the value of c2, of the fields 0 and 2 of the source and clen
def cp.fc.v2(+f0: U32, +f2: U32, +cl: U32) -> U32:
  U32.and(Bool.to_u32(U32.is_eq(U32.and(f0, 63), Mc.T.var())),
    U32.and(Bool.to_u32(U32.is_eq(f2, 0)), Bool.to_u32(U32.is_ne(cl, 0))))

# FN.copy's body, by its three cases: a source whose fv is 0 is shared
# (cp.fn_share); the cases B (the variable 0, with a local) and C (the call of
# FN.copy_slow) as given
def cp.copy_fn(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +t: Bk.Term, +ce: U32, +es: List<&2, A.Ag>, +c: U32, +d0: Nat, +b: Nat,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}) == True{} : Bool},
  +hheld: {Hp.V.Held(x, st, L, c, d0, t) == True{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, es), d0) || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  hB: @+hfv: {U32.is_eq(Hp.Fv(Lg.St.cells(st), c), 0) == False{} : Bool} ->
    @+hv: {U32.is_zero(cp.fc.v2(Hp.Fd(0n, Lg.St.cells(st), c), Hp.Fd(2n, Lg.St.cells(st), c),
      U32.from_nat(List.length(&2, A.Ag, es)))) == False{} : Bool} ->
    Lg.Tot.go(funcs, True{}, cp.fc.B(), cp.with_regs(st, [c, ce, U32.from_nat(List.length(&2, A.Ag, es)), 0]), b,
      st2 => cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No),
  hC: @+hfv: {U32.is_eq(Hp.Fv(Lg.St.cells(st), c), 0) == False{} : Bool} ->
    @+hv: {U32.is_zero(cp.fc.v2(Hp.Fd(0n, Lg.St.cells(st), c), Hp.Fd(2n, Lg.St.cells(st), c),
      U32.from_nat(List.length(&2, A.Ag, es)))) == True{} : Bool} ->
    Lg.Tot.go(funcs, True{}, cp.fc.C(), cp.with_regs(st, [c, ce, U32.from_nat(List.length(&2, A.Ag, es)), 0]), b,
      st2 => cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No)) ->
  Lg.Tot.go(funcs, True{}, cp.fn_body(Mc.Fn.copy()), cp.with_regs(st, [c, ce, U32.from_nat(List.length(&2, A.Ag, es)), 0]), b,
    st2 => cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No):
  match st:
    case Cr.Cir.State{+r0, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{r0, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +cl = U32.from_nat(List.length(&2, A.Ag, es))
      +R1 : List<&2, U32> = [c, ce, cl, 0]
      +s0 = {Cr.Cir.State{R1, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +hroom = PR.pr.h_room(x, s, L, rs, fs, Con{Hp.Ch{ce, es}, chs}, hs)
      +hin = K.bool.and_l(Hp.V.in(x, s, L, c), Hp.V.is(Hp.V.at(x, s, c, d0), t), hheld)
      +hc = PR.pr.in_is_cell(x, s, L, c, hroom, hin)
      +ef0 = cp.eval_field(True{}, 0n, Mc.M.g(0n), s0, c, {==}, hc)
      +ef2 = cp.eval_field(True{}, 2n, Mc.M.g(0n), s0, c, {==}, hc)
      +F0 = Hp.Fd(0n, cells, c)
      +F2 = Hp.Fd(2n, cells, c)
      +v1 = Bool.to_u32(U32.is_eq(Hp.Fv(cells, c), 0))
      +e1 = {(%Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.f(0n, Mc.M.g(0n)), s0), Some{F0}, ef0) :
          {Cr.Cir.eval.op(Cr.Cir.Op.eq{}, Cr.Cir.eval.op(Cr.Cir.Op.shr_u{}, _, Some{13}), Some{0}) == Some{v1} : Maybe<&2, U32>}; {==}) :
        {Cr.Cir.eval.in(True{}, cp.fc.c1(), s0) == Some{v1} : Maybe<&2, U32>}}
      +v2 = cp.fc.v2(F0, F2, cl)
      +e2 = {(%Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.f(0n, Mc.M.g(0n)), s0), Some{F0}, ef0) :
          {Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.op(Cr.Cir.Op.eq{}, Cr.Cir.eval.op(Cr.Cir.Op.and{}, _, Some{63}), Some{Mc.T.var()}),
            Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.op(Cr.Cir.Op.eq{}, Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.g(0n)), s0), Some{0}),
              Some{Bool.to_u32(U32.is_ne(cl, 0))})) == Some{v2} : Maybe<&2, U32>};
          %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.g(0n)), s0), Some{F2}, ef2) :
          {Cr.Cir.eval.op(Cr.Cir.Op.and{}, Some{Bool.to_u32(U32.is_eq(U32.and(F0, 63), Mc.T.var()))},
            Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.op(Cr.Cir.Op.eq{}, _, Some{0}),
              Some{Bool.to_u32(U32.is_ne(cl, 0))})) == Some{v2} : Maybe<&2, U32>};
          {==}) :
        {Cr.Cir.eval.in(True{}, cp.fc.c2(), s0) == Some{v2} : Maybe<&2, U32>}}
      t1 = K.bool.case(U32.is_eq(Hp.Fv(cells, c), 0),
        @kB: (@+hfv: {U32.is_eq(Hp.Fv(cells, c), 0) == False{} : Bool} ->
          @+hv: {U32.is_zero(v2) == False{} : Bool} ->
          Lg.Tot.go(funcs, True{}, cp.fc.B(), s0, b, st2 => cp.FPost(x, s, L, rs, fs, chs, t, ce, es, st2), Lg.No)) ->
        @kC: (@+hfv: {U32.is_eq(Hp.Fv(cells, c), 0) == False{} : Bool} ->
          @+hv: {U32.is_zero(v2) == True{} : Bool} ->
          Lg.Tot.go(funcs, True{}, cp.fc.C(), s0, b, st2 => cp.FPost(x, s, L, rs, fs, chs, t, ce, es, st2), Lg.No)) ->
        Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, U32.is_zero(v1), Cr.Cir.Stmt.if{cp.fc.c2(), cp.fc.B(), cp.fc.C()}, cp.fc.A()), s0, b,
          st2 => cp.FPost(x, s, L, rs, fs, chs, t, ce, es, st2), Lg.No),
        h1 => kB => kC => (
          %Equal.sym(Bool, U32.is_eq(Hp.Fv(cells, c), 0), True{}, h1) :
            Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(_)), Cr.Cir.Stmt.if{cp.fc.c2(), cp.fc.B(), cp.fc.C()}, cp.fc.A()), s0, b,
              st2 => cp.FPost(x, s, L, rs, fs, chs, t, ce, es, st2), Lg.No)
          cp.fn_share(funcs, x, s, L, rs, fs, chs, t, ce, es, c, d0, b, hs, hheld, hall, hds, hb,
            HpV.agree.u32.cmp.eq(Hp.Fv(cells, c), 0, h1))),
        h1 => kB => kC => (
          %Equal.sym(Bool, U32.is_eq(Hp.Fv(cells, c), 0), False{}, h1) :
            Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(_)), Cr.Cir.Stmt.if{cp.fc.c2(), cp.fc.B(), cp.fc.C()}, cp.fc.A()), s0, b,
              st2 => cp.FPost(x, s, L, rs, fs, chs, t, ce, es, st2), Lg.No)
          t2 = K.bool.case(U32.is_zero(v2),
            @kB2: (@+hfv: {U32.is_eq(Hp.Fv(cells, c), 0) == False{} : Bool} ->
              @+hv: {U32.is_zero(v2) == False{} : Bool} ->
              Lg.Tot.go(funcs, True{}, cp.fc.B(), s0, b, st2 => cp.FPost(x, s, L, rs, fs, chs, t, ce, es, st2), Lg.No)) ->
            @kC2: (@+hfv: {U32.is_eq(Hp.Fv(cells, c), 0) == False{} : Bool} ->
              @+hv: {U32.is_zero(v2) == True{} : Bool} ->
              Lg.Tot.go(funcs, True{}, cp.fc.C(), s0, b, st2 => cp.FPost(x, s, L, rs, fs, chs, t, ce, es, st2), Lg.No)) ->
            @hh1: {U32.is_eq(Hp.Fv(cells, c), 0) == False{} : Bool} ->
            Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, U32.is_zero(v2), cp.fc.C(), cp.fc.B()), s0, b,
              st2 => cp.FPost(x, s, L, rs, fs, chs, t, ce, es, st2), Lg.No),
            h2 => kB2 => kC2 => hh1 => (
              %Equal.sym(Bool, U32.is_zero(v2), True{}, h2) :
                Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, _, cp.fc.C(), cp.fc.B()), s0, b,
                  st2 => cp.FPost(x, s, L, rs, fs, chs, t, ce, es, st2), Lg.No)
              kC2(hh1, h2)),
            h2 => kB2 => kC2 => hh1 => (
              %Equal.sym(Bool, U32.is_zero(v2), False{}, h2) :
                Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, _, cp.fc.C(), cp.fc.B()), s0, b,
                  st2 => cp.FPost(x, s, L, rs, fs, chs, t, ce, es, st2), Lg.No)
              kB2(hh1, h2)))
          Lg.tot.if.go(funcs, True{}, cp.fc.c2(), cp.fc.B(), cp.fc.C(), s0, b,
            st2 => cp.FPost(x, s, L, rs, fs, chs, t, ce, es, st2), Lg.No, v2, e2, t2(kB, kC, h1))))
      Lg.tot.if.go(funcs, True{}, cp.fc.c1(), cp.fc.A(), Cr.Cir.Stmt.if{cp.fc.c2(), cp.fc.B(), cp.fc.C()}, s0, b,
        st2 => cp.FPost(x, s, L, rs, fs, chs, t, ce, es, st2), Lg.No, v1, e1, t1(hB, hC))


# the end of FN.copy_slow's frame, back in FN.copy's frame (registers R1):
# register 3 gets its result
def cp.fc_C_ret(+x: Hp.Cx, +st: Cr.Cir.State, st2: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +t: Bk.Term, +ce: U32, +es: List<&2, A.Ag>, +c: U32,
  q: cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2)) ->
  &vs:List<&2, U32> -> &regs2:List<&2, U32> ->
    {Cr.Cir.eval.many(True{}, [Mc.M.g(3n)], st2) == Some{vs} : Maybe<&2, List<&2, U32>>} &
    ({Cr.Cir.regs.set_many([c, ce, U32.from_nat(List.length(&2, A.Ag, es)), 0], [3n], vs) == Some{regs2} : Maybe<&2, List<&2, U32>>} &
     ({Cr.Cir.call.is_oom_vals(True{}, vs) == False{} : Bool} &
      cp.FPost(x, st, L, rs, fs, chs, t, ce, es, cp.with_regs(st2, regs2)))):
  match st2 q:
    case Cr.Cir.State{+r2, +cells2, +free2, +next2, +first2, +image2, +pages2, +limit2, +input2, +out2, +outn2} Tuple{+n, Tuple{+L2, Tuple{hreg, Tuple{hfix, Tuple{hout, Tuple{houtn, hok}}}}}}:
      +s2 = {Cr.Cir.State{r2, cells2, free2, next2, first2, image2, pages2, limit2, input2, out2, outn2} : Cr.Cir.State}
      +cl = U32.from_nat(List.length(&2, A.Ag, es))
      +ev = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(s2, 3n), Some{n}, hreg) :
          {Cr.Cir.eval.many.cons(_, Some{[]}) == Some{[n]} : Maybe<&2, List<&2, U32>>}; {==}) :
        {Cr.Cir.eval.many(True{}, [Mc.M.g(3n)], s2) == Some{[n]} : Maybe<&2, List<&2, U32>>}}
      +rts : List<&2, Hp.Rt> = Con{Hp.Rt{n, 0n, A.AM.copy(t, es)}, rs}
      +chs2 : List<&2, Hp.Ch> = Con{Hp.Ch{ce, es}, chs}
      +X = Nat.add(List.length(&2, U32, L), Nat.add(1n, R.Copy.cells(t)))
      +S3 = cp.with_regs(s2, [c, ce, cl, n])
      cp.and6_e(Bool.not(U32.is_zero(n)), Hp.H(x, cp.with_regs(s2, Lg.St.regs(st)), L2, rts, fs, chs2),
        Hp.Agree(L, Lg.St.cells(st), cells2),
        Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L), R.Copy.cells(t))),
        R.Hw(st, s2, Hp.Cx.fi(x), X), Nat.is_le(R.Stat(s2), R.Stat(st)), hok,
        &vs:List<&2, U32> -> &regs2:List<&2, U32> ->
          {Cr.Cir.eval.many(True{}, [Mc.M.g(3n)], s2) == Some{vs} : Maybe<&2, List<&2, U32>>} &
          ({Cr.Cir.regs.set_many([c, ce, cl, 0], [3n], vs) == Some{regs2} : Maybe<&2, List<&2, U32>>} &
           ({Cr.Cir.call.is_oom_vals(True{}, vs) == False{} : Bool} &
            cp.FPost(x, st, L, rs, fs, chs, t, ce, es, cp.with_regs(s2, regs2)))),
        hnz => hh => hag => hlen => hhw => hst => (
          +ok = cp.and6_i(Bool.not(U32.is_zero(n)), Hp.H(x, cp.with_regs(S3, Lg.St.regs(st)), L2, rts, fs, chs2),
            Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(S3)),
            Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L), R.Copy.cells(t))),
            R.Hw(st, S3, Hp.Cx.fi(x), X), Nat.is_le(R.Stat(S3), R.Stat(st)), hnz, hh, hag, hlen, hhw, hst)
          ([n], ([c, ce, cl, n], (ev, ({==}, (K.bool.not_t(U32.is_zero(n), hnz),
            (n, (L2, ({==}, (hfix, (hout, (houtn, ok)))))))))))))

# FN.copy's third case: the call of FN.copy_slow, from its body's run
def cp.fc_C(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +t: Bk.Term, +ce: U32, +es: List<&2, A.Ag>, +c: U32, +b: Nat,
  hslow: @+hfv: {U32.is_eq(Hp.Fv(Lg.St.cells(st), c), 0) == False{} : Bool} ->
    @+hv: {U32.is_zero(cp.fc.v2(Hp.Fd(0n, Lg.St.cells(st), c), Hp.Fd(2n, Lg.St.cells(st), c),
      U32.from_nat(List.length(&2, A.Ag, es)))) == True{} : Bool} ->
    Lg.Tot.go(R.Funcs(extra), True{}, cp.fn_body(Mc.Fn.copy_slow()),
    cp.with_regs(st, [c, ce, U32.from_nat(List.length(&2, A.Ag, es)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), b,
    st2 => cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No),
  +hfv: {U32.is_eq(Hp.Fv(Lg.St.cells(st), c), 0) == False{} : Bool},
  +hv: {U32.is_zero(cp.fc.v2(Hp.Fd(0n, Lg.St.cells(st), c), Hp.Fd(2n, Lg.St.cells(st), c),
      U32.from_nat(List.length(&2, A.Ag, es)))) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, cp.fc.C(), cp.with_regs(st, [c, ce, U32.from_nat(List.length(&2, A.Ag, es)), 0]), b,
    st2 => cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No):
  match st:
    case Cr.Cir.State{+r0, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{r0, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +cl = U32.from_nat(List.length(&2, A.Ag, es))
      +R1 : List<&2, U32> = [c, ce, cl, 0]
      +s0 = {Cr.Cir.State{R1, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      cp.tot_call(R.Funcs(extra), True{}, Mc.FN.copy_slow(), [Mc.M.g(0n), Mc.M.g(1n), Mc.M.g(2n)], [3n], True{}, s0, b,
        3n, 14n, cp.fn_body(Mc.Fn.copy_slow()), [Mc.M.g(3n)], [0], [c, ce, cl],
        st2 => cp.FPost(x, s, L, rs, fs, chs, t, ce, es, st2), st2 => cp.FPost(x, s, L, rs, fs, chs, t, ce, es, st2),
        {==}, {==}, {==}, {==}, hslow(hfv, hv),
        st2 => q => cp.fc_C_ret(x, s, st2, L, rs, fs, chs, t, ce, es, c, q))


# a Var cell whose fv is not 0 reads as the Var of its field 2
def cp.keep_var(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +q: Bk.Quan, r2: Nat -> Maybe<&2, Bk.Term>,
  r3: Nat -> Maybe<&2, Bk.Term>,
  r3p: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>, +u: Bk.Term,
  +htm: {Hp.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, q, r2, r3, r3p), x, m, c, d) == Some{u} : Maybe<&2, Bk.Term>},
  +etg: {Hp.Tg(m, c) == 0 : U32},
  +hfv: {U32.is_zero(Hp.Fv(m, c)) == False{} : Bool}) ->
  {u == Bk.Term.Var{U32.to_nat(Hp.Fd(2n, m, c))} : Bk.Term}:
  +v = {Bk.Term.Var{U32.to_nat(Hp.Fd(2n, m, c))} : Bk.Term}
  +e1 = {(%etg : {Hp.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(_), x, m, c, d, q, r2, r3, r3p), x, m, c, d) == Some{u} : Maybe<&2, Bk.Term>}; htm) :
    {Hp.V.keep(U32.is_zero(c), Some{Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d, U32.to_nat(Hp.Fd(2n, m, c)))}}, x, m, c, d) == Some{u} : Maybe<&2, Bk.Term>}}
  +e2 = {(%hfv : {Hp.V.keep(U32.is_zero(c), Some{Bk.Term.Var{Bool.pick(Nat, _, d, U32.to_nat(Hp.Fd(2n, m, c)))}}, x, m, c, d) == Some{u} : Maybe<&2, Bk.Term>}; e1) :
    {Hp.V.keep(U32.is_zero(c), Some{v}, x, m, c, d) == Some{u} : Maybe<&2, Bk.Term>}}
  K.bool.case(U32.is_zero(c), {u == v : Bk.Term},
    hz => K.bool.ff({u == v : Bk.Term},
      Equal.trans(Bool, False{}, Hp.V.is(Some{u}, u), True{},
        Equal.cong(Maybe<&2, Bk.Term>, Bool, r => Hp.V.is(r, u), None{}, Some{u},
          (%hz : {Hp.V.keep(_, Some{v}, x, m, c, d) == Some{u} : Maybe<&2, Bk.Term>}; e2)), C.term.is_eq_refl(u))),
    hnz => (
      +e3 = {(%hnz : {Hp.V.keep(_, Some{v}, x, m, c, d) == Some{u} : Maybe<&2, Bk.Term>}; e2) :
        {Bool.pick(Maybe<&2, Bk.Term>, Hp.V.chk(x, m, c, d, v), Some{v}, None{}) == Some{u} : Maybe<&2, Bk.Term>}}
      K.bool.case(Hp.V.chk(x, m, c, d, v), {u == v : Bk.Term},
        ht => cp.some_eq(Bk.Term, u, v, Equal.sym(Maybe<&2, Bk.Term>, Some{v}, Some{u}, (%ht : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{v}, None{}) == Some{u} : Maybe<&2, Bk.Term>}; e3))),
        hf => K.bool.ff({u == v : Bk.Term},
          Equal.trans(Bool, False{}, Hp.V.is(Some{u}, u), True{},
            Equal.cong(Maybe<&2, Bk.Term>, Bool, r => Hp.V.is(r, u), None{}, Some{u},
              (%hf : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{v}, None{}) == Some{u} : Maybe<&2, Bk.Term>}; e3)), C.term.is_eq_refl(u))))))

def cp.vtm_var(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +u: Bk.Term,
  +htm: {Hp.V.tm(g, x, m, c, d) == Some{u} : Maybe<&2, Bk.Term>},
  +etg: {Hp.Tg(m, c) == 0 : U32},
  +hfv: {U32.is_zero(Hp.Fv(m, c)) == False{} : Bool}) ->
  {u == Bk.Term.Var{U32.to_nat(Hp.Fd(2n, m, c))} : Bk.Term}:
  match g:
    case 0n:
      cp.none_ne_some(Bk.Term, {u == Bk.Term.Var{U32.to_nat(Hp.Fd(2n, m, c))} : Bk.Term}, u, htm)
    case 1n:
      cp.keep_var(x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}, u, htm, etg, hfv)
    case 2n++f2:
      cp.keep_var(x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
        e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), e),
        tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1),
          Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k),
        u, htm, etg, hfv)

# the three bits of FN.copy's second test, when it holds
def cp.v2_dec(a: Bool, b: Bool, c: Bool,
  +h: {U32.is_zero(U32.and(Bool.to_u32(a), U32.and(Bool.to_u32(b), Bool.to_u32(c)))) == False{} : Bool}) ->
  {a && b && c == True{} : Bool}:
  match a b c:
    case False{} False{} False{}:
      K.bool.ff({False{} && False{} && False{} == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case False{} False{} True{}:
      K.bool.ff({False{} && False{} && True{} == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case False{} True{} False{}:
      K.bool.ff({False{} && True{} && False{} == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case False{} True{} True{}:
      K.bool.ff({False{} && True{} && True{} == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case True{} False{} False{}:
      K.bool.ff({True{} && False{} && False{} == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case True{} False{} True{}:
      K.bool.ff({True{} && False{} && True{} == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case True{} True{} False{}:
      K.bool.ff({True{} && True{} && False{} == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case True{} True{} True{}:
      {==}

def cp.len_pos(es: List<&2, A.Ag>,
  +h: {U32.is_ne(U32.from_nat(List.length(&2, A.Ag, es)), 0) == True{} : Bool}) ->
  {Nat.is_lt(0n, List.length(&2, A.Ag, es)) == True{} : Bool}:
  match es:
    case Nil{}:
      K.bool.ff({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case Con{_, _}:
      {==}

# the facts of the first local of the top chain, from H
def cp.chain_local0(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +ce: U32, +es: List<&2, A.Ag>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}) == True{} : Bool},
  +hj: {Nat.is_lt(0n, List.length(&2, A.Ag, es)) == True{} : Bool}) ->
  &u:Bk.Term ->
    {List.get(&2, Bk.Term, A.Ag.terms(es), 0n) == Some{u} : Maybe<&2, Bk.Term>} &
    ({Hp.V.own(x, st, R.Nth(0n, Lg.St.cells(st), ce)) == True{} : Bool} &
     ({Lg.St.is_cell(st, R.Nth(0n, Lg.St.cells(st), ce)) == True{} : Bool} &
      ({Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), R.Nth(0n, Lg.St.cells(st), ce)), 0n, u) == True{} : Bool} &
       ({Hp.V.in(x, st, L, Hp.Fd(2n, Lg.St.cells(st), R.Nth(0n, Lg.St.cells(st), ce))) == True{} : Bool} &
        {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), R.Nth(0n, Lg.St.cells(st), ce))), x, st, L) == True{} : Bool})))):
  +chs2 : List<&2, Hp.Ch> = Con{Hp.Ch{ce, es}, chs}
  +m = Lg.St.cells(st)
  +sp0 = Lg.St.reg(st, Mc.R.sp())
  +hchs0 = HpC.cnt.h.chs(x, st, L, rs, fs, chs2, hs)
  +hall = K.bool.and_l(Hp.Chs.all(chs2, x, st), Hp.V.nodup(Hp.Chs.nodes(chs2, m)), hchs0)
  +hgo = K.bool.and_l(Hp.Chs.go(es, x, st, ce), Hp.Chs.all(chs, x, st), hall)
  +hcov0 = HpC.cnt.h.cov(x, st, L, rs, fs, chs2, hs)
  +hcov_go0 = HpV.view.bool.and3_1(Hp.Cov.go(L, m, Hp.V.held(st, rs, fs, chs2)),
    Hp.V.all.in(Hp.V.held(st, rs, fs, chs2), x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov0)
  +hall_in0 = HpV.view.bool.and3_2(Hp.Cov.go(L, m, Hp.V.held(st, rs, fs, chs2)),
    Hp.V.all.in(Hp.V.held(st, rs, fs, chs2), x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov0)
  +hfc_in = cp.all_in_append_r(Hp.Rts.cells(rs, st), List.append(&2, U32, Hp.Frs.cells(fs, st, sp0), Hp.Chs.cells(chs2, st)), x, st, L, hall_in0)
  +hchs_in = cp.all_in_append_r(Hp.Frs.cells(fs, st, sp0), Hp.Chs.cells(chs2, st), x, st, L, hfc_in)
  +hin = cp.all_in_append_l(Hp.Chs.cells.go(es, st, ce), Hp.Chs.cells(chs, st), x, st, L, hchs_in)
  +hsub_L0 = cp.outer_nodes_info.p1(x, st, L, rs, fs, chs2, hs)
  +hnb_ns = cp.all_not_build_of_cov(cp.outer_nodes(fs, chs2, st), L, m, Hp.V.held(st, rs, fs, chs2), hsub_L0, hcov_go0)
  +hnb_c = cp.all_not_build_app_r(Hp.Frs.nodes(fs, m, sp0), Hp.Chs.nodes(chs2, m), m, hnb_ns)
  +hnb = cp.all_not_build_app_l(Hp.Chs.nodes.go(es, m, ce), Hp.Chs.nodes(chs, m), m, hnb_c)
  cp.nth_chain_elem(es, 0n, x, st, L, ce, hgo, hnb, hin, hj)

# FN.copy's result c, already in register 3 of the registers R2, after its inc
def cp.fpost_local(+x: Hp.Cx, st: Cr.Cir.State, s1: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +t: Bk.Term, +ce: U32, +es: List<&2, A.Ag>, +c: U32, +R2: List<&2, U32>,
  +hr3: {List.get(&2, U32, R2, 3n) == Some{c} : Maybe<&2, U32>},
  +hnz: {U32.is_zero(c) == False{} : Bool},
  p: cp.IncPost(x, Lg.St.regs(st), cp.with_regs(st, R2), L, rs, fs, Con{Hp.Ch{ce, es}, chs}, c, 0n, A.AM.copy(t, es), s1)) ->
  cp.FPost(x, st, L, rs, fs, chs, t, ce, es, s1):
  match st s1 p:
    case Cr.Cir.State{+r0, +cells0, +free0, +next0, +first0, +image0, +pages0, +limit0, +input0, +out0, +outn0} Cr.Cir.State{+r1, +cells1, +free1, +next1, +first1, +image1, +pages1, +limit1, +input1, +out1, +outn1} Tuple{ereg, Tuple{efix, Tuple{eout, Tuple{eoutn, hok}}}}:
      +s0 = {Cr.Cir.State{r0, cells0, free0, next0, first0, image0, pages0, limit0, input0, out0, outn0} : Cr.Cir.State}
      +sb = {Cr.Cir.State{r1, cells1, free1, next1, first1, image1, pages1, limit1, input1, out1, outn1} : Cr.Cir.State}
      +rts : List<&2, Hp.Rt> = Con{Hp.Rt{c, 0n, A.AM.copy(t, es)}, rs}
      +chs2 : List<&2, Hp.Ch> = Con{Hp.Ch{ce, es}, chs}
      +hreg = {(%Equal.sym(List<&2, U32>, r1, R2, ereg) : {List.get(&2, U32, _, 3n) == Some{c} : Maybe<&2, U32>}; hr3) :
        {Lg.Reg(sb, 3n) == Some{c} : Maybe<&2, U32>}}
      +X = Nat.add(List.length(&2, U32, L), Nat.add(1n, R.Copy.cells(t)))
      cp.and4_e(Hp.H(x, cp.with_regs(sb, r0), L, rts, fs, chs2), Hp.Agree(L, cells0, cells1),
        U32.is_eq(next1, next0), Nat.is_le(R.Stat(sb), R.Stat(s0)), hok,
        cp.FPost(x, s0, L, rs, fs, chs, t, ce, es, sb),
        hh => hag => hnx => hst => (
          +enx = HpV.agree.u32.cmp.eq(next1, next0, hnx)
          +hhw = {(%Equal.sym(U32, next1, next0, enx) :
              {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(next0), Nat.add(U32.to_nat(Hp.Cx.fi(x)), X))) == True{} : Bool};
              cp.nat_max_le_l(U32.to_nat(next0), Nat.add(U32.to_nat(Hp.Cx.fi(x)), X))) :
            {R.Hw(s0, sb, Hp.Cx.fi(x), X) == True{} : Bool}}
          +ok = cp.and6_i(Bool.not(U32.is_zero(c)), Hp.H(x, cp.with_regs(sb, r0), L, rts, fs, chs2),
            Hp.Agree(L, cells0, cells1),
            Nat.is_le(List.length(&2, U32, L), Nat.add(List.length(&2, U32, L), R.Copy.cells(t))),
            R.Hw(s0, sb, Hp.Cx.fi(x), X), Nat.is_le(R.Stat(sb), R.Stat(s0)),
            K.bool.not_f(U32.is_zero(c), hnz), hh, hag,
            cp.fromT(Nat.is_le(List.length(&2, U32, L), Nat.add(List.length(&2, U32, L), R.Copy.cells(t))),
              N.le_add_r(List.length(&2, U32, L), R.Copy.cells(t))),
            hhw, hst)
          (c, (L, (hreg, (efix, (eout, (eoutn, ok))))))))

def cp.local_end(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, st: Cr.Cir.State, +s1: Cr.Cir.State, +b: Nat,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +t: Bk.Term, +ce: U32,
  +es: List<&2, A.Ag>, +c: U32, +R2: List<&2, U32>,
  +hr3: {List.get(&2, U32, R2, 3n) == Some{c} : Maybe<&2, U32>},
  +hnz: {U32.is_zero(c) == False{} : Bool},
  p: cp.IncPost(x, Lg.St.regs(st), cp.with_regs(st, R2), L, rs, fs, Con{Hp.Ch{ce, es}, chs}, c, 0n, A.AM.copy(t, es), s1)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, s1, b, st2 => cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No):
  cp.tot_nop(funcs, True{}, s1, b, st2 => cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2),
    cp.fpost_local(x, st, s1, L, rs, fs, chs, t, ce, es, c, R2, hr3, hnz, p))

# FN.copy's second case, from the facts of the first local
def cp.fn_local0.k(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +t: Bk.Term, +ce: U32, es: List<&2, A.Ag>, +c: U32, +d0: Nat, +b: Nat,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}) == True{} : Bool},
  +hheld: {Hp.V.Held(x, st, L, c, d0, t) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +hfvz: {U32.is_zero(Hp.Fv(Lg.St.cells(st), c)) == False{} : Bool},
  +etg: {Hp.Tg(Lg.St.cells(st), c) == 0 : U32},
  +eF2: {Hp.Fd(2n, Lg.St.cells(st), c) == 0 : U32},
  f: &u:Bk.Term ->
    {List.get(&2, Bk.Term, A.Ag.terms(es), 0n) == Some{u} : Maybe<&2, Bk.Term>} &
    ({Hp.V.own(x, st, R.Nth(0n, Lg.St.cells(st), ce)) == True{} : Bool} &
     ({Lg.St.is_cell(st, R.Nth(0n, Lg.St.cells(st), ce)) == True{} : Bool} &
      ({Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), R.Nth(0n, Lg.St.cells(st), ce)), 0n, u) == True{} : Bool} &
       ({Hp.V.in(x, st, L, Hp.Fd(2n, Lg.St.cells(st), R.Nth(0n, Lg.St.cells(st), ce))) == True{} : Bool} &
        {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), R.Nth(0n, Lg.St.cells(st), ce))), x, st, L) == True{} : Bool}))))) ->
  Lg.Tot.go(funcs, True{}, cp.fc.B(), cp.with_regs(st, [c, ce, U32.from_nat(List.length(&2, A.Ag, es)), 0]), b,
    st2 => cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No):
  match st es:
    case Cr.Cir.State{+r0, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn} Nil{}:
      match f:
        case Tuple{+u, Tuple{eget, frest}}:
          +s = {Cr.Cir.State{r0, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
          cp.none_ne_some(Bk.Term,
            Lg.Tot.go(funcs, True{}, cp.fc.B(), cp.with_regs(s, [c, ce, U32.from_nat(0n), 0]), b,
              st2 => cp.FPost(x, s, L, rs, fs, chs, t, ce, [], st2), Lg.No), u, eget)
    case Cr.Cir.State{+r0, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn} Con{A.Ag{+q, +k, +u0}, +rest}:
      match f:
        case Tuple{+u, Tuple{eget, Tuple{hown, Tuple{hcell, Tuple{+hheldat, Tuple{hinl, halll}}}}}}:
          +s = {Cr.Cir.State{r0, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
          +es2 : List<&2, A.Ag> = Con{A.Ag{q, k, u0}, rest}
          +cl = U32.from_nat(List.length(&2, A.Ag, es2))
          +R1 : List<&2, U32> = [c, ce, cl, 0]
          +s0 = {Cr.Cir.State{R1, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
          +g = U32.to_nat(next)
          +loc = Hp.Fd(2n, cells, ce)
          +R2 : List<&2, U32> = [c, ce, cl, loc]
          +sv = {Cr.Cir.State{R2, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
          +chs2 : List<&2, Hp.Ch> = Con{Hp.Ch{ce, es2}, chs}
          +eu = cp.some_eq(Bk.Term, u0, u, eget)
          +hvis_l = K.bool.and_l(Hp.V.is(Hp.V.at(x, s, loc, 0n), u), Hp.V.rc(g, cells, loc, 0n), hheldat)
          +hrc_l = K.bool.and_r(Hp.V.is(Hp.V.at(x, s, loc, 0n), u), Hp.V.rc(g, cells, loc, 0n), hheldat)
          +hvis_c = K.bool.and_r(Hp.V.in(x, s, L, c), Hp.V.is(Hp.V.at(x, s, c, d0), t), hheld)
          PR.pr.vis_elim(Hp.V.at(x, s, c, d0), t,
            Lg.Tot.go(funcs, True{}, cp.fc.B(), s0, b, st2 => cp.FPost(x, s, L, rs, fs, chs, t, ce, es2, st2), Lg.No), hvis_c,
            etm_c => (
              +et = cp.vtm_var(g, x, cells, c, d0, t, etm_c, etg, hfvz)
              +et0 = Equal.trans(Bk.Term, t, Bk.Term.Var{U32.to_nat(Hp.Fd(2n, cells, c))}, Bk.Term.Var{0n}, et,
                Equal.cong(U32, Bk.Term, z => Bk.Term.Var{U32.to_nat(z)}, Hp.Fd(2n, cells, c), 0, eF2))
              PR.pr.vis_elim(Hp.V.at(x, s, loc, 0n), u,
                Lg.Tot.go(funcs, True{}, cp.fc.B(), s0, b, st2 => cp.FPost(x, s, L, rs, fs, chs, t, ce, es2, st2), Lg.No), hvis_l,
                etm_l => (
                  +hcan = Hp.view.canon(g, x, cells, loc, 0n, u, hrc_l, etm_l)
                  +hcan0 = {(%Equal.sym(Bk.Term, u0, u, eu) : {C.Canon.is_at(_, 0n) == True{} : Bool}; hcan) :
                    {C.Canon.is(u0) == True{} : Bool}}
                  +esub = cp.canon_subst_var_local(0n, A.Ag.terms(es2), 0n, {==}, hcan0)
                  +eam0 = Equal.trans(Bk.Term, A.AM.copy(Bk.Term.Var{0n}, es2), El.Term.shift(u0, 0n, 0n), u, esub,
                    Equal.trans(Bk.Term, El.Term.shift(u0, 0n, 0n), u0, u, CP.canon.shift.zero(u0, 0n), eu))
                  +eam = {(%Equal.sym(Bk.Term, t, Bk.Term.Var{0n}, et0) : {A.AM.copy(_, es2) == u : Bk.Term}; eam0) :
                    {A.AM.copy(t, es2) == u : Bk.Term}}
                  +hvis_u = {(%Equal.sym(Bk.Term, A.AM.copy(t, es2), u, eam) : {Hp.V.is(Hp.V.at(x, s, loc, 0n), _) == True{} : Bool}; hvis_l) :
                    {Hp.V.is(Hp.V.at(x, s, loc, 0n), A.AM.copy(t, es2)) == True{} : Bool}}
                  +hn1 = K.bool.and_i(Hp.V.in(x, s, L, loc), Hp.V.is(Hp.V.at(x, s, loc, 0n), A.AM.copy(t, es2)), hinl, hvis_u)
                  +hn2 = K.bool.and_i(Hp.V.Held(x, s, L, loc, 0n, A.AM.copy(t, es2)), Hp.V.rc(g, cells, loc, 0n), hn1, hrc_l)
                  +hn = K.bool.and_i(Hp.V.Held(x, s, L, loc, 0n, A.AM.copy(t, es2)) && Hp.V.rc(g, cells, loc, 0n),
                    Hp.V.all.in(Hp.V.cells(g, cells, loc), x, s, L), hn2, halll)
                  +hnz = PR.pr.vtm_nonzero(g, x, cells, loc, 0n, u, etm_l)
                  +ef = cp.eval_field(True{}, 2n, Mc.M.g(1n), s0, ce, {==}, hcell)
                  Lg.tot.seq.go(funcs, True{}, Mc.M.set(3n, Mc.M.f(2n, Mc.M.g(1n))), Mc.M.do([Mc.M.inc(3n)]), s0, b,
                    st2 => cp.FPost(x, s, L, rs, fs, chs, t, ce, es2, st2), Lg.No,
                    Lg.tot.of_wp.go(funcs, True{}, Mc.M.set(3n, Mc.M.f(2n, Mc.M.g(1n))), s0, b,
                      h => y => Lg.Tot.go(funcs, True{}, Mc.M.do([Mc.M.inc(3n)]), y, b, st2 => cp.FPost(x, s, L, rs, fs, chs, t, ce, es2, st2), Lg.No),
                      Lg.No,
                      cp.wp_set(funcs, True{}, 3n, Mc.M.f(2n, Mc.M.g(1n)), s0, b,
                        h => y => Lg.Tot.go(funcs, True{}, Mc.M.do([Mc.M.inc(3n)]), y, b, st2 => cp.FPost(x, s, L, rs, fs, chs, t, ce, es2, st2), Lg.No),
                        Lg.No, loc, ef, {==},
                        Lg.tot.seq.go(funcs, True{}, Mc.M.inc(3n), Cr.Cir.Stmt.nop{}, sv, b,
                          st2 => cp.FPost(x, s, L, rs, fs, chs, t, ce, es2, st2), Lg.No,
                          cp.tot_inc_in(funcs, x, r0, sv, b, L, rs, fs, chs2, 3n, loc, 0n, A.AM.copy(t, es2), hs, {==}, hn, hb,
                            y => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, y, b, st2 => cp.FPost(x, s, L, rs, fs, chs, t, ce, es2, st2), Lg.No),
                            s1 => p => cp.local_end(funcs, x, s, s1, b, L, rs, fs, chs, t, ce, es2, loc, R2, {==}, hnz, p))))))))))

# FN.copy's second case: the source is the variable 0, and there is a local:
# its first local is shared
def cp.fn_local0(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +t: Bk.Term, +ce: U32, +es: List<&2, A.Ag>, +c: U32, +d0: Nat, +b: Nat,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}) == True{} : Bool},
  +hheld: {Hp.V.Held(x, st, L, c, d0, t) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +hfv: {U32.is_eq(Hp.Fv(Lg.St.cells(st), c), 0) == False{} : Bool},
  +hv: {U32.is_zero(cp.fc.v2(Hp.Fd(0n, Lg.St.cells(st), c), Hp.Fd(2n, Lg.St.cells(st), c),
      U32.from_nat(List.length(&2, A.Ag, es)))) == False{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, cp.fc.B(), cp.with_regs(st, [c, ce, U32.from_nat(List.length(&2, A.Ag, es)), 0]), b,
    st2 => cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No):
  +m = Lg.St.cells(st)
  +F0 = Hp.Fd(0n, m, c)
  +F2 = Hp.Fd(2n, m, c)
  +cl = U32.from_nat(List.length(&2, A.Ag, es))
  +hd = cp.v2_dec(U32.is_eq(U32.and(F0, 63), Mc.T.var()), U32.is_eq(F2, 0), U32.is_ne(cl, 0), hv)
  +h12 = K.bool.and_l(U32.is_eq(U32.and(F0, 63), Mc.T.var()) && U32.is_eq(F2, 0), U32.is_ne(cl, 0), hd)
  +b1 = K.bool.and_l(U32.is_eq(U32.and(F0, 63), Mc.T.var()), U32.is_eq(F2, 0), h12)
  +b2 = K.bool.and_r(U32.is_eq(U32.and(F0, 63), Mc.T.var()), U32.is_eq(F2, 0), h12)
  +b3 = K.bool.and_r(U32.is_eq(U32.and(F0, 63), Mc.T.var()) && U32.is_eq(F2, 0), U32.is_ne(cl, 0), hd)
  +etg = {cp.u32_is_eq_ok(U32.and(F0, 63), Mc.T.var(), b1) : {Hp.Tg(m, c) == 0 : U32}}
  +eF2 = cp.u32_is_eq_ok(F2, 0, b2)
  +hj = cp.len_pos(es, b3)
  +hfvz = {hfv : {U32.is_zero(Hp.Fv(m, c)) == False{} : Bool}}
  cp.fn_local0.k(funcs, x, st, L, rs, fs, chs, t, ce, es, c, d0, b, hs, hheld, hb, hfvz, etg, eF2,
    cp.chain_local0(x, st, L, rs, fs, chs, ce, es, hs, hj))

def cp.mb_eq(r: Maybe<&2, U32>, +v: U32, +h: {I.Mb.is(r, v) == True{} : Bool}) -> {r == Some{v} : Maybe<&2, U32>}:
  match r:
    case Some{+u}:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, u, v, HpV.agree.u32.cmp.eq(u, v, h))
    case None{}:
      K.bool.ff({None{} == Some{v} : Maybe<&2, U32>}, h)

# the law, from the run of FN.copy_slow's body
def cp.copy_spec_of(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +wt: Bool, +c: U32, +t: Bk.Term, +ce: U32,
  +es: List<&2, A.Ag>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}) == True{} : Bool},
  +hc: {I.Mb.is(Lg.Reg(st, R.Copy.src(wt)), c) && Hp.V.Held(x, st, L, c, R.Copy.depth(wt), t) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) &&
    (Nat.is_le(List.length(&2, A.Ag, es), R.Copy.depth(wt)) || Hp.Fl(Lg.St.cells(st), c, Mc.F.static())) == True{} : Bool},
  +he: {I.Mb.is(Lg.Reg(st, Mc.R.cenv()), ce) && I.Mb.is(Lg.Reg(st, Mc.R.clen()), U32.from_nat(List.length(&2, A.Ag, es))) ==
    True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  hslow: @+hheld: {Hp.V.Held(x, st, L, c, R.Copy.depth(wt), t) == True{} : Bool} ->
    @+hall: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool} ->
    @+hds: {Nat.is_le(List.length(&2, A.Ag, es), R.Copy.depth(wt)) || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == True{} : Bool} ->
    @+hfv: {U32.is_eq(Hp.Fv(Lg.St.cells(st), c), 0) == False{} : Bool} ->
    @+hv: {U32.is_zero(cp.fc.v2(Hp.Fd(0n, Lg.St.cells(st), c), Hp.Fd(2n, Lg.St.cells(st), c),
      U32.from_nat(List.length(&2, A.Ag, es)))) == True{} : Bool} ->
    Lg.Tot.go(R.Funcs(extra), True{}, cp.fn_body(Mc.Fn.copy_slow()),
    cp.with_regs(st, [c, ce, U32.from_nat(List.length(&2, A.Ag, es)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    R.Copy.budget(x, L, t, es), st2 => cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No)) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.copy(Mc.R.n(), R.Copy.src(wt)), st, R.Copy.budget(x, L, t, es),
    st2 => cp.CopyQ(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No):
  +d0 = R.Copy.depth(wt)
  +h123 = K.bool.and_l(I.Mb.is(Lg.Reg(st, R.Copy.src(wt)), c) && Hp.V.Held(x, st, L, c, d0, t) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L),
    Nat.is_le(List.length(&2, A.Ag, es), d0) || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), hc)
  +hds = K.bool.and_r(I.Mb.is(Lg.Reg(st, R.Copy.src(wt)), c) && Hp.V.Held(x, st, L, c, d0, t) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L),
    Nat.is_le(List.length(&2, A.Ag, es), d0) || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), hc)
  +h12 = K.bool.and_l(I.Mb.is(Lg.Reg(st, R.Copy.src(wt)), c) && Hp.V.Held(x, st, L, c, d0, t),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L), h123)
  +hall = K.bool.and_r(I.Mb.is(Lg.Reg(st, R.Copy.src(wt)), c) && Hp.V.Held(x, st, L, c, d0, t),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L), h123)
  +hmc = K.bool.and_l(I.Mb.is(Lg.Reg(st, R.Copy.src(wt)), c), Hp.V.Held(x, st, L, c, d0, t), h12)
  +hheld = K.bool.and_r(I.Mb.is(Lg.Reg(st, R.Copy.src(wt)), c), Hp.V.Held(x, st, L, c, d0, t), h12)
  +hce = K.bool.and_l(I.Mb.is(Lg.Reg(st, Mc.R.cenv()), ce), I.Mb.is(Lg.Reg(st, Mc.R.clen()), U32.from_nat(List.length(&2, A.Ag, es))), he)
  +hcl = K.bool.and_r(I.Mb.is(Lg.Reg(st, Mc.R.cenv()), ce), I.Mb.is(Lg.Reg(st, Mc.R.clen()), U32.from_nat(List.length(&2, A.Ag, es))), he)
  cp.copy_outer(extra, x, st, L, rs, fs, chs, wt, c, t, ce, es, hs,
    cp.mb_eq(Lg.Reg(st, R.Copy.src(wt)), c, hmc), cp.mb_eq(Lg.Reg(st, Mc.R.cenv()), ce, hce),
    cp.mb_eq(Lg.Reg(st, Mc.R.clen()), U32.from_nat(List.length(&2, A.Ag, es)), hcl),
    cp.copy_fn(R.Funcs(extra), x, st, L, rs, fs, chs, t, ce, es, c, d0, R.Copy.budget(x, L, t, es), hs, hheld, hall, hds, hb,
      hfv => hv => cp.fn_local0(R.Funcs(extra), x, st, L, rs, fs, chs, t, ce, es, c, d0, R.Copy.budget(x, L, t, es), hs, hheld, hb, hfv, hv),
      hfv => hv => cp.fc_C(extra, x, st, L, rs, fs, chs, t, ce, es, c, R.Copy.budget(x, L, t, es),
        hslow(hheld, hall, hds), hfv, hv)))
