# compiler: what a shared source reads as (helpers of copy_loop.bend)
# ===================================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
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
import ./spec.bend as R
import ../heap/view.bend as HpV
import ../heap/count.bend as HpC
import ./prims.bend as PR
import ./copy.bend as P

# a Var cell (fv not 0) checks alike at any depth
def cs.chk_var(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d1: Nat, +d2: Nat,
  +hfv: {U32.is_zero(Hp.Fv(m, c)) == False{} : Bool}) ->
  {Hp.V.chk(x, m, c, d1, Bk.Term.Var{U32.to_nat(Hp.Fd(2n, m, c))}) == Hp.V.chk(x, m, c, d2, Bk.Term.Var{U32.to_nat(Hp.Fd(2n, m, c))}) : Bool}:
  +v = {Bk.Term.Var{U32.to_nat(Hp.Fd(2n, m, c))} : Bk.Term}
  +zf = U32.is_zero(Hp.Fv(m, c))
  Equal.trans(Bool, Hp.V.chk(x, m, c, d1, v),
    Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(v)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), v, False{})) &&
      (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), v) &&
      Hp.V.leaf.ok(x, False{}, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d1, v) && Hp.V.fv.ok(m, c) && Hp.V.st.ok(m, c),
    Hp.V.chk(x, m, c, d2, v),
    Equal.cong(Bool, Bool, z => Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(v)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), v, False{})) &&
      (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), v) &&
      Hp.V.leaf.ok(x, z, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d1, v) && Hp.V.fv.ok(m, c) && Hp.V.st.ok(m, c), zf, False{}, hfv),
    Equal.cong(Bool, Bool, z => Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(v)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), v, False{})) &&
      (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), v) &&
      Hp.V.leaf.ok(x, z, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d2, v) && Hp.V.fv.ok(m, c) && Hp.V.st.ok(m, c), False{}, zf,
      Equal.sym(Bool, zf, False{}, hfv)))

def cs.keep_var(z: Bool, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d1: Nat, +d2: Nat,
  +hfv: {U32.is_zero(Hp.Fv(m, c)) == False{} : Bool}) ->
  {Hp.V.keep(z, Some{Bk.Term.Var{U32.to_nat(Hp.Fd(2n, m, c))}}, x, m, c, d1) ==
    Hp.V.keep(z, Some{Bk.Term.Var{U32.to_nat(Hp.Fd(2n, m, c))}}, x, m, c, d2) : Maybe<&2, Bk.Term>}:
  match z:
    case True{}:
      {==}
    case False{}:
      +v = {Bk.Term.Var{U32.to_nat(Hp.Fd(2n, m, c))} : Bk.Term}
      Equal.cong(Bool, Maybe<&2, Bk.Term>, b => Bool.pick(Maybe<&2, Bk.Term>, b, Some{v}, None{}),
        Hp.V.chk(x, m, c, d1, v), Hp.V.chk(x, m, c, d2, v), cs.chk_var(x, m, c, d1, d2, hfv))

def cs.keep_build_var(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +q: Bk.Quan, r2: Nat -> Maybe<&2, Bk.Term>,
  r3: Nat -> Maybe<&2, Bk.Term>,
  r3p: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  +etg: {Hp.Tg(m, c) == 0 : U32},
  +hfv: {U32.is_zero(Hp.Fv(m, c)) == False{} : Bool}) ->
  {Hp.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, q, r2, r3, r3p), x, m, c, d) ==
    Hp.V.keep(U32.is_zero(c), Some{Bk.Term.Var{U32.to_nat(Hp.Fd(2n, m, c))}}, x, m, c, d) : Maybe<&2, Bk.Term>}:
  +R = Hp.V.keep(U32.is_zero(c), Some{Bk.Term.Var{U32.to_nat(Hp.Fd(2n, m, c))}}, x, m, c, d)
  %Equal.sym(U32, Hp.Tg(m, c), 0, etg) :
    {Hp.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(_), x, m, c, d, q, r2, r3, r3p), x, m, c, d) == R : Maybe<&2, Bk.Term>}
  %Equal.sym(Bool, U32.is_zero(Hp.Fv(m, c)), False{}, hfv) :
    {Hp.V.keep(U32.is_zero(c), Some{Bk.Term.Var{Bool.pick(Nat, _, d, U32.to_nat(Hp.Fd(2n, m, c)))}}, x, m, c, d) == R : Maybe<&2, Bk.Term>}
  {==}

# a Var cell (fv not 0) reads as the same term at any depth
def cs.var_depth(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d1: Nat, +d2: Nat, +u: Bk.Term,
  +htm: {Hp.V.tm(g, x, m, c, d1) == Some{u} : Maybe<&2, Bk.Term>},
  +etg: {Hp.Tg(m, c) == 0 : U32},
  +hfv: {U32.is_zero(Hp.Fv(m, c)) == False{} : Bool}) ->
  {Hp.V.tm(g, x, m, c, d2) == Some{u} : Maybe<&2, Bk.Term>}:
  match g:
    case 0n:
      P.cp.none_ne_some(Bk.Term, {Hp.V.tm(0n, x, m, c, d2) == Some{u} : Maybe<&2, Bk.Term>}, u, htm)
    case 1n:
      +v = {Bk.Term.Var{U32.to_nat(Hp.Fd(2n, m, c))} : Bk.Term}
      +K1 = Hp.V.keep(U32.is_zero(c), Some{v}, x, m, c, d1)
      +K2 = Hp.V.keep(U32.is_zero(c), Some{v}, x, m, c, d2)
      Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n, x, m, c, d2), K2, Some{u},
        cs.keep_build_var(x, m, c, d2, Hp.V.quan(Hp.Qn(m, c)), e => None{}, e => None{}, tg => a => b => k => None{}, etg, hfv),
        Equal.trans(Maybe<&2, Bk.Term>, K2, K1, Some{u}, Equal.sym(Maybe<&2, Bk.Term>, K1, K2, cs.keep_var(U32.is_zero(c), x, m, c, d1, d2, hfv)),
          Equal.trans(Maybe<&2, Bk.Term>, K1, Hp.V.tm(1n, x, m, c, d1), Some{u},
            Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(1n, x, m, c, d1), K1,
              cs.keep_build_var(x, m, c, d1, Hp.V.quan(Hp.Qn(m, c)), e => None{}, e => None{}, tg => a => b => k => None{}, etg, hfv)),
            htm)))
    case 2n++f2:
      +v = {Bk.Term.Var{U32.to_nat(Hp.Fd(2n, m, c))} : Bk.Term}
      +K1 = Hp.V.keep(U32.is_zero(c), Some{v}, x, m, c, d1)
      +K2 = Hp.V.keep(U32.is_zero(c), Some{v}, x, m, c, d2)
      Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(2n+f2, x, m, c, d2), K2, Some{u},
        cs.keep_build_var(x, m, c, d2, Hp.V.quan(Hp.Qn(m, c)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), e),
          tg => e1 => e2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), e1),
            Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), e2), k), etg, hfv),
        Equal.trans(Maybe<&2, Bk.Term>, K2, K1, Some{u}, Equal.sym(Maybe<&2, Bk.Term>, K1, K2, cs.keep_var(U32.is_zero(c), x, m, c, d1, d2, hfv)),
          Equal.trans(Maybe<&2, Bk.Term>, K1, Hp.V.tm(2n+f2, x, m, c, d1), Some{u},
            Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(2n+f2, x, m, c, d1), K1,
              cs.keep_build_var(x, m, c, d1, Hp.V.quan(Hp.Qn(m, c)),
                e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
                e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), e),
                tg => e1 => e2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), e1),
                  Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), e2), k), etg, hfv)),
            htm)))

# a Var cell whose index is below d is bound at d
def cs.rc_var(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +etg: {Hp.Tg(m, c) == 0 : U32}, +hlt: {Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d) == True{} : Bool}) ->
  {Hp.V.rc(1n+f, m, c, d) == True{} : Bool}:
  %Equal.sym(U32, Hp.Tg(m, c), 0, etg) : {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n)))) &&
    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))))) == True{} : Bool}
  K.bool.or_r(U32.is_zero(Hp.Fv(m, c)), Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d), hlt)

# double keeps the order
def cs.dbl_le(a: Nat, b: Nat, h: N.Le(a, b)) -> N.Le(Nat.double(a), Nat.double(b)):
  match a b:
    case 0n _:
      N.le_zero(Nat.double(b))
    case 1n+p 0n:
      Empty.absurd(N.Le(Nat.double(1n+p), 0n), h)
    case 1n+p 1n+q:
      cs.dbl_le(p, q, h)

# an inc adds at most one
def cs.winc_le(+n: Nat, +a: Word(n)) -> N.Le(Word.to_nat(n, Word.inc(n, a)), 1n+Word.to_nat(n, a)):
  match n:
    case 0n:
      match a:
        case WNil{}:
          N.le_zero(1n)
    case 1n+p:
      match a:
        case WCon{False{}, +t}:
          N.le_refl(1n+Nat.double(Word.to_nat(p, t)))
        case WCon{True{}, +t}:
          cs.dbl_le(Word.to_nat(p, Word.inc(p, t)), 1n+Word.to_nat(p, t), cs.winc_le(p, t))

# a U32 inc adds at most one
def cs.inc_le(+u: U32) -> N.Le(U32.to_nat(U32.inc(u)), 1n+U32.to_nat(u)):
  match u:
    case U32{+w}:
      cs.winc_le(32n, w)

# to_nat of from_nat of n is at most n
def cs.tn_le(+n: Nat) -> N.Le(U32.to_nat(U32.from_nat(n)), n):
  match n:
    case 0n:
      N.le_zero(0n)
    case 1n+p:
      N.le_trans(U32.to_nat(U32.inc(U32.from_nat(p))), 1n+U32.to_nat(U32.from_nat(p)), 1n+p,
        cs.inc_le(U32.from_nat(p)), cs.tn_le(p))

# the fv facts of the kids of an auxiliary pair cell whose fv is at most cj
def cs.aux_rc(+F: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +p: U32, +tg: U32, +cj: Nat, +e2: Nat, +e3: Nat,
  +a: Bk.Term, +b: Bk.Term,
  +htg: {Bool.or(U32.is_eq(tg, Mc.T.pair()), U32.is_eq(tg, Mc.T.rwt_pf())) == True{} : Bool},
  +hac: {Hp.V.aux.chk(m, p, tg) == True{} : Bool},
  +hfv: {U32.is_lt(Hp.Fv(m, p), 524287) == True{} : Bool},
  +hle: {Nat.is_le(U32.to_nat(Hp.Fv(m, p)), cj) == True{} : Bool},
  +ea: {Hp.V.tm(F, x, m, Hp.Fd(2n, m, p), e2) == Some{a} : Maybe<&2, Bk.Term>},
  +eb: {Hp.V.tm(F, x, m, Hp.Fd(3n, m, p), e3) == Some{b} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.rc(1n+F, m, p, cj) == True{} : Bool}:
  +etg = P.cp.aux_chk_tg(m, p, tg, hac)
  +hnb = P.cp.aux_chk_nb(m, p, tg, hac)
  +hfvok = P.cp.aux_chk_fv(m, p, tg, hac)
  +hnz = P.cp.or_elim(U32.is_eq(tg, Mc.T.pair()), U32.is_eq(tg, Mc.T.rwt_pf()), {U32.is_zero(tg) == False{} : Bool}, htg,
    h1 => (%Equal.sym(U32, tg, Mc.T.pair(), P.cp.u32_is_eq_ok(tg, Mc.T.pair(), h1)) : {U32.is_zero(_) == False{} : Bool}; {==}),
    h2 => (%Equal.sym(U32, tg, Mc.T.rwt_pf(), P.cp.u32_is_eq_ok(tg, Mc.T.rwt_pf(), h2)) : {U32.is_zero(_) == False{} : Bool}; {==}))
  +e0 = Equal.trans(Bool, U32.is_zero(Hp.Tg(m, p)), U32.is_zero(tg), False{}, Equal.cong(U32, Bool, z => U32.is_zero(z), Hp.Tg(m, p), tg, etg), hnz)
  +efv = P.cp.u32_is_eq_ok(Hp.Fv(m, p), Hp.V.fv.kids(m, p),
    (%e0 : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, p)) || U32.is_eq(Hp.Fv(m, p), Hp.V.fv.var(Hp.Fd(2n, m, p))), U32.is_eq(Hp.Fv(m, p), Hp.V.fv.kids(m, p))) == True{} : Bool}; hfvok))
  +emk = P.cp.or_elim(U32.is_eq(tg, Mc.T.pair()), U32.is_eq(tg, Mc.T.rwt_pf()), {Hs.Tbl.mask(tg) == 3 : U32}, htg,
    h1 => (%Equal.sym(U32, tg, Mc.T.pair(), P.cp.u32_is_eq_ok(tg, Mc.T.pair(), h1)) : {Hs.Tbl.mask(_) == 3 : U32}; {==}),
    h2 => (%Equal.sym(U32, tg, Mc.T.rwt_pf(), P.cp.u32_is_eq_ok(tg, Mc.T.rwt_pf(), h2)) : {Hs.Tbl.mask(_) == 3 : U32}; {==}))
  +eb3 = P.cp.or_elim(U32.is_eq(tg, Mc.T.pair()), U32.is_eq(tg, Mc.T.rwt_pf()), {Hs.Tbl.bind(tg, 3n) == 0n : Nat}, htg,
    h1 => (%Equal.sym(U32, tg, Mc.T.pair(), P.cp.u32_is_eq_ok(tg, Mc.T.pair(), h1)) : {Hs.Tbl.bind(_, 3n) == 0n : Nat}; {==}),
    h2 => (%Equal.sym(U32, tg, Mc.T.rwt_pf(), P.cp.u32_is_eq_ok(tg, Mc.T.rwt_pf(), h2)) : {Hs.Tbl.bind(_, 3n) == 0n : Nat}; {==}))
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
  +hk2_le_max = P.cp.u32_le_max_l(k2, k3)
  +hk3_le_max = P.cp.u32_le_max_r(k2, k3)
  +hk2_lt = P.cp.u32_lt_of_le_lt(k2, U32.max(k2, k3), 524287, hk2_le_max, hmax_lt)
  +hk3_lt = P.cp.u32_lt_of_le_lt(k3, U32.max(k2, k3), 524287, hk3_le_max, hmax_lt)
  +hk2_le = P.cp.fromT(Nat.is_le(U32.to_nat(k2), cj), N.le_trans(U32.to_nat(k2), U32.to_nat(U32.max(k2, k3)), cj,
    P.cp.u32_le_to_nat(k2, U32.max(k2, k3), hk2_le_max), N.toLe(U32.to_nat(U32.max(k2, k3)), cj, hmax_le)))
  +hk3_le = P.cp.fromT(Nat.is_le(U32.to_nat(k3), cj), N.le_trans(U32.to_nat(k3), U32.to_nat(U32.max(k2, k3)), cj,
    P.cp.u32_le_to_nat(k3, U32.max(k2, k3), hk3_le_max), N.toLe(U32.to_nat(U32.max(k2, k3)), cj, hmax_le)))
  +hbk2_sm = P.cp.or_elim(U32.is_eq(tg, Mc.T.pair()), U32.is_eq(tg, Mc.T.rwt_pf()),
    {U32.to_nat(U32.from_nat(bk2)) == bk2 : Nat}, htg,
    h1 => (%Equal.sym(U32, tg, Mc.T.pair(), P.cp.u32_is_eq_ok(tg, Mc.T.pair(), h1)) : {U32.to_nat(U32.from_nat(Hs.Tbl.bind(_, 2n))) == Hs.Tbl.bind(_, 2n) : Nat}; {==}),
    h2 => (%Equal.sym(U32, tg, Mc.T.rwt_pf(), P.cp.u32_is_eq_ok(tg, Mc.T.rwt_pf(), h2)) : {U32.to_nat(U32.from_nat(Hs.Tbl.bind(_, 2n))) == Hs.Tbl.bind(_, 2n) : Nat}; {==}))
  +hfv2_lt = P.cp.down_lt_max_inv(Hp.Fv(m, Hp.Fd(2n, m, p)), U32.from_nat(bk2), hk2_lt, P.cp.u32_shrn_13_le_max(Hp.Fd(0n, m, Hp.Fd(2n, m, p))))
  +hfv3_lt = P.cp.down_lt_max_inv(Hp.Fv(m, Hp.Fd(3n, m, p)), 0, hk3_lt, P.cp.u32_shrn_13_le_max(Hp.Fd(0n, m, Hp.Fd(3n, m, p))))
  +hfv2_le = P.cp.down_le_inv(Hp.Fv(m, Hp.Fd(2n, m, p)), U32.from_nat(bk2), cj, bk2, hbk2_sm, hfv2_lt, hk2_le)
  +hfv3_le = P.cp.down_le_inv(Hp.Fv(m, Hp.Fd(3n, m, p)), 0, cj, 0n, {==}, hfv3_lt, hk3_le)
  +r2 = Hp.view.rc_fv(F, x, m, Hp.Fd(2n, m, p), Nat.add(cj, bk2), e2, a, hfv2_lt, hfv2_le, ea)
  +r3 = Hp.view.rc_fv(F, x, m, Hp.Fd(3n, m, p), Nat.add(cj, 0n), e3, b, hfv3_lt, hfv3_le, eb)
  +emask = P.cp.vmask_not_build(m, p, hnb)
  +R2 = Hp.V.rc(F, m, Hp.Fd(2n, m, p), Nat.add(cj, Hs.Tbl.bind(tg, 2n)))
  +R3 = Hp.V.rc(F, m, Hp.Fd(3n, m, p), Nat.add(cj, 0n))
  %Equal.sym(U32, Hp.V.mask(m, p), Hs.Tbl.mask(Hp.Tg(m, p)), emask) :
    {Bool.pick(Bool, U32.is_zero(Hp.Tg(m, p)), U32.is_zero(Hp.Fv(m, p)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, p)), cj),
      Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(F, m, Hp.Fd(2n, m, p), Nat.add(cj, Hs.Tbl.bind(Hp.Tg(m, p), 2n)))) &&
      Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(F, m, Hp.Fd(3n, m, p), Nat.add(cj, Hs.Tbl.bind(Hp.Tg(m, p), 3n))))) == True{} : Bool}
  %Equal.sym(U32, Hp.Tg(m, p), tg, etg) :
    {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, p)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, p)), cj),
      Hp.V.rc.kid(U32.and(Hs.Tbl.mask(_), 1), Hp.V.rc(F, m, Hp.Fd(2n, m, p), Nat.add(cj, Hs.Tbl.bind(_, 2n)))) &&
      Hp.V.rc.kid(U32.and(Hs.Tbl.mask(_), 2), Hp.V.rc(F, m, Hp.Fd(3n, m, p), Nat.add(cj, Hs.Tbl.bind(_, 3n))))) == True{} : Bool}
  %Equal.sym(U32, Hs.Tbl.mask(tg), 3, emk) :
    {Bool.pick(Bool, U32.is_zero(tg), U32.is_zero(Hp.Fv(m, p)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, p)), cj),
      Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(F, m, Hp.Fd(2n, m, p), Nat.add(cj, Hs.Tbl.bind(tg, 2n)))) &&
      Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(F, m, Hp.Fd(3n, m, p), Nat.add(cj, Hs.Tbl.bind(tg, 3n))))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_zero(tg), False{}, hnz) :
    {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, p)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, p)), cj),
      Hp.V.rc.kid(U32.and(3, 1), R2) &&
      Hp.V.rc.kid(U32.and(3, 2), Hp.V.rc(F, m, Hp.Fd(3n, m, p), Nat.add(cj, Hs.Tbl.bind(tg, 3n))))) == True{} : Bool}
  %Equal.sym(Nat, Hs.Tbl.bind(tg, 3n), 0n, eb3) :
    {Hp.V.rc.kid(U32.and(3, 1), R2) && Hp.V.rc.kid(U32.and(3, 2), Hp.V.rc(F, m, Hp.Fd(3n, m, p), Nat.add(cj, _))) == True{} : Bool}
  K.bool.and_i(Hp.V.rc.kid(U32.and(3, 1), R2), Hp.V.rc.kid(U32.and(3, 2), R3), r2, r3)

# more levels read the same cells of a cell whose two kids read as terms
def cs.aux_cells_more(+f: Nat, +h: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +p: U32, +d2: Nat, +d3: Nat, +a: Bk.Term, +b: Bk.Term,
  +ea: {Hp.V.tm(f, x, m, Hp.Fd(2n, m, p), d2) == Some{a} : Maybe<&2, Bk.Term>},
  +eb: {Hp.V.tm(f, x, m, Hp.Fd(3n, m, p), d3) == Some{b} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.cells(Nat.add(1n+f, h), m, p) == Hp.V.cells(1n+f, m, p) : List<&2, U32>}:
  +e2 = P.cp.vcells_more(f, h, x, m, Hp.Fd(2n, m, p), d2, a, ea)
  +e3 = P.cp.vcells_more(f, h, x, m, Hp.Fd(3n, m, p), d3, b, eb)
  +mk = Hp.V.mask(m, p)
  +C2 = Hp.V.cells(f, m, Hp.Fd(2n, m, p))
  +C3 = Hp.V.cells(f, m, Hp.Fd(3n, m, p))
  +H2 = Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, p))
  +H3 = Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, p))
  %Equal.sym(List<&2, U32>, H2, C2, e2) :
    {Con{p, Hp.V.app(U32.and(mk, 1), _, Hp.V.app(U32.and(mk, 2), H3, []))} == Hp.V.cells(1n+f, m, p) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, H3, C3, e3) :
    {Con{p, Hp.V.app(U32.and(mk, 1), C2, Hp.V.app(U32.and(mk, 2), _, []))} == Hp.V.cells(1n+f, m, p) : List<&2, U32>}
  {==}

# equal head bits: the words differ in their tails
def cs.fin_ne(t: Cmp, b: Bool, +h: {Cmp.is_eq(Word.cmp.fin(b, b, t)) == False{} : Bool}) -> {Cmp.is_eq(t) == False{} : Bool}:
  match t:
    case LT{}:
      {==}
    case GT{}:
      {==}
    case EQ{}:
      match b:
        case False{}:
          K.bool.tf({Cmp.is_eq(EQ{}) == False{} : Bool}, h)
        case True{}:
          K.bool.tf({Cmp.is_eq(EQ{}) == False{} : Bool}, h)

# two stores at different cells commute
def cs.set_at_comm(+n: Nat, +a: Word(n), +b: Word(n), m: Cr.Cir.Cells, +x: Cr.Cir.Cell, +y: Cr.Cir.Cell,
  +h: {Cmp.is_eq(Word.cmp(n, a, b)) == False{} : Bool}) ->
  {Cr.Cir.Cells.set.at(n, a, Cr.Cir.Cells.set.at(n, b, m, y), x) == Cr.Cir.Cells.set.at(n, b, Cr.Cir.Cells.set.at(n, a, m, x), y) : Cr.Cir.Cells}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          K.bool.tf({Cr.Cir.Cells.set.at(0n, WNil{}, Cr.Cir.Cells.set.at(0n, WNil{}, m, y), x) == Cr.Cir.Cells.set.at(0n, WNil{}, Cr.Cir.Cells.set.at(0n, WNil{}, m, x), y) : Cr.Cir.Cells}, h)
    case 1n+p:
      match a:
        case WCon{ba, +ta}:
          match ba:
            case False{}:
              match b:
                case WCon{bb, +tb}:
                  match bb m:
                    case False{} Cr.Cir.Cells.node{lo, hi}:
                      Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{z, hi}, Cr.Cir.Cells.set.at(p, ta, Cr.Cir.Cells.set.at(p, tb, lo, y), x), Cr.Cir.Cells.set.at(p, tb, Cr.Cir.Cells.set.at(p, ta, lo, x), y), cs.set_at_comm(p, ta, tb, lo, x, y, cs.fin_ne(Word.cmp(p, ta, tb), False{}, h)))
                    case False{} Cr.Cir.Cells.none{}:
                      Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{z, Cr.Cir.Cells.none{}}, Cr.Cir.Cells.set.at(p, ta, Cr.Cir.Cells.set.at(p, tb, Cr.Cir.Cells.none{}, y), x), Cr.Cir.Cells.set.at(p, tb, Cr.Cir.Cells.set.at(p, ta, Cr.Cir.Cells.none{}, x), y), cs.set_at_comm(p, ta, tb, Cr.Cir.Cells.none{}, x, y, cs.fin_ne(Word.cmp(p, ta, tb), False{}, h)))
                    case False{} Cr.Cir.Cells.one{_}:
                      Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{z, Cr.Cir.Cells.none{}}, Cr.Cir.Cells.set.at(p, ta, Cr.Cir.Cells.set.at(p, tb, Cr.Cir.Cells.none{}, y), x), Cr.Cir.Cells.set.at(p, tb, Cr.Cir.Cells.set.at(p, ta, Cr.Cir.Cells.none{}, x), y), cs.set_at_comm(p, ta, tb, Cr.Cir.Cells.none{}, x, y, cs.fin_ne(Word.cmp(p, ta, tb), False{}, h)))
                    case True{} Cr.Cir.Cells.node{lo, hi}:
                      {==}
                    case True{} Cr.Cir.Cells.none{}:
                      {==}
                    case True{} Cr.Cir.Cells.one{_}:
                      {==}
            case True{}:
              match b:
                case WCon{bb, +tb}:
                  match bb m:
                    case False{} Cr.Cir.Cells.node{lo, hi}:
                      {==}
                    case False{} Cr.Cir.Cells.none{}:
                      {==}
                    case False{} Cr.Cir.Cells.one{_}:
                      {==}
                    case True{} Cr.Cir.Cells.node{lo, hi}:
                      Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{lo, z}, Cr.Cir.Cells.set.at(p, ta, Cr.Cir.Cells.set.at(p, tb, hi, y), x), Cr.Cir.Cells.set.at(p, tb, Cr.Cir.Cells.set.at(p, ta, hi, x), y), cs.set_at_comm(p, ta, tb, hi, x, y, cs.fin_ne(Word.cmp(p, ta, tb), True{}, h)))
                    case True{} Cr.Cir.Cells.none{}:
                      Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{Cr.Cir.Cells.none{}, z}, Cr.Cir.Cells.set.at(p, ta, Cr.Cir.Cells.set.at(p, tb, Cr.Cir.Cells.none{}, y), x), Cr.Cir.Cells.set.at(p, tb, Cr.Cir.Cells.set.at(p, ta, Cr.Cir.Cells.none{}, x), y), cs.set_at_comm(p, ta, tb, Cr.Cir.Cells.none{}, x, y, cs.fin_ne(Word.cmp(p, ta, tb), True{}, h)))
                    case True{} Cr.Cir.Cells.one{_}:
                      Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{Cr.Cir.Cells.none{}, z}, Cr.Cir.Cells.set.at(p, ta, Cr.Cir.Cells.set.at(p, tb, Cr.Cir.Cells.none{}, y), x), Cr.Cir.Cells.set.at(p, tb, Cr.Cir.Cells.set.at(p, ta, Cr.Cir.Cells.none{}, x), y), cs.set_at_comm(p, ta, tb, Cr.Cir.Cells.none{}, x, y, cs.fin_ne(Word.cmp(p, ta, tb), True{}, h)))

# two stores at different cells commute (U32 cell numbers)
def cs.set_comm(m: Cr.Cir.Cells, +a: U32, +b: U32, +x: Cr.Cir.Cell, +y: Cr.Cir.Cell,
  +h: {U32.is_eq(a, b) == False{} : Bool}) ->
  {Cr.Cir.Cells.set(Cr.Cir.Cells.set(m, b, y), a, x) == Cr.Cir.Cells.set(Cr.Cir.Cells.set(m, a, x), b, y) : Cr.Cir.Cells}:
  match a b:
    case U32{+wa} U32{+wb}:
      cs.set_at_comm(32n, wa, wb, m, x, y, h)
