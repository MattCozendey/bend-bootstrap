import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as A
import ../store.bend as S
import ../check.bend as Ch
import ../live.bend as L
import ../read.bend as R
import ../known.bend as Kn
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check.bend as Cl
import ./live.bend as Ll
import ./top_nums.bend as T
import ./top_places.bend as Tp
import ../../../Theory/proofs/free.bend as Fr
import ./store_keep.bend as Sk

import ./impl.bend as I
import ../laws.bend as La
import ../../spec.bend as D

import ./top_core.bend as Co
import ./top_data.bend as Da
import ./top_over.bend as Ov


import ./known_terms.bend as Kt

import ./read_rel.bend as Rr
import ./read_freeze.bend as Fz
import ../../../Compiler/Prims/proofs/kit.bend as Pr
import ./store_mk.bend as Mk
import ./store_is.bend as Si
import ./store_bits.bend as B
import ./store_grow.bend as Gr
import ./store_two.bend as Tw
import ./read_named.bend as Rn
import ../../../Compiler/shared/wasm/half.bend as H
import ../../../Compiler/shared/wasm/host.bend as Ho
import ./read_def.bend as Rd

# The fast rules
# ==============

# A flag, and the number of a rule
# --------------------------------

type Low<-f: U32> is Data:
  Low.zero{e: {f == 0 : U32}}
  Low.one{e: {f == 1 : U32}}

def low_of(b: Bool, -f: U32, e: {f == U.U(Q.bit(b, 0n)) : U32}) -> Low<f>:
  match b:
    case False{}:
      Low.zero{e}
    case True{}:
      Low.one{e}

def low(+f: U32, h: {U32.shr(f) == 0 : U32}) -> Low<f>:
  +n = U32.to_nat(f)
  +en = T.u_nat(f)
  +hf = A.fits.u32(f)
  +e1 : {U.U(Q.half(n)) == 0 : U32} = (%Ho.shr.half(n, hf) : {_ == 0 : U32}; (%Equal.sym(U32, U.U(n), f, en) : {U32.shr(_) == 0 : U32}; h))
  +e2 : {Q.half(n) == 0n : Nat} = (%T.nat_u(Q.half(n), N.fits.le(32n, Q.half(n), n, Q.half.le(n), hf)) : {_ == 0n : Nat}; Equal.cong(U32, Nat, z => U32.to_nat(z), U.U(Q.half(n)), 0, e1))
  low_of(Q.odd(n), f, Equal.trans(U32, f, U.U(n), U.U(Q.bit(Q.odd(n), 0n)), Equal.sym(U32, U.U(n), f, en),
    (%e2 : {U.U(n) == U.U(Q.bit(Q.odd(n), _)) : U32}; Equal.cong(Nat, U32, z => U.U(z), n, Q.bit(Q.odd(n), Q.half(n)), Equal.sym(Nat, Q.bit(Q.odd(n), Q.half(n)), n, Q.halves(n))))))

# the flag of a def with the rule F
def With.rule(F: U32, f: U32) -> U32:
  U32.or(U32.shl(F), f)

type Flags<-F: U32> is Data:
  Flags{
    r0: {U32.shr(With.rule(F, 0)) == F : U32}, r1: {U32.shr(With.rule(F, 1)) == F : U32},
    o0: {U32.is_eq(U32.and(With.rule(F, 0), 1), 1) == False{} : Bool}, o1: {U32.is_eq(U32.and(With.rule(F, 1), 1), 1) == True{} : Bool}}

def flags_rule(-F: U32, g: Flags<F>, -f: U32, l: Low<f>) -> {U32.shr(With.rule(F, f)) == F : U32}:
  match g l:
    case Flags{r0, r1, o0, o1} Low.zero{e}:
      %Equal.sym(U32, f, 0, e) : {U32.shr(With.rule(F, _)) == F : U32}
      r0
    case Flags{r0, r1, o0, o1} Low.one{e}:
      %Equal.sym(U32, f, 1, e) : {U32.shr(With.rule(F, _)) == F : U32}
      r1

def flags_open(-F: U32, g: Flags<F>, -f: U32, l: Low<f>) -> {U32.is_eq(U32.and(With.rule(F, f), 1), 1) == U32.is_eq(U32.and(f, 1), 1) : Bool}:
  match g l:
    case Flags{r0, r1, o0, o1} Low.zero{e}:
      %Equal.sym(U32, f, 0, e) : {U32.is_eq(U32.and(With.rule(F, _), 1), 1) == U32.is_eq(U32.and(_, 1), 1) : Bool}
      o0
    case Flags{r0, r1, o0, o1} Low.one{e}:
      %Equal.sym(U32, f, 1, e) : {U32.is_eq(U32.and(With.rule(F, _), 1), 1) == U32.is_eq(U32.and(_, 1), 1) : Bool}
      o1

# One rule
# --------

def Ruled(x: S.Def, F: U32) -> S.Def:
  match x:
    case S.Def{i, t, b, f}:
      S.Def{i, t, b, With.rule(F, f)}

def Tab(ok: Bool, +t: Ar.Tree<S.Def>, k: U32, x: S.Def, F: U32) -> Ar.Tree<S.Def>:
  match ok:
    case True{}:
      P.With(S.Def, t, k, Ruled(x, F))
    case False{}:
      t

def put_is(ok: Bool, +t: Ar.Tree<S.Def>, +k: U32, x: S.Def, +F: U32) -> {Kn.Rule.put(ok, Ar.arr(S.Def, t), k, x, F) == Kn.Rule{Ar.arr(S.Def, Tab(ok, t, k, x, F)), ok} : Kn.Rule}:
  match ok x:
    case True{} S.Def{+i, +a, +b, +f}:
      Equal.cong(Array<S.Def>, Kn.Rule, z => Kn.Rule{z, True{}}, Array.set(S.Def, Ar.arr(S.Def, t), k, S.Def{i, a, b, With.rule(F, f)}), Ar.arr(S.Def, P.With(S.Def, t, k, S.Def{i, a, b, With.rule(F, f)})), P.set_is(S.Def, t, k, S.Def{i, a, b, With.rule(F, f)}))
    case False{} _:
      {==}

def Same(ok: Bool, x: S.Def, body: U32) -> Bool:
  Bool.and(ok, Kn.Def.has(x, body))

def of_is(+t: Ar.Tree<S.Def>, +ok: Bool, +k: U32, +body: U32, +F: U32) -> {Kn.Rule.of(Ar.arr(S.Def, t), ok, k, body, F) == Kn.Rule{Ar.arr(S.Def, Tab(Same(ok, P.At(S.Def, t, k), body), t, k, P.At(S.Def, t, k), F)), Same(ok, P.At(S.Def, t, k), body)} : Kn.Rule}:
  %Equal.sym(Array<S.Def> & S.Def, Array.get(S.Def, Ar.arr(S.Def, t), k), (Ar.arr(S.Def, t), P.At(S.Def, t, k)), P.get_is(S.Def, t, k)) : {Kn.Rule.at(_, ok, k, body, F) == Kn.Rule{Ar.arr(S.Def, Tab(Same(ok, P.At(S.Def, t, k), body), t, k, P.At(S.Def, t, k), F)), Same(ok, P.At(S.Def, t, k), body)} : Kn.Rule}
  put_is(Same(ok, P.At(S.Def, t, k), body), t, k, P.At(S.Def, t, k), F)

# a def of ds that has the body KT
type BodyIs<-ds: List<&2, Bk.Def>, -k: Mg.Name, -KT: Bk.Term> is Data:
  BodyIs{n: Mg.Name, T: Bk.Term, o: Bool, e: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, KT, o}} : Maybe<Bk.Def>}}

type RuledIs<-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -k: U32, -x: S.Def, -KT: Bk.Term> is Data:
  RuledIs{d: St.DefOk<N, ds, w, k, x>, b: BodyIs<ds, Mg.Names.get(N, k), KT>}

def ruled(
  +N: Mg.Names, uc: St.Uncut(N), -ds: List<&2, Bk.Def>, -w: Mg.Rows, -q: Bool, -rows: Ar.Tree<S.Row>, rk: St.Rows.Ok(q, w, w, rows), +k: U32, -x: S.Def, +body: U32, -KT: Bk.Term, +F: U32, +fg: Flags<F>,
  pb: Mg.Is<N, w, body, KT>, ru: St.RuleOk<ds, Mg.Names.get(N, k), KT, F>, pl: {Rr.Def.rule(x) == 0 : U32}, +h: {Kn.Def.has(x, body) == True{} : Bool}, o: St.DefOk<N, ds, w, k, x>
) -> RuledIs<N, ds, w, k, Ruled(x, F), KT>:
  match o:
    case St.DefOk.none{e}:
      K.ff(RuledIs<N, ds, w, k, Ruled(x, F), KT>, (%e : {Kn.Def.has(_, body) == True{} : Bool}; h))
    case St.DefOk.out{kc}:
      St.cut_open(RuledIs<N, ds, w, k, Ruled(x, F), KT>, Mg.Names.cut(N, k), kc, St.uncut_open(N, k, uc))
    case St.DefOk.some{+i, +t, +b, +f, +e, j, +T, +v, +o, hk, nz, pl2, gi, +gb, gj, pt, +p, ct, cv, nt, nb, op, ru2}:
      +h2 : {Bool.and(Bool.not(U32.is_zero(i)), U32.is_eq(b, body)) == True{} : Bool} = (%e : {Kn.Def.has(_, body) == True{} : Bool}; h)
      +eb = Q.eq.of(b, body, Mk.and_r(Bool.not(U32.is_zero(i)), U32.is_eq(b, body), h2))
      +ev = Si.one(N, q, w, rows, rk, body, v, KT, (%eb : Mg.Is<N, w, _, v>; p), pb)
      +lo : Low<f> = low(f, (%e : {Rr.Def.rule(_) == 0 : U32}; pl))
      RuledIs{
        St.DefOk.some{i, t, b, With.rule(F, f), Equal.cong(S.Def, S.Def, z => Ruled(z, F), x, S.Def{i, t, b, f}, e), j, T, v, o, hk, nz, pl2, gi, gb, gj, pt, p, ct, cv, nt, nb,
          Equal.trans(Bool, U32.is_eq(U32.and(With.rule(F, f), 1), 1), U32.is_eq(U32.and(f, 1), 1), o, flags_open(F, fg, f, lo), op),
          (%Equal.sym(U32, U32.shr(With.rule(F, f)), F, flags_rule(F, fg, f, lo)) : St.RuleOk<ds, Mg.Names.get(N, k), v, _>; %Equal.sym(Bk.Term, v, KT, ev) : St.RuleOk<ds, Mg.Names.get(N, k), _, F>; ru)},
        BodyIs{Mg.Names.get(N, k), T, o, (%ev : {Ev.Book.get(ds, Mg.Names.get(N, k)) == Some{Bk.Def{Mg.Names.get(N, k), T, _, o}} : Maybe<Bk.Def>}; gb)}}

# One after the other
# -------------------

# the defs of these names have no rule yet
def Pend(+t: Ar.Tree<S.Def>, js: List<&2, Nat>) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{j, rest}:
      Ar.Both<{Rr.Def.rule(P.At(S.Def, t, U.U(j))) == 0 : U32}, Pend(t, rest)>

def Clear(+k: Nat, js: List<&2, Nat>) -> Bool:
  match js:
    case Nil{}:
      True{}
    case Con{+j, rest}:
      Bool.and(Bool.and(Bool.not(Nat.is_eq(k, j)), Nat.is_lt(j, 12n)), Clear(k, rest))

def not_t(a: Bool, h: {Bool.not(a) == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      K.ff({True{} == False{} : Bool}, h)

def pend_put(js: List<&2, Nat>, +t: Ar.Tree<S.Def>, +dn: Nat, +fd: P.Full(S.Def, dn, t), +hf: {N.fits(32n, P.Pow(dn)) == True{} : Bool}, +h12: {Nat.is_le(12n, P.Pow(dn)) == True{} : Bool}, +k: Nat, +hk: {Nat.is_lt(k, P.Pow(dn)) == True{} : Bool}, +x: S.Def,
  +c: {Clear(k, js) == True{} : Bool}, p: Pend(t, js)) -> Pend(P.With(S.Def, t, U.U(k), x), js):
  match js p:
    case Nil{} _:
      Unit{}
    case Con{+j, +rest} Ar.Both{q, r}:
      +c1 = Mk.and_l(Bool.and(Bool.not(Nat.is_eq(k, j)), Nat.is_lt(j, 12n)), Clear(k, rest), c)
      Ar.Both{
        (%Equal.sym(S.Def, P.At(S.Def, P.With(S.Def, t, U.U(k), x), U.U(j)), P.At(S.Def, t, U.U(j)),
           P.with_other(S.Def, dn, t, k, j, x, fd, hf, hk, K.lt.le.lt(j, 12n, P.Pow(dn), Mk.and_r(Bool.not(Nat.is_eq(k, j)), Nat.is_lt(j, 12n), c1), h12), not_t(Nat.is_eq(k, j), Mk.and_l(Bool.not(Nat.is_eq(k, j)), Nat.is_lt(j, 12n), c1)))) : {Rr.Def.rule(_) == 0 : U32}; q),
        pend_put(rest, t, dn, fd, hf, h12, k, hk, x, Mk.and_r(Bool.and(Bool.not(Nat.is_eq(k, j)), Nat.is_lt(j, 12n)), Clear(k, rest), c), r)}

type When<-ok: Bool, -Z: Data> is Data:
  When.no{e: {ok == False{} : Bool}}
  When.yes{z: Z}

type Stage<-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -dn: Nat, -js: List<&2, Nat>, -r: Kn.Rule, -Z: Data> is Data:
  Stage{t: Ar.Tree<S.Def>, ok: Bool, e: {r == Kn.Rule{Ar.arr(S.Def, t), ok} : Kn.Rule}, fd: P.Full(S.Def, dn, t), de: St.DefsOk(N, ds, w, t, P.Pow(dn)), pe: Pend(t, js), z: When<ok, Z>}

# what all steps know
type Facts<-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -dn: Nat> is Data:
  Facts{q: Bool, -rows: Ar.Tree<S.Row>, rk: St.Rows.Ok(q, w, w, rows), hf: {N.fits(32n, P.Pow(dn)) == True{} : Bool}, h12: {Nat.is_le(12n, P.Pow(dn)) == True{} : Bool}, uc: St.Uncut(N)}

def staged.yes(
  +N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +dn: Nat, +hf: {N.fits(32n, P.Pow(dn)) == True{} : Bool}, +h12: {Nat.is_le(12n, P.Pow(dn)) == True{} : Bool}, js: List<&2, Nat>, +t: Ar.Tree<S.Def>, +fd: P.Full(S.Def, dn, t), de: St.DefsOk(N, ds, w, t, P.Pow(dn)),
  +k: Nat, +kp: {Nat.is_lt(k, P.Pow(dn)) == True{} : Bool}, cl: {Clear(k, js) == True{} : Bool}, pe: Pend(t, js), -KT: Bk.Term, +F: U32, d: RuledIs<N, ds, w, U.U(k), Ruled(P.At(S.Def, t, U.U(k)), F), KT>
) -> Stage<N, ds, w, dn, js, Kn.Rule{Ar.arr(S.Def, Tab(True{}, t, U.U(k), P.At(S.Def, t, U.U(k)), F)), True{}}, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT>>:
  match d:
    case RuledIs{+d, b}:
      +x = Ruled(P.At(S.Def, t, U.U(k)), F)
      Stage{P.With(S.Def, t, U.U(k), x), True{}, {==}, P.with_full(S.Def, dn, t, U.U(k), x, fd),
        Fz.defs_put(P.Pow(dn), N, ds, w, t, dn, fd, hf, k, kp, x, d, K.le.refl(P.Pow(dn)), de), pend_put(js, t, dn, fd, hf, h12, k, kp, x, cl, pe), When.yes{b}}

def staged(
  c: Bool, +N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +dn: Nat, fa: Facts<N, ds, w, dn>, js: List<&2, Nat>, +t: Ar.Tree<S.Def>, +ok: Bool, +fd: P.Full(S.Def, dn, t), +de: St.DefsOk(N, ds, w, t, P.Pow(dn)),
  +k: Nat, +hk: {Nat.is_lt(k, 12n) == True{} : Bool}, +cl: {Clear(k, js) == True{} : Bool}, +pl: {Rr.Def.rule(P.At(S.Def, t, U.U(k))) == 0 : U32}, pe: Pend(t, js),
  +body: U32, -KT: Bk.Term, +F: U32, fg: Flags<F>, pb: Mg.Is<N, w, body, KT>, ru: @h: {ok == True{} : Bool} -> St.RuleOk<ds, Mg.Names.get(N, U.U(k)), KT, F>,
  +ec: {Same(ok, P.At(S.Def, t, U.U(k)), body) == c : Bool}
) -> Stage<N, ds, w, dn, js, Kn.Rule{Ar.arr(S.Def, Tab(c, t, U.U(k), P.At(S.Def, t, U.U(k)), F)), c}, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT>>:
  match c fa:
    case False{} _:
      Stage{t, False{}, {==}, fd, de, pe, When.no{{==}}}
    case True{} Facts{+q, rows, +rk, +hf, +h12, uc}:
      +kp = K.lt.le.lt(k, 12n, P.Pow(dn), hk, h12)
      +hh = Mk.and_r(ok, Kn.Def.has(P.At(S.Def, t, U.U(k)), body), ec)
      staged.yes(N, ds, w, dn, hf, h12, js, t, fd, de, k, kp, cl, pe, KT, F,
        ruled(N, uc, ds, w, q, rows, rk, U.U(k), P.At(S.Def, t, U.U(k)), body, KT, F, fg, pb, ru(Mk.and_l(ok, Kn.Def.has(P.At(S.Def, t, U.U(k)), body), ec)), pl, hh, Tp.defs_at(N, ds, w, t, P.Pow(dn), k, kp, de)))

def step(
  +N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +dn: Nat, fa: Facts<N, ds, w, dn>, js: List<&2, Nat>, +t: Ar.Tree<S.Def>, +ok: Bool, +fd: P.Full(S.Def, dn, t), +de: St.DefsOk(N, ds, w, t, P.Pow(dn)),
  +k: Nat, +hk: {Nat.is_lt(k, 12n) == True{} : Bool}, +cl: {Clear(k, js) == True{} : Bool}, pe: Pend(t, Con{k, js}),
  +body: U32, -KT: Bk.Term, +F: U32, fg: Flags<F>, pb: Mg.Is<N, w, body, KT>, ru: @h: {ok == True{} : Bool} -> St.RuleOk<ds, Mg.Names.get(N, U.U(k)), KT, F>
) -> Stage<N, ds, w, dn, js, Kn.Rule.of(Ar.arr(S.Def, t), ok, U.U(k), body, F), BodyIs<ds, Mg.Names.get(N, U.U(k)), KT>>:
  match pe:
    case Ar.Both{+pl, pe}:
      %Equal.sym(Kn.Rule, Kn.Rule.of(Ar.arr(S.Def, t), ok, U.U(k), body, F), Kn.Rule{Ar.arr(S.Def, Tab(Same(ok, P.At(S.Def, t, U.U(k)), body), t, U.U(k), P.At(S.Def, t, U.U(k)), F)), Same(ok, P.At(S.Def, t, U.U(k)), body)}, of_is(t, ok, U.U(k), body, F)) : Stage<N, ds, w, dn, js, _, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT>>
      staged(Same(ok, P.At(S.Def, t, U.U(k)), body), N, ds, w, dn, fa, js, t, ok, fd, de, k, hk, cl, pl, pe, body, KT, F, fg, pb, ru, {==})

def next(
  +N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +dn: Nat, fa: Facts<N, ds, w, dn>, js: List<&2, Nat>, -r: Kn.Rule, -Z: Data, +k: Nat, st: Stage<N, ds, w, dn, Con{k, js}, r, Z>,
  +hk: {Nat.is_lt(k, 12n) == True{} : Bool}, +cl: {Clear(k, js) == True{} : Bool},
  +body: U32, -KT: Bk.Term, +F: U32, fg: Flags<F>, pb: Mg.Is<N, w, body, KT>, +ru: St.RuleOk<ds, Mg.Names.get(N, U.U(k)), KT, F>
) -> Stage<N, ds, w, dn, js, Kn.Rule.of(Kn.Rule.defs(r), True{}, U.U(k), body, F), BodyIs<ds, Mg.Names.get(N, U.U(k)), KT>>:
  match st:
    case Stage{+t, ok, e, +fd, +de, pe, z}:
      %Equal.sym(Kn.Rule, r, Kn.Rule{Ar.arr(S.Def, t), ok}, e) : Stage<N, ds, w, dn, js, Kn.Rule.of(Kn.Rule.defs(_), True{}, U.U(k), body, F), BodyIs<ds, Mg.Names.get(N, U.U(k)), KT>>
      step(N, ds, w, dn, fa, js, t, True{}, fd, de, k, hk, cl, pe, body, KT, F, fg, pb, h => ru)

type Tabled<-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -dn: Nat, -a: Array<S.Def>> is Data:
  Tabled{t: Ar.Tree<S.Def>, e: {a == Ar.arr(S.Def, t) : Array<S.Def>}, fd: P.Full(S.Def, dn, t), de: St.DefsOk(N, ds, w, t, P.Pow(dn))}

def last(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -dn: Nat, -r: Kn.Rule, -Z: Data, st: Stage<N, ds, w, dn, Nil{}, r, Z>) -> Tabled<N, ds, w, dn, Kn.Rule.defs(r)>:
  match st:
    case Stage{t, ok, e, fd, de, pe, z}:
      Tabled{t, (%Equal.sym(Kn.Rule, r, Kn.Rule{Ar.arr(S.Def, t), ok}, e) : {Kn.Rule.defs(_) == Ar.arr(S.Def, t) : Array<S.Def>}; {==}), fd, de}

def is_yes(-ok: Bool, -Z: Data, z: When<ok, Z>, h: {ok == True{} : Bool}) -> Z:
  match z:
    case When.no{e}:
      K.ff(Z, (%e : {_ == True{} : Bool}; h))
    case When.yes{z}:
      z

def flags5() -> Flags<5>:
  Flags{{==}, {==}, {==}, {==}}

def mul_rule(-ds: List<&2, Bk.Def>, -k: Mg.Name, -k7: Mg.Name, ek: {k == Mg.Names.go(Kt.Kt.names(), 10n) : Mg.Name}, e7: {k7 == Mg.Names.go(Kt.Kt.names(), 6n) : Mg.Name}, b: BodyIs<ds, k7, Kt.Kt.add()>) -> St.RuleOk<ds, k, Kt.Kt.mul(), 5>:
  match b:
    case BodyIs{n, T, o, e}:
      St.RuleOk.mul{{==}, ek, {==}, n, T, o, (%e7 : {Ev.Book.get(ds, _) == Some{Bk.Def{n, T, Kt.Kt.add(), o}} : Maybe<Bk.Def>}; e)}

def product(
  +N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +dn: Nat, fa: Facts<N, ds, w, dn>, -r: Kn.Rule, st: Stage<N, ds, w, dn, [11n], r, BodyIs<ds, Mg.Names.get(N, 7), Kt.Kt.add()>>,
  +body: U32, pb: Mg.Is<N, w, body, Kt.Kt.mul()>, +ek: {Mg.Names.get(N, 11) == Mg.Names.go(Kt.Kt.names(), 10n) : Mg.Name}, +e7: {Mg.Names.get(N, 7) == Mg.Names.go(Kt.Kt.names(), 6n) : Mg.Name}
) -> Tabled<N, ds, w, dn, Kn.Rule.mul(r, body)>:
  match st:
    case Stage{+t, +ok, e, +fd, +de, pe, +z}:
      %Equal.sym(Kn.Rule, r, Kn.Rule{Ar.arr(S.Def, t), ok}, e) : Tabled<N, ds, w, dn, Kn.Rule.mul(_, body)>
      last(N, ds, w, dn, Kn.Rule.of(Ar.arr(S.Def, t), ok, 11, body, 5), BodyIs<ds, Mg.Names.get(N, 11), Kt.Kt.mul()>,
        step(N, ds, w, dn, fa, Nil{}, t, ok, fd, de, 11n, {==}, {==}, pe, body, Kt.Kt.mul(), 5, flags5(), pb, h => mul_rule(ds, Mg.Names.get(N, 11), Mg.Names.get(N, 7), ek, e7, is_yes(ok, BodyIs<ds, Mg.Names.get(N, 7), Kt.Kt.add()>, z, h))))

# All of them
# -----------

def named_at(-N: Mg.Names, no: St.NamesOk<N>, -x: U32, -y: Mg.Name, h: @k0: Mg.Name -> @more: Mg.Names -> {Mg.Names.get(Con{k0, List.append(&2, Mg.Name, Kt.Kt.names(), more)}, x) == y : Mg.Name}) -> {Mg.Names.get(N, x) == y : Mg.Name}:
  match no:
    case St.NamesOk{k0, more, eq, df, so}:
      %Equal.sym(Mg.Names, N, Con{k0, List.append(&2, Mg.Name, Kt.Kt.names(), more)}, eq) : {Mg.Names.get(_, x) == y : Mg.Name}
      h(k0, more)

def twelve(-N: Mg.Names, no: St.NamesOk<N>) -> {Nat.is_le(12n, List.length(&2, Mg.Name, N)) == True{} : Bool}:
  match no:
    case St.NamesOk{k0, +more, eq, df, so}:
      %Equal.sym(Mg.Names, N, Con{k0, List.append(&2, Mg.Name, Kt.Kt.names(), more)}, eq) : {Nat.is_le(12n, List.length(&2, Mg.Name, _)) == True{} : Bool}
      K.le.of_zero(List.length(&2, Mg.Name, more))

def rules(
  +N: Mg.Names, +no: St.NamesOk<N>, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +dn: Nat, +fa: Facts<N, ds, w, dn>, +t: Ar.Tree<S.Def>, +fd: P.Full(S.Def, dn, t), +de: St.DefsOk(N, ds, w, t, P.Pow(dn)),
  +pl: Ar.All<S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t>, +add: U32, +double: U32, +cmp: U32, +sub: U32, +mul: U32,
  p1: Mg.Is<N, w, add, Kt.Kt.add()>, p2: Mg.Is<N, w, double, Kt.Kt.double()>, p3: Mg.Is<N, w, cmp, Kt.Kt.cmp()>, p4: Mg.Is<N, w, sub, Kt.Kt.sub()>, p5: Mg.Is<N, w, mul, Kt.Kt.mul()>
) -> Tabled<N, ds, w, dn, Kn.Rules.of(Ar.arr(S.Def, t), Kn.Known{add, double, cmp, sub, mul})>:
  +e7 = named_at(N, no, 7, Mg.Names.go(Kt.Kt.names(), 6n), k0 => more => {==})
  product(N, ds, w, dn, fa, Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4)), True{}, 7, add, 1),
    next(N, ds, w, dn, fa, [11n], Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4), BodyIs<ds, Mg.Names.get(N, 10), Kt.Kt.sub()>, 7n,
      next(N, ds, w, dn, fa, [7n, 11n], Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3), BodyIs<ds, Mg.Names.get(N, 9), Kt.Kt.cmp()>, 10n,
        next(N, ds, w, dn, fa, [10n, 7n, 11n], Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2), BodyIs<ds, Mg.Names.get(N, 8), Kt.Kt.double()>, 9n,
          step(N, ds, w, dn, fa, [9n, 10n, 7n, 11n], t, True{}, fd, de, 8n, {==}, {==},
            Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 8, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 9, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 10, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 7, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 11, pl), Unit{}}}}}},
            double, Kt.Kt.double(), 2, Flags{{==}, {==}, {==}, {==}}, p2, h => St.RuleOk.double{{==}, named_at(N, no, 8, Mg.Names.go(Kt.Kt.names(), 7n), k0 => more => {==}), {==}}),
          {==}, {==}, cmp, Kt.Kt.cmp(), 3, Flags{{==}, {==}, {==}, {==}}, p3, St.RuleOk.cmp{{==}, named_at(N, no, 9, Mg.Names.go(Kt.Kt.names(), 8n), k0 => more => {==}), {==}}),
        {==}, {==}, sub, Kt.Kt.sub(), 4, Flags{{==}, {==}, {==}, {==}}, p4, St.RuleOk.sub{{==}, named_at(N, no, 10, Mg.Names.go(Kt.Kt.names(), 9n), k0 => more => {==}), {==}}),
      {==}, {==}, add, Kt.Kt.add(), 1, Flags{{==}, {==}, {==}, {==}}, p1, St.RuleOk.add{{==}, e7, {==}}),
    mul, p5, named_at(N, no, 11, Mg.Names.go(Kt.Kt.names(), 10n), k0 => more => {==}), e7)
