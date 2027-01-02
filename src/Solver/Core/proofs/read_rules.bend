import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ../known.bend as Kn
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./top_nums.bend as T
import ./top_places.bend as Tp



import ./known_terms.bend as Kt

import ./read_rel.bend as Rr
import ./read_freeze.bend as Fz
import ./store_is.bend as Si
import ../../../Shared/proofs/double.bend as Dou
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/split.bend as By

# The fast rules
# ==============

# A flag, and the number of a rule
# --------------------------------

def of.arr(t: Ar.Tree<(S.Def)>, double: U32, cmp: U32) -> Kn.Rule:
  Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)

def of.of(t: Ar.Tree<(S.Def)>, double: U32, cmp: U32, sub: U32, add: U32) -> Kn.Rule:
  Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(of.arr(t, double, cmp)), True{}, 10, sub, 4)), True{}, 7, add, 1)

def of.defs(t: Ar.Tree<(S.Def)>, double: U32, cmp: U32, sub: U32, add: U32, mul: U32, inc: U32) -> Kn.Rule:
  Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(of.arr(t, double, cmp)), True{}, 10, sub, 4)), True{}, 7, add, 1), 11, mul, 5)), True{}, 13, inc, 0)

def look.Rule(t: Ar.Tree<(S.Def)>, double: U32, cmp: U32, sub: U32, add: U32, mul: U32, inc: U32, +word: U32, zero: U32, nat: U32) -> Kn.Rule:
  Kn.Rule.look(Kn.Rule{Kn.Rule.defs(Kn.Rule.next(Kn.Rule.next(Kn.Rule.next(of.defs(t, double, cmp, sub, add, mul, inc), 14, word, 0), 15, zero, 0), 12, nat, 6)), True{}}, 14, word)

type Low<-f: U32> is Data:
  Low.zero{e: {f == 0 : U32}}
  Low.one{e: {f == 1 : U32}}

# the flag of a def with the rule F
def With.rule(F: U32, f: U32) -> U32:
  U32.or(U32.shl(F), f)

type Flags<-F: U32> is Data:
  Flags{
    r0: {U32.shr(With.rule(F, 0)) == F : U32}, r1: {U32.shr(With.rule(F, 1)) == F : U32},
    o0: K.No(U32.is_eq(U32.and(With.rule(F, 0), 1), 1)), o1: K.Yes(U32.is_eq(U32.and(With.rule(F, 1), 1), 1))}

def flags_rule(-F: U32, g: Flags<F>, -f: U32, l: Low<f>) -> {U32.shr(With.rule(F, f)) == F : U32}:
  match g l:
    case Flags{r0, _, _, _} Low.zero{e}:
      %Equal.sym(U32, f, 0, e) : {U32.shr(With.rule(F, _)) == F : U32}
      r0
    case Flags{_, r1, _, _} Low.one{e}:
      %Equal.sym(U32, f, 1, e) : {U32.shr(With.rule(F, _)) == F : U32}
      r1

def flags_open(-F: U32, g: Flags<F>, -f: U32, l: Low<f>) -> {U32.is_eq(U32.and(With.rule(F, f), 1), 1) == U32.is_eq(U32.and(f, 1), 1) : Bool}:
  match g l:
    case Flags{_, _, o0, _} Low.zero{e}:
      %Equal.sym(U32, f, 0, e) : {U32.is_eq(U32.and(With.rule(F, _), 1), 1) == U32.is_eq(U32.and(_, 1), 1) : Bool}
      o0
    case Flags{_, _, _, o1} Low.one{e}:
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

# whether a rule may rest on x, which got the rule F
def Goes(ok: Bool, x: S.Def, F: U32) -> Bool:
  match ok x:
    case True{} S.Def{_, _, _, f}:
      Bool.or(U32.is_zero(F), U32.is_zero(U32.and(f, 1)))
    case False{} _:
      ok

def Same(ok: Bool, x: S.Def, body: U32) -> Bool:
  Bool.and(ok, Kn.Def.has(x, body))

# a def of ds that has the body KT, and that is not opaque when it has a rule: F is not 0
type BodyIs<-ds: List<&2, Bk.Def>, -k: Mg.Name, -KT: Bk.Term, -F: U32> is Data:
  BodyIs{n: Mg.Name, T: Bk.Term, o: Bool, s: K.Yes(Bool.or(U32.is_zero(F), Bool.not(o))), e: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, KT, o}} : Maybe<Bk.Def>}}

type When<-ok: Bool, -Z: Data> is Data:
  When.no{e: K.No(ok)}
  When.yes{z: Z}

# g: whether a rule may rest on it
type RuledIs<-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -k: U32, -x: S.Def, -KT: Bk.Term, -F: U32, -g: Bool> is Data:
  RuledIs{d: St.DefOk<N, ds, w, k, x>, b: When<g, BodyIs<ds, Mg.Names.get(N, k), KT, F>>}

def ruled(
  +N: Mg.Names, +uc: St.Uncut(N), -ds: List<&2, Bk.Def>, -w: Mg.Rows, -q: Bool, -rows: Ar.Tree<S.Row>, -M: Nat, rk: St.Rows.Ok(q, M, w, w, rows), +k: U32, -x: S.Def, +body: U32, -KT: Bk.Term, +F: U32, +fg: Flags<F>,
  pb: Mg.Is<N, w, body, KT>, ru: St.RuleOk<N, ds, Mg.Names.get(N, k), KT, F>, pl: {Rr.Def.rule(x) == 0 : U32}, +h: K.Yes(Kn.Def.has(x, body)), +o: St.DefOk<N, ds, w, k, x>
) -> RuledIs<N, ds, w, k, Ruled(x, F), KT, F, Goes(True{}, x, F)>:
  match o:
    case St.DefOk.none{e}:
      K.ff(RuledIs<N, ds, w, k, Ruled(x, F), KT, F, Goes(True{}, x, F)>, (%e : K.Yes(Kn.Def.has(_, body)); h))
    case St.DefOk.out{kc, _, _}:
      St.cut_open(RuledIs<N, ds, w, k, Ruled(x, F), KT, F, Goes(True{}, x, F)>, Mg.Names.cut(N, k), kc, St.uncut_open(N, k, uc))
    case St.DefOk.shut{sh, _, _, _, _, _, _, T, _, _, _, _, _, _, _, _, _, _, _}:
      St.cut_open(RuledIs<N, ds, w, k, Ruled(x, F), KT, F, Goes(True{}, x, F)>, St.Shut(N), sh, St.uncut_shut(N, uc))
    case St.DefOk.some{+i, +t, +b, +f, +e, j, +T, +v, +o, hk, nz, pl2, gi, +gb, gj, pt, +p, ct, cv, nt, nb, +op, _}:
      -t2 = U32.is_zero(U32.and(f, 1))
      +t1 = Mg.Names.get(N, k)
      +h2 : K.Yes(Bool.and(Bool.not(U32.is_zero(i)), U32.is_eq(b, body))) = (%e : K.Yes(Kn.Def.has(_, body)); h)
      +eb = Q.eq.of(b, body, K.and.r(Bool.not(U32.is_zero(i)), U32.is_eq(b, body), h2))
      +ev = Si.one(N, q, w, rows, M, rk, body, v, KT, (%eb : Mg.Is<N, w, _, v>; p), pb)
      +lo : Low<f> = {(+n = U32.to_nat(f); +en = U321.back(f); +hf = Dou.fits.u32(f); +e1 : {U.U(Q.half(n)) == 0 : U32} = (%U321.shr.half(n, hf) : {_ == 0 : U32}; (%Equal.sym(U32, U.U(n), f, en) : {U32.shr(_) == 0 : U32}; (%e : {Rr.Def.rule(_) == 0 : U32}; pl))); +e2 : {Q.half(n) == 0n : Nat} = (%T.nat_u(Q.half(n), N.fits.le(32n, Q.half(n), n, Q.half.le(n), hf)) : {_ == 0n : Nat}; Equal.cong(U32, Nat, z2 => U32.to_nat(z2), U.U(Q.half(n)), 0, e1)); By.bool(Q.odd(n), b2 => @e3: {f == U.U(Q.bit(b2, 0n)) : U32} -> Low<f>, e3 => Low.one{e3}, e3 => Low.zero{e3})(Equal.trans(U32, f, U.U(n), U.U(Q.bit(Q.odd(n), 0n)), Equal.sym(U32, U.U(n), f, en), (%e2 : {U.U(n) == U.U(Q.bit(Q.odd(n), _)) : U32}; (%Equal.sym(Nat, Q.bit(Q.odd(n), Q.half(n)), n, Q.halves(n)) : {U.U(n) == U.U(_) : U32}; {==}))))) : Low<f>}
      RuledIs{
        St.DefOk.some{i, t, b, With.rule(F, f), (%e : {Ruled(x, F) == Ruled(_, F) : S.Def}; {==}), j, T, v, o, hk, nz, pl2, gi, gb, gj, pt, p, ct, cv, nt, nb,
          (%op : {U32.is_eq(U32.and(With.rule(F, f), 1), 1) == _ : Bool}; flags_open(F, fg, f, lo)),
          (%Equal.sym(U32, U32.shr(With.rule(F, f)), F, flags_rule(F, fg, f, lo)) : St.RuleOk<N, ds, t1, v, _>; %Equal.sym(Bk.Term, v, KT, ev) : St.RuleOk<N, ds, t1, _, F>; ru)},
        (%Equal.sym(S.Def, x, S.Def{i, t, b, f}, e) : When<Goes(True{}, _, F), BodyIs<ds, t1, KT, F>>;
         %Equal.sym(Bool, t2, Bool.not(o), {\{Low.zero: e4 => (%op : {t2 == Bool.not(_) : Bool}; %Equal.sym(U32, f, 0, e4) : {U32.is_zero(U32.and(_, 1)) == Bool.not(U32.is_eq(U32.and(_, 1), 1)) : Bool}; {==}); \{Low.one: e4 => (%op : {t2 == Bool.not(_) : Bool}; %Equal.sym(U32, f, 1, e4) : {U32.is_zero(U32.and(_, 1)) == Bool.not(U32.is_eq(U32.and(_, 1), 1)) : Bool}; {==}); \{}}} : @l2: Low<f> -> {t2 == Bool.not(o) : Bool}}(lo)) : When<Bool.or(U32.is_zero(F), _), BodyIs<ds, t1, KT, F>>;
         By.bool.of(Bool.or(U32.is_zero(F), Bool.not(o)), g => When<Bool.or(U32.is_zero(F), Bool.not(o)), BodyIs<ds, t1, KT, F>>, +eg => When.yes{BodyIs{t1, T, o, eg, (%ev : {Ev.Book.get(ds, t1) == Some{Bk.Def{t1, T, _, o}} : Maybe<Bk.Def>}; gb)}}, eg => When.no{eg}))}

# the def has the body that a rule looks at, and keeps its own rule
def body_is(
  +N: Mg.Names, +uc: St.Uncut(N), -ds: List<&2, Bk.Def>, -w: Mg.Rows, -q: Bool, -rows: Ar.Tree<S.Row>, -M: Nat, rk: St.Rows.Ok(q, M, w, w, rows), +k: U32, -x: S.Def, +body: U32, -KT: Bk.Term,
  pb: Mg.Is<N, w, body, KT>, +h: K.Yes(Kn.Def.has(x, body)), o: St.DefOk<N, ds, w, k, x>
) -> BodyIs<ds, Mg.Names.get(N, k), KT, 0>:
  match o:
    case St.DefOk.none{e}:
      K.ff(BodyIs<ds, Mg.Names.get(N, k), KT, 0>, (%e : K.Yes(Kn.Def.has(_, body)); h))
    case St.DefOk.out{kc, _, _}:
      St.cut_open(BodyIs<ds, Mg.Names.get(N, k), KT, 0>, Mg.Names.cut(N, k), kc, St.uncut_open(N, k, uc))
    case St.DefOk.shut{sh, _, _, _, _, _, _, T, _, _, _, _, _, _, _, _, _, _, _}:
      St.cut_open(BodyIs<ds, Mg.Names.get(N, k), KT, 0>, St.Shut(N), sh, St.uncut_shut(N, uc))
    case St.DefOk.some{+i, _, +b, _, +e, _, +T, +v, +o, _, _, _, _, +gb, _, _, +p, _, _, _, _, _, _}:
      +h2 : K.Yes(Bool.and(Bool.not(U32.is_zero(i)), U32.is_eq(b, body))) = (%e : K.Yes(Kn.Def.has(_, body)); h)
      +eb = Q.eq.of(b, body, K.and.r(Bool.not(U32.is_zero(i)), U32.is_eq(b, body), h2))
      +ev = Si.one(N, q, w, rows, M, rk, body, v, KT, (%eb : Mg.Is<N, w, _, v>; p), pb)
      BodyIs{Mg.Names.get(N, k), T, o, {==}, (%ev : {Ev.Book.get(ds, Mg.Names.get(N, k)) == Some{Bk.Def{Mg.Names.get(N, k), T, _, o}} : Maybe<Bk.Def>}; gb)}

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
      Bool.and(Bool.and(Bool.not(Nat.is_eq(k, j)), Nat.is_lt(j, 26n)), Clear(k, rest))
def pend_put(js: List<&2, Nat>, +t: Ar.Tree<S.Def>, +dn: Nat, +fd: P.Full(S.Def, dn, t), +hf: K.Yes(N.fits(32n, P.Pow(dn))), +h26: K.Yes(Nat.is_le(26n, P.Pow(dn))), +k: Nat, +hk: K.Yes(Nat.is_lt(k, P.Pow(dn))), +x: S.Def,
  +c: K.Yes(Clear(k, js)), p: Pend(t, js)) -> Pend(P.With(S.Def, t, U.U(k), x), js):
  match js p:
    case Nil{} _:
      Unit{}
    case Con{+j, +rest} Ar.Both{q, r}:
      +c1 = K.and.l(Bool.and(Bool.not(Nat.is_eq(k, j)), Nat.is_lt(j, 26n)), Clear(k, rest), c)
      Ar.Both{
        (%Equal.sym(S.Def, P.At(S.Def, P.With(S.Def, t, U.U(k), x), U.U(j)), P.At(S.Def, t, U.U(j)),
           P.with_other(S.Def, dn, t, k, j, x, fd, hf, hk, K.lt.le.lt(j, 26n, P.Pow(dn), K.and.r(Bool.not(Nat.is_eq(k, j)), Nat.is_lt(j, 26n), c1), h26), K.not.t(Nat.is_eq(k, j), K.and.l(Bool.not(Nat.is_eq(k, j)), Nat.is_lt(j, 26n), c1)))) : {Rr.Def.rule(_) == 0 : U32}; q),
        pend_put(rest, t, dn, fd, hf, h26, k, hk, x, K.and.r(Bool.and(Bool.not(Nat.is_eq(k, j)), Nat.is_lt(j, 26n)), Clear(k, rest), c), r)}

type Stage<-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -dn: Nat, -js: List<&2, Nat>, -r: Kn.Rule, -Z: Data> is Data:
  Stage{t: Ar.Tree<S.Def>, ok: Bool, e: {r == Kn.Rule{Ar.arr(S.Def, t), ok} : Kn.Rule}, fd: P.Full(S.Def, dn, t), de: St.DefsOk(N, ds, w, t, P.Pow(dn)), pe: Pend(t, js), z: When<ok, Z>}

# what all steps know
type Facts<-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -dn: Nat> is Data:
  Facts{q: Bool, -rows: Ar.Tree<S.Row>, -M: Nat, rk: St.Rows.Ok(q, M, w, w, rows), hf: K.Yes(N.fits(32n, P.Pow(dn))), h26: K.Yes(Nat.is_le(26n, P.Pow(dn))), uc: St.Uncut(N)}

def staged(
  +c: Bool, +N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +dn: Nat, fa: Facts<N, ds, w, dn>, js: List<&2, Nat>, +t: Ar.Tree<S.Def>, +ok: Bool, +fd: P.Full(S.Def, dn, t), +de: St.DefsOk(N, ds, w, t, P.Pow(dn)),
  +k: Nat, +hk: K.Yes(Nat.is_lt(k, 26n)), +cl: K.Yes(Clear(k, js)), +pl: {Rr.Def.rule(P.At(S.Def, t, U.U(k))) == 0 : U32}, pe: Pend(t, js),
  +body: U32, -KT: Bk.Term, +F: U32, fg: Flags<F>, pb: Mg.Is<N, w, body, KT>, -Z: Data, +z0: When<ok, Z>, ru: Z -> St.RuleOk<N, ds, Mg.Names.get(N, U.U(k)), KT, F>,
  +ec: {Same(ok, P.At(S.Def, t, U.U(k)), body) == c : Bool}
) -> Stage<N, ds, w, dn, js, Kn.Rule{Ar.arr(S.Def, Tab(c, t, U.U(k), P.At(S.Def, t, U.U(k)), F)), Goes(c, P.At(S.Def, t, U.U(k)), F)}, Ar.Both<Z, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT, F>>>:
  match c fa:
    case False{} _:
      Stage{t, c, {==}, fd, de, pe, When.no{{==}}}
    case True{} Facts{+q, rows, M, +rk, +hf, +h26, uc}:
      -t2 = Mg.Names.get(N, U.U(k))
      +t1 = Goes(c, P.At(S.Def, t, U.U(k)), F)
      +kp = K.lt.le.lt(k, 26n, P.Pow(dn), hk, h26)
      +hh = K.and.r(ok, Kn.Def.has(P.At(S.Def, t, U.U(k)), body), ec)
      +y = {\{When.no: e => K.ff(Z, (%e : K.Yes(_); K.and.l(ok, Kn.Def.has(P.At(S.Def, t, U.U(k)), body), ec))); \{When.yes: z2 => z2; \{}}} : @z3: When<ok, Z> -> Z}(z0)
      {\{RuledIs: d2 => b => (+x = Ruled(P.At(S.Def, t, U.U(k)), F); Stage{P.With(S.Def, t, U.U(k), x), t1, {==}, P.with_full(S.Def, dn, t, U.U(k), x, fd), Fz.defs_put(P.Pow(dn), N, ds, w, t, dn, fd, hf, k, kp, x, d2, K.le.refl(P.Pow(dn)), de), pend_put(js, t, dn, fd, hf, h26, k, kp, x, cl, pe), {\{When.no: w3148 => When.no{w3148}; \{When.yes: b2 => When.yes{Ar.Both{y, b2}}; \{}}} : @b3: When<t1, (BodyIs<ds, t2, KT, F>)> -> When<t1, Ar.Both<Z, (BodyIs<ds, t2, KT, F>)>>}(b)}); \{}} : @d3: RuledIs<N, ds, w, U.U(k), Ruled(P.At(S.Def, t, U.U(k)), F), KT, F, t1> -> Stage<N, ds, w, dn, js, Kn.Rule{Ar.arr(S.Def, Tab(True{}, t, U.U(k), P.At(S.Def, t, U.U(k)), F)), t1}, Ar.Both<Z, BodyIs<ds, t2, KT, F>>>}(ruled(N, uc, ds, w, q, rows, M, rk, U.U(k), P.At(S.Def, t, U.U(k)), body, KT, F, fg, pb, ru(y), pl, hh, Tp.defs_at(N, ds, w, t, P.Pow(dn), k, kp, de)))

def step(
  +N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +dn: Nat, fa: Facts<N, ds, w, dn>, js: List<&2, Nat>, +t: Ar.Tree<S.Def>, +ok: Bool, +fd: P.Full(S.Def, dn, t), +de: St.DefsOk(N, ds, w, t, P.Pow(dn)),
  +k: Nat, +hk: K.Yes(Nat.is_lt(k, 26n)), +cl: K.Yes(Clear(k, js)), pe: Pend(t, Con{k, js}),
  +body: U32, -KT: Bk.Term, +F: U32, fg: Flags<F>, pb: Mg.Is<N, w, body, KT>, -Z: Data, +z0: When<ok, Z>, ru: Z -> St.RuleOk<N, ds, Mg.Names.get(N, U.U(k)), KT, F>
) -> Stage<N, ds, w, dn, js, Kn.Rule.of(Ar.arr(S.Def, t), ok, U.U(k), body, F), Ar.Both<Z, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT, F>>>:
  match pe:
    case Ar.Both{+pl, pe}:
      -t3 = Ar.arr(S.Def, t)
      +t1 = Same(ok, P.At(S.Def, t, U.U(k)), body)
      -t2: Kn.Rule = Kn.Rule{Ar.arr(S.Def, Tab(t1, t, U.U(k), P.At(S.Def, t, U.U(k)), F)), Goes(t1, P.At(S.Def, t, U.U(k)), F)}
      %Equal.sym(Kn.Rule, Kn.Rule.of(t3, ok, U.U(k), body, F), t2, (%Equal.sym(Array<S.Def> & S.Def, Array.get(S.Def, t3, U.U(k)), (t3, P.At(S.Def, t, U.U(k))), P.get_is(S.Def, t, U.U(k))) : {Kn.Rule.at(_, ok, U.U(k), body, F) == t2 : Kn.Rule}; {\{True: \{S.Def: +i => +a => +b => +f => (-t4 = Bool.or(U32.is_zero(F), U32.is_zero(U32.and(f, 1))); (%P.set_is(S.Def, t, U.U(k), S.Def{i, a, b, With.rule(F, f)}) : {Kn.Rule{Array.set(S.Def, t3, U.U(k), S.Def{i, a, b, With.rule(F, f)}), t4} == Kn.Rule{_, t4} : Kn.Rule}; {==})); \{}}; \{False: _ => {==}; \{}}} : @ok2: Bool -> @x2: S.Def -> {Kn.Rule.put(ok2, t3, U.U(k), x2, F) == Kn.Rule{Ar.arr(S.Def, Tab(ok2, t, U.U(k), x2, F)), Goes(ok2, x2, F)} : Kn.Rule}}(t1, P.At(S.Def, t, U.U(k))))) : Stage<N, ds, w, dn, js, _, Ar.Both<Z, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT, F>>>
      staged(t1, N, ds, w, dn, fa, js, t, ok, fd, de, k, hk, cl, pl, pe, body, KT, F, fg, pb, Z, z0, ru, {==})

def next(
  +N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +dn: Nat, fa: Facts<N, ds, w, dn>, js: List<&2, Nat>, -r: Kn.Rule, -Z: Data, +k: Nat, st: Stage<N, ds, w, dn, Con{k, js}, r, Z>,
  +hk: K.Yes(Nat.is_lt(k, 26n)), +cl: K.Yes(Clear(k, js)),
  +body: U32, -KT: Bk.Term, +F: U32, fg: Flags<F>, pb: Mg.Is<N, w, body, KT>, +ru: St.RuleOk<N, ds, Mg.Names.get(N, U.U(k)), KT, F>
) -> Stage<N, ds, w, dn, js, Kn.Rule.of(Kn.Rule.defs(r), True{}, U.U(k), body, F), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT, F>>>:
  match st:
    case Stage{+t, ok, e, +fd, +de, pe, _}:
      %Equal.sym(Kn.Rule, r, Kn.Rule{Ar.arr(S.Def, t), ok}, e) : Stage<N, ds, w, dn, js, Kn.Rule.of(Kn.Rule.defs(_), True{}, U.U(k), body, F), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT, F>>>
      step(N, ds, w, dn, fa, js, t, True{}, fd, de, k, hk, cl, pe, body, KT, F, fg, pb, Unit, When.yes{Unit{}}, y => ru)

# r: what it rests on is there when its own def is
def after(
  +N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +dn: Nat, fa: Facts<N, ds, w, dn>, js: List<&2, Nat>, -r: Kn.Rule, -Z: Data, +k: Nat, st: Stage<N, ds, w, dn, Con{k, js}, r, Z>,
  +hk: K.Yes(Nat.is_lt(k, 26n)), +cl: K.Yes(Clear(k, js)),
  +body: U32, -KT: Bk.Term, +F: U32, fg: Flags<F>, pb: Mg.Is<N, w, body, KT>, ru: Z -> St.RuleOk<N, ds, Mg.Names.get(N, U.U(k)), KT, F>
) -> Stage<N, ds, w, dn, js, Kn.Rule.next(r, U.U(k), body, F), Ar.Both<Z, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT, F>>>:
  match st:
    case Stage{+t, +ok, e, +fd, +de, pe, +z}:
      %Equal.sym(Kn.Rule, r, Kn.Rule{Ar.arr(S.Def, t), ok}, e) : Stage<N, ds, w, dn, js, Kn.Rule.next(_, U.U(k), body, F), Ar.Both<Z, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT, F>>>
      step(N, ds, w, dn, fa, js, t, ok, fd, de, k, hk, cl, pe, body, KT, F, fg, pb, Z, z, ru)

def looked(
  c: Bool, +N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +dn: Nat, fa: Facts<N, ds, w, dn>, js: List<&2, Nat>, +t: Ar.Tree<S.Def>, +fd: P.Full(S.Def, dn, t), +de: St.DefsOk(N, ds, w, t, P.Pow(dn)), pe: Pend(t, js),
  +k: Nat, +hk: K.Yes(Nat.is_lt(k, 26n)), +body: U32, -KT: Bk.Term, pb: Mg.Is<N, w, body, KT>, +ec: {Same(True{}, P.At(S.Def, t, U.U(k)), body) == c : Bool}
) -> Stage<N, ds, w, dn, js, Kn.Rule{Ar.arr(S.Def, t), c}, Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT, 0>>>:
  match c fa:
    case False{} _:
      Stage{t, c, {==}, fd, de, pe, When.no{{==}}}
    case True{} Facts{+q, rows, M, +rk, _, +h26, uc}:
      +kp = K.lt.le.lt(k, 26n, P.Pow(dn), hk, h26)
      Stage{t, c, {==}, fd, de, pe, When.yes{Ar.Both{Unit{}, body_is(N, uc, ds, w, q, rows, M, rk, U.U(k), P.At(S.Def, t, U.U(k)), body, KT, pb, ec, Tp.defs_at(N, ds, w, t, P.Pow(dn), k, kp, de))}}}

# a rule rests on the def k, whose body it looks at: the def keeps its own rule
def look(
  +N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +dn: Nat, fa: Facts<N, ds, w, dn>, js: List<&2, Nat>, -r: Kn.Rule, -Z: Data, st: Stage<N, ds, w, dn, js, r, Z>,
  +k: Nat, +hk: K.Yes(Nat.is_lt(k, 26n)), +body: U32, -KT: Bk.Term, pb: Mg.Is<N, w, body, KT>
) -> Stage<N, ds, w, dn, js, Kn.Rule.look(Kn.Rule{Kn.Rule.defs(r), True{}}, U.U(k), body), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT, 0>>>:
  match st:
    case Stage{+t, ok, e, +fd, +de, pe, _}:
      -t2 = Ar.arr(S.Def, t)
      +t1 = Same(True{}, P.At(S.Def, t, U.U(k)), body)
      %Equal.sym(Kn.Rule, r, Kn.Rule{t2, ok}, e) : Stage<N, ds, w, dn, js, Kn.Rule.look(Kn.Rule{Kn.Rule.defs(_), True{}}, U.U(k), body), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT, 0>>>
      %Equal.sym(Kn.Rule, Kn.Rule.look(Kn.Rule{t2, True{}}, U.U(k), body), Kn.Rule{t2, t1}, (%Equal.sym(Array<S.Def> & S.Def, Array.get(S.Def, t2, U.U(k)), (t2, P.At(S.Def, t, U.U(k))), P.get_is(S.Def, t, U.U(k))) : {Kn.Rule.look.at(_, True{}, body) == Kn.Rule{t2, t1} : Kn.Rule}; {==})) : Stage<N, ds, w, dn, js, _, Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT, 0>>>
      looked(t1, N, ds, w, dn, fa, js, t, fd, de, pe, k, hk, body, KT, pb, {==})

type Tabled<-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -dn: Nat, -a: Array<S.Def>> is Data:
  Tabled{t: Ar.Tree<S.Def>, e: {a == Ar.arr(S.Def, t) : Array<S.Def>}, fd: P.Full(S.Def, dn, t), de: St.DefsOk(N, ds, w, t, P.Pow(dn))}

def last(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -dn: Nat, -r: Kn.Rule, -Z: Data, st: Stage<N, ds, w, dn, Nil{}, r, Z>) -> Tabled<N, ds, w, dn, Kn.Rule.defs(r)>:
  match st:
    case Stage{t, ok, e, fd, de, _, _}:
      Tabled{t, (%Equal.sym(Kn.Rule, r, Kn.Rule{Ar.arr(S.Def, t), ok}, e) : {Kn.Rule.defs(_) == Ar.arr(S.Def, t) : Array<S.Def>}; {==}), fd, de}

# All of them
# -----------

def named_at(-N: Mg.Names, no: St.NamesOk<N>, -x: U32, -y: Mg.Name, h: @k0: Mg.Name -> @more: Mg.Names -> {Mg.Names.get(Con{k0, Kt.append.of2(more)}, x) == y : Mg.Name}) -> {Mg.Names.get(N, x) == y : Mg.Name}:
  match no:
    case St.NamesOk{k0, more, eq, _, _}:
      %Equal.sym(Mg.Names, N, Con{k0, Kt.append.of2(more)}, eq) : {Mg.Names.get(_, x) == y : Mg.Name}
      h(k0, more)

def known_room(-N: Mg.Names, no: St.NamesOk<N>) -> K.Yes(Nat.is_le(26n, List.length(&2, Mg.Name, N))):
  match no:
    case St.NamesOk{k0, +more, eq, _, _}:
      %Equal.sym(Mg.Names, N, Con{k0, Kt.append.of2(more)}, eq) : K.Yes(Nat.is_le(26n, List.length(&2, Mg.Name, _)))
      K.le.of_zero(List.length(&2, Mg.Name, more))

def mul_of(-N: Mg.Names, -ds: List<&2, Bk.Def>, -k: Mg.Name, -k7: Mg.Name, ek: {k == Mg.Names.go(Kt.Kt.names(), 10n) : Mg.Name}, e7: {k7 == Mg.Names.go(Kt.Kt.names(), 6n) : Mg.Name}, -Z: Data, y: Ar.Both<Z, BodyIs<ds, k7, Kt.Kt.add(), 1>>) -> St.RuleOk<N, ds, k, Kt.Kt.mul(), 5>:
  match y:
    case Ar.Both{_, b}:
      match b:
        case BodyIs{n, T, o, s, e}:
          St.RuleOk.mul{{==}, ek, {==}, n, T, (%K.not.t(o, s) : {Ev.Book.get(ds, Mg.Names.go(Kt.Kt.names(), 6n)) == Some{Bk.Def{n, T, Kt.Kt.add(), _}} : Maybe<Bk.Def>}; (%e7 : {Ev.Book.get(ds, _) == Some{Bk.Def{n, T, Kt.Kt.add(), o}} : Maybe<Bk.Def>}; e))}

def nat_of(-N: Mg.Names, -ds: List<&2, Bk.Def>, -k: Mg.Name, ek: {k == Mg.Names.go(Kt.Kt.names(), 11n) : Mg.Name}, -k1: Mg.Name, e1: {k1 == Mg.Names.go(Kt.Kt.names(), 12n) : Mg.Name}, -k2: Mg.Name, e2: {k2 == Mg.Names.go(Kt.Kt.names(), 13n) : Mg.Name},
  -k3: Mg.Name, e3: {k3 == Mg.Names.go(Kt.Kt.names(), 14n) : Mg.Name}, -Z: Data, y: Ar.Both<Ar.Both<Ar.Both<Z, BodyIs<ds, k1, Kt.Kt.inc(), 0>>, BodyIs<ds, k2, Kt.Kt.step(), 0>>, BodyIs<ds, k3, Kt.Kt.u32(0n), 0>>) -> St.RuleOk<N, ds, k, Kt.Kt.nat(), 6>:
  match y:
    case Ar.Both{Ar.Both{Ar.Both{_, b1}, b2}, b3}:
      match b1 b2 b3:
        case BodyIs{n1, T1, o1, _, g1} BodyIs{n2, T2, o2, _, g2} BodyIs{n3, T3, o3, _, g3}:
          St.RuleOk.nat{{==}, ek, {==},
            St.Dep.is{n1, T1, o1, (%e1 : {Ev.Book.get(ds, _) == Some{Bk.Def{n1, T1, Kt.Kt.inc(), o1}} : Maybe<Bk.Def>}; g1)},
            St.Dep.is{n2, T2, o2, (%e2 : {Ev.Book.get(ds, _) == Some{Bk.Def{n2, T2, Kt.Kt.step(), o2}} : Maybe<Bk.Def>}; g2)},
            St.Dep.is{n3, T3, o3, (%e3 : {Ev.Book.get(ds, _) == Some{Bk.Def{n3, T3, Kt.Kt.u32(0n), o3}} : Maybe<Bk.Def>}; g3)}}

# what the rule looked at: Word.inc and Word.zero
def wnat_of(-N: Mg.Names, -ds: List<&2, Bk.Def>, -k: Mg.Name, ek: {k == Mg.Names.go(Kt.Kt.names(), 21n) : Mg.Name}, -k2: Mg.Name, e2: {k2 == Mg.Names.go(Kt.Kt.names(), 13n) : Mg.Name},
  -k4: Mg.Name, e4: {k4 == Mg.Names.go(Kt.Kt.names(), 20n) : Mg.Name}, y: Ar.Both<Ar.Both<Unit, BodyIs<ds, k2, Kt.Kt.step(), 0>>, BodyIs<ds, k4, Kt.Kt.wzero(), 0>>) -> St.RuleOk<N, ds, k, Kt.Kt.wnat(), 7>:
  match y:
    case Ar.Both{Ar.Both{_, b2}, b4}:
      match b2 b4:
        case BodyIs{n2, T2, o2, _, g2} BodyIs{n4, T4, o4, _, g4}:
          St.RuleOk.wnat{{==}, ek, {==},
            St.Dep.is{n2, T2, o2, (%e2 : {Ev.Book.get(ds, _) == Some{Bk.Def{n2, T2, Kt.Kt.step(), o2}} : Maybe<Bk.Def>}; g2)},
            St.Dep.is{n4, T4, o4, (%e4 : {Ev.Book.get(ds, _) == Some{Bk.Def{n4, T4, Kt.Kt.wzero(), o4}} : Maybe<Bk.Def>}; g4)}}

def dm_of(-N: Mg.Names, -ds: List<&2, Bk.Def>, -k: Mg.Name, ek: {k == Mg.Names.go(Kt.Kt.names(), 24n) : Mg.Name}, -k1: Mg.Name, e1: {k1 == Mg.Names.go(Kt.Kt.names(), 23n) : Mg.Name}, y: Ar.Both<Unit, BodyIs<ds, k1, Kt.Kt.divgo(), 0>>) -> St.RuleOk<N, ds, k, Kt.Kt.divmod(), 8>:
  match y:
    case Ar.Both{_, b1}:
      match b1:
        case BodyIs{n1, T1, o1, _, g1}:
          St.RuleOk.divmod{{==}, ek, {==}, St.Dep.is{n1, T1, o1, (%e1 : {Ev.Book.get(ds, _) == Some{Bk.Def{n1, T1, Kt.Kt.divgo(), o1}} : Maybe<Bk.Def>}; g1)}}

def rules(
  +N: Mg.Names, +no: St.NamesOk<N>, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +dn: Nat, +fa: Facts<N, ds, w, dn>, +t: Ar.Tree<S.Def>, +fd: P.Full(S.Def, dn, t), +de: St.DefsOk(N, ds, w, t, P.Pow(dn)),
  +pl: Ar.All<S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t>, +add: U32, +double: U32, +cmp: U32, +sub: U32, +mul: U32, +nat: U32, +inc: U32, +word: U32, +zero: U32, +wzero: U32, +wnat: U32, +go: U32, +dm: U32,
  p1: Mg.Is<N, w, add, Kt.Kt.add()>, p2: Mg.Is<N, w, double, Kt.Kt.double()>, p3: Mg.Is<N, w, cmp, Kt.Kt.cmp()>, p4: Mg.Is<N, w, sub, Kt.Kt.sub()>, p5: Mg.Is<N, w, mul, Kt.Kt.mul()>,
  p6: Mg.Is<N, w, nat, Kt.Kt.nat()>, p7: Mg.Is<N, w, inc, Kt.Kt.inc()>, +p8: Mg.Is<N, w, word, Kt.Kt.step()>, p9: Mg.Is<N, w, zero, Kt.Kt.u32(0n)>,
  p10: Mg.Is<N, w, wzero, Kt.Kt.wzero()>, p11: Mg.Is<N, w, wnat, Kt.Kt.wnat()>, p12: Mg.Is<N, w, go, Kt.Kt.divgo()>, p13: Mg.Is<N, w, dm, Kt.Kt.divmod()>
) -> Tabled<N, ds, w, dn, Kn.Rules.of(Ar.arr(S.Def, t), Kn.Known{add, double, cmp, sub, mul, nat, inc, word, zero, wzero, wnat, go, dm})>:
  +t6 = Mg.Names.get(N, 7)
  +t5 = Mg.Names.get(N, 24)
  +t4 = Mg.Names.get(N, 21)
  +t3 = Mg.Names.get(N, 15)
  +t2 = Mg.Names.get(N, 13)
  +t1 = Mg.Names.get(N, 14)
  s0 : Stage<N, ds, w, dn, [9n, 10n, 7n, 11n, 13n, 14n, 15n, 12n, 21n, 22n, 24n, 25n], Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 8), Kt.Kt.double(), 2>>> = step(N, ds, w, dn, fa, [9n, 10n, 7n, 11n, 13n, 14n, 15n, 12n, 21n, 22n, 24n, 25n], t, True{}, fd, de, 8n, {==}, {==},
    Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 8, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 9, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 10, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 7, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 11, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 13, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 14, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 15, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 12, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 21, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 22, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 24, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 25, pl), Unit{}}}}}}}}}}}}}},
    double, Kt.Kt.double(), 2, Flags{{==}, {==}, {==}, {==}}, p2, Unit, When.yes{Unit{}}, y => St.RuleOk.double{{==}, named_at(N, no, 8, Mg.Names.go(Kt.Kt.names(), 7n), k0 => more => {==}), {==}})
  s1 : Stage<N, ds, w, dn, [10n, 7n, 11n, 13n, 14n, 15n, 12n, 21n, 22n, 24n, 25n], of.arr(t, double, cmp), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 9), Kt.Kt.cmp(), 3>>> = next(N, ds, w, dn, fa, [10n, 7n, 11n, 13n, 14n, 15n, 12n, 21n, 22n, 24n, 25n], Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 8), Kt.Kt.double(), 2>>, 9n, s0, {==}, {==}, cmp, Kt.Kt.cmp(), 3, Flags{{==}, {==}, {==}, {==}}, p3, St.RuleOk.cmp{{==}, named_at(N, no, 9, Mg.Names.go(Kt.Kt.names(), 8n), k0 => more => {==}), {==}})
  s2 : Stage<N, ds, w, dn, [7n, 11n, 13n, 14n, 15n, 12n, 21n, 22n, 24n, 25n], Kn.Rule.of(Kn.Rule.defs(of.arr(t, double, cmp)), True{}, 10, sub, 4), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 10), Kt.Kt.sub(), 4>>> = next(N, ds, w, dn, fa, [7n, 11n, 13n, 14n, 15n, 12n, 21n, 22n, 24n, 25n], of.arr(t, double, cmp), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 9), Kt.Kt.cmp(), 3>>, 10n, s1, {==}, {==}, sub, Kt.Kt.sub(), 4, Flags{{==}, {==}, {==}, {==}}, p4, St.RuleOk.sub{{==}, named_at(N, no, 10, Mg.Names.go(Kt.Kt.names(), 9n), k0 => more => {==}), {==}})
  s3 : Stage<N, ds, w, dn, [11n, 13n, 14n, 15n, 12n, 21n, 22n, 24n, 25n], of.of(t, double, cmp, sub, add), Ar.Both<Unit, BodyIs<ds, t6, Kt.Kt.add(), 1>>> = next(N, ds, w, dn, fa, [11n, 13n, 14n, 15n, 12n, 21n, 22n, 24n, 25n], Kn.Rule.of(Kn.Rule.defs(of.arr(t, double, cmp)), True{}, 10, sub, 4), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 10), Kt.Kt.sub(), 4>>, 7n, s2, {==}, {==}, add, Kt.Kt.add(), 1, Flags{{==}, {==}, {==}, {==}}, p1, St.RuleOk.add{{==}, named_at(N, no, 7, Mg.Names.go(Kt.Kt.names(), 6n), k0 => more => {==}), {==}})
  s4 : Stage<N, ds, w, dn, [13n, 14n, 15n, 12n, 21n, 22n, 24n, 25n], Kn.Rule.next(of.of(t, double, cmp, sub, add), 11, mul, 5), Ar.Both<Ar.Both<Unit, BodyIs<ds, t6, Kt.Kt.add(), 1>>, BodyIs<ds, Mg.Names.get(N, 11), Kt.Kt.mul(), 5>>> = after(N, ds, w, dn, fa, [13n, 14n, 15n, 12n, 21n, 22n, 24n, 25n], of.of(t, double, cmp, sub, add), Ar.Both<Unit, BodyIs<ds, t6, Kt.Kt.add(), 1>>, 11n, s3, {==}, {==}, mul, Kt.Kt.mul(), 5, Flags{{==}, {==}, {==}, {==}}, p5, y => mul_of(N, ds, Mg.Names.get(N, 11), t6, named_at(N, no, 11, Mg.Names.go(Kt.Kt.names(), 10n), k0 => more => {==}), named_at(N, no, 7, Mg.Names.go(Kt.Kt.names(), 6n), k0 => more => {==}), Unit, y))
  s5 : Stage<N, ds, w, dn, [14n, 15n, 12n, 21n, 22n, 24n, 25n], of.defs(t, double, cmp, sub, add, mul, inc), Ar.Both<Unit, BodyIs<ds, t2, Kt.Kt.inc(), 0>>> = next(N, ds, w, dn, fa, [14n, 15n, 12n, 21n, 22n, 24n, 25n], Kn.Rule.next(of.of(t, double, cmp, sub, add), 11, mul, 5), Ar.Both<Ar.Both<Unit, BodyIs<ds, t6, Kt.Kt.add(), 1>>, BodyIs<ds, Mg.Names.get(N, 11), Kt.Kt.mul(), 5>>, 13n, s4, {==}, {==}, inc, Kt.Kt.inc(), 0, Flags{{==}, {==}, {==}, {==}}, p7, St.RuleOk.none{{==}})
  s6 : Stage<N, ds, w, dn, [15n, 12n, 21n, 22n, 24n, 25n], Kn.Rule.next(of.defs(t, double, cmp, sub, add, mul, inc), 14, word, 0), Ar.Both<Ar.Both<Unit, BodyIs<ds, t2, Kt.Kt.inc(), 0>>, BodyIs<ds, t1, Kt.Kt.step(), 0>>> = after(N, ds, w, dn, fa, [15n, 12n, 21n, 22n, 24n, 25n], of.defs(t, double, cmp, sub, add, mul, inc), Ar.Both<Unit, BodyIs<ds, t2, Kt.Kt.inc(), 0>>, 14n, s5, {==}, {==}, word, Kt.Kt.step(), 0, Flags{{==}, {==}, {==}, {==}}, p8, y => St.RuleOk.none{{==}})
  s7 : Stage<N, ds, w, dn, [12n, 21n, 22n, 24n, 25n], Kn.Rule.next(Kn.Rule.next(of.defs(t, double, cmp, sub, add, mul, inc), 14, word, 0), 15, zero, 0), Ar.Both<Ar.Both<Ar.Both<Unit, BodyIs<ds, t2, Kt.Kt.inc(), 0>>, BodyIs<ds, t1, Kt.Kt.step(), 0>>, BodyIs<ds, t3, Kt.Kt.u32(0n), 0>>> = after(N, ds, w, dn, fa, [12n, 21n, 22n, 24n, 25n], Kn.Rule.next(of.defs(t, double, cmp, sub, add, mul, inc), 14, word, 0), Ar.Both<Ar.Both<Unit, BodyIs<ds, t2, Kt.Kt.inc(), 0>>, BodyIs<ds, t1, Kt.Kt.step(), 0>>, 15n, s6, {==}, {==}, zero, Kt.Kt.u32(0n), 0, Flags{{==}, {==}, {==}, {==}}, p9, y => St.RuleOk.none{{==}})
  s8 : Stage<N, ds, w, dn, [21n, 22n, 24n, 25n], Kn.Rule.next(Kn.Rule.next(Kn.Rule.next(of.defs(t, double, cmp, sub, add, mul, inc), 14, word, 0), 15, zero, 0), 12, nat, 6), Ar.Both<Ar.Both<Ar.Both<Ar.Both<Unit, BodyIs<ds, t2, Kt.Kt.inc(), 0>>, BodyIs<ds, t1, Kt.Kt.step(), 0>>, BodyIs<ds, t3, Kt.Kt.u32(0n), 0>>, BodyIs<ds, Mg.Names.get(N, 12), Kt.Kt.nat(), 6>>> = after(N, ds, w, dn, fa, [21n, 22n, 24n, 25n], Kn.Rule.next(Kn.Rule.next(of.defs(t, double, cmp, sub, add, mul, inc), 14, word, 0), 15, zero, 0), Ar.Both<Ar.Both<Ar.Both<Unit, BodyIs<ds, t2, Kt.Kt.inc(), 0>>, BodyIs<ds, t1, Kt.Kt.step(), 0>>, BodyIs<ds, t3, Kt.Kt.u32(0n), 0>>, 12n, s7, {==}, {==}, nat, Kt.Kt.nat(), 6, Flags{{==}, {==}, {==}, {==}}, p6, y => nat_of(N, ds, Mg.Names.get(N, 12), named_at(N, no, 12, Mg.Names.go(Kt.Kt.names(), 11n), k0 => more => {==}), t2, named_at(N, no, 13, Mg.Names.go(Kt.Kt.names(), 12n), k0 => more => {==}), t1, named_at(N, no, 14, Mg.Names.go(Kt.Kt.names(), 13n), k0 => more => {==}), t3, named_at(N, no, 15, Mg.Names.go(Kt.Kt.names(), 14n), k0 => more => {==}), Unit, y))
  s9 : Stage<N, ds, w, dn, [21n, 22n, 24n, 25n], look.Rule(t, double, cmp, sub, add, mul, inc, word, zero, nat), Ar.Both<Unit, BodyIs<ds, t1, Kt.Kt.step(), 0>>> = look(N, ds, w, dn, fa, [21n, 22n, 24n, 25n], Kn.Rule.next(Kn.Rule.next(Kn.Rule.next(of.defs(t, double, cmp, sub, add, mul, inc), 14, word, 0), 15, zero, 0), 12, nat, 6), Ar.Both<Ar.Both<Ar.Both<Ar.Both<Unit, BodyIs<ds, t2, Kt.Kt.inc(), 0>>, BodyIs<ds, t1, Kt.Kt.step(), 0>>, BodyIs<ds, t3, Kt.Kt.u32(0n), 0>>, BodyIs<ds, Mg.Names.get(N, 12), Kt.Kt.nat(), 6>>, s8, 14n, {==}, word, Kt.Kt.step(), p8)
  s10 : Stage<N, ds, w, dn, [22n, 24n, 25n], Kn.Rule.next(look.Rule(t, double, cmp, sub, add, mul, inc, word, zero, nat), 21, wzero, 0), Ar.Both<Ar.Both<Unit, BodyIs<ds, t1, Kt.Kt.step(), 0>>, BodyIs<ds, t4, Kt.Kt.wzero(), 0>>> = after(N, ds, w, dn, fa, [22n, 24n, 25n], look.Rule(t, double, cmp, sub, add, mul, inc, word, zero, nat), Ar.Both<Unit, BodyIs<ds, t1, Kt.Kt.step(), 0>>, 21n, s9, {==}, {==}, wzero, Kt.Kt.wzero(), 0, Flags{{==}, {==}, {==}, {==}}, p10, y => St.RuleOk.none{{==}})
  s11 : Stage<N, ds, w, dn, [24n, 25n], Kn.Rule.next(Kn.Rule.next(look.Rule(t, double, cmp, sub, add, mul, inc, word, zero, nat), 21, wzero, 0), 22, wnat, 7), Ar.Both<Ar.Both<Ar.Both<Unit, BodyIs<ds, t1, Kt.Kt.step(), 0>>, BodyIs<ds, t4, Kt.Kt.wzero(), 0>>, BodyIs<ds, Mg.Names.get(N, 22), Kt.Kt.wnat(), 7>>> = after(N, ds, w, dn, fa, [24n, 25n], Kn.Rule.next(look.Rule(t, double, cmp, sub, add, mul, inc, word, zero, nat), 21, wzero, 0), Ar.Both<Ar.Both<Unit, BodyIs<ds, t1, Kt.Kt.step(), 0>>, BodyIs<ds, t4, Kt.Kt.wzero(), 0>>, 22n, s10, {==}, {==}, wnat, Kt.Kt.wnat(), 7, Flags{{==}, {==}, {==}, {==}}, p11,
    y => wnat_of(N, ds, Mg.Names.get(N, 22), named_at(N, no, 22, Mg.Names.go(Kt.Kt.names(), 21n), k0 => more => {==}), t1, named_at(N, no, 14, Mg.Names.go(Kt.Kt.names(), 13n), k0 => more => {==}),
      t4, named_at(N, no, 21, Mg.Names.go(Kt.Kt.names(), 20n), k0 => more => {==}), y))
  s12 : Stage<N, ds, w, dn, [25n], Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.next(look.Rule(t, double, cmp, sub, add, mul, inc, word, zero, nat), 21, wzero, 0), 22, wnat, 7)), True{}, 24, go, 0), Ar.Both<Unit, BodyIs<ds, t5, Kt.Kt.divgo(), 0>>> = next(N, ds, w, dn, fa, [25n], Kn.Rule.next(Kn.Rule.next(look.Rule(t, double, cmp, sub, add, mul, inc, word, zero, nat), 21, wzero, 0), 22, wnat, 7), Ar.Both<Ar.Both<Ar.Both<Unit, BodyIs<ds, t1, Kt.Kt.step(), 0>>, BodyIs<ds, t4, Kt.Kt.wzero(), 0>>, BodyIs<ds, Mg.Names.get(N, 22), Kt.Kt.wnat(), 7>>, 24n, s11, {==}, {==}, go, Kt.Kt.divgo(), 0, Flags{{==}, {==}, {==}, {==}}, p12, St.RuleOk.none{{==}})
  s13 : Stage<N, ds, w, dn, Nil{}, Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.next(look.Rule(t, double, cmp, sub, add, mul, inc, word, zero, nat), 21, wzero, 0), 22, wnat, 7)), True{}, 24, go, 0), 25, dm, 8), Ar.Both<Ar.Both<Unit, BodyIs<ds, t5, Kt.Kt.divgo(), 0>>, BodyIs<ds, Mg.Names.get(N, 25), Kt.Kt.divmod(), 8>>> = after(N, ds, w, dn, fa, Nil{}, Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.next(look.Rule(t, double, cmp, sub, add, mul, inc, word, zero, nat), 21, wzero, 0), 22, wnat, 7)), True{}, 24, go, 0), Ar.Both<Unit, BodyIs<ds, t5, Kt.Kt.divgo(), 0>>, 25n, s12, {==}, {==}, dm, Kt.Kt.divmod(), 8, Flags{{==}, {==}, {==}, {==}}, p13,
    y => dm_of(N, ds, Mg.Names.get(N, 25), named_at(N, no, 25, Mg.Names.go(Kt.Kt.names(), 24n), k0 => more => {==}), t5, named_at(N, no, 24, Mg.Names.go(Kt.Kt.names(), 23n), k0 => more => {==}), y))
  last(N, ds, w, dn, Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.next(look.Rule(t, double, cmp, sub, add, mul, inc, word, zero, nat), 21, wzero, 0), 22, wnat, 7)), True{}, 24, go, 0), 25, dm, 8), Ar.Both<Ar.Both<Unit, BodyIs<ds, t5, Kt.Kt.divgo(), 0>>, BodyIs<ds, Mg.Names.get(N, 25), Kt.Kt.divmod(), 8>>, s13)
