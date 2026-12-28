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

# whether a rule may rest on x, which got the rule F
def Goes(ok: Bool, x: S.Def, F: U32) -> Bool:
  match ok x:
    case True{} S.Def{_, _, _, f}:
      Bool.or(U32.is_zero(F), U32.is_zero(U32.and(f, 1)))
    case False{} _:
      False{}

def put_is(ok: Bool, +t: Ar.Tree<S.Def>, +k: U32, x: S.Def, +F: U32) -> {Kn.Rule.put(ok, Ar.arr(S.Def, t), k, x, F) == Kn.Rule{Ar.arr(S.Def, Tab(ok, t, k, x, F)), Goes(ok, x, F)} : Kn.Rule}:
  match ok x:
    case True{} S.Def{+i, +a, +b, +f}:
      Equal.cong(Array<S.Def>, Kn.Rule, z => Kn.Rule{z, Bool.or(U32.is_zero(F), U32.is_zero(U32.and(f, 1)))}, Array.set(S.Def, Ar.arr(S.Def, t), k, S.Def{i, a, b, With.rule(F, f)}), Ar.arr(S.Def, P.With(S.Def, t, k, S.Def{i, a, b, With.rule(F, f)})), P.set_is(S.Def, t, k, S.Def{i, a, b, With.rule(F, f)}))
    case False{} _:
      {==}

def Same(ok: Bool, x: S.Def, body: U32) -> Bool:
  Bool.and(ok, Kn.Def.has(x, body))

def of_is(+t: Ar.Tree<S.Def>, +ok: Bool, +k: U32, +body: U32, +F: U32) -> {Kn.Rule.of(Ar.arr(S.Def, t), ok, k, body, F) == Kn.Rule{Ar.arr(S.Def, Tab(Same(ok, P.At(S.Def, t, k), body), t, k, P.At(S.Def, t, k), F)), Goes(Same(ok, P.At(S.Def, t, k), body), P.At(S.Def, t, k), F)} : Kn.Rule}:
  %Equal.sym(Array<S.Def> & S.Def, Array.get(S.Def, Ar.arr(S.Def, t), k), (Ar.arr(S.Def, t), P.At(S.Def, t, k)), P.get_is(S.Def, t, k)) : {Kn.Rule.at(_, ok, k, body, F) == Kn.Rule{Ar.arr(S.Def, Tab(Same(ok, P.At(S.Def, t, k), body), t, k, P.At(S.Def, t, k), F)), Goes(Same(ok, P.At(S.Def, t, k), body), P.At(S.Def, t, k), F)} : Kn.Rule}
  put_is(Same(ok, P.At(S.Def, t, k), body), t, k, P.At(S.Def, t, k), F)

def look_is(+t: Ar.Tree<S.Def>, +ok: Bool, +k: U32, +body: U32) -> {Kn.Rule.look(Kn.Rule{Ar.arr(S.Def, t), ok}, k, body) == Kn.Rule{Ar.arr(S.Def, t), Same(ok, P.At(S.Def, t, k), body)} : Kn.Rule}:
  %Equal.sym(Array<S.Def> & S.Def, Array.get(S.Def, Ar.arr(S.Def, t), k), (Ar.arr(S.Def, t), P.At(S.Def, t, k)), P.get_is(S.Def, t, k)) : {Kn.Rule.look.at(_, ok, body) == Kn.Rule{Ar.arr(S.Def, t), Same(ok, P.At(S.Def, t, k), body)} : Kn.Rule}
  {==}

# a def of ds that has the body KT, and that is not opaque when it has a rule: F is not 0
type BodyIs<-ds: List<&2, Bk.Def>, -k: Mg.Name, -KT: Bk.Term, -F: U32> is Data:
  BodyIs{n: Mg.Name, T: Bk.Term, o: Bool, s: {Bool.or(U32.is_zero(F), Bool.not(o)) == True{} : Bool}, e: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, KT, o}} : Maybe<Bk.Def>}}

type When<-ok: Bool, -Z: Data> is Data:
  When.no{e: {ok == False{} : Bool}}
  When.yes{z: Z}

def bodied(g: Bool, -ds: List<&2, Bk.Def>, -k: Mg.Name, -KT: Bk.Term, -F: U32, -n: Mg.Name, -T: Bk.Term, -o: Bool, +eg: {Bool.or(U32.is_zero(F), Bool.not(o)) == g : Bool}, b: @s: {Bool.or(U32.is_zero(F), Bool.not(o)) == True{} : Bool} -> BodyIs<ds, k, KT, F>) -> When<Bool.or(U32.is_zero(F), Bool.not(o)), BodyIs<ds, k, KT, F>>:
  match g:
    case True{}:
      When.yes{b(eg)}
    case False{}:
      When.no{eg}

# the flag of a def that is not opaque
def flag_not(-f: U32, l: Low<f>, -o: Bool, op: {U32.is_eq(U32.and(f, 1), 1) == o : Bool}) -> {U32.is_zero(U32.and(f, 1)) == Bool.not(o) : Bool}:
  match l:
    case Low.zero{+e}:
      %op : {U32.is_zero(U32.and(f, 1)) == Bool.not(_) : Bool}
      %Equal.sym(U32, f, 0, e) : {U32.is_zero(U32.and(_, 1)) == Bool.not(U32.is_eq(U32.and(_, 1), 1)) : Bool}
      {==}
    case Low.one{+e}:
      %op : {U32.is_zero(U32.and(f, 1)) == Bool.not(_) : Bool}
      %Equal.sym(U32, f, 1, e) : {U32.is_zero(U32.and(_, 1)) == Bool.not(U32.is_eq(U32.and(_, 1), 1)) : Bool}
      {==}

# g: whether a rule may rest on it
type RuledIs<-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -k: U32, -x: S.Def, -KT: Bk.Term, -F: U32, -g: Bool> is Data:
  RuledIs{d: St.DefOk<N, ds, w, k, x>, b: When<g, BodyIs<ds, Mg.Names.get(N, k), KT, F>>}

def ruled(
  +N: Mg.Names, +uc: St.Uncut(N), -ds: List<&2, Bk.Def>, -w: Mg.Rows, -q: Bool, -rows: Ar.Tree<S.Row>, -M: Nat, rk: St.Rows.Ok(q, M, w, w, rows), +k: U32, -x: S.Def, +body: U32, -KT: Bk.Term, +F: U32, +fg: Flags<F>,
  pb: Mg.Is<N, w, body, KT>, ru: St.RuleOk<N, ds, Mg.Names.get(N, k), KT, F>, pl: {Rr.Def.rule(x) == 0 : U32}, +h: {Kn.Def.has(x, body) == True{} : Bool}, o: St.DefOk<N, ds, w, k, x>
) -> RuledIs<N, ds, w, k, Ruled(x, F), KT, F, Goes(True{}, x, F)>:
  match o:
    case St.DefOk.none{e}:
      K.ff(RuledIs<N, ds, w, k, Ruled(x, F), KT, F, Goes(True{}, x, F)>, (%e : {Kn.Def.has(_, body) == True{} : Bool}; h))
    case St.DefOk.out{kc, _, _}:
      St.cut_open(RuledIs<N, ds, w, k, Ruled(x, F), KT, F, Goes(True{}, x, F)>, Mg.Names.cut(N, k), kc, St.uncut_open(N, k, uc))
    case St.DefOk.shut{sh, i, t, b, f, e, j, T, v, hk, nz, pl, gi, gb, gj, pt, ct, nt, op}:
      St.cut_open(RuledIs<N, ds, w, k, Ruled(x, F), KT, F, Goes(True{}, x, F)>, St.Shut(N), sh, St.uncut_shut(N, uc))
    case St.DefOk.some{+i, +t, +b, +f, +e, j, +T, +v, +o, hk, nz, pl2, gi, +gb, gj, pt, +p, ct, cv, nt, nb, +op, ru2}:
      +h2 : {Bool.and(Bool.not(U32.is_zero(i)), U32.is_eq(b, body)) == True{} : Bool} = (%e : {Kn.Def.has(_, body) == True{} : Bool}; h)
      +eb = Q.eq.of(b, body, Mk.and_r(Bool.not(U32.is_zero(i)), U32.is_eq(b, body), h2))
      +ev = Si.one(N, q, w, rows, M, rk, body, v, KT, (%eb : Mg.Is<N, w, _, v>; p), pb)
      +lo : Low<f> = low(f, (%e : {Rr.Def.rule(_) == 0 : U32}; pl))
      RuledIs{
        St.DefOk.some{i, t, b, With.rule(F, f), Equal.cong(S.Def, S.Def, z => Ruled(z, F), x, S.Def{i, t, b, f}, e), j, T, v, o, hk, nz, pl2, gi, gb, gj, pt, p, ct, cv, nt, nb,
          Equal.trans(Bool, U32.is_eq(U32.and(With.rule(F, f), 1), 1), U32.is_eq(U32.and(f, 1), 1), o, flags_open(F, fg, f, lo), op),
          (%Equal.sym(U32, U32.shr(With.rule(F, f)), F, flags_rule(F, fg, f, lo)) : St.RuleOk<N, ds, Mg.Names.get(N, k), v, _>; %Equal.sym(Bk.Term, v, KT, ev) : St.RuleOk<N, ds, Mg.Names.get(N, k), _, F>; ru)},
        (%Equal.sym(S.Def, x, S.Def{i, t, b, f}, e) : When<Goes(True{}, _, F), BodyIs<ds, Mg.Names.get(N, k), KT, F>>;
         %Equal.sym(Bool, U32.is_zero(U32.and(f, 1)), Bool.not(o), flag_not(f, lo, o, op)) : When<Bool.or(U32.is_zero(F), _), BodyIs<ds, Mg.Names.get(N, k), KT, F>>;
         bodied(Bool.or(U32.is_zero(F), Bool.not(o)), ds, Mg.Names.get(N, k), KT, F, Mg.Names.get(N, k), T, o, {==},
           s => BodyIs{Mg.Names.get(N, k), T, o, s, (%ev : {Ev.Book.get(ds, Mg.Names.get(N, k)) == Some{Bk.Def{Mg.Names.get(N, k), T, _, o}} : Maybe<Bk.Def>}; gb)}))}

# the def has the body that a rule looks at, and keeps its own rule
def body_is(
  +N: Mg.Names, +uc: St.Uncut(N), -ds: List<&2, Bk.Def>, -w: Mg.Rows, -q: Bool, -rows: Ar.Tree<S.Row>, -M: Nat, rk: St.Rows.Ok(q, M, w, w, rows), +k: U32, -x: S.Def, +body: U32, -KT: Bk.Term,
  pb: Mg.Is<N, w, body, KT>, +h: {Kn.Def.has(x, body) == True{} : Bool}, o: St.DefOk<N, ds, w, k, x>
) -> BodyIs<ds, Mg.Names.get(N, k), KT, 0>:
  match o:
    case St.DefOk.none{e}:
      K.ff(BodyIs<ds, Mg.Names.get(N, k), KT, 0>, (%e : {Kn.Def.has(_, body) == True{} : Bool}; h))
    case St.DefOk.out{kc, _, _}:
      St.cut_open(BodyIs<ds, Mg.Names.get(N, k), KT, 0>, Mg.Names.cut(N, k), kc, St.uncut_open(N, k, uc))
    case St.DefOk.shut{sh, i, t, b, f, e, j, T, v, hk, nz, pl, gi, gb, gj, pt, ct, nt, op}:
      St.cut_open(BodyIs<ds, Mg.Names.get(N, k), KT, 0>, St.Shut(N), sh, St.uncut_shut(N, uc))
    case St.DefOk.some{+i, +t, +b, +f, +e, j, +T, +v, +o, hk, nz, pl2, gi, +gb, gj, pt, +p, ct, cv, nt, nb, +op, ru2}:
      +h2 : {Bool.and(Bool.not(U32.is_zero(i)), U32.is_eq(b, body)) == True{} : Bool} = (%e : {Kn.Def.has(_, body) == True{} : Bool}; h)
      +eb = Q.eq.of(b, body, Mk.and_r(Bool.not(U32.is_zero(i)), U32.is_eq(b, body), h2))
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

def not_t(a: Bool, h: {Bool.not(a) == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      K.ff({True{} == False{} : Bool}, h)

def pend_put(js: List<&2, Nat>, +t: Ar.Tree<S.Def>, +dn: Nat, +fd: P.Full(S.Def, dn, t), +hf: {N.fits(32n, P.Pow(dn)) == True{} : Bool}, +h26: {Nat.is_le(26n, P.Pow(dn)) == True{} : Bool}, +k: Nat, +hk: {Nat.is_lt(k, P.Pow(dn)) == True{} : Bool}, +x: S.Def,
  +c: {Clear(k, js) == True{} : Bool}, p: Pend(t, js)) -> Pend(P.With(S.Def, t, U.U(k), x), js):
  match js p:
    case Nil{} _:
      Unit{}
    case Con{+j, +rest} Ar.Both{q, r}:
      +c1 = Mk.and_l(Bool.and(Bool.not(Nat.is_eq(k, j)), Nat.is_lt(j, 26n)), Clear(k, rest), c)
      Ar.Both{
        (%Equal.sym(S.Def, P.At(S.Def, P.With(S.Def, t, U.U(k), x), U.U(j)), P.At(S.Def, t, U.U(j)),
           P.with_other(S.Def, dn, t, k, j, x, fd, hf, hk, K.lt.le.lt(j, 26n, P.Pow(dn), Mk.and_r(Bool.not(Nat.is_eq(k, j)), Nat.is_lt(j, 26n), c1), h26), not_t(Nat.is_eq(k, j), Mk.and_l(Bool.not(Nat.is_eq(k, j)), Nat.is_lt(j, 26n), c1)))) : {Rr.Def.rule(_) == 0 : U32}; q),
        pend_put(rest, t, dn, fd, hf, h26, k, hk, x, Mk.and_r(Bool.and(Bool.not(Nat.is_eq(k, j)), Nat.is_lt(j, 26n)), Clear(k, rest), c), r)}

type Stage<-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -dn: Nat, -js: List<&2, Nat>, -r: Kn.Rule, -Z: Data> is Data:
  Stage{t: Ar.Tree<S.Def>, ok: Bool, e: {r == Kn.Rule{Ar.arr(S.Def, t), ok} : Kn.Rule}, fd: P.Full(S.Def, dn, t), de: St.DefsOk(N, ds, w, t, P.Pow(dn)), pe: Pend(t, js), z: When<ok, Z>}

# what all steps know
type Facts<-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -dn: Nat> is Data:
  Facts{q: Bool, -rows: Ar.Tree<S.Row>, -M: Nat, rk: St.Rows.Ok(q, M, w, w, rows), hf: {N.fits(32n, P.Pow(dn)) == True{} : Bool}, h26: {Nat.is_le(26n, P.Pow(dn)) == True{} : Bool}, uc: St.Uncut(N)}

def with_z(-g: Bool, -Z: Data, -B: Data, z: Z, b: When<g, B>) -> When<g, Ar.Both<Z, B>>:
  match b:
    case When.no{e}:
      When.no{e}
    case When.yes{b}:
      When.yes{Ar.Both{z, b}}

def staged.yes(
  +N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +dn: Nat, +hf: {N.fits(32n, P.Pow(dn)) == True{} : Bool}, +h26: {Nat.is_le(26n, P.Pow(dn)) == True{} : Bool}, js: List<&2, Nat>, +t: Ar.Tree<S.Def>, +fd: P.Full(S.Def, dn, t), de: St.DefsOk(N, ds, w, t, P.Pow(dn)),
  +k: Nat, +kp: {Nat.is_lt(k, P.Pow(dn)) == True{} : Bool}, cl: {Clear(k, js) == True{} : Bool}, pe: Pend(t, js), -KT: Bk.Term, +F: U32, +g: Bool, d: RuledIs<N, ds, w, U.U(k), Ruled(P.At(S.Def, t, U.U(k)), F), KT, F, g>, -Z: Data, z: Z
) -> Stage<N, ds, w, dn, js, Kn.Rule{Ar.arr(S.Def, Tab(True{}, t, U.U(k), P.At(S.Def, t, U.U(k)), F)), g}, Ar.Both<Z, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT, F>>>:
  match d:
    case RuledIs{+d, b}:
      +x = Ruled(P.At(S.Def, t, U.U(k)), F)
      Stage{P.With(S.Def, t, U.U(k), x), g, {==}, P.with_full(S.Def, dn, t, U.U(k), x, fd),
        Fz.defs_put(P.Pow(dn), N, ds, w, t, dn, fd, hf, k, kp, x, d, K.le.refl(P.Pow(dn)), de), pend_put(js, t, dn, fd, hf, h26, k, kp, x, cl, pe), with_z(g, Z, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT, F>, z, b)}

def is_yes(-ok: Bool, -Z: Data, z: When<ok, Z>, h: {ok == True{} : Bool}) -> Z:
  match z:
    case When.no{e}:
      K.ff(Z, (%e : {_ == True{} : Bool}; h))
    case When.yes{z}:
      z

def staged(
  c: Bool, +N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +dn: Nat, fa: Facts<N, ds, w, dn>, js: List<&2, Nat>, +t: Ar.Tree<S.Def>, +ok: Bool, +fd: P.Full(S.Def, dn, t), +de: St.DefsOk(N, ds, w, t, P.Pow(dn)),
  +k: Nat, +hk: {Nat.is_lt(k, 26n) == True{} : Bool}, +cl: {Clear(k, js) == True{} : Bool}, +pl: {Rr.Def.rule(P.At(S.Def, t, U.U(k))) == 0 : U32}, pe: Pend(t, js),
  +body: U32, -KT: Bk.Term, +F: U32, fg: Flags<F>, pb: Mg.Is<N, w, body, KT>, -Z: Data, +z0: When<ok, Z>, ru: Z -> St.RuleOk<N, ds, Mg.Names.get(N, U.U(k)), KT, F>,
  +ec: {Same(ok, P.At(S.Def, t, U.U(k)), body) == c : Bool}
) -> Stage<N, ds, w, dn, js, Kn.Rule{Ar.arr(S.Def, Tab(c, t, U.U(k), P.At(S.Def, t, U.U(k)), F)), Goes(c, P.At(S.Def, t, U.U(k)), F)}, Ar.Both<Z, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT, F>>>:
  match c fa:
    case False{} _:
      Stage{t, False{}, {==}, fd, de, pe, When.no{{==}}}
    case True{} Facts{+q, rows, M, +rk, +hf, +h26, uc}:
      +kp = K.lt.le.lt(k, 26n, P.Pow(dn), hk, h26)
      +hh = Mk.and_r(ok, Kn.Def.has(P.At(S.Def, t, U.U(k)), body), ec)
      +y = is_yes(ok, Z, z0, Mk.and_l(ok, Kn.Def.has(P.At(S.Def, t, U.U(k)), body), ec))
      staged.yes(N, ds, w, dn, hf, h26, js, t, fd, de, k, kp, cl, pe, KT, F, Goes(True{}, P.At(S.Def, t, U.U(k)), F),
        ruled(N, uc, ds, w, q, rows, M, rk, U.U(k), P.At(S.Def, t, U.U(k)), body, KT, F, fg, pb, ru(y), pl, hh, Tp.defs_at(N, ds, w, t, P.Pow(dn), k, kp, de)), Z, y)

def step(
  +N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +dn: Nat, fa: Facts<N, ds, w, dn>, js: List<&2, Nat>, +t: Ar.Tree<S.Def>, +ok: Bool, +fd: P.Full(S.Def, dn, t), +de: St.DefsOk(N, ds, w, t, P.Pow(dn)),
  +k: Nat, +hk: {Nat.is_lt(k, 26n) == True{} : Bool}, +cl: {Clear(k, js) == True{} : Bool}, pe: Pend(t, Con{k, js}),
  +body: U32, -KT: Bk.Term, +F: U32, fg: Flags<F>, pb: Mg.Is<N, w, body, KT>, -Z: Data, +z0: When<ok, Z>, ru: Z -> St.RuleOk<N, ds, Mg.Names.get(N, U.U(k)), KT, F>
) -> Stage<N, ds, w, dn, js, Kn.Rule.of(Ar.arr(S.Def, t), ok, U.U(k), body, F), Ar.Both<Z, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT, F>>>:
  match pe:
    case Ar.Both{+pl, pe}:
      %Equal.sym(Kn.Rule, Kn.Rule.of(Ar.arr(S.Def, t), ok, U.U(k), body, F), Kn.Rule{Ar.arr(S.Def, Tab(Same(ok, P.At(S.Def, t, U.U(k)), body), t, U.U(k), P.At(S.Def, t, U.U(k)), F)), Goes(Same(ok, P.At(S.Def, t, U.U(k)), body), P.At(S.Def, t, U.U(k)), F)}, of_is(t, ok, U.U(k), body, F)) : Stage<N, ds, w, dn, js, _, Ar.Both<Z, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT, F>>>
      staged(Same(ok, P.At(S.Def, t, U.U(k)), body), N, ds, w, dn, fa, js, t, ok, fd, de, k, hk, cl, pl, pe, body, KT, F, fg, pb, Z, z0, ru, {==})

def next(
  +N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +dn: Nat, fa: Facts<N, ds, w, dn>, js: List<&2, Nat>, -r: Kn.Rule, -Z: Data, +k: Nat, st: Stage<N, ds, w, dn, Con{k, js}, r, Z>,
  +hk: {Nat.is_lt(k, 26n) == True{} : Bool}, +cl: {Clear(k, js) == True{} : Bool},
  +body: U32, -KT: Bk.Term, +F: U32, fg: Flags<F>, pb: Mg.Is<N, w, body, KT>, +ru: St.RuleOk<N, ds, Mg.Names.get(N, U.U(k)), KT, F>
) -> Stage<N, ds, w, dn, js, Kn.Rule.of(Kn.Rule.defs(r), True{}, U.U(k), body, F), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT, F>>>:
  match st:
    case Stage{+t, ok, e, +fd, +de, pe, z}:
      %Equal.sym(Kn.Rule, r, Kn.Rule{Ar.arr(S.Def, t), ok}, e) : Stage<N, ds, w, dn, js, Kn.Rule.of(Kn.Rule.defs(_), True{}, U.U(k), body, F), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT, F>>>
      step(N, ds, w, dn, fa, js, t, True{}, fd, de, k, hk, cl, pe, body, KT, F, fg, pb, Unit, When.yes{Unit{}}, y => ru)

# r: what it rests on is there when its own def is
def after(
  +N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +dn: Nat, fa: Facts<N, ds, w, dn>, js: List<&2, Nat>, -r: Kn.Rule, -Z: Data, +k: Nat, st: Stage<N, ds, w, dn, Con{k, js}, r, Z>,
  +hk: {Nat.is_lt(k, 26n) == True{} : Bool}, +cl: {Clear(k, js) == True{} : Bool},
  +body: U32, -KT: Bk.Term, +F: U32, fg: Flags<F>, pb: Mg.Is<N, w, body, KT>, ru: Z -> St.RuleOk<N, ds, Mg.Names.get(N, U.U(k)), KT, F>
) -> Stage<N, ds, w, dn, js, Kn.Rule.next(r, U.U(k), body, F), Ar.Both<Z, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT, F>>>:
  match st:
    case Stage{+t, +ok, e, +fd, +de, pe, +z}:
      %Equal.sym(Kn.Rule, r, Kn.Rule{Ar.arr(S.Def, t), ok}, e) : Stage<N, ds, w, dn, js, Kn.Rule.next(_, U.U(k), body, F), Ar.Both<Z, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT, F>>>
      step(N, ds, w, dn, fa, js, t, ok, fd, de, k, hk, cl, pe, body, KT, F, fg, pb, Z, z, ru)

def looked(
  c: Bool, +N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +dn: Nat, fa: Facts<N, ds, w, dn>, js: List<&2, Nat>, +t: Ar.Tree<S.Def>, +fd: P.Full(S.Def, dn, t), +de: St.DefsOk(N, ds, w, t, P.Pow(dn)), pe: Pend(t, js),
  +k: Nat, +hk: {Nat.is_lt(k, 26n) == True{} : Bool}, +body: U32, -KT: Bk.Term, pb: Mg.Is<N, w, body, KT>, +ec: {Same(True{}, P.At(S.Def, t, U.U(k)), body) == c : Bool}
) -> Stage<N, ds, w, dn, js, Kn.Rule{Ar.arr(S.Def, t), c}, Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT, 0>>>:
  match c fa:
    case False{} _:
      Stage{t, False{}, {==}, fd, de, pe, When.no{{==}}}
    case True{} Facts{+q, rows, M, +rk, +hf, +h26, uc}:
      +kp = K.lt.le.lt(k, 26n, P.Pow(dn), hk, h26)
      Stage{t, True{}, {==}, fd, de, pe, When.yes{Ar.Both{Unit{}, body_is(N, uc, ds, w, q, rows, M, rk, U.U(k), P.At(S.Def, t, U.U(k)), body, KT, pb, ec, Tp.defs_at(N, ds, w, t, P.Pow(dn), k, kp, de))}}}

# a rule rests on the def k, whose body it looks at: the def keeps its own rule
def look(
  +N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +dn: Nat, fa: Facts<N, ds, w, dn>, js: List<&2, Nat>, -r: Kn.Rule, -Z: Data, st: Stage<N, ds, w, dn, js, r, Z>,
  +k: Nat, +hk: {Nat.is_lt(k, 26n) == True{} : Bool}, +body: U32, -KT: Bk.Term, pb: Mg.Is<N, w, body, KT>
) -> Stage<N, ds, w, dn, js, Kn.Rule.look(Kn.Rule{Kn.Rule.defs(r), True{}}, U.U(k), body), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT, 0>>>:
  match st:
    case Stage{+t, ok, e, +fd, +de, pe, z}:
      %Equal.sym(Kn.Rule, r, Kn.Rule{Ar.arr(S.Def, t), ok}, e) : Stage<N, ds, w, dn, js, Kn.Rule.look(Kn.Rule{Kn.Rule.defs(_), True{}}, U.U(k), body), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT, 0>>>
      %Equal.sym(Kn.Rule, Kn.Rule.look(Kn.Rule{Ar.arr(S.Def, t), True{}}, U.U(k), body), Kn.Rule{Ar.arr(S.Def, t), Same(True{}, P.At(S.Def, t, U.U(k)), body)}, look_is(t, True{}, U.U(k), body)) : Stage<N, ds, w, dn, js, _, Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, U.U(k)), KT, 0>>>
      looked(Same(True{}, P.At(S.Def, t, U.U(k)), body), N, ds, w, dn, fa, js, t, fd, de, pe, k, hk, body, KT, pb, {==})

type Tabled<-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -dn: Nat, -a: Array<S.Def>> is Data:
  Tabled{t: Ar.Tree<S.Def>, e: {a == Ar.arr(S.Def, t) : Array<S.Def>}, fd: P.Full(S.Def, dn, t), de: St.DefsOk(N, ds, w, t, P.Pow(dn))}

def last(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -dn: Nat, -r: Kn.Rule, -Z: Data, st: Stage<N, ds, w, dn, Nil{}, r, Z>) -> Tabled<N, ds, w, dn, Kn.Rule.defs(r)>:
  match st:
    case Stage{t, ok, e, fd, de, pe, z}:
      Tabled{t, (%Equal.sym(Kn.Rule, r, Kn.Rule{Ar.arr(S.Def, t), ok}, e) : {Kn.Rule.defs(_) == Ar.arr(S.Def, t) : Array<S.Def>}; {==}), fd, de}

def mul_rule(-N: Mg.Names, -ds: List<&2, Bk.Def>, -k: Mg.Name, -k7: Mg.Name, ek: {k == Mg.Names.go(Kt.Kt.names(), 10n) : Mg.Name}, e7: {k7 == Mg.Names.go(Kt.Kt.names(), 6n) : Mg.Name}, b: BodyIs<ds, k7, Kt.Kt.add(), 1>) -> St.RuleOk<N, ds, k, Kt.Kt.mul(), 5>:
  match b:
    case BodyIs{n, T, o, s, e}:
      St.RuleOk.mul{{==}, ek, {==}, n, T, (%not_t(o, s) : {Ev.Book.get(ds, Mg.Names.go(Kt.Kt.names(), 6n)) == Some{Bk.Def{n, T, Kt.Kt.add(), _}} : Maybe<Bk.Def>}; (%e7 : {Ev.Book.get(ds, _) == Some{Bk.Def{n, T, Kt.Kt.add(), o}} : Maybe<Bk.Def>}; e))}

def nat_rule(-N: Mg.Names, -ds: List<&2, Bk.Def>, -k: Mg.Name, ek: {k == Mg.Names.go(Kt.Kt.names(), 11n) : Mg.Name}, -k1: Mg.Name, e1: {k1 == Mg.Names.go(Kt.Kt.names(), 12n) : Mg.Name}, b1: BodyIs<ds, k1, Kt.Kt.inc(), 0>,
  -k2: Mg.Name, e2: {k2 == Mg.Names.go(Kt.Kt.names(), 13n) : Mg.Name}, b2: BodyIs<ds, k2, Kt.Kt.step(), 0>, -k3: Mg.Name, e3: {k3 == Mg.Names.go(Kt.Kt.names(), 14n) : Mg.Name}, b3: BodyIs<ds, k3, Kt.Kt.u32(0n), 0>) -> St.RuleOk<N, ds, k, Kt.Kt.nat(), 6>:
  match b1 b2 b3:
    case BodyIs{n1, T1, o1, _, g1} BodyIs{n2, T2, o2, _, g2} BodyIs{n3, T3, o3, _, g3}:
      St.RuleOk.nat{{==}, ek, {==},
        St.Dep.is{n1, T1, o1, (%e1 : {Ev.Book.get(ds, _) == Some{Bk.Def{n1, T1, Kt.Kt.inc(), o1}} : Maybe<Bk.Def>}; g1)},
        St.Dep.is{n2, T2, o2, (%e2 : {Ev.Book.get(ds, _) == Some{Bk.Def{n2, T2, Kt.Kt.step(), o2}} : Maybe<Bk.Def>}; g2)},
        St.Dep.is{n3, T3, o3, (%e3 : {Ev.Book.get(ds, _) == Some{Bk.Def{n3, T3, Kt.Kt.u32(0n), o3}} : Maybe<Bk.Def>}; g3)}}

# All of them
# -----------

def named_at(-N: Mg.Names, no: St.NamesOk<N>, -x: U32, -y: Mg.Name, h: @k0: Mg.Name -> @more: Mg.Names -> {Mg.Names.get(Con{k0, List.append(&2, Mg.Name, Kt.Kt.names(), more)}, x) == y : Mg.Name}) -> {Mg.Names.get(N, x) == y : Mg.Name}:
  match no:
    case St.NamesOk{k0, more, eq, df, so}:
      %Equal.sym(Mg.Names, N, Con{k0, List.append(&2, Mg.Name, Kt.Kt.names(), more)}, eq) : {Mg.Names.get(_, x) == y : Mg.Name}
      h(k0, more)

def known_room(-N: Mg.Names, no: St.NamesOk<N>) -> {Nat.is_le(26n, List.length(&2, Mg.Name, N)) == True{} : Bool}:
  match no:
    case St.NamesOk{k0, +more, eq, df, so}:
      %Equal.sym(Mg.Names, N, Con{k0, List.append(&2, Mg.Name, Kt.Kt.names(), more)}, eq) : {Nat.is_le(26n, List.length(&2, Mg.Name, _)) == True{} : Bool}
      K.le.of_zero(List.length(&2, Mg.Name, more))

def mul_of(-N: Mg.Names, -ds: List<&2, Bk.Def>, -k: Mg.Name, -k7: Mg.Name, ek: {k == Mg.Names.go(Kt.Kt.names(), 10n) : Mg.Name}, e7: {k7 == Mg.Names.go(Kt.Kt.names(), 6n) : Mg.Name}, -Z: Data, y: Ar.Both<Z, BodyIs<ds, k7, Kt.Kt.add(), 1>>) -> St.RuleOk<N, ds, k, Kt.Kt.mul(), 5>:
  match y:
    case Ar.Both{_, b}:
      mul_rule(N, ds, k, k7, ek, e7, b)

def nat_of(-N: Mg.Names, -ds: List<&2, Bk.Def>, -k: Mg.Name, ek: {k == Mg.Names.go(Kt.Kt.names(), 11n) : Mg.Name}, -k1: Mg.Name, e1: {k1 == Mg.Names.go(Kt.Kt.names(), 12n) : Mg.Name}, -k2: Mg.Name, e2: {k2 == Mg.Names.go(Kt.Kt.names(), 13n) : Mg.Name},
  -k3: Mg.Name, e3: {k3 == Mg.Names.go(Kt.Kt.names(), 14n) : Mg.Name}, -Z: Data, y: Ar.Both<Ar.Both<Ar.Both<Z, BodyIs<ds, k1, Kt.Kt.inc(), 0>>, BodyIs<ds, k2, Kt.Kt.step(), 0>>, BodyIs<ds, k3, Kt.Kt.u32(0n), 0>>) -> St.RuleOk<N, ds, k, Kt.Kt.nat(), 6>:
  match y:
    case Ar.Both{Ar.Both{Ar.Both{_, b1}, b2}, b3}:
      nat_rule(N, ds, k, ek, k1, e1, b1, k2, e2, b2, k3, e3, b3)

def wnat_rule(-N: Mg.Names, -ds: List<&2, Bk.Def>, -k: Mg.Name, ek: {k == Mg.Names.go(Kt.Kt.names(), 21n) : Mg.Name}, -k2: Mg.Name, e2: {k2 == Mg.Names.go(Kt.Kt.names(), 13n) : Mg.Name}, b2: BodyIs<ds, k2, Kt.Kt.step(), 0>,
  -k4: Mg.Name, e4: {k4 == Mg.Names.go(Kt.Kt.names(), 20n) : Mg.Name}, b4: BodyIs<ds, k4, Kt.Kt.wzero(), 0>) -> St.RuleOk<N, ds, k, Kt.Kt.wnat(), 7>:
  match b2 b4:
    case BodyIs{n2, T2, o2, _, g2} BodyIs{n4, T4, o4, _, g4}:
      St.RuleOk.wnat{{==}, ek, {==},
        St.Dep.is{n2, T2, o2, (%e2 : {Ev.Book.get(ds, _) == Some{Bk.Def{n2, T2, Kt.Kt.step(), o2}} : Maybe<Bk.Def>}; g2)},
        St.Dep.is{n4, T4, o4, (%e4 : {Ev.Book.get(ds, _) == Some{Bk.Def{n4, T4, Kt.Kt.wzero(), o4}} : Maybe<Bk.Def>}; g4)}}

# what the rule looked at: Word.inc and Word.zero
def wnat_of(-N: Mg.Names, -ds: List<&2, Bk.Def>, -k: Mg.Name, ek: {k == Mg.Names.go(Kt.Kt.names(), 21n) : Mg.Name}, -k2: Mg.Name, e2: {k2 == Mg.Names.go(Kt.Kt.names(), 13n) : Mg.Name},
  -k4: Mg.Name, e4: {k4 == Mg.Names.go(Kt.Kt.names(), 20n) : Mg.Name}, y: Ar.Both<Ar.Both<Unit, BodyIs<ds, k2, Kt.Kt.step(), 0>>, BodyIs<ds, k4, Kt.Kt.wzero(), 0>>) -> St.RuleOk<N, ds, k, Kt.Kt.wnat(), 7>:
  match y:
    case Ar.Both{Ar.Both{_, b2}, b4}:
      wnat_rule(N, ds, k, ek, k2, e2, b2, k4, e4, b4)

# what the rule rests on: Nat.divmod.go
def dm_rule(-N: Mg.Names, -ds: List<&2, Bk.Def>, -k: Mg.Name, ek: {k == Mg.Names.go(Kt.Kt.names(), 24n) : Mg.Name}, -k1: Mg.Name, e1: {k1 == Mg.Names.go(Kt.Kt.names(), 23n) : Mg.Name}, b1: BodyIs<ds, k1, Kt.Kt.divgo(), 0>) -> St.RuleOk<N, ds, k, Kt.Kt.divmod(), 8>:
  match b1:
    case BodyIs{n1, T1, o1, _, g1}:
      St.RuleOk.divmod{{==}, ek, {==}, St.Dep.is{n1, T1, o1, (%e1 : {Ev.Book.get(ds, _) == Some{Bk.Def{n1, T1, Kt.Kt.divgo(), o1}} : Maybe<Bk.Def>}; g1)}}

def dm_of(-N: Mg.Names, -ds: List<&2, Bk.Def>, -k: Mg.Name, ek: {k == Mg.Names.go(Kt.Kt.names(), 24n) : Mg.Name}, -k1: Mg.Name, e1: {k1 == Mg.Names.go(Kt.Kt.names(), 23n) : Mg.Name}, y: Ar.Both<Unit, BodyIs<ds, k1, Kt.Kt.divgo(), 0>>) -> St.RuleOk<N, ds, k, Kt.Kt.divmod(), 8>:
  match y:
    case Ar.Both{_, b1}:
      dm_rule(N, ds, k, ek, k1, e1, b1)

def rules(
  +N: Mg.Names, +no: St.NamesOk<N>, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +dn: Nat, +fa: Facts<N, ds, w, dn>, +t: Ar.Tree<S.Def>, +fd: P.Full(S.Def, dn, t), +de: St.DefsOk(N, ds, w, t, P.Pow(dn)),
  +pl: Ar.All<S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t>, +add: U32, +double: U32, +cmp: U32, +sub: U32, +mul: U32, +nat: U32, +inc: U32, +word: U32, +zero: U32, +wzero: U32, +wnat: U32, +go: U32, +dm: U32,
  p1: Mg.Is<N, w, add, Kt.Kt.add()>, p2: Mg.Is<N, w, double, Kt.Kt.double()>, p3: Mg.Is<N, w, cmp, Kt.Kt.cmp()>, p4: Mg.Is<N, w, sub, Kt.Kt.sub()>, p5: Mg.Is<N, w, mul, Kt.Kt.mul()>,
  p6: Mg.Is<N, w, nat, Kt.Kt.nat()>, p7: Mg.Is<N, w, inc, Kt.Kt.inc()>, +p8: Mg.Is<N, w, word, Kt.Kt.step()>, p9: Mg.Is<N, w, zero, Kt.Kt.u32(0n)>,
  p10: Mg.Is<N, w, wzero, Kt.Kt.wzero()>, p11: Mg.Is<N, w, wnat, Kt.Kt.wnat()>, p12: Mg.Is<N, w, go, Kt.Kt.divgo()>, p13: Mg.Is<N, w, dm, Kt.Kt.divmod()>
) -> Tabled<N, ds, w, dn, Kn.Rules.of(Ar.arr(S.Def, t), Kn.Known{add, double, cmp, sub, mul, nat, inc, word, zero, wzero, wnat, go, dm})>:
  s0 : Stage<N, ds, w, dn, [9n, 10n, 7n, 11n, 13n, 14n, 15n, 12n, 21n, 22n, 24n, 25n], Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 8), Kt.Kt.double(), 2>>> = step(N, ds, w, dn, fa, [9n, 10n, 7n, 11n, 13n, 14n, 15n, 12n, 21n, 22n, 24n, 25n], t, True{}, fd, de, 8n, {==}, {==},
    Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 8, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 9, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 10, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 7, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 11, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 13, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 14, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 15, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 12, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 21, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 22, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 24, pl), Ar.Both{P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, 25, pl), Unit{}}}}}}}}}}}}}},
    double, Kt.Kt.double(), 2, Flags{{==}, {==}, {==}, {==}}, p2, Unit, When.yes{Unit{}}, y => St.RuleOk.double{{==}, named_at(N, no, 8, Mg.Names.go(Kt.Kt.names(), 7n), k0 => more => {==}), {==}})
  s1 : Stage<N, ds, w, dn, [10n, 7n, 11n, 13n, 14n, 15n, 12n, 21n, 22n, 24n, 25n], Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 9), Kt.Kt.cmp(), 3>>> = next(N, ds, w, dn, fa, [10n, 7n, 11n, 13n, 14n, 15n, 12n, 21n, 22n, 24n, 25n], Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 8), Kt.Kt.double(), 2>>, 9n, s0, {==}, {==}, cmp, Kt.Kt.cmp(), 3, Flags{{==}, {==}, {==}, {==}}, p3, St.RuleOk.cmp{{==}, named_at(N, no, 9, Mg.Names.go(Kt.Kt.names(), 8n), k0 => more => {==}), {==}})
  s2 : Stage<N, ds, w, dn, [7n, 11n, 13n, 14n, 15n, 12n, 21n, 22n, 24n, 25n], Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 10), Kt.Kt.sub(), 4>>> = next(N, ds, w, dn, fa, [7n, 11n, 13n, 14n, 15n, 12n, 21n, 22n, 24n, 25n], Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 9), Kt.Kt.cmp(), 3>>, 10n, s1, {==}, {==}, sub, Kt.Kt.sub(), 4, Flags{{==}, {==}, {==}, {==}}, p4, St.RuleOk.sub{{==}, named_at(N, no, 10, Mg.Names.go(Kt.Kt.names(), 9n), k0 => more => {==}), {==}})
  s3 : Stage<N, ds, w, dn, [11n, 13n, 14n, 15n, 12n, 21n, 22n, 24n, 25n], Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4)), True{}, 7, add, 1), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 7), Kt.Kt.add(), 1>>> = next(N, ds, w, dn, fa, [11n, 13n, 14n, 15n, 12n, 21n, 22n, 24n, 25n], Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 10), Kt.Kt.sub(), 4>>, 7n, s2, {==}, {==}, add, Kt.Kt.add(), 1, Flags{{==}, {==}, {==}, {==}}, p1, St.RuleOk.add{{==}, named_at(N, no, 7, Mg.Names.go(Kt.Kt.names(), 6n), k0 => more => {==}), {==}})
  s4 : Stage<N, ds, w, dn, [13n, 14n, 15n, 12n, 21n, 22n, 24n, 25n], Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4)), True{}, 7, add, 1), 11, mul, 5), Ar.Both<Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 7), Kt.Kt.add(), 1>>, BodyIs<ds, Mg.Names.get(N, 11), Kt.Kt.mul(), 5>>> = after(N, ds, w, dn, fa, [13n, 14n, 15n, 12n, 21n, 22n, 24n, 25n], Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4)), True{}, 7, add, 1), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 7), Kt.Kt.add(), 1>>, 11n, s3, {==}, {==}, mul, Kt.Kt.mul(), 5, Flags{{==}, {==}, {==}, {==}}, p5, y => mul_of(N, ds, Mg.Names.get(N, 11), Mg.Names.get(N, 7), named_at(N, no, 11, Mg.Names.go(Kt.Kt.names(), 10n), k0 => more => {==}), named_at(N, no, 7, Mg.Names.go(Kt.Kt.names(), 6n), k0 => more => {==}), Unit, y))
  s5 : Stage<N, ds, w, dn, [14n, 15n, 12n, 21n, 22n, 24n, 25n], Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4)), True{}, 7, add, 1), 11, mul, 5)), True{}, 13, inc, 0), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 13), Kt.Kt.inc(), 0>>> = next(N, ds, w, dn, fa, [14n, 15n, 12n, 21n, 22n, 24n, 25n], Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4)), True{}, 7, add, 1), 11, mul, 5), Ar.Both<Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 7), Kt.Kt.add(), 1>>, BodyIs<ds, Mg.Names.get(N, 11), Kt.Kt.mul(), 5>>, 13n, s4, {==}, {==}, inc, Kt.Kt.inc(), 0, Flags{{==}, {==}, {==}, {==}}, p7, St.RuleOk.none{{==}})
  s6 : Stage<N, ds, w, dn, [15n, 12n, 21n, 22n, 24n, 25n], Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4)), True{}, 7, add, 1), 11, mul, 5)), True{}, 13, inc, 0), 14, word, 0), Ar.Both<Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 13), Kt.Kt.inc(), 0>>, BodyIs<ds, Mg.Names.get(N, 14), Kt.Kt.step(), 0>>> = after(N, ds, w, dn, fa, [15n, 12n, 21n, 22n, 24n, 25n], Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4)), True{}, 7, add, 1), 11, mul, 5)), True{}, 13, inc, 0), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 13), Kt.Kt.inc(), 0>>, 14n, s5, {==}, {==}, word, Kt.Kt.step(), 0, Flags{{==}, {==}, {==}, {==}}, p8, y => St.RuleOk.none{{==}})
  s7 : Stage<N, ds, w, dn, [12n, 21n, 22n, 24n, 25n], Kn.Rule.next(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4)), True{}, 7, add, 1), 11, mul, 5)), True{}, 13, inc, 0), 14, word, 0), 15, zero, 0), Ar.Both<Ar.Both<Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 13), Kt.Kt.inc(), 0>>, BodyIs<ds, Mg.Names.get(N, 14), Kt.Kt.step(), 0>>, BodyIs<ds, Mg.Names.get(N, 15), Kt.Kt.u32(0n), 0>>> = after(N, ds, w, dn, fa, [12n, 21n, 22n, 24n, 25n], Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4)), True{}, 7, add, 1), 11, mul, 5)), True{}, 13, inc, 0), 14, word, 0), Ar.Both<Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 13), Kt.Kt.inc(), 0>>, BodyIs<ds, Mg.Names.get(N, 14), Kt.Kt.step(), 0>>, 15n, s6, {==}, {==}, zero, Kt.Kt.u32(0n), 0, Flags{{==}, {==}, {==}, {==}}, p9, y => St.RuleOk.none{{==}})
  s8 : Stage<N, ds, w, dn, [21n, 22n, 24n, 25n], Kn.Rule.next(Kn.Rule.next(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4)), True{}, 7, add, 1), 11, mul, 5)), True{}, 13, inc, 0), 14, word, 0), 15, zero, 0), 12, nat, 6), Ar.Both<Ar.Both<Ar.Both<Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 13), Kt.Kt.inc(), 0>>, BodyIs<ds, Mg.Names.get(N, 14), Kt.Kt.step(), 0>>, BodyIs<ds, Mg.Names.get(N, 15), Kt.Kt.u32(0n), 0>>, BodyIs<ds, Mg.Names.get(N, 12), Kt.Kt.nat(), 6>>> = after(N, ds, w, dn, fa, [21n, 22n, 24n, 25n], Kn.Rule.next(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4)), True{}, 7, add, 1), 11, mul, 5)), True{}, 13, inc, 0), 14, word, 0), 15, zero, 0), Ar.Both<Ar.Both<Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 13), Kt.Kt.inc(), 0>>, BodyIs<ds, Mg.Names.get(N, 14), Kt.Kt.step(), 0>>, BodyIs<ds, Mg.Names.get(N, 15), Kt.Kt.u32(0n), 0>>, 12n, s7, {==}, {==}, nat, Kt.Kt.nat(), 6, Flags{{==}, {==}, {==}, {==}}, p6, y => nat_of(N, ds, Mg.Names.get(N, 12), named_at(N, no, 12, Mg.Names.go(Kt.Kt.names(), 11n), k0 => more => {==}), Mg.Names.get(N, 13), named_at(N, no, 13, Mg.Names.go(Kt.Kt.names(), 12n), k0 => more => {==}), Mg.Names.get(N, 14), named_at(N, no, 14, Mg.Names.go(Kt.Kt.names(), 13n), k0 => more => {==}), Mg.Names.get(N, 15), named_at(N, no, 15, Mg.Names.go(Kt.Kt.names(), 14n), k0 => more => {==}), Unit, y))
  s9 : Stage<N, ds, w, dn, [21n, 22n, 24n, 25n], Kn.Rule.look(Kn.Rule{Kn.Rule.defs(Kn.Rule.next(Kn.Rule.next(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4)), True{}, 7, add, 1), 11, mul, 5)), True{}, 13, inc, 0), 14, word, 0), 15, zero, 0), 12, nat, 6)), True{}}, 14, word), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 14), Kt.Kt.step(), 0>>> = look(N, ds, w, dn, fa, [21n, 22n, 24n, 25n], Kn.Rule.next(Kn.Rule.next(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4)), True{}, 7, add, 1), 11, mul, 5)), True{}, 13, inc, 0), 14, word, 0), 15, zero, 0), 12, nat, 6), Ar.Both<Ar.Both<Ar.Both<Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 13), Kt.Kt.inc(), 0>>, BodyIs<ds, Mg.Names.get(N, 14), Kt.Kt.step(), 0>>, BodyIs<ds, Mg.Names.get(N, 15), Kt.Kt.u32(0n), 0>>, BodyIs<ds, Mg.Names.get(N, 12), Kt.Kt.nat(), 6>>, s8, 14n, {==}, word, Kt.Kt.step(), p8)
  s10 : Stage<N, ds, w, dn, [22n, 24n, 25n], Kn.Rule.next(Kn.Rule.look(Kn.Rule{Kn.Rule.defs(Kn.Rule.next(Kn.Rule.next(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4)), True{}, 7, add, 1), 11, mul, 5)), True{}, 13, inc, 0), 14, word, 0), 15, zero, 0), 12, nat, 6)), True{}}, 14, word), 21, wzero, 0), Ar.Both<Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 14), Kt.Kt.step(), 0>>, BodyIs<ds, Mg.Names.get(N, 21), Kt.Kt.wzero(), 0>>> = after(N, ds, w, dn, fa, [22n, 24n, 25n], Kn.Rule.look(Kn.Rule{Kn.Rule.defs(Kn.Rule.next(Kn.Rule.next(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4)), True{}, 7, add, 1), 11, mul, 5)), True{}, 13, inc, 0), 14, word, 0), 15, zero, 0), 12, nat, 6)), True{}}, 14, word), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 14), Kt.Kt.step(), 0>>, 21n, s9, {==}, {==}, wzero, Kt.Kt.wzero(), 0, Flags{{==}, {==}, {==}, {==}}, p10, y => St.RuleOk.none{{==}})
  s11 : Stage<N, ds, w, dn, [24n, 25n], Kn.Rule.next(Kn.Rule.next(Kn.Rule.look(Kn.Rule{Kn.Rule.defs(Kn.Rule.next(Kn.Rule.next(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4)), True{}, 7, add, 1), 11, mul, 5)), True{}, 13, inc, 0), 14, word, 0), 15, zero, 0), 12, nat, 6)), True{}}, 14, word), 21, wzero, 0), 22, wnat, 7), Ar.Both<Ar.Both<Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 14), Kt.Kt.step(), 0>>, BodyIs<ds, Mg.Names.get(N, 21), Kt.Kt.wzero(), 0>>, BodyIs<ds, Mg.Names.get(N, 22), Kt.Kt.wnat(), 7>>> = after(N, ds, w, dn, fa, [24n, 25n], Kn.Rule.next(Kn.Rule.look(Kn.Rule{Kn.Rule.defs(Kn.Rule.next(Kn.Rule.next(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4)), True{}, 7, add, 1), 11, mul, 5)), True{}, 13, inc, 0), 14, word, 0), 15, zero, 0), 12, nat, 6)), True{}}, 14, word), 21, wzero, 0), Ar.Both<Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 14), Kt.Kt.step(), 0>>, BodyIs<ds, Mg.Names.get(N, 21), Kt.Kt.wzero(), 0>>, 22n, s10, {==}, {==}, wnat, Kt.Kt.wnat(), 7, Flags{{==}, {==}, {==}, {==}}, p11,
    y => wnat_of(N, ds, Mg.Names.get(N, 22), named_at(N, no, 22, Mg.Names.go(Kt.Kt.names(), 21n), k0 => more => {==}), Mg.Names.get(N, 14), named_at(N, no, 14, Mg.Names.go(Kt.Kt.names(), 13n), k0 => more => {==}),
      Mg.Names.get(N, 21), named_at(N, no, 21, Mg.Names.go(Kt.Kt.names(), 20n), k0 => more => {==}), y))
  s12 : Stage<N, ds, w, dn, [25n], Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.next(Kn.Rule.look(Kn.Rule{Kn.Rule.defs(Kn.Rule.next(Kn.Rule.next(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4)), True{}, 7, add, 1), 11, mul, 5)), True{}, 13, inc, 0), 14, word, 0), 15, zero, 0), 12, nat, 6)), True{}}, 14, word), 21, wzero, 0), 22, wnat, 7)), True{}, 24, go, 0), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 24), Kt.Kt.divgo(), 0>>> = next(N, ds, w, dn, fa, [25n], Kn.Rule.next(Kn.Rule.next(Kn.Rule.look(Kn.Rule{Kn.Rule.defs(Kn.Rule.next(Kn.Rule.next(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4)), True{}, 7, add, 1), 11, mul, 5)), True{}, 13, inc, 0), 14, word, 0), 15, zero, 0), 12, nat, 6)), True{}}, 14, word), 21, wzero, 0), 22, wnat, 7), Ar.Both<Ar.Both<Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 14), Kt.Kt.step(), 0>>, BodyIs<ds, Mg.Names.get(N, 21), Kt.Kt.wzero(), 0>>, BodyIs<ds, Mg.Names.get(N, 22), Kt.Kt.wnat(), 7>>, 24n, s11, {==}, {==}, go, Kt.Kt.divgo(), 0, Flags{{==}, {==}, {==}, {==}}, p12, St.RuleOk.none{{==}})
  s13 : Stage<N, ds, w, dn, Nil{}, Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.next(Kn.Rule.look(Kn.Rule{Kn.Rule.defs(Kn.Rule.next(Kn.Rule.next(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4)), True{}, 7, add, 1), 11, mul, 5)), True{}, 13, inc, 0), 14, word, 0), 15, zero, 0), 12, nat, 6)), True{}}, 14, word), 21, wzero, 0), 22, wnat, 7)), True{}, 24, go, 0), 25, dm, 8), Ar.Both<Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 24), Kt.Kt.divgo(), 0>>, BodyIs<ds, Mg.Names.get(N, 25), Kt.Kt.divmod(), 8>>> = after(N, ds, w, dn, fa, Nil{}, Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.next(Kn.Rule.look(Kn.Rule{Kn.Rule.defs(Kn.Rule.next(Kn.Rule.next(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4)), True{}, 7, add, 1), 11, mul, 5)), True{}, 13, inc, 0), 14, word, 0), 15, zero, 0), 12, nat, 6)), True{}}, 14, word), 21, wzero, 0), 22, wnat, 7)), True{}, 24, go, 0), Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 24), Kt.Kt.divgo(), 0>>, 25n, s12, {==}, {==}, dm, Kt.Kt.divmod(), 8, Flags{{==}, {==}, {==}, {==}}, p13,
    y => dm_of(N, ds, Mg.Names.get(N, 25), named_at(N, no, 25, Mg.Names.go(Kt.Kt.names(), 24n), k0 => more => {==}), Mg.Names.get(N, 24), named_at(N, no, 24, Mg.Names.go(Kt.Kt.names(), 23n), k0 => more => {==}), y))
  last(N, ds, w, dn, Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.next(Kn.Rule.look(Kn.Rule{Kn.Rule.defs(Kn.Rule.next(Kn.Rule.next(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.next(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Kn.Rule.defs(Kn.Rule.of(Ar.arr(S.Def, t), True{}, 8, double, 2)), True{}, 9, cmp, 3)), True{}, 10, sub, 4)), True{}, 7, add, 1), 11, mul, 5)), True{}, 13, inc, 0), 14, word, 0), 15, zero, 0), 12, nat, 6)), True{}}, 14, word), 21, wzero, 0), 22, wnat, 7)), True{}, 24, go, 0), 25, dm, 8), Ar.Both<Ar.Both<Unit, BodyIs<ds, Mg.Names.get(N, 24), Kt.Kt.divgo(), 0>>, BodyIs<ds, Mg.Names.get(N, 25), Kt.Kt.divmod(), 8>>, s13)
