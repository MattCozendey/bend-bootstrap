import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/live.bend as Lv
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ../read.bend as R
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./top_nums.bend as T

import ./top_over.bend as Ov

import ./read_rel.bend as Rr
import ./read_freeze.bend as Fz
import ../../../Compiler/Prims/proofs/kit.bend as Pr
import ./store_is.bend as Si
import ../../../Shared/proofs/double.bend as Dou
import ../../../Shared/proofs/split.bend as By
import ./carry.bend as Ca
import ./store_keep.bend as Sto
import ../../../Shared/proofs/u32.bend as U3
import ../../../Shared/proofs/arith.bend as A1
import ./store_labels.bend as Sstore_

# A def more
# ==========

# Its place
# ---------

def top_nat(+D: U32, +l: Nat, +fl: K.Yes(N.fits(32n, l)), +lt: K.Yes(U32.is_lt(U.U(l), D))) -> K.Yes(Nat.is_lt(l, U32.to_nat(D))):
  %T.nat_u(l, fl) : K.Yes(Nat.is_lt(_, U32.to_nat(D)))
  Q.lt.nat(U.U(l), D, lt)

def top_sum(+D: U32, +l: Nat, +fl: K.Yes(N.fits(32n, l)), +lt: K.Yes(U32.is_lt(U.U(l), D))) -> {Nat.add(l, U32.to_nat(U32.sub(D, U.U(l)))) == U32.to_nat(D) : Nat}:
  -t1 = Nat.sub(U32.to_nat(D), l)
  %Equal.sym(Nat, U32.to_nat(U32.sub(D, U.U(l))), t1, (+d = U32.to_nat(D); +le = K.lt.weak(l, d, top_nat(D, l, fl, lt)); %U3.back(D) : {U32.to_nat(U32.sub(_, U.U(l))) == t1 : Nat}; %Equal.sym(U32, U32.sub(U.U(d), U.U(l)), U.U(Nat.sub(d, l)), U.sub(d, l, le)) : {U32.to_nat(_) == t1 : Nat}; T.nat_u(Nat.sub(d, l), N.fits.le(32n, Nat.sub(d, l), d, A1.sub.le(d, l), Dou.fits.u32(D))))) : {Nat.add(l, _) == U32.to_nat(D) : Nat}
  K.le.sub(l, U32.to_nat(D), K.lt.weak(l, U32.to_nat(D), top_nat(D, l, fl, lt)))

# The new def under its own name
# ------------------------------

def flag_rule(o: Bool) -> {U32.shr(Bool.pick(U32, o, 1, 0)) == 0 : U32}:
  match o:
    case True{}:
      {==}
    case False{}:
      {==}

def closed_is(+N: Mg.Names, +no: St.NamesOk<N>, -w: Mg.Rows, +t: U32, +T: Bk.Term, +p: Mg.Is<N, w, t, T>, h: K.Yes(S.Ref.is_closed(t)), nt: K.No(Mg.Ref.is_new(t))) -> K.Yes(St.Closed(T)):
  K.and.i(Nat.is_eq(Mg.Term.loose(T), 0n), Mg.Term.below(T, 0n),
    (%Equal.sym(Nat, Mg.Term.loose(T), 0n, Si.tight(N, w, t, T, p, h)) : K.Yes(Nat.is_eq(_, 0n)); {==}), Si.old(N, no, w, t, T, p, nt))

def add_succ(a: Nat, -ds: List<&2, Bk.Def>) -> {Nat.add(a, 1n+List.length(&2, Bk.Def, ds)) == 1n+Nat.add(a, List.length(&2, Bk.Def, ds)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      %add_succ(p, ds) : {1n+Nat.add(p, 1n+List.length(&2, Bk.Def, ds)) == 1n+_ : Nat}
      {==}

# The others
# ----------

def get_later(b: Bool, -D: Bk.Def, -r: Maybe<Bk.Def>, e: K.No(b)) -> {Ev.Book.get.if(b, D, r) == r : Maybe<Bk.Def>}:
  %Equal.sym(Bool, b, False{}, e) : {Ev.Book.get.if(_, D, r) == r : Maybe<Bk.Def>}
  {==}

def index_later(b: Bool, -r: Maybe<&2, Nat>, -j: Nat, e: K.No(b), h: {r == Some{j} : Maybe<&2, Nat>}) -> {Lv.Book.index.if(b, r) == Some{1n+j} : Maybe<&2, Nat>}:
  %Equal.sym(Bool, b, False{}, e) : {Lv.Book.index.if(_, r) == Some{1n+j} : Maybe<&2, Nat>}
  %Equal.sym(Maybe<&2, Nat>, r, Some{j}, h) : {Lv.Book.index.if(False{}, _) == Some{1n+j} : Maybe<&2, Nat>}
  {==}

def apart.if(b: Bool, -N: Mg.Names, no: St.NamesOk<N>, +k: U32, +p: U32, hk: K.Yes(Mg.Names.has(N, k)), hp: K.Yes(Mg.Names.has(N, p)), +n: Mg.Name, +n2: Mg.Name, +en: {n == Mg.Names.get(N, k) : Mg.Name}, +en2: {n2 == Mg.Names.get(N, p) : Mg.Name},
  ne: K.No(Nat.is_eq(U32.to_nat(k), U32.to_nat(p))), e: {Sd.Name.is_eq(n, n2) == b : Bool}) -> K.No(b):
  match b:
    case False{}:
      {==}
    case True{}:
      %K.eq.refl(U32.to_nat(k)) : {_ == False{} : Bool}
      (%Equal.sym(U32, k, p, Si.differ(N, no, k, p, hk, hp, (%en : {_ == Mg.Names.get(N, p) : Mg.Name}; %en2 : {n == _ : Mg.Name}; Pr.name.eq(n, n2, e)))) : K.No(Nat.is_eq(U32.to_nat(k), U32.to_nat(_))); ne)

def def_old(
  +N: Mg.Names, no: St.NamesOk<N>, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +k: U32, +T0: Bk.Term, +v0: Bk.Term, +o0: Bool, hk0: K.Yes(Mg.Names.has(N, k)),
  +p: U32, -x: S.Def, ne: K.No(Nat.is_eq(U32.to_nat(k), U32.to_nat(p))), pl0: {Rr.Def.rule(x) == 0 : U32}, o: St.DefOk<N, ds, w, p, x>
) -> St.DefOk<N, Con{Bk.Def{Mg.Names.get(N, k), T0, v0, o0}, ds}, w, p, x>:
  match o:
    case St.DefOk.none{_}:
      o
    case St.DefOk.out{kc, +hk, no0}:
      +n = Mg.Names.get(N, k)
      +n2 = Mg.Names.get(N, p)
      St.DefOk.out{kc, hk, (%no0 : {Ev.Book.get.if(Sd.Name.is_eq(n, n2), Bk.Def{n, T0, v0, o0}, Ev.Book.get(ds, n2)) == _ : Maybe<Bk.Def>}; get_later(Sd.Name.is_eq(n, n2), Bk.Def{n, T0, v0, o0}, Ev.Book.get(ds, n2), apart.if(Sd.Name.is_eq(n, n2), N, no, k, p, hk0, hk, n, n2, {==}, {==}, ne, {==})))}
    case St.DefOk.shut{sh, +y, +t, +b, +f, +e, +j, +T, +v, +hk, nz, pl, gi, gb, gj, pt, ct, nt, op}:
      -t2 = List.length(&2, Bk.Def, ds)
      +n = Mg.Names.get(N, k)
      +n2 = Mg.Names.get(N, p)
      +t1 = Sd.Name.is_eq(n, n2)
      +ap = apart.if(t1, N, no, k, p, hk0, hk, n, n2, {==}, {==}, ne, {==})
      St.DefOk.shut{sh, y, t, b, f, e, 1n+j, T, v, hk, nz,
        (%Equal.sym(Nat, Nat.add(U32.to_nat(y), 1n+t2), 1n+Nat.add(U32.to_nat(y), t2), add_succ(U32.to_nat(y), ds)) : {_ == 1n+Nat.add(j, St.Whole(16777216, j)) : Nat};
         (%pl : {1n+Nat.add(U32.to_nat(y), t2) == 1n+_ : Nat}; {==})),
        gi, (%gb : {Ev.Book.get.if(t1, Bk.Def{n, T0, v0, o0}, Ev.Book.get(ds, n2)) == _ : Maybe<Bk.Def>}; get_later(t1, Bk.Def{n, T0, v0, o0}, Ev.Book.get(ds, n2), ap)),
        index_later(t1, Lv.Book.index(ds, n2), j, ap, gj), pt, ct, nt, op}
    case St.DefOk.some{+y, +t, +b, +f, +e, +j, +T, +v, +o, +hk, nz, pl, gi, gb, gj, pt, pb, ct, cv, nt, nb, op, _}:
      -t4 = List.length(&2, Bk.Def, ds)
      +n = Mg.Names.get(N, k)
      +n2 = Mg.Names.get(N, p)
      +t3 = Sd.Name.is_eq(n, n2)
      +ap = apart.if(t3, N, no, k, p, hk0, hk, n, n2, {==}, {==}, ne, {==})
      St.DefOk.some{y, t, b, f, e, 1n+j, T, v, o, hk, nz,
        (%Equal.sym(Nat, Nat.add(U32.to_nat(y), 1n+t4), 1n+Nat.add(U32.to_nat(y), t4), add_succ(U32.to_nat(y), ds)) : {_ == 1n+Nat.add(j, St.Whole(16777216, j)) : Nat};
         (%pl : {1n+Nat.add(U32.to_nat(y), t4) == 1n+_ : Nat}; {==})),
        gi, (%gb : {Ev.Book.get.if(t3, Bk.Def{n, T0, v0, o0}, Ev.Book.get(ds, n2)) == _ : Maybe<Bk.Def>}; get_later(t3, Bk.Def{n, T0, v0, o0}, Ev.Book.get(ds, n2), ap)),
        index_later(t3, Lv.Book.index(ds, n2), j, ap, gj), pt, pb, ct, cv, nt, nb, op,
        St.RuleOk.none{(%e : {Rr.Def.rule(_) == 0 : U32}; pl0)}}

# The table
# ---------

def Next(+N: Mg.Names, ds: List<&2, Bk.Def>, k: U32, T: Bk.Term, v: Bk.Term, o: Bool) -> List<&2, Bk.Def>:
  Con{Bk.Def{Mg.Names.get(N, k), T, v, o}, ds}

def defs_next(
  n: Nat, +N: Mg.Names, +no: St.NamesOk<N>, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +t: Ar.Tree<S.Def>, +dn: Nat, +fd: P.Full(S.Def, dn, t), +hf: K.Yes(N.fits(32n, P.Pow(dn))),
  +k: U32, +hk: K.Yes(Nat.is_lt(U32.to_nat(k), P.Pow(dn))), +T: Bk.Term, +v: Bk.Term, +o: Bool, +hn: K.Yes(Mg.Names.has(N, k)), +x: S.Def, +px: St.DefOk<N, Next(N, ds, k, T, v, o), w, k, x>,
  +pl: Ar.All<S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t>, +hp: K.Yes(Nat.is_le(n, P.Pow(dn))), q: St.DefsOk(N, ds, w, t, n)
) -> St.DefsOk(N, Next(N, ds, k, T, v, o), w, P.With(S.Def, t, k, x), n):
  match n q:
    case 0n _:
      Unit{}
    case 1n++p Ar.Both{a, r}:
      -t2 = P.With(S.Def, t, k, x)
      -t1 = Next(N, ds, k, T, v, o)
      +lt = K.le.lt(p, P.Pow(dn), hp)
      Ar.Both{By.bool.of(Nat.is_eq(U32.to_nat(k), p), b => St.DefOk<N, t1, w, U.U(p), P.At(S.Def, t2, U.U(p))>, +eb => (+e = Equal.trans(U32, k, U.U(U32.to_nat(k)), U.U(p), Equal.sym(U32, U.U(U32.to_nat(k)), k, U3.back(k)), (%K.eq.nat(U32.to_nat(k), p, eb) : {U.U(U32.to_nat(k)) == U.U(_) : U32}; {==})); %e : St.DefOk<N, t1, w, _, P.At(S.Def, t2, _)>; %Equal.sym(S.Def, P.At(S.Def, t2, k), x, P.with_same(S.Def, t, k, x)) : St.DefOk<N, t1, w, k, _>; px), +eb => (%Equal.sym(S.Def, P.At(S.Def, t2, U.U(p)), P.At(S.Def, t, U.U(p)), (%U3.back(k) : {P.At(S.Def, P.With(S.Def, t, _, x), U.U(p)) == P.At(S.Def, t, U.U(p)) : S.Def}; P.with_other(S.Def, dn, t, U32.to_nat(k), p, x, fd, hf, hk, lt, eb))) : St.DefOk<N, t1, w, U.U(p), _>; def_old(N, no, ds, w, k, T, v, o, hn, U.U(p), P.At(S.Def, t, U.U(p)), (%Equal.sym(Nat, U32.to_nat(U.U(p)), p, T.nat_u(p, P.fits_below(p, P.Pow(dn), lt, hf))) : K.No(Nat.is_eq(U32.to_nat(k), _)); eb), P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, U.U(p), pl), a))),
        defs_next(p, N, no, ds, w, t, dn, fd, hf, k, hk, T, v, o, hn, x, px, pl, K.lt.weak(p, P.Pow(dn), lt), r)}

def ok_next(
  +N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +d: Nat, m: St.M, +ok: St.Ok<Rr.Cx(N, ds, d), w, m>, +no: St.NamesOk<N>, +pl: Rr.Plain(m),
  +k: U32, +T: Bk.Term, +v: Bk.Term, +o: Bool, +hn: K.Yes(Mg.Names.has(N, k)), +x: S.Def, px: St.DefOk<N, Next(N, ds, k, T, v, o), w, k, x>, ex: {Rr.Def.rule(x) == 0 : U32},
  tb: Fz.Table<N, ds, w, St.World.defs(St.M.w(m))>
) -> Ar.Both<St.Ok<Rr.Cx(N, Next(N, ds, k, T, v, o), d), w, Ov.With.def(m, k, x)>, Rr.Plain(Ov.With.def(m, k, x))>:
  match m tb:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}} Fz.Table{+dn1, +fd1, +fn1, +ln1, de1}:
      Ar.Both{Fz.reads(N, ds, N, Next(N, ds, k, T, v, o), w, d, rows, heads, mask, weak, n, g, new, left, left, book, bm, defs, P.With(S.Def, defs, k, x), same, seen, log, logged, turn, mark, wtop, wera, open, ok, u => u,
        no, Fz.room_of(Rr.Cx(N, ds, d), w, m, ok),
        dn1, P.with_full(S.Def, dn1, defs, k, x, fd1), fn1, ln1,
        defs_next(P.Pow(dn1), N, no, ds, w, defs, dn1, fd1, Sto.pow_fits(dn1, fn1), k, K.lt.le.lt(U32.to_nat(k), List.length(&2, Mg.Name, N), P.Pow(dn1), Ca.has_len(N, k, hn), ln1), T, v, o, hn, x, px, pl, K.le.refl(P.Pow(dn1)), de1)),
        P.with_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, defs, k, x, pl, ex)}

def ok_def.of(
  +D: U32, +M: U32, eM: {U32.to_nat(M) == Nat.add(U32.to_nat(D), 1n) : Nat}, eW: {M == 16777216 : U32},
  +N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +d: Nat, +m: St.M, +ok: St.Ok<Rr.Cx(N, ds, d), w, m>, pl: Rr.Plain(m),
  +k: U32, +t: U32, +b: U32, +o: Bool, +T: Bk.Term, +v: Bk.Term, +hk: K.Yes(Mg.Names.has(N, k)),
  +pt: Mg.Is<N, w, t, T>, +pb: Mg.Is<N, w, b, v>, ct: K.Yes(S.Ref.is_closed(t)), cb: K.Yes(S.Ref.is_closed(b)),
  +nt: K.No(Mg.Ref.is_new(t)), +nb: K.No(Mg.Ref.is_new(b)),
  +ln: K.Yes(U32.is_lt(U.U(List.length(&2, Bk.Def, ds)), D)), +fl: K.Yes(N.fits(32n, List.length(&2, Bk.Def, ds)))
) -> Ar.Both<
  St.Ok<Rr.Cx(N, Next(N, ds, k, T, v, o), d), w, Ov.With.def(m, k, S.Def{U32.sub(D, U.U(List.length(&2, Bk.Def, ds))), t, b, Bool.pick(U32, o, 1, 0)})>,
  Rr.Plain(Ov.With.def(m, k, S.Def{U32.sub(D, U.U(List.length(&2, Bk.Def, ds))), t, b, Bool.pick(U32, o, 1, 0)}))>:
  +no : St.NamesOk<N> = Sstore_.names_ok(Rr.Cx(N, ds, d), w, m, ok)
  ok_next(N, ds, w, d, m, ok, no, pl, k, T, v, o, hk, S.Def{U32.sub(D, U.U(List.length(&2, Bk.Def, ds))), t, b, Bool.pick(U32, o, 1, 0)},
    (+l = List.length(&2, Bk.Def, ds); +n = Mg.Names.get(N, k); St.DefOk.some{U32.sub(D, U.U(l)), t, b, Bool.pick(U32, o, 1, 0), {==}, 0n, T, v, o, hk, By.bool.of(U32.is_zero(U32.sub(D, U.U(l))), b2 => K.No(b2), e => (+el : {Nat.add(l, 0n) == U32.to_nat(D) : Nat} = (%Q.eq.of(U32.sub(D, U.U(l)), 0, e) : {Nat.add(l, U32.to_nat(_)) == U32.to_nat(D) : Nat}; top_sum(D, l, fl, ln)); +e2 = Equal.trans(Nat, l, Nat.add(l, 0n), U32.to_nat(D), Equal.sym(Nat, Nat.add(l, 0n), l, K.add.zero(l)), el); Equal.trans(Bool, True{}, Nat.is_eq(l, l), False{}, Equal.sym(Bool, Nat.is_eq(l, l), True{}, K.eq.refl(l)), (%Equal.sym(Nat, l, U32.to_nat(D), e2) : K.No(Nat.is_eq(l, _)); K.lt.ne(l, U32.to_nat(D), top_nat(D, l, fl, ln))))), e => {==}), (%eW : {Nat.add(U32.to_nat(U32.sub(D, U.U(l))), List.length(&2, Bk.Def, Con{Bk.Def{n, T, v, o}, ds})) == Nat.add(0n, St.Whole(_, 0n)) : Nat}; %Equal.sym(Nat, 0n, 0n, {==}) : {Nat.add(U32.to_nat(U32.sub(D, U.U(l))), List.length(&2, Bk.Def, Con{Bk.Def{n, T, v, o}, ds})) == Nat.add(_, St.Whole(M, _)) : Nat}; (+i = U32.to_nat(U32.sub(D, U.U(l))); %Equal.sym(Nat, U32.to_nat(M), Nat.add(U32.to_nat(D), 1n), eM) : {Nat.add(i, 1n+l) == _ : Nat}; %top_sum(D, l, fl, ln) : {Nat.add(i, 1n+l) == Nat.add(_, 1n) : Nat}; %K.add.comm(1n+l, i) : {_ == Nat.add(Nat.add(l, i), 1n) : Nat}; K.add.comm(1n, Nat.add(l, i)))), {==}, (%Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Pr.name.refl(n)) : {Ev.Book.get.if(_, Bk.Def{n, T, v, o}, Ev.Book.get(ds, n)) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}; {==}), (%Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Pr.name.refl(n)) : {Lv.Book.index.if(_, Lv.Book.index(ds, n)) == Some{0n} : Maybe<&2, Nat>}; {==}), pt, pb, closed_is(N, no, w, t, T, pt, ct, nt), closed_is(N, no, w, b, v, pb, cb, nb), nt, nb, By.bool(o, o2 => {U32.is_eq(U32.and(Bool.pick(U32, o2, 1, 0), 1), 1) == o2 : Bool}, {==}, {==}), St.RuleOk.none{flag_rule(o)}}),
    flag_rule(o), Fz.table(Rr.Cx(N, ds, d), w, m, ok))

def ok_def(
  +N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +d: Nat, +m: St.M, +ok: St.Ok<Rr.Cx(N, ds, d), w, m>, pl: Rr.Plain(m),
  +k: U32, +t: U32, +b: U32, +o: Bool, +T: Bk.Term, +v: Bk.Term, +hk: K.Yes(Mg.Names.has(N, k)),
  pt: Mg.Is<N, w, t, T>, pb: Mg.Is<N, w, b, v>, ct: K.Yes(S.Ref.is_closed(t)), cb: K.Yes(S.Ref.is_closed(b)),
  nt: K.No(Mg.Ref.is_new(t)), nb: K.No(Mg.Ref.is_new(b)),
  ln: K.Yes(U32.is_lt(U.U(List.length(&2, Bk.Def, ds)), R.DEFS())), fl: K.Yes(N.fits(32n, List.length(&2, Bk.Def, ds)))
) -> Ar.Both<
  St.Ok<Rr.Cx(N, Next(N, ds, k, T, v, o), d), w, Ov.With.def(m, k, S.Def{U32.sub(R.DEFS(), U.U(List.length(&2, Bk.Def, ds))), t, b, Bool.pick(U32, o, 1, 0)})>,
  Rr.Plain(Ov.With.def(m, k, S.Def{U32.sub(R.DEFS(), U.U(List.length(&2, Bk.Def, ds))), t, b, Bool.pick(U32, o, 1, 0)}))>:
  ok_def.of(R.DEFS(), 16777216, T.sum_is(R.DEFS(), 1, 16777216, {==}, {==}), {==}, N, ds, w, d, m, ok, pl, k, t, b, o, T, v, hk, pt, pb, ct, cb, nt, nb, ln, fl)
