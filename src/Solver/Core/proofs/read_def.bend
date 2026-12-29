import Base
import ../../../Shared/leaf.bend as Lf
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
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
import ../../../Shared/proofs/half.bend as H
import ../../../Shared/proofs/double.bend as Dou

# A def more
# ==========

# Its place
# ---------

def top_nat(+D: U32, +l: Nat, +fl: {N.fits(32n, l) == True{} : Bool}, +lt: {U32.is_lt(U.U(l), D) == True{} : Bool}) -> {Nat.is_lt(l, U32.to_nat(D)) == True{} : Bool}:
  %T.nat_u(l, fl) : {Nat.is_lt(_, U32.to_nat(D)) == True{} : Bool}
  Q.lt.nat(U.U(l), D, lt)

def top_is(+D: U32, +l: Nat, +fl: {N.fits(32n, l) == True{} : Bool}, +lt: {U32.is_lt(U.U(l), D) == True{} : Bool}) -> {U32.to_nat(U32.sub(D, U.U(l))) == Nat.sub(U32.to_nat(D), l) : Nat}:
  +d = U32.to_nat(D)
  +le = K.lt.weak(l, d, top_nat(D, l, fl, lt))
  %T.u_nat(D) : {U32.to_nat(U32.sub(_, U.U(l))) == Nat.sub(U32.to_nat(D), l) : Nat}
  %Equal.sym(U32, U32.sub(U.U(d), U.U(l)), U.U(Nat.sub(d, l)), U.sub(d, l, le)) : {U32.to_nat(_) == Nat.sub(U32.to_nat(D), l) : Nat}
  T.nat_u(Nat.sub(d, l), N.fits.le(32n, Nat.sub(d, l), d, T.sub_le(d, l), Dou.fits.u32(D)))

def top_sum(+D: U32, +l: Nat, +fl: {N.fits(32n, l) == True{} : Bool}, +lt: {U32.is_lt(U.U(l), D) == True{} : Bool}) -> {Nat.add(l, U32.to_nat(U32.sub(D, U.U(l)))) == U32.to_nat(D) : Nat}:
  %Equal.sym(Nat, U32.to_nat(U32.sub(D, U.U(l))), Nat.sub(U32.to_nat(D), l), top_is(D, l, fl, lt)) : {Nat.add(l, _) == U32.to_nat(D) : Nat}
  K.le.sub(l, U32.to_nat(D), K.lt.weak(l, U32.to_nat(D), top_nat(D, l, fl, lt)))

def top_zero.if(b: Bool, +D: U32, +l: Nat, +fl: {N.fits(32n, l) == True{} : Bool}, +lt: {U32.is_lt(U.U(l), D) == True{} : Bool}, e: {U32.is_zero(U32.sub(D, U.U(l))) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +el : {Nat.add(l, 0n) == U32.to_nat(D) : Nat} = (%U.zero.eq(U32.sub(D, U.U(l)), e) : {Nat.add(l, U32.to_nat(_)) == U32.to_nat(D) : Nat}; top_sum(D, l, fl, lt))
      +e2 = Equal.trans(Nat, l, Nat.add(l, 0n), U32.to_nat(D), Equal.sym(Nat, Nat.add(l, 0n), l, K.add.zero(l)), el)
      Equal.trans(Bool, True{}, Nat.is_eq(l, l), False{}, Equal.sym(Bool, Nat.is_eq(l, l), True{}, K.eq.refl(l)),
        (%Equal.sym(Nat, l, U32.to_nat(D), e2) : {Nat.is_eq(l, _) == False{} : Bool}; K.lt.ne(l, U32.to_nat(D), top_nat(D, l, fl, lt))))

def top_zero(+D: U32, +l: Nat, +fl: {N.fits(32n, l) == True{} : Bool}, +lt: {U32.is_lt(U.U(l), D) == True{} : Bool}) -> {U32.is_zero(U32.sub(D, U.U(l))) == False{} : Bool}:
  top_zero.if(U32.is_zero(U32.sub(D, U.U(l))), D, l, fl, lt, {==})

def top_place(+D: U32, +M: U32, +l: Nat, +fl: {N.fits(32n, l) == True{} : Bool}, +lt: {U32.is_lt(U.U(l), D) == True{} : Bool}, eM: {U32.to_nat(M) == Nat.add(U32.to_nat(D), 1n) : Nat}) -> {Nat.add(U32.to_nat(U32.sub(D, U.U(l))), 1n+l) == U32.to_nat(M) : Nat}:
  +i = U32.to_nat(U32.sub(D, U.U(l)))
  %Equal.sym(Nat, U32.to_nat(M), Nat.add(U32.to_nat(D), 1n), eM) : {Nat.add(i, 1n+l) == _ : Nat}
  %top_sum(D, l, fl, lt) : {Nat.add(i, 1n+l) == Nat.add(_, 1n) : Nat}
  %K.add.comm(1n+l, i) : {_ == Nat.add(Nat.add(l, i), 1n) : Nat}
  K.add.comm(1n, Nat.add(l, i))

# The new def under its own name
# ------------------------------

def flag_rule(o: Bool) -> {U32.shr(Bool.pick(U32, o, 1, 0)) == 0 : U32}:
  match o:
    case True{}:
      {==}
    case False{}:
      {==}

def flag_is(o: Bool) -> {U32.is_eq(U32.and(Bool.pick(U32, o, 1, 0), 1), 1) == o : Bool}:
  match o:
    case True{}:
      {==}
    case False{}:
      {==}

def get_first(b: Bool, -D: Bk.Def, -r: Maybe<Bk.Def>, e: {b == True{} : Bool}) -> {Ev.Book.get.if(b, D, r) == Some{D} : Maybe<Bk.Def>}:
  %Equal.sym(Bool, b, True{}, e) : {Ev.Book.get.if(_, D, r) == Some{D} : Maybe<Bk.Def>}
  {==}

def index_first(b: Bool, -r: Maybe<&2, Nat>, e: {b == True{} : Bool}) -> {Lv.Book.index.if(b, r) == Some{0n} : Maybe<&2, Nat>}:
  %Equal.sym(Bool, b, True{}, e) : {Lv.Book.index.if(_, r) == Some{0n} : Maybe<&2, Nat>}
  {==}

def closed_is(+N: Mg.Names, +no: St.NamesOk<N>, -w: Mg.Rows, +t: U32, +T: Bk.Term, +p: Mg.Is<N, w, t, T>, h: {S.Ref.is_closed(t) == True{} : Bool}, nt: {Mg.Ref.is_new(t) == False{} : Bool}) -> {St.Closed(T) == True{} : Bool}:
  Rn.and_both(Nat.is_eq(Mg.Term.loose(T), 0n), Mg.Term.below(T, 0n),
    (%Equal.sym(Nat, Mg.Term.loose(T), 0n, Si.tight(N, w, t, T, p, h)) : {Nat.is_eq(_, 0n) == True{} : Bool}; {==}), Si.old(N, no, w, t, T, p, nt))

def place_go(+M: U32, +j: Nat, -a: Nat, e0: {j == 0n : Nat}, h: {a == U32.to_nat(M) : Nat}) -> {a == Nat.add(j, St.Whole(M, j)) : Nat}:
  %Equal.sym(Nat, j, 0n, e0) : {a == Nat.add(_, St.Whole(M, _)) : Nat}
  h

def place_first(+M: U32, eW: {M == 16777216 : U32}, +j: Nat, +e0: {j == 0n : Nat}, -ds: List<&2, Bk.Def>, -i: U32, h: {Nat.add(U32.to_nat(i), List.length(&2, Bk.Def, ds)) == U32.to_nat(M) : Nat}) -> St.Placed(ds, i, j):
  %eW : {Nat.add(U32.to_nat(i), List.length(&2, Bk.Def, ds)) == Nat.add(j, St.Whole(_, j)) : Nat}
  place_go(M, j, Nat.add(U32.to_nat(i), List.length(&2, Bk.Def, ds)), e0, h)

def def_new(
  +D: U32, +M: U32, eM: {U32.to_nat(M) == Nat.add(U32.to_nat(D), 1n) : Nat}, eW: {M == 16777216 : U32},
  +N: Mg.Names, +no: St.NamesOk<N>, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +k: U32, +t: U32, +b: U32, +o: Bool, +T: Bk.Term, +v: Bk.Term, hk: {Mg.Names.has(N, k) == True{} : Bool},
  +pt: Mg.Is<N, w, t, T>, +pb: Mg.Is<N, w, b, v>, ct: {S.Ref.is_closed(t) == True{} : Bool}, cb: {S.Ref.is_closed(b) == True{} : Bool},
  +nt: {Mg.Ref.is_new(t) == False{} : Bool}, +nb: {Mg.Ref.is_new(b) == False{} : Bool},
  +ln: {U32.is_lt(U.U(List.length(&2, Bk.Def, ds)), D) == True{} : Bool}, +fl: {N.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool}
) -> St.DefOk<N, Con{Bk.Def{Mg.Names.get(N, k), T, v, o}, ds}, w, k, S.Def{U32.sub(D, U.U(List.length(&2, Bk.Def, ds))), t, b, Bool.pick(U32, o, 1, 0)}>:
  +l = List.length(&2, Bk.Def, ds)
  +n = Mg.Names.get(N, k)
  St.DefOk.some{U32.sub(D, U.U(l)), t, b, Bool.pick(U32, o, 1, 0), {==}, 0n, T, v, o, hk, top_zero(D, l, fl, ln),
    place_first(M, eW, 0n, {==}, Con{Bk.Def{n, T, v, o}, ds}, U32.sub(D, U.U(l)), top_place(D, M, l, fl, ln, eM)),
    {==}, get_first(Sd.Name.is_eq(n, n), Bk.Def{n, T, v, o}, Ev.Book.get(ds, n), Pr.name.refl(n)), index_first(Sd.Name.is_eq(n, n), Lv.Book.index(ds, n), Pr.name.refl(n)),
    pt, pb, closed_is(N, no, w, t, T, pt, ct, nt), closed_is(N, no, w, b, v, pb, cb, nb), nt, nb, flag_is(o), St.RuleOk.none{flag_rule(o)}}

def add_succ(a: Nat, -ds: List<&2, Bk.Def>) -> {Nat.add(a, 1n+List.length(&2, Bk.Def, ds)) == 1n+Nat.add(a, List.length(&2, Bk.Def, ds)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 1n+List.length(&2, Bk.Def, ds)), 1n+Nat.add(p, List.length(&2, Bk.Def, ds)), add_succ(p, ds))

# The others
# ----------

def get_later(b: Bool, -D: Bk.Def, -r: Maybe<Bk.Def>, e: {b == False{} : Bool}) -> {Ev.Book.get.if(b, D, r) == r : Maybe<Bk.Def>}:
  %Equal.sym(Bool, b, False{}, e) : {Ev.Book.get.if(_, D, r) == r : Maybe<Bk.Def>}
  {==}

def index_later(b: Bool, -r: Maybe<&2, Nat>, -j: Nat, e: {b == False{} : Bool}, h: {r == Some{j} : Maybe<&2, Nat>}) -> {Lv.Book.index.if(b, r) == Some{1n+j} : Maybe<&2, Nat>}:
  %Equal.sym(Bool, b, False{}, e) : {Lv.Book.index.if(_, r) == Some{1n+j} : Maybe<&2, Nat>}
  %Equal.sym(Maybe<&2, Nat>, r, Some{j}, h) : {Lv.Book.index.if(False{}, _) == Some{1n+j} : Maybe<&2, Nat>}
  {==}

def apart.if(b: Bool, -N: Mg.Names, no: St.NamesOk<N>, +k: U32, +p: U32, hk: {Mg.Names.has(N, k) == True{} : Bool}, hp: {Mg.Names.has(N, p) == True{} : Bool}, +n: Mg.Name, +n2: Mg.Name, +en: {n == Mg.Names.get(N, k) : Mg.Name}, +en2: {n2 == Mg.Names.get(N, p) : Mg.Name},
  ne: {Nat.is_eq(U32.to_nat(k), U32.to_nat(p)) == False{} : Bool}, e: {Sd.Name.is_eq(n, n2) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, Nat.is_eq(U32.to_nat(k), U32.to_nat(k)), False{}, Equal.sym(Bool, Nat.is_eq(U32.to_nat(k), U32.to_nat(k)), True{}, K.eq.refl(U32.to_nat(k))),
        (%Equal.sym(U32, k, p, Si.differ(N, no, k, p, hk, hp, Equal.trans(Mg.Name, Mg.Names.get(N, k), n, Mg.Names.get(N, p), Equal.sym(Mg.Name, n, Mg.Names.get(N, k), en), Equal.trans(Mg.Name, n, n2, Mg.Names.get(N, p), Pr.name.eq(n, n2, e), en2)))) : {Nat.is_eq(U32.to_nat(k), U32.to_nat(_)) == False{} : Bool}; ne))

def def_old(
  +N: Mg.Names, no: St.NamesOk<N>, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +k: U32, +T0: Bk.Term, +v0: Bk.Term, +o0: Bool, hk0: {Mg.Names.has(N, k) == True{} : Bool},
  +p: U32, -x: S.Def, ne: {Nat.is_eq(U32.to_nat(k), U32.to_nat(p)) == False{} : Bool}, pl0: {Rr.Def.rule(x) == 0 : U32}, o: St.DefOk<N, ds, w, p, x>
) -> St.DefOk<N, Con{Bk.Def{Mg.Names.get(N, k), T0, v0, o0}, ds}, w, p, x>:
  match o:
    case St.DefOk.none{e}:
      St.DefOk.none{e}
    case St.DefOk.out{kc, +hk, no0}:
      +n = Mg.Names.get(N, k)
      +n2 = Mg.Names.get(N, p)
      St.DefOk.out{kc, hk, Equal.trans(Maybe<Bk.Def>, Ev.Book.get.if(Sd.Name.is_eq(n, n2), Bk.Def{n, T0, v0, o0}, Ev.Book.get(ds, n2)), Ev.Book.get(ds, n2), None{},
        get_later(Sd.Name.is_eq(n, n2), Bk.Def{n, T0, v0, o0}, Ev.Book.get(ds, n2), apart.if(Sd.Name.is_eq(n, n2), N, no, k, p, hk0, hk, n, n2, {==}, {==}, ne, {==})), no0)}
    case St.DefOk.shut{sh, +y, +t, +b, +f, +e, +j, +T, +v, +hk, nz, pl, gi, gb, gj, pt, ct, nt, op}:
      +n = Mg.Names.get(N, k)
      +n2 = Mg.Names.get(N, p)
      +ap = apart.if(Sd.Name.is_eq(n, n2), N, no, k, p, hk0, hk, n, n2, {==}, {==}, ne, {==})
      St.DefOk.shut{sh, y, t, b, f, e, 1n+j, T, v, hk, nz,
        (%Equal.sym(Nat, Nat.add(U32.to_nat(y), 1n+List.length(&2, Bk.Def, ds)), 1n+Nat.add(U32.to_nat(y), List.length(&2, Bk.Def, ds)), add_succ(U32.to_nat(y), ds)) : {_ == 1n+Nat.add(j, St.Whole(16777216, j)) : Nat};
         Equal.cong(Nat, Nat, z => 1n+z, Nat.add(U32.to_nat(y), List.length(&2, Bk.Def, ds)), Nat.add(j, St.Whole(16777216, j)), pl)),
        gi, Equal.trans(Maybe<Bk.Def>, Ev.Book.get.if(Sd.Name.is_eq(n, n2), Bk.Def{n, T0, v0, o0}, Ev.Book.get(ds, n2)), Ev.Book.get(ds, n2), Some{Bk.Def{n2, T, v, True{}}}, get_later(Sd.Name.is_eq(n, n2), Bk.Def{n, T0, v0, o0}, Ev.Book.get(ds, n2), ap), gb),
        index_later(Sd.Name.is_eq(n, n2), Lv.Book.index(ds, n2), j, ap, gj), pt, ct, nt, op}
    case St.DefOk.some{+y, +t, +b, +f, +e, +j, +T, +v, +o, +hk, nz, pl, gi, gb, gj, pt, pb, ct, cv, nt, nb, op, ru}:
      +n = Mg.Names.get(N, k)
      +n2 = Mg.Names.get(N, p)
      +ap = apart.if(Sd.Name.is_eq(n, n2), N, no, k, p, hk0, hk, n, n2, {==}, {==}, ne, {==})
      St.DefOk.some{y, t, b, f, e, 1n+j, T, v, o, hk, nz,
        (%Equal.sym(Nat, Nat.add(U32.to_nat(y), 1n+List.length(&2, Bk.Def, ds)), 1n+Nat.add(U32.to_nat(y), List.length(&2, Bk.Def, ds)), add_succ(U32.to_nat(y), ds)) : {_ == 1n+Nat.add(j, St.Whole(16777216, j)) : Nat};
         Equal.cong(Nat, Nat, z => 1n+z, Nat.add(U32.to_nat(y), List.length(&2, Bk.Def, ds)), Nat.add(j, St.Whole(16777216, j)), pl)),
        gi, Equal.trans(Maybe<Bk.Def>, Ev.Book.get.if(Sd.Name.is_eq(n, n2), Bk.Def{n, T0, v0, o0}, Ev.Book.get(ds, n2)), Ev.Book.get(ds, n2), Some{Bk.Def{n2, T, v, o}}, get_later(Sd.Name.is_eq(n, n2), Bk.Def{n, T0, v0, o0}, Ev.Book.get(ds, n2), ap), gb),
        index_later(Sd.Name.is_eq(n, n2), Lv.Book.index(ds, n2), j, ap, gj), pt, pb, ct, cv, nt, nb, op,
        St.RuleOk.none{(%e : {Rr.Def.rule(_) == 0 : U32}; pl0)}}

# The table
# ---------

def Next(+N: Mg.Names, ds: List<&2, Bk.Def>, k: U32, T: Bk.Term, v: Bk.Term, o: Bool) -> List<&2, Bk.Def>:
  Con{Bk.Def{Mg.Names.get(N, k), T, v, o}, ds}

def def_at(
  b: Bool, +N: Mg.Names, no: St.NamesOk<N>, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +t: Lf.Leaf<S.Def>, +dn: Nat, +fd: P.Full(S.Def, dn, t), +hf: {N.fits(32n, P.Pow(dn)) == True{} : Bool},
  +k: U32, +hk: {Nat.is_lt(U32.to_nat(k), P.Pow(dn)) == True{} : Bool}, +T: Bk.Term, +v: Bk.Term, +o: Bool, hn: {Mg.Names.has(N, k) == True{} : Bool}, +x: S.Def, px: St.DefOk<N, Next(N, ds, k, T, v, o), w, k, x>,
  +p: Nat, +hp: {Nat.is_lt(p, P.Pow(dn)) == True{} : Bool}, +eb: {Nat.is_eq(U32.to_nat(k), p) == b : Bool}, pl: {Rr.Def.rule(P.At(S.Def, t, U.U(p))) == 0 : U32}, q: St.DefOk<N, ds, w, U.U(p), P.At(S.Def, t, U.U(p))>
) -> St.DefOk<N, Next(N, ds, k, T, v, o), w, U.U(p), P.At(S.Def, P.With(S.Def, t, k, x), U.U(p))>:
  match b:
    case True{}:
      +e = Equal.trans(U32, k, U.U(U32.to_nat(k)), U.U(p), Equal.sym(U32, U.U(U32.to_nat(k)), k, Gr.back(k)), Equal.cong(Nat, U32, z => U.U(z), U32.to_nat(k), p, K.eq.nat(U32.to_nat(k), p, eb)))
      %e : St.DefOk<N, Next(N, ds, k, T, v, o), w, _, P.At(S.Def, P.With(S.Def, t, k, x), _)>
      %Equal.sym(S.Def, P.At(S.Def, P.With(S.Def, t, k, x), k), x, P.with_same(S.Def, t, k, x)) : St.DefOk<N, Next(N, ds, k, T, v, o), w, k, _>
      px
    case False{}:
      %Equal.sym(S.Def, P.At(S.Def, P.With(S.Def, t, k, x), U.U(p)), P.At(S.Def, t, U.U(p)),
        (%Gr.back(k) : {P.At(S.Def, P.With(S.Def, t, _, x), U.U(p)) == P.At(S.Def, t, U.U(p)) : S.Def}; P.with_other(S.Def, dn, t, U32.to_nat(k), p, x, fd, hf, hk, hp, eb))) : St.DefOk<N, Next(N, ds, k, T, v, o), w, U.U(p), _>
      def_old(N, no, ds, w, k, T, v, o, hn, U.U(p), P.At(S.Def, t, U.U(p)),
        (%Equal.sym(Nat, U32.to_nat(U.U(p)), p, T.nat_u(p, P.fits_below(p, P.Pow(dn), hp, hf))) : {Nat.is_eq(U32.to_nat(k), _) == False{} : Bool}; eb), pl, q)

def defs_next(
  n: Nat, +N: Mg.Names, +no: St.NamesOk<N>, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +t: Lf.Leaf<S.Def>, +dn: Nat, +fd: P.Full(S.Def, dn, t), +hf: {N.fits(32n, P.Pow(dn)) == True{} : Bool},
  +k: U32, +hk: {Nat.is_lt(U32.to_nat(k), P.Pow(dn)) == True{} : Bool}, +T: Bk.Term, +v: Bk.Term, +o: Bool, +hn: {Mg.Names.has(N, k) == True{} : Bool}, +x: S.Def, +px: St.DefOk<N, Next(N, ds, k, T, v, o), w, k, x>,
  +pl: Ar.All<S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t>, +hp: {Nat.is_le(n, P.Pow(dn)) == True{} : Bool}, q: St.DefsOk(N, ds, w, t, n)
) -> St.DefsOk(N, Next(N, ds, k, T, v, o), w, P.With(S.Def, t, k, x), n):
  match n q:
    case 0n _:
      Unit{}
    case 1n++p Ar.Both{a, r}:
      +lt = K.le.lt(p, P.Pow(dn), hp)
      Ar.Both{def_at(Nat.is_eq(U32.to_nat(k), p), N, no, ds, w, t, dn, fd, hf, k, hk, T, v, o, hn, x, px, p, lt, {==}, P.at_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, t, U.U(p), pl), a),
        defs_next(p, N, no, ds, w, t, dn, fd, hf, k, hk, T, v, o, hn, x, px, pl, K.lt.weak(p, P.Pow(dn), lt), r)}

def ok_next(
  +N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +d: Nat, m: St.M, +ok: St.Ok<Rr.Cx(N, ds, d), w, m>, +no: St.NamesOk<N>, +pl: Rr.Plain(m),
  +k: U32, +T: Bk.Term, +v: Bk.Term, +o: Bool, +hn: {Mg.Names.has(N, k) == True{} : Bool}, +x: S.Def, px: St.DefOk<N, Next(N, ds, k, T, v, o), w, k, x>, ex: {Rr.Def.rule(x) == 0 : U32},
  tb: Fz.Table<N, ds, w, St.World.defs(St.M.w(m))>
) -> Ar.Both<St.Ok<Rr.Cx(N, Next(N, ds, k, T, v, o), d), w, Ov.With.def(m, k, x)>, Rr.Plain(Ov.With.def(m, k, x))>:
  match m tb:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}} Fz.Table{+dn1, +fd1, +fn1, +ln1, de1}:
      Ar.Both{Fz.reads(N, ds, N, Next(N, ds, k, T, v, o), w, d, rows, heads, mask, weak, n, g, new, left, left, book, bm, defs, P.With(S.Def, defs, k, x), same, seen, log, logged, turn, mark, wtop, wera, open, ok, u => u,
        no, Fz.room_of(Rr.Cx(N, ds, d), w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, ok),
        dn1, P.with_full(S.Def, dn1, defs, k, x, fd1), fn1, ln1,
        defs_next(P.Pow(dn1), N, no, ds, w, defs, dn1, fd1, T.pow_fits(dn1, fn1), k, K.lt.le.lt(U32.to_nat(k), List.length(&2, Mg.Name, N), P.Pow(dn1), Rn.has_len(N, k, hn), ln1), T, v, o, hn, x, px, pl, K.le.refl(P.Pow(dn1)), de1)),
        P.with_all(S.Def, y => {Rr.Def.rule(y) == 0 : U32}, defs, k, x, pl, ex)}

def after(+D: U32, +M: U32, h: {H.carry(D, 1) == False{} : Bool}, e: {U32.add(D, 1) == M : U32}) -> {U32.to_nat(M) == Nat.add(U32.to_nat(D), 1n) : Nat}:
  T.sum_is(D, 1, M, h, e)

def ok_def.of(
  +D: U32, +M: U32, eM: {U32.to_nat(M) == Nat.add(U32.to_nat(D), 1n) : Nat}, eW: {M == 16777216 : U32},
  +N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +d: Nat, +m: St.M, +ok: St.Ok<Rr.Cx(N, ds, d), w, m>, pl: Rr.Plain(m),
  +k: U32, +t: U32, +b: U32, +o: Bool, +T: Bk.Term, +v: Bk.Term, +hk: {Mg.Names.has(N, k) == True{} : Bool},
  pt: Mg.Is<N, w, t, T>, pb: Mg.Is<N, w, b, v>, ct: {S.Ref.is_closed(t) == True{} : Bool}, cb: {S.Ref.is_closed(b) == True{} : Bool},
  nt: {Mg.Ref.is_new(t) == False{} : Bool}, nb: {Mg.Ref.is_new(b) == False{} : Bool},
  ln: {U32.is_lt(U.U(List.length(&2, Bk.Def, ds)), D) == True{} : Bool}, fl: {N.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool}
) -> Ar.Both<
  St.Ok<Rr.Cx(N, Next(N, ds, k, T, v, o), d), w, Ov.With.def(m, k, S.Def{U32.sub(D, U.U(List.length(&2, Bk.Def, ds))), t, b, Bool.pick(U32, o, 1, 0)})>,
  Rr.Plain(Ov.With.def(m, k, S.Def{U32.sub(D, U.U(List.length(&2, Bk.Def, ds))), t, b, Bool.pick(U32, o, 1, 0)}))>:
  +no : St.NamesOk<N> = Fz.names_ok(Rr.Cx(N, ds, d), w, m, ok)
  ok_next(N, ds, w, d, m, ok, no, pl, k, T, v, o, hk, S.Def{U32.sub(D, U.U(List.length(&2, Bk.Def, ds))), t, b, Bool.pick(U32, o, 1, 0)},
    def_new(D, M, eM, eW, N, no, ds, w, k, t, b, o, T, v, hk, pt, pb, ct, cb, nt, nb, ln, fl),
    flag_rule(o), Fz.table(Rr.Cx(N, ds, d), w, m, ok))

def ok_def(
  +N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +d: Nat, +m: St.M, +ok: St.Ok<Rr.Cx(N, ds, d), w, m>, pl: Rr.Plain(m),
  +k: U32, +t: U32, +b: U32, +o: Bool, +T: Bk.Term, +v: Bk.Term, +hk: {Mg.Names.has(N, k) == True{} : Bool},
  pt: Mg.Is<N, w, t, T>, pb: Mg.Is<N, w, b, v>, ct: {S.Ref.is_closed(t) == True{} : Bool}, cb: {S.Ref.is_closed(b) == True{} : Bool},
  nt: {Mg.Ref.is_new(t) == False{} : Bool}, nb: {Mg.Ref.is_new(b) == False{} : Bool},
  ln: {U32.is_lt(U.U(List.length(&2, Bk.Def, ds)), R.DEFS()) == True{} : Bool}, fl: {N.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool}
) -> Ar.Both<
  St.Ok<Rr.Cx(N, Next(N, ds, k, T, v, o), d), w, Ov.With.def(m, k, S.Def{U32.sub(R.DEFS(), U.U(List.length(&2, Bk.Def, ds))), t, b, Bool.pick(U32, o, 1, 0)})>,
  Rr.Plain(Ov.With.def(m, k, S.Def{U32.sub(R.DEFS(), U.U(List.length(&2, Bk.Def, ds))), t, b, Bool.pick(U32, o, 1, 0)}))>:
  ok_def.of(R.DEFS(), 16777216, after(R.DEFS(), 16777216, {==}, {==}), {==}, N, ds, w, d, m, ok, pl, k, t, b, o, T, v, hk, pt, pb, ct, cb, nt, nb, ln, fl)
