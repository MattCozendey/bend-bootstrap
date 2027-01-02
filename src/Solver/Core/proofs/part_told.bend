import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../store.bend as S
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ../../../Theory/proofs/free.bend as Fr



import ./known_terms.bend as Kt

import ./part_cut.bend as Pc
import ../../../Theory/proofs/part_fill.bend as Pf
import ../../../Shared/proofs/split.bend as By
import ./carry.bend as Ca

# The answer of a check, in the part
# ==================================

# The state of the part
# ---------------------

def Cut(c: St.Ctx, +ks: Pc.Ks()) -> St.Ctx:
  match c:
    case St.Ctx{_, N, ds, w0, d}:
      St.Ctx{True{}, Pc.Cuts(N, ks), Pf.filled(ds, ks), w0, d}

def solid_fill(ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +k0: Mg.Name, +T0: Bk.Term, +v0: Bk.Term, +o0: Bool, +h3: K.Yes(Mg.Name.below(k0, 0n)), +h4: K.Yes(Mg.Term.below(v0, 0n)), +h: K.Yes(Fr.Book.solid(ds)))
  -> K.Yes(Fr.Book.solid(Pf.fill(ds, ks, Bk.Def{k0, T0, v0, o0}))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +t3 = Mg.Term.below(v, 0n)
      -t1 = Fr.Book.solid(Pf.fill(rest, ks, Bk.Def{k0, T0, v0, o0}))
      +h2 = K.and.r(Mg.Name.below(k, 0n), Fr.and.solid(v, rest), h)
      +t2 = solid_fill(rest, ks, k0, T0, v0, o0, h3, h4, K.and.r(t3, Fr.Book.solid(rest), h2))
      By.bool(Th.Names.has(ks, k), h5 => K.Yes(Fr.Book.solid(Con{Pf.put(h5, Bk.Def{k, T, v, o}, Bk.Def{k0, T0, v0, o0}), Pf.fill(rest, ks, Bk.Def{k0, T0, v0, o0})})), K.and.i(Mg.Name.below(k, 0n), Bool.and(t3, t1), K.and.l(Mg.Name.below(k, 0n), Fr.and.solid(v, rest), h), K.and.i(t3, t1, K.and.l(t3, Fr.Book.solid(rest), h2), t2)), K.and.i(Mg.Name.below(k0, 0n), Bool.and(Mg.Term.below(v0, 0n), t1), h3, K.and.i(Mg.Term.below(v0, 0n), t1, h4, t2)))

def solid_filled(ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +h: K.Yes(Fr.Book.solid(ds))) -> K.Yes(Fr.Book.solid(Pf.filled(ds, ks))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +t2 = Mg.Term.below(v, 0n)
      -t1 = Pf.fill(rest, ks, Bk.Def{k, T, v, o})
      +h1 = K.and.l(Mg.Name.below(k, 0n), Fr.and.solid(v, rest), h)
      +h2 = K.and.r(Mg.Name.below(k, 0n), Fr.and.solid(v, rest), h)
      +hv = K.and.l(t2, Fr.Book.solid(rest), h2)
      +hr = K.and.r(t2, Fr.Book.solid(rest), h2)
      By.bool(Th.Names.has(ks, k), h3 => K.Yes(Fr.Book.solid(Pf.filled.if(h3, Con{Bk.Def{k, T, v, o}, t1}, Pf.filled(rest, ks)))), K.and.i(Mg.Name.below(k, 0n), Bool.and(t2, Fr.Book.solid(t1)), h1, K.and.i(t2, Fr.Book.solid(t1), hv, solid_fill(rest, ks, k, T, v, o, h1, hv, hr))), solid_filled(rest, ks, hr))

def has_6(-N: Mg.Names, no: St.NamesOk<N>) -> K.Yes(Mg.Names.has(N, 6)):
  match no:
    case St.NamesOk{k0, more, eq, _, _}:
      %Equal.sym(Mg.Names, N, Con{k0, Kt.append.of2(more)}, eq) : K.Yes(Mg.Names.has(_, 6))
      {==}

def base_cut(+x: St.Ctx, +ks: Pc.Ks(), +no: St.NamesOk<St.Ctx.N(x)>, b: Sl.Base<x>) -> Sl.Base<Cut(x, ks)>:
  match x b:
    case St.Ctx{_, +N, +ds, +w0, _} Sl.Base{so, t1, t2, qs, ze}:
      -t3 = Pc.Cuts(N, ks)
      +sp = Pc.split(N, no)
      Sl.Base{solid_filled(ds, ks, so), Pc.is_cut(N, no, ks, w0, S.T1(), Bk.Term.Typ{Bk.Term.Lab{Ev.Quan.name(Bk.Quan.Q1{})}}, t1, {==}), Pc.is_cut(N, no, ks, w0, S.T2(), Bk.Term.Typ{Bk.Term.Lab{Ev.Quan.name(Bk.Quan.Q2{})}}, t2, {==}),
        Pc.is_cut(N, no, ks, w0, S.QS(), Bk.Term.Enu{Th.Names.quans()}, qs, {==}),
        (%Equal.sym(Mg.Name, Mg.Names.get(t3, 6), Mg.Names.get(N, 6), Pc.get_cut(N, sp, ks, 6, has_6(N, no))) :
            Mg.Is<t3, w0, S.ZERO(), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Lab{Mg.Names.get(t3, 4)}}>;
         %Equal.sym(Mg.Name, Mg.Names.get(t3, 4), Mg.Names.get(N, 4), Pc.get_cut(N, sp, ks, 4, Ca.has_4(N, no))) :
            Mg.Is<t3, w0, S.ZERO(), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mg.Names.get(N, 6)}, Bk.Term.Lab{_}}>;
         Pc.is_cut(N, no, ks, w0, S.ZERO(), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mg.Names.get(N, 6)}, Bk.Term.Lab{Mg.Names.get(N, 4)}}, ze, {==}))}

# The begin of the check
# ----------------------

def Left(s: S.St) -> U32:
  match s:
    case S.St{_, x, _}:
      x

# A check that said 1 had steps
# -----------------------------

def left_st(m: St.M) -> {Left(St.st(m)) == St.M.left(m) : U32}:
  match m:
    case St.M{_, _, _, _, _, _, _, _, _}:
      {==}

# The same check, in the part
# ---------------------------

def cut_checks(x: St.Ctx, -ks: Pc.Ks()) -> Su.Checks(Cut(x, ks)):
  match x:
    case St.Ctx{_, N, _, _, _}:
      {==}
