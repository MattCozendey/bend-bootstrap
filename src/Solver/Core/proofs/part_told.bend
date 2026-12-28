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
import ../solver_laws.bend as Lw
import ./part_cut.bend as Pc
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Theory/proofs/part_fill.bend as Pf
import ./part_run.bend as Rc
import ../../../Theory/proofs/part_typed.bend as Pt

# The answer of a check, in the part
# ==================================

# The state of the part
# ---------------------

def Cut(c: St.Ctx, +ks: Pc.Ks()) -> St.Ctx:
  match c:
    case St.Ctx{_, N, ds, w0, d}:
      St.Ctx{True{}, Pc.Cuts(N, ks), Pf.filled(ds, ks), w0, d}

def solid_put(h: Bool, +k: Mg.Name, +T: Bk.Term, +v: Bk.Term, +o: Bool, +k0: Mg.Name, +T0: Bk.Term, +v0: Bk.Term, +o0: Bool, +r: List<&2, Bk.Def>, h1: {Mg.Name.below(k, 0n) == True{} : Bool}, h2: {Mg.Term.below(v, 0n) == True{} : Bool},
  h3: {Mg.Name.below(k0, 0n) == True{} : Bool}, h4: {Mg.Term.below(v0, 0n) == True{} : Bool}, hr: {Fr.Book.solid(r) == True{} : Bool}) -> {Fr.Book.solid(Con{Pf.put(h, Bk.Def{k, T, v, o}, Bk.Def{k0, T0, v0, o0}), r}) == True{} : Bool}:
  match h:
    case True{}:
      K.and.i(Mg.Name.below(k, 0n), Bool.and(Mg.Term.below(v, 0n), Fr.Book.solid(r)), h1, K.and.i(Mg.Term.below(v, 0n), Fr.Book.solid(r), h2, hr))
    case False{}:
      K.and.i(Mg.Name.below(k0, 0n), Bool.and(Mg.Term.below(v0, 0n), Fr.Book.solid(r)), h3, K.and.i(Mg.Term.below(v0, 0n), Fr.Book.solid(r), h4, hr))

def solid_fill(ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +k0: Mg.Name, +T0: Bk.Term, +v0: Bk.Term, +o0: Bool, +h3: {Mg.Name.below(k0, 0n) == True{} : Bool}, +h4: {Mg.Term.below(v0, 0n) == True{} : Bool}, +h: {Fr.Book.solid(ds) == True{} : Bool})
  -> {Fr.Book.solid(Pf.fill(ds, ks, Bk.Def{k0, T0, v0, o0})) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +h2 = K.and.r(Mg.Name.below(k, 0n), Bool.and(Mg.Term.below(v, 0n), Fr.Book.solid(rest)), h)
      solid_put(Th.Names.has(ks, k), k, T, v, o, k0, T0, v0, o0, Pf.fill(rest, ks, Bk.Def{k0, T0, v0, o0}), K.and.l(Mg.Name.below(k, 0n), Bool.and(Mg.Term.below(v, 0n), Fr.Book.solid(rest)), h), K.and.l(Mg.Term.below(v, 0n), Fr.Book.solid(rest), h2),
        h3, h4, solid_fill(rest, ks, k0, T0, v0, o0, h3, h4, K.and.r(Mg.Term.below(v, 0n), Fr.Book.solid(rest), h2)))

def solid_if(h: Bool, +k: Mg.Name, +T: Bk.Term, +v: Bk.Term, +o: Bool, +a: List<&2, Bk.Def>, -b: List<&2, Bk.Def>, h1: {Mg.Name.below(k, 0n) == True{} : Bool}, h2: {Mg.Term.below(v, 0n) == True{} : Bool}, ha: {Fr.Book.solid(a) == True{} : Bool},
  hb: {Fr.Book.solid(b) == True{} : Bool}) -> {Fr.Book.solid(Pf.filled.if(h, Con{Bk.Def{k, T, v, o}, a}, b)) == True{} : Bool}:
  match h:
    case True{}:
      K.and.i(Mg.Name.below(k, 0n), Bool.and(Mg.Term.below(v, 0n), Fr.Book.solid(a)), h1, K.and.i(Mg.Term.below(v, 0n), Fr.Book.solid(a), h2, ha))
    case False{}:
      hb

def solid_filled(ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +h: {Fr.Book.solid(ds) == True{} : Bool}) -> {Fr.Book.solid(Pf.filled(ds, ks)) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +h1 = K.and.l(Mg.Name.below(k, 0n), Bool.and(Mg.Term.below(v, 0n), Fr.Book.solid(rest)), h)
      +h2 = K.and.r(Mg.Name.below(k, 0n), Bool.and(Mg.Term.below(v, 0n), Fr.Book.solid(rest)), h)
      +hv = K.and.l(Mg.Term.below(v, 0n), Fr.Book.solid(rest), h2)
      +hr = K.and.r(Mg.Term.below(v, 0n), Fr.Book.solid(rest), h2)
      solid_if(Th.Names.has(ks, k), k, T, v, o, Pf.fill(rest, ks, Bk.Def{k, T, v, o}), Pf.filled(rest, ks), h1, hv, solid_fill(rest, ks, k, T, v, o, h1, hv, hr), solid_filled(rest, ks, hr))

def has_6(-N: Mg.Names, no: St.NamesOk<N>) -> {Mg.Names.has(N, 6) == True{} : Bool}:
  match no:
    case St.NamesOk{k0, more, eq, df, so}:
      %Equal.sym(Mg.Names, N, Con{k0, List.append(&2, Mg.Name, Kt.Kt.names(), more)}, eq) : {Mg.Names.has(_, 6) == True{} : Bool}
      {==}

def base_cut(+x: St.Ctx, +ks: Pc.Ks(), +no: St.NamesOk<St.Ctx.N(x)>, b: Sl.Base<x>) -> Sl.Base<Cut(x, ks)>:
  match x b:
    case St.Ctx{c, +N, +ds, +w0, d} Sl.Base{so, t1, t2, qs, ze}:
      +sp = Pc.split(N, no)
      Sl.Base{solid_filled(ds, ks, so), Pc.is_cut(N, no, ks, w0, S.T1(), Bk.Term.Typ{Bk.Term.Lab{Ev.Quan.name(Bk.Quan.Q1{})}}, t1, {==}), Pc.is_cut(N, no, ks, w0, S.T2(), Bk.Term.Typ{Bk.Term.Lab{Ev.Quan.name(Bk.Quan.Q2{})}}, t2, {==}),
        Pc.is_cut(N, no, ks, w0, S.QS(), Bk.Term.Enu{Th.Names.quans()}, qs, {==}),
        (%Equal.sym(Mg.Name, Mg.Names.get(Pc.Cuts(N, ks), 6), Mg.Names.get(N, 6), Pc.get_cut(N, sp, ks, 6, has_6(N, no))) :
            Mg.Is<Pc.Cuts(N, ks), w0, S.ZERO(), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Lab{Mg.Names.get(Pc.Cuts(N, ks), 4)}}>;
         %Equal.sym(Mg.Name, Mg.Names.get(Pc.Cuts(N, ks), 4), Mg.Names.get(N, 4), Pc.get_cut(N, sp, ks, 4, Rn.has_4(N, no))) :
            Mg.Is<Pc.Cuts(N, ks), w0, S.ZERO(), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mg.Names.get(N, 6)}, Bk.Term.Lab{_}}>;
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
    case St.M{rows, heads, mask, weak, n, g, new, left, w}:
      {==}

def snd(-A: Data, -B: Data, h: Ar.Both<A, B>) -> B:
  match h:
    case Ar.Both{_, b}:
      b

# The same check, in the part
# ---------------------------

def cut_def(+x: St.Ctx, +ks: Pc.Ks(), +hw: Rc.Closed.in(St.Ctx.ds(x), ks), +no: St.NamesOk<St.Ctx.N(x)>, +uc: St.Uncut(St.Ctx.N(x)), +k: U32, -y: S.Def, o: St.DefOk<St.Ctx.N(x), St.Ctx.ds(x), St.Ctx.w0(x), k, y>)
  -> St.DefOk<St.Ctx.N(Cut(x, ks)), St.Ctx.ds(Cut(x, ks)), St.Ctx.w0(Cut(x, ks)), k, y>:
  match x:
    case St.Ctx{c, +N, +ds, +w0, d}:
      Rc.def_cut(N, no, uc, Pc.split(N, no), ds, ks, hw, w0, k, y, o)

def cut_meant(+x: St.Ctx, +ks: Pc.Ks(), +no: St.NamesOk<St.Ctx.N(x)>, +uc: St.Uncut(St.Ctx.N(x)), +k: U32, -y: S.Def, +self: U32, o: St.DefOk<St.Ctx.N(x), St.Ctx.ds(x), St.Ctx.w0(x), k, y>, a: Rc.Asked<St.Ctx.ds(x), ks, self>)
  -> I.Meant<St.Ctx.N(Cut(x, ks)), k, y, self>:
  match x:
    case St.Ctx{c, +N, +ds, +w0, d}:
      Rc.meant(N, uc, Pc.split(N, no), ds, ks, w0, k, y, self, o, a)

def cut_checks(x: St.Ctx, -ks: Pc.Ks()) -> Su.Checks(Cut(x, ks)):
  match x:
    case St.Ctx{c, N, ds, w0, d}:
      {==}

def names_ok(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> St.NamesOk<St.Ctx.N(c)>:
  match ok:
    case St.Ok{no, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      no

