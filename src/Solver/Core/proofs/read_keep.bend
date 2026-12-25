import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as Nu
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
import ./top_shut.bend as Sh
import ./read_freeze.bend as Fz
import ./read_named.bend as Rn
import ./read_def.bend as Rd
import ./read_end.bend as Re
import ./read_begin.bend as Rb

# What the store keeps while the book is read
# ===========================================

# more steps, for more of the book
def fill(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +d: Nat, +m: St.M, +ok: St.Ok<Rr.Cx(N, ds, d), w, m>) ->
  St.Ok<Rr.Cx(N, ds, d), w, Sh.M.fill(m, U.U(P.Pow(d)))>:
  Fz.fill(N, ds, w, d, m, ok)

# A name more
# -----------

def Named(+N: Mg.Names, k: Mg.Name) -> Mg.Names:
  Rn.Named(N, k)

# the names of the numbers from 1 on
def Rest(N: Mg.Names) -> Mg.Names:
  Rn.Rest(N)

def is_named(-N: Mg.Names, +no: St.NamesOk<N>, -k: Mg.Name, -w: Mg.Rows, +t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>) -> Mg.Is<Named(N, k), w, t, T>:
  Rn.is_named(N, no, k, w, t, T, p)

def labs_named(-N: Mg.Names, +no: St.NamesOk<N>, -k: Mg.Name, -w: Mg.Rows, -t: U32, -ks: List<&2, Mg.Name>, p: Mg.Labs<N, w, t, ks>) -> Mg.Labs<Named(N, k), w, t, ks>:
  Rn.labs_named(N, Rn.names_of(N, no), k, w, t, ks, p)

def ok_named(
  +N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +d: Nat, +m: St.M, +ok: St.Ok<Rr.Cx(N, ds, d), w, m>, +k: Mg.Name,
  nk: {Th.Names.has(Rest(N), k) == False{} : Bool}, so: {Mg.Name.below(k, 0n) == True{} : Bool},
  +dn: Nat, fd: P.Full(S.Def, dn, St.World.defs(St.M.w(m))), ln: {Nat.is_lt(List.length(&2, Mg.Name, N), P.Pow(dn)) == True{} : Bool}
) -> St.Ok<Rr.Cx(Named(N, k), ds, d), w, m>:
  Rn.ok_named(N, ds, w, d, m, ok, k, nk, so, dn, fd, ln)

# A def more, before the others
# -----------------------------

# T and v are its type and its body, and o its flag
def ok_def(
  +N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +d: Nat, +m: St.M, +ok: St.Ok<Rr.Cx(N, ds, d), w, m>, pl: Rr.Plain(m),
  +k: U32, +t: U32, +b: U32, +o: Bool, +T: Bk.Term, +v: Bk.Term, +hk: {Mg.Names.has(N, k) == True{} : Bool},
  pt: Mg.Is<N, w, t, T>, pb: Mg.Is<N, w, b, v>, ct: {S.Ref.is_closed(t) == True{} : Bool}, cb: {S.Ref.is_closed(b) == True{} : Bool},
  nt: {Mg.Ref.is_new(t) == False{} : Bool}, nb: {Mg.Ref.is_new(b) == False{} : Bool},
  ln: {U32.is_lt(U.U(List.length(&2, Bk.Def, ds)), R.DEFS()) == True{} : Bool}, fl: {Nu.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool}
) -> Ar.Both<
  St.Ok<Rr.Cx(N, Con{Bk.Def{Mg.Names.get(N, k), T, v, o}, ds}, d), w, Ov.With.def(m, k, S.Def{U32.sub(R.DEFS(), U.U(List.length(&2, Bk.Def, ds))), t, b, Bool.pick(U32, o, 1, 0)})>,
  Rr.Plain(Ov.With.def(m, k, S.Def{U32.sub(R.DEFS(), U.U(List.length(&2, Bk.Def, ds))), t, b, Bool.pick(U32, o, 1, 0)}))>:
  Rd.ok_def(N, ds, w, d, m, ok, pl, k, t, b, o, T, v, hk, pt, pb, ct, cb, nt, nb, ln, fl)

# The end and the beginning
# -------------------------

def freeze(
  +N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +d: Nat, +m: St.M, +ok: St.Ok<Rr.Cx(N, ds, d), w, m>, pl: Rr.Plain(m),
  +known: Kn.Known, kn: Rr.KnownOk<N, w, known>, fi: Rr.Firsts<N, w>, so: Fr.Solid(ds)
) -> Rr.Frozen<N, ds, w, d, C.St.freeze(C.St.known(St.st(m), known))>:
  Re.freeze(N, ds, w, d, m, ok, pl, known, kn, fi, so)

def begin(
  +rows: Nat, +book: Nat, +names: Nat, +hr: {Nat.is_le(rows, 24n) == True{} : Bool}, hb: {Nat.is_le(book, 24n) == True{} : Bool}, hs: {Nat.is_eq(book, 12n) == False{} : Bool},
  hn: {Nat.is_le(names, 24n) == True{} : Bool}, +h4: {Nat.is_le(5n, names) == True{} : Bool}
) -> Rr.Begun<rows, names, C.St.first(C.St.new(rows, book, names, U32.sub(U32.shln(1, rows), 1)))>:
  Rb.begin(rows, book, names, hr, hb, hs, hn, h4)
