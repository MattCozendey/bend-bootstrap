import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/num.bend as Nu
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ../read.bend as R
import ../known.bend as Kn
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ../../../Theory/proofs/free.bend as Fr

import ./top_over.bend as Ov

import ./read_rel.bend as Rr
import ./top_shut.bend as Sh
import ./read_freeze.bend as Fz
import ./read_named.bend as Rn
import ./read_def.bend as Rd
import ./read_end.bend as Re
import ./read_begin.bend as Rb
import ../../../Shared/proofs/kit.bend as K
import ./store_labels.bend as Sto
import ../../../Shared/proofs/split.bend as Spl
import ../../../Shared/proofs/numop.bend as Num
import ./top_nums.bend as Top
import ../../../Shared/shared.bend as Sha
import ../../../Compiler/Prims/proofs/kit.bend as Kit
import ../../../Eval/impl.bend as Imp
import ../../../Theory/live.bend as Liv

# What the store keeps while the book is read
# ===========================================

# more steps, for more of the book

# A name more
# -----------

def Named(+N: Mg.Names, k: Mg.Name) -> Mg.Names:
  Rn.Named(N, k)

# the names of the numbers from 1 on
def Rest(N: Mg.Names) -> Mg.Names:
  Rn.Rest(N)

def is_named(-N: Mg.Names, +no: St.NamesOk<N>, -k: Mg.Name, -w: Mg.Rows, +t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>) -> Mg.Is<Named(N, k), w, t, T>:
  Rn.is_named(N, no, k, w, t, T, p)

# A def more, before the others
# -----------------------------

# T and v are its type and its body, and o its flag
def ok_def(
  +N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +d: Nat, +m: St.M, +ok: St.Ok<Rr.Cx(N, ds, d), w, m>, pl: Rr.Plain(m),
  +k: U32, +t: U32, +b: U32, +o: Bool, +T: Bk.Term, +v: Bk.Term, +hk: K.Yes(Mg.Names.has(N, k)),
  pt: Mg.Is<N, w, t, T>, pb: Mg.Is<N, w, b, v>, ct: K.Yes(S.Ref.is_closed(t)), cb: K.Yes(S.Ref.is_closed(b)),
  nt: K.No(Mg.Ref.is_new(t)), nb: K.No(Mg.Ref.is_new(b)),
  ln: K.Yes(U32.is_lt(U.U(List.length(&2, Bk.Def, ds)), R.DEFS())), fl: K.Yes(Nu.fits(32n, List.length(&2, Bk.Def, ds)))
) -> Ar.Both<
  St.Ok<Rr.Cx(N, Con{Bk.Def{Mg.Names.get(N, k), T, v, o}, ds}, d), w, Ov.With.def(m, k, S.Def{U32.sub(R.DEFS(), U.U(List.length(&2, Bk.Def, ds))), t, b, Bool.pick(U32, o, 1, 0)})>,
  Rr.Plain(Ov.With.def(m, k, S.Def{U32.sub(R.DEFS(), U.U(List.length(&2, Bk.Def, ds))), t, b, Bool.pick(U32, o, 1, 0)}))>:
  Rd.ok_def(N, ds, w, d, m, ok, pl, k, t, b, o, T, v, hk, pt, pb, ct, cb, nt, nb, ln, fl)
def fill(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +d: Nat, +m: St.M, +ok: St.Ok<Rr.Cx(N, ds, d), w, m>) ->
  St.Ok<Rr.Cx(N, ds, d), w, Sh.M.fill(m, U.U(P.Pow(d)))>:
  Fz.fill_at(N, ds, w, d, m, ok, Fz.listed(Rr.Cx(N, ds, d), w, m, ok))

# The end and the beginning
# -------------------------

