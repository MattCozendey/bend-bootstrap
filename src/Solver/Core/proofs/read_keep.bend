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
import ../../../Shared/proofs/bools.bend as Bo
import ./ctx.bend as Ctx
import ../../../Shared/proofs/nums.bend as Nms

# What the store keeps while the book is read
# ===========================================

# more steps, for more of the book
def fill(-N: Mg.Names, -ds: Ctx.Defs(), -w: Mg.Rows, +d: Nat, +m: St.M, +ok: St.Ok<Rr.Cx(N, ds, d), w, m>) ->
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
  +N: Mg.Names, -ds: Ctx.Defs(), -w: Mg.Rows, +d: Nat, +m: St.M, +ok: St.Ok<Rr.Cx(N, ds, d), w, m>, +k: Mg.Name,
  nk: Bo.False(Th.Names.has(Rest(N), k)), so: Bo.True(Mg.Name.below(k, 0n)),
  +dn: Nat, fd: P.Full(S.Def, dn, St.World.defs(St.M.w(m))), ln: Bo.True(Nat.is_lt(List.length(&2, Mg.Name, N), P.Pow(dn)))
) -> St.Ok<Rr.Cx(Named(N, k), ds, d), w, m>:
  Rn.ok_named(N, ds, w, d, m, ok, k, nk, so, dn, fd, ln)

# A def more, before the others
# -----------------------------

# T and v are its type and its body, and o its flag
def ok_def(
  +N: Mg.Names, +ds: Ctx.Defs(), -w: Mg.Rows, +d: Nat, +m: St.M, +ok: St.Ok<Rr.Cx(N, ds, d), w, m>, pl: Rr.Plain(m),
  +k: U32, +t: U32, +b: U32, +o: Bool, +T: Bk.Term, +v: Bk.Term, +hk: Bo.True(Mg.Names.has(N, k)),
  pt: Mg.Is<N, w, t, T>, pb: Mg.Is<N, w, b, v>, ct: Bo.True(S.Ref.is_closed(t)), cb: Bo.True(S.Ref.is_closed(b)),
  nt: Bo.False(Mg.Ref.is_new(t)), nb: Bo.False(Mg.Ref.is_new(b)),
  ln: Bo.True(U32.is_lt(U.U(List.length(&2, Bk.Def, ds)), R.DEFS())), fl: Bo.True(Nu.fits(Nms.n32(), List.length(&2, Bk.Def, ds)))
) -> Ar.Both<
  St.Ok<Rr.Cx(N, Con{Bk.Def{Mg.Names.get(N, k), T, v, o}, ds}, d), w, Ov.With.def(m, k, S.Def{U32.sub(R.DEFS(), U.U(List.length(&2, Bk.Def, ds))), t, b, Bool.pick(U32, o, 1, 0)})>,
  Rr.Plain(Ov.With.def(m, k, S.Def{U32.sub(R.DEFS(), U.U(List.length(&2, Bk.Def, ds))), t, b, Bool.pick(U32, o, 1, 0)}))>:
  Rd.ok_def(N, ds, w, d, m, ok, pl, k, t, b, o, T, v, hk, pt, pb, ct, cb, nt, nb, ln, fl)

# The end and the beginning
# -------------------------

def freeze(
  +N: Mg.Names, +ds: Ctx.Defs(), -w: Mg.Rows, +d: Nat, +m: St.M, +ok: St.Ok<Rr.Cx(N, ds, d), w, m>, pl: Rr.Plain(m),
  +known: Kn.Known, kn: Rr.KnownOk<N, w, known>, fi: Rr.Firsts<N, w>, so: Fr.Solid(ds)
) -> Rr.Frozen<N, ds, w, d, C.St.freeze(C.St.known(St.st(m), known))>:
  Re.freeze(N, ds, w, d, m, ok, pl, known, kn, fi, so)

def begin(
  +rows: Nat, +book: Nat, +names: Nat, +hr: Bo.True(Nat.is_le(rows, Nms.n24())), hb: Bo.True(Nat.is_le(book, Nms.n24())), hs: Bo.False(Nat.is_eq(book, 12n)),
  hn: Bo.True(Nat.is_le(names, Nms.n24())), +h4: Bo.True(Nat.is_le(5n, names))
) -> Rr.Begun<rows, names, C.St.first(C.St.new(rows, book, names, U32.sub(U32.shln(1, rows), 1)))>:
  Rb.begin(rows, book, names, hr, hb, hs, hn, h4)
