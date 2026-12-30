import Base
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./edit_refs.bend as R
import ./ctx.bend as Ctx

# The proof of Law.Piece
# ======================

# A book that the core accepts, whole
# -----------------------------------

def three(-a: Bool, -b: Bool, -c: Bool, x: Sp.And<Bo.True(a), Bo.True(b)>, ec: Bo.True(c)) -> Bo.True(Bool.and(Bool.and(a, b), c)):
  match x:
    case Sp.And{ea, eb}:
      Bo.and.i(Bool.and(a, b), c, Bo.and.i(a, b, ea, eb), ec)

def names_step(h: Bool, +ks: R.Names(), +k: R.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -r: Ctx.Defs(), eh: {Th.Names.has(ks, k) == h : Bool}, ih: Bo.True(Th.Names.within(Sl.Defs.names(r), ks))) ->
  Bo.True(Th.Names.within(Sl.Defs.names(D.Defs.keep.if(h, Bk.Def{k, T, v, o}, r)), ks)):
  match h:
    case True{}:
      Bo.and.i(Th.Names.has(ks, k), Th.Names.within(Sl.Defs.names(r), ks), eh, ih)
    case False{}:
      ih

def keep_names(bs: Ctx.Defs(), +ks: R.Names()) -> Bo.True(Th.Names.within(Sl.Defs.names(D.Defs.keep(bs, ks)), ks)):
  match bs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      names_step(Th.Names.has(ks, k), ks, k, T, v, o, D.Defs.keep(rest, ks), {==}, keep_names(rest, ks))
