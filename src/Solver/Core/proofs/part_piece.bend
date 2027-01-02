import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./edit_refs.bend as R
import ../../../Shared/proofs/split.bend as By

# The proof of Law.Piece
# ======================

# A book that the core accepts, whole
# -----------------------------------

def Defs() -> Data:
  List<&2, Bk.Def>

def three(-a: Bool, -b: Bool, -c: Bool, x: Sp.And<{a == True{} : Bool}, {b == True{} : Bool}>, ec: {c == True{} : Bool}) -> {Bool.and(Bool.and(a, b), c) == True{} : Bool}:
  match x:
    case Sp.And{ea, eb}:
      R.and_both(Bool.and(a, b), c, R.and_both(a, b, ea, eb), ec)

def keep_names(bs: Defs(), +ks: R.Names()) -> {Th.Names.within(Sl.Defs.names(D.Defs.keep(bs, ks)), ks) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      By.bool.of(Th.Names.has(ks, k), h => {Th.Names.within(Sl.Defs.names(D.Defs.keep.if(h, Bk.Def{k, T, v, o}, D.Defs.keep(rest, ks))), ks) == True{} : Bool}, eh => R.and_both(Th.Names.has(ks, k), Th.Names.within(Sl.Defs.names(D.Defs.keep(rest, ks)), ks), eh, keep_names(rest, ks)), eh => keep_names(rest, ks))
