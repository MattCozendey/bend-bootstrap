import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./edit_refs.bend as R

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

def names_step(h: Bool, +ks: R.Names(), +k: R.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -r: Defs(), eh: {Th.Names.has(ks, k) == h : Bool}, ih: {Th.Names.within(Sl.Defs.names(r), ks) == True{} : Bool}) ->
  {Th.Names.within(Sl.Defs.names(D.Defs.keep.if(h, Bk.Def{k, T, v, o}, r)), ks) == True{} : Bool}:
  match h:
    case True{}:
      R.and_both(Th.Names.has(ks, k), Th.Names.within(Sl.Defs.names(r), ks), eh, ih)
    case False{}:
      ih

def keep_names(bs: Defs(), +ks: R.Names()) -> {Th.Names.within(Sl.Defs.names(D.Defs.keep(bs, ks)), ks) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      names_step(Th.Names.has(ks, k), ks, k, T, v, o, D.Defs.keep(rest, ks), {==}, keep_names(rest, ks))
