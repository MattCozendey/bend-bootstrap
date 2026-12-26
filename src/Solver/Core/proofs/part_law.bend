import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../spec.bend as D
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp

# A closed part of a book that the core accepts
# =============================================

# when the core answered 1 for each def of the book ds, and the defs of the names ks name only defs of ks, these defs
# are a good book of their own
def Law.Part() -> Type:
  @+ds: List<&2, Bk.Def> -> @+ks: List<&2, List<&2, Word(8n)>> -> L.Founds(ds, List.length(&2, Bk.Def, ds)) ->
    {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool} -> D.Defs.Good(D.Defs.keep(ds, ks), 0n, D.Defs.keep(ds, ks))

# the same when the core answered 1 for the defs of the names ks, whatever it said of the others
def Law.Piece() -> Type:
  @+ds: List<&2, Bk.Def> -> @+ks: List<&2, List<&2, Word(8n)>> -> Sp.Founds.in(ds, ks, 0n, ds) ->
    {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool} -> D.Defs.Good(D.Defs.keep(ds, ks), 0n, D.Defs.keep(ds, ks))
