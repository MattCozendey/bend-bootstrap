import Base
import ../../../Book/impl.bend as Bk
import ../../spec.bend as D
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ../../../Shared/proofs/bools.bend as Bo
import ./ctx.bend as Ctx

# A closed part of a book that the core accepts
# =============================================

# when the core answered 1 for each def of the book ds, and the defs of the names ks name only defs of ks, these defs
# are a good book of their own
def Law.Part() -> Type:
  @+ds: Ctx.Defs() -> @+ks: Ctx.Names() -> L.Founds(ds, List.length(&2, Bk.Def, ds)) ->
    Bo.True(Sl.Defs.within(D.Defs.keep(ds, ks), ks)) -> D.Defs.Good(D.Defs.keep(ds, ks), 0n, D.Defs.keep(ds, ks))

# the same when the core answered 1 for the defs of the names ks, whatever it said of the others
def Law.Piece() -> Type:
  @+ds: Ctx.Defs() -> @+ks: Ctx.Names() -> Sp.Founds.in(ds, ks, 0n, ds) ->
    Bo.True(Sl.Defs.within(D.Defs.keep(ds, ks), ks)) -> D.Defs.Good(D.Defs.keep(ds, ks), 0n, D.Defs.keep(ds, ks))
