import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../store.bend as S
import ../eval.bend as E
import ../conv.bend as Cv
import ../check.bend as Ch
import ../live.bend as L
import ./meaning.bend as Mg
import ./known_terms.bend as K
import ./array.bend as Ar
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./eval.bend as El
import ./conv.bend as Cl

# The law of the check
# ====================

def check(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, hc: Su.Checks(c), ba: Sl.Base<c>, +t: U32, +y: U32, +T: Bk.Term, +Y: Bk.Term,
  pt: St.Is(c, w, t, T), py: St.Is(c, w, y, Y), ct: {St.Closed(T) == True{} : Bool}, cy: {St.Closed(Y) == True{} : Bool}
) -> St.Said<c, w, m, Ch.Check(St.st(m), t, y), TD.TypedD<St.Ctx.ds(c), Nil{}, T, Y>>:
  {==}
