import Base
import ../Text/impl.bend as X
import ./impl.bend as L
import ./spec.bend as S

# What a session keeps: the proofs of its laws
# ============================================

def Scans() -> Data:
  Maybe<&2, List<&2, L.Step>>

def Is.none(m: Scans()) -> Type:
  match m:
    case None{}:
      Unit
    case Some{_}:
      Empty

# The walk of the index
# ---------------------

# a parse for the steps of a walk x of the files f is what Load.reach.of gives for it
def keep.same(+f: L.Files, +roots: List<&2, X.Bytes>, -ss: List<&2, L.Step>, x: L.Res, e: {L.Scans.of(x) == Some{ss} : Scans()})
  -> {L.Load.keep(f, ss, roots) == L.Load.reach.of(x, f, roots) : L.Res}:
  match x:
    case L.Res.ok{L.Load{_, _, _, _, _, L.Ix.collect{fs, _}}}:
      %e : {L.Load.keep(f, Maybe.default(&2, List<&2, L.Step>, _, Nil{}), roots) == L.Load.keep(f, List.reverse(&2, L.Step, fs), roots) : L.Res}
      {==}
    case L.Res.ok{L.Load{_, _, _, _, _, L.Ix.none{}}}:
      Empty.absurd({L.Load.keep(f, ss, roots) == L.Load.reach.of(x, f, roots) : L.Res}, (%e : Is.none(_); Unit{} : Empty))
    case L.Res.bad{_, _, _}:
      Empty.absurd({L.Load.keep(f, ss, roots) == L.Load.reach.of(x, f, roots) : L.Res}, (%e : Is.none(_); Unit{} : Empty))
