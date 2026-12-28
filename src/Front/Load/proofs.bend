import Base
import ../Text/impl.bend as X
import ./impl.bend as L
import ./reach.bend as R
import ./spec.bend as S

# What a session keeps: the proofs of its laws
# ============================================

def Scans() -> Data:
  Maybe<&2, List<&2, R.Scan>>

def Is.none(m: Scans()) -> Type:
  match m:
    case None{}:
      Unit
    case Some{_}:
      Empty

# The walk of the index
# ---------------------

# a parse for the scans of a walk x of the files f is what Load.reach.of gives for it
def keep.same(+f: L.Files, +roots: List<&2, X.Bytes>, -ss: List<&2, R.Scan>, x: L.Res, e: {L.Scans.of(x) == Some{ss} : Scans()})
  -> {L.Load.first(f, L.Ix.keep{R.Reach.of(ss, L.Files.all(f), roots)}) == L.Load.reach.of(x, f, roots) : L.Res}:
  match x:
    case L.Res.ok{L.Load{_, _, _, _, _, L.Ix.collect{fs}}}:
      %e : {L.Load.first(f, L.Ix.keep{R.Reach.of(Maybe.default(&2, List<&2, R.Scan>, _, Nil{}), L.Files.all(f), roots)}) == L.Load.first(f, L.Ix.keep{R.Reach.of(List.reverse(&2, R.Scan, fs), L.Files.all(f), roots)}) : L.Res}
      {==}
    case L.Res.ok{L.Load{_, _, _, _, _, L.Ix.none{}}}:
      Empty.absurd({L.Load.first(f, L.Ix.keep{R.Reach.of(ss, L.Files.all(f), roots)}) == L.Load.reach.of(x, f, roots) : L.Res}, (%e : Is.none(_); Unit{} : Empty))
    case L.Res.ok{L.Load{_, _, _, _, _, L.Ix.keep{_}}}:
      Empty.absurd({L.Load.first(f, L.Ix.keep{R.Reach.of(ss, L.Files.all(f), roots)}) == L.Load.reach.of(x, f, roots) : L.Res}, (%e : Is.none(_); Unit{} : Empty))
    case L.Res.bad{_, _, _}:
      Empty.absurd({L.Load.first(f, L.Ix.keep{R.Reach.of(ss, L.Files.all(f), roots)}) == L.Load.reach.of(x, f, roots) : L.Res}, (%e : Is.none(_); Unit{} : Empty))

# what a request gives from the scans m of the files f
def ask.with(+f: L.Files, +roots: List<&2, X.Bytes>, m: Scans(), +e: {L.Files.scans(f) == m : Scans()})
  -> {L.Asked.r(L.Ask.with(m, f, roots)) == L.Fresh(f, roots) : L.Res} & S.Kept.Good(L.Asked.k(L.Ask.with(m, f, roots))):
  match m:
    case Some{ss}:
      (keep.same(f, roots, ss, L.Load.first(f, L.Ix.collect{Nil{}}), e), e)
    case None{}:
      ({==}, Unit{})

# The laws
# --------

def S.kept_asks_as_fresh(k, roots, g):
  match k:
    case L.Kept{+f, Some{+ss}}:
      ask.with(f, roots, Some{ss}, g)
    case L.Kept{+f, None{}}:
      ask.with(f, roots, L.Files.scans(f), {==})

def S.an_edit_is_good(k, path, bs):
  match k:
    case L.Kept{_, _}:
      Unit{}
