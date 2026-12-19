import Base
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../impl.bend as C
import ./State/proof.bend as StateProof
import ./Vector/lowering.bend as VectorLowering
import ./Vector/match_proof.bend as VectorRecognition
import ./Index/proof.bend as IndexProof
import ./Slots/proof.bend as SlotsProof
import ./Names/proof.bend as NamesProof
import ./Binding/proof.bend as BindingProof
import ./Dense/proof.bend as DenseProof
import ./Packed/proof.bend as PackedProof
import ./Native/proof.bend as NativeProof
import ./Retrieval/proof.bend as RetrievalProof
import ./Writer/proof.bend as WriterProof
import ./Writer/paths_proof.bend as WriterPaths
import ./Writer/ownership.bend as WriterOwnership
import ./Writer/geometry.bend as WriterGeometry
import ./Optimize/stable.bend as OptimizeStable
import ./Build/result_proof.bend as BuildResult
import ./Build/sites_proof.bend as BuildSites
import ./Lookup/proof.bend as LookupProof

import ./impl.bend as F
import ./Nil/impl.bend as I
import ./Nil/emit.bend as E
import ./Build/physical.bend as Physical
import ./Ownership/source.bend as Own
import ./Nil/bridge.bend as Bridge
import ./Ownership/four.bend as Four
import ./Ownership/span.bend as Span
import ./Lookup/probe.bend as LookupProbe
import ./Lookup/resident.bend as Resident
import ./Hash/entry.bend as HashEntry

# Discharge each compiler law for exactly the bytes selected by the recognizer.
def Fast.select(+fuel: Nat, -P: @+w:List<&2, Word(8n)> -> Type, +ds: List<&2, Bk.Def>, hit: Bool) ->
  {I.probe(fuel, ds) == hit : Bool} -> P(C.Compiler.reference(ds)) ->
  ({I.probe(fuel, ds) == True{} : Bool} -> P(E.bytes())) -> P(C.Compiler.choose(ds, F.Fast.select(hit))):
  match hit:
    case False{}:
      e => reference => fast => reference
    case True{}:
      e => reference => fast => fast(e)

def Fast.choose(+fuel: Nat, -P: @+w:List<&2, Word(8n)> -> Type, +ds: List<&2, Bk.Def>) ->
  P(C.Compiler.reference(ds)) -> ({I.probe(fuel, ds) == True{} : Bool} -> P(E.bytes())) ->
  P(C.Compiler.choose(ds, F.Fast.probe(fuel, ds))):
  Fast.select(fuel, P, ds, I.probe(fuel, ds), {==})

# Coverage is independent of the four safety and execution obligations.
# In particular a compiler that always declines cannot satisfy this.
def Fast.empty_result(+ty: Bk.Term, +opaque: Bool, +rest: List<&2, Bk.Def>) ->
  &w:List<&2, Word(8n)> ->
    {F.Fast.compile(Con{Bk.Def{Pg.Program.name.main(), ty, Bk.Term.Lam{Bk.Quan.Q1{}, Pg.Program.bytes([])}, opaque}, rest}) ==
      Some{w} : Maybe<&2, List<&2, Word(8n)>>}:
  (E.bytes(), {==})
