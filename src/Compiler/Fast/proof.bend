import Base
import ../../Book/impl.bend as Bk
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

# Each law supplies a property of the emitted bytes. A miss has no fast obligation.
def Fast.requires(P: @+w:List<&2, Word(8n)> -> Type, candidate: Maybe<&2, List<&2, Word(8n)>>) -> Type:
  match candidate:
    case None{}:
      Unit
    case Some{+w}:
      P(w)

def Fast.choose(-P: @+w:List<&2, Word(8n)> -> Type, +ds: List<&2, Bk.Def>,
  candidate: Maybe<&2, List<&2, Word(8n)>>) ->
  P(C.Compiler.reference(ds)) -> Fast.requires(P, candidate) -> P(C.Compiler.choose(ds, candidate)):
  match candidate:
    case None{}:
      reference => fast => reference
    case Some{+w}:
      reference => fast => fast
