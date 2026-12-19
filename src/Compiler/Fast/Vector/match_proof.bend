import Base
import ../../../Book/impl.bend as Bk
import ../../Machine/impl.bend as Mc
import ../../Machine/prims/spec.bend as Pr
import ../../Machine/prims/impl.bend as Proof
import ./code.bend as C
import ./recognize.bend as R

def candidate_body(+ds: List<&2, Bk.Def>, +refs: Mc.Img.Trie, +key: List<&2, Word(8n)>, +op: C.Access, +names: R.Symbols,
  +hit: {R.candidate(ds, refs, key, op, names) == True{} : Bool}) ->
  Pr.HasDef(ds, key, R.body(op, names)):
  Pr.has_body.ok(ds, refs, key, u => R.body(op, names), hit)
