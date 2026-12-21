import Base
import ../../Book/impl.bend as Bk
import ../../Backend/impl.bend as BkEnd
import ../../Backend/Lower/impl.bend as Lw
import ../impl.bend as Inc
import ../Trie/impl.bend as Tr
import ./impl.bend as Eng

# Incremental.Engine Proofs
# =========================
#
# Proves the two core incremental cache invariants:
#   1. engine_early_cutoff: upserting a def whose interface + body hashes
#      match the cached entry leaves EngineState bit-for-bit identical
#      (zero invalidation, zero revision bump, zero unit eviction).
#   2. engine_clean_unit_reused: syncing a clean CachedDef with a cached
#      CompiledUnit reuses that unit without re-lowering.

def EPr.early_cutoff(
  +id: U32,
  +d: Bk.Def,
  +k: List<&2, Word(8n)>,
  +defs: Tr.Trie<Eng.CachedDef>,
  +ids: List<&2, U32>,
  +next_id: U32,
  +rev: U32
) ->
  {Eng.Engine.upsert.existing(True{}, id, d, k, defs, ids, next_id, rev)
    == Eng.EngineState{defs, ids, next_id, rev} : Eng.EngineState}:
  {==}

def EPr.clean_unit_reused(
  +id: U32,
  +nm: List<&2, Word(8n)>,
  +ih: Word(64n),
  +bh: Word(64n),
  rd: Bk.Def,
  +os: Bk.Term,
  +st: Inc.FuelStatus,
  +sp: U32,
  +rs: List<&2, List<&2, Word(8n)>>,
  +orig: Inc.Origin,
  +unit: BkEnd.CompiledUnit,
  +sigs: List<&2, Lw.DefSig>,
  +labs: List<&2, Lw.NameEntry>
) ->
  {Eng.Engine.sync_unit.one(
      Eng.CachedDef{id, nm, ih, bh, rd, os, st, sp, rs, orig, Some{unit}, False{}},
      sigs, labs)
    == Eng.CachedDef{id, nm, ih, bh, rd, os, st, sp, rs, orig, Some{unit}, False{}} : Eng.CachedDef}:
  match rd:
    case Bk.Def{_, _, _, _}:
      {==}
