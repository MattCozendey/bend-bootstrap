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
# Proves the public incremental cache invariants on `Engine.apply_delta`
# and `Engine.sync_unit.one`:
#   1. `EPr.apply_delta_early_cutoff`: applying `DefDelta.upsert{d}` via the
#      public `Engine.apply_delta` entry point when `d` is already indexed with
#      matching interface and body hashes leaves `EngineState` bit-for-bit
#      identical (zero invalidation, zero revision bump, zero unit eviction).
#   2. `EPr.clean_unit_reused`: syncing a clean CachedDef with a cached
#      CompiledUnit reuses that unit without re-lowering.

def EPr.word_cmp_refl(n: Nat, w: Word(n)) -> {Word.cmp(n, w, w) == EQ{} : Cmp}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, EPr.word_cmp_refl(p, t)) : {Word.cmp.fin(False{}, False{}, _) == EQ{} : Cmp}
      {==}
    case 1n+p WCon{True{}, t}:
      %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, EPr.word_cmp_refl(p, t)) : {Word.cmp.fin(True{}, True{}, _) == EQ{} : Cmp}
      {==}

def EPr.apply_delta_early_cutoff(
  +defs: Tr.Trie<Eng.CachedDef>, +ids: List<&2, U32>, +next_id: U32, +rev: U32,
  +id: U32, +d: Bk.Def,
  +c_id: U32, +c_nm: List<&2, Word(8n)>,
  +raw: Bk.Def, +opt: Bk.Term, +st: Inc.FuelStatus, +used: U32,
  +rs: List<&2, List<&2, Word(8n)>>, +orig: Inc.Origin, +unit: Maybe<&2, BkEnd.CompiledUnit>, +dirty: Bool,
  hfind: {Eng.Engine.find_id(ids, defs, Inc.Def.name(d)) == Some{id} : Maybe<&2, U32>},
  hget: {Tr.Trie.get(Eng.CachedDef, id, defs) ==
         Some{Eng.CachedDef{c_id, c_nm, Eng.Engine.hash_def_iface(d), Eng.Engine.hash_def_body(d), raw, opt, st, used, rs, orig, unit, dirty}} : Maybe<&2, Eng.CachedDef>}
) ->
  {Eng.Engine.apply_delta(Eng.EngineState{defs, ids, next_id, rev}, Inc.DefDelta.upsert{d})
    == Eng.EngineState{defs, ids, next_id, rev} : Eng.EngineState}:
  %Equal.sym(Maybe<&2, U32>, Eng.Engine.find_id(ids, defs, Inc.Def.name(d)), Some{id}, hfind) :
    {Eng.Engine.upsert.found(_, d, Inc.Def.name(d), Eng.Engine.hash_def_iface(d), Eng.Engine.hash_def_body(d), defs, ids, next_id, rev)
      == Eng.EngineState{defs, ids, next_id, rev} : Eng.EngineState}
  %Equal.sym(Maybe<&2, Eng.CachedDef>, Tr.Trie.get(Eng.CachedDef, id, defs),
    Some{Eng.CachedDef{c_id, c_nm, Eng.Engine.hash_def_iface(d), Eng.Engine.hash_def_body(d), raw, opt, st, used, rs, orig, unit, dirty}}, hget) :
    {Eng.Engine.upsert.check(_, id, d, Inc.Def.name(d), Eng.Engine.hash_def_iface(d), Eng.Engine.hash_def_body(d), defs, ids, next_id, rev)
      == Eng.EngineState{defs, ids, next_id, rev} : Eng.EngineState}
  %Equal.sym(Cmp, Word.cmp(64n, Eng.Engine.hash_def_iface(d), Eng.Engine.hash_def_iface(d)), EQ{},
    EPr.word_cmp_refl(64n, Eng.Engine.hash_def_iface(d))) :
    {Eng.Engine.upsert.existing(Cmp.is_eq(_) && Eng.Engine.w64_eq(Eng.Engine.hash_def_body(d), Eng.Engine.hash_def_body(d)),
      id, d, Inc.Def.name(d), defs, ids, next_id, rev)
      == Eng.EngineState{defs, ids, next_id, rev} : Eng.EngineState}
  %Equal.sym(Cmp, Word.cmp(64n, Eng.Engine.hash_def_body(d), Eng.Engine.hash_def_body(d)), EQ{},
    EPr.word_cmp_refl(64n, Eng.Engine.hash_def_body(d))) :
    {Eng.Engine.upsert.existing(Cmp.is_eq(_), id, d, Inc.Def.name(d), defs, ids, next_id, rev)
      == Eng.EngineState{defs, ids, next_id, rev} : Eng.EngineState}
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
