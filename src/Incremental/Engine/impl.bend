import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Backend/impl.bend as BkEnd
import ../../Backend/Lower/impl.bend as Lw
import ../../Supercompiler/Rules/impl.bend as Rl
import ../../Supercompiler/impl.bend as Opt
import ../impl.bend as Inc
import ../Trie/impl.bend as Tr

# Incremental.Engine
# ==================
#
# Salsa-style incremental compilation database over our proven persistent Trie,
# proven resumable Fuel.advance/Fuel.resume engine, and proven Supercompiler:
#   - interned DefId arena + 64-bit interface & body hashes (early cutoff!)
#   - DefDelta ingestion + linear-time whole-book hash-diff adapter
#   - exact ReadSet invalidation (body edit only re-runs defs that read it)
#   - resumable per-def optimization state (raising fuel resumes from cache!)
#   - cached per-def CompiledUnits for incremental Wasm linking

type CachedDef is Data:
  CachedDef{
    id: U32,
    name: List<&2, Word(8n)>,
    iface_hash: Word(64n),
    body_hash: Word(64n),
    raw_def: Bk.Def,
    opt_state: Bk.Term,
    opt_status: Inc.FuelStatus,
    opt_fuel_spent: U32,
    read_set: List<&2, List<&2, Word(8n)>>,
    origin: Inc.Origin,
    unit: Maybe<&2, BkEnd.CompiledUnit>,
    dirty: Bool
  }

type EngineState is Data:
  EngineState{
    defs: Tr.Trie<CachedDef>,
    ids: List<&2, U32>,
    next_id: U32,
    revision: U32,
    cached_sigs: List<&2, Lw.DefSig>,
    cached_labs: List<&2, Lw.NameEntry>
  }

def Engine.empty() -> EngineState:
  EngineState{Tr.Trie.empty{}, [], 0, 0, [], []}

def Engine.seed() -> Word(64n):
  Opt.Opt.u64(656542357, 1367130551)

def Engine.hash_def_iface(d: Bk.Def) -> Word(64n):
  match d:
    case Bk.Def{k, T, _, _}:
      Opt.Opt.hash_term(T, Opt.Opt.hash_bytes(k, Engine.seed()))

def Engine.hash_def_body(d: Bk.Def) -> Word(64n):
  match d:
    case Bk.Def{_, _, v, _}:
      Opt.Opt.hash_term(v, Engine.seed())

def Engine.w64_eq(a: Word(64n), b: Word(64n)) -> Bool:
  Cmp.is_eq(Word.cmp(64n, a, b))

def Engine.quan_eq(a: Bk.Quan, b: Bk.Quan) -> Bool:
  match a b:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}: True{}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}: True{}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}: True{}
    case _ _: False{}

def Engine.bool_eq(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}: True{}
    case False{} False{}: True{}
    case _ _: False{}

def Engine.names_eq(xs: List<&2, List<&2, Word(8n)>>, ys: List<&2, List<&2, Word(8n)>>) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case Con{a, ra} Con{b, rb}: Sd.Name.is_eq(a, b) && Engine.names_eq(ra, rb)
    case _ _: False{}

def Engine.term_eq(a: Bk.Term, b: Bk.Term) -> Bool:
  match a b:
    case Bk.Term.Var{i} Bk.Term.Var{j}: Nat.is_eq(i, j)
    case Bk.Term.Ref{k} Bk.Term.Ref{l}: Sd.Name.is_eq(k, l)
    case Bk.Term.Ann{x, T} Bk.Term.Ann{y, U}: Engine.term_eq(x, y) && Engine.term_eq(T, U)
    case Bk.Term.Let{p, v, f} Bk.Term.Let{q, w, g}: Engine.quan_eq(p, q) && Engine.term_eq(v, w) && Engine.term_eq(f, g)
    case Bk.Term.Typ{x} Bk.Term.Typ{y}: Engine.term_eq(x, y)
    case Bk.Term.Min{x, y} Bk.Term.Min{u, v}: Engine.term_eq(x, u) && Engine.term_eq(y, v)
    case Bk.Term.All{p, A, B} Bk.Term.All{q, C, D}: Engine.quan_eq(p, q) && Engine.term_eq(A, C) && Engine.term_eq(B, D)
    case Bk.Term.Lam{p, f} Bk.Term.Lam{q, g}: Engine.quan_eq(p, q) && Engine.term_eq(f, g)
    case Bk.Term.App{p, f, x} Bk.Term.App{q, g, y}: Engine.quan_eq(p, q) && Engine.term_eq(f, g) && Engine.term_eq(x, y)
    case Bk.Term.Sig{p, A, B} Bk.Term.Sig{q, C, D}: Engine.quan_eq(p, q) && Engine.term_eq(A, C) && Engine.term_eq(B, D)
    case Bk.Term.Tup{p, x, y} Bk.Term.Tup{q, u, v}: Engine.quan_eq(p, q) && Engine.term_eq(x, u) && Engine.term_eq(y, v)
    case Bk.Term.Prj{f} Bk.Term.Prj{g}: Engine.term_eq(f, g)
    case Bk.Term.Enu{ks} Bk.Term.Enu{ls}: Engine.names_eq(ks, ls)
    case Bk.Term.Lab{k} Bk.Term.Lab{l}: Sd.Name.is_eq(k, l)
    case Bk.Term.Mat{k, h, m} Bk.Term.Mat{l, j, n}: Sd.Name.is_eq(k, l) && Engine.term_eq(h, j) && Engine.term_eq(m, n)
    case Bk.Term.Efq{} Bk.Term.Efq{}: True{}
    case Bk.Term.Eql{x, y, T} Bk.Term.Eql{u, v, U}: Engine.term_eq(x, u) && Engine.term_eq(y, v) && Engine.term_eq(T, U)
    case Bk.Term.Rfl{} Bk.Term.Rfl{}: True{}
    case Bk.Term.Rwt{e, P, f} Bk.Term.Rwt{e2, P2, f2}: Engine.term_eq(e, e2) && Engine.term_eq(P, P2) && Engine.term_eq(f, f2)
    case _ _: False{}

def Engine.def_eq(a: Bk.Def, b: Bk.Def) -> Bool:
  match a b:
    case Bk.Def{k1, T1, v1, o1} Bk.Def{k2, T2, v2, o2}:
      Sd.Name.is_eq(k1, k2) && Engine.term_eq(T1, T2) && Engine.term_eq(v1, v2) && Engine.bool_eq(o1, o2)

def Engine.sig_eq(a: Lw.DefSig, b: Lw.DefSig) -> Bool:
  match a b:
    case Lw.DefSig{k1, f1, a1, q1} Lw.DefSig{k2, f2, a2, q2}:
      Sd.Name.is_eq(k1, k2) && U32.is_eq(f1, f2) && Nat.is_eq(a1, a2) && U32.is_eq(q1, q2)

def Engine.sigs_eq(xs: List<&2, Lw.DefSig>, ys: List<&2, Lw.DefSig>) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case Con{a, ra} Con{b, rb}: Engine.sig_eq(a, b) && Engine.sigs_eq(ra, rb)
    case _ _: False{}

def Engine.lab_eq(a: Lw.NameEntry, b: Lw.NameEntry) -> Bool:
  match a b:
    case Lw.NameEntry{k1, i1} Lw.NameEntry{k2, i2}:
      Sd.Name.is_eq(k1, k2) && U32.is_eq(i1, i2)

def Engine.labs_eq(xs: List<&2, Lw.NameEntry>, ys: List<&2, Lw.NameEntry>) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case Con{a, ra} Con{b, rb}: Engine.lab_eq(a, b) && Engine.labs_eq(ra, rb)
    case _ _: False{}

def Engine.find_id.if(hit: Bool, id: U32, rest: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match hit:
    case True{}:
      Some{id}
    case False{}:
      rest

def Engine.find_id.entry(+k: List<&2, Word(8n)>, m: Maybe<&2, CachedDef>, rest: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match m:
    case Some{CachedDef{id, nm, _, _, _, _, _, _, _, _, _, _}}:
      Engine.find_id.if(Sd.Name.is_eq(nm, k), id, rest)
    case None{}:
      rest

def Engine.find_id(ids: List<&2, U32>, +defs: Tr.Trie<CachedDef>, +k: List<&2, Word(8n)>) -> Maybe<&2, U32>:
  match ids:
    case Nil{}:
      None{}
    case Con{id, rest}:
      Engine.find_id.entry(k, Tr.Trie.get(CachedDef, id, defs), Engine.find_id(rest, defs, k))

# Mark any cached def whose read_set references `changed` as dirty
def Engine.mark_dirty.one(hit: Bool, c: CachedDef) -> CachedDef:
  match hit c:
    case False{} x:
      x
    case True{} CachedDef{id, nm, ih, bh, rd, os, st, sp, rs, orig, _, _}:
      CachedDef{id, nm, ih, bh, rd, os, st, sp, rs, orig, None{}, True{}}

def Engine.invalidate.one(+changed: List<&2, Word(8n)>, id: U32, defs: Tr.Trie<CachedDef>, m: Maybe<&2, CachedDef>) -> Tr.Trie<CachedDef>:
  match m:
    case None{}:
      defs
    case Some{CachedDef{cid, nm, ih, bh, rd, os, st, sp, +rs, orig, u, dr}}:
      Tr.Trie.set(CachedDef, id,
        Engine.mark_dirty.one(Opt.Opt.has_name(rs, changed),
          CachedDef{cid, nm, ih, bh, rd, os, st, sp, rs, orig, u, dr}),
        defs)

def Engine.invalidate(ids: List<&2, U32>, +changed: List<&2, Word(8n)>, +defs: Tr.Trie<CachedDef>) -> Tr.Trie<CachedDef>:
  match ids:
    case Nil{}:
      defs
    case Con{+id, rest}:
      Engine.invalidate(rest, changed,
        Engine.invalidate.one(changed, id, defs, Tr.Trie.get(CachedDef, id, defs)))

# Apply DefDelta with Interface/Body Hash Early Cutoff
# ----------------------------------------------------

def Engine.make_cached(+id: U32, +d: Bk.Def) -> CachedDef:
  match d:
    case Bk.Def{+k, T, +v, o}:
      +ih = Engine.hash_def_iface(Bk.Def{k, T, v, o})
      +bh = Engine.hash_def_body(Bk.Def{k, T, v, o})
      +rs = Opt.Opt.refs_of(v, [])
      CachedDef{id, k, ih, bh, Bk.Def{k, T, v, o}, v, Inc.FuelStatus.out_of_fuel{}, 0, rs, Inc.Origin{id, k, None{}}, None{}, True{}}

def Engine.upsert.existing(
  same_both: Bool,
  +id: U32,
  +d: Bk.Def,
  +k: List<&2, Word(8n)>,
  +defs: Tr.Trie<CachedDef>,
  +ids: List<&2, U32>,
  next_id: U32,
  rev: U32,
  csigs: List<&2, Lw.DefSig>,
  clabs: List<&2, Lw.NameEntry>
) -> EngineState:
  match same_both:
    case True{}:
      # Early cutoff: identical interface + body hash AND exact def equality -> zero invalidation!
      EngineState{defs, ids, next_id, rev, csigs, clabs}
    case False{}:
      +defs1 = Tr.Trie.set(CachedDef, id, Engine.make_cached(id, d), defs)
      +defs2 = Engine.invalidate(ids, k, defs1)
      EngineState{defs2, ids, next_id, U32.add(rev, 1), csigs, clabs}

def Engine.upsert.check(
  prev: Maybe<&2, CachedDef>,
  +id: U32,
  +d: Bk.Def,
  +k: List<&2, Word(8n)>,
  +ih: Word(64n),
  +bh: Word(64n),
  +defs: Tr.Trie<CachedDef>,
  +ids: List<&2, U32>,
  next_id: U32,
  rev: U32,
  csigs: List<&2, Lw.DefSig>,
  clabs: List<&2, Lw.NameEntry>
) -> EngineState:
  match prev:
    case Some{CachedDef{_, _, pih, pbh, prd, _, _, _, _, _, _, _}}:
      Engine.upsert.existing(
        Engine.w64_eq(pih, ih) && Engine.w64_eq(pbh, bh) && Engine.def_eq(prd, d),
        id, d, k, defs, ids, next_id, rev, csigs, clabs)
    case None{}:
      Engine.upsert.existing(False{}, id, d, k, defs, ids, next_id, rev, csigs, clabs)

def Engine.upsert.found(
  m_id: Maybe<&2, U32>,
  +d: Bk.Def,
  +k: List<&2, Word(8n)>,
  +ih: Word(64n),
  +bh: Word(64n),
  +defs: Tr.Trie<CachedDef>,
  +ids: List<&2, U32>,
  +next_id: U32,
  +rev: U32,
  csigs: List<&2, Lw.DefSig>,
  clabs: List<&2, Lw.NameEntry>
) -> EngineState:
  match m_id:
    case None{}:
      +defs1 = Tr.Trie.set(CachedDef, next_id, Engine.make_cached(next_id, d), defs)
      +defs2 = Engine.invalidate(ids, k, defs1)
      EngineState{defs2, Con{next_id, ids}, U32.add(next_id, 1), U32.add(rev, 1), csigs, clabs}
    case Some{+id}:
      Engine.upsert.check(Tr.Trie.get(CachedDef, id, defs), id, d, k, ih, bh, defs, ids, next_id, rev, csigs, clabs)

def Engine.remove_id.if(hit: Bool, h: U32, rest: List<&2, U32>) -> List<&2, U32>:
  match hit:
    case True{}:
      rest
    case False{}:
      Con{h, rest}

def Engine.remove_id(ids: List<&2, U32>, +target: U32) -> List<&2, U32>:
  match ids:
    case Nil{}:
      []
    case Con{+h, rest}:
      Engine.remove_id.if(U32.is_eq(h, target), h, Engine.remove_id(rest, target))

def Engine.remove.found(
  m_id: Maybe<&2, U32>,
  +k: List<&2, Word(8n)>,
  +defs: Tr.Trie<CachedDef>,
  +ids: List<&2, U32>,
  next_id: U32,
  rev: U32,
  csigs: List<&2, Lw.DefSig>,
  clabs: List<&2, Lw.NameEntry>
) -> EngineState:
  match m_id:
    case None{}:
      EngineState{defs, ids, next_id, rev, csigs, clabs}
    case Some{+id}:
      +ids2 = Engine.remove_id(ids, id)
      +defs1 = Tr.Trie.del(CachedDef, id, defs)
      +defs2 = Engine.invalidate(ids2, k, defs1)
      EngineState{defs2, ids2, next_id, U32.add(rev, 1), csigs, clabs}

def Engine.apply_delta(st: EngineState, delta: Inc.DefDelta) -> EngineState:
  match st delta:
    case EngineState{+defs, +ids, next_id, rev, csigs, clabs} Inc.DefDelta.upsert{+d}:
      +k = Inc.Def.name(d)
      Engine.upsert.found(Engine.find_id(ids, defs, k), d, k, Engine.hash_def_iface(d), Engine.hash_def_body(d), defs, ids, next_id, rev, csigs, clabs)
    case EngineState{+defs, +ids, next_id, rev, csigs, clabs} Inc.DefDelta.remove{+k}:
      Engine.remove.found(Engine.find_id(ids, defs, k), k, defs, ids, next_id, rev, csigs, clabs)

def Engine.apply_deltas.go(deltas: List<&2, Inc.DefDelta>, st: EngineState) -> EngineState:
  match deltas:
    case Nil{}:
      st
    case Con{delta, rest}:
      Engine.apply_deltas.go(rest, Engine.apply_delta(st, delta))

def Engine.apply_deltas(st: EngineState, deltas: List<&2, Inc.DefDelta>) -> EngineState:
  Engine.apply_deltas.go(deltas, st)

# Whole-Book Hash-Diff Adapter (for bend -o batch inputs -> minimal DefDeltas)
# ----------------------------------------------------------------------------

def Engine.find_def.if(hit: Bool, d: Bk.Def, rest: Maybe<&2, Bk.Def>) -> Maybe<&2, Bk.Def>:
  match hit:
    case True{}:
      Some{d}
    case False{}:
      rest

def Engine.find_def(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Maybe<&2, Bk.Def>:
  match ds:
    case Nil{}:
      None{}
    case Con{+d, rest}:
      Engine.find_def.if(Sd.Name.is_eq(Inc.Def.name(d), k), d, Engine.find_def(rest, k))

def Engine.diff_upserts.if(same: Bool, d: Bk.Def, rest: List<&2, Inc.DefDelta>) -> List<&2, Inc.DefDelta>:
  match same:
    case True{}:
      rest
    case False{}:
      Con{Inc.DefDelta.upsert{d}, rest}

def Engine.diff_upserts.check(prev: Maybe<&2, Bk.Def>, +d: Bk.Def, rest: List<&2, Inc.DefDelta>) -> List<&2, Inc.DefDelta>:
  match prev:
    case None{}:
      Con{Inc.DefDelta.upsert{d}, rest}
    case Some{+p}:
      Engine.diff_upserts.if(
        Engine.w64_eq(Engine.hash_def_iface(p), Engine.hash_def_iface(d)) &&
        Engine.w64_eq(Engine.hash_def_body(p), Engine.hash_def_body(d)) &&
        Engine.def_eq(p, d),
        d, rest)

def Engine.diff_upserts(new_ds: List<&2, Bk.Def>, +old_ds: List<&2, Bk.Def>) -> List<&2, Inc.DefDelta>:
  match new_ds:
    case Nil{}:
      []
    case Con{+d, rest}:
      Engine.diff_upserts.check(Engine.find_def(old_ds, Inc.Def.name(d)), d, Engine.diff_upserts(rest, old_ds))

def Engine.diff_removes.check(still: Maybe<&2, Bk.Def>, k: List<&2, Word(8n)>, rest: List<&2, Inc.DefDelta>) -> List<&2, Inc.DefDelta>:
  match still:
    case Some{_}:
      rest
    case None{}:
      Con{Inc.DefDelta.remove{k}, rest}

def Engine.diff_removes(old_ds: List<&2, Bk.Def>, +new_ds: List<&2, Bk.Def>) -> List<&2, Inc.DefDelta>:
  match old_ds:
    case Nil{}:
      []
    case Con{+d, rest}:
      +k = Inc.Def.name(d)
      Engine.diff_removes.check(Engine.find_def(new_ds, k), k, Engine.diff_removes(rest, new_ds))

def Engine.diff_books(+old_ds: List<&2, Bk.Def>, +new_ds: List<&2, Bk.Def>) -> List<&2, Inc.DefDelta>:
  List.append(&2, Inc.DefDelta, Engine.diff_removes(old_ds, new_ds), Engine.diff_upserts(new_ds, old_ds))

# Resumable Per-Def Fuel Refinement (uses proven Inc.Fuel.resume!)
# ----------------------------------------------------------------

def Engine.refine.apply(
  +extra: U32,
  +c: CachedDef,
  res: Inc.FuelResult<Bk.Term>
) -> CachedDef:
  match c res:
    case CachedDef{id, nm, ih, bh, rd, old_st, _, spent, _, orig, _, _} Inc.FuelResult{+s2, st2, left}:
      +used = U32.sub(extra, left)
      +chosen = Opt.Opt.pick_smaller(Nat.is_le(Pg.Term.size(s2), Pg.Term.size(old_st)), old_st, s2)
      +rs = Opt.Opt.refs_of(chosen, [])
      CachedDef{id, nm, ih, bh, rd, chosen, st2, U32.add(spent, used), rs, orig, None{}, True{}}

def Engine.refine.one(+extra: U32, m: Maybe<&2, CachedDef>) -> Maybe<&2, CachedDef>:
  match m:
    case None{}:
      None{}
    case Some{CachedDef{id, nm, ih, bh, rd, +os, +st, sp, rs, orig, u, dr}}:
      +c = {CachedDef{id, nm, ih, bh, rd, os, st, sp, rs, orig, u, dr} : CachedDef}
      +res = Inc.Fuel.resume(~Bk.Term, ~Rl.Rule.step, extra, Inc.FuelResult{os, st, 0})
      Some{Engine.refine.apply(extra, c, res)}

def Engine.refine.set(id: U32, m: Maybe<&2, CachedDef>, defs: Tr.Trie<CachedDef>) -> Tr.Trie<CachedDef>:
  match m:
    case None{}:
      defs
    case Some{c}:
      Tr.Trie.set(CachedDef, id, c, defs)

# Resume supercompilation of one cached def by `extra` more fuel steps
def Engine.refine_def(st: EngineState, +id: U32, extra: U32) -> EngineState:
  match st:
    case EngineState{+defs, ids, next_id, rev, csigs, clabs}:
      EngineState{Engine.refine.set(id, Engine.refine.one(extra, Tr.Trie.get(CachedDef, id, defs)), defs), ids, next_id, rev, csigs, clabs}

# Extract current optimized book defs for compilation / linking
def Engine.collect_defs.cons(m: Maybe<&2, CachedDef>, rest: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match m:
    case None{}:
      rest
    case Some{CachedDef{_, nm, _, _, Bk.Def{_, T, _, o}, os, _, _, _, _, _, _}}:
      Con{Bk.Def{nm, T, os, o}, rest}

def Engine.collect_defs.go(ids: List<&2, U32>, +defs: Tr.Trie<CachedDef>) -> List<&2, Bk.Def>:
  match ids:
    case Nil{}:
      []
    case Con{id, rest}:
      Engine.collect_defs.cons(Tr.Trie.get(CachedDef, id, defs), Engine.collect_defs.go(rest, defs))

def Engine.book_defs(st: EngineState) -> List<&2, Bk.Def>:
  match st:
    case EngineState{defs, ids, _, _, _, _}:
      Engine.collect_defs.go(ids, defs)

# Incremental CompiledUnit Caching (re-lowers ONLY dirty defs; reuses clean units!)
# --------------------------------------------------------------------------------

type EngineUnitsOut is Data:
  EngineUnitsOut{
    state: EngineState,
    units: List<&2, BkEnd.CompiledUnit>,
    recompiled: U32,
    reused: U32
  }

def Engine.relower_def(
  c: CachedDef,
  sigs: List<&2, Lw.DefSig>,
  labs: List<&2, Lw.NameEntry>
) -> CachedDef:
  match c:
    case CachedDef{+id, nm, ih, +bh, Bk.Def{+k, +T, rv, +o}, +os, st, sp, rs, orig, _, _}:
      +mu = Lw.Lower.def_to_unit(sigs, labs, Bk.Def{k, T, os, o}, id, bh, id)
      CachedDef{id, nm, ih, bh, Bk.Def{k, T, rv, o}, os, st, sp, rs, orig, mu, False{}}

def Engine.lower_if_dirty.clean(
  u: Maybe<&2, BkEnd.CompiledUnit>,
  c: CachedDef,
  sigs: List<&2, Lw.DefSig>,
  labs: List<&2, Lw.NameEntry>
) -> CachedDef:
  match u c:
    case Some{unit} CachedDef{id, nm, ih, bh, rd, os, st, sp, rs, orig, _, _}:
      CachedDef{id, nm, ih, bh, rd, os, st, sp, rs, orig, Some{unit}, False{}}
    case None{} x:
      Engine.relower_def(x, sigs, labs)

def Engine.sync_unit.one(
  tables_ok: Bool,
  c: CachedDef,
  sigs: List<&2, Lw.DefSig>,
  labs: List<&2, Lw.NameEntry>
) -> CachedDef:
  match tables_ok c:
    case True{} CachedDef{id, nm, ih, bh, rd, os, st, sp, rs, orig, +u, False{}}:
      Engine.lower_if_dirty.clean(u, CachedDef{id, nm, ih, bh, rd, os, st, sp, rs, orig, u, False{}}, sigs, labs)
    case _ x:
      Engine.relower_def(x, sigs, labs)

def Engine.cached_unit(c: CachedDef) -> Maybe<&2, BkEnd.CompiledUnit>:
  match c:
    case CachedDef{_, _, _, _, _, _, _, _, _, _, u, _}:
      u

def Engine.is_clean_with_unit(tables_ok: Bool, c: CachedDef) -> Bool:
  match tables_ok c:
    case True{} CachedDef{_, _, _, _, _, _, _, _, _, _, Some{_}, False{}}:
      True{}
    case _ _:
      False{}

def Engine.cons_maybe_unit(mu: Maybe<&2, BkEnd.CompiledUnit>, us: List<&2, BkEnd.CompiledUnit>) -> List<&2, BkEnd.CompiledUnit>:
  match mu:
    case None{}:
      us
    case Some{u}:
      Con{u, us}

def Engine.sync_units.step(
  +tables_ok: Bool,
  id: U32,
  m: Maybe<&2, CachedDef>,
  +sigs: List<&2, Lw.DefSig>,
  +labs: List<&2, Lw.NameEntry>,
  acc: EngineUnitsOut
) -> EngineUnitsOut:
  match m acc:
    case None{} a:
      a
    case Some{+c} EngineUnitsOut{EngineState{defs, ids, nid, rev, csigs, clabs}, us, +recomp, +reused}:
      +was_clean = Engine.is_clean_with_unit(tables_ok, c)
      +c2 = Engine.sync_unit.one(tables_ok, c, sigs, labs)
      +defs2 = Tr.Trie.set(CachedDef, id, c2, defs)
      +us2 = Engine.cons_maybe_unit(Engine.cached_unit(c2), us)
      +recomp2 = Bool.pick(U32, was_clean, recomp, U32.add(recomp, 1))
      +reused2 = Bool.pick(U32, was_clean, U32.add(reused, 1), reused)
      EngineUnitsOut{EngineState{defs2, ids, nid, rev, csigs, clabs}, us2, recomp2, reused2}

def Engine.sync_units.go(
  +tables_ok: Bool,
  ids: List<&2, U32>,
  +sigs: List<&2, Lw.DefSig>,
  +labs: List<&2, Lw.NameEntry>,
  acc: EngineUnitsOut
) -> EngineUnitsOut:
  match ids:
    case Nil{}:
      acc
    case Con{+id, rest}:
      match acc:
        case EngineUnitsOut{EngineState{+defs, all_ids, nid, rev, csigs, clabs}, us, rc, ru}:
          +m = Tr.Trie.get(CachedDef, id, defs)
          Engine.sync_units.go(tables_ok, rest, sigs, labs,
            Engine.sync_units.step(tables_ok, id, m, sigs, labs,
              EngineUnitsOut{EngineState{defs, all_ids, nid, rev, csigs, clabs}, us, rc, ru}))

# Incrementally sync all per-def CompiledUnits: dirty defs (or all defs if
# global sigs/labs changed) lower via Backend.Lower; clean defs reuse their
# cached CompiledUnit with zero lowering work!
def Engine.sync_units(+st: EngineState) -> EngineUnitsOut:
  match st:
    case EngineState{defs, +ids, nid, rev, csigs, clabs}:
      +ds = Engine.collect_defs.go(ids, defs)
      +sigs = Lw.Lower.collect_sigs(ds)
      +labs = Lw.Lower.build_labs(ds)
      +tables_ok = Engine.sigs_eq(csigs, sigs) && Engine.labs_eq(clabs, labs)
      Engine.sync_units.go(tables_ok, ids, sigs, labs,
        EngineUnitsOut{EngineState{defs, ids, nid, rev, sigs, labs}, [], 0, 0})
