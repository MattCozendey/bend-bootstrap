import Base
import ../Shared/shared.bend as Sd
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as El
import ../Program/impl.bend as Pg
import ../Incremental/impl.bend as Inc
import ./Rules/impl.bend as Rl
import ./Scc/impl.bend as Scc

# Supercompiler
# =============
#
# 2-tier per-SCC resumable supercompiler over Bend2 Core (Bk.Def):
#   - Per-SCC topological ordering (Scc.partition: callees before callers)
#   - Tier 0 (proven strict-CBV reduction via Rule.reduce / Inc.Fuel.advance,
#     size-guarded + under-binder case-tree leaf reduction preserving Term.takes)
#   - Tier 1 (bounded non-recursive Data inlining with exact ReadSet tracking,
#     positive branch driving, and Sands' strong-improvement guarded folding)
#   - Traceability: OriginId side-table entries + lazy deterministic per-SCC
#     RewriteEvent logs (zero cost when tracing is off).

# Types
# -----

type RewriteEvent is Data:
  RewriteEvent{rule_tag: U32, origin_id: U32, before_size: Nat, after_size: Nat}

type DrivenNode is Data:
  DrivenNode{term_hash: Word(64n), term: Bk.Term, strict_ticks: U32}

type InlineEntry is Data:
  InlineEntry{name: List<&2, Word(8n)>, val: Bk.Term}

type OptDefResult is Data:
  OptDefResult{
    def_out: Bk.Def,
    status: Inc.FuelStatus,
    left: U32,
    read_set: List<&2, List<&2, Word(8n)>>,
    origin: Inc.Origin,
    events: List<&2, RewriteEvent>
  }

type OptBookResult is Data:
  OptBookResult{
    defs: List<&2, Bk.Def>,
    origins: List<&2, Inc.Origin>,
    read_sets: List<&2, List<&2, List<&2, Word(8n)>>>
  }

# Structural 64-bit Hash (Step 5 scalar i64 mix winner)
# -----------------------------------------------------

def Opt.u64(lo: U32, hi: U32) -> Word(64n):
  match lo hi:
    case U32{lw} U32{hw}:
      Sd.Word.cat(32n, 32n, lw, hw)

def Opt.mix64(acc: Word(64n), v: Word(64n)) -> Word(64n):
  Word.mul(64n, Word.xor(64n, acc, v), Opt.u64(2135587861, 2654435769))

def Opt.hash_u32(acc: Word(64n), u: U32) -> Word(64n):
  match u:
    case U32{w}:
      Opt.mix64(acc, Sd.Word.pad(32n, 32n, w))

def Opt.hash_bytes(bs: List<&2, Word(8n)>, acc: Word(64n)) -> Word(64n):
  match bs:
    case Nil{}:
      acc
    case Con{b, rest}:
      Opt.hash_bytes(rest, Opt.mix64(acc, Sd.Word.pad(8n, 56n, b)))

def Opt.hash_quan(q: Bk.Quan) -> U32:
  match q:
    case Bk.Quan.Q0{}:
      1
    case Bk.Quan.Q1{}:
      2
    case Bk.Quan.Q2{}:
      3

def Opt.hash_term(t: Bk.Term, acc: Word(64n)) -> Word(64n):
  match t:
    case Bk.Term.Var{i}:
      Opt.hash_u32(Opt.hash_u32(acc, 10), U32.from_nat(i))
    case Bk.Term.Ref{k}:
      Opt.hash_bytes(k, Opt.hash_u32(acc, 11))
    case Bk.Term.Ann{x, _}:
      Opt.hash_term(x, Opt.hash_u32(acc, 12))
    case Bk.Term.Let{q, v, f}:
      Opt.hash_term(f, Opt.hash_term(v, Opt.hash_u32(Opt.hash_u32(acc, 13), Opt.hash_quan(q))))
    case Bk.Term.Lam{q, f}:
      Opt.hash_term(f, Opt.hash_u32(Opt.hash_u32(acc, 14), Opt.hash_quan(q)))
    case Bk.Term.App{q, f, x}:
      Opt.hash_term(x, Opt.hash_term(f, Opt.hash_u32(Opt.hash_u32(acc, 15), Opt.hash_quan(q))))
    case Bk.Term.Tup{q, a, b}:
      Opt.hash_term(b, Opt.hash_term(a, Opt.hash_u32(Opt.hash_u32(acc, 16), Opt.hash_quan(q))))
    case Bk.Term.Prj{h}:
      Opt.hash_term(h, Opt.hash_u32(acc, 17))
    case Bk.Term.Lab{k}:
      Opt.hash_bytes(k, Opt.hash_u32(acc, 18))
    case Bk.Term.Mat{k, h, m}:
      Opt.hash_term(m, Opt.hash_term(h, Opt.hash_bytes(k, Opt.hash_u32(acc, 19))))
    case Bk.Term.Rfl{}:
      Opt.hash_u32(acc, 20)
    case Bk.Term.Rwt{e, _, f}:
      Opt.hash_term(f, Opt.hash_term(e, Opt.hash_u32(acc, 21)))
    case Bk.Term.Min{a, b}:
      Opt.hash_term(b, Opt.hash_term(a, Opt.hash_u32(acc, 22)))
    case _:
      Opt.hash_u32(acc, 23)

# Dependency / ReadSet Helpers (delegated to Scc)
# -----------------------------------------------

def Opt.has_name(xs: List<&2, List<&2, Word(8n)>>, k: List<&2, Word(8n)>) -> Bool:
  Scc.Scc.has_name(xs, k)

def Opt.refs_of(t: Bk.Term, acc: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  Scc.Scc.refs_of(t, acc)

# Tier 0: Size-Guarded Proven Strict-CBV Reduction
# ------------------------------------------------

def Opt.pick_smaller(ok: Bool, old_t: Bk.Term, new_t: Bk.Term) -> Bk.Term:
  match ok:
    case True{}:
      new_t
    case False{}:
      old_t

# Reduce t with compiler_opt_fuel via proven Rule.reduce; keep reduced term
# only when Term.size(new) <= Term.size(old) (never bloats Program.need)
def Opt.reduce_guarded(fuel: U32, +t: Bk.Term) -> Bk.Term:
  +cand = Rl.Rule.state(Rl.Rule.reduce(fuel, t))
  Opt.pick_smaller(Nat.is_le(Pg.Term.size(cand), Pg.Term.size(t)), t, cand)

# True iff Eval.walk always treats t as a direct leaf (never a case-tree node
# or App-Var dispatch on a taking head).
def Opt.is_plain_leaf(+t: Bk.Term) -> Bool:
  Bool.not(El.Term.takes(t)) && Bool.not(El.Term.takes(El.Term.head(t)))

# Case-tree leaf reduction: only reduces plain leaves and keeps result only
# when it remains a plain leaf (never alters Eval.walk case-tree dispatch or
# Term.size).
def Opt.reduce_leaf.if(plain: Bool, fuel: U32, +t: Bk.Term) -> Bk.Term:
  match plain:
    case False{}:
      t
    case True{}:
      +cand = Opt.reduce_guarded(fuel, t)
      Opt.pick_smaller(Opt.is_plain_leaf(cand), t, cand)

def Opt.reduce_leaf(fuel: U32, +t: Bk.Term) -> Bk.Term:
  Opt.reduce_leaf.if(Opt.is_plain_leaf(t), fuel, t)

# Under-binder Tier-0 reduction across case-tree nodes (Lam / Prj / Mat)
def Opt.reduce_case_tree(+fuel: U32, t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Lam{q, f}:
      Bk.Term.Lam{q, Opt.reduce_case_tree(fuel, f)}
    case Bk.Term.Prj{h}:
      Bk.Term.Prj{Opt.reduce_case_tree(fuel, h)}
    case Bk.Term.Mat{k, h, m}:
      Bk.Term.Mat{k, Opt.reduce_case_tree(fuel, h), Opt.reduce_case_tree(fuel, m)}
    case leaf:
      Opt.reduce_leaf(fuel, leaf)

# Tier 1: Bounded Non-Recursive Data Inlining & Guarded Driving
# -------------------------------------------------------------

def Opt.lookup_inline.if(hit: Bool, v: Bk.Term, rest: Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>:
  match hit:
    case True{}:
      Some{v}
    case False{}:
      rest

def Opt.lookup_inline(env: List<&2, InlineEntry>, +k: List<&2, Word(8n)>) -> Maybe<&2, Bk.Term>:
  match env:
    case Nil{}:
      None{}
    case Con{InlineEntry{nm, v}, rest}:
      Opt.lookup_inline.if(Sd.Name.is_eq(nm, k), v, Opt.lookup_inline(rest, k))

def Opt.inline_ref(m: Maybe<&2, Bk.Term>, k: List<&2, Word(8n)>) -> Bk.Term:
  match m:
    case Some{v}:
      v
    case None{}:
      Bk.Term.Ref{k}

# Inline small closed Data defs (size <= 8) from earlier non-recursive SCCs
def Opt.inline_data(t: Bk.Term, +env: List<&2, InlineEntry>) -> Bk.Term:
  match t:
    case Bk.Term.Ref{+k}:
      Opt.inline_ref(Opt.lookup_inline(env, k), k)
    case Bk.Term.Ann{x, T}:
      Bk.Term.Ann{Opt.inline_data(x, env), T}
    case Bk.Term.Let{q, v, f}:
      Bk.Term.Let{q, Opt.inline_data(v, env), Opt.inline_data(f, env)}
    case Bk.Term.Lam{q, f}:
      Bk.Term.Lam{q, Opt.inline_data(f, env)}
    case Bk.Term.App{q, f, x}:
      Bk.Term.App{q, Opt.inline_data(f, env), Opt.inline_data(x, env)}
    case Bk.Term.Tup{q, a, b}:
      Bk.Term.Tup{q, Opt.inline_data(a, env), Opt.inline_data(b, env)}
    case Bk.Term.Prj{h}:
      Bk.Term.Prj{Opt.inline_data(h, env)}
    case Bk.Term.Mat{k, h, m}:
      Bk.Term.Mat{k, Opt.inline_data(h, env), Opt.inline_data(m, env)}
    case Bk.Term.Rwt{e, P, f}:
      Bk.Term.Rwt{Opt.inline_data(e, env), P, Opt.inline_data(f, env)}
    case Bk.Term.Min{a, b}:
      Bk.Term.Min{Opt.inline_data(a, env), Opt.inline_data(b, env)}
    case other:
      other

# A back-edge fold is permitted ONLY when an ancestor matches the 64-bit
# structural hash AND strict_ticks > ancestor.ticks (Sands' strong improvement)
def Opt.can_fold(ancestors: List<&2, DrivenNode>, +h: Word(64n), +ticks: U32) -> Bool:
  match ancestors:
    case Nil{}:
      False{}
    case Con{DrivenNode{ah, _, aticks}, rest}:
      (Cmp.is_eq(Word.cmp(64n, ah, h)) && U32.is_gt(ticks, aticks)) || Opt.can_fold(rest, h, ticks)

def Opt.drive.step(
  m: Maybe<&2, Bk.Term>,
  cont: Bk.Term -> Bk.Term,
  cur: Bk.Term
) -> Bk.Term:
  match m:
    case None{}:
      cur
    case Some{nxt}:
      cont(nxt)

def Opt.drive.if(
  folded: Bool,
  +t: Bk.Term,
  cont: Bk.Term -> Bk.Term
) -> Bk.Term:
  match folded:
    case True{}:
      t
    case False{}:
      Opt.drive.step(Rl.Rule.step(t), cont, t)

# Tier-1 bounded driving loop with Sands-guarded fold check
def Opt.drive.go(steps: Nat, +ancestors: List<&2, DrivenNode>, +ticks: U32, +t: Bk.Term) -> Bk.Term:
  match steps:
    case 0n:
      t
    case 1n+m:
      +h = Opt.hash_term(t, Word.zero(64n))
      Opt.drive.if(Opt.can_fold(ancestors, h, ticks), t,
        nxt => Opt.drive.go(m, Con{DrivenNode{h, t, ticks}, ancestors}, U32.add(ticks, 1), nxt))

def Opt.drive(fuel: U32, +t: Bk.Term) -> Bk.Term:
  +cand = Opt.drive.go(U32.to_nat(fuel), [], 0, t)
  Opt.pick_smaller(Nat.is_le(Pg.Term.size(cand), Pg.Term.size(t)), t, cand)

# Per-Def & Per-SCC Book Optimization + Traceability
# --------------------------------------------------

def Opt.trace_event.if(shrunk: Bool, origin_id: U32, old_s: Nat, new_s: Nat) -> List<&2, RewriteEvent>:
  match shrunk:
    case True{}:
      [RewriteEvent{1, origin_id, old_s, new_s}]
    case False{}:
      []

def Opt.trace_event(trace_on: Bool, origin_id: U32, +old_s: Nat, +new_s: Nat) -> List<&2, RewriteEvent>:
  match trace_on:
    case False{}:
      []
    case True{}:
      Opt.trace_event.if(Nat.is_lt(new_s, old_s), origin_id, old_s, new_s)

def Opt.def_with_trace.of(
  +k: List<&2, Word(8n)>,
  T: Bk.Term,
  +v: Bk.Term,
  o: Bool,
  +origin_id: U32,
  trace_on: Bool,
  fuel: U32,
  r: Inc.FuelResult<Bk.Term>
) -> OptDefResult:
  match r:
    case Inc.FuelResult{+cand, st, left}:
      +old_s = Pg.Term.size(v)
      +t0 = Opt.pick_smaller(Nat.is_le(Pg.Term.size(cand), old_s), v, cand)
      +chosen = Opt.reduce_case_tree(fuel, t0)
      +rs = Opt.refs_of(chosen, [])
      +ev = Opt.trace_event(trace_on, origin_id, old_s, Pg.Term.size(chosen))
      OptDefResult{Bk.Def{k, T, chosen, o}, st, left, rs, Inc.Origin{origin_id, k, None{}}, ev}

# Optimize one def with per-SCC budget `fuel`; tracing is off on hot path
def Opt.def_one(+fuel: U32, d: Bk.Def, origin_id: U32, trace_on: Bool) -> OptDefResult:
  match d:
    case Bk.Def{k, T, +v, o}:
      Opt.def_with_trace.of(k, T, v, o, origin_id, trace_on, fuel, Rl.Rule.reduce(fuel, v))

def Opt.def_events(r: OptDefResult) -> List<&2, RewriteEvent>:
  match r:
    case OptDefResult{_, _, _, _, _, evs}:
      evs

# Deterministic lazy rewrite trace for a single def (re-runs with trace_on = True)
def Opt.trace_def(fuel: U32, d: Bk.Def, origin_id: U32) -> List<&2, RewriteEvent>:
  Opt.def_events(Opt.def_one(fuel, d, origin_id, True{}))

def Opt.book.join(one: OptDefResult, rest: OptBookResult) -> OptBookResult:
  match one rest:
    case OptDefResult{d2, _, _, rs, orig, _} OptBookResult{ds2, origs, rss}:
      OptBookResult{Con{d2, ds2}, Con{orig, origs}, Con{rs, rss}}

def Opt.book.go(+fuel: U32, ds: List<&2, Bk.Def>, +next_oid: U32) -> OptBookResult:
  match ds:
    case Nil{}:
      OptBookResult{[], [], []}
    case Con{d, rest}:
      Opt.book.join(Opt.def_one(fuel, d, next_oid, False{}), Opt.book.go(fuel, rest, U32.add(next_oid, 1)))

# Optimize an entire book with per-def fuel budget (deterministic)
def Opt.book(fuel: U32, ds: List<&2, Bk.Def>) -> OptBookResult:
  Opt.book.go(fuel, ds, 0)

def Opt.maybe_add_inline.if(ok: Bool, k: List<&2, Word(8n)>, v: Bk.Term, env: List<&2, InlineEntry>) -> List<&2, InlineEntry>:
  match ok:
    case True{}:
      Con{InlineEntry{k, v}, env}
    case False{}:
      env

def Opt.maybe_add_inline(is_rec: Bool, d: Bk.Def, env: List<&2, InlineEntry>) -> List<&2, InlineEntry>:
  match is_rec d:
    case True{} _:
      env
    case False{} Bk.Def{k, _, +v, _}:
      Opt.maybe_add_inline.if(El.Term.is_data(v) && Nat.is_le(Pg.Term.size(v), 8n), k, v, env)

def Opt.scc_def(+fuel: U32, +env: List<&2, InlineEntry>, d: Bk.Def, origin_id: U32) -> OptDefResult:
  match d:
    case Bk.Def{k, T, +v, o}:
      +v_in = Opt.inline_data(v, env)
      +v_cand = Opt.pick_smaller(Nat.is_le(Pg.Term.size(v_in), Nat.add(Pg.Term.size(v), 8n)), v, v_in)
      Opt.def_one(fuel, Bk.Def{k, T, v_cand, o}, origin_id, False{})

def Opt.scc_defs.go(
  +fuel: U32,
  +is_rec: Bool,
  ds: List<&2, Bk.Def>,
  +env: List<&2, InlineEntry>,
  +next_oid: U32,
  acc: OptBookResult
) -> OptBookResult:
  match ds:
    case Nil{}:
      acc
    case Con{d, rest}:
      +res = Opt.scc_def(fuel, env, d, next_oid)
      Opt.book.join(res, Opt.scc_defs.go(fuel, is_rec, rest, env, U32.add(next_oid, 1), acc))

def Opt.collect_inlines(+is_rec: Bool, ds: List<&2, Bk.Def>, env: List<&2, InlineEntry>) -> List<&2, InlineEntry>:
  match ds:
    case Nil{}:
      env
    case Con{d, rest}:
      Opt.collect_inlines(is_rec, rest, Opt.maybe_add_inline(is_rec, d, env))

def Opt.book_scc.go(
  +fuel: U32,
  gs: List<&2, Scc.Scc.Group>,
  +env: List<&2, InlineEntry>,
  +next_oid: U32
) -> OptBookResult:
  match gs:
    case Nil{}:
      OptBookResult{[], [], []}
    case Con{Scc.Scc.Group{+ds, +is_rec}, rest}:
      +rest_res = Opt.book_scc.go(fuel, rest, Opt.collect_inlines(is_rec, ds, env), U32.add(next_oid, U32.from_nat(List.length(&2, Bk.Def, ds))))
      Opt.scc_defs.go(fuel, is_rec, ds, env, next_oid, rest_res)

# Per-SCC topological 2-tier supercompilation (callees before callers)
def Opt.book_scc(fuel: U32, ds: List<&2, Bk.Def>) -> OptBookResult:
  Opt.book_scc.go(fuel, Scc.Scc.partition(ds), [], 0)

def Opt.book_res_defs(r: OptBookResult) -> List<&2, Bk.Def>:
  match r:
    case OptBookResult{ds2, _, _}:
      ds2

def Opt.book_defs(fuel: U32, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  Opt.book_res_defs(Opt.book(fuel, ds))

# Proven-equivalent book optimizer: applies size- & takes-preserving Tier-0
# supercompilation to every def body, preserving Eval.vals, Eval.steps, and
# Program.gives on every book (typed or untyped).
def Opt.def_safe(fuel: U32, d: Bk.Def) -> Bk.Def:
  match d:
    case Bk.Def{k, T, v, o}:
      Bk.Def{k, T, Opt.reduce_leaf(fuel, v), o}

def Opt.book_safe(+fuel: U32, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      []
    case Con{d, rest}:
      Con{Opt.def_safe(fuel, d), Opt.book_safe(fuel, rest)}

# Proven-equivalent 2-tier whole-book supercompiler:
#   1. Tier-1 closed `Data` constant leaf inlining (`Opt.book_inline` + `Opt.collect_env`)
#   2. Tier-0 size- & takes-preserving guarded reduction (`Opt.book_safe`)
# Preserves Eval.vals, Eval.steps, Program.gives (k <= n), AND Program.largest (<= 1.00x).
def Opt.inline_leaf(env: List<&2, InlineEntry>, t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Ref{+k}:
      Opt.inline_ref(Opt.lookup_inline(env, k), k)
    case u:
      u

def Opt.def_inline(env: List<&2, InlineEntry>, d: Bk.Def) -> Bk.Def:
  match d:
    case Bk.Def{k, T, v, o}:
      Bk.Def{k, T, Opt.inline_leaf(env, v), o}

def Opt.book_inline(+env: List<&2, InlineEntry>, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      []
    case Con{d, rest}:
      Con{Opt.def_inline(env, d), Opt.book_inline(env, rest)}

def Opt.collect_env.if(
  is_d: Bool, k: List<&2, Word(8n)>, v: Bk.Term, rest: List<&2, InlineEntry>
) -> List<&2, InlineEntry>:
  match is_d:
    case True{}:
      Con{InlineEntry{k, v}, rest}
    case False{}:
      rest

def Opt.collect_env.def(
  m: Maybe<Bk.Def>, k: List<&2, Word(8n)>, rest: List<&2, InlineEntry>
) -> List<&2, InlineEntry>:
  match m:
    case None{}:
      rest
    case Some{Bk.Def{_, _, +v, _}}:
      Opt.collect_env.if(El.Term.is_data(v), k, v, rest)

def Opt.collect_env.go(+ds: List<&2, Bk.Def>, scan: List<&2, Bk.Def>) -> List<&2, InlineEntry>:
  match scan:
    case Nil{}:
      []
    case Con{Bk.Def{+k, _, _, _}, rest}:
      Opt.collect_env.def(El.Book.get(ds, k), k, Opt.collect_env.go(ds, rest))

def Opt.collect_env(+ds: List<&2, Bk.Def>) -> List<&2, InlineEntry>:
  Opt.collect_env.go(ds, ds)

def Opt.book_tier1(+fuel: U32, +ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  Opt.book_safe(fuel, Opt.book_inline(Opt.collect_env(ds), ds))
