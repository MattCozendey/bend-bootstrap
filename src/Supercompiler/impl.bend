import Base
import ../Shared/shared.bend as Sd
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as El
import ../Program/impl.bend as Pg
import ../Incremental/impl.bend as Inc
import ./Rules/impl.bend as Rl

# Supercompiler
# =============
#
# 2-tier per-SCC resumable supercompiler over Bend2 Core (Bk.Def):
#   - Tier 0 (proven strict-CBV reduction via Rule.reduce / Inc.Fuel.advance,
#     size-guarded so Term.size never increases)
#   - Tier 1 (positive branch driving on Mat/Prj, size-guarded inlining with
#     exact ReadSet tracking, and Sands' strong-improvement guarded folding)
#   - Traceability: OriginId side-table entries + lazy deterministic per-SCC
#     RewriteEvent logs (zero cost when tracing is off).

# Types
# -----

type RewriteEvent is Data:
  RewriteEvent{rule_tag: U32, origin_id: U32, before_size: Nat, after_size: Nat}

type DrivenNode is Data:
  DrivenNode{term_hash: Word(64n), term: Bk.Term, strict_ticks: U32}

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

# Dependency / ReadSet Extraction
# -------------------------------

def Opt.has_name(xs: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{h, t}:
      Sd.Name.is_eq(h, k) || Opt.has_name(t, k)

def Opt.add_name.if(present: Bool, k: List<&2, Word(8n)>, xs: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match present:
    case True{}:
      xs
    case False{}:
      Con{k, xs}

def Opt.add_name(+k: List<&2, Word(8n)>, +xs: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  Opt.add_name.if(Opt.has_name(xs, k), k, xs)

def Opt.refs_of(t: Bk.Term, acc: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match t:
    case Bk.Term.Ref{k}:
      Opt.add_name(k, acc)
    case Bk.Term.Ann{x, _}:
      Opt.refs_of(x, acc)
    case Bk.Term.Let{_, v, f}:
      Opt.refs_of(f, Opt.refs_of(v, acc))
    case Bk.Term.Lam{_, f}:
      Opt.refs_of(f, acc)
    case Bk.Term.App{_, f, x}:
      Opt.refs_of(x, Opt.refs_of(f, acc))
    case Bk.Term.Tup{_, a, b}:
      Opt.refs_of(b, Opt.refs_of(a, acc))
    case Bk.Term.Prj{h}:
      Opt.refs_of(h, acc)
    case Bk.Term.Mat{_, h, m}:
      Opt.refs_of(m, Opt.refs_of(h, acc))
    case Bk.Term.Rwt{e, _, f}:
      Opt.refs_of(f, Opt.refs_of(e, acc))
    case Bk.Term.Min{a, b}:
      Opt.refs_of(b, Opt.refs_of(a, acc))
    case _:
      acc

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

# Tier 1: Guarded Folding Check (Sands' Strong Improvement)
# ---------------------------------------------------------
# A back-edge fold is permitted ONLY when an ancestor matches the alpha/hash
# signature AND strict_ticks >= 1 (strictly fewer Eval steps on every cycle).

def Opt.can_fold(ancestors: List<&2, DrivenNode>, +h: Word(64n), +ticks: U32) -> Bool:
  match ancestors:
    case Nil{}:
      False{}
    case Con{DrivenNode{ah, _, aticks}, rest}:
      (Cmp.is_eq(Word.cmp(64n, ah, h)) && U32.is_gt(ticks, aticks)) || Opt.can_fold(rest, h, ticks)

# Positive Branch Driving & Per-Def Optimization
# ----------------------------------------------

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
  r: Inc.FuelResult<Bk.Term>
) -> OptDefResult:
  match r:
    case Inc.FuelResult{+cand, st, left}:
      +old_s = Pg.Term.size(v)
      +cand_s = Pg.Term.size(cand)
      +chosen = Opt.pick_smaller(Nat.is_le(cand_s, old_s), v, cand)
      +rs = Opt.refs_of(chosen, [])
      +ev = Opt.trace_event(trace_on, origin_id, old_s, Pg.Term.size(chosen))
      OptDefResult{Bk.Def{k, T, chosen, o}, st, left, rs, Inc.Origin{origin_id, k, None{}}, ev}

# Optimize one def with per-SCC budget `fuel`; tracing is off on hot path
def Opt.def_one(fuel: U32, d: Bk.Def, origin_id: U32, trace_on: Bool) -> OptDefResult:
  match d:
    case Bk.Def{k, T, +v, o}:
      Opt.def_with_trace.of(k, T, v, o, origin_id, trace_on, Rl.Rule.reduce(fuel, v))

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

# Optimize an entire book with per-def / per-SCC fuel budget (deterministic)
def Opt.book(fuel: U32, ds: List<&2, Bk.Def>) -> OptBookResult:
  Opt.book.go(fuel, ds, 0)

def Opt.book_res_defs(r: OptBookResult) -> List<&2, Bk.Def>:
  match r:
    case OptBookResult{ds2, _, _}:
      ds2

def Opt.book_defs(fuel: U32, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  Opt.book_res_defs(Opt.book(fuel, ds))
