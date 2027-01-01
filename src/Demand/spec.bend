import Base
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as El
import ../Theory/impl.bend as Th
import ../Compiler/Names/impl.bend as Nm
import ../Front/Term/impl.bend as T
import ../Front/Text/impl.bend as X
import ../Front/Load/impl.bend as L
import ../Front/Load/spec.bend as Fs
import ../solver_contract/spec.bend as Contract
import ../Solver/spec.bend as D
import ../Solver/Core/solver_laws.bend as Sl
import ../Solver/Core/solver.bend as V
import ../Solver/Core/solver_spec.bend as Sp
import ../Solver/Core/search.bend as F
import ../Solver/Core/search_book.bend as B
import ../Solver/Core/propose.bend as Pr
import ./graph.bend as G
import ./impl.bend as Dm
import ../Shared/tree.bend as Tr

# On-demand supercompiler server: behavioral contract
# ===================================================
#
# Behavioral laws for src/Demand/graph.bend and src/Demand/impl.bend.
# Following experimental-bend-spec, this file imports impl.bend and graph.bend strictly for the
# public types and operations under test (the LHS), and defines independent specification predicates
# here on the RHS.

# Independent path validity predicate
# -----------------------------------

def Spec.has_u32(xs: List<&2, U32>, +x: U32) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{y, r}:
      Bool.or(U32.is_eq(y, x), Spec.has_u32(r, x))

def Spec.has_edge(adj: G.Adj(), u: U32, v: U32) -> Bool:
  Spec.has_u32(Maybe.default(&2, List<&2, U32>, Tr.Tree.get(~List<&2, U32>, adj, u), Nil{}), v)

# every step from u through rest is an edge in adj, ending at goal
def Walk.Valid(rest: List<&2, U32>, +adj: G.Adj(), +u: U32, +goal: U32) -> Bool:
  match rest:
    case Nil{}:
      U32.is_eq(u, goal)
    case Con{+v, more}:
      Bool.and(Spec.has_edge(adj, u, v), Walk.Valid(more, adj, v, goal))

# path is non-empty, starts at start, ends at goal, and every consecutive step is a real edge in adj
def Path.Valid(+adj: G.Adj(), +start: U32, +goal: U32, path: List<&2, U32>) -> Bool:
  match path:
    case Nil{}:
      False{}
    case Con{+u, rest}:
      Bool.and(U32.is_eq(u, start), Walk.Valid(rest, adj, u, goal))

# Postcondition of an edit step
def Edit.Good(-E: Data, +meta: Dm.Meta<E>, +path: X.Bytes, +bs: X.Bytes, +next: Dm.Meta<E>) -> Type:
  {Dm.Meta.rev(E, next) == U32.inc(Dm.Meta.rev(E, meta)) : U32} &
    {Dm.Meta.kept(E, next) == L.Kept.edit(Dm.Meta.kept(E, meta), path, bs) : L.Kept}

# Any real server edit increments the revision and applies exactly this path and replacement to its kept load. Generalizes edit_advances_revision without requiring an initialized engine.
def Edit.advances(~E: Data, ~step: Dm.Demand<E> -> Dm.Cmd -> Dm.Turn<E>) -> Type:
  @+meta: Dm.Meta<E> -> @sk: Maybe<&1, F.Kept<B.Kept>> -> @cur: Dm.Cursor -> @+path: X.Bytes -> @+bs: X.Bytes ->
  Edit.Good(E, meta, path, bs, Dm.Turn.meta(E, step(Dm.Demand{meta, sk, cur}, Dm.Cmd.edit{path, bs})))

# The proven solver instance delegated to by Dm.Check.*
def DemandSolver() -> Sl.Solver():
  Sp.solver(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps)

# Kept-vs-fresh solver equivalence predicate
def Kept.Compiled(sk: F.Kept<B.Kept>) -> V.Compiled:
  match sk:
    case F.Kept{c, _, _}:
      c

# Two books give the same def for each name, regardless of list order
def Defs.Same(ds1: List<&2, Bk.Def>, ds2: List<&2, Bk.Def>) -> Type:
  @+k: List<&2, Word(8n)> -> {El.Book.get(ds1, k) == El.Book.get(ds2, k) : Maybe<Bk.Def>}

# Two solver instances hold the same defs (by lookup) and the same open names, regardless of list order
def Instance.Same(a: D.Instance, b: D.Instance) -> Type:
  match a b:
    case D.Instance{ds1, open1} D.Instance{ds2, open2}:
      Defs.Same(ds1, ds2) &
        (@+k: List<&2, Word(8n)> -> {Th.Names.has(open1, k) == Th.Names.has(open2, k) : Bool})

def Solver.MatchesFresh(sk: F.Kept<B.Kept>, +ds: List<&2, Bk.Def>, +fuel: U32) -> Type:
  match sk:
    case F.Kept{+c, held, st}:
      Sp.Kept.Represents(B.Kept, F.Kept{c, held, st}, D.Instance{ds, Nil{}}) &
        Instance.Same(V.Compiled.i(c), V.Compiled.i(Kept.Compiled(Dm.Check.compile_kept(Dm.Check.compile(D.Instance{ds, Nil{}}, fuel)))))

def Emit.MatchesFresh(em: Dm.Emitted, old_ds: List<&2, Bk.Def>, old_open: List<&2, X.Bytes>, sk_end: Maybe<&1, F.Kept<B.Kept>>, +fuel: U32) -> Type:
  match em:
    case Dm.Emitted.err{_}:
      Unit
    case Dm.Emitted.ok{+ds}:
      Solver.MatchesFresh(Dm.Solver.sync_book(old_ds, old_open, sk_end, ds, Nil{}, fuel), ds, fuel)

# Two emits give the same defs, or both fail
def Emitted.Same(a: Dm.Emitted, b: Dm.Emitted) -> Type:
  match a b:
    case Dm.Emitted.ok{ds1} Dm.Emitted.ok{ds2}:
      Defs.Same(ds1, ds2)
    case Dm.Emitted.err{_} Dm.Emitted.err{_}:
      Unit
    case _ _:
      Empty

# The error of an emit is true of the program: a fresh load gives this exact text, with its declarations in some order that
# it allows (Fs.Res.Reordered). With more than one mistake in a program, the order decides which one comes first
def Emitted.TrueError(em: Dm.Emitted, fresh: L.Res, +module: Bool, +check_laws: Bool, +stub: Maybe<&2, X.Bytes>) -> Type:
  match em:
    case Dm.Emitted.ok{_}:
      Unit
    case Dm.Emitted.err{why}:
      Sigma<L.Res, r => Sigma<Fs.Res.Reordered(r, fresh), _ =>
        {Dm.Load.emit(r, module, check_laws, stub) == Dm.Emitted.err{why} : Dm.Emitted}>>

# A kept load emits what a fresh one emits, for each way in which the server emits a load (check, synth, compile): the same
# defs, or both fail, and then the error of the kept one is true
def Load.EmitsSame(+kept: L.Res, +fresh: L.Res) -> Type:
  @+module: Bool -> @+check_laws: Bool -> @+stub: Maybe<&2, X.Bytes> ->
    Emitted.Same(Dm.Load.emit(kept, module, check_laws, stub), Dm.Load.emit(fresh, module, check_laws, stub)) &
      Emitted.TrueError(Dm.Load.emit(kept, module, check_laws, stub), fresh, module, check_laws, stub)

def AfterEdits.MatchesFresh(st: Dm.KeptState, fresh_files: L.Files, +final_roots: List<&2, X.Bytes>, +fuel: U32) -> Type:
  match st:
    case Dm.KeptState{+k_end, ds_end, open_end, sk_end}:
      Fs.Res.Equiv(L.Asked.r(L.Front.ask(k_end, final_roots)), L.Fresh(fresh_files, final_roots)) &
        Load.EmitsSame(L.Asked.r(L.Front.ask(k_end, final_roots)), L.Fresh(fresh_files, final_roots)) &
        Emit.MatchesFresh(Dm.Load.emit(L.Asked.r(L.Front.ask(k_end, final_roots)), False{}, True{}, None{}), ds_end, open_end, sk_end, fuel)

# Laws
# ----

# LAW: every path returned by why (G.Path.find) starts at entry, ends at target, and every step is a real edge in adj
law why_path_is_valid:
  for +adj: G.Adj()
  for +start: U32
  for +goal: U32
  for +path: List<&2, U32>
  for h: {G.Path.find(adj, start, goal) == Some{path} : Maybe<&2, List<&2, U32>>}
  {Path.Valid(adj, start, goal, path) == True{} : Bool}

# LAW: cost reports the exact step count (given - left) recorded for each checked def
law cost_reports_recorded_steps:
  for +costs: Nm.Trie<U32>
  for +k: X.Bytes
  for +given: U32
  for +left: U32
  for h: {U32.is_ge(given, left) == True{} : Bool}
  {Dm.Cost.get(Dm.Cost.record(costs, k, given, left), k) == U32.add(Dm.Cost.get(costs, k), U32.sub(given, left)) : U32}

# LAW: every Found answer returned by the server's check delegates to the proven Sl.Solver (Law.Meets)
law check_soundness:
  for +i: D.Instance
  for +batch: List<&2, D.Question>
  for +implied: Contract.ImpliedVerdict
  for s: F.Session<B.Kept>
  for h: Sp.Session.Serves(B.Kept, s, i, batch, implied)
  for +fuel: U32
  for +limits: Contract.Limits
  Contract.GetPageAndNextSessionAndRemainingFuelAndDoneFromSessionAndFuelAndLimits.Sound.Of(
    D.domain(), DemandSolver(), i, batch, implied, s, fuel, limits, Dm.Check.page(s, fuel, limits))

# LAW: every hint returned by the server's check delegates to the proven Sl.Solver (Law.Hints)
law check_hints_sound:
  for +i: D.Instance
  for +batch: List<&2, D.Question>
  for +implied: Contract.ImpliedVerdict
  for s: F.Session<B.Kept>
  for h: Sp.Session.Serves(B.Kept, s, i, batch, implied)
  for +fuel: U32
  for +limits: Contract.Limits
  Sl.Hints.Of(DemandSolver(), V.Page.rows, i, batch, Dm.Check.page(s, fuel, limits))

# LAW: after ANY sequence of (path, bytes) edits, the kept front gives the parse/reach result of a
# fresh load of the resulting files, up to the numbers of the names and the order of the declarations
# (Fs.Res.Equiv), and both results emit the same defs, or both fail and the error of the kept one is
# true (Load.EmitsSame). The kept solver represents the book of the kept result, and holds the same defs
# and open names (Instance.Same) as a fresh solver of this book.
law kept_check_equals_fresh_after_edits:
  for +bundle: X.Bytes
  for +es: List<&2, Dm.EditStep>
  for +final_roots: List<&2, X.Bytes>
  for +fuel: U32
  AfterEdits.MatchesFresh(
    Dm.KeptState.replay(es, Dm.KeptState{Dm.Kept.no_host(L.Kept.first(bundle)), Nil{}, Nil{}, None{}}, fuel),
    Dm.Files.apply_edits(es, L.Kept.f(Dm.Kept.no_host(L.Kept.first(bundle)))),
    final_roots,
    fuel)
