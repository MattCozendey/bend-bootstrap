import Base
import ../Compiler/Names/impl.bend as Nm
import ../Front/Term/impl.bend as T
import ../Front/Text/impl.bend as X
import ../Front/Load/impl.bend as L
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
  Spec.has_u32(Maybe.default(&2, List<&2, U32>, T.Tab.get(List<&2, U32>, adj, u), Nil{}), v)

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
def Edit.Good(+meta: Dm.Meta, +path: X.Bytes, +bs: X.Bytes, +next: Dm.Meta) -> Type:
  {Dm.Meta.rev(next) == U32.inc(Dm.Meta.rev(meta)) : U32} &
    {Dm.Meta.kept(next) == L.Kept.edit(Dm.Meta.kept(meta), path, bs) : L.Kept}

# The proven solver instance delegated to by Dm.Check.*
def DemandSolver() -> Sl.Solver():
  Sp.solver(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps)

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

# LAW: edit increments rev and updates L.Kept via L.Kept.edit
law edit_advances_revision:
  for +meta: Dm.Meta
  for sk: Maybe<&1, F.Kept<B.Kept>>
  for cur: Dm.Cursor
  for +path: X.Bytes
  for +bs: X.Bytes
  Edit.Good(meta, path, bs, Dm.Turn.meta(Dm.Server.step(Dm.Demand{meta, sk, cur}, Dm.Cmd.edit{path, bs})))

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
