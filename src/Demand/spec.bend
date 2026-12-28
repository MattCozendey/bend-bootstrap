import Base
import ../Shared/shared.bend as Sd
import ../Book/impl.bend as Bk
import ../Compiler/Names/impl.bend as Nm
import ../Front/Term/impl.bend as T
import ../Front/Text/impl.bend as X
import ../Front/Load/impl.bend as L
import ../Front/Load/reach.bend as R
import ../Front/Load/index.bend as I
import ../Front/Parse/state.bend as Ps
import ../Theory/impl.bend as Th
import ../solver_contract/spec.bend as Contract
import ../Solver/spec.bend as D
import ../Solver/Core/solver_laws.bend as Sl
import ../Solver/Core/laws.bend as CL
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

# Kept-vs-fresh solver equivalence predicate
def Kept.Compiled(sk: F.Kept<B.Kept>) -> V.Compiled:
  match sk:
    case F.Kept{c, _, _}:
      c

def Solver.MatchesFresh(sk: F.Kept<B.Kept>, +ds: List<&2, Bk.Def>, +fuel: U32) -> Type:
  match sk:
    case F.Kept{+c, held, st}:
      Sp.Kept.Represents(B.Kept, F.Kept{c, held, st}, D.Instance{ds, Nil{}}) &
        {V.Compiled.i(c) == V.Compiled.i(Kept.Compiled(Dm.Check.compile_kept(Dm.Check.compile(D.Instance{ds, Nil{}}, fuel)))) : D.Instance}

def Emit.MatchesFresh(em: Dm.Emitted, old_ds: List<&2, Bk.Def>, old_open: List<&2, X.Bytes>, sk_end: Maybe<&1, F.Kept<B.Kept>>, +fuel: U32) -> Type:
  match em:
    case Dm.Emitted.err{_}:
      Unit
    case Dm.Emitted.ok{+ds}:
      Solver.MatchesFresh(Dm.Solver.sync_book(old_ds, old_open, sk_end, ds, Nil{}, fuel), ds, fuel)

def AfterEdits.MatchesFresh(st: Dm.KeptState, fresh_files: L.Files, +final_roots: List<&2, X.Bytes>, +fuel: U32) -> Type:
  match st:
    case Dm.KeptState{+k_end, ds_end, open_end, sk_end}:
      {L.Asked.r(L.Front.ask(k_end, final_roots)) == L.Fresh(fresh_files, final_roots) : L.Res} &
        Emit.MatchesFresh(Dm.Load.emit(L.Asked.r(L.Front.ask(k_end, final_roots)), False{}, True{}, None{}), ds_end, open_end, sk_end, fuel)

# What the server is asked, and what a check replies
# -------------------------------------------------

# the server after a turn. A halt ends the session: what is left then has the meta only
def Spec.next(t: Dm.Turn) -> Dm.Demand:
  match t:
    case Dm.Turn.halt{_, meta}:
      Dm.Demand{meta, None{}, Dm.Cursor.none{}}
    case Dm.Turn.do{_, next}:
      next

def Spec.said(t: Dm.Turn) -> X.Bytes:
  match t:
    case Dm.Turn.halt{r, _}:
      r
    case Dm.Turn.do{r, _}:
      r

# the server after the commands cs, from the state d
def Spec.run(cs: List<&2, Dm.Cmd>, d: Dm.Demand) -> Dm.Demand:
  match cs:
    case Nil{}:
      d
    case Con{c, rest}:
      Spec.run(rest, Spec.next(Dm.Server.step(d, c)))

# the source that the server has after the command c, when it had the files f
def Spec.files.step(f: L.Files, c: Dm.Cmd) -> L.Files:
  match c:
    case Dm.Cmd.load{bundle}:
      L.Kept.f(Dm.Kept.no_host(L.Kept.first(bundle)))
    case Dm.Cmd.edit{path, bs}:
      L.Kept.f(Dm.Kept.edit_plain(L.Kept{f, None{}, None{}}, path, bs))
    case _:
      f

def Spec.files.from(cs: List<&2, Dm.Cmd>, f: L.Files) -> L.Files:
  match cs:
    case Nil{}:
      f
    case Con{c, rest}:
      Spec.files.from(rest, Spec.files.step(f, c))

# the source that the server has after the commands cs
def Spec.files(cs: List<&2, Dm.Cmd>) -> L.Files:
  Spec.files.from(cs, L.Kept.f(Dm.Meta.kept_plain(Dm.Meta.open())))

# the name that a file of the namespace ns and the aliases al declares when it writes k
def Spec.name(+al: List<&2, Ps.Alias>, +ns: X.Bytes, +k: X.Bytes) -> X.Bytes:
  Maybe.default(&2, X.Bytes, R.Aliased(al, k), R.Qual(ns, k))

# the name that each declaration of the items declares. A type declares its constructors with it: the first name is its
def Spec.items(xs: List<&2, I.Item>, +al: List<&2, Ps.Alias>, +ns: X.Bytes) -> List<&2, X.Bytes>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{I.Item{_, Nil{}}, rest}:
      Spec.items(rest, al, ns)
    case Con{I.Item{_, Con{I.Decl{k, _}, _}}, rest}:
      Con{Spec.name(al, ns, k), Spec.items(rest, al, ns)}

def Spec.scans.add(is_base: Bool, here: List<&2, X.Bytes>, rest: List<&2, X.Bytes>) -> List<&2, X.Bytes>:
  match is_base:
    case True{}:
      rest
    case False{}:
      List.append(&2, X.Bytes, here, rest)

# the declarations of each file that is not Base
def Spec.scans(fs: List<&2, R.Scan>) -> List<&2, X.Bytes>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{R.Scan{p, +ns, +al, xs, _}, rest}:
      Spec.scans.add(L.Path.is_base(p), Spec.items(xs, al, ns), Spec.scans(rest))

# each name of ks that is not in seen, once, at its first place
def Spec.once(ks: List<&2, X.Bytes>, +seen: List<&2, X.Bytes>) -> List<&2, X.Bytes>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, +rest}:
      Bool.pick(List<&2, X.Bytes> -> List<&2, X.Bytes>, Th.Names.has(seen, k), s => Spec.once(rest, s), s => Con{k, Spec.once(rest, Con{k, s})})(seen)

def Spec.roots.of(m: Maybe<&2, List<&2, L.Step>>) -> List<&2, X.Bytes>:
  match m:
    case None{}:
      Nil{}
    case Some{ss}:
      Spec.once(Spec.scans(L.Steps.scans(ss)), Nil{})

# the roots of check all: each source declaration of the files, by the scan of the front. None when they do not parse
def Spec.roots(f: L.Files) -> List<&2, X.Bytes>:
  Spec.roots.of(L.Files.scans(f))

# the book that a fresh front and emit give for the files f from the roots
def Spec.book(f: L.Files, roots: List<&2, X.Bytes>) -> Dm.Emitted:
  Dm.Load.emit(L.Fresh(f, roots), False{}, True{}, None{})

# one row of a check reply. verdict: the byte, '1' is found
type Spec.Row is Data:
  Spec.Row{verdict: Word(8n), name: X.Bytes, hints: List<&2, X.Bytes>}

def Spec.u32(+x: U32, r: X.Bytes) -> X.Bytes:
  Con{Sd.Byte.from_u32(x), Con{Sd.Byte.from_u32(U32.shrn(x, 8n)), Con{Sd.Byte.from_u32(U32.shrn(x, 16n)), Con{Sd.Byte.from_u32(U32.shrn(x, 24n)), r}}}}

# a length, then the bytes
def Spec.text(+bs: X.Bytes, r: X.Bytes) -> X.Bytes:
  Spec.u32(U32.from_nat(List.length(&2, Word(8n), bs)), List.append(&2, Word(8n), bs, r))

def Spec.texts(ts: List<&2, X.Bytes>, r: X.Bytes) -> X.Bytes:
  match ts:
    case Nil{}:
      r
    case Con{t, rest}:
      Spec.text(t, Spec.texts(rest, r))

def Spec.rows(rows: List<&2, Spec.Row>, r: X.Bytes) -> X.Bytes:
  match rows:
    case Nil{}:
      r
    case Con{Spec.Row{v, name, +hints}, rest}:
      Con{v, Spec.text(name, Spec.u32(U32.from_nat(List.length(&2, X.Bytes, hints)), Spec.texts(hints, Spec.rows(rest, r))))}

# the bytes of a check reply: 'R', done, the fuel left, the fuel spent, the number of rows, the rows
def Spec.reply(done: Bool, left: U32, spent: U32, +rows: List<&2, Spec.Row>) -> X.Bytes:
  Con{Sd.Byte.from_u32(82), Con{Sd.Byte.from_u32(Bool.pick(U32, done, 1, 0)), Spec.u32(left, Spec.u32(spent, Spec.u32(U32.from_nat(List.length(&2, Spec.Row, rows)), Spec.rows(rows, Nil{}))))}}

def Spec.names(rows: List<&2, Spec.Row>) -> List<&2, X.Bytes>:
  match rows:
    case Nil{}:
      Nil{}
    case Con{Spec.Row{_, name, _}, rest}:
      Con{name, Spec.names(rest)}

def Spec.all_found(rows: List<&2, Spec.Row>) -> Data:
  match rows:
    case Nil{}:
      Unit
    case Con{Spec.Row{v, _, _}, rest}:
      Sigma<&2, &2, {v == Sd.Byte.from_u32(49) : Word(8n)}, _ => Spec.all_found(rest)>

# reply is a check reply with one row for each of the names ks, in their order; and when it is done and each row is found,
# Then holds
def Spec.Told(reply: X.Bytes, ks: List<&2, X.Bytes>, Then: Type) -> Type:
  Sigma<Bool, done => Sigma<U32, left => Sigma<U32, spent => Sigma<List<&2, Spec.Row>, rows =>
    Sigma<{reply == Spec.reply(done, left, spent, rows) : X.Bytes}, _ =>
      {done == True{} : Bool} -> Sigma<{Spec.names(rows) == ks : List<&2, X.Bytes>}, _ => Spec.all_found(rows) -> Then>>>>>>

# ds is a good book: each def is typed and live in it, and no name is there twice
def Spec.Good(+ds: List<&2, Bk.Def>) -> Type:
  Sigma<D.Defs.Good(ds, 0n, ds), _ => CL.Defs.Distinct(ds)>

# a reply with rows ('R', then tail) to check all, for a server with the files f
def Spec.Answers.all(+reply: X.Bytes, +f: L.Files) -> Type:
  @tail: X.Bytes -> {reply == Con{Sd.Byte.from_u32(82), tail} : X.Bytes} ->
    Sigma<List<&2, Bk.Def>, ds => Sigma<{Spec.book(f, Spec.roots(f)) == Dm.Emitted.ok{ds} : Dm.Emitted}, _ =>
      Spec.Told(reply, Sl.Defs.names(ds), Spec.Good(ds))>>

# Laws
# ----

# the part of ds with the names ks: it has the def k, it names no def outside of itself, and it is a good book of its own
def Spec.Part(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +k: X.Bytes) -> Type:
  Sigma<{Th.Names.has(ks, k) == True{} : Bool}, _ => Sigma<{Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}, _ =>
    Sigma<{Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, _ => Spec.Good(D.Defs.keep(ds, ks))>>>

# a reply with rows to check cone of target, for a server with the files f
def Spec.Answers.cone(+reply: X.Bytes, +f: L.Files, +target: X.Bytes) -> Type:
  @tail: X.Bytes -> {reply == Con{Sd.Byte.from_u32(82), tail} : X.Bytes} ->
    Sigma<List<&2, Bk.Def>, ds => Sigma<List<&2, X.Bytes>, roots => Sigma<{Spec.book(f, roots) == Dm.Emitted.ok{ds} : Dm.Emitted}, _ =>
      Sigma<List<&2, X.Bytes>, ks => Spec.Told(reply, ks, Spec.Part(ds, ks, Dm.Kernel.name(target, Dm.Defs.trie(ds, Nm.Trie.empty{}))))>>>>

# the state that a server opens in. It takes a value: with a name in its place, no check has to build the server
def Spec.open(u: Unit) -> Dm.Demand:
  match u:
    case Unit{}:
      Dm.Demand.open()

# LAW: from any state of the server, a check all that replies with rows has one row for each def of the book of the current
# source, and when it is done and each row is found, that book is good

law check_all_found_is_good:
  for +u: Unit
  for +cs: List<&2, Dm.Cmd>
  for +target: X.Bytes
  for +fuel: U32
  Spec.Answers.all(Spec.said(Dm.Server.step(Spec.run(cs, Spec.open(u)), Dm.Cmd.check{Dm.Scope.all{}, target, fuel})), Spec.files(cs))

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

# LAW: after ANY sequence of (path, bytes) edits, the kept front and kept solver produce the
# exact same parse/reach result and exact same solver instance (ordered book + representation
# invariant) as a fresh load of the resulting files.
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

law check_cone_found_is_good:
  for +u: Unit
  for +cs: List<&2, Dm.Cmd>
  for +target: X.Bytes
  for +fuel: U32
  Spec.Answers.cone(Spec.said(Dm.Server.step(Spec.run(cs, Spec.open(u)), Dm.Cmd.check{Dm.Scope.cone{}, target, fuel})), Spec.files(cs), target)
