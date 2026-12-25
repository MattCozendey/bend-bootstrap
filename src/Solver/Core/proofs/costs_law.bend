import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
import ../solver_laws.bend as Sl
import ../proposal.bend as Pr
import ../solver.bend as V
import ../search.bend as F
import ../solver_spec.bend as Sp
import ./checks_go.bend as Go
import ./checks_state.bend as St
import ./costs_core.bend as Cc
import ./costs_say.bend as Cy
import ./solver_core.bend as Co
import ./solver_free.bend as Fr
import ./solver_page.bend as P
import ./solver_rows.bend as Rw
import ./solver_say.bend as Y
import ./solver_seen.bend as Se
import ./solver_went.bend as Wt

# Law.Costs: what a page says of the price is so
# ==============================================

def Name() -> Data:
  List<&2, Word(8n)>

def Tries() -> Data:
  List<&2, V.Tried>

def Turns() -> Data:
  List<&2, V.Turn>

# The core
# --------

def Worked(c: V.Compiled, +fuel: U32, +q: S.Question) -> V.Compiled:
  P.Paid.c(V.Compiled.work(c, fuel, [q], False{}))

def Fuel(+k: Name(), +n: U32, c: V.Compiled, +q: S.Question, +room: Bool) -> Type:
  Y.Told(Sl.News.cost{k, n}, V.Say.of(c, q, room))

# what the core says after it worked with some fuel
type Costs<-c: V.Compiled, -i: S.Instance, -q: S.Question, -k: Name(), -units: U32> is Type:
  Costs{
    fair: Sl.Fair(i, q, units),
    whole: @room: Bool -> @j: Name() -> @more: U32 -> Fuel(j, more, Worked(c, units, q), q, room) -> Empty,
    part: @paid: U32 -> @left: U32 -> {U32.is_zero(left) == False{} : Bool} -> {U32.to_nat(units) == Nat.add(U32.to_nat(paid), U32.to_nat(left)) : Nat} -> @room: Bool -> Fuel(k, left, Worked(c, paid, q), q, room)}

def With(+i: S.Instance, +t: V.Tried, +u: V.Tried, +more: Tries(), +turns: Turns()) -> V.Compiled:
  V.Compiled{i, Sp.Names.marked(i), Co.Bad(i), Co.Whole(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), u, more, turns}

def worked_is(+i: S.Instance, +t: V.Tried, +more: Tries(), +turns: Turns(), +fuel: U32, +q: S.Question) -> {Worked(Co.At(i, t, more, turns), fuel, q) == With(i, t, Cc.Work(U32.to_nat(fuel), t, i, q), more, turns) : V.Compiled}:
  +names = Sp.Names.marked(i)
  +over = V.Open.over(Sl.Instance.open(i), V.Tried.x(t))
  St.paid_t(V.Work.all(U32.to_nat(fuel), t, i, names, over, [q], False{}), i, names, Co.Bad(i), Co.Whole(i), over, more, turns, fuel)

def after_ok(+i: S.Instance, -fuel: U32, -fuel2: U32, +t: V.Tried, +u: V.Tried, +more: Tries(), +turns: Turns(), w: Rw.Went<i, Co.At(i, t, more, turns), fuel, With(i, t, u, more, turns), fuel2>) -> Sp.Tried.Ok(i, u):
  match w:
    case Rw.Went{Sp.Compiled.Of{_, _, _, _, _, _, tt, _, _}, _, _}:
      tt

def work_ok(+i: S.Instance, +t: V.Tried, +more: Tries(), +turns: Turns(), +q: S.Question, +fuel: U32, eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Old.Instance.book(i)) : List<&2, Bk.Term>}, tt: Sp.Tried.Ok(i, t),
  ts: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t)), us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u))) -> Sp.Tried.Ok(i, Cc.Work(U32.to_nat(fuel), t, i, q)):
  +c = Co.At(i, t, more, turns)
  +f2 = P.Paid.fuel(V.Compiled.work(c, fuel, [q], False{}))
  after_ok(i, fuel, f2, t, Cc.Work(U32.to_nat(fuel), t, i, q), more, turns, (%worked_is(i, t, more, turns, fuel, q) : Rw.Went<i, c, fuel, _, f2>; Wt.core_ok(i, c, Sp.Compiled.Of{{==}, {==}, {==}, eg, {==}, {==}, tt, ts, us}, fuel, [q], False{})))

def whole_at(+i: S.Instance, +t: V.Tried, +more: Tries(), +turns: Turns(), +q: S.Question, +k: Name(), +units: U32, +eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Old.Instance.book(i)) : List<&2, Bk.Term>}, +tt: Sp.Tried.Ok(i, t),
  +ts: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t)), +us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)), p: Cy.Priced<Cc.Asked(i, q), t, i, more, k, units>, +room: Bool, +j: Name(), +m: U32, l: Fuel(j, m, Worked(Co.At(i, t, more, turns), units, q), q, room)) -> Empty:
  +u = Cc.Work(U32.to_nat(units), t, i, q)
  Cc.paid(Empty, i, q, t, tt, more, k, units, p, more, j, m, Cy.says_back(Cc.Asked(i, q), i, Co.Whole(i), u, more, turns, room, j, m, us, work_ok(i, t, more, turns, q, units, eg, tt, ts, us),
    (%worked_is(i, t, more, turns, units, q) : Fuel(j, m, _, q, room); l)))

def part_at(+i: S.Instance, +t: V.Tried, +more: Tries(), +turns: Turns(), +q: S.Question, +k: Name(), +units: U32, +eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Old.Instance.book(i)) : List<&2, Bk.Term>}, +tt: Sp.Tried.Ok(i, t),
  +ts: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t)), +us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)), p: Cy.Priced<Cc.Asked(i, q), t, i, more, k, units>, +paid: U32, +left: U32, nz: {U32.is_zero(left) == False{} : Bool}, e: {U32.to_nat(units) == Nat.add(U32.to_nat(paid), U32.to_nat(left)) : Nat}, +room: Bool) ->
  Fuel(k, left, Worked(Co.At(i, t, more, turns), paid, q), q, room):
  +u = Cc.Work(U32.to_nat(paid), t, i, q)
  %Equal.sym(V.Compiled, Worked(Co.At(i, t, more, turns), paid, q), With(i, t, u, more, turns), worked_is(i, t, more, turns, paid, q)) : Fuel(k, left, _, q, room)
  Cy.says_in(Cc.Asked(i, q), u, i, Co.Whole(i), more, turns, room, k, left, work_ok(i, t, more, turns, q, paid, eg, tt, ts, us), Cc.part(i, q, t, tt, more, k, units, p, U32.to_nat(paid), left, nz, e))

def costs_at(+i: S.Instance, +t: V.Tried, +more: Tries(), +turns: Turns(), +q: S.Question, +room0: Bool, +k: Name(), +units: U32, +eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Old.Instance.book(i)) : List<&2, Bk.Term>}, +tt: Sp.Tried.Ok(i, t),
  +ts: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t)), +us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)), l: Fuel(k, units, Co.At(i, t, more, turns), q, room0)) -> Costs<Co.At(i, t, more, turns), i, q, k, units>:
  +p = Cy.says_back(Cc.Asked(i, q), i, Co.Whole(i), t, more, turns, room0, k, units, us, tt, l)
  Costs{Cc.fair(i, q, t, eg, tt, more, k, units, p), +room => +j => +m => l => whole_at(i, t, more, turns, q, k, units, eg, tt, ts, us, p, room, j, m, l), +paid => +left => nz => e => +room => part_at(i, t, more, turns, q, k, units, eg, tt, ts, us, p, paid, left, nz, e, room)}

def Goal(+i: S.Instance, +q: S.Question, +room: Bool, +k: Name(), +units: U32, c: V.Compiled) -> Type:
  Fuel(k, units, c, q, room) -> Costs<c, i, q, k, units>

def costs(+i: S.Instance, c: V.Compiled, r: Sp.Represents(c, i), +q: S.Question, +room: Bool, +k: Name(), +units: U32) -> Goal(i, q, room, k, units, c):
  match c r:
    case V.Compiled{+j, +names, +bad, +whole, +over, +t, +more, +turns} Sp.Compiled.Of{ei, +en, eb, eg, ew, eo, tt, ts, us}:
      +m = Sp.Names.marked(i)
      %Equal.sym(S.Instance, j, i, ei) : Goal(i, q, room, k, units, V.Compiled{_, names, bad, whole, over, t, more, turns})
      %Equal.sym(List<&2, Sl.Hint>, bad, V.Hints.bad(Old.Instance.book(i), names), eb) : Goal(i, q, room, k, units, V.Compiled{i, names, _, whole, over, t, more, turns})
      %Equal.sym(Bool, whole, V.Names.marked(Sl.Instance.open(i), names), ew) : Goal(i, q, room, k, units, V.Compiled{i, names, V.Hints.bad(Old.Instance.book(i), names), _, over, t, more, turns})
      %Equal.sym(Nm.Trie<Bool>, over, V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), eo) : Goal(i, q, room, k, units, V.Compiled{i, names, V.Hints.bad(Old.Instance.book(i), names), V.Names.marked(Sl.Instance.open(i), names), _, t, more, turns})
      %Equal.sym(Nm.Trie<Bool>, names, m, en) : Goal(i, q, room, k, units, V.Compiled{i, _, V.Hints.bad(Old.Instance.book(i), _), V.Names.marked(Sl.Instance.open(i), _), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), t, more, turns})
      l => costs_at(i, t, more, turns, q, room, k, units, eg, tt, ts, us, l)

# The first page of the one question
# ----------------------------------

def step_is(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, p: V.Paid, -held: P.Held(X), -q: S.Question) ->
  {P.Work(~X, ~make, ~edit, ~propose, ~steps, p, held, [q], False{}) == F.Step{P.Paid.c(p), held, P.Paid.fuel(p), False{}} : F.Step<X>}:
  match p:
    case V.Paid{_, _}:
      {==}

# with any fuel, the first page lists what the core says after its work
def first(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, -held: P.Held(X), +q: S.Question, +fuel: U32, +limits: Contract.Limits, -Q: V.Page -> Type,
  h: Q(P.The(P.Seen(Worked(c, fuel, q), [q], limits), [q], 0n, limits))) -> Fr.First(~X, ~make, ~edit, ~propose, ~steps, c, held, q, fuel, limits, Q):
  +p = V.Compiled.work(c, fuel, [q], False{})
  +c2 = P.Paid.c(p)
  +f2 = P.Paid.fuel(p)
  %Equal.sym(P.Solved(X), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, [q], [q], 0n, False{}}, held}, fuel, limits), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, p, held, [q], False{}), [q], [q], 0n, False{}, limits), P.paged(~X, ~make, ~edit, ~propose, ~steps, c, held, [q], [q], 0n, False{}, fuel, limits)) :
    Fr.First.Of(~X, ~make, ~edit, ~propose, ~steps, _, Q)
  %Equal.sym(F.Step<X>, P.Work(~X, ~make, ~edit, ~propose, ~steps, p, held, [q], False{}), F.Step{c2, held, f2, False{}}, step_is(~X, ~make, ~edit, ~propose, ~steps, p, held, q)) : Fr.First.Of(~X, ~make, ~edit, ~propose, ~steps, P.After(X, _, [q], [q], 0n, False{}, limits), Q)
  P.after(X, c2, held, f2, False{}, [q], [q], 0n, False{}, limits, x => Fr.First.Of(~X, ~make, ~edit, ~propose, ~steps, x, Q),
    P.on_page(~X, ~make, ~edit, ~propose, ~steps, S.Questions.drop(P.Limits.m(limits), [q]), P.Seen(c2, [q], limits), held, [q], Nat.add(0n, P.Limits.m(limits)), False{}, P.The(P.Seen(c2, [q], limits), [q], 0n, limits), f2, Q, s => Fr.Nothing(X, s), h))

# what the first page tells, c says
def page_back(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, +q: S.Question, +limits: Contract.Limits, allowed: Sl.Some.Allowed(Contract.Limits.max_answers_per_page(limits)), +n: Sl.News,
  h: Y.News.On(~X, ~make, ~edit, ~propose, ~steps, P.The(P.Seen(c, [q], limits), [q], 0n, limits), 0n, n)) -> Y.Told(n, V.Say.of(c, q, P.Limits.room(limits))):
  %Se.seen_same(c, P.Limits.m(limits), q, P.Limits.room(limits)) : Y.Told(n, _)
  Fr.on_say(P.The(P.Seen(c, [q], limits), [q], 0n, limits), 0n, n, V.Say.of(P.Seen(c, [q], limits), q, P.Limits.room(limits)), Fr.one_said(P.Seen(c, [q], limits), q, limits, allowed), Y.tells(~X, ~make, ~edit, ~propose, ~steps, n, P.The(P.Seen(c, [q], limits), [q], 0n, limits), 0n, h))

# and what c says, the page tells
def page_tells(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, +q: S.Question, +limits: Contract.Limits, allowed: Sl.Some.Allowed(Contract.Limits.max_answers_per_page(limits)), +n: Sl.News,
  h: Y.Told(n, V.Say.of(c, q, P.Limits.room(limits)))) -> Y.News.On(~X, ~make, ~edit, ~propose, ~steps, P.The(P.Seen(c, [q], limits), [q], 0n, limits), 0n, n):
  Y.tell(~X, ~make, ~edit, ~propose, ~steps, n, P.The(P.Seen(c, [q], limits), [q], 0n, limits), 0n, V.Say.of(P.Seen(c, [q], limits), q, P.Limits.room(limits)), Fr.one_said(P.Seen(c, [q], limits), q, limits, allowed),
    (%Equal.sym(V.Say, V.Say.of(P.Seen(c, [q], limits), q, P.Limits.room(limits)), V.Say.of(c, q, P.Limits.room(limits)), Se.seen_same(c, P.Limits.m(limits), q, P.Limits.room(limits))) : Y.Told(n, _); h))

# The law
# -------

def Says(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +k: Name(), +units: U32, i: S.Instance, q: S.Question, c: F.Kept<X>) -> Type:
  Sigma<
    Sl.Fair(i, q, units),
    _ => Sigma<
      Sl.First(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), c, q, units, page => @j: Name() -> @more: U32 -> Sl.Hinted(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, page, 0n, Sl.Hint.fuel{j, more}) -> Empty),
      _ => @paid: U32 -> @left: U32 -> {U32.is_zero(left) == False{} : Bool} -> {U32.to_nat(units) == Nat.add(U32.to_nat(paid), U32.to_nat(left)) : Nat} ->
        Sl.First(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), c, q, paid, page => Sl.Hinted(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, page, 0n, Sl.Hint.fuel{k, left}))>>

def says_of(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +k: Name(), +units: U32, +i: S.Instance, +q: S.Question, +c: V.Compiled, -held: P.Held(X), x: Costs<c, i, q, k, units>) ->
  Says(~X, ~make, ~edit, ~propose, ~steps, k, units, i, q, F.Kept{c, held}):
  match x:
    case Costs{fair, whole, part}:
      Tuple{fair, Tuple{
        +limits => +allowed => first(~X, ~make, ~edit, ~propose, ~steps, c, held, q, units, limits, page => @j: Name() -> @more: U32 -> Sl.Hinted(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, page, 0n, Sl.Hint.fuel{j, more}) -> Empty,
          +j => +more => h => whole(P.Limits.room(limits), j, more, page_back(~X, ~make, ~edit, ~propose, ~steps, Worked(c, units, q), q, limits, allowed, Sl.News.cost{j, more}, h))),
        +paid => +left => nz => e => +limits => +allowed => first(~X, ~make, ~edit, ~propose, ~steps, c, held, q, paid, limits, page => Sl.Hinted(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, page, 0n, Sl.Hint.fuel{k, left}),
          page_tells(~X, ~make, ~edit, ~propose, ~steps, Worked(c, paid, q), q, limits, allowed, Sl.News.cost{k, left}, part(paid, left, nz, e, P.Limits.room(limits))))}}

def kept(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, -fuel: U32, -fuel2: U32, +i: S.Instance, -c0: V.Compiled, +d: V.Compiled, w: Rw.Went<i, c0, fuel, d, fuel2>, s2: F.Session<X>, +batch: List<&2, S.Question>, nx: Rw.Next(X, batch, d, s2), +next: Nat, +limits: Contract.Limits,
  +at: Nat, +q: S.Question, eq: P.At(batch, at, q), +k: Name(), +units: U32, t: Y.News.On(~X, ~make, ~edit, ~propose, ~steps, P.The(d, S.Questions.drop(next, batch), next, limits), at, Sl.News.cost{k, units}), c: F.Kept<X>, -left: List<&2, S.Question>, e: {F.Solver.end(~X, s2) == Tuple{c, left} : F.Kept<X> & List<&2, S.Question>}) ->
  Says(~X, ~make, ~edit, ~propose, ~steps, k, units, i, q, c):
  match w c:
    case Rw.Went{r, _, _} F.Kept{+c, held}:
      says_of(~X, ~make, ~edit, ~propose, ~steps, k, units, i, q, c, held, (%Fr.back_c(X, s2, batch, d, c, held, left, nx, e) : Costs<_, i, q, k, units>;
        costs(i, d, r, q, P.Limits.room(limits), k, units, Fr.told_back(~X, ~make, ~edit, ~propose, ~steps, d, batch, next, limits, at, q, eq, Sl.News.cost{k, units}, t))))

def law_costs(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32) -> Sl.Law.Costs(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows):
  +k => +units => +i => +batch => implied => s => h => +fuel => +limits => Wt.page(~X, ~make, ~edit, ~propose, ~steps, s, i, batch, implied, h, fuel, limits,
    x => Sl.Said.Then.Of(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, Sl.News.cost{k, units}, batch, x, q => _ => c => Says(~X, ~make, ~edit, ~propose, ~steps, k, units, i, q, c)),
    c0 => again => +next => r => _ => +d => fuel2 => w => s2 => done => nx => +at => +q => eq => t => c => left => e =>
      kept(~X, ~make, ~edit, ~propose, ~steps, fuel, fuel2, i, c0, d, w, s2, batch, nx, next, limits, at, q, eq, k, units, t, c, left, e))
