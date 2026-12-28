import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../proposal.bend as Pr
import ../solver.bend as V
import ../search.bend as F
import ../solver_spec.bend as Sp

# A page, and Law.Answers
# =======================

# What a page is
# --------------

def Paid.c(p: V.Paid) -> V.Compiled:
  match p:
    case V.Paid{c, _}:
      c

def Paid.fuel(p: V.Paid) -> U32:
  match p:
    case V.Paid{_, fuel}:
      fuel

def Limits.room(l: Contract.Limits) -> Bool:
  Bool.not(U32.is_zero(Contract.Limits.max_witnesses_per_answer(l)))

def Limits.m(l: Contract.Limits) -> Nat:
  U32.to_nat(Contract.Limits.max_answers_per_page(l))

def Held(X: Type) -> Type:
  Maybe<&1, F.Held<X>>

def Solved(X: Type) -> Type:
  Contract.Solved<V.Page, F.Session<X>>

# The compiled instance after the work of a page: first the core, then the turns of the search
def Work(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, p: V.Paid, held: Held(X), batch: List<&2, D.Question>, again: Bool) -> F.Step<X>:
  match p:
    case V.Paid{c, +fuel}:
      F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, again, U32.to_nat(fuel), c, held, batch, fuel)

# the page of a session after its work. st: the core that stays after it
def After(-X: Type, s: F.Step<X>, +batch: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, again: Bool, limits: Contract.Limits, st: V.Stay) -> Solved(X):
  match limits:
    case Contract.Limits{answers, witnesses, _, _}:
      F.Solver.page.of(X, s, U32.to_nat(answers), Bool.not(U32.is_zero(witnesses)), batch, left, next, again, st)

# the work of the core, for a session with the core that stays st
def Ran(c: V.Compiled, +fuel: U32, qs: List<&2, D.Question>, again: Bool, st: V.Stay) -> V.Paid:
  Pair.fst(V.Paid, V.Stay, V.Compiled.work(c, fuel, qs, again, st))

def Stays(c: V.Compiled, +fuel: U32, qs: List<&2, D.Question>, again: Bool, st: V.Stay) -> V.Stay:
  Pair.snd(V.Paid, V.Stay, V.Compiled.work(c, fuel, qs, again, st))

def paid(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, r: V.Paid & V.Stay, -held: Held(X), +batch: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, +again: Bool, +m: Nat, +room: Bool) ->
  {F.Solver.page.paid(~X, ~make, ~edit, ~propose, ~steps, r, held, m, room, batch, left, next, again) == F.Solver.page.of(X, Work(~X, ~make, ~edit, ~propose, ~steps, Pair.fst(V.Paid, V.Stay, r), held, batch, again), m, room, batch, left, next, again, Pair.snd(V.Paid, V.Stay, r)) : Solved(X)}:
  match r:
    case (V.Paid{c, fuel}, st):
      {==}

def paged(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, -held: Held(X), +batch: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, +again: Bool, +fuel: U32, limits: Contract.Limits, st: V.Stay) ->
  {F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, batch, left, next, again}, held, st}, fuel, limits) == After(X, Work(~X, ~make, ~edit, ~propose, ~steps, Ran(c, fuel, batch, again, st), held, batch, again), batch, left, next, again, limits, Stays(c, fuel, batch, again, st)) : Solved(X)}:
  match limits:
    case Contract.Limits{answers, witnesses, _, _}:
      paid(~X, ~make, ~edit, ~propose, ~steps, V.Compiled.work(c, fuel, batch, again, st), held, batch, left, next, again, U32.to_nat(answers), Bool.not(U32.is_zero(witnesses)))

# R holds of a page, when it holds of the page after each work. The core that stays is linear, so a proof splits the
# work once, and the next session gets the core that the work left
def paid_on(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, r: V.Paid & V.Stay, -held: Held(X), -batch: List<&2, D.Question>, -left: List<&2, D.Question>, -next: Nat, -again: Bool, -m: Nat, -room: Bool, -R: Solved(X) -> Type,
  go: @p: V.Paid -> @st: V.Stay -> R(F.Solver.page.of(X, Work(~X, ~make, ~edit, ~propose, ~steps, p, held, batch, again), m, room, batch, left, next, again, st))) ->
  R(F.Solver.page.paid(~X, ~make, ~edit, ~propose, ~steps, r, held, m, room, batch, left, next, again)):
  match r:
    case (V.Paid{c, fuel}, st):
      go(V.Paid{c, fuel}, st)

def paging(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, c: V.Compiled, -held: Held(X), +batch: List<&2, D.Question>, -left: List<&2, D.Question>, -next: Nat, +again: Bool, fuel: U32, limits: Contract.Limits, st: V.Stay, -R: Solved(X) -> Type,
  go: @p: V.Paid -> @st: V.Stay -> R(After(X, Work(~X, ~make, ~edit, ~propose, ~steps, p, held, batch, again), batch, left, next, again, limits, st))) ->
  R(F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, batch, left, next, again}, held, st}, fuel, limits)):
  match limits:
    case Contract.Limits{answers, witnesses, a, b}:
      paid_on(~X, ~make, ~edit, ~propose, ~steps, V.Compiled.work(c, fuel, batch, again, st), held, batch, left, next, again, U32.to_nat(answers), Bool.not(U32.is_zero(witnesses)), R, go)

# The page that lists what c says
def The(c: V.Compiled, left: List<&2, D.Question>, next: Nat, +limits: Contract.Limits) -> V.Page:
  V.Page{next, V.Says.of(Limits.m(limits), left, c, Limits.room(limits))}

# the compiled instance after the looks at the questions of a page
def Seen(c: V.Compiled, left: List<&2, D.Question>, limits: Contract.Limits) -> V.Compiled:
  V.Compiled.glance(c, Limits.m(limits), left)

# what a page and the session after it are, when c and held are what the work and the looks left
def Given(-X: Type, c: V.Compiled, held: Held(X), +batch: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, again: Bool, +limits: Contract.Limits, fuel: U32, st: V.Stay) -> Solved(X):
  +c = c
  F.Solved.held(X, V.Session.of(D.Questions.drop(Limits.m(limits), left), c, batch, Nat.add(next, Limits.m(limits)), again, The(c, left, next, limits), fuel), held, st)

# R holds of a step, when it holds of each one. The value of the proposer is linear, so a proof looks at it once
def each(-X: Type, s: F.Step<X>, -R: F.Step<X> -> Type, go: @c: V.Compiled -> @held: Held(X) -> @fuel: U32 -> @more: Bool -> R(F.Step{c, held, fuel, more})) -> R(s):
  match s:
    case F.Step{c, held, fuel, more}:
      go(c, held, fuel, more)

# the page after a step
def after(-X: Type, -c: V.Compiled, -held: Held(X), -fuel: U32, -more: Bool, -batch: List<&2, D.Question>, -left: List<&2, D.Question>, -next: Nat, -again: Bool, limits: Contract.Limits, -st: V.Stay, -R: Solved(X) -> Type,
  h: R(Given(X, Seen(c, left, limits), held, batch, left, next, again, limits, fuel, st))) -> R(After(X, F.Step{c, held, fuel, more}, batch, left, next, again, limits, st)):
  match limits:
    case Contract.Limits{a, b, cs, ks}:
      h

# Positions
# ---------

def At(qs: List<&2, D.Question>, j: Nat, q: D.Question) -> Data:
  {D.question_at(qs, j) == Some{q} : Maybe<&1, D.Question>}

def no_question(-G: Type, -q: D.Question, h: {None{} == Some{q} : Maybe<&1, D.Question>}) -> G:
  K.ff(G, Equal.cong(Maybe<&1, D.Question>, Bool, m => Maybe.is_some(&1, D.Question, m), None{}, Some{q}, h))

# the question at j is on the page, or among the ones after it
type Turn<-m: Nat, -qs: List<&2, D.Question>, -j: Nat, -q: D.Question, -c: V.Compiled, -room: Bool> is Data:
  Turn.here{lt: {Nat.is_lt(j, m) == True{} : Bool}, e: {List.get(&2, V.Say, V.Says.of(m, qs, c, room), j) == Some{V.Say.of(c, q, room)} : Maybe<&2, V.Say>}}
  Turn.later{k: Nat, ej: {j == Nat.add(m, k) : Nat}, e: At(D.Questions.drop(m, qs), k, q)}

def turn_succ(m: Nat, -x: D.Question, -qs: List<&2, D.Question>, -j: Nat, -q: D.Question, -c: V.Compiled, -room: Bool, t: Turn<m, qs, j, q, c, room>) ->
  Turn<1n+m, Con{x, qs}, 1n+j, q, c, room>:
  match t:
    case Turn.here{lt, e}:
      Turn.here{lt, e}
    case Turn.later{+k, ej, e}:
      Turn.later{k, Equal.cong(Nat, Nat, n => 1n+n, j, Nat.add(m, k), ej), e}

def say_of(m: Maybe<&1, D.Question>, c: V.Compiled, room: Bool) -> Maybe<&2, V.Say>:
  match m:
    case Some{q}:
      Some{V.Say.of(c, q, room)}
    case None{}:
      None{}

def drop_zero(qs: List<&2, D.Question>) -> {D.Questions.drop(0n, qs) == qs : List<&2, D.Question>}:
  match qs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def some_say(-x: D.Question, -q: D.Question, +c: V.Compiled, +room: Bool, h: {Some{x} == Some{q} : Maybe<&1, D.Question>}) ->
  {Some{V.Say.of(c, x, room)} == Some{V.Say.of(c, q, room)} : Maybe<&2, V.Say>}:
  Equal.cong(Maybe<&1, D.Question>, Maybe<&2, V.Say>, m => say_of(m, c, room), Some{x}, Some{q}, h)

def turn(+m: Nat, qs: List<&2, D.Question>, +j: Nat, -q: D.Question, +c: V.Compiled, +room: Bool, h: At(qs, j, q)) -> Turn<m, qs, j, q, c, room>:
  match m qs j:
    case 0n +qs j:
      Turn.later{j, {==}, (%Equal.sym(List<&2, D.Question>, D.Questions.drop(0n, qs), qs, drop_zero(qs)) : At(_, j, q)
        h)}
    case 1n+m Nil{} _:
      no_question(Turn<1n+m, Nil{}, j, q, c, room>, q, h)
    case 1n+m Con{+x, rest} 0n:
      Turn.here{{==}, some_say(x, q, c, room, h)}
    case 1n+m Con{x, rest} 1n+j:
      turn_succ(m, x, rest, j, q, c, room, turn(m, rest, j, q, c, room, h))

def says_at(-ys: List<&2, V.Say>, from: Nat, -j: Nat) -> {V.Says.at(ys, from, Nat.add(from, j)) == List.get(&2, V.Say, ys, j) : Maybe<&2, V.Say>}:
  match from:
    case 0n:
      {==}
    case 1n+f:
      says_at(ys, f, j)

# Law.Answers
# -----------

def Answered.On(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, at: Nat, p: V.Page) -> Type:
  Contract.Answered(D.domain(), Sp.solver(~X, ~make, ~edit, ~propose, ~steps), p, at)

def Pages(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, n: Nat, s: F.Session<X>, fuel: U32, limits: Contract.Limits, at: Nat) -> Type:
  Sl.Pages.Say(n, Sp.solver(~X, ~make, ~edit, ~propose, ~steps), s, fuel, limits, p => Answered.On(~X, ~make, ~edit, ~propose, ~steps, at, p))

def answered(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, -ys: List<&2, V.Say>, next: Nat, -j: Nat, y: V.Say, -at: Nat, ea: {at == Nat.add(next, j) : Nat}, e: {List.get(&2, V.Say, ys, j) == Some{y} : Maybe<&2, V.Say>}) ->
  Answered.On(~X, ~make, ~edit, ~propose, ~steps, at, V.Page{next, ys}):
  +z = y
  %Equal.sym(Nat, at, Nat.add(next, j), ea) : Answered.On(~X, ~make, ~edit, ~propose, ~steps, _, V.Page{next, ys})
  Tuple{Sp.Say.verdict(z), Sp.Gives{z, Equal.trans(Maybe<&2, V.Say>, V.Says.at(ys, next, Nat.add(next, j)), List.get(&2, V.Say, ys, j), Some{z}, says_at(ys, next, j), e), {==}}}

# the page with the question on it, whatever session comes after it
def on_page(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, rest: List<&2, D.Question>, -c: V.Compiled, -held: Held(X), -batch: List<&2, D.Question>, -next: Nat, -again: Bool, -page: V.Page, -fuel: U32, -st: V.Stay, -Q: V.Page -> Type, -Rest: F.Session<X> -> Type, h: Q(page)) ->
  Sl.Solved.Say(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solved.held(X, V.Session.of(rest, c, batch, next, again, page, fuel), held, st), Q, Rest):
  match rest:
    case Nil{}:
      Inl{h}
    case Con{_, _}:
      Inl{h}

# a page without it: the session that comes next has it
def on_next(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, rest: List<&2, D.Question>, -c: V.Compiled, -held: Held(X), -batch: List<&2, D.Question>, -next: Nat, -again: Bool, -page: V.Page, -fuel: U32, -st: V.Stay, -Q: V.Page -> Type, -Rest: F.Session<X> -> Type, +k: Nat, -q: D.Question,
  h: At(rest, k, q), go: Rest(F.Session{V.Session{c, batch, rest, next, again}, held, st})) ->
  Sl.Solved.Say(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solved.held(X, V.Session.of(rest, c, batch, next, again, page, fuel), held, st), Q, Rest):
  match rest:
    case Nil{}:
      no_question(Sl.Solved.Say(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solved.held(X, V.Session.of(Nil{}, c, batch, next, again, page, fuel), held, st), Q, Rest), q, h)
    case Con{_, _}:
      Inr{go}
