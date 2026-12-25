import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../impl.bend as S
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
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

def Solved() -> Type:
  Contract.Solved<V.Page, V.Session>

def paid(p: V.Paid, +m: Nat, +room: Bool, +batch: List<&2, S.Question>, +left: List<&2, S.Question>, +next: Nat, +again: Bool) ->
  {V.Solver.page.paid(p, m, room, batch, left, next, again) == V.Session.of(S.Questions.drop(m, left), Paid.c(p), batch, Nat.add(next, m), again, V.Page{next, V.Says.of(m, left, Paid.c(p), room, U32.is_zero(Paid.fuel(p)))}, Paid.fuel(p)) : Solved()}:
  match p:
    case V.Paid{+c, +fuel}:
      {==}

# the page of the session after its work
def After(+p: V.Paid, batch: List<&2, S.Question>, +left: List<&2, S.Question>, +next: Nat, again: Bool, +limits: Contract.Limits) -> Solved():
  V.Session.of(
    S.Questions.drop(Limits.m(limits), left), Paid.c(p), batch, Nat.add(next, Limits.m(limits)), again,
    V.Page{next, V.Says.of(Limits.m(limits), left, Paid.c(p), Limits.room(limits), U32.is_zero(Paid.fuel(p)))}, Paid.fuel(p))

def paged(+c: V.Compiled, +batch: List<&2, S.Question>, +left: List<&2, S.Question>, +next: Nat, +again: Bool, +fuel: U32, limits: Contract.Limits) ->
  {V.Solver.page(V.Session{c, batch, left, next, again}, fuel, limits) == After(V.Compiled.work(c, fuel, batch), batch, left, next, again, limits) : Solved()}:
  match limits:
    case Contract.Limits{answers, witnesses, _, _}:
      paid(V.Compiled.work(c, fuel, batch), U32.to_nat(answers), Bool.not(U32.is_zero(witnesses)), batch, left, next, again)

# Positions
# ---------

def At(qs: List<&2, S.Question>, j: Nat, q: S.Question) -> Data:
  {D.question_at(qs, j) == Some{q} : Maybe<&1, S.Question>}

def no_question(-G: Type, -q: S.Question, h: {None{} == Some{q} : Maybe<&1, S.Question>}) -> G:
  K.ff(G, Equal.cong(Maybe<&1, S.Question>, Bool, m => Maybe.is_some(&1, S.Question, m), None{}, Some{q}, h))

# the question at j is on the page, or among the ones after it
type Turn<-m: Nat, -qs: List<&2, S.Question>, -j: Nat, -q: S.Question, -c: V.Compiled, -room: Bool, -spent: Bool> is Data:
  Turn.here{lt: {Nat.is_lt(j, m) == True{} : Bool}, e: {List.get(&2, V.Say, V.Says.of(m, qs, c, room, spent), j) == Some{V.Say.of(c, q, room, spent)} : Maybe<&2, V.Say>}}
  Turn.later{k: Nat, ej: {j == Nat.add(m, k) : Nat}, e: At(S.Questions.drop(m, qs), k, q)}

def turn_succ(m: Nat, -x: S.Question, -qs: List<&2, S.Question>, -j: Nat, -q: S.Question, -c: V.Compiled, -room: Bool, -spent: Bool, t: Turn<m, qs, j, q, c, room, spent>) ->
  Turn<1n+m, Con{x, qs}, 1n+j, q, c, room, spent>:
  match t:
    case Turn.here{lt, e}:
      Turn.here{lt, e}
    case Turn.later{+k, ej, e}:
      Turn.later{k, Equal.cong(Nat, Nat, n => 1n+n, j, Nat.add(m, k), ej), e}

def say_of(m: Maybe<&1, S.Question>, c: V.Compiled, room: Bool, spent: Bool) -> Maybe<&2, V.Say>:
  match m:
    case Some{q}:
      Some{V.Say.of(c, q, room, spent)}
    case None{}:
      None{}

def drop_zero(qs: List<&2, S.Question>) -> {S.Questions.drop(0n, qs) == qs : List<&2, S.Question>}:
  match qs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def some_say(-x: S.Question, -q: S.Question, +c: V.Compiled, +room: Bool, +spent: Bool, h: {Some{x} == Some{q} : Maybe<&1, S.Question>}) ->
  {Some{V.Say.of(c, x, room, spent)} == Some{V.Say.of(c, q, room, spent)} : Maybe<&2, V.Say>}:
  Equal.cong(Maybe<&1, S.Question>, Maybe<&2, V.Say>, m => say_of(m, c, room, spent), Some{x}, Some{q}, h)

def turn(+m: Nat, qs: List<&2, S.Question>, +j: Nat, -q: S.Question, +c: V.Compiled, +room: Bool, +spent: Bool, h: At(qs, j, q)) -> Turn<m, qs, j, q, c, room, spent>:
  match m qs j:
    case 0n +qs j:
      Turn.later{j, {==}, (%Equal.sym(List<&2, S.Question>, S.Questions.drop(0n, qs), qs, drop_zero(qs)) : At(_, j, q)
        h)}
    case 1n+m Nil{} _:
      no_question(Turn<1n+m, Nil{}, j, q, c, room, spent>, q, h)
    case 1n+m Con{+x, rest} 0n:
      Turn.here{{==}, some_say(x, q, c, room, spent, h)}
    case 1n+m Con{x, rest} 1n+j:
      turn_succ(m, x, rest, j, q, c, room, spent, turn(m, rest, j, q, c, room, spent, h))

def says_at(-ys: List<&2, V.Say>, from: Nat, -j: Nat) -> {V.Says.at(ys, from, Nat.add(from, j)) == List.get(&2, V.Say, ys, j) : Maybe<&2, V.Say>}:
  match from:
    case 0n:
      {==}
    case 1n+f:
      says_at(ys, f, j)

# Law.Answers
# -----------

def Answered.On(at: Nat, p: V.Page) -> Type:
  Contract.Answered(D.domain(), Sp.solver(), p, at)

def Pages(n: Nat, s: V.Session, fuel: U32, limits: Contract.Limits, at: Nat) -> Type:
  Sl.Pages.Say(n, Sp.solver(), s, fuel, limits, p => Answered.On(at, p))

def answered(-ys: List<&2, V.Say>, next: Nat, -j: Nat, y: V.Say, -at: Nat, ea: {at == Nat.add(next, j) : Nat}, e: {List.get(&2, V.Say, ys, j) == Some{y} : Maybe<&2, V.Say>}) ->
  Answered.On(at, V.Page{next, ys}):
  +z = y
  %Equal.sym(Nat, at, Nat.add(next, j), ea) : Answered.On(_, V.Page{next, ys})
  Tuple{Sp.Say.verdict(z), Sp.Gives{z, Equal.trans(Maybe<&2, V.Say>, V.Says.at(ys, next, Nat.add(next, j)), List.get(&2, V.Say, ys, j), Some{z}, says_at(ys, next, j), e), {==}}}

# the page with the question on it, whatever session comes after it
def on_page(rest: List<&2, S.Question>, -c: V.Compiled, -batch: List<&2, S.Question>, -next: Nat, -again: Bool, -page: V.Page, -fuel: U32, -Q: V.Page -> Type, -Rest: V.Session -> Type, h: Q(page)) ->
  Sl.Solved.Say(Sp.solver(), V.Session.of(rest, c, batch, next, again, page, fuel), Q, Rest):
  match rest:
    case Nil{}:
      Inl{h}
    case Con{_, _}:
      Inl{h}

# a page without it: the session that comes next has it
def on_next(rest: List<&2, S.Question>, -c: V.Compiled, -batch: List<&2, S.Question>, -next: Nat, -again: Bool, -page: V.Page, -fuel: U32, -Q: V.Page -> Type, -Rest: V.Session -> Type, +k: Nat, -q: S.Question,
  h: At(rest, k, q), go: Rest(V.Session{c, batch, rest, next, again})) ->
  Sl.Solved.Say(Sp.solver(), V.Session.of(rest, c, batch, next, again, page, fuel), Q, Rest):
  match rest:
    case Nil{}:
      no_question(Sl.Solved.Say(Sp.solver(), V.Session.of(Nil{}, c, batch, next, again, page, fuel), Q, Rest), q, h)
    case Con{_, _}:
      Inr{go}
