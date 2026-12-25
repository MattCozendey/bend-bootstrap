import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../impl.bend as S
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ./solver_page.bend as P

# What a page says, and of what
# =============================

def no_say(-G: Type, -y: V.Say, h: {None{} == Some{y} : Maybe<&2, V.Say>}) -> G:
  K.ff(G, Equal.cong(Maybe<&2, V.Say>, Bool, m => Maybe.is_some(&2, V.Say, m), None{}, Some{y}, h))

def say_or(m: Maybe<&2, V.Say>, z: V.Say) -> V.Say:
  match m:
    case Some{y}:
      y
    case None{}:
      z

def some_eq(+x: V.Say, -y: V.Say, h: {Some{x} == Some{y} : Maybe<&2, V.Say>}) -> {x == y : V.Say}:
  Equal.cong(Maybe<&2, V.Say>, V.Say, m => say_or(m, x), Some{x}, Some{y}, h)

type Back<-ys: List<&2, V.Say>, -from: Nat, -at: Nat, -y: V.Say> is Data:
  Back{j: Nat, ea: {at == Nat.add(from, j) : Nat}, e: {List.get(&2, V.Say, ys, j) == Some{y} : Maybe<&2, V.Say>}}

def back_succ(-ys: List<&2, V.Say>, -from: Nat, -at: Nat, -y: V.Say, x: Back<ys, from, at, y>) -> Back<ys, 1n+from, 1n+at, y>:
  match x:
    case Back{+j, ea, e}:
      Back{j, Equal.cong(Nat, Nat, n => 1n+n, at, Nat.add(from, j), ea), e}

def says_back(from: Nat, at: Nat, -ys: List<&2, V.Say>, -y: V.Say, h: {V.Says.at(ys, from, at) == Some{y} : Maybe<&2, V.Say>}) -> Back<ys, from, at, y>:
  match from at:
    case 0n +at:
      Back{at, {==}, h}
    case 1n+f 0n:
      no_say(Back<ys, 1n+f, 0n, y>, y, h)
    case 1n+f 1n+a:
      back_succ(ys, f, a, y, says_back(f, a, ys, y, h))

# y is what the compiled instance says of the question at the position
type Of<-qs: List<&2, S.Question>, -c: V.Compiled, -room: Bool, -j: Nat, -y: V.Say> is Data:
  Of{q: S.Question, eq: P.At(qs, j, q), ey: {V.Say.of(c, q, room) == y : V.Say}}

def of_succ(-x: S.Question, -qs: List<&2, S.Question>, -c: V.Compiled, -room: Bool, -j: Nat, -y: V.Say, o: Of<qs, c, room, j, y>) -> Of<Con{x, qs}, c, room, 1n+j, y>:
  match o:
    case Of{q, eq, ey}:
      Of{q, eq, ey}

def of_back(m: Nat, qs: List<&2, S.Question>, j: Nat, +c: V.Compiled, +room: Bool, +y: V.Say, h: {List.get(&2, V.Say, V.Says.of(m, qs, c, room), j) == Some{y} : Maybe<&2, V.Say>}) -> Of<qs, c, room, j, y>:
  match m qs j:
    case 0n qs j:
      no_say(Of<qs, c, room, j, y>, y, h)
    case 1n+_ Nil{} j:
      no_say(Of<Nil{}, c, room, j, y>, y, h)
    case 1n+_ Con{+q, _} 0n:
      Of{q, {==}, some_eq(V.Say.of(c, q, room), y, h)}
    case 1n+m Con{q, rest} 1n+j:
      of_succ(q, rest, c, room, j, y, of_back(m, rest, j, c, room, y, h))

def at_drop(n: Nat, batch: List<&2, S.Question>, -j: Nat) -> {D.question_at(S.Questions.drop(n, batch), j) == D.question_at(batch, Nat.add(n, j)) : Maybe<&1, S.Question>}:
  match n batch:
    case 0n Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+m Con{_, rest}:
      at_drop(m, rest, j)

def of_batch(+next: Nat, +batch: List<&2, S.Question>, +j: Nat, -c: V.Compiled, -room: Bool, -at: Nat, -y: V.Say, ea: {at == Nat.add(next, j) : Nat}, o: Of<S.Questions.drop(next, batch), c, room, j, y>) -> Of<batch, c, room, at, y>:
  match o:
    case Of{+q, eq, ey}:
      Of{q,
        (%Equal.sym(Nat, at, Nat.add(next, j), ea) : P.At(batch, _, q)
        %at_drop(next, batch, j) : {_ == Some{q} : Maybe<&1, S.Question>}
        eq), ey}

def of_page_back(+m: Nat, +batch: List<&2, S.Question>, +next: Nat, -at: Nat, +c: V.Compiled, +room: Bool, +y: V.Say, x: Back<V.Says.of(m, S.Questions.drop(next, batch), c, room), next, at, y>) -> Of<batch, c, room, at, y>:
  match x:
    case Back{+j, ea, e}:
      of_batch(next, batch, j, c, room, at, y, ea, of_back(m, S.Questions.drop(next, batch), j, c, room, y, e))

def of_page(+m: Nat, +batch: List<&2, S.Question>, +next: Nat, +at: Nat, +c: V.Compiled, +room: Bool, +y: V.Say, h: {V.Page.at(V.Page{next, V.Says.of(m, S.Questions.drop(next, batch), c, room)}, at) == Some{y} : Maybe<&2, V.Say>}) ->
  Of<batch, c, room, at, y>:
  of_page_back(m, batch, next, at, c, room, y, says_back(next, at, V.Says.of(m, S.Questions.drop(next, batch), c, room), y, h))

# A page and what comes after it
# ------------------------------

# the session that comes after the page of the compiled instance c
type Next<-batch: List<&2, S.Question>, -c: V.Compiled, -s: V.Session> is Data:
  Next{e: {V.Solver.end(s) == Tuple{c, batch} : V.Compiled & List<&2, S.Question>}}

def session_of(rest: List<&2, S.Question>, +c: V.Compiled, +batch: List<&2, S.Question>, +next: Nat, +again: Bool, -page: V.Page, -fuel: U32, -R: P.Solved() -> Type,
  go: @s: V.Session -> @done: Bool -> Next<batch, c, s> -> R(Contract.Solved{page, s, fuel, done})) -> R(V.Session.of(rest, c, batch, next, again, page, fuel)):
  match rest:
    case Nil{}:
      go(V.Session{c, batch, batch, 0n, True{}}, True{}, Next{{==}})
    case Con{q, more}:
      go(V.Session{c, batch, Con{q, more}, next, again}, again, Next{{==}})

# the work of a page
def Work(c: V.Compiled, +fuel: U32, batch: List<&2, S.Question>, again: Bool) -> V.Paid:
  V.Compiled.work(c, fuel, batch, again)

def Page.of(+p: V.Paid, +batch: List<&2, S.Question>, +next: Nat, +limits: Contract.Limits) -> V.Page:
  V.Page{next, V.Says.of(P.Limits.m(limits), S.Questions.drop(next, batch), P.Paid.c(p), P.Limits.room(limits))}

# R holds of each page of a session of the instance, when it holds of what the work gives
def page_is(s: V.Session, +i: S.Instance, +batch: List<&2, S.Question>, -implied: Contract.ImpliedVerdict, h: Sp.Serves(s, i, batch, implied), +fuel: U32, +limits: Contract.Limits, -R: P.Solved() -> Type,
  go: @c: V.Compiled -> @again: Bool -> @next: Nat -> Sp.Represents(c, i) -> Next<batch, c, s> -> @s2: V.Session -> @done: Bool -> Next<batch, P.Paid.c(Work(c, fuel, batch, again)), s2> ->
    R(Contract.Solved{Page.of(Work(c, fuel, batch, again), batch, next, limits), s2, P.Paid.fuel(Work(c, fuel, batch, again)), done})) -> R(V.Solver.page(s, fuel, limits)):
  match s h:
    case V.Session{+c, +asked, +left, +next, +again} Sp.Serves.Of{r, +eb, +el}:
      %Equal.sym(P.Solved(), V.Solver.page(V.Session{c, asked, left, next, again}, fuel, limits), P.After(Work(c, fuel, asked, again), asked, left, next, again, limits), P.paged(c, asked, left, next, again, fuel, limits)) : R(_)
      %Equal.sym(List<&2, S.Question>, left, S.Questions.drop(next, asked), el) : R(P.After(Work(c, fuel, asked, again), asked, _, next, again, limits))
      %Equal.sym(List<&2, S.Question>, asked, batch, eb) : R(P.After(Work(c, fuel, _, again), _, S.Questions.drop(next, _), next, again, limits))
      session_of(S.Questions.drop(P.Limits.m(limits), S.Questions.drop(next, batch)), P.Paid.c(Work(c, fuel, batch, again)), batch, Nat.add(next, P.Limits.m(limits)), again,
        Page.of(Work(c, fuel, batch, again), batch, next, limits), P.Paid.fuel(Work(c, fuel, batch, again)), R, go(c, again, next, r, Next{Equal.cong(List<&2, S.Question>, V.Compiled & List<&2, S.Question>, b => Tuple{c, b}, asked, batch, eb)}))
