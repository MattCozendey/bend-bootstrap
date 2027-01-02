import Base
import ../../../solver_contract/spec.bend as Contract
import ../../spec.bend as D
import ../solver.bend as V
import ../search.bend as F
import ../solver_spec.bend as Sp
import ./solver_page.bend as P
import ./solver_say.bend as Y
import ../../../Shared/proofs/split.bend as By
import ./solver_reads.bend as So
import ./maker.bend as Mk
import ../../../Shared/proofs/kit.bend as K

# What a page says, and of what
# =============================
def some_eq(+x: V.Say, -y: V.Say, h: {Some{x} == Some{y} : Maybe<&2, V.Say>}) -> {x == y : V.Say}:
  Equal.cong(Maybe<&2, V.Say>, V.Say, m => By.maybe(V.Say, m, m2 => V.Say, x, y2 => y2), Some{x}, Some{y}, h)

type Back<-ys: List<&2, V.Say>, -from: Nat, -at: Nat, -y: V.Say> is Data:
  Back{j: Nat, ea: {at == Nat.add(from, j) : Nat}, e: {List.get(&2, V.Say, ys, j) == Some{y} : Maybe<&2, V.Say>}}

def back_succ(-ys: List<&2, V.Say>, -from: Nat, -at: Nat, -y: V.Say, x: Back<ys, from, at, y>) -> Back<ys, 1n+from, 1n+at, y>:
  match x:
    case Back{+j, ea, e}:
      Back{j, (%ea : {1n+at == 1n+_ : Nat}; {==}), e}

def says_back(from: Nat, at: Nat, -ys: List<&2, V.Say>, -y: V.Say, h: {V.Says.at(ys, from, at) == Some{y} : Maybe<&2, V.Say>}) -> Back<ys, from, at, y>:
  match from at:
    case 0n +at:
      Back{at, {==}, h}
    case 1n+f 0n:
      So.nothing(Back<ys, 1n+f, 0n, y>, y, h)
    case 1n+f 1n+a:
      back_succ(ys, f, a, y, says_back(f, a, ys, y, h))

# y is what the compiled instance says of the question at the position
type Of<-qs: List<&2, D.Question>, -c: V.Compiled, -room: Bool, -j: Nat, -y: V.Say> is Data:
  Of{q: D.Question, eq: P.At(qs, j, q), ey: {V.Say.of(c, q, room) == y : V.Say}}

def of_succ(-x: D.Question, -qs: List<&2, D.Question>, -c: V.Compiled, -room: Bool, -j: Nat, -y: V.Say, o: Of<qs, c, room, j, y>) -> Of<Con{x, qs}, c, room, 1n+j, y>:
  match o:
    case Of{_, _, _}:
      o

def of_back(m: Nat, qs: List<&2, D.Question>, j: Nat, +c: V.Compiled, +room: Bool, +y: V.Say, h: {List.get(&2, V.Say, V.Says.of(m, qs, c, room), j) == Some{y} : Maybe<&2, V.Say>}) -> Of<qs, c, room, j, y>:
  match m qs j:
    case 0n qs j:
      So.nothing(Of<qs, c, room, j, y>, y, h)
    case 1n+_ Nil{} j:
      So.nothing(Of<qs, c, room, j, y>, y, h)
    case 1n+_ Con{+q, _} 0n:
      Of{q, {==}, some_eq(V.Say.of(c, q, room), y, h)}
    case 1n+m Con{q, rest} 1n+j:
      of_succ(q, rest, c, room, j, y, of_back(m, rest, j, c, room, y, h))

def at_drop(n: Nat, batch: List<&2, D.Question>, -j: Nat) -> {D.question_at(D.Questions.drop(n, batch), j) == D.question_at(batch, Nat.add(n, j)) : Maybe<&1, D.Question>}:
  match n batch:
    case _ Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n+m Con{_, rest}:
      at_drop(m, rest, j)

def of_batch(+next: Nat, +batch: List<&2, D.Question>, +j: Nat, -c: V.Compiled, -room: Bool, -at: Nat, -y: V.Say, ea: {at == Nat.add(next, j) : Nat}, o: Of<D.Questions.drop(next, batch), c, room, j, y>) -> Of<batch, c, room, at, y>:
  match o:
    case Of{+q, eq, ey}:
      Of{q,
        (%Equal.sym(Nat, at, Nat.add(next, j), ea) : P.At(batch, _, q)
        %at_drop(next, batch, j) : {_ == Some{q} : Maybe<&1, D.Question>}
        eq), ey}

def of_page_back(+m: Nat, +batch: List<&2, D.Question>, +next: Nat, -at: Nat, +c: V.Compiled, +room: Bool, +y: V.Say, x: Back<V.Says.of(m, D.Questions.drop(next, batch), c, room), next, at, y>) -> Of<batch, c, room, at, y>:
  match x:
    case Back{+j, ea, e}:
      of_batch(next, batch, j, c, room, at, y, ea, of_back(m, D.Questions.drop(next, batch), j, c, room, y, e))

def of_page(+m: Nat, +batch: List<&2, D.Question>, +next: Nat, +at: Nat, +c: V.Compiled, +room: Bool, +y: V.Say, h: {V.Page.at(V.Page{next, V.Says.of(m, D.Questions.drop(next, batch), c, room)}, at) == Some{y} : Maybe<&2, V.Say>}) ->
  Of<batch, c, room, at, y>:
  of_page_back(m, batch, next, at, c, room, y, says_back(next, at, V.Says.of(m, D.Questions.drop(next, batch), c, room), y, h))

# A page and what comes after it
# ------------------------------

# the session gives back the compiled instance c
def Next(-X: Type, batch: List<&2, D.Question>, c: V.Compiled, s: F.Session<X>) -> Data:
  match s:
    case F.Session{s, _, _}:
      {V.Solver.end(s) == Tuple{c, batch} : V.Compiled & List<&2, D.Question>}

# the session has the core that stays of the instance
def Stays(-X: Type, i: D.Instance, s: F.Session<X>) -> Type:
  match s:
    case F.Session{_, _, st}:
      Sp.Stay.Part<st, i>

# The work of a page, from the compiled instance c with some fuel to c2 with the fuel that is left: it is still of the
# instance, and all that c says, c2 says
type Went<-i: D.Instance, -c: V.Compiled, -fuel: U32, -c2: V.Compiled, -fuel2: U32> is Type:
  Went{r: Sp.Represents(c2, i), le: K.Yes(U32.is_le(fuel2, fuel)), more: @q: D.Question -> @room: Bool -> @room2: Bool -> Y.More<V.Say.of(c, q, room), V.Say.of(c2, q, room2)>}

# What the work r of the core, from c in a session with held, is: the steps after it come to pages of the instance, and the
# core that stays after it is the one of the instance
def Ran.Ok(~X: Type, ~ma: Mk.Maker<X>, i: D.Instance, c: V.Compiled, fuel: U32, held: P.Held(X), batch: List<&2, D.Question>, again: Bool, r: V.Paid & V.Stay) -> Type:
  Sigma<(@-R: (F.Step<X> -> Type) -> (@c2: V.Compiled -> @held2: P.Held(X) -> @fuel2: U32 -> @more: Bool -> Went<i, c, fuel, c2, fuel2> -> R(F.Step{c2, held2, fuel2, more})) -> R(P.Work(~X, ~ma, Pair.fst(V.Paid, V.Stay, r), held, batch, again))), _ => Sp.Stay.Part<Pair.snd(V.Paid, V.Stay, r), i>>

# The work of the core is linear in the core that stays, so a lemma of it gives its value r with what is known of r
def Ran.By(~X: Type, ~ma: Mk.Maker<X>, i: D.Instance, c: V.Compiled, fuel: U32, held: P.Held(X), batch: List<&2, D.Question>, again: Bool, st: V.Stay) -> Type:
  @-G: (V.Paid & V.Stay -> Type) -> (@r: V.Paid & V.Stay -> Ran.Ok(~X, ~ma, i, c, fuel, held, batch, again, r) -> G(r)) -> G(V.Compiled.work(c, fuel, batch, again, st))

# the page after the work r of the core
def paid_is(~X: Type, ~ma: Mk.Maker<X>, r: V.Paid & V.Stay, -held: P.Held(X), +i: D.Instance, -c: V.Compiled, +fuel: U32, +batch: List<&2, D.Question>, +next: Nat, +again: Bool, +limits: Contract.Limits,
  hw: Ran.Ok(~X, ~ma, i, c, fuel, held, batch, again, r), -R: P.Solved(X) -> Type,
  look: @-c: V.Compiled -> @+left: List<&2, D.Question> -> @+c2: V.Compiled -> @+fuel2: U32 -> Went<i, c, fuel, c2, fuel2> -> Went<i, c, fuel, P.Seen(c2, left, limits), fuel2>,
  go: @c2: V.Compiled -> @fuel2: U32 -> Went<i, c, fuel, c2, fuel2> -> @s2: F.Session<X> -> @done: Bool -> Next(X, batch, c2, s2) -> Stays(X, i, s2) ->
    R(Contract.Solved{P.The(c2, D.Questions.drop(next, batch), next, limits), s2, fuel2, done})) ->
  R(Mk.paid(~X, ~ma, r, held, P.Limits.m(limits), P.Limits.room(limits), batch, D.Questions.drop(next, batch), next, again)):
  match r limits hw:
    case Tuple{V.Paid{_, _}, st} Contract.Limits{+a, +w, _, _} Tuple{wk, hs}:
      +t1 = D.Questions.drop(next, batch)
      wk(z => R(P.After(X, z, batch, t1, next, again, limits, st)),
        +c2 => held2 => +fuel2 => more => e => (+t2 = P.Seen(c2, t1, limits); P.after(X, c2, held2, fuel2, more, batch, t1, next, again, limits, st, R,
          {\{Nil: go(t2, fuel2, look(c, t1, c2, fuel2, e))(F.Session{V.Session{t2, batch, batch, 0n, True{}}, held2, st}, True{}, {==}, hs); \{Con: q => more2 => go(t2, fuel2, look(c, t1, c2, fuel2, e))(F.Session{V.Session{t2, batch, Con{q, more2}, Nat.add(next, U32.to_nat(a)), again}, held2, st}, again, {==}, hs); \{}}} : @rest2: List<&2, D.Question> -> R(F.Solved.held(X, V.Session.of(rest2, t2, batch, Nat.add(next, U32.to_nat(a)), again, P.The(t2, t1, next, limits), fuel2), held2, st))}(D.Questions.drop(U32.to_nat(a), t1)))))

# R holds of each page of a session of the instance, when it holds whatever the work comes to
def page_is(~X: Type, ~ma: Mk.Maker<X>, s: F.Session<X>, +i: D.Instance, +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, h: Sp.Session.Serves(X, s, i, batch, implied), +fuel: U32, +limits: Contract.Limits, -R: P.Solved(X) -> Type,
  went: @c: V.Compiled -> @held: P.Held(X) -> @again: Bool -> @st: V.Stay -> Sp.Represents(c, i) -> Sp.Stay.Part<st, i> -> Ran.By(~X, ~ma, i, c, fuel, held, batch, again, st),
  look: @-c: V.Compiled -> @+left: List<&2, D.Question> -> @+c2: V.Compiled -> @+fuel2: U32 -> Went<i, c, fuel, c2, fuel2> -> Went<i, c, fuel, P.Seen(c2, left, limits), fuel2>,
  go: @c: V.Compiled -> @again: Bool -> @next: Nat -> Sp.Represents(c, i) -> Next(X, batch, c, s) -> @c2: V.Compiled -> @fuel2: U32 -> Went<i, c, fuel, c2, fuel2> -> @s2: F.Session<X> -> @done: Bool -> Next(X, batch, c2, s2) -> Stays(X, i, s2) ->
    R(Contract.Solved{P.The(c2, D.Questions.drop(next, batch), next, limits), s2, fuel2, done})) -> R(Mk.page(~X, ~ma, s, fuel, limits)):
  match s h limits:
    case F.Session{V.Session{+c, +asked, +left, +next, +again}, held, st} Tuple{Sp.Serves.Of{+r, +eb, +el}, hs} Contract.Limits{+a, +w, +x, +y}:
      %Equal.sym(List<&2, D.Question>, left, D.Questions.drop(next, asked), el) : R(Mk.page(~X, ~ma, F.Session{V.Session{c, asked, _, next, again}, held, st}, fuel, limits))
      %Equal.sym(List<&2, D.Question>, asked, batch, eb) : R(Mk.page(~X, ~ma, F.Session{V.Session{c, _, D.Questions.drop(next, _), next, again}, held, st}, fuel, limits))
      went(c, held, again, st, r, hs, z => R(Mk.paid(~X, ~ma, z, held, U32.to_nat(a), Bool.not(U32.is_zero(w)), batch, D.Questions.drop(next, batch), next, again)),
        z => hw => paid_is(~X, ~ma, z, held, i, c, fuel, batch, next, again, limits, hw, R, look,
          go(c, again, next, r, (%eb : {Tuple{c, asked} == Tuple{c, _} : V.Compiled & List<&2, D.Question>}; {==}))))
