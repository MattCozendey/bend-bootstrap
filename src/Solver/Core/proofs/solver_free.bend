import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../impl.bend as S
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ./solver_answers.bend as An
import ./solver_grow.bend as G
import ./solver_page.bend as P
import ./solver_rows.bend as Rw
import ./solver_say.bend as Y

# Law.Once: what a page has told costs no fuel again
# ==================================================

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

# The first page of the one question
# ----------------------------------

def Session.one(c: V.Compiled, +q: S.Question) -> V.Session:
  V.Session{c, [q], [q], 0n, False{}}

# the compiled instance after the fuel is spent on the one question
def Spent(c: V.Compiled, +q: S.Question, +fuel: U32) -> V.Compiled:
  P.Paid.c(V.Compiled.work(c, fuel, [q], False{}))

def First.page(c: V.Compiled, +q: S.Question, +fuel: U32, +limits: Contract.Limits) -> V.Page:
  V.Page{0n, V.Says.of(P.Limits.m(limits), [q], Spent(c, q, fuel), P.Limits.room(limits))}

def says_one(+m: Nat, +m0: Nat, em: {m == 1n+m0 : Nat}, +c: V.Compiled, +q: S.Question, +room: Bool) -> {V.Page.at(V.Page{0n, V.Says.of(m, [q], c, room)}, 0n) == Some{V.Say.of(c, q, room)} : Maybe<&2, V.Say>}:
  %Equal.sym(Nat, m, 1n+m0, em) : {V.Page.at(V.Page{0n, V.Says.of(_, [q], c, room)}, 0n) == Some{V.Say.of(c, q, room)} : Maybe<&2, V.Say>}
  {==}

def says_pred(+limits: Contract.Limits, +c: V.Compiled, +q: S.Question, x: An.Pred<P.Limits.m(limits)>) ->
  {V.Page.at(V.Page{0n, V.Says.of(P.Limits.m(limits), [q], c, P.Limits.room(limits))}, 0n) == Some{V.Say.of(c, q, P.Limits.room(limits))} : Maybe<&2, V.Say>}:
  match x:
    case An.Pred{m0, em}:
      says_one(P.Limits.m(limits), m0, em, c, q, P.Limits.room(limits))

def one_said(+c: V.Compiled, +q: S.Question, +fuel: U32, +limits: Contract.Limits, allowed: Sl.Some.Allowed(Contract.Limits.max_answers_per_page(limits))) ->
  {V.Page.at(First.page(c, q, fuel, limits), 0n) == Some{V.Say.of(Spent(c, q, fuel), q, P.Limits.room(limits))} : Maybe<&2, V.Say>}:
  says_pred(limits, Spent(c, q, fuel), q, An.pred(P.Limits.m(limits), Contract.Limits.max_answers_per_page(limits), {==}, allowed))

# Q holds of the first page of the one question
def First(c: V.Compiled, +q: S.Question, fuel: U32, limits: Contract.Limits, -Q: V.Page -> Type) -> Type:
  Sl.Pages.Say(1n, Sp.solver(), Session.one(c, q), fuel, limits, Q)

def Nothing(s: V.Session) -> Type:
  Empty

def first(+c: V.Compiled, +q: S.Question, +fuel: U32, +limits: Contract.Limits, -Q: V.Page -> Type, h: Q(First.page(c, q, fuel, limits))) -> First(c, q, fuel, limits, Q):
  %Equal.sym(P.Solved(), V.Solver.page(Session.one(c, q), fuel, limits), P.After(V.Compiled.work(c, fuel, [q], False{}), [q], [q], 0n, False{}, limits), P.paged(c, [q], [q], 0n, False{}, fuel, limits)) : Sl.Solved.Say(Sp.solver(), _, Q, s => Nothing(s))
  P.on_page(S.Questions.drop(P.Limits.m(limits), [q]), Spent(c, q, fuel), [q], Nat.add(0n, P.Limits.m(limits)), False{}, First.page(c, q, fuel, limits), P.Paid.fuel(V.Compiled.work(c, fuel, [q], False{})), Q, s => Nothing(s), h)

def page_back(rest: List<&2, S.Question>, -c: V.Compiled, -batch: List<&2, S.Question>, -next: Nat, -again: Bool, -page: V.Page, -fuel: U32, -Q: V.Page -> Type, h: Sl.Solved.Say(Sp.solver(), V.Session.of(rest, c, batch, next, again, page, fuel), Q, s => Nothing(s))) -> Q(page):
  match rest h:
    case Nil{} Inl{x}:
      x
    case Nil{} Inr{x}:
      Empty.absurd(Q(page), x)
    case Con{_, _} Inl{x}:
      x
    case Con{_, _} Inr{x}:
      Empty.absurd(Q(page), x)

def first_back(+c: V.Compiled, +q: S.Question, +fuel: U32, +limits: Contract.Limits, -Q: V.Page -> Type, h: First(c, q, fuel, limits, Q)) -> Q(First.page(c, q, fuel, limits)):
  page_back(S.Questions.drop(P.Limits.m(limits), [q]), Spent(c, q, fuel), [q], Nat.add(0n, P.Limits.m(limits)), False{}, First.page(c, q, fuel, limits), P.Paid.fuel(V.Compiled.work(c, fuel, [q], False{})), Q,
    (%P.paged(c, [q], [q], 0n, False{}, fuel, limits) : Sl.Solved.Say(Sp.solver(), _, Q, s => Nothing(s))
    h))

# News that counts stays
# ----------------------

def found_is(y: V.Say, h: Is(G.Is.found(y))) -> {Sp.Say.verdict(y) == Contract.Verdict.Found{} : Contract.Verdict}:
  match y:
    case V.Say.found{_}:
      {==}
    case V.Say.unknown{hs}:
      K.ff({Contract.Verdict.Unknown{} == Contract.Verdict.Found{} : Contract.Verdict}, h)

def verdict_stays(y: V.Say, +y2: V.Say, -v: Contract.Verdict, s: Sl.Sure(v), ev: {Sp.Say.verdict(y) == v : Contract.Verdict}, go: Is(G.Is.found(y)) -> Is(G.Is.found(y2))) -> {Sp.Say.verdict(y2) == v : Contract.Verdict}:
  match y:
    case V.Say.found{_}:
      Equal.trans(Contract.Verdict, Sp.Say.verdict(y2), Contract.Verdict.Found{}, v, found_is(y2, go({==})), ev)
    case V.Say.unknown{hs}:
      Empty.absurd({Sp.Say.verdict(y2) == v : Contract.Verdict}, s(Equal.sym(Contract.Verdict, Contract.Verdict.Unknown{}, v, ev)))

def stays(n: Sl.News, s: Sl.News.Counts(n), +y: V.Say, +y2: V.Say, m: G.More<y, y2>, t: Y.Told(n, y)) -> Y.Told(n, y2):
  match n m:
    case Sl.News.verdict{v} G.More{f, _}:
      verdict_stays(y, y2, v, s, t, f)
    case Sl.News.hint{} G.More{_, g}:
      g(t)
    case Sl.News.cost{k, units} _:
      Empty.absurd(Y.Told(Sl.News.cost{k, units}, y2), s)

def Free(c: V.Compiled, q: S.Question, n: Sl.News) -> Type:
  Sl.Free(Sp.solver(), V.Page.rows, c, q, n)

# who asks c has at once what c says
def free(+c: V.Compiled, +q: S.Question, +n: Sl.News, s: Sl.News.Counts(n), +room: Bool, t: Y.Told(n, V.Say.of(c, q, room))) -> Free(c, q, n):
  +limits => allowed => first(c, q, 0, limits, p => Y.News.On(p, 0n, n),
    Y.tell(n, First.page(c, q, 0, limits), 0n, V.Say.of(Spent(c, q, 0), q, P.Limits.room(limits)), one_said(c, q, 0, limits, allowed),
      stays(n, s, V.Say.of(c, q, room), V.Say.of(Spent(c, q, 0), q, P.Limits.room(limits)), G.work_more(c, 0, [q], False{}, q, room, P.Limits.room(limits)), t)))

# without fuel nothing changes
def idle(c: V.Compiled, +q: S.Question) -> {Spent(c, q, 0) == c : V.Compiled}:
  match c:
    case V.Compiled{_, _, _, _, _}:
      {==}

def on_say(-p: V.Page, -at: Nat, +n: Sl.News, +y: V.Say, e: {V.Page.at(p, at) == Some{y} : Maybe<&2, V.Say>}, o: Y.On<p, at, n>) -> Y.Told(n, y):
  match o:
    case Y.On{+z, ez, t}:
      %Rw.some_eq(z, y, Equal.trans(Maybe<&2, V.Say>, Some{z}, V.Page.at(p, at), Some{y}, Equal.sym(Maybe<&2, V.Say>, V.Page.at(p, at), Some{z}, ez), e)) : Y.Told(n, _)
      t

def Some.limits() -> Contract.Limits:
  Contract.Limits{1, 1, 1, 1}

# what is free is what c says
def free_back(+c: V.Compiled, +q: S.Question, +n: Sl.News, h: Free(c, q, n)) -> Y.Told(n, V.Say.of(c, q, True{})):
  %idle(c, q) : Y.Told(n, V.Say.of(_, q, True{}))
  on_say(First.page(c, q, 0, Some.limits()), 0n, n, V.Say.of(Spent(c, q, 0), q, True{}), one_said(c, q, 0, Some.limits(), {==}),
    Y.tells(n, First.page(c, q, 0, Some.limits()), 0n, first_back(c, q, 0, Some.limits(), p => Y.News.On(p, 0n, n), h(Some.limits(), {==}))))

# A page and what it gives back
# -----------------------------

def Ended() -> Type:
  V.Compiled & List<&2, S.Question>

def Ended.c(x: Ended()) -> V.Compiled:
  match x:
    case Tuple{c, _}:
      c

def back_c(-s: V.Session, -batch: List<&2, S.Question>, -d: V.Compiled, -c: V.Compiled, -left: List<&2, S.Question>, nx: Rw.Next<batch, d, s>, e: {V.Solver.end(s) == Tuple{c, left} : Ended()}) -> {d == c : V.Compiled}:
  match nx:
    case Rw.Next{en}:
      Equal.cong(Ended(), V.Compiled, x => Ended.c(x), Tuple{d, batch}, Tuple{c, left},
        Equal.trans(Ended(), Tuple{d, batch}, V.Solver.end(s), Tuple{c, left}, Equal.sym(Ended(), V.Solver.end(s), Tuple{d, batch}, en), e))

def question_or(m: Maybe<&1, S.Question>, q: S.Question) -> S.Question:
  match m:
    case Some{p}:
      p
    case None{}:
      q

# y is what c says of the question that is asked at the position
def same_question(-batch: List<&2, S.Question>, +c: V.Compiled, +room: Bool, -at: Nat, -y: V.Say, +q: S.Question, eq: P.At(batch, at, q), o: Rw.Of<batch, c, room, at, y>) -> {V.Say.of(c, q, room) == y : V.Say}:
  match o:
    case Rw.Of{+p, ep, ey}:
      Equal.trans(V.Say, V.Say.of(c, q, room), V.Say.of(c, p, room), y,
        Equal.cong(Maybe<&1, S.Question>, V.Say, m => V.Say.of(c, question_or(m, q), room), Some{q}, Some{p},
          Equal.trans(Maybe<&1, S.Question>, Some{q}, D.question_at(batch, at), Some{p}, Equal.sym(Maybe<&1, S.Question>, D.question_at(batch, at), Some{q}, eq), ep)), ey)

def on_page(+d: V.Compiled, +batch: List<&2, S.Question>, +next: Nat, +limits: Contract.Limits, +at: Nat, +q: S.Question, eq: P.At(batch, at, q), +n: Sl.News,
  o: Y.On<V.Page{next, V.Says.of(P.Limits.m(limits), S.Questions.drop(next, batch), d, P.Limits.room(limits))}, at, n>) -> Y.Told(n, V.Say.of(d, q, P.Limits.room(limits))):
  match o:
    case Y.On{+y, e, t}:
      %Equal.sym(V.Say, V.Say.of(d, q, P.Limits.room(limits)), y, same_question(batch, d, P.Limits.room(limits), at, y, q, eq, Rw.of_page(P.Limits.m(limits), batch, next, at, d, P.Limits.room(limits), y, e))) : Y.Told(n, _)
      t

# what a page tells of a question, the compiled instance that comes back says of it
def told_back(+d: V.Compiled, +batch: List<&2, S.Question>, +next: Nat, +limits: Contract.Limits, +at: Nat, +q: S.Question, eq: P.At(batch, at, q), +n: Sl.News,
  t: Y.News.On(V.Page{next, V.Says.of(P.Limits.m(limits), S.Questions.drop(next, batch), d, P.Limits.room(limits))}, at, n)) -> Y.Told(n, V.Say.of(d, q, P.Limits.room(limits))):
  on_page(d, batch, next, limits, at, q, eq, n, Y.tells(n, V.Page{next, V.Says.of(P.Limits.m(limits), S.Questions.drop(next, batch), d, P.Limits.room(limits))}, at, t))

type Rep<-n: Sl.News, -c: V.Compiled, -q: S.Question> is Type:
  Rep{room: Bool, t: Y.Told(n, V.Say.of(c, q, room))}

# P holds of what the page after the work told, and of the compiled instance that comes back
def then_of(+n: Sl.News, -s2: V.Session, +batch: List<&2, S.Question>, +d: V.Compiled, nx: Rw.Next<batch, d, s2>, +next: Nat, +limits: Contract.Limits, +at: Nat, +q: S.Question, eq: P.At(batch, at, q),
  t: Y.News.On(V.Page{next, V.Says.of(P.Limits.m(limits), S.Questions.drop(next, batch), d, P.Limits.room(limits))}, at, n), +c: V.Compiled, -left: List<&2, S.Question>, e: {V.Solver.end(s2) == Tuple{c, left} : Ended()}) -> Rep<n, c, q>:
  %back_c(s2, batch, d, c, left, nx, e) : Rep<n, _, q>
  Rep{P.Limits.room(limits), told_back(d, batch, next, limits, at, q, eq, n, t)}

def free_rep(+n: Sl.News, k: Sl.News.Counts(n), +c: V.Compiled, +q: S.Question, x: Rep<n, c, q>) -> Free(c, q, n):
  match x:
    case Rep{+room, t}:
      free(c, q, n, k, room, t)

def free_then(+n: Sl.News, k: Sl.News.Counts(n), -s2: V.Session, +batch: List<&2, S.Question>, +d: V.Compiled, nx: Rw.Next<batch, d, s2>, +next: Nat, +limits: Contract.Limits, +at: Nat, +q: S.Question, eq: P.At(batch, at, q),
  t: Y.News.On(V.Page{next, V.Says.of(P.Limits.m(limits), S.Questions.drop(next, batch), d, P.Limits.room(limits))}, at, n), +c: V.Compiled, -left: List<&2, S.Question>, e: {V.Solver.end(s2) == Tuple{c, left} : Ended()}) -> Free(c, q, n):
  free_rep(n, k, c, q, then_of(n, s2, batch, d, nx, next, limits, at, q, eq, t, c, left, e))

# whoever asks again has at once what a page has told
def once_told(+n: Sl.News, k: Sl.News.Counts(n), +i: S.Instance, +batch: List<&2, S.Question>, -implied: Contract.ImpliedVerdict, s: V.Session, h: Sp.Serves(s, i, batch, implied), +fuel: U32, +limits: Contract.Limits) ->
  Sl.Said.Then.Of(Sp.solver(), V.Page.rows, n, batch, V.Solver.page(s, fuel, limits), q => _ => c => Free(c, q, n)):
  Rw.page_is(s, i, batch, implied, h, fuel, limits, x => Sl.Said.Then.Of(Sp.solver(), V.Page.rows, n, batch, x, q => _ => c => Free(c, q, n)),
    c => again => next => r => _ => s2 => done => nx => at => q => eq => t => d => left => e =>
      free_then(n, k, s2, batch, P.Paid.c(Rw.Work(c, fuel, batch, again)), nx, next, limits, at, q, eq, t, d, left, e))

# And it stays
# ------------

def Has(s: V.Session, q: S.Question, n: Sl.News) -> Type:
  Sl.Has(Sp.solver(), V.Page.rows, s, q, n)

def free_same(-c: V.Compiled, -d: V.Compiled, -q: S.Question, -n: Sl.News, e: {c == d : V.Compiled}, h: Free(c, q, n)) -> Free(d, q, n):
  %e : Free(_, q, n)
  h

def has_start(-c: V.Compiled, -batch: List<&2, S.Question>, -implied: Contract.ImpliedVerdict, -q: S.Question, -n: Sl.News, h: Free(c, q, n)) -> Has(V.Solver.start(c, batch, implied), q, n):
  d => left => e => free_same(c, d, q, n, Equal.cong(Ended(), V.Compiled, x => Ended.c(x), Tuple{c, batch}, Tuple{d, left}, e), h)

def more_then(-x: V.Say, -y: V.Say, -z: V.Say, a: G.More<x, y>, b: G.More<y, z>) -> G.More<x, z>:
  match a b:
    case G.More{f, g} G.More{f2, g2}:
      G.More{h => f2(f(h)), h => g2(g(h))}

# the news of one compiled instance is news of the next one
def pass(+c: V.Compiled, +fuel: U32, +batch: List<&2, S.Question>, +again: Bool, +q: S.Question, +n: Sl.News, k: Sl.News.Counts(n), t: Y.Told(n, V.Say.of(c, q, True{}))) -> Free(P.Paid.c(Rw.Work(c, fuel, batch, again)), q, n):
  +d = P.Paid.c(Rw.Work(c, fuel, batch, again))
  +limits => allowed => first(d, q, 0, limits, p => Y.News.On(p, 0n, n),
    Y.tell(n, First.page(d, q, 0, limits), 0n, V.Say.of(Spent(d, q, 0), q, P.Limits.room(limits)), one_said(d, q, 0, limits, allowed),
      stays(n, k, V.Say.of(c, q, True{}), V.Say.of(Spent(d, q, 0), q, P.Limits.room(limits)),
        more_then(V.Say.of(c, q, True{}), V.Say.of(d, q, True{}), V.Say.of(Spent(d, q, 0), q, P.Limits.room(limits)),
          G.work_more(c, fuel, batch, again, q, True{}, True{}), G.work_more(d, 0, [q], False{}, q, True{}, P.Limits.room(limits))), t)))

def has_next(+c: V.Compiled, +fuel: U32, +batch: List<&2, S.Question>, +again: Bool, -s: V.Session, -s2: V.Session, +q: S.Question, +n: Sl.News, k: Sl.News.Counts(n), before: Rw.Next<batch, c, s>, after: Rw.Next<batch, P.Paid.c(Rw.Work(c, fuel, batch, again)), s2>, h: Has(s, q, n)) ->
  Has(s2, q, n):
  match before:
    case Rw.Next{e}:
      d => left => e2 => free_same(P.Paid.c(Rw.Work(c, fuel, batch, again)), d, q, n, back_c(s2, batch, P.Paid.c(Rw.Work(c, fuel, batch, again)), d, left, after, e2),
        pass(c, fuel, batch, again, q, n, k, free_back(c, q, n, h(c, batch, e))))

def once_stays(+i: S.Instance, +batch: List<&2, S.Question>, -implied: Contract.ImpliedVerdict, +q: S.Question, +n: Sl.News, k: Sl.News.Counts(n), +s: V.Session, h: Sp.Serves(s, i, batch, implied), g: Has(s, q, n), +fuel: U32, +limits: Contract.Limits) ->
  Sl.Has.Next(Sp.solver(), V.Page.rows, V.Solver.page(s, fuel, limits), q, n):
  Rw.page_is(s, i, batch, implied, h, fuel, limits, x => Sl.Has.Next(Sp.solver(), V.Page.rows, x, q, n),
    c => again => next => r => before => s2 => done => after => has_next(c, fuel, batch, again, s, s2, q, n, k, before, after, g))

# Law.Once, whole
def law_once() -> Sl.Law.Once(Sp.solver(), V.Page.rows):
  Tuple{
    n => k => i => batch => implied => s => h => fuel => limits => once_told(n, k, i, batch, implied, s, h, fuel, limits),
    i => batch => implied => q => n => k => Tuple{c => r => h => has_start(c, batch, implied, q, n, h), s => h => g => fuel => limits => once_stays(i, batch, implied, q, n, k, s, h, g, fuel, limits)}}
