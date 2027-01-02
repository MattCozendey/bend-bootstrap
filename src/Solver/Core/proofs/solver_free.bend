import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../search.bend as F
import ../solver_spec.bend as Sp
import ./solver_answers.bend as An
import ./solver_page.bend as P
import ./solver_rows.bend as Rw
import ./solver_say.bend as Y
import ./solver_went.bend as Wt
import ./solver_seen.bend as Se
import ./maker.bend as Mk

# Law.Once: what a page has told costs no fuel again
# ==================================================


def one_said(+c: V.Compiled, +q: D.Question, +limits: Contract.Limits, allowed: Sl.Some.Allowed(Contract.Limits.max_answers_per_page(limits))) ->
  {V.Page.at(P.The(c, [q], 0n, limits), 0n) == Some{V.Say.of(c, q, P.Limits.room(limits))} : Maybe<&2, V.Say>}:
  -t1 = P.Limits.room(limits)
  {\{An.Pred: m0 => em => (%Equal.sym(Nat, P.Limits.m(limits), 1n+m0, em) : {V.Page.at(V.Page{0n, V.Says.of(_, [q], c, t1)}, 0n) == Some{V.Say.of(c, q, t1)} : Maybe<&2, V.Say>}; {==}); \{}} : @x2: An.Pred<P.Limits.m(limits)> -> {V.Page.at(P.The(c, [q], 0n, limits), 0n) == Some{V.Say.of(c, q, t1)} : Maybe<&2, V.Say>}}(An.pred(P.Limits.m(limits), Contract.Limits.max_answers_per_page(limits), {==}, allowed))

def Nothing(-X: Type, s: F.Session<X>) -> Type:
  Empty

# Q holds of the first page of the one question
def First(~X: Type, ~ma: Mk.Maker<X>, c: V.Compiled, held: P.Held(X), st: V.Stay, +q: D.Question, fuel: U32, limits: Contract.Limits, -Q: V.Page -> Type) -> Type:
  Sl.Pages.Say(1n, Mk.solver(~X, ~ma), F.Session{V.Session{c, [q], [q], 0n, False{}}, held, st}, fuel, limits, Q)

def First.Of(~X: Type, ~ma: Mk.Maker<X>, x: P.Solved(X), -Q: V.Page -> Type) -> Type:
  Sl.Solved.Say(Mk.solver(~X, ~ma), x, Q, s => Nothing(X, s))

# with no fuel, the core does nothing and the first page lists what c says
def first_is(~X: Type, ~ma: Mk.Maker<X>, +c: V.Compiled, -held: P.Held(X), -st: V.Stay, +q: D.Question, +limits: Contract.Limits) ->
  {Mk.page(~X, ~ma, F.Session{V.Session{c, [q], [q], 0n, False{}}, held, st}, 0, limits) == P.After(X, F.Step{c, held, 0, False{}}, [q], [q], 0n, False{}, limits, st) : P.Solved(X)}:
  match c limits:
    case V.Compiled{_, _, _, _, _, V.Tried{_, _, _, _, _, _, _}, _, _} Contract.Limits{_, _, _, _}:
      {==}

def page_back(~X: Type, ~ma: Mk.Maker<X>, rest: List<&2, D.Question>, -c: V.Compiled, -held: P.Held(X), -batch: List<&2, D.Question>, -next: Nat, -again: Bool, -page: V.Page, -fuel: U32, -st: V.Stay, -Q: V.Page -> Type,
  h: First.Of(~X, ~ma, F.Solved.held(X, V.Session.of(rest, c, batch, next, again, page, fuel), held, st), Q)) -> Q(page):
  match rest h:
    case Nil{} Inl{x}:
      x
    case _ Inr{x}:
      Empty.absurd(Q(page), x)
    case Con{_, _} Inl{x}:
      x
def after_back(~X: Type, ~ma: Mk.Maker<X>, +c: V.Compiled, -held: P.Held(X), -st: V.Stay, +q: D.Question, limits: Contract.Limits, -Q: V.Page -> Type, h: First.Of(~X, ~ma, P.After(X, F.Step{c, held, 0, False{}}, [q], [q], 0n, False{}, limits, st), Q)) -> Q(P.The(P.Seen(c, [q], limits), [q], 0n, limits)):
  match limits:
    case Contract.Limits{+a, +b, +cs, +ks}:
      page_back(~X, ~ma, D.Questions.drop(U32.to_nat(a), [q]), P.Seen(c, [q], limits), held, [q], Nat.add(0n, U32.to_nat(a)), False{}, P.The(P.Seen(c, [q], limits), [q], 0n, limits), 0, st, Q, h)

def stays(n: Sl.News, s: Sl.News.Counts(n), +y: V.Say, +y2: V.Say, m: Y.More<y, y2>, t: Y.Told(n, y)) -> Y.Told(n, y2):
  match n m:
    case Sl.News.verdict{v} Y.More{f, _}:
      {\{V.Say.found: _ => ev2 => go2 => (%ev2 : {Sp.Say.verdict(y2) == _ : Contract.Verdict}; {\{V.Say.found: _ => h2 => {==}; \{V.Say.unknown: _ => h2 => K.ff({Contract.Verdict.Unknown{} == Contract.Verdict.Found{} : Contract.Verdict}, h2); \{}}} : @y3: V.Say -> @h2: K.Yes(Y.Is.found(y3)) -> {Sp.Say.verdict(y3) == Contract.Verdict.Found{} : Contract.Verdict}}(y2, go2({==}))); \{V.Say.unknown: _ => ev2 => go2 => Empty.absurd({Sp.Say.verdict(y2) == v : Contract.Verdict}, s(Equal.sym(Contract.Verdict, Contract.Verdict.Unknown{}, v, ev2))); \{}}} : @y4: V.Say -> @ev2: {Sp.Say.verdict(y4) == v : Contract.Verdict} -> @go2: (K.Yes(Y.Is.found(y4)) -> K.Yes(Y.Is.found(y2))) -> {Sp.Say.verdict(y2) == v : Contract.Verdict}}(y, t, f)
    case Sl.News.hint{} Y.More{_, g}:
      g(t)
    case Sl.News.cost{_, _} _:
      Empty.absurd(Y.Told(n, y2), s)

def Free(~X: Type, ~ma: Mk.Maker<X>, c: F.Kept<X>, q: D.Question, n: Sl.News) -> Type:
  Sl.Free(Mk.solver(~X, ~ma), V.Page.rows, c, q, n)

# who asks c has at once what c says, and what y tells when c says as much
def free_by(~X: Type, ~ma: Mk.Maker<X>, +c: V.Compiled, -held: P.Held(X), -st: V.Stay, +q: D.Question, +n: Sl.News, s: Sl.News.Counts(n), +y: V.Say, m: @room: Bool -> Y.More<y, V.Say.of(c, q, room)>, t: Y.Told(n, y)) -> Free(~X, ~ma, F.Kept{c, held, st}, q, n):
  +limits => allowed => (+t2 = P.Limits.room(limits); (+t1 = P.Seen(c, [q], limits); (%Equal.sym(P.Solved(X), Mk.page(~X, ~ma, F.Session{V.Session{c, [q], [q], 0n, False{}}, held, st}, 0, limits), P.After(X, F.Step{c, held, 0, False{}}, [q], [q], 0n, False{}, limits, st), first_is(~X, ~ma, c, held, st, q, limits)) : First.Of(~X, ~ma, _, p => Y.News.On(~X, ~ma, p, 0n, n)); P.after(X, c, held, 0, False{}, [q], [q], 0n, False{}, limits, st, x => First.Of(~X, ~ma, x, p => Y.News.On(~X, ~ma, p, 0n, n)), P.on_page(~X, ~ma, D.Questions.drop(P.Limits.m(limits), [q]), t1, held, [q], Nat.add(0n, P.Limits.m(limits)), False{}, P.The(t1, [q], 0n, limits), 0, st, p => Y.News.On(~X, ~ma, p, 0n, n), s2 => Nothing(X, s2), Y.tell(~X, ~ma, n, P.The(t1, [q], 0n, limits), 0n, V.Say.of(t1, q, t2), one_said(t1, q, limits, allowed),
      (%Equal.sym(V.Say, V.Say.of(t1, q, t2), V.Say.of(c, q, t2), Se.seen_same(c, P.Limits.m(limits), q, t2)) : Y.Told(n, _);
       stays(n, s, y, V.Say.of(c, q, t2), m(t2), t))))))))

def free(~X: Type, ~ma: Mk.Maker<X>, +c: V.Compiled, -held: P.Held(X), -st: V.Stay, +q: D.Question, +n: Sl.News, s: Sl.News.Counts(n), +room: Bool, t: Y.Told(n, V.Say.of(c, q, room))) -> Free(~X, ~ma, F.Kept{c, held, st}, q, n):
  free_by(~X, ~ma, c, held, st, q, n, s, V.Say.of(c, q, room), room2 => Wt.same_say(c, q, room, room2), t)

def on_say(-p: V.Page, -at: Nat, +n: Sl.News, +y: V.Say, e: {V.Page.at(p, at) == Some{y} : Maybe<&2, V.Say>}, o: Y.On<p, at, n>) -> Y.Told(n, y):
  match o:
    case Y.On{+z, ez, t}:
      %Rw.some_eq(z, y, (%ez : {_ == Some{y} : Maybe<&2, V.Say>}; e)) : Y.Told(n, _)
      t

def Some.limits() -> Contract.Limits:
  Contract.Limits{1, 1, 1, 1}

# what is free is what c says
def free_back(~X: Type, ~ma: Mk.Maker<X>, +c: V.Compiled, -held: P.Held(X), -st: V.Stay, +q: D.Question, +n: Sl.News, h: Free(~X, ~ma, F.Kept{c, held, st}, q, n)) -> Y.Told(n, V.Say.of(c, q, True{})):
  +t1 = P.Seen(c, [q], Some.limits())
  %Se.seen_same(c, P.Limits.m(Some.limits()), q, True{}) : Y.Told(n, _)
  on_say(P.The(t1, [q], 0n, Some.limits()), 0n, n, V.Say.of(t1, q, True{}), one_said(t1, q, Some.limits(), {==}),
    Y.tells(~X, ~ma, n, P.The(t1, [q], 0n, Some.limits()), 0n, after_back(~X, ~ma, c, held, st, q, Some.limits(), p => Y.News.On(~X, ~ma, p, 0n, n), (%first_is(~X, ~ma, c, held, st, q, Some.limits()) : First.Of(~X, ~ma, _, p => Y.News.On(~X, ~ma, p, 0n, n)); h(Some.limits(), {==})))))

# A page and what it gives back
# -----------------------------

def Ended() -> Type:
  V.Compiled & List<&2, D.Question>

def Ended.c(x: Ended()) -> V.Compiled:
  match x:
    case Tuple{c, _}:
      c

def Both.c(-X: Type, x: F.Kept<X> & List<&2, D.Question>) -> V.Compiled:
  match x:
    case Tuple{k, _}:
      match k:
        case F.Kept{c, _, _}:
          c

def Both.kept(-X: Type, x: F.Kept<X> & List<&2, D.Question>) -> F.Kept<X>:
  match x:
    case Tuple{k, _}:
      k

# y is what c says of the question that is asked at the position
def same_question(-batch: List<&2, D.Question>, +c: V.Compiled, +room: Bool, -at: Nat, -y: V.Say, +q: D.Question, eq: P.At(batch, at, q), o: Rw.Of<batch, c, room, at, y>) -> {V.Say.of(c, q, room) == y : V.Say}:
  match o:
    case Rw.Of{+p, ep, ey}:
      %ey : {V.Say.of(c, q, room) == _ : V.Say}
      Equal.cong(Maybe<&1, D.Question>, V.Say, m => V.Say.of(c, {\{Some: p2 => p2; \{None: q; \{}}} : @m2: Maybe<&1, D.Question> -> D.Question}(m), room), Some{q}, Some{p},
          (%eq : {_ == Some{p} : Maybe<&1, D.Question>}; ep))

# what a page tells of a question, the compiled instance that comes back says of it
def told_back(~X: Type, ~ma: Mk.Maker<X>, +d: V.Compiled, +batch: List<&2, D.Question>, +next: Nat, +limits: Contract.Limits, +at: Nat, +q: D.Question, eq: P.At(batch, at, q), +n: Sl.News,
  t: Y.News.On(~X, ~ma, P.The(d, D.Questions.drop(next, batch), next, limits), at, n)) -> Y.Told(n, V.Say.of(d, q, P.Limits.room(limits))):
  +t3 = P.The(d, D.Questions.drop(next, batch), next, limits)
  +t1 = P.Limits.room(limits)
  {\{Y.On: +y => e => t2 => (%Equal.sym(V.Say, V.Say.of(d, q, t1), y, same_question(batch, d, t1, at, y, q, eq, Rw.of_page(P.Limits.m(limits), batch, next, at, d, t1, y, e))) : Y.Told(n, _); t2); \{}} : @o2: Y.On<t3, at, n> -> Y.Told(n, V.Say.of(d, q, t1))}(Y.tells(~X, ~ma, n, t3, at, t))

# the session gives back c, so what it gives back is c
def back_c(~X: Type, s: F.Session<X>, -batch: List<&2, D.Question>, -c: V.Compiled, -k: V.Compiled, -held: P.Held(X), -st: V.Stay, -left: List<&2, D.Question>, nx: Rw.Next(X, batch, c, s), e: {F.Solver.end(~X, s) == Tuple{F.Kept{k, held, st}, left} : F.Kept<X> & List<&2, D.Question>}) -> {c == k : V.Compiled}:
  match s:
    case F.Session{V.Session{d, asked, _, _, again}, held0, st0}:
      %nx : {Ended.c(_) == k : V.Compiled}
      %e : {Both.c(X, Tuple{F.Kept{d, held0, st0}, asked}) == Both.c(X, _) : V.Compiled}
      {==}

# whoever asks again has at once what a page has told
def once_then(~X: Type, ~ma: Mk.Maker<X>, +n: Sl.News, s: Sl.News.Counts(n), s2: F.Session<X>, +batch: List<&2, D.Question>, +d: V.Compiled, nx: Rw.Next(X, batch, d, s2), +next: Nat, +limits: Contract.Limits, +at: Nat, +q: D.Question, eq: P.At(batch, at, q),
  t: Y.News.On(~X, ~ma, P.The(d, D.Questions.drop(next, batch), next, limits), at, n), c: F.Kept<X>, -left: List<&2, D.Question>, e: {F.Solver.end(~X, s2) == Tuple{c, left} : F.Kept<X> & List<&2, D.Question>}) -> Free(~X, ~ma, c, q, n):
  match c:
    case F.Kept{+k, held, st}:
      free(~X, ~ma, k, held, st, q, n, s, P.Limits.room(limits), (%back_c(~X, s2, batch, d, k, held, st, left, nx, e) : Y.Told(n, V.Say.of(_, q, P.Limits.room(limits))); told_back(~X, ~ma, d, batch, next, limits, at, q, eq, n, t)))

# And it stays
# ------------

def Has(~X: Type, ~ma: Mk.Maker<X>, s: F.Session<X>, q: D.Question, n: Sl.News) -> Type:
  Sl.Has(Mk.solver(~X, ~ma), V.Page.rows, s, q, n)

def has_start(~X: Type, ~ma: Mk.Maker<X>, c: F.Kept<X>, +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, -q: D.Question, -n: Sl.News, h: Free(~X, ~ma, c, q, n)) -> Has(~X, ~ma, F.Solver.start(~X, c, batch, implied), q, n):
  match c:
    case F.Kept{c, held, st}:
      d => left => e => (%e : Free(~X, ~ma, Both.kept(X, _), q, n); h)

# what the session has, its compiled instance says
def has_back(~X: Type, ~ma: Mk.Maker<X>, +c: V.Compiled, -held: P.Held(X), +batch: List<&2, D.Question>, -left: List<&2, D.Question>, -next: Nat, -again: Bool, -st: V.Stay, +q: D.Question, +n: Sl.News, h: Has(~X, ~ma, F.Session{V.Session{c, batch, left, next, again}, held, st}, q, n)) -> Y.Told(n, V.Say.of(c, q, True{})):
  free_back(~X, ~ma, c, held, st, q, n, h(F.Kept{c, held, st}, batch, {==}))

def has_told(~X: Type, ~ma: Mk.Maker<X>, s2: F.Session<X>, -batch: List<&2, D.Question>, +c2: V.Compiled, nx: Rw.Next(X, batch, c2, s2), +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n), +y: V.Say, m: @room: Bool -> Y.More<y, V.Say.of(c2, q, room)>, t: Y.Told(n, y)) ->
  Has(~X, ~ma, s2, q, n):
  match s2:
    case F.Session{V.Session{+d, asked, _, _, _}, held, st}:
      e => left => e2 => (%e2 : Free(~X, ~ma, Both.kept(X, _), q, n);
        free_by(~X, ~ma, d, held, st, q, n, k, y, (%Equal.sym(V.Compiled, d, c2, (%nx : {Ended.c(Tuple{d, asked}) == Ended.c(_) : V.Compiled}; {==})) : @room: Bool -> Y.More<y, V.Say.of(_, q, room)>; m), t))

def then_has(~X: Type, ~ma: Mk.Maker<X>, -i: D.Instance, +c1: V.Compiled, -fuel: U32, +c2: V.Compiled, -fuel2: U32, w: Rw.Went<i, c1, fuel, c2, fuel2>, s2: F.Session<X>, -batch: List<&2, D.Question>, nx: Rw.Next(X, batch, c2, s2), +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n), t: Y.Told(n, V.Say.of(c1, q, True{}))) ->
  Has(~X, ~ma, s2, q, n):
  match w:
    case Rw.Went{_, _, f}:
      has_told(~X, ~ma, s2, batch, c2, nx, q, n, k, V.Say.of(c1, q, True{}), room => f(q, True{}, room), t)

def stays_of(~X: Type, ~ma: Mk.Maker<X>, +c: V.Compiled, held: P.Held(X), st: V.Stay, +asked: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, +again: Bool, +i: D.Instance, +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n),
  h: Sp.Session.Serves(X, F.Session{V.Session{c, asked, left, next, again}, held, st}, i, batch, implied), t: Y.Told(n, V.Say.of(c, q, True{})), +fuel: U32, +limits: Contract.Limits) ->
  Sl.Has.Next(Mk.solver(~X, ~ma), V.Page.rows, Mk.page(~X, ~ma, F.Session{V.Session{c, asked, left, next, again}, held, st}, fuel, limits), q, n):
  Wt.page.of(~X, ~ma, F.Session{V.Session{c, asked, left, next, again}, held, st}, i, batch, implied, h, fuel, limits, x => Sl.Has.Next(Mk.solver(~X, ~ma), V.Page.rows, x, q, n),
    c1 => again => next => r => before => c2 => fuel2 => w => s2 => done => after => _ => then_has(~X, ~ma, i, c1, fuel, c2, fuel2, w, s2, batch, after, q, n, k,
      (%before : Y.Told(n, V.Say.of(Ended.c(_), q, True{})); t)))

def once_stays(~X: Type, ~ma: Mk.Maker<X>, s: F.Session<X>, +i: D.Instance, +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n), h: Sp.Session.Serves(X, s, i, batch, implied), g: Has(~X, ~ma, s, q, n), +fuel: U32, +limits: Contract.Limits) ->
  Sl.Has.Next(Mk.solver(~X, ~ma), V.Page.rows, Mk.page(~X, ~ma, s, fuel, limits), q, n):
  match s:
    case F.Session{V.Session{+c, +asked, +left, +next, +again}, held, st}:
      stays_of(~X, ~ma, c, held, st, asked, left, next, again, i, batch, implied, q, n, k, h, has_back(~X, ~ma, c, held, asked, left, next, again, st, q, n, g), fuel, limits)

def once_told(~X: Type, ~ma: Mk.Maker<X>, +n: Sl.News, k: Sl.News.Counts(n), +i: D.Instance, +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, s: F.Session<X>, h: Sp.Session.Serves(X, s, i, batch, implied), +fuel: U32, +limits: Contract.Limits) ->
  Sl.Said.Then.Of(Mk.solver(~X, ~ma), V.Page.rows, n, batch, Mk.page(~X, ~ma, s, fuel, limits), q => _ => c => Free(~X, ~ma, c, q, n)):
  Wt.page.of(~X, ~ma, s, i, batch, implied, h, fuel, limits, x => Sl.Said.Then.Of(Mk.solver(~X, ~ma), V.Page.rows, n, batch, x, q => _ => c => Free(~X, ~ma, c, q, n)),
    c => again => +next => r => _ => +c2 => fuel2 => w => s2 => done => nx => _ => +at => +q => eq => t => d => left => e => once_then(~X, ~ma, n, k, s2, batch, c2, nx, next, limits, at, q, eq, t, d, left, e))

# Law.Once, whole
def law_once(~X: Type, ~ma: Mk.Maker<X>) -> Sl.Law.Once(Mk.solver(~X, ~ma), V.Page.rows):
  Tuple{
    n => k => i => batch => implied => s => h => fuel => limits => once_told(~X, ~ma, n, k, i, batch, implied, s, h, fuel, limits),
    i => +batch => implied => q => n => k => Tuple{c => r => h => has_start(~X, ~ma, c, batch, implied, q, n, h), s => h => g => fuel => limits => once_stays(~X, ~ma, s, i, batch, implied, q, n, k, h, g, fuel, limits)}}
