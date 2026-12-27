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
import ./solver_answers.bend as An
import ./solver_page.bend as P
import ./solver_rows.bend as Rw
import ./solver_say.bend as Y
import ./solver_went.bend as Wt
import ./solver_seen.bend as Se

# Law.Once: what a page has told costs no fuel again
# ==================================================

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

# The first page of the one question
# ----------------------------------

def says_one(+m: Nat, +m0: Nat, em: {m == 1n+m0 : Nat}, +c: V.Compiled, +q: D.Question, +room: Bool) -> {V.Page.at(V.Page{0n, V.Says.of(m, [q], c, room)}, 0n) == Some{V.Say.of(c, q, room)} : Maybe<&2, V.Say>}:
  %Equal.sym(Nat, m, 1n+m0, em) : {V.Page.at(V.Page{0n, V.Says.of(_, [q], c, room)}, 0n) == Some{V.Say.of(c, q, room)} : Maybe<&2, V.Say>}
  {==}

def says_pred(+limits: Contract.Limits, +c: V.Compiled, +q: D.Question, x: An.Pred<P.Limits.m(limits)>) ->
  {V.Page.at(P.The(c, [q], 0n, limits), 0n) == Some{V.Say.of(c, q, P.Limits.room(limits))} : Maybe<&2, V.Say>}:
  match x:
    case An.Pred{m0, em}:
      says_one(P.Limits.m(limits), m0, em, c, q, P.Limits.room(limits))

def one_said(+c: V.Compiled, +q: D.Question, +limits: Contract.Limits, allowed: Sl.Some.Allowed(Contract.Limits.max_answers_per_page(limits))) ->
  {V.Page.at(P.The(c, [q], 0n, limits), 0n) == Some{V.Say.of(c, q, P.Limits.room(limits))} : Maybe<&2, V.Say>}:
  says_pred(limits, c, q, An.pred(P.Limits.m(limits), Contract.Limits.max_answers_per_page(limits), {==}, allowed))

def Nothing(-X: Type, s: F.Session<X>) -> Type:
  Empty

# Q holds of the first page of the one question
def First(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, c: V.Compiled, held: P.Held(X), +q: D.Question, fuel: U32, limits: Contract.Limits, st: V.Stay, -Q: V.Page -> Type) -> Type:
  Sl.Pages.Say(1n, Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Session{V.Session{c, [q], [q], 0n, False{}}, held, st}, fuel, limits, Q)

# without fuel the core does nothing
def idle(c: V.Compiled, +q: D.Question, -st: V.Stay) -> {V.Compiled.work(c, 0, [q], False{}, st) == (V.Paid{c, 0}, st) : V.Paid & V.Stay}:
  match c:
    case V.Compiled{i, names, bad, whole, over, V.Tried{w, x, ps, os, fs, runs, gs}, more, turns}:
      {==}

def First.Of(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, x: P.Solved(X), -Q: V.Page -> Type) -> Type:
  Sl.Solved.Say(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), x, Q, s => Nothing(X, s))

# with no fuel, the first page lists what c says
def first_is(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, -held: P.Held(X), +q: D.Question, +limits: Contract.Limits, -st: V.Stay) ->
  {F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, [q], [q], 0n, False{}}, held, st}, 0, limits) == P.After(X, F.Step{c, held, 0, False{}}, [q], [q], 0n, False{}, limits, st) : P.Solved(X)}:
  match limits:
    case Contract.Limits{+a, +b, +cs, +ks}:
      %Equal.sym(V.Paid & V.Stay, V.Compiled.work(c, 0, [q], False{}, st), (V.Paid{c, 0}, st), idle(c, q, st)) : {F.Solver.page.paid(~X, ~make, ~edit, ~propose, ~steps, _, held, U32.to_nat(a), Bool.not(U32.is_zero(b)), [q], [q], 0n, False{}) == P.After(X, F.Step{c, held, 0, False{}}, [q], [q], 0n, False{}, Contract.Limits{a, b, cs, ks}, st) : P.Solved(X)}
      {==}

def first(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, -held: P.Held(X), +q: D.Question, +limits: Contract.Limits, -st: V.Stay, -Q: V.Page -> Type, h: Q(P.The(P.Seen(c, [q], limits), [q], 0n, limits))) -> First(~X, ~make, ~edit, ~propose, ~steps, c, held, q, 0, limits, st, Q):
  %Equal.sym(P.Solved(X), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, [q], [q], 0n, False{}}, held, st}, 0, limits), P.After(X, F.Step{c, held, 0, False{}}, [q], [q], 0n, False{}, limits, st), first_is(~X, ~make, ~edit, ~propose, ~steps, c, held, q, limits, st)) : First.Of(~X, ~make, ~edit, ~propose, ~steps, _, Q)
  P.after(X, c, held, 0, False{}, [q], [q], 0n, False{}, limits, st, x => First.Of(~X, ~make, ~edit, ~propose, ~steps, x, Q),
    P.on_page(~X, ~make, ~edit, ~propose, ~steps, D.Questions.drop(P.Limits.m(limits), [q]), P.Seen(c, [q], limits), held, [q], Nat.add(0n, P.Limits.m(limits)), False{}, P.The(P.Seen(c, [q], limits), [q], 0n, limits), 0, Q, s => Nothing(X, s), st, h))

def page_back(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, rest: List<&2, D.Question>, -c: V.Compiled, -held: P.Held(X), -batch: List<&2, D.Question>, -next: Nat, -again: Bool, -page: V.Page, -fuel: U32, -Q: V.Page -> Type, -st: V.Stay,
  h: First.Of(~X, ~make, ~edit, ~propose, ~steps, F.Solved.held(X, V.Session.of(rest, c, batch, next, again, page, fuel), held, st), Q)) -> Q(page):
  match rest h:
    case Nil{} Inl{x}:
      x
    case Nil{} Inr{x}:
      Empty.absurd(Q(page), x)
    case Con{_, _} Inl{x}:
      x
    case Con{_, _} Inr{x}:
      Empty.absurd(Q(page), x)

def after_back(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, -held: P.Held(X), +q: D.Question, limits: Contract.Limits, -Q: V.Page -> Type, -st: V.Stay, h: First.Of(~X, ~make, ~edit, ~propose, ~steps, P.After(X, F.Step{c, held, 0, False{}}, [q], [q], 0n, False{}, limits, st), Q)) -> Q(P.The(P.Seen(c, [q], limits), [q], 0n, limits)):
  match limits:
    case Contract.Limits{+a, +b, +cs, +ks}:
      page_back(~X, ~make, ~edit, ~propose, ~steps, D.Questions.drop(U32.to_nat(a), [q]), P.Seen(c, [q], Contract.Limits{a, b, cs, ks}), held, [q], Nat.add(0n, U32.to_nat(a)), False{}, P.The(P.Seen(c, [q], Contract.Limits{a, b, cs, ks}), [q], 0n, Contract.Limits{a, b, cs, ks}), 0, Q, st, h)

def first_back(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, -held: P.Held(X), +q: D.Question, +limits: Contract.Limits, -st: V.Stay, -Q: V.Page -> Type, h: First(~X, ~make, ~edit, ~propose, ~steps, c, held, q, 0, limits, st, Q)) -> Q(P.The(P.Seen(c, [q], limits), [q], 0n, limits)):
  after_back(~X, ~make, ~edit, ~propose, ~steps, c, held, q, limits, Q, st, (%first_is(~X, ~make, ~edit, ~propose, ~steps, c, held, q, limits, st) : First.Of(~X, ~make, ~edit, ~propose, ~steps, _, Q); h))

# News that counts stays
# ----------------------

def found_is(y: V.Say, h: Is(Y.Is.found(y))) -> {Sp.Say.verdict(y) == Contract.Verdict.Found{} : Contract.Verdict}:
  match y:
    case V.Say.found{_}:
      {==}
    case V.Say.unknown{hs}:
      K.ff({Contract.Verdict.Unknown{} == Contract.Verdict.Found{} : Contract.Verdict}, h)

def verdict_stays(y: V.Say, +y2: V.Say, -v: Contract.Verdict, s: Sl.Sure(v), ev: {Sp.Say.verdict(y) == v : Contract.Verdict}, go: Is(Y.Is.found(y)) -> Is(Y.Is.found(y2))) -> {Sp.Say.verdict(y2) == v : Contract.Verdict}:
  match y:
    case V.Say.found{_}:
      Equal.trans(Contract.Verdict, Sp.Say.verdict(y2), Contract.Verdict.Found{}, v, found_is(y2, go({==})), ev)
    case V.Say.unknown{hs}:
      Empty.absurd({Sp.Say.verdict(y2) == v : Contract.Verdict}, s(Equal.sym(Contract.Verdict, Contract.Verdict.Unknown{}, v, ev)))

def stays(n: Sl.News, s: Sl.News.Counts(n), +y: V.Say, +y2: V.Say, m: Y.More<y, y2>, t: Y.Told(n, y)) -> Y.Told(n, y2):
  match n m:
    case Sl.News.verdict{v} Y.More{f, _}:
      verdict_stays(y, y2, v, s, t, f)
    case Sl.News.hint{} Y.More{_, g}:
      g(t)
    case Sl.News.cost{k, units} _:
      Empty.absurd(Y.Told(Sl.News.cost{k, units}, y2), s)

def Free(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, c: F.Kept<X>, q: D.Question, n: Sl.News) -> Type:
  Sl.Free(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, c, q, n)

# who asks c has at once what c says, and what y tells when c says as much
def free_by(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, -held: P.Held(X), +q: D.Question, +n: Sl.News, s: Sl.News.Counts(n), +y: V.Say, m: @room: Bool -> Y.More<y, V.Say.of(c, q, room)>, t: Y.Told(n, y), -st: V.Stay) -> Free(~X, ~make, ~edit, ~propose, ~steps, F.Kept{c, held, st}, q, n):
  +limits => allowed => first(~X, ~make, ~edit, ~propose, ~steps, c, held, q, limits, st, p => Y.News.On(~X, ~make, ~edit, ~propose, ~steps, p, 0n, n),
    Y.tell(~X, ~make, ~edit, ~propose, ~steps, n, P.The(P.Seen(c, [q], limits), [q], 0n, limits), 0n, V.Say.of(P.Seen(c, [q], limits), q, P.Limits.room(limits)), one_said(P.Seen(c, [q], limits), q, limits, allowed),
      (%Equal.sym(V.Say, V.Say.of(P.Seen(c, [q], limits), q, P.Limits.room(limits)), V.Say.of(c, q, P.Limits.room(limits)), Se.seen_same(c, P.Limits.m(limits), q, P.Limits.room(limits))) : Y.Told(n, _);
       stays(n, s, y, V.Say.of(c, q, P.Limits.room(limits)), m(P.Limits.room(limits)), t))))

def free(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, -held: P.Held(X), +q: D.Question, +n: Sl.News, s: Sl.News.Counts(n), +room: Bool, t: Y.Told(n, V.Say.of(c, q, room)), -st: V.Stay) -> Free(~X, ~make, ~edit, ~propose, ~steps, F.Kept{c, held, st}, q, n):
  free_by(~X, ~make, ~edit, ~propose, ~steps, c, held, q, n, s, V.Say.of(c, q, room), +room2 => Wt.same_say(c, q, room, room2), t, st)

def on_say(-p: V.Page, -at: Nat, +n: Sl.News, +y: V.Say, e: {V.Page.at(p, at) == Some{y} : Maybe<&2, V.Say>}, o: Y.On<p, at, n>) -> Y.Told(n, y):
  match o:
    case Y.On{+z, ez, t}:
      %Rw.some_eq(z, y, Equal.trans(Maybe<&2, V.Say>, Some{z}, V.Page.at(p, at), Some{y}, Equal.sym(Maybe<&2, V.Say>, V.Page.at(p, at), Some{z}, ez), e)) : Y.Told(n, _)
      t

def Some.limits() -> Contract.Limits:
  Contract.Limits{1, 1, 1, 1}

# what is free is what c says
def free_back(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, -held: P.Held(X), +q: D.Question, +n: Sl.News, -st: V.Stay, h: Free(~X, ~make, ~edit, ~propose, ~steps, F.Kept{c, held, st}, q, n)) -> Y.Told(n, V.Say.of(c, q, True{})):
  %Se.seen_same(c, P.Limits.m(Some.limits()), q, True{}) : Y.Told(n, _)
  on_say(P.The(P.Seen(c, [q], Some.limits()), [q], 0n, Some.limits()), 0n, n, V.Say.of(P.Seen(c, [q], Some.limits()), q, True{}), one_said(P.Seen(c, [q], Some.limits()), q, Some.limits(), {==}),
    Y.tells(~X, ~make, ~edit, ~propose, ~steps, n, P.The(P.Seen(c, [q], Some.limits()), [q], 0n, Some.limits()), 0n, first_back(~X, ~make, ~edit, ~propose, ~steps, c, held, q, Some.limits(), st, p => Y.News.On(~X, ~make, ~edit, ~propose, ~steps, p, 0n, n), h(Some.limits(), {==}))))

# A page and what it gives back
# -----------------------------

def Ended() -> Type:
  V.Compiled & List<&2, D.Question>

def Ended.c(x: Ended()) -> V.Compiled:
  match x:
    case Tuple{c, _}:
      c

def Kept.c(-X: Type, x: F.Kept<X>) -> V.Compiled:
  match x:
    case F.Kept{c, _, _}:
      c

def Both.c(-X: Type, x: F.Kept<X> & List<&2, D.Question>) -> V.Compiled:
  match x:
    case Tuple{k, _}:
      Kept.c(X, k)

def Both.kept(-X: Type, x: F.Kept<X> & List<&2, D.Question>) -> F.Kept<X>:
  match x:
    case Tuple{k, _}:
      k

def question_or(m: Maybe<&1, D.Question>, q: D.Question) -> D.Question:
  match m:
    case Some{p}:
      p
    case None{}:
      q

# y is what c says of the question that is asked at the position
def same_question(-batch: List<&2, D.Question>, +c: V.Compiled, +room: Bool, -at: Nat, -y: V.Say, +q: D.Question, eq: P.At(batch, at, q), o: Rw.Of<batch, c, room, at, y>) -> {V.Say.of(c, q, room) == y : V.Say}:
  match o:
    case Rw.Of{+p, ep, ey}:
      Equal.trans(V.Say, V.Say.of(c, q, room), V.Say.of(c, p, room), y,
        Equal.cong(Maybe<&1, D.Question>, V.Say, m => V.Say.of(c, question_or(m, q), room), Some{q}, Some{p},
          Equal.trans(Maybe<&1, D.Question>, Some{q}, D.question_at(batch, at), Some{p}, Equal.sym(Maybe<&1, D.Question>, D.question_at(batch, at), Some{q}, eq), ep)), ey)

def on_page(+d: V.Compiled, +batch: List<&2, D.Question>, +next: Nat, +limits: Contract.Limits, +at: Nat, +q: D.Question, eq: P.At(batch, at, q), +n: Sl.News,
  o: Y.On<P.The(d, D.Questions.drop(next, batch), next, limits), at, n>) -> Y.Told(n, V.Say.of(d, q, P.Limits.room(limits))):
  match o:
    case Y.On{+y, e, t}:
      %Equal.sym(V.Say, V.Say.of(d, q, P.Limits.room(limits)), y, same_question(batch, d, P.Limits.room(limits), at, y, q, eq, Rw.of_page(P.Limits.m(limits), batch, next, at, d, P.Limits.room(limits), y, e))) : Y.Told(n, _)
      t

# what a page tells of a question, the compiled instance that comes back says of it
def told_back(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +d: V.Compiled, +batch: List<&2, D.Question>, +next: Nat, +limits: Contract.Limits, +at: Nat, +q: D.Question, eq: P.At(batch, at, q), +n: Sl.News,
  t: Y.News.On(~X, ~make, ~edit, ~propose, ~steps, P.The(d, D.Questions.drop(next, batch), next, limits), at, n)) -> Y.Told(n, V.Say.of(d, q, P.Limits.room(limits))):
  on_page(d, batch, next, limits, at, q, eq, n, Y.tells(~X, ~make, ~edit, ~propose, ~steps, n, P.The(d, D.Questions.drop(next, batch), next, limits), at, t))

# the session gives back c, so what it gives back is c
def back_c(~X: Type, s: F.Session<X>, -batch: List<&2, D.Question>, -c: V.Compiled, -k: V.Compiled, -held: P.Held(X), -left: List<&2, D.Question>, -st: V.Stay, nx: Rw.Next(X, batch, c, s), e: {F.Solver.end(~X, s) == Tuple{F.Kept{k, held, st}, left} : F.Kept<X> & List<&2, D.Question>}) -> {c == k : V.Compiled}:
  match s:
    case F.Session{V.Session{d, asked, rest, next, again}, held0, st0}:
      Equal.trans(V.Compiled, c, d, k, Equal.sym(V.Compiled, d, c, Equal.cong(Ended(), V.Compiled, x => Ended.c(x), Tuple{d, asked}, Tuple{c, batch}, nx)),
        Equal.cong(F.Kept<X> & List<&2, D.Question>, V.Compiled, x => Both.c(X, x), Tuple{F.Kept{d, held0, st0}, asked}, Tuple{F.Kept{k, held, st}, left}, e))

# whoever asks again has at once what a page has told
def once_then(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +n: Sl.News, s: Sl.News.Counts(n), s2: F.Session<X>, +batch: List<&2, D.Question>, +d: V.Compiled, nx: Rw.Next(X, batch, d, s2), +next: Nat, +limits: Contract.Limits, +at: Nat, +q: D.Question, eq: P.At(batch, at, q),
  t: Y.News.On(~X, ~make, ~edit, ~propose, ~steps, P.The(d, D.Questions.drop(next, batch), next, limits), at, n), c: F.Kept<X>, -left: List<&2, D.Question>, e: {F.Solver.end(~X, s2) == Tuple{c, left} : F.Kept<X> & List<&2, D.Question>}) -> Free(~X, ~make, ~edit, ~propose, ~steps, c, q, n):
  match c:
    case F.Kept{+k, held, st}:
      free(~X, ~make, ~edit, ~propose, ~steps, k, held, q, n, s, P.Limits.room(limits), (%back_c(~X, s2, batch, d, k, held, left, st, nx, e) : Y.Told(n, V.Say.of(_, q, P.Limits.room(limits))); told_back(~X, ~make, ~edit, ~propose, ~steps, d, batch, next, limits, at, q, eq, n, t)), st)

def once_told(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +n: Sl.News, k: Sl.News.Counts(n), +i: D.Instance, +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, s: F.Session<X>, h: Sp.Session.Serves(X, s, i, batch, implied), +fuel: U32, +limits: Contract.Limits) ->
  Sl.Said.Then.Of(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, n, batch, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, fuel, limits), q => _ => c => Free(~X, ~make, ~edit, ~propose, ~steps, c, q, n)):
  Wt.page(~X, ~make, ~edit, ~propose, ~steps, s, i, batch, implied, h, fuel, limits, x => Sl.Said.Then.Of(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, n, batch, x, q => _ => c => Free(~X, ~make, ~edit, ~propose, ~steps, c, q, n)),
    c => again => +next => r => _ => +c2 => fuel2 => w => s2 => done => nx => +at => +q => eq => t => d => left => e => once_then(~X, ~make, ~edit, ~propose, ~steps, n, k, s2, batch, c2, nx, next, limits, at, q, eq, t, d, left, e))

# And it stays
# ------------

def Has(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, s: F.Session<X>, q: D.Question, n: Sl.News) -> Type:
  Sl.Has(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, s, q, n)

def Ends(X: Type) -> Type:
  F.Kept<X> & List<&2, D.Question>

def has_start(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, c: F.Kept<X>, +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, -q: D.Question, -n: Sl.News, h: Free(~X, ~make, ~edit, ~propose, ~steps, c, q, n)) -> Has(~X, ~make, ~edit, ~propose, ~steps, F.Solver.start(~X, c, batch, implied), q, n):
  match c:
    case F.Kept{c, held, st}:
      d => left => e => (%Equal.cong(Ends(X), F.Kept<X>, x => Both.kept(X, x), Tuple{F.Kept{c, held, st}, batch}, Tuple{d, left}, e) : Free(~X, ~make, ~edit, ~propose, ~steps, _, q, n); h)

# what the session has, its compiled instance says
def has_back(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, -held: P.Held(X), +batch: List<&2, D.Question>, -left: List<&2, D.Question>, -next: Nat, -again: Bool, +q: D.Question, +n: Sl.News, -st: V.Stay, h: Has(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, batch, left, next, again}, held, st}, q, n)) -> Y.Told(n, V.Say.of(c, q, True{})):
  free_back(~X, ~make, ~edit, ~propose, ~steps, c, held, q, n, st, h(F.Kept{c, held, st}, batch, {==}))

def has_told(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, s2: F.Session<X>, -batch: List<&2, D.Question>, +c2: V.Compiled, nx: Rw.Next(X, batch, c2, s2), +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n), +y: V.Say, m: @room: Bool -> Y.More<y, V.Say.of(c2, q, room)>, t: Y.Told(n, y)) ->
  Has(~X, ~make, ~edit, ~propose, ~steps, s2, q, n):
  match s2:
    case F.Session{V.Session{+d, asked, rest, next, again}, held, st}:
      e => left => e2 => (%Equal.cong(Ends(X), F.Kept<X>, x => Both.kept(X, x), Tuple{F.Kept{d, held, st}, asked}, Tuple{e, left}, e2) : Free(~X, ~make, ~edit, ~propose, ~steps, _, q, n);
        free_by(~X, ~make, ~edit, ~propose, ~steps, d, held, q, n, k, y, (%Equal.sym(V.Compiled, d, c2, Equal.cong(Ended(), V.Compiled, x => Ended.c(x), Tuple{d, asked}, Tuple{c2, batch}, nx)) : @room: Bool -> Y.More<y, V.Say.of(_, q, room)>; m), t, st))

def then_has(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, -i: D.Instance, +c1: V.Compiled, -fuel: U32, +c2: V.Compiled, -fuel2: U32, w: Rw.Went<i, c1, fuel, c2, fuel2>, s2: F.Session<X>, -batch: List<&2, D.Question>, nx: Rw.Next(X, batch, c2, s2), +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n), t: Y.Told(n, V.Say.of(c1, q, True{}))) ->
  Has(~X, ~make, ~edit, ~propose, ~steps, s2, q, n):
  match w:
    case Rw.Went{r, le, f}:
      has_told(~X, ~make, ~edit, ~propose, ~steps, s2, batch, c2, nx, q, n, k, V.Say.of(c1, q, True{}), +room => f(q, True{}, room), t)

def stays_of(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, held: P.Held(X), st: V.Stay, +asked: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, +again: Bool, +i: D.Instance, +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n),
  h: Sp.Session.Serves(X, F.Session{V.Session{c, asked, left, next, again}, held, st}, i, batch, implied), t: Y.Told(n, V.Say.of(c, q, True{})), +fuel: U32, +limits: Contract.Limits) ->
  Sl.Has.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, asked, left, next, again}, held, st}, fuel, limits), q, n):
  Wt.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, asked, left, next, again}, held, st}, i, batch, implied, h, fuel, limits, x => Sl.Has.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, x, q, n),
    +c1 => again => next => r => before => +c2 => +fuel2 => w => s2 => done => after => then_has(~X, ~make, ~edit, ~propose, ~steps, i, c1, fuel, c2, fuel2, w, s2, batch, after, q, n, k,
      (%Equal.cong(Ended(), V.Compiled, x => Ended.c(x), Tuple{c, asked}, Tuple{c1, batch}, before) : Y.Told(n, V.Say.of(_, q, True{})); t)))

def once_stays(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, s: F.Session<X>, +i: D.Instance, +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n), h: Sp.Session.Serves(X, s, i, batch, implied), g: Has(~X, ~make, ~edit, ~propose, ~steps, s, q, n), +fuel: U32, +limits: Contract.Limits) ->
  Sl.Has.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, fuel, limits), q, n):
  match s:
    case F.Session{V.Session{+c, +asked, +left, +next, +again}, held, st}:
      stays_of(~X, ~make, ~edit, ~propose, ~steps, c, held, st, asked, left, next, again, i, batch, implied, q, n, k, h, has_back(~X, ~make, ~edit, ~propose, ~steps, c, held, asked, left, next, again, q, n, st, g), fuel, limits)

# Law.Once, whole
def law_once(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32) -> Sl.Law.Once(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows):
  Tuple{
    n => k => i => batch => implied => s => h => fuel => limits => once_told(~X, ~make, ~edit, ~propose, ~steps, n, k, i, batch, implied, s, h, fuel, limits),
    i => +batch => implied => q => n => k => Tuple{c => r => h => has_start(~X, ~make, ~edit, ~propose, ~steps, c, batch, implied, q, n, h), s => h => g => fuel => limits => once_stays(~X, ~make, ~edit, ~propose, ~steps, s, i, batch, implied, q, n, k, h, g, fuel, limits)}}
