import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Link/impl.bend as Lk
import ../../../Compiler/Link/proofs/num_nat.bend as Nn
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
import ../proposal.bend as Pr
import ../rest.bend as Y
import ../search.bend as F
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./checks_answer.bend as An
import ./checks_bare.bend as B
import ./checks_end.bend as En
import ./checks_go.bend as Go
import ./checks_say.bend as Sa
import ./checks_state.bend as St
import ./checks_tell.bend as Tl
import ./checks_turn.bend as Tu
import ./keep_known.bend as Kk
import ./solver_checks.bend as Cs
import ./solver_page.bend as P
import ./solver_rows.bend as Rw
import ./solver_say.bend as Ys
import ./solver_went.bend as Wt

# Law.Checks
# ==========
#
# Four pages answer a question that rests on no hole: the first one asks for no more than each question needs, and each
# of the other three brings its run one step on. A page gets the most fuel that a U32 can say, so that no run waits.

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

# The states without the glances
# ------------------------------

def bare_ok(c: V.Compiled, -i: S.Instance, r: Sp.Represents(c, i)) -> Sp.Represents(B.Bare(c), i):
  match c r:
    case V.Compiled{_, _, _, _, _, V.Tried{_, _, _, _, _, _, _}, _, _} Sp.Compiled.Of{ei, en, eb, eg, ew, eo, Sp.Tried.Of{a, b, d, e, f, g, _}, ts, us}:
      Sp.Compiled.Of{ei, en, eb, eg, ew, eo, Sp.Tried.Of{a, b, d, e, f, g, Unit{}}, ts, us}

def went_ok(-i: S.Instance, -c: V.Compiled, -fuel: U32, -c2: V.Compiled, -fuel2: U32, w: Rw.Went<i, c, fuel, c2, fuel2>) -> Sp.Represents(c2, i):
  match w:
    case Rw.Went{r, _, _}:
      r

def worked_ok(+i: S.Instance, +c: V.Compiled, r: Sp.Represents(c, i), +mx: U32, +q: S.Question, +again: Bool) -> Sp.Represents(B.Worked(c, mx, [q], again), i):
  went_ok(i, c, mx, B.Worked(c, mx, [q], again), P.Paid.fuel(V.Compiled.work(c, mx, [q], again)), Wt.core_ok(i, c, r, mx, [q], again))

def First(c: V.Compiled, +mx: U32, +q: S.Question) -> V.Compiled:
  B.Worked(B.Bare(c), mx, [q], False{})

def Next(c: V.Compiled, +mx: U32, +q: S.Question) -> V.Compiled:
  B.Worked(c, mx, [q], True{})

def Last(c: V.Compiled, +mx: U32, +q: S.Question) -> V.Compiled:
  Next(Next(Next(First(c, mx, q), mx, q), mx, q), mx, q)

def stands_zero(+ks: Names(), +open: Names(), c: V.Compiled) -> St.Stands(ks, open, 0n, c):
  match c:
    case V.Compiled{_, _, _, _, _, V.Tried{+w, +x, +ps, +os, +fs, +rs, +gs}, _, _}:
      Go.Stage.at{K.le.of_zero(V.Fails.step(fs, ks, V.Names.part(ks, x), open))}

# what the last state tells
def tells_of(+book: List<&2, Bk.Def>, +open: Names(), +q: S.Question, +r: Names(), kw: St.Known<book, open, q, r>, c: V.Compiled, rep: Sp.Represents(c, S.Instance{book, open}), least: Sa.Least(book, open, q, r), s: St.Stands(Cs.Question.names(q), open, 3n, c)) ->
  Sa.Tells(book, open, St.Compiled.t(c), Cs.Question.names(q), r):
  match kw c rep:
    case St.Known{+kn, +hq, +hc, +ap} V.Compiled{_, _, _, _, +over, +t, _, _} Sp.Compiled.Of{_, _, _, _, _, eo, +tt, _, _}:
      +i = {S.Instance{book, open} : S.Instance}
      +ks = Cs.Question.names(q)
      En.stage_tells(book, open, V.Tried.world(t), t, St.tried_of(i, t, tt), q, r, kn, hq, hc, least, ap, St.fails_of(i, t, tt),
        (%eo : Go.Stage<ks, open, _, 3n, t>; s))

def last_tells(+book: List<&2, Bk.Def>, +open: Names(), +q: S.Question, +r: Names(), +kw: St.Known<book, open, q, r>, +mx: U32, +em: {mx == Lk.Page.never() : U32}, +c: V.Compiled, +rep: Sp.Represents(c, S.Instance{book, open}), least: Sa.Least(book, open, q, r)) ->
  Sa.Tells(book, open, St.Compiled.t(Last(c, mx, q)), Cs.Question.names(q), r):
  +i = {S.Instance{book, open} : S.Instance}
  +c1 = First(c, mx, q)
  +r1 = worked_ok(i, B.Bare(c), bare_ok(c, i, rep), mx, q, False{})
  +c2 = Next(c1, mx, q)
  +r2 = worked_ok(i, c1, r1, mx, q, True{})
  +c3 = Next(c2, mx, q)
  +r3 = worked_ok(i, c2, r2, mx, q, True{})
  +s2 = St.next(mx, em, book, open, q, r, kw, c1, r1, 0n, stands_zero(Cs.Question.names(q), open, c1))
  +s3 = St.next(mx, em, book, open, q, r, kw, c2, r2, 1n, s2)
  tells_of(book, open, q, r, kw, Next(c3, mx, q), worked_ok(i, c3, r3, mx, q, True{}), least, St.next(mx, em, book, open, q, r, kw, c3, r3, 2n, s3))

# The states of the session
# -------------------------

type Now<-i: S.Instance, -c: V.Compiled, -d: V.Compiled> is Data:
  Now{r: Sp.Represents(c, i), e: {B.Bare(c) == d : V.Compiled}}

def then_now(+i: S.Instance, +c: V.Compiled, +d: V.Compiled, n: Now<i, c, d>, +mx: U32, +q: S.Question, +again: Bool, +limits: Contract.Limits) -> Now<i, Tu.Then(c, mx, q, again, limits), B.Worked(d, mx, [q], again)>:
  match n:
    case Now{+r, +e}:
      +w = B.Worked(c, mx, [q], again)
      Now{went_ok(i, w, mx, P.Seen(w, [q], limits), mx, Wt.look_ok(i, w, worked_ok(i, c, r, mx, q, again), mx, P.Limits.m(limits), [q])),
        (%e : {B.Bare(P.Seen(w, [q], limits)) == B.Worked(_, mx, [q], again) : V.Compiled};
         Equal.trans(V.Compiled, B.Bare(P.Seen(w, [q], limits)), B.Bare(w), B.Worked(B.Bare(c), mx, [q], again), B.look_bare(w, P.Limits.m(limits), [q]), Equal.sym(V.Compiled, B.Worked(B.Bare(c), mx, [q], again), B.Bare(w), B.work_bare(c, mx, [q], again))))}

# The pages
# ---------

def nat_zero(b: Bool, +n: U32, e: {Nat.is_eq(U32.to_nat(n), 0n) == b : Bool}, h: Sl.Some.Allowed(n)) -> {b == False{} : Bool}:
  match b:
    case True{}:
      +z = Equal.trans(U32, n, U32.from_nat(U32.to_nat(n)), 0, Equal.sym(U32, U32.from_nat(U32.to_nat(n)), n, Nn.from.to(n)), Equal.cong(Nat, U32, m => U32.from_nat(m), U32.to_nat(n), 0n, K.eq.nat(U32.to_nat(n), 0n, e)))
      K.ft({True{} == False{} : Bool}, (%z : {U32.is_zero(_) == False{} : Bool}; h))
    case False{}:
      {==}

def some_page(limits: Contract.Limits, h: Sl.Some.Allowed(Contract.Limits.max_answers_per_page(limits))) -> {Nat.is_eq(P.Limits.m(limits), 0n) == False{} : Bool}:
  match limits:
    case Contract.Limits{+a, _, _, _}:
      nat_zero(Nat.is_eq(U32.to_nat(a), 0n), a, {==}, h)

def the_at(m: Nat, -q: S.Question, -c: V.Compiled, -room: Bool, h: {Nat.is_eq(m, 0n) == False{} : Bool}) -> {V.Says.at(V.Says.of(m, [q], c, room), 0n, 0n) == Some{V.Say.of(c, q, room)} : Maybe<&2, V.Say>}:
  match m:
    case 0n:
      K.ft({V.Says.at(V.Says.of(0n, [q], c, room), 0n, 0n) == Some{V.Say.of(c, q, room)} : Maybe<&2, V.Say>}, h)
    case 1n+0n:
      {==}
    case 1n+(1n+_):
      {==}

def Solver(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32) -> Sl.Solver():
  Sp.solver(~X, ~make, ~edit, ~propose, ~steps)

# one page more
def page_say(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, -c: V.Compiled, -held: P.Held(X), -q: S.Question, -again: Bool, -fuel: U32, -limits: Contract.Limits, -n: Nat, -Q: V.Page -> Type, -done: U32,
  +e: {F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, Tu.Open(X, c, held, q, again), fuel, limits)
    == Contract.Solved{P.The(Tu.Then(c, fuel, q, again, limits), [q], 0n, limits), Tu.Open(X, Tu.Then(c, fuel, q, again, limits), held, q, True{}), done, True{}} : P.Solved(X)},
  a: Either<Q(P.The(Tu.Then(c, fuel, q, again, limits), [q], 0n, limits)), Sl.Pages.Say(n, Solver(~X, ~make, ~edit, ~propose, ~steps), Tu.Open(X, Tu.Then(c, fuel, q, again, limits), held, q, True{}), fuel, limits, Q)>) ->
  Sl.Pages.Say(1n+n, Solver(~X, ~make, ~edit, ~propose, ~steps), Tu.Open(X, c, held, q, again), fuel, limits, Q):
  %Equal.sym(P.Solved(X), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, Tu.Open(X, c, held, q, again), fuel, limits),
    Contract.Solved{P.The(Tu.Then(c, fuel, q, again, limits), [q], 0n, limits), Tu.Open(X, Tu.Then(c, fuel, q, again, limits), held, q, True{}), done, True{}}, e) :
    Sl.Solved.Say(Solver(~X, ~make, ~edit, ~propose, ~steps), _, Q, next => Sl.Pages.Say(n, Solver(~X, ~make, ~edit, ~propose, ~steps), next, fuel, limits, Q))
  a

# the states after the pages
def A1(c: V.Compiled, +mx: U32, +q: S.Question, +limits: Contract.Limits) -> V.Compiled:
  Tu.Then(c, mx, q, False{}, limits)

def More(c: V.Compiled, +mx: U32, +q: S.Question, +limits: Contract.Limits) -> V.Compiled:
  Tu.Then(c, mx, q, True{}, limits)

def A4(c: V.Compiled, +mx: U32, +q: S.Question, +limits: Contract.Limits) -> V.Compiled:
  More(More(More(A1(c, mx, q, limits), mx, q, limits), mx, q, limits), mx, q, limits)

def now_first(-i: S.Instance, +c: V.Compiled, r: Sp.Represents(c, i)) -> Now<i, c, B.Bare(c)>:
  Now{r, {==}}

def last_now(+i: S.Instance, +c: V.Compiled, r: Sp.Represents(c, i), +mx: U32, +q: S.Question, +limits: Contract.Limits) -> Now<i, A4(c, mx, q, limits), Last(c, mx, q)>:
  +a1 = A1(c, mx, q, limits)
  +a2 = More(a1, mx, q, limits)
  +d1 = First(c, mx, q)
  +d2 = Next(d1, mx, q)
  then_now(i, More(a2, mx, q, limits), Next(d2, mx, q), then_now(i, a2, d2, then_now(i, a1, d1, then_now(i, c, B.Bare(c), now_first(i, c, r), mx, q, False{}, limits), mx, q, True{}, limits), mx, q, True{}, limits), mx, q, True{}, limits)

def now_ok(-i: S.Instance, -c: V.Compiled, -d: V.Compiled, n: Now<i, c, d>) -> Sp.Represents(c, i):
  match n:
    case Now{r, _}:
      r

# what the page of a state is, when the question asks for its names
def turn(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +book: List<&2, Bk.Def>, +open: Names(), +c: V.Compiled, +r: Sp.Represents(c, S.Instance{book, open}), -held: P.Held(X), +sh: Tu.Shape<X, held>, +q: S.Question, +ks: Names(),
  +kw: St.Known<book, open, q, ks>, +again: Bool, +mx: U32, +limits: Contract.Limits, +hm: {S.Questions.drop(P.Limits.m(limits), [q]) == Nil{} : List<&2, S.Question>}) ->
  {F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, Tu.Open(X, c, held, q, again), mx, limits)
    == Contract.Solved{P.The(Tu.Then(c, mx, q, again, limits), [q], 0n, limits), Tu.Open(X, Tu.Then(c, mx, q, again, limits), held, q, True{}), P.Paid.fuel(V.Compiled.work(c, mx, [q], again)), True{}} : P.Solved(X)}:
  Tu.page(~X, ~make, ~edit, ~propose, ~steps, c, held, sh, q, again, mx, limits, hm, Cs.Question.names(q), St.plain(book, open, q, ks, kw, B.Worked(c, mx, [q], again), worked_ok(S.Instance{book, open}, c, r, mx, q, again)))

def ok_then(+i: S.Instance, +c: V.Compiled, r: Sp.Represents(c, i), +mx: U32, +q: S.Question, +again: Bool, +limits: Contract.Limits) -> Sp.Represents(Tu.Then(c, mx, q, again, limits), i):
  now_ok(i, Tu.Then(c, mx, q, again, limits), B.Worked(B.Bare(c), mx, [q], again), then_now(i, c, B.Bare(c), now_first(i, c, r), mx, q, again, limits))

# what holds of the fourth page comes out in four pages
def four(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +book: List<&2, Bk.Def>, +open: Names(), +c: V.Compiled, +r: Sp.Represents(c, S.Instance{book, open}), -held: P.Held(X), +sh: Tu.Shape<X, held>, +q: S.Question, +ks: Names(),
  +kw: St.Known<book, open, q, ks>, +mx: U32, +limits: Contract.Limits, +hz: {Nat.is_eq(P.Limits.m(limits), 0n) == False{} : Bool}, -Q: V.Page -> Type, a: Q(P.The(A4(c, mx, q, limits), [q], 0n, limits))) ->
  Sl.Pages.Say(4n, Solver(~X, ~make, ~edit, ~propose, ~steps), Tu.Open(X, c, held, q, False{}), mx, limits, Q):
  +i = {S.Instance{book, open} : S.Instance}
  +hm = Tu.drop_one(P.Limits.m(limits), q, hz)
  +a1 = A1(c, mx, q, limits)
  +r1 = ok_then(i, c, r, mx, q, False{}, limits)
  +a2 = More(a1, mx, q, limits)
  +r2 = ok_then(i, a1, r1, mx, q, True{}, limits)
  +a3 = More(a2, mx, q, limits)
  +r3 = ok_then(i, a2, r2, mx, q, True{}, limits)
  page_say(~X, ~make, ~edit, ~propose, ~steps, c, held, q, False{}, mx, limits, 3n, Q, P.Paid.fuel(V.Compiled.work(c, mx, [q], False{})), turn(~X, ~make, ~edit, ~propose, ~steps, book, open, c, r, held, sh, q, ks, kw, False{}, mx, limits, hm),
    Inr{page_say(~X, ~make, ~edit, ~propose, ~steps, a1, held, q, True{}, mx, limits, 2n, Q, P.Paid.fuel(V.Compiled.work(a1, mx, [q], True{})), turn(~X, ~make, ~edit, ~propose, ~steps, book, open, a1, r1, held, sh, q, ks, kw, True{}, mx, limits, hm),
      Inr{page_say(~X, ~make, ~edit, ~propose, ~steps, a2, held, q, True{}, mx, limits, 1n, Q, P.Paid.fuel(V.Compiled.work(a2, mx, [q], True{})), turn(~X, ~make, ~edit, ~propose, ~steps, book, open, a2, r2, held, sh, q, ks, kw, True{}, mx, limits, hm),
        Inr{page_say(~X, ~make, ~edit, ~propose, ~steps, a3, held, q, True{}, mx, limits, 0n, Q, P.Paid.fuel(V.Compiled.work(a3, mx, [q], True{})), turn(~X, ~make, ~edit, ~propose, ~steps, book, open, a3, r3, held, sh, q, ks, kw, True{}, mx, limits, hm), Inl{a})})})})

# From the state without the glances to the answer
# ------------------------------------------------

def clears_bare(c: V.Compiled, +ks: Names(), h: Sa.Clears(St.Compiled.t(B.Bare(c)), ks)) -> Sa.Clears(St.Compiled.t(c), ks):
  match c:
    case V.Compiled{_, _, _, _, _, V.Tried{_, _, _, _, _, _, _}, _, _}:
      h

def row_bare(c: V.Compiled, +open: Names(), +ks: Names(), +k: List<&2, Word(8n)>, +b: Word(8n), h: Sa.Row(St.Compiled.t(B.Bare(c)), open, ks, k, b)) -> Sa.Row(St.Compiled.t(c), open, ks, k, b):
  match c:
    case V.Compiled{_, _, _, _, _, V.Tried{_, _, _, _, _, _, _}, _, _}:
      h

def found_page(+book: List<&2, Bk.Def>, +open: Names(), +q: S.Question, +ks: Names(), +ea: Go.Asks(q, Sp.Names.marked(S.Instance{book, open}), ks), +c: V.Compiled, +d: V.Compiled, n: Now<S.Instance{book, open}, c, d>, +limits: Contract.Limits,
  +hz: {Nat.is_eq(P.Limits.m(limits), 0n) == False{} : Bool}, +h: Sa.Clears(St.Compiled.t(d), ks)) -> Sp.Gives<P.The(c, [q], 0n, limits), 0n, Contract.Verdict.Found{}>:
  match n:
    case Now{+r, +e}:
      +room = P.Limits.room(limits)
      Sp.Gives{V.Say.of(c, q, room), the_at(P.Limits.m(limits), q, c, room, hz),
        An.found_say(c, S.Instance{book, open}, q, room, ks, ea, r, clears_bare(c, ks, (%Equal.sym(V.Compiled, B.Bare(c), d, e) : Sa.Clears(St.Compiled.t(_), ks); h)))}

# the page is sure, or it has the hint
def Tells(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +k: List<&2, Word(8n)>, +b: Word(8n), page: V.Page) -> Type:
  +page = page
  Either<
    Sigma<Contract.Verdict, v => Sigma<Sl.Sure(v), _ => Contract.Solver.Gives(D.domain(), Solver(~X, ~make, ~edit, ~propose, ~steps), page, 0n, v)>>,
    Sl.Hinted(Solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, page, 0n, Sl.Hint.refused{Nil{}, k, b})>

def sure_page(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +k: List<&2, Word(8n)>, +b: Word(8n), +page: V.Page, g: Sp.Gives<page, 0n, Contract.Verdict.Found{}>) ->
  Tells(~X, ~make, ~edit, ~propose, ~steps, k, b, page):
  Inl{Tuple{Contract.Verdict.Found{}, Tuple{Ys.is_sure(), g}}}

def answer_page(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +k: List<&2, Word(8n)>, +b: Word(8n), +page: V.Page, +y: V.Say, +e: {V.Page.at(page, 0n) == Some{y} : Maybe<&2, V.Say>}, a: An.Answer(y, Tl.R(k, b))) ->
  Tells(~X, ~make, ~edit, ~propose, ~steps, k, b, page):
  match a:
    case Inl{g}:
      sure_page(~X, ~make, ~edit, ~propose, ~steps, k, b, page, Sp.Gives{y, e, g})
    case Inr{l}:
      Inr{Ys.hint_row(~X, ~make, ~edit, ~propose, ~steps, page, 0n, Tl.R(k, b), y, e, l)}

def told_page(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +book: List<&2, Bk.Def>, +open: Names(), +q: S.Question, +ks: Names(), +ea: Go.Asks(q, Sp.Names.marked(S.Instance{book, open}), ks),
  +c: V.Compiled, +d: V.Compiled, +n: Now<S.Instance{book, open}, c, d>, +limits: Contract.Limits, +hz: {Nat.is_eq(P.Limits.m(limits), 0n) == False{} : Bool}, +k: List<&2, Word(8n)>, +b: Word(8n), h: Either<Sa.Clears(St.Compiled.t(d), ks), Sa.Row(St.Compiled.t(d), open, ks, k, b)>) ->
  Tells(~X, ~make, ~edit, ~propose, ~steps, k, b, P.The(c, [q], 0n, limits)):
  match n h:
    case Now{+r, +e} Inl{+h}:
      sure_page(~X, ~make, ~edit, ~propose, ~steps, k, b, P.The(c, [q], 0n, limits), found_page(book, open, q, ks, ea, c, d, Now{r, e}, limits, hz, h))
    case Now{+r, +e} Inr{h}:
      +room = P.Limits.room(limits)
      answer_page(~X, ~make, ~edit, ~propose, ~steps, k, b, P.The(c, [q], 0n, limits), V.Say.of(c, q, room), the_at(P.Limits.m(limits), q, c, room, hz),
        An.row_say(c, S.Instance{book, open}, q, room, ks, ea, r, k, b, row_bare(c, open, ks, k, b, (%Equal.sym(V.Compiled, B.Bare(c), d, e) : Sa.Row(St.Compiled.t(_), open, ks, k, b); h))))

# The law
# -------

def Top() -> U32:
  Lk.Page.never()

def with_page(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +book: List<&2, Bk.Def>, +open: Names(), +c: V.Compiled, +r: Sp.Represents(c, S.Instance{book, open}), -held: P.Held(X), +sh: Tu.Shape<X, held>, +q: S.Question, +ks: Names(),
  +kw: St.Known<book, open, q, ks>, +mx: U32, +limits: Contract.Limits, +hz: {Nat.is_eq(P.Limits.m(limits), 0n) == False{} : Bool}, -Q: V.Page -> Type, go: @+limits: Contract.Limits -> {Nat.is_eq(P.Limits.m(limits), 0n) == False{} : Bool} -> Q(P.The(A4(c, mx, q, limits), [q], 0n, limits))) ->
  Sl.Pages.Say(4n, Solver(~X, ~make, ~edit, ~propose, ~steps), Tu.Open(X, c, held, q, False{}), mx, limits, Q):
  four(~X, ~make, ~edit, ~propose, ~steps, book, open, c, r, held, sh, q, ks, kw, mx, limits, hz, Q, go(limits, hz))

# what holds of the last state comes out, for all limits
def enough(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +book: List<&2, Bk.Def>, +open: Names(), +c: V.Compiled, +r: Sp.Represents(c, S.Instance{book, open}), -held: P.Held(X), +sh: Tu.Shape<X, held>, +q: S.Question, +ks: Names(),
  +kw: St.Known<book, open, q, ks>, +mx: U32, +em: {mx == Lk.Page.never() : U32}, -Q: V.Page -> Type, go: @+limits: Contract.Limits -> {Nat.is_eq(P.Limits.m(limits), 0n) == False{} : Bool} -> Q(P.The(A4(c, mx, q, limits), [q], 0n, limits))) ->
  Sl.Enough(Solver(~X, ~make, ~edit, ~propose, ~steps), F.Kept{c, held}, q, Q):
  +limits => ha => Tuple{4n, Tuple{mx, +fuel => h =>
    (%St.only(mx, em, fuel, h) : Sl.Pages.Say(4n, Solver(~X, ~make, ~edit, ~propose, ~steps), Tu.Open(X, c, held, q, False{}), _, limits, Q);
     with_page(~X, ~make, ~edit, ~propose, ~steps, book, open, c, r, held, sh, q, ks, kw, mx, limits, some_page(limits, ha), Q, go))}}

def Whole(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: S.Instance, c: F.Kept<X>, +q: S.Question, +ks: Names()) -> Type:
  Sigma<Names(), js => Sigma<Sl.Holds.more(i, ks, js), _ => Sigma<Sl.Sizes, n => Sigma<
    Sl.Sizes.Fit(n, D.Defs.keep(Old.Instance.book(i), js), ks),
    _ => Sigma<
      Sl.Comes.found(Solver(~X, ~make, ~edit, ~propose, ~steps), c, q, n, D.Defs.keep(Old.Instance.book(i), js), ks),
      _ => Sl.Comes.refused(Solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, c, q, n, D.Defs.keep(Old.Instance.book(i), js), ks)>>>>>

def known_same(q: S.Question, +i: S.Instance, h: Sl.Question.Known(i, q)) -> {Cs.Asked.known(q, Sl.Defs.names(Old.Instance.book(i))) == True{} : Bool}:
  match q:
    case S.Question{_, _}:
      h

def row_enough(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +book: List<&2, Bk.Def>, +open: Names(), +c: V.Compiled, +r: Sp.Represents(c, S.Instance{book, open}), -held: P.Held(X), +sh: Tu.Shape<X, held>, +q: S.Question, +ks: Names(),
  +kw: St.Known<book, open, q, ks>, +ea: Go.Asks(q, Sp.Names.marked(S.Instance{book, open}), Cs.Question.names(q)), +mx: U32, +em: {mx == Lk.Page.never() : U32}, +k: List<&2, Word(8n)>, +b: Word(8n), h: Either<Sa.Clears(St.Compiled.t(Last(c, mx, q)), Cs.Question.names(q)), Sa.Row(St.Compiled.t(Last(c, mx, q)), open, Cs.Question.names(q), k, b)>) ->
  Sl.Enough(Solver(~X, ~make, ~edit, ~propose, ~steps), F.Kept{c, held}, q, page => Tells(~X, ~make, ~edit, ~propose, ~steps, k, b, page)):
  enough(~X, ~make, ~edit, ~propose, ~steps, book, open, c, r, held, sh, q, ks, kw, mx, em, page => Tells(~X, ~make, ~edit, ~propose, ~steps, k, b, page),
    +limits => hz => (told_page(~X, ~make, ~edit, ~propose, ~steps, book, open, q, Cs.Question.names(q), ea, A4(c, mx, q, limits), Last(c, mx, q), last_now(S.Instance{book, open}, c, r, mx, q, limits), limits, hz, k, b, h)))

def clears_out(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +book: List<&2, Bk.Def>, +open: Names(), +c: V.Compiled, +r: Sp.Represents(c, S.Instance{book, open}), -held: P.Held(X), +sh: Tu.Shape<X, held>, +q: S.Question, +ks: Names(),
  +kw: St.Known<book, open, q, ks>, +ea: Go.Asks(q, Sp.Names.marked(S.Instance{book, open}), Cs.Question.names(q)), +mx: U32, +em: {mx == Lk.Page.never() : U32}, +h: Sa.Clears(St.Compiled.t(Last(c, mx, q)), Cs.Question.names(q))) ->
  Sl.Enough(Solver(~X, ~make, ~edit, ~propose, ~steps), F.Kept{c, held}, q, page => Contract.Solver.Gives(D.domain(), Solver(~X, ~make, ~edit, ~propose, ~steps), page, 0n, Contract.Verdict.Found{})):
  enough(~X, ~make, ~edit, ~propose, ~steps, book, open, c, r, held, sh, q, ks, kw, mx, em, page => Contract.Solver.Gives(D.domain(), Solver(~X, ~make, ~edit, ~propose, ~steps), page, 0n, Contract.Verdict.Found{}),
    +limits => hz => (found_page(book, open, q, Cs.Question.names(q), ea, A4(c, mx, q, limits), Last(c, mx, q), last_now(S.Instance{book, open}, c, r, mx, q, limits), limits, hz, h)))

def row_out(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +book: List<&2, Bk.Def>, +open: Names(), +c: V.Compiled, +r: Sp.Represents(c, S.Instance{book, open}), -held: P.Held(X), +sh: Tu.Shape<X, held>, +q: S.Question, +ks: Names(),
  +kw: St.Known<book, open, q, ks>, +ea: Go.Asks(q, Sp.Names.marked(S.Instance{book, open}), Cs.Question.names(q)), +mx: U32, +em: {mx == Lk.Page.never() : U32}, j: Nat, +k: List<&2, Word(8n)>, +b: Word(8n), hk: {Th.Names.has(ks, k) == True{} : Bool}, +n: Sl.Sizes, +ds: List<&2, Bk.Def>, at: Sl.Def.at(ds, j, k), hl: {Sl.Letter(n, ds, j) == Some{b} : Maybe<&2, Word(8n)>}, hb: {Sl.Letter.refuses(Sd.Byte.to_u32(b)) == True{} : Bool},
  h: Sa.Refused(St.Compiled.t(Last(c, mx, q)), open, Cs.Question.names(q), ks, n, ds)) -> Sl.Enough(Solver(~X, ~make, ~edit, ~propose, ~steps), F.Kept{c, held}, q, page => Tells(~X, ~make, ~edit, ~propose, ~steps, k, b, page)):
  row_enough(~X, ~make, ~edit, ~propose, ~steps, book, open, c, r, held, sh, q, ks, kw, ea, mx, em, k, b, h(j, k, b, hk, at, hl, hb))

def told_all(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +book: List<&2, Bk.Def>, +open: Names(), +c: V.Compiled, +r: Sp.Represents(c, S.Instance{book, open}), -held: P.Held(X), +sh: Tu.Shape<X, held>, +q: S.Question, +ks: Names(),
  +kw: St.Known<book, open, q, ks>, +ea: Go.Asks(q, Sp.Names.marked(S.Instance{book, open}), Cs.Question.names(q)), +mx: U32, +em: {mx == Lk.Page.never() : U32}, a: Sa.Tells(book, open, St.Compiled.t(Last(c, mx, q)), Cs.Question.names(q), ks)) ->
  Whole(~X, ~make, ~edit, ~propose, ~steps, S.Instance{book, open}, F.Kept{c, held}, q, ks):
  match a:
    case Tuple{+js, Tuple{more, Tuple{+n, Tuple{fit, Tuple{found, refused}}}}}:
      +i = {S.Instance{book, open} : S.Instance}
      +qs = Cs.Question.names(q)
      +d = Last(c, mx, q)
      Tuple{js, Tuple{more, Tuple{n, Tuple{fit, Tuple{
        l => clears_out(~X, ~make, ~edit, ~propose, ~steps, book, open, c, r, held, sh, q, ks, kw, ea, mx, em, found(l)),
        j => +k => +b => hk => at => hl => hb => row_out(~X, ~make, ~edit, ~propose, ~steps, book, open, c, r, held, sh, q, ks, kw, ea, mx, em, j, k, b, hk, n, D.Defs.keep(book, js), at, hl, hb, refused)}}}}}

def checks(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, i: S.Instance, c: F.Kept<X>, rep: Sp.Kept.Represents(X, c, i), +q: S.Question, +ks: Names(), part: Sl.Part(i, q, ks)) ->
  Whole(~X, ~make, ~edit, ~propose, ~steps, i, c, q, ks):
  match i c rep part:
    case S.Instance{+book, +open} F.Kept{+c, held} +r Tuple{kn, Tuple{Tuple{+hq, +hc}, Tuple{least, +ap}}}:
      +kn2 = known_same(q, S.Instance{book, open}, kn)
      +kw = {St.Known{kn2, hq, hc, ap} : St.Known<book, open, q, ks>}
      told_all(~X, ~make, ~edit, ~propose, ~steps, book, open, c, r, held, Tu.shape(X, held), q, ks, kw, En.asks(q, ks, Sl.Defs.names(book), hq, kn2), Lk.Page.never(), {==},
        last_tells(book, open, q, ks, kw, Lk.Page.never(), {==}, c, r, least))

# Law.Checks of the solver of any proposer
def law_checks(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32) -> Sl.Law.Checks(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows):
  i => c => rep => q => ks => part => checks(~X, ~make, ~edit, ~propose, ~steps, i, c, rep, q, ks, part)
