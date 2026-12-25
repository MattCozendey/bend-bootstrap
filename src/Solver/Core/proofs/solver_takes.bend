import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Book/impl.bend as Bk
import ../../impl.bend as S
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../proposal.bend as Pr
import ../solver.bend as V
import ../search.bend as F
import ../solver_spec.bend as Sp
import ./solver_page.bend as P
import ./solver_work.bend as Wk
import ./solver_went.bend as Wt
import ./solver_free.bend as Fr
import ./solver_break.bend as Br
import ./solver_halves.bend as H
import ./solver_unseen.bend as U
import ./solver_two.bend as Tw
import ./solver_alike.bend as Al
import ./solver_adds.bend as Ad

# Law.Takes: a new session takes a search over
# ============================================

# P holds of the session after a page, when the page says that each question has its answer
def Done.Next(-s: Sl.Solver(), solved: Contract.Solved<Contract.Solver.Page(D.domain(), s), Contract.Solver.Session(D.domain(), s)>, P: Contract.Solver.Session(D.domain(), s) -> Type) -> Type:
  match solved:
    case Contract.Solved{_, next, _, done}:
      {done == True{} : Bool} -> P(next)

# A new session takes over what the last one paid of the search. The last session has answered each question, and the
# news that its next page with the fuel b would leave, the new one leaves with the same fuel b, after a first page
# with no fuel that answers each question.
#
# So with Law.Adds a search can go through any number of sessions, each one from what the last one gave back.
def Law.Takes(s: Sl.Solver(), rows: Contract.Solver.Page(D.domain(), s) -> List<&2, Sl.Row>) -> Type:
  @i: S.Instance -> @batch: List<&2, S.Question> -> @implied: Contract.ImpliedVerdict -> @q: S.Question -> @n: Sl.News -> Sl.News.Counts(n) ->
    @session: Contract.Solver.Session(D.domain(), s) -> Contract.Solver.Serves(D.domain(), s, session, i, batch, implied) ->
      @a: U32 -> @b: U32 -> @l0: Contract.Limits -> @l1: Contract.Limits -> @l2: Contract.Limits -> @l3: Contract.Limits ->
        Done.Next(s, Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(D.domain(), s, session, a, l0), next =>
          Sl.Has.Next(s, rows, Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(D.domain(), s, next, b, l1), q, n) ->
            @c: Contract.Solver.CompiledInstance(D.domain(), s) -> @left: List<&2, S.Question> ->
              {Contract.Solver.get_compiled_instance_and_question_batch_from_session(D.domain(), s, next) == (c, left) : Contract.Solver.CompiledInstance(D.domain(), s) & List<&2, S.Question>} ->
                Done.Next(s, Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(D.domain(), s, Contract.Solver.get_session_from_compiled_instance_and_question_batch_and_implied_verdict(D.domain(), s, c, batch, implied), 0, l2), next2 =>
                  Sl.Has.Next(s, rows, Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(D.domain(), s, next2, b, l3), q, n)))

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def Held(X: Type) -> Type:
  P.Held(X)

# without fuel the core does nothing
def idle(c: V.Compiled, +qs: List<&2, S.Question>, +again: Bool) -> {V.Compiled.work(c, 0, qs, again) == V.Paid{c, 0} : V.Paid}:
  match c:
    case V.Compiled{_, _, _, _, _, _, _, _}:
      {==}

# the page of the new session with the fuel, from s3 that is near the instance s2 of the last one
def goes_of(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, y: V.Worked, +i: S.Instance, +over: Nm.Trie<Bool>, +t: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +s3: V.Compiled, held: Held(X), +batch: List<&2, S.Question>, +left: List<&2, S.Question>, -next: Nat, +b: U32, +l1: Contract.Limits, +l3: Contract.Limits, +q: S.Question, +n: Sl.News, k: Sl.News.Counts(n),
  +ey: {Ad.All(U32.to_nat(b), t, i, over, batch, True{}) == y : V.Worked}, +hy: Is(Nat.is_le(Br.Worked.n(y), U32.to_nat(b))), oy: Wk.Worked.Ok(i, y), f3: Al.Fit<i, s3>, nr: U.Near(Al.Comp(i, over, t, more, turns), s3),
  h: Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, Ad.Of(y, i, over, more, turns, b), held, batch, True{}), batch, left, next, True{}, l1), q, n)) ->
  Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s3, batch, batch, 0n, True{}}, held}, b, l3), q, n):
  match y:
    case V.Worked{+ny, +ty}:
      +d = Al.Comp(i, over, ty, more, turns)
      +u = U32.min(U32.from_nat(ny), b)
      Ad.goes_on(~X, ~make, ~edit, ~propose, ~steps, i, H.Run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(u), d, held, batch, u), d, held, batch, left, next, b, u, l1, l3, q, n, k, Al.Fit{over, ty, more, turns, {==}, oy}, s3,
        Ad.comes(i, s3, b, batch, True{}, over, t, more, turns, ny, ty, u, Ad.paid_n(ny, b, hy), f3, nr, ey),
        Tw.tail_all(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(u), batch, u, d, held, K.le.refl(U32.to_nat(u))),
        (%Ad.all_run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(u), d, held, batch, u, {==}) : Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, _, batch, left, next, True{}, l1), q, n); h), batch, 0n)

def goes(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: S.Instance, +s2: V.Compiled, f: Al.Fit<i, s2>, +s3: V.Compiled, f3: Al.Fit<i, s3>, nr: U.Near(s2, s3), held: Held(X), +batch: List<&2, S.Question>, +left: List<&2, S.Question>, +next: Nat, +b: U32, +l1: Contract.Limits, +l3: Contract.Limits, +q: S.Question, +n: Sl.News, k: Sl.News.Counts(n),
  h: Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s2, batch, left, next, True{}}, held}, b, l1), q, n)) ->
  Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s3, batch, batch, 0n, True{}}, held}, b, l3), q, n):
  match f:
    case Al.Fit{+over, +t, +more, +turns, +e, +tt}:
      +names = Sp.Names.marked(i)
      goes_of(~X, ~make, ~edit, ~propose, ~steps, Ad.All(U32.to_nat(b), t, i, over, batch, True{}), i, over, t, more, turns, s3, held, batch, left, next, b, l1, l3, q, n, k, {==}, Br.all_least(U32.to_nat(b), t, i, names, over, batch, True{}), Wk.all(U32.to_nat(b), t, i, names, over, batch, True{}, tt), f3,
        (%e : U.Near(_, s3); nr),
        (%e : Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, V.Compiled.work(_, b, batch, True{}), held, batch, True{}), batch, left, next, True{}, l1), q, n);
         %P.paged(~X, ~make, ~edit, ~propose, ~steps, s2, held, batch, left, next, True{}, b, l1) : Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, _, q, n); h))

# the first page of the new session
def begins(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, rest: List<&2, S.Question>, -s3: V.Compiled, -held: Held(X), -batch: List<&2, S.Question>, -next: Nat, -page: V.Page, -fuel: U32, -b: U32, -l3: Contract.Limits, -q: S.Question, -n: Sl.News,
  h: Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s3, batch, batch, 0n, True{}}, held}, b, l3), q, n)) ->
  Done.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solved.held(X, V.Session.of(rest, s3, batch, next, False{}, page, fuel), held), s => Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, b, l3), q, n)):
  match rest:
    case Nil{}:
      _ => h
    case Con{_, _}:
      e => K.ft(Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s3, batch, rest, next, False{}}, held}, b, l3), q, n), Equal.sym(Bool, False{}, True{}, e))

def New(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, d: F.Kept<X>, batch: List<&2, S.Question>, implied: Contract.ImpliedVerdict, b: U32, l2: Contract.Limits, l3: Contract.Limits, q: S.Question, n: Sl.News) -> Type:
  Done.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Solver.start(~X, d, batch, implied), 0, l2), s => Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, b, l3), q, n))

def took(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: S.Instance, +s2: V.Compiled, +f: Al.Fit<i, s2>, held: Held(X), +batch: List<&2, S.Question>, -implied: Contract.ImpliedVerdict, +left: List<&2, S.Question>, +next: Nat, +b: U32, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, +q: S.Question, +n: Sl.News, k: Sl.News.Counts(n),
  h: Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s2, batch, left, next, True{}}, held}, b, l1), q, n)) -> New(~X, ~make, ~edit, ~propose, ~steps, F.Kept{s2, held}, batch, implied, b, l2, l3, q, n):
  match l2:
    case Contract.Limits{+m, +w, +cs, +ks}:
      +l2 : Contract.Limits = Contract.Limits{m, w, cs, ks}
      +s3 = P.Seen(s2, batch, l2)
      %Equal.sym(P.Solved(X), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s2, batch, batch, 0n, False{}}, held}, 0, l2), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, V.Compiled.work(s2, 0, batch, False{}), held, batch, False{}), batch, batch, 0n, False{}, l2), P.paged(~X, ~make, ~edit, ~propose, ~steps, s2, held, batch, batch, 0n, False{}, 0, l2)) :
        Done.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), _, s => Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, b, l3), q, n))
      %Equal.sym(V.Paid, V.Compiled.work(s2, 0, batch, False{}), V.Paid{s2, 0}, idle(s2, batch, False{})) :
        Done.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, _, held, batch, False{}), batch, batch, 0n, False{}, l2), s => Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, b, l3), q, n))
      begins(~X, ~make, ~edit, ~propose, ~steps, S.Questions.drop(U32.to_nat(m), batch), s3, held, batch, Nat.add(0n, U32.to_nat(m)), P.The(s3, batch, 0n, l2), 0, b, l3, q, n,
        goes(~X, ~make, ~edit, ~propose, ~steps, i, s2, f, s3, Al.fit_seen(i, s2, U32.to_nat(m), batch, f), Al.near_back(s3, s2, Al.seen_near(s2, U32.to_nat(m), batch)), held, batch, left, next, b, l1, l3, q, n, k, h))

# what the law says of the session after the page
def Then(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, s: F.Session<X>, batch: List<&2, S.Question>, implied: Contract.ImpliedVerdict, b: U32, l1: Contract.Limits, l2: Contract.Limits, l3: Contract.Limits, q: S.Question, n: Sl.News) -> Type:
  Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, b, l1), q, n) -> @d: F.Kept<X> -> @left: List<&2, S.Question> -> {F.Solver.end(~X, s) == Tuple{d, left} : F.Kept<X> & List<&2, S.Question>} -> New(~X, ~make, ~edit, ~propose, ~steps, d, batch, implied, b, l2, l3, q, n)

def then_of(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: S.Instance, +s2: V.Compiled, +f: Al.Fit<i, s2>, held: Held(X), +batch: List<&2, S.Question>, -implied: Contract.ImpliedVerdict, +left: List<&2, S.Question>, +next: Nat, +b: U32, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, +q: S.Question, +n: Sl.News, k: Sl.News.Counts(n)) ->
  Then(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s2, batch, left, next, True{}}, held}, batch, implied, b, l1, l2, l3, q, n):
  h => d => lft => e => (%Equal.cong(Fr.Ends(X), F.Kept<X>, x => Fr.Both.kept(X, x), Tuple{F.Kept{s2, held}, batch}, Tuple{d, lft}, e) : New(~X, ~make, ~edit, ~propose, ~steps, _, batch, implied, b, l2, l3, q, n);
    took(~X, ~make, ~edit, ~propose, ~steps, i, s2, f, held, batch, implied, left, next, b, l1, l2, l3, q, n, k, h))

def ends(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, rest: List<&2, S.Question>, again: Bool, +i: S.Instance, +s2: V.Compiled, +f: Al.Fit<i, s2>, held: Held(X), +batch: List<&2, S.Question>, -implied: Contract.ImpliedVerdict, +next: Nat, -page: V.Page, -fuel: U32, +b: U32, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, +q: S.Question, +n: Sl.News, k: Sl.News.Counts(n)) ->
  Done.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solved.held(X, V.Session.of(rest, s2, batch, next, again, page, fuel), held), s => Then(~X, ~make, ~edit, ~propose, ~steps, s, batch, implied, b, l1, l2, l3, q, n)):
  match rest again:
    case Nil{} +again:
      _ => then_of(~X, ~make, ~edit, ~propose, ~steps, i, s2, f, held, batch, implied, batch, 0n, b, l1, l2, l3, q, n, k)
    case Con{+x, +more} True{}:
      _ => then_of(~X, ~make, ~edit, ~propose, ~steps, i, s2, f, held, batch, implied, Con{x, more}, next, b, l1, l2, l3, q, n, k)
    case Con{+x, +more} False{}:
      e => K.ft(Then(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s2, batch, Con{x, more}, next, False{}}, held}, batch, implied, b, l1, l2, l3, q, n), Equal.sym(Bool, False{}, True{}, e))

def takes(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, s: F.Session<X>, +i: S.Instance, +batch: List<&2, S.Question>, -implied: Contract.ImpliedVerdict, hs: Sp.Session.Serves(X, s, i, batch, implied), +a: U32, +b: U32, l0: Contract.Limits, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, +q: S.Question, +n: Sl.News, k: Sl.News.Counts(n)) ->
  Done.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, a, l0), s => Then(~X, ~make, ~edit, ~propose, ~steps, s, batch, implied, b, l1, l2, l3, q, n)):
  match s hs l0:
    case F.Session{V.Session{+c, +asked, +left, +next, +again}, held} Sp.Serves.Of{r, eb, _} Contract.Limits{+m, +w, +cs, +ks}:
      +l0 : Contract.Limits = Contract.Limits{m, w, cs, ks}
      %Equal.sym(P.Solved(X), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, asked, left, next, again}, held}, a, l0), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, V.Compiled.work(c, a, asked, again), held, asked, again), asked, left, next, again, l0), P.paged(~X, ~make, ~edit, ~propose, ~steps, c, held, asked, left, next, again, a, l0)) :
        Done.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), _, s => Then(~X, ~make, ~edit, ~propose, ~steps, s, batch, implied, b, l1, l2, l3, q, n))
      %eb : Done.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, V.Compiled.work(c, a, asked, again), held, asked, again), asked, left, next, again, l0), s => Then(~X, ~make, ~edit, ~propose, ~steps, s, _, implied, b, l1, l2, l3, q, n))
      (Wt.went(~X, ~make, ~edit, ~propose, ~steps, i, c, a, asked, held, again, r))(x => (Sl.News.Counts(n) -> @l2: Contract.Limits -> Done.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), P.After(X, x, asked, left, next, again, l0), s => Then(~X, ~make, ~edit, ~propose, ~steps, s, asked, implied, b, l1, l2, l3, q, n))), +c2 => held => +fuel2 => +more => wt => k => l2 =>
        ends(~X, ~make, ~edit, ~propose, ~steps, S.Questions.drop(U32.to_nat(m), left), again, i, P.Seen(c2, left, l0), Al.fit_seen(i, c2, U32.to_nat(m), left, Al.fit_of(i, c2, Ad.went_ok(i, c, a, c2, fuel2, wt))), held, asked, implied, Nat.add(next, U32.to_nat(m)), P.The(P.Seen(c2, left, l0), left, next, l0), fuel2, b, l1, l2, l3, q, n, k))(k)(l2)

def law_takes(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32) -> Law.Takes(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows):
  +i => +batch => implied => +q => +n => k => s => hs => +a => +b => l0 => +l1 => +l2 => +l3 => takes(~X, ~make, ~edit, ~propose, ~steps, s, i, batch, implied, hs, a, b, l0, l1, l2, l3, q, n, k)
