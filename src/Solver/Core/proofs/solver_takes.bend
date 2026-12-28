import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/nat.bend as Sn
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Book/impl.bend as Bk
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
import ./solver_grow.bend as G
import ./solver_look.bend as Lk
import ./solver_halves.bend as H
import ./solver_unseen.bend as U
import ./solver_two.bend as Tw
import ./solver_alike.bend as Al
import ./solver_laws_st.bend as Lst
import ./solver_adds.bend as Ad
import ./solver_core.bend as Co

# Law.Takes: a new session takes a search over
# ============================================
#
# The new session gets the core that stays from the last one, and a page with no fuel leaves it as it is, so the next
# page of both asks the same core.

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def Held(X: Type) -> Type:
  P.Held(X)

# without fuel the core does nothing
def idle(c: V.Compiled, +qs: List<&2, D.Question>, +again: Bool, -st: V.Stay) -> {V.Compiled.work(c, 0, qs, again, st) == (V.Paid{c, 0}, st) : V.Paid & V.Stay}:
  match c:
    case V.Compiled{_, _, _, _, _, _, _, _}:
      {==}

def ran_idle(+c: V.Compiled, +qs: List<&2, D.Question>, +again: Bool, -st: V.Stay) -> {P.Ran(c, 0, qs, again, st) == V.Paid{c, 0} : V.Paid}:
  Equal.cong(V.Paid & V.Stay, V.Paid, z => Pair.fst(V.Paid, V.Stay, z), V.Compiled.work(c, 0, qs, again, st), (V.Paid{c, 0}, st), idle(c, qs, again, st))

def stays_idle(+c: V.Compiled, +qs: List<&2, D.Question>, +again: Bool, -st: V.Stay) -> {P.Stays(c, 0, qs, again, st) == st : V.Stay}:
  Equal.cong(V.Paid & V.Stay, V.Stay, z => Pair.snd(V.Paid, V.Stay, z), V.Compiled.work(c, 0, qs, again, st), (V.Paid{c, 0}, st), idle(c, qs, again, st))

# the page of the new session with the fuel, from s3 that is near the instance s2 of the last one, with the same core that stays
def goes_at(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +over: Nm.Trie<Bool>, +t: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +tt: Sp.Tried.Ok(i, t), +w1: Ad.Wld(i, t), +s3: V.Compiled, held: Held(X), +batch: List<&2, D.Question>, +left: List<&2, D.Question>, -next: Nat, +b: U32, +l1: Contract.Limits, +l3: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n),
  +cm: Maybe<&2, Lst.Cmds()>, +pk: List<&2, List<&2, Word(8n)>>, +closed: Ad.Closed(i, pk), +read: Lst.Reads(cm, Ad.Part(i, pk)), +fi: Sp.Stay.Fits(i, Ad.S0(cm, pk, i)), f3: Al.Fit<i, s3>, nr: U.Near(Al.Comp(i, over, t, more, turns), s3),
  h: Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, Pair.fst(V.Paid, V.Stay, Ad.Of(Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(cm, pk, i)), i, over, more, turns, b)), held, batch, True{}), batch, left, next, True{}, l1, Pair.snd(V.Paid, V.Stay, Ad.Of(Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(cm, pk, i)), i, over, more, turns, b))), q, n)) ->
  Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s3, batch, batch, 0n, True{}}, held, Ad.S0(cm, pk, i)}, b, l3), q, n):
  +d = Al.Comp(i, over, G.Worked.t(Ad.Fst(Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(cm, pk, i)))), more, turns)
  +u = U32.min(U32.from_nat(Br.Worked.n(Ad.Fst(Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(cm, pk, i))))), b)
  +hy : Is(Nat.is_le(Br.Worked.n(Ad.Fst(Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(cm, pk, i)))), U32.to_nat(b))) = Br.all_least(U32.to_nat(b), t, i, Sp.Names.marked(i), over, batch, True{}, Co.Fits(i), Ad.S0(cm, pk, i))
  +oy : Sp.Tried.Ok(i, G.Worked.t(Ad.Fst(Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(cm, pk, i))))) = (%Ad.worked_is(Ad.Fst(Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(cm, pk, i)))) : Wk.Worked.Ok(i, _); Ad.w_ok(i, t, Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(cm, pk, i)), Ad.went(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(cm, pk, i), tt, Ad.ok_at(cm, pk, i, closed, read, fi), w1)))
  +cp = {Ad.Copy{pk, closed, Lst.Copy{cm, {==}, read}, fi} : Ad.Copy<Ad.S0(cm, pk, i), i>}
  h2 : Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, Pair.fst(V.Paid, V.Stay, Ad.Of((V.Worked{Br.Worked.n(Ad.Fst(Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(cm, pk, i)))), G.Worked.t(Ad.Fst(Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(cm, pk, i))))}, Ad.Snd(Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(cm, pk, i)))), i, over, more, turns, b)), held, batch, True{}), batch, left, next, True{}, l1, Pair.snd(V.Paid, V.Stay, Ad.Of((V.Worked{Br.Worked.n(Ad.Fst(Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(cm, pk, i)))), G.Worked.t(Ad.Fst(Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(cm, pk, i))))}, Ad.Snd(Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(cm, pk, i)))), i, over, more, turns, b))), q, n) = (%Ad.pair_of(Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(cm, pk, i))) : Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, Pair.fst(V.Paid, V.Stay, Ad.Of(_, i, over, more, turns, b)), held, batch, True{}), batch, left, next, True{}, l1, Pair.snd(V.Paid, V.Stay, Ad.Of(_, i, over, more, turns, b))), q, n); h)
  Ad.goes_on(~X, ~make, ~edit, ~propose, ~steps, i, H.Run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(u), d, held, batch, u), d, held, batch, left, next, b, u, l1, l3, q, n, k, Al.Fit{over, G.Worked.t(Ad.Fst(Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(cm, pk, i)))), more, turns, {==}, oy}, s3, Ad.Snd(Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(cm, pk, i))), Ad.S0(cm, pk, i), cp,
    Ad.comes(i, s3, b, batch, True{}, Ad.S0(cm, pk, i), cp, over, t, more, turns, Br.Worked.n(Ad.Fst(Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(cm, pk, i)))), G.Worked.t(Ad.Fst(Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(cm, pk, i)))), u, Ad.paid_n(Br.Worked.n(Ad.Fst(Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(cm, pk, i)))), b, hy), f3, nr, w1, Ad.worked_is(Ad.Fst(Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(cm, pk, i))))),
    Tw.tail_all(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(u), batch, u, d, held, K.le.refl(U32.to_nat(u))),
    (%Ad.all_run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(u), d, held, batch, u, {==}) : Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, _, batch, left, next, True{}, l1, Ad.Snd(Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(cm, pk, i)))), q, n); h2), batch, 0n)

def goes_fit(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +s2: V.Compiled, +w2: Ad.Wld(i, Al.Compiled.t(s2)), f: Al.Fit<i, s2>, +s3: V.Compiled, f3: Al.Fit<i, s3>, nr: U.Near(s2, s3), held: Held(X), +batch: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, +b: U32, +l1: Contract.Limits, +l3: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n),
  +cm: Maybe<&2, Lst.Cmds()>, +pk: List<&2, List<&2, Word(8n)>>, +closed: Ad.Closed(i, pk), +read: Lst.Reads(cm, Ad.Part(i, pk)), +fi: Sp.Stay.Fits(i, Ad.S0(cm, pk, i)),
  h: Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s2, batch, left, next, True{}}, held, Ad.S0(cm, pk, i)}, b, l1), q, n)) ->
  Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s3, batch, batch, 0n, True{}}, held, Ad.S0(cm, pk, i)}, b, l3), q, n):
  match f:
    case Al.Fit{+over, +t, +more, +turns, +e, +tt}:
      goes_at(~X, ~make, ~edit, ~propose, ~steps, i, over, t, more, turns, tt, (%e : Ad.Wld(i, Al.Compiled.t(_)); w2), s3, held, batch, left, next, b, l1, l3, q, n, k, cm, pk, closed, read, fi, f3,
        (%e : U.Near(_, s3); nr),
        (%e : Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(_, b, batch, True{}, Ad.S0(cm, pk, i)), held, batch, True{}), batch, left, next, True{}, l1, P.Stays(_, b, batch, True{}, Ad.S0(cm, pk, i))), q, n);
         %P.paged(~X, ~make, ~edit, ~propose, ~steps, s2, held, batch, left, next, True{}, b, l1, Ad.S0(cm, pk, i)) : Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, _, q, n); h))

def goes(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +s2: V.Compiled, +r2: Sp.Represents(s2, i), +s3: V.Compiled, f3: Al.Fit<i, s3>, nr: U.Near(s2, s3), held: Held(X), +batch: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, +b: U32, +l1: Contract.Limits, +l3: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n),
  +cm: Maybe<&2, Lst.Cmds()>, +pk: List<&2, List<&2, Word(8n)>>, +closed: Ad.Closed(i, pk), +read: Lst.Reads(cm, Ad.Part(i, pk)), +fi: Sp.Stay.Fits(i, Ad.S0(cm, pk, i)),
  h: Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s2, batch, left, next, True{}}, held, Ad.S0(cm, pk, i)}, b, l1), q, n)) ->
  Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s3, batch, batch, 0n, True{}}, held, Ad.S0(cm, pk, i)}, b, l3), q, n):
  goes_fit(~X, ~make, ~edit, ~propose, ~steps, i, s2, Ad.rep_world(i, s2, r2), Al.fit_of(i, s2, r2), s3, f3, nr, held, batch, left, next, b, l1, l3, q, n, k, cm, pk, closed, read, fi, h)

# the first page of the new session
def begins(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, rest: List<&2, D.Question>, -s3: V.Compiled, -held: Held(X), -batch: List<&2, D.Question>, -next: Nat, -page: V.Page, -fuel: U32, -st: V.Stay, -b: U32, -l3: Contract.Limits, -q: D.Question, -n: Sl.News,
  h: Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s3, batch, batch, 0n, True{}}, held, st}, b, l3), q, n)) ->
  Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solved.held(X, V.Session.of(rest, s3, batch, next, False{}, page, fuel), held, st), s => Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, b, l3), q, n)):
  match rest:
    case Nil{}:
      _ => h
    case Con{_, _}:
      e => K.ft(Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s3, batch, rest, next, False{}}, held, st}, b, l3), q, n), Equal.sym(Bool, False{}, True{}, e))

def New(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, d: F.Kept<X>, batch: List<&2, D.Question>, implied: Contract.ImpliedVerdict, b: U32, l2: Contract.Limits, l3: Contract.Limits, q: D.Question, n: Sl.News) -> Type:
  Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Solver.start(~X, d, batch, implied), 0, l2), s => Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, b, l3), q, n))

def took_at(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +s2: V.Compiled, +r2: Sp.Represents(s2, i), held: Held(X), +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, +left: List<&2, D.Question>, +next: Nat, +b: U32, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n),
  +cm: Maybe<&2, Lst.Cmds()>, +pk: List<&2, List<&2, Word(8n)>>, +closed: Ad.Closed(i, pk), +read: Lst.Reads(cm, Ad.Part(i, pk)), +fi: Sp.Stay.Fits(i, Ad.S0(cm, pk, i)),
  h: Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s2, batch, left, next, True{}}, held, Ad.S0(cm, pk, i)}, b, l1), q, n)) -> New(~X, ~make, ~edit, ~propose, ~steps, F.Kept{s2, held, Ad.S0(cm, pk, i)}, batch, implied, b, l2, l3, q, n):
  match l2:
    case Contract.Limits{+m, +w, +cs, +ks}:
      +l2 : Contract.Limits = Contract.Limits{m, w, cs, ks}
      +s3 = P.Seen(s2, batch, l2)
      %Equal.sym(P.Solved(X), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s2, batch, batch, 0n, False{}}, held, Ad.S0(cm, pk, i)}, 0, l2), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(s2, 0, batch, False{}, Ad.S0(cm, pk, i)), held, batch, False{}), batch, batch, 0n, False{}, l2, P.Stays(s2, 0, batch, False{}, Ad.S0(cm, pk, i))), P.paged(~X, ~make, ~edit, ~propose, ~steps, s2, held, batch, batch, 0n, False{}, 0, l2, Ad.S0(cm, pk, i))) :
        Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), _, s => Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, b, l3), q, n))
      %Equal.sym(V.Paid, P.Ran(s2, 0, batch, False{}, Ad.S0(cm, pk, i)), V.Paid{s2, 0}, ran_idle(s2, batch, False{}, Ad.S0(cm, pk, i))) :
        Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, _, held, batch, False{}), batch, batch, 0n, False{}, l2, P.Stays(s2, 0, batch, False{}, Ad.S0(cm, pk, i))), s => Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, b, l3), q, n))
      %Equal.sym(V.Stay, P.Stays(s2, 0, batch, False{}, Ad.S0(cm, pk, i)), Ad.S0(cm, pk, i), stays_idle(s2, batch, False{}, Ad.S0(cm, pk, i))) :
        Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, V.Paid{s2, 0}, held, batch, False{}), batch, batch, 0n, False{}, l2, _), s => Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, b, l3), q, n))
      begins(~X, ~make, ~edit, ~propose, ~steps, D.Questions.drop(U32.to_nat(m), batch), s3, held, batch, Nat.add(0n, U32.to_nat(m)), P.The(s3, batch, 0n, l2), 0, Ad.S0(cm, pk, i), b, l3, q, n,
        goes(~X, ~make, ~edit, ~propose, ~steps, i, s2, r2, s3, Al.fit_seen(i, s2, U32.to_nat(m), batch, Al.fit_of(i, s2, r2)), Al.near_back(s3, s2, Al.seen_near(s2, U32.to_nat(m), batch)), held, batch, left, next, b, l1, l3, q, n, k, cm, pk, closed, read, fi, h))

def took(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +s2: V.Compiled, +r2: Sp.Represents(s2, i), held: Held(X), +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, +left: List<&2, D.Question>, +next: Nat, +b: U32, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n),
  -st: V.Stay, cp: Ad.Copy<st, i>,
  h: Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s2, batch, left, next, True{}}, held, st}, b, l1), q, n)) -> New(~X, ~make, ~edit, ~propose, ~steps, F.Kept{s2, held, st}, batch, implied, b, l2, l3, q, n):
  match cp:
    case Ad.Copy{+pk, +closed, Lst.Copy{+cm, +e, +read}, +f0}:
      +fi = {(%e : Sp.Stay.Fits(i, _); f0) : Sp.Stay.Fits(i, Ad.S0(cm, pk, i))}
      %Equal.sym(V.Stay, st, Ad.S0(cm, pk, i), e) : New(~X, ~make, ~edit, ~propose, ~steps, F.Kept{s2, held, _}, batch, implied, b, l2, l3, q, n)
      took_at(~X, ~make, ~edit, ~propose, ~steps, i, s2, r2, held, batch, implied, left, next, b, l1, l2, l3, q, n, k, cm, pk, closed, read, fi, (%e : Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s2, batch, left, next, True{}}, held, _}, b, l1), q, n); h))

# what the law says of the session after the page
def Then(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, s: F.Session<X>, batch: List<&2, D.Question>, implied: Contract.ImpliedVerdict, b: U32, l1: Contract.Limits, l2: Contract.Limits, l3: Contract.Limits, q: D.Question, n: Sl.News) -> Type:
  Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, b, l1), q, n) -> @d: F.Kept<X> -> @left: List<&2, D.Question> -> {F.Solver.end(~X, s) == Tuple{d, left} : F.Kept<X> & List<&2, D.Question>} -> New(~X, ~make, ~edit, ~propose, ~steps, d, batch, implied, b, l2, l3, q, n)

def then_of(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +s2: V.Compiled, +r2: Sp.Represents(s2, i), held: Held(X), +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, +left: List<&2, D.Question>, +next: Nat, +b: U32, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n), -st: V.Stay, cp: Ad.Copy<st, i>) ->
  Then(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s2, batch, left, next, True{}}, held, st}, batch, implied, b, l1, l2, l3, q, n):
  h => d => lft => e => (%Equal.cong(Fr.Ends(X), F.Kept<X>, x => Fr.Both.kept(X, x), Tuple{F.Kept{s2, held, st}, batch}, Tuple{d, lft}, e) : New(~X, ~make, ~edit, ~propose, ~steps, _, batch, implied, b, l2, l3, q, n);
    took(~X, ~make, ~edit, ~propose, ~steps, i, s2, r2, held, batch, implied, left, next, b, l1, l2, l3, q, n, k, st, cp, h))

def ends(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, rest: List<&2, D.Question>, again: Bool, +i: D.Instance, +s2: V.Compiled, +r2: Sp.Represents(s2, i), held: Held(X), +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, +next: Nat, -page: V.Page, -fuel: U32, -st: V.Stay, cp: Ad.Copy<st, i>, +b: U32, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n)) ->
  Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solved.held(X, V.Session.of(rest, s2, batch, next, again, page, fuel), held, st), s => Then(~X, ~make, ~edit, ~propose, ~steps, s, batch, implied, b, l1, l2, l3, q, n)):
  match rest again:
    case Nil{} +again:
      _ => then_of(~X, ~make, ~edit, ~propose, ~steps, i, s2, r2, held, batch, implied, batch, 0n, b, l1, l2, l3, q, n, k, st, cp)
    case Con{+x, +more} True{}:
      _ => then_of(~X, ~make, ~edit, ~propose, ~steps, i, s2, r2, held, batch, implied, Con{x, more}, next, b, l1, l2, l3, q, n, k, st, cp)
    case Con{+x, +more} False{}:
      e => K.ft(Then(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s2, batch, Con{x, more}, next, False{}}, held, st}, batch, implied, b, l1, l2, l3, q, n), Equal.sym(Bool, False{}, True{}, e))

def takes_at(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +c: V.Compiled, +r: Sp.Represents(c, i), held: Held(X), +asked: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, +again: Bool, +a: U32, +b: U32, +l0: Contract.Limits, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, -implied: Contract.ImpliedVerdict, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n),
  +cm: Maybe<&2, Lst.Cmds()>, +pk: List<&2, List<&2, Word(8n)>>, +closed: Ad.Closed(i, pk), +read: Lst.Reads(cm, Ad.Part(i, pk)), +fi: Sp.Stay.Fits(i, Ad.S0(cm, pk, i))) ->
  Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, asked, left, next, again}, held, Ad.S0(cm, pk, i)}, a, l0), s => Then(~X, ~make, ~edit, ~propose, ~steps, s, asked, implied, b, l1, l2, l3, q, n)):
  match l0:
    case Contract.Limits{+m, +w, +cs, +ks}:
      +l0 : Contract.Limits = Contract.Limits{m, w, cs, ks}
      +p = P.Ran(c, a, asked, again, Ad.S0(cm, pk, i))
      +sa = {Ad.stays_cp(i, c, r, a, asked, again, Ad.S0(cm, pk, i), Ad.ok_at(cm, pk, i, closed, read, fi)) : Ad.Copy<P.Stays(c, a, asked, again, Ad.S0(cm, pk, i)), i>}
      %Equal.sym(P.Solved(X), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, asked, left, next, again}, held, Ad.S0(cm, pk, i)}, a, l0), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, p, held, asked, again), asked, left, next, again, l0, P.Stays(c, a, asked, again, Ad.S0(cm, pk, i))), P.paged(~X, ~make, ~edit, ~propose, ~steps, c, held, asked, left, next, again, a, l0, Ad.S0(cm, pk, i))) :
        Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), _, s => Then(~X, ~make, ~edit, ~propose, ~steps, s, asked, implied, b, l1, l2, l3, q, n))
      Wt.work(~X, ~make, ~edit, ~propose, ~steps, p, again, i, c, a, held, asked, Ad.went_of(i, c, r, a, asked, again, Ad.S0(cm, pk, i), Ad.ok_at(cm, pk, i, closed, read, fi)),
        x => Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), P.After(X, x, asked, left, next, again, l0, P.Stays(c, a, asked, again, Ad.S0(cm, pk, i))), s => Then(~X, ~make, ~edit, ~propose, ~steps, s, asked, implied, b, l1, l2, l3, q, n)),
        +c2 => held2 => +fuel2 => +more => wt =>
          ends(~X, ~make, ~edit, ~propose, ~steps, D.Questions.drop(U32.to_nat(m), left), again, i, P.Seen(c2, left, l0), Ad.went_ok(i, c2, fuel2, P.Seen(c2, left, l0), fuel2, Lk.look_ok(i, c2, Ad.went_ok(i, c, a, c2, fuel2, wt), fuel2, U32.to_nat(m), left)), held2, asked, implied, Nat.add(next, U32.to_nat(m)), P.The(P.Seen(c2, left, l0), left, next, l0), fuel2, P.Stays(c, a, asked, again, Ad.S0(cm, pk, i)), sa, b, l1, l2, l3, q, n, k))

def takes_kept(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +c: V.Compiled, +r: Sp.Represents(c, i), held: Held(X), +asked: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, +again: Bool, -st: V.Stay, cp: Ad.Copy<st, i>, +a: U32, +b: U32, +l0: Contract.Limits, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, -implied: Contract.ImpliedVerdict, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n)) ->
  Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, asked, left, next, again}, held, st}, a, l0), s => Then(~X, ~make, ~edit, ~propose, ~steps, s, asked, implied, b, l1, l2, l3, q, n)):
  match cp:
    case Ad.Copy{+pk, +closed, Lst.Copy{+cm, +e, +read}, +f0}:
      +fi = {(%e : Sp.Stay.Fits(i, _); f0) : Sp.Stay.Fits(i, Ad.S0(cm, pk, i))}
      %Equal.sym(V.Stay, st, Ad.S0(cm, pk, i), e) : Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, asked, left, next, again}, held, _}, a, l0), s => Then(~X, ~make, ~edit, ~propose, ~steps, s, asked, implied, b, l1, l2, l3, q, n))
      takes_at(~X, ~make, ~edit, ~propose, ~steps, i, c, r, held, asked, left, next, again, a, b, l0, l1, l2, l3, implied, q, n, k, cm, pk, closed, read, fi)

def takes(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, s: F.Session<X>, +i: D.Instance, +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, hs: Sp.Session.Serves(X, s, i, batch, implied), +a: U32, +b: U32, l0: Contract.Limits, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n)) ->
  Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, a, l0), s => Then(~X, ~make, ~edit, ~propose, ~steps, s, batch, implied, b, l1, l2, l3, q, n)):
  match s hs:
    case F.Session{V.Session{+c, +asked, +left, +next, +again}, held, st} Tuple{Sp.Serves.Of{+r, +eb, _}, hst}:
      %eb : Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, asked, left, next, again}, held, st}, a, l0), s => Then(~X, ~make, ~edit, ~propose, ~steps, s, _, implied, b, l1, l2, l3, q, n))
      takes_kept(~X, ~make, ~edit, ~propose, ~steps, i, c, r, held, asked, left, next, again, st, Ad.copy_of(st, i, hst), a, b, l0, l1, l2, l3, implied, q, n, k)

def u32_eq_of_zero(+b2: U32, +b: U32, eb: {U32.to_nat(b2) == Nat.add(U32.to_nat(b), U32.to_nat(0)) : Nat}) -> {b2 == b : U32}:
  +e1 = Equal.trans(Nat, U32.to_nat(b2), Nat.add(U32.to_nat(b), 0n), U32.to_nat(b), eb, K.add.zero(U32.to_nat(b)))
  Equal.trans(U32, b2, U32.from_nat(U32.to_nat(b2)), b,
    Equal.sym(U32, U32.from_nat(U32.to_nat(b2)), b2, Sn.from.to(b2)),
    Equal.trans(U32, U32.from_nat(U32.to_nat(b2)), U32.from_nat(U32.to_nat(b)), b,
      Equal.cong(Nat, U32, x => U32.from_nat(x), U32.to_nat(b2), U32.to_nat(b), e1), Sn.from.to(b)))

def takes_at_b2(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, s: F.Session<X>, +i: D.Instance, +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, hs: Sp.Session.Serves(X, s, i, batch, implied), +a: U32, +b: U32, +b2: U32, eb: {b2 == b : U32}, l0: Contract.Limits, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n)) ->
  Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, a, l0), next =>
    Sl.Has.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, next, b, l1), q, n) ->
      @c: F.Kept<X> -> @left: List<&2, D.Question> -> {F.Solver.end(~X, next) == (c, left) : F.Kept<X> & List<&2, D.Question>} ->
        Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Solver.start(~X, c, batch, implied), 0, l2),
          next2 => Sl.Has.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, next2, b2, l3), q, n))):
  %Equal.sym(U32, b2, b, eb) : Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, a, l0), next =>
    Sl.Has.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, next, b, l1), q, n) ->
      @c: F.Kept<X> -> @left: List<&2, D.Question> -> {F.Solver.end(~X, next) == (c, left) : F.Kept<X> & List<&2, D.Question>} ->
        Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Solver.start(~X, c, batch, implied), 0, l2),
          next2 => Sl.Has.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, next2, _, l3), q, n)))
  takes(~X, ~make, ~edit, ~propose, ~steps, s, i, batch, implied, hs, a, b, l0, l1, l2, l3, q, n, k)

def law_takes(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32) -> Sl.Law.Takes(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows):
  Tuple{0, +i => +batch => implied => +q => +n => k => s => hs => +a => +b => +b2 => eb => l0 => +l1 => l2 => +l3 =>
    takes_at_b2(~X, ~make, ~edit, ~propose, ~steps, s, i, batch, implied, hs, a, b, b2, u32_eq_of_zero(b2, b, eb), l0, l1, l2, l3, q, n, k)}
