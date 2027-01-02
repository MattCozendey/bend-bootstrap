import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../spec.bend as D
import ../solver_laws.bend as Sl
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
import ./maker.bend as Mk
import ../../../Shared/proofs/u32.bend as U3

# Law.Takes: a new session takes a search over
# ============================================
#
# The new session gets the core that stays from the last one, and a page with no fuel leaves it as it is, so the next
# page of both asks the same core.

def Held(X: Type) -> Type:
  P.Held(X)

# without fuel the core does nothing
def idle(c: V.Compiled, +qs: List<&2, D.Question>, +again: Bool, -st: V.Stay) -> {V.Compiled.work(c, 0, qs, again, st) == (V.Paid{c, 0}, st) : V.Paid & V.Stay}:
  match c:
    case V.Compiled{_, _, _, _, _, _, _, _}:
      {==}

def goes_fit(~X: Type, ~ma: Mk.Maker<X>, +i: D.Instance, +s2: V.Compiled, +w2: Ad.Wld(i, Al.Compiled.t(s2)), f: Al.Fit<i, s2>, +s3: V.Compiled, f3: Al.Fit<i, s3>, nr: U.Near(s2, s3), held: Held(X), +batch: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, +b: U32, +l1: Contract.Limits, +l3: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n),
  +cm: Maybe<&2, Lst.Cmds()>, +pk: List<&2, List<&2, Word(8n)>>, +closed: Ad.Closed(i, pk), +read: Lst.Reads(cm, Ad.Part(i, pk)), +fi: Sp.Stay.Fits(i, Ad.S0(cm, pk, i)),
  h: Ad.HasNext(~X, ~ma, Mk.page(~X, ~ma, F.Session{V.Session{s2, batch, left, next, True{}}, held, Ad.S0(cm, pk, i)}, b, l1), q, n)) ->
  Ad.HasNext(~X, ~ma, Mk.page(~X, ~ma, F.Session{V.Session{s3, batch, batch, 0n, True{}}, held, Ad.S0(cm, pk, i)}, b, l3), q, n):
  match f:
    case Al.Fit{+over, +t, +more, +turns, +e, +tt}:
      -t2 = Ad.Snd(Ad.All.S02(b, t, i, over, batch, cm, pk))
      +t1 = Ad.Fst(Ad.All.S02(b, t, i, over, batch, cm, pk))
      +t4 = G.Worked.t(t1)
      -t3 = Ad.Of((V.Worked{Br.Worked.n(t1), t4}, t2), i, over, more, turns, b)
      +d = Al.Comp(i, over, t4, more, turns)
      +u = U32.min(U32.from_nat(Br.Worked.n(t1)), b)
      +hy : K.Yes(Nat.is_le(Br.Worked.n(t1), U32.to_nat(b))) = Br.all_least(U32.to_nat(b), t, i, Sp.Names.marked(i), over, batch, True{}, Co.Fits(i), Ad.S0(cm, pk, i))
      +oy : Sp.Tried.Ok(i, t4) = (%Ad.worked_is(t1) : Wk.Worked.Ok(i, _); Ad.w_ok(i, t, Ad.All.S02(b, t, i, over, batch, cm, pk), Ad.went(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(cm, pk, i), tt, Ad.ok_at(cm, pk, i, closed, read, fi), (%e : Ad.Wld(i, Al.Compiled.t(_)); w2))))
      +cp = {Ad.Copy{pk, closed, Lst.Copy{cm, {==}, read}, fi} : Ad.Copy<Ad.S0(cm, pk, i), i>}
      h2 : Ad.HasNext(~X, ~ma, P.After(X, P.Work(~X, ~ma, Pair.fst(V.Paid, V.Stay, t3), held, batch, True{}), batch, left, next, True{}, l1, Pair.snd(V.Paid, V.Stay, t3)), q, n) = (%Ad.pair_of(Ad.All.S02(b, t, i, over, batch, cm, pk)) : Ad.HasNext(~X, ~ma, P.After(X, P.Work(~X, ~ma, Pair.fst(V.Paid, V.Stay, Ad.Of(_, i, over, more, turns, b)), held, batch, True{}), batch, left, next, True{}, l1, Pair.snd(V.Paid, V.Stay, Ad.Of(_, i, over, more, turns, b))), q, n); (%e : Ad.HasNext(~X, ~ma, P.After(X, P.Work(~X, ~ma, P.Ran(_, b, batch, True{}, Ad.S0(cm, pk, i)), held, batch, True{}), batch, left, next, True{}, l1, P.Stays(_, b, batch, True{}, Ad.S0(cm, pk, i))), q, n);
         %P.paged(~X, ~ma, s2, held, batch, left, next, True{}, b, l1, Ad.S0(cm, pk, i)) : Ad.HasNext(~X, ~ma, _, q, n); h))
 Ad.goes_on(~X, ~ma, i, H.Run(~X, ~ma, U32.to_nat(u), d, held, batch, u), d, held, batch, left, next, b, u, l1, l3, q, n, k, Al.Fit{over, t4, more, turns, {==}, oy}, s3, t2, Ad.S0(cm, pk, i), cp, Ad.comes(i, s3, b, batch, True{}, Ad.S0(cm, pk, i), cp, over, t, more, turns, Br.Worked.n(t1), t4, u, Ad.paid_n(Br.Worked.n(t1), b, hy), f3, (%e : U.Near(_, s3); nr), (%e : Ad.Wld(i, Al.Compiled.t(_)); w2), Ad.worked_is(t1)), Tw.tail_all(~X, ~ma, U32.to_nat(u), batch, u, d, held, K.le.refl(U32.to_nat(u))), (%Ad.all_run(~X, ~ma, U32.to_nat(u), d, held, batch, u, {==}) : Ad.HasNext(~X, ~ma, P.After(X, _, batch, left, next, True{}, l1, t2), q, n); h2), batch, 0n)

# the first page of the new session
def begins(~X: Type, ~ma: Mk.Maker<X>, rest: List<&2, D.Question>, -s3: V.Compiled, -held: Held(X), -batch: List<&2, D.Question>, -next: Nat, -page: V.Page, -fuel: U32, -st: V.Stay, -b: U32, -l3: Contract.Limits, -q: D.Question, -n: Sl.News,
  h: Ad.HasNext(~X, ~ma, Mk.page(~X, ~ma, F.Session{V.Session{s3, batch, batch, 0n, True{}}, held, st}, b, l3), q, n)) ->
  Sl.Takes.Next(Mk.solver(~X, ~ma), F.Solved.held(X, V.Session.of(rest, s3, batch, next, False{}, page, fuel), held, st), s => Ad.HasNext(~X, ~ma, Mk.page(~X, ~ma, s, b, l3), q, n)):
  match rest:
    case Nil{}:
      _ => h
    case Con{_, _}:
      e => K.ft(Ad.HasNext(~X, ~ma, Mk.page(~X, ~ma, F.Session{V.Session{s3, batch, rest, next, False{}}, held, st}, b, l3), q, n), Equal.sym(Bool, False{}, True{}, e))

def New(~X: Type, ~ma: Mk.Maker<X>, d: F.Kept<X>, batch: List<&2, D.Question>, implied: Contract.ImpliedVerdict, b: U32, l2: Contract.Limits, l3: Contract.Limits, q: D.Question, n: Sl.News) -> Type:
  Sl.Takes.Next(Mk.solver(~X, ~ma), Mk.page(~X, ~ma, F.Solver.start(~X, d, batch, implied), 0, l2), s => Ad.HasNext(~X, ~ma, Mk.page(~X, ~ma, s, b, l3), q, n))

def took_at(~X: Type, ~ma: Mk.Maker<X>, +i: D.Instance, +s2: V.Compiled, +r2: Sp.Represents(s2, i), held: Held(X), +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, +left: List<&2, D.Question>, +next: Nat, +b: U32, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n),
  +cm: Maybe<&2, Lst.Cmds()>, +pk: List<&2, List<&2, Word(8n)>>, +closed: Ad.Closed(i, pk), +read: Lst.Reads(cm, Ad.Part(i, pk)), +fi: Sp.Stay.Fits(i, Ad.S0(cm, pk, i)),
  h: Ad.HasNext(~X, ~ma, Mk.page(~X, ~ma, F.Session{V.Session{s2, batch, left, next, True{}}, held, Ad.S0(cm, pk, i)}, b, l1), q, n)) -> New(~X, ~ma, F.Kept{s2, held, Ad.S0(cm, pk, i)}, batch, implied, b, l2, l3, q, n):
  match l2:
    case Contract.Limits{+m, +w, +cs, +ks}:
      -t3 = P.Ran(s2, 0, batch, False{}, Ad.S0(cm, pk, i))
      -t2 = V.Compiled.work(s2, 0, batch, False{}, Ad.S0(cm, pk, i))
      -t1 = P.Stays(s2, 0, batch, False{}, Ad.S0(cm, pk, i))
      +l2 : Contract.Limits = l2
      +s3 = P.Seen(s2, batch, l2)
      %Equal.sym(P.Solved(X), Mk.page(~X, ~ma, F.Session{V.Session{s2, batch, batch, 0n, False{}}, held, Ad.S0(cm, pk, i)}, 0, l2), P.After(X, P.Work(~X, ~ma, t3, held, batch, False{}), batch, batch, 0n, False{}, l2, t1), P.paged(~X, ~ma, s2, held, batch, batch, 0n, False{}, 0, l2, Ad.S0(cm, pk, i))) :
        Sl.Takes.Next(Mk.solver(~X, ~ma), _, s => Ad.HasNext(~X, ~ma, Mk.page(~X, ~ma, s, b, l3), q, n))
      %Equal.sym(V.Paid, t3, V.Paid{s2, 0}, (%idle(s2, batch, False{}, Ad.S0(cm, pk, i)) : {Pair.fst(V.Paid, V.Stay, t2) == Pair.fst(V.Paid, V.Stay, _) : V.Paid}; {==})) :
        Sl.Takes.Next(Mk.solver(~X, ~ma), P.After(X, P.Work(~X, ~ma, _, held, batch, False{}), batch, batch, 0n, False{}, l2, t1), s => Ad.HasNext(~X, ~ma, Mk.page(~X, ~ma, s, b, l3), q, n))
      %Equal.sym(V.Stay, t1, Ad.S0(cm, pk, i), (%idle(s2, batch, False{}, Ad.S0(cm, pk, i)) : {Pair.snd(V.Paid, V.Stay, t2) == Pair.snd(V.Paid, V.Stay, _) : V.Stay}; {==})) :
        Sl.Takes.Next(Mk.solver(~X, ~ma), P.After(X, P.Work(~X, ~ma, V.Paid{s2, 0}, held, batch, False{}), batch, batch, 0n, False{}, l2, _), s => Ad.HasNext(~X, ~ma, Mk.page(~X, ~ma, s, b, l3), q, n))
      begins(~X, ~ma, D.Questions.drop(U32.to_nat(m), batch), s3, held, batch, Nat.add(0n, U32.to_nat(m)), P.The(s3, batch, 0n, l2), 0, Ad.S0(cm, pk, i), b, l3, q, n,
        goes_fit(~X, ~ma, i, s2, Ad.rep_world(i, s2, r2), Al.fit_of(i, s2, r2), s3, Al.fit_seen(i, s2, U32.to_nat(m), batch, Al.fit_of(i, s2, r2)), Al.near_back(s3, s2, Al.seen_near(s2, U32.to_nat(m), batch)), held, batch, left, next, b, l1, l3, q, n, k, cm, pk, closed, read, fi, h))

def took(~X: Type, ~ma: Mk.Maker<X>, +i: D.Instance, +s2: V.Compiled, +r2: Sp.Represents(s2, i), held: Held(X), +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, +left: List<&2, D.Question>, +next: Nat, +b: U32, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n),
  -st: V.Stay, cp: Ad.Copy<st, i>,
  h: Ad.HasNext(~X, ~ma, Mk.page(~X, ~ma, F.Session{V.Session{s2, batch, left, next, True{}}, held, st}, b, l1), q, n)) -> New(~X, ~ma, F.Kept{s2, held, st}, batch, implied, b, l2, l3, q, n):
  match cp:
    case Ad.Copy{+pk, +closed, Lst.Copy{+cm, +e, +read}, +f0}:
      +fi = {(%e : Sp.Stay.Fits(i, _); f0) : Sp.Stay.Fits(i, Ad.S0(cm, pk, i))}
      %Equal.sym(V.Stay, st, Ad.S0(cm, pk, i), e) : New(~X, ~ma, F.Kept{s2, held, _}, batch, implied, b, l2, l3, q, n)
      took_at(~X, ~ma, i, s2, r2, held, batch, implied, left, next, b, l1, l2, l3, q, n, k, cm, pk, closed, read, fi, (%e : Ad.HasNext(~X, ~ma, Mk.page(~X, ~ma, F.Session{V.Session{s2, batch, left, next, True{}}, held, _}, b, l1), q, n); h))

# what the law says of the session after the page
def Then(~X: Type, ~ma: Mk.Maker<X>, s: F.Session<X>, batch: List<&2, D.Question>, implied: Contract.ImpliedVerdict, b: U32, l1: Contract.Limits, l2: Contract.Limits, l3: Contract.Limits, q: D.Question, n: Sl.News) -> Type:
  Ad.HasNext(~X, ~ma, Mk.page(~X, ~ma, s, b, l1), q, n) -> @d: F.Kept<X> -> @left: List<&2, D.Question> -> {F.Solver.end(~X, s) == Tuple{d, left} : F.Kept<X> & List<&2, D.Question>} -> New(~X, ~ma, d, batch, implied, b, l2, l3, q, n)

def then_of(~X: Type, ~ma: Mk.Maker<X>, +i: D.Instance, +s2: V.Compiled, +r2: Sp.Represents(s2, i), held: Held(X), +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, +left: List<&2, D.Question>, +next: Nat, +b: U32, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n), -st: V.Stay, cp: Ad.Copy<st, i>) ->
  Then(~X, ~ma, F.Session{V.Session{s2, batch, left, next, True{}}, held, st}, batch, implied, b, l1, l2, l3, q, n):
  h => d => lft => e => (%e : New(~X, ~ma, Fr.Both.kept(X, _), batch, implied, b, l2, l3, q, n);
    took(~X, ~ma, i, s2, r2, held, batch, implied, left, next, b, l1, l2, l3, q, n, k, st, cp, h))

def ends(~X: Type, ~ma: Mk.Maker<X>, rest: List<&2, D.Question>, again: Bool, +i: D.Instance, +s2: V.Compiled, +r2: Sp.Represents(s2, i), held: Held(X), +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, +next: Nat, -page: V.Page, -fuel: U32, -st: V.Stay, cp: Ad.Copy<st, i>, +b: U32, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n)) ->
  Sl.Takes.Next(Mk.solver(~X, ~ma), F.Solved.held(X, V.Session.of(rest, s2, batch, next, again, page, fuel), held, st), s => Then(~X, ~ma, s, batch, implied, b, l1, l2, l3, q, n)):
  match rest again:
    case Nil{} +again:
      _ => then_of(~X, ~ma, i, s2, r2, held, batch, implied, batch, 0n, b, l1, l2, l3, q, n, k, st, cp)
    case Con{+x, +more} True{}:
      _ => then_of(~X, ~ma, i, s2, r2, held, batch, implied, rest, next, b, l1, l2, l3, q, n, k, st, cp)
    case Con{_, _} False{}:
      e => K.ft(Then(~X, ~ma, F.Session{V.Session{s2, batch, rest, next, again}, held, st}, batch, implied, b, l1, l2, l3, q, n), Equal.sym(Bool, again, True{}, e))

def takes_at(~X: Type, ~ma: Mk.Maker<X>, +i: D.Instance, +c: V.Compiled, +r: Sp.Represents(c, i), held: Held(X), +asked: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, +again: Bool, +a: U32, +b: U32, +l0: Contract.Limits, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, -implied: Contract.ImpliedVerdict, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n),
  +cm: Maybe<&2, Lst.Cmds()>, +pk: List<&2, List<&2, Word(8n)>>, +closed: Ad.Closed(i, pk), +read: Lst.Reads(cm, Ad.Part(i, pk)), +fi: Sp.Stay.Fits(i, Ad.S0(cm, pk, i))) ->
  Sl.Takes.Next(Mk.solver(~X, ~ma), Mk.page(~X, ~ma, F.Session{V.Session{c, asked, left, next, again}, held, Ad.S0(cm, pk, i)}, a, l0), s => Then(~X, ~ma, s, asked, implied, b, l1, l2, l3, q, n)):
  match l0:
    case Contract.Limits{+m, +w, +cs, +ks}:
      -t1 = P.Stays(c, a, asked, again, Ad.S0(cm, pk, i))
      +l0 : Contract.Limits = l0
      +p = P.Ran(c, a, asked, again, Ad.S0(cm, pk, i))
      +sa = {Ad.stays_cp(i, c, r, a, asked, again, Ad.S0(cm, pk, i), Ad.ok_at(cm, pk, i, closed, read, fi)) : Ad.Copy<t1, i>}
      %Equal.sym(P.Solved(X), Mk.page(~X, ~ma, F.Session{V.Session{c, asked, left, next, again}, held, Ad.S0(cm, pk, i)}, a, l0), P.After(X, P.Work(~X, ~ma, p, held, asked, again), asked, left, next, again, l0, t1), P.paged(~X, ~ma, c, held, asked, left, next, again, a, l0, Ad.S0(cm, pk, i))) :
        Sl.Takes.Next(Mk.solver(~X, ~ma), _, s => Then(~X, ~ma, s, asked, implied, b, l1, l2, l3, q, n))
      Wt.work(~X, ~ma, p, again, i, c, a, held, asked, Ad.went_of(i, c, r, a, asked, again, Ad.S0(cm, pk, i), Ad.ok_at(cm, pk, i, closed, read, fi)),
        x => Sl.Takes.Next(Mk.solver(~X, ~ma), P.After(X, x, asked, left, next, again, l0, t1), s => Then(~X, ~ma, s, asked, implied, b, l1, l2, l3, q, n)),
        +c2 => held2 => +fuel2 => more => wt =>
          ends(~X, ~ma, D.Questions.drop(U32.to_nat(m), left), again, i, P.Seen(c2, left, l0), Ad.went_ok(i, c2, fuel2, P.Seen(c2, left, l0), fuel2, Lk.look_ok(i, c2, Ad.went_ok(i, c, a, c2, fuel2, wt), fuel2, U32.to_nat(m), left)), held2, asked, implied, Nat.add(next, U32.to_nat(m)), P.The(P.Seen(c2, left, l0), left, next, l0), fuel2, t1, sa, b, l1, l2, l3, q, n, k))

def takes_kept(~X: Type, ~ma: Mk.Maker<X>, +i: D.Instance, +c: V.Compiled, +r: Sp.Represents(c, i), held: Held(X), +asked: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, +again: Bool, -st: V.Stay, cp: Ad.Copy<st, i>, +a: U32, +b: U32, +l0: Contract.Limits, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, -implied: Contract.ImpliedVerdict, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n)) ->
  Sl.Takes.Next(Mk.solver(~X, ~ma), Mk.page(~X, ~ma, F.Session{V.Session{c, asked, left, next, again}, held, st}, a, l0), s => Then(~X, ~ma, s, asked, implied, b, l1, l2, l3, q, n)):
  match cp:
    case Ad.Copy{+pk, +closed, Lst.Copy{+cm, +e, +read}, +f0}:
      +fi = {(%e : Sp.Stay.Fits(i, _); f0) : Sp.Stay.Fits(i, Ad.S0(cm, pk, i))}
      %Equal.sym(V.Stay, st, Ad.S0(cm, pk, i), e) : Sl.Takes.Next(Mk.solver(~X, ~ma), Mk.page(~X, ~ma, F.Session{V.Session{c, asked, left, next, again}, held, _}, a, l0), s => Then(~X, ~ma, s, asked, implied, b, l1, l2, l3, q, n))
      takes_at(~X, ~ma, i, c, r, held, asked, left, next, again, a, b, l0, l1, l2, l3, implied, q, n, k, cm, pk, closed, read, fi)

def takes(~X: Type, ~ma: Mk.Maker<X>, s: F.Session<X>, +i: D.Instance, +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, hs: Sp.Session.Serves(X, s, i, batch, implied), +a: U32, +b: U32, l0: Contract.Limits, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n)) ->
  Sl.Takes.Next(Mk.solver(~X, ~ma), Mk.page(~X, ~ma, s, a, l0), s => Then(~X, ~ma, s, batch, implied, b, l1, l2, l3, q, n)):
  match s hs:
    case F.Session{V.Session{+c, +asked, +left, +next, +again}, held, st} Tuple{Sp.Serves.Of{+r, +eb, _}, hst}:
      %eb : Sl.Takes.Next(Mk.solver(~X, ~ma), Mk.page(~X, ~ma, F.Session{V.Session{c, asked, left, next, again}, held, st}, a, l0), s => Then(~X, ~ma, s, _, implied, b, l1, l2, l3, q, n))
      takes_kept(~X, ~ma, i, c, r, held, asked, left, next, again, st, Ad.copy_of(st, i, hst), a, b, l0, l1, l2, l3, implied, q, n, k)

def law_takes(~X: Type, ~ma: Mk.Maker<X>) -> Sl.Law.Takes(Mk.solver(~X, ~ma), V.Page.rows):
  +i => +batch => implied => +q => +n => k => s => hs => +a => +b => +b2 => eb => l0 => +l1 => l2 => +l3 =>
    %Equal.sym(U32, b2, b, (+e1 = Equal.trans(Nat, U32.to_nat(b2), Nat.add(U32.to_nat(b), 0n), U32.to_nat(b), eb, K.add.zero(U32.to_nat(b))); Equal.trans(U32, b2, U32.from_nat(U32.to_nat(b2)), b, Equal.sym(U32, U32.from_nat(U32.to_nat(b2)), b2, U3.back(b2)), Equal.trans(U32, U32.from_nat(U32.to_nat(b2)), U32.from_nat(U32.to_nat(b)), b, Equal.cong(Nat, U32, x => U32.from_nat(x), U32.to_nat(b2), U32.to_nat(b), e1), U3.back(b))))) : Sl.Takes.Next(Mk.solver(~X, ~ma), Mk.page(~X, ~ma, s, a, l0), next => Sl.Has.Next(Mk.solver(~X, ~ma), V.Page.rows, Mk.page(~X, ~ma, next, b, l1), q, n) -> @c: F.Kept<X> -> @left: List<&2, D.Question> -> {F.Solver.end(~X, next) == (c, left) : F.Kept<X> & List<&2, D.Question>} -> Sl.Takes.Next(Mk.solver(~X, ~ma), Mk.page(~X, ~ma, F.Solver.start(~X, c, batch, implied), 0, l2), next2 => Sl.Has.Next(Mk.solver(~X, ~ma), V.Page.rows, Mk.page(~X, ~ma, next2, _, l3), q, n)))
    takes(~X, ~ma, s, i, batch, implied, hs, a, b, l0, l1, l2, l3, q, n, k)
