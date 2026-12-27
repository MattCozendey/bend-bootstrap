import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Compiler/shared/wasm/kit.bend as K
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
import ./solver_halves.bend as H
import ./solver_unseen.bend as U
import ./solver_two.bend as Tw
import ./solver_alike.bend as Al
import ./solver_adds.bend as Ad
import ./solver_core.bend as Co
import ./solver_rows.bend as Rw
import ./solver_laws_st.bend as Lst

# Law.Takes: a new session takes a search over
# ============================================

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def Held(X: Type) -> Type:
  P.Held(X)

# without fuel the core does nothing, and the core that stays stays
def idle(c: V.Compiled, +qs: List<&2, D.Question>, +again: Bool, -st: V.Stay) -> {V.Compiled.work(c, 0, qs, again, st) == (V.Paid{c, 0}, st) : V.Paid & V.Stay}:
  match c:
    case V.Compiled{_, _, _, _, _, _, _, _}:
      {==}

# c is of the instance, and the world of its search is the given one
type Fits<-i: D.Instance, -c: V.Compiled> is Data:
  Fits{over: Nm.Trie<Bool>, t: V.Tried, more: List<&2, V.Tried>, turns: List<&2, V.Turn>, e: {c == Al.Comp(i, over, t, more, turns) : V.Compiled}, tt: Sp.Tried.Ok(i, t), ew: Ad.Wld(i, t)}

def fits_of(+i: D.Instance, c: V.Compiled, r: Sp.Represents(c, i)) -> Fits<i, c>:
  match c r:
    case V.Compiled{+j, +names, +bad, +whole, +over, +t, +more, +turns} Sp.Compiled.Of{ei, +en, eb, eg, ew, eo, tt, ts, us}:
      Fits{over, t, more, turns,
        (%Equal.sym(D.Instance, j, i, ei) : {V.Compiled{_, names, bad, whole, over, t, more, turns} == Al.Comp(i, over, t, more, turns) : V.Compiled};
         %Equal.sym(List<&2, Sl.Hint>, bad, V.Hints.bad(Sl.Instance.book(i), names), eb) : {V.Compiled{i, names, _, whole, over, t, more, turns} == Al.Comp(i, over, t, more, turns) : V.Compiled};
         %Equal.sym(Bool, whole, V.Names.marked(Sl.Instance.open(i), names), ew) : {V.Compiled{i, names, V.Hints.bad(Sl.Instance.book(i), names), _, over, t, more, turns} == Al.Comp(i, over, t, more, turns) : V.Compiled};
         %Equal.sym(Nm.Trie<Bool>, names, Sp.Names.marked(i), en) : {V.Compiled{i, _, V.Hints.bad(Sl.Instance.book(i), _), V.Names.marked(Sl.Instance.open(i), _), over, t, more, turns} == Al.Comp(i, over, t, more, turns) : V.Compiled};
         {==}), tt, eg}

def fit(-i: D.Instance, -c: V.Compiled, f: Fits<i, c>) -> Al.Fit<i, c>:
  match f:
    case Fits{over, t, more, turns, e, tt, _}:
      Al.Fit{over, t, more, turns, e, tt}

# The core that stays is S0(m, i) throughout: the one that the commands m make
# --------------------------------------------------------------------------

# the page of the new session with the fuel, from s3 that is near the instance of the last one
def goes_of(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, y: V.Worked & V.Stay, +i: D.Instance, +over: Nm.Trie<Bool>, +t: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +s3: V.Compiled, held: Held(X), +batch: List<&2, D.Question>, +left: List<&2, D.Question>, -next: Nat, +m: Maybe<&2, Lst.Cmds()>, +read: Lst.Reads(m, Ad.Book(i)), +b: U32, +l1: Contract.Limits, +l3: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n),
  +ey: {Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(m, i)) == y : V.Worked & V.Stay}, +hy: Is(Nat.is_le(Br.Worked.n(Ad.Fst(y)), U32.to_nat(b))), oy: Wk.Worked.Ok(i, Ad.Fst(y)), f3: Al.Fit<i, s3>, nr: U.Near(Al.Comp(i, over, t, more, turns), s3), +ew: Ad.Wld(i, t),
  h: Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, Pair.fst(V.Paid, V.Stay, Ad.Of(y, i, over, more, turns, b)), held, batch, True{}), batch, left, next, True{}, l1, Pair.snd(V.Paid, V.Stay, Ad.Of(y, i, over, more, turns, b))), q, n)) ->
  Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s3, batch, batch, 0n, True{}}, held, Ad.S0(m, i)}, b, l3), q, n):
  match y:
    case (V.Worked{+ny, +ty}, sx):
      +d = Al.Comp(i, over, ty, more, turns)
      +u = U32.min(U32.from_nat(ny), b)
      +cp : Ad.Copy(Ad.S0(m, i), i) = Lst.Copy{m, {==}, read}
      +ey2 : {Ad.Fst(Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(m, i))) == V.Worked{ny, ty} : V.Worked} =
        Equal.cong(V.Worked & V.Stay, V.Worked, r => Ad.Fst(r), Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(m, i)), (V.Worked{ny, ty}, sx), ey)
      Ad.goes_on(~X, ~make, ~edit, ~propose, ~steps, i, H.Run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(u), d, held, batch, u), d, held, batch, left, next, b, u, l1, l3, q, n, k, Al.Fit{over, ty, more, turns, {==}, oy}, s3, sx, Ad.S0(m, i), cp,
        Ad.comes(i, s3, b, batch, True{}, Ad.S0(m, i), cp, over, t, more, turns, ny, ty, u, Ad.paid_n(ny, b, hy), f3, nr, ew, ey2),
        Tw.tail_all(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(u), batch, u, d, held, K.le.refl(U32.to_nat(u))),
        (%Ad.all_run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(u), d, held, batch, u, {==}) : Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, _, batch, left, next, True{}, l1, sx), q, n); h), batch, 0n)

def goes(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +s2: V.Compiled, f: Fits<i, s2>, +s3: V.Compiled, f3: Al.Fit<i, s3>, nr: U.Near(s2, s3), held: Held(X), +batch: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, +m: Maybe<&2, Lst.Cmds()>, +read: Lst.Reads(m, Ad.Book(i)), +b: U32, +l1: Contract.Limits, +l3: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n),
  h: Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s2, batch, left, next, True{}}, held, Ad.S0(m, i)}, b, l1), q, n)) ->
  Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s3, batch, batch, 0n, True{}}, held, Ad.S0(m, i)}, b, l3), q, n):
  match f:
    case Fits{+over, +t, +more, +turns, +e, +tt, +ew}:
      goes_of(~X, ~make, ~edit, ~propose, ~steps, Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(m, i)), i, over, t, more, turns, s3, held, batch, left, next, m, read, b, l1, l3, q, n, k, {==},
        Br.all_least(U32.to_nat(b), t, i, Sp.Names.marked(i), over, batch, True{}, Co.Fits(i), Ad.S0(m, i)),
        Ad.w_ok(i, t, Ad.All(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(m, i)), Ad.went(U32.to_nat(b), t, i, over, batch, True{}, Ad.S0(m, i), tt, Lst.from_ok(m, Ad.Book(i), read), ew)), f3,
        (%e : U.Near(_, s3); nr), ew,
        (%e : Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(_, b, batch, True{}, Ad.S0(m, i)), held, batch, True{}), batch, left, next, True{}, l1, P.Stays(_, b, batch, True{}, Ad.S0(m, i))), q, n);
         %P.paged(~X, ~make, ~edit, ~propose, ~steps, s2, held, batch, left, next, True{}, b, l1, Ad.S0(m, i)) : Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, _, q, n); h))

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

def took(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +s2: V.Compiled, +f: Fits<i, s2>, held: Held(X), +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, +left: List<&2, D.Question>, +next: Nat, +m: Maybe<&2, Lst.Cmds()>, +read: Lst.Reads(m, Ad.Book(i)), +b: U32, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n),
  h: Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s2, batch, left, next, True{}}, held, Ad.S0(m, i)}, b, l1), q, n)) -> New(~X, ~make, ~edit, ~propose, ~steps, F.Kept{s2, held, Ad.S0(m, i)}, batch, implied, b, l2, l3, q, n):
  match l2:
    case Contract.Limits{+lm, +w, +cs, +ks}:
      +l2 : Contract.Limits = Contract.Limits{lm, w, cs, ks}
      +s3 = P.Seen(s2, batch, l2)
      %Equal.sym(P.Solved(X), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s2, batch, batch, 0n, False{}}, held, Ad.S0(m, i)}, 0, l2), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(s2, 0, batch, False{}, Ad.S0(m, i)), held, batch, False{}), batch, batch, 0n, False{}, l2, P.Stays(s2, 0, batch, False{}, Ad.S0(m, i))), P.paged(~X, ~make, ~edit, ~propose, ~steps, s2, held, batch, batch, 0n, False{}, 0, l2, Ad.S0(m, i))) :
        Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), _, s => Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, b, l3), q, n))
      %Equal.sym(V.Paid & V.Stay, V.Compiled.work(s2, 0, batch, False{}, Ad.S0(m, i)), (V.Paid{s2, 0}, Ad.S0(m, i)), idle(s2, batch, False{}, Ad.S0(m, i))) :
        Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, Pair.fst(V.Paid, V.Stay, _), held, batch, False{}), batch, batch, 0n, False{}, l2, Pair.snd(V.Paid, V.Stay, _)), s => Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, b, l3), q, n))
      begins(~X, ~make, ~edit, ~propose, ~steps, D.Questions.drop(U32.to_nat(lm), batch), s3, held, batch, Nat.add(0n, U32.to_nat(lm)), P.The(s3, batch, 0n, l2), 0, Ad.S0(m, i), b, l3, q, n,
        goes(~X, ~make, ~edit, ~propose, ~steps, i, s2, f, s3, Al.fit_seen(i, s2, U32.to_nat(lm), batch, fit(i, s2, f)), Al.near_back(s3, s2, Al.seen_near(s2, U32.to_nat(lm), batch)), held, batch, left, next, m, read, b, l1, l3, q, n, k, h))

# what the law says of the session after the page
def Then(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, s: F.Session<X>, batch: List<&2, D.Question>, implied: Contract.ImpliedVerdict, b: U32, l1: Contract.Limits, l2: Contract.Limits, l3: Contract.Limits, q: D.Question, n: Sl.News) -> Type:
  Ad.HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, b, l1), q, n) -> @d: F.Kept<X> -> @left: List<&2, D.Question> -> {F.Solver.end(~X, s) == Tuple{d, left} : F.Kept<X> & List<&2, D.Question>} -> New(~X, ~make, ~edit, ~propose, ~steps, d, batch, implied, b, l2, l3, q, n)

def then_of(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +s2: V.Compiled, +f: Fits<i, s2>, held: Held(X), +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, +left: List<&2, D.Question>, +next: Nat, +m: Maybe<&2, Lst.Cmds()>, +read: Lst.Reads(m, Ad.Book(i)), +b: U32, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n)) ->
  Then(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s2, batch, left, next, True{}}, held, Ad.S0(m, i)}, batch, implied, b, l1, l2, l3, q, n):
  h => d => lft => e => (%Equal.cong(Fr.Ends(X), F.Kept<X>, x => Fr.Both.kept(X, x), Tuple{F.Kept{s2, held, Ad.S0(m, i)}, batch}, Tuple{d, lft}, e) : New(~X, ~make, ~edit, ~propose, ~steps, _, batch, implied, b, l2, l3, q, n);
    took(~X, ~make, ~edit, ~propose, ~steps, i, s2, f, held, batch, implied, left, next, m, read, b, l1, l2, l3, q, n, k, h))

def ends(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, rest: List<&2, D.Question>, again: Bool, +i: D.Instance, +s2: V.Compiled, +f: Fits<i, s2>, held: Held(X), +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, +next: Nat, -page: V.Page, -fuel: U32, +m: Maybe<&2, Lst.Cmds()>, +read: Lst.Reads(m, Ad.Book(i)), +b: U32, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n)) ->
  Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solved.held(X, V.Session.of(rest, s2, batch, next, again, page, fuel), held, Ad.S0(m, i)), s => Then(~X, ~make, ~edit, ~propose, ~steps, s, batch, implied, b, l1, l2, l3, q, n)):
  match rest again:
    case Nil{} +again:
      _ => then_of(~X, ~make, ~edit, ~propose, ~steps, i, s2, f, held, batch, implied, batch, 0n, m, read, b, l1, l2, l3, q, n, k)
    case Con{+x, +more} True{}:
      _ => then_of(~X, ~make, ~edit, ~propose, ~steps, i, s2, f, held, batch, implied, Con{x, more}, next, m, read, b, l1, l2, l3, q, n, k)
    case Con{+x, +more} False{}:
      e => K.ft(Then(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s2, batch, Con{x, more}, next, False{}}, held, Ad.S0(m, i)}, batch, implied, b, l1, l2, l3, q, n), Equal.sym(Bool, False{}, True{}, e))

# the page after the work of the core from c, which leaves the core that stays st
def ran_cp(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, -c: V.Compiled, +a: U32, -x: F.Step<X>, -st: V.Stay, cp: Ad.Copy(st, i), wk: Rw.Works(X, i, c, a, x), +asked: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, +left: List<&2, D.Question>, +next: Nat, +again: Bool, +l0: Contract.Limits, +b: U32, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n)) ->
  Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), P.After(X, x, asked, left, next, again, l0, st), s => Then(~X, ~make, ~edit, ~propose, ~steps, s, asked, implied, b, l1, l2, l3, q, n)):
  match cp l0:
    case Lst.Copy{+m, e, +read} Contract.Limits{+lm, +w, +cs, +ks}:
      +l0 : Contract.Limits = Contract.Limits{lm, w, cs, ks}
      %Equal.sym(V.Stay, st, Ad.S0(m, i), e) : Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), P.After(X, x, asked, left, next, again, l0, _), s => Then(~X, ~make, ~edit, ~propose, ~steps, s, asked, implied, b, l1, l2, l3, q, n))
      wk(x => Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), P.After(X, x, asked, left, next, again, l0, Ad.S0(m, i)), s => Then(~X, ~make, ~edit, ~propose, ~steps, s, asked, implied, b, l1, l2, l3, q, n)), +c2 => held => +fuel2 => +more => wt =>
        ends(~X, ~make, ~edit, ~propose, ~steps, D.Questions.drop(U32.to_nat(lm), left), again, i, P.Seen(c2, left, l0), fits_of(i, P.Seen(c2, left, l0), Ad.went_ok(i, c, a, P.Seen(c2, left, l0), fuel2, Wt.look(i, c, a, l0, left, c2, fuel2, wt))), held, asked, implied, Nat.add(next, U32.to_nat(lm)), P.The(P.Seen(c2, left, l0), left, next, l0), fuel2, m, read, b, l1, l2, l3, q, n, k))

def ran(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, r: V.Paid & V.Stay, +i: D.Instance, -c: V.Compiled, +a: U32, -held: Held(X), +asked: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, +left: List<&2, D.Question>, +next: Nat, +again: Bool, +l0: Contract.Limits, +b: U32, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n),
  ok: Rw.Ran.Ok(~X, ~make, ~edit, ~propose, ~steps, i, c, a, held, asked, again, r)) ->
  Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, Pair.fst(V.Paid, V.Stay, r), held, asked, again), asked, left, next, again, l0, Pair.snd(V.Paid, V.Stay, r)), s => Then(~X, ~make, ~edit, ~propose, ~steps, s, asked, implied, b, l1, l2, l3, q, n)):
  match r ok:
    case (p, st2) Tuple{wk, hs2}:
      ran_cp(~X, ~make, ~edit, ~propose, ~steps, i, c, a, P.Work(~X, ~make, ~edit, ~propose, ~steps, p, held, asked, again), st2, Lst.copy(st2, Ad.Book(i), hs2), wk, asked, implied, left, next, again, l0, b, l1, l2, l3, q, n, k)

def takes_cp(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, -st: V.Stay, cp: Ad.Copy(st, i), +c: V.Compiled, r: Sp.Represents(c, i), +asked: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, +again: Bool, held: Held(X), -implied: Contract.ImpliedVerdict, +a: U32, +b: U32, +l0: Contract.Limits, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n)) ->
  Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, asked, left, next, again}, held, st}, a, l0), s => Then(~X, ~make, ~edit, ~propose, ~steps, s, asked, implied, b, l1, l2, l3, q, n)):
  match cp:
    case Lst.Copy{+m, e, +read}:
      %Equal.sym(V.Stay, st, Ad.S0(m, i), e) : Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, asked, left, next, again}, held, _}, a, l0), s => Then(~X, ~make, ~edit, ~propose, ~steps, s, asked, implied, b, l1, l2, l3, q, n))
      %Equal.sym(P.Solved(X), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, asked, left, next, again}, held, Ad.S0(m, i)}, a, l0), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(c, a, asked, again, Ad.S0(m, i)), held, asked, again), asked, left, next, again, l0, P.Stays(c, a, asked, again, Ad.S0(m, i))), P.paged(~X, ~make, ~edit, ~propose, ~steps, c, held, asked, left, next, again, a, l0, Ad.S0(m, i))) :
        Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), _, s => Then(~X, ~make, ~edit, ~propose, ~steps, s, asked, implied, b, l1, l2, l3, q, n))
      (Wt.went(~X, ~make, ~edit, ~propose, ~steps, i, c, a, asked, held, again, Ad.S0(m, i), r, Lst.from_ok(m, Ad.Book(i), read)))(y => Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, Pair.fst(V.Paid, V.Stay, y), held, asked, again), asked, left, next, again, l0, Pair.snd(V.Paid, V.Stay, y)), s => Then(~X, ~make, ~edit, ~propose, ~steps, s, asked, implied, b, l1, l2, l3, q, n)),
        y => ok => ran(~X, ~make, ~edit, ~propose, ~steps, y, i, c, a, held, asked, implied, left, next, again, l0, b, l1, l2, l3, q, n, k, ok))

def takes(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, s: F.Session<X>, +i: D.Instance, +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, hs: Sp.Session.Serves(X, s, i, batch, implied), +a: U32, +b: U32, +l0: Contract.Limits, +l1: Contract.Limits, l2: Contract.Limits, +l3: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n)) ->
  Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, a, l0), s => Then(~X, ~make, ~edit, ~propose, ~steps, s, batch, implied, b, l1, l2, l3, q, n)):
  match s hs:
    case F.Session{V.Session{+c, +asked, +left, +next, +again}, held, st} Tuple{Sp.Serves.Of{r, eb, _}, hst}:
      %eb : Sl.Takes.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, asked, left, next, again}, held, st}, a, l0), s => Then(~X, ~make, ~edit, ~propose, ~steps, s, _, implied, b, l1, l2, l3, q, n))
      takes_cp(~X, ~make, ~edit, ~propose, ~steps, i, st, Lst.copy(st, Ad.Book(i), hst), c, r, asked, left, next, again, held, implied, a, b, l0, l1, l2, l3, q, n, k)

def law_takes(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32) -> Sl.Law.Takes(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows):
  +i => +batch => implied => +q => +n => k => s => hs => +a => +b => l0 => +l1 => +l2 => +l3 => takes(~X, ~make, ~edit, ~propose, ~steps, s, i, batch, implied, hs, a, b, l0, l1, l2, l3, q, n, k)
