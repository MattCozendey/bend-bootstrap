import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/sums.bend as Us
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Runtime/proofs/gc_num.bend as Nn
import ../../../Book/impl.bend as Bk
import ../../impl.bend as S
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../proposal.bend as Pr
import ../solver.bend as V
import ../turns.bend as T
import ../search.bend as F
import ../solver_spec.bend as Sp
import ./solver_page.bend as P
import ./solver_rows.bend as Rw
import ./solver_say.bend as Y
import ./solver_grow.bend as G
import ./solver_work.bend as Wk
import ./solver_core.bend as Co
import ./solver_look.bend as Lk
import ./solver_went.bend as Wt
import ./solver_free.bend as Fr
import ./solver_bare.bend as Ba
import ./solver_break.bend as Br
import ./solver_fuel.bend as Fu
import ./solver_search.bend as Se
import ./solver_halves.bend as H
import ./solver_unseen.bend as U
import ./solver_two.bend as Tw
import ./solver_alike.bend as Al
import ./conv_parts.bend as Cp
import ./top_nums.bend as Tn
import ../../../solver_contract/proofs/nums.bend as Nums

# Law.Adds: fuel in two parts leaves the news that the same fuel leaves at once
# =============================================================================

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def Held(X: Type) -> Type:
  P.Held(X)

# The statement
# -------------

# P holds of the session after a page
def Adds.Next(-s: Sl.Solver(), solved: Contract.Solved<Contract.Solver.Page(D.domain(), s), Contract.Solver.Session(D.domain(), s)>, P: Contract.Solver.Session(D.domain(), s) -> Type) -> Type:
  match solved:
    case Contract.Solved{_, next, _, _}:
      P(next)

# the page tells the news of each position of the question that it answers
def Adds.Told(s: Sl.Solver(), rows: Contract.Solver.Page(D.domain(), s) -> List<&2, Sl.Row>, solved: Contract.Solved<Contract.Solver.Page(D.domain(), s), Contract.Solver.Session(D.domain(), s)>, batch: List<&2, S.Question>, q: S.Question, n: Sl.News) -> Type:
  match solved:
    case Contract.Solved{page, next, _, _}:
      Sl.Has(s, rows, next, q, n) -> @at: Nat -> {D.question_at(batch, at) == Some{q} : Maybe<&1, S.Question>} -> @v: Contract.Verdict -> Contract.Solver.Gives(D.domain(), s, page, at, v) -> Sl.Tells(s, rows, n, page, at)

# The news after a step
# ---------------------

def HasNext(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, x: P.Solved(X), q: S.Question, n: Sl.News) -> Type:
  Sl.Has.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, x, q, n)

# the next page of the session has the news
def On(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, x: P.Solved(X), b: U32, l2: Contract.Limits, q: S.Question, n: Sl.News) -> Type:
  Adds.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), x, next => HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, next, b, l2), q, n))

def told_of(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, rest: List<&2, S.Question>, +c: V.Compiled, -held: Held(X), +batch: List<&2, S.Question>, -next: Nat, -again: Bool, -page: V.Page, -fuel: U32, +q: S.Question, +n: Sl.News,
  h: HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solved.held(X, V.Session.of(rest, c, batch, next, again, page, fuel), held), q, n)) -> Y.Told(n, V.Say.of(c, q, True{})):
  match rest:
    case Nil{}:
      Fr.has_back(~X, ~make, ~edit, ~propose, ~steps, c, held, batch, batch, 0n, True{}, q, n, h)
    case Con{x, more}:
      Fr.has_back(~X, ~make, ~edit, ~propose, ~steps, c, held, batch, Con{x, more}, next, again, q, n, h)

def told_after(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, -held: Held(X), -u: U32, -more: Bool, +batch: List<&2, S.Question>, +left: List<&2, S.Question>, -next: Nat, -again: Bool, limits: Contract.Limits, +q: S.Question, +n: Sl.News,
  h: HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, F.Step{c, held, u, more}, batch, left, next, again, limits), q, n)) -> Y.Told(n, V.Say.of(P.Seen(c, left, limits), q, True{})):
  match limits:
    case Contract.Limits{+a, +b, +cs, +ks}:
      told_of(~X, ~make, ~edit, ~propose, ~steps, S.Questions.drop(U32.to_nat(a), left), P.Seen(c, left, Contract.Limits{a, b, cs, ks}), held, batch, Nat.add(next, U32.to_nat(a)), again, P.The(P.Seen(c, left, Contract.Limits{a, b, cs, ks}), left, next, Contract.Limits{a, b, cs, ks}), u, q, n, h)

# what y tells the session after a step has, when its compiled instance says as much
def has_after(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: S.Instance, +d: V.Compiled, held: Held(X), -u: U32, -more: Bool, +batch: List<&2, S.Question>, +left: List<&2, S.Question>, +next: Nat, +again: Bool, +limits: Contract.Limits, +q: S.Question, +n: Sl.News, k: Sl.News.Counts(n), +f: Al.Fit<i, d>, +y: V.Say,
  m: @room: Bool -> Y.More<y, V.Say.of(d, q, room)>, t: Y.Told(n, y)) -> HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, F.Step{d, held, u, more}, batch, left, next, again, limits), q, n):
  +s = P.Seen(d, left, limits)
  P.after(X, d, held, u, more, batch, left, next, again, limits, x => HasNext(~X, ~make, ~edit, ~propose, ~steps, x, q, n),
    Rw.session_of(X, S.Questions.drop(P.Limits.m(limits), left), s, held, batch, Nat.add(next, P.Limits.m(limits)), again, P.The(s, left, next, limits), u, x => HasNext(~X, ~make, ~edit, ~propose, ~steps, x, q, n),
      s2 => done => nx => Fr.has_told(~X, ~make, ~edit, ~propose, ~steps, s2, batch, s, nx, q, n, k, y,
        +room => Y.more_then(y, V.Say.of(d, q, room), V.Say.of(s, q, room), m(room), Al.fits_say(i, d, s, f, Al.fit_seen(i, d, P.Limits.m(limits), left, f), Al.near_back(s, d, Al.seen_near(d, P.Limits.m(limits), left)), q, room, room)), t)))

# steps to instances that differ in the looks only leave the same news
def alike_after(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: S.Instance, +c: V.Compiled, +d: V.Compiled, held: Held(X), -u: U32, -v: U32, +batch: List<&2, S.Question>, +left: List<&2, S.Question>, -next: Nat, -again: Bool, +limits: Contract.Limits, +left2: List<&2, S.Question>, +next2: Nat, +again2: Bool, +limits2: Contract.Limits, +q: S.Question, +n: Sl.News, k: Sl.News.Counts(n),
  +f: Al.Fit<i, c>, +g: Al.Fit<i, d>, +nr: U.Near(c, d), h: HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, F.Step{c, held, u, False{}}, batch, left, next, again, limits), q, n)) -> HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, F.Step{d, held, v, False{}}, batch, left2, next2, again2, limits2), q, n):
  +s = P.Seen(c, left, limits)
  has_after(~X, ~make, ~edit, ~propose, ~steps, i, d, held, v, False{}, batch, left2, next2, again2, limits2, q, n, k, g, V.Say.of(s, q, True{}),
    +room => Al.fits_say(i, s, d, Al.fit_seen(i, c, P.Limits.m(limits), left, f), g, Al.near_then(s, c, d, Al.seen_near(c, P.Limits.m(limits), left), nr), q, True{}, room),
    told_after(~X, ~make, ~edit, ~propose, ~steps, c, held, u, False{}, batch, left, next, again, limits, q, n, h))

# Numbers
# -------

def paid_n(+n: Nat, +a: U32, +h: Is(Nat.is_le(n, U32.to_nat(a)))) -> {U32.to_nat(U32.min(U32.from_nat(n), a)) == n : Nat}:
  +e : {U32.to_nat(U32.from_nat(n)) == n : Nat} = Tn.nat_u(n, N.fits.le(32n, n, U32.to_nat(a), h, Nn.lit.fits(a)))
  Equal.trans(Nat, U32.to_nat(U32.min(U32.from_nat(n), a)), Nat.min(U32.to_nat(U32.from_nat(n)), U32.to_nat(a)), n, Cp.min_to(U32.from_nat(n), a),
    (%Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), n, e) : {Nat.min(_, U32.to_nat(a)) == n : Nat}; Cp.nmin_lt(n, U32.to_nat(a), h)))

def some_fuel(-p: Nat, +u: U32, e: {U32.to_nat(u) == 1n+p : Nat}) -> Is(U32.is_lt(0, u)):
  %Equal.sym(Bool, U32.is_lt(0, u), Nat.is_lt(0n, U32.to_nat(u)), H.lt_is(u)) : Is(_)
  %Equal.sym(Nat, U32.to_nat(u), 1n+p, e) : Is(Nat.is_lt(0n, _))
  {==}

# the search of a page, step by step
def all_run(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, m: Nat, +c: V.Compiled, -held: Held(X), +qs: List<&2, S.Question>, +u: U32, +e: {U32.to_nat(u) == m : Nat}) ->
  {F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, True{}, m, c, held, qs, u) == H.Run(~X, ~make, ~edit, ~propose, ~steps, m, c, held, qs, u) : F.Step<X>}:
  match m:
    case 0n:
      %Equal.sym(Bool, U32.is_lt(0, u), False{}, H.no_fuel(u, (%Equal.sym(Nat, U32.to_nat(u), 0n, e) : Is(Nat.is_le(_, 0n)); {==}))) : {F.Step{c, held, u, False{}} == F.Step{c, held, u, _} : F.Step<X>}
      {==}
    case 1n+p:
      %Equal.sym(Bool, U32.is_lt(0, u), True{}, some_fuel(p, u, e)) :
        {F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, True{}, 1n+p, c, held, qs, u) == F.Steps.go(~X, ~make, ~edit, ~propose, ~steps, 1n+p, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), F.Step{c, held, u, _}) : F.Step<X>}
      {==}

# The core over a page break
# --------------------------

def All(n: Nat, t: V.Tried, +i: S.Instance, over: Nm.Trie<Bool>, qs: List<&2, S.Question>, again: Bool) -> V.Worked:
  V.Work.all(n, t, i, Sp.Names.marked(i), over, qs, again)

def Of(w: V.Worked, +i: S.Instance, over: Nm.Trie<Bool>, more: List<&2, V.Tried>, turns: List<&2, V.Turn>, fuel: U32) -> V.Paid:
  V.Paid.of(w, i, Sp.Names.marked(i), Co.Bad(i), Co.Whole(i), over, more, turns, fuel)

# the core comes from s to an instance that is near c, and leaves the units g
type Comes<-i: S.Instance, -s: V.Compiled, -b: U32, -qs: List<&2, S.Question>, -again: Bool, -c: V.Compiled, -g: U32> is Data:
  Comes{d: V.Compiled, e: {V.Compiled.work(s, b, qs, again) == V.Paid{d, g} : V.Paid}, n: U.Near(c, d), f: Al.Fit<i, d>}

def comes_of(w: V.Worked, +i: S.Instance, -s: V.Compiled, +b: U32, -qs: List<&2, S.Question>, -again: Bool, +over: Nm.Trie<Bool>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, -m: Nat, +t: V.Tried, +g: U32, +eg: {U32.to_nat(g) == m : Nat}, +hm: Is(Nat.is_le(m, U32.to_nat(b))),
  es: {V.Compiled.work(s, b, qs, again) == Of(w, i, over, more, turns, b) : V.Paid}, +ew: {V.Worked{m, Ba.bare(t)} == Ba.Worked.bare(w) : V.Worked}, ok: Wk.Worked.Ok(i, w)) -> Comes<i, s, b, qs, again, Al.Comp(i, over, t, more, turns), g>:
  match w:
    case V.Worked{+m2, +u}:
      +em : {m == m2 : Nat} = Equal.cong(V.Worked, Nat, x => Br.Worked.n(x), V.Worked{m, Ba.bare(t)}, V.Worked{m2, Ba.bare(u)}, ew)
      +hb : Is(Nat.is_le(m2, U32.to_nat(b))) = (%em : Is(Nat.is_le(_, U32.to_nat(b))); hm)
      Comes{Al.Comp(i, over, u, more, turns),
        Equal.trans(V.Paid, V.Compiled.work(s, b, qs, again), V.Paid{Al.Comp(i, over, u, more, turns), U32.min(U32.from_nat(m2), b)}, V.Paid{Al.Comp(i, over, u, more, turns), g}, es,
          Equal.cong(U32, V.Paid, x => V.Paid{Al.Comp(i, over, u, more, turns), x}, U32.min(U32.from_nat(m2), b), g,
            Tn.to_inj(U32.min(U32.from_nat(m2), b), g, Equal.trans(Nat, U32.to_nat(U32.min(U32.from_nat(m2), b)), m2, U32.to_nat(g), paid_n(m2, b, hb), Equal.trans(Nat, m2, m, U32.to_nat(g), Equal.sym(Nat, m, m2, em), Equal.sym(Nat, U32.to_nat(g), m, eg)))))),
        Equal.cong(V.Tried, V.Compiled, x => Al.Comp(i, over, x, more, turns), Ba.bare(t), Ba.bare(u), Equal.cong(V.Worked, V.Tried, x => G.Worked.t(x), V.Worked{m, Ba.bare(t)}, V.Worked{m2, Ba.bare(u)}, ew)),
        Al.Fit{over, u, more, turns, {==}, ok}}

def Compiled.over(c: V.Compiled) -> Nm.Trie<Bool>:
  match c:
    case V.Compiled{_, _, _, _, over, _, _, _}:
      over

# the work from an instance that is near the one of t
def comes(+i: S.Instance, -s: V.Compiled, +b: U32, +qs: List<&2, S.Question>, +again: Bool, +over: Nm.Trie<Bool>, +t1: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, -m: Nat, +t: V.Tried, +g: U32, +eg: {U32.to_nat(g) == m : Nat},
  fs: Al.Fit<i, s>, +ns: U.Near(Al.Comp(i, over, t1, more, turns), s), +ey: {All(U32.to_nat(b), t1, i, over, qs, again) == V.Worked{m, t} : V.Worked}) -> Comes<i, s, b, qs, again, Al.Comp(i, over, t, more, turns), g>:
  match fs:
    case Al.Fit{+over2, +u, +more2, +turns2, +es, +uu}:
      +k = Al.Comp(i, over, t1, more, turns)
      +k2 = Al.Comp(i, over2, u, more2, turns2)
      +n2 : U.Near(k, k2) = (%es : U.Near(k, _); ns)
      +eo : {over == over2 : Nm.Trie<Bool>} = Equal.cong(V.Compiled, Nm.Trie<Bool>, x => Compiled.over(x), U.bare(k), U.bare(k2), n2)
      +em : {more == more2 : List<&2, V.Tried>} = Equal.cong(V.Compiled, List<&2, V.Tried>, x => Al.Compiled.more(x), U.bare(k), U.bare(k2), n2)
      +eu : {turns == turns2 : List<&2, V.Turn>} = Equal.cong(V.Compiled, List<&2, V.Turn>, x => Al.Compiled.turns(x), U.bare(k), U.bare(k2), n2)
      +et : {Ba.bare(t1) == Ba.bare(u) : V.Tried} = Equal.cong(V.Compiled, V.Tried, x => Al.Compiled.t(x), U.bare(k), U.bare(k2), n2)
      comes_of(All(U32.to_nat(b), u, i, over, qs, again), i, s, b, qs, again, over, more, turns, m, t, g, eg,
        (%Equal.cong(V.Worked, Nat, x => Br.Worked.n(x), All(U32.to_nat(b), t1, i, over, qs, again), V.Worked{m, t}, ey) : Is(Nat.is_le(_, U32.to_nat(b))); Br.all_least(U32.to_nat(b), t1, i, Sp.Names.marked(i), over, qs, again)),
        (%Equal.sym(V.Compiled, s, k2, es) : {V.Compiled.work(_, b, qs, again) == Of(All(U32.to_nat(b), u, i, over, qs, again), i, over, more, turns, b) : V.Paid};
         %eo : {V.Compiled.work(Al.Comp(i, _, u, more2, turns2), b, qs, again) == Of(All(U32.to_nat(b), u, i, over, qs, again), i, over, more, turns, b) : V.Paid};
         %em : {V.Compiled.work(Al.Comp(i, over, u, _, turns2), b, qs, again) == Of(All(U32.to_nat(b), u, i, over, qs, again), i, over, more, turns, b) : V.Paid};
         %eu : {V.Compiled.work(Al.Comp(i, over, u, more, _), b, qs, again) == Of(All(U32.to_nat(b), u, i, over, qs, again), i, over, more, turns, b) : V.Paid};
         {==}),
        (%Equal.cong(V.Worked, V.Worked, x => Ba.Worked.bare(x), All(U32.to_nat(b), t1, i, over, qs, again), V.Worked{m, t}, ey) : {_ == Ba.Worked.bare(All(U32.to_nat(b), u, i, over, qs, again)) : V.Worked};
         Ba.all_same(U32.to_nat(b), t1, u, i, Sp.Names.marked(i), over, qs, again, et)),
        Wk.all(U32.to_nat(b), u, i, Sp.Names.marked(i), over, qs, again, uu))

# A session that has answered all
# -------------------------------

# whether the session has answered all, after a page that leaves the questions rest
def all_told(again: Bool, rest: List<&2, S.Question>) -> Bool:
  match again rest:
    case False{} Con{_, _}:
      False{}
    case _ _:
      True{}

def on_of(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, rest: List<&2, S.Question>, again: Bool, +c: V.Compiled, -held: Held(X), +batch: List<&2, S.Question>, +next: Nat, -page: V.Page, -fuel: U32, -b: U32, -l2: Contract.Limits, -q: S.Question, -n: Sl.News,
  h: @+left2: List<&2, S.Question> -> @+next2: Nat -> HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, batch, left2, next2, all_told(again, rest)}, held}, b, l2), q, n)) ->
  On(~X, ~make, ~edit, ~propose, ~steps, F.Solved.held(X, V.Session.of(rest, c, batch, next, again, page, fuel), held), b, l2, q, n):
  match rest again:
    case Nil{} False{}:
      h(batch, 0n)
    case Nil{} True{}:
      h(batch, 0n)
    case Con{x, more} False{}:
      h(Con{x, more}, next)
    case Con{x, more} True{}:
      h(Con{x, more}, next)

def on_after(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, -held: Held(X), -u: U32, -more: Bool, +batch: List<&2, S.Question>, +left: List<&2, S.Question>, +next: Nat, +again: Bool, limits: Contract.Limits, -b: U32, -l2: Contract.Limits, -q: S.Question, -n: Sl.News,
  h: @+left2: List<&2, S.Question> -> @+next2: Nat -> HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{P.Seen(c, left, limits), batch, left2, next2, all_told(again, S.Questions.drop(P.Limits.m(limits), left))}, held}, b, l2), q, n)) ->
  On(~X, ~make, ~edit, ~propose, ~steps, P.After(X, F.Step{c, held, u, more}, batch, left, next, again, limits), b, l2, q, n):
  match limits:
    case Contract.Limits{+m, +w, +cs, +ks}:
      +s = P.Seen(c, left, Contract.Limits{m, w, cs, ks})
      on_of(~X, ~make, ~edit, ~propose, ~steps, S.Questions.drop(U32.to_nat(m), left), again, s, held, batch, Nat.add(next, U32.to_nat(m)), P.The(s, left, next, Contract.Limits{m, w, cs, ks}), u, b, l2, q, n, h)

# the news that the first step leaves, the page after the second one leaves too
def Goes(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, x: F.Step<X>, y: F.Step<X>, +batch: List<&2, S.Question>, +left: List<&2, S.Question>, +next: Nat, b: U32, l0: Contract.Limits, l1: Contract.Limits, l2: Contract.Limits, +q: S.Question, +n: Sl.News) -> Type:
  HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, x, batch, left, next, True{}, l0), q, n) -> On(~X, ~make, ~edit, ~propose, ~steps, P.After(X, y, batch, left, next, True{}, l1), b, l2, q, n)

# the next page, when the search goes on with the units g
def goes_on(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: S.Instance, -x: F.Step<X>, +c2: V.Compiled, -held: Held(X), +batch: List<&2, S.Question>, +left: List<&2, S.Question>, -next: Nat, +b: U32, +g: U32, +l0: Contract.Limits, +l2: Contract.Limits, +q: S.Question, +n: Sl.News, k: Sl.News.Counts(n), +f: Al.Fit<i, c2>, +s: V.Compiled,
  w: Comes<i, s, b, batch, True{}, c2, g>, tail: Tw.Tail(~X, ~make, ~edit, ~propose, ~steps, batch, g, x, c2, held), h: HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, x, batch, left, next, True{}, l0), q, n), +left2: List<&2, S.Question>, +next2: Nat) ->
  HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s, batch, left2, next2, True{}}, held}, b, l2), q, n):
  match w:
    case Comes{+d, e, +nr, +fd}:
      %Equal.sym(P.Solved(X), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s, batch, left2, next2, True{}}, held}, b, l2), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, V.Compiled.work(s, b, batch, True{}), held, batch, True{}), batch, left2, next2, True{}, l2), P.paged(~X, ~make, ~edit, ~propose, ~steps, s, held, batch, left2, next2, True{}, b, l2)) : HasNext(~X, ~make, ~edit, ~propose, ~steps, _, q, n)
      %Equal.sym(V.Paid, V.Compiled.work(s, b, batch, True{}), V.Paid{d, g}, e) : HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, _, held, batch, True{}), batch, left2, next2, True{}, l2), q, n)
      %Equal.sym(F.Step<X>, F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, True{}, U32.to_nat(g), d, held, batch, g), H.Run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(g), d, held, batch, g), all_run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(g), d, held, batch, g, {==})) : HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, _, batch, left2, next2, True{}, l2), q, n)
      (tail(U32.to_nat(g), K.le.refl(U32.to_nat(g)), d, nr, x => y => (HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, x, batch, left, next, True{}, l0), q, n) -> HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, y, batch, left2, next2, True{}, l2), q, n)),
        +c3 => +d3 => held3 => kc => kd => nr2 => u => v => h2 => alike_after(~X, ~make, ~edit, ~propose, ~steps, i, c3, d3, held3, u, v, batch, left, next, True{}, l0, left2, next2, True{}, l2, q, n, k, Al.fit_kin(i, c2, c3, f, kc), Al.fit_kin(i, d, d3, fd, kd), nr2, h2)))(h)

# the core has nothing more to do at t, and the search is the same but for what it keeps
def comes_idle(+i: S.Instance, -s: V.Compiled, +b: U32, +qs: List<&2, S.Question>, +over: Nm.Trie<Bool>, +t: V.Tried, -more: List<&2, V.Tried>, -turns: List<&2, V.Turn>, +c: V.Compiled, +kc: U.Kin(Al.Comp(i, over, t, more, turns), c), x: Al.Put<c>,
  fs: Al.Fit<i, s>, ns: U.Near(c, s), et: {All(U32.to_nat(b), t, i, over, qs, True{}) == V.Worked{U32.to_nat(b), t} : V.Worked}) -> Comes<i, s, b, qs, True{}, c, b>:
  match x:
    case Al.Put{+more2, +turns2, e2}:
      +e : {c == Al.Comp(i, over, t, more2, turns2) : V.Compiled} = Equal.trans(V.Compiled, c, Al.put(U.core(c), more2, turns2), Al.Comp(i, over, t, more2, turns2), Equal.sym(V.Compiled, Al.put(U.core(c), more2, turns2), c, e2),
        Equal.cong(V.Compiled, V.Compiled, x => Al.put(x, more2, turns2), U.core(c), U.core(Al.Comp(i, over, t, more, turns)), Equal.sym(V.Compiled, U.core(Al.Comp(i, over, t, more, turns)), U.core(c), kc)))
      %Equal.sym(V.Compiled, c, Al.Comp(i, over, t, more2, turns2), e) : Comes<i, s, b, qs, True{}, _, b>
      comes(i, s, b, qs, True{}, over, t, more2, turns2, U32.to_nat(b), t, b, {==}, fs, (%e : U.Near(_, s); ns), et)

def zero_le(m: Nat) -> Is(Nat.is_le(0n, m)):
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def all_zero(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, -c: V.Compiled, -held: Held(X), -qs: List<&2, S.Question>, -u: U32, e: {U32.to_nat(u) == 0n : Nat}) -> {F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, True{}, U32.to_nat(u), c, held, qs, u) == F.Step{c, held, u, False{}} : F.Step<X>}:
  %Equal.sym(Nat, U32.to_nat(u), 0n, e) : {F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, True{}, _, c, held, qs, u) == F.Step{c, held, u, False{}} : F.Step<X>}
  {==}

def whole(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, y: V.Worked, +x: V.Worked, +i: S.Instance, +over: Nm.Trie<Bool>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, held: Held(X), +batch: List<&2, S.Question>, +left: List<&2, S.Question>, +next: Nat, +a: U32, +b: U32, +fuel: U32, +l0: Contract.Limits, +l1: Contract.Limits, +l2: Contract.Limits, +q: S.Question, +n: Sl.News, k: Sl.News.Counts(n),
  +ek: Fu.Sum(fuel, a, b), cut: Br.Cut<i, Sp.Names.marked(i), over, batch, True{}, U32.to_nat(b), x, y>, +hx: Is(Nat.is_le(Br.Worked.n(x), U32.to_nat(a))), +hy: Is(Nat.is_le(Br.Worked.n(y), U32.to_nat(fuel))), +ox: Wk.Worked.Ok(i, x), +oy: Wk.Worked.Ok(i, y)) ->
  Goes(~X, ~make, ~edit, ~propose, ~steps, P.Work(~X, ~make, ~edit, ~propose, ~steps, Of(y, i, over, more, turns, fuel), held, batch, True{}), P.Work(~X, ~make, ~edit, ~propose, ~steps, Of(x, i, over, more, turns, a), held, batch, True{}), batch, left, next, b, l0, l1, l2, q, n):
  match y cut:
    case V.Worked{+ny, +ty} Br.Cut.idle{+m, +t, +ex, +ey, et}:
      +c = Al.Comp(i, over, t, more, turns)
      +f = U32.min(U32.from_nat(m), a)
      +u = U32.min(U32.from_nat(Nat.add(m, U32.to_nat(b))), fuel)
      +ef : {U32.to_nat(f) == m : Nat} = paid_n(m, a, (%ex : Is(Nat.is_le(Br.Worked.n(_), U32.to_nat(a))); hx))
      +eu : {U32.to_nat(u) == Nat.add(m, U32.to_nat(b)) : Nat} = paid_n(Nat.add(m, U32.to_nat(b)), fuel, (%ey : Is(Nat.is_le(Br.Worked.n(_), U32.to_nat(fuel))); hy))
      +ot : Sp.Tried.Ok(i, t) = (%ex : Wk.Worked.Ok(i, _); ox)
      %Equal.sym(V.Worked, V.Worked{ny, ty}, V.Worked{Nat.add(m, U32.to_nat(b)), t}, ey) : Goes(~X, ~make, ~edit, ~propose, ~steps, P.Work(~X, ~make, ~edit, ~propose, ~steps, Of(_, i, over, more, turns, fuel), held, batch, True{}), P.Work(~X, ~make, ~edit, ~propose, ~steps, Of(x, i, over, more, turns, a), held, batch, True{}), batch, left, next, b, l0, l1, l2, q, n)
      %Equal.sym(V.Worked, x, V.Worked{m, t}, ex) : Goes(~X, ~make, ~edit, ~propose, ~steps, P.Work(~X, ~make, ~edit, ~propose, ~steps, Of(V.Worked{Nat.add(m, U32.to_nat(b)), t}, i, over, more, turns, fuel), held, batch, True{}), P.Work(~X, ~make, ~edit, ~propose, ~steps, Of(_, i, over, more, turns, a), held, batch, True{}), batch, left, next, b, l0, l1, l2, q, n)
      %Equal.sym(F.Step<X>, F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, True{}, U32.to_nat(u), c, held, batch, u), H.Run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(u), c, held, batch, u), all_run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(u), c, held, batch, u, {==})) : Goes(~X, ~make, ~edit, ~propose, ~steps, _, F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, True{}, U32.to_nat(f), c, held, batch, f), batch, left, next, b, l0, l1, l2, q, n)
      %Equal.sym(F.Step<X>, F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, True{}, U32.to_nat(f), c, held, batch, f), H.Run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(f), c, held, batch, f), all_run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(f), c, held, batch, f, {==})) : Goes(~X, ~make, ~edit, ~propose, ~steps, H.Run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(u), c, held, batch, u), _, batch, left, next, b, l0, l1, l2, q, n)
      Tw.master(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(f), U32.to_nat(u), U32.is_lt(0, f), c, held, batch, f, b, u,
        (%Equal.sym(Nat, U32.to_nat(f), m, ef) : {U32.to_nat(u) == Nat.add(_, U32.to_nat(b)) : Nat}; eu), {==}, K.le.refl(U32.to_nat(f)), K.le.refl(U32.to_nat(u)),
        x => y => Goes(~X, ~make, ~edit, ~propose, ~steps, x, y, batch, left, next, b, l0, l1, l2, q, n),
        +c2 => held2 => v => x => +kc => tail => h => on_after(~X, ~make, ~edit, ~propose, ~steps, c2, held2, v, False{}, batch, left, next, True{}, l1, b, l2, q, n, +left2 => +next2 =>
          (+f2 : Al.Fit<i, c2> = Al.fit_kin(i, c, c2, Al.Fit{over, t, more, turns, {==}, ot}, kc);
           goes_on(~X, ~make, ~edit, ~propose, ~steps, i, x, c2, held2, batch, left, next, b, b, l0, l2, q, n, k, f2, P.Seen(c2, left, l1),
             comes_idle(i, P.Seen(c2, left, l1), b, batch, over, t, more, turns, c2, kc, Al.put_of(c2), Al.fit_seen(i, c2, P.Limits.m(l1), left, f2), Al.near_back(P.Seen(c2, left, l1), c2, Al.seen_near(c2, P.Limits.m(l1), left)), et), tail, h, left2, next2))))
    case V.Worked{+ny, +ty} Br.Cut.wait{+t, +ex, ey}:
      +c = Al.Comp(i, over, t, more, turns)
      +d = Al.Comp(i, over, ty, more, turns)
      +f = U32.min(U32.from_nat(0n), a)
      +u = U32.min(U32.from_nat(ny), fuel)
      +ot : Sp.Tried.Ok(i, t) = (%ex : Wk.Worked.Ok(i, _); ox)
      %Equal.sym(V.Worked, x, V.Worked{0n, t}, ex) : Goes(~X, ~make, ~edit, ~propose, ~steps, P.Work(~X, ~make, ~edit, ~propose, ~steps, Of(V.Worked{ny, ty}, i, over, more, turns, fuel), held, batch, True{}), P.Work(~X, ~make, ~edit, ~propose, ~steps, Of(_, i, over, more, turns, a), held, batch, True{}), batch, left, next, b, l0, l1, l2, q, n)
      %Equal.sym(F.Step<X>, F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, True{}, U32.to_nat(u), d, held, batch, u), H.Run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(u), d, held, batch, u), all_run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(u), d, held, batch, u, {==})) : Goes(~X, ~make, ~edit, ~propose, ~steps, _, F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, True{}, U32.to_nat(f), c, held, batch, f), batch, left, next, b, l0, l1, l2, q, n)
      %Equal.sym(F.Step<X>, F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, True{}, U32.to_nat(f), c, held, batch, f), F.Step{c, held, f, False{}}, all_zero(~X, ~make, ~edit, ~propose, ~steps, c, held, batch, f, paid_n(0n, a, zero_le(U32.to_nat(a))))) : Goes(~X, ~make, ~edit, ~propose, ~steps, H.Run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(u), d, held, batch, u), _, batch, left, next, b, l0, l1, l2, q, n)
      h => on_after(~X, ~make, ~edit, ~propose, ~steps, c, held, f, False{}, batch, left, next, True{}, l1, b, l2, q, n, +left2 => +next2 => goes_on(~X, ~make, ~edit, ~propose, ~steps, i, H.Run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(u), d, held, batch, u), d, held, batch, left, next, b, u, l0, l2, q, n, k, Al.Fit{over, ty, more, turns, {==}, oy}, P.Seen(c, left, l1),
        comes(i, P.Seen(c, left, l1), b, batch, True{}, over, t, more, turns, ny, ty, u, paid_n(ny, fuel, hy), Al.fit_seen(i, c, P.Limits.m(l1), left, Al.Fit{over, t, more, turns, {==}, ot}), Al.near_back(P.Seen(c, left, l1), c, Al.seen_near(c, P.Limits.m(l1), left)), ey),
        Tw.tail_all(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(u), batch, u, d, held, K.le.refl(U32.to_nat(u))), h, left2, next2))

# a session that has answered all goes on
def later(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: S.Instance, +c: V.Compiled, f: Al.Fit<i, c>, held: Held(X), +batch: List<&2, S.Question>, +left: List<&2, S.Question>, +next: Nat, +a: U32, +b: U32, +fuel: U32, +l0: Contract.Limits, +l1: Contract.Limits, +l2: Contract.Limits, +q: S.Question, +n: Sl.News, k: Sl.News.Counts(n), +ek: Fu.Sum(fuel, a, b)) ->
  Goes(~X, ~make, ~edit, ~propose, ~steps, P.Work(~X, ~make, ~edit, ~propose, ~steps, V.Compiled.work(c, fuel, batch, True{}), held, batch, True{}), P.Work(~X, ~make, ~edit, ~propose, ~steps, V.Compiled.work(c, a, batch, True{}), held, batch, True{}), batch, left, next, b, l0, l1, l2, q, n):
  match f:
    case Al.Fit{+over, +t, +more, +turns, e, +tt}:
      +names = Sp.Names.marked(i)
      %Equal.sym(V.Compiled, c, Al.Comp(i, over, t, more, turns), e) : Goes(~X, ~make, ~edit, ~propose, ~steps, P.Work(~X, ~make, ~edit, ~propose, ~steps, V.Compiled.work(_, fuel, batch, True{}), held, batch, True{}), P.Work(~X, ~make, ~edit, ~propose, ~steps, V.Compiled.work(_, a, batch, True{}), held, batch, True{}), batch, left, next, b, l0, l1, l2, q, n)
      whole(~X, ~make, ~edit, ~propose, ~steps, All(U32.to_nat(fuel), t, i, over, batch, True{}), All(U32.to_nat(a), t, i, over, batch, True{}), i, over, more, turns, held, batch, left, next, a, b, fuel, l0, l1, l2, q, n, k, ek,
        (%Equal.sym(Nat, U32.to_nat(fuel), Nat.add(U32.to_nat(a), U32.to_nat(b)), ek) : Br.Cut<i, names, over, batch, True{}, U32.to_nat(b), All(U32.to_nat(a), t, i, over, batch, True{}), All(_, t, i, over, batch, True{})>;
         Br.all_cut(U32.to_nat(a), U32.to_nat(b), t, i, names, over, batch, True{})),
        Br.all_least(U32.to_nat(a), t, i, names, over, batch, True{}), Br.all_least(U32.to_nat(fuel), t, i, names, over, batch, True{}),
        Wk.all(U32.to_nat(a), t, i, names, over, batch, True{}, tt), Wk.all(U32.to_nat(fuel), t, i, names, over, batch, True{}, tt))

# A session before its first full answer: only the core works
# -----------------------------------------------------------

def cut_same(-i: S.Instance, -names: Nm.Trie<Bool>, -over: Nm.Trie<Bool>, -qs: List<&2, S.Question>, -again: Bool, -b: Nat, x: V.Worked, y: V.Worked, z: Br.Cut<i, names, over, qs, again, b, x, y>) ->
  {G.Worked.t(V.Work.all(b, G.Worked.t(x), i, names, over, qs, again)) == G.Worked.t(y) : V.Tried}:
  match z:
    case Br.Cut.idle{+n, +t, +ex, ey, et}:
      %Equal.sym(V.Worked, x, V.Worked{n, t}, ex) : {G.Worked.t(V.Work.all(b, G.Worked.t(_), i, names, over, qs, again)) == G.Worked.t(y) : V.Tried}
      %Equal.sym(V.Worked, y, V.Worked{Nat.add(n, b), t}, ey) : {G.Worked.t(V.Work.all(b, t, i, names, over, qs, again)) == G.Worked.t(_) : V.Tried}
      Equal.cong(V.Worked, V.Tried, x => G.Worked.t(x), V.Work.all(b, t, i, names, over, qs, again), V.Worked{b, t}, et)
    case Br.Cut.wait{+t, ex, ey}:
      %Equal.sym(V.Worked, x, V.Worked{0n, t}, ex) : {G.Worked.t(V.Work.all(b, G.Worked.t(_), i, names, over, qs, again)) == G.Worked.t(y) : V.Tried}
      Equal.cong(V.Worked, V.Tried, x => G.Worked.t(x), V.Work.all(b, t, i, names, over, qs, again), y, ey)

def more_sizes(again: Bool, +n: Nat, +t: V.Tried, +i: S.Instance, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, h: Sp.Tried.Ok(i, t)) -> G.Grows<G.Worked.t(All(n, t, i, over, qs, False{})), G.Worked.t(All(n, t, i, over, qs, again))>:
  match again:
    case False{}:
      G.same(G.Worked.t(All(n, t, i, over, qs, False{})))
    case True{}:
      Br.all_more(n, t, i, Sp.Names.marked(i), over, qs, h)

def t_bare(x: V.Worked) -> {G.Worked.t(Ba.Worked.bare(x)) == Ba.bare(G.Worked.t(x)) : V.Tried}:
  match x:
    case V.Worked{_, _}:
      {==}

# u is what the first page and its looks leave of t
def rest_grows(+i: S.Instance, +over: Nm.Trie<Bool>, +t: V.Tried, +u: V.Tried, +qs: List<&2, S.Question>, +a: U32, +b: U32, +fuel: U32, +ek: Fu.Sum(fuel, a, b), +again: Bool, +uu: Sp.Tried.Ok(i, u), +eu: {Ba.bare(G.Worked.t(All(U32.to_nat(a), t, i, over, qs, False{}))) == Ba.bare(u) : V.Tried}) ->
  G.Grows<G.Worked.t(All(U32.to_nat(fuel), t, i, over, qs, False{})), G.Worked.t(All(U32.to_nat(b), u, i, over, qs, again))>:
  +names = Sp.Names.marked(i)
  +x = All(U32.to_nat(a), t, i, over, qs, False{})
  +y = All(U32.to_nat(fuel), t, i, over, qs, False{})
  +v = All(U32.to_nat(b), u, i, over, qs, False{})
  +w = All(U32.to_nat(b), G.Worked.t(x), i, over, qs, False{})
  G.then(G.Worked.t(y), G.Worked.t(v), G.Worked.t(All(U32.to_nat(b), u, i, over, qs, again)),
    Lk.grows(G.Worked.t(y), G.Worked.t(v), Al.looks(G.Worked.t(y), G.Worked.t(v),
      (%cut_same(i, names, over, qs, False{}, U32.to_nat(b), x, y,
          (%Equal.sym(Nat, U32.to_nat(fuel), Nat.add(U32.to_nat(a), U32.to_nat(b)), ek) : Br.Cut<i, names, over, qs, False{}, U32.to_nat(b), x, All(_, t, i, over, qs, False{})>;
           Br.all_cut(U32.to_nat(a), U32.to_nat(b), t, i, names, over, qs, False{}))) : {Ba.bare(_) == Ba.bare(G.Worked.t(v)) : V.Tried};
       %t_bare(w) : {_ == Ba.bare(G.Worked.t(v)) : V.Tried};
       %t_bare(v) : {G.Worked.t(Ba.Worked.bare(w)) == _ : V.Tried};
       Equal.cong(V.Worked, V.Tried, x => G.Worked.t(x), Ba.Worked.bare(w), Ba.Worked.bare(v), Ba.all_same(U32.to_nat(b), G.Worked.t(x), u, i, names, over, qs, False{}, eu))))),
    more_sizes(again, U32.to_nat(b), u, i, over, qs, uu))

def of_c(w: V.Worked, +i: S.Instance, -over: Nm.Trie<Bool>, -more: List<&2, V.Tried>, -turns: List<&2, V.Turn>, -fuel: U32) -> {P.Paid.c(Of(w, i, over, more, turns, fuel)) == Al.Comp(i, over, G.Worked.t(w), more, turns) : V.Compiled}:
  match w:
    case V.Worked{_, _}:
      {==}

def worked_ok(-i: S.Instance, w: V.Worked, ok: Wk.Worked.Ok(i, w)) -> Sp.Tried.Ok(i, G.Worked.t(w)):
  match w:
    case V.Worked{_, _}:
      ok

def rest_say(+i: S.Instance, -c: V.Compiled, f: Al.Fit<i, c>, +left: List<&2, S.Question>, +m: Nat, +batch: List<&2, S.Question>, +a: U32, +b: U32, +fuel: U32, +ek: Fu.Sum(fuel, a, b), +again: Bool, +q: S.Question, +room: Bool, +room2: Bool) ->
  Y.More<V.Say.of(P.Paid.c(V.Compiled.work(c, fuel, batch, False{})), q, room), V.Say.of(P.Paid.c(V.Compiled.work(V.Compiled.glance(P.Paid.c(V.Compiled.work(c, a, batch, False{})), m, left), b, batch, again)), q, room2)>:
  match f:
    case Al.Fit{+over, +t, +more, +turns, e, +tt}:
      +names = Sp.Names.marked(i)
      +x = G.Worked.t(All(U32.to_nat(a), t, i, over, batch, False{}))
      +y = All(U32.to_nat(fuel), t, i, over, batch, False{})
      +u = V.Tried.glance.if(V.Fails.any(V.Tried.fails(x)), m, left, x, Sl.Instance.open(i), names, Co.Bad(i))
      +xx : Sp.Tried.Ok(i, x) = worked_ok(i, All(U32.to_nat(a), t, i, over, batch, False{}), Wk.all(U32.to_nat(a), t, i, names, over, batch, False{}, tt))
      +uu : Sp.Tried.Ok(i, u) = Al.ok_of(i, x, u, Lk.all_if(V.Fails.any(V.Tried.fails(x)), m, left, i, x, xx))
      +z = All(U32.to_nat(b), u, i, over, batch, again)
      %Equal.sym(V.Compiled, c, Al.Comp(i, over, t, more, turns), e) : Y.More<V.Say.of(P.Paid.c(V.Compiled.work(_, fuel, batch, False{})), q, room), V.Say.of(P.Paid.c(V.Compiled.work(V.Compiled.glance(P.Paid.c(V.Compiled.work(_, a, batch, False{})), m, left), b, batch, again)), q, room2)>
      %Equal.sym(V.Compiled, P.Paid.c(Of(All(U32.to_nat(a), t, i, over, batch, False{}), i, over, more, turns, a)), Al.Comp(i, over, x, more, turns), of_c(All(U32.to_nat(a), t, i, over, batch, False{}), i, over, more, turns, a)) :
        Y.More<V.Say.of(P.Paid.c(Of(y, i, over, more, turns, fuel)), q, room), V.Say.of(P.Paid.c(V.Compiled.work(V.Compiled.glance(_, m, left), b, batch, again)), q, room2)>
      %Equal.sym(V.Compiled, P.Paid.c(Of(y, i, over, more, turns, fuel)), Al.Comp(i, over, G.Worked.t(y), more, turns), of_c(y, i, over, more, turns, fuel)) : Y.More<V.Say.of(_, q, room), V.Say.of(P.Paid.c(Of(z, i, over, more, turns, b)), q, room2)>
      %Equal.sym(V.Compiled, P.Paid.c(Of(z, i, over, more, turns, b)), Al.Comp(i, over, G.Worked.t(z), more, turns), of_c(z, i, over, more, turns, b)) : Y.More<V.Say.of(Al.Comp(i, over, G.Worked.t(y), more, turns), q, room), V.Say.of(_, q, room2)>
      Al.grown_say(i, over, over, G.Worked.t(y), G.Worked.t(z), more, turns, worked_ok(i, y, Wk.all(U32.to_nat(fuel), t, i, names, over, batch, False{}, tt)), worked_ok(i, z, Wk.all(U32.to_nat(b), u, i, names, over, batch, again, uu)),
        rest_grows(i, over, t, u, batch, a, b, fuel, ek, again, uu, Equal.sym(V.Tried, Ba.bare(u), Ba.bare(x), Al.look_if(V.Fails.any(V.Tried.fails(x)), m, left, x, Sl.Instance.open(i), names, Co.Bad(i)))), q, room, room2)

def went_ok(-i: S.Instance, -c: V.Compiled, -fuel: U32, -c2: V.Compiled, -fuel2: U32, w: Rw.Went<i, c, fuel, c2, fuel2>) -> Sp.Represents(c2, i):
  match w:
    case Rw.Went{r, _, _}:
      r

def none_work(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, p: V.Paid, -held: Held(X), -batch: List<&2, S.Question>) -> {P.Work(~X, ~make, ~edit, ~propose, ~steps, p, held, batch, False{}) == F.Step{P.Paid.c(p), held, P.Paid.fuel(p), False{}} : F.Step<X>}:
  match p:
    case V.Paid{_, _}:
      {==}

def first_end(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: S.Instance, +cw: V.Compiled, -fuel: U32, +c2: V.Compiled, -fuel2: U32, w: Rw.Went<i, cw, fuel, c2, fuel2>, held: Held(X), -more: Bool, +batch: List<&2, S.Question>, +left: List<&2, S.Question>, +l0: Contract.Limits, +left2: List<&2, S.Question>, +next2: Nat, +again: Bool, +l2: Contract.Limits,
  +q: S.Question, +n: Sl.News, k: Sl.News.Counts(n), +fw: Al.Fit<i, cw>, t: Y.Told(n, V.Say.of(P.Seen(cw, left, l0), q, True{}))) -> HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, F.Step{c2, held, fuel2, more}, batch, left2, next2, again, l2), q, n):
  match w:
    case Rw.Went{r, _, f}:
      +s = P.Seen(cw, left, l0)
      has_after(~X, ~make, ~edit, ~propose, ~steps, i, c2, held, fuel2, more, batch, left2, next2, again, l2, q, n, k, Al.fit_of(i, c2, r), V.Say.of(s, q, True{}),
        +room => Y.more_then(V.Say.of(s, q, True{}), V.Say.of(cw, q, room), V.Say.of(c2, q, room), Al.fits_say(i, s, cw, Al.fit_seen(i, cw, P.Limits.m(l0), left, fw), fw, Al.seen_near(cw, P.Limits.m(l0), left), q, True{}, room), f(q, room, room)), t)

def first(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: S.Instance, +c: V.Compiled, +r: Sp.Represents(c, i), held: Held(X), +batch: List<&2, S.Question>, +left: List<&2, S.Question>, -next: Nat, +a: U32, +b: U32, +fuel: U32, +l0: Contract.Limits, +l1: Contract.Limits, +l2: Contract.Limits, +q: S.Question, +n: Sl.News, k: Sl.News.Counts(n), +ek: Fu.Sum(fuel, a, b),
  h: HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, V.Compiled.work(c, fuel, batch, False{}), held, batch, False{}), batch, left, next, False{}, l0), q, n), +again: Bool, +left2: List<&2, S.Question>, +next2: Nat) ->
  HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{P.Seen(P.Paid.c(V.Compiled.work(c, a, batch, False{})), left, l1), batch, left2, next2, again}, held}, b, l2), q, n):
  +whole = V.Compiled.work(c, fuel, batch, False{})
  +cw = P.Paid.c(whole)
  +ca = P.Paid.c(V.Compiled.work(c, a, batch, False{}))
  +s = P.Seen(ca, left, l1)
  +p = V.Compiled.work(s, b, batch, again)
  +ra : Sp.Represents(ca, i) = went_ok(i, c, a, ca, P.Paid.fuel(V.Compiled.work(c, a, batch, False{})), Co.core_ok(i, c, r, a, batch, False{}))
  +rs : Sp.Represents(s, i) = went_ok(i, ca, 0, s, 0, Lk.look_ok(i, ca, ra, 0, P.Limits.m(l1), left))
  +fw : Al.Fit<i, cw> = Al.fit_of(i, cw, went_ok(i, c, fuel, cw, P.Paid.fuel(whole), Co.core_ok(i, c, r, fuel, batch, False{})))
  %Equal.sym(P.Solved(X), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s, batch, left2, next2, again}, held}, b, l2), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, p, held, batch, again), batch, left2, next2, again, l2), P.paged(~X, ~make, ~edit, ~propose, ~steps, s, held, batch, left2, next2, again, b, l2)) : HasNext(~X, ~make, ~edit, ~propose, ~steps, _, q, n)
  (Wt.work(~X, ~make, ~edit, ~propose, ~steps, p, again, i, cw, P.Paid.fuel(p), held, batch,
    Rw.Went{went_ok(i, s, b, P.Paid.c(p), P.Paid.fuel(p), Co.core_ok(i, s, rs, b, batch, again)), Nums.u32_le_refl(P.Paid.fuel(p)), +q2 => +room => +room2 => rest_say(i, c, Al.fit_of(i, c, r), left, P.Limits.m(l1), batch, a, b, fuel, ek, again, q2, room, room2)},
    x => (Y.Told(n, V.Say.of(P.Seen(cw, left, l0), q, True{})) -> HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, x, batch, left2, next2, again, l2), q, n)),
    +c2 => held2 => fuel2 => more => w => t => first_end(~X, ~make, ~edit, ~propose, ~steps, i, cw, P.Paid.fuel(p), c2, fuel2, w, held2, more, batch, left, l0, left2, next2, again, l2, q, n, k, fw, t)))(
    told_after(~X, ~make, ~edit, ~propose, ~steps, cw, held, P.Paid.fuel(whole), False{}, batch, left, next, False{}, l0, q, n,
      (%none_work(~X, ~make, ~edit, ~propose, ~steps, whole, held, batch) : HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, _, batch, left, next, False{}, l0), q, n); h)))

# The law
# -------

# Fuel in two parts leaves the news that the same fuel leaves at once: q has them after one page with the fuel a + b,
# so it has them after a page with the fuel a and one with the fuel b
def Adds(s: Sl.Solver(), rows: Contract.Solver.Page(D.domain(), s) -> List<&2, Sl.Row>) -> Type:
  @i: S.Instance -> @batch: List<&2, S.Question> -> @implied: Contract.ImpliedVerdict -> @q: S.Question -> @n: Sl.News -> Sigma<
    @a: U32 -> @b: U32 -> @fuel: U32 -> {U32.to_nat(fuel) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat} ->
      @l0: Contract.Limits -> @l1: Contract.Limits -> @l2: Contract.Limits -> Sigma<
        @session: Contract.Solver.Session(D.domain(), s) -> Contract.Solver.Serves(D.domain(), s, session, i, batch, implied) -> Sl.News.Counts(n) ->
          Sl.Has.Next(s, rows, Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(D.domain(), s, session, fuel, l0), q, n) ->
            Adds.Next(s, Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(D.domain(), s, session, a, l1), next =>
              Sl.Has.Next(s, rows, Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(D.domain(), s, next, b, l2), q, n)),
        _ => @c: Contract.Solver.CompiledInstance(D.domain(), s) -> Contract.Solver.Represents(D.domain(), s, c, i) -> Sl.News.Counts(n) ->
          Sl.Has.Next(s, rows, Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(D.domain(), s, Contract.Solver.get_session_from_compiled_instance_and_question_batch_and_implied_verdict(D.domain(), s, c, batch, implied), fuel, l0), q, n) ->
            Adds.Next(s, Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(D.domain(), s, Contract.Solver.get_session_from_compiled_instance_and_question_batch_and_implied_verdict(D.domain(), s, c, batch, implied), a, l1), next =>
              @d: Contract.Solver.CompiledInstance(D.domain(), s) -> @left: List<&2, S.Question> ->
                {Contract.Solver.get_compiled_instance_and_question_batch_from_session(D.domain(), s, next) == (d, left) : Contract.Solver.CompiledInstance(D.domain(), s) & List<&2, S.Question>} ->
                  Sl.Has.Next(s, rows, Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(D.domain(), s, Contract.Solver.get_session_from_compiled_instance_and_question_batch_and_implied_verdict(D.domain(), s, d, batch, implied), b, l2), q, n))>,
    _ => @session: Contract.Solver.Session(D.domain(), s) -> Contract.Solver.Serves(D.domain(), s, session, i, batch, implied) -> Sl.News.Counts(n) -> @fuel: U32 -> @limits: Contract.Limits ->
      Adds.Told(s, rows, Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(D.domain(), s, session, fuel, limits), batch, q, n)>

def goes_all(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, again: Bool, +i: S.Instance, +c: V.Compiled, +r: Sp.Represents(c, i), held: Held(X), +batch: List<&2, S.Question>, +left: List<&2, S.Question>, +next: Nat, +a: U32, +b: U32, +fuel: U32, +l0: Contract.Limits, +l1: Contract.Limits, +l2: Contract.Limits, +q: S.Question, +n: Sl.News, k: Sl.News.Counts(n), +ek: Fu.Sum(fuel, a, b),
  h: HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, V.Compiled.work(c, fuel, batch, again), held, batch, again), batch, left, next, again, l0), q, n)) ->
  On(~X, ~make, ~edit, ~propose, ~steps, P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, V.Compiled.work(c, a, batch, again), held, batch, again), batch, left, next, again, l1), b, l2, q, n):
  match again:
    case True{}:
      (later(~X, ~make, ~edit, ~propose, ~steps, i, c, Al.fit_of(i, c, r), held, batch, left, next, a, b, fuel, l0, l1, l2, q, n, k, ek))(h)
    case False{}:
      +p = V.Compiled.work(c, a, batch, False{})
      %Equal.sym(F.Step<X>, P.Work(~X, ~make, ~edit, ~propose, ~steps, p, held, batch, False{}), F.Step{P.Paid.c(p), held, P.Paid.fuel(p), False{}}, none_work(~X, ~make, ~edit, ~propose, ~steps, p, held, batch)) : On(~X, ~make, ~edit, ~propose, ~steps, P.After(X, _, batch, left, next, False{}, l1), b, l2, q, n)
      on_after(~X, ~make, ~edit, ~propose, ~steps, P.Paid.c(p), held, P.Paid.fuel(p), False{}, batch, left, next, False{}, l1, b, l2, q, n,
        +left2 => +next2 => first(~X, ~make, ~edit, ~propose, ~steps, i, c, r, held, batch, left, next, a, b, fuel, l0, l1, l2, q, n, k, ek, h, all_told(False{}, S.Questions.drop(P.Limits.m(l1), left)), left2, next2))

# the session goes on
def adds_next(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, s: F.Session<X>, +i: S.Instance, +batch: List<&2, S.Question>, -implied: Contract.ImpliedVerdict, hs: Sp.Session.Serves(X, s, i, batch, implied), +a: U32, +b: U32, +fuel: U32, +l0: Contract.Limits, +l1: Contract.Limits, +l2: Contract.Limits, +q: S.Question, +n: Sl.News, k: Sl.News.Counts(n), +ek: Fu.Sum(fuel, a, b),
  h: HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, fuel, l0), q, n)) -> On(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, a, l1), b, l2, q, n):
  match s hs:
    case F.Session{V.Session{+c, +asked, +left, +next, +again}, held} Sp.Serves.Of{+r, eb, _}:
      %Equal.sym(P.Solved(X), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, asked, left, next, again}, held}, a, l1), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, V.Compiled.work(c, a, asked, again), held, asked, again), asked, left, next, again, l1), P.paged(~X, ~make, ~edit, ~propose, ~steps, c, held, asked, left, next, again, a, l1)) : On(~X, ~make, ~edit, ~propose, ~steps, _, b, l2, q, n)
      goes_all(~X, ~make, ~edit, ~propose, ~steps, again, i, c, r, held, asked, left, next, a, b, fuel, l0, l1, l2, q, n, k, ek,
        (%P.paged(~X, ~make, ~edit, ~propose, ~steps, c, held, asked, left, next, again, fuel, l0) : HasNext(~X, ~make, ~edit, ~propose, ~steps, _, q, n); h))

def new_of(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, rest: List<&2, S.Question>, -c: V.Compiled, -held: Held(X), +batch: List<&2, S.Question>, -next: Nat, -page: V.Page, -fuel: U32, -implied: Contract.ImpliedVerdict, -b: U32, -l2: Contract.Limits, -q: S.Question, -n: Sl.News,
  h: HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, batch, batch, 0n, False{}}, held}, b, l2), q, n)) ->
  Adds.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solved.held(X, V.Session.of(rest, c, batch, next, False{}, page, fuel), held), s => @d: F.Kept<X> -> @left: List<&2, S.Question> -> {F.Solver.end(~X, s) == Tuple{d, left} : F.Kept<X> & List<&2, S.Question>} -> HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Solver.start(~X, d, batch, implied), b, l2), q, n)):
  match rest:
    case Nil{}:
      d => left => e => (%Equal.cong(Fr.Ends(X), F.Kept<X>, x => Fr.Both.kept(X, x), Tuple{F.Kept{c, held}, batch}, Tuple{d, left}, e) : HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Solver.start(~X, _, batch, implied), b, l2), q, n); h)
    case Con{_, _}:
      d => left => e => (%Equal.cong(Fr.Ends(X), F.Kept<X>, x => Fr.Both.kept(X, x), Tuple{F.Kept{c, held}, batch}, Tuple{d, left}, e) : HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Solver.start(~X, _, batch, implied), b, l2), q, n); h)

# another session goes on
def adds_new(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, c: F.Kept<X>, +i: S.Instance, hr: Sp.Kept.Represents(X, c, i), +batch: List<&2, S.Question>, -implied: Contract.ImpliedVerdict, +a: U32, +b: U32, +fuel: U32, +l0: Contract.Limits, l1: Contract.Limits, +l2: Contract.Limits, +q: S.Question, +n: Sl.News, k: Sl.News.Counts(n), +ek: Fu.Sum(fuel, a, b),
  h: HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Solver.start(~X, c, batch, implied), fuel, l0), q, n)) ->
  Adds.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Solver.start(~X, c, batch, implied), a, l1), s => @d: F.Kept<X> -> @left: List<&2, S.Question> -> {F.Solver.end(~X, s) == Tuple{d, left} : F.Kept<X> & List<&2, S.Question>} -> HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Solver.start(~X, d, batch, implied), b, l2), q, n)):
  match c hr l1:
    case F.Kept{+c, held} +r Contract.Limits{+m, +w, +cs, +ks}:
      +l1 : Contract.Limits = Contract.Limits{m, w, cs, ks}
      +p = V.Compiled.work(c, a, batch, False{})
      %Equal.sym(P.Solved(X), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, batch, batch, 0n, False{}}, held}, a, l1), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, p, held, batch, False{}), batch, batch, 0n, False{}, l1), P.paged(~X, ~make, ~edit, ~propose, ~steps, c, held, batch, batch, 0n, False{}, a, l1)) : Adds.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), _, s => @d: F.Kept<X> -> @left: List<&2, S.Question> -> {F.Solver.end(~X, s) == Tuple{d, left} : F.Kept<X> & List<&2, S.Question>} -> HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Solver.start(~X, d, batch, implied), b, l2), q, n))
      %Equal.sym(F.Step<X>, P.Work(~X, ~make, ~edit, ~propose, ~steps, p, held, batch, False{}), F.Step{P.Paid.c(p), held, P.Paid.fuel(p), False{}}, none_work(~X, ~make, ~edit, ~propose, ~steps, p, held, batch)) : Adds.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), P.After(X, _, batch, batch, 0n, False{}, l1), s => @d: F.Kept<X> -> @left: List<&2, S.Question> -> {F.Solver.end(~X, s) == Tuple{d, left} : F.Kept<X> & List<&2, S.Question>} -> HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Solver.start(~X, d, batch, implied), b, l2), q, n))
      new_of(~X, ~make, ~edit, ~propose, ~steps, S.Questions.drop(U32.to_nat(m), batch), P.Seen(P.Paid.c(p), batch, l1), held, batch, Nat.add(0n, U32.to_nat(m)), P.The(P.Seen(P.Paid.c(p), batch, l1), batch, 0n, l1), P.Paid.fuel(p), implied, b, l2, q, n,
        first(~X, ~make, ~edit, ~propose, ~steps, i, c, r, held, batch, batch, 0n, a, b, fuel, l0, l1, l2, q, n, k, ek, (%P.paged(~X, ~make, ~edit, ~propose, ~steps, c, held, batch, batch, 0n, False{}, fuel, l0) : HasNext(~X, ~make, ~edit, ~propose, ~steps, _, q, n); h), False{}, batch, 0n))

# what a session has of a question, its page tells where it answers it
def tell_at(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +s: V.Compiled, +batch: List<&2, S.Question>, +next: Nat, +limits: Contract.Limits, +q: S.Question, +n: Sl.News, k: Sl.News.Counts(n), t: Y.Told(n, V.Say.of(s, q, True{})), +at: Nat, eq: P.At(batch, at, q), -v: Contract.Verdict, g: Sp.Gives<P.The(s, S.Questions.drop(next, batch), next, limits), at, v>) ->
  Y.News.On(~X, ~make, ~edit, ~propose, ~steps, P.The(s, S.Questions.drop(next, batch), next, limits), at, n):
  match g:
    case Sp.Gives{+y, +e, _}:
      Y.tell(~X, ~make, ~edit, ~propose, ~steps, n, P.The(s, S.Questions.drop(next, batch), next, limits), at, y, e,
        (%Fr.same_question(batch, s, P.Limits.room(limits), at, y, q, eq, Rw.of_page(P.Limits.m(limits), batch, next, at, s, P.Limits.room(limits), y, e)) : Y.Told(n, _);
         Fr.stays(n, k, V.Say.of(s, q, True{}), V.Say.of(s, q, P.Limits.room(limits)), Wt.same_say(s, q, True{}, P.Limits.room(limits)), t)))

def tells_of(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, rest: List<&2, S.Question>, +s: V.Compiled, -held: Held(X), +batch: List<&2, S.Question>, +next: Nat, -after: Nat, -again: Bool, +limits: Contract.Limits, -fuel: U32, +q: S.Question, +n: Sl.News, k: Sl.News.Counts(n)) ->
  Adds.Told(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, F.Solved.held(X, V.Session.of(rest, s, batch, after, again, P.The(s, S.Questions.drop(next, batch), next, limits), fuel), held), batch, q, n):
  match rest:
    case Nil{}:
      h => at => eq => v => g => tell_at(~X, ~make, ~edit, ~propose, ~steps, s, batch, next, limits, q, n, k, Fr.has_back(~X, ~make, ~edit, ~propose, ~steps, s, held, batch, batch, 0n, True{}, q, n, h), at, eq, v, g)
    case Con{x, more}:
      h => at => eq => v => g => tell_at(~X, ~make, ~edit, ~propose, ~steps, s, batch, next, limits, q, n, k, Fr.has_back(~X, ~make, ~edit, ~propose, ~steps, s, held, batch, Con{x, more}, after, again, q, n, h), at, eq, v, g)

def tells_after(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, x: F.Step<X>, +batch: List<&2, S.Question>, +next: Nat, +again: Bool, +limits: Contract.Limits, +q: S.Question, +n: Sl.News, k: Sl.News.Counts(n)) -> Adds.Told(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, P.After(X, x, batch, S.Questions.drop(next, batch), next, again, limits), batch, q, n):
  match x:
    case F.Step{+c, held, u, more}:
      +left = S.Questions.drop(next, batch)
      P.after(X, c, held, u, more, batch, left, next, again, limits, x => Adds.Told(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, x, batch, q, n),
        tells_of(~X, ~make, ~edit, ~propose, ~steps, S.Questions.drop(P.Limits.m(limits), left), P.Seen(c, left, limits), held, batch, next, Nat.add(next, P.Limits.m(limits)), again, limits, u, q, n, k))

def tells(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, s: F.Session<X>, -i: S.Instance, +batch: List<&2, S.Question>, -implied: Contract.ImpliedVerdict, hs: Sp.Session.Serves(X, s, i, batch, implied), +fuel: U32, +limits: Contract.Limits, +q: S.Question, +n: Sl.News, k: Sl.News.Counts(n)) -> Adds.Told(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, fuel, limits), batch, q, n):
  match s hs:
    case F.Session{V.Session{+c, +asked, +left, +next, +again}, held} Sp.Serves.Of{_, +eb, +el}:
      %Equal.sym(P.Solved(X), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, asked, left, next, again}, held}, fuel, limits), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, V.Compiled.work(c, fuel, asked, again), held, asked, again), asked, left, next, again, limits), P.paged(~X, ~make, ~edit, ~propose, ~steps, c, held, asked, left, next, again, fuel, limits)) :
        Adds.Told(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, _, batch, q, n)
      %Equal.sym(List<&2, S.Question>, left, S.Questions.drop(next, asked), el) : Adds.Told(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, V.Compiled.work(c, fuel, asked, again), held, asked, again), asked, _, next, again, limits), batch, q, n)
      %Equal.sym(List<&2, S.Question>, asked, batch, eb) : Adds.Told(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, V.Compiled.work(c, fuel, _, again), held, _, again), _, S.Questions.drop(next, _), next, again, limits), batch, q, n)
      tells_after(~X, ~make, ~edit, ~propose, ~steps, P.Work(~X, ~make, ~edit, ~propose, ~steps, V.Compiled.work(c, fuel, batch, again), held, batch, again), batch, next, again, limits, q, n, k)

# Law.Adds, whole
def law_adds(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32) -> Adds(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows):
  +i => +batch => implied => +q => +n => Tuple{
    +a => +b => +fuel => +ek => +l0 => +l1 => +l2 => Tuple{
      s => hs => k => h => adds_next(~X, ~make, ~edit, ~propose, ~steps, s, i, batch, implied, hs, a, b, fuel, l0, l1, l2, q, n, k, ek, h),
      c => r => k => h => adds_new(~X, ~make, ~edit, ~propose, ~steps, c, i, r, batch, implied, a, b, fuel, l0, l1, l2, q, n, k, ek, h)},
    s => hs => k => +fuel => +limits => tells(~X, ~make, ~edit, ~propose, ~steps, s, i, batch, implied, hs, fuel, limits, q, n, k)}
