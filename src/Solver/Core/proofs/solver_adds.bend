import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as Us
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Book/impl.bend as Bk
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
import ./solver_worked.bend as Wd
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
import ./solver_laws_st.bend as Lst
import ./conv_parts.bend as Cp
import ./top_nums.bend as Tn
import ../../../solver_contract/proofs/nums.bend as Nums

# Law.Adds: fuel in two parts leaves the news that the same fuel leaves at once
# =============================================================================
#
# The core that stays goes from the first part to the second one, so both parts ask it the same as one page with all
# the fuel. It is linear: a lemma that takes it once builds it again from its commands (./solver_laws_st.bend), and
# then uses that core as often as it needs.

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def Held(X: Type) -> Type:
  P.Held(X)

# The core that stays
# -------------------

def Book(+i: D.Instance) -> List<&2, Bk.Def>:
  Sp.Stay.book(i)

# the part of the book with the names ks, which the core that stays gets
def Part(+i: D.Instance, +ks: List<&2, List<&2, Word(8n)>>) -> List<&2, Bk.Def>:
  D.Defs.keep(Book(i), ks)

def Closed(+i: D.Instance, +ks: List<&2, List<&2, Word(8n)>>) -> Data:
  {Sl.Defs.within(Part(i, ks), ks) == True{} : Bool}

# the core that stays, as the commands that make it, over a closed part of the book
type Copy<-st: V.Stay, -i: D.Instance> is Data:
  Copy{ks: List<&2, List<&2, Word(8n)>>, closed: Closed(i, ks), cp: Lst.Copy<st, Part(i, ks)>, fits: Sp.Stay.Fits(i, st)}

def S0(+m: Maybe<&2, Lst.Cmds()>, +ks: List<&2, List<&2, Word(8n)>>, +i: D.Instance) -> V.Stay:
  Lst.Stay.from(m, Part(i, ks))

def ok_at(m: Maybe<&2, Lst.Cmds()>, +ks: List<&2, List<&2, Word(8n)>>, +i: D.Instance, +closed: Closed(i, ks), read: Lst.Reads(m, Part(i, ks)), fi: Sp.Stay.Fits(i, S0(m, ks, i))) -> Sp.Stay.Part<S0(m, ks, i), i>:
  Sp.Stay.Part{ks, closed, Lst.from_ok(m, Part(i, ks), read), fi}

def copy_of(st: V.Stay, +i: D.Instance, h: Sp.Stay.Part<st, i>) -> Copy<st, i>:
  match h:
    case Sp.Stay.Part{+ks, +closed, ok, f}:
      Copy{ks, closed, Lst.copy(st, Part(i, ks), ok), f}

def ok_of(-st: V.Stay, +i: D.Instance, cp: Copy<st, i>) -> Sp.Stay.Part<st, i>:
  match cp:
    case Copy{+ks, +closed, Lst.Copy{+m, +e, +read}, f0}:
      %Equal.sym(V.Stay, st, S0(m, ks, i), e) : Sp.Stay.Part<_, i>
      ok_at(m, ks, i, closed, read, (%e : Sp.Stay.Fits(i, _); f0))

def Fst(r: V.Worked & V.Stay) -> V.Worked:
  Pair.fst(V.Worked, V.Stay, r)

def Snd(r: V.Worked & V.Stay) -> V.Stay:
  Pair.snd(V.Worked, V.Stay, r)

# a work that is known in part is a pair
def pair_is(r: V.Worked & V.Stay, -w: V.Worked, e: {Fst(r) == w : V.Worked}) -> {r == (w, Snd(r)) : V.Worked & V.Stay}:
  match r:
    case (+a, b):
      %e : {(a, b) == (_, b) : V.Worked & V.Stay}
      {==}

def worked_is(w: V.Worked) -> {w == V.Worked{Br.Worked.n(w), G.Worked.t(w)} : V.Worked}:
  match w:
    case V.Worked{_, _}:
      {==}

def pair_of(r: V.Worked & V.Stay) -> {r == (V.Worked{Br.Worked.n(Fst(r)), G.Worked.t(Fst(r))}, Snd(r)) : V.Worked & V.Stay}:
  match r:
    case (V.Worked{_, _}, _):
      {==}

def fst_of(-r: V.Worked & V.Stay, -w: V.Worked, -s: V.Stay, e: {r == (w, s) : V.Worked & V.Stay}) -> {Fst(r) == w : V.Worked}:
  Equal.cong(V.Worked & V.Stay, V.Worked, z => Fst(z), r, (w, s), e)

def snd_of(-r: V.Worked & V.Stay, -w: V.Worked, -s: V.Stay, e: {r == (w, s) : V.Worked & V.Stay}) -> {s == Snd(r) : V.Stay}:
  Equal.sym(V.Stay, Snd(r), s, Equal.cong(V.Worked & V.Stay, V.Stay, z => Snd(z), r, (w, s), e))

# The world
# ---------

def Wld(+i: D.Instance, t: V.Tried) -> Data:
  Wd.World.Is(i, t)

def world_bare(t: V.Tried) -> {V.Tried.world(Ba.bare(t)) == V.Tried.world(t) : List<&2, Bk.Term>}:
  match t:
    case V.Tried{_, _, _, _, _, _, _}:
      {==}

def w_bare(+i: D.Instance, +t: V.Tried, +u: V.Tried, e: {Ba.bare(t) == Ba.bare(u) : V.Tried}, h: Wld(i, t)) -> Wld(i, u):
  Equal.trans(List<&2, Bk.Term>, V.Tried.world(u), V.Tried.world(t), Wd.Given(i),
    Equal.trans(List<&2, Bk.Term>, V.Tried.world(u), V.Tried.world(Ba.bare(u)), V.Tried.world(t), Equal.sym(List<&2, Bk.Term>, V.Tried.world(Ba.bare(u)), V.Tried.world(u), world_bare(u)),
      Equal.trans(List<&2, Bk.Term>, V.Tried.world(Ba.bare(u)), V.Tried.world(Ba.bare(t)), V.Tried.world(t), Equal.cong(V.Tried, List<&2, Bk.Term>, z => V.Tried.world(z), Ba.bare(u), Ba.bare(t), Equal.sym(V.Tried, Ba.bare(t), Ba.bare(u), e)), world_bare(t))),
    h)

def w_grows(+i: D.Instance, -t: V.Tried, -u: V.Tried, g: G.Grows<t, u>, h: Wld(i, t)) -> Wld(i, u):
  Wd.grows_world(t, u, i, g, h)

# The work of the core
# --------------------

def All(n: Nat, t: V.Tried, +i: D.Instance, over: Nm.Trie<Bool>, qs: List<&2, D.Question>, again: Bool, st: V.Stay) -> V.Worked & V.Stay:
  V.Work.all(n, t, i, Sp.Names.marked(i), over, qs, again, Co.Fits(i), st)

def Of(r: V.Worked & V.Stay, +i: D.Instance, over: Nm.Trie<Bool>, more: List<&2, V.Tried>, turns: List<&2, V.Turn>, fuel: U32) -> V.Paid & V.Stay:
  V.Paid.of(r, i, Sp.Names.marked(i), Co.Bad(i), Co.Whole(i), over, more, turns, fuel)

def went(n: Nat, +t: V.Tried, +i: D.Instance, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool, st: V.Stay, h: Sp.Tried.Ok(i, t), hs: Sp.Stay.Part<st, i>, ew: Wld(i, t)) ->
  Wd.Went<i, t, All(n, t, i, over, qs, again, st)>:
  Co.with_fits(st, i, hs, Wd.Went<i, t, All(n, t, i, over, qs, again, st)>, hs2 => sf => Wd.all(n, t, i, Sp.Names.marked(i), over, qs, again, Co.Fits(i), st, h, hs2, sf, {==}, ew))

def w_ok(-i: D.Instance, -t: V.Tried, -r: V.Worked & V.Stay, w: Wd.Went<i, t, r>) -> Wk.Worked.Ok(i, Fst(r)):
  match w:
    case Wd.Went{ok, _, _}:
      ok

def w_g(-i: D.Instance, -t: V.Tried, -r: V.Worked & V.Stay, w: Wd.Went<i, t, r>) -> G.Grows<t, G.Worked.t(Fst(r))>:
  match w:
    case Wd.Went{_, g, _}:
      g

def w_cp(+i: D.Instance, -t: V.Tried, r: V.Worked & V.Stay, w: Wd.Went<i, t, r>) -> Copy<Snd(r), i>:
  match w:
    case Wd.Went{_, _, s}:
      copy_of(Snd(r), i, s)

def went_ok(-i: D.Instance, -c: V.Compiled, -fuel: U32, -c2: V.Compiled, -fuel2: U32, w: Rw.Went<i, c, fuel, c2, fuel2>) -> Sp.Represents(c2, i):
  match w:
    case Rw.Went{r, _, _}:
      r

# what the work of a page is, from c that is of the instance
def went_of(+i: D.Instance, +c: V.Compiled, r: Sp.Represents(c, i), +fuel: U32, +qs: List<&2, D.Question>, +again: Bool, st: V.Stay, hs: Sp.Stay.Part<st, i>) -> Rw.Went<i, c, fuel, P.Paid.c(P.Ran(c, fuel, qs, again, st)), P.Paid.fuel(P.Ran(c, fuel, qs, again, st))>:
  Co.core_ok(i, c, r, fuel, qs, again, st, hs)(y => Rw.Went<i, c, fuel, P.Paid.c(Pair.fst(V.Paid, V.Stay, y)), P.Paid.fuel(Pair.fst(V.Paid, V.Stay, y))>, y => w => _ => w)

def stays_cp(+i: D.Instance, +c: V.Compiled, r: Sp.Represents(c, i), +fuel: U32, +qs: List<&2, D.Question>, +again: Bool, st: V.Stay, hs: Sp.Stay.Part<st, i>) -> Copy<P.Stays(c, fuel, qs, again, st), i>:
  Co.core_ok(i, c, r, fuel, qs, again, st, hs)(y => Copy<Pair.snd(V.Paid, V.Stay, y), i>, y => _ => hs2 => copy_of(Pair.snd(V.Paid, V.Stay, y), i, hs2))

# The news after a step
# ---------------------

def HasNext(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, x: P.Solved(X), q: D.Question, n: Sl.News) -> Type:
  Sl.Has.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, x, q, n)

# the next page of the session has the news
def On(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, x: P.Solved(X), b: U32, l2: Contract.Limits, q: D.Question, n: Sl.News) -> Type:
  Sl.Adds.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), x, next => HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, next, b, l2), q, n))

def told_of(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, rest: List<&2, D.Question>, +c: V.Compiled, -held: Held(X), +batch: List<&2, D.Question>, -next: Nat, -again: Bool, -page: V.Page, -fuel: U32, -st: V.Stay, +q: D.Question, +n: Sl.News,
  h: HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solved.held(X, V.Session.of(rest, c, batch, next, again, page, fuel), held, st), q, n)) -> Y.Told(n, V.Say.of(c, q, True{})):
  match rest:
    case Nil{}:
      Fr.has_back(~X, ~make, ~edit, ~propose, ~steps, c, held, batch, batch, 0n, True{}, st, q, n, h)
    case Con{x, more}:
      Fr.has_back(~X, ~make, ~edit, ~propose, ~steps, c, held, batch, Con{x, more}, next, again, st, q, n, h)

def told_after(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, -held: Held(X), -u: U32, -more: Bool, +batch: List<&2, D.Question>, +left: List<&2, D.Question>, -next: Nat, -again: Bool, limits: Contract.Limits, -st: V.Stay, +q: D.Question, +n: Sl.News,
  h: HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, F.Step{c, held, u, more}, batch, left, next, again, limits, st), q, n)) -> Y.Told(n, V.Say.of(P.Seen(c, left, limits), q, True{})):
  match limits:
    case Contract.Limits{+a, +b, +cs, +ks}:
      told_of(~X, ~make, ~edit, ~propose, ~steps, D.Questions.drop(U32.to_nat(a), left), P.Seen(c, left, Contract.Limits{a, b, cs, ks}), held, batch, Nat.add(next, U32.to_nat(a)), again, P.The(P.Seen(c, left, Contract.Limits{a, b, cs, ks}), left, next, Contract.Limits{a, b, cs, ks}), u, st, q, n, h)

# the session after a page
def session_at(-X: Type, rest: List<&2, D.Question>, +c: V.Compiled, held: P.Held(X), +batch: List<&2, D.Question>, +next: Nat, +again: Bool, -page: V.Page, -fuel: U32, st: V.Stay, -R: P.Solved(X) -> Type,
  go: @s: F.Session<X> -> @done: Bool -> Rw.Next(X, batch, c, s) -> R(Contract.Solved{page, s, fuel, done})) -> R(F.Solved.held(X, V.Session.of(rest, c, batch, next, again, page, fuel), held, st)):
  match rest:
    case Nil{}:
      go(F.Session{V.Session{c, batch, batch, 0n, True{}}, held, st}, True{}, {==})
    case Con{q, more}:
      go(F.Session{V.Session{c, batch, Con{q, more}, next, again}, held, st}, again, {==})

# what y tells the session after a step has, when its compiled instance says as much
def has_after(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +d: V.Compiled, held: Held(X), -u: U32, -more: Bool, +batch: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, +again: Bool, +limits: Contract.Limits, st: V.Stay, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n), +f: Al.Fit<i, d>, +y: V.Say,
  m: @room: Bool -> Y.More<y, V.Say.of(d, q, room)>, t: Y.Told(n, y)) -> HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, F.Step{d, held, u, more}, batch, left, next, again, limits, st), q, n):
  +s = P.Seen(d, left, limits)
  P.after(X, d, held, u, more, batch, left, next, again, limits, st, x => HasNext(~X, ~make, ~edit, ~propose, ~steps, x, q, n),
    session_at(X, D.Questions.drop(P.Limits.m(limits), left), s, held, batch, Nat.add(next, P.Limits.m(limits)), again, P.The(s, left, next, limits), u, st, x => HasNext(~X, ~make, ~edit, ~propose, ~steps, x, q, n),
      s2 => done => nx => Fr.has_told(~X, ~make, ~edit, ~propose, ~steps, s2, batch, s, nx, q, n, k, y,
        +room => Y.more_then(y, V.Say.of(d, q, room), V.Say.of(s, q, room), m(room), Al.fits_say(i, d, s, f, Al.fit_seen(i, d, P.Limits.m(limits), left, f), Al.near_back(s, d, Al.seen_near(d, P.Limits.m(limits), left)), q, room, room)), t)))

# steps to instances that differ in the looks only leave the same news
def alike_after(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +c: V.Compiled, +d: V.Compiled, held: Held(X), -u: U32, -v: U32, +batch: List<&2, D.Question>, +left: List<&2, D.Question>, -next: Nat, -again: Bool, +limits: Contract.Limits, -st: V.Stay, +left2: List<&2, D.Question>, +next2: Nat, +again2: Bool, +limits2: Contract.Limits, st2: V.Stay, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n),
  +f: Al.Fit<i, c>, +g: Al.Fit<i, d>, +nr: U.Near(c, d), h: HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, F.Step{c, held, u, False{}}, batch, left, next, again, limits, st), q, n)) -> HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, F.Step{d, held, v, False{}}, batch, left2, next2, again2, limits2, st2), q, n):
  +s = P.Seen(c, left, limits)
  has_after(~X, ~make, ~edit, ~propose, ~steps, i, d, held, v, False{}, batch, left2, next2, again2, limits2, st2, q, n, k, g, V.Say.of(s, q, True{}),
    +room => Al.fits_say(i, s, d, Al.fit_seen(i, c, P.Limits.m(limits), left, f), g, Al.near_then(s, c, d, Al.seen_near(c, P.Limits.m(limits), left), nr), q, True{}, room),
    told_after(~X, ~make, ~edit, ~propose, ~steps, c, held, u, False{}, batch, left, next, again, limits, st, q, n, h))

# Numbers
# -------

def paid_n(+n: Nat, +a: U32, +h: Is(Nat.is_le(n, U32.to_nat(a)))) -> {U32.to_nat(U32.min(U32.from_nat(n), a)) == n : Nat}:
  +e : {U32.to_nat(U32.from_nat(n)) == n : Nat} = Tn.nat_u(n, N.fits.le(32n, n, U32.to_nat(a), h, Fu.lit.fits(a)))
  Equal.trans(Nat, U32.to_nat(U32.min(U32.from_nat(n), a)), Nat.min(U32.to_nat(U32.from_nat(n)), U32.to_nat(a)), n, Cp.min_to(U32.from_nat(n), a),
    (%Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), n, e) : {Nat.min(_, U32.to_nat(a)) == n : Nat}; Cp.nmin_lt(n, U32.to_nat(a), h)))

def some_fuel(-p: Nat, +u: U32, e: {U32.to_nat(u) == 1n+p : Nat}) -> Is(U32.is_lt(0, u)):
  %Equal.sym(Bool, U32.is_lt(0, u), Nat.is_lt(0n, U32.to_nat(u)), H.lt_is(u)) : Is(_)
  %Equal.sym(Nat, U32.to_nat(u), 1n+p, e) : Is(Nat.is_lt(0n, _))
  {==}

# the search of a page, step by step
def all_run(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, m: Nat, +c: V.Compiled, -held: Held(X), +qs: List<&2, D.Question>, +u: U32, +e: {U32.to_nat(u) == m : Nat}) ->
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

# the core comes from s to an instance that is near c, and leaves the units g
type Comes<-i: D.Instance, -s: V.Compiled, -b: U32, -qs: List<&2, D.Question>, -again: Bool, -st: V.Stay, -c: V.Compiled, -g: U32> is Data:
  Comes{d: V.Compiled, e: {P.Ran(s, b, qs, again, st) == V.Paid{d, g} : V.Paid}, n: U.Near(c, d), f: Al.Fit<i, d>}

def comes_of(w: V.Worked & V.Stay, +i: D.Instance, -s: V.Compiled, +b: U32, -qs: List<&2, D.Question>, -again: Bool, -st: V.Stay, +over: Nm.Trie<Bool>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, -m: Nat, +t: V.Tried, +g: U32, +eg: {U32.to_nat(g) == m : Nat}, +hm: Is(Nat.is_le(m, U32.to_nat(b))),
  es: {P.Ran(s, b, qs, again, st) == Pair.fst(V.Paid, V.Stay, Of(w, i, over, more, turns, b)) : V.Paid}, +ew: {V.Worked{m, Ba.bare(t)} == Ba.Worked.bare(Fst(w)) : V.Worked}, ok: Wk.Worked.Ok(i, Fst(w))) -> Comes<i, s, b, qs, again, st, Al.Comp(i, over, t, more, turns), g>:
  match w:
    case (V.Worked{+m2, +u}, _):
      +em : {m == m2 : Nat} = Equal.cong(V.Worked, Nat, x => Br.Worked.n(x), V.Worked{m, Ba.bare(t)}, V.Worked{m2, Ba.bare(u)}, ew)
      +hb : Is(Nat.is_le(m2, U32.to_nat(b))) = (%em : Is(Nat.is_le(_, U32.to_nat(b))); hm)
      Comes{Al.Comp(i, over, u, more, turns),
        Equal.trans(V.Paid, P.Ran(s, b, qs, again, st), V.Paid{Al.Comp(i, over, u, more, turns), U32.min(U32.from_nat(m2), b)}, V.Paid{Al.Comp(i, over, u, more, turns), g}, es,
          Equal.cong(U32, V.Paid, x => V.Paid{Al.Comp(i, over, u, more, turns), x}, U32.min(U32.from_nat(m2), b), g,
            Tn.to_inj(U32.min(U32.from_nat(m2), b), g, Equal.trans(Nat, U32.to_nat(U32.min(U32.from_nat(m2), b)), m2, U32.to_nat(g), paid_n(m2, b, hb), Equal.trans(Nat, m2, m, U32.to_nat(g), Equal.sym(Nat, m, m2, em), Equal.sym(Nat, U32.to_nat(g), m, eg)))))),
        Equal.cong(V.Tried, V.Compiled, x => Al.Comp(i, over, x, more, turns), Ba.bare(t), Ba.bare(u), Equal.cong(V.Worked, V.Tried, x => G.Worked.t(x), V.Worked{m, Ba.bare(t)}, V.Worked{m2, Ba.bare(u)}, ew)),
        Al.Fit{over, u, more, turns, {==}, ok}}

def Compiled.over(c: V.Compiled) -> Nm.Trie<Bool>:
  match c:
    case V.Compiled{_, _, _, _, over, _, _, _}:
      over

def comes_at(+i: D.Instance, -s: V.Compiled, +b: U32, +qs: List<&2, D.Question>, +again: Bool, +m: Maybe<&2, Lst.Cmds()>, +pk: List<&2, List<&2, Word(8n)>>, +closed: Closed(i, pk), +read: Lst.Reads(m, Part(i, pk)), +fi: Sp.Stay.Fits(i, S0(m, pk, i)), +over: Nm.Trie<Bool>, +t1: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, -mm: Nat, +t: V.Tried, +g: U32, +eg: {U32.to_nat(g) == mm : Nat},
  fs: Al.Fit<i, s>, +ns: U.Near(Al.Comp(i, over, t1, more, turns), s), +w1: Wld(i, t1), +ey: {Fst(All(U32.to_nat(b), t1, i, over, qs, again, S0(m, pk, i))) == V.Worked{mm, t} : V.Worked}) -> Comes<i, s, b, qs, again, S0(m, pk, i), Al.Comp(i, over, t, more, turns), g>:
  match fs:
    case Al.Fit{+over2, +u, +more2, +turns2, +es, +uu}:
      +k = Al.Comp(i, over, t1, more, turns)
      +k2 = Al.Comp(i, over2, u, more2, turns2)
      +n2 : U.Near(k, k2) = (%es : U.Near(k, _); ns)
      +eo : {over == over2 : Nm.Trie<Bool>} = Equal.cong(V.Compiled, Nm.Trie<Bool>, x => Compiled.over(x), U.bare(k), U.bare(k2), n2)
      +em : {more == more2 : List<&2, V.Tried>} = Equal.cong(V.Compiled, List<&2, V.Tried>, x => Al.Compiled.more(x), U.bare(k), U.bare(k2), n2)
      +eu : {turns == turns2 : List<&2, V.Turn>} = Equal.cong(V.Compiled, List<&2, V.Turn>, x => Al.Compiled.turns(x), U.bare(k), U.bare(k2), n2)
      +et : {Ba.bare(t1) == Ba.bare(u) : V.Tried} = Equal.cong(V.Compiled, V.Tried, x => Al.Compiled.t(x), U.bare(k), U.bare(k2), n2)
      comes_of(All(U32.to_nat(b), u, i, over, qs, again, S0(m, pk, i)), i, s, b, qs, again, S0(m, pk, i), over, more, turns, mm, t, g, eg,
        (%Equal.cong(V.Worked, Nat, x => Br.Worked.n(x), Fst(All(U32.to_nat(b), t1, i, over, qs, again, S0(m, pk, i))), V.Worked{mm, t}, ey) : Is(Nat.is_le(_, U32.to_nat(b))); Br.all_least(U32.to_nat(b), t1, i, Sp.Names.marked(i), over, qs, again, Co.Fits(i), S0(m, pk, i))),
        (%Equal.sym(V.Compiled, s, k2, es) : {P.Ran(_, b, qs, again, S0(m, pk, i)) == Pair.fst(V.Paid, V.Stay, Of(All(U32.to_nat(b), u, i, over, qs, again, S0(m, pk, i)), i, over, more, turns, b)) : V.Paid};
         %eo : {P.Ran(Al.Comp(i, _, u, more2, turns2), b, qs, again, S0(m, pk, i)) == Pair.fst(V.Paid, V.Stay, Of(All(U32.to_nat(b), u, i, over, qs, again, S0(m, pk, i)), i, over, more, turns, b)) : V.Paid};
         %em : {P.Ran(Al.Comp(i, over, u, _, turns2), b, qs, again, S0(m, pk, i)) == Pair.fst(V.Paid, V.Stay, Of(All(U32.to_nat(b), u, i, over, qs, again, S0(m, pk, i)), i, over, more, turns, b)) : V.Paid};
         %eu : {P.Ran(Al.Comp(i, over, u, more, _), b, qs, again, S0(m, pk, i)) == Pair.fst(V.Paid, V.Stay, Of(All(U32.to_nat(b), u, i, over, qs, again, S0(m, pk, i)), i, over, more, turns, b)) : V.Paid};
         {==}),
        (%Equal.cong(V.Worked, V.Worked, x => Ba.Worked.bare(x), Fst(All(U32.to_nat(b), t1, i, over, qs, again, S0(m, pk, i))), V.Worked{mm, t}, ey) : {_ == Ba.Worked.bare(Fst(All(U32.to_nat(b), u, i, over, qs, again, S0(m, pk, i)))) : V.Worked};
         Ba.all_same(U32.to_nat(b), t1, u, i, Sp.Names.marked(i), over, qs, again, Co.Fits(i), S0(m, pk, i), et)),
        w_ok(i, u, All(U32.to_nat(b), u, i, over, qs, again, S0(m, pk, i)), went(U32.to_nat(b), u, i, over, qs, again, S0(m, pk, i), uu, ok_at(m, pk, i, closed, read, fi), w_bare(i, t1, u, et, w1))))

# the work from an instance that is near the one of t, with the core that stays st
def comes(+i: D.Instance, -s: V.Compiled, +b: U32, +qs: List<&2, D.Question>, +again: Bool, -st: V.Stay, cp: Copy<st, i>, +over: Nm.Trie<Bool>, +t1: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, -mm: Nat, +t: V.Tried, +g: U32, +eg: {U32.to_nat(g) == mm : Nat},
  fs: Al.Fit<i, s>, +ns: U.Near(Al.Comp(i, over, t1, more, turns), s), +w1: Wld(i, t1), +ey: {Fst(All(U32.to_nat(b), t1, i, over, qs, again, st)) == V.Worked{mm, t} : V.Worked}) -> Comes<i, s, b, qs, again, st, Al.Comp(i, over, t, more, turns), g>:
  match cp:
    case Copy{+pk, +closed, Lst.Copy{+m, +e, +read}, +f0}:
      +fi = {(%e : Sp.Stay.Fits(i, _); f0) : Sp.Stay.Fits(i, S0(m, pk, i))}
      %Equal.sym(V.Stay, st, S0(m, pk, i), e) : Comes<i, s, b, qs, again, _, Al.Comp(i, over, t, more, turns), g>
      comes_at(i, s, b, qs, again, m, pk, closed, read, fi, over, t1, more, turns, mm, t, g, eg, fs, ns, w1, (%e : {Fst(All(U32.to_nat(b), t1, i, over, qs, again, _)) == V.Worked{mm, t} : V.Worked}; ey))

# A session that has answered all
# -------------------------------

# whether the session has answered all, after a page that leaves the questions rest
def all_told(again: Bool, rest: List<&2, D.Question>) -> Bool:
  match again rest:
    case False{} Con{_, _}:
      False{}
    case _ _:
      True{}

def on_of(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, rest: List<&2, D.Question>, again: Bool, +c: V.Compiled, -held: Held(X), +batch: List<&2, D.Question>, +next: Nat, -page: V.Page, -fuel: U32, -st: V.Stay, -b: U32, -l2: Contract.Limits, -q: D.Question, -n: Sl.News,
  h: @+left2: List<&2, D.Question> -> @+next2: Nat -> HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, batch, left2, next2, all_told(again, rest)}, held, st}, b, l2), q, n)) ->
  On(~X, ~make, ~edit, ~propose, ~steps, F.Solved.held(X, V.Session.of(rest, c, batch, next, again, page, fuel), held, st), b, l2, q, n):
  match rest again:
    case Nil{} False{}:
      h(batch, 0n)
    case Nil{} True{}:
      h(batch, 0n)
    case Con{x, more} False{}:
      h(Con{x, more}, next)
    case Con{x, more} True{}:
      h(Con{x, more}, next)

def on_after(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, -held: Held(X), -u: U32, -more: Bool, +batch: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, +again: Bool, limits: Contract.Limits, -st: V.Stay, -b: U32, -l2: Contract.Limits, -q: D.Question, -n: Sl.News,
  h: @+left2: List<&2, D.Question> -> @+next2: Nat -> HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{P.Seen(c, left, limits), batch, left2, next2, all_told(again, D.Questions.drop(P.Limits.m(limits), left))}, held, st}, b, l2), q, n)) ->
  On(~X, ~make, ~edit, ~propose, ~steps, P.After(X, F.Step{c, held, u, more}, batch, left, next, again, limits, st), b, l2, q, n):
  match limits:
    case Contract.Limits{+m, +w, +cs, +ks}:
      +s = P.Seen(c, left, Contract.Limits{m, w, cs, ks})
      on_of(~X, ~make, ~edit, ~propose, ~steps, D.Questions.drop(U32.to_nat(m), left), again, s, held, batch, Nat.add(next, U32.to_nat(m)), P.The(s, left, next, Contract.Limits{m, w, cs, ks}), u, st, b, l2, q, n, h)

# the news that the first step leaves, the page after the second one leaves too. sx, sy: the cores that stay after them
def Goes(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, x: F.Step<X>, y: F.Step<X>, sx: V.Stay, sy: V.Stay, +batch: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, b: U32, l0: Contract.Limits, l1: Contract.Limits, l2: Contract.Limits, +q: D.Question, +n: Sl.News) -> Type:
  HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, x, batch, left, next, True{}, l0, sx), q, n) -> On(~X, ~make, ~edit, ~propose, ~steps, P.After(X, y, batch, left, next, True{}, l1, sy), b, l2, q, n)

# the next page, when the search goes on with the units g and the core that stays st
def goes_at(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, -x: F.Step<X>, +c2: V.Compiled, -held: Held(X), +batch: List<&2, D.Question>, +left: List<&2, D.Question>, -next: Nat, +b: U32, +g: U32, +l0: Contract.Limits, +l2: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n), +f: Al.Fit<i, c2>, +s: V.Compiled, -sx: V.Stay, +m: Maybe<&2, Lst.Cmds()>, +pk: List<&2, List<&2, Word(8n)>>,
  w: Comes<i, s, b, batch, True{}, S0(m, pk, i), c2, g>, tail: Tw.Tail(~X, ~make, ~edit, ~propose, ~steps, batch, g, x, c2, held), h: HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, x, batch, left, next, True{}, l0, sx), q, n), +left2: List<&2, D.Question>, +next2: Nat) ->
  HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s, batch, left2, next2, True{}}, held, S0(m, pk, i)}, b, l2), q, n):
  match w:
    case Comes{+d, e, +nr, +fd}:
      %Equal.sym(P.Solved(X), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s, batch, left2, next2, True{}}, held, S0(m, pk, i)}, b, l2), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(s, b, batch, True{}, S0(m, pk, i)), held, batch, True{}), batch, left2, next2, True{}, l2, P.Stays(s, b, batch, True{}, S0(m, pk, i))), P.paged(~X, ~make, ~edit, ~propose, ~steps, s, held, batch, left2, next2, True{}, b, l2, S0(m, pk, i))) : HasNext(~X, ~make, ~edit, ~propose, ~steps, _, q, n)
      %Equal.sym(V.Paid, P.Ran(s, b, batch, True{}, S0(m, pk, i)), V.Paid{d, g}, e) : HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, _, held, batch, True{}), batch, left2, next2, True{}, l2, P.Stays(s, b, batch, True{}, S0(m, pk, i))), q, n)
      %Equal.sym(F.Step<X>, F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, True{}, U32.to_nat(g), d, held, batch, g), H.Run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(g), d, held, batch, g), all_run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(g), d, held, batch, g, {==})) : HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, _, batch, left2, next2, True{}, l2, P.Stays(s, b, batch, True{}, S0(m, pk, i))), q, n)
      (tail(U32.to_nat(g), K.le.refl(U32.to_nat(g)), d, nr, x => y => (HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, x, batch, left, next, True{}, l0, sx), q, n) -> HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, y, batch, left2, next2, True{}, l2, P.Stays(s, b, batch, True{}, S0(m, pk, i))), q, n)),
        +c3 => +d3 => held3 => kc => kd => nr2 => u => v => h2 => alike_after(~X, ~make, ~edit, ~propose, ~steps, i, c3, d3, held3, u, v, batch, left, next, True{}, l0, sx, left2, next2, True{}, l2, P.Stays(s, b, batch, True{}, S0(m, pk, i)), q, n, k, Al.fit_kin(i, c2, c3, f, kc), Al.fit_kin(i, d, d3, fd, kd), nr2, h2)))(h)

def goes_on(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, -x: F.Step<X>, +c2: V.Compiled, -held: Held(X), +batch: List<&2, D.Question>, +left: List<&2, D.Question>, -next: Nat, +b: U32, +g: U32, +l0: Contract.Limits, +l2: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n), +f: Al.Fit<i, c2>, +s: V.Compiled, -sx: V.Stay, -st: V.Stay, cp: Copy<st, i>,
  w: Comes<i, s, b, batch, True{}, st, c2, g>, tail: Tw.Tail(~X, ~make, ~edit, ~propose, ~steps, batch, g, x, c2, held), h: HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, x, batch, left, next, True{}, l0, sx), q, n), +left2: List<&2, D.Question>, +next2: Nat) ->
  HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s, batch, left2, next2, True{}}, held, st}, b, l2), q, n):
  match cp:
    case Copy{+pk, +closed, Lst.Copy{+m, +e, +read}, +f0}:
      +fi = {(%e : Sp.Stay.Fits(i, _); f0) : Sp.Stay.Fits(i, S0(m, pk, i))}
      %Equal.sym(V.Stay, st, S0(m, pk, i), e) : HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s, batch, left2, next2, True{}}, held, _}, b, l2), q, n)
      goes_at(~X, ~make, ~edit, ~propose, ~steps, i, x, c2, held, batch, left, next, b, g, l0, l2, q, n, k, f, s, sx, m, pk, (%e : Comes<i, s, b, batch, True{}, _, c2, g>; w), tail, h, left2, next2)

# the core has nothing more to do at t, and the search is the same but for what it keeps
def comes_idle(+i: D.Instance, -s: V.Compiled, +b: U32, +qs: List<&2, D.Question>, -st: V.Stay, cp: Copy<st, i>, +over: Nm.Trie<Bool>, +t: V.Tried, -more: List<&2, V.Tried>, -turns: List<&2, V.Turn>, +c: V.Compiled, +kc: U.Kin(Al.Comp(i, over, t, more, turns), c), x: Al.Put<c>,
  fs: Al.Fit<i, s>, ns: U.Near(c, s), +w1: Wld(i, t), et: {Fst(All(U32.to_nat(b), t, i, over, qs, True{}, st)) == V.Worked{U32.to_nat(b), t} : V.Worked}) -> Comes<i, s, b, qs, True{}, st, c, b>:
  match x:
    case Al.Put{+more2, +turns2, e2}:
      +e : {c == Al.Comp(i, over, t, more2, turns2) : V.Compiled} = Equal.trans(V.Compiled, c, Al.put(U.core(c), more2, turns2), Al.Comp(i, over, t, more2, turns2), Equal.sym(V.Compiled, Al.put(U.core(c), more2, turns2), c, e2),
        Equal.cong(V.Compiled, V.Compiled, x => Al.put(x, more2, turns2), U.core(c), U.core(Al.Comp(i, over, t, more, turns)), Equal.sym(V.Compiled, U.core(Al.Comp(i, over, t, more, turns)), U.core(c), kc)))
      %Equal.sym(V.Compiled, c, Al.Comp(i, over, t, more2, turns2), e) : Comes<i, s, b, qs, True{}, st, _, b>
      comes(i, s, b, qs, True{}, st, cp, over, t, more2, turns2, U32.to_nat(b), t, b, {==}, fs, (%e : U.Near(_, s); ns), w1, et)

def zero_le(m: Nat) -> Is(Nat.is_le(0n, m)):
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def all_zero(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, -c: V.Compiled, -held: Held(X), -qs: List<&2, D.Question>, -u: U32, e: {U32.to_nat(u) == 0n : Nat}) -> {F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, True{}, U32.to_nat(u), c, held, qs, u) == F.Step{c, held, u, False{}} : F.Step<X>}:
  %Equal.sym(Nat, U32.to_nat(u), 0n, e) : {F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, True{}, _, c, held, qs, u) == F.Step{c, held, u, False{}} : F.Step<X>}
  {==}

# the session goes on after it has answered all: the first part stops at a cut of the work with all the fuel
def whole_cut(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +t: V.Tried, +i: D.Instance, +over: Nm.Trie<Bool>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, held: Held(X), +batch: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, +a: U32, +b: U32, +fuel: U32, +l0: Contract.Limits, +l1: Contract.Limits, +l2: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n), +ek: Fu.Sum(fuel, a, b), +m: Maybe<&2, Lst.Cmds()>, +pk: List<&2, List<&2, Word(8n)>>, +closed: Closed(i, pk), +read: Lst.Reads(m, Part(i, pk)), +fi: Sp.Stay.Fits(i, S0(m, pk, i)), +tt: Sp.Tried.Ok(i, t), +ew: Wld(i, t),
  cut: Br.Cut<i, Sp.Names.marked(i), over, batch, True{}, Co.Fits(i), U32.to_nat(b), All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)), All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i))>) ->
  Goes(~X, ~make, ~edit, ~propose, ~steps, P.Work(~X, ~make, ~edit, ~propose, ~steps, Pair.fst(V.Paid, V.Stay, Of(All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i)), i, over, more, turns, fuel)), held, batch, True{}), P.Work(~X, ~make, ~edit, ~propose, ~steps, Pair.fst(V.Paid, V.Stay, Of(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)), i, over, more, turns, a)), held, batch, True{}), Pair.snd(V.Paid, V.Stay, Of(All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i)), i, over, more, turns, fuel)), Pair.snd(V.Paid, V.Stay, Of(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)), i, over, more, turns, a)), batch, left, next, b, l0, l1, l2, q, n):
  match cut:
    case Br.Cut.idle{+nn, +t1, s, +ex, +ey, +et}:
      +c = Al.Comp(i, over, t1, more, turns)
      +f = U32.min(U32.from_nat(nn), a)
      +u = U32.min(U32.from_nat(Nat.add(nn, U32.to_nat(b))), fuel)
      +fx = fst_of(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)), V.Worked{nn, t1}, s, ex)
      +es = snd_of(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)), V.Worked{nn, t1}, s, ex)
      +ex2 = pair_is(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)), V.Worked{nn, t1}, fx)
      +ey2 = pair_is(All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i)), V.Worked{Nat.add(nn, U32.to_nat(b)), t1}, ey)
      +et2 : {Fst(All(U32.to_nat(b), t1, i, over, batch, True{}, Snd(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i))))) == V.Worked{U32.to_nat(b), t1} : V.Worked} = (%es : {Fst(V.Work.all(U32.to_nat(b), t1, i, Sp.Names.marked(i), over, batch, True{}, Co.Fits(i), _)) == V.Worked{U32.to_nat(b), t1} : V.Worked}; et)
      +ox : Sp.Tried.Ok(i, t1) = (%fx : Wk.Worked.Ok(i, _); w_ok(i, t, All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)), went(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i), tt, ok_at(m, pk, i, closed, read, fi), ew)))
      +hx : Is(Nat.is_le(nn, U32.to_nat(a))) = (%fx : Is(Nat.is_le(Br.Worked.n(_), U32.to_nat(a))); Br.all_least(U32.to_nat(a), t, i, Sp.Names.marked(i), over, batch, True{}, Co.Fits(i), S0(m, pk, i)))
      +hy : Is(Nat.is_le(Nat.add(nn, U32.to_nat(b)), U32.to_nat(fuel))) = (%ey : Is(Nat.is_le(Br.Worked.n(_), U32.to_nat(fuel))); Br.all_least(U32.to_nat(fuel), t, i, Sp.Names.marked(i), over, batch, True{}, Co.Fits(i), S0(m, pk, i)))
      +w1 : Wld(i, t1) = w_grows(i, t, t1, (%fx : G.Grows<t, G.Worked.t(_)>; w_g(i, t, All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)), went(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i), tt, ok_at(m, pk, i, closed, read, fi), ew))), ew)
      +cpx = w_cp(i, t, All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)), went(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i), tt, ok_at(m, pk, i, closed, read, fi), ew))
      +ef : {U32.to_nat(f) == nn : Nat} = paid_n(nn, a, hx)
      +eu : {U32.to_nat(u) == Nat.add(nn, U32.to_nat(b)) : Nat} = paid_n(Nat.add(nn, U32.to_nat(b)), fuel, hy)
      %Equal.sym(V.Worked & V.Stay, All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i)), (V.Worked{Nat.add(nn, U32.to_nat(b)), t1}, Snd(All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i)))), ey2) : Goes(~X, ~make, ~edit, ~propose, ~steps, P.Work(~X, ~make, ~edit, ~propose, ~steps, Pair.fst(V.Paid, V.Stay, Of(_, i, over, more, turns, fuel)), held, batch, True{}), P.Work(~X, ~make, ~edit, ~propose, ~steps, Pair.fst(V.Paid, V.Stay, Of(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)), i, over, more, turns, a)), held, batch, True{}), Pair.snd(V.Paid, V.Stay, Of(_, i, over, more, turns, fuel)), Pair.snd(V.Paid, V.Stay, Of(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)), i, over, more, turns, a)), batch, left, next, b, l0, l1, l2, q, n)
      %Equal.sym(V.Worked & V.Stay, All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)), (V.Worked{nn, t1}, Snd(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)))), ex2) : Goes(~X, ~make, ~edit, ~propose, ~steps, P.Work(~X, ~make, ~edit, ~propose, ~steps, Pair.fst(V.Paid, V.Stay, Of((V.Worked{Nat.add(nn, U32.to_nat(b)), t1}, Snd(All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i)))), i, over, more, turns, fuel)), held, batch, True{}), P.Work(~X, ~make, ~edit, ~propose, ~steps, Pair.fst(V.Paid, V.Stay, Of(_, i, over, more, turns, a)), held, batch, True{}), Pair.snd(V.Paid, V.Stay, Of((V.Worked{Nat.add(nn, U32.to_nat(b)), t1}, Snd(All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i)))), i, over, more, turns, fuel)), Pair.snd(V.Paid, V.Stay, Of(_, i, over, more, turns, a)), batch, left, next, b, l0, l1, l2, q, n)
      %Equal.sym(F.Step<X>, F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, True{}, U32.to_nat(u), c, held, batch, u), H.Run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(u), c, held, batch, u), all_run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(u), c, held, batch, u, {==})) : Goes(~X, ~make, ~edit, ~propose, ~steps, _, F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, True{}, U32.to_nat(f), c, held, batch, f), Snd(All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i))), Snd(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i))), batch, left, next, b, l0, l1, l2, q, n)
      %Equal.sym(F.Step<X>, F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, True{}, U32.to_nat(f), c, held, batch, f), H.Run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(f), c, held, batch, f), all_run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(f), c, held, batch, f, {==})) : Goes(~X, ~make, ~edit, ~propose, ~steps, H.Run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(u), c, held, batch, u), _, Snd(All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i))), Snd(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i))), batch, left, next, b, l0, l1, l2, q, n)
      Tw.master(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(f), U32.to_nat(u), U32.is_lt(0, f), c, held, batch, f, b, u,
        (%Equal.sym(Nat, U32.to_nat(f), nn, ef) : {U32.to_nat(u) == Nat.add(_, U32.to_nat(b)) : Nat}; eu), {==}, K.le.refl(U32.to_nat(f)), K.le.refl(U32.to_nat(u)),
        x => y => Goes(~X, ~make, ~edit, ~propose, ~steps, x, y, Snd(All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i))), Snd(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i))), batch, left, next, b, l0, l1, l2, q, n),
        +c2 => held2 => v => x => +kc => tail => h => on_after(~X, ~make, ~edit, ~propose, ~steps, c2, held2, v, False{}, batch, left, next, True{}, l1, Snd(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i))), b, l2, q, n, +left2 => +next2 =>
          (+f2 : Al.Fit<i, c2> = Al.fit_kin(i, c, c2, Al.Fit{over, t1, more, turns, {==}, ox}, kc);
           goes_on(~X, ~make, ~edit, ~propose, ~steps, i, x, c2, held2, batch, left, next, b, b, l0, l2, q, n, k, f2, P.Seen(c2, left, l1), Snd(All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i))), Snd(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i))), cpx,
             comes_idle(i, P.Seen(c2, left, l1), b, batch, Snd(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i))), cpx, over, t1, more, turns, c2, kc, Al.put_of(c2), Al.fit_seen(i, c2, P.Limits.m(l1), left, f2), Al.near_back(P.Seen(c2, left, l1), c2, Al.seen_near(c2, P.Limits.m(l1), left)), w1, et2), tail, h, left2, next2))))
    case Br.Cut.wait{+t1, s, +ex, +ey}:
      +ny = Br.Worked.n(Fst(All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i))))
      +ty = G.Worked.t(Fst(All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i))))
      +c = Al.Comp(i, over, t1, more, turns)
      +d = Al.Comp(i, over, ty, more, turns)
      +f = U32.min(U32.from_nat(0n), a)
      +u = U32.min(U32.from_nat(ny), fuel)
      +fx = fst_of(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)), V.Worked{0n, t1}, s, ex)
      +es = snd_of(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)), V.Worked{0n, t1}, s, ex)
      +ex2 = pair_is(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)), V.Worked{0n, t1}, fx)
      +ey2 = pair_of(All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i)))
      +ey4 : {Fst(All(U32.to_nat(b), t1, i, over, batch, True{}, Snd(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i))))) == V.Worked{ny, ty} : V.Worked} =
        Equal.trans(V.Worked, Fst(All(U32.to_nat(b), t1, i, over, batch, True{}, Snd(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i))))), Fst(All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i))), V.Worked{ny, ty}, (%es : {Fst(V.Work.all(U32.to_nat(b), t1, i, Sp.Names.marked(i), over, batch, True{}, Co.Fits(i), _)) == Fst(All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i))) : V.Worked}; ey), worked_is(Fst(All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i)))))
      +ox : Sp.Tried.Ok(i, t1) = (%fx : Wk.Worked.Ok(i, _); w_ok(i, t, All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)), went(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i), tt, ok_at(m, pk, i, closed, read, fi), ew)))
      +oy : Sp.Tried.Ok(i, ty) = (%worked_is(Fst(All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i)))) : Wk.Worked.Ok(i, _); w_ok(i, t, All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i)), went(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i), tt, ok_at(m, pk, i, closed, read, fi), ew)))
      +hy : Is(Nat.is_le(ny, U32.to_nat(fuel))) = Br.all_least(U32.to_nat(fuel), t, i, Sp.Names.marked(i), over, batch, True{}, Co.Fits(i), S0(m, pk, i))
      +w1 : Wld(i, t1) = w_grows(i, t, t1, (%fx : G.Grows<t, G.Worked.t(_)>; w_g(i, t, All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)), went(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i), tt, ok_at(m, pk, i, closed, read, fi), ew))), ew)
      +cpx = w_cp(i, t, All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)), went(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i), tt, ok_at(m, pk, i, closed, read, fi), ew))
      %Equal.sym(V.Worked & V.Stay, All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i)), (V.Worked{ny, ty}, Snd(All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i)))), ey2) : Goes(~X, ~make, ~edit, ~propose, ~steps, P.Work(~X, ~make, ~edit, ~propose, ~steps, Pair.fst(V.Paid, V.Stay, Of(_, i, over, more, turns, fuel)), held, batch, True{}), P.Work(~X, ~make, ~edit, ~propose, ~steps, Pair.fst(V.Paid, V.Stay, Of(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)), i, over, more, turns, a)), held, batch, True{}), Pair.snd(V.Paid, V.Stay, Of(_, i, over, more, turns, fuel)), Pair.snd(V.Paid, V.Stay, Of(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)), i, over, more, turns, a)), batch, left, next, b, l0, l1, l2, q, n)
      %Equal.sym(V.Worked & V.Stay, All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)), (V.Worked{0n, t1}, Snd(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)))), ex2) : Goes(~X, ~make, ~edit, ~propose, ~steps, P.Work(~X, ~make, ~edit, ~propose, ~steps, Pair.fst(V.Paid, V.Stay, Of((V.Worked{ny, ty}, Snd(All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i)))), i, over, more, turns, fuel)), held, batch, True{}), P.Work(~X, ~make, ~edit, ~propose, ~steps, Pair.fst(V.Paid, V.Stay, Of(_, i, over, more, turns, a)), held, batch, True{}), Pair.snd(V.Paid, V.Stay, Of((V.Worked{ny, ty}, Snd(All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i)))), i, over, more, turns, fuel)), Pair.snd(V.Paid, V.Stay, Of(_, i, over, more, turns, a)), batch, left, next, b, l0, l1, l2, q, n)
      %Equal.sym(F.Step<X>, F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, True{}, U32.to_nat(u), d, held, batch, u), H.Run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(u), d, held, batch, u), all_run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(u), d, held, batch, u, {==})) : Goes(~X, ~make, ~edit, ~propose, ~steps, _, F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, True{}, U32.to_nat(f), c, held, batch, f), Snd(All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i))), Snd(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i))), batch, left, next, b, l0, l1, l2, q, n)
      %Equal.sym(F.Step<X>, F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, True{}, U32.to_nat(f), c, held, batch, f), F.Step{c, held, f, False{}}, all_zero(~X, ~make, ~edit, ~propose, ~steps, c, held, batch, f, paid_n(0n, a, zero_le(U32.to_nat(a))))) : Goes(~X, ~make, ~edit, ~propose, ~steps, H.Run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(u), d, held, batch, u), _, Snd(All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i))), Snd(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i))), batch, left, next, b, l0, l1, l2, q, n)
      h => on_after(~X, ~make, ~edit, ~propose, ~steps, c, held, f, False{}, batch, left, next, True{}, l1, Snd(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i))), b, l2, q, n, +left2 => +next2 => goes_on(~X, ~make, ~edit, ~propose, ~steps, i, H.Run(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(u), d, held, batch, u), d, held, batch, left, next, b, u, l0, l2, q, n, k, Al.Fit{over, ty, more, turns, {==}, oy}, P.Seen(c, left, l1), Snd(All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i))), Snd(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i))), cpx,
        comes(i, P.Seen(c, left, l1), b, batch, True{}, Snd(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i))), cpx, over, t1, more, turns, ny, ty, u, paid_n(ny, fuel, hy), Al.fit_seen(i, c, P.Limits.m(l1), left, Al.Fit{over, t1, more, turns, {==}, ox}), Al.near_back(P.Seen(c, left, l1), c, Al.seen_near(c, P.Limits.m(l1), left)), w1, ey4),
        Tw.tail_all(~X, ~make, ~edit, ~propose, ~steps, U32.to_nat(u), batch, u, d, held, K.le.refl(U32.to_nat(u))), h, left2, next2))

def whole(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +t: V.Tried, +i: D.Instance, +over: Nm.Trie<Bool>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, held: Held(X), +batch: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, +a: U32, +b: U32, +fuel: U32, +l0: Contract.Limits, +l1: Contract.Limits, +l2: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n), +ek: Fu.Sum(fuel, a, b), +m: Maybe<&2, Lst.Cmds()>, +pk: List<&2, List<&2, Word(8n)>>, +closed: Closed(i, pk), +read: Lst.Reads(m, Part(i, pk)), +fi: Sp.Stay.Fits(i, S0(m, pk, i)), +tt: Sp.Tried.Ok(i, t), +ew: Wld(i, t)) ->
  Goes(~X, ~make, ~edit, ~propose, ~steps, P.Work(~X, ~make, ~edit, ~propose, ~steps, Pair.fst(V.Paid, V.Stay, Of(All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i)), i, over, more, turns, fuel)), held, batch, True{}), P.Work(~X, ~make, ~edit, ~propose, ~steps, Pair.fst(V.Paid, V.Stay, Of(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)), i, over, more, turns, a)), held, batch, True{}), Pair.snd(V.Paid, V.Stay, Of(All(U32.to_nat(fuel), t, i, over, batch, True{}, S0(m, pk, i)), i, over, more, turns, fuel)), Pair.snd(V.Paid, V.Stay, Of(All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)), i, over, more, turns, a)), batch, left, next, b, l0, l1, l2, q, n):
  whole_cut(~X, ~make, ~edit, ~propose, ~steps, t, i, over, more, turns, held, batch, left, next, a, b, fuel, l0, l1, l2, q, n, k, ek, m, pk, closed, read, fi, tt, ew,
    (%Equal.sym(Nat, U32.to_nat(fuel), Nat.add(U32.to_nat(a), U32.to_nat(b)), ek) : Br.Cut<i, Sp.Names.marked(i), over, batch, True{}, Co.Fits(i), U32.to_nat(b), All(U32.to_nat(a), t, i, over, batch, True{}, S0(m, pk, i)), V.Work.all(_, t, i, Sp.Names.marked(i), over, batch, True{}, Co.Fits(i), S0(m, pk, i))>;
     Br.all_cut(U32.to_nat(a), U32.to_nat(b), t, i, Sp.Names.marked(i), over, batch, True{}, Co.Fits(i), S0(m, pk, i))))

# a session that has answered all goes on
def later(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, c: V.Compiled, r: Sp.Represents(c, i), held: Held(X), +batch: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, +a: U32, +b: U32, +fuel: U32, +l0: Contract.Limits, +l1: Contract.Limits, +l2: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n), +ek: Fu.Sum(fuel, a, b), +m: Maybe<&2, Lst.Cmds()>, +pk: List<&2, List<&2, Word(8n)>>, +closed: Closed(i, pk), +read: Lst.Reads(m, Part(i, pk)), +fi: Sp.Stay.Fits(i, S0(m, pk, i))) ->
  Goes(~X, ~make, ~edit, ~propose, ~steps, P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(c, fuel, batch, True{}, S0(m, pk, i)), held, batch, True{}), P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(c, a, batch, True{}, S0(m, pk, i)), held, batch, True{}), P.Stays(c, fuel, batch, True{}, S0(m, pk, i)), P.Stays(c, a, batch, True{}, S0(m, pk, i)), batch, left, next, b, l0, l1, l2, q, n):
  match c r:
    case V.Compiled{+j, +names, +bad, +wh, +over, +t, +more, +turns} Sp.Compiled.Of{+ei, +en, +eb, +eg, +ew, +eo, +tt, +ts, +us}:
      %Equal.sym(D.Instance, j, i, ei) : Goes(~X, ~make, ~edit, ~propose, ~steps, P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(V.Compiled{_, names, bad, wh, over, t, more, turns}, fuel, batch, True{}, S0(m, pk, i)), held, batch, True{}), P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(V.Compiled{_, names, bad, wh, over, t, more, turns}, a, batch, True{}, S0(m, pk, i)), held, batch, True{}), P.Stays(V.Compiled{_, names, bad, wh, over, t, more, turns}, fuel, batch, True{}, S0(m, pk, i)), P.Stays(V.Compiled{_, names, bad, wh, over, t, more, turns}, a, batch, True{}, S0(m, pk, i)), batch, left, next, b, l0, l1, l2, q, n)
      %Equal.sym(List<&2, Sl.Hint>, bad, V.Hints.bad(Sl.Instance.book(i), names), eb) : Goes(~X, ~make, ~edit, ~propose, ~steps, P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(V.Compiled{i, names, _, wh, over, t, more, turns}, fuel, batch, True{}, S0(m, pk, i)), held, batch, True{}), P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(V.Compiled{i, names, _, wh, over, t, more, turns}, a, batch, True{}, S0(m, pk, i)), held, batch, True{}), P.Stays(V.Compiled{i, names, _, wh, over, t, more, turns}, fuel, batch, True{}, S0(m, pk, i)), P.Stays(V.Compiled{i, names, _, wh, over, t, more, turns}, a, batch, True{}, S0(m, pk, i)), batch, left, next, b, l0, l1, l2, q, n)
      %Equal.sym(Bool, wh, V.Names.marked(Sl.Instance.open(i), names), ew) : Goes(~X, ~make, ~edit, ~propose, ~steps, P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(V.Compiled{i, names, V.Hints.bad(Sl.Instance.book(i), names), _, over, t, more, turns}, fuel, batch, True{}, S0(m, pk, i)), held, batch, True{}), P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(V.Compiled{i, names, V.Hints.bad(Sl.Instance.book(i), names), _, over, t, more, turns}, a, batch, True{}, S0(m, pk, i)), held, batch, True{}), P.Stays(V.Compiled{i, names, V.Hints.bad(Sl.Instance.book(i), names), _, over, t, more, turns}, fuel, batch, True{}, S0(m, pk, i)), P.Stays(V.Compiled{i, names, V.Hints.bad(Sl.Instance.book(i), names), _, over, t, more, turns}, a, batch, True{}, S0(m, pk, i)), batch, left, next, b, l0, l1, l2, q, n)
      %Equal.sym(Nm.Trie<Bool>, names, Sp.Names.marked(i), en) : Goes(~X, ~make, ~edit, ~propose, ~steps, P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(V.Compiled{i, _, V.Hints.bad(Sl.Instance.book(i), _), V.Names.marked(Sl.Instance.open(i), _), over, t, more, turns}, fuel, batch, True{}, S0(m, pk, i)), held, batch, True{}), P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(V.Compiled{i, _, V.Hints.bad(Sl.Instance.book(i), _), V.Names.marked(Sl.Instance.open(i), _), over, t, more, turns}, a, batch, True{}, S0(m, pk, i)), held, batch, True{}), P.Stays(V.Compiled{i, _, V.Hints.bad(Sl.Instance.book(i), _), V.Names.marked(Sl.Instance.open(i), _), over, t, more, turns}, fuel, batch, True{}, S0(m, pk, i)), P.Stays(V.Compiled{i, _, V.Hints.bad(Sl.Instance.book(i), _), V.Names.marked(Sl.Instance.open(i), _), over, t, more, turns}, a, batch, True{}, S0(m, pk, i)), batch, left, next, b, l0, l1, l2, q, n)
      whole(~X, ~make, ~edit, ~propose, ~steps, t, i, over, more, turns, held, batch, left, next, a, b, fuel, l0, l1, l2, q, n, k, ek, m, pk, closed, read, fi, tt, eg)

# A session before its first full answer: only the core works
# -----------------------------------------------------------

def cut_same(-i: D.Instance, -names: Nm.Trie<Bool>, -over: Nm.Trie<Bool>, -qs: List<&2, D.Question>, -again: Bool, -fits: Unit -> Bool, -b: Nat, -x: V.Worked & V.Stay, -y: V.Worked & V.Stay, z: Br.Cut<i, names, over, qs, again, fits, b, x, y>) ->
  {G.Worked.t(Fst(V.Work.all(b, G.Worked.t(Fst(x)), i, names, over, qs, again, fits, Snd(x)))) == G.Worked.t(Fst(y)) : V.Tried}:
  match z:
    case Br.Cut.idle{+n, +t, s, +ex, +ey, +et}:
      %Equal.sym(V.Worked & V.Stay, x, (V.Worked{n, t}, s), ex) : {G.Worked.t(Fst(V.Work.all(b, G.Worked.t(Fst(_)), i, names, over, qs, again, fits, Snd(_)))) == G.Worked.t(Fst(y)) : V.Tried}
      Equal.trans(V.Tried, G.Worked.t(Fst(V.Work.all(b, t, i, names, over, qs, again, fits, s))), t, G.Worked.t(Fst(y)),
        Equal.cong(V.Worked, V.Tried, w => G.Worked.t(w), Fst(V.Work.all(b, t, i, names, over, qs, again, fits, s)), V.Worked{b, t}, et),
        Equal.sym(V.Tried, G.Worked.t(Fst(y)), t, Equal.cong(V.Worked, V.Tried, w => G.Worked.t(w), Fst(y), V.Worked{Nat.add(n, b), t}, ey)))
    case Br.Cut.wait{+t, s, +ex, +ey}:
      %Equal.sym(V.Worked & V.Stay, x, (V.Worked{0n, t}, s), ex) : {G.Worked.t(Fst(V.Work.all(b, G.Worked.t(Fst(_)), i, names, over, qs, again, fits, Snd(_)))) == G.Worked.t(Fst(y)) : V.Tried}
      Equal.cong(V.Worked, V.Tried, w => G.Worked.t(w), Fst(V.Work.all(b, t, i, names, over, qs, again, fits, s)), Fst(y), ey)

# Larger sizes tell more, with the same core that stays: the run without them is the first part of the run with them
def more_sizes(again: Bool, +n: Nat, +u: V.Tried, +i: D.Instance, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, -st: V.Stay, cp: Copy<st, i>, +h: Sp.Tried.Ok(i, u), +w: Wld(i, u)) ->
  G.Grows<G.Worked.t(Fst(All(n, u, i, over, qs, False{}, st))), G.Worked.t(Fst(All(n, u, i, over, qs, again, st)))>:
  match again cp:
    case False{} _:
      G.same(G.Worked.t(Fst(All(n, u, i, over, qs, False{}, st))))
    case True{} Copy{+pk, +closed, Lst.Copy{+cm, +e, +read}, +f0}:
      +fi = {(%e : Sp.Stay.Fits(i, _); f0) : Sp.Stay.Fits(i, S0(cm, pk, i))}
      %Equal.sym(V.Stay, st, S0(cm, pk, i), e) : G.Grows<G.Worked.t(Fst(All(n, u, i, over, qs, False{}, _))), G.Worked.t(Fst(All(n, u, i, over, qs, True{}, _)))>
      Br.all_more(n, u, i, Sp.Names.marked(i), over, qs, Co.Fits(i), S0(cm, pk, i), h, ok_at(cm, pk, i, closed, read, fi), {==}, w)

def t_bare(x: V.Worked) -> {G.Worked.t(Ba.Worked.bare(x)) == Ba.bare(G.Worked.t(x)) : V.Tried}:
  match x:
    case V.Worked{_, _}:
      {==}

# u is what the first page and its looks leave of t
def rest_grows(+i: D.Instance, +over: Nm.Trie<Bool>, +t: V.Tried, +u: V.Tried, +batch: List<&2, D.Question>, +a: U32, +b: U32, +fuel: U32, +ek: Fu.Sum(fuel, a, b), +again: Bool, +cm: Maybe<&2, Lst.Cmds()>, +pk: List<&2, List<&2, Word(8n)>>, +uu: Sp.Tried.Ok(i, u), +wu: Wld(i, u),
  +eu: {Ba.bare(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i))))) == Ba.bare(u) : V.Tried}, +cpx: Copy<Snd(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i))), i>) ->
  G.Grows<G.Worked.t(Fst(All(U32.to_nat(fuel), t, i, over, batch, False{}, S0(cm, pk, i)))), G.Worked.t(Fst(All(U32.to_nat(b), u, i, over, batch, again, Snd(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i))))))>:
  +v = Fst(All(U32.to_nat(b), u, i, over, batch, False{}, Snd(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))
  +w = Fst(All(U32.to_nat(b), G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), i, over, batch, False{}, Snd(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))
  G.then(G.Worked.t(Fst(All(U32.to_nat(fuel), t, i, over, batch, False{}, S0(cm, pk, i)))), G.Worked.t(v), G.Worked.t(Fst(All(U32.to_nat(b), u, i, over, batch, again, Snd(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))),
    Lk.grows(G.Worked.t(Fst(All(U32.to_nat(fuel), t, i, over, batch, False{}, S0(cm, pk, i)))), G.Worked.t(v), Al.looks(G.Worked.t(Fst(All(U32.to_nat(fuel), t, i, over, batch, False{}, S0(cm, pk, i)))), G.Worked.t(v),
      (%cut_same(i, Sp.Names.marked(i), over, batch, False{}, Co.Fits(i), U32.to_nat(b), All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)), All(U32.to_nat(fuel), t, i, over, batch, False{}, S0(cm, pk, i)),
          (%Equal.sym(Nat, U32.to_nat(fuel), Nat.add(U32.to_nat(a), U32.to_nat(b)), ek) : Br.Cut<i, Sp.Names.marked(i), over, batch, False{}, Co.Fits(i), U32.to_nat(b), All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)), V.Work.all(_, t, i, Sp.Names.marked(i), over, batch, False{}, Co.Fits(i), S0(cm, pk, i))>;
           Br.all_cut(U32.to_nat(a), U32.to_nat(b), t, i, Sp.Names.marked(i), over, batch, False{}, Co.Fits(i), S0(cm, pk, i)))) : {Ba.bare(_) == Ba.bare(G.Worked.t(v)) : V.Tried};
       %t_bare(w) : {_ == Ba.bare(G.Worked.t(v)) : V.Tried};
       %t_bare(v) : {G.Worked.t(Ba.Worked.bare(w)) == _ : V.Tried};
       Equal.cong(V.Worked, V.Tried, x => G.Worked.t(x), Ba.Worked.bare(w), Ba.Worked.bare(v), Ba.all_same(U32.to_nat(b), G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), u, i, Sp.Names.marked(i), over, batch, False{}, Co.Fits(i), Snd(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i))), eu))))),
    more_sizes(again, U32.to_nat(b), u, i, over, batch, Snd(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i))), cpx, uu, wu))

def rep_world(+i: D.Instance, c: V.Compiled, r: Sp.Represents(c, i)) -> Wld(i, Al.Compiled.t(c)):
  match c r:
    case V.Compiled{_, _, _, _, _, _, _, _} Sp.Compiled.Of{_, _, _, eg, _, _, _, _, _}:
      eg

def rest_say(+i: D.Instance, -c: V.Compiled, f: Al.Fit<i, c>, +left: List<&2, D.Question>, +m: Nat, +batch: List<&2, D.Question>, +a: U32, +b: U32, +fuel: U32, +ek: Fu.Sum(fuel, a, b), +again: Bool, +q: D.Question, +room: Bool, +room2: Bool,
  +cm: Maybe<&2, Lst.Cmds()>, +pk: List<&2, List<&2, Word(8n)>>, +closed: Closed(i, pk), +read: Lst.Reads(cm, Part(i, pk)), +fi: Sp.Stay.Fits(i, S0(cm, pk, i)), +wc: Wld(i, Al.Compiled.t(c))) ->
  Y.More<V.Say.of(P.Paid.c(P.Ran(c, fuel, batch, False{}, S0(cm, pk, i))), q, room), V.Say.of(P.Paid.c(P.Ran(V.Compiled.glance(P.Paid.c(P.Ran(c, a, batch, False{}, S0(cm, pk, i))), m, left), b, batch, again, P.Stays(c, a, batch, False{}, S0(cm, pk, i)))), q, room2)>:
  match f:
    case Al.Fit{+over, +t, +more, +turns, +e, +tt}:
      +wt : Wld(i, t) = (%e : Wld(i, Al.Compiled.t(_)); wc)
      +okx : Sp.Tried.Ok(i, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i))))) = (%worked_is(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))) : Wk.Worked.Ok(i, _); w_ok(i, t, All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)), went(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i), tt, ok_at(cm, pk, i, closed, read, fi), wt)))
      +oky : Sp.Tried.Ok(i, G.Worked.t(Fst(All(U32.to_nat(fuel), t, i, over, batch, False{}, S0(cm, pk, i))))) = (%worked_is(Fst(All(U32.to_nat(fuel), t, i, over, batch, False{}, S0(cm, pk, i)))) : Wk.Worked.Ok(i, _); w_ok(i, t, All(U32.to_nat(fuel), t, i, over, batch, False{}, S0(cm, pk, i)), went(U32.to_nat(fuel), t, i, over, batch, False{}, S0(cm, pk, i), tt, ok_at(cm, pk, i, closed, read, fi), wt)))
      +wx : Wld(i, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i))))) = w_grows(i, t, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), (%worked_is(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))) : G.Grows<t, G.Worked.t(_)>; w_g(i, t, All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)), went(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i), tt, ok_at(cm, pk, i, closed, read, fi), wt))), wt)
      +cpx = w_cp(i, t, All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)), went(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i), tt, ok_at(cm, pk, i, closed, read, fi), wt))
      +uu : Sp.Tried.Ok(i, V.Tried.glance.if(V.Fails.any(V.Tried.fails(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))), m, left, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i))) = Al.ok_of(i, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), V.Tried.glance.if(V.Fails.any(V.Tried.fails(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))), m, left, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i)), Lk.all_if(V.Fails.any(V.Tried.fails(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))), m, left, i, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), okx))
      +eu : {Ba.bare(V.Tried.glance.if(V.Fails.any(V.Tried.fails(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))), m, left, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i))) == Ba.bare(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i))))) : V.Tried} = Al.look_if(V.Fails.any(V.Tried.fails(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))), m, left, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i))
      +wu : Wld(i, V.Tried.glance.if(V.Fails.any(V.Tried.fails(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))), m, left, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i))) = w_bare(i, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), V.Tried.glance.if(V.Fails.any(V.Tried.fails(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))), m, left, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i)), Equal.sym(V.Tried, Ba.bare(V.Tried.glance.if(V.Fails.any(V.Tried.fails(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))), m, left, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i))), Ba.bare(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i))))), eu), wx)
      +okz : Sp.Tried.Ok(i, G.Worked.t(Fst(All(U32.to_nat(b), V.Tried.glance.if(V.Fails.any(V.Tried.fails(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))), m, left, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i)), i, over, batch, again, Snd(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i))))))) = (%worked_is(Fst(All(U32.to_nat(b), V.Tried.glance.if(V.Fails.any(V.Tried.fails(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))), m, left, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i)), i, over, batch, again, Snd(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))) : Wk.Worked.Ok(i, _); w_ok(i, V.Tried.glance.if(V.Fails.any(V.Tried.fails(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))), m, left, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i)), All(U32.to_nat(b), V.Tried.glance.if(V.Fails.any(V.Tried.fails(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))), m, left, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i)), i, over, batch, again, Snd(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), went(U32.to_nat(b), V.Tried.glance.if(V.Fails.any(V.Tried.fails(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))), m, left, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i)), i, over, batch, again, Snd(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i))), uu, ok_of(Snd(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i))), i, cpx), wu)))
      %Equal.sym(V.Compiled, c, Al.Comp(i, over, t, more, turns), e) : Y.More<V.Say.of(P.Paid.c(P.Ran(_, fuel, batch, False{}, S0(cm, pk, i))), q, room), V.Say.of(P.Paid.c(P.Ran(V.Compiled.glance(P.Paid.c(P.Ran(_, a, batch, False{}, S0(cm, pk, i))), m, left), b, batch, again, P.Stays(_, a, batch, False{}, S0(cm, pk, i)))), q, room2)>
      %Equal.sym(V.Worked & V.Stay, All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)), (V.Worked{Br.Worked.n(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i))))}, Snd(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), pair_of(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))) : Y.More<V.Say.of(P.Paid.c(Pair.fst(V.Paid, V.Stay, Of(All(U32.to_nat(fuel), t, i, over, batch, False{}, S0(cm, pk, i)), i, over, more, turns, fuel))), q, room), V.Say.of(P.Paid.c(P.Ran(V.Compiled.glance(P.Paid.c(Pair.fst(V.Paid, V.Stay, Of(_, i, over, more, turns, a))), m, left), b, batch, again, Pair.snd(V.Paid, V.Stay, Of(_, i, over, more, turns, a)))), q, room2)>
      %Equal.sym(V.Worked & V.Stay, All(U32.to_nat(fuel), t, i, over, batch, False{}, S0(cm, pk, i)), (V.Worked{Br.Worked.n(Fst(All(U32.to_nat(fuel), t, i, over, batch, False{}, S0(cm, pk, i)))), G.Worked.t(Fst(All(U32.to_nat(fuel), t, i, over, batch, False{}, S0(cm, pk, i))))}, Snd(All(U32.to_nat(fuel), t, i, over, batch, False{}, S0(cm, pk, i)))), pair_of(All(U32.to_nat(fuel), t, i, over, batch, False{}, S0(cm, pk, i)))) : Y.More<V.Say.of(P.Paid.c(Pair.fst(V.Paid, V.Stay, Of(_, i, over, more, turns, fuel))), q, room), V.Say.of(P.Paid.c(Pair.fst(V.Paid, V.Stay, Of(All(U32.to_nat(b), V.Tried.glance.if(V.Fails.any(V.Tried.fails(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))), m, left, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i)), i, over, batch, again, Snd(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), i, over, more, turns, b))), q, room2)>
      %Equal.sym(V.Worked & V.Stay, All(U32.to_nat(b), V.Tried.glance.if(V.Fails.any(V.Tried.fails(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))), m, left, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i)), i, over, batch, again, Snd(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), (V.Worked{Br.Worked.n(Fst(All(U32.to_nat(b), V.Tried.glance.if(V.Fails.any(V.Tried.fails(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))), m, left, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i)), i, over, batch, again, Snd(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))), G.Worked.t(Fst(All(U32.to_nat(b), V.Tried.glance.if(V.Fails.any(V.Tried.fails(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))), m, left, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i)), i, over, batch, again, Snd(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i))))))}, Snd(All(U32.to_nat(b), V.Tried.glance.if(V.Fails.any(V.Tried.fails(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))), m, left, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i)), i, over, batch, again, Snd(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))), pair_of(All(U32.to_nat(b), V.Tried.glance.if(V.Fails.any(V.Tried.fails(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))), m, left, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i)), i, over, batch, again, Snd(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))) : Y.More<V.Say.of(P.Paid.c(Pair.fst(V.Paid, V.Stay, Of((V.Worked{Br.Worked.n(Fst(All(U32.to_nat(fuel), t, i, over, batch, False{}, S0(cm, pk, i)))), G.Worked.t(Fst(All(U32.to_nat(fuel), t, i, over, batch, False{}, S0(cm, pk, i))))}, Snd(All(U32.to_nat(fuel), t, i, over, batch, False{}, S0(cm, pk, i)))), i, over, more, turns, fuel))), q, room), V.Say.of(P.Paid.c(Pair.fst(V.Paid, V.Stay, Of(_, i, over, more, turns, b))), q, room2)>
      Al.grown_say(i, over, over, G.Worked.t(Fst(All(U32.to_nat(fuel), t, i, over, batch, False{}, S0(cm, pk, i)))), G.Worked.t(Fst(All(U32.to_nat(b), V.Tried.glance.if(V.Fails.any(V.Tried.fails(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))), m, left, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i)), i, over, batch, again, Snd(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))), more, turns, oky, okz,
        rest_grows(i, over, t, V.Tried.glance.if(V.Fails.any(V.Tried.fails(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))), m, left, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i)), batch, a, b, fuel, ek, again, cm, pk, uu, wu, Equal.sym(V.Tried, Ba.bare(V.Tried.glance.if(V.Fails.any(V.Tried.fails(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))))), m, left, G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i)))), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i))), Ba.bare(G.Worked.t(Fst(All(U32.to_nat(a), t, i, over, batch, False{}, S0(cm, pk, i))))), eu), cpx), q, room, room2)

def none_work(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, p: V.Paid, -held: Held(X), -batch: List<&2, D.Question>) -> {P.Work(~X, ~make, ~edit, ~propose, ~steps, p, held, batch, False{}) == F.Step{P.Paid.c(p), held, P.Paid.fuel(p), False{}} : F.Step<X>}:
  match p:
    case V.Paid{_, _}:
      {==}

def first_end(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +cw: V.Compiled, -fuel: U32, +c2: V.Compiled, -fuel2: U32, w: Rw.Went<i, cw, fuel, c2, fuel2>, held: Held(X), -more: Bool, +batch: List<&2, D.Question>, +left: List<&2, D.Question>, +l0: Contract.Limits, +left2: List<&2, D.Question>, +next2: Nat, +again: Bool, +l2: Contract.Limits, st2: V.Stay,
  +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n), +fw: Al.Fit<i, cw>, t: Y.Told(n, V.Say.of(P.Seen(cw, left, l0), q, True{}))) -> HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, F.Step{c2, held, fuel2, more}, batch, left2, next2, again, l2, st2), q, n):
  match w:
    case Rw.Went{r, _, f}:
      +s = P.Seen(cw, left, l0)
      has_after(~X, ~make, ~edit, ~propose, ~steps, i, c2, held, fuel2, more, batch, left2, next2, again, l2, st2, q, n, k, Al.fit_of(i, c2, r), V.Say.of(s, q, True{}),
        +room => Y.more_then(V.Say.of(s, q, True{}), V.Say.of(cw, q, room), V.Say.of(c2, q, room), Al.fits_say(i, s, cw, Al.fit_seen(i, cw, P.Limits.m(l0), left, fw), fw, Al.seen_near(cw, P.Limits.m(l0), left), q, True{}, room), f(q, room, room)), t)

def first_at(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +c: V.Compiled, +r: Sp.Represents(c, i), held: Held(X), +batch: List<&2, D.Question>, +left: List<&2, D.Question>, -next: Nat, +a: U32, +b: U32, +fuel: U32, +l0: Contract.Limits, +l1: Contract.Limits, +l2: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n), +ek: Fu.Sum(fuel, a, b),
  +cm: Maybe<&2, Lst.Cmds()>, +pk: List<&2, List<&2, Word(8n)>>, +closed: Closed(i, pk), +read: Lst.Reads(cm, Part(i, pk)), +fi: Sp.Stay.Fits(i, S0(cm, pk, i)),
  h: HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(c, fuel, batch, False{}, S0(cm, pk, i)), held, batch, False{}), batch, left, next, False{}, l0, P.Stays(c, fuel, batch, False{}, S0(cm, pk, i))), q, n), +again: Bool, +left2: List<&2, D.Question>, +next2: Nat) ->
  HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{P.Seen(P.Paid.c(P.Ran(c, a, batch, False{}, S0(cm, pk, i))), left, l1), batch, left2, next2, again}, held, P.Stays(c, a, batch, False{}, S0(cm, pk, i))}, b, l2), q, n):
  +whole = P.Ran(c, fuel, batch, False{}, S0(cm, pk, i))
  +cw = P.Paid.c(whole)
  +ca = P.Paid.c(P.Ran(c, a, batch, False{}, S0(cm, pk, i)))
  +s = P.Seen(ca, left, l1)
  +p = P.Ran(s, b, batch, again, P.Stays(c, a, batch, False{}, S0(cm, pk, i)))
  +ra : Sp.Represents(ca, i) = went_ok(i, c, a, ca, P.Paid.fuel(P.Ran(c, a, batch, False{}, S0(cm, pk, i))), went_of(i, c, r, a, batch, False{}, S0(cm, pk, i), ok_at(cm, pk, i, closed, read, fi)))
  +rs : Sp.Represents(s, i) = went_ok(i, ca, 0, s, 0, Lk.look_ok(i, ca, ra, 0, P.Limits.m(l1), left))
  +fw : Al.Fit<i, cw> = Al.fit_of(i, cw, went_ok(i, c, fuel, cw, P.Paid.fuel(whole), went_of(i, c, r, fuel, batch, False{}, S0(cm, pk, i), ok_at(cm, pk, i, closed, read, fi))))
  +cpx = stays_cp(i, c, r, a, batch, False{}, S0(cm, pk, i), ok_at(cm, pk, i, closed, read, fi))
  %Equal.sym(P.Solved(X), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{s, batch, left2, next2, again}, held, P.Stays(c, a, batch, False{}, S0(cm, pk, i))}, b, l2), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, p, held, batch, again), batch, left2, next2, again, l2, P.Stays(s, b, batch, again, P.Stays(c, a, batch, False{}, S0(cm, pk, i)))), P.paged(~X, ~make, ~edit, ~propose, ~steps, s, held, batch, left2, next2, again, b, l2, P.Stays(c, a, batch, False{}, S0(cm, pk, i)))) : HasNext(~X, ~make, ~edit, ~propose, ~steps, _, q, n)
  (Wt.work(~X, ~make, ~edit, ~propose, ~steps, p, again, i, cw, P.Paid.fuel(p), held, batch,
    Rw.Went{went_ok(i, s, b, P.Paid.c(p), P.Paid.fuel(p), went_of(i, s, rs, b, batch, again, P.Stays(c, a, batch, False{}, S0(cm, pk, i)), ok_of(P.Stays(c, a, batch, False{}, S0(cm, pk, i)), i, cpx))), Nums.u32_le_refl(P.Paid.fuel(p)),
      +q2 => +room => +room2 => rest_say(i, c, Al.fit_of(i, c, r), left, P.Limits.m(l1), batch, a, b, fuel, ek, again, q2, room, room2, cm, pk, closed, read, fi, rep_world(i, c, r))},
    x => (Y.Told(n, V.Say.of(P.Seen(cw, left, l0), q, True{})) -> HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, x, batch, left2, next2, again, l2, P.Stays(s, b, batch, again, P.Stays(c, a, batch, False{}, S0(cm, pk, i)))), q, n)),
    +c2 => held2 => fuel2 => more => w => t => first_end(~X, ~make, ~edit, ~propose, ~steps, i, cw, P.Paid.fuel(p), c2, fuel2, w, held2, more, batch, left, l0, left2, next2, again, l2, P.Stays(s, b, batch, again, P.Stays(c, a, batch, False{}, S0(cm, pk, i))), q, n, k, fw, t)))(
    told_after(~X, ~make, ~edit, ~propose, ~steps, cw, held, P.Paid.fuel(whole), False{}, batch, left, next, False{}, l0, P.Stays(c, fuel, batch, False{}, S0(cm, pk, i)), q, n,
      (%none_work(~X, ~make, ~edit, ~propose, ~steps, whole, held, batch) : HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, _, batch, left, next, False{}, l0, P.Stays(c, fuel, batch, False{}, S0(cm, pk, i))), q, n); h)))

def first(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +c: V.Compiled, +r: Sp.Represents(c, i), held: Held(X), +batch: List<&2, D.Question>, +left: List<&2, D.Question>, -next: Nat, +a: U32, +b: U32, +fuel: U32, +l0: Contract.Limits, +l1: Contract.Limits, +l2: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n), +ek: Fu.Sum(fuel, a, b),
  -st: V.Stay, cp: Copy<st, i>,
  h: HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(c, fuel, batch, False{}, st), held, batch, False{}), batch, left, next, False{}, l0, P.Stays(c, fuel, batch, False{}, st)), q, n), +again: Bool, +left2: List<&2, D.Question>, +next2: Nat) ->
  HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{P.Seen(P.Paid.c(P.Ran(c, a, batch, False{}, st)), left, l1), batch, left2, next2, again}, held, P.Stays(c, a, batch, False{}, st)}, b, l2), q, n):
  match cp:
    case Copy{+pk, +closed, Lst.Copy{+cm, +e, +read}, +f0}:
      +fi = {(%e : Sp.Stay.Fits(i, _); f0) : Sp.Stay.Fits(i, S0(cm, pk, i))}
      %Equal.sym(V.Stay, st, S0(cm, pk, i), e) : HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{P.Seen(P.Paid.c(P.Ran(c, a, batch, False{}, _)), left, l1), batch, left2, next2, again}, held, P.Stays(c, a, batch, False{}, _)}, b, l2), q, n)
      first_at(~X, ~make, ~edit, ~propose, ~steps, i, c, r, held, batch, left, next, a, b, fuel, l0, l1, l2, q, n, k, ek, cm, pk, closed, read, fi,
        (%e : HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(c, fuel, batch, False{}, _), held, batch, False{}), batch, left, next, False{}, l0, P.Stays(c, fuel, batch, False{}, _)), q, n); h), again, left2, next2)

# The parts of the law
# --------------------

def goes_all(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, again: Bool, +i: D.Instance, +c: V.Compiled, +r: Sp.Represents(c, i), held: Held(X), +batch: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, +a: U32, +b: U32, +fuel: U32, +l0: Contract.Limits, +l1: Contract.Limits, +l2: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n), +ek: Fu.Sum(fuel, a, b),
  +cm: Maybe<&2, Lst.Cmds()>, +pk: List<&2, List<&2, Word(8n)>>, +closed: Closed(i, pk), +read: Lst.Reads(cm, Part(i, pk)), +fi: Sp.Stay.Fits(i, S0(cm, pk, i)),
  h: HasNext(~X, ~make, ~edit, ~propose, ~steps, P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(c, fuel, batch, again, S0(cm, pk, i)), held, batch, again), batch, left, next, again, l0, P.Stays(c, fuel, batch, again, S0(cm, pk, i))), q, n)) ->
  On(~X, ~make, ~edit, ~propose, ~steps, P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(c, a, batch, again, S0(cm, pk, i)), held, batch, again), batch, left, next, again, l1, P.Stays(c, a, batch, again, S0(cm, pk, i))), b, l2, q, n):
  match again:
    case True{}:
      (later(~X, ~make, ~edit, ~propose, ~steps, i, c, r, held, batch, left, next, a, b, fuel, l0, l1, l2, q, n, k, ek, cm, pk, closed, read, fi))(h)
    case False{}:
      +p = P.Ran(c, a, batch, False{}, S0(cm, pk, i))
      %Equal.sym(F.Step<X>, P.Work(~X, ~make, ~edit, ~propose, ~steps, p, held, batch, False{}), F.Step{P.Paid.c(p), held, P.Paid.fuel(p), False{}}, none_work(~X, ~make, ~edit, ~propose, ~steps, p, held, batch)) : On(~X, ~make, ~edit, ~propose, ~steps, P.After(X, _, batch, left, next, False{}, l1, P.Stays(c, a, batch, False{}, S0(cm, pk, i))), b, l2, q, n)
      on_after(~X, ~make, ~edit, ~propose, ~steps, P.Paid.c(p), held, P.Paid.fuel(p), False{}, batch, left, next, False{}, l1, P.Stays(c, a, batch, False{}, S0(cm, pk, i)), b, l2, q, n,
        +left2 => +next2 => first(~X, ~make, ~edit, ~propose, ~steps, i, c, r, held, batch, left, next, a, b, fuel, l0, l1, l2, q, n, k, ek, S0(cm, pk, i), Copy{pk, closed, Lst.Copy{cm, {==}, read}, fi}, h, all_told(False{}, D.Questions.drop(P.Limits.m(l1), left)), left2, next2))

# the session goes on
def next_kept(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +c: V.Compiled, +r: Sp.Represents(c, i), held: Held(X), +asked: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, +again: Bool, -st: V.Stay, cp: Copy<st, i>, +a: U32, +b: U32, +fuel: U32, +l0: Contract.Limits, +l1: Contract.Limits, +l2: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n), +ek: Fu.Sum(fuel, a, b),
  h: HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, asked, left, next, again}, held, st}, fuel, l0), q, n)) -> On(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, asked, left, next, again}, held, st}, a, l1), b, l2, q, n):
  match cp:
    case Copy{+pk, +closed, Lst.Copy{+cm, +e, +read}, +f0}:
      +fi = {(%e : Sp.Stay.Fits(i, _); f0) : Sp.Stay.Fits(i, S0(cm, pk, i))}
      %Equal.sym(V.Stay, st, S0(cm, pk, i), e) : On(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, asked, left, next, again}, held, _}, a, l1), b, l2, q, n)
      %Equal.sym(P.Solved(X), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, asked, left, next, again}, held, S0(cm, pk, i)}, a, l1), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(c, a, asked, again, S0(cm, pk, i)), held, asked, again), asked, left, next, again, l1, P.Stays(c, a, asked, again, S0(cm, pk, i))), P.paged(~X, ~make, ~edit, ~propose, ~steps, c, held, asked, left, next, again, a, l1, S0(cm, pk, i))) : On(~X, ~make, ~edit, ~propose, ~steps, _, b, l2, q, n)
      goes_all(~X, ~make, ~edit, ~propose, ~steps, again, i, c, r, held, asked, left, next, a, b, fuel, l0, l1, l2, q, n, k, ek, cm, pk, closed, read, fi,
        (%P.paged(~X, ~make, ~edit, ~propose, ~steps, c, held, asked, left, next, again, fuel, l0, S0(cm, pk, i)) : HasNext(~X, ~make, ~edit, ~propose, ~steps, _, q, n); (%e : HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, asked, left, next, again}, held, _}, fuel, l0), q, n); h)))

def adds_next(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, s: F.Session<X>, +i: D.Instance, +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, hs: Sp.Session.Serves(X, s, i, batch, implied), +a: U32, +b: U32, +fuel: U32, +l0: Contract.Limits, +l1: Contract.Limits, +l2: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n), +ek: Fu.Sum(fuel, a, b),
  h: HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, fuel, l0), q, n)) -> On(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, a, l1), b, l2, q, n):
  match s hs:
    case F.Session{V.Session{+c, +asked, +left, +next, +again}, held, st} Tuple{Sp.Serves.Of{+r, _, _}, hst}:
      next_kept(~X, ~make, ~edit, ~propose, ~steps, i, c, r, held, asked, left, next, again, st, copy_of(st, i, hst), a, b, fuel, l0, l1, l2, q, n, k, ek, h)

def new_of(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, rest: List<&2, D.Question>, -c: V.Compiled, -held: Held(X), +batch: List<&2, D.Question>, -next: Nat, -page: V.Page, -fuel: U32, -implied: Contract.ImpliedVerdict, -b: U32, -l2: Contract.Limits, -q: D.Question, -n: Sl.News, -st: V.Stay,
  h: HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, batch, batch, 0n, False{}}, held, st}, b, l2), q, n)) ->
  Sl.Adds.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solved.held(X, V.Session.of(rest, c, batch, next, False{}, page, fuel), held, st), s => @d: F.Kept<X> -> @left: List<&2, D.Question> -> {F.Solver.end(~X, s) == Tuple{d, left} : F.Kept<X> & List<&2, D.Question>} -> HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Solver.start(~X, d, batch, implied), b, l2), q, n)):
  match rest:
    case Nil{}:
      d => left => e => (%Equal.cong(Fr.Ends(X), F.Kept<X>, x => Fr.Both.kept(X, x), Tuple{F.Kept{c, held, st}, batch}, Tuple{d, left}, e) : HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Solver.start(~X, _, batch, implied), b, l2), q, n); h)
    case Con{_, _}:
      d => left => e => (%Equal.cong(Fr.Ends(X), F.Kept<X>, x => Fr.Both.kept(X, x), Tuple{F.Kept{c, held, st}, batch}, Tuple{d, left}, e) : HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Solver.start(~X, _, batch, implied), b, l2), q, n); h)

def Again(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, -batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, -b: U32, -l2: Contract.Limits, -q: D.Question, -n: Sl.News, s: F.Session<X>) -> Type:
  @d: F.Kept<X> -> @left: List<&2, D.Question> -> {F.Solver.end(~X, s) == Tuple{d, left} : F.Kept<X> & List<&2, D.Question>} -> HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Solver.start(~X, d, batch, implied), b, l2), q, n)

# another session goes on
def new_kept(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, +i: D.Instance, +r: Sp.Represents(c, i), held: Held(X), -st: V.Stay, cp: Copy<st, i>, +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, +a: U32, +b: U32, +fuel: U32, +l0: Contract.Limits, l1: Contract.Limits, +l2: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n), +ek: Fu.Sum(fuel, a, b),
  h: HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Solver.start(~X, F.Kept{c, held, st}, batch, implied), fuel, l0), q, n)) ->
  Sl.Adds.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Solver.start(~X, F.Kept{c, held, st}, batch, implied), a, l1), s => Again(~X, ~make, ~edit, ~propose, ~steps, batch, implied, b, l2, q, n, s)):
  match cp l1:
    case Copy{+pk, +closed, Lst.Copy{+cm, +e, +read}, +f0} Contract.Limits{+mm, +w, +cs, +ks}:
      +fi = {(%e : Sp.Stay.Fits(i, _); f0) : Sp.Stay.Fits(i, S0(cm, pk, i))}
      +l1 : Contract.Limits = Contract.Limits{mm, w, cs, ks}
      +p = P.Ran(c, a, batch, False{}, S0(cm, pk, i))
      %Equal.sym(V.Stay, st, S0(cm, pk, i), e) : Sl.Adds.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Solver.start(~X, F.Kept{c, held, _}, batch, implied), a, l1), s => Again(~X, ~make, ~edit, ~propose, ~steps, batch, implied, b, l2, q, n, s))
      %Equal.sym(P.Solved(X), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, batch, batch, 0n, False{}}, held, S0(cm, pk, i)}, a, l1), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, p, held, batch, False{}), batch, batch, 0n, False{}, l1, P.Stays(c, a, batch, False{}, S0(cm, pk, i))), P.paged(~X, ~make, ~edit, ~propose, ~steps, c, held, batch, batch, 0n, False{}, a, l1, S0(cm, pk, i))) : Sl.Adds.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), _, s => Again(~X, ~make, ~edit, ~propose, ~steps, batch, implied, b, l2, q, n, s))
      %Equal.sym(F.Step<X>, P.Work(~X, ~make, ~edit, ~propose, ~steps, p, held, batch, False{}), F.Step{P.Paid.c(p), held, P.Paid.fuel(p), False{}}, none_work(~X, ~make, ~edit, ~propose, ~steps, p, held, batch)) : Sl.Adds.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), P.After(X, _, batch, batch, 0n, False{}, l1, P.Stays(c, a, batch, False{}, S0(cm, pk, i))), s => Again(~X, ~make, ~edit, ~propose, ~steps, batch, implied, b, l2, q, n, s))
      new_of(~X, ~make, ~edit, ~propose, ~steps, D.Questions.drop(U32.to_nat(mm), batch), P.Seen(P.Paid.c(p), batch, l1), held, batch, Nat.add(0n, U32.to_nat(mm)), P.The(P.Seen(P.Paid.c(p), batch, l1), batch, 0n, l1), P.Paid.fuel(p), implied, b, l2, q, n, P.Stays(c, a, batch, False{}, S0(cm, pk, i)),
        first(~X, ~make, ~edit, ~propose, ~steps, i, c, r, held, batch, batch, 0n, a, b, fuel, l0, l1, l2, q, n, k, ek, S0(cm, pk, i), Copy{pk, closed, Lst.Copy{cm, {==}, read}, fi},
          (%P.paged(~X, ~make, ~edit, ~propose, ~steps, c, held, batch, batch, 0n, False{}, fuel, l0, S0(cm, pk, i)) : HasNext(~X, ~make, ~edit, ~propose, ~steps, _, q, n); (%e : HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Solver.start(~X, F.Kept{c, held, _}, batch, implied), fuel, l0), q, n); h)), False{}, batch, 0n))

def adds_new(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, c: F.Kept<X>, +i: D.Instance, hr: Sp.Kept.Represents(X, c, i), +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, +a: U32, +b: U32, +fuel: U32, +l0: Contract.Limits, l1: Contract.Limits, +l2: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n), +ek: Fu.Sum(fuel, a, b),
  h: HasNext(~X, ~make, ~edit, ~propose, ~steps, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Solver.start(~X, c, batch, implied), fuel, l0), q, n)) ->
  Sl.Adds.Next(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Solver.start(~X, c, batch, implied), a, l1), s => Again(~X, ~make, ~edit, ~propose, ~steps, batch, implied, b, l2, q, n, s)):
  match c hr:
    case F.Kept{+c, held, st} Tuple{+r, hst}:
      new_kept(~X, ~make, ~edit, ~propose, ~steps, c, i, r, held, st, copy_of(st, i, hst), batch, implied, a, b, fuel, l0, l1, l2, q, n, k, ek, h)

def tell_at(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +s: V.Compiled, +batch: List<&2, D.Question>, +next: Nat, +limits: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n), t: Y.Told(n, V.Say.of(s, q, True{})), +at: Nat, eq: P.At(batch, at, q), -v: Contract.Verdict, g: Sp.Gives<P.The(s, D.Questions.drop(next, batch), next, limits), at, v>) ->
  Y.News.On(~X, ~make, ~edit, ~propose, ~steps, P.The(s, D.Questions.drop(next, batch), next, limits), at, n):
  match g:
    case Sp.Gives{+y, +e, _}:
      Y.tell(~X, ~make, ~edit, ~propose, ~steps, n, P.The(s, D.Questions.drop(next, batch), next, limits), at, y, e,
        (%Fr.same_question(batch, s, P.Limits.room(limits), at, y, q, eq, Rw.of_page(P.Limits.m(limits), batch, next, at, s, P.Limits.room(limits), y, e)) : Y.Told(n, _);
         Fr.stays(n, k, V.Say.of(s, q, True{}), V.Say.of(s, q, P.Limits.room(limits)), Wt.same_say(s, q, True{}, P.Limits.room(limits)), t)))

def tells_of(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, rest: List<&2, D.Question>, +s: V.Compiled, -held: Held(X), +batch: List<&2, D.Question>, +next: Nat, -after: Nat, -again: Bool, +limits: Contract.Limits, -fuel: U32, -st: V.Stay, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n)) ->
  Sl.Adds.Told(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, F.Solved.held(X, V.Session.of(rest, s, batch, after, again, P.The(s, D.Questions.drop(next, batch), next, limits), fuel), held, st), batch, q, n):
  match rest:
    case Nil{}:
      h => at => eq => v => g => tell_at(~X, ~make, ~edit, ~propose, ~steps, s, batch, next, limits, q, n, k, Fr.has_back(~X, ~make, ~edit, ~propose, ~steps, s, held, batch, batch, 0n, True{}, st, q, n, h), at, eq, v, g)
    case Con{x, more}:
      h => at => eq => v => g => tell_at(~X, ~make, ~edit, ~propose, ~steps, s, batch, next, limits, q, n, k, Fr.has_back(~X, ~make, ~edit, ~propose, ~steps, s, held, batch, Con{x, more}, after, again, st, q, n, h), at, eq, v, g)

def tells_after(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, x: F.Step<X>, +batch: List<&2, D.Question>, +next: Nat, +again: Bool, +limits: Contract.Limits, -st: V.Stay, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n)) -> Sl.Adds.Told(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, P.After(X, x, batch, D.Questions.drop(next, batch), next, again, limits, st), batch, q, n):
  match x:
    case F.Step{+c, held, u, more}:
      +left = D.Questions.drop(next, batch)
      P.after(X, c, held, u, more, batch, left, next, again, limits, st, x => Sl.Adds.Told(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, x, batch, q, n),
        tells_of(~X, ~make, ~edit, ~propose, ~steps, D.Questions.drop(P.Limits.m(limits), left), P.Seen(c, left, limits), held, batch, next, Nat.add(next, P.Limits.m(limits)), again, limits, u, st, q, n, k))

def tells_kept(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +c: V.Compiled, +asked: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, +again: Bool, held: Held(X), -st: V.Stay, cp: Copy<st, i>, +batch: List<&2, D.Question>, +eb: {asked == batch : List<&2, D.Question>}, +el: {left == D.Questions.drop(next, asked) : List<&2, D.Question>},
  +fuel: U32, +limits: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n)) ->
  Sl.Adds.Told(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, asked, left, next, again}, held, st}, fuel, limits), batch, q, n):
  match cp:
    case Copy{+pk, +closed, Lst.Copy{+cm, +e, +read}, +f0}:
      +fi = {(%e : Sp.Stay.Fits(i, _); f0) : Sp.Stay.Fits(i, S0(cm, pk, i))}
      %Equal.sym(V.Stay, st, S0(cm, pk, i), e) : Sl.Adds.Told(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, asked, left, next, again}, held, _}, fuel, limits), batch, q, n)
      %Equal.sym(P.Solved(X), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, F.Session{V.Session{c, asked, left, next, again}, held, S0(cm, pk, i)}, fuel, limits), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(c, fuel, asked, again, S0(cm, pk, i)), held, asked, again), asked, left, next, again, limits, P.Stays(c, fuel, asked, again, S0(cm, pk, i))), P.paged(~X, ~make, ~edit, ~propose, ~steps, c, held, asked, left, next, again, fuel, limits, S0(cm, pk, i))) :
        Sl.Adds.Told(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, _, batch, q, n)
      %Equal.sym(List<&2, D.Question>, left, D.Questions.drop(next, asked), el) : Sl.Adds.Told(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(c, fuel, asked, again, S0(cm, pk, i)), held, asked, again), asked, _, next, again, limits, P.Stays(c, fuel, asked, again, S0(cm, pk, i))), batch, q, n)
      %Equal.sym(List<&2, D.Question>, asked, batch, eb) : Sl.Adds.Told(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(c, fuel, _, again, S0(cm, pk, i)), held, _, again), _, D.Questions.drop(next, _), next, again, limits, P.Stays(c, fuel, _, again, S0(cm, pk, i))), batch, q, n)
      tells_after(~X, ~make, ~edit, ~propose, ~steps, P.Work(~X, ~make, ~edit, ~propose, ~steps, P.Ran(c, fuel, batch, again, S0(cm, pk, i)), held, batch, again), batch, next, again, limits, P.Stays(c, fuel, batch, again, S0(cm, pk, i)), q, n, k)

def tells(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, s: F.Session<X>, +i: D.Instance, +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, hs: Sp.Session.Serves(X, s, i, batch, implied), +fuel: U32, +limits: Contract.Limits, +q: D.Question, +n: Sl.News, k: Sl.News.Counts(n)) -> Sl.Adds.Told(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, fuel, limits), batch, q, n):
  match s hs:
    case F.Session{V.Session{+c, +asked, +left, +next, +again}, held, st} Tuple{Sp.Serves.Of{_, +eb, +el}, hst}:
      tells_kept(~X, ~make, ~edit, ~propose, ~steps, i, c, asked, left, next, again, held, st, copy_of(st, i, hst), batch, eb, el, fuel, limits, q, n, k)

def adds_zero(+a: U32, +b: U32, +fuel: U32, ek: {Nat.add(U32.to_nat(fuel), U32.to_nat(0)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}) -> {U32.to_nat(fuel) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  Equal.trans(Nat, U32.to_nat(fuel), Nat.add(U32.to_nat(fuel), 0n), Nat.add(U32.to_nat(a), U32.to_nat(b)),
    Equal.sym(Nat, Nat.add(U32.to_nat(fuel), 0n), U32.to_nat(fuel), K.add.zero(U32.to_nat(fuel))), ek)

# Law.Adds, whole
def law_adds(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32) -> Sl.Law.Adds(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows):
  Tuple{0, +i => +batch => implied => +q => +n => Tuple{
    +a => +b => +fuel => +ek => +l0 => +l1 => +l2 => Tuple{
      s => hs => k => h => adds_next(~X, ~make, ~edit, ~propose, ~steps, s, i, batch, implied, hs, a, b, fuel, l0, l1, l2, q, n, k, adds_zero(a, b, fuel, ek), h),
      c => r => k => h => adds_new(~X, ~make, ~edit, ~propose, ~steps, c, i, r, batch, implied, a, b, fuel, l0, l1, l2, q, n, k, adds_zero(a, b, fuel, ek), h)},
    s => hs => k => +fuel => +limits => tells(~X, ~make, ~edit, ~propose, ~steps, s, i, batch, implied, hs, fuel, limits, q, n, k)}}
