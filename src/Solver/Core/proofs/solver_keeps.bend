import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../solver_contract/spec.bend as Contract
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../proposal.bend as Pr
import ../solver.bend as V
import ../search.bend as F
import ../solver_spec.bend as Sp
import ./edit_refs.bend as R
import ./keep_ask.bend as Ka
import ./keep_known.bend as Kn
import ./keep_parts.bend as Kp
import ./solver_out.bend as O
import ./solver_found.bend as Fo
import ./solver_free.bend as Fr
import ./solver_meets.bend as M
import ./solver_page.bend as P
import ./solver_rows.bend as Rw
import ./solver_went.bend as Wt
import ./ctx.bend as Ctx

# Law.Keeps
# =========
#
# A page lists a witness for a question. Then the question's names are proven in one of the worlds of the compiled
# instance, which is the witness. When ks is closed there, no change of a def out of ks takes this away.

def Closed(+i: D.Instance, +w: Ctx.World(), +ks: R.Names()) -> Data:
  Ctx.Is(Sl.Defs.within(D.Defs.keep(D.Instance.fill(i, w), ks), ks))

def Lists(y: V.Say, w: Ctx.World()) -> Data:
  {y == V.Say.found{Some{w}} : V.Say}

# From the answer to what is known
# --------------------------------

def step(b: Bool, +room: Bool, +w: Ctx.World(), -world: Ctx.World(), -rest: Unit -> V.Say, -G: Data, e: Lists(V.Say.if(b, room, w, rest), world), one: Ctx.Is(b) -> {w == world : Ctx.World()} -> G, go: Lists(rest(Unit{}), world) -> G) -> G:
  match b:
    case True{}:
      one({==}, M.told_eq(room, w, world, Equal.cong(V.Say, Maybe<&2, Ctx.World()>, y => Fo.Say.told(y), V.Say.found{V.Told.of(room, w)}, V.Say.found{Some{world}}, e)))
    case False{}:
      go(e)

def holds_at(t: V.Tried, +i: D.Instance, +js: R.Names(), +ks: R.Names(), h: Ctx.Is(V.Tried.has(t, js)), hc: Closed(i, V.Tried.world(t), ks)) -> Ctx.Is(Kn.Holds.at(t, i, js, ks)):
  match t:
    case V.Tried{+w, +x, +ps, +os, +fs, _, _}:
      K.and.i(Bool.or(V.Known.all(js, ps, os), V.Fails.clear(fs, js, V.Names.part(js, x))), Sl.Defs.within(D.Defs.keep(D.Instance.fill(i, w), ks), ks), h, hc)

def here(+t: V.Tried, +i: D.Instance, +js: R.Names(), +ks: R.Names(), +more: List<&2, V.Tried>, +world: Ctx.World(), hc: Closed(i, world, ks), h: Ctx.Is(V.Tried.has(t, js)), ew: {V.Tried.world(t) == world : Ctx.World()}) -> Ctx.Is(Kn.Holds(Con{t, more}, i, js, ks)):
  Fo.or_l(Kn.Holds.at(t, i, js, ks), Kn.Holds(more, i, js, ks), holds_at(t, i, js, ks, h, (%Equal.sym(Ctx.World(), V.Tried.world(t), world, ew) : Closed(i, _, ks); hc)))

def says(ts: List<&2, V.Tried>, +i: D.Instance, +js: R.Names(), +ks: R.Names(), +room: Bool, +world: Ctx.World(), +hc: Closed(i, world, ks), -hs: List<&2, Sl.Hint>, e: Lists(V.Tried.say(ts, js, room, u => V.Say.unknown{hs}), world)) -> Ctx.Is(Kn.Holds(ts, i, js, ks)):
  match ts:
    case Nil{}:
      Fo.not_found(Ctx.Is(False{}), hs, Some{world}, e)
    case Con{+t, +more}:
      step(V.Tried.has(t, js), room, V.Tried.world(t), world, u => V.Tried.say(more, js, room, u => V.Say.unknown{hs}), Ctx.Is(Kn.Holds(Con{t, more}, i, js, ks)), e,
        h => ew => here(t, i, js, ks, more, world, hc, h, ew),
        e2 => Fo.or_r(Kn.Holds.at(t, i, js, ks), Kn.Holds(more, i, js, ks), says(more, i, js, ks, room, world, hc, hs, e2)))

def goals(g: V.Glance, +i: D.Instance, +names: Nm.Trie<Bool>, +whole: Bool, +t: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +js: R.Names(), +ks: R.Names(), +world: Ctx.World(), +hc: Closed(i, world, ks),
  hg: Ctx.Is(Fo.Glance.clear(g)) -> Ctx.Is(V.Tried.has(t, js)), e: Lists(V.Goals.say(g, i, names, whole, V.Tried.world(t), more, turns, room, js), world)) -> Ctx.Is(Kn.Holds(Con{t, more}, i, js, ks)):
  match g:
    case V.Glance{_, +clear, +hints}:
      +hs = V.Goals.put(Bool.and(whole, Bool.and(V.Names.are_once(js, names), V.Names.within(js, Sl.Instance.open(i)))), i, V.Turns.hints(turns, js, hints))
      step(clear, room, V.Tried.world(t), world, u => V.Tried.say(more, js, room, u => V.Say.unknown{hs}), Ctx.Is(Kn.Holds(Con{t, more}, i, js, ks)), e,
        h => ew => here(t, i, js, ks, more, world, hc, hg(h), ew),
        e2 => Fo.or_r(Kn.Holds.at(t, i, js, ks), Kn.Holds(more, i, js, ks), says(more, i, js, ks, room, world, hc, hs, e2)))

def asks(+i: D.Instance, +names: Nm.Trie<Bool>, +bad: List<&2, Sl.Hint>, +whole: Bool, +t: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +js: R.Names(), +ks: R.Names(), +world: Ctx.World(), +hc: Closed(i, world, ks), +ok: Sp.Tried.Ok(i, t),
  e: Lists(V.Ask.say(V.Ask.goals{js}, i, names, bad, whole, t, more, turns, room), world)) -> Ctx.Is(Kn.Holds(Con{t, more}, i, js, ks)):
  +g = V.Glance.get(t, Sl.Instance.open(i), names, bad, js)
  step(V.Known.all(js, V.Tried.parts(t), V.Tried.ones(t)), room, V.Tried.world(t), world, u => V.Goals.say(g, i, names, whole, V.Tried.world(t), more, turns, room, js), Ctx.Is(Kn.Holds(Con{t, more}, i, js, ks)), e,
    h => ew => here(t, i, js, ks, more, world, hc, Fo.parts_say(t, js, h), ew),
    e2 => goals(g, i, names, whole, t, more, turns, room, js, ks, world, hc, h => Fo.look_clear(t, i, Sl.Instance.open(i), names, bad, js, ok, h), e2))

# a question with an answer has only names of the book
def named_if(m: Maybe<&2, V.Misnamed>, +asked: List<&2, D.Asked>, -tag: Contract.Tag, +ns: R.Names(), -i: D.Instance, -bad: List<&2, Sl.Hint>, -whole: Bool, -t: V.Tried, -more: List<&2, V.Tried>, -turns: List<&2, V.Turn>, -room: Bool, -world: Ctx.World(),
  em: {V.Asked.bad(asked, V.Names.of(ns)) == m : Maybe<&2, V.Misnamed>}, e: Lists(V.Ask.say(V.Ask.rest(m, asked, tag), i, V.Names.of(ns), bad, whole, t, more, turns, room), world)) -> Ctx.Is(Th.Names.within(Sl.Asked.names(asked), ns)):
  match m:
    case None{}:
      Ka.bad_named(asked, ns, em)
    case Some{b}:
      Fo.not_found(Ctx.Is(Th.Names.within(Sl.Asked.names(asked), ns)), [V.Misnamed.hint(b, None{})], Some{world}, e)

def named(q: D.Question, +ns: R.Names(), -i: D.Instance, -bad: List<&2, Sl.Hint>, -whole: Bool, -t: V.Tried, -more: List<&2, V.Tried>, -turns: List<&2, V.Turn>, -room: Bool, -world: Ctx.World(),
  e: Lists(V.Ask.say(V.Question.ask(q, V.Names.of(ns)), i, V.Names.of(ns), bad, whole, t, more, turns, room), world)) -> Ctx.Is(Th.Names.within(Sl.Question.names(q), ns)):
  match q:
    case D.Question{+asked, tag}:
      named_if(V.Asked.bad(asked, V.Names.of(ns)), asked, tag, ns, i, bad, whole, t, more, turns, room, world, {==}, e)

# the book has each def that the question names
def Listed(+i: D.Instance, q: D.Question) -> Data:
  Ctx.Is(Th.Names.within(Sl.Question.names(q), Sl.Defs.names(Sl.Instance.book(i))))

def known_go(+i: D.Instance, c: V.Compiled, r: Sp.Represents(c, i), +q: D.Question, +ks: R.Names(), +room: Bool, +world: Ctx.World(), hq: Ctx.Is(Sl.Question.within(q, ks)), hc: Closed(i, world, ks), e: Lists(V.Say.of(c, q, room), world), r2: Sp.Represents(c, i)) -> Sp.And<Listed(i, q), Kn.Known<c, i, Ka.Question.names(q), ks>>:
  match c r:
    case V.Compiled{+j, +names, +bad, +whole, _, +t, +more, +turns} Sp.Compiled.Of{+ei, +en, _, _, _, _, +tt, _, _}:
      +ns = Sl.Defs.names(Sl.Instance.book(i))
      +js = Ka.Question.names(q)
      +e1 : Lists(V.Ask.say(V.Question.ask(q, V.Names.of(ns)), i, V.Names.of(ns), bad, whole, t, more, turns, room), world) =
        (%en : Lists(V.Ask.say(V.Question.ask(q, _), i, _, bad, whole, t, more, turns, room), world); %ei : Lists(V.Ask.say(V.Question.ask(q, names), _, names, bad, whole, t, more, turns, room), world); e)
      +hb = named(q, ns, i, bad, whole, t, more, turns, room, world, e1)
      Sp.And{hb, Kn.Known{r2, Ka.listed_in(q, ns, hb), asks(i, V.Names.of(ns), bad, whole, t, more, turns, room, js, ks, world, hc, tt,
        (%Ka.question_asks(q, ks, ns, hq, hb) : Lists(V.Ask.say(_, i, V.Names.of(ns), bad, whole, t, more, turns, room), world); e1))}}

def known_at(+i: D.Instance, +c: V.Compiled, +r: Sp.Represents(c, i), +q: D.Question, +ks: R.Names(), +room: Bool, +world: Ctx.World(), hq: Ctx.Is(Sl.Question.within(q, ks)), hc: Closed(i, world, ks), e: Lists(V.Say.of(c, q, room), world)) -> Sp.And<Listed(i, q), Kn.Known<c, i, Ka.Question.names(q), ks>>:
  known_go(i, c, r, q, ks, room, world, hq, hc, e, r)

# The changes, one by one
# -----------------------

def KnownKept(-X: Type, k: F.Kept<X>, i: D.Instance, js: R.Names(), ks: R.Names()) -> Data:
  match k:
    case F.Kept{c, _, _}:
      Kn.Known<c, i, js, ks>

def kept_step(~X: Type, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, k: F.Kept<X>, +i: D.Instance, +x: Sl.Change, +js: R.Names(), +ks: R.Names(), hj: Ctx.Is(Th.Names.within(js, ks)), hn: {Th.Names.has(ks, Sl.Change.name(x)) == False{} : Bool}, h: KnownKept(X, k, i, js, ks)) ->
  KnownKept(X, F.Solver.edit(~X, ~edit, k, x), Sl.Instance.change(i, x), js, ks):
  match k:
    case F.Kept{+c, held, _}:
      Kn.known_step(c, i, x, js, ks, hj, hn, h)

def is_found(v: Contract.Verdict) -> Bool:
  match v:
    case Contract.Verdict.Found{}:
      True{}
    case _:
      False{}

def sure_found() -> Sl.Sure(Contract.Verdict.Found{}):
  e => K.ft(Empty, Equal.cong(Contract.Verdict, Bool, v => is_found(v), Contract.Verdict.Found{}, Contract.Verdict.Unknown{}, e))

def found_free(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, k: F.Kept<X>, +i: D.Instance, +q: D.Question, +ks: R.Names(), +hq: Ctx.Is(Sl.Question.within(q, ks)), hl: Listed(i, q), h: KnownKept(X, k, i, Ka.Question.names(q), ks)) -> Fr.Free(~X, ~make, ~edit, ~propose, ~steps, k, q, Sl.News.verdict{Contract.Verdict.Found{}}):
  match k:
    case F.Kept{+c, held, st}:
      Fr.free(~X, ~make, ~edit, ~propose, ~steps, c, held, st, q, Sl.News.verdict{Contract.Verdict.Found{}}, sure_found(), True{}, Kn.known_found(c, i, q, ks, True{}, hq, hl, h))

def not_has(b: Bool, h: Ctx.Is(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def listed_step(+i: D.Instance, +q: D.Question, +x: Sl.Change, hl: Listed(i, q), hn: {Th.Names.has(Sl.Question.names(q), Sl.Change.name(x)) == False{} : Bool}) -> Listed(Sl.Instance.change(i, x), q):
  Kp.all_named(Sl.Question.names(q), Sl.Instance.book(i), Sl.Change.name(x), Sl.Instance.book(Sl.Instance.change(i, x)), Kn.changed(i, x), Sl.Question.names(q), hn, O.in_self(Sl.Question.names(q)), hl)

def after(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, cs: List<&2, Sl.Change>, k: F.Kept<X>, +i: D.Instance, +q: D.Question, +ks: R.Names(), +hq: Ctx.Is(Sl.Question.within(q, ks)), +ha: Ctx.Is(Sl.Changes.apart(cs, ks)), +hn: Ctx.Is(Sl.Changes.apart(cs, Sl.Question.names(q))), +hl: Listed(i, q), h: KnownKept(X, k, i, Ka.Question.names(q), ks)) ->
  Sl.After(F.Kept<X>, cs, k, c => change => F.Solver.edit(~X, ~edit, c, change), d => Fr.Free(~X, ~make, ~edit, ~propose, ~steps, d, q, Sl.News.verdict{Contract.Verdict.Found{}})):
  match cs:
    case Nil{}:
      d => e => (%Equal.sym(F.Kept<X>, d, k, e) : Fr.Free(~X, ~make, ~edit, ~propose, ~steps, _, q, Sl.News.verdict{Contract.Verdict.Found{}}); found_free(~X, ~make, ~edit, ~propose, ~steps, k, i, q, ks, hq, hl, h))
    case Con{+x, +rest}:
      d => e => after(~X, ~make, ~edit, ~propose, ~steps, rest, d, Sl.Instance.change(i, x), q, ks, hq, K.and.r(Bool.not(Th.Names.has(ks, Sl.Change.name(x))), Sl.Changes.apart(rest, ks), ha),
        K.and.r(Bool.not(Th.Names.has(Sl.Question.names(q), Sl.Change.name(x))), Sl.Changes.apart(rest, Sl.Question.names(q)), hn), listed_step(i, q, x, hl, not_has(Th.Names.has(Sl.Question.names(q), Sl.Change.name(x)), K.and.l(Bool.not(Th.Names.has(Sl.Question.names(q), Sl.Change.name(x))), Sl.Changes.apart(rest, Sl.Question.names(q)), hn))),
        (%Equal.sym(F.Kept<X>, d, F.Solver.edit(~X, ~edit, k, x), e) : KnownKept(X, _, Sl.Instance.change(i, x), Ka.Question.names(q), ks);
         kept_step(~X, ~edit, k, i, x, Ka.Question.names(q), ks, Ka.question_in(q, ks, hq), not_has(Th.Names.has(ks, Sl.Change.name(x)), K.and.l(Bool.not(Th.Names.has(ks, Sl.Change.name(x))), Sl.Changes.apart(rest, ks), ha)), h)))

# The page
# --------

def listed(+d: V.Compiled, +batch: List<&2, D.Question>, +next: Nat, +limits: Contract.Limits, +at: Nat, +q: D.Question, eq: P.At(batch, at, q), +world: Ctx.World(), w: Sp.Witnesses<P.The(d, D.Questions.drop(next, batch), next, limits), at, world>) ->
  Lists(V.Say.of(d, q, P.Limits.room(limits)), world):
  match w:
    case Sp.Witnesses{e}:
      Fr.same_question(batch, d, P.Limits.room(limits), at, V.Say.found{Some{world}}, q, eq, Rw.of_page(P.Limits.m(limits), batch, next, at, d, P.Limits.room(limits), V.Say.found{Some{world}}, e))

def rep(-i: D.Instance, -c: V.Compiled, -fuel: U32, -c2: V.Compiled, -fuel2: U32, w: Rw.Went<i, c, fuel, c2, fuel2>) -> Sp.Represents(c2, i):
  match w:
    case Rw.Went{r, _, _}:
      r

def After(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, k: F.Kept<X>, +q: D.Question, +changes: List<&2, Sl.Change>) -> Type:
  Sl.After(F.Kept<X>, changes, k, c => change => F.Solver.edit(~X, ~edit, c, change), d => Fr.Free(~X, ~make, ~edit, ~propose, ~steps, d, q, Sl.News.verdict{Contract.Verdict.Found{}}))

def Then(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, q: D.Question, Listed: Ctx.World() -> Type, k: F.Kept<X>) -> Type:
  +q = q
  @world: Ctx.World() -> Listed(world) -> @ks: R.Names() -> @changes: List<&2, Sl.Change> -> Ctx.Is(Sl.Question.within(q, ks)) -> Closed(i, world, ks) -> Ctx.Is(Sl.Changes.apart(changes, ks)) -> Ctx.Is(Sl.Changes.apart(changes, Sl.Question.names(q))) -> After(~X, ~make, ~edit, ~propose, ~steps, k, q, changes)

def keeps_go(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, -d: V.Compiled, +c: V.Compiled, held: P.Held(X), st: V.Stay, +q: D.Question, +ks: R.Names(), +changes: List<&2, Sl.Change>, +hq: Ctx.Is(Sl.Question.within(q, ks)), ha: Ctx.Is(Sl.Changes.apart(changes, ks)), hn: Ctx.Is(Sl.Changes.apart(changes, Sl.Question.names(q))),
  e: {c == d : V.Compiled}, h: Sp.And<Listed(i, q), Kn.Known<d, i, Ka.Question.names(q), ks>>) -> After(~X, ~make, ~edit, ~propose, ~steps, F.Kept{c, held, st}, q, changes):
  match h:
    case Sp.And{hl, h}:
      after(~X, ~make, ~edit, ~propose, ~steps, changes, F.Kept{c, held, st}, i, q, ks, hq, ha, hn, hl, (%Equal.sym(V.Compiled, c, d, e) : Kn.Known<_, i, Ka.Question.names(q), ks>; h))

def keeps(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +batch: List<&2, D.Question>, +d: V.Compiled, +next: Nat, +limits: Contract.Limits, +at: Nat, +q: D.Question, eq: P.At(batch, at, q), +r: Sp.Represents(d, i), s2: F.Session<X>, nx: Rw.Next(X, batch, d, s2), k: F.Kept<X>, -left: List<&2, D.Question>,
  e: {F.Solver.end(~X, s2) == Tuple{k, left} : F.Kept<X> & List<&2, D.Question>}, +world: Ctx.World(), l: Sp.Witnesses<P.The(d, D.Questions.drop(next, batch), next, limits), at, world>, +ks: R.Names(), +changes: List<&2, Sl.Change>, +hq: Ctx.Is(Sl.Question.within(q, ks)), hc: Closed(i, world, ks), ha: Ctx.Is(Sl.Changes.apart(changes, ks)), hn: Ctx.Is(Sl.Changes.apart(changes, Sl.Question.names(q)))) ->
  After(~X, ~make, ~edit, ~propose, ~steps, k, q, changes):
  match k:
    case F.Kept{+c, held, st}:
      keeps_go(~X, ~make, ~edit, ~propose, ~steps, i, d, c, held, st, q, ks, changes, hq, ha, hn, Equal.sym(V.Compiled, d, c, Fr.back_c(~X, s2, batch, d, c, held, st, left, nx, e)), known_at(i, d, r, q, ks, P.Limits.room(limits), world, hq, hc, listed(d, batch, next, limits, at, q, eq, world, l)))

def page(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, s: F.Session<X>, h: Sp.Session.Serves(X, s, i, batch, implied), +fuel: U32, +limits: Contract.Limits) ->
  Sl.Said.Then.Of(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, Sl.News.verdict{Contract.Verdict.Found{}}, batch, F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, s, fuel, limits), q => Listed => k => Then(~X, ~make, ~edit, ~propose, ~steps, i, q, Listed, k)):
  Wt.page(~X, ~make, ~edit, ~propose, ~steps, s, i, batch, implied, h, fuel, limits, x => Sl.Said.Then.Of(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, Sl.News.verdict{Contract.Verdict.Found{}}, batch, x, q => Listed => k => Then(~X, ~make, ~edit, ~propose, ~steps, i, q, Listed, k)),
    c => again => +next => r => _ => +c2 => fuel2 => w => s2 => done => nx => _ => +at => +q => +eq => t => k => left => e => +world => l => +ks => +changes => +hq => hc => ha => hn =>
      keeps(~X, ~make, ~edit, ~propose, ~steps, i, batch, c2, next, limits, at, q, eq, rep(i, c, fuel, c2, fuel2, w), s2, nx, k, left, e, world, l, ks, changes, hq, hc, ha, hn))

# Law.Keeps, for any proposer
def law_keeps(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32) -> Sl.Law.Keeps(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, c => change => F.Solver.edit(~X, ~edit, c, change)):
  +i => +batch => implied => s => h => +fuel => +limits => page(~X, ~make, ~edit, ~propose, ~steps, i, batch, implied, s, h, fuel, limits)
