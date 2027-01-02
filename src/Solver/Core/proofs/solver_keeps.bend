import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../solver_contract/spec.bend as Contract
import ../../spec.bend as D
import ../solver_laws.bend as Sl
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
import ../../../Shared/proofs/split.bend as By
import ./maker.bend as Mk
import ../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te

# Law.Keeps
# =========
#
# A page lists a witness for a question. Then the question's names are proven in one of the worlds of the compiled
# instance, which is the witness. When ks is closed there, no change of a def out of ks takes this away.

def World() -> Data:
  List<&2, Bk.Term>

def Closed(+i: D.Instance, +w: World(), +ks: R.Names()) -> Data:
  K.Yes(Sl.Defs.within(Te.keep.fill(i, w, ks), ks))

def Lists(y: V.Say, w: World()) -> Data:
  {y == V.Say.found{Some{w}} : V.Say}

# From the answer to what is known
# --------------------------------

def step(b: Bool, +room: Bool, +w: World(), -world: World(), -rest: Unit -> V.Say, -G: Data, e: Lists(V.Say.if(b, room, w, rest), world), one: K.Yes(b) -> {w == world : World()} -> G, go: Lists(rest(Unit{}), world) -> G) -> G:
  match b:
    case True{}:
      one({==}, M.told_eq(room, w, world, (%e : {Fo.Say.told(V.Say.found{V.Told.of(room, w)}) == Fo.Say.told(_) : Maybe<&2, World()>}; {==})))
    case False{}:
      go(e)

def here(+t: V.Tried, +i: D.Instance, +js: R.Names(), +ks: R.Names(), +more: List<&2, V.Tried>, +world: World(), hc: Closed(i, world, ks), h: K.Yes(V.Tried.has(t, js)), ew: {V.Tried.world(t) == world : World()}) -> K.Yes(Kn.Holds(Con{t, more}, i, js, ks)):
  Bo.or.l(Kn.Holds.at(t, i, js, ks), Kn.Holds(more, i, js, ks), {\{V.Tried: w => x => ps => os => fs => _ => _ => h2 => hc2 => K.and.i(Bool.or(V.Known.all(js, ps, os), Te.clear.part(fs, js, x)), Sl.Defs.within(Te.keep.fill(i, w, ks), ks), h2, hc2); \{}} : @t2: V.Tried -> @h2: K.Yes(V.Tried.has(t2, js)) -> @hc2: Closed(i, V.Tried.world(t2), ks) -> K.Yes(Kn.Holds.at(t2, i, js, ks))}(t, h, (%Equal.sym(World(), V.Tried.world(t), world, ew) : Closed(i, _, ks); hc)))

def says(ts: List<&2, V.Tried>, +i: D.Instance, +js: R.Names(), +ks: R.Names(), +room: Bool, +world: World(), +hc: Closed(i, world, ks), -hs: List<&2, Sl.Hint>, e: Lists(V.Tried.say(ts, js, room, u => V.Say.unknown{hs}), world)) -> K.Yes(Kn.Holds(ts, i, js, ks)):
  match ts:
    case Nil{}:
      Fo.not_found(K.Yes(False{}), hs, Some{world}, e)
    case Con{+t, +more}:
      step(V.Tried.has(t, js), room, V.Tried.world(t), world, u => V.Tried.say(more, js, room, u => V.Say.unknown{hs}), K.Yes(Kn.Holds(ts, i, js, ks)), e,
        h => ew => here(t, i, js, ks, more, world, hc, h, ew),
        e2 => Bo.or.r(Kn.Holds.at(t, i, js, ks), Kn.Holds(more, i, js, ks), says(more, i, js, ks, room, world, hc, hs, e2)))

# the book has each def that the question names
def Listed(+i: D.Instance, q: D.Question) -> Data:
  K.Yes(Th.Names.within(Sl.Question.names(q), Te.names.book(i)))

# The changes, one by one
# -----------------------

def KnownKept(-X: Type, k: F.Kept<X>, i: D.Instance, js: R.Names(), ks: R.Names()) -> Data:
  match k:
    case F.Kept{c, _, _}:
      Kn.Known<c, i, js, ks>

def kept_step(~X: Type, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, k: F.Kept<X>, +i: D.Instance, +x: Sl.Change, +js: R.Names(), +ks: R.Names(), hj: K.Yes(Th.Names.within(js, ks)), hn: K.No(Th.Names.has(ks, Sl.Change.name(x))), h: KnownKept(X, k, i, js, ks)) ->
  KnownKept(X, F.Solver.edit(~X, ~edit, k, x), Sl.Instance.change(i, x), js, ks):
  match k:
    case F.Kept{+c, _, _}:
      Kn.known_step(c, i, x, js, ks, hj, hn, h)

def is_found(v: Contract.Verdict) -> Bool:
  match v:
    case Contract.Verdict.Found{}:
      True{}
    case _:
      False{}

def found_free(~X: Type, ~ma: Mk.Maker<X>, k: F.Kept<X>, +i: D.Instance, +q: D.Question, +ks: R.Names(), +hq: K.Yes(Sl.Question.within(q, ks)), hl: Listed(i, q), h: KnownKept(X, k, i, Ka.Question.names(q), ks)) -> Fr.Free(~X, ~ma, k, q, Sl.News.verdict{Contract.Verdict.Found{}}):
  match k:
    case F.Kept{+c, held, st}:
      Fr.free(~X, ~ma, c, held, st, q, Sl.News.verdict{Contract.Verdict.Found{}}, e => K.ft(Empty, (%e : {is_found(Contract.Verdict.Found{}) == is_found(_) : Bool}; {==})), True{}, Kn.known_found(c, i, q, ks, True{}, hq, hl, h))

def after(~X: Type, ~ma: Mk.Maker<X>, cs: List<&2, Sl.Change>, k: F.Kept<X>, +i: D.Instance, +q: D.Question, +ks: R.Names(), +hq: K.Yes(Sl.Question.within(q, ks)), +ha: K.Yes(Sl.Changes.apart(cs, ks)), +hn: K.Yes(Sl.Changes.apart(cs, Sl.Question.names(q))), +hl: Listed(i, q), h: KnownKept(X, k, i, Ka.Question.names(q), ks)) ->
  Sl.After(F.Kept<X>, cs, k, c => change => F.Solver.edit(~X, ~Mk.edit(X, ma), c, change), d => Fr.Free(~X, ~ma, d, q, Sl.News.verdict{Contract.Verdict.Found{}})):
  match cs:
    case Nil{}:
      d => e => (%Equal.sym(F.Kept<X>, d, k, e) : Fr.Free(~X, ~ma, _, q, Sl.News.verdict{Contract.Verdict.Found{}}); found_free(~X, ~ma, k, i, q, ks, hq, hl, h))
    case Con{+x, +rest}:
      +t2 = Sl.Change.name(x)
      +t1 = Sl.Question.names(q)
      d => e => after(~X, ~ma, rest, d, Sl.Instance.change(i, x), q, ks, hq, K.and.r(Bool.not(Th.Names.has(ks, t2)), Sl.Changes.apart(rest, ks), ha),
        K.and.r(Bool.not(Th.Names.has(t1, t2)), Sl.Changes.apart(rest, t1), hn), Kp.all_named(t1, Sl.Instance.book(i), t2, Te.book.change(i, x), Kn.changed(i, x), t1, K.not_has(Th.Names.has(t1, t2), K.and.l(Bool.not(Th.Names.has(t1, t2)), Sl.Changes.apart(rest, t1), hn)), O.in_self(t1), hl),
        (%Equal.sym(F.Kept<X>, d, F.Solver.edit(~X, ~Mk.edit(X, ma), k, x), e) : KnownKept(X, _, Sl.Instance.change(i, x), Ka.Question.names(q), ks);
         kept_step(~X, ~Mk.edit(X, ma), k, i, x, Ka.Question.names(q), ks, Ka.question_in(q, ks, hq), K.not_has(Th.Names.has(ks, t2), K.and.l(Bool.not(Th.Names.has(ks, t2)), Sl.Changes.apart(rest, ks), ha)), h)))

def After(~X: Type, ~ma: Mk.Maker<X>, k: F.Kept<X>, +q: D.Question, +changes: List<&2, Sl.Change>) -> Type:
  Sl.After(F.Kept<X>, changes, k, c => change => F.Solver.edit(~X, ~Mk.edit(X, ma), c, change), d => Fr.Free(~X, ~ma, d, q, Sl.News.verdict{Contract.Verdict.Found{}}))

def Then(~X: Type, ~ma: Mk.Maker<X>, +i: D.Instance, q: D.Question, Listed: World() -> Type, k: F.Kept<X>) -> Type:
  +q = q
  @world: World() -> Listed(world) -> @ks: R.Names() -> @changes: List<&2, Sl.Change> -> K.Yes(Sl.Question.within(q, ks)) -> Closed(i, world, ks) -> K.Yes(Sl.Changes.apart(changes, ks)) -> K.Yes(Sl.Changes.apart(changes, Sl.Question.names(q))) -> After(~X, ~ma, k, q, changes)

def keeps_go(~X: Type, ~ma: Mk.Maker<X>, +i: D.Instance, -d: V.Compiled, +c: V.Compiled, held: P.Held(X), st: V.Stay, +q: D.Question, +ks: R.Names(), +changes: List<&2, Sl.Change>, +hq: K.Yes(Sl.Question.within(q, ks)), ha: K.Yes(Sl.Changes.apart(changes, ks)), hn: K.Yes(Sl.Changes.apart(changes, Sl.Question.names(q))),
  e: {c == d : V.Compiled}, h: Sp.And<Listed(i, q), Kn.Known<d, i, Ka.Question.names(q), ks>>) -> After(~X, ~ma, F.Kept{c, held, st}, q, changes):
  match h:
    case Sp.And{hl, h}:
      after(~X, ~ma, changes, F.Kept{c, held, st}, i, q, ks, hq, ha, hn, hl, (%Equal.sym(V.Compiled, c, d, e) : Kn.Known<_, i, Ka.Question.names(q), ks>; h))

def known_at(+i: D.Instance, +c: V.Compiled, +r: Sp.Represents(c, i), +q: D.Question, +ks: R.Names(), +room: Bool, +world: World(), hq: K.Yes(Sl.Question.within(q, ks)), +hc: Closed(i, world, ks), e: Lists(V.Say.of(c, q, room), world)) -> Sp.And<Listed(i, q), Kn.Known<c, i, Ka.Question.names(q), ks>>:
  {\{V.Compiled: _ => +names => +bad => +whole => _ => +t => +more => +turns => \{Sp.Compiled.Of: +ei => +en => _ => _ => _ => _ => +tt => _ => _ => e5 => r22 => (+ns = Sl.Defs.names(Sl.Instance.book(i)); +js = Ka.Question.names(q); +e1 : Lists(V.Ask.say(V.Question.ask(q, V.Names.of(ns)), i, V.Names.of(ns), bad, whole, t, more, turns, room), world) = (%en : Lists(V.Ask.say(V.Question.ask(q, _), i, _, bad, whole, t, more, turns, room), world); %ei : Lists(V.Ask.say(V.Question.ask(q, names), _, names, bad, whole, t, more, turns, room), world); e5); +hb = {\{D.Question: +asked => tag => e4 => By.maybe.of(V.Misnamed, V.Asked.bad(asked, V.Names.of(ns)), m => @e23: Lists(V.Ask.say(V.Ask.rest(m, asked, tag), i, V.Names.of(ns), bad, whole, t, more, turns, room), world) -> K.Yes(Th.Names.within(Sl.Asked.names(asked), ns)), em => e23 => Ka.bad_named(asked, ns, em), b => em => e23 => Fo.not_found(K.Yes(Th.Names.within(Sl.Asked.names(asked), ns)), [V.Misnamed.hint(b, None{})], Some{world}, e23))(e4); \{}} : @q2: D.Question -> @e4: Lists(V.Ask.say(V.Question.ask(q2, V.Names.of(ns)), i, V.Names.of(ns), bad, whole, t, more, turns, room), world) -> K.Yes(Th.Names.within(Sl.Question.names(q2), ns))}(q, e1); Sp.And{hb, Kn.Known{r22, Ka.listed_in(q, ns, hb), (+g = V.Glance.get(t, Sl.Instance.open(i), V.Names.of(ns), bad, js); step(V.Known.all(js, V.Tried.parts(t), V.Tried.ones(t)), room, V.Tried.world(t), world, u => V.Goals.say(g, i, V.Names.of(ns), whole, V.Tried.world(t), more, turns, room, js), K.Yes(Kn.Holds(Con{t, more}, i, js, ks)), (%Ka.question_asks(q, ks, ns, hq, hb) : Lists(V.Ask.say(_, i, V.Names.of(ns), bad, whole, t, more, turns, room), world); e1), h => ew => here(t, i, js, ks, more, world, hc, Fo.parts_say(t, js, h), ew), e2 => {\{V.Glance: _ => +clear => +hints => hg2 => e3 => (+hs = V.Goals.put(Bool.and(whole, Bool.and(V.Names.are_once(js, V.Names.of(ns)), V.Names.within(js, Sl.Instance.open(i)))), i, V.Turns.hints(turns, js, hints)); step(clear, room, V.Tried.world(t), world, u2 => V.Tried.say(more, js, room, u2 => V.Say.unknown{hs}), K.Yes(Kn.Holds(Con{t, more}, i, js, ks)), e3, h2 => ew2 => here(t, i, js, ks, more, world, hc, hg2(h2), ew2), e22 => Bo.or.r(Kn.Holds.at(t, i, js, ks), Kn.Holds(more, i, js, ks), says(more, i, js, ks, room, world, hc, hs, e22)))); \{}} : @g2: V.Glance -> @hg2: (K.Yes(Fo.Glance.clear(g2)) -> K.Yes(V.Tried.has(t, js))) -> @e3: Lists(V.Goals.say(g2, i, V.Names.of(ns), whole, V.Tried.world(t), more, turns, room, js), world) -> K.Yes(Kn.Holds(Con{t, more}, i, js, ks))}(g, h => Fo.look_clear(t, i, Sl.Instance.open(i), V.Names.of(ns), bad, js, tt, h), e2)))}}); \{}}; \{}} : @c2: V.Compiled -> @r3: Sp.Represents(c2, i) -> @e5: Lists(V.Say.of(c2, q, room), world) -> @r22: Sp.Represents(c2, i) -> Sp.And<Listed(i, q), Kn.Known<c2, i, Ka.Question.names(q), ks>>}(c, r, e, r)

def keeps(~X: Type, ~ma: Mk.Maker<X>, +i: D.Instance, +batch: List<&2, D.Question>, +d: V.Compiled, +next: Nat, +limits: Contract.Limits, +at: Nat, +q: D.Question, eq: P.At(batch, at, q), +r: Sp.Represents(d, i), s2: F.Session<X>, nx: Rw.Next(X, batch, d, s2), k: F.Kept<X>, -left: List<&2, D.Question>,
  e: {F.Solver.end(~X, s2) == Tuple{k, left} : F.Kept<X> & List<&2, D.Question>}, +world: World(), l: Sp.Witnesses<P.The(d, D.Questions.drop(next, batch), next, limits), at, world>, +ks: R.Names(), +changes: List<&2, Sl.Change>, +hq: K.Yes(Sl.Question.within(q, ks)), hc: Closed(i, world, ks), ha: K.Yes(Sl.Changes.apart(changes, ks)), hn: K.Yes(Sl.Changes.apart(changes, Sl.Question.names(q)))) ->
  After(~X, ~ma, k, q, changes):
  match k:
    case F.Kept{+c, held, st}:
      keeps_go(~X, ~ma, i, d, c, held, st, q, ks, changes, hq, ha, hn, Equal.sym(V.Compiled, d, c, Fr.back_c(~X, s2, batch, d, c, held, st, left, nx, e)), known_at(i, d, r, q, ks, P.Limits.room(limits), world, hq, hc, {\{Sp.Witnesses: e2 => Fr.same_question(batch, d, P.Limits.room(limits), at, V.Say.found{Some{world}}, q, eq, Rw.of_page(P.Limits.m(limits), batch, next, at, d, P.Limits.room(limits), V.Say.found{Some{world}}, e2)); \{}} : @w2: Sp.Witnesses<P.The(d, D.Questions.drop(next, batch), next, limits), at, world> -> Lists(V.Say.of(d, q, P.Limits.room(limits)), world)}(l)))

# Law.Keeps, for any proposer
def law_keeps(~X: Type, ~ma: Mk.Maker<X>) -> Sl.Law.Keeps(Mk.solver(~X, ~ma), V.Page.rows, c => change => F.Solver.edit(~X, ~Mk.edit(X, ma), c, change)):
  +i => +batch => implied => s => h => +fuel => +limits => Wt.page.of(~X, ~ma, s, i, batch, implied, h, fuel, limits, x => Sl.Said.Then.Of(Mk.solver(~X, ~ma), V.Page.rows, Sl.News.verdict{Contract.Verdict.Found{}}, batch, x, q => Listed => k => Then(~X, ~ma, i, q, Listed, k)), c => again => +next => r => _ => +c2 => fuel2 => w => s2 => done => nx => _ => +at => +q => +eq => t => k => left => e => +world => l => +ks => +changes => +hq => hc => ha => hn => keeps(~X, ~ma, i, batch, c2, next, limits, at, q, eq, {\{Rw.Went: r2 => _ => _ => r2; \{}} : @w2: Rw.Went<i, c, fuel, c2, fuel2> -> Sp.Represents(c2, i)}(w), s2, nx, k, left, e, world, l, ks, changes, hq, hc, ha, hn))
