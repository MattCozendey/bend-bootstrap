import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../solver_contract/spec.bend as Contract
import ../../spec.bend as D
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ./solver_check.bend as Ck
import ./solver_found.bend as F
import ./solver_page.bend as P
import ./solver_rows.bend as Rw
import ./solver_went.bend as Wt
import ../search.bend as Se
import ../../../Shared/proofs/split.bend as By
import ./maker.bend as Mk
import ./terms.bend as Te

# A found has a body for each hole: Law.Bodies
# ============================================

# The names of the book
# ---------------------

def name_put(b: Bool, +j: F.Name(), +k: F.Name(), +x: Bool, +s: Nm.Trie<Bool>, -r: Bool, ih: {Y.Marks.has(k, s) == r : Bool}, +e: {Sd.Name.is_eq(j, k) == b : Bool}) ->
  {Y.Marks.has(k, Nm.Trie.set(Bool, j, Some{x}, s)) == Bool.or(b, r) : Bool}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {Y.Marks.has(_, Nm.Trie.set(Bool, j, Some{x}, s)) == b : Bool}
      %Np.get.same(Bool, j, Some{x}, s) : {Ck.is_marked(Nm.Trie.get(Bool, j, Nm.Trie.set(Bool, j, Some{x}, s))) == Ck.is_marked(_) : Bool}
      {==}
    case False{}:
      %ih : {Y.Marks.has(k, Nm.Trie.set(Bool, j, Some{x}, s)) == _ : Bool}
      %Np.get.other(Bool, k, j, Some{x}, s, Np.name.sym(j, k, e)) : {Ck.is_marked(Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, j, Some{x}, s))) == Ck.is_marked(_) : Bool}
      {==}

def named(ks: F.Names(), +k: F.Name()) -> {Y.Marks.has(k, V.Names.of(ks)) == Th.Names.has(ks, k) : Bool}:
  match ks:
    case Nil{}:
      Ck.marks_empty(k)
    case Con{+j, +rest}:
      name_put(Sd.Name.is_eq(j, k), j, k, Y.Marks.has(j, V.Names.of(rest)), V.Names.of(rest), Th.Names.has(rest, k), named(rest, k), {==})

# no name of the question is misnamed
def Good(bad: Maybe<&2, V.Misnamed>) -> Data:
  {bad == None{} : Maybe<&2, V.Misnamed>}

def known(asked: List<&2, D.Asked>, +ks: F.Names(), h: Good(V.Asked.bad(asked, V.Names.of(ks)))) -> K.Yes(Sl.Asked.Known(asked, ks)):
  match asked:
    case Nil{}:
      {==}
    case Con{D.Asked{D.Position{+k, _}, _}, +rest}:
      -t1 = V.Asked.bad(rest, V.Names.of(ks))
      {\{Sp.And: a2 => b => (%Equal.sym(Bool, Th.Names.has(ks, k), True{}, (%named(ks, k) : K.Yes(_); a2)) : K.Yes(Bool.and(_, Sl.Asked.Known(rest, ks))); known(rest, ks, b)); \{}} : @x2: Sp.And<K.Yes(Ck.is_marked(Nm.Trie.get(Bool, k, V.Names.of(ks)))), Good(t1)> -> K.Yes(Bool.and(Th.Names.has(ks, k), Sl.Asked.Known(rest, ks)))}(By.maybe(Bool, Nm.Trie.get(Bool, k, V.Names.of(ks)), m => @h2: Good(V.Name.missing(m, k, t1)) -> Sp.And<K.Yes(Ck.is_marked(m)), Good(t1)>, h2 => K.ft(Sp.And<K.Yes(False{}), Good(t1)>, (%h2 : {Maybe.is_some(&2, V.Misnamed, Some{V.Misnamed{False{}, k}}) == Maybe.is_some(&2, V.Misnamed, _) : Bool}; {==})), _ => h2 => Sp.And{{==}, h2})(h))

def question_known(q: D.Question, +i: D.Instance, -names: Nm.Trie<Bool>, -ks: F.Names(), en: {names == V.Names.of(Te.names.book(i)) : Nm.Trie<Bool>}, ea: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}) -> Sl.Question.Known(i, q):
  match q:
    case D.Question{+asked, +r}:
      +ea2 : {V.Question.ask(q, V.Names.of(Te.names.book(i))) == V.Ask.goals{ks} : V.Ask} = (%en : {V.Question.ask(q, _) == V.Ask.goals{ks} : V.Ask}; ea)
      known(asked, Te.names.book(i), {\{Some: +m2 => e2 => F.not_goals(Good(Some{m2}), V.Ask.bad{m2}, ks, e2, {==}); \{None: e2 => {==}; \{}}} : @m3: Maybe<&2, V.Misnamed> -> @e2: {V.Ask.rest(m3, asked, r) == V.Ask.goals{ks} : V.Ask} -> Good(m3)}(V.Asked.bad(asked, V.Names.of(Te.names.book(i))), ea2))

def valid_known(+q: D.Question, +i: D.Instance, -w: List<&2, Bk.Term>, v: F.Valid<i, q, w>) -> Sl.Question.Known(i, q):
  match v:
    case F.Valid{names, en, ks, _, _, _, _, _, ea, _, _, _, _}:
      question_known(q, i, names, ks, en, ea)

# The page
# --------

def World() -> Data:
  List<&2, Bk.Term>

def Say(-p: V.Page, at: Nat, y: V.Say) -> Data:
  {V.Page.at(p, at) == Some{y} : Maybe<&2, V.Say>}

def Bodies(-p: V.Page, i: D.Instance, batch: List<&2, D.Question>, at: Nat) -> Type:
  Sigma<Contract.Asked(D.domain(), batch, at, q => Sl.Question.Known(i, q)), _ => Sigma<List<&2, Bk.Term>, world => Sigma<
    {List.length(&2, Bk.Term, world) == List.length(&2, List<&2, Word(8n)>, Sl.Instance.open(i)) : Nat}, _ => Sp.Witnesses<p, at, world>>>>

def room(+limits: Contract.Limits, h: Sl.Some.Allowed(Contract.Limits.max_witnesses_per_answer(limits))) -> K.Yes(P.Limits.room(limits)):
  %Equal.sym(Bool, U32.is_zero(Contract.Limits.max_witnesses_per_answer(limits)), False{}, h) : K.Yes(Bool.not(_))
  {==}

def is_found(v: Contract.Verdict) -> Bool:
  match v:
    case Contract.Verdict.Found{}:
      True{}
    case _:
      False{}

def with_of(-p: V.Page, +y: V.Say, +c: V.Compiled, +i: D.Instance, -batch: List<&2, D.Question>, -at: Nat, +room: Bool, er: K.Yes(room), e: Say(p, at, y),
  ev: {Sp.Say.verdict(y) == Contract.Verdict.Found{} : Contract.Verdict}, r: Sp.Represents(c, i), x: Rw.Of<batch, c, room, at, y>) -> Bodies(p, i, batch, at):
  match x:
    case Rw.Of{+q, eq, ey}:
      -t1 = Bodies(p, i, batch, at)
      {\{V.Say.found: +told => e2 => ey2 => ev2 => {\{F.Found: +w => v2 => len => et => Tuple{Tuple{q, Tuple{eq, valid_known(q, i, w, v2)}}, Tuple{w, Tuple{len, Sp.Witnesses{(%Equal.sym(Maybe<&2, World()>, Some{w}, told, (%er : {V.Told.of(_, w) == told : Maybe<&2, World()>}; et)) : Say(p, at, V.Say.found{_}); e2)}}}}; \{}} : @x2: F.Found<i, q, room, told> -> t1}(F.found(c, i, q, room, told, ey2, r)); \{V.Say.unknown: _ => e2 => ey2 => ev2 => K.ff(t1, (%ev2 : {is_found(Contract.Verdict.Unknown{}) == is_found(_) : Bool}; {==})); \{}}} : @y2: V.Say -> @e2: Say(p, at, y2) -> @ey2: {V.Say.of(c, q, room) == y2 : V.Say} -> @ev2: {Sp.Say.verdict(y2) == Contract.Verdict.Found{} : Contract.Verdict} -> t1}(y, e, ey, ev)

def went_ok(-i: D.Instance, -c: V.Compiled, -fuel: U32, -c2: V.Compiled, -fuel2: U32, w: Rw.Went<i, c, fuel, c2, fuel2>) -> Sp.Represents(c2, i):
  match w:
    case Rw.Went{r, _, _}:
      r

# each page, for the solver of any proposer
def bodies(~X: Type, ~ma: Mk.Maker<X>, +i: D.Instance, +batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, s: Se.Session<X>, h: Sp.Session.Serves(X, s, i, batch, implied), +fuel: U32, +limits: Contract.Limits,
  +allowed: Sl.Some.Allowed(Contract.Limits.max_witnesses_per_answer(limits))) -> Sl.Bodies.Of(Mk.solver(~X, ~ma), i, batch, Mk.page(~X, ~ma, s, fuel, limits)):
  Wt.page.of(~X, ~ma, s, i, batch, implied, h, fuel, limits, x => Sl.Bodies.Of(Mk.solver(~X, ~ma), i, batch, x),
    c => again => +next => r => n => +c2 => fuel2 => w => s2 => done => n2 => st2 => +at => g => {\{Sp.Gives: +y => +e => ev => with_of(V.Page{next, V.Says.of(P.Limits.m(limits), D.Questions.drop(next, batch), c2, P.Limits.room(limits))}, y, c2, i, batch, at, P.Limits.room(limits), room(limits, allowed), e, ev, went_ok(i, c, fuel, c2, fuel2, w), Rw.of_page(P.Limits.m(limits), batch, next, at, c2, P.Limits.room(limits), y, e)); \{}} : @g2: Sp.Gives<P.The(c2, D.Questions.drop(next, batch), next, limits), at, Contract.Verdict.Found{}> -> Bodies(P.The(c2, D.Questions.drop(next, batch), next, limits), i, batch, at)}(g))

# Law.Bodies, whole
def law_bodies(~X: Type, ~ma: Mk.Maker<X>) -> Sl.Law.Bodies(Mk.solver(~X, ~ma)):
  i => batch => implied => s => h => fuel => limits => allowed => bodies(~X, ~ma, i, batch, implied, s, h, fuel, limits, allowed)
