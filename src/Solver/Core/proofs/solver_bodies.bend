import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../solver_contract/spec.bend as Contract
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ./solver_check.bend as Ck
import ./solver_found.bend as F
import ./solver_page.bend as P
import ./solver_rows.bend as Rw
import ./solver_work.bend as Wk

# A found has a body for each hole: Law.Bodies
# ============================================

# The names of the book
# ---------------------

def name_put(b: Bool, +j: F.Name(), +k: F.Name(), +x: Bool, +s: Nm.Trie<Bool>, -r: Bool, ih: {Y.Marks.has(k, s) == r : Bool}, +e: {Sd.Name.is_eq(j, k) == b : Bool}) ->
  {Y.Marks.has(k, Nm.Trie.set(Bool, j, Some{x}, s)) == Bool.or(b, r) : Bool}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {Y.Marks.has(_, Nm.Trie.set(Bool, j, Some{x}, s)) == True{} : Bool}
      Equal.cong(Maybe<&2, Bool>, Bool, m => Ck.is_marked(m), Nm.Trie.get(Bool, j, Nm.Trie.set(Bool, j, Some{x}, s)), Some{x}, Np.get.same(Bool, j, Some{x}, s))
    case False{}:
      Equal.trans(Bool, Y.Marks.has(k, Nm.Trie.set(Bool, j, Some{x}, s)), Y.Marks.has(k, s), r,
        Equal.cong(Maybe<&2, Bool>, Bool, m => Ck.is_marked(m), Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, j, Some{x}, s)), Nm.Trie.get(Bool, k, s),
          Np.get.other(Bool, k, j, Some{x}, s, Np.name.sym(j, k, e))), ih)

def named(ks: F.Names(), +k: F.Name()) -> {Y.Marks.has(k, V.Names.of(ks)) == Th.Names.has(ks, k) : Bool}:
  match ks:
    case Nil{}:
      Ck.marks_empty(k)
    case Con{+j, +rest}:
      name_put(Sd.Name.is_eq(j, k), j, k, Y.Marks.has(j, V.Names.of(rest)), V.Names.of(rest), Th.Names.has(rest, k), named(rest, k), {==})

# no name of the question is misnamed
def Good(bad: Maybe<&2, V.Misnamed>) -> Data:
  {bad == None{} : Maybe<&2, V.Misnamed>}

def not_good(-G: Type, -m: V.Misnamed, h: Good(Some{m})) -> G:
  K.ft(G, Equal.cong(Maybe<&2, V.Misnamed>, Bool, x => Maybe.is_some(&2, V.Misnamed, x), Some{m}, None{}, h))

def name_good(m: Maybe<&2, Bool>, -k: F.Name(), -rest: Maybe<&2, V.Misnamed>, h: Good(V.Name.bad(m, k, rest))) -> Sp.And<{Ck.is_marked(m) == True{} : Bool}, Good(rest)>:
  match m:
    case Some{False{}}:
      Sp.And{{==}, h}
    case Some{True{}}:
      not_good(Sp.And<{True{} == True{} : Bool}, Good(rest)>, V.Misnamed{True{}, k}, h)
    case None{}:
      not_good(Sp.And<{False{} == True{} : Bool}, Good(rest)>, V.Misnamed{False{}, k}, h)

def both(-a: Bool, -b: Bool, x: {a == True{} : Bool}, y: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, x) : {Bool.and(_, b) == True{} : Bool}
  y

def known_step(+k: F.Name(), +ks: F.Names(), -rest: List<&2, S.Asked>, x: Sp.And<{Ck.is_marked(Nm.Trie.get(Bool, k, V.Names.of(ks))) == True{} : Bool}, Good(V.Asked.bad(rest, V.Names.of(ks)))>,
  ih: Good(V.Asked.bad(rest, V.Names.of(ks))) -> {Sl.Asked.Known(rest, ks) == True{} : Bool}) -> {Bool.and(Th.Names.has(ks, k), Sl.Asked.Known(rest, ks)) == True{} : Bool}:
  match x:
    case Sp.And{a, b}:
      both(Th.Names.has(ks, k), Sl.Asked.Known(rest, ks), (%named(ks, k) : {_ == True{} : Bool}; a), ih(b))

def known(asked: List<&2, S.Asked>, +ks: F.Names(), h: Good(V.Asked.bad(asked, V.Names.of(ks)))) -> {Sl.Asked.Known(asked, ks) == True{} : Bool}:
  match asked:
    case Nil{}:
      {==}
    case Con{S.Asked{S.Position{+k, _}, _}, +rest}:
      known_step(k, ks, rest, name_good(Nm.Trie.get(Bool, k, V.Names.of(ks)), k, V.Asked.bad(rest, V.Names.of(ks)), h), a => known(rest, ks, a))

def goals_good(m: Maybe<&2, V.Misnamed>, +asked: List<&2, S.Asked>, r: Contract.Tag, -ks: F.Names(), e: {V.Ask.rest(m, asked, r) == V.Ask.goals{ks} : V.Ask}) -> Good(m):
  match m:
    case Some{+m}:
      F.not_goals(Good(Some{m}), V.Ask.bad{m}, ks, e, {==})
    case None{}:
      {==}

def question_known(q: S.Question, +i: S.Instance, -names: Nm.Trie<Bool>, -ks: F.Names(), en: {names == V.Names.of(Sl.Defs.names(Old.Instance.book(i))) : Nm.Trie<Bool>}, ea: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}) -> Sl.Question.Known(i, q):
  match q:
    case S.Question{+asked, +r}:
      +ea2 : {V.Question.ask(S.Question{asked, r}, V.Names.of(Sl.Defs.names(Old.Instance.book(i)))) == V.Ask.goals{ks} : V.Ask} = (%en : {V.Question.ask(S.Question{asked, r}, _) == V.Ask.goals{ks} : V.Ask}; ea)
      known(asked, Sl.Defs.names(Old.Instance.book(i)), goals_good(V.Asked.bad(asked, V.Names.of(Sl.Defs.names(Old.Instance.book(i)))), asked, r, ks, ea2))

def valid_known(+q: S.Question, +i: S.Instance, -w: List<&2, Bk.Term>, v: F.Valid<i, q, w>) -> Sl.Question.Known(i, q):
  match v:
    case F.Valid{names, en, ks, ps, ea, all, ev}:
      question_known(q, i, names, ks, en, ea)

# The page
# --------

def World() -> Data:
  List<&2, Bk.Term>

def Say(-p: V.Page, at: Nat, y: V.Say) -> Data:
  {V.Page.at(p, at) == Some{y} : Maybe<&2, V.Say>}

def Bodies(-p: V.Page, i: S.Instance, batch: List<&2, S.Question>, at: Nat) -> Type:
  Sigma<Contract.Asked(D.domain(), batch, at, q => Sl.Question.Known(i, q)), _ => Sigma<List<&2, Bk.Term>, world => Sigma<
    {List.length(&2, Bk.Term, world) == List.length(&2, List<&2, Word(8n)>, Sl.Instance.open(i)) : Nat}, _ => Sp.Witnesses<p, at, world>>>>

def told_of(-room: Bool, -w: World(), -told: Maybe<&2, World()>, er: {room == True{} : Bool}, et: {V.Told.of(room, w) == told : Maybe<&2, World()>}) -> {told == Some{w} : Maybe<&2, World()>}:
  Equal.sym(Maybe<&2, World()>, Some{w}, told, (%er : {V.Told.of(_, w) == told : Maybe<&2, World()>}; et))

def with_found(-p: V.Page, +i: S.Instance, -batch: List<&2, S.Question>, -at: Nat, +q: S.Question, -room: Bool, -told: Maybe<&2, World()>, er: {room == True{} : Bool}, e: Say(p, at, V.Say.found{told}), eq: P.At(batch, at, q), x: F.Found<i, q, room, told>) ->
  Bodies(p, i, batch, at):
  match x:
    case F.Found{+w, v, len, et}:
      Tuple{Tuple{q, Tuple{eq, valid_known(q, i, w, v)}}, Tuple{w, Tuple{len, Sp.Witnesses{(%told_of(room, w, told, er, et) : Say(p, at, V.Say.found{_}); e)}}}}

def is_found(v: Contract.Verdict) -> Bool:
  match v:
    case Contract.Verdict.Found{}:
      True{}
    case _:
      False{}

def with_say(-p: V.Page, y: V.Say, +c: V.Compiled, +i: S.Instance, -batch: List<&2, S.Question>, -at: Nat, +q: S.Question, +room: Bool, er: {room == True{} : Bool}, e: Say(p, at, y), eq: P.At(batch, at, q), ey: {V.Say.of(c, q, room) == y : V.Say},
  ev: {Sp.Say.verdict(y) == Contract.Verdict.Found{} : Contract.Verdict}, r: Sp.Represents(c, i)) -> Bodies(p, i, batch, at):
  match y:
    case V.Say.found{+told}:
      with_found(p, i, batch, at, q, room, told, er, e, eq, F.found(c, i, q, room, told, ey, r))
    case V.Say.unknown{hs}:
      K.ff(Bodies(p, i, batch, at), Equal.cong(Contract.Verdict, Bool, v => is_found(v), Contract.Verdict.Unknown{}, Contract.Verdict.Found{}, ev))

def with_of(-p: V.Page, +y: V.Say, +c: V.Compiled, +i: S.Instance, -batch: List<&2, S.Question>, -at: Nat, +room: Bool, er: {room == True{} : Bool}, e: Say(p, at, y),
  ev: {Sp.Say.verdict(y) == Contract.Verdict.Found{} : Contract.Verdict}, r: Sp.Represents(c, i), x: Rw.Of<batch, c, room, at, y>) -> Bodies(p, i, batch, at):
  match x:
    case Rw.Of{+q, eq, ey}:
      with_say(p, y, c, i, batch, at, q, room, er, e, eq, ey, ev, r)

def with_gives(+m: Nat, +batch: List<&2, S.Question>, +next: Nat, +c: V.Compiled, +i: S.Instance, +room: Bool, er: {room == True{} : Bool}, r: Sp.Represents(c, i), +at: Nat,
  g: Sp.Gives<V.Page{next, V.Says.of(m, S.Questions.drop(next, batch), c, room)}, at, Contract.Verdict.Found{}>) -> Bodies(V.Page{next, V.Says.of(m, S.Questions.drop(next, batch), c, room)}, i, batch, at):
  match g:
    case Sp.Gives{+y, +e, ev}:
      with_of(V.Page{next, V.Says.of(m, S.Questions.drop(next, batch), c, room)}, y, c, i, batch, at, room, er, e, ev, r, Rw.of_page(m, batch, next, at, c, room, y, e))

def paid_rep(p: V.Paid, -i: S.Instance, h: Wk.Paid.Ok(i, p)) -> Sp.Represents(P.Paid.c(p), i):
  match p:
    case V.Paid{c, fuel}:
      h

def room(+limits: Contract.Limits, h: Sl.Some.Allowed(Contract.Limits.max_witnesses_per_answer(limits))) -> {P.Limits.room(limits) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_zero(Contract.Limits.max_witnesses_per_answer(limits)), False{}, h) : {Bool.not(_) == True{} : Bool}
  {==}

def with_page(+c: V.Compiled, +again: Bool, +next: Nat, +i: S.Instance, +batch: List<&2, S.Question>, +fuel: U32, +limits: Contract.Limits, allowed: Sl.Some.Allowed(Contract.Limits.max_witnesses_per_answer(limits)), r: Sp.Represents(c, i), +at: Nat,
  g: Sp.Gives<Rw.Page.of(Rw.Work(c, fuel, batch, again), batch, next, limits), at, Contract.Verdict.Found{}>) -> Bodies(Rw.Page.of(Rw.Work(c, fuel, batch, again), batch, next, limits), i, batch, at):
  with_gives(P.Limits.m(limits), batch, next, P.Paid.c(Rw.Work(c, fuel, batch, again)), i, P.Limits.room(limits), room(limits, allowed), paid_rep(Rw.Work(c, fuel, batch, again), i, Wk.keeps(c, fuel, batch, again, i, r)), at, g)

def bodies(+i: S.Instance, +batch: List<&2, S.Question>, -implied: Contract.ImpliedVerdict, s: V.Session, h: Sp.Serves(s, i, batch, implied), +fuel: U32, +limits: Contract.Limits,
  +allowed: Sl.Some.Allowed(Contract.Limits.max_witnesses_per_answer(limits))) -> Sl.Bodies.Of(Sp.solver(), i, batch, V.Solver.page(s, fuel, limits)):
  Rw.page_is(s, i, batch, implied, h, fuel, limits, x => Sl.Bodies.Of(Sp.solver(), i, batch, x),
    c => again => next => r => s2 => done => nx => at => g => with_page(c, again, next, i, batch, fuel, limits, allowed, r, at, g))

# Law.Bodies, whole
def law_bodies() -> Sl.Law.Bodies(Sp.solver()):
  i => batch => implied => s => h => fuel => limits => allowed => bodies(i, batch, implied, s, h, fuel, limits, allowed)
