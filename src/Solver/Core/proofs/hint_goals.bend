import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../solver_contract/spec.bend as Contract
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ./hint_ask.bend as A
import ./keep_parts.bend as Kp
import ./solver_found.bend as F
import ./solver_out.bend as O
import ./solver_plain.bend as Pl

# Goals that are proven answer a question
# =======================================
#
# Goals.found: a found for the question of all goals gives the proof of each one, as often as it is needed.
# Goals.chain: a partial result, and then a found for its goals, is a found for the question.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

# The goals of a question
# -----------------------

def Needs.if(b: Bool, k: Name(), rest: Names()) -> Names():
  match b:
    case True{}:
      Con{k, rest}
    case False{}:
      rest

# the goals of ks at the positions, each as often as it is there
def Needs(ats: List<&2, S.Position>, +ks: Names()) -> Names():
  match ats:
    case Nil{}:
      Nil{}
    case Con{S.Position{+k, _}, more}:
      Needs.if(Th.Names.has(ks, k), k, Needs(more, ks))

def needs_if(b: Bool, +k: Name(), +rest: Names(), +ks: Names(), eb: {Th.Names.has(ks, k) == b : Bool}, h: Pl.In(rest, ks)) -> Pl.In(Needs.if(b, k, rest), ks):
  match b:
    case True{}:
      K.and.i(Th.Names.has(ks, k), Th.Names.within(rest, ks), eb, h)
    case False{}:
      h

def needs_in(ats: List<&2, S.Position>, +ks: Names()) -> Pl.In(Needs(ats, ks), ks):
  match ats:
    case Nil{}:
      {==}
    case Con{S.Position{+k, _}, +more}:
      needs_if(Th.Names.has(ks, k), k, Needs(more, ks), ks, {==}, needs_in(more, ks))

# what the question says of a goal that is proven
def agrees_goal(+i: S.Instance, +w: List<&2, Bk.Term>, +k: Name(), -at: S.Position, -t: Contract.Tag, -constraint: D.Constraint, ep: {S.Position{k, S.Claim.Proven{}} == at : S.Position}, et: {Contract.Obey{} == t : Contract.Tag},
  h: {D.constraint_at(i, at) == Some{constraint} : Maybe<&1, D.Constraint>}, p: D.Proven<D.Instance.fill(i, w), k>) -> Contract.Agrees(t, D.Holds(constraint, w)):
  match i:
    case S.Instance{+ds, +open}:
      %et : Contract.Agrees(_, D.Holds(constraint, w))
      F.holds_if(w, S.Instance{ds, open}, k, Ev.Book.get(ds, k), constraint, (%Equal.sym(S.Position, S.Position{k, S.Claim.Proven{}}, at, ep) : {D.constraint_at(S.Instance{ds, open}, _) == Some{constraint} : Maybe<&1, D.Constraint>}; h), _ => p)

def Has(b: Bool, ds: Defs(), k: Name()) -> Type:
  match b:
    case True{}:
      D.Proven<ds, k>
    case False{}:
      Unit

def first(b: Bool, -ds: Defs(), -k: Name(), -rest: Names(), p: Sl.Goals.Proven(ds, Needs.if(b, k, rest))) -> Sigma<Has(b, ds, k), _ => Sl.Goals.Proven(ds, rest)>:
  match b:
    case True{}:
      p
    case False{}:
      Tuple{Unit{}, p}

def goal_if(b: Bool, +i: S.Instance, +w: List<&2, Bk.Term>, +ks: Names(), +k: Name(), -n: Name(), -c: S.Claim, -t: Contract.Tag, -constraint: D.Constraint, +ek: {k == n : Name()}, eb: {Th.Names.has(ks, n) == b : Bool}, ep: {S.Position{k, S.Claim.Proven{}} == S.Position{n, c} : S.Position}, et: {Contract.Obey{} == t : Contract.Tag},
  hk: {Th.Names.has(ks, k) == True{} : Bool}, h: {D.constraint_at(i, S.Position{n, c}) == Some{constraint} : Maybe<&1, D.Constraint>}, p: Has(b, D.Instance.fill(i, w), n)) -> Contract.Agrees(t, D.Holds(constraint, w)):
  match b:
    case True{}:
      agrees_goal(i, w, k, S.Position{n, c}, t, constraint, ep, et, h, (%Equal.sym(Name(), k, n, ek) : D.Proven<D.Instance.fill(i, w), _>; p))
    case False{}:
      K.ft(Contract.Agrees(t, D.Holds(constraint, w)), Equal.trans(Bool, True{}, Th.Names.has(ks, n), False{}, (%ek : {True{} == Th.Names.has(ks, _) : Bool}; Equal.sym(Bool, Th.Names.has(ks, k), True{}, hk)), eb))

def agrees_if(b: Bool, +i: S.Instance, +w: List<&2, Bk.Term>, +ks: Names(), -n: Name(), -c: S.Claim, -t: Contract.Tag, -constraint: D.Constraint, eb: {Th.Names.has(ks, n) == b : Bool}, a: F.Asks<ks, S.Position{n, c}, t>,
  h: {D.constraint_at(i, S.Position{n, c}) == Some{constraint} : Maybe<&1, D.Constraint>}, p: Has(b, D.Instance.fill(i, w), n)) -> Contract.Agrees(t, D.Holds(constraint, w)):
  match a:
    case F.Asks.none{e}:
      %e : Contract.Agrees(_, D.Holds(constraint, w))
      Unit{}
    case F.Asks.goal{+k, +ep, et, hk}:
      goal_if(b, i, w, ks, k, n, c, t, constraint, Equal.cong(S.Position, Name(), x => F.Position.k(x), S.Position{k, S.Claim.Proven{}}, S.Position{n, c}, ep), eb, ep, et, hk, h, p)

def matches_next(+k: Name(), +c: S.Claim, -more: List<&2, S.Position>, +i: S.Instance, +q: S.Question, +w: List<&2, Bk.Term>, +names: Nm.Trie<Bool>, +ks: Names(), +ea: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}, p: Sigma<Has(Th.Names.has(ks, k), D.Instance.fill(i, w), k), _ => Sl.Goals.Proven(D.Instance.fill(i, w), Needs(more, ks))>,
  go: Sl.Goals.Proven(D.Instance.fill(i, w), Needs(more, ks)) -> Contract.Every(&2, S.Position, at => Contract.Matches.At(D.domain(), i, q, w, at), more)) -> Contract.Every(&2, S.Position, at => Contract.Matches.At(D.domain(), i, q, w, at), Con{S.Position{k, c}, more}):
  match p:
    case Tuple{a, r}:
      Tuple{constraint => h => agrees_if(Th.Names.has(ks, k), i, w, ks, k, c, D.tag(q, S.Position{k, c}), constraint, {==}, F.question(q, names, ks, S.Position{k, c}, ea), h, a), go(r)}

def matches(ats: List<&2, S.Position>, +i: S.Instance, +q: S.Question, +w: List<&2, Bk.Term>, +names: Nm.Trie<Bool>, +ks: Names(), +ea: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}, p: Sl.Goals.Proven(D.Instance.fill(i, w), Needs(ats, ks))) ->
  Contract.Every(&2, S.Position, at => Contract.Matches.At(D.domain(), i, q, w, at), ats):
  match ats:
    case Nil{}:
      Unit{}
    case Con{S.Position{+k, +c}, +more}:
      matches_next(k, c, more, i, q, w, names, ks, ea, first(Th.Names.has(ks, k), D.Instance.fill(i, w), k, Needs(more, ks), p), r => matches(more, i, q, w, names, ks, ea, r))

# the names ks of the question are proven, so it holds
def holds(+i: S.Instance, +q: S.Question, +w: List<&2, Bk.Term>, +names: Nm.Trie<Bool>, +ks: Names(), +ea: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}, g: Sl.Goals.Given(D.Instance.fill(i, w), ks)) -> Contract.Matches(D.domain(), i, q, w):
  +ats => matches(ats, i, q, w, names, ks, ea, g(Needs(ats, ks), needs_in(ats, ks)))

# less goals
def given_in(-ds: Defs(), +ks: Names(), +goals: Names(), +h: Pl.In(ks, goals), g: Sl.Goals.Given(ds, goals)) -> Sl.Goals.Given(ds, ks):
  +js => hj => g(js, Pl.in_two(js, ks, goals, hj, h))

# A found for the goals
# ---------------------

def Goals.asked(ks: Names()) -> List<&2, S.Asked>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      Con{S.Asked{S.Position{k, S.Claim.Proven{}}, Contract.Obey{}}, Goals.asked(rest)}

# the question of all goals of an instance: is each of them proven
def Goals.question(i: S.Instance) -> S.Question:
  S.Question{Goals.asked(Sl.Instance.open(i)), Contract.Ignore{}}

def Goals.ats(ks: Names()) -> List<&2, S.Position>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      Con{S.Position{k, S.Claim.Proven{}}, Goals.ats(rest)}

def tag_if(b: Bool, -more: Contract.Tag, -r: Bool, h: {Bool.or(b, r) == True{} : Bool}, go: {r == True{} : Bool} -> {more == Contract.Obey{} : Contract.Tag}) -> {D.Asked.tag.if(Bool.and(b, True{}), Contract.Obey{}, more) == Contract.Obey{} : Contract.Tag}:
  match b:
    case True{}:
      {==}
    case False{}:
      go(h)

def goal_tag(goals: Names(), +k: Name(), h: {Th.Names.has(goals, k) == True{} : Bool}) -> {D.Asked.tag(Goals.asked(goals), S.Position{k, S.Claim.Proven{}}, Contract.Ignore{}) == Contract.Obey{} : Contract.Tag}:
  match goals:
    case Nil{}:
      K.ff({Contract.Ignore{} == Contract.Obey{} : Contract.Tag}, h)
    case Con{+j, +rest}:
      tag_if(Sd.Name.is_eq(j, k), D.Asked.tag(Goals.asked(rest), S.Position{k, S.Claim.Proven{}}, Contract.Ignore{}), Th.Names.has(rest, k), h, a => goal_tag(rest, k, a))

def there(-c: D.Constraint, m: Maybe<Bk.Def>, h: {Maybe.is_some(&1, Bk.Def, m) == True{} : Bool}) -> {D.constraint_at.if(m, c) == Some{c} : Maybe<&1, D.Constraint>}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      K.ff({None{} == Some{c} : Maybe<&1, D.Constraint>}, h)

def goal_of(+ds: Defs(), +open: Names(), +w: List<&2, Bk.Term>, +k: Name(), +hd: {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}, +ho: {Th.Names.has(open, k) == True{} : Bool},
  m: Contract.Matches.At(D.domain(), S.Instance{ds, open}, Goals.question(S.Instance{ds, open}), w, S.Position{k, S.Claim.Proven{}})) -> D.Proven<D.Defs.fill(ds, open, w), k>:
  +c = {D.Constraint{S.Instance{ds, open}, S.Position{k, S.Claim.Proven{}}} : D.Constraint}
  %goal_tag(open, k, ho) : Contract.Agrees(_, D.Proven<D.Defs.fill(ds, open, w), k>)
  m(c, there(c, Ev.Book.get(ds, k), (%Equal.sym(Bool, Maybe.is_some(&1, Bk.Def, Ev.Book.get(ds, k)), Th.Names.has(Sl.Defs.names(ds), k), Kp.get_named(ds, k)) : {_ == True{} : Bool}; hd)))

def goals_of(ks: Names(), +ds: Defs(), +open: Names(), +w: List<&2, Bk.Term>, +hd: Pl.In(open, Sl.Defs.names(ds)), +ho: Pl.In(ks, open),
  m: Contract.Every(&2, S.Position, at => Contract.Matches.At(D.domain(), S.Instance{ds, open}, Goals.question(S.Instance{ds, open}), w, at), Goals.ats(ks))) -> Sl.Goals.Proven(D.Defs.fill(ds, open, w), ks):
  match ks m:
    case Nil{} _:
      Unit{}
    case Con{+k, +rest} Tuple{a, more}:
      +hk = K.and.l(Th.Names.has(open, k), Th.Names.within(rest, open), ho)
      Tuple{goal_of(ds, open, w, k, O.has_in(open, Sl.Defs.names(ds), k, hd, hk), hk, a), goals_of(rest, ds, open, w, hd, K.and.r(Th.Names.has(open, k), Th.Names.within(rest, open), ho), more)}

# a found for all goals gives the proof of each one, for each list of them
def Goals.found(i: S.Instance, +w: List<&2, Bk.Term>, +hd: Pl.In(Sl.Instance.open(i), Sl.Defs.names(Old.Instance.book(i))), m: Contract.Matches(D.domain(), i, Goals.question(i), w)) -> Sl.Goals.Given(D.Instance.fill(i, w), Sl.Instance.open(i)):
  match i:
    case S.Instance{+ds, +open}:
      +ks => +h => goals_of(ks, ds, open, w, hd, h, m(Goals.ats(ks)))

def is_there(+ds: Defs(), +k: Name(), -d: Bk.Def, e: {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}) -> {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}:
  %Kp.get_named(ds, k) : {_ == True{} : Bool}
  Equal.cong(Maybe<Bk.Def>, Bool, x => Maybe.is_some(&1, Bk.Def, x), Ev.Book.get(ds, k), Some{d}, e)

# each goal of a partial result is a def of its instance
def goals_there(goals: Names(), -old: Names(), +ds: Defs(), g: Sl.Goals.Are(old, ds, goals)) -> Pl.In(goals, Sl.Defs.names(ds)):
  match goals g:
    case Nil{} _:
      {==}
    case Con{+k, +rest} Tuple{d, Tuple{e, Tuple{_, more}}}:
      K.and.i(Th.Names.has(Sl.Defs.names(ds), k), Th.Names.within(rest, Sl.Defs.names(ds)), is_there(ds, k, d, e), goals_there(rest, old, ds, more))

def chain_at(+q: S.Question, +next: S.Instance, +w: List<&2, Bk.Term>, +hd: Pl.In(Sl.Instance.open(next), Sl.Defs.names(Old.Instance.book(next))), go: Sl.Goals.Suffice(q, next), m: Contract.Matches(D.domain(), next, Goals.question(next), w)) -> Contract.Found(D.domain(), next, q):
  Tuple{w, go(w, Goals.found(next, w, hd, m))}

def chain_in(+q: S.Question, +next: S.Instance, +hd: Pl.In(Sl.Instance.open(next), Sl.Defs.names(Old.Instance.book(next))), go: Sl.Goals.Suffice(q, next), f: Contract.Found(D.domain(), next, Goals.question(next))) -> Contract.Found(D.domain(), next, q):
  match f:
    case Tuple{w, m}:
      chain_at(q, next, w, hd, go, m)

# A partial result says which goals are left. A found for them, by whoever, is a found for the question
def Goals.chain(+i: S.Instance, +q: S.Question, +filled: Names(), +next: S.Instance, p: Sl.Partial.True(i, q, filled, next), f: Contract.Found(D.domain(), next, Goals.question(next))) -> Contract.Found(D.domain(), next, q):
  match p:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{are, suffice}}}}}}:
      chain_in(q, next, goals_there(Sl.Instance.open(next), Sl.Defs.names(Old.Instance.book(i)), Old.Instance.book(next), are), suffice, f)
