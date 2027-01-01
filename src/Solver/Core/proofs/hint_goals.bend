import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../solver_contract/spec.bend as Contract
import ../../spec.bend as D
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ./solver_found.bend as F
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
def Needs(ats: List<&2, D.Position>, +ks: Names()) -> Names():
  match ats:
    case Nil{}:
      Nil{}
    case Con{D.Position{+k, _}, more}:
      Needs.if(Th.Names.has(ks, k), k, Needs(more, ks))

def needs_if(b: Bool, +k: Name(), +rest: Names(), +ks: Names(), eb: {Th.Names.has(ks, k) == b : Bool}, h: Pl.In(rest, ks)) -> Pl.In(Needs.if(b, k, rest), ks):
  match b:
    case True{}:
      K.and.i(Th.Names.has(ks, k), Th.Names.within(rest, ks), eb, h)
    case False{}:
      h

def needs_in(ats: List<&2, D.Position>, +ks: Names()) -> Pl.In(Needs(ats, ks), ks):
  match ats:
    case Nil{}:
      {==}
    case Con{D.Position{+k, _}, +more}:
      needs_if(Th.Names.has(ks, k), k, Needs(more, ks), ks, {==}, needs_in(more, ks))

# what the question says of a goal that is proven
def agrees_goal(+i: D.Instance, +w: List<&2, Bk.Term>, +k: Name(), -at: D.Position, -t: Contract.Tag, -constraint: D.Constraint, ep: {D.Position{k, D.Claim.Proven{}} == at : D.Position}, et: {Contract.Obey{} == t : Contract.Tag},
  h: {D.constraint_at(i, at) == Some{constraint} : Maybe<&1, D.Constraint>}, p: D.Proven<D.Instance.fill(i, w), k>) -> Contract.Agrees(t, D.Holds(constraint, w)):
  match i:
    case D.Instance{+ds, +open}:
      %et : Contract.Agrees(_, D.Holds(constraint, w))
      F.holds_if(w, D.Instance{ds, open}, k, Ev.Book.get(ds, k), constraint, (%Equal.sym(D.Position, D.Position{k, D.Claim.Proven{}}, at, ep) : {D.constraint_at(D.Instance{ds, open}, _) == Some{constraint} : Maybe<&1, D.Constraint>}; h), _ => p)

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

def goal_if(b: Bool, +i: D.Instance, +w: List<&2, Bk.Term>, +ks: Names(), +k: Name(), -n: Name(), -c: D.Claim, -t: Contract.Tag, -constraint: D.Constraint, +ek: {k == n : Name()}, eb: {Th.Names.has(ks, n) == b : Bool}, ep: {D.Position{k, D.Claim.Proven{}} == D.Position{n, c} : D.Position}, et: {Contract.Obey{} == t : Contract.Tag},
  hk: {Th.Names.has(ks, k) == True{} : Bool}, h: {D.constraint_at(i, D.Position{n, c}) == Some{constraint} : Maybe<&1, D.Constraint>}, p: Has(b, D.Instance.fill(i, w), n)) -> Contract.Agrees(t, D.Holds(constraint, w)):
  match b:
    case True{}:
      agrees_goal(i, w, k, D.Position{n, c}, t, constraint, ep, et, h, (%Equal.sym(Name(), k, n, ek) : D.Proven<D.Instance.fill(i, w), _>; p))
    case False{}:
      K.ft(Contract.Agrees(t, D.Holds(constraint, w)), Equal.trans(Bool, True{}, Th.Names.has(ks, n), False{}, (%ek : {True{} == Th.Names.has(ks, _) : Bool}; Equal.sym(Bool, Th.Names.has(ks, k), True{}, hk)), eb))

def agrees_if(b: Bool, +i: D.Instance, +w: List<&2, Bk.Term>, +ks: Names(), -n: Name(), -c: D.Claim, -t: Contract.Tag, -constraint: D.Constraint, eb: {Th.Names.has(ks, n) == b : Bool}, a: F.Asks<ks, D.Position{n, c}, t>,
  h: {D.constraint_at(i, D.Position{n, c}) == Some{constraint} : Maybe<&1, D.Constraint>}, p: Has(b, D.Instance.fill(i, w), n)) -> Contract.Agrees(t, D.Holds(constraint, w)):
  match a:
    case F.Asks.none{e}:
      %e : Contract.Agrees(_, D.Holds(constraint, w))
      Unit{}
    case F.Asks.goal{+k, +ep, et, hk}:
      goal_if(b, i, w, ks, k, n, c, t, constraint, Equal.cong(D.Position, Name(), x => F.Position.k(x), D.Position{k, D.Claim.Proven{}}, D.Position{n, c}, ep), eb, ep, et, hk, h, p)

def matches_next(+k: Name(), +c: D.Claim, -more: List<&2, D.Position>, +i: D.Instance, +q: D.Question, +w: List<&2, Bk.Term>, +names: Nm.Trie<Bool>, +ks: Names(), +ea: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}, p: Sigma<Has(Th.Names.has(ks, k), D.Instance.fill(i, w), k), _ => Sl.Goals.Proven(D.Instance.fill(i, w), Needs(more, ks))>,
  go: Sl.Goals.Proven(D.Instance.fill(i, w), Needs(more, ks)) -> Contract.Every(&2, D.Position, at => Contract.Matches.At(D.domain(), i, q, w, at), more)) -> Contract.Every(&2, D.Position, at => Contract.Matches.At(D.domain(), i, q, w, at), Con{D.Position{k, c}, more}):
  match p:
    case Tuple{a, r}:
      Tuple{constraint => h => agrees_if(Th.Names.has(ks, k), i, w, ks, k, c, D.tag(q, D.Position{k, c}), constraint, {==}, F.question(q, names, ks, D.Position{k, c}, ea), h, a), go(r)}

def matches(ats: List<&2, D.Position>, +i: D.Instance, +q: D.Question, +w: List<&2, Bk.Term>, +names: Nm.Trie<Bool>, +ks: Names(), +ea: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}, p: Sl.Goals.Proven(D.Instance.fill(i, w), Needs(ats, ks))) ->
  Contract.Every(&2, D.Position, at => Contract.Matches.At(D.domain(), i, q, w, at), ats):
  match ats:
    case Nil{}:
      Unit{}
    case Con{D.Position{+k, +c}, +more}:
      matches_next(k, c, more, i, q, w, names, ks, ea, first(Th.Names.has(ks, k), D.Instance.fill(i, w), k, Needs(more, ks), p), r => matches(more, i, q, w, names, ks, ea, r))

# the names ks of the question are proven, so it holds
def holds(+i: D.Instance, +q: D.Question, +w: List<&2, Bk.Term>, +names: Nm.Trie<Bool>, +ks: Names(), +ea: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}, g: Sl.Goals.Given(D.Instance.fill(i, w), ks)) -> Contract.Matches(D.domain(), i, q, w):
  +ats => matches(ats, i, q, w, names, ks, ea, g(Needs(ats, ks), needs_in(ats, ks)))

# less goals
def given_in(-ds: Defs(), +ks: Names(), +goals: Names(), +h: Pl.In(ks, goals), g: Sl.Goals.Given(ds, goals)) -> Sl.Goals.Given(ds, ks):
  +js => hj => g(js, Pl.in_two(js, ks, goals, hj, h))

# A found for the goals
# ---------------------
