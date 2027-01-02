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
import ../../../Shared/proofs/split.bend as By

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
      ats
    case Con{D.Position{+k, _}, more}:
      Needs.if(Th.Names.has(ks, k), k, Needs(more, ks))

def needs_in(ats: List<&2, D.Position>, +ks: Names()) -> Pl.In(Needs(ats, ks), ks):
  match ats:
    case Nil{}:
      {==}
    case Con{D.Position{+k, _}, +more}:
      By.bool.of(Th.Names.has(ks, k), b => Pl.In(Needs.if(b, k, Needs(more, ks)), ks), eb => K.and.i(Th.Names.has(ks, k), Th.Names.within(Needs(more, ks), ks), eb, needs_in(more, ks)), eb => needs_in(more, ks))

def Has(b: Bool, ds: Defs(), k: Name()) -> Type:
  match b:
    case True{}:
      D.Proven<ds, k>
    case False{}:
      Unit

def matches(ats: List<&2, D.Position>, +i: D.Instance, +q: D.Question, +w: List<&2, Bk.Term>, +names: Nm.Trie<Bool>, +ks: Names(), +ea: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}, p: Sl.Goals.Proven(D.Instance.fill(i, w), Needs(ats, ks))) ->
  Contract.Every(&2, D.Position, at => Contract.Matches.At(D.domain(), i, q, w, at), ats):
  match ats:
    case Nil{}:
      Unit{}
    case Con{D.Position{+k, +c}, +more}:
      {\{Tuple: a => r2 => Tuple{constraint => h => {\{F.Asks.none: e => (%e : Contract.Agrees(_, D.Holds(constraint, w)); Unit{}); \{F.Asks.goal: +k2 => +ep => et => hk => By.bool(Th.Names.has(ks, k), b2 => @eb2: {Th.Names.has(ks, k) == b2 : Bool} -> @p22: Has(b2, D.Instance.fill(i, w), k) -> Contract.Agrees(D.tag(q, D.Position{k, c}), D.Holds(constraint, w)), eb2 => p22 => {\{D.Instance: +ds => +open => h2 => p3 => (%et : Contract.Agrees(_, D.Holds(constraint, w)); F.holds_if(w, D.Instance{ds, open}, k2, Ev.Book.get(ds, k2), constraint, (%Equal.sym(D.Position, D.Position{k2, D.Claim.Proven{}}, D.Position{k, c}, ep) : {D.constraint_at(D.Instance{ds, open}, _) == Some{constraint} : Maybe<&1, D.Constraint>}; h2), _ => p3)); \{}} : @+i2: D.Instance -> @h2: {D.constraint_at(i2, D.Position{k, c}) == Some{constraint} : Maybe<&1, D.Constraint>} -> @p3: D.Proven<D.Instance.fill(i2, w), k2> -> Contract.Agrees(D.tag(q, D.Position{k, c}), D.Holds(constraint, w))}(i, h, (%Equal.sym(Name(), k2, k, Equal.cong(D.Position, Name(), x => F.Position.k(x), D.Position{k2, D.Claim.Proven{}}, D.Position{k, c}, ep)) : D.Proven<D.Instance.fill(i, w), _>; p22)), eb2 => p22 => K.ft(Contract.Agrees(D.tag(q, D.Position{k, c}), D.Holds(constraint, w)), Equal.trans(Bool, True{}, Th.Names.has(ks, k), False{}, (%Equal.cong(D.Position, Name(), x => F.Position.k(x), D.Position{k2, D.Claim.Proven{}}, D.Position{k, c}, ep) : {True{} == Th.Names.has(ks, _) : Bool}; Equal.sym(Bool, Th.Names.has(ks, k2), True{}, hk)), eb2)))({==})(a); \{}}} : @a2: F.Asks<ks, D.Position{k, c}, D.tag(q, D.Position{k, c})> -> Contract.Agrees(D.tag(q, D.Position{k, c}), D.Holds(constraint, w))}(F.question(q, names, ks, D.Position{k, c}, ea)), matches(more, i, q, w, names, ks, ea, r2)}; \{}} : @p4: Sigma<Has(Th.Names.has(ks, k), D.Instance.fill(i, w), k), _2 => Sl.Goals.Proven(D.Instance.fill(i, w), Needs(more, ks))> -> Contract.Every(&2, D.Position, at3 => Contract.Matches.At(D.domain(), i, q, w, at3), Con{D.Position{k, c}, more})}(By.bool(Th.Names.has(ks, k), b => @p2: Sl.Goals.Proven(D.Instance.fill(i, w), Needs.if(b, k, Needs(more, ks))) -> Sigma<Has(b, D.Instance.fill(i, w), k), _ => Sl.Goals.Proven(D.Instance.fill(i, w), Needs(more, ks))>, p2 => p2, p2 => Tuple{Unit{}, p2})(p))

# the names ks of the question are proven, so it holds
def holds(+i: D.Instance, +q: D.Question, +w: List<&2, Bk.Term>, +names: Nm.Trie<Bool>, +ks: Names(), +ea: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}, g: Sl.Goals.Given(D.Instance.fill(i, w), ks)) -> Contract.Matches(D.domain(), i, q, w):
  +ats => matches(ats, i, q, w, names, ks, ea, g(Needs(ats, ks), needs_in(ats, ks)))

# less goals
def given_in(-ds: Defs(), +ks: Names(), +goals: Names(), +h: Pl.In(ks, goals), g: Sl.Goals.Given(ds, goals)) -> Sl.Goals.Given(ds, ks):
  +js => hj => g(js, Pl.in_two(js, ks, goals, hj, h))

# A found for the goals
# ---------------------
