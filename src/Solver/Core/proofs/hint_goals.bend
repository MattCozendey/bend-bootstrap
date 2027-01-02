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
import ../../../Shared/shared.bend as Sd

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

# the goals of ks at the positions, each as often as it is there
def Needs(ats: List<&2, D.Position>, +ks: Names()) -> Names():
  match ats:
    case Nil{}:
      ats
    case Con{D.Position{+k, _}, more}:
      Sd.Names.put_if(Th.Names.has(ks, k), k, Needs(more, ks))

def needs_in(ats: List<&2, D.Position>, +ks: Names()) -> Pl.In(Needs(ats, ks), ks):
  match ats:
    case Nil{}:
      {==}
    case Con{D.Position{+k, _}, +more}:
      By.bool.of(Th.Names.has(ks, k), b => Pl.In(Sd.Names.put_if(b, k, Needs(more, ks)), ks), eb => K.and.i(Th.Names.has(ks, k), Th.Names.within(Needs(more, ks), ks), eb, needs_in(more, ks)), eb => needs_in(more, ks))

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
      +t4 = Th.Names.has(ks, k)
      +t3: D.Position = D.Position{k, c}
      -t2 = D.Instance.fill(i, w)
      {\{Tuple: a => r2 => Tuple{constraint => h => (-t5 = D.Holds(constraint, w); (-t1 = Contract.Agrees(D.tag(q, t3), t5); {\{F.Asks.none: e => (%e : Contract.Agrees(_, t5); Unit{}); \{F.Asks.goal: +k2 => +ep => et => hk => By.bool(t4, b2 => @eb2: {t4 == b2 : Bool} -> @p22: Has(b2, t2, k) -> t1, eb2 => p22 => {\{D.Instance: +ds => +open => h2 => p3 => (%et : Contract.Agrees(_, t5); F.holds_if(w, D.Instance{ds, open}, k2, Ev.Book.get(ds, k2), constraint, (%Equal.sym(D.Position, D.Position{k2, D.Claim.Proven{}}, t3, ep) : {D.constraint_at(D.Instance{ds, open}, _) == Some{constraint} : Maybe<&1, D.Constraint>}; h2), _ => p3)); \{}} : @+i2: D.Instance -> @h2: {D.constraint_at(i2, t3) == Some{constraint} : Maybe<&1, D.Constraint>} -> @p3: D.Proven<D.Instance.fill(i2, w), k2> -> t1}(i, h, (%Equal.sym(Name(), k2, k, (%ep : {F.Position.k(D.Position{k2, D.Claim.Proven{}}) == F.Position.k(_) : Name()}; {==})) : D.Proven<t2, _>; p22)), eb2 => p22 => K.ft(t1, (%eb2 : {True{} == _ : Bool}; (%ep : {True{} == Th.Names.has(ks, F.Position.k(_)) : Bool}; Equal.sym(Bool, Th.Names.has(ks, k2), True{}, hk)))))({==})(a); \{}}} : @a2: F.Asks<ks, t3, D.tag(q, t3)> -> t1}(F.question(q, names, ks, t3, ea)))), matches(more, i, q, w, names, ks, ea, r2)}; \{}} : @p4: Sigma<Has(t4, t2, k), _2 => Sl.Goals.Proven(t2, Needs(more, ks))> -> Contract.Every(&2, D.Position, at3 => Contract.Matches.At(D.domain(), i, q, w, at3), Con{t3, more})}(By.bool(t4, b => @p2: Sl.Goals.Proven(t2, Sd.Names.put_if(b, k, Needs(more, ks))) -> Sigma<Has(b, t2, k), _ => Sl.Goals.Proven(t2, Needs(more, ks))>, p2 => p2, p2 => Tuple{Unit{}, p2})(p))

# the names ks of the question are proven, so it holds
def holds(+i: D.Instance, +q: D.Question, +w: List<&2, Bk.Term>, +names: Nm.Trie<Bool>, +ks: Names(), +ea: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}, g: Sl.Goals.Given(D.Instance.fill(i, w), ks)) -> Contract.Matches(D.domain(), i, q, w):
  +ats => matches(ats, i, q, w, names, ks, ea, g(Needs(ats, ks), needs_in(ats, ks)))

# A found for the goals
# ---------------------
