import Base
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm
import ../../solver_contract/spec.bend as Contract
import ../impl.bend as S
import ../spec.bend as D
import ./search.bend as Y
import ./solver.bend as V

# The solver of the contract
# ==========================
#
# What the values of solver.bend mean, and the solver as the contract takes it (src/solver_contract/spec.bend).
# A caller reads a page by matching on it (V.Page.at): Gives and Witnesses speak only of what it has.

# the core found no bad def in the book of the fact
type Fact.Ok<-i: S.Instance, -f: V.Fact> is Data:
  Fact.whole{-world: List<&2, Bk.Term>, e: {f == V.Fact.whole{world} : V.Fact}, h: {V.Check.book(V.Fact.book(f, i)) == Nil{} : List<&2, Y.Bad>}}
  Fact.part{
    -world: List<&2, Bk.Term>, ks: List<&2, List<&2, Word(8n)>>, e: {f == V.Fact.part{world, V.Marks.of(ks)} : V.Fact},
    h: {V.Check.book(V.Fact.book(f, i)) == Nil{} : List<&2, Y.Bad>}}

def Facts.Ok(-i: S.Instance, facts: List<&2, V.Fact>) -> Data:
  match facts:
    case Nil{}:
      Unit
    case Con{f, rest}:
      Sigma<&2, &2, Fact.Ok<i, f>, _ => Facts.Ok(i, rest)>

type Represents<-c: V.Compiled, -i: S.Instance> is Data:
  Represents{e: {V.Compiled.i(c) == i : S.Instance}, ok: Facts.Ok(i, V.Compiled.facts(c))}

type Serves<-s: V.Session, -i: S.Instance, -batch: List<&2, S.Question>, -implied: Contract.ImpliedVerdict> is Data:
  Serves{
    c: V.Compiled, left: List<&2, S.Question>, next: Nat, again: Bool,
    e: {s == V.Session{c, batch, left, next, again} : V.Session}, r: Represents<c, i>,
    el: {left == S.Questions.drop(next, batch) : List<&2, S.Question>}}

def Asks(batch: List<&2, S.Question>, at: Nat) -> Data:
  {Maybe.is_some(&1, S.Question, D.question_at(batch, at)) == True{} : Bool}

# the batch has a question at the position, and a page had an answer for it
def Covers(s: V.Session, at: Nat) -> Data:
  match s:
    case V.Session{_, batch, _, next, again}:
      Sigma<&2, &2, Asks(batch, at), _ => {Bool.or(again, Nat.is_lt(at, next)) == True{} : Bool}>

def Say.verdict(y: V.Say) -> Contract.Verdict:
  match y:
    case V.Say.found{_}:
      Contract.Verdict.Found{}
    case V.Say.unknown{_}:
      Contract.Verdict.Unknown{}

def Say.told(y: V.Say) -> List<&2, List<&2, Bk.Term>>:
  match y:
    case V.Say.found{told}:
      told
    case V.Say.unknown{_}:
      Nil{}

type Gives<-p: V.Page, -at: Nat, -v: Contract.Verdict> is Data:
  Gives{y: V.Say, e: {V.Page.at(p, at) == Some{y} : Maybe<&2, V.Say>}, ev: {Say.verdict(y) == v : Contract.Verdict}}

# a found lists at most one world
type Witnesses<-p: V.Page, -at: Nat, -w: List<&2, Bk.Term>> is Data:
  Witnesses{e: {V.Page.at(p, at) == Some{V.Say.found{[w]}} : Maybe<&2, V.Say>}}

def Cores(p: V.Page, at: Nat, core: Unit) -> Type:
  Empty

def Has(core: Unit, at: S.Position) -> Type:
  Empty

def solver() -> Contract.Solver<D.domain()>:
  Contract.Solver{
    V.Compiled, V.Session, V.Page, Unit,
    c => i => Represents<c, i>,
    s => i => batch => implied => Serves<s, i, batch, implied>,
    Covers,
    p => at => v => Gives<p, at, v>,
    p => at => w => Witnesses<p, at, w>,
    Cores, Has, V.Solver.compile, V.Solver.start, V.Solver.page, V.Solver.end}
