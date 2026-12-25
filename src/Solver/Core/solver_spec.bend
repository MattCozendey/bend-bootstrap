import Base
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm
import ../../solver_contract/spec.bend as Contract
import ../impl.bend as S
import ../spec.bend as D
import ../laws.bend as Old
import ./laws.bend as L
import ./solver_laws.bend as Sl
import ./solver.bend as V

# The solver of the contract
# ==========================
#
# What the values of solver.bend mean, and the solver as the contract takes it (src/solver_contract/spec.bend).
# A caller reads a page by matching on V.Page.at: Gives, Witnesses and Lists speak only of what it gives.

# What is known
# -------------

type And<-A: Data, -B: Data> is Data:
  And{a: A, b: B}

def Every(-A: Data, xs: List<&2, A>, -P: A -> Data) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      And<P(x), Every(A, rest, P)>

def Maybe.Every(-A: Data, m: Maybe<&2, A>, P: A -> Data) -> Data:
  match m:
    case None{}:
      Unit
    case Some{x}:
      P(x)

def Trie.Every(-A: Data, t: Nm.Trie<A>, -P: A -> Data) -> Data:
  match t:
    case Nm.Trie.empty{}:
      Unit
    case Nm.Trie.node{_, _, v, lo, hi}:
      And<Maybe.Every(A, v, P), And<Trie.Every(A, lo, P), Trie.Every(A, hi, P)>>

# the core accepts the defs, as a book
def Accepted(+ds: List<&2, Bk.Def>) -> Data:
  L.Founds(ds, List.length(&2, Bk.Def, ds))

type Def.At<-ds: List<&2, Bk.Def>, -j: Nat, -k: List<&2, Word(8n)>> is Data:
  Def.At{d: Bk.Def, get: {List.get(&2, Bk.Def, ds, j) == Some{d} : Maybe<&2, Bk.Def>}, name: {L.Def.name(d) == k : List<&2, Word(8n)>}}

# the core said the byte of the def, in a session that got the book ds
def Why.Ok(ds: List<&2, Bk.Def>, w: V.Why) -> Data:
  match w:
    case V.Why{_, _, None{}}:
      Unit
    case V.Why{+j, k, Some{b}}:
      And<Def.At<ds, j, k>, Sl.Told<ds, j, b>>

def Part.Marked(p: V.Part) -> Data:
  match p:
    case V.Part{ks, s}:
      {s == V.Marks.of(ks) : Nm.Trie<Bool>}

def Part.Ok(+i: S.Instance, +world: List<&2, Bk.Term>, +p: V.Part) -> Data:
  And<Part.Marked(p), Accepted(V.Part.book(p, i, world))>

type Failed.Of<-i: S.Instance, -p: V.Part, -ds: List<&2, Bk.Def>, -choices: List<&2, Sl.Choice>, -sure: Bool, -why: Nm.Trie<V.Why>> is Data:
  Failed.Of{
    ec: {choices == V.Choices.of(ds, Sl.Instance.open(i)) : List<&2, Sl.Choice>}, es: {sure == V.Part.is_sure(p, ds, choices, i) : Bool},
    ew: Trie.Every(V.Why, why, w => Why.Ok(ds, w))}

def Failed.Ok(+i: S.Instance, +world: List<&2, Bk.Term>, f: V.Failed) -> Data:
  match f:
    case V.Failed{+p, choices, sure, why}:
      And<Part.Marked(p), Failed.Of<i, p, V.Part.book(p, i, world), choices, sure, why>>

def Defs.after(n: Nat, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match n ds:
    case 0n ds:
      ds
    case 1n+_ Nil{}:
      Nil{}
    case 1n+m Con{_, rest}:
      Defs.after(m, rest)

def Clean(clean: Bool, +ds: List<&2, Bk.Def>, +from: Nat) -> Data:
  match clean:
    case True{}:
      L.Founds(ds, from)
    case False{}:
      Unit

type Run.Of<-ds: List<&2, Bk.Def>, -rest: List<&2, Bk.Def>, -from: Nat, -why: Nm.Trie<V.Why>, -clean: Bool> is Data:
  Run.Of{
    er: {Defs.after(from, ds) == rest : List<&2, Bk.Def>},
    en: {Nat.add(List.length(&2, Bk.Def, rest), from) == List.length(&2, Bk.Def, ds) : Nat}, ew: Trie.Every(V.Why, why, w => Why.Ok(ds, w)),
    ec: Clean(clean, ds, from)}

def Run.Ok(+i: S.Instance, +world: List<&2, Bk.Term>, r: V.Run) -> Data:
  match r:
    case V.Run{+p, rest, from, why, clean}:
      And<Part.Marked(p), Run.Of<V.Part.book(p, i, world), rest, from, why, clean>>

type Tried.Of<-i: S.Instance, -world: List<&2, Bk.Term>, -parts: List<&2, V.Part>, -fails: List<&2, V.Failed>, -runs: List<&2, V.Run>> is Data:
  Tried.Of{
    en: {List.length(&2, Bk.Term, world) == List.length(&2, List<&2, Word(8n)>, Sl.Instance.open(i)) : Nat},
    ps: Every(V.Part, parts, p => Part.Ok(i, world, p)), fs: Every(V.Failed, fails, f => Failed.Ok(i, world, f)),
    rs: Every(V.Run, runs, r => Run.Ok(i, world, r))}

def Tried.Ok(-i: S.Instance, t: V.Tried) -> Data:
  match t:
    case V.Tried{world, parts, fails, runs}:
      Tried.Of<i, world, parts, fails, runs>

type Compiled.Of<-i: S.Instance, -j: S.Instance, -names: Nm.Trie<Bool>, -whole: Bool, -tried: List<&2, V.Tried>> is Data:
  Compiled.Of{
    ei: {j == i : S.Instance}, en: {names == V.Marks.of(Sl.Defs.names(Old.Instance.book(i))) : Nm.Trie<Bool>},
    ew: {whole == V.Names.marked(Sl.Instance.open(i), names) : Bool}, ts: Every(V.Tried, tried, t => Tried.Ok(i, t))}

# all that the compiled instance holds is true of the instance
def Represents(c: V.Compiled, i: S.Instance) -> Data:
  match c:
    case V.Compiled{j, names, whole, tried}:
      Compiled.Of<i, j, names, whole, tried>

# Sessions and pages
# ------------------

type Serves.Of<-c: V.Compiled, -asked: List<&2, S.Question>, -left: List<&2, S.Question>, -next: Nat, -i: S.Instance, -batch: List<&2, S.Question>> is Data:
  Serves.Of{
    r: Represents(c, i), eb: {asked == batch : List<&2, S.Question>},
    el: {left == S.Questions.drop(next, asked) : List<&2, S.Question>}}

def Serves(s: V.Session, i: S.Instance, batch: List<&2, S.Question>, implied: Contract.ImpliedVerdict) -> Data:
  match s:
    case V.Session{c, asked, left, next, _}:
      Serves.Of<c, asked, left, next, i, batch>

def Asks(batch: List<&2, S.Question>, at: Nat) -> Data:
  {Maybe.is_some(&1, S.Question, D.question_at(batch, at)) == True{} : Bool}

# the batch has a question at the position, and a page had an answer for it
def Covers(s: V.Session, at: Nat) -> Data:
  match s:
    case V.Session{_, batch, _, next, again}:
      And<Asks(batch, at), {Bool.or(again, Nat.is_lt(at, next)) == True{} : Bool}>

def Say.verdict(y: V.Say) -> Contract.Verdict:
  match y:
    case V.Say.found{_}:
      Contract.Verdict.Found{}
    case V.Say.unknown{_}:
      Contract.Verdict.Unknown{}

type Gives<-p: V.Page, -at: Nat, -v: Contract.Verdict> is Data:
  Gives{y: V.Say, e: {V.Page.at(p, at) == Some{y} : Maybe<&2, V.Say>}, ev: {Say.verdict(y) == v : Contract.Verdict}}

# a found lists at most one world
type Witnesses<-p: V.Page, -at: Nat, -w: List<&2, Bk.Term>> is Data:
  Witnesses{e: {V.Page.at(p, at) == Some{V.Say.found{[w]}} : Maybe<&2, V.Say>}}

# the solver gives no none yet, so it has no cores
def Cores(p: V.Page, at: Nat, core: Unit) -> Type:
  Empty

def Has(core: Unit, at: S.Position) -> Type:
  Empty

def Hints.In(hs: List<&2, Sl.Hint>, h: Sl.Hint) -> Type:
  match hs:
    case Nil{}:
      Empty
    case Con{x, rest}:
      Either<{x == h : Sl.Hint}, Hints.In(rest, h)>

def Say.Lists(y: Maybe<&2, V.Say>, h: Sl.Hint) -> Type:
  match y:
    case Some{V.Say.unknown{hs}}:
      Hints.In(hs, h)
    case _:
      Empty

# the page lists the hint for the question at the position
def Lists(p: V.Page, at: Nat, h: Sl.Hint) -> Type:
  Say.Lists(V.Page.at(p, at), h)

def solver() -> Sl.Solver():
  Contract.Solver{
    V.Compiled, V.Session, V.Page, Unit,
    c => i => Represents(c, i),
    s => i => batch => implied => Serves(s, i, batch, implied),
    Covers,
    p => at => v => Gives<p, at, v>,
    p => at => w => Witnesses<p, at, w>,
    Cores, Has, V.Solver.compile, V.Solver.start, V.Solver.page, V.Solver.end}
