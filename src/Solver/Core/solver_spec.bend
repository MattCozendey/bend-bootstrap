import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Theory/impl.bend as Th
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

# the core said the byte of the def, and not 1, in a session that got the book ds
def Why.Ok(ds: List<&2, Bk.Def>, w: V.Why) -> Data:
  match w:
    case V.Why{+j, k, b}:
      And<Def.At<ds, j, k>, And<{Sd.Byte.is_eq(b, Sd.Byte.from_u32(49)) == False{} : Bool}, Sl.Told<ds, j, b>>>

def Part.Marked(p: V.Part) -> Data:
  match p:
    case V.Part{ks, s}:
      {s == V.Marks.of(ks) : Nm.Trie<Bool>}

def Part.Ok(+i: S.Instance, +world: List<&2, Bk.Term>, +p: V.Part) -> Data:
  And<Part.Marked(p), Accepted(V.Part.book(p, i, world))>

# the term names the def k
def Term.names_it(t: Bk.Term, +k: List<&2, Word(8n)>) -> Bool:
  match t:
    case Bk.Term.Ref{n}:
      Sd.Name.is_eq(n, k)
    case Bk.Term.Ann{x, T}:
      Bool.or(Term.names_it(x, k), Term.names_it(T, k))
    case Bk.Term.Let{_, v, f}:
      Bool.or(Term.names_it(v, k), Term.names_it(f, k))
    case Bk.Term.Typ{q}:
      Term.names_it(q, k)
    case Bk.Term.Min{a, b}:
      Bool.or(Term.names_it(a, k), Term.names_it(b, k))
    case Bk.Term.All{_, A, B}:
      Bool.or(Term.names_it(A, k), Term.names_it(B, k))
    case Bk.Term.Lam{_, f}:
      Term.names_it(f, k)
    case Bk.Term.App{_, f, x}:
      Bool.or(Term.names_it(f, k), Term.names_it(x, k))
    case Bk.Term.Sig{_, A, B}:
      Bool.or(Term.names_it(A, k), Term.names_it(B, k))
    case Bk.Term.Tup{_, a, b}:
      Bool.or(Term.names_it(a, k), Term.names_it(b, k))
    case Bk.Term.Prj{h}:
      Term.names_it(h, k)
    case Bk.Term.Mat{_, h, m}:
      Bool.or(Term.names_it(h, k), Term.names_it(m, k))
    case Bk.Term.Eql{a, b, T}:
      Bool.or(Term.names_it(a, k), Bool.or(Term.names_it(b, k), Term.names_it(T, k)))
    case Bk.Term.Rwt{e, P, f}:
      Bool.or(Term.names_it(e, k), Bool.or(Term.names_it(P, k), Term.names_it(f, k)))
    case _:
      False{}

# one of the defs names the def k
def Defs.name_it(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Bool:
  match ds:
    case Nil{}:
      False{}
    case Con{Bk.Def{_, T, v, _}, rest}:
      Bool.or(Bool.or(Term.names_it(T, k), Term.names_it(v, k)), Defs.name_it(rest, k))

# The core said b of the def k in a part of the filled book. closed: the part has all defs that it names. fit: each
# hole in it is there once. So the choices, which are the bodies of these holes, decide all of the part
type Said.Of<-i: S.Instance, -choices: List<&2, Sl.Choice>, -k: List<&2, Word(8n)>, -b: Word(8n)> is Data:
  Said.Of{
    world: List<&2, Bk.Term>, ks: List<&2, List<&2, Word(8n)>>, j: Nat,
    closed: {V.Defs.closed(D.Defs.keep(D.Instance.fill(i, world), ks), V.Marks.of(ks)) == True{} : Bool},
    ec: {choices == V.Choices.of(D.Defs.keep(D.Instance.fill(i, world), ks), Sl.Instance.open(i)) : List<&2, Sl.Choice>},
    fit: {Sl.Choices.fit(choices, Sl.Instance.open(i), Sl.Defs.names(Old.Instance.book(i))) == True{} : Bool},
    at: Def.At<D.Defs.keep(D.Instance.fill(i, world), ks), j, k>, told: Sl.Told<D.Defs.keep(D.Instance.fill(i, world), ks), j, b>}

def Never() -> Data:
  {False{} == True{} : Bool}

# what makes a hint of a failed part true, whatever is asked (Sl.Hint.True)
def Hint.Ok(+i: S.Instance, h: Sl.Hint) -> Data:
  match h:
    case Sl.Hint.refused{choices, k, +b}:
      And<{Sl.Letter.refuses(Sd.Byte.to_u32(b)) == True{} : Bool}, Said.Of<i, choices, k, b>>
    case Sl.Hint.gave_up{choices, k, +b}:
      And<{Sl.Letter.gives_up(Sd.Byte.to_u32(b)) == True{} : Bool}, Said.Of<i, choices, k, b>>
    case Sl.Hint.missing{Some{by}, +k}:
      And<{Defs.name_it(D.Defs.keep(Old.Instance.book(i), [by]), k) == True{} : Bool}, {Th.Names.has(Sl.Defs.names(Old.Instance.book(i)), k) == False{} : Bool}>
    case Sl.Hint.twice{Some{by}, +k}:
      And<{Defs.name_it(D.Defs.keep(Old.Instance.book(i), [by]), k) == True{} : Bool}, {Nat.is_gt(Old.Defs.count(Old.Instance.book(i), k), 1n) == True{} : Bool}>
    case _:
      Never()

def Failed.Ok(+i: S.Instance, f: V.Failed) -> Data:
  match f:
    case V.Failed{p, hints}:
      And<Part.Marked(p), Trie.Every(Sl.Hint, hints, h => Hint.Ok(i, h))>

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
    ps: Every(V.Part, parts, p => Part.Ok(i, world, p)), fs: Every(V.Failed, fails, f => Failed.Ok(i, f)),
    rs: Every(V.Run, runs, r => Run.Ok(i, world, r))}

def Tried.Ok(-i: S.Instance, t: V.Tried) -> Data:
  match t:
    case V.Tried{world, parts, fails, runs}:
      Tried.Of<i, world, parts, fails, runs>

type Compiled.Of<-i: S.Instance, -j: S.Instance, -names: Nm.Trie<Bool>, -whole: Bool, -t: V.Tried, -more: List<&2, V.Tried>> is Data:
  Compiled.Of{
    ei: {j == i : S.Instance}, en: {names == V.Names.of(Sl.Defs.names(Old.Instance.book(i))) : Nm.Trie<Bool>},
    ew: {whole == V.Names.marked(Sl.Instance.open(i), names) : Bool}, tt: Tried.Ok(i, t), ts: Every(V.Tried, more, t => Tried.Ok(i, t))}

# all that the compiled instance holds is true of the instance
def Represents(c: V.Compiled, i: S.Instance) -> Data:
  match c:
    case V.Compiled{j, names, whole, t, more}:
      Compiled.Of<i, j, names, whole, t, more>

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
