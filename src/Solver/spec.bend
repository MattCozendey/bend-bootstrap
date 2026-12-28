import Base
import ../Shared/shared.bend as Sd
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as Ev
import ../Theory/impl.bend as Th
import ../Theory/live.bend as Lv
import ../solver_contract/spec.bend as Contract

# Solver: its domain
# ==================
#
# What the solver reasons about (src/solver_contract/README.md, D). A world gives the bodies
# of an instance's open defs. A constraint is a claim on a def of the instance:
#
# - Proven: the def is typed in the filled book (src/Theory/impl.bend), and live at its index
#   there (src/Theory/live.bend). This says nothing of the defs that it names: each of them is
#   proven, or not, by itself, so the found of a def needs a check of that def alone.
# - True: the def's type, read as a statement, has no counterexample: no typed arguments at
#   which it is an equation whose sides Eval takes to two different plain values.

# What a caller writes
# --------------------

# what a question may ask of a def: that it is proven, or that its type, read as a statement,
# is true
type Claim is Data:
  Claim.Proven{}
  Claim.True{}

# a constraint position: a def's name and a claim on it
type Position is Data:
  Position{k: List<&2, Word(8n)>, claim: Claim}

# a book, and the names of its open defs: a world gives their bodies, and the bodies that the
# book has for them say nothing
type Instance is Data:
  Instance{ds: List<&2, Bk.Def>, open: List<&2, List<&2, Word(8n)>>}

# the tag of a position that a question names
type Asked is Data:
  Asked{at: Position, tag: Contract.Tag}

# a question: the tags of the positions that it names, the first one of a position first,
# and the tag of every other position
type Question is Data:
  Question{asked: List<&2, Asked>, rest: Contract.Tag}

def Questions.drop(n: Nat, qs: List<&2, Question>) -> List<&2, Question>:
  match n qs:
    case 0n rest:
      rest
    case _ Nil{}:
      Nil{}
    case 1n+m Con{_, more}:
      Questions.drop(m, more)

# The filled book
# ---------------

def World.body.if(is_k: Bool, x: Bk.Term, rest: Bk.Term) -> Bk.Term:
  match is_k:
    case True{}:
      x
    case False{}:
      rest

# the body that the world gives the def k, or v when k is not open
def World.body(
  open: List<&2, List<&2, Word(8n)>>,
  world: List<&2, Bk.Term>,
  +k: List<&2, Word(8n)>,
  v: Bk.Term
) -> Bk.Term:
  match open world:
    case Con{n, names} Con{+x, xs}:
      World.body.if(Sd.Name.is_eq(n, k), x, World.body(names, xs, k, v))
    case _ _:
      v

# the defs, with the bodies that the world gives the open ones, in the order of their names
def Defs.fill(
  ds: List<&2, Bk.Def>,
  +open: List<&2, List<&2, Word(8n)>>,
  +world: List<&2, Bk.Term>
) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, T, v, o}, rest}:
      Con{Bk.Def{k, T, World.body(open, world, k, v), o}, Defs.fill(rest, open, world)}

# the instance's book in the world
def Instance.fill(instance: Instance, world: List<&2, Bk.Term>) -> List<&2, Bk.Def>:
  match instance:
    case Instance{ds, open}:
      Defs.fill(ds, open, world)

def Defs.keep.if(kept: Bool, d: Bk.Def, rest: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match kept:
    case True{}:
      Con{d, rest}
    case False{}:
      rest

# the defs whose names are in ks, in their order
def Defs.keep(ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, T, v, o}, rest}:
      Defs.keep.if(Th.Names.has(ks, k), Bk.Def{k, T, v, o}, Defs.keep(rest, ks))

# Proven
# ------

# the def is typed in the book ds, and passes the live check at the index i
def Def.Good(ds: List<&2, Bk.Def>, i: Nat, d: Bk.Def) -> Type:
  match d:
    case Bk.Def{k, T, v, o}:
      Sigma<Th.Def.Typed<ds, Bk.Def{k, T, v, o}>, _ => {Lv.Def.is_live(ds, i, v) == True{} : Bool}>

# each of the defs rest, from the index i on, is good in the book ds
def Defs.Good(ds: List<&2, Bk.Def>, i: Nat, rest: List<&2, Bk.Def>) -> Type:
  match rest:
    case Nil{}:
      Unit
    case Con{d, tail}:
      Sigma<Def.Good(ds, i, d), _ => Defs.Good(ds, 1n+i, tail)>

# the first def of the name k in the book ds is at the index i, and it is good there
type Proven<-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>> is Type:
  Proven{
    i: Nat,
    d: Bk.Def,
    at: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>},
    first: {Lv.Book.index(ds, k) == Some{i} : Maybe<&2, Nat>},
    good: Def.Good(ds, i, d)
  }

# True
# ----

# Data with no dead part: labels, {==}, and pairs of it at a live quantity
def Term.is_plain(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lab{_}:
      True{}
    case Bk.Term.Rfl{}:
      True{}
    case Bk.Term.Tup{q, a, b}:
      Ev.Quan.live(q) && Term.is_plain(a) && Term.is_plain(b)
    case _:
      False{}

# two plain terms are the same term
def Term.is_same(u: Bk.Term, v: Bk.Term) -> Bool:
  match u v:
    case Bk.Term.Lab{j} Bk.Term.Lab{k}:
      Sd.Name.is_eq(j, k)
    case Bk.Term.Rfl{} Bk.Term.Rfl{}:
      True{}
    case Bk.Term.Tup{q, a, b} Bk.Term.Tup{r, c, d}:
      Th.Quan.is_eq(q, r) && Term.is_same(a, c) && Term.is_same(b, d)
    case _ _:
      False{}

# what a counterexample owes for an argument x at the quantity q: a live one is plain
def Arg.Plain(q: Bk.Quan, x: Bk.Term) -> Type:
  match q:
    case Bk.Quan.Q0{}:
      Unit
    case _:
      {Term.is_plain(x) == True{} : Bool}

# the type T, at the arguments xs, is the equation {a == b : A}: each argument is closed, is
# typed at its binder's domain in the book ds, and is plain where its binder is live
def Statement.At(
  ds: List<&2, Bk.Def>,
  xs: List<&2, Bk.Term>,
  T: Bk.Term,
  a: Bk.Term,
  b: Bk.Term,
  A: Bk.Term
) -> Type:
  match xs:
    case Nil{}:
      {T == Bk.Term.Eql{a, b, A} : Bk.Term}
    case Con{x, rest}:
      Sigma<
        Bk.Quan,
        q => Sigma<
          Bk.Term,
          D => Sigma<
            Bk.Term,
            C => Sigma<
              {T == Bk.Term.All{q, D, C} : Bk.Term},
              _ => Sigma<
                Th.Typed<ds, Nil{}, x, D>,
                _ => Sigma<
                  {Th.Term.is_closed(x, 0n) == True{} : Bool},
                  _ => Sigma<Arg.Plain(q, x), _ => Statement.At(ds, rest, Ev.Term.inst(C, x), a, b, A)>>>>>>>

# a counterexample of the type T in the book ds: among the defs of the names ks, T is an
# equation at the arguments xs, and Eval takes its sides to the plain values u and v, which
# differ
type Counter<-ds: List<&2, Bk.Def>, -T: Bk.Term> is Type:
  Counter{
    ks: List<&2, List<&2, Word(8n)>>,
    xs: List<&2, Bk.Term>,
    a: Bk.Term,
    b: Bk.Term,
    A: Bk.Term,
    n: Nat,
    m: Nat,
    u: Bk.Term,
    v: Bk.Term,
    at: Statement.At(Defs.keep(ds, ks), xs, T, a, b, A),
    left: {Ev.Eval.steps(n, Defs.keep(ds, ks), a) == Some{u} : Maybe<Bk.Term>},
    right: {Ev.Eval.steps(m, Defs.keep(ds, ks), b) == Some{v} : Maybe<Bk.Term>},
    pu: {Term.is_plain(u) == True{} : Bool},
    pv: {Term.is_plain(v) == True{} : Bool},
    ne: {Term.is_same(u, v) == False{} : Bool}
  }

# the book ds has the def k, and its type has no counterexample
type Unrefuted<-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>> is Type:
  Unrefuted{
    n: List<&2, Word(8n)>,
    T: Bk.Term,
    v: Bk.Term,
    o: Bool,
    has: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>},
    none: Counter<ds, T> -> Empty
  }

# The domain
# ----------

# a claim on a def of an instance
type Constraint is Data:
  Constraint{instance: Instance, at: Position}

# the constraint holds in the world
def Holds(constraint: Constraint, world: List<&2, Bk.Term>) -> Type:
  match constraint:
    case Constraint{instance, Position{k, Claim.Proven{}}}:
      Proven<Instance.fill(instance, world), k>
    case Constraint{instance, Position{k, Claim.True{}}}:
      Unrefuted<Instance.fill(instance, world), k>

def constraint_at.if(d: Maybe<Bk.Def>, c: Constraint) -> Maybe<&1, Constraint>:
  match d:
    case Some{_}:
      Some{c}
    case None{}:
      None{}

# the constraint at a position: the claim, when the instance has a def of the name
def constraint_at(instance: Instance, at: Position) -> Maybe<&1, Constraint>:
  match instance at:
    case Instance{+ds, open} Position{+k, claim}:
      constraint_at.if(Ev.Book.get(ds, k), Constraint{Instance{ds, open}, Position{k, claim}})

def Claim.is_eq(a: Claim, b: Claim) -> Bool:
  match a b:
    case Claim.Proven{} Claim.Proven{}:
      True{}
    case Claim.True{} Claim.True{}:
      True{}
    case _ _:
      False{}

def Position.is_eq(a: Position, b: Position) -> Bool:
  match a b:
    case Position{k, c} Position{n, e}:
      Sd.Name.is_eq(k, n) && Claim.is_eq(c, e)

def Asked.tag.if(is_at: Bool, t: Contract.Tag, rest: Contract.Tag) -> Contract.Tag:
  match is_at:
    case True{}:
      t
    case False{}:
      rest

# the tag of the first one of asked that names the position, or else rest
def Asked.tag(asked: List<&2, Asked>, +at: Position, rest: Contract.Tag) -> Contract.Tag:
  match asked:
    case Nil{}:
      rest
    case Con{Asked{p, t}, more}:
      Asked.tag.if(Position.is_eq(p, at), t, Asked.tag(more, at, rest))

# the tag that the question gives the position
def tag(question: Question, at: Position) -> Contract.Tag:
  match question:
    case Question{asked, rest}:
      Asked.tag(asked, at, rest)

# the question at an index of a batch
def question_at(batch: List<&2, Question>, i: Nat) -> Maybe<&1, Question>:
  match batch i:
    case Nil{} _:
      None{}
    case Con{q, _} 0n:
      Some{q}
    case Con{_, rest} 1n+j:
      question_at(rest, j)

# a witness is a world, and permits it alone
def Permits(witness: List<&2, Bk.Term>, world: List<&2, Bk.Term>) -> Type:
  {witness == world : List<&2, Bk.Term>}

def domain() -> Contract.Domain:
  Contract.Domain{
    List<&2, Bk.Term>,
    Constraint,
    Instance,
    Question,
    List<&2, Question>,
    List<&2, Bk.Term>,
    Position,
    Nat,
    Holds,
    constraint_at,
    tag,
    question_at,
    Permits
  }
