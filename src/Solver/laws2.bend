import Base
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as Ev
import ../Theory/impl.bend as Th
import ../solver_contract/spec.bend as Contract
import ./Terms/impl.bend as T
import ./Terms/show.bend as Sh
import ./Terms/meaning.bend as Mn
import ./impl.bend as S
import ./spec.bend as D
import ./laws.bend as L
import ./Core/solver_laws.bend as Sl

# Laws of what is no operation of the contract
# ============================================
#
#   Law.Settle   the answers of compiled code: settling keeps what the compiled instance represents
#   Law.Closed   the closed check of Def.check is the kernel's, on the meaning
#   Law.Fill     a fill as a fact: its body is the hole's body in a witness (NOT BUILT)
#   Law.None     each none comes with a counterexample that the page lists
#   Law.Fact     each fact that the supersolver gives the backend is true (NOT BUILT)
#
# Law.Fill and Law.Fact are laws of an operation that does not exist yet: the operation is
# their parameter.

# Compiled answers
# ----------------

# Eval takes x and y, in the book ds, to plain values that are the same
def Sides.Same(ds: List<&2, Bk.Def>, x: Bk.Term, y: Bk.Term) -> Type:
  Sigma<
    Nat,
    n => Sigma<
      Nat,
      m => Sigma<
        Bk.Term,
        u => Sigma<
          Bk.Term,
          v => Sigma<
            {Ev.Eval.steps(n, ds, x) == Some{u} : Maybe<Bk.Term>},
            _ => Sigma<
              {Ev.Eval.steps(m, ds, y) == Some{v} : Maybe<Bk.Term>},
              _ => Sigma<
                {D.Term.is_plain(u) == True{} : Bool},
                _ => Sigma<{D.Term.is_plain(v) == True{} : Bool}, _ => {D.Term.is_same(u, v) == True{} : Bool}>>>>>>>>

# what the answer a for the def j asks: when it is the byte 1, the type that the compiled
# instance has for j is an equation, and the two sides have one value in the instance's book.
# The byte 0 and no answer ask nothing: the def is then not proven, or its whole check runs
def Answer.Given(c: S.Compiled, i: D.Instance, j: Nat, a: U32) -> Type:
  {U32.is_eq(a, 49) == True{} : Bool} -> Sigma<
    T.Tm,
    x => Sigma<
      T.Tm,
      y => Sigma<
        T.Tm,
        A => Sigma<
          {L.Compiled.type(c, j) == Some{T.Tm.Eql{x, y, A}} : Maybe<&2, T.Tm>},
          _ => Sides.Same(Sl.Instance.book(i), Mn.Tm.back(L.Compiled.ns(c), x), Mn.Tm.back(L.Compiled.ns(c), y))>>>>

# Answer.Given of each def of owing and its answer, as Solver.settle reads them
def Answers.Given(+c: S.Compiled, +i: D.Instance, owing: List<&2, Nat>, +answers: List<&2, Word(8n)>) -> Type:
  match owing:
    case Nil{}:
      Unit
    case Con{j, rest}:
      Sigma<Answer.Given(c, i, j, S.Answers.first(answers)), _ => Answers.Given(c, i, rest, S.Answers.rest(answers))>

# settling keeps what the compiled instance represents, for answers that are what the
# interpreter (Eval) gives. With the fourth half of Represents (L.Checked) this says: a def
# that settle has as checked from the answer 1 is checked.
#
# NOT STATED, the other half, which rests on README 1.6: the bytes that the compute book's
# main gives for the request of Solver.compute, by Eval, are Answers.Given. It needs the
# book of a request that has no book (the host keeps the last one by its number, and neither
# the compiled instance nor Compute.Kept has its bytes), so it is a law of the session
# program's trace (src/Session/impl.bend), not of Solver.settle
def Law.Settle() -> Type:
  @c: S.Compiled -> @i: D.Instance -> @owing: List<&2, Nat> -> @answers: List<&2, Word(8n)> -> L.Represents(c, i) -> Answers.Given(
    c,
    i,
    owing,
    answers
  ) -> L.Represents(S.Solver.settle(owing, c, answers), i)

# The closed check
# ----------------

# Tm.is_closed of impl.bend, which Def.check asks of a type and of a body, is the kernel's
# Term.is_closed on the meaning, with any names
def Law.Closed() -> Type:
  @ns: Sh.Names -> @t: T.Tm -> @d: Nat -> {S.Tm.is_closed(t, d) == Th.Term.is_closed(Mn.Tm.back(ns, t), d) : Bool}

# A fill as a witness
# -------------------

def Instance.open(i: D.Instance) -> List<&2, List<&2, Word(8n)>>:
  match i:
    case D.Instance{_, open}:
      open

# the question that asks that the def k is proven
def Question.proven(k: List<&2, Word(8n)>) -> D.Question:
  D.Question{[D.Asked{D.Position{k, D.Claim.Proven{}}, Contract.Obey{}}], Contract.Ignore{}}

# what a fill as a fact owes for the hole k, the page p and the body v that it gave: the page
# gives found at the position 0 and lists a witness there; the witness is a world (it permits
# itself alone, D.Permits) in which the body of k is v, with any body of the book; and it is
# valid for the question "k is proven": k is proven in the instance's book with the world's
# bodies
def Fill.Fact(i: D.Instance, k: List<&2, Word(8n)>, p: S.Page, v: Bk.Term) -> Type:
  Sigma<
    L.Gives(p, 0n, Contract.Verdict.Found{}),
    _ => Sigma<
      List<&2, Bk.Term>,
      w => Sigma<
        L.Witnesses(p, 0n, w),
        _ => Sigma<
          @x: Bk.Term -> {D.World.body(Instance.open(i), w, k, x) == v : Bk.Term},
          _ => Contract.Witness.Valid(D.domain(), i, Question.proven(k), w)>>>>

def Fill.Fact.of(i: D.Instance, k: List<&2, Word(8n)>, out: S.Page & Maybe<&2, Bk.Term>) -> Type:
  (p, body) = out
  @v: Bk.Term -> {body == Some{v} : Maybe<&2, Bk.Term>} -> Fill.Fact(i, k, p, v)

# for an operation op that gives a page and, when it found one, a body for a hole k with at
# most work tries: when k is an open def of an instance that the compiled instance represents,
# the body is a fact (Fill.Fact).
#
# NOT BUILT. Solver.fill gives a text, for a def of a book with no open def, and its check
# (Fill.check) is the def's own check alone. For this law the code must: keep the open names
# of the instance (Compiled has none); prove the hole with all that it rests on (Compiled.prove
# on the edited instance, not Def.check alone), the other open defs with the bodies of one
# world; give the body as a term of the book (Tm.back); and list the world on a page
# (L.Witnesses is Empty today, so no op meets this law today)
def Law.Fill(op: S.Compiled -> List<&2, Word(8n)> -> Nat -> S.Page & Maybe<&2, Bk.Term>) -> Type:
  @c: S.Compiled -> @i: D.Instance -> @k: List<&2, Word(8n)> -> @work: Nat -> L.Represents(c, i) -> {
    Th.Names.has(Instance.open(i), k) == True{} : Bool
  } -> Fill.Fact.of(i, k, op(c, k, work))

# A counterexample for each none
# ------------------------------

def Counter.args(-ds: List<&2, Bk.Def>, -A: Bk.Term, ce: D.Counter<ds, A>) -> List<&2, Bk.Term>:
  match ce:
    case D.Counter{ks, xs, a, b, B, n, m, u, v, at, left, right, pu, pv, ne}:
      xs

# the page lists, at the position, the arguments xs as a counterexample of the type of the
# def k. No page lists one today: this is to be the rows of a page that have one
def Counters(p: S.Page, at: Nat, k: List<&2, Word(8n)>, xs: List<&2, Bk.Term>) -> Type:
  Empty

# the book ds has a def k, and xs are the arguments of a counterexample of its type
def Counter.At(ds: List<&2, Bk.Def>, k: List<&2, Word(8n)>, xs: List<&2, Bk.Term>) -> Type:
  Sigma<
    List<&2, Word(8n)>,
    n => Sigma<
      Bk.Term,
      A => Sigma<
        Bk.Term,
        v => Sigma<
          Bool,
          o => Sigma<
            {Ev.Book.get(ds, k) == Some{Bk.Def{n, A, v, o}} : Maybe<Bk.Def>},
            _ => Sigma<D.Counter<ds, A>, ce => {Counter.args(ds, A, ce) == xs : List<&2, Bk.Term>}>>>>>>

# what a none of the page p owes at a position: the batch has a question there that asks
# (obey) that the type of a def k is true; the page lists arguments xs for k there; and in
# EACH world, xs are the arguments of a counterexample of the type of k (D.Counter), so no
# world matches the question
def None.Shown(i: D.Instance, batch: List<&2, D.Question>, p: S.Page) -> Type:
  @at: Nat -> L.Gives(p, at, Contract.Verdict.None{}) -> Sigma<
    D.Question,
    q => Sigma<
      {D.question_at(batch, at) == Some{q} : Maybe<&1, D.Question>},
      _ => Sigma<
        List<&2, Word(8n)>,
        k => Sigma<
          List<&2, Bk.Term>,
          xs => Sigma<
            Counters(p, at, k, xs),
            _ => Sigma<
              {D.tag(q, D.Position{k, D.Claim.True{}}) == Contract.Obey{} : Contract.Tag},
              _ => @w: List<&2, Bk.Term> -> Counter.At(D.Instance.fill(i, w), k, xs)>>>>>>

def None.Shown.of(i: D.Instance, batch: List<&2, D.Question>, solved: Contract.Solved<S.Page, S.Session>) -> Type:
  match solved:
    case Contract.Solved{page, _, _, _}:
      None.Shown(i, batch, page)

# each none of a page of operation 3 comes with a counterexample that the page lists. Today
# no page gives a none (Row.of), so the law holds with nothing listed; it binds the code that
# will give one
def Law.None() -> Type:
  @i: D.Instance -> @batch: List<&2, D.Question> -> @implied: Contract.ImpliedVerdict -> @s: S.Session -> L.Serves(
    s,
    i,
    batch,
    implied
  ) -> @fuel: U32 -> @limits: Contract.Limits -> None.Shown.of(i, batch, S.Solver.page(s, fuel, limits))

# A fact for the backend
# ----------------------

# a fact that the supersolver gives the backend (TODO.md, Facts on types for the backend):
# the defs of the names ks are a book of their own in which each def is typed and live. The
# backend may compile THAT book as one that is well typed and live: there a value of quantity
# 1 is used at most once, an argument of quantity 0 is erased, and a term of a type is one of
# its constructors. These three follow in the kernel's theory; they are not stated here
type Fact is Data:
  Fact.good{ks: List<&2, List<&2, Word(8n)>>}

# the fact is true of the book ds, in the kernel's theory (src/Theory)
def Fact.True(+ds: List<&2, Bk.Def>, f: Fact) -> Type:
  match f:
    case Fact.good{+ks}:
      D.Defs.Good(D.Defs.keep(ds, ks), 0n, D.Defs.keep(ds, ks))

def Facts.True(+ds: List<&2, Bk.Def>, fs: List<&2, Fact>) -> Type:
  match fs:
    case Nil{}:
      Unit
    case Con{f, rest}:
      Sigma<Fact.True(ds, f), _ => Facts.True(ds, rest)>

# for an operation op that gives facts from a compiled instance: each fact is true of the book
# of each instance that the compiled instance represents. NOT BUILT: the op is to give, for a
# def that is proven, the names of the defs that its proof saw (the seen of Prove.go)
def Law.Fact(op: S.Compiled -> List<&2, Fact>) -> Type:
  @c: S.Compiled -> @i: D.Instance -> L.Represents(c, i) -> Facts.True(Sl.Instance.book(i), op(c))
