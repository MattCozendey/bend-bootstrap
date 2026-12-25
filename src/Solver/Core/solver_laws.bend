import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../solver_contract/spec.bend as Contract
import ../spec.bend as D
import ../impl.bend as S
import ../laws.bend as Old
import ./laws.bend as L

# Laws of the solver
# ==================
#
# What the solver on the core owes, stated before it is written. Each law is a type that takes the solver s,
# of the Solver Contract (src/solver_contract/README.md) for the domain of ../spec.bend. There, an instance is
# a book with open defs (holes), and a world is one choice of their bodies.
#
#   Law.Meets     the contract: each found, each none, each witness and each core is true, with holes too
#   Law.Edit      after an edit of a def the same holds for the edited book
#
# The contract lets a solver say nothing. These laws do not:
#
#   Law.Bodies    a found comes with the bodies of the holes
#   Law.Answers   each question of a batch gets an answer, on one of as many pages as there are questions
#   Law.Finds     when some bodies make a book that the core accepts, a page says found in the end
#   Law.Refutes   when a statement is false at some data, a page says none in the end
#
# "In the end" is some fuel and some number of pages. No law says how many: speed is measured. No law says that
# each typed book is found, since one rule of typing (Fits.typ) speaks of all substitutions, and no finite
# check decides it.

def Solver() -> Type:
  Contract.Solver<D.domain()>

# Pages
# -----

def Solved.Say(
  -s: Solver(),
  solved: Contract.Solved<Contract.Solver.Page(D.domain(), s), Contract.Solver.Session(D.domain(), s)>,
  -Q: Contract.Solver.Page(D.domain(), s) -> Type,
  -Rest: Contract.Solver.Session(D.domain(), s) -> Type
) -> Type:
  match solved:
    case Contract.Solved{page, next, _, _}:
      Either<Q(page), Rest(next)>

# Q holds of one of the next n pages of the session, each one with the fuel and the limits
def Pages.Say(
  n: Nat,
  s: Solver(),
  session: Contract.Solver.Session(D.domain(), s),
  fuel: U32,
  limits: Contract.Limits,
  -Q: Contract.Solver.Page(D.domain(), s) -> Type
) -> Type:
  match n:
    case 0n:
      Empty
    case 1n+p:
      Solved.Say(
        s,
        Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(
          D.domain(), s, session, fuel, limits
        ),
        Q,
        next => Pages.Say(p, s, next, fuel, limits, Q)
      )

# a page gives the verdict at the position in the end, for a caller who wants each verdict told
def InTheEnd(
  s: Solver(),
  compiled: Contract.Solver.CompiledInstance(D.domain(), s),
  batch: List<&2, S.Question>,
  limits: Contract.Limits,
  at: Nat,
  verdict: Contract.Verdict
) -> Type:
  Sigma<
    U32,
    fuel => Sigma<
      Nat,
      n => Pages.Say(
        n,
        s,
        Contract.Solver.get_session_from_compiled_instance_and_question_batch_and_implied_verdict(
          D.domain(), s, compiled, batch, Contract.ImpliedVerdict.Nothing{}
        ),
        fuel,
        limits,
        page => Contract.Solver.Gives(D.domain(), s, page, at, verdict)
      )>>

def Some.Allowed(n: U32) -> Data:
  {U32.is_zero(n) == False{} : Bool}

# What the core accepts
# ---------------------

# the core answers 1 for each def of the book
def Accepted(ds: List<&2, Bk.Def>) -> Data:
  L.Founds(ds, List.length(&2, Bk.Def, ds))

# the defs of the names ks hold the def k, and the core accepts them as a book of their own. It is D.Proven with
# the core's answer in the place of what the answer means
type Accepted.Def<-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>> is Type:
  Accepted.Def{
    ks: List<&2, List<&2, Word(8n)>>,
    d: Bk.Def,
    has: {Ev.Book.get(D.Defs.keep(ds, ks), k) == Some{d} : Maybe<Bk.Def>},
    all: Accepted(D.Defs.keep(ds, ks))
  }

# the question asks for proofs only, and for each def that it asks for, the core accepts one
def Asked.Accepted(ds: List<&2, Bk.Def>, asked: List<&2, S.Asked>) -> Type:
  match asked:
    case Nil{}:
      Unit
    case Con{S.Asked{S.Position{k, S.Claim.Proven{}}, Contract.Obey{}}, rest}:
      Sigma<Accepted.Def<ds, k>, _ => Asked.Accepted(ds, rest)>
    case Con{S.Asked{_, Contract.Ignore{}}, rest}:
      Asked.Accepted(ds, rest)
    case Con{_, _}:
      Empty

def Question.Accepted(ds: List<&2, Bk.Def>, q: S.Question) -> Type:
  match q:
    case S.Question{asked, Contract.Ignore{}}:
      Asked.Accepted(ds, asked)
    case S.Question{_, _}:
      Empty

# the type T, at the data xs, is the equation {a == b : A}. It is D.Statement.At, but that each argument is plain
# and that the core accepts it, as the body of one more def of the book
def Statement.At(ds: List<&2, Bk.Def>, xs: List<&2, Bk.Term>, T: Bk.Term, a: Bk.Term, b: Bk.Term, A: Bk.Term) -> Type:
  match xs:
    case Nil{}:
      {T == Bk.Term.Eql{a, b, A} : Bk.Term}
    case Con{x, rest}:
      Sigma<
        Bk.Quan,
        q => Sigma<
          Bk.Term,
          X => Sigma<
            Bk.Term,
            C => Sigma<
              {T == Bk.Term.All{q, X, C} : Bk.Term},
              _ => Sigma<
                {D.Term.is_plain(x) == True{} : Bool},
                _ => Sigma<
                  Sigma<List<&2, Word(8n)>, n => Accepted(Old.Defs.add(ds, Bk.Def{n, X, x, False{}}))>,
                  _ => Statement.At(ds, rest, Ev.Term.inst(C, x), a, b, A)>>>>>>

def Def.type(d: Bk.Def) -> Bk.Term:
  match d:
    case Bk.Def{_, T, _, _}:
      T

# data at which the type T is an equation whose sides Eval takes to two different plain values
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
    at: Statement.At(D.Defs.keep(ds, ks), xs, T, a, b, A),
    left: {Ev.Eval.steps(n, D.Defs.keep(ds, ks), a) == Some{u} : Maybe<Bk.Term>},
    right: {Ev.Eval.steps(m, D.Defs.keep(ds, ks), b) == Some{v} : Maybe<Bk.Term>},
    pu: {D.Term.is_plain(u) == True{} : Bool},
    pv: {D.Term.is_plain(v) == True{} : Bool},
    ne: {D.Term.is_same(u, v) == False{} : Bool}
  }

# The contract
# ------------

def Law.Meets(s: Solver()) -> Type:
  Contract.Meets(D.domain(), s)

# edit is an added operation of the solver: a compiled instance, with the def d put in the place of the def of
# its name, or at the end
def Law.Edit(
  s: Solver(),
  edit: Contract.Solver.CompiledInstance(D.domain(), s) -> Bk.Def -> Contract.Solver.CompiledInstance(D.domain(), s)
) -> Type:
  @c: Contract.Solver.CompiledInstance(D.domain(), s) -> @i: S.Instance -> @d: Bk.Def ->
    Contract.Solver.Represents(D.domain(), s, c, i) ->
      Contract.Solver.Represents(D.domain(), s, edit(c, d), Old.Instance.put(i, d))

# What the contract leaves open
# -----------------------------

def Bodies.Of(
  s: Solver(),
  solved: Contract.Solved<Contract.Solver.Page(D.domain(), s), Contract.Solver.Session(D.domain(), s)>
) -> Type:
  match solved:
    case Contract.Solved{page, _, _, _}:
      @at: Nat -> Contract.Solver.Gives(D.domain(), s, page, at, Contract.Verdict.Found{}) ->
        Sigma<List<&2, Bk.Term>, world => Contract.Solver.Witnesses(D.domain(), s, page, at, world)>

# a page that gives found lists bodies for the holes, when the limits allow one witness. Law.Meets says that
# they are right
def Law.Bodies(s: Solver()) -> Type:
  @i: S.Instance -> @batch: List<&2, S.Question> -> @implied: Contract.ImpliedVerdict ->
    @session: Contract.Solver.Session(D.domain(), s) -> Contract.Solver.Serves(D.domain(), s, session, i, batch, implied) ->
      @fuel: U32 -> @limits: Contract.Limits -> Some.Allowed(Contract.Limits.max_witnesses_per_answer(limits)) ->
        Bodies.Of(
          s,
          Contract.Solver.get_page_and_next_session_and_remaining_fuel_and_done_from_session_and_fuel_and_limits(
            D.domain(), s, session, fuel, limits
          )
        )

# a question that no page answers is one that the caller need not be told of. The answer may be unknown, and does
# not wait for fuel
def Law.Answers(s: Solver()) -> Type:
  @i: S.Instance -> @c: Contract.Solver.CompiledInstance(D.domain(), s) -> Contract.Solver.Represents(D.domain(), s, c, i) ->
    @batch: List<&2, S.Question> -> @implied: Contract.ImpliedVerdict -> @fuel: U32 -> @limits: Contract.Limits ->
      Some.Allowed(Contract.Limits.max_answers_per_page(limits)) ->
        @at: Nat -> @q: S.Question -> {D.question_at(batch, at) == Some{q} : Maybe<&1, S.Question>} ->
          Either<
            Pages.Say(
              List.length(&2, S.Question, batch),
              s,
              Contract.Solver.get_session_from_compiled_instance_and_question_batch_and_implied_verdict(
                D.domain(), s, c, batch, implied
              ),
              fuel,
              limits,
              page => Contract.Answered(D.domain(), s, page, at)
            ),
            Contract.ImpliedVerdict.True(D.domain(), i, q, implied)>

# the world is any choice of bodies. With no holes this is the check: what the core accepts is found
def Law.Finds(s: Solver()) -> Type:
  @i: S.Instance -> @c: Contract.Solver.CompiledInstance(D.domain(), s) -> Contract.Solver.Represents(D.domain(), s, c, i) ->
    @batch: List<&2, S.Question> -> @limits: Contract.Limits -> Some.Allowed(Contract.Limits.max_answers_per_page(limits)) ->
      @at: Nat -> @q: S.Question -> {D.question_at(batch, at) == Some{q} : Maybe<&1, S.Question>} ->
        @world: List<&2, Bk.Term> -> Question.Accepted(D.Instance.fill(i, world), q) ->
          InTheEnd(s, c, batch, limits, at, Contract.Verdict.Found{})

# the book has no holes, and the question asks that the statement of the def k is true
def Law.Refutes(s: Solver()) -> Type:
  @ds: List<&2, Bk.Def> -> @c: Contract.Solver.CompiledInstance(D.domain(), s) ->
    Contract.Solver.Represents(D.domain(), s, c, S.Instance{ds, Nil{}}) ->
      @batch: List<&2, S.Question> -> @limits: Contract.Limits -> Some.Allowed(Contract.Limits.max_answers_per_page(limits)) ->
        @at: Nat -> @q: S.Question -> {D.question_at(batch, at) == Some{q} : Maybe<&1, S.Question>} ->
          @k: List<&2, Word(8n)> -> {D.tag(q, S.Position{k, S.Claim.True{}}) == Contract.Obey{} : Contract.Tag} ->
            @d: Bk.Def -> {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>} -> Counter<ds, Def.type(d)> ->
              InTheEnd(s, c, batch, limits, at, Contract.Verdict.None{})

# The solver
# ----------

# all laws, of one solver and its edit
def Law.Solver(
  s: Solver(),
  edit: Contract.Solver.CompiledInstance(D.domain(), s) -> Bk.Def -> Contract.Solver.CompiledInstance(D.domain(), s)
) -> Type:
  Sigma<Law.Meets(s), _ => Sigma<Law.Edit(s, edit), _ => Sigma<Law.Bodies(s), _ => Sigma<Law.Answers(s), _ => Sigma<
    Law.Finds(s), _ => Law.Refutes(s)>>>>>
