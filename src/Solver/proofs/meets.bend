import Base
import ../../Book/impl.bend as Bk
import ../../Shared/shared.bend as Sd
import ../../Eval/impl.bend as Ev
import ../../Compiler/Names/impl.bend as Nm
import ../../Compiler/Names/proof.bend as Np
import ../../solver_contract/spec.bend as Contract
import ../../solver_contract/proofs/nums.bend as Nums
import ../../solver_contract/proofs/vacuous.bend as Vac
import ../Terms/impl.bend as T
import ../Terms/machine.bend as M
import ../Terms/proofs/table.bend as Tp
import ../impl.bend as S
import ../spec.bend as D
import ../laws.bend as L

# The supersolver meets the contract
# ==================================
#
# Law.Meets of laws.bend, from hypotheses on Compiled.prove. NOT whole: the compile law, the
# start law and the end law are proven; of the page law, what one tag of a question leaves
# open is (step.asked). The end of this file says what is open.

# Parts
# -----

def Proved.c(p: S.Proved) -> S.Compiled:
  match p:
    case S.Proved{c, _, _}:
      c

def Proved.bad(p: S.Proved) -> Maybe<&2, Nat>:
  match p:
    case S.Proved{_, bad, _}:
      bad

def Proved.stopped(p: S.Proved) -> Bool:
  match p:
    case S.Proved{_, _, stopped}:
      stopped

def Open.hints(o: S.Open) -> List<&2, S.Hint>:
  match o:
    case S.Open{hints, _, _}:
      hints

def Answered.rows(a: S.Answered) -> List<&2, S.Row>:
  match a:
    case S.Answered{rows, _}:
      rows

def Answered.compiled(a: S.Answered) -> S.Compiled:
  match a:
    case S.Answered{_, c}:
      c

# The hypotheses
# --------------
#
# A function is affine in Bend2, and the proof uses each hypothesis many times: so each one is
# a template parameter (~) of the lemmas. For the same reason a hypothesis gives back what it
# takes: one call gives all that its caller needs.

# n proofs of P: a proof of Proven is affine too, and a caller may ask of one position more
# than once
def Many(n: Nat, P: Type) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+m:
      Sigma<P, _ => Many(m, P)>

# the ONE hypothesis on Compiled.prove. A proof of a def that the compiled instance has keeps
# what the compiled instance represents; and when it reports no bad def and did not stop, the
# def is proven in the instance's book
def Prove.Sound() -> Type:
  @c: S.Compiled -> @i: S.Instance -> @k: List<&2, Word(8n)> -> @j: Nat -> {
    S.Compiled.index(c, k) == Some{j} : Maybe<&2, Nat>
  } -> L.Represents(c, i) -> Sigma<
    L.Represents(Proved.c(S.Compiled.prove(c, j)), i),
    _ => {Proved.bad(S.Compiled.prove(c, j)) == None{} : Maybe<&2, Nat>} -> {
      Proved.stopped(S.Compiled.prove(c, j)) == False{} : Bool
    } -> @n: Nat -> Many(n, D.Proven<L.Instance.book(i), k>)>

# OPEN, and no statement on Compiled.prove: Represents of laws.bend does not give it today (a
# fresh compiled instance of one instance represents every other instance). It is what a
# third half of Represents would give: a name with no index has no def in the instance's book
def Represents.Named() -> Type:
  @c: S.Compiled -> @i: S.Instance -> @k: List<&2, Word(8n)> -> L.Represents(c, i) -> Sigma<
    L.Represents(c, i),
    _ => {S.Compiled.index(c, k) == None{} : Maybe<&2, Nat>} -> {
      Ev.Book.get(L.Instance.book(i), k) == None{} : Maybe<Bk.Def>
    }>

# The compile law
# ---------------

def Compiled.pv(c: S.Compiled) -> M.Table<Nat>:
  match c:
    case S.Compiled{_, _, _, _, _, _, _, _, _, _, pv}:
      pv

def fresh.tables(labels: T.Labels, count: Nat, names: Nm.Trie<Nat>, tb: M.Table<T.Tm>, ts: S.Tables, j: Nat) -> {
  S.Compiled.is_proven(S.Compiled.of.tables(labels, count, names, tb, ts), j) == False{} : Bool
}:
  match ts:
    case S.Tables{keys, tt, all, laws}:
      {==}

def fresh.defs(+labels: T.Labels, +names: Nm.Trie<Nat>, +dfs: List<&2, T.Df>, j: Nat) -> {
  S.Compiled.is_proven(S.Compiled.of.defs(labels, names, dfs), j) == False{} : Bool
}:
  fresh.tables(
    labels,
    List.length(&2, T.Df, dfs),
    names,
    M.Table.of(dfs),
    S.Tables.go(dfs, 0n, S.Tables{M.Table.none{}, M.Table.none{}, M.Table.none{}, M.Table.none{}}),
    j
  )

# a fresh compiled instance has no def as proven
def fresh(i: S.Instance, j: Nat) -> {S.Compiled.is_proven(S.Compiled.of(i), j) == False{} : Bool}:
  match i:
    case S.Instance{+ds, open}:
      fresh.defs(
        T.Labels.defs(ds, T.Labels.new()),
        T.Names.of(ds, 0n),
        T.Dfs.go(ds, T.Names.of(ds, 0n), T.Labels.numbers(T.Labels.defs(ds, T.Labels.new()))),
        j
      )

# a Bool that is True and False
def both(-X: Type, -b: Bool, t: {b == True{} : Bool}, f: {b == False{} : Bool}) -> X:
  Tp.no(X, Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, t), f))

# a fresh compiled instance represents the instance: nothing is to show
def represents_fresh(+i: S.Instance) -> L.Represents(S.Compiled.of(i), i):
  Tuple{
    k => j => at => proven => both(D.Proven<L.Instance.book(i), k>, S.Compiled.is_proven(S.Compiled.of(i), j), proven, fresh(i, j)),
    d => k => j => at => proven => out => both(
      D.Proven<L.Instance.book(L.Instance.put(i, d)), k>,
      S.Compiled.is_proven(S.Compiled.of(i), j),
      proven,
      fresh(i, j)
    )
  }

def compile.of(i: S.Instance, fuel: U32) -> Contract.GetCompiledInstanceAndRemainingFuelFromInstanceAndFuel.Sound.Of(
  D.domain(),
  L.solver(),
  i,
  fuel,
  S.Solver.compile(i, fuel)
):
  Tuple{Nums.u32_le_refl(fuel), represents_fresh(i)}

def law_compile() -> Contract.GetCompiledInstanceAndRemainingFuelFromInstanceAndFuel.Sound(D.domain(), L.solver()):
  instance => fuel => compile.of(instance, fuel)

# The start law and the end law
# -----------------------------

def drop_zero(qs: List<&2, S.Question>) -> {S.Questions.drop(0n, qs) == qs : List<&2, S.Question>}:
  match qs:
    case Nil{}:
      {==}
    case Con{q, more}:
      {==}

def law_start() -> Contract.GetSessionFromCompiledInstanceAndQuestionBatchAndImpliedVerdict.Sound(D.domain(), L.solver()):
  instance => compiled => represents => question_batch => implied_verdict =>
    Tuple{Tuple{represents, Tuple{{==}, drop_zero(question_batch)}}, position => covered => covered}

def end.of(
  i: S.Instance,
  batch: List<&2, S.Question>,
  implied: Contract.ImpliedVerdict,
  s: S.Session,
  serves: L.Serves(s, i, batch, implied)
) -> Contract.GetCompiledInstanceAndQuestionBatchFromSession.Sound.Of(D.domain(), L.solver(), i, batch, S.Solver.end(s)):
  match s serves:
    case S.Session{c, b, _, left, next} Tuple{represents, Tuple{same, _}}:
      Tuple{
        represents,
        position => Equal.cong(
          List<&2, S.Question>,
          Maybe<&1, S.Question>,
          qs => D.question_at(qs, position),
          b,
          batch,
          same
        )
      }

def law_end() -> Contract.GetCompiledInstanceAndQuestionBatchFromSession.Sound(D.domain(), L.solver()):
  instance => question_batch => implied_verdict => session => serves => end.of(instance, question_batch, implied_verdict, session, serves)

# One tag of a question
# ---------------------

# in the world w, the claim on the def k does what the tag asks
def One.Ok(i: S.Instance, w: List<&2, Bk.Term>, k: List<&2, Word(8n)>, claim: S.Claim, tag: Contract.Tag) -> Type:
  @constraint: D.Constraint -> {
    D.constraint_at(i, S.Position{k, claim}) == Some{constraint} : Maybe<&1, D.Constraint>
  } -> Contract.Agrees(tag, D.Holds(constraint, w))

# what one tag owes, from what is open before it (o) to what is open after it (p): the
# compiled instance still represents the instance; and when nothing is open after it,
# nothing was open before it, and the claim does what the tag asks
def Step(i: S.Instance, w: List<&2, Bk.Term>, k: List<&2, Word(8n)>, claim: S.Claim, tag: Contract.Tag, o: S.Open, p: S.Open) -> Type:
  Sigma<
    L.Represents(S.Open.compiled(p), i),
    _ => {Open.hints(p) == Nil{} : List<&2, S.Hint>} -> Sigma<{Open.hints(o) == Nil{} : List<&2, S.Hint>}, _ => One.Ok(i, w, k, claim, tag)>>

def Hints.empty(hs: List<&2, S.Hint>) -> Type:
  match hs:
    case Nil{}:
      Unit
    case Con{h, t}:
      Empty

# a list with a hint is not the empty list
def hints.no(-X: Type, -h: S.Hint, -t: List<&2, S.Hint>, e: {Con{h, t} == Nil{} : List<&2, S.Hint>}) -> X:
  Empty.absurd(X, (%Equal.sym(List<&2, S.Hint>, Con{h, t}, Nil{}, e) : Hints.empty(_); Unit{} : Empty))

def step.same(-i: S.Instance, -w: List<&2, Bk.Term>, -k: List<&2, Word(8n)>, -claim: S.Claim, -tag: Contract.Tag, -o: S.Open, rep: L.Represents(S.Open.compiled(o), i), ok: One.Ok(i, w, k, claim, tag)) -> Step(i, w, k, claim, tag, o, o):
  Tuple{rep, e => Tuple{e, ok}}

# a tag that leaves a hint: nothing is to show
def step.hint(-i: S.Instance, -w: List<&2, Bk.Term>, -k: List<&2, Word(8n)>, -claim: S.Claim, -tag: Contract.Tag, -h: S.Hint, o: S.Open, rep: L.Represents(S.Open.compiled(o), i)) -> Step(i, w, k, claim, tag, o, S.Open.hint(h, o)):
  match o:
    case S.Open{hints, reads, c}:
      Tuple{rep, e => hints.no(Sigma<{hints == Nil{} : List<&2, S.Hint>}, _ => One.Ok(i, w, k, claim, tag)>, h, hints, e)}

def none.ok.if(-X: Type, m: Maybe<Bk.Def>, -c: D.Constraint, -constraint: D.Constraint, none: {m == None{} : Maybe<Bk.Def>}, h: {D.constraint_at.if(m, c) == Some{constraint} : Maybe<&1, D.Constraint>}) -> X:
  match m:
    case None{}:
      Nums.no(X, Equal.cong(Maybe<&1, D.Constraint>, Bool, x => Maybe.is_some(&1, D.Constraint, x), None{}, Some{constraint}, h))
    case Some{d}:
      Tp.no(X, Equal.cong(Maybe<Bk.Def>, Bool, x => Maybe.is_some(&1, Bk.Def, x), Some{d}, None{}, none))

# the instance has no def of the name: no constraint is at the position, whatever the tag
def none.ok(-w: List<&2, Bk.Term>, +k: List<&2, Word(8n)>, claim: S.Claim, -tag: Contract.Tag, i: S.Instance, none: {Ev.Book.get(L.Instance.book(i), k) == None{} : Maybe<Bk.Def>}) -> One.Ok(i, w, k, claim, tag):
  match i:
    case S.Instance{+ds, open}:
      constraint => h => none.ok.if(
        Contract.Agrees(tag, D.Holds(constraint, w)),
        Ev.Book.get(ds, k),
        D.Constraint{S.Instance{ds, open}, S.Position{k, claim}},
        constraint,
        none,
        h
      )

def Holds.some(m: Maybe<&1, D.Constraint>, w: List<&2, Bk.Term>) -> Type:
  match m:
    case Some{c}:
      D.Holds(c, w)
    case None{}:
      Unit

def proven.fill(-k: List<&2, Word(8n)>, -a: List<&2, Bk.Def>, -b: List<&2, Bk.Def>, e: {a == b : List<&2, Bk.Def>}, pr: D.Proven<b, k>) -> D.Proven<a, k>:
  %Equal.sym(List<&2, Bk.Def>, a, b, e) : D.Proven<_, k>
  pr

def proven.ok.if(-w: List<&2, Bk.Term>, -ds: List<&2, Bk.Def>, -open: List<&2, List<&2, Word(8n)>>, -k: List<&2, Word(8n)>, m: Maybe<Bk.Def>, -constraint: D.Constraint, h: {
  D.constraint_at.if(m, D.Constraint{S.Instance{ds, open}, S.Position{k, S.Claim.Proven{}}}) == Some{constraint} : Maybe<&1, D.Constraint>
}, pr: D.Proven<D.Defs.fill(ds, open, w), k>) -> D.Holds(constraint, w):
  match m:
    case None{}:
      Nums.no(D.Holds(constraint, w), Equal.cong(Maybe<&1, D.Constraint>, Bool, x => Maybe.is_some(&1, D.Constraint, x), None{}, Some{constraint}, h))
    case Some{d}:
      %h : Holds.some(_, w)
      pr

# the def is proven in the instance's book, and the world w fills the book with its own
# bodies: the claim that the def is proven holds in w
def proven.ok(-w: List<&2, Bk.Term>, +k: List<&2, Word(8n)>, i: S.Instance, own: {D.Instance.fill(i, w) == L.Instance.book(i) : List<&2, Bk.Def>}, pr: D.Proven<L.Instance.book(i), k>) -> One.Ok(i, w, k, S.Claim.Proven{}, Contract.Obey{}):
  match i:
    case S.Instance{+ds, +open}:
      constraint => h => proven.ok.if(w, ds, open, k, Ev.Book.get(ds, k), constraint, h, proven.fill(k, D.Defs.fill(ds, open, w), ds, own, pr))

# what a proof of the def j leaves open
def step.proved(
  +i: S.Instance,
  -w: List<&2, Bk.Term>,
  +k: List<&2, Word(8n)>,
  -j: Nat,
  own: {D.Instance.fill(i, w) == L.Instance.book(i) : List<&2, Bk.Def>},
  p: S.Proved,
  o: S.Open,
  rep: L.Represents(Proved.c(p), i),
  fact: {Proved.bad(p) == None{} : Maybe<&2, Nat>} -> {Proved.stopped(p) == False{} : Bool} -> D.Proven<L.Instance.book(i), k>
) -> Step(i, w, k, S.Claim.Proven{}, Contract.Obey{}, o, S.Open.proved(p, j, S.Position{k, S.Claim.Proven{}}, o)):
  match p o:
    case S.Proved{c, None{}, False{}} S.Open{hints, reads, c0}:
      Tuple{rep, e => Tuple{e, proven.ok(w, k, i, own, fact({==}, {==}))}}
    case S.Proved{c, Some{b}, False{}} S.Open{hints, reads, c0}:
      Tuple{
        rep,
        e => hints.no(
          Sigma<{hints == Nil{} : List<&2, S.Hint>}, _ => One.Ok(i, w, k, S.Claim.Proven{}, Contract.Obey{})>,
          S.Hint.bad(Nat.is_eq(b, j), S.Position{k, S.Claim.Proven{}}, S.Compiled.key(c, b)),
          hints,
          e
        )
      }
    case S.Proved{c, None{}, True{}} S.Open{hints, reads, c0}:
      Tuple{
        rep,
        e => hints.no(
          Sigma<{hints == Nil{} : List<&2, S.Hint>}, _ => One.Ok(i, w, k, S.Claim.Proven{}, Contract.Obey{})>,
          S.Hint.fuel{S.Position{k, S.Claim.Proven{}}},
          hints,
          e
        )
      }
    case S.Proved{c, Some{b}, True{}} S.Open{hints, reads, c0}:
      Tuple{
        rep,
        e => hints.no(
          Sigma<{hints == Nil{} : List<&2, S.Hint>}, _ => One.Ok(i, w, k, S.Claim.Proven{}, Contract.Obey{})>,
          S.Hint.fuel{S.Position{k, S.Claim.Proven{}}},
          hints,
          e
        )
      }

def many.one(-P: Type, m: Many(1n, P)) -> P:
  match m:
    case Tuple{x, _}:
      x

# the name has no index: the hypothesis Named gives that the instance has no def of it
def step.unnamed(
  i: S.Instance,
  -w: List<&2, Bk.Term>,
  +k: List<&2, Word(8n)>,
  claim: S.Claim,
  -tag: Contract.Tag,
  -o: S.Open,
  at: {S.Compiled.index(S.Open.compiled(o), k) == None{} : Maybe<&2, Nat>},
  got: Sigma<
    L.Represents(S.Open.compiled(o), i),
    _ => {S.Compiled.index(S.Open.compiled(o), k) == None{} : Maybe<&2, Nat>} -> {
      Ev.Book.get(L.Instance.book(i), k) == None{} : Maybe<Bk.Def>
    }>
) -> Step(i, w, k, claim, tag, o, o):
  match got:
    case Tuple{rep, none}:
      step.same(i, w, k, claim, tag, o, rep, none.ok(w, k, claim, tag, i, none(at)))

# the name has the index j: the hypothesis Sound gives what the proof of the def j leaves open
def step.checked(
  +i: S.Instance,
  -w: List<&2, Bk.Term>,
  +k: List<&2, Word(8n)>,
  +j: Nat,
  own: {D.Instance.fill(i, w) == L.Instance.book(i) : List<&2, Bk.Def>},
  +o: S.Open,
  got: Sigma<
    L.Represents(Proved.c(S.Compiled.prove(S.Open.compiled(o), j)), i),
    _ => {Proved.bad(S.Compiled.prove(S.Open.compiled(o), j)) == None{} : Maybe<&2, Nat>} -> {
      Proved.stopped(S.Compiled.prove(S.Open.compiled(o), j)) == False{} : Bool
    } -> @n: Nat -> Many(n, D.Proven<L.Instance.book(i), k>)>
) -> Step(
  i,
  w,
  k,
  S.Claim.Proven{},
  Contract.Obey{},
  o,
  S.Open.proved(S.Compiled.prove(S.Open.compiled(o), j), j, S.Position{k, S.Claim.Proven{}}, o)
):
  match got:
    case Tuple{rep, fact}:
      step.proved(
        i,
        w,
        k,
        j,
        own,
        S.Compiled.prove(S.Open.compiled(o), j),
        o,
        rep,
        bad => stopped => many.one(D.Proven<L.Instance.book(i), k>, fact(bad, stopped, 1n))
      )

# what one tag of a question leaves open (Asked.open), from the two hypotheses
def step.asked(
  ~sound: Prove.Sound(),
  ~named: Represents.Named(),
  +i: S.Instance,
  -w: List<&2, Bk.Term>,
  own: {D.Instance.fill(i, w) == L.Instance.book(i) : List<&2, Bk.Def>},
  claim: S.Claim,
  tag: Contract.Tag,
  +k: List<&2, Word(8n)>,
  mi: Maybe<&2, Nat>,
  +o: S.Open,
  at: {S.Compiled.index(S.Open.compiled(o), k) == mi : Maybe<&2, Nat>},
  rep: L.Represents(S.Open.compiled(o), i)
) -> Step(i, w, k, claim, tag, o, S.Asked.open(claim, tag, k, mi, o)):
  match claim tag mi:
    case S.Claim.Proven{} Contract.Ignore{} None{}:
      step.same(i, w, k, S.Claim.Proven{}, Contract.Ignore{}, o, rep, constraint => h => Unit{})
    case S.Claim.Proven{} Contract.Ignore{} Some{j}:
      step.same(i, w, k, S.Claim.Proven{}, Contract.Ignore{}, o, rep, constraint => h => Unit{})
    case S.Claim.True{} Contract.Ignore{} None{}:
      step.same(i, w, k, S.Claim.True{}, Contract.Ignore{}, o, rep, constraint => h => Unit{})
    case S.Claim.True{} Contract.Ignore{} Some{j}:
      step.same(i, w, k, S.Claim.True{}, Contract.Ignore{}, o, rep, constraint => h => Unit{})
    case S.Claim.Proven{} Contract.Obey{} None{}:
      step.unnamed(i, w, k, S.Claim.Proven{}, Contract.Obey{}, o, at, named(S.Open.compiled(o), i, k, rep))
    case S.Claim.Proven{} Contract.Break{} None{}:
      step.unnamed(i, w, k, S.Claim.Proven{}, Contract.Break{}, o, at, named(S.Open.compiled(o), i, k, rep))
    case S.Claim.True{} Contract.Obey{} None{}:
      step.unnamed(i, w, k, S.Claim.True{}, Contract.Obey{}, o, at, named(S.Open.compiled(o), i, k, rep))
    case S.Claim.True{} Contract.Break{} None{}:
      step.unnamed(i, w, k, S.Claim.True{}, Contract.Break{}, o, at, named(S.Open.compiled(o), i, k, rep))
    case S.Claim.Proven{} Contract.Obey{} Some{+j}:
      step.checked(i, w, k, j, own, o, sound(S.Open.compiled(o), i, k, j, at, rep))
    case S.Claim.Proven{} Contract.Break{} Some{j}:
      step.hint(i, w, k, S.Claim.Proven{}, Contract.Break{}, S.Hint.open{S.Position{k, S.Claim.Proven{}}, Contract.Break{}}, o, rep)
    case S.Claim.True{} Contract.Obey{} Some{j}:
      step.hint(i, w, k, S.Claim.True{}, Contract.Obey{}, S.Hint.open{S.Position{k, S.Claim.True{}}, Contract.Obey{}}, o, rep)
    case S.Claim.True{} Contract.Break{} Some{j}:
      step.hint(i, w, k, S.Claim.True{}, Contract.Break{}, S.Hint.open{S.Position{k, S.Claim.True{}}, Contract.Break{}}, o, rep)

# Positions
# ---------

def claim.eq(a: S.Claim, b: S.Claim, e: {D.Claim.is_eq(a, b) == True{} : Bool}) -> {a == b : S.Claim}:
  match a b:
    case S.Claim.Proven{} S.Claim.Proven{}:
      {==}
    case S.Claim.True{} S.Claim.True{}:
      {==}
    case S.Claim.Proven{} S.Claim.True{}:
      Np.ft({S.Claim.Proven{} == S.Claim.True{} : S.Claim}, e)
    case S.Claim.True{} S.Claim.Proven{}:
      Np.ft({S.Claim.True{} == S.Claim.Proven{} : S.Claim}, e)

# positions that compare equal are equal: the tag that a question gives a position is the
# tag of the first one that it names with this name and this claim
def position.eq(p: S.Position, q: S.Position, +e: {D.Position.is_eq(p, q) == True{} : Bool}) -> {p == q : S.Position}:
  match p q:
    case S.Position{+k, +c} S.Position{+n, +d}:
      %Np.name.eq(k, n, Np.and.l(Sd.Name.is_eq(k, n), D.Claim.is_eq(c, d), e)) : {S.Position{k, c} == S.Position{_, d} : S.Position}
      %claim.eq(c, d, Np.and.r(Sd.Name.is_eq(k, n), D.Claim.is_eq(c, d), e)) : {S.Position{k, c} == S.Position{k, _} : S.Position}
      {==}

# The session
# -----------

def Questions.tail(qs: List<&2, S.Question>) -> List<&2, S.Question>:
  match qs:
    case Nil{}:
      Nil{}
    case Con{q, more}:
      more

# the questions that are left from a position on: the batch has the first of them at the
# position, and the rest are left from the next position on
def drop_at(batch: List<&2, S.Question>, at: Nat, -q: S.Question, -more: List<&2, S.Question>, +e: {
  S.Questions.drop(at, batch) == Con{q, more} : List<&2, S.Question>
}) -> Sigma<
  {D.question_at(batch, at) == Some{q} : Maybe<&1, S.Question>},
  _ => {S.Questions.drop(1n+at, batch) == more : List<&2, S.Question>}>:
  match batch at:
    case Nil{} 0n:
      Tuple{
        Equal.cong(List<&2, S.Question>, Maybe<&1, S.Question>, qs => D.question_at(qs, 0n), Nil{}, Con{q, more}, e),
        Equal.cong(List<&2, S.Question>, List<&2, S.Question>, qs => Questions.tail(qs), Nil{}, Con{q, more}, e)
      }
    case Nil{} 1n+a:
      Tuple{
        Equal.cong(List<&2, S.Question>, Maybe<&1, S.Question>, qs => D.question_at(qs, 0n), Nil{}, Con{q, more}, e),
        Equal.cong(List<&2, S.Question>, List<&2, S.Question>, qs => Questions.tail(qs), Nil{}, Con{q, more}, e)
      }
    case Con{x, +xs} 0n:
      Tuple{
        Equal.cong(List<&2, S.Question>, Maybe<&1, S.Question>, qs => D.question_at(qs, 0n), Con{x, xs}, Con{q, more}, e),
        Equal.trans(
          List<&2, S.Question>,
          S.Questions.drop(0n, xs),
          xs,
          more,
          drop_zero(xs),
          Equal.cong(List<&2, S.Question>, List<&2, S.Question>, qs => Questions.tail(qs), Con{x, xs}, Con{q, more}, e)
        )
      }
    case Con{x, xs} 1n+a:
      drop_at(xs, a, q, more, e)

# The world of found
# ------------------

def body_closed(w: List<&2, Bk.Term>, -k: List<&2, Word(8n)>, -v: Bk.Term) -> {D.World.body(Nil{}, w, k, v) == v : Bk.Term}:
  match w:
    case Nil{}:
      {==}
    case Con{x, xs}:
      {==}

# an instance with no open def: its book in any world is the book itself
def fill_closed(ds: List<&2, Bk.Def>, +w: List<&2, Bk.Term>) -> {D.Defs.fill(ds, Nil{}, w) == ds : List<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      %Equal.sym(Bk.Term, D.World.body(Nil{}, w, k, v), v, body_closed(w, k, v)) : {Con{Bk.Def{k, T, _, o}, D.Defs.fill(rest, Nil{}, w)} == Con{Bk.Def{k, T, v, o}, rest} : List<&2, Bk.Def>}
      %Equal.sym(List<&2, Bk.Def>, D.Defs.fill(rest, Nil{}, w), rest, fill_closed(rest, w)) : {Con{Bk.Def{k, T, v, o}, _} == Con{Bk.Def{k, T, v, o}, rest} : List<&2, Bk.Def>}
      {==}

# Open
# ----
#
# law_meets(~sound: Prove.Sound(), ~named: Represents.Named()) -> L.Law.Meets() is not
# written. What is left of the page law, in the order of the proof:
#
# 1. All tags of a question (Question.open, Rest.open): when no hint is left, the tag that the
#    question gives EACH position agrees (D.tag is the tag of the first one that names the
#    position: position.eq). Blocked by a restatement, not by a fact: Contract.Matches asks
#    for a list of positions in one call, so One.Ok must give n proofs (Many), and step.asked
#    gives one. The world is any world w with {D.Instance.fill(i, w) == L.Instance.book(i)}:
#    fill_closed gives it for an instance with no open def. With open defs it needs that no
#    two defs of the book have one name, which nothing gives today.
# 2. The rows (Rows.of), by induction with drop_at: each row is at a position of the batch,
#    its verdict is true, the rows are at most n, and n is at most the limit (Nat.min).
# 3. The done clause is FALSE with Covers of laws.bend (Empty): a page that says done must
#    give a session that covers each position of the batch. Covers must be, for a session
#    Session{_, b, _, _, next}: the position is below next and b has a question at it. Then
#    the proof needs: a row for each such position from the old next on, and
#    {S.Questions.drop(m, batch) == Nil{}} -> a position with a question is below m.
#
# Represents.Named is false with Represents of laws.bend, and so is Prove.Sound for a checker
# that passes any def: Sound and Tracked do not tie the compiled instance to the instance.
