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
import ../Core/solver_laws.bend as Sl

# The supersolver meets the contract
# ==================================
#
# Law.Meets of laws.bend, from named hypotheses. NOT whole: the start law and the end law are
# proven; the compile law is proven from Compiled.Tied and Compiled.Checked; of the page law,
# what one tag of a question leaves open is (step.asked). The end of this file says what is
# open.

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
  @c: S.Compiled -> @i: D.Instance -> @k: List<&2, Word(8n)> -> @j: Nat -> {
    S.Compiled.index(c, k) == Some{j} : Maybe<&2, Nat>
  } -> L.Represents(c, i) -> Sigma<
    L.Represents(Proved.c(S.Compiled.prove(c, j)), i),
    _ => {Proved.bad(S.Compiled.prove(c, j)) == None{} : Maybe<&2, Nat>} -> {
      Proved.stopped(S.Compiled.prove(c, j)) == False{} : Bool
    } -> @n: Nat -> Many(n, D.Proven<Sl.Instance.book(i), k>)>

# OPEN. A name with no index has no def in the instance's book. The first part of L.Tied
# gives it, with the lemma that Ev.Book.get finds nothing where Lv.Book.index finds nothing.
# It stays a hypothesis for one reason: Represents is a function, which is used once, and this
# gives it back
def Represents.Named() -> Type:
  @c: S.Compiled -> @i: D.Instance -> @k: List<&2, Word(8n)> -> L.Represents(c, i) -> Sigma<
    L.Represents(c, i),
    _ => {S.Compiled.index(c, k) == None{} : Maybe<&2, Nat>} -> {
      Ev.Book.get(Sl.Instance.book(i), k) == None{} : Maybe<Bk.Def>
    }>

# The compile law
# ---------------

# OPEN: Compiled.of gives the tie. It asks the laws of the trie of names (T.Names.of), that
# T.Tm.of gives a term whose meaning is the term that it got and that names only what the
# compiled instance holds, that S.Tables.go and M.Table.of put each def at its place, and
# that T.Labels.defs gives each name one number
def Compiled.Tied() -> Type:
  @i: D.Instance -> L.Tied(S.Compiled.of(i), i)

# OPEN: a fresh compiled instance has nothing as checked. It asks that it has no log (as
# fresh for the table pv), and that no def of a book has a name of the empty list
def Compiled.Checked() -> Type:
  @i: D.Instance -> L.Checked(S.Compiled.of(i), i)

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
def fresh(i: D.Instance, j: Nat) -> {S.Compiled.is_proven(S.Compiled.of(i), j) == False{} : Bool}:
  match i:
    case D.Instance{+ds, open}:
      fresh.defs(
        T.Labels.defs(ds, T.Labels.new()),
        T.Names.of(ds, 0n),
        T.Dfs.go(ds, T.Names.of(ds, 0n), T.Labels.numbers(T.Labels.defs(ds, T.Labels.new()))),
        j
      )

# a Bool that is True and False
def both(-X: Type, -b: Bool, t: {b == True{} : Bool}, f: {b == False{} : Bool}) -> X:
  Tp.no(X, Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, t), f))

# a fresh compiled instance represents the instance: it has nothing as proven, and the two
# hypotheses give the tie and what is checked
def represents_fresh(+i: D.Instance, tied: L.Tied(S.Compiled.of(i), i), checked: L.Checked(S.Compiled.of(i), i)) -> L.Represents(S.Compiled.of(i), i):
  Tuple{
    k => j => at => proven => both(D.Proven<Sl.Instance.book(i), k>, S.Compiled.is_proven(S.Compiled.of(i), j), proven, fresh(i, j)),
    Tuple{
      d => k => j => at => proven => out => both(
        D.Proven<Sl.Instance.book(L.Instance.put(i, d)), k>,
        S.Compiled.is_proven(S.Compiled.of(i), j),
        proven,
        fresh(i, j)
      ),
      Tuple{tied, checked}
    }
  }

def compile.of(~tied: Compiled.Tied(), ~checked: Compiled.Checked(), +i: D.Instance, fuel: U32) -> Contract.GetCompiledInstanceAndRemainingFuelFromInstanceAndFuel.Sound.Of(
  D.domain(),
  L.solver(),
  i,
  fuel,
  S.Solver.compile(i, fuel)
):
  Tuple{Nums.u32_le_refl(fuel), represents_fresh(i, tied(i), checked(i))}

def law_compile(~tied: Compiled.Tied(), ~checked: Compiled.Checked()) -> Contract.GetCompiledInstanceAndRemainingFuelFromInstanceAndFuel.Sound(D.domain(), L.solver()):
  instance => fuel => compile.of(tied, checked, instance, fuel)

# The start law and the end law
# -----------------------------

def drop_zero(qs: List<&2, D.Question>) -> {D.Questions.drop(0n, qs) == qs : List<&2, D.Question>}:
  match qs:
    case Nil{}:
      {==}
    case Con{q, more}:
      {==}

def lt_zero(n: Nat) -> {Nat.is_lt(n, 0n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      {==}

# a new session covers no position: no position is below 0
def start.covers(-c: S.Compiled, -b: List<&2, D.Question>, -q: Contract.ImpliedVerdict, +at: Nat, cov: L.Covers(S.Solver.start(c, b, q), at)) -> Empty:
  match cov:
    case Tuple{lt, _}:
      both(Empty, Nat.is_lt(at, 0n), lt, lt_zero(at))

def law_start() -> Contract.GetSessionFromCompiledInstanceAndQuestionBatchAndImpliedVerdict.Sound(D.domain(), L.solver()):
  instance => compiled => represents => question_batch => implied_verdict =>
    Tuple{Tuple{represents, Tuple{{==}, drop_zero(question_batch)}}, position => covered => (+at = position; start.covers(compiled, question_batch, implied_verdict, at, covered))}

def end.of(
  i: D.Instance,
  batch: List<&2, D.Question>,
  implied: Contract.ImpliedVerdict,
  s: S.Session,
  serves: L.Serves(s, i, batch, implied)
) -> Contract.GetCompiledInstanceAndQuestionBatchFromSession.Sound.Of(D.domain(), L.solver(), i, batch, S.Solver.end(s)):
  match s serves:
    case S.Session{c, b, _, left, next} Tuple{represents, Tuple{same, _}}:
      Tuple{
        represents,
        position => Equal.cong(
          List<&2, D.Question>,
          Maybe<&1, D.Question>,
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
def One.Ok(i: D.Instance, w: List<&2, Bk.Term>, k: List<&2, Word(8n)>, claim: D.Claim, tag: Contract.Tag) -> Type:
  @constraint: D.Constraint -> {
    D.constraint_at(i, D.Position{k, claim}) == Some{constraint} : Maybe<&1, D.Constraint>
  } -> Contract.Agrees(tag, D.Holds(constraint, w))

# what one tag owes, from what is open before it (o) to what is open after it (p): the
# compiled instance still represents the instance; and when nothing is open after it,
# nothing was open before it, and the claim does what the tag asks
def Step(i: D.Instance, w: List<&2, Bk.Term>, k: List<&2, Word(8n)>, claim: D.Claim, tag: Contract.Tag, o: S.Open, p: S.Open) -> Type:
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

def step.same(-i: D.Instance, -w: List<&2, Bk.Term>, -k: List<&2, Word(8n)>, -claim: D.Claim, -tag: Contract.Tag, -o: S.Open, rep: L.Represents(S.Open.compiled(o), i), ok: One.Ok(i, w, k, claim, tag)) -> Step(i, w, k, claim, tag, o, o):
  Tuple{rep, e => Tuple{e, ok}}

# a tag that leaves a hint: nothing is to show
def step.hint(-i: D.Instance, -w: List<&2, Bk.Term>, -k: List<&2, Word(8n)>, -claim: D.Claim, -tag: Contract.Tag, -h: S.Hint, o: S.Open, rep: L.Represents(S.Open.compiled(o), i)) -> Step(i, w, k, claim, tag, o, S.Open.hint(h, o)):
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
def none.ok(-w: List<&2, Bk.Term>, +k: List<&2, Word(8n)>, claim: D.Claim, -tag: Contract.Tag, i: D.Instance, none: {Ev.Book.get(Sl.Instance.book(i), k) == None{} : Maybe<Bk.Def>}) -> One.Ok(i, w, k, claim, tag):
  match i:
    case D.Instance{+ds, open}:
      constraint => h => none.ok.if(
        Contract.Agrees(tag, D.Holds(constraint, w)),
        Ev.Book.get(ds, k),
        D.Constraint{D.Instance{ds, open}, D.Position{k, claim}},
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
  D.constraint_at.if(m, D.Constraint{D.Instance{ds, open}, D.Position{k, D.Claim.Proven{}}}) == Some{constraint} : Maybe<&1, D.Constraint>
}, pr: D.Proven<D.Defs.fill(ds, open, w), k>) -> D.Holds(constraint, w):
  match m:
    case None{}:
      Nums.no(D.Holds(constraint, w), Equal.cong(Maybe<&1, D.Constraint>, Bool, x => Maybe.is_some(&1, D.Constraint, x), None{}, Some{constraint}, h))
    case Some{d}:
      %h : Holds.some(_, w)
      pr

# the def is proven in the instance's book, and the world w fills the book with its own
# bodies: the claim that the def is proven holds in w
def proven.ok(-w: List<&2, Bk.Term>, +k: List<&2, Word(8n)>, i: D.Instance, own: {D.Instance.fill(i, w) == Sl.Instance.book(i) : List<&2, Bk.Def>}, pr: D.Proven<Sl.Instance.book(i), k>) -> One.Ok(i, w, k, D.Claim.Proven{}, Contract.Obey{}):
  match i:
    case D.Instance{+ds, +open}:
      constraint => h => proven.ok.if(w, ds, open, k, Ev.Book.get(ds, k), constraint, h, proven.fill(k, D.Defs.fill(ds, open, w), ds, own, pr))

# what a proof of the def j leaves open
def step.proved(
  +i: D.Instance,
  -w: List<&2, Bk.Term>,
  +k: List<&2, Word(8n)>,
  -j: Nat,
  own: {D.Instance.fill(i, w) == Sl.Instance.book(i) : List<&2, Bk.Def>},
  p: S.Proved,
  o: S.Open,
  rep: L.Represents(Proved.c(p), i),
  fact: {Proved.bad(p) == None{} : Maybe<&2, Nat>} -> {Proved.stopped(p) == False{} : Bool} -> D.Proven<Sl.Instance.book(i), k>
) -> Step(i, w, k, D.Claim.Proven{}, Contract.Obey{}, o, S.Open.proved(p, j, D.Position{k, D.Claim.Proven{}}, o)):
  match p o:
    case S.Proved{c, None{}, False{}} S.Open{hints, reads, c0}:
      Tuple{rep, e => Tuple{e, proven.ok(w, k, i, own, fact({==}, {==}))}}
    case S.Proved{c, Some{b}, False{}} S.Open{hints, reads, c0}:
      Tuple{
        rep,
        e => hints.no(
          Sigma<{hints == Nil{} : List<&2, S.Hint>}, _ => One.Ok(i, w, k, D.Claim.Proven{}, Contract.Obey{})>,
          S.Hint.bad(Nat.is_eq(b, j), D.Position{k, D.Claim.Proven{}}, S.Compiled.key(c, b)),
          hints,
          e
        )
      }
    case S.Proved{c, None{}, True{}} S.Open{hints, reads, c0}:
      Tuple{
        rep,
        e => hints.no(
          Sigma<{hints == Nil{} : List<&2, S.Hint>}, _ => One.Ok(i, w, k, D.Claim.Proven{}, Contract.Obey{})>,
          S.Hint.fuel{D.Position{k, D.Claim.Proven{}}},
          hints,
          e
        )
      }
    case S.Proved{c, Some{b}, True{}} S.Open{hints, reads, c0}:
      Tuple{
        rep,
        e => hints.no(
          Sigma<{hints == Nil{} : List<&2, S.Hint>}, _ => One.Ok(i, w, k, D.Claim.Proven{}, Contract.Obey{})>,
          S.Hint.fuel{D.Position{k, D.Claim.Proven{}}},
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
  i: D.Instance,
  -w: List<&2, Bk.Term>,
  +k: List<&2, Word(8n)>,
  claim: D.Claim,
  -tag: Contract.Tag,
  -o: S.Open,
  at: {S.Compiled.index(S.Open.compiled(o), k) == None{} : Maybe<&2, Nat>},
  got: Sigma<
    L.Represents(S.Open.compiled(o), i),
    _ => {S.Compiled.index(S.Open.compiled(o), k) == None{} : Maybe<&2, Nat>} -> {
      Ev.Book.get(Sl.Instance.book(i), k) == None{} : Maybe<Bk.Def>
    }>
) -> Step(i, w, k, claim, tag, o, o):
  match got:
    case Tuple{rep, none}:
      step.same(i, w, k, claim, tag, o, rep, none.ok(w, k, claim, tag, i, none(at)))

# the name has the index j: the hypothesis Sound gives what the proof of the def j leaves open
def step.checked(
  +i: D.Instance,
  -w: List<&2, Bk.Term>,
  +k: List<&2, Word(8n)>,
  +j: Nat,
  own: {D.Instance.fill(i, w) == Sl.Instance.book(i) : List<&2, Bk.Def>},
  +o: S.Open,
  got: Sigma<
    L.Represents(Proved.c(S.Compiled.prove(S.Open.compiled(o), j)), i),
    _ => {Proved.bad(S.Compiled.prove(S.Open.compiled(o), j)) == None{} : Maybe<&2, Nat>} -> {
      Proved.stopped(S.Compiled.prove(S.Open.compiled(o), j)) == False{} : Bool
    } -> @n: Nat -> Many(n, D.Proven<Sl.Instance.book(i), k>)>
) -> Step(
  i,
  w,
  k,
  D.Claim.Proven{},
  Contract.Obey{},
  o,
  S.Open.proved(S.Compiled.prove(S.Open.compiled(o), j), j, D.Position{k, D.Claim.Proven{}}, o)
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
        bad => stopped => many.one(D.Proven<Sl.Instance.book(i), k>, fact(bad, stopped, 1n))
      )

# what one tag of a question leaves open (Asked.open), from the two hypotheses
def step.asked(
  ~sound: Prove.Sound(),
  ~named: Represents.Named(),
  +i: D.Instance,
  -w: List<&2, Bk.Term>,
  own: {D.Instance.fill(i, w) == Sl.Instance.book(i) : List<&2, Bk.Def>},
  claim: D.Claim,
  tag: Contract.Tag,
  +k: List<&2, Word(8n)>,
  mi: Maybe<&2, Nat>,
  +o: S.Open,
  at: {S.Compiled.index(S.Open.compiled(o), k) == mi : Maybe<&2, Nat>},
  rep: L.Represents(S.Open.compiled(o), i)
) -> Step(i, w, k, claim, tag, o, S.Asked.open(claim, tag, k, mi, o)):
  match claim tag mi:
    case D.Claim.Proven{} Contract.Ignore{} None{}:
      step.same(i, w, k, D.Claim.Proven{}, Contract.Ignore{}, o, rep, constraint => h => Unit{})
    case D.Claim.Proven{} Contract.Ignore{} Some{j}:
      step.same(i, w, k, D.Claim.Proven{}, Contract.Ignore{}, o, rep, constraint => h => Unit{})
    case D.Claim.True{} Contract.Ignore{} None{}:
      step.same(i, w, k, D.Claim.True{}, Contract.Ignore{}, o, rep, constraint => h => Unit{})
    case D.Claim.True{} Contract.Ignore{} Some{j}:
      step.same(i, w, k, D.Claim.True{}, Contract.Ignore{}, o, rep, constraint => h => Unit{})
    case D.Claim.Proven{} Contract.Obey{} None{}:
      step.unnamed(i, w, k, D.Claim.Proven{}, Contract.Obey{}, o, at, named(S.Open.compiled(o), i, k, rep))
    case D.Claim.Proven{} Contract.Break{} None{}:
      step.unnamed(i, w, k, D.Claim.Proven{}, Contract.Break{}, o, at, named(S.Open.compiled(o), i, k, rep))
    case D.Claim.True{} Contract.Obey{} None{}:
      step.unnamed(i, w, k, D.Claim.True{}, Contract.Obey{}, o, at, named(S.Open.compiled(o), i, k, rep))
    case D.Claim.True{} Contract.Break{} None{}:
      step.unnamed(i, w, k, D.Claim.True{}, Contract.Break{}, o, at, named(S.Open.compiled(o), i, k, rep))
    case D.Claim.Proven{} Contract.Obey{} Some{+j}:
      step.checked(i, w, k, j, own, o, sound(S.Open.compiled(o), i, k, j, at, rep))
    case D.Claim.Proven{} Contract.Break{} Some{j}:
      step.hint(i, w, k, D.Claim.Proven{}, Contract.Break{}, S.Hint.open{D.Position{k, D.Claim.Proven{}}, Contract.Break{}}, o, rep)
    case D.Claim.True{} Contract.Obey{} Some{j}:
      step.hint(i, w, k, D.Claim.True{}, Contract.Obey{}, S.Hint.open{D.Position{k, D.Claim.True{}}, Contract.Obey{}}, o, rep)
    case D.Claim.True{} Contract.Break{} Some{j}:
      step.hint(i, w, k, D.Claim.True{}, Contract.Break{}, S.Hint.open{D.Position{k, D.Claim.True{}}, Contract.Break{}}, o, rep)

# Positions
# ---------

def claim.eq(a: D.Claim, b: D.Claim, e: {D.Claim.is_eq(a, b) == True{} : Bool}) -> {a == b : D.Claim}:
  match a b:
    case D.Claim.Proven{} D.Claim.Proven{}:
      {==}
    case D.Claim.True{} D.Claim.True{}:
      {==}
    case D.Claim.Proven{} D.Claim.True{}:
      Np.ft({D.Claim.Proven{} == D.Claim.True{} : D.Claim}, e)
    case D.Claim.True{} D.Claim.Proven{}:
      Np.ft({D.Claim.True{} == D.Claim.Proven{} : D.Claim}, e)

# positions that compare equal are equal: the tag that a question gives a position is the
# tag of the first one that it names with this name and this claim
def position.eq(p: D.Position, q: D.Position, +e: {D.Position.is_eq(p, q) == True{} : Bool}) -> {p == q : D.Position}:
  match p q:
    case D.Position{+k, +c} D.Position{+n, +d}:
      %Np.name.eq(k, n, Np.and.l(Sd.Name.is_eq(k, n), D.Claim.is_eq(c, d), e)) : {D.Position{k, c} == D.Position{_, d} : D.Position}
      %claim.eq(c, d, Np.and.r(Sd.Name.is_eq(k, n), D.Claim.is_eq(c, d), e)) : {D.Position{k, c} == D.Position{k, _} : D.Position}
      {==}

# The session
# -----------

def Questions.tail(qs: List<&2, D.Question>) -> List<&2, D.Question>:
  match qs:
    case Nil{}:
      Nil{}
    case Con{q, more}:
      more

# the questions that are left from a position on: the batch has the first of them at the
# position, and the rest are left from the next position on
def drop_at(batch: List<&2, D.Question>, at: Nat, -q: D.Question, -more: List<&2, D.Question>, +e: {
  D.Questions.drop(at, batch) == Con{q, more} : List<&2, D.Question>
}) -> Sigma<
  {D.question_at(batch, at) == Some{q} : Maybe<&1, D.Question>},
  _ => {D.Questions.drop(1n+at, batch) == more : List<&2, D.Question>}>:
  match batch at:
    case Nil{} 0n:
      Tuple{
        Equal.cong(List<&2, D.Question>, Maybe<&1, D.Question>, qs => D.question_at(qs, 0n), Nil{}, Con{q, more}, e),
        Equal.cong(List<&2, D.Question>, List<&2, D.Question>, qs => Questions.tail(qs), Nil{}, Con{q, more}, e)
      }
    case Nil{} 1n+a:
      Tuple{
        Equal.cong(List<&2, D.Question>, Maybe<&1, D.Question>, qs => D.question_at(qs, 0n), Nil{}, Con{q, more}, e),
        Equal.cong(List<&2, D.Question>, List<&2, D.Question>, qs => Questions.tail(qs), Nil{}, Con{q, more}, e)
      }
    case Con{x, +xs} 0n:
      Tuple{
        Equal.cong(List<&2, D.Question>, Maybe<&1, D.Question>, qs => D.question_at(qs, 0n), Con{x, xs}, Con{q, more}, e),
        Equal.trans(
          List<&2, D.Question>,
          D.Questions.drop(0n, xs),
          xs,
          more,
          drop_zero(xs),
          Equal.cong(List<&2, D.Question>, List<&2, D.Question>, qs => Questions.tail(qs), Con{x, xs}, Con{q, more}, e)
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
#    gives one. The world is any world w with {D.Instance.fill(i, w) == Sl.Instance.book(i)}:
#    fill_closed gives it for an instance with no open def. With open defs it needs that no
#    two defs of the book have one name, which nothing gives today.
# 2. The rows (Rows.of), by induction with drop_at: each row is at a position of the batch,
#    its verdict is true, the rows are at most n, and n is at most the limit (Nat.min).
# 3. The gaps and the done clause, with Covers of laws.bend: a row for each position with a
#    question from the old next on, and {D.Questions.drop(m, batch) == Nil{}} -> a position
#    with a question is below m.
#
# Prove.Sound is not proven: it joins the soundness of the check (Terms/proofs) with the walk
# of Prove.go, from the four halves of Represents.
