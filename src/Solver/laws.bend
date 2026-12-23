import Base
import ../Book/impl.bend as Bk
import ../Shared/shared.bend as Sd
import ../Eval/impl.bend as Ev
import ../Theory/impl.bend as Th
import ../Theory/live.bend as Lv
import ../solver_contract/spec.bend as Contract
import ./Terms/impl.bend as T
import ./Terms/machine.bend as M
import ./Terms/show.bend as Sh
import ./Terms/meaning.bend as Mn
import ./impl.bend as S
import ./spec.bend as D

# Laws
# ====
#
# The statements of the supersolver's laws in Bend2. A law is a type here; its proof is a def
# of that type. The two laws that tie the domain to the kernel's theory are stated in Lean.
#
#   Law.Meets   the supersolver meets the Solver Contract for the domain of spec.bend
#   Law.Edit    an edit of what represents an instance represents the edited instance
#
# laws2.bend has the laws of what is not an operation of the contract: the answers of
# compiled code, a fill as a witness, a counterexample for each none, a fact for the backend.

# Parts
# -----

def Instance.book(i: S.Instance) -> List<&2, Bk.Def>:
  match i:
    case S.Instance{ds, _}:
      ds

def Def.name(d: Bk.Def) -> List<&2, Word(8n)>:
  match d:
    case Bk.Def{k, _, _, _}:
      k

def Defs.put.if(same: Bool, d: Bk.Def, old: Bk.Def, rest: Unit -> List<&2, Bk.Def>, tail: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match same:
    case True{}:
      Con{d, tail}
    case False{}:
      Con{old, rest(Unit{})}

# the defs, with the def d in the place of the first def of its name, or as a new last def
def Defs.swap(ds: List<&2, Bk.Def>, +d: Bk.Def) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      [d]
    case Con{+old, +tail}:
      Defs.put.if(Sd.Name.is_eq(Def.name(old), Def.name(d)), d, old, u => Defs.swap(tail, d), tail)

def Defs.count.if(same: Bool, n: Nat) -> Nat:
  match same:
    case True{}:
      1n+n
    case False{}:
      n

# how many of the defs have the name k
def Defs.count(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{d, tail}:
      Defs.count.if(Sd.Name.is_eq(Def.name(d), k), Defs.count(tail, k))

def Defs.add(ds: List<&2, Bk.Def>, d: Bk.Def) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      [d]
    case Con{old, tail}:
      Con{old, Defs.add(tail, d)}

def Defs.put.at(twice: Bool, ds: List<&2, Bk.Def>, d: Bk.Def) -> List<&2, Bk.Def>:
  match twice:
    case True{}:
      Defs.add(ds, d)
    case False{}:
      Defs.swap(ds, d)

# the defs after an edit with the def d: d in the place of the def of its name, or as a new
# last def when no def has the name. When two or more defs have the name, d is one more def
# of it at the end: such a name is never found, before the edit and after it
def Defs.put(+ds: List<&2, Bk.Def>, +d: Bk.Def) -> List<&2, Bk.Def>:
  Defs.put.at(Nat.is_gt(Defs.count(ds, Def.name(d)), 1n), ds, d)

# the instance after an edit with the def d
def Instance.put(i: S.Instance, d: Bk.Def) -> S.Instance:
  match i:
    case S.Instance{ds, open}:
      S.Instance{Defs.put(ds, d), open}

def Edited.compiled(e: S.Edited) -> S.Compiled:
  match e:
    case S.Edited{c, _}:
      c

def Edited.again(e: S.Edited) -> List<&2, Nat>:
  match e:
    case S.Edited{_, again}:
      again

# xs has the number n
def Nats.In(xs: List<&2, Nat>, n: Nat) -> Type:
  match xs:
    case Nil{}:
      Empty
    case Con{h, t}:
      Either<{h == n : Nat}, Nats.In(t, n)>

# rows has the row r
def Rows.In(rows: List<&2, S.Row>, r: S.Row) -> Type:
  match rows:
    case Nil{}:
      Empty
    case Con{h, t}:
      Either<{h == r : S.Row}, Rows.In(t, r)>

def Row.at(r: S.Row) -> Nat:
  match r:
    case S.Row{at, _, _, _}:
      at

def Row.verdict(r: S.Row) -> Contract.Verdict:
  match r:
    case S.Row{_, verdict, _, _}:
      verdict

def Page.rows(p: S.Page) -> List<&2, S.Row>:
  match p:
    case S.Page{rows}:
      rows

# The relations of the solver
# ---------------------------

# each def that the compiled instance has as proven is proven in the instance's book
def Sound(c: S.Compiled, i: S.Instance) -> Type:
  @k: List<&2, Word(8n)> -> @j: Nat -> {S.Compiled.index(c, k) == Some{j} : Maybe<&2, Nat>} -> {
    S.Compiled.is_proven(c, j) == True{} : Bool
  } -> D.Proven<Instance.book(i), k>

# after an edit with any def d, each def that the compiled instance has as proven, and that
# the edit does not give to ask again, is proven in the edited instance's book
def Tracked(c: S.Compiled, i: S.Instance) -> Type:
  @d: Bk.Def -> @k: List<&2, Word(8n)> -> @j: Nat -> {
    S.Compiled.index(c, k) == Some{j} : Maybe<&2, Nat>
  } -> {S.Compiled.is_proven(c, j) == True{} : Bool} -> (Nats.In(Edited.again(S.Solver.edit(c, d)), j) -> Empty) -> D.Proven<
    Instance.book(Instance.put(i, d)),
    k>

# The tie: the compiled instance holds the instance's book
# ------------------------------------------------------

# the names that the compiled instance holds: of a def by its index, of a label by its number
def Compiled.ns(c: S.Compiled) -> Sh.Names:
  match c:
    case S.Compiled{labels, _, _, keys, _, _, _, _, _, _, _}:
      S.Fill.names(keys, labels)

# how many labels the compiled instance has
def Compiled.labels(c: S.Compiled) -> Nat:
  match c:
    case S.Compiled{T.Labels{_, _, count}, _, _, _, _, _, _, _, _, _, _}:
      count

# the type, the body, and the body that unfolds, of the def at the index j
def Compiled.type(c: S.Compiled, j: Nat) -> Maybe<&2, T.Tm>:
  match c:
    case S.Compiled{_, _, _, _, tt, _, _, _, _, _, _}:
      M.Table.get(T.Tm, tt, j)

def Compiled.body(c: S.Compiled, j: Nat) -> Maybe<&2, T.Tm>:
  match c:
    case S.Compiled{_, _, _, _, _, _, all, _, _, _, _}:
      M.Table.get(T.Tm, all, j)

def Compiled.unfolds(c: S.Compiled, j: Nat) -> Maybe<&2, T.Tm>:
  match c:
    case S.Compiled{_, _, _, _, _, tb, _, _, _, _, _}:
      M.Table.get(T.Tm, tb, j)

# m is no index, or an index after j
def Index.After(m: Maybe<&2, Nat>, j: Nat) -> Type:
  match m:
    case None{}:
      Unit
    case Some{d}:
      Sigma<{Nat.is_lt(d, j) == False{} : Bool}, _ => {Nat.is_eq(d, j) == False{} : Bool}>

# the label's number is below n
def Label.Kept(k: T.Label, n: Nat) -> Type:
  match k:
    case T.Label{i}:
      {Nat.is_lt(i, n) == True{} : Bool}

def Labels.Kept(ks: List<&2, T.Label>, +n: Nat) -> Type:
  match ks:
    case Nil{}:
      Unit
    case Con{k, rest}:
      Sigma<Label.Kept(k, n), _ => Labels.Kept(rest, n)>

# the term t, as a part of the def at the index j, names only what the compiled instance
# holds: a def by an index that is the index of the name that the compiled instance has for
# it; by its name (Out) only a name of no def, or of a def after j; a label by a number below
# the count of the labels
def Tm.Kept(+c: S.Compiled, +j: Nat, t: T.Tm) -> Type:
  match t:
    case T.Tm.Var{_}:
      Unit
    case T.Tm.Ref{+d}:
      {S.Compiled.index(c, S.Compiled.key(c, d)) == Some{d} : Maybe<&2, Nat>}
    case T.Tm.Out{k}:
      Index.After(S.Compiled.index(c, k), j)
    case T.Tm.Ann{x, A}:
      Sigma<Tm.Kept(c, j, x), _ => Tm.Kept(c, j, A)>
    case T.Tm.Let{_, v, f}:
      Sigma<Tm.Kept(c, j, v), _ => Tm.Kept(c, j, f)>
    case T.Tm.Typ{q}:
      Tm.Kept(c, j, q)
    case T.Tm.Min{a, b}:
      Sigma<Tm.Kept(c, j, a), _ => Tm.Kept(c, j, b)>
    case T.Tm.All{_, A, B}:
      Sigma<Tm.Kept(c, j, A), _ => Tm.Kept(c, j, B)>
    case T.Tm.Lam{_, f}:
      Tm.Kept(c, j, f)
    case T.Tm.App{_, f, x}:
      Sigma<Tm.Kept(c, j, f), _ => Tm.Kept(c, j, x)>
    case T.Tm.Sig{_, A, B}:
      Sigma<Tm.Kept(c, j, A), _ => Tm.Kept(c, j, B)>
    case T.Tm.Tup{_, a, b}:
      Sigma<Tm.Kept(c, j, a), _ => Tm.Kept(c, j, b)>
    case T.Tm.Prj{h}:
      Tm.Kept(c, j, h)
    case T.Tm.Enu{ks}:
      Labels.Kept(ks, Compiled.labels(c))
    case T.Tm.Lab{k}:
      Label.Kept(k, Compiled.labels(c))
    case T.Tm.Mat{k, h, m}:
      Sigma<Label.Kept(k, Compiled.labels(c)), _ => Sigma<Tm.Kept(c, j, h), _ => Tm.Kept(c, j, m)>>
    case T.Tm.Efq{}:
      Unit
    case T.Tm.Eql{a, b, A}:
      Sigma<Tm.Kept(c, j, a), _ => Sigma<Tm.Kept(c, j, b), _ => Tm.Kept(c, j, A)>>
    case T.Tm.Rfl{}:
      Unit
    case T.Tm.Rwt{e, P, f}:
      Sigma<Tm.Kept(c, j, e), _ => Sigma<Tm.Kept(c, j, P), _ => Tm.Kept(c, j, f)>>

# the compiled instance has the def d at the index j: its name; a type B and a body w whose
# meaning (Terms/meaning.bend, with the names that the compiled instance holds) is the def's
# type and body, and that name only what the compiled instance holds; and a body that
# unfolds exactly when the def is not opaque
def Def.Held(+c: S.Compiled, +j: Nat, d: Bk.Def) -> Type:
  match d:
    case Bk.Def{n, A, v, o}:
      Sigma<
        {M.Table.get(List<&2, Word(8n)>, S.Compiled.keys(c), j) == Some{n} : Maybe<&2, List<&2, Word(8n)>>},
        _ => Sigma<
          T.Tm,
          B => Sigma<
            T.Tm,
            w => Sigma<
              {Compiled.type(c, j) == Some{B} : Maybe<&2, T.Tm>},
              _ => Sigma<
                {Mn.Tm.back(Compiled.ns(c), B) == A : Bk.Term},
                _ => Sigma<
                  Tm.Kept(c, j, B),
                  _ => Sigma<
                    {Compiled.body(c, j) == Some{w} : Maybe<&2, T.Tm>},
                    _ => Sigma<
                      {Mn.Tm.back(Compiled.ns(c), w) == v : Bk.Term},
                      _ => Sigma<Tm.Kept(c, j, w), _ => {Compiled.unfolds(c, j) == M.Df.body(o, w) : Maybe<&2, T.Tm>}>>>>>>>>>

# the third half of Represents. In its order: the index that the compiled instance has for a
# name is the place of the first def of that name in the book, and none when the book has no
# def of it; it counts as many defs as the book has; at the index of a name it has the first
# def of that name (Def.Held); and two labels with numbers below the count of the labels have
# one name exactly when they have one number.
#
# What the proven theorems take from it. live_back (Terms/proofs/live.bend): its Tm.Agrees is
# Tm.Kept with the first part, and its Labels.Distinct is the last part for the list of the
# numbers below the count. run_pars (Terms/values.bend) does NOT connect yet, in two points:
# its Names.Apart asks of ALL numbers, and is false of each compiled instance (two numbers
# from the count on have the name of the last label); and its Table.Agrees asks of each index
# that the body is closed and is the body of the first def of its name, which the tie gives
# only at the index of a name and says nothing on closed: a second def of a name has a body in
# the table that no term names, and a def whose own check did not pass can have a body with a
# loose variable. Both need run_pars to ask only of what a state names
def Tied(c: S.Compiled, i: S.Instance) -> Type:
  Sigma<
    @k: List<&2, Word(8n)> -> {S.Compiled.index(c, k) == Lv.Book.index(Instance.book(i), k) : Maybe<&2, Nat>},
    _ => Sigma<
      {S.Compiled.count(c) == List.length(&2, Bk.Def, Instance.book(i)) : Nat},
      _ => Sigma<
        @k: List<&2, Word(8n)> -> @j: Nat -> {S.Compiled.index(c, k) == Some{j} : Maybe<&2, Nat>} -> Sigma<
          Bk.Def,
          d => Sigma<{Ev.Book.get(Instance.book(i), k) == Some{d} : Maybe<Bk.Def>}, _ => Def.Held(c, j, d)>>,
        _ => @a: Nat -> @b: Nat -> {Nat.is_lt(a, Compiled.labels(c)) == True{} : Bool} -> {
          Nat.is_lt(b, Compiled.labels(c)) == True{} : Bool
        } -> {
          T.Label.is_eq(T.Label{a}, T.Label{b}) == Sd.Name.is_eq(
            Mn.Label.back(Compiled.ns(c), T.Label{a}),
            Mn.Label.back(Compiled.ns(c), T.Label{b})
          ) : Bool
        }>>>

# What is checked
# ---------------

# each read of the log is of a def of js
def Log.In(log: List<&2, Nat>, +js: List<&2, Nat>) -> Type:
  match log:
    case Nil{}:
      Unit
    case Con{r, rest}:
      Sigma<Nats.In(js, Nat.div(r, 2n)), _ => Log.In(rest, js)>

# the names that the compiled instance has for the indexes js
def Keys.of(js: List<&2, Nat>, +c: S.Compiled) -> List<&2, List<&2, Word(8n)>>:
  match js:
    case Nil{}:
      Nil{}
    case Con{j, rest}:
      Con{S.Compiled.key(c, j), Keys.of(rest, c)}

# the compiled instance has the def j as checked, with reads in all: j is the index of its
# name; the book has ONE def of that name; the compiled instance has a log for j and j does
# not owe a comparison; and each read of that log is of a def of all
def Checked.One(c: S.Compiled, i: S.Instance, all: List<&2, Nat>, j: Nat) -> Type:
  Sigma<
    {S.Compiled.index(c, S.Compiled.key(c, j)) == Some{j} : Maybe<&2, Nat>},
    _ => Sigma<
      {List.length(&2, Bk.Def, D.Defs.keep(Instance.book(i), [S.Compiled.key(c, j)])) == 1n : Nat},
      _ => Sigma<
        List<&2, Nat>,
        log => Sigma<
          {S.Compiled.log(c, j) == Some{log} : Maybe<&2, List<&2, Nat>>},
          _ => Sigma<{S.Status.is_owes(S.Compiled.status(c, j)) == False{} : Bool}, _ => Log.In(log, all)>>>>>

def Checked.All(+c: S.Compiled, +i: S.Instance, +all: List<&2, Nat>, js: List<&2, Nat>) -> Type:
  match js:
    case Nil{}:
      Unit
    case Con{j, rest}:
      Sigma<Checked.One(c, i, all, j), _ => Checked.All(c, i, all, rest)>

# the fourth half of Represents: what the compiled instance has as checked is checked. A set
# of defs, each one checked with its reads in the set (Checked.One), is a book of its own in
# which each def is typed and live. A proof of a def (Prove.go) rests on it: it does not run
# again a check whose log the compiled instance has; and Solver.settle writes such a log from
# an answer of compiled code (Law.Settle of laws2.bend)
def Checked(c: S.Compiled, i: S.Instance) -> Type:
  @js: List<&2, Nat> -> Checked.All(c, i, js, js) -> D.Defs.Good(
    D.Defs.keep(Instance.book(i), Keys.of(js, c)),
    0n,
    D.Defs.keep(Instance.book(i), Keys.of(js, c))
  )

# the compiled instance represents the instance: what it has as proven is proven; it stays so
# after an edit that does not give it to ask again; it holds the instance's book (Tied); and
# what it has as checked is checked
def Represents(c: S.Compiled, i: S.Instance) -> Type:
  Sigma<Sound(c, i), _ => Sigma<Tracked(c, i), _ => Sigma<Tied(c, i), _ => Checked(c, i)>>>

# the session serves the instance and the batch: its compiled instance represents the
# instance, it has the batch, and its questions that are left are the batch from the
# position next on
def Serves(s: S.Session, i: S.Instance, batch: List<&2, S.Question>, implied: Contract.ImpliedVerdict) -> Type:
  match s:
    case S.Session{c, b, _, left, next}:
      Sigma<
        Represents(c, i),
        _ => Sigma<
          {b == batch : List<&2, S.Question>},
          _ => {S.Questions.drop(next, batch) == left : List<&2, S.Question>}>>

# the session covers a position below its next at which its batch has a question: each of
# them had its answer on a page. With "below next" alone the page law is false: next can pass
# the end of the batch, and a position there has no answer
def Covers(s: S.Session, at: Nat) -> Type:
  match s:
    case S.Session{_, b, _, _, next}:
      Sigma<
        {Nat.is_lt(at, next) == True{} : Bool},
        _ => {Maybe.is_some(&1, S.Question, D.question_at(b, at)) == True{} : Bool}>

# the page gives the verdict at the position: it has a row with both
def Gives(p: S.Page, at: Nat, v: Contract.Verdict) -> Type:
  Sigma<
    S.Row,
    r => Sigma<
      Rows.In(Page.rows(p), r),
      _ => Sigma<{Row.at(r) == at : Nat}, _ => {Row.verdict(r) == v : Contract.Verdict}>>>

# a page lists no witness and no core yet
def Witnesses(p: S.Page, at: Nat, w: List<&2, Bk.Term>) -> Type:
  Empty

def Cores(p: S.Page, at: Nat, core: Unit) -> Type:
  Empty

def Has(core: Unit, at: S.Position) -> Type:
  Empty

# the supersolver, as a solver of the contract for the domain
def solver() -> Contract.Solver<D.domain()>:
  Contract.Solver{
    S.Compiled,
    S.Session,
    S.Page,
    Unit,
    Represents,
    Serves,
    Covers,
    Gives,
    Witnesses,
    Cores,
    Has,
    S.Solver.compile,
    S.Solver.start,
    S.Solver.page,
    S.Solver.end
  }

# The laws
# --------

# the supersolver meets the Solver Contract: each found and each none that a page gives is
# true in the domain
def Law.Meets() -> Type:
  Contract.Meets(D.domain(), solver())

# the edit of a compiled instance that represents an instance represents the edited instance.
# With Tracked, this says: after an edit, an answer that the edit does not give to ask again
# is the answer that a new start on the edited book gives
def Law.Edit() -> Type:
  @c: S.Compiled -> @i: S.Instance -> @d: Bk.Def -> Represents(c, i) -> Represents(
    Edited.compiled(S.Solver.edit(c, d)),
    Instance.put(i, d)
  )
