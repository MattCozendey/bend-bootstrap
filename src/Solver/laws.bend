import Base
import ../Book/impl.bend as Bk
import ../Shared/shared.bend as Sd
import ../solver_contract/spec.bend as Contract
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
# A suggestion (Solver.fill) has no law: it is no operation of the solver in the contract's
# sense, and a caller takes no verdict from it. A body that it gives becomes a fact only when
# the caller sends it as an edit and asks.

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
def Defs.put(ds: List<&2, Bk.Def>, +d: Bk.Def) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      [d]
    case Con{+old, +tail}:
      Defs.put.if(Sd.Name.is_eq(Def.name(old), Def.name(d)), d, old, u => Defs.put(tail, d), tail)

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

# the compiled instance represents the instance: what it has as proven is proven, and stays
# so after an edit that does not give it to ask again
def Represents(c: S.Compiled, i: S.Instance) -> Type:
  Sigma<Sound(c, i), _ => Tracked(c, i)>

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

# the solver does not use an implied verdict, so a session covers no position
def Covers(s: S.Session, at: Nat) -> Type:
  Empty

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
