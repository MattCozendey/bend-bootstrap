import Base
import ../Shared/shared.bend as Sd
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as Ev
import ./live.bend as Lv
import ./claims.bend as Cl

# Ends
# ====
#
# The claim that each run ends, for the books that Bend can prove it of. The kernel accepts a
# def whose own calls descend at any column, and Bend can not prove that all such defs end:
# a program could then run itself and give the opposite answer. So a book here is short: each
# call of a def to itself descends within its first columns, as many as Columns.most.
#
#   Claim.halts   a closed live term of a live and short book runs to a term with no step

# the columns that may make a call descend
def Columns.most() -> Nat:
  8n

def Cols.take(n: Nat, cols: List<&2, Bool>) -> List<&2, Bool>:
  match n cols:
    case 1n+m Con{l, rest}:
      Con{l, Cols.take(m, rest)}
    case _ _:
      Nil{}

# the guard that knows only its first n columns: a call descends within them, or not at all
def Guard.within(g: Lv.Guard, n: Nat) -> Lv.Guard:
  match g:
    case Lv.Guard{ds, self, cols, tags, hits}:
      Lv.Guard{ds, self, Cols.take(n, cols), tags, hits}

# Lv.Term.tree, with each leaf live at the guard of the first n columns
def Term.is_short(t: Bk.Term, +n: Nat, +g: Lv.Guard, +ps: List<&2, Maybe<&2, Lv.Piece>>) -> Bool:
  match t:
    case Bk.Term.Lam{+q, +f}:
      +x = Lv.Guard.next(g, ps, Ev.Quan.live(q))
      Lv.Quan.allows(q, Lv.Term.uses(f, 0n)) && Term.is_short(f, n, Lv.Guard.bind(Lv.Next.guard(x), Lv.Next.tag(x)), Lv.Next.rest(x))
    case Bk.Term.Prj{h}:
      +x = Lv.Guard.next(g, ps, True{})
      Term.is_short(
        h,
        n,
        Lv.Next.guard(x),
        Con{Lv.Piece.field(Lv.Next.tag(x), False{}), Con{Lv.Piece.field(Lv.Next.tag(x), True{}), Lv.Next.rest(x)}}
      )
    case Bk.Term.Mat{k, h, m}:
      +x = Lv.Guard.next(g, ps, True{})
      Term.is_short(h, n, Lv.Guard.hit(Lv.Next.guard(x), Lv.Next.tag(x), k), Lv.Next.rest(x))
      && Term.is_short(m, n, Lv.Next.guard(x), Con{Lv.Next.tag(x), Lv.Next.rest(x)})
    case Bk.Term.Efq{}:
      True{}
    case Bk.Term.App{+q, +f, Bk.Term.Var{+v}}:
      Lv.Term.tree.app(
        Lv.Term.node(Bk.Term.App{q, f, Bk.Term.Var{v}}),
        u => Term.is_short(f, n, g, Con{Lv.Tags.at(Lv.Guard.tags(g), v), ps}),
        u => Lv.Term.live(Bk.Term.App{q, f, Bk.Term.Var{v}}, Guard.within(g, n), True{})
      )
    case u:
      Lv.Term.live(u, Guard.within(g, n), True{})

# each of the defs rest, from the index i on, is short in the book ds
def Defs.are_short(rest: List<&2, Bk.Def>, +i: Nat, +ds: List<&2, Bk.Def>) -> Bool:
  match rest:
    case Nil{}:
      True{}
    case Con{Bk.Def{_, _, v, _}, tail}:
      Term.is_short(v, Columns.most(), Lv.Guard{ds, i, Nil{}, Nil{}, Nil{}}, Nil{}) && Defs.are_short(tail, 1n+i, ds)

def Book.is_short(+ds: List<&2, Bk.Def>) -> Bool:
  Defs.are_short(ds, 0n, ds)

def Claim.halts() -> Type:
  @+ds: List<&2, Bk.Def> -> @book: {Cl.Book.is_live(ds) == True{} : Bool} -> @short: {Book.is_short(ds) == True{} : Bool} ->
  @+t: Bk.Term -> @live: {Cl.Term.is_live(ds, t) == True{} : Bool} ->
  Sigma<Nat, n => Sigma<Bk.Term, u => Sigma<{Ev.Eval.steps(n, ds, t) == Some{u} : Maybe<Bk.Term>}, _ => {Ev.Eval.step(ds, u) == None{} : Maybe<Bk.Term>}>>>
