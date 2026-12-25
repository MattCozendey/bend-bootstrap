import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ./run_live_alive.bend as A

# The measure of a run
# ====================
#
# Each live call in a term has a label: the index of its def, and the sizes of its first
# arguments. A call that a case tree makes has a smaller label than the call that runs the
# tree, so a run lowers the labels (Lean: Termination). Here a label is a list of numbers of one
# length, compared from the left, and an argument is a pair of numbers: 0 and its size when it
# is a closed value, 1 and 0 when it is not yet one.

# Sizes
# -----

def Quan.count(q: Bk.Quan, n: Nat) -> Nat:
  match q:
    case Bk.Quan.Q0{}:
      0n
    case _:
      n

# the size of a term's live part
def Term.size(t: Bk.Term) -> Nat:
  match t:
    case Bk.Term.Ann{x, _}:
      1n+Term.size(x)
    case Bk.Term.Let{q, v, f}:
      1n+Nat.add(Quan.count(q, Term.size(v)), Term.size(f))
    case Bk.Term.Lam{_, f}:
      1n+Term.size(f)
    case Bk.Term.App{q, f, x}:
      1n+Nat.add(Term.size(f), Quan.count(q, Term.size(x)))
    case Bk.Term.Tup{q, a, b}:
      1n+Nat.add(Quan.count(q, Term.size(a)), Term.size(b))
    case Bk.Term.Prj{h}:
      1n+Term.size(h)
    case Bk.Term.Mat{_, h, m}:
      1n+Nat.add(Term.size(h), Term.size(m))
    case Bk.Term.Rwt{e, _, f}:
      1n+Nat.add(Term.size(e), Term.size(f))
    case _:
      1n

def Size.if(b: Bool, n: Nat) -> Maybe<&2, Nat>:
  match b:
    case True{}:
      Some{n}
    case False{}:
      None{}

# an argument's size: 0 when it is dead, none when it is not yet a closed value
def Arg.size(+ds: List<&2, Bk.Def>, q: Bk.Quan, +x: Bk.Term) -> Maybe<&2, Nat>:
  match q:
    case Bk.Quan.Q0{}:
      Some{0n}
    case _:
      Size.if(Bool.and(Ev.Eval.vals(ds, x, False{}), Th.Term.is_closed(x, 0n)), Term.size(x))

def Args.sizes(+ds: List<&2, Bk.Def>, xs: List<&2, Ev.Arg>) -> List<&2, Maybe<&2, Nat>>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Ev.Arg{q, x}, rest}:
      Con{Arg.size(ds, q, x), Args.sizes(ds, rest)}

# Labels
# ------

# the numbers of the first n sizes, where a size past the end is none
def Sizes.pad(n: Nat, ss: List<&2, Maybe<&2, Nat>>) -> List<&2, Nat>:
  match n ss:
    case 0n _:
      Nil{}
    case 1n+m Nil{}:
      Con{1n, Con{0n, Sizes.pad(m, Nil{})}}
    case 1n+m Con{None{}, rest}:
      Con{1n, Con{0n, Sizes.pad(m, rest)}}
    case 1n+m Con{Some{s}, rest}:
      Con{0n, Con{s, Sizes.pad(m, rest)}}

def Label.then(o: Cmp, r: Cmp) -> Cmp:
  match o:
    case EQ{}:
      r
    case p:
      p

# labels are compared from the left
def Label.cmp(a: List<&2, Nat>, b: List<&2, Nat>) -> Cmp:
  match a b:
    case Nil{} Nil{}:
      EQ{}
    case Nil{} Con{_, _}:
      LT{}
    case Con{_, _} Nil{}:
      GT{}
    case Con{x, xs} Con{y, ys}:
      Label.then(Nat.cmp(x, y), Label.cmp(xs, ys))

# the label of a call of the def at the index i, on arguments of the sizes ss
def Label.of(i: Nat, ss: List<&2, Maybe<&2, Nat>>) -> List<&2, Nat>:
  Con{1n+i, Sizes.pad(8n, ss)}

# Pieces
# ------

def Field.first(q: Bk.Quan, a: Bk.Term) -> Maybe<&2, Bk.Term>:
  match q:
    case Bk.Quan.Q0{}:
      None{}
    case _:
      Some{a}

# a pair's live first field (False), or its second (True)
def Piece.step(m: Maybe<&2, Bk.Term>, b: Bool) -> Maybe<&2, Bk.Term>:
  match m b:
    case Some{Bk.Term.Tup{q, x, y}} True{}:
      Some{y}
    case Some{Bk.Term.Tup{q, x, y}} False{}:
      Field.first(q, x)
    case _ _:
      None{}

def Args.term(xs: List<&2, Ev.Arg>, j: Nat) -> Maybe<&2, Bk.Term>:
  match xs j:
    case Nil{} _:
      None{}
    case Con{Ev.Arg{_, x}, _} 0n:
      Some{x}
    case Con{_, rest} 1n+i:
      Args.term(rest, i)

# the piece at the path of the argument j
def Args.piece(xs: List<&2, Ev.Arg>, j: Nat, path: List<&2, Bool>) -> Maybe<&2, Bk.Term>:
  match path:
    case Nil{}:
      Args.term(xs, j)
    case Con{b, rest}:
      Piece.step(Args.piece(xs, j, rest), b)

# What a case tree saw
# --------------------

# the entry x of an environment, under the tag m: it is closed, and it is the piece that the tag
# names when its flag b is on
def Seen.one(m: Maybe<&2, Lv.Piece>, x: Bk.Term, b: Bool, +xs: List<&2, Ev.Arg>) -> Data:
  match m b:
    case None{} _:
      Unit
    case Some{Lv.Piece{j, path}} True{}:
      K.P2({Th.Term.is_closed(x, 0n) == True{} : Bool}, {Args.piece(xs, j, path) == Some{x} : Maybe<&2, Bk.Term>})
    case Some{Lv.Piece{j, path}} False{}:
      K.P2({Th.Term.is_closed(x, 0n) == True{} : Bool}, Unit)

def Seen(ts: List<&2, Maybe<&2, Lv.Piece>>, e: List<&2, Bk.Term>, G: List<&2, Bool>, +xs: List<&2, Ev.Arg>) -> Data:
  match ts e G:
    case Nil{} Nil{} Nil{}:
      Unit
    case Con{m, ts} Con{x, e} Con{b, G}:
      K.P2(Seen.one(m, x, b, xs), Seen(ts, e, G, xs))
    case _ _ _:
      Empty

# each label that a match hit is the piece at its path
def Hits(hs: List<&2, Lv.Hit>, +xs: List<&2, Ev.Arg>) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{Lv.Hit{j, path, k}, rest}:
      K.P2({Args.piece(xs, j, path) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}, Hits(rest, xs))

# the columns are the first arguments: of the same liveness, closed, and values when live
def Columns(cols: List<&2, Bool>, xs: List<&2, Ev.Arg>, +ds: List<&2, Bk.Def>) -> Data:
  match cols xs:
    case Nil{} _:
      Unit
    case Con{_, _} Nil{}:
      Empty
    case Con{l, more} Con{Ev.Arg{+q, +x}, rest}:
      K.P2({Ev.Quan.live(q) == l : Bool}, K.P2({Th.Term.is_closed(x, 0n) == True{} : Bool}, K.P2({A.Quan.when(q, Ev.Eval.vals(ds, x, False{})) == True{} : Bool}, Columns(more, rest, ds))))

# tags of d binders
def Tags.under(d: Nat, ts: List<&2, Maybe<&2, Lv.Piece>>) -> List<&2, Maybe<&2, Lv.Piece>>:
  match d:
    case 0n:
      ts
    case 1n+p:
      Con{None{}, Tags.under(p, ts)}

# the arguments xs under d binders, with e put in
def Args.subst(xs: List<&2, Ev.Arg>, +e: List<&2, Bk.Term>, +d: Nat) -> List<&2, Ev.Arg>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Ev.Arg{q, x}, rest}:
      Con{Ev.Arg{q, Ev.Term.subst(x, e, d)}, Args.subst(rest, e, d)}

# each live argument is alive
def Args.alive(xs: List<&2, Ev.Arg>, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Ev.Arg{q, x}, rest}:
      Bool.and(A.Quan.when(q, A.Term.alive(x, ds, G)), Args.alive(rest, ds, G))
