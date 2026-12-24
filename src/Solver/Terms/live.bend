import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ./impl.bend as T

# Live, on the solver's terms
# ===========================
#
# The live check of src/Theory/live.bend, def for def, on the solver's own form of terms
# (impl.bend). A def is its index there, so a call needs no lookup: Def.is_live(i, v) reads no
# book.

# Types
# -----

# a column's pattern: the pieces that the case tree split open, and holes for the rest
type Pat is Data:
  Pat.hole{}
  Pat.pair{a: Pat, b: Pat}

# the piece of the column j at a path: each step, the innermost first, takes a pair's first
# (False) or second (True) field
type Piece is Data:
  Piece{j: Nat, path: List<&2, Bool>}

# a label that a match hit, at a piece
type Hit is Data:
  Hit{j: Nat, path: List<&2, Bool>, k: T.Label}

# a def's own index, the liveness of its columns, the pieces of its variables, and the labels
# that its matches hit
type Guard is Data:
  Guard{
    self: Nat,
    cols: List<&2, Bool>,
    tags: List<&2, Maybe<&2, Piece>>,
    hits: List<&2, Hit>
  }

# the tag of the next argument of a case tree, the guard after it, and the pending pieces
type Next is Data:
  Next{p: Maybe<&2, Piece>, g: Guard, ps: List<&2, Maybe<&2, Piece>>}

# which of the kernel's three defs Pat.walk runs: cmp, fields, or visit after the path bad
type Walk is Data:
  Walk.cmp{}
  Walk.fields{}
  Walk.visit{bad: List<&2, Bool>}

# what Pat.walk gives: how x compares (cmp, and fields when no field may be bigger), the path
# of the first field that may be bigger (fields), or a Bool (visit)
type Walked is Data:
  Walked.cmp{o: Cmp}
  Walked.bad{path: List<&2, Bool>}
  Walked.bool{b: Bool}

# an argument of a spine, at its quantity
type Arg is Data:
  Arg{q: Bk.Quan, x: T.Tm}

# Spines
# ------

# a λ or a λ-match: a node of a case tree, which takes an argument
def Term.takes(t: T.Tm) -> Bool:
  match t:
    case T.Tm.Lam{_, _}:
      True{}
    case T.Tm.Prj{_}:
      True{}
    case T.Tm.Mat{_, _, _}:
      True{}
    case T.Tm.Efq{}:
      True{}
    case _:
      False{}

# the head of a spine
def Term.head(t: T.Tm) -> T.Tm:
  match t:
    case T.Tm.App{_, f, _}:
      Term.head(f)
    case u:
      u

# the arguments of a spine, in front of xs
def Term.args(t: T.Tm, xs: List<&2, Arg>) -> List<&2, Arg>:
  match t:
    case T.Tm.App{q, f, x}:
      Term.args(f, Con{Arg{q, x}, xs})
    case _:
      xs

# Uses
# ----

def Nat.when(b: Bool, n: Unit -> Nat) -> Nat:
  match b:
    case True{}:
      n(Unit{})
    case False{}:
      0n

# a, or else b, which is read only when a is False
def Bool.or_else(a: Bool, b: Unit -> Bool) -> Bool:
  match a:
    case True{}:
      True{}
    case False{}:
      b(Unit{})

def Term.uses.var(is_i: Bool) -> Nat:
  match is_i:
    case True{}:
      1n
    case False{}:
      0n

# the live uses of the variable i in t
def Term.uses(t: T.Tm, +i: Nat) -> Nat:
  match t:
    case T.Tm.Var{j}:
      Term.uses.var(Nat.is_eq(i, j))
    case T.Tm.Ann{x, _}:
      Term.uses(x, i)
    case T.Tm.Let{q, v, f}:
      Nat.add(Nat.when(Ev.Quan.live(q), u => Term.uses(v, i)), Term.uses(f, 1n+i))
    case T.Tm.Lam{_, f}:
      Term.uses(f, 1n+i)
    case T.Tm.App{q, f, x}:
      Nat.add(Term.uses(f, i), Nat.when(Ev.Quan.live(q), u => Term.uses(x, i)))
    case T.Tm.Tup{q, a, b}:
      Nat.add(Nat.when(Ev.Quan.live(q), u => Term.uses(a, i)), Term.uses(b, i))
    case T.Tm.Prj{h}:
      Term.uses(h, i)
    case T.Tm.Mat{_, h, m}:
      Nat.add(Term.uses(h, i), Term.uses(m, i))
    case T.Tm.Rwt{e, _, f}:
      Nat.add(Term.uses(e, i), Term.uses(f, i))
    case T.Tm.Min{a, b}:
      Nat.add(Term.uses(a, i), Term.uses(b, i))
    case _:
      0n

# a q binder allows n live uses
def Quan.allows(q: Bk.Quan, n: Nat) -> Bool:
  match q:
    case Bk.Quan.Q0{}:
      Nat.is_eq(n, 0n)
    case Bk.Quan.Q1{}:
      Nat.is_le(n, 1n)
    case Bk.Quan.Q2{}:
      True{}

# Patterns
# --------

def Pat.left(p: Pat) -> Pat:
  match p:
    case Pat.hole{}:
      Pat.hole{}
    case Pat.pair{a, _}:
      a

def Pat.right(p: Pat) -> Pat:
  match p:
    case Pat.hole{}:
      Pat.hole{}
    case Pat.pair{_, b}:
      b

# p, split open down to the piece at the path (the outermost step first)
def Pat.ins(path: List<&2, Bool>, +p: Pat) -> Pat:
  match path:
    case Nil{}:
      p
    case Con{True{}, rest}:
      Pat.pair{Pat.left(p), Pat.ins(rest, Pat.right(p))}
    case Con{False{}, rest}:
      Pat.pair{Pat.ins(rest, Pat.left(p)), Pat.right(p)}

def Path.reverse(path: List<&2, Bool>, acc: List<&2, Bool>) -> List<&2, Bool>:
  match path:
    case Nil{}:
      acc
    case Con{b, rest}:
      Path.reverse(rest, Con{b, acc})

def Path.is_eq.if(a: Bool, b: Bool, rest: Bool) -> Bool:
  match a b:
    case True{} True{}:
      rest
    case False{} False{}:
      rest
    case _ _:
      False{}

def Path.is_eq(a: List<&2, Bool>, b: List<&2, Bool>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{x, xs} Con{y, ys}:
      Path.is_eq.if(x, y, Path.is_eq(xs, ys))
    case _ _:
      False{}

# p, split open at the path when the piece is of the column j
def Pat.ins.if(is_j: Bool, path: List<&2, Bool>, p: Pat) -> Pat:
  match is_j:
    case True{}:
      Pat.ins(Path.reverse(path, Nil{}), p)
    case False{}:
      p

def Pat.of_tags(tags: List<&2, Maybe<&2, Piece>>, +j: Nat, p: Pat) -> Pat:
  match tags:
    case Nil{}:
      p
    case Con{None{}, rest}:
      Pat.of_tags(rest, j, p)
    case Con{Some{Piece{c, path}}, rest}:
      Pat.of_tags(rest, j, Pat.ins.if(Nat.is_eq(c, j), path, p))

def Pat.of_hits(hits: List<&2, Hit>, +j: Nat, p: Pat) -> Pat:
  match hits:
    case Nil{}:
      p
    case Con{Hit{c, path, _}, rest}:
      Pat.of_hits(rest, j, Pat.ins.if(Nat.is_eq(c, j), path, p))

# the pattern of the column j: split down to every variable that the case tree bound in it
# and every label that a match hit
def Guard.pat(g: Guard, +j: Nat) -> Pat:
  match g:
    case Guard{_, _, tags, hits}:
      Pat.of_hits(hits, j, Pat.of_tags(tags, j, Pat.hole{}))

# the piece of the variable v
def Tags.at(tags: List<&2, Maybe<&2, Piece>>, v: Nat) -> Maybe<&2, Piece>:
  match tags v:
    case Nil{} _:
      None{}
    case Con{p, _} 0n:
      p
    case Con{_, rest} 1n+w:
      Tags.at(rest, w)

# the tag is the piece of the column j at the path
def Piece.is(m: Maybe<&2, Piece>, j: Nat, path: List<&2, Bool>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{Piece{c, at}}:
      Nat.is_eq(c, j) && Path.is_eq(at, path)

def Hits.has(hits: List<&2, Hit>, +j: Nat, +path: List<&2, Bool>, +k: T.Label) -> Bool:
  match hits:
    case Nil{}:
      False{}
    case Con{Hit{c, at, l}, rest}:
      (Nat.is_eq(c, j) && Path.is_eq(at, path) && T.Label.is_eq(l, k)) || Hits.has(rest, j, path, k)

# x is the piece at the path of the column j as the case tree saw it: the variable that it
# bound there, or the label that a match hit there
def Guard.at(g: Guard, j: Nat, path: List<&2, Bool>, x: T.Tm) -> Bool:
  match g x:
    case Guard{_, _, tags, _} T.Tm.Var{v}:
      Piece.is(Tags.at(tags, v), j, path)
    case Guard{_, _, _, hits} T.Tm.Lab{k}:
      Hits.has(hits, j, path, k)
    case _ _:
      False{}

# Descent
# -------

def Cmp.then(o: Cmp, r: Cmp) -> Cmp:
  match o:
    case LT{}:
      LT{}
    case EQ{}:
      r
    case GT{}:
      GT{}

# cmp of the kernel, from what visit gave on the second part of p
def Pat.walk.visited(visit: Walked) -> Walked:
  match visit:
    case Walked.bool{True{}}:
      Walked.cmp{LT{}}
    case _:
      Walked.cmp{GT{}}

# cmp of the kernel, from what fields gave on p: visit runs only after a field that may be
# bigger
def Pat.walk.cmp(fields: Walked, visit: List<&2, Bool> -> Walked) -> Walked:
  match fields:
    case Walked.cmp{o}:
      Walked.cmp{o}
    case Walked.bad{bad}:
      Pat.walk.visited(visit(bad))
    case Walked.bool{_}:
      Walked.cmp{GT{}}

# how a pair's first field compares: by cmp when it is live, else eq only when it is the
# variable that the case tree bound there
def Pat.walk.first(live: Bool, cmp: Unit -> Walked, at: Unit -> Bool) -> Walked:
  match live:
    case True{}:
      cmp(Unit{})
    case False{}:
      Walked.bool{at(Unit{})}

# fields of the kernel on a pair, from how its first field compares: its second part is
# read only when the first field is not bigger
def Pat.walk.pair(first: Walked, path: List<&2, Bool>, rest: Cmp -> Walked) -> Walked:
  match first:
    case Walked.cmp{GT{}}:
      Walked.bad{path}
    case Walked.cmp{o}:
      rest(o)
    case Walked.bool{True{}}:
      rest(EQ{})
    case _:
      Walked.bad{path}

def Pat.walk.then(o: Cmp, rest: Walked) -> Walked:
  match rest:
    case Walked.cmp{r}:
      Walked.cmp{Cmp.then(o, r)}
    case w:
      w

# fields of the kernel: eq at the piece itself, else what the pair gives
def Pat.walk.fields(at: Bool, pair: Unit -> Walked) -> Walked:
  match at:
    case True{}:
      Walked.cmp{EQ{}}
    case False{}:
      pair(Unit{})

def Pat.walk.found(cmp: Walked, rest: Unit -> Walked) -> Walked:
  match cmp:
    case Walked.cmp{GT{}}:
      rest(Unit{})
    case Walked.cmp{_}:
      Walked.bool{True{}}
    case _:
      rest(Unit{})

# visit of the kernel on a pair: x against its first part, unless that is the field that
# failed, and then its second part
def Pat.walk.visit(is_bad: Bool, cmp: Unit -> Walked, rest: Unit -> Walked) -> Walked:
  match is_bad:
    case True{}:
      rest(Unit{})
    case False{}:
      Pat.walk.found(cmp(Unit{}), rest)

# cmp, fields and visit of the kernel. step is 1 for cmp and 0 for the two others, so that
# cmp may call fields on its own pattern
def Pat.walk(
  +p: Pat,
  step: Nat,
  mode: Walk,
  +g: Guard,
  +j: Nat,
  +path: List<&2, Bool>,
  +x: T.Tm
) -> Walked:
  match p step mode x:
    case Pat.hole{} 1n+z Walk.cmp{} _:
      Pat.walk.cmp(Pat.walk(p, z, Walk.fields{}, g, j, path, x), bad => Walked.bool{False{}})
    case Pat.pair{_, b} 1n+z Walk.cmp{} _:
      Pat.walk.cmp(
        Pat.walk(p, z, Walk.fields{}, g, j, path, x),
        bad => Pat.walk(b, 0n, Walk.visit{bad}, g, j, Con{True{}, path}, x)
      )
    case Pat.pair{a, b} _ Walk.fields{} T.Tm.Tup{q, +xa, xb}:
      Pat.walk.fields(
        Guard.at(g, j, path, x),
        u => Pat.walk.pair(
          Pat.walk.first(
            Ev.Quan.live(q),
            v => Pat.walk(a, 1n, Walk.cmp{}, g, j, Con{False{}, path}, xa),
            v => Guard.at(g, j, Con{False{}, path}, xa)
          ),
          Con{False{}, path},
          o => Pat.walk.then(o, Pat.walk(b, 0n, Walk.fields{}, g, j, Con{True{}, path}, xb))
        )
      )
    case _ _ Walk.fields{} _:
      Pat.walk.fields(Guard.at(g, j, path, x), u => Walked.bad{path})
    case Pat.pair{a, b} _ Walk.visit{+bad} _:
      Pat.walk.visit(
        Path.is_eq(bad, Con{False{}, path}),
        u => Pat.walk(a, 1n, Walk.cmp{}, g, j, Con{False{}, path}, x),
        u => Pat.walk(b, 0n, Walk.visit{bad}, g, j, Con{True{}, path}, x)
      )
    case Pat.hole{} _ Walk.visit{_} _:
      Walked.bool{False{}}
    case _ 0n Walk.cmp{} _:
      Walked.cmp{GT{}}

def Walked.cmp(w: Walked) -> Cmp:
  match w:
    case Walked.cmp{o}:
      o
    case _:
      GT{}

# how x compares to the piece at the path of the column j, whose pattern is p
def Pat.cmp(p: Pat, g: Guard, j: Nat, path: List<&2, Bool>, x: T.Tm) -> Cmp:
  Walked.cmp(Pat.walk(p, 1n, Walk.cmp{}, g, j, path, x))

def Cols.at(cols: List<&2, Bool>, j: Nat) -> Maybe<&2, Bool>:
  match cols j:
    case Nil{} _:
      None{}
    case Con{l, _} 0n:
      Some{l}
    case Con{_, rest} 1n+i:
      Cols.at(rest, i)

# an argument against its column: gt when the column is not of its liveness; a dead one is eq
def Arg.cmp.of(col: Maybe<&2, Bool>, live: Bool, cmp: Unit -> Cmp) -> Cmp:
  match col live:
    case Some{True{}} True{}:
      cmp(Unit{})
    case Some{False{}} False{}:
      EQ{}
    case _ _:
      GT{}

def Arg.cmp(+g: Guard, +j: Nat, a: Arg) -> Cmp:
  match g a:
    case Guard{_, cols, _, _} Arg{q, x}:
      Arg.cmp.of(Cols.at(cols, j), Ev.Quan.live(q), u => Pat.cmp(Guard.pat(g, j), g, j, Nil{}, x))

def Arg.descend.pick(o: Cmp, rest: Unit -> Cmp) -> Cmp:
  match o:
    case EQ{}:
      rest(Unit{})
    case p:
      p

# the arguments of a call of the def itself, from the column j on: lt when they descend
def Arg.descend(xs: List<&2, Arg>, +g: Guard, +j: Nat) -> Cmp:
  match xs:
    case Nil{}:
      EQ{}
    case Con{x, rest}:
      Arg.descend.pick(Arg.cmp(g, j, x), u => Arg.descend(rest, g, 1n+j))

# Calls
# -----

def Term.called.own(is_self: Bool, descent: Unit -> Cmp) -> Bool:
  match is_self:
    case True{}:
      Cmp.is_lt(descent(Unit{}))
    case False{}:
      False{}

def Term.called.head(head: T.Tm, xs: List<&2, Arg>, +g: Guard) -> Bool:
  match head g:
    case T.Tm.Ref{+d} Guard{+self, _, _, _}:
      Bool.or_else(Nat.is_lt(d, self), u => Term.called.own(Nat.is_eq(d, self), v => Arg.descend(xs, g, 0n)))
    case T.Tm.Out{_} _:
      False{}
    case _ _:
      True{}

# a live call names an earlier def, or its own def on a descent
def Term.called(g: Guard, +t: T.Tm) -> Bool:
  Term.called.head(Term.head(t), Term.args(t, Nil{}), g)

# a node of a case tree: a λ, a λ-match, or a spine of one on a variable
def Term.node(t: T.Tm) -> Bool:
  match t:
    case T.Tm.App{_, f, T.Tm.Var{_}}:
      Term.takes(Term.head(f))
    case u:
      Term.takes(u)

# Guards
# ------

def Guard.bind(g: Guard, tag: Maybe<&2, Piece>) -> Guard:
  match g:
    case Guard{self, cols, tags, hits}:
      Guard{self, cols, Con{tag, tags}, hits}

def Cols.add(cols: List<&2, Bool>, l: Bool) -> List<&2, Bool>:
  match cols:
    case Nil{}:
      Con{l, Nil{}}
    case Con{c, rest}:
      Con{c, Cols.add(rest, l)}

# the tag of the next argument of a case tree: a pending piece, or a new column of the
# liveness l
def Guard.next(g: Guard, ps: List<&2, Maybe<&2, Piece>>, l: Bool) -> Next:
  match g ps:
    case h Con{p, rest}:
      Next{p, h, rest}
    case Guard{self, +cols, tags, hits} Nil{}:
      Next{
        Some{Piece{List.length(&2, Bool, cols), Nil{}}},
        Guard{self, Cols.add(cols, l), tags, hits},
        Nil{}
      }

# the piece's field: its first (False) or its second (True)
def Piece.field(tag: Maybe<&2, Piece>, b: Bool) -> Maybe<&2, Piece>:
  match tag:
    case None{}:
      None{}
    case Some{Piece{j, path}}:
      Some{Piece{j, Con{b, path}}}

# the guard after a match hit the label k at the tag
def Guard.hit(g: Guard, tag: Maybe<&2, Piece>, k: T.Label) -> Guard:
  match g tag:
    case h None{}:
      h
    case Guard{self, cols, tags, hits} Some{Piece{j, path}}:
      Guard{self, cols, tags, Con{Hit{j, path, k}, hits}}

# The live check
# --------------

# the live check of a term; top is False on the head of an App
def Term.live(t: T.Tm, +g: Guard, top: Bool) -> Bool:
  match t:
    case T.Tm.App{+q, +f, +x}:
      Bool.or_else(Bool.not(top), u => Term.called(g, T.Tm.App{q, f, x}))
      && Term.live(f, g, False{})
      && Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Term.live(x, g, True{}))
    case T.Tm.Ref{k}:
      Bool.or_else(Bool.not(top), u => Term.called(g, T.Tm.Ref{k}))
    # a name of no def is no live call
    case T.Tm.Out{_}:
      Bool.not(top)
    case T.Tm.Ann{x, _}:
      Term.live(x, g, True{})
    case T.Tm.Let{+q, v, +f}:
      Quan.allows(q, Term.uses(f, 0n))
      && Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Term.live(v, g, True{}))
      && Term.live(f, Guard.bind(g, None{}), True{})
    case T.Tm.Lam{q, +f}:
      Quan.allows(q, Term.uses(f, 0n)) && Term.live(f, Guard.bind(g, None{}), True{})
    case T.Tm.Tup{q, a, b}:
      Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Term.live(a, g, True{})) && Term.live(b, g, True{})
    case T.Tm.Prj{h}:
      Term.live(h, g, True{})
    case T.Tm.Mat{_, h, m}:
      Term.live(h, g, True{}) && Term.live(m, g, True{})
    case T.Tm.Rwt{e, _, f}:
      Term.live(e, g, True{}) && Term.live(f, g, True{})
    case T.Tm.Min{a, b}:
      Term.live(a, g, True{}) && Term.live(b, g, True{})
    case _:
      True{}

def Term.tree.app(node: Bool, tree: Unit -> Bool, live: Unit -> Bool) -> Bool:
  match node:
    case True{}:
      tree(Unit{})
    case False{}:
      live(Unit{})

def Guard.tags(g: Guard) -> List<&2, Maybe<&2, Piece>>:
  match g:
    case Guard{_, _, tags, _}:
      tags

def Next.tag(n: Next) -> Maybe<&2, Piece>:
  match n:
    case Next{p, _, _}:
      p

def Next.guard(n: Next) -> Guard:
  match n:
    case Next{_, g, _}:
      g

def Next.rest(n: Next) -> List<&2, Maybe<&2, Piece>>:
  match n:
    case Next{_, _, ps}:
      ps

# the live check of a def's case tree: ps are the pending arguments
def Term.tree(t: T.Tm, +g: Guard, +ps: List<&2, Maybe<&2, Piece>>) -> Bool:
  match t:
    case T.Tm.Lam{+q, +f}:
      +n = Guard.next(g, ps, Ev.Quan.live(q))
      Quan.allows(q, Term.uses(f, 0n)) && Term.tree(f, Guard.bind(Next.guard(n), Next.tag(n)), Next.rest(n))
    case T.Tm.Prj{h}:
      +n = Guard.next(g, ps, True{})
      Term.tree(
        h,
        Next.guard(n),
        Con{Piece.field(Next.tag(n), False{}), Con{Piece.field(Next.tag(n), True{}), Next.rest(n)}}
      )
    case T.Tm.Mat{k, h, m}:
      +n = Guard.next(g, ps, True{})
      Term.tree(h, Guard.hit(Next.guard(n), Next.tag(n), k), Next.rest(n))
      && Term.tree(m, Next.guard(n), Con{Next.tag(n), Next.rest(n)})
    case T.Tm.Efq{}:
      True{}
    case T.Tm.App{+q, +f, T.Tm.Var{+v}}:
      Term.tree.app(
        Term.node(T.Tm.App{q, f, T.Tm.Var{v}}),
        u => Term.tree(f, g, Con{Tags.at(Guard.tags(g), v), ps}),
        u => Term.live(T.Tm.App{q, f, T.Tm.Var{v}}, g, True{})
      )
    case u:
      Term.live(u, g, True{})

# the def at the index i, with the body v, passes the live check
def Def.is_live(i: Nat, v: T.Tm) -> Bool:
  Term.tree(v, Guard{i, Nil{}, Nil{}, Nil{}}, Nil{})
