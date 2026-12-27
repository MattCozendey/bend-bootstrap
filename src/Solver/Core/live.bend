import Base
import ./store.bend as S
import ./eval.bend as E

# Live
# ====
#
# The live check of a def (bendtt.lean, "Termination"), in one walk of its body. An array has how many
# more live uses each variable may have, so no part of the body is read once for each binder.

# Types
# -----

# steps into a column, the innermost one first: False for the first part of a pair
type Path is Data:
  Path.nil{}
  Path.in{second: Bool, up: Path}

# the piece of a column that a variable of the case tree is
type Tag is Data:
  Tag.none{}
  Tag.at{j: U32, p: Path}

type Hits is Data:
  Hits.nil{}
  # the label k was matched in the column j at p
  Hits.at{j: U32, p: Path, k: U32, rest: Hits}

# the pieces that the case tree split a column into
type Pat is Data:
  Pat.hole{}
  Pat.pair{a: Pat, b: Pat}

# depth: how many binders the case tree has, with the tags of their variables, the innermost first.
# cols: whether each column is live, the last one first, and how many there are
type Guard is Data:
  Guard{depth: U32, tags: List<&2, Tag>, cols: List<&2, Bool>, n: U32, hits: Hits}

# what is left to walk, under l binders
type Todo is Data:
  Todo.nil{}
  # a part of the case tree, whose next arguments have the tags ps
  Todo.tree{l: U32, g: Guard, ps: List<&2, Tag>, t: U32, rest: Todo}
  # another term. top: it is no head of a call
  Todo.term{l: U32, g: Guard, top: Bool, t: U32, rest: Todo}

# way: 0 a part of the walk is next, 1 the check holds, 2 it does not
type Walk is Type:
  Walk{way: Nat, s: S.St, uses: Array<U32>, todo: Todo}

# how a value compares to a piece. way: 0 the same, 1 smaller, 2 maybe bigger, with the first piece that is
type Order is Type:
  Order{s: S.St, way: Nat, bad: Path}

type Comp is Type:
  Comp.done{s: S.St, way: Nat, bad: Path}
  # x against the piece at the path, whose pattern is p
  Comp.piece{s: S.St, p: Pat, at: Path, x: U32}
  # the same by its fields alone
  Comp.fields{s: S.St, p: Pat, at: Path, x: U32}
  # its first field a and the others b. live: a is live
  Comp.first{s: S.St, live: Bool, p: Pat, q: Pat, at: Path, a: U32, b: U32}
  # less: the first field was smaller
  Comp.rest{s: S.St, less: Bool, q: Pat, at: Path, b: U32}
  # x against each field of the chain q at the path but the bad one
  Comp.visit{s: S.St, bad: Path, q: Pat, at: Path, x: U32}

# Paths and patterns
# ------------------

def Bool.same(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}:
      True{}
    case False{} False{}:
      True{}
    case _ _:
      False{}

def Path.same(a: Path, b: Path) -> Bool:
  match a b:
    case Path.nil{} Path.nil{}:
      True{}
    case Path.in{x, p} Path.in{y, q}:
      Bool.and(Bool.same(x, y), Path.same(p, q))
    case _ _:
      False{}

# the path with its outermost step first
def Path.turn(p: Path, acc: Path) -> Path:
  match p:
    case Path.nil{}:
      acc
    case Path.in{b, up}:
      Path.turn(up, Path.in{b, acc})

# the pattern split down to the path, whose outermost step is first
def Pat.split(path: Path, p: Pat) -> Pat:
  match path p:
    case Path.nil{} p:
      p
    case Path.in{True{}, rest} Pat.pair{a, b}:
      Pat.pair{a, Pat.split(rest, b)}
    case Path.in{True{}, rest} Pat.hole{}:
      Pat.pair{Pat.hole{}, Pat.split(rest, Pat.hole{})}
    case Path.in{False{}, rest} Pat.pair{a, b}:
      Pat.pair{Pat.split(rest, a), b}
    case Path.in{False{}, rest} Pat.hole{}:
      Pat.pair{Pat.split(rest, Pat.hole{}), Pat.hole{}}

def Pat.if(is_in: Bool, path: Path, p: Pat) -> Pat:
  match is_in:
    case True{}:
      Pat.split(Path.turn(path, Path.nil{}), p)
    case False{}:
      p

def Pat.tags(tags: List<&2, Tag>, +j: U32, p: Pat) -> Pat:
  match tags:
    case Nil{}:
      p
    case Con{Tag.none{}, rest}:
      Pat.tags(rest, j, p)
    case Con{Tag.at{i, path}, rest}:
      Pat.tags(rest, j, Pat.if(U32.is_eq(i, j), path, p))

def Pat.hits(hits: Hits, +j: U32, p: Pat) -> Pat:
  match hits:
    case Hits.nil{}:
      p
    case Hits.at{i, path, _, rest}:
      Pat.hits(rest, j, Pat.if(U32.is_eq(i, j), path, p))

# the pattern of the column j
def Guard.pat(g: Guard, +j: U32) -> Pat:
  match g:
    case Guard{_, tags, _, _, hits}:
      Pat.hits(hits, j, Pat.tags(tags, j, Pat.hole{}))

def Tags.get(tags: List<&2, Tag>, i: Nat) -> Tag:
  match tags i:
    case Nil{} _:
      Tag.none{}
    case Con{t, _} 0n:
      t
    case Con{_, rest} 1n+p:
      Tags.get(rest, p)

def Tag.is(t: Tag, j: U32, p: Path) -> Bool:
  match t:
    case Tag.none{}:
      False{}
    case Tag.at{i, q}:
      Bool.and(U32.is_eq(i, j), Path.same(p, q))

def Hits.has(hits: Hits, +j: U32, +p: Path, +k: U32) -> Bool:
  match hits:
    case Hits.nil{}:
      False{}
    case Hits.at{i, q, h, rest}:
      Bool.or(Bool.and(Bool.and(U32.is_eq(i, j), U32.is_eq(h, k)), Path.same(p, q)), Hits.has(rest, j, p, k))

def Tag.if(inner: Bool, tags: List<&2, Tag>, i: U32) -> Tag:
  match inner:
    case True{}:
      Tag.none{}
    case False{}:
      Tags.get(tags, U32.to_nat(i))

# the tag of the index i under l binders: those that are not of the case tree have none
def Guard.tag(g: Guard, l: U32, +i: U32) -> Tag:
  match g:
    case Guard{depth, tags, _, _, _}:
      +in = U32.sub(l, depth)
      Tag.if(U32.is_lt(i, in), tags, U32.sub(i, in))

def Is.go(way: Nat, x: U32, g: Guard, l: U32, j: U32, p: Path) -> Bool:
  match way g:
    case 0n g:
      Tag.is(Guard.tag(g, l, S.Ref.at(x)), j, p)
    case 1n Guard{_, _, _, _, hits}:
      Hits.has(hits, j, p, S.Ref.at(x))
    case _ _:
      False{}

# x is the piece of the column j at p: the variable that is bound to it, or the label that was matched
def Is.piece(+x: U32, g: Guard, l: U32, j: U32, p: Path) -> Bool:
  Is.go(Bool.pick(Nat, S.Ref.is(x, S.K.VAR()), 0n, Bool.pick(Nat, S.Ref.is(x, S.K.LAB()), 1n, 2n)), x, g, l, j, p)

# way: 0 x is that piece, 1 it is not, 2 x is a variable with a value: no body has one
def Piece.way(+x: U32, g: Guard, l: U32, j: U32, p: Path) -> Nat:
  Bool.pick(Nat, Is.piece(x, g, l, j, p), 0n, Bool.pick(Nat, S.Ref.is(x, S.K.FLT()), 2n, 1n))

# Whether an argument descends
# ----------------------------

def First(at: Path) -> Path:
  Path.in{False{}, at}

def Second(at: Path) -> Path:
  Path.in{True{}, at}

# way: 0 x is no pair, 1 it is one, 2 it is one of no quantity: no body has one
def Fields.if(way: Nat, s: S.St, live: Bool, p: Pat, q: Pat, at: Path, a: U32, b: U32) -> Comp:
  match way:
    case 0n:
      Comp.done{s, 2n, at}
    case 1n:
      Comp.first{s, live, p, q, at, a, b}
    case _:
      Comp.done{S.St.halt(s), 2n, at}

def Fields.parts(is_pair: Bool, r: S.Parts, p: Pat, q: Pat, at: Path) -> Comp:
  match r:
    case S.Parts{s, +k, a, b}:
      Fields.if(
        Bool.pick(Nat, U32.is_lt(k, 3), 1n, Bool.pick(Nat, is_pair, 2n, 0n)), s, S.Quan.live(k), p, q, at, a, b)

def Fields.pat(p: Pat, s: S.St, at: Path, +x: U32) -> Comp:
  match p:
    case Pat.hole{}:
      Comp.done{s, 2n, at}
    case Pat.pair{a, b}:
      Fields.parts(S.Ref.is_pair(x), S.Parts.of(s, x), a, b, at)

# way: Piece.way
def Fields.of(way: Nat, s: S.St, p: Pat, at: Path, x: U32) -> Comp:
  match way:
    case 0n:
      Comp.done{s, 0n, Path.nil{}}
    case 1n:
      Fields.pat(p, s, at, x)
    case _:
      Comp.done{S.St.halt(s), 2n, at}

def First.go(way: Nat, s: S.St, q: Pat, at: Path, b: U32) -> Comp:
  match way:
    case 0n:
      Comp.rest{s, False{}, q, at, b}
    case 1n:
      Comp.rest{s, True{}, q, at, b}
    case _:
      Comp.done{s, 2n, First(at)}

def First.next(o: Order, q: Pat, at: Path, b: U32) -> Comp:
  match o:
    case Order{s, way, _}:
      First.go(way, s, q, at, b)

# after a first field that is dead. way: Piece.way
def First.dead(way: Nat, s: S.St, q: Pat, at: Path, b: U32) -> Comp:
  match way:
    case 0n:
      Comp.rest{s, False{}, q, at, b}
    case 1n:
      Comp.done{s, 2n, First(at)}
    case _:
      Comp.done{S.St.halt(s), 2n, First(at)}

# after a first field that was smaller, others that are the same do not matter
def Rest.next(less: Bool, o: Order) -> Order:
  match less o:
    case True{} Order{s, 0n, p}:
      Order{s, 1n, p}
    case _ o:
      o

def Piece.go(way: Nat, p: Pat, s: S.St, bad: Path, at: Path, x: U32) -> Comp:
  match way p:
    case 0n _:
      Comp.done{s, 0n, bad}
    case 1n _:
      Comp.done{s, 1n, bad}
    case _ Pat.pair{_, b}:
      Comp.visit{s, bad, b, Second(at), x}
    case _ Pat.hole{}:
      Comp.done{s, 2n, bad}

def Piece.next(o: Order, p: Pat, at: Path, x: U32) -> Comp:
  match o:
    case Order{s, way, bad}:
      Piece.go(way, p, s, bad, at, x)

def Visit.go(way: Nat, s: S.St, bad: Path, q: Pat, at: Path, x: U32) -> Comp:
  match way:
    case 2n:
      Comp.visit{s, bad, q, at, x}
    case _:
      Comp.done{s, 1n, bad}

def Visit.next(o: Order, bad: Path, q: Pat, at: Path, x: U32) -> Comp:
  match o:
    case Order{s, way, _}:
      Visit.go(way, s, bad, q, at, x)

# the bad field counts as bigger
def Visit.first(is_bad: Bool, s: S.St, a: Pat, at: Path, x: U32) -> Comp:
  match is_bad:
    case True{}:
      Comp.done{s, 2n, Path.nil{}}
    case False{}:
      Comp.piece{s, a, at, x}

def Comp.halt(c: Comp) -> Order:
  match c:
    case Comp.done{s, _, _}:
      Order{S.St.halt(s), 2n, Path.nil{}}
    case Comp.piece{s, _, _, _}:
      Order{S.St.halt(s), 2n, Path.nil{}}
    case Comp.fields{s, _, _, _}:
      Order{S.St.halt(s), 2n, Path.nil{}}
    case Comp.first{s, _, _, _, _, _, _}:
      Order{S.St.halt(s), 2n, Path.nil{}}
    case Comp.rest{s, _, _, _, _}:
      Order{S.St.halt(s), 2n, Path.nil{}}
    case Comp.visit{s, _, _, _, _}:
      Order{S.St.halt(s), 2n, Path.nil{}}

# under l binders, for the column j
def Comp.run(n: Nat, c: Comp, +g: Guard, +l: U32, +j: U32) -> Order:
  match n c:
    case 0n c:
      Comp.halt(c)
    case 1n+_ Comp.done{s, way, bad}:
      Order{s, way, bad}
    case 1n++p Comp.piece{s, +q, +at, +x}:
      Comp.run(p, Piece.next(Comp.run(p, Comp.fields{s, q, at, x}, g, l, j), q, at, x), g, l, j)
    case 1n+p Comp.fields{s, q, +at, +x}:
      Comp.run(p, Fields.of(Piece.way(x, g, l, j, at), s, q, at, x), g, l, j)
    case 1n++p Comp.first{s, True{}, a, q, +at, x, b}:
      Comp.run(p, First.next(Comp.run(p, Comp.piece{s, a, First(at), x}, g, l, j), q, at, b), g, l, j)
    case 1n+p Comp.first{s, False{}, _, q, +at, x, b}:
      Comp.run(p, First.dead(Piece.way(x, g, l, j, First(at)), s, q, at, b), g, l, j)
    case 1n+p Comp.rest{s, less, q, at, b}:
      Rest.next(less, Comp.run(p, Comp.fields{s, q, Second(at), b}, g, l, j))
    case 1n+_ Comp.visit{s, bad, Pat.hole{}, _, _}:
      Order{s, 2n, bad}
    case 1n++p Comp.visit{s, +bad, Pat.pair{a, q}, +at, +x}:
      Comp.run(
        p, Visit.next(Comp.run(p, Visit.first(Path.same(bad, First(at)), s, a, First(at), x), g, l, j), bad, q, Second(at), x), g, l, j)

# whether the arguments xs of a def's own call descend: each one is the same as its column until one is
# smaller. cols: whether the columns from j on are live
type Down is Type:
  # way: 0 look at xs, 1 they descend, 2 they do not
  Down{way: Nat, s: S.St, xs: E.Args, cols: List<&2, Bool>}

def Down.next(o: Order, xs: E.Args, cols: List<&2, Bool>) -> Down:
  match o:
    case Order{s, way, _}:
      Down{way, s, xs, cols}

# live: the argument's quantity
def Down.arg(same: Bool, live: Bool, s: S.St, x: U32, g: Guard, l: U32, +j: U32) -> Order:
  match same live:
    case False{} _:
      Order{s, 2n, Path.nil{}}
    case True{} False{}:
      Order{s, 0n, Path.nil{}}
    case True{} True{}:
      +h = g
      Comp.run(S.Steps.of(j), Comp.piece{s, Guard.pat(h, j), Path.nil{}, x}, h, l, j)

def Down.go(n: Nat, d: Down, +g: Guard, +l: U32, +j: U32) -> S.St & Bool:
  match n d:
    case 0n Down{_, s, _, _}:
      (S.St.halt(s), False{})
    case 1n+_ Down{1n, s, _, _}:
      (s, True{})
    case 1n+p Down{0n, s, E.Args.arg{q, x, xs}, Con{c, cols}}:
      +live = S.Quan.live(S.Quan.of(q))
      Down.go(p, Down.next(Down.arg(Bool.same(c, live), live, s, x, g, l, j), xs, cols), g, l, U32.inc(j))
    case 1n+_ Down{_, s, _, _}:
      (s, False{})

def Bools.turn(xs: List<&2, Bool>, acc: List<&2, Bool>) -> List<&2, Bool>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      Bools.turn(rest, Con{x, acc})

def Guard.cols(g: Guard) -> List<&2, Bool>:
  match g:
    case Guard{_, _, cols, _, _}:
      Bools.turn(cols, Nil{})

# The place of a def in the book
# ------------------------------

type Place is Type:
  # 1 and the place, or 0 for no def
  Place{s: S.St, i: U32}

def Def.place(x: S.Def) -> U32:
  match x:
    case S.Def{i, _, _, _}:
      i

def Place.got(
  r: Array<S.Def> & S.Def,
  book: Array<S.Head>, bm: U32, same: Array<S.Same>, seen: Array<U32>, log: Array<U32>, logged: U32, turn: U32, mark: U32, wtop: U32, wera: U32, open: Bool,
  rows: Array<S.Row>, heads: Array<S.Head>, mask: U32, weak: Array<S.Weak>, n: U32, g: U32, new: U32, left: U32
) -> Place:
  (defs, x) = r
  Place{
    S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, S.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}},
    Def.place(x)}

def Place.world(
  w: S.World, k: U32,
  rows: Array<S.Row>, heads: Array<S.Head>, mask: U32, weak: Array<S.Weak>, n: U32, g: U32, new: U32, left: U32
) -> Place:
  match w:
    case S.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}:
      Place.got(
        Array.get(S.Def, defs, k), book, bm, same, seen, log, logged, turn, mark, wtop, wera, open, rows, heads, mask, weak, n, g, new, left)

def Place.of(s: S.St, k: U32) -> Place:
  match s:
    case S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}:
      Place.world(w, k, rows, heads, mask, weak, n, g, new, left)

# Whether a call may be there: it names an earlier def, or its own def on arguments that descend
# ------------------------------------------------------------------------------------------------

# way: 0 an earlier def, 1 the def itself, 2 neither
def Called.go(way: Nat, s: S.St, xs: E.Args, +g: Guard, +l: U32) -> S.St & Bool:
  match way:
    case 0n:
      (s, True{})
    case 1n:
      Down.go(S.Steps.of(l), Down{0n, s, xs, Guard.cols(g)}, g, l, 0)
    case _:
      (s, False{})

def Called.place(p: Place, self: U32, xs: E.Args, g: Guard, l: U32) -> S.St & Bool:
  match p:
    case Place{s, +i}:
      +j = self
      Called.go(
        Bool.pick(Nat, U32.is_zero(i), 2n, Bool.pick(Nat, U32.is_lt(i, j), 0n, Bool.pick(Nat, U32.is_eq(i, j), 1n, 2n))),
        s, xs, g, l)

# way: 0 the head h is a def, 1 it is none, 2 it is a variable with a value, which no body has, or still a call
def Called.head(way: Nat, s: S.St, h: U32, xs: E.Args, g: Guard, l: U32, self: U32) -> S.St & Bool:
  match way:
    case 0n:
      Called.place(Place.of(s, S.Ref.at(h)), self, xs, g, l)
    case 1n:
      (s, True{})
    case _:
      (S.St.halt(s), False{})

def Called.spine(sp: E.Spine, g: Guard, l: U32, self: U32) -> S.St & Bool:
  match sp:
    case E.Spine{s, +h, xs, call}:
      Called.head(
        Bool.pick(Nat, Bool.or(call, S.Ref.is(h, S.K.FLT())), 2n, Bool.pick(Nat, S.Ref.is(h, S.K.REF()), 0n, 1n)), s, h, xs, g, l, self)

def Called.of(asks: Bool, s: S.St, +t: U32, g: Guard, l: U32, self: U32) -> S.St & Bool:
  match asks:
    case True{}:
      Called.spine(E.Spine.open(S.Steps.of(t), E.Spine.of(s, t, E.Args.nil{})), g, l, self)
    case False{}:
      (s, True{})

# The walk
# --------

def Todo.if(live: Bool, l: U32, g: Guard, t: U32, rest: Todo) -> Todo:
  match live:
    case True{}:
      Todo.term{l, g, True{}, t, rest}
    case False{}:
      rest

# t and then u, both as whole terms
def Todo.two(+l: U32, +g: Guard, t: U32, u: U32, rest: Todo) -> Todo:
  Todo.term{l, g, True{}, t, Todo.term{l, g, True{}, u, rest}}

def Walk.on(s: S.St, uses: Array<U32>, todo: Todo) -> Walk:
  Walk{0n, s, uses, todo}

def Walk.no(s: S.St, uses: Array<U32>) -> Walk:
  Walk{2n, s, uses, Todo.nil{}}

# a use of the variable of the level v, which has x more
def Use.go(x: Nat, s: S.St, uses: Array<U32>, v: U32, todo: Todo) -> Walk:
  match x:
    case 0n:
      Walk.no(s, uses)
    case 1n:
      Walk.on(s, Array.set(U32, uses, v, 0), todo)
    case _:
      Walk.on(s, uses, todo)

def Use.got(r: Array<U32> & U32, s: S.St, v: U32, todo: Todo) -> Walk:
  (uses, x) = r
  Use.go(U32.to_nat(x), s, uses, v, todo)

def Use.of(s: S.St, uses: Array<U32>, +v: U32, todo: Todo) -> Walk:
  Use.got(Array.get(U32, uses, v), s, v, todo)

def Walk.bind.if(fits: Bool, s: S.St, uses: Array<U32>, l: U32, q: U32, todo: Todo) -> Walk:
  match fits:
    case True{}:
      Walk.on(s, Array.set(U32, uses, l, q), todo)
    case False{}:
      Walk.no(S.St.halt(s), uses)

def Walk.bind.sized(r: Array<U32> & U32, s: S.St, +l: U32, q: U32, todo: Todo) -> Walk:
  (uses, n) = r
  Walk.bind.if(U32.is_lt(l, n), s, uses, l, q, todo)

# a new variable of the level l with the quantity q. When the array has no place for it, no answer is certain
def Walk.bind(s: S.St, uses: Array<U32>, +l: U32, q: U32, todo: Todo) -> Walk:
  Walk.bind.sized(Array.size(U32, uses), s, l, q, todo)

# t of the kind k has a row
def Term.row(k: Nat, v: S.View, uses: Array<U32>, +l: U32, +g: Guard, rest: Todo) -> Walk:
  match k v:
    case 1n S.View{s, m, f, x, _}:
      Walk.on(s, uses, Todo.term{l, g, False{}, f, Todo.if(S.Quan.live(S.Quan.of(m)), l, g, x, rest)})
    case 2n S.View{s, m, f, x, _}:
      Walk.on(s, uses, Todo.term{l, g, False{}, f, Todo.if(S.Quan.live(S.Quan.of(m)), l, g, x, rest)})
    # K.FLT: no body has one
    case 4n S.View{s, _, _, _, _}:
      Walk.no(S.St.halt(s), uses)
    # K.ANN
    case 5n S.View{s, _, x, _, _}:
      Walk.on(s, uses, Todo.term{l, g, True{}, x, rest})
    # a Let
    case 6n S.View{s, +m, x, f, _}:
      Walk.bind(
        s, uses, l, S.Quan.of(m),
        # f first: a binder in x is of the level l too
        Todo.term{U32.inc(l), g, True{}, f, Todo.if(S.Quan.live(S.Quan.of(m)), l, g, x, rest)})
    # K.RWT
    case 7n S.View{s, _, e, _, f}:
      Walk.on(s, uses, Todo.two(l, g, e, f, rest))
    # K.MIN
    case 8n S.View{s, _, a, b, _}:
      Walk.on(s, uses, Todo.two(l, g, a, b, rest))
    # K.LAM
    case 9n S.View{s, m, f, _, _}:
      Walk.bind(s, uses, l, S.Quan.of(m), Todo.term{U32.inc(l), g, True{}, f, rest})
    # K.PRJ
    case 10n S.View{s, _, h, _, _}:
      Walk.on(s, uses, Todo.term{l, g, True{}, h, rest})
    # K.MAT
    case 11n S.View{s, _, _, h, m}:
      Walk.on(s, uses, Todo.two(l, g, h, m, rest))
    # K.TUP
    case 13n S.View{s, m, a, b, _}:
      Walk.on(s, uses, Todo.if(S.Quan.live(S.Quan.of(m)), l, g, a, Todo.term{l, g, True{}, b, rest}))
    # K.SUC
    case 14n S.View{s, _, _, x, _}:
      Walk.on(s, uses, Todo.term{l, g, True{}, x, rest})
    case _ S.View{s, _, _, _, _}:
      Walk.on(s, uses, rest)

# way: 0 a variable, 1 a term with a row that is no type, 2 others
def Term.go(way: Nat, s: S.St, uses: Array<U32>, l: U32, g: Guard, +t: U32, rest: Todo) -> Walk:
  match way:
    case 0n:
      Use.of(s, uses, U32.sub(l, U32.inc(S.Ref.at(t))), rest)
    case 1n:
      Term.row(U32.to_nat(S.Ref.kind(t)), S.Row.view(s, t), uses, l, g, rest)
    case _:
      Walk.on(s, uses, rest)

def Kind.has_live(+k: U32) -> Bool:
  Bool.and(U32.is_lt(k, 15), Bool.not(Bool.or(U32.is_eq(k, S.K.REF()), U32.is_eq(k, S.K.EFQ()))))

def Term.way(+t: U32) -> Nat:
  Bool.pick(Nat, S.Ref.is(t, S.K.VAR()), 0n, Bool.pick(Nat, Kind.has_live(S.Ref.kind(t)), 1n, 2n))

def Term.if(ok: Bool, s: S.St, uses: Array<U32>, l: U32, g: Guard, +t: U32, rest: Todo) -> Walk:
  match ok:
    case True{}:
      Term.go(Term.way(t), s, uses, l, g, t, rest)
    case False{}:
      Walk.no(s, uses)

def Term.called(r: S.St & Bool, uses: Array<U32>, l: U32, g: Guard, t: U32, rest: Todo) -> Walk:
  (s, ok) = r
  Term.if(ok, s, uses, l, g, t, rest)

def Ref.may_call(+t: U32) -> Bool:
  Bool.or(E.Ref.is_call(t), S.Ref.is(t, S.K.REF()))

# an argument of the case tree
type Next is Data:
  Next{p: Tag, g: Guard, ps: List<&2, Tag>}

# the next argument: a pending one, or a new column
def Guard.next(ps: List<&2, Tag>, g: Guard, live: Bool) -> Next:
  match ps g:
    case Con{p, rest} g:
      Next{p, g, rest}
    case Nil{} Guard{depth, tags, cols, +n, hits}:
      Next{Tag.at{n, Path.nil{}}, Guard{depth, tags, Con{live, cols}, U32.inc(n), hits}, Nil{}}

def Tag.in(second: Bool, t: Tag) -> Tag:
  match t:
    case Tag.none{}:
      Tag.none{}
    case Tag.at{j, p}:
      Tag.at{j, Path.in{second, p}}

def Guard.hit(p: Tag, k: U32, g: Guard) -> Guard:
  match p g:
    case Tag.none{} g:
      g
    case Tag.at{j, path} Guard{depth, tags, cols, n, hits}:
      Guard{depth, tags, cols, n, Hits.at{j, path, k, hits}}

def Guard.bind(g: Guard, p: Tag) -> Guard:
  match g:
    case Guard{depth, tags, cols, n, hits}:
      Guard{U32.inc(depth), Con{p, tags}, cols, n, hits}

def Tree.lam(x: Next, s: S.St, uses: Array<U32>, +l: U32, q: U32, f: U32, rest: Todo) -> Walk:
  match x:
    case Next{p, g, ps}:
      Walk.bind(s, uses, l, q, Todo.tree{U32.inc(l), Guard.bind(g, p), ps, f, rest})

def Tree.prj(x: Next, s: S.St, uses: Array<U32>, l: U32, h: U32, rest: Todo) -> Walk:
  match x:
    case Next{+p, g, ps}:
      Walk.on(s, uses, Todo.tree{l, g, Con{Tag.in(False{}, p), Con{Tag.in(True{}, p), ps}}, h, rest})

def Tree.mat(x: Next, s: S.St, uses: Array<U32>, +l: U32, k: U32, h: U32, m: U32, rest: Todo) -> Walk:
  match x:
    case Next{+p, +g, +ps}:
      Walk.on(s, uses, Todo.tree{l, Guard.hit(p, k, g), ps, h, Todo.tree{l, g, Con{p, ps}, m, rest}})

# a node takes the variable of the level v: a use of it, if q is live
def Tree.node.if(live: Bool, s: S.St, uses: Array<U32>, v: U32, todo: Todo) -> Walk:
  match live:
    case True{}:
      Use.of(s, uses, v, todo)
    case False{}:
      Walk.on(s, uses, todo)

def Tree.node(node: Bool, s: S.St, uses: Array<U32>, +l: U32, +g: Guard, ps: List<&2, Tag>, m: U32, f: U32, x: U32, t: U32, rest: Todo) -> Walk:
  match node:
    case True{}:
      +i = S.Ref.at(x)
      Tree.node.if(
        S.Quan.live(S.Quan.of(m)), s, uses, U32.sub(l, U32.inc(i)), Todo.tree{l, g, Con{Guard.tag(g, l, i), ps}, f, rest})
    case False{}:
      Walk.on(s, uses, Todo.term{l, g, True{}, t, rest})

# t of the kind k is in the case tree
def Tree.row(k: Nat, v: S.View, uses: Array<U32>, l: U32, g: Guard, ps: List<&2, Tag>, +t: U32, rest: Todo) -> Walk:
  match k v:
    case 2n S.View{s, m, f, +x, _}:
      Tree.node(S.Ref.is(x, S.K.VAR()), s, uses, l, g, ps, m, f, x, t, rest)
    case 9n S.View{s, m, f, _, _}:
      +q = S.Quan.of(m)
      Tree.lam(Guard.next(ps, g, S.Quan.live(q)), s, uses, l, q, f, rest)
    case 10n S.View{s, _, h, _, _}:
      Tree.prj(Guard.next(ps, g, True{}), s, uses, l, h, rest)
    case _ S.View{s, _, j, h, m}:
      Tree.mat(Guard.next(ps, g, True{}), s, uses, l, j, h, m, rest)

# way: 0 t is in the case tree, 1 it is a λ-match with no arm, 2 it is a leaf of the tree
def Tree.go(way: Nat, s: S.St, uses: Array<U32>, l: U32, g: Guard, ps: List<&2, Tag>, +t: U32, rest: Todo) -> Walk:
  match way:
    case 0n:
      Tree.row(U32.to_nat(S.Ref.kind(t)), S.Row.view(s, t), uses, l, g, ps, t, rest)
    case 1n:
      Walk.on(s, uses, rest)
    case _:
      Walk.on(s, uses, Todo.term{l, g, True{}, t, rest})

def Tree.way(+t: U32) -> Nat:
  Bool.pick(
    Nat, S.Ref.is(t, S.K.EFQ()), 1n,
    Bool.pick(Nat, Bool.or(S.Ref.takes(t), S.Ref.is(t, S.K.APL())), 0n, 2n))

def Walk.next(todo: Todo, s: S.St, uses: Array<U32>, self: U32) -> Walk:
  match todo:
    case Todo.nil{}:
      Walk{1n, s, uses, Todo.nil{}}
    case Todo.tree{l, g, ps, +t, rest}:
      Tree.go(Tree.way(t), s, uses, l, g, ps, t, rest)
    case Todo.term{+l, +g, top, +t, rest}:
      Term.called(Called.of(Bool.and(top, Ref.may_call(t)), s, t, g, l, self), uses, l, g, t, rest)

type Lived is Type:
  Lived{s: S.St, uses: Array<U32>, ok: Bool}

def Walk.go(n: Nat, w: Walk, +self: U32) -> Lived:
  match n w:
    case 0n Walk{_, s, uses, _}:
      Lived{S.St.halt(s), uses, False{}}
    case 1n+p Walk{0n, s, uses, todo}:
      Walk.go(p, Walk.next(todo, s, uses, self), self)
    case 1n+_ Walk{1n, s, uses, _}:
      Lived{s, uses, True{}}
    case 1n+_ Walk{_, s, uses, _}:
      Lived{s, uses, False{}}

# whether the live check holds for the body v of the def whose place is self - 1
def Live.of(s: S.St, uses: Array<U32>, self: U32, +v: U32) -> Lived:
  Walk.go(
    S.Steps.of(v), Walk.on(s, uses, Todo.tree{0, Guard{0, Nil{}, Nil{}, 0, Hits.nil{}}, Nil{}, v, Todo.nil{}}), self)
