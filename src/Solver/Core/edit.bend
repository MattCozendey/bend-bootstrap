import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Theory/impl.bend as Th
import ../../Compiler/Names/impl.bend as Nm
import ../../Book/Same/impl.bend as Sm
import ../spec.bend as D
import ./laws.bend as L
import ./solver_laws.bend as Sl
import ./solver.bend as V
import ./rest.bend as Y
import ./shelf.bend as Sh
import ./ones.bend as O

# One change of a compiled instance
# =================================
#
# A part that does not have the changed def stays as it is, and costs one look. From a part that has it go this def and
# all that rests on it; what is left names no def that went, so the core does not have to read it again. Of a run that
# failed stays what the core accepted. What was paid for a part that the core did not read yet does not stay.

# The new book
# ------------
#
# An edit reads the names of all defs, so these compare names with Nm.Name.same. Each stops at the def that it looks for

def Book.find.if(is_here: Bool, d: Bk.Def, next: Unit -> Maybe<Bk.Def>) -> Maybe<Bk.Def>:
  match is_here:
    case True{}:
      Some{d}
    case False{}:
      next(Unit{})

# Ev.Book.get
def Book.find(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Maybe<Bk.Def>:
  match ds:
    case Nil{}:
      None{}
    case Con{+d, rest}:
      Book.find.if(Nm.Name.same(L.Def.name(d), k), d, u => Book.find(rest, k))

# Sl.Defs.swap
def Defs.swap(ds: List<&2, Bk.Def>, +d: Bk.Def) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      [d]
    case Con{+old, +tail}:
      Sl.Defs.put.if(Nm.Name.same(L.Def.name(old), L.Def.name(d)), d, old, u => Defs.swap(tail, d), tail)

# Sl.Defs.before
def Defs.before(ds: List<&2, Bk.Def>, +d: Bk.Def, +k: List<&2, Word(8n)>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      [d]
    case Con{+old, +tail}:
      Sl.Defs.before.if(Nm.Name.same(L.Def.name(old), k), d, old, u => Defs.before(tail, d, k), tail)

# Sl.Defs.drop, of one name
def Defs.drop(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{+d, rest}:
      Sl.Defs.drop.if(Nm.Name.same(k, L.Def.name(d)), d, Defs.drop(rest, k))

# Sl.Defs.put. once: whether the book has two defs of the name of d (V.Names.of)
def Defs.put(once: Maybe<&2, Bool>, ds: List<&2, Bk.Def>, d: Bk.Def) -> List<&2, Bk.Def>:
  match once:
    case Some{False{}}:
      Defs.swap(ds, d)
    case _:
      Sl.Defs.add(ds, d)

# Sl.Instance.change, of a change that Change.seen gave
def Instance.change(once: Maybe<&2, Bool>, i: D.Instance, change: Sl.Change) -> D.Instance:
  match i change:
    case D.Instance{ds, open} Sl.Change.put{+d, is_open}:
      D.Instance{Defs.put(once, ds, d), Sl.Names.put(open, L.Def.name(d), is_open)}
    case D.Instance{ds, open} Sl.Change.before{+d, k, is_open}:
      D.Instance{Defs.before(ds, d, k), Sl.Names.put(open, L.Def.name(d), is_open)}
    case D.Instance{ds, open} Sl.Change.drop{+k}:
      D.Instance{Defs.drop(ds, k), Sl.Names.drop(open, k)}

# What stays of a part
# --------------------

# whether the term names one of the names s
def Term.hits(t: Bk.Term, +s: Nm.Trie<Bool>) -> Bool:
  match t:
    case Bk.Term.Ref{k}:
      Y.Marks.has(k, s)
    case Bk.Term.Ann{x, T}:
      Bool.or(Term.hits(x, s), Term.hits(T, s))
    case Bk.Term.Let{_, v, f}:
      Bool.or(Term.hits(v, s), Term.hits(f, s))
    case Bk.Term.Typ{q}:
      Term.hits(q, s)
    case Bk.Term.Min{a, b}:
      Bool.or(Term.hits(a, s), Term.hits(b, s))
    case Bk.Term.All{_, A, B}:
      Bool.or(Term.hits(A, s), Term.hits(B, s))
    case Bk.Term.Lam{_, f}:
      Term.hits(f, s)
    case Bk.Term.App{_, f, x}:
      Bool.or(Term.hits(f, s), Term.hits(x, s))
    case Bk.Term.Sig{_, A, B}:
      Bool.or(Term.hits(A, s), Term.hits(B, s))
    case Bk.Term.Tup{_, a, b}:
      Bool.or(Term.hits(a, s), Term.hits(b, s))
    case Bk.Term.Prj{h}:
      Term.hits(h, s)
    case Bk.Term.Mat{_, h, m}:
      Bool.or(Term.hits(h, s), Term.hits(m, s))
    case Bk.Term.Eql{a, b, T}:
      Bool.or(Term.hits(a, s), Bool.or(Term.hits(b, s), Term.hits(T, s)))
    case Bk.Term.Rwt{e, P, f}:
      Bool.or(Term.hits(e, s), Bool.or(Term.hits(P, s), Term.hits(f, s)))
    case _:
      False{}

# ds: the defs that stay. gone: the names of the others
type Left is Data:
  Left{ds: List<&2, Bk.Def>, gone: Nm.Trie<Bool>}

def Left.gone(x: Left) -> Nm.Trie<Bool>:
  match x:
    case Left{_, gone}:
      gone

def Left.ds(x: Left) -> List<&2, Bk.Def>:
  match x:
    case Left{ds, _}:
      ds

def Def.hits(+k: List<&2, Word(8n)>, T: Bk.Term, v: Bk.Term, +s: Nm.Trie<Bool>) -> Bool:
  Bool.or(Y.Marks.has(k, s), Bool.or(Term.hits(T, s), Term.hits(v, s)))

def Left.if(hit: Bool, +k: List<&2, Word(8n)>, T: Bk.Term, v: Bk.Term, o: Bool, x: Left) -> Left:
  match hit x:
    case True{} Left{ds, gone}:
      Left{ds, Y.Marks.put(k, gone)}
    case False{} Left{ds, gone}:
      Left{Con{Bk.Def{k, T, v, o}, ds}, gone}

# one look at each def of ds
def Left.go(ds: List<&2, Bk.Def>, +x: Left) -> Left:
  match ds:
    case Nil{}:
      x
    case Con{Bk.Def{+k, +T, +v, o}, rest}:
      Left.go(rest, Left.if(Def.hits(k, T, v, Left.gone(x)), k, T, v, o, x))

def Left.then(done: Bool, x: Left, go: Unit -> Left) -> Left:
  match done:
    case True{}:
      x
    case False{}:
      go(Unit{})

# m: how many defs there were before the last look. n: how many looks there can be. Most defs name only defs before
# them, so the first look finds all that go, and the second one finds none
def Left.more(n: Nat, +m: Nat, +x: Left) -> Left:
  match n:
    case 0n:
      x
    case 1n+p:
      +l = List.length(&2, Bk.Def, Left.ds(x))
      Left.then(Nat.is_eq(l, m), x, u => Left.more(p, l, Left.go(Left.ds(x), Left{Nil{}, Left.gone(x)})))

# ds without the defs of the names gone and all that rests on them
def Left.from(+ds: List<&2, Bk.Def>, gone: Nm.Trie<Bool>) -> Left:
  +l = List.length(&2, Bk.Def, ds)
  Left.more(l, l, Left.go(ds, Left{Nil{}, gone}))

# ds without the def n and all that rests on it
def Left.of(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>) -> Left:
  Left.from(ds, Y.Marks.put(n, Nm.Trie.empty{}))

def Names.out.if(gone: Bool, k: List<&2, Word(8n)>, rest: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match gone:
    case True{}:
      rest
    case False{}:
      Con{k, rest}

# ks without the names s
def Names.out(ks: List<&2, List<&2, Word(8n)>>, +s: Nm.Trie<Bool>) -> List<&2, List<&2, Word(8n)>>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, rest}:
      Names.out.if(Y.Marks.has(k, s), k, Names.out(rest, s))

def Parts.put(ks: List<&2, List<&2, Word(8n)>>, rest: List<&2, V.Part>) -> List<&2, V.Part>:
  match ks:
    case Nil{}:
      rest
    case Con{k, more}:
      Con{V.Part.of(Con{k, more}), rest}

def Part.change(has: Bool, p: V.Part, ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, rest: List<&2, V.Part>) -> List<&2, V.Part>:
  match has p:
    case True{} V.Part{ks, s}:
      Parts.put(Names.out(ks, Left.gone(Left.of(Sh.Defs.part(ds, s), n))), rest)
    case False{} p:
      Con{p, rest}

# ds: the filled book before the change, of the def n
def Parts.change(ps: List<&2, V.Part>, +ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>) -> List<&2, V.Part>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{+p, rest}:
      Part.change(V.Part.has(p, n), p, ds, n, Parts.change(rest, ds, n))

def Part.less(has: Bool, p: V.Part, +gone: Nm.Trie<Bool>, rest: List<&2, V.Part>) -> List<&2, V.Part>:
  match has p:
    case True{} V.Part{ks, _}:
      Parts.put(Names.out(ks, gone), rest)
    case False{} p:
      Con{p, rest}

def Parts.less(ps: List<&2, V.Part>, +n: List<&2, Word(8n)>, +gone: Nm.Trie<Bool>) -> List<&2, V.Part>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{+p, rest}:
      Part.less(V.Part.has(p, n), p, gone, Parts.less(rest, n, gone))

# Parts.change, with the names that go: n and all that rests on it. When these are not known, the defs are looked at
def Parts.out(gone: Maybe<&2, Nm.Trie<Bool>>, ps: List<&2, V.Part>, ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>) -> List<&2, V.Part>:
  match gone:
    case Some{gone}:
      Parts.less(ps, n, gone)
    case None{}:
      Parts.change(ps, ds, n)

# The core accepted all that a failed run read, but for the defs that it told of and maybe what rests on them. When it
# is sure of this, the others are a part. A question about them does not have to wait for the core again
def Fails.parts(fs: List<&2, V.Failed>, +ds: List<&2, Bk.Def>, parts: List<&2, V.Part>) -> List<&2, V.Part>:
  match fs:
    case Nil{}:
      parts
    case Con{V.Failed{V.Job{_, V.Part{ks, s}, _, _, _, _}, why, True{}}, rest}:
      Parts.put(Names.out(ks, Left.gone(Left.from(Sh.Defs.part(ds, s), V.Whys.marks(why)))), Fails.parts(rest, ds, parts))
    case Con{V.Failed{_, _, False{}}, rest}:
      Fails.parts(rest, ds, parts)

# The worlds
# ----------

def World.drop.if(gone: Bool, x: Bk.Term, rest: List<&2, Bk.Term>) -> List<&2, Bk.Term>:
  match gone:
    case True{}:
      rest
    case False{}:
      Con{x, rest}

# the world without the bodies of the holes n
def World.drop(open: List<&2, List<&2, Word(8n)>>, world: List<&2, Bk.Term>, +n: List<&2, Word(8n)>) -> List<&2, Bk.Term>:
  match open world:
    case Con{k, names} Con{x, xs}:
      World.drop.if(Sd.Name.is_eq(k, n), x, World.drop(names, xs, n))
    case _ _:
      Nil{}

# body: the one that the book after the change gives the def. A new hole has it
def World.change(change: Sl.Change, open: List<&2, List<&2, Word(8n)>>, world: List<&2, Bk.Term>, body: Unit -> Bk.Term) -> List<&2, Bk.Term>:
  match change:
    case Sl.Change.put{Bk.Def{n, _, _, _}, True{}}:
      List.append(&2, Bk.Term, World.drop(open, world, n), [body(Unit{})])
    case Sl.Change.put{Bk.Def{n, _, _, _}, False{}}:
      World.drop(open, world, n)
    case Sl.Change.before{Bk.Def{n, _, _, _}, _, True{}}:
      List.append(&2, Bk.Term, World.drop(open, world, n), [body(Unit{})])
    case Sl.Change.before{Bk.Def{n, _, _, _}, _, False{}}:
      World.drop(open, world, n)
    case Sl.Change.drop{n}:
      World.drop(open, world, n)

# the same, to be read more than once
def Def.kept(d: Maybe<Bk.Def>) -> Maybe<&2, Bk.Def>:
  match d:
    case Some{d}:
      Some{d}
    case None{}:
      None{}

# the def of the name n before the change. once: whether the book had two of them. ds: the defs before the change
def Change.old(once: Maybe<&2, Bool>, ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>) -> Maybe<&2, Bk.Def>:
  match once:
    case Some{_}:
      Def.kept(Book.find(ds, n))
    case None{}:
      None{}

def Type.is_same(d: Maybe<&2, Bk.Def>, T: Bk.Term) -> Bool:
  match d:
    case Some{Bk.Def{_, T0, _, _}}:
      Sm.Term.same(T0, T)
    case None{}:
      False{}

# The change keeps the type of its def, in its place. once, old: as in Change.old
def Change.is_typed(once: Maybe<&2, Bool>, change: Sl.Change, old: Maybe<&2, Bk.Def>) -> Bool:
  match once change:
    case Some{False{}} Sl.Change.put{Bk.Def{_, T, _, _}, _}:
      Type.is_same(old, T)
    case _ _:
      False{}

def Def.refs(d: Maybe<&2, Bk.Def>) -> List<&2, List<&2, Word(8n)>>:
  match d:
    case Some{Bk.Def{_, _, v, _}}:
      Y.Term.refs(v)
    case None{}:
      Nil{}

# what the new body names, and the one of the def old did not
def Change.refs(change: Sl.Change, old: Maybe<&2, Bk.Def>) -> List<&2, List<&2, Word(8n)>>:
  match change:
    case Sl.Change.put{Bk.Def{_, _, v, _}, _}:
      Names.out(Y.Term.refs(v), V.Marks.of(Def.refs(old)))
    case Sl.Change.before{Bk.Def{_, _, v, _}, _, _}:
      Y.Term.refs(v)
    case Sl.Change.drop{_}:
      Nil{}

def Flag.is_same(d: Maybe<&2, Bk.Def>, o: Bool) -> Bool:
  match d o:
    case Some{Bk.Def{_, _, _, True{}}} True{}:
      True{}
    case Some{Bk.Def{_, _, _, False{}}} False{}:
      True{}
    case _ _:
      False{}

# The change gives a def another body, and no more: the def is no hole, and it stays the only one of its name. typed:
# Change.is_typed. open: the holes before the change. old: Change.old
def Change.is_body(typed: Bool, change: Sl.Change, open: List<&2, List<&2, Word(8n)>>, old: Maybe<&2, Bk.Def>) -> Bool:
  match typed change:
    case True{} Sl.Change.put{Bk.Def{n, _, _, o}, False{}}:
      Bool.and(Bool.not(Th.Names.has(open, n)), Flag.is_same(old, o))
    case _ _:
      False{}

# whether the book has the def that the new one goes before, and once
def Change.place(change: Sl.Change, names: Nm.Trie<Bool>) -> Maybe<&2, Bool>:
  match change:
    case Sl.Change.before{_, k, _}:
      Nm.Trie.get(Bool, k, names)
    case _:
      None{}

# The change is one new def before one that the book has once. once: whether the book had the new name twice
def Change.is_new(once: Maybe<&2, Bool>, place: Maybe<&2, Bool>, change: Sl.Change) -> Bool:
  match once place change:
    case None{} Some{False{}} Sl.Change.before{_, _, _}:
      True{}
    case _ _ _:
      False{}

# whether the book has two defs of a name (V.Names.of)
def Mark.is_twice(m: Maybe<&2, Bool>) -> Bool:
  match m:
    case Some{b}:
      b
    case None{}:
      False{}

def Defs.next.if(is_here: Bool, ds: List<&2, Bk.Def>, next: Unit -> Maybe<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, Word(8n)>>:
  match is_here ds:
    case True{} Con{d, _}:
      Some{L.Def.name(d)}
    case True{} Nil{}:
      None{}
    case False{} _:
      next(Unit{})

# the name of the def right after the first n
def Defs.next(ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Word(8n)>>:
  match ds:
    case Nil{}:
      None{}
    case Con{d, +rest}:
      Defs.next.if(Nm.Name.same(L.Def.name(d), n), rest, u => Defs.next(rest, n))

# where a def goes: before the only def k, or to the end. none: the place is not told by one name
type Spot is Data:
  Spot.before{k: List<&2, Word(8n)>}
  Spot.end{}
  Spot.none{}

def Spot.if(once: Maybe<&2, Bool>, k: List<&2, Word(8n)>) -> Spot:
  match once:
    case Some{False{}}:
      Spot.before{k}
    case _:
      Spot.none{}

# next: the name after it
def Spot.of(next: Maybe<&2, List<&2, Word(8n)>>, names: Nm.Trie<Bool>) -> Spot:
  match next:
    case Some{+k}:
      Spot.if(Nm.Trie.get(Bool, k, names), k)
    case None{}:
      Spot.end{}

# Where the def n goes in the book without the one that it had of this name. twice: whether the book has two of them.
# ds: the defs before the change
def Change.spot(twice: Bool, n: List<&2, Word(8n)>, names: Nm.Trie<Bool>, ds: List<&2, Bk.Def>) -> Spot:
  match twice:
    case True{}:
      Spot.none{}
    case False{}:
      Spot.of(Defs.next(ds, n), names)

# the shelf with the def d, as Sl.Defs.put does it
def Shelf.put(spot: Spot, +d: Bk.Def, x: Sh.Shelf, new: Unit -> Sh.Shelf) -> Sh.Shelf:
  match spot:
    case Spot.before{k}:
      Sh.Shelf.with(Sh.Shelf.less(x, L.Def.name(d)), Nil{}, [Sh.New{d, k}])
    case Spot.end{}:
      Sh.Shelf.end(Sh.Shelf.less(x, L.Def.name(d)), d)
    case Spot.none{}:
      new(Unit{})

# The shelf after the change. spot: Change.spot. new: made from all defs
def Shelf.change(is_body: Bool, is_new: Bool, spot: Unit -> Spot, change: Sl.Change, x: Sh.Shelf, new: Unit -> Sh.Shelf) -> Sh.Shelf:
  match is_body is_new change:
    case True{} _ Sl.Change.put{Bk.Def{n, _, v, _}, _}:
      Sh.Shelf.with(x, [Sl.Choice{n, v}], Nil{})
    case False{} _ Sl.Change.put{d, _}:
      Shelf.put(spot(Unit{}), d, x, new)
    case _ True{} Sl.Change.before{d, k, _}:
      Sh.Shelf.with(x, Nil{}, [Sh.New{d, k}])
    case _ _ Sl.Change.drop{n}:
      Sh.Shelf.less(x, n)
    case _ _ _:
      new(Unit{})

# what is proven in a world after the change, and the runs that failed and stay
def Tried.with(world: List<&2, Bk.Term>, x: Sh.Shelf, parts: List<&2, V.Part>, ones: Nm.Trie<O.One>, fails: List<&2, V.Failed>) -> V.Tried:
  V.Tried{world, x, parts, ones, fails, Nil{}, Nm.Trie.empty{}}

# A run that failed stays when it asked for no name that goes and no def that goes is in its part: the job for its names
# after the change is the same, and the core says the same of it. A run that chose a body for a hole goes
def Fails.if(stays: Bool, f: V.Failed, rest: List<&2, V.Failed>) -> List<&2, V.Failed>:
  match stays:
    case True{}:
      Con{f, rest}
    case False{}:
      rest

# A run that the core that stays heard does not stay: what it said is of the whole book before the change. It heard each
# run at the first sizes with no choices, in an instance that fits (kept)
def Failed.stays(f: V.Failed, +gone: Nm.Trie<Bool>, +kept: Bool) -> Bool:
  match f:
    case V.Failed{V.Job{+asked, V.Part{+ks, s}, old, step, Nil{}, fit}, _, _}:
      Bool.and(Bool.not(Bool.or(Y.Names.meet(asked, gone), Y.Names.meet(ks, gone))), Bool.not(Bool.and(V.Job.stays(V.Job{asked, V.Part{ks, s}, old, step, Nil{}, fit}), kept)))
    case V.Failed{_, _, _}:
      False{}

def Fails.less(fs: List<&2, V.Failed>, +gone: Nm.Trie<Bool>, +kept: Bool) -> List<&2, V.Failed>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{+f, rest}:
      Fails.if(Failed.stays(f, gone, kept), f, Fails.less(rest, gone, kept))

# the runs that do not stay
def Fails.went(fs: List<&2, V.Failed>, +gone: Nm.Trie<Bool>, +kept: Bool) -> List<&2, V.Failed>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{+f, rest}:
      Fails.if(Bool.not(Failed.stays(f, gone, kept)), f, Fails.went(rest, gone, kept))

# the runs that do not stay, when what goes is known, and else all
def Fails.gone(fs: List<&2, V.Failed>, gone: Maybe<&2, Nm.Trie<Bool>>, +kept: Bool) -> List<&2, V.Failed>:
  match gone:
    case Some{gone}:
      Fails.went(fs, gone, kept)
    case None{}:
      fs

# the runs that failed after the change. gone: as in Parts.out. kept: as in Failed.stays
def Fails.kept(fs: List<&2, V.Failed>, gone: Maybe<&2, Nm.Trie<Bool>>, +kept: Bool) -> List<&2, V.Failed>:
  match gone:
    case Some{gone}:
      Fails.less(fs, gone, kept)
    case None{}:
      Nil{}

# names, once, old: of the instance i before the change. j: the instance after it. body: as in World.change. x: the shelf
# before the change, with its index
def Tried.at(world: List<&2, Bk.Term>, +x: Sh.Shelf, parts: List<&2, V.Part>, ones: Nm.Trie<O.One>, fails: List<&2, V.Failed>, +i: D.Instance, +j: D.Instance, +names: Nm.Trie<Bool>, +change: Sl.Change, +once: Maybe<&2, Bool>, +old: Maybe<&2, Bk.Def>, body: Unit -> Bk.Term, +kept: Bool) -> V.Tried:
  +ds = Sh.Shelf.defs(x)
  +n = Sl.Change.name(change)
  +w = World.change(change, Sl.Instance.open(i), world, body)
  +typed = Change.is_typed(once, change, old)
  +gone = Sh.Shelf.gone(x, n)
  +fails = fails
  Tried.with(
    w, Shelf.change(Change.is_body(typed, change, Sl.Instance.open(i), old), Change.is_new(once, Change.place(change, names), change), u => Change.spot(Mark.is_twice(once), n, names, ds), change, x, u => Sh.Shelf.of(D.Instance.fill(j, w))), Parts.out(gone, Fails.parts(Fails.gone(fails, gone, kept), ds, parts), ds, n),
    O.Ones.more(O.Ones.change(ones, n, typed, gone), n, Change.refs(change, old)), Fails.kept(fails, gone, kept))

def Tried.change(t: V.Tried, +i: D.Instance, +j: D.Instance, +names: Nm.Trie<Bool>, +change: Sl.Change, +kept: Bool) -> V.Tried:
  match t:
    case V.Tried{world, x, parts, ones, fails, _, _}:
      +x = Sh.Shelf.users(x)
      +n = Sl.Change.name(change)
      +once = Nm.Trie.get(Bool, n, names)
      Tried.at(world, x, parts, ones, fails, i, j, names, change, once, Change.old(once, Sh.Shelf.defs(x), n), u => V.Given.body(Book.find(Sl.Instance.book(j), n)), kept)

def Worlds.change(ts: List<&2, V.Tried>, +i: D.Instance, +j: D.Instance, +names: Nm.Trie<Bool>, +change: Sl.Change, +kept: Bool) -> List<&2, V.Tried>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{t, rest}:
      Con{Tried.change(t, i, j, names, change, kept), Worlds.change(rest, i, j, names, change, kept)}

# The names
# ---------

def Names.same.if(once: Maybe<&2, Bool>, names: Nm.Trie<Bool>, new: Unit -> Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  match once:
    case Some{False{}}:
      names
    case _:
      new(Unit{})

# j: the instance after the change. A def in the place of the only one of its name changes no name
def Names.change(change: Sl.Change, +names: Nm.Trie<Bool>, +j: D.Instance) -> Nm.Trie<Bool>:
  match change:
    case Sl.Change.put{d, _}:
      Names.same.if(Nm.Trie.get(Bool, L.Def.name(d), names), names, u => V.Names.of(Sl.Defs.names(Sl.Instance.book(j))))
    case Sl.Change.before{_, _, _}:
      V.Names.of(Sl.Defs.names(Sl.Instance.book(j)))
    case Sl.Change.drop{_}:
      V.Names.of(Sl.Defs.names(Sl.Instance.book(j)))

# The hints for the misnamed
# --------------------------

# What is known of the hint of a def, before the change is looked at: it stays, or the def is to look at
type Known is Data:
  Known.stays{h: Sl.Hint}
  Known.look{}

def Known.if(is_known: Bool, h: Sl.Hint) -> Known:
  match is_known:
    case True{}:
      Known.stays{h}
    case False{}:
      Known.look{}

# A def that names no def keeps its hint, but for the name n. When a name has two defs, their hints are not told apart
def Hint.known(+by: List<&2, Word(8n)>, k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +names: Nm.Trie<Bool>, h: Sl.Hint) -> Known:
  Known.if(Bool.not(Bool.or(Sd.Name.is_eq(k, n), Mark.is_twice(Nm.Trie.get(Bool, by, names)))), h)

# for each def with a hint, what is known of it. names: after the change
def Hints.known(hs: List<&2, Sl.Hint>, +n: List<&2, Word(8n)>, +names: Nm.Trie<Bool>) -> Nm.Trie<Known>:
  match hs:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{Sl.Hint.missing{Some{+by}, +k}, rest}:
      Nm.Trie.set(Known, by, Some{Hint.known(by, k, n, names, Sl.Hint.missing{Some{by}, k})}, Hints.known(rest, n, names))
    case Con{Sl.Hint.twice{Some{+by}, +k}, rest}:
      Nm.Trie.set(Known, by, Some{Hint.known(by, k, n, names, Sl.Hint.twice{Some{by}, k})}, Hints.known(rest, n, names))
    case Con{_, rest}:
      Hints.known(rest, n, names)

# the defs of the names ks are to look at too
def Looks.put(ks: List<&2, List<&2, Word(8n)>>, known: Nm.Trie<Known>) -> Nm.Trie<Known>:
  match ks:
    case Nil{}:
      known
    case Con{k, rest}:
      Nm.Trie.set(Known, k, Some{Known.look{}}, Looks.put(rest, known))

def Def.hint(gone: Bool, known: Maybe<&2, Known>, look: Unit -> Maybe<&2, Sl.Hint>) -> Maybe<&2, Sl.Hint>:
  match gone known:
    case False{} None{}:
      None{}
    case False{} Some{Known.stays{h}}:
      Some{h}
    case _ _:
      look(Unit{})

# V.Hints.bad, but only the defs of the names gone, and those to look at, are looked at
def Hints.again(ds: List<&2, Bk.Def>, +gone: Nm.Trie<Bool>, +ks: Nm.Trie<Known>, +names: Nm.Trie<Bool>) -> List<&2, Sl.Hint>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, T, v, _}, rest}:
      V.Hint.cons(Def.hint(Y.Marks.has(k, gone), Nm.Trie.get(Known, k, ks), u => V.Hint.bad(V.Term.bad(T, names, V.Term.bad(v, names, None{})), k)), Hints.again(rest, gone, ks, names))

def Hints.less(gone: Maybe<&2, Nm.Trie<Bool>>, +n: List<&2, Word(8n)>, bad: List<&2, Sl.Hint>, +names: Nm.Trie<Bool>, j: D.Instance) -> List<&2, Sl.Hint>:
  match gone j:
    case Some{gone} D.Instance{ds, open}:
      Hints.again(ds, gone, Looks.put(open, Hints.known(bad, n, names)), names)
    case None{} j:
      V.Hints.bad(Sl.Instance.book(j), names)

# V.Hints.bad after the change. once: as in Names.same.if. bad: the hints before it. gone: the changed def and all that
# rests on it. names: after the change
def Hints.change(once: Maybe<&2, Bool>, change: Sl.Change, bad: List<&2, Sl.Hint>, gone: Unit -> Maybe<&2, Nm.Trie<Bool>>, +names: Nm.Trie<Bool>, j: D.Instance) -> List<&2, Sl.Hint>:
  match once change:
    case Some{True{}} _:
      V.Hints.bad(Sl.Instance.book(j), names)
    case Some{False{}} Sl.Change.drop{n}:
      Hints.less(gone(Unit{}), n, bad, names, j)
    case None{} Sl.Change.drop{_}:
      bad
    case _ change:
      +n = Sl.Change.name(change)
      Hints.again(Sl.Instance.book(j), Nm.Trie.empty{}, Looks.put([n], Hints.known(bad, n, names)), names)

# The edit
# --------

def Edit.at(j: D.Instance, +names: Nm.Trie<Bool>, bad: List<&2, Sl.Hint>, +t: V.Tried, more: List<&2, V.Tried>) -> V.Compiled:
  +j = j
  +open = Sl.Instance.open(j)
  V.Compiled{j, names, bad, V.Names.marked(open, names), V.Open.over(open, V.Tried.x(t)), t, more, Nil{}}

# names, bad: of the instance i before the change
def Edit.with(+i: D.Instance, +j: D.Instance, +names: Nm.Trie<Bool>, +bad: List<&2, Sl.Hint>, +t: V.Tried, more: List<&2, V.Tried>, +change: Sl.Change) -> V.Compiled:
  +names2 = Names.change(change, names, j)
  +kept = V.Instance.fits(i, names, bad)
  Edit.at(j, names2, Hints.change(Nm.Trie.get(Bool, Sl.Change.name(change), names), change, bad, u => Sh.Shelf.gone(Sh.Shelf.users(V.Tried.x(t)), Sl.Change.name(change)), names2, j), Tried.change(t, i, j, names, change, kept), Worlds.change(more, i, j, names, change, kept))

# a def that goes before another one, and that the book has, goes into its own place. once: as in Names.same.if
def Change.seen(once: Maybe<&2, Bool>, change: Sl.Change) -> Sl.Change:
  match once change:
    case Some{_} Sl.Change.before{d, _, is_open}:
      Sl.Change.put{d, is_open}
    case _ change:
      change

# once: whether the book of i has two defs of the name of the change
def Edit.seen(+once: Maybe<&2, Bool>, +i: D.Instance, +names: Nm.Trie<Bool>, bad: List<&2, Sl.Hint>, +t: V.Tried, more: List<&2, V.Tried>, +change: Sl.Change) -> V.Compiled:
  Edit.with(i, Instance.change(once, i, change), names, bad, t, more, change)

def Edit.of(c: V.Compiled, +change: Sl.Change) -> V.Compiled:
  match c:
    case V.Compiled{+i, +names, bad, _, _, t, more, _}:
      +once = Nm.Trie.get(Bool, Sl.Change.name(change), names)
      Edit.seen(once, i, names, bad, t, more, Change.seen(once, change))

# the compiled instance after the change
def Edit.solver(c: V.Compiled, change: Sl.Change) -> V.Compiled:
  Edit.of(c, change)
