import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Theory/impl.bend as Th
import ../../Compiler/Names/impl.bend as Nm
import ../../Incremental/Engine/impl.bend as Eg
import ../impl.bend as S
import ../spec.bend as D
import ../laws.bend as Old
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

# ds: the defs after the change. A new hole has the body that they give it
def World.change(change: Sl.Change, open: List<&2, List<&2, Word(8n)>>, world: List<&2, Bk.Term>, ds: List<&2, Bk.Def>) -> List<&2, Bk.Term>:
  match change:
    case Sl.Change.put{Bk.Def{+n, _, _, _}, True{}}:
      List.append(&2, Bk.Term, World.drop(open, world, n), [V.Given.body(Ev.Book.get(ds, n))])
    case Sl.Change.put{Bk.Def{+n, _, _, _}, False{}}:
      World.drop(open, world, n)
    case Sl.Change.before{Bk.Def{+n, _, _, _}, _, True{}}:
      List.append(&2, Bk.Term, World.drop(open, world, n), [V.Given.body(Ev.Book.get(ds, n))])
    case Sl.Change.before{Bk.Def{+n, _, _, _}, _, False{}}:
      World.drop(open, world, n)
    case Sl.Change.drop{+n}:
      World.drop(open, world, n)

def Type.is_same(d: Maybe<Bk.Def>, T: Bk.Term) -> Bool:
  match d:
    case Some{Bk.Def{_, T0, _, _}}:
      Eg.Term.same(T0, T)
    case None{}:
      False{}

# The change keeps the type of its def, in its place. once: whether the book had two defs of the name. ds: the defs
# before the change
def Change.is_typed(once: Maybe<&2, Bool>, change: Sl.Change, ds: List<&2, Bk.Def>) -> Bool:
  match once change:
    case Some{False{}} Sl.Change.put{Bk.Def{+n, T, _, _}, _}:
      Type.is_same(Ev.Book.get(ds, n), T)
    case _ _:
      False{}

def Def.refs(d: Maybe<Bk.Def>) -> List<&2, List<&2, Word(8n)>>:
  match d:
    case Some{Bk.Def{_, _, v, _}}:
      Y.Term.refs(v)
    case None{}:
      Nil{}

# what the new body names, and the old one did not. ds: the defs before the change
def Change.refs(change: Sl.Change, ds: List<&2, Bk.Def>) -> List<&2, List<&2, Word(8n)>>:
  match change:
    case Sl.Change.put{Bk.Def{k, _, v, _}, _}:
      Names.out(Y.Term.refs(v), V.Marks.of(Def.refs(Ev.Book.get(ds, k))))
    case Sl.Change.before{Bk.Def{_, _, v, _}, _, _}:
      Y.Term.refs(v)
    case Sl.Change.drop{_}:
      Nil{}

def Flag.is_same(d: Maybe<Bk.Def>, o: Bool) -> Bool:
  match d o:
    case Some{Bk.Def{_, _, _, True{}}} True{}:
      True{}
    case Some{Bk.Def{_, _, _, False{}}} False{}:
      True{}
    case _ _:
      False{}

# The change gives a def another body, and no more: the def is no hole, and it stays the only one of its name. typed:
# Change.is_typed. open: the holes before the change
def Change.is_body(typed: Bool, change: Sl.Change, open: List<&2, List<&2, Word(8n)>>, ds: List<&2, Bk.Def>) -> Bool:
  match typed change:
    case True{} Sl.Change.put{Bk.Def{+n, _, _, o}, False{}}:
      Bool.and(Bool.not(Th.Names.has(open, n)), Flag.is_same(Ev.Book.get(ds, n), o))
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

# The shelf after the change. new: made from all defs
def Shelf.change(is_body: Bool, is_new: Bool, change: Sl.Change, x: Sh.Shelf, new: Unit -> Sh.Shelf) -> Sh.Shelf:
  match is_body is_new change:
    case True{} _ Sl.Change.put{Bk.Def{n, _, v, _}, _}:
      Sh.Shelf.with(x, [Sl.Choice{n, v}], Nil{})
    case _ True{} Sl.Change.before{d, k, _}:
      Sh.Shelf.with(x, Nil{}, [Sh.New{d, k}])
    case _ _ Sl.Change.drop{n}:
      Sh.Shelf.less(x, n)
    case _ _ _:
      new(Unit{})

# what is proven in a world after the change
def Tried.with(world: List<&2, Bk.Term>, x: Sh.Shelf, parts: List<&2, V.Part>, ones: Nm.Trie<O.One>) -> V.Tried:
  V.Tried{world, x, parts, ones, Nil{}, Nil{}, Nm.Trie.empty{}}

# names: of the instance i before the change. j: the instance after it
def Tried.change(t: V.Tried, +i: S.Instance, +j: S.Instance, +names: Nm.Trie<Bool>, +change: Sl.Change) -> V.Tried:
  match t:
    case V.Tried{world, x, parts, ones, fails, _, _}:
      +x = Sh.Shelf.users(x)
      +ds = Sh.Shelf.defs(x)
      +n = Sl.Change.name(change)
      +w = World.change(change, Sl.Instance.open(i), world, Old.Instance.book(j))
      +once = Nm.Trie.get(Bool, n, names)
      +typed = Change.is_typed(once, change, ds)
      Tried.with(
        w, Shelf.change(Change.is_body(typed, change, Sl.Instance.open(i), ds), Change.is_new(once, Change.place(change, names), change), change, x, u => Sh.Shelf.of(D.Instance.fill(j, w))), Parts.out(Sh.Shelf.gone(x, n), Fails.parts(fails, ds, parts), ds, n),
        O.Ones.more(O.Ones.change(ones, n, typed), n, Change.refs(change, ds)))

def Worlds.change(ts: List<&2, V.Tried>, +i: S.Instance, +j: S.Instance, +names: Nm.Trie<Bool>, +change: Sl.Change) -> List<&2, V.Tried>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{t, rest}:
      Con{Tried.change(t, i, j, names, change), Worlds.change(rest, i, j, names, change)}

# The names
# ---------

def Names.same.if(once: Maybe<&2, Bool>, names: Nm.Trie<Bool>, new: Unit -> Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  match once:
    case Some{False{}}:
      names
    case _:
      new(Unit{})

# j: the instance after the change. A def in the place of the only one of its name changes no name
def Names.change(change: Sl.Change, +names: Nm.Trie<Bool>, +j: S.Instance) -> Nm.Trie<Bool>:
  match change:
    case Sl.Change.put{d, _}:
      Names.same.if(Nm.Trie.get(Bool, L.Def.name(d), names), names, u => V.Names.of(Sl.Defs.names(Old.Instance.book(j))))
    case Sl.Change.before{_, _, _}:
      V.Names.of(Sl.Defs.names(Old.Instance.book(j)))
    case Sl.Change.drop{_}:
      V.Names.of(Sl.Defs.names(Old.Instance.book(j)))

# The hints for the misnamed (V.Hints.bad) after the change. bad: the ones before it. When the names stay and there were
# none, only the new def can give one. names: after the change
def Hints.change(once: Maybe<&2, Bool>, change: Sl.Change, bad: List<&2, Sl.Hint>, +names: Nm.Trie<Bool>, j: S.Instance) -> List<&2, Sl.Hint>:
  match once change bad:
    case Some{False{}} Sl.Change.put{d, _} Nil{}:
      V.Hints.bad([d], names)
    case _ _ _:
      V.Hints.bad(Old.Instance.book(j), names)

# The edit
# --------

def Edit.at(j: S.Instance, +names: Nm.Trie<Bool>, bad: List<&2, Sl.Hint>, +t: V.Tried, more: List<&2, V.Tried>) -> V.Compiled:
  +j = j
  +open = Sl.Instance.open(j)
  V.Compiled{j, names, bad, V.Names.marked(open, names), V.Open.over(open, V.Tried.x(t)), t, more, Nil{}}

# names, bad: of the instance i before the change
def Edit.with(+i: S.Instance, +j: S.Instance, +names: Nm.Trie<Bool>, bad: List<&2, Sl.Hint>, t: V.Tried, more: List<&2, V.Tried>, +change: Sl.Change) -> V.Compiled:
  +names2 = Names.change(change, names, j)
  Edit.at(j, names2, Hints.change(Nm.Trie.get(Bool, Sl.Change.name(change), names), change, bad, names2, j), Tried.change(t, i, j, names, change), Worlds.change(more, i, j, names, change))

# a def that goes before another one, and that the book has, goes into its own place. once: as in Names.same.if
def Change.seen(once: Maybe<&2, Bool>, change: Sl.Change) -> Sl.Change:
  match once change:
    case Some{_} Sl.Change.before{d, _, is_open}:
      Sl.Change.put{d, is_open}
    case _ change:
      change

def Edit.of(c: V.Compiled, +change: Sl.Change) -> V.Compiled:
  match c:
    case V.Compiled{+i, +names, bad, _, _, t, more, _}:
      Edit.with(i, Sl.Instance.change(i, change), names, bad, t, more, Change.seen(Nm.Trie.get(Bool, Sl.Change.name(change), names), change))

# the compiled instance after the change
def Edit.solver(c: V.Compiled, change: Sl.Change) -> V.Compiled:
  Edit.of(c, change)
