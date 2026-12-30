import Base
import ../../Shared/bittree.bend as Bt
import ../../Shared/set.bend as Set
import ../Native/impl.bend as Nt
import ../Flow/impl.bend as Fl
import ./impl.bend as Sl

# Which entries of a waiting frame can run before its argument is known.
# The path takes the same branches as the selected block. A path without
# an independent call ends before the worker enters a dependent instruction.
type Route is Data:
  Route.stop{}
  Route.call{join: Nt.Fn, saved: List<&2, Fl.Atom>}
  Route.branch{yes: Route, no: Route}

def Route.possible(r: Route) -> Bool:
  match r:
    case Route.stop{}:
      False{}
    case _:
      True{}

def Route.both(a: Route, b: Route) -> Route:
  match a b:
    case Route.stop{} Route.stop{}:
      Route.stop{}
    case x y:
      Route.branch{x, y}

def Route.when(ok: Bool, r: Route) -> Route:
  match ok:
    case True{}:
      r
    case False{}:
      Route.stop{}

# Before the push, every operand must already be available. The saved
# operands of the push itself belong to the join. Only its body starts now.
def Atom.ready(a: Fl.Atom, missing: Set.Keys()) -> Bool:
  match a:
    case Fl.Atom.imm{_}:
      True{}
    case Fl.Atom.loc{+i}:
      Nt.Nat.fits(i) && Bool.not(Set.Keys.has(missing, U32.from_nat(i)))

def Atoms.ready(xs: List<&2, Fl.Atom>, +missing: Set.Keys()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{a, rest}:
      Atom.ready(a, missing) && Atoms.ready(rest, missing)

# The saved operands become levels 1 and up in the next frame. Carry
# unresolved arguments from earlier calls through a chain of pushes.
def Saved.next(ok: Bool, i: U32, holes: Set.Keys()) -> Set.Keys():
  match ok:
    case True{}:
      holes
    case False{}:
      Set.Keys.add(holes, i)

def Saved.holes(xs: List<&2, Fl.Atom>, +missing: Set.Keys(), +i: U32, holes: Set.Keys()) -> Set.Keys():
  match xs:
    case Nil{}:
      holes
    case Con{a, rest}:
      Saved.holes(rest, missing, U32.inc(i), Saved.next(Atom.ready(a, missing), i, holes))

def Frame.first() -> Set.Keys():
  Set.Keys.add(Set.Keys.empty(), 0)

def Right.ready(c: Fl.Code, +missing: Set.Keys()) -> Bool:
  match c:
    case Fl.Code.jump{_, args}:
      Atoms.ready(args, missing)
    case Fl.Code.eval{x}:
      Atom.ready(x, missing)
    case Fl.Code.app{_, f, a}:
      Atom.ready(f, missing) && Atom.ready(a, missing)
    case Fl.Code.apply{_, f, args}:
      Atom.ready(f, missing) && Atom.ready(args, missing)
    case Fl.Code.op{o, rest}:
      Atoms.ready(Sl.Op.atoms(o), missing) && Right.ready(rest, missing)
    case _:
      False{}

def Frame.route(c: Fl.Code, +missing: Set.Keys()) -> Route:
  match c:
    case Fl.Code.push{g, saved, right}:
      Route.when(Right.ready(right, missing), Route.call{g, saved})
    case Fl.Code.op{o, rest}:
      Route.when(Atoms.ready(Sl.Op.atoms(o), missing), Frame.route(rest, missing))
    case Fl.Code.num{_, a, h, m}:
      Route.when(Atom.ready(a, missing), Route.both(Frame.route(h, missing), Frame.route(m, missing)))
    case Fl.Code.test{_, a, b, h, m}:
      Route.when(Atom.ready(a, missing) && Atom.ready(b, missing), Route.both(Frame.route(h, missing), Frame.route(m, missing)))
    case Fl.Code.norm{a, rest}:
      Route.when(Atom.ready(a, missing), Frame.route(rest, missing))
    case Fl.Code.arm{a, _, _, h, o, m}:
      Route.when(Atom.ready(a, missing), Route.both(Frame.route(h, missing), Route.both(Frame.route(o, missing), Frame.route(m, missing))))
    case _:
      Route.stop{}

# Index only frame entries with work. Function numbers are local to a
# home. Retaining the name also checks the side and the home at lookup.
type Entry is Data:
  Entry{name: Nt.Fn, path: Route}

def Entry.add(ok: Bool, f: Nt.Fn, u: Nat, r: Route, t: Bt.BitTree<Entry>) -> Bt.BitTree<Entry>:
  match ok:
    case True{}:
      Bt.BitTree.set32(Entry, t, U32.from_nat(u), Entry{f, r})
    case False{}:
      t

def Frames.index(bs: List<&2, Fl.Block>, t: Bt.BitTree<Entry>) -> Bt.BitTree<Entry>:
  match bs:
    case Nil{}:
      t
    case Con{Fl.Block{+f, Fl.Way.frame{}, _, c}, rest}:
      +u = Sl.Fn.num(f)
      +r = Frame.route(c, Frame.first())
      Frames.index(rest, Entry.add(Nt.Nat.fits(u) && Route.possible(r), f, u, r, t))
    case Con{_, rest}:
      Frames.index(rest, t)

def Entry.path(f: Nt.Fn, e: Maybe<&2, Entry>) -> Route:
  match e:
    case Some{Entry{g, r}}:
      Route.when(Nt.Fn.is_eq(f, g), r)
    case None{}:
      Route.stop{}

def Frames.at(t: Bt.BitTree<Entry>, +f: Nt.Fn) -> Route:
  Entry.path(f, Bt.BitTree.get32(Entry, t, U32.from_nat(Sl.Fn.num(f))))
