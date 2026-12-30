import Base
import ../../Shared/bittree.bend as Bt
import ../../Shared/set.bend as Set
import ../Native/impl.bend as Nt
import ../Native/calls.bend as Nc
import ../Flow/impl.bend as Fl
import ./impl.bend as Sl

# A table belongs to one home. The name check also excludes a reference
# into another home with the same local function number.
type Entry is Data:
  Entry{body: Fl.Block, first: List<&2, Nc.Rejoin>}

def Frames.add(ok: Bool, u: Nat, b: Fl.Block, ws: List<&2, Nc.Rejoin>, t: Bt.BitTree<Entry>) -> Bt.BitTree<Entry>:
  match ok ws:
    case True{} Con{w, rest}:
      Bt.BitTree.set32(Entry, t, U32.from_nat(u), Entry{b, Con{w, rest}})
    case _ _:
      t

# An initial offer knows every saved value. A later one can only lose
# values, so it cannot make an ineligible first frame eligible.
def Frames.index(bs: List<&2, Fl.Block>, t: Bt.BitTree<Entry>) -> Bt.BitTree<Entry>:
  match bs:
    case Nil{}:
      t
    case Con{+b, rest}:
      match b:
        case Fl.Block{f, Fl.Way.frame{}, _, _}:
          +u = Sl.Fn.num(f)
          Frames.index(rest, Frames.add(Nt.Nat.fits(u), u, b, Nc.Block.waits(b, [0n]), t))
        case _:
          Frames.index(rest, t)

def Entry.at(f: Nt.Fn, e: Maybe<&2, Entry>) -> Maybe<&2, Entry>:
  match e:
    case Some{Entry{Fl.Block{+g, w, n, c}, ws}}:
      Bool.pick(Maybe<&2, Entry>, Nt.Fn.is_eq(f, g), Some{Entry{Fl.Block{g, w, n, c}, ws}}, None{})
    case None{}:
      None{}

def Frames.at(t: Bt.BitTree<Entry>, +f: Nt.Fn) -> Maybe<&2, Entry>:
  Entry.at(f, Bt.BitTree.get32(Entry, t, U32.from_nat(Sl.Fn.num(f))))

def Entry.first(entry: Maybe<&2, Entry>) -> List<&2, Nc.Rejoin>:
  match entry:
    case Some{Entry{_, ws}}:
      ws
    case None{}:
      Nil{}

def Frames.first(t: Bt.BitTree<Entry>, f: Nt.Fn) -> List<&2, Nc.Rejoin>:
  Entry.first(Frames.at(t, f))

def Entry.next(entry: Maybe<&2, Entry>, hs: Nc.Holes()) -> List<&2, Nc.Rejoin>:
  match entry:
    case Some{Entry{b, _}}:
      Nc.Block.waits(b, hs)
    case None{}:
      Nil{}

# Specialize the next push with the holes of this occurrence, not just
# hole zero. This is a compiler operation, as is Frames.first.
def Frames.next(t: Bt.BitTree<Entry>, w: Nc.Rejoin) -> List<&2, Nc.Rejoin>:
  match w:
    case Nc.Rejoin{g, hs}:
      Entry.next(Frames.at(t, g), hs)

# The call after the push must be runnable on all its arms. Account for
# each operand once, including values saved by pushes inside that call.
def Inputs.one(a: Fl.Atom, s: Set.Keys()) -> Set.Keys():
  match a:
    case Fl.Atom.imm{_}:
      s
    case Fl.Atom.loc{i}:
      Set.Keys.add(s, U32.from_nat(i))

def Inputs.many(xs: List<&2, Fl.Atom>, s: Set.Keys()) -> Set.Keys():
  match xs:
    case Nil{}:
      s
    case Con{a, rest}:
      Inputs.many(rest, Inputs.one(a, s))

def Inputs.body(c: Fl.Code, s: Set.Keys()) -> Set.Keys():
  match c:
    case Fl.Code.op{o, d}:
      Inputs.body(d, Inputs.many(Sl.Op.atoms(o), s))
    case Fl.Code.push{_, as, d}:
      Inputs.body(d, Inputs.many(as, s))
    case Fl.Code.open{a, d}:
      Inputs.body(d, Inputs.one(a, s))
    case Fl.Code.split{_, a, d}:
      Inputs.body(d, Inputs.one(a, s))
    case Fl.Code.unpair{a, d}:
      Inputs.body(d, Inputs.one(a, s))
    case Fl.Code.pair{_, a, d}:
      Inputs.body(d, Inputs.one(a, s))
    case Fl.Code.data{a, d}:
      Inputs.body(d, Inputs.one(a, s))
    case Fl.Code.rfl{a, d}:
      Inputs.body(d, Inputs.one(a, s))
    case Fl.Code.norm{a, d}:
      Inputs.body(d, Inputs.one(a, s))
    case Fl.Code.arm{a, _, _, h, o, m}:
      Inputs.body(h, Inputs.body(o, Inputs.body(m, Inputs.one(a, s))))
    case Fl.Code.mat{a, _, h, m}:
      Inputs.body(h, Inputs.body(m, Inputs.one(a, s)))
    case Fl.Code.more{a, h, m}:
      Inputs.body(h, Inputs.body(m, Inputs.one(a, s)))
    case Fl.Code.num{_, a, h, m}:
      Inputs.body(h, Inputs.body(m, Inputs.one(a, s)))
    case Fl.Code.len{a, h, m}:
      Inputs.body(h, Inputs.body(m, Inputs.one(a, s)))
    case Fl.Code.test{_, a, b, h, m}:
      Inputs.body(h, Inputs.body(m, Inputs.many([a, b], s)))
    case Fl.Code.at{a, n, i, h, m}:
      Inputs.body(h, Inputs.body(m, Inputs.many([a, n, i], s)))
    case Fl.Code.put{a, n, i, x, h, m}:
      Inputs.body(h, Inputs.body(m, Inputs.many([a, n, i, x], s)))
    case Fl.Code.ret{a}:
      Inputs.one(a, s)
    case Fl.Code.eval{a}:
      Inputs.one(a, s)
    case Fl.Code.app{_, f, x}:
      Inputs.many([f, x], s)
    case Fl.Code.apply{_, f, p}:
      Inputs.many([f, p], s)
    case Fl.Code.jump{_, as}:
      Inputs.many(as, s)
    case Fl.Code.min{a, b}:
      Inputs.many([a, b], s)
    case Fl.Code.stuck{}:
      s

# The prefix to the selected push is a path. A branch shares its prefix
# with its siblings. A save on that path is rebuilt by the caller. A cell
# may hold holes unless its result is itself read.
type Use is Data:
  Use.read{xs: List<&2, Fl.Atom>}
  Use.cell{level: U32, xs: List<&2, Fl.Atom>}

def Use.op(+o: Fl.Op, n: Nat) -> Use:
  Bool.pick(Use, Nc.Op.is_cell(o), Use.cell{U32.from_nat(n), Sl.Op.atoms(o)}, Use.read{Sl.Op.atoms(o)})

def Inputs.cell(needed: Bool, xs: List<&2, Fl.Atom>, s: Set.Keys()) -> Set.Keys():
  match needed:
    case True{}:
      Inputs.many(xs, s)
    case False{}:
      s

def Inputs.prefix(path: List<&2, Use>, s: Set.Keys()) -> Set.Keys():
  match path:
    case Nil{}:
      s
    case Con{Use.read{xs}, rest}:
      Inputs.prefix(rest, Inputs.many(xs, s))
    case Con{Use.cell{i, xs}, rest}:
      +s = s
      Inputs.prefix(rest, Inputs.cell(Set.Keys.has(s, i), xs, s))

# A frame has a header and a continuation before the saved words. Level
# zero is supplied by the returning call and has no word in the frame.
def Inputs.offsets(n: Nat, +s: Set.Keys(), +acc: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      acc
    case 1n+(+p):
      +i = U32.from_nat(1n+p)
      Inputs.offsets(p, s, Bool.pick(List<&2, U32>, Set.Keys.has(s, i), Con{U32.inc(i), acc}, acc))

def Inputs.plan(n: Nat, path: List<&2, Use>, d: Fl.Code) -> List<&2, U32>:
  Inputs.offsets(Nat.sub(n, 1n), Inputs.prefix(path, Inputs.body(d, Set.Keys.empty())), Nil{})
