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

# Quiet frames
# ------------
#
# Somebody may enter the block of a fork with a hole in the place of the value that its frame waits for. So a frame is a fork only when no branch of its
# block uses this value before its call beside, or before its end. One walk of the code, as Code.scan of ../Native/calls.bend

type Way is Data:
  # there and calls are those of Nc.Reads, so both together say that the code is a call beside. ok: on every branch no hole is used before the call beside
  # or the end of the block. The end may give a hole back, evaluate it or give it to a function, but not call it
  Way{there: Bool, calls: Bool, ok: Bool}

def Way.hide(there: Bool, w: Way) -> Way:
  match w:
    case Way{t, c, ok}:
      Way{there && t, c, ok}

def Way.op(there: Bool, hs: Maybe<&2, Nc.Holes()>, more: Nc.Holes() -> Way) -> Way:
  match hs:
    case Some{h}:
      Way.hide(there, more(h))
    case None{}:
      Way{False{}, True{}, False{}}

def Way.use(there: Bool, w: Way) -> Way:
  match there:
    case True{}:
      w
    case False{}:
      Way{False{}, True{}, False{}}

# the push of a frame with values that are there or not, before the code of w: when this code is a call beside, all is well from here on
def Way.push(there: Bool, w: Way) -> Way:
  match w:
    case Way{True{}, True{}, _}:
      Way{there, True{}, True{}}
    case Way{t, _, ok}:
      Way{t && there, True{}, ok}

def Way.both(a: Way, b: Way) -> Way:
  match a b:
    case Way{t, c, ok} Way{t2, c2, ok2}:
      Way{t && t2, Bool.or(c, c2), ok && ok2}

def Code.way(c: Fl.Code, +n: Nat, +hs: Nc.Holes()) -> Way:
  match c:
    case Fl.Code.op{+o, d}:
      Way.op(Nc.Op.is_there(o, hs), Nc.Op.holes(o, n, hs), h => Code.way(d, 1n+n, h))
    case Fl.Code.push{_, as, d}:
      Way.push(Nc.Atoms.are_there(as, hs), Code.way(d, n, hs))
    case Fl.Code.open{a, d}:
      Way.use(Nc.Atom.is_there(a, hs), Code.way(d, 2n+n, hs))
    case Fl.Code.split{_, a, d}:
      Way.use(Nc.Atom.is_there(a, hs), Code.way(d, 2n+n, hs))
    case Fl.Code.unpair{a, d}:
      Way.use(Nc.Atom.is_there(a, hs), Code.way(d, 3n+n, hs))
    case Fl.Code.pair{_, a, d}:
      Way.use(Nc.Atom.is_there(a, hs), Code.way(d, 2n+n, hs))
    case Fl.Code.data{a, d}:
      Way.use(Nc.Atom.is_there(a, hs), Code.way(d, n, hs))
    case Fl.Code.rfl{a, d}:
      Way.use(Nc.Atom.is_there(a, hs), Code.way(d, n, hs))
    case Fl.Code.mat{a, _, h, m}:
      Way.use(Nc.Atom.is_there(a, hs), Way.both(Code.way(h, n, hs), Code.way(m, n, hs)))
    case Fl.Code.norm{a, d}:
      Way.use(Nc.Atom.is_there(a, hs), Code.way(d, 1n+n, hs))
    case Fl.Code.arm{a, _, k, h, o, m}:
      Way.use(Nc.Atom.is_there(a, hs), Way.both(Code.way(h, Nat.add(k, n), hs), Way.both(Code.way(o, n, hs), Code.way(m, n, hs))))
    case Fl.Code.more{a, h, m}:
      Way.use(Nc.Atom.is_there(a, hs), Way.both(Code.way(h, n, hs), Code.way(m, n, hs)))
    case Fl.Code.num{_, a, h, m}:
      Way.use(Nc.Atom.is_there(a, hs), Way.both(Code.way(h, n, hs), Code.way(m, n, hs)))
    case Fl.Code.test{_, a, b, h, m}:
      Way.use(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs), Way.both(Code.way(h, n, hs), Code.way(m, n, hs)))
    case Fl.Code.len{a, h, m}:
      Way.use(Nc.Atom.is_there(a, hs), Way.both(Code.way(h, 1n+n, hs), Code.way(m, n, hs)))
    case Fl.Code.at{a, k, i, h, m}:
      Way.use(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs), Way.both(Code.way(h, 1n+n, hs), Code.way(m, n, hs)))
    case Fl.Code.put{a, k, i, x, h, m}:
      Way.use(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs) && Nc.Atom.is_there(x, hs), Way.both(Code.way(h, 1n+n, hs), Code.way(m, n, hs)))
    case Fl.Code.ret{a}:
      Way{Nc.Atom.is_there(a, hs), False{}, True{}}
    case Fl.Code.eval{a}:
      Way{Nc.Atom.is_there(a, hs), True{}, True{}}
    case Fl.Code.app{_, +f, x}:
      Way{Nc.Atom.is_there(f, hs) && Nc.Atom.is_there(x, hs), True{}, Nc.Atom.is_there(f, hs)}
    case Fl.Code.apply{_, f, p}:
      +t = Nc.Atom.is_there(f, hs) && Nc.Atom.is_there(p, hs)
      Way{t, True{}, t}
    case Fl.Code.jump{_, as}:
      Way{Nc.Atoms.are_there(as, hs), True{}, True{}}
    case Fl.Code.min{a, b}:
      +t = Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs)
      Way{t, False{}, t}
    case Fl.Code.stuck{}:
      Way{True{}, False{}, True{}}

def Way.is_ok(w: Way) -> Bool:
  match w:
    case Way{_, _, ok}:
      ok

# whether a helper may enter the block b with a hole in the place of the value that its frame waits for
def Block.is_quiet(b: Fl.Block) -> Bool:
  match b:
    case Fl.Block{_, _, n, c}:
      Way.is_ok(Code.way(c, n, [0n]))

def Frames.add(ok: Bool, u: Nat, b: Fl.Block, ws: List<&2, Nc.Rejoin>, t: Bt.BitTree<Entry>) -> Bt.BitTree<Entry>:
  match ok ws:
    case True{} Con{w, rest}:
      Bt.BitTree.set32(Entry, t, U32.from_nat(u), Entry{b, Con{w, rest}})
    case _ _:
      t

# how often the code pushes a frame of g, on all its ways
def Code.pushes(c: Fl.Code, +g: Nt.Fn) -> Nat:
  match c:
    case Fl.Code.push{f, _, d}:
      Nat.add(Bool.pick(Nat, Nt.Fn.is_eq(f, g), 1n, 0n), Code.pushes(d, g))
    case Fl.Code.open{_, d}:
      Code.pushes(d, g)
    case Fl.Code.split{_, _, d}:
      Code.pushes(d, g)
    case Fl.Code.unpair{_, d}:
      Code.pushes(d, g)
    case Fl.Code.pair{_, _, d}:
      Code.pushes(d, g)
    case Fl.Code.data{_, d}:
      Code.pushes(d, g)
    case Fl.Code.rfl{_, d}:
      Code.pushes(d, g)
    case Fl.Code.norm{_, d}:
      Code.pushes(d, g)
    case Fl.Code.op{_, d}:
      Code.pushes(d, g)
    case Fl.Code.mat{_, _, h, m}:
      Nat.add(Code.pushes(h, g), Code.pushes(m, g))
    case Fl.Code.more{_, h, m}:
      Nat.add(Code.pushes(h, g), Code.pushes(m, g))
    case Fl.Code.num{_, _, h, m}:
      Nat.add(Code.pushes(h, g), Code.pushes(m, g))
    case Fl.Code.test{_, _, _, h, m}:
      Nat.add(Code.pushes(h, g), Code.pushes(m, g))
    case Fl.Code.len{_, h, m}:
      Nat.add(Code.pushes(h, g), Code.pushes(m, g))
    case Fl.Code.at{_, _, _, h, m}:
      Nat.add(Code.pushes(h, g), Code.pushes(m, g))
    case Fl.Code.put{_, _, _, _, h, m}:
      Nat.add(Code.pushes(h, g), Code.pushes(m, g))
    case Fl.Code.arm{_, _, _, h, o, m}:
      Nat.add(Code.pushes(h, g), Nat.add(Code.pushes(o, g), Code.pushes(m, g)))
    case Fl.Code.ret{_}:
      0n
    case Fl.Code.eval{_}:
      0n
    case Fl.Code.app{_, _, _}:
      0n
    case Fl.Code.apply{_, _, _}:
      0n
    case Fl.Code.jump{_, _}:
      0n
    case Fl.Code.min{_, _}:
      0n
    case Fl.Code.stuck{}:
      0n

def Rejoins.count(ws: List<&2, Nc.Rejoin>, +g: Nt.Fn) -> Nat:
  match ws:
    case Nil{}:
      0n
    case Con{Nc.Rejoin{f, _}, rest}:
      Nat.add(Bool.pick(Nat, Nt.Fn.is_eq(f, g), 1n, 0n), Rejoins.count(rest, g))

def Rejoins.when(b: Bool, w: Nc.Rejoin, ws: List<&2, Nc.Rejoin>) -> List<&2, Nc.Rejoin>:
  match b:
    case True{}:
      Con{w, ws}
    case False{}:
      ws

# those of ws whose frame waits for a call beside wherever the code c pushes it. A frame says only the name of its
# function, so one that also waits for another call would not be known from the others
def Rejoins.sure(ws: List<&2, Nc.Rejoin>, +all: List<&2, Nc.Rejoin>, +c: Fl.Code) -> List<&2, Nc.Rejoin>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{Nc.Rejoin{+g, hs}, rest}:
      Rejoins.when(Nat.is_eq(Code.pushes(c, g), Rejoins.count(all, g)), Nc.Rejoin{g, hs}, Rejoins.sure(rest, all, c))

def Block.sure(b: Fl.Block, +ws: List<&2, Nc.Rejoin>) -> List<&2, Nc.Rejoin>:
  match b:
    case Fl.Block{_, _, _, c}:
      Rejoins.sure(ws, ws, c)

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
          Frames.index(rest, Frames.add(Nt.Nat.fits(u) && Block.is_quiet(b), u, b, Block.sure(b, Nc.Block.waits(b, [0n])), t))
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

# A push is identified by its arm and its distance from entry. Two arms
# can push the same frame. Its function name alone would confuse them.
type Arm is Data:
  Arm.none{}
  Arm.push{steps: Nat, next: Nc.Rejoin, offsets: List<&2, U32>}
  Arm.branch{steps: Nat, yes: Arm, no: Arm}

# Keep a reference to a candidate's suffix until the enclosing pushes
# have been visited. Only disjoint winning suffixes need input masks.
type Candidate is Data:
  Candidate.none{}
  Candidate.push{steps: Nat, next: Nc.Rejoin, path: List<&2, Use>, body: Fl.Code}
  Candidate.branch{steps: Nat, yes: Candidate, no: Candidate}

def Candidate.arms(c: Candidate, +width: Nat) -> Arm:
  match c:
    case Candidate.none{}:
      Arm.none{}
    case Candidate.push{k, w, path, body}:
      Arm.push{k, w, Inputs.plan(width, path, body)}
    case Candidate.branch{k, h, m}:
      Arm.branch{k, Candidate.arms(h, width), Candidate.arms(m, width)}

def Candidate.or(k: Nat, a: Candidate, b: Candidate) -> Candidate:
  match a b:
    case Candidate.none{} Candidate.none{}:
      Candidate.none{}
    case +h +m:
      Candidate.branch{k, h, m}

# The same tests as Block.waits, retaining which branch each rejoin
# belongs to. The first enclosing B absorbs the offers inside its body.
type Scan is Data:
  Scan{reads: Nc.Reads, sites: Candidate}

def Scan.or(k: Nat, a: Scan, b: Scan) -> Scan:
  match a b:
    case Scan{Nc.Reads{t, c, _}, h} Scan{s, m}:
      Scan{Nc.Reads.join(t, c, s), Candidate.or(k, h, m)}

def Scan.stop() -> Scan:
  Scan{Nc.Reads{False{}, True{}, Nil{}}, Candidate.none{}}

def Scan.hide(t: Bool, a: Scan) -> Scan:
  match a:
    case Scan{s, sites}:
      Scan{Nc.Reads.hide(t, s), sites}

def Scan.op(there: Bool, after: Maybe<&2, Nc.Holes()>, more: Nc.Holes() -> Scan) -> Scan:
  match after:
    case None{}:
      Scan.stop()
    case Some{hs}:
      Scan.hide(there, more(hs))

def Scan.use(there: Bool, more: Unit -> Scan) -> Scan:
  match there:
    case True{}:
      more(Unit{})
    case False{}:
      Scan.stop()

def Candidate.at(ready: Bool, k: Nat, s: Nc.Reads, path: List<&2, Use>, body: Fl.Code, inside: Candidate) -> Candidate:
  match ready s:
    case True{} Nc.Reads{_, _, Con{w, _}}:
      Candidate.push{k, w, path, body}
    case _ _:
      inside

def Scan.push(g: Nt.Fn, as: List<&2, Fl.Atom>, hs: Nc.Holes(), k: Nat, path: List<&2, Use>, d: Fl.Code, a: Scan) -> Scan:
  match a:
    case Scan{+s, inside}:
      +t = Nc.Reads.push(g, as, hs, s, Nil{})
      Scan{t, Candidate.at(Nc.Reads.is_beside(s), k, t, path, d, inside)}

def Use.push(xs: List<&2, Fl.Atom>, path: List<&2, Use>) -> List<&2, Use>:
  Con{Use.read{xs}, path}

def Scan.code(c: Fl.Code, +n: Nat, +hs: Nc.Holes(), +k: Nat, +path: List<&2, Use>) -> Scan:
  match c:
    case Fl.Code.op{+o, d}:
      Scan.op(Nc.Op.is_there(o, hs), Nc.Op.holes(o, n, hs), h => Scan.code(d, 1n+n, h, 1n+k, Con{Use.op(o, n), path}))
    case Fl.Code.push{g, as, +d}:
      Scan.push(g, as, hs, k, path, d, Scan.code(d, n, hs, 1n+k, path))
    case Fl.Code.open{+a, d}:
      Scan.use(Nc.Atom.is_there(a, hs), u => Scan.code(d, 2n+n, hs, 1n+k, Use.push([a], path)))
    case Fl.Code.split{_, +a, d}:
      Scan.use(Nc.Atom.is_there(a, hs), u => Scan.code(d, 2n+n, hs, 1n+k, Use.push([a], path)))
    case Fl.Code.unpair{+a, d}:
      Scan.use(Nc.Atom.is_there(a, hs), u => Scan.code(d, 3n+n, hs, 1n+k, Use.push([a], path)))
    case Fl.Code.pair{_, +a, d}:
      Scan.use(Nc.Atom.is_there(a, hs), u => Scan.code(d, 2n+n, hs, 1n+k, Use.push([a], path)))
    case Fl.Code.data{+a, d}:
      Scan.use(Nc.Atom.is_there(a, hs), u => Scan.code(d, n, hs, 1n+k, Use.push([a], path)))
    case Fl.Code.rfl{+a, d}:
      Scan.use(Nc.Atom.is_there(a, hs), u => Scan.code(d, n, hs, 1n+k, Use.push([a], path)))
    case Fl.Code.norm{+a, d}:
      Scan.use(Nc.Atom.is_there(a, hs), u => Scan.code(d, 1n+n, hs, 1n+k, Use.push([a], path)))
    case Fl.Code.mat{+a, _, h, z}:
      +p = Use.push([a], path)
      Scan.use(Nc.Atom.is_there(a, hs), u =>
        Scan.or(k, Scan.code(h, n, hs, 1n+k, p), Scan.code(z, n, hs, 1n+k, p)))
    case Fl.Code.arm{+a, _, r, h, o, z}:
      +p = Use.push([a], path)
      Scan.use(Nc.Atom.is_there(a, hs), u =>
        Scan.or(k, Scan.code(h, Nat.add(r, n), hs, 1n+k, p), Scan.or(k, Scan.code(o, n, hs, 1n+k, p), Scan.code(z, n, hs, 1n+k, p))))
    case Fl.Code.more{+a, h, z}:
      +p = Use.push([a], path)
      Scan.use(Nc.Atom.is_there(a, hs), u =>
        Scan.or(k, Scan.code(h, n, hs, 1n+k, p), Scan.code(z, n, hs, 1n+k, p)))
    case Fl.Code.num{_, +a, h, z}:
      +p = Use.push([a], path)
      Scan.use(Nc.Atom.is_there(a, hs), u =>
        Scan.or(k, Scan.code(h, n, hs, 1n+k, p), Scan.code(z, n, hs, 1n+k, p)))
    case Fl.Code.test{_, +a, +b, h, z}:
      +p = Use.push([a, b], path)
      Scan.use(Nc.Atoms.are_there([a, b], hs), u =>
        Scan.or(k, Scan.code(h, n, hs, 1n+k, p), Scan.code(z, n, hs, 1n+k, p)))
    case Fl.Code.len{+a, h, z}:
      +p = Use.push([a], path)
      Scan.use(Nc.Atom.is_there(a, hs), u =>
        Scan.or(k, Scan.code(h, 1n+n, hs, 1n+k, p), Scan.code(z, n, hs, 1n+k, p)))
    case Fl.Code.at{+a, +m, +i, h, z}:
      +p = Use.push([a, m, i], path)
      Scan.use(Nc.Atoms.are_there([a, m, i], hs), u =>
        Scan.or(k, Scan.code(h, 1n+n, hs, 1n+k, p), Scan.code(z, n, hs, 1n+k, p)))
    case Fl.Code.put{+a, +m, +i, +x, h, z}:
      +p = Use.push([a, m, i, x], path)
      Scan.use(Nc.Atoms.are_there([a, m, i, x], hs), u =>
        Scan.or(k, Scan.code(h, 1n+n, hs, 1n+k, p), Scan.code(z, n, hs, 1n+k, p)))
    case d:
      Scan{Nc.Code.scan(d, n, hs, Nil{}), Candidate.none{}}

def Scan.arms(s: Scan, width: Nat) -> Arm:
  match s:
    case Scan{_, sites}:
      Candidate.arms(sites, width)

def Frames.arms(entry: Maybe<&2, Entry>, hs: Nc.Holes()) -> Arm:
  match entry:
    case Some{Entry{Fl.Block{_, _, +n, d}, _}}:
      Scan.arms(Scan.code(d, n, hs, 0n, Nil{}), n)
    case None{}:
      Arm.none{}
