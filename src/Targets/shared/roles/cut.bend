import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Native/calls.bend as Nc
import ../../../Compiler/Flow/impl.bend as Fl
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Compiler/shared.bend as Cfg

# Cut
# ===
#
# The code of a frame F takes the value of the call A, pushes the frame G and goes on with the
# call B. A role gets one more block for F, in a home of its own. For a helper it is F without the
# push of G, as a function: its argument is the value of A, which B does not use, and it gives the
# value of B. For a main it is F with another call in place of B, which gives the value that a
# helper found.

type End is Data:
  # the hook gives the value of B
  End.value{}
  End.call{}

# The hook is a function that each role has in place of the block with this name. In Flow the block is
# stuck: so a run is right up to it, and what comes after it is said of the role
def Home.hook() -> Nt.Home:
  Nt.Home.def{Nt.Side.value{}, Nil{}}

def Hook.fn() -> Nt.Fn:
  Nt.Home.fn(Home.hook(), 0n)

def End.code(e: End, g: Nt.Fn, as: List<&2, Fl.Atom>, d: Fl.Code) -> Fl.Code:
  match e:
    case End.value{}:
      Fl.Code.push{g, as, Fl.Code.app{False{}, Fl.Atom.imm{Fl.Val.fun{Hook.fn(), Fl.Val.nil{}}}, Fl.Atom.imm{Fl.Val.opq{}}}}
    case End.call{}:
      d

def End.way(e: End) -> Fl.Way:
  match e:
    case End.value{}:
      Fl.Way.frame{}
    case End.call{}:
      Fl.Way.fun{False{}}

# the code is a B, and no frame in it waits for one. So with more holes too, no later push of F
# is the one whose call is offered
def Reads.is_last(s: Nc.Reads) -> Bool:
  match s:
    case Nc.Reads{True{}, True{}, Nil{}}:
      True{}
    case _:
      False{}

def Code.when(ok: Bool, c: Fl.Code) -> Maybe<&2, Fl.Code>:
  match ok:
    case True{}:
      Some{c}
    case False{}:
      None{}

def Code.bind(hs: Maybe<&2, Nc.Holes()>, more: Nc.Holes() -> Maybe<&2, Fl.Code>, f: Fl.Code -> Fl.Code) -> Maybe<&2, Fl.Code>:
  Maybe.map(&2, Fl.Code, Fl.Code, f, Maybe.bind(&2, Nc.Holes(), Fl.Code, hs, more))

def Code.use(a: Fl.Atom, +hs: Nc.Holes(), more: Nc.Holes() -> Maybe<&2, Fl.Code>, f: Fl.Code -> Fl.Code) -> Maybe<&2, Fl.Code>:
  Code.bind(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), more, f)

# the code c of a block with n values so far and the holes hs, when it has no branch before its
# first push and a B after it
def Code.cut(c: Fl.Code, +n: Nat, +hs: Nc.Holes(), +e: End) -> Maybe<&2, Fl.Code>:
  match c:
    case Fl.Code.push{g, as, +d}:
      Code.when(Reads.is_last(Nc.Code.scan(d, n, hs, Nil{})), End.code(e, g, as, d))
    case Fl.Code.op{+o, d}:
      Code.bind(Nc.Op.holes(o, n, hs), h => Code.cut(d, 1n+n, h, e), r => Fl.Code.op{o, r})
    case Fl.Code.open{+a, d}:
      Code.use(a, hs, h => Code.cut(d, 2n+n, h, e), r => Fl.Code.open{a, r})
    case Fl.Code.split{q, +a, d}:
      Code.use(a, hs, h => Code.cut(d, 2n+n, h, e), r => Fl.Code.split{q, a, r})
    case Fl.Code.unpair{+a, d}:
      Code.use(a, hs, h => Code.cut(d, 3n+n, h, e), r => Fl.Code.unpair{a, r})
    case Fl.Code.pair{q, +a, d}:
      Code.use(a, hs, h => Code.cut(d, 2n+n, h, e), r => Fl.Code.pair{q, a, r})
    case Fl.Code.data{+a, d}:
      Code.use(a, hs, h => Code.cut(d, n, h, e), r => Fl.Code.data{a, r})
    case Fl.Code.rfl{+a, d}:
      Code.use(a, hs, h => Code.cut(d, n, h, e), r => Fl.Code.rfl{a, r})
    case Fl.Code.norm{+a, d}:
      Code.use(a, hs, h => Code.cut(d, 1n+n, h, e), r => Fl.Code.norm{a, r})
    case _:
      None{}

# Which frames can wait for a call that is offered
# ------------------------------------------------

# the levels from m down to 1 that the call beside needs, a bit for each: without one of them
# there is no such call
def Mask.of(m: Nat, +c: Fl.Code, +n: Nat, +e: End) -> U32:
  match m:
    case 0n:
      0
    case 1n+(+i):
      +more = Mask.of(i, c, n, e)
      Bool.pick(U32, Maybe.is_some(&2, Fl.Code, Code.cut(c, n, [1n+i, 0n], e)), more, U32.or(more, U32.shln(1, 1n+i)))

# a block that comes from the frame function f, which has n values
type Cut is Data:
  Cut{f: Nt.Fn, n: Nat, mask: U32, b: Fl.Block}

# only a main says which values go over
def End.mask(e: End, c: Fl.Code, +n: Nat) -> U32:
  match e:
    case End.value{}:
      Mask.of(Nat.sub(n, 1n), c, n, End.value{})
    case End.call{}:
      0

# the block with the name g for the code c of the frame function f
def Cut.when(cut: Maybe<&2, Fl.Code>, f: Nt.Fn, +n: Nat, c: Fl.Code, g: Nt.Fn, +e: End) -> Maybe<&2, Cut>:
  match cut:
    case Some{d}:
      Some{Cut{f, n, End.mask(e, c, n), Fl.Block{g, End.way(e), n, d}}}
    case None{}:
      None{}

def Cut.of(few: Bool, f: Nt.Fn, +n: Nat, +c: Fl.Code, g: Nt.Fn, +e: End) -> Maybe<&2, Cut>:
  match few:
    case True{}:
      Cut.when(Code.cut(c, n, [0n], e), f, n, c, g, e)
    case False{}:
      None{}

# a frame has at most 30 values besides the one that it waits for: the mask has 32 bits
def Block.cut(b: Fl.Block, g: Nt.Fn, +e: End) -> Maybe<&2, Cut>:
  match b:
    case Fl.Block{f, Fl.Way.frame{}, +n, c}:
      Cut.of(Nat.is_le(n, 31n), f, n, c, g, e)
    case _:
      None{}

# the home of these blocks
def Home.cuts() -> Nt.Home:
  Nt.Home.def{Nt.Side.call{}, Nil{}}

# no def has the name of the home of the cuts, or that of the hook. These two differ in their sides
def Parts.are_apart(+ps: List<&2, Fs.Part>) -> Bool:
  Bool.not(Fs.Parts.has(ps, Home.cuts())) && Bool.not(Fs.Parts.has(ps, Home.hook()))

def Cuts.add(c: Maybe<&2, Cut>, +u: Nat, more: Nat -> List<&2, Cut>) -> List<&2, Cut>:
  match c:
    case Some{x}:
      Con{x, more(1n+u)}
    case None{}:
      more(u)

# those of the blocks bs, with the names from the number u on
def Blocks.cuts(bs: List<&2, Fl.Block>, +u: Nat, +e: End) -> List<&2, Cut>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      Cuts.add(Block.cut(b, Nt.Home.fn(Home.cuts(), u), e), u, v => Blocks.cuts(rest, v, e))

def Cuts.blocks(cs: List<&2, Cut>) -> List<&2, Fl.Block>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{Cut{_, _, _, b}, rest}:
      Con{b, Cuts.blocks(rest)}

# those of all homes
def Parts.cuts(ps: List<&2, Fs.Part>, +u: Nat, +e: End) -> List<&2, Cut>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Fs.Part{_, bs}, rest}:
      +cs = Blocks.cuts(bs, u, e)
      List.append(&2, Cut, cs, Parts.cuts(rest, Nat.add(List.length(&2, Cut, cs), u), e))

# Functions
# ---------

def Parts.funs(~limits: Cfg.Limits, ps: List<&2, Fs.Part>) -> List<&2, Nt.Part>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Fs.Part{h, bs}, rest}:
      Con{Nt.Part{h, Sl.Home.funs(~limits, bs)}, Parts.funs(~limits, rest)}

# the homes of a role: those of the program, the one of the cuts, and the hook f. The blocks of a cut call nothing of
# their own home, so there is nothing to join
def Homes.role(hs: List<&2, Nt.Part>, bs: List<&2, Fl.Block>, f: Nt.Fun) -> List<&2, Nt.Part>:
  List.append(&2, Nt.Part, hs, [Nt.Part{Home.cuts(), Sl.Blocks.sel(bs)}, Nt.Part{Home.hook(), [f]}])
