import Base
import ../../../Shared/bittree.bend as Bt
import ../../../Shared/ctrl.bend as Ct
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Native/calls.bend as Nc
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Compiler/Runtime/lanes.bend as Rl
import ../../../Compiler/Runtime/program.bend as Rp
import ../../../Compiler/Flow/impl.bend as Fl
import ../../../Compiler/Face/impl.bend as Fc
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Compiler/Select/forks.bend as Fk
import ../../../Compiler/Build/impl.bend as Bd
import ../../shared/walk.bend as Wk
import ../../shared/build.bend as Tb
import ../tuning.bend as Tune
import ../Machine/impl.bend as Ma
import ../Shader/impl.bend as Sh
import ../Machine/group.bend as Gr
import ../Code/impl.bend as Cd
import ../Link/impl.bend as Lk
import ./impl.bend as Bui

# The program of a book for many lanes
# ====================================
#
# UNFINISHED (../Machine/group.bend): ./impl.bend with the flags of forks in the headers of frames, with
# a mark on each jump to a function of a def, and with room for the helpers.

# The first lane starts with the memory of the program for one lane, and has the same numbers
def Layout() -> Rt.Layout:
  Tune.layout()

# Flags
# -----

def Rejoins.has(ws: List<&2, Nc.Rejoin>, +g: Nt.Fn) -> Bool:
  match ws:
    case Nil{}:
      False{}
    case Con{Nc.Rejoin{h, _}, rest}:
      Bool.or(Nt.Fn.is_eq(g, h), Rejoins.has(rest, g))

def Entry.is_some(e: Maybe<&2, Fk.Entry>) -> Bool:
  Maybe.is_some(&2, Fk.Entry, e)

def Flag.of(b: Bool, x: U32) -> U32:
  Bool.pick(U32, b, x, 0)

# whether x is the high half of a header of two words or more
def High.is_frame(+x: U32) -> Bool:
  Bool.and(U32.is_eq(U32.and(x, 8191), 1920), U32.is_lt(8191, x))

def Loud() -> Data:
  Bt.BitTree<Nt.Fn>

def Loud.is(f: Maybe<&2, Nt.Fn>, g: Nt.Fn) -> Bool:
  match f:
    case Some{h}:
      Nt.Fn.is_eq(h, g)
    case None{}:
      False{}

# ws: an even number of words, two for each constant and four for each instruction. So a function that a jump names is never taken with the
# word after it, which can be the low half of a constant
def Words.flags(ws: List<&2, Cd.Word32>, +t: Bt.BitTree<Fk.Entry>, +u: Loud(), +gs: List<&2, Nc.Rejoin>) -> List<&2, Cd.Word32>:
  match ws:
    case Con{Cd.Word32.fn{+g}, Con{Cd.Word32.k{+x}, rest}}:
      Con{Cd.Word32.fn{g}, Con{Cd.Word32.k{Bool.pick(U32, High.is_frame(x), U32.or(x, U32.or(Flag.of(Bool.and(Entry.is_some(Fk.Frames.at(t, g)), Loud.is(Bt.BitTree.get32(Nt.Fn, u, U32.from_nat(Sl.Fn.num(g))), g)), 1), Flag.of(Rejoins.has(gs, g), 2))), x)}, Words.flags(rest, t, u, gs)}}
    case Con{l, Con{h, rest}}:
      Con{l, Con{h, Words.flags(rest, t, u, gs)}}
    case vs:
      vs

# the operation o, or a jump with a mark: the machine does the same, and sees that it goes to a function of a def
def Op.mark(o: Ma.Op, z: Bool) -> Ma.Op:
  match o:
    case Ma.Op.jump{}:
      Bool.pick(Ma.Op, z, Ma.Op.no{Ma.Op.jump{}}, Ma.Op.jump{})
    case Ma.Op.jump_one{}:
      Bool.pick(Ma.Op, z, Ma.Op.no{Ma.Op.jump_one{}}, Ma.Op.jump_one{})
    case Ma.Op.jump_two{}:
      Bool.pick(Ma.Op, z, Ma.Op.no{Ma.Op.jump_two{}}, Ma.Op.jump_two{})
    case p:
      p

def Op.to(o: Ma.Op, d: Cd.Word32, z: Bool) -> Ma.Op:
  match d:
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}}:
      Op.mark(o, z)
    case _:
      o

def Instrs.mark(xs: List<&2, Cd.Instr>) -> List<&2, Cd.Instr>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Cd.Instr{o, x, y, e, +d}, rest}:
      Con{Cd.Instr{Op.to(o, d, True{}), x, y, e, d}, Instrs.mark(rest)}

def Out.mark(o: Cd.Out) -> Cd.Out:
  match o:
    case Cd.Out{n, top, xs}:
      Cd.Out{n, top, Instrs.mark(xs)}

def Fun.body(f: Nt.Fun) -> Cd.Body:
  match f:
    case Nt.Fun{g, +n, c}:
      Cd.Out.body(Out.mark(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}})), g, n)

def Funs.bodies(fs: List<&2, Nt.Fun>) -> List<&2, Cd.Body>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{f, rest}:
      Con{Fun.body(f), Funs.bodies(rest)}

# the words ws of a body: how many values it has, and then its code
def Body.flags(ws: List<&2, Cd.Word32>, +t: Bt.BitTree<Fk.Entry>, +u: Loud(), +gs: List<&2, Nc.Rejoin>) -> List<&2, Cd.Word32>:
  match ws:
    case Con{n, rest}:
      Con{n, Words.flags(rest, t, u, gs)}
    case Nil{}:
      Nil{}

def Bodies.flags(bs: List<&2, Cd.Body>, +t: Bt.BitTree<Fk.Entry>, +u: Loud()) -> List<&2, Cd.Body>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{Cd.Body{+f, top, n, ws}, rest}:
      Con{Cd.Body{f, top, n, Body.flags(ws, t, u, Fk.Frames.first(t, f))}, Bodies.flags(rest, t, u)}

# Frames in time
# --------------
#
# A frame f waits for a value, and the first thing that its block does then may be to push a frame g that does not use this value. Then
# many lanes push g before f, with the same words: the same frames are there when the value comes. So a fork is there, and can be offered,
# as soon as the program is sure to come to it. This holds for each push of f, and for each jump to it with a value that is there already.
# Only blocks of one home do these.
#
# But all these g are on the stack at once then, which takes more memory than one lane needs. So the program has its blocks as they are, and
# more blocks with new names: for such an f the block without its first push, and for each other block p that pushes such an f, or jumps to it, one
# that does it in this way. When there is a checkpoint, the machine goes to the new block of p in place of p (../Machine/group.bend). It never does so
# for f, as the frame below it says whether g is there already.

# what the block of f pushes first: g with the values as, whose level 0 is not among them
type Hoist is Data:
  Hoist{f: Nt.Fn, g: Nt.Fn, as: List<&2, Fl.Atom>}

def Hoists() -> Data:
  Bt.BitTree<Hoist>

def Hoist.at(h: Maybe<&2, Hoist>, f: Nt.Fn) -> Maybe<&2, Hoist>:
  match h:
    case Some{Hoist{+e, g, as}}:
      Bool.pick(Maybe<&2, Hoist>, Nt.Fn.is_eq(e, f), Some{Hoist{e, g, as}}, None{})
    case None{}:
      None{}

# a frame of the runtime or of another home may have the same number, so the name counts too
def Hoists.get(+t: Hoists(), +f: Nt.Fn) -> Maybe<&2, Hoist>:
  Hoist.at(Bt.BitTree.get32(Hoist, t, U32.from_nat(Sl.Fn.num(f))), f)

def Atom.is_early(a: Fl.Atom, n: Nat) -> Bool:
  match a:
    case Fl.Atom.loc{0n}:
      False{}
    case Fl.Atom.loc{1n+p}:
      Nat.is_lt(1n+p, n)
    case Fl.Atom.imm{_}:
      True{}

def Atoms.are_early(as: List<&2, Fl.Atom>, +n: Nat) -> Bool:
  match as:
    case Nil{}:
      True{}
    case Con{a, rest}:
      Bool.and(Atom.is_early(a, n), Atoms.are_early(rest, n))

def Hoists.add(ok: Bool, +u: Nat, h: Hoist, t: Hoists()) -> Hoists():
  match ok:
    case True{}:
      Bt.BitTree.set32(Hoist, t, U32.from_nat(u), h)
    case False{}:
      t

# each block that could do it
def Hoists.all(bs: List<&2, Fl.Block>, t: Hoists()) -> Hoists():
  match bs:
    case Nil{}:
      t
    case Con{Fl.Block{+f, Fl.Way.frame{}, n, Fl.Code.push{g, +as, _}}, rest}:
      +u = Sl.Fn.num(f)
      Hoists.all(rest, Hoists.add(Bool.and(Nt.Nat.fits(u), Atoms.are_early(as, n)), u, Hoist{f, g, as}, t))
    case Con{_, rest}:
      Hoists.all(rest, t)

# those of them that do: only where g is a fork, as else nobody could take anything earlier, and not the ones whose g could do it too, as the block of g is
# another one then
def Hoists.of(bs: List<&2, Fl.Block>, +all: Hoists(), +forks: Bt.BitTree<Fk.Entry>, t: Hoists()) -> Hoists():
  match bs:
    case Nil{}:
      t
    case Con{Fl.Block{+f, Fl.Way.frame{}, n, Fl.Code.push{+g, +as, _}}, rest}:
      +u = Sl.Fn.num(f)
      Hoists.of(rest, all, forks, Hoists.add(Bool.and(Bool.and(Nt.Nat.fits(u), Entry.is_some(Fk.Frames.at(forks, g))), Bool.and(Atoms.are_early(as, n), Maybe.is_none(&2, Hoist, Hoists.get(all, g)))), u, Hoist{f, g, as}, t))
    case Con{_, rest}:
      Hoists.of(rest, all, forks, t)

# the value of the level i of a frame with the values bs, before it waits
def Atom.before(a: Fl.Atom, +bs: List<&2, Fl.Atom>) -> Fl.Atom:
  match a:
    case Fl.Atom.loc{1n+p}:
      Maybe.default(&2, Fl.Atom, List.get(&2, Fl.Atom, bs, p), Fl.Atom.loc{0n})
    case b:
      b

def Atoms.before(as: List<&2, Fl.Atom>, +bs: List<&2, Fl.Atom>) -> List<&2, Fl.Atom>:
  match as:
    case Nil{}:
      Nil{}
    case Con{a, rest}:
      Con{Atom.before(a, bs), Atoms.before(rest, bs)}

# the name of the new block of f. There are new blocks only when a home has fewer than 2^20 blocks, all with numbers below that (Blocks.hoists)
def Fn.early(f: Nt.Fn) -> Nt.Fn:
  match f:
    case Nt.Fn.def{s, k, u}:
      Nt.Fn.def{s, k, Nat.add(U32.to_nat(1048576), u)}
    case Nt.Fn.rt{u}:
      Nt.Fn.rt{u}

def Hoist.push(h: Maybe<&2, Hoist>, f: Nt.Fn, +as: List<&2, Fl.Atom>, c: Fl.Code) -> Fl.Code:
  match h:
    case Some{Hoist{_, g, bs}}:
      Fl.Code.push{g, Atoms.before(bs, as), Fl.Code.push{Fn.early(f), as, c}}
    case None{}:
      Fl.Code.push{f, as, c}

# the value of the level i of a block that is entered with the values bs
def Atom.within(a: Fl.Atom, +bs: List<&2, Fl.Atom>) -> Fl.Atom:
  match a:
    case Fl.Atom.loc{i}:
      Maybe.default(&2, Fl.Atom, List.get(&2, Fl.Atom, bs, i), Fl.Atom.loc{0n})
    case b:
      b

def Atoms.within(as: List<&2, Fl.Atom>, +bs: List<&2, Fl.Atom>) -> List<&2, Fl.Atom>:
  match as:
    case Nil{}:
      Nil{}
    case Con{a, rest}:
      Con{Atom.within(a, bs), Atoms.within(rest, bs)}

def Hoist.jump(h: Maybe<&2, Hoist>, f: Nt.Fn, +as: List<&2, Fl.Atom>) -> Fl.Code:
  match h:
    case Some{Hoist{_, g, bs}}:
      Fl.Code.push{g, Atoms.within(bs, as), Fl.Code.jump{Fn.early(f), as}}
    case None{}:
      Fl.Code.jump{f, as}

def Code.hoist(c: Fl.Code, +t: Hoists()) -> Fl.Code:
  match c:
    case Fl.Code.op{o, c}:
      Fl.Code.op{o, Code.hoist(c, t)}
    case Fl.Code.push{+f, +as, c}:
      Hoist.push(Hoists.get(t, f), f, as, Code.hoist(c, t))
    case Fl.Code.open{a, c}:
      Fl.Code.open{a, Code.hoist(c, t)}
    case Fl.Code.split{d, a, c}:
      Fl.Code.split{d, a, Code.hoist(c, t)}
    case Fl.Code.unpair{a, c}:
      Fl.Code.unpair{a, Code.hoist(c, t)}
    case Fl.Code.pair{d, a, c}:
      Fl.Code.pair{d, a, Code.hoist(c, t)}
    case Fl.Code.data{a, c}:
      Fl.Code.data{a, Code.hoist(c, t)}
    case Fl.Code.rfl{a, c}:
      Fl.Code.rfl{a, Code.hoist(c, t)}
    case Fl.Code.mat{a, k, h, m}:
      Fl.Code.mat{a, k, Code.hoist(h, t), Code.hoist(m, t)}
    case Fl.Code.norm{a, c}:
      Fl.Code.norm{a, Code.hoist(c, t)}
    case Fl.Code.arm{a, k, n, h, o, m}:
      Fl.Code.arm{a, k, n, Code.hoist(h, t), Code.hoist(o, t), Code.hoist(m, t)}
    case Fl.Code.more{a, h, m}:
      Fl.Code.more{a, Code.hoist(h, t), Code.hoist(m, t)}
    case Fl.Code.num{ty, a, h, m}:
      Fl.Code.num{ty, a, Code.hoist(h, t), Code.hoist(m, t)}
    case Fl.Code.test{r, a, b, h, m}:
      Fl.Code.test{r, a, b, Code.hoist(h, t), Code.hoist(m, t)}
    case Fl.Code.len{a, h, m}:
      Fl.Code.len{a, Code.hoist(h, t), Code.hoist(m, t)}
    case Fl.Code.at{a, n, i, h, m}:
      Fl.Code.at{a, n, i, Code.hoist(h, t), Code.hoist(m, t)}
    case Fl.Code.put{a, n, i, x, h, m}:
      Fl.Code.put{a, n, i, x, Code.hoist(h, t), Code.hoist(m, t)}
    case Fl.Code.ret{a}:
      Fl.Code.ret{a}
    case Fl.Code.eval{a}:
      Fl.Code.eval{a}
    case Fl.Code.app{d, f, x}:
      Fl.Code.app{d, f, x}
    case Fl.Code.apply{ty, f, p}:
      Fl.Code.apply{ty, f, p}
    case Fl.Code.jump{+f, +as}:
      Hoist.jump(Hoists.get(t, f), f, as)
    case Fl.Code.min{a, b}:
      Fl.Code.min{a, b}
    case Fl.Code.stuck{}:
      Fl.Code.stuck{}

def Body.hoist(w: Fl.Way, h: Maybe<&2, Hoist>, c: Fl.Code) -> Fl.Code:
  match w h c:
    case Fl.Way.frame{} Some{_} Fl.Code.push{_, _, d}:
      d
    case _ _ d:
      d

# whether the code pushes such a frame, or jumps to one
def Code.does(c: Fl.Code, +t: Hoists()) -> Bool:
  match c:
    case Fl.Code.push{+f, _, d}:
      Ct.Or.then(Maybe.is_some(&2, Hoist, Hoists.get(t, f)), u => Code.does(d, t))
    case Fl.Code.jump{+f, _}:
      Maybe.is_some(&2, Hoist, Hoists.get(t, f))
    case Fl.Code.open{_, d}:
      Code.does(d, t)
    case Fl.Code.split{_, _, d}:
      Code.does(d, t)
    case Fl.Code.unpair{_, d}:
      Code.does(d, t)
    case Fl.Code.pair{_, _, d}:
      Code.does(d, t)
    case Fl.Code.data{_, d}:
      Code.does(d, t)
    case Fl.Code.rfl{_, d}:
      Code.does(d, t)
    case Fl.Code.norm{_, d}:
      Code.does(d, t)
    case Fl.Code.op{_, d}:
      Code.does(d, t)
    case Fl.Code.mat{_, _, h, m}:
      Ct.Or.then(Code.does(h, t), u => Code.does(m, t))
    case Fl.Code.more{_, h, m}:
      Ct.Or.then(Code.does(h, t), u => Code.does(m, t))
    case Fl.Code.num{_, _, h, m}:
      Ct.Or.then(Code.does(h, t), u => Code.does(m, t))
    case Fl.Code.test{_, _, _, h, m}:
      Ct.Or.then(Code.does(h, t), u => Code.does(m, t))
    case Fl.Code.len{_, h, m}:
      Ct.Or.then(Code.does(h, t), u => Code.does(m, t))
    case Fl.Code.at{_, _, _, h, m}:
      Ct.Or.then(Code.does(h, t), u => Code.does(m, t))
    case Fl.Code.put{_, _, _, _, h, m}:
      Ct.Or.then(Code.does(h, t), u => Code.does(m, t))
    case Fl.Code.arm{_, _, _, h, o, m}:
      Ct.Or.then(Code.does(h, t), u => Ct.Or.then(Code.does(o, t), v => Code.does(m, t)))
    case Fl.Code.ret{_}:
      False{}
    case Fl.Code.eval{_}:
      False{}
    case Fl.Code.app{_, _, _}:
      False{}
    case Fl.Code.apply{_, _, _}:
      False{}
    case Fl.Code.min{_, _}:
      False{}
    case Fl.Code.stuck{}:
      False{}

# whether a block has a new one, and whether the machine may go there in place of it
type Early is Data:
  Early.none{}
  Early.frame{}
  Early.block{}

def Block.early(b: Fl.Block, +t: Hoists()) -> Early:
  match b:
    case Fl.Block{+f, _, _, c}:
      Bool.pick(Unit -> Early, Maybe.is_some(&2, Hoist, Hoists.get(t, f)), u => Early.frame{}, u => Bool.pick(Early, Code.does(c, t), Early.block{}, Early.none{}))(Unit{})

def Block.hoist(b: Fl.Block, +t: Hoists()) -> Fl.Block:
  match b:
    case Fl.Block{+f, +w, n, c}:
      Fl.Block{Fn.early(f), w, n, Code.hoist(Body.hoist(w, Hoists.get(t, f), c), t)}

def Blocks.add(e: Early, b: Fl.Block, +t: Hoists(), r: List<&2, Fl.Block>) -> List<&2, Fl.Block>:
  match e:
    case Early.none{}:
      r
    case _:
      Con{Block.hoist(b, t), r}

# the new blocks of bs
def Blocks.early(bs: List<&2, Fl.Block>, +t: Hoists()) -> List<&2, Fl.Block>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{+b, rest}:
      Blocks.add(Block.early(b, t), b, t, Blocks.early(rest, t))

# the blocks that the machine may leave for new ones
def Early.add(e: Early, +f: Nt.Fn, t: Loud()) -> Loud():
  match e:
    case Early.block{}:
      Bt.BitTree.set32(Nt.Fn, t, U32.from_nat(Sl.Fn.num(f)), f)
    case _:
      t

def Blocks.left(bs: List<&2, Fl.Block>, +t: Hoists(), r: Loud()) -> Loud():
  match bs:
    case Nil{}:
      r
    case Con{Fl.Block{+f, w, n, c}, rest}:
      Blocks.left(rest, t, Early.add(Block.early(Fl.Block{f, w, n, c}, t), f, r))

def Blocks.are_low(bs: List<&2, Fl.Block>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{Fl.Block{+f, _, _, _}, rest}:
      +u = Sl.Fn.num(f)
      Bool.and(Bool.and(Nt.Nat.fits(u), U32.is_lt(U32.from_nat(u), 1048576)), Blocks.are_low(rest))

def Blocks.hoists.if(low: Bool, +bs: List<&2, Fl.Block>) -> Hoists():
  match low:
    case False{}:
      Bt.BitTree.none{}
    case True{}:
      Hoists.of(bs, Hoists.all(bs, Bt.BitTree.none{}), Fk.Frames.index(bs, Bt.BitTree.none{}), Bt.BitTree.none{})

def Hoists.if(fit: Bool, t: Hoists()) -> Hoists():
  match fit:
    case True{}:
      t
    case False{}:
      Bt.BitTree.none{}

# a new block pushes more than the old one, so it may be too large for a block where that is not
def Hoists.fit(+bs: List<&2, Fl.Block>, +t: Hoists()) -> Hoists():
  Hoists.if(Dr.Blocks.fit(Blocks.early(bs, t)), t)

def Blocks.hoists(+bs: List<&2, Fl.Block>) -> Hoists():
  Hoists.fit(bs, Blocks.hoists.if(Bool.and(Nat.is_lt(List.length(&2, Fl.Block, bs), U32.to_nat(1048576)), Blocks.are_low(bs)), bs))

# The code of such a block starts with an instruction that only goes on behind the next four words, and that has a mark and the number 3. The first one of these words is
# the new function (../Machine/group.bend, Bulk). It is one turn more for one lane
def Words.left(ws: List<&2, Cd.Word32>, f: Nt.Fn) -> List<&2, Cd.Word32>:
  match ws:
    case Con{n, rest}:
      Con{n, Con{Cd.Word32.k{U32.or(Ma.Op.number(Ma.Op.go{}), 128)}, Con{Cd.Word32.k{3}, Con{Cd.Word32.k{0}, Con{Cd.Word32.k{8}, Con{Cd.Word32.fn{Fn.early(f)}, Con{Cd.Word32.k{0}, Con{Cd.Word32.k{0}, Con{Cd.Word32.k{0}, rest}}}}}}}}}
    case vs:
      vs

def Body.left(ok: Bool, b: Cd.Body) -> Cd.Body:
  match ok b:
    case True{} Cd.Body{+f, top, _, ws}:
      Cd.Body.of(f, top, Words.left(ws, f))
    case False{} b0:
      b0

def Bodies.left(bs: List<&2, Cd.Body>, +t: Loud()) -> List<&2, Cd.Body>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{Cd.Body{+f, top, n, ws}, rest}:
      Con{Body.left(Loud.is(Bt.BitTree.get32(Nt.Fn, t, U32.from_nat(Sl.Fn.num(f))), f), Cd.Body{f, top, n, ws}), Bodies.left(rest, t)}

# Forks that pay
# --------------
#
# A frame is no fork when each call that it waits for gets a number below 64 that stands in the program: such a call is short. This choice is free, and a
# program without a fork that pays gets the module for one lane only

def Atom.is_small(a: Fl.Atom) -> Bool:
  match a:
    case Fl.Atom.imm{Fl.Val.nat{n}}:
      Nat.is_lt(n, 64n)
    case _:
      False{}

def Atoms.is_small(as: List<&2, Fl.Atom>) -> Bool:
  match as:
    case Nil{}:
      False{}
    case Con{a, rest}:
      Bool.or(Atom.is_small(a), Atoms.is_small(rest))

def Code.is_short(c: Fl.Code) -> Bool:
  match c:
    case Fl.Code.op{_, d}:
      Code.is_short(d)
    case Fl.Code.jump{_, as}:
      Atoms.is_small(as)
    case _:
      False{}

def Loud.add(short: Bool, +f: Nt.Fn, t: Loud()) -> Loud():
  match short:
    case True{}:
      t
    case False{}:
      Bt.BitTree.set32(Nt.Fn, t, U32.from_nat(Sl.Fn.num(f)), f)

# the frames that wait for a call that may be long
def Code.loud(c: Fl.Code, t: Loud()) -> Loud():
  match c:
    case Fl.Code.push{f, _, +d}:
      Code.loud(d, Loud.add(Code.is_short(d), f, t))
    case Fl.Code.open{_, d}:
      Code.loud(d, t)
    case Fl.Code.split{_, _, d}:
      Code.loud(d, t)
    case Fl.Code.unpair{_, d}:
      Code.loud(d, t)
    case Fl.Code.pair{_, _, d}:
      Code.loud(d, t)
    case Fl.Code.data{_, d}:
      Code.loud(d, t)
    case Fl.Code.rfl{_, d}:
      Code.loud(d, t)
    case Fl.Code.norm{_, d}:
      Code.loud(d, t)
    case Fl.Code.op{_, d}:
      Code.loud(d, t)
    case Fl.Code.mat{_, _, h, m}:
      Code.loud(m, Code.loud(h, t))
    case Fl.Code.more{_, h, m}:
      Code.loud(m, Code.loud(h, t))
    case Fl.Code.num{_, _, h, m}:
      Code.loud(m, Code.loud(h, t))
    case Fl.Code.test{_, _, _, h, m}:
      Code.loud(m, Code.loud(h, t))
    case Fl.Code.len{_, h, m}:
      Code.loud(m, Code.loud(h, t))
    case Fl.Code.at{_, _, _, h, m}:
      Code.loud(m, Code.loud(h, t))
    case Fl.Code.put{_, _, _, _, h, m}:
      Code.loud(m, Code.loud(h, t))
    case Fl.Code.arm{_, _, _, h, o, m}:
      Code.loud(m, Code.loud(o, Code.loud(h, t)))
    case Fl.Code.ret{_}:
      t
    case Fl.Code.eval{_}:
      t
    case Fl.Code.app{_, _, _}:
      t
    case Fl.Code.apply{_, _, _}:
      t
    case Fl.Code.jump{_, _}:
      t
    case Fl.Code.min{_, _}:
      t
    case Fl.Code.stuck{}:
      t

def Blocks.loud(bs: List<&2, Fl.Block>, t: Loud()) -> Loud():
  match bs:
    case Nil{}:
      t
    case Con{Fl.Block{_, _, _, c}, rest}:
      Blocks.loud(rest, Code.loud(c, t))

# the blocks bs as for one lane, and the new ones es
def Obj.of.in(+bs: List<&2, Fl.Block>, +es: List<&2, Fl.Block>) -> List<&2, Cd.Body>:
  +all = List.append(&2, Fl.Block, bs, es)
  Bodies.flags(Funs.bodies(List.append(&2, Nt.Fun, Sl.Blocks.sel(bs), Sl.Blocks.each(es))), Fk.Frames.index(all, Bt.BitTree.none{}), Blocks.loud(all, Bt.BitTree.none{}))

def Obj.of.hoists(+bs: List<&2, Fl.Block>, +t: Hoists()) -> List<&2, Cd.Body>:
  Bodies.left(Obj.of.in(bs, Blocks.early(bs, t)), Blocks.left(bs, t, Bt.BitTree.none{}))

def Obj.of.blocks(+bs: List<&2, Fl.Block>) -> List<&2, Cd.Body>:
  Obj.of.hoists(bs, Blocks.hoists(bs))

def Obj.of(bs: List<&2, Fl.Block>) -> List<&2, Cd.Body>:
  Obj.of.blocks(Sl.Home.blocks(~Tune.limits(), bs))

# Walk
# ----
#
# As in ../../shared/walk.bend, with objects that are made of the blocks

def Out.of(o: Dr.Opt, ks: List<&2, List<&2, Word(8n)>>) -> Wk.Out<List<&2, Cd.Body>>:
  match o:
    case Dr.Opt{bs, lg}:
      Wk.Out{Obj.of(bs), lg, ks}

def Def.out(s: Nt.Side, n: Nat, fd: Bool, sg: Nm.Trie<Nv.Sig>, +r: Bd.Scope, i: Fc.Info, d: Bk.Def) -> Wk.Out<List<&2, Cd.Body>>:
  Out.of(Bd.Def.opt(~Tune.limits(), s, n, fd, sg, r, i, d), Bd.Scope.names(r))

def Known.out(kn: Bd.Known, s: Nt.Side, +d: Bk.Def) -> Wk.Out<List<&2, Cd.Body>>:
  match kn:
    case Bd.Known{n, sg, +ifs, fd}:
      Def.out(s, n, fd, sg, Bd.Scope.of(~Tune.limits(), Bd.Def.names(d), ifs), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), d)

def Known.made(d: Maybe<&2, Bk.Def>, kn: Bd.Known, s: Nt.Side) -> Maybe<&2, Wk.Out<List<&2, Cd.Body>>>:
  match d:
    case Some{d0}:
      Some{Known.out(kn, s, d0)}
    case None{}:
      None{}

def Book.made(+b: Bd.Book, s: Nt.Side, +k: List<&2, Word(8n)>) -> Wk.Got<Bd.Book, List<&2, Cd.Body>>:
  match b:
    case Bd.Book{ds, kn}:
      Wk.Got{Known.made(Nm.Trie.get(Bk.Def, k, ds), kn, s), b}

def Book.get(b: Bd.Book, h: Nt.Home) -> Wk.Got<Bd.Book, List<&2, Cd.Body>>:
  match h:
    case Nt.Home.def{s, k}:
      Book.made(b, s, k)
    case Nt.Home.rt{}:
      Wk.Got{None{}, b}

def Start.bodies(+bs: List<&2, Cd.Body>, +b: Bd.Book) -> List<&2, Cd.Body>:
  Bui.Walk.bodies(Wk.Program.walk(~Bd.Book, ~List<&2, Cd.Body>, ~Bui.Bodies.homes, ~Book.get, Bd.Book.defs(b), Bui.Bodies.homes(bs), b), bs)

def Book.bodies(rs: List<&2, Nt.Fun>, ds: Nm.Trie<Bk.Def>, +kn: Bd.Known) -> List<&2, Cd.Body>:
  Start.bodies(Bui.Funs.bodies(rs, Bui.Funs.bodies(Bd.Start.funs(kn), Nil{})), Bd.Book{ds, kn})

# Start
# -----

# the pages of control for the slices of all lanes, with frames of n words, and for the counts of their collections
def Slices.pages(+n: U32) -> U32:
  U32.inc(U32.shrn(U32.mul(Gr.Lanes(), U32.add(257, U32.mul(64, n))), 14n))

# the pages of control for the slice of the first lane alone, with frames of n words
def Slice.pages(+n: U32) -> U32:
  U32.inc(U32.shrn(U32.add(255, U32.mul(64, n)), 14n))

# as in ../Link/impl.bend, where a program ends that does not get what one lane needs. n: the pages of control for one lane.
# Then it asks for the slices of the others, goes on with any answer, and keeps for ../Machine/group.bend whether it got them. A program
# without forks asks for none. The last two instructions of turn are the jump to the program, and the end without memory
def Boot.out(+n: U32, +all: U32, forks: Bool) -> Cd.Out:
  +y = Layout()
  +pages = U32.from_nat(Rt.Layout.pages(y))
  +turn = Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End()))
  +more = Bool.pick(Cd.Out, forks, Cd.Host.put(Cd.Status.pages(), Cd.Const(0, 0), Cd.Const(U32.sub(all, n), 0),
    Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(all, 0), 2, Cd.Reg.put(U32.shrn(Gr.Wait.wide(), 1n), Cd.Const(1, 0), turn))), turn)
  +o1 = Lk.Regs.fill(Rp.Start.regs(~Tune.layout()), 8, Lk.Regs.fill([Nt.Wd.adr{Rt.Layout.start(y)}, Nt.Wd.adr{Rt.Layout.old(y)}], 20, Lk.Regs.fill([Nt.Wd.adr{Rt.Layout.lim(y)}], 25, Lk.Regs.fill([Nt.Wd.adr{Rt.Layout.start(y)}, Nt.Wd.adr{Rt.Layout.old(y)}], 27, more))))
  +o2 = Lk.Pages.ask(1, pages, pages, Cd.Reg.put(16, Cd.Const(pages, 0), Cd.Reg.put(17, Lk.Reg.answer(),
    Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(), o1))))))
  Bool.pick(Cd.Out, U32.is_lt(1, n), Lk.Pages.ask(0, U32.sub(n, 1), n, o2), o2)

def Fn.collects() -> Nt.Fn:
  Nt.Fn.rt{4002n}

def Collects.words(n: Nat, +i: Nat) -> List<&2, Cd.Word32>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.collect(i)}}, Collects.words(p, 1n+i)}

def Backs.words(n: Nat, +i: Nat) -> List<&2, Cd.Word32>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Cd.Word32.fn{Nt.Fn.rt{Rl.Back.fn(i)}}, Backs.words(p, 1n+i)}

# where the collector is for each number of words, and then the way back to a checkpoint, which the machine reads
def Collects.body() -> Cd.Body:
  Cd.Body.of(Fn.collects(), 0n, Con{Cd.Word32.k{0}, List.append(&2, Cd.Word32, Collects.words(41n, 0n), Backs.words(41n, 0n))})

def Code.head(ws: List<&2, U32>) -> List<&2, U32>:
  match ws:
    case Con{a, Con{_, rest}}:
      Con{a, Con{5, rest}}
    case vs:
      vs

# the code starts at the function after the table of the collector
def Code.skip(ws: List<&2, U32>) -> List<&2, U32>:
  match ws:
    case Con{a, Con{b, Con{c, Con{d, rest}}}}:
      Con{a, Con{b, Con{c, Con{U32.add(d, 83), rest}}}}
    case vs:
      vs

# whether the high half x of a header says that its frame is a fork
def High.is_fork(+x: U32) -> Bool:
  Bool.and(Bool.and(U32.is_eq(U32.and(x, 8188), 1920), U32.is_lt(8191, x)), U32.is_eq(U32.and(x, 1), 1))

def Words.fork(ws: List<&2, Cd.Word32>) -> Bool:
  match ws:
    case Nil{}:
      False{}
    case Con{Cd.Word32.fn{_}, Con{Cd.Word32.k{x}, rest}}:
      Ct.Or.then(High.is_fork(x), u => Words.fork(rest))
    case Con{_, rest}:
      Words.fork(rest)

def Bodies.fork(bs: List<&2, Cd.Body>) -> Bool:
  match bs:
    case Nil{}:
      False{}
    case Con{Cd.Body{_, _, _, ws}, rest}:
      Ct.Or.then(Words.fork(ws), u => Bodies.fork(rest))

# the functions of the collector that the machine does in bulk, by the number that their first instruction has then
def Bulk.number(f: Nt.Fn) -> U32:
  match f:
    case Nt.Fn.rt{12n}:
      1
    case Nt.Fn.rt{11n}:
      2
    case _:
      0

def Bulk.words(+k: U32, ws: List<&2, Cd.Word32>) -> List<&2, Cd.Word32>:
  match ws:
    case Con{h, rest}:
      Con{h, Con{Cd.Word32.k{U32.or(Ma.Op.number(Ma.Op.go{}), 128)}, Con{Cd.Word32.k{k}, Con{Cd.Word32.k{0}, Con{Cd.Word32.k{4}, rest}}}}}
    case Nil{}:
      Nil{}

def Bulk.body(+k: U32, b: Cd.Body) -> Cd.Body:
  match b:
    case Cd.Body{f, top, n, ws}:
      Cd.Body{f, top, U32.add(n, 4), Bulk.words(k, ws)}

def Bulk.if(+k: U32, +b: Cd.Body) -> Cd.Body:
  Bool.pick(Cd.Body, U32.is_eq(k, 0), b, Bulk.body(k, b))

def Bulk.of(+b: Cd.Body) -> Cd.Body:
  match b:
    case Cd.Body{f, top, n, ws}:
      Bulk.if(Bulk.number(f), Cd.Body{f, top, n, ws})

def Bodies.bulk(bs: List<&2, Cd.Body>) -> List<&2, Cd.Body>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      Con{Bulk.of(b), Bodies.bulk(rest)}

# the code of a program, under the two conditions of Program.code in ../Link/impl.bend: no function has more values than that allows, and the code is not too large
def Program.code.go(ok: Bool, forks: Bool, +bs: List<&2, Cd.Body>, +n: U32) -> Maybe<&2, List<&2, U32>>:
  match ok:
    case True{}:
      Maybe.bind(&2, List<&2, U32>, List<&2, U32>, Lk.Bodies.code(Con{Collects.body(), Con{Cd.Out.body(Boot.out(Slice.pages(n), Slices.pages(n), forks), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}}}, n),
        ws => Lk.Code.fit.in(Code.skip(Code.head(ws)), Lk.Code.limit()))
    case False{}:
      None{}

def Program.code(+bs: List<&2, Cd.Body>, forks: Bool, +top: Nat, +most: U32) -> Maybe<&2, List<&2, U32>>:
  Program.code.go(Nat.is_le(top, U32.to_nat(Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215))), forks, bs, U32.from_nat(top))

# Modules
# -------
#
# The writer of ../Shader/impl.bend has the words of a module last one first. A program is made from its end on, so each word goes in front
# of the bytes after it: no list is turned around, and no call waits for the bytes of the words behind it. The modules are most of
# what a small program has.

# the words of a module as Sh.Dispatch.words gives them, the last one first and without the five of the head
def Shader.back(s: Sh.Shader) -> Sh.Out:
  match s:
    case Sh.Shader{+n, +a, +t, +b, +c}:
      +ks = Sh.Code.ks(c, Sh.Code.ks(b, Sh.Exp.ks(t, Sh.Code.ks(a, [0, 1]))))
      +vars = U32.add(Sh.Id.consts(), U32.from_nat(List.length(&2, U32, ks)))
      +ids : Sh.Ids = Sh.Ids{ks, vars}
      +id = U32.add(U32.add(vars, n), 2)
      Sh.Main.body(a, t, b, c, ids, Sh.Dispatch.start(n, ids, id,
        Sh.Out.ins(Sh.Globals.put(Sh.Consts.put(ks, Sh.Id.consts(), Sh.Dispatch.head(id, Sh.Out{U32.inc(id), Nil{}}))), 59, [7, id, 1])))

# the bytes of the words ws, the last one first, and then r
def Back.bytes(ws: List<&2, U32>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ws:
    case Nil{}:
      r
    case Con{x, rest}:
      Back.bytes(rest, Bui.U32.bytes(x, r))

def Module.size(o: Sh.Out) -> U32:
  match o:
    case Sh.Out{_, ws}:
      U32.add(5, U32.from_nat(List.length(&2, U32, ws)))

def Module.bytes(o: Sh.Out, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match o:
    case Sh.Out{n, ws}:
      Bui.U32.bytes(119734787, Bui.U32.bytes(66816, Bui.U32.bytes(0, Bui.U32.bytes(n, Bui.U32.bytes(0, Back.bytes(ws, r))))))

# a program with these two modules
def Two.bytes(+a: Sh.Out, +b: Sh.Out, code: List<&2, U32>) -> List<&2, Word(8n)>:
  Bui.U32.bytes(2, Bui.U32.bytes(Module.size(a), Bui.U32.bytes(Module.size(b), Module.bytes(a, Module.bytes(b, Bui.Words.bytes(code, Nil{}))))))

# a program without a fork has the machine for one lane only
def Modules.bytes(forks: Bool, code: List<&2, U32>) -> List<&2, Word(8n)>:
  match forks:
    case True{}:
      Two.bytes(Shader.back(Gr.Wait.shader()), Shader.back(Gr.Group.shader()), code)
    case False{}:
      Bui.Code.bytes(Ma.Machine.words(), code)

# In a pass the first lane copies 8 words of its frames when it parks, and all passes of a dispatch must fit in the steps that a lane has. So there are many lanes only
# when the largest function has at most 256 values. Then the pages of all slices are far from 2^32 too
def Bodies.bytes.of(+many: Bool, bs: List<&2, Cd.Body>, top: Nat, most: U32) -> Maybe<&2, List<&2, Word(8n)>>:
  Maybe.map(&2, List<&2, U32>, List<&2, Word(8n)>, ws => Modules.bytes(many, ws), Program.code(bs, many, top, most))

def Bodies.bytes.in(forks: Bool, +bs: List<&2, Cd.Body>, most: U32) -> Maybe<&2, List<&2, Word(8n)>>:
  +top = Lk.Bodies.top(bs, 8n)
  Bodies.bytes.of(Bool.and(forks, Nat.is_le(top, 256n)), bs, top, most)

def Bodies.bytes(+bs: List<&2, Cd.Body>, most: U32) -> Maybe<&2, List<&2, Word(8n)>>:
  Bodies.bytes.in(Bodies.fork(bs), Bodies.bulk(bs), most)

# first with the optimizer and few values, then without it and with as many as a driver allows, as ./impl.bend does
def Fast(rs: List<&2, Nt.Fun>, ds: Nm.Trie<Bk.Def>, kn: Bd.Known) -> Maybe<&2, List<&2, Word(8n)>>:
  Bodies.bytes(Book.bodies(rs, ds, kn), Bui.Locals.few())

def Plain(rs: List<&2, Nt.Fun>, ds: Nm.Trie<Bk.Def>, kn: Bd.Known) -> Maybe<&2, List<&2, Word(8n)>>:
  Bodies.bytes(Book.bodies(rs, ds, kn), Bui.Locals.most())

def Status(rs: List<&2, Nt.Fun>, s: Nt.Wd) -> List<&2, Word(8n)>:
  Maybe.default(&2, List<&2, Word(8n)>, Bodies.bytes(Bui.Funs.bodies(rs, Bui.Funs.bodies(Tb.Status.funs(s), Nil{})), Bui.Locals.few()), Nil{})

def Own.funs(o: Bd.Own) -> List<&2, Nt.Fun>:
  match o:
    case Bd.Own{}:
      Rl.Runtime.funs(Layout())

def Compiler.compile(+p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Tb.Bytes.build(~Tune.limits(), ~Bd.Own, ~List<&2, Nt.Fun>, ~Own.funs, ~Fast, ~Plain, ~Status, Bd.Own{}, 1000n, p)
