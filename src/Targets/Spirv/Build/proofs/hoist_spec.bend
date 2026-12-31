# frames in time: what Blocks.hoist keeps
# =======================================
#
# ../group.bend pushes a frame g before the frame f, when the block of f would push g first and does not need its value for
# that. Here p is a program, and Prog.hoist(p) is p with the blocks of each home so changed, as ../group.bend changes them. A run
# of p and one of Prog.hoist(p) are compared step by step.
#
# What differs is only the stack: under each frame f that waits there is also its g (Frames.hoist). The values are the same,
# so the cells are the same too, but for the cells of these frames g, which are made earlier.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../group.bend as Gb
import ../../../../Shared/bittree.bend as Bt

# Programs
# --------

# what Blocks.hoist does with the blocks bs of a home
def Home.hoists(+bs: List<&2, Fl.Block>) -> Gb.Hoists():
  Gb.Hoists.of(bs, Gb.Hoists.all(bs, Bt.BitTree.none{}), Bt.BitTree.none{})

def Parts.hoist(ps: List<&2, Fs.Part>) -> List<&2, Fs.Part>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Fs.Part{h, bs}, rest}:
      Con{Fs.Part{h, Gb.Blocks.hoist(bs)}, Parts.hoist(rest)}

# the blocks of the start stay as they are
def Prog.hoist(p: Fs.Prog) -> Fs.Prog:
  match p:
    case Fs.Prog{st, ps}:
      Fs.Prog{st, Parts.hoist(ps)}

def Old(p: Fs.Prog) -> List<&2, Fl.Block>:
  Fs.Prog.blocks(p)

def New(p: Fs.Prog) -> List<&2, Fl.Block>:
  Fs.Prog.blocks(Prog.hoist(p))

# Frames that belong to their home
# --------------------------------
#
# What hoisting needs of a program, and what Prog.is_ok does not say, as no step looks at it before the frame gets its value:
# a block pushes only frames of its own home or of the runtime, with as many values as their blocks take; and a frame
# that starts with a push names only levels that it has. Each program of the builder has to be so.

def Fn.is_rt(f: Nt.Fn) -> Bool:
  match f:
    case Nt.Fn.rt{_}:
      True{}
    case Nt.Fn.def{_, _, _}:
      False{}

def Fn.is_of(f: Nt.Fn, h: Nt.Home) -> Bool:
  match f:
    case Nt.Fn.def{s, k, _}:
      Nt.Home.is_eq(Nt.Home.def{s, k}, h)
    case Nt.Fn.rt{_}:
      False{}

# whether b is no frame, or one that takes the value it waits for and n more
def Frame.holds(b: Maybe<&2, Fl.Block>, n: Nat) -> Bool:
  match b:
    case Some{Fl.Block{_, Fl.Way.frame{}, m, _}}:
      Nat.is_eq(m, 1n+n)
    case _:
      True{}

# all: the blocks of the home h
def Push.is_framed(+f: Nt.Fn, n: Nat, h: Nt.Home, all: List<&2, Fl.Block>) -> Bool:
  Bool.or(Fn.is_rt(f), Bool.and(Fn.is_of(f, h), Frame.holds(Fl.Block.find(all, f), n)))

def Code.is_framed(c: Fl.Code, +h: Nt.Home, +all: List<&2, Fl.Block>) -> Bool:
  match c:
    case Fl.Code.op{_, d}:
      Code.is_framed(d, h, all)
    case Fl.Code.push{f, as, d}:
      Bool.and(Push.is_framed(f, List.length(&2, Fl.Atom, as), h, all), Code.is_framed(d, h, all))
    case Fl.Code.open{_, d}:
      Code.is_framed(d, h, all)
    case Fl.Code.split{_, _, d}:
      Code.is_framed(d, h, all)
    case Fl.Code.unpair{_, d}:
      Code.is_framed(d, h, all)
    case Fl.Code.pair{_, _, d}:
      Code.is_framed(d, h, all)
    case Fl.Code.data{_, d}:
      Code.is_framed(d, h, all)
    case Fl.Code.rfl{_, d}:
      Code.is_framed(d, h, all)
    case Fl.Code.norm{_, d}:
      Code.is_framed(d, h, all)
    case Fl.Code.mat{_, _, x, y}:
      Bool.and(Code.is_framed(x, h, all), Code.is_framed(y, h, all))
    case Fl.Code.arm{_, _, _, x, o, y}:
      Bool.and(Code.is_framed(x, h, all), Bool.and(Code.is_framed(o, h, all), Code.is_framed(y, h, all)))
    case Fl.Code.more{_, x, y}:
      Bool.and(Code.is_framed(x, h, all), Code.is_framed(y, h, all))
    case Fl.Code.num{_, _, x, y}:
      Bool.and(Code.is_framed(x, h, all), Code.is_framed(y, h, all))
    case Fl.Code.test{_, _, _, x, y}:
      Bool.and(Code.is_framed(x, h, all), Code.is_framed(y, h, all))
    case Fl.Code.len{_, x, y}:
      Bool.and(Code.is_framed(x, h, all), Code.is_framed(y, h, all))
    case Fl.Code.at{_, _, _, x, y}:
      Bool.and(Code.is_framed(x, h, all), Code.is_framed(y, h, all))
    case Fl.Code.put{_, _, _, _, x, y}:
      Bool.and(Code.is_framed(x, h, all), Code.is_framed(y, h, all))
    case _:
      True{}

def Atom.is_below(a: Fl.Atom, n: Nat) -> Bool:
  match a:
    case Fl.Atom.loc{i}:
      Nat.is_lt(i, n)
    case Fl.Atom.imm{_}:
      True{}

def Atoms.are_below(as: List<&2, Fl.Atom>, +n: Nat) -> Bool:
  match as:
    case Nil{}:
      True{}
    case Con{a, rest}:
      Bool.and(Atom.is_below(a, n), Atoms.are_below(rest, n))

def Start.is_below(b: Fl.Block) -> Bool:
  match b:
    case Fl.Block{_, Fl.Way.frame{}, n, Fl.Code.push{_, as, _}}:
      Atoms.are_below(as, n)
    case _:
      True{}

def Block.is_framed(+b: Fl.Block, h: Nt.Home, all: List<&2, Fl.Block>) -> Bool:
  match b:
    case Fl.Block{f, w, n, +c}:
      Bool.and(Start.is_below(Fl.Block{f, w, n, c}), Code.is_framed(c, h, all))

def Blocks.are_framed(bs: List<&2, Fl.Block>, +h: Nt.Home, +all: List<&2, Fl.Block>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{+b, rest}:
      Bool.and(Block.is_framed(b, h, all), Blocks.are_framed(rest, h, all))

def Parts.are_framed(ps: List<&2, Fs.Part>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{Fs.Part{h, +bs}, rest}:
      Bool.and(Blocks.are_framed(bs, h, bs), Parts.are_framed(rest))

def Prog.is_framed(p: Fs.Prog) -> Bool:
  match p:
    case Fs.Prog{+st, ps}:
      Bool.and(Blocks.are_framed(st, Nt.Home.rt{}, st), Parts.are_framed(ps))

# States
# ------

# what the frame f does in the program of the parts ps
def Parts.at(ps: List<&2, Fs.Part>, +f: Nt.Fn) -> Maybe<&2, Gb.Hoist>:
  match ps:
    case Nil{}:
      None{}
    case Con{Fs.Part{h, bs}, rest}:
      Bool.pick(Maybe<&2, Gb.Hoist>, Fn.is_of(f, h), Gb.Hoists.get(Home.hoists(bs), f), Parts.at(rest, f))

def Prog.at(p: Fs.Prog, f: Nt.Fn) -> Maybe<&2, Gb.Hoist>:
  match p:
    case Fs.Prog{_, ps}:
      Parts.at(ps, f)

# the frames under a frame f that has the values vs: the one that its block does not push any more
def Hoist.under(h: Maybe<&2, Gb.Hoist>, vs: Fl.Val, fs: List<&2, Fl.Frame>) -> List<&2, Fl.Frame>:
  match h:
    case Some{Gb.Hoist{_, g, as}}:
      Con{Fl.Frame{g, Maybe.default(&2, Fl.Val, Fl.Atom.vals(Fl.Val.con{Fl.Val.opq{}, vs}, as), Fl.Val.nil{})}, fs}
    case None{}:
      fs

# the stack of the hoisted program when that of p is fs
def Frames.hoist(+p: Fs.Prog, fs: List<&2, Fl.Frame>) -> List<&2, Fl.Frame>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Fl.Frame{+f, +vs}, rest}:
      Con{Fl.Frame{f, vs}, Hoist.under(Prog.at(p, f), vs, Frames.hoist(p, rest))}

def Hoist.count(h: Maybe<&2, Gb.Hoist>) -> Nat:
  match h:
    case Some{_}:
      1n
    case None{}:
      0n

# how many frames the hoisted program has more, which is how many steps it is ahead of p in its work
def Frames.more(+p: Fs.Prog, fs: List<&2, Fl.Frame>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{Fl.Frame{f, _}, rest}:
      Nat.add(Hoist.count(Prog.at(p, f)), Frames.more(p, rest))

def State.frames(s: Fl.State) -> List<&2, Fl.Frame>:
  match s:
    case Fl.State{_, _, fs}:
      fs

def State.vals(s: Fl.State) -> Fl.Val:
  match s:
    case Fl.State{_, e, _}:
      e

# bs are the blocks of the home h
def Parts.have(ps: List<&2, Fs.Part>, +h: Nt.Home, +bs: List<&2, Fl.Block>) -> Data:
  match ps:
    case Nil{}:
      Empty
    case Con{Fs.Part{+g, +cs}, rest}:
      Either<&2, &2, Sigma<&2, &2, {g == h : Nt.Home}, _ => {cs == bs : List<&2, Fl.Block>}>, Parts.have(rest, h, bs)>

# d is the code c of the start or of the runtime, whose frames stay; or c is in a block of a home, and d is c as hoisting writes it
def Same.code(p: Fs.Prog, +c: Fl.Code, +d: Fl.Code) -> Data:
  match p:
    case Fs.Prog{_, +ps}:
      Either<&2, &2, Sigma<&2, &2, {Code.is_framed(c, Nt.Home.rt{}, Nil{}) == True{} : Bool}, _ => {c == d : Fl.Code}>,
        Sigma<&2, &2, Nt.Home, +h => Sigma<&2, &2, List<&2, Fl.Block>, +bs => Sigma<&2, &2, Parts.have(ps, h, bs), _ => Sigma<&2, &2, {Code.is_framed(c, h, bs) == True{} : Bool}, _ => {Gb.Code.hoist(c, Home.hoists(bs)) == d : Fl.Code}>>>>>

def State.code(s: Fl.State) -> Fl.Code:
  match s:
    case Fl.State{c, _, _}:
      c

# the state t of the hoisted program is where s is: it has the values of s, its code, and its stack
def Moved(+p: Fs.Prog, +s: Fl.State, +t: Fl.State) -> Data:
  Sigma<&2, &2, Same.code(p, State.code(s), State.code(t)), _ => Sigma<&2, &2, {State.vals(s) == State.vals(t) : Fl.Val}, _ => {Frames.hoist(p, State.frames(s)) == State.frames(t) : List<&2, Fl.Frame>}>>

# Runs
# ----

# a turn, in at most n steps
def Goes(+n: Nat, +bs: List<&2, Fl.Block>, +k: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>) -> Fl.Step:
  Fl.State.run(n, bs, Fl.Step.next{Fs.Turn.start(k, i)})

def Hoist.late(b: Bool) -> Nat:
  match b:
    case True{}:
      1n
    case False{}:
      0n

# r: what a turn of p gives in n steps. With a value, the hoisted program has it in n steps too. Where it is stuck or wrong, the
# hoisted program is so in 2n steps. Else p goes on: now, or after one step more, when a frame has just got its value, the hoisted
# program is in the same state, after as many steps more as it has frames more
def Follows(+p: Fs.Prog, r: Fl.Step, +n: Nat, +k: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>) -> Data:
  match r:
    case Fl.Step.done{v}:
      {Goes(n, New(p), k, i) == Fl.Step.done{v} : Fl.Step}
    case Fl.Step.stuck{}:
      {Goes(Nat.double(n), New(p), k, i) == Fl.Step.stuck{} : Fl.Step}
    case Fl.Step.wrong{}:
      {Goes(Nat.double(n), New(p), k, i) == Fl.Step.wrong{} : Fl.Step}
    case Fl.Step.next{_}:
      Sigma<&2, &2, Bool, +late => Sigma<&2, &2, Fl.State, +s => Sigma<&2, &2, Fl.State, +t => Sigma<&2, &2, {Goes(Nat.add(Hoist.late(late), n), Old(p), k, i) == Fl.Step.next{s} : Fl.Step}, _ =>
        Sigma<&2, &2, {Goes(Nat.add(Frames.more(p, State.frames(s)), Nat.add(Hoist.late(late), n)), New(p), k, i) == Fl.Step.next{t} : Fl.Step}, _ => Moved(p, s, t)>>>>>

# What is to prove
# ----------------

# a turn of the hoisted program goes as the turn of p, for each number of steps
def Turns.follow() -> Type:
  @+p: Fs.Prog -> @ok: {Fs.Prog.is_ok(p) == True{} : Bool} -> @framed: {Prog.is_framed(p) == True{} : Bool} -> @+k: Maybe<&2, Fl.Val> -> @+i: List<&2, Word(8n)> -> @+n: Nat ->
    Follows(p, Goes(n, Old(p), k, i), n, k, i)

# whether c names no frame that does something in t
def Code.is_still(c: Fl.Code, +t: Gb.Hoists()) -> Bool:
  match c:
    case Fl.Code.op{_, d}:
      Code.is_still(d, t)
    case Fl.Code.push{f, _, d}:
      Bool.and(Maybe.is_none(&2, Gb.Hoist, Gb.Hoists.get(t, f)), Code.is_still(d, t))
    case Fl.Code.open{_, d}:
      Code.is_still(d, t)
    case Fl.Code.split{_, _, d}:
      Code.is_still(d, t)
    case Fl.Code.unpair{_, d}:
      Code.is_still(d, t)
    case Fl.Code.pair{_, _, d}:
      Code.is_still(d, t)
    case Fl.Code.data{_, d}:
      Code.is_still(d, t)
    case Fl.Code.rfl{_, d}:
      Code.is_still(d, t)
    case Fl.Code.norm{_, d}:
      Code.is_still(d, t)
    case Fl.Code.mat{_, _, x, y}:
      Bool.and(Code.is_still(x, t), Code.is_still(y, t))
    case Fl.Code.arm{_, _, _, x, o, y}:
      Bool.and(Code.is_still(x, t), Bool.and(Code.is_still(o, t), Code.is_still(y, t)))
    case Fl.Code.more{_, x, y}:
      Bool.and(Code.is_still(x, t), Code.is_still(y, t))
    case Fl.Code.num{_, _, x, y}:
      Bool.and(Code.is_still(x, t), Code.is_still(y, t))
    case Fl.Code.test{_, _, _, x, y}:
      Bool.and(Code.is_still(x, t), Code.is_still(y, t))
    case Fl.Code.len{_, x, y}:
      Bool.and(Code.is_still(x, t), Code.is_still(y, t))
    case Fl.Code.at{_, _, _, x, y}:
      Bool.and(Code.is_still(x, t), Code.is_still(y, t))
    case Fl.Code.put{_, _, _, _, x, y}:
      Bool.and(Code.is_still(x, t), Code.is_still(y, t))
    case Fl.Code.jump{f, _}:
      Maybe.is_none(&2, Gb.Hoist, Gb.Hoists.get(t, f))
    case _:
      True{}

# a block that names no frame which does it, and does not do it, stays
def Block.is_still(b: Fl.Block, +t: Gb.Hoists()) -> Bool:
  match b:
    case Fl.Block{f, _, _, c}:
      Bool.and(Maybe.is_none(&2, Gb.Hoist, Gb.Hoists.get(t, f)), Code.is_still(c, t))

def Blocks.stay() -> Type:
  @b: Fl.Block -> @+t: Gb.Hoists() -> @still: {Block.is_still(b, t) == True{} : Bool} -> {Gb.Block.hoist(b, t) == b : Fl.Block}
