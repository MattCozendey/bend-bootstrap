# frames in time: the program with both versions of each block
# ============================================================
#
# ../group.bend makes new blocks for a home, beside those that it has. In a new block a frame f waits under a new name, with the frame g
# below it that the block of f would push first. Here is what this needs of a program p. What a run does is in hoist_both.bend.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../group.bend as Gb
import ../../../../Compiler/Select/proofs/join_spec.bend as J

# Programs
# --------

# which frames of the home with the blocks bs have a new block
def Home.hoists(+bs: List<&2, Fl.Block>) -> Gb.Hoists():
  Gb.Blocks.hoists(bs)

def Old(p: Fs.Prog) -> List<&2, Fl.Block>:
  Fs.Prog.blocks(p)

# Frames that belong to their home
# --------------------------------
#
# What hoisting needs of a program, and what Prog.is_ok does not say, as no step looks at it before the frame gets its value:
# a block pushes only frames of its own home or of the runtime, with as many values as their blocks take. Each program of the builder
# is so (framed_book.bend).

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

def Atom.is_early(a: Fl.Atom) -> Bool:
  match a:
    case Fl.Atom.loc{i}:
      Bool.not(Nat.is_eq(i, 0n))
    case Fl.Atom.imm{_}:
      True{}

def Atoms.are_early(as: List<&2, Fl.Atom>) -> Bool:
  match as:
    case Nil{}:
      True{}
    case Con{a, rest}:
      Bool.and(Atom.is_early(a), Atoms.are_early(rest))

def Block.is_framed(b: Fl.Block, h: Nt.Home, all: List<&2, Fl.Block>) -> Bool:
  match b:
    case Fl.Block{_, _, _, c}:
      Code.is_framed(c, h, all)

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

def Hoist.late(b: Bool) -> Nat:
  match b:
    case True{}:
      1n
    case False{}:
      0n
