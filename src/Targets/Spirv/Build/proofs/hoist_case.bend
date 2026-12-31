# frames in time: a program for which Turns.follow of hoist_spec.bend is false
# ===========================================================================
#
# Prog.hoist keeps each block and adds the new ones, and no block of p names a new one. So a turn of Prog.hoist(p) from its start
# never enters a new block: it pushes f without the g below it. Turns.follow says that this g is there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../group.bend as Gb
import ./hoist_spec.bend as H

def Home() -> Nt.Home:
  Nt.Home.def{Nt.Side.call{}, Nil{}}

def Fn(u: Nat) -> Nt.Fn:
  Nt.Home.fn(Home(), u)

def L(i: Nat) -> Fl.Atom:
  Fl.Atom.loc{i}

# f = 1 waits and pushes g = 2 first. g is a fork: it saves its value in 3 and calls 4 beside
def P() -> Fs.Prog:
  Fs.Prog{[Fl.Block{Nt.Fn.rt{Fs.Prog.start()}, Fl.Way.run{}, 1n, Fl.Code.jump{Fn(0n), [L(0n)]}}], [Fs.Part{Home(), [
    Fl.Block{Fn(0n), Fl.Way.run{}, 1n, Fl.Code.push{Fn(1n), [L(0n)], Fl.Code.jump{Fn(4n), [L(0n)]}}},
    Fl.Block{Fn(1n), Fl.Way.frame{}, 2n, Fl.Code.push{Fn(2n), [L(1n)], Fl.Code.ret{L(0n)}}},
    Fl.Block{Fn(2n), Fl.Way.frame{}, 2n, Fl.Code.push{Fn(3n), [L(0n)], Fl.Code.jump{Fn(4n), [L(1n)]}}},
    Fl.Block{Fn(3n), Fl.Way.frame{}, 2n, Fl.Code.ret{L(0n)}},
    Fl.Block{Fn(4n), Fl.Way.run{}, 1n, Fl.Code.ret{L(0n)}}]}]}

def p.is_ok() -> {Fs.Prog.is_ok(P()) == True{} : Bool}:
  {==}

def p.is_framed() -> {H.Prog.is_framed(P()) == True{} : Bool}:
  {==}

# the block 1 is hoisted
def p.at() -> {H.Prog.at(P(), Fn(1n)) == Some{Gb.Hoist{Fn(1n), Fn(2n), [L(1n)]}} : Maybe<&2, Gb.Hoist>}:
  {==}

# how many frames wait after the state of a step
def Step.deep(s: Fl.Step) -> Nat:
  match s:
    case Fl.Step.next{Fl.State{_, _, fs}}:
      List.length(&2, Fl.Frame, fs)
    case _:
      0n

def Step.hoisted(s: Fl.Step) -> Nat:
  match s:
    case Fl.Step.next{Fl.State{_, _, fs}}:
      List.length(&2, Fl.Frame, H.Frames.hoist(P(), fs))
    case _:
      0n

# what Follows says of the numbers of the frames
def deep(+a: Fl.Step, +b: Fl.Step, s: Fl.State, t: Fl.State, ea: {a == Fl.Step.next{s} : Fl.Step}, eb: {b == Fl.Step.next{t} : Fl.Step}, m: H.Moved(P(), s, t)) -> {Step.hoisted(a) == Step.deep(b) : Nat}:
  match s t:
    case Fl.State{+c, +e, +fs} Fl.State{+d, +u, +gs}:
      (_, (_, +x)) = m
      %Equal.sym(Fl.Step, a, Fl.Step.next{Fl.State{c, e, fs}}, ea) : {Step.hoisted(_) == Step.deep(b) : Nat}
      %Equal.sym(Fl.Step, b, Fl.Step.next{Fl.State{d, u, gs}}, eb) : {List.length(&2, Fl.Frame, H.Frames.hoist(P(), fs)) == Step.deep(_) : Nat}
      Equal.cong(List<&2, Fl.Frame>, Nat, y => List.length(&2, Fl.Frame, y), H.Frames.hoist(P(), fs), gs, x)

def Old(+n: Nat) -> Fl.Step:
  H.Goes(n, H.Old(P()), None{}, Nil{})

def New(+n: Nat) -> Fl.Step:
  H.Goes(n, H.New(P()), None{}, Nil{})

# the numbers of frames of the hoisted program, for the state s of p
def state(s: Fl.Step, z: Fl.State) -> Fl.State:
  match s:
    case Fl.Step.next{t}:
      t
    case _:
      z

def More(+s: Fl.State) -> Nat:
  H.Frames.more(P(), H.State.frames(s))

# after 3 steps, and after 4, the frame 1 waits in p. In the new program it waits alone, or is gone
def early(+s: Fl.State, +t: Fl.State, +ea: {Old(3n) == Fl.Step.next{s} : Fl.Step}, eb: {New(Nat.add(More(s), 3n)) == Fl.Step.next{t} : Fl.Step}, m: H.Moved(P(), s, t)) -> Empty:
  +es = {Equal.cong(Fl.Step, Fl.State, x => state(x, s), Old(3n), Fl.Step.next{s}, ea) : {state(Old(3n), s) == s : Fl.State}}
  +e2 = {(%Equal.sym(Fl.State, state(Old(3n), s), s, es) : {New(Nat.add(More(_), 3n)) == Fl.Step.next{t} : Fl.Step}; eb) : {New(4n) == Fl.Step.next{t} : Fl.Step}}
  K.zero.succ(Empty, 0n, Equal.cong(Nat, Nat, x => Nat.sub(2n, x), 2n, 1n, deep(Old(3n), New(4n), s, t, ea, e2, m)))

def late(+s: Fl.State, +t: Fl.State, +ea: {Old(4n) == Fl.Step.next{s} : Fl.Step}, eb: {New(Nat.add(More(s), 4n)) == Fl.Step.next{t} : Fl.Step}, m: H.Moved(P(), s, t)) -> Empty:
  +es = {Equal.cong(Fl.Step, Fl.State, x => state(x, s), Old(4n), Fl.Step.next{s}, ea) : {state(Old(4n), s) == s : Fl.State}}
  +e2 = {(%Equal.sym(Fl.State, state(Old(4n), s), s, es) : {New(Nat.add(More(_), 4n)) == Fl.Step.next{t} : Fl.Step}; eb) : {New(5n) == Fl.Step.next{t} : Fl.Step}}
  K.zero.succ(Empty, 1n, Equal.cong(Nat, Nat, x => Nat.sub(2n, x), 2n, 0n, deep(Old(4n), New(5n), s, t, ea, e2, m)))

def both(l: Bool, +s: Fl.State, +t: Fl.State, ea: {Old(Nat.add(H.Hoist.late(l), 3n)) == Fl.Step.next{s} : Fl.Step}, eb: {New(Nat.add(More(s), Nat.add(H.Hoist.late(l), 3n))) == Fl.Step.next{t} : Fl.Step}, m: H.Moved(P(), s, t)) -> Empty:
  match l:
    case False{}:
      early(s, t, ea, eb, m)
    case True{}:
      late(s, t, ea, eb, m)

def no(h: H.Follows(P(), Old(3n), 3n, None{}, Nil{})) -> Empty:
  (+l, (+s, (+t, (ea, (eb, m))))) = h
  both(l, s, t, ea, eb, m)

# FACT: the text of Turns.follow is false
def follow.no(h: H.Turns.follow()) -> Empty:
  no(h(P())(p.is_ok())(p.is_framed())(None{})(Nil{})(3n))
