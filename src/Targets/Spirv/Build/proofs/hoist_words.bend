# frames in time: a run that goes early holds more words
# =======================================================
#
# The program here pushes a frame f three times. Each f pushes g when it has its value. In a run of p a g is there only after its f has
# gone. In a run that goes early all are there together. So there is no law that such a run takes no more words, as there is one for
# joining (Compiler/Select/proofs/join_spec.bend). One that never goes early takes the same.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ./hoist_spec.bend as H
import ./hoist_both.bend as Hb

def Home() -> Nt.Home:
  Nt.Home.def{Nt.Side.call{}, Nil{}}

def Fn(u: Nat) -> Nt.Fn:
  Nt.Home.fn(Home(), u)

def L(i: Nat) -> Fl.Atom:
  Fl.Atom.loc{i}

# f = 1 and g = 2. g is a fork: it saves its value in 3 and calls 4 beside
def P() -> Fs.Prog:
  Fs.Prog{[Fl.Block{Nt.Fn.rt{Fs.Prog.start()}, Fl.Way.run{}, 1n, Fl.Code.jump{Fn(0n), [L(0n)]}}], [Fs.Part{Home(), [
    Fl.Block{Fn(0n), Fl.Way.run{}, 1n, Fl.Code.push{Fn(1n), [L(0n)], Fl.Code.push{Fn(1n), [L(0n)], Fl.Code.push{Fn(1n), [L(0n)], Fl.Code.ret{L(0n)}}}}},
    Fl.Block{Fn(1n), Fl.Way.frame{}, 2n, Fl.Code.push{Fn(2n), [L(1n)], Fl.Code.ret{L(0n)}}},
    Fl.Block{Fn(2n), Fl.Way.frame{}, 2n, Fl.Code.push{Fn(3n), [L(0n)], Fl.Code.jump{Fn(4n), [L(1n)]}}},
    Fl.Block{Fn(3n), Fl.Way.frame{}, 2n, Fl.Code.ret{L(0n)}},
    Fl.Block{Fn(4n), Fl.Way.run{}, 1n, Fl.Code.ret{L(0n)}}]}]}

def p.is_ok() -> {Bool.and(Bool.and(Fs.Prog.is_ok(P()), H.Prog.is_framed(P())), Hb.Prog.is_small(P())) == True{} : Bool}:
  {==}

# the most words in the states of a run (Fs.Run.words) that goes early in each step, or never
def words(n: Nat, +go: Bool, s: Fl.Step) -> Nat:
  match n s:
    case 1n+m Fl.Step.next{+t}:
      Nat.max(Fs.State.words(t), words(m, go, Fl.State.step(Hb.New(P(), go), t)))
    case _ _:
      0n

def first() -> Fl.Step:
  Fl.Step.next{Fs.Turn.start(None{}, Nil{})}

def words.old() -> Nat:
  Fs.Turn.words(60n, H.Old(P()), None{}, Nil{})

def never() -> {words(60n, False{}, first()) == words.old() : Nat}:
  {==}

def early() -> {Nat.is_lt(words.old(), words(60n, True{}, first())) == True{} : Bool}:
  {==}
