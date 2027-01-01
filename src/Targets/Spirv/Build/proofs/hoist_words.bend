# frames in time: the hoisted program holds more words
# ====================================================
#
# The program p here pushes a frame f three times. Each f pushes g when it has its value. In a run of p, a g is there only after its
# f has gone. In the hoisted program all are there together. So there is no law that hoisting takes no more words, as there
# is one for joining (Compiler/Select/proofs/join_spec.bend).

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ./hoist_spec.bend as H

def Home() -> Nt.Home:
  Nt.Home.def{Nt.Side.call{}, Nil{}}

def Fn(u: Nat) -> Nt.Fn:
  Nt.Home.fn(Home(), u)

def L(i: Nat) -> Fl.Atom:
  Fl.Atom.loc{i}

def P() -> Fs.Prog:
  Fs.Prog{[Fl.Block{Nt.Fn.rt{Fs.Prog.start()}, Fl.Way.run{}, 1n, Fl.Code.jump{Fn(0n), [L(0n)]}}], [Fs.Part{Home(), [
    Fl.Block{Fn(0n), Fl.Way.run{}, 1n, Fl.Code.push{Fn(1n), [L(0n)], Fl.Code.push{Fn(1n), [L(0n)], Fl.Code.push{Fn(1n), [L(0n)], Fl.Code.ret{L(0n)}}}}},
    Fl.Block{Fn(1n), Fl.Way.frame{}, 2n, Fl.Code.push{Fn(2n), [L(1n)], Fl.Code.ret{L(0n)}}},
    Fl.Block{Fn(2n), Fl.Way.frame{}, 2n, Fl.Code.ret{L(0n)}}]}]}

def p.is_ok() -> {Bool.and(Fs.Prog.is_ok(P()), H.Prog.is_framed(P())) == True{} : Bool}:
  {==}

def words.old() -> {Fs.Turn.words(30n, H.Old(P()), None{}, Nil{}) == 9n : Nat}:
  {==}

def words.new() -> {Fs.Turn.words(30n, H.New(P()), None{}, Nil{}) == 18n : Nat}:
  {==}
