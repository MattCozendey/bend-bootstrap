# The marks of a program are those of one with a host
# ==================================================
#
# Marks.has_host of ../../Link/proofs/rel.bend: only the mark of a lane says that there is no host, and the compiler gives none.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/kit.bend as Kt
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/forks.bend as Fk
import ../../Code/impl.bend as Cd
import ../../Machine/impl.bend as Ma
import ../../Link/proofs/rel.bend as Re
import ../group.bend as Bg
import ./lanes_bodies.bend as Lb
import ./lanes_homes.bend as Lh
import ./lanes_words.bend as Lw
import ./lanes_program.bend as Pr

# no Mark.at is in front
def and(ms: Re.Marks(), +ns: Re.Marks(), a: {Re.Marks.has_host(ms) == True{} : Bool}, b: {Re.Marks.has_host(ns) == True{} : Bool}) -> {Re.Marks.has_host(Lb.And(ms, ns)) == True{} : Bool}:
  match ms a:
    case Nil{} _:
      b
    case Con{Re.Mark{_, _, _, _}, +rest} a0:
      and(rest, ns, a0, b)
    case Con{Re.Mark.at{_}, +rest} a0:
      and(rest, ns, a0, b)
    case Con{Re.Mark.lane{}, _} a0:
      a0

def words(ws: List<&2, Cd.Word32>, +c: Nt.Fn, +t: Bt.BitTree<Fk.Entry>, +u: Bg.Loud(), +gs: List<&2, Nc.Rejoin>, +r: Re.Marks(), p: {Re.Marks.has_host(r) == True{} : Bool}) -> {Re.Marks.has_host(Lw.Words.marks(ws, c, t, u, gs, r)) == True{} : Bool}:
  match ws:
    case Nil{}:
      p
    case Con{Cd.Word32.fn{_}, Nil{}}:
      p
    case Con{Cd.Word32.k{_}, Nil{}}:
      p
    case Con{Cd.Word32.label{_}, Nil{}}:
      p
    case Con{Cd.Word32.high{_, _}, Nil{}}:
      p
    case Con{Cd.Word32.fn{_}, Con{Cd.Word32.k{_}, rest}}:
      words(rest, c, t, u, gs, r, p)
    case Con{Cd.Word32.fn{_}, Con{Cd.Word32.fn{_}, rest}}:
      words(rest, c, t, u, gs, r, p)
    case Con{Cd.Word32.fn{_}, Con{Cd.Word32.label{_}, rest}}:
      words(rest, c, t, u, gs, r, p)
    case Con{Cd.Word32.fn{_}, Con{Cd.Word32.high{_, _}, rest}}:
      words(rest, c, t, u, gs, r, p)
    case Con{Cd.Word32.k{_}, Con{_, rest}}:
      words(rest, c, t, u, gs, r, p)
    case Con{Cd.Word32.label{_}, Con{_, rest}}:
      words(rest, c, t, u, gs, r, p)
    case Con{Cd.Word32.high{_, _}, Con{_, rest}}:
      words(rest, c, t, u, gs, r, p)

def body(ws: List<&2, Cd.Word32>, +c: Nt.Fn, +t: Bt.BitTree<Fk.Entry>, +u: Bg.Loud(), +gs: List<&2, Nc.Rejoin>, +r: Re.Marks(), p: {Re.Marks.has_host(r) == True{} : Bool}) -> {Re.Marks.has_host(Lw.Body.marks(ws, c, t, u, gs, r)) == True{} : Bool}:
  match ws:
    case Nil{}:
      p
    case Con{_, rest}:
      words(rest, c, t, u, gs, r, p)

def bodies(bs: List<&2, Cd.Body>, +t: Bt.BitTree<Fk.Entry>, +u: Bg.Loud()) -> {Re.Marks.has_host(Lw.Bodies.marks(bs, t, u)) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{+f, _, _, ws}, +rest}:
      body(ws, f, t, u, Fk.Frames.first(t, f), Lw.Bodies.marks(rest, t, u), bodies(rest, t, u))

def homes(hs: List<&2, Lb.Home>) -> {Re.Marks.has_host(Lb.Homes.marks(hs)) == True{} : Bool}:
  match hs:
    case Nil{}:
      {==}
    case Con{Lb.Home{_, +bs, +t, +u}, +rest}:
      and(Lw.Bodies.marks(bs, t, u), Lb.Homes.marks(rest), bodies(bs, t, u), homes(rest))

