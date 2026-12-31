# The marks of lanes_program.bend say of no jump that it has a mark
# ==================================================================
#
# A CASE, for each program. Marks of ./lanes_program.bend has the flags of the headers alone. Marks.on of ../../Link/proofs/rel.bend asks for a Mark.at in front of them, else a body has
# plain jumps. But ../group.bend marks each jump of a def to a def. So `Loaded` there gives the link these marks with
# a Mark.at in front: with Marks alone it was false of a program with such a jump.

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
def Plain(ms: Re.Marks()) -> Bool:
  match ms:
    case Con{Re.Mark.at{_}, _}:
      False{}
    case _:
      True{}

def and(ms: Re.Marks(), +ns: Re.Marks(), a: {Plain(ms) == True{} : Bool}, b: {Plain(ns) == True{} : Bool}) -> {Plain(Lb.And(ms, ns)) == True{} : Bool}:
  match ms a:
    case Nil{} _:
      b
    case Con{Re.Mark{_, _, _, _}, _} _:
      {==}
    case Con{Re.Mark.at{_}, _} a0:
      a0
    case Con{Re.Mark.lane{}, _} _:
      {==}

def words(ws: List<&2, Cd.Word32>, +c: Nt.Fn, +t: Bt.BitTree<Fk.Entry>, +u: Bg.Loud(), +gs: List<&2, Nc.Rejoin>, +r: Re.Marks(), p: {Plain(r) == True{} : Bool}) -> {Plain(Lw.Words.marks(ws, c, t, u, gs, r)) == True{} : Bool}:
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
    case Con{Cd.Word32.fn{_}, Con{Cd.Word32.k{_}, _}}:
      {==}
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

def body(ws: List<&2, Cd.Word32>, +c: Nt.Fn, +t: Bt.BitTree<Fk.Entry>, +u: Bg.Loud(), +gs: List<&2, Nc.Rejoin>, +r: Re.Marks(), p: {Plain(r) == True{} : Bool}) -> {Plain(Lw.Body.marks(ws, c, t, u, gs, r)) == True{} : Bool}:
  match ws:
    case Nil{}:
      p
    case Con{_, rest}:
      words(rest, c, t, u, gs, r, p)

def bodies(bs: List<&2, Cd.Body>, +t: Bt.BitTree<Fk.Entry>, +u: Bg.Loud()) -> {Plain(Lw.Bodies.marks(bs, t, u)) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{+f, _, _, ws}, +rest}:
      body(ws, f, t, u, Fk.Frames.first(t, f), Lw.Bodies.marks(rest, t, u), bodies(rest, t, u))

def homes(hs: List<&2, Lb.Home>) -> {Plain(Lb.Homes.marks(hs)) == True{} : Bool}:
  match hs:
    case Nil{}:
      {==}
    case Con{Lb.Home{_, +bs, +t, +u}, +rest}:
      and(Lw.Bodies.marks(bs, t, u), Lb.Homes.marks(rest), bodies(bs, t, u), homes(rest))

def off(ms: Re.Marks(), +f: Nt.Fn, p: {Plain(ms) == True{} : Bool}) -> {Re.Marks.on(Re.Marks.at(ms, f)) == False{} : Bool}:
  match ms p:
    case Nil{} _:
      {==}
    case Con{Re.Mark{_, _, _, _}, _} _:
      {==}
    case Con{Re.Mark.lane{}, _} _:
      {==}
    case Con{Re.Mark.at{+g}, +rest} p0:
      Kt.ff({Re.Marks.on(Re.Marks.at(Con{Re.Mark.at{g}, rest}, f)) == False{} : Bool}, p0)

# FACT: with the marks of Loaded, no body of the program has a marked jump, whatever the program is
def no_jump(+y: Rt.Layout, +st: Pr.Blocks(), +ps: List<&2, Fs.Part>, +f: Nt.Fn) -> {Re.Marks.on(Re.Marks.at(Pr.Marks(y, st, ps), f)) == False{} : Bool}:
  off(Pr.Marks(y, st, ps), f, homes(Pr.Homes(ps, y, st)))

# FACT: but the compiler puts a mark on a jump to a def
def marked(+s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat) -> {Bg.Op.to(Ma.Op.jump{}, Cd.Word32.fn{Nt.Fn.def{s, k, u}}, True{}) == Bg.Op.to(Ma.Op.jump{}, Cd.Word32.fn{Nt.Fn.def{s, k, u}}, False{}) : Ma.Op} -> Empty:
  h => Kt.ff(Empty, Equal.cong(Ma.Op, Bool, o => U32.is_eq(Ma.Op.number(o), Ma.Op.number(Bg.Op.to(Ma.Op.jump{}, Cd.Word32.fn{Nt.Fn.def{s, k, u}}, False{}))), Bg.Op.to(Ma.Op.jump{}, Cd.Word32.fn{Nt.Fn.def{s, k, u}}, True{}), Bg.Op.to(Ma.Op.jump{}, Cd.Word32.fn{Nt.Fn.def{s, k, u}}, False{}), h))
