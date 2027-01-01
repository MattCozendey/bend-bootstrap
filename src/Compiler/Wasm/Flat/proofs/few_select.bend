# How many labels the plain code asks for: its functions
# ======================================================

import Base
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../../../Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../Link/proofs/object.bend as Oj
import ../../../Flat/proofs/few_names.bend as N
import ./few_object.bend as O
import ../../../Flat/proofs/few_emit.bend as E
import ./few_emit.bend as Few
import ../../../Flat/proofs/few_select.bend as Few1

# Functions
# ---------

def fun.of(m: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +xs: N.Keys(), h: E.Ins.only(c, xs)) -> O.Bodies.only([Em.Fun.put(Sl.Fun.of(m, f, n, c))], xs):
  match m:
    case 0n:
      Few.fun(f, n, c, xs, h)
    case 1n+(+p):
      +ls = {[Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}] : List<&2, Nt.Exp>}
      Few.fun.room(f, n, Nt.Reg.lim(), Nt.Reg.hp(), 1n+p, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n)}, Sl.Exp.locs(n, 0n, ls)}, c, xs, (Unit{}, Few1.locs(n, 0n, ls, xs, (Unit{}, (Unit{}, Unit{})))), h)

def bodies.con(b: Em.Body, -rest: List<&2, Em.Body>, -xs: N.Keys(), h: O.Bodies.only([b], xs), g: O.Bodies.only(rest, xs)) -> O.Bodies.only(Con{b, rest}, xs):
  match b:
    case Em.Body{_, _, _}:
      (i, _) = h
      (i, g)

# FACT: the functions of blocks name only labels of xs when the blocks do
def funs(bs: List<&2, Fl.Block>, +xs: N.Keys(), h: Few1.Blocks.only(bs, xs)) -> O.Bodies.only(Oj.Funs.put(Sl.Blocks.each(bs)), xs):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      (h1, h2) = h
      bodies.con(Em.Fun.put(Sl.Block.fun(Fl.Block{f, w, n, c})), Oj.Funs.put(Sl.Blocks.each(rest)), xs, Few1.block(g => O.Bodies.only([Em.Fun.put(g)], xs), f, w, n, c, xs, h1, m => +j => +i => hi => fun.of(m, f, j, i, xs, hi)), funs(rest, xs, h2))
