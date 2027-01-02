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
import ../../../../Shared/proofs/split.bend as By

# Functions
# ---------

# FACT: the functions of blocks name only labels of xs when the blocks do
def funs(bs: List<&2, Fl.Block>, +xs: N.Keys(), h: Few1.Blocks.only(bs, xs)) -> O.Bodies.only(Oj.Funs.put(Sl.Blocks.each(bs)), xs):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      (h1, h2) = h
      {\{Em.Body: _ => _ => _ => \{Tuple: i2 => _ => (i2, funs(rest, xs, h2)); \{}}; \{}} : @b2: Em.Body -> @h3: O.Bodies.only([b2], xs) -> O.Bodies.only(Con{b2, Oj.Funs.put(Sl.Blocks.each(rest))}, xs)}(Em.Fun.put(Sl.Block.fun(Fl.Block{f, w, n, c})), Few1.block(g => O.Bodies.only([Em.Fun.put(g)], xs), f, w, n, c, xs, h1, m => +j => +i => +hi => By.nat(m, m2 => O.Bodies.only([Em.Fun.put(Sl.Fun.of(m2, f, j, i))], xs), Few.fun(f, j, i, xs, hi), +p => (+ls = {[Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}] : List<&2, Nt.Exp>}; Few.fun.room(f, j, Nt.Reg.lim(), Nt.Reg.hp(), 1n+p, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(j)}, Sl.Exp.locs(j, 0n, ls)}, i, xs, (Unit{}, Few1.locs(j, 0n, ls, xs, (Unit{}, (Unit{}, Unit{})))), hi)))))
