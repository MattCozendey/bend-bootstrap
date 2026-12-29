# How many labels the plain code asks for: its functions
# ======================================================

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../Link/proofs/object.bend as Oj
import ../../../../Compiler/Flat/proofs/few_names.bend as N
import ./few_object.bend as O
import ../../../../Compiler/Flat/proofs/few_emit.bend as E
import ./few_emit.bend as Few
import ../../../../Compiler/Flat/proofs/few_select.bend as Few1

# Functions
# ---------

def fun.of(m: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +xs: N.Keys(), h: E.Ins.only(c, xs)) -> O.Bodies.only([Em.Fun.put(Sl.Fun.of(m, f, n, c))], xs):
  match m:
    case 0n:
      Few.fun(f, n, c, xs, h)
    case 1n+(+p):
      +ls = {[Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}] : List<&2, Nt.Exp>}
      Few.fun.room(f, n, Nt.Reg.lim(), Nt.Reg.hp(), 1n+p, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n)}, Sl.Exp.locs(n, 0n, ls)}, c, xs, (Unit{}, Few1.locs(n, 0n, ls, xs, (Unit{}, (Unit{}, Unit{})))), h)

def gen.fun(g: Sl.Gen, +f: Nt.Fn, +n: Nat, +xs: N.Keys(), h: Few1.Gen.only(g, xs)) -> O.Bodies.only([Em.Fun.put(Sl.Gen.fun(g, f, n))], xs):
  match g:
    case Sl.Gen{+c, +m}:
      fun.of(m, f, n, c, xs, h)

def block(+f: Nt.Fn, w: Fl.Way, +n: Nat, +c: Fl.Code, +xs: N.Keys(), h: Few1.Code.only(c, xs)) -> O.Bodies.only([Em.Fun.put(Sl.Block.fun(Fl.Block{f, w, n, c}))], xs):
  match w:
    case Fl.Way.run{}:
      +es = Sl.Exp.locs(n, 0n, Nil{})
      gen.fun(Sl.Code.gen(c, Sl.Env.of(es), Nt.Exp.loc{n}, 1n+n), f, 1n+n, xs, Few1.code(c, Sl.Env.of(es), Nt.Exp.loc{n}, 1n+n, xs, Few1.env.of(es, xs, Few1.locs(n, 0n, Nil{}, xs, Unit{})), Unit{}, h))
    case Fl.Way.fun{+d}:
      +es = Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n)
      +m = Sl.Fun.words(d)
      gen.fun(Sl.Code.gen(c, Sl.Env.of(es), Nt.Exp.loc{2n}, m), f, m, xs, Few1.code(c, Sl.Env.of(es), Nt.Exp.loc{2n}, m, xs, Few1.env.of(es, xs, Few1.held(n, Nt.Exp.loc{1n}, 0n, 1n, xs, Unit{})), Unit{}, h))
    case Fl.Way.exp{}:
      +es = Sl.Exp.loads(n, 0n, 1n)
      gen.fun(Sl.Code.gen(c, Sl.Env.of(es), Nt.Exp.loc{1n}, 2n), f, 2n, xs, Few1.code(c, Sl.Env.of(es), Nt.Exp.loc{1n}, 2n, xs, Few1.env.of(es, xs, Few1.loads(n, 0n, 1n, xs)), Unit{}, h))
    case Fl.Way.frame{}:
      +es = Sl.Held.env(n, Nt.Exp.loc{0n}, 1n, 2n)
      +k = {Nt.Exp.load{Nt.Exp.loc{1n}, 1n} : Nt.Exp}
      gen.fun(Sl.Code.gen(c, Sl.Env.of(es), k, 2n), f, 2n, xs, Few1.code(c, Sl.Env.of(es), k, 2n, xs, Few1.env.of(es, xs, Few1.held(n, Nt.Exp.loc{0n}, 1n, 2n, xs, Unit{})), Unit{}, h))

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
      (i, j) = h
      bodies.con(Em.Fun.put(Sl.Block.fun(Fl.Block{f, w, n, c})), Oj.Funs.put(Sl.Blocks.each(rest)), xs, block(f, w, n, c, xs, i), funs(rest, xs, j))
