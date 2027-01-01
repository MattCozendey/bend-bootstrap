# flat: the functions that start a program are few
# ================================================
#
# What they do depends on the kind of main only: a function, a code to run, or no def. So
# there are three programs, and each one is counted.

import Base
import ../../tuning.bend as Tune
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Naive/impl.bend as Nv
import ../../../../Compiler/Face/impl.bend as Fc
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Object/impl.bend as Ob
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Flat/proofs/plain_each.bend as Pe
import ./plain.bend as Pla
import ./spec.bend as prs

# Nv.Book.start, with what the book says of main
def Start.code(g: Maybe<&2, Nv.Sig>) -> Cd.Code:
  Cd.Code.push{Cd.Code.app{False{}, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, [Cd.Atom.loc{0n}], Cd.Code.cut{[Cd.Atom.nil{}], Nv.Out.code(Nv.Ref.out(Pg.Program.name.main(), g))}}

def start.of(+ns: Nm.Trie<Fc.Info>, g: Maybe<&2, Nv.Sig>) -> {Pla.Start.is_light(Ob.Obj.of(Sl.Blocks.each(Fa.Start.flat(Rt.Rt.start(), ns, Start.code(g))))) == True{} : Bool}:
  match g:
    case Some{Nv.Sig.fun{_}}:
      {==}
    case Some{Nv.Sig.run{}}:
      {==}
    case None{}:
      {==}

def funs(+bs: List<&2, Fl.Block>, +e: Pe.Same(~Tune.limits(), bs), h: {Pla.Start.is_light(Ob.Obj.of(Sl.Blocks.each(bs))) == True{} : Bool}) -> {Pla.Start.is_light(Ob.Obj.of(Sl.Home.funs(~Tune.limits(), bs))) == True{} : Bool}:
  %Equal.sym(List<&2, Nt.Fun>, Sl.Home.funs(~Tune.limits(), bs), Sl.Blocks.each(bs), e) : {Pla.Start.is_light(Ob.Obj.of(_)) == True{} : Bool}
  h

def prs.start(sg, ns):
  +g = Nm.Trie.get(Nv.Sig, Pg.Program.name.main(), sg)
  funs(Fa.Start.flat(Rt.Rt.start(), ns, Start.code(g)), Pe.start(~Tune.limits(), Rt.Rt.start(), ns, Start.code(g)), start.of(ns, g))
