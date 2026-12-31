# sim_call.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../sim_spec.bend as Ss
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./sim_heap.bend as ShQ
import ./sim_val.bend as SvQ
import ./sim_env.bend as SeQ
import ./sim_pt.bend as SpQ
import ./sim_end.bend as SnQ
import ./sim_test.bend as StQ

def exps.nil(+own9: Ow.Own, h: Ss.Here, +ls: List<&2, Nt.Wd>) -> {Nt.State.exps(SsQ.Here.state(own9, h), Nil{}, ls) == Some{Nil{}} : Maybe<&2, List<&2, Nt.Wd>>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      {==}

def exps.con(+own9: Ow.Own, h: Ss.Here, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +ws: List<&2, Nt.Wd>, g1: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  g2: {Nt.State.exps(SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}) -> {Nt.State.exps(SsQ.Here.state(own9, h), Con{e, es}, ls) == Some{Con{w, ws}} : Maybe<&2, List<&2, Nt.Wd>>}:
  match h:
    case Ss.Here{+m, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Ow.state(own9, m, r, g0), e, ls), Some{w}, g1) : {Nt.Wds.cons(_, Nt.State.exps(Ow.state(own9, m, r, g0), es, ls)) == Some{Con{w, ws}} : Maybe<&2, List<&2, Nt.Wd>>}
      %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, Nt.State.exps(Ow.state(own9, m, r, g0), es, ls), Some{ws}, g2) : {Nt.Wds.cons(Some{w}, _) == Some{Con{w, ws}} : Maybe<&2, List<&2, Nt.Wd>>}
      {==}

def exps.one(+own9: Ow.Own, +h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exps(SsQ.Here.state(own9, h), [e], ls) == Some{[w]} : Maybe<&2, List<&2, Nt.Wd>>}:
  exps.con(own9, h, e, Nil{}, ls, w, Nil{}, g, exps.nil(own9, h, ls))
