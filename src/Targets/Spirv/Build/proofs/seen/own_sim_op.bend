# sim_op.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./own_sim_env.bend as SeQ0
import ../../../../../Compiler/Select/impl.bend as Sl

def op.two(+own9: Ow.Own, h: Ss.Here, +o: Nt.Op, +e: Nt.Exp, +e2: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +y: Nt.Wd, +r: Maybe<&2, Nt.Wd>, g1: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, g2: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e2, ls) == Some{y} : Maybe<&2, Nt.Wd>},
  t: {Nt.Op.run(o, w, y) == r : Maybe<&2, Nt.Wd>}) -> {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.op{o, e, e2}, ls) == r : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r0, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, Ow.state(own9, m, r0, g0), e, ls), Some{w}, g1) : {Nt.Exp.op.run(o, _, Gv9.State.exp(own9, Ow.state(own9, m, r0, g0), e2, ls)) == r : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.State.exp(own9, Ow.state(own9, m, r0, g0), e2, ls), Some{y}, g2) : {Nt.Exp.op.run(o, Some{w}, _) == r : Maybe<&2, Nt.Wd>}
      t

def op.one(+own9: Ow.Own, +h: Ss.Here, +o: Nt.Op, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +r: Maybe<&2, Nt.Wd>, g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, t: {Nt.Op.run(o, w, Nt.Wd.none{}) == r : Maybe<&2, Nt.Wd>}) ->
  {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.op{o, e, Sl.Exp.any()}, ls) == r : Maybe<&2, Nt.Wd>}:
  op.two(own9, h, o, e, Sl.Exp.any(), ls, w, Nt.Wd.none{}, r, g, SeQ0.exp.imm(own9, h, Nt.Wd.none{}, ls), t)
