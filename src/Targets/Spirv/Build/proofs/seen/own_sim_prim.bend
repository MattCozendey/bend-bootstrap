# sim_prim.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ

def if.exp(+own9: Ow.Own, c: Bool, h: Ss.Here, +o: Nt.Test, +e1: Nt.Exp, +e2: Nt.Exp, +env: Sl.Env, +y1: Fl.Atom, +y2: Fl.Atom, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, t: {Gv9.State.test(own9, SsQ.Here.state(own9, h), o, e1, e2, ls) == Some{c} : Maybe<&2, Bool>},
  g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Sl.Atom.exp(env, Fl.Pick.atom(c, y1, y2)), ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.if{o, e1, e2, Sl.Atom.exp(env, y1), Sl.Atom.exp(env, y2)}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match c h:
    case True{} Ss.Here{+m, +r0, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Bool>, Gv9.State.test(own9, Ow.state(own9, m, r0, g0), o, e1, e2, ls), Some{True{}}, t) : {Nt.Exp.if.run(_, Gv9.State.exp(own9, Ow.state(own9, m, r0, g0), Sl.Atom.exp(env, y1), ls), Gv9.State.exp(own9, Ow.state(own9, m, r0, g0), Sl.Atom.exp(env, y2), ls)) == Some{w} : Maybe<&2, Nt.Wd>}
      g
    case False{} Ss.Here{+m, +r0, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Bool>, Gv9.State.test(own9, Ow.state(own9, m, r0, g0), o, e1, e2, ls), Some{False{}}, t) : {Nt.Exp.if.run(_, Gv9.State.exp(own9, Ow.state(own9, m, r0, g0), Sl.Atom.exp(env, y1), ls), Gv9.State.exp(own9, Ow.state(own9, m, r0, g0), Sl.Atom.exp(env, y2), ls)) == Some{w} : Maybe<&2, Nt.Wd>}
      g
