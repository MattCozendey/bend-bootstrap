# walk_new.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./own_sim_call.bend as ScQ0
import ./own_sim_array.bend as ArQ0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ

def new.exps(+own9: Ow.Own, +h: Ss.Here, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +wk: Nt.Wd) -> {Gv9.State.exps(own9, SsQ.Here.state(own9, h), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], [w0, w1, w2, wk]) == Some{[w1, w2]} : Maybe<&2, List<&2, Nt.Wd>>}:
  ScQ0.exps.con(own9, h, Nt.Exp.loc{1n}, [Nt.Exp.loc{2n}], [w0, w1, w2, wk], w1, [w2], ArQ0.loc.exp(own9, h, 1n, [w0, w1, w2, wk], w1, {==}), ScQ0.exps.one(own9, h, Nt.Exp.loc{2n}, [w0, w1, w2, wk], w2, ArQ0.loc.exp(own9, h, 2n, [w0, w1, w2, wk], w2, {==})))
