# The first lane says what it owes: the lemma
# ===============================================
#
# As ./lanes_rest_tasks_law.bend, when the turn writes only halves that no task reads, whatever they say: the word may be 2, and a task may want its record.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots_act.bend as Ba
import ./lanes_rest.bend as Re
import ./lanes_rest_tasks.bend as Tk
import ./lanes_rest_waits.bend as Wa
import ./lanes_rest_walk.bend as Wk
import ./lanes_said_walk.bend as Wks
import ./lanes_rest_tasks_law.bend as Old
import ./lanes_said_off.bend as Pf

def of(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), cs: S.Cells, cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +us: Re.Tasks(), +o: Nat, +said: Re.Nats(), +hw: Gc.Le(wd, 64n), +bk: Wa.Bank(r),
  +way: Pf.Pays(N.Prog.two(g), u), +mi: Re.Links.miss(ls), +de: Tk.Dealt(g, N.Other(r), cs, u), +re: N.Cells.real(N.Prog.layout(g), u, cs), +hs: Pf.Recs.off(rs, List.append(&2, Nat, S.Tasks.owns(Re.Tasks.but(us, l)), S.Tasks.wants(Re.Tasks.but(us, l)))), a: N.Tasks.now.far(nr, Re.Tasks.but(us, l), N.Turn{g, q, s, r, e, wd}, o, said, cs, u)) ->
  N.Tasks.now.far(nr, Re.Tasks.but(us, l), N.Turn{g, q, s, r, e, wd}, o, said, cs2, w):
  match cs cs2 st way re de a:
    case S.Cells{+m, +shown, +ns, +ss} S.Cells{+k, +shown2, +ns2, +ss2} +st +way +re +de a:
      +ts = Re.Tasks.but(us, l)
      +ids = List.append(&2, Nat, S.Tasks.owns(ts), S.Tasks.wants(ts))
      Wks.walk(nr, ts, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, q, s, r, e, wd, o, said, hw, bk, way, (st, (mi, de)), Wk.setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, st, re), Old.fits(us, l, Wk.in.left(S.Tasks.owns(ts), S.Tasks.wants(ts), ids, Wk.in.all(ids))), a)

