# sim_begin.bend of Compiler/Select/proofs, with Flow in one block all the time: Ends of sim_spec.bend here. Made by a script

import Base
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../../Compiler/Select/proofs/find.bend as F
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./sim_spec.bend as Ss9
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_begin.bend as Own9
import ./sim_steps.bend as Sb9
import ../../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../../Compiler/Select/proofs/sim_linked.bend as Ln

def begin(m0: Nat, +n: Nat, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Gc.Layout.fine(y), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +f: Nt.Fn, +n0: Nat, +few: Gc.Le(n0, Gc.Roots.most()), +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins,
  +found: {Nt.Fun.find(F.Prog.funs(y, st, ps), f) == Some{Sl.Fun.of(m0, f, n0, c0)} : Maybe<&2, Nt.Fun>}, +ws: List<&2, Nt.Wd>, +len: {Nv.Wds.length(ws) == n0 : Nat}, +xs: Gc.Tree, +pure: Ak.Pure(xs), +holds: Ah.Holds.all(xs, m, new, old, ws), +asks: Gc.Lim.asks(q, xs, m0), +t: Fl.Step, +tight: Gc.Regs.room(r, 0n),
  body: @+p: Nat -> @+h2: Ss.Here -> @+ws2: List<&2, Nt.Wd> -> Ss.Here.live(Ss.Fix{y, q, max, st, ps}, h2) -> Ss.Here.room(h2, m0) -> Ss.Here.all(h2, xs, ws2) -> {Nv.Wds.length(ws2) == n0 : Nat} ->
    Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Sn.Code.steps(Ss.Fix{y, q, max, st, ps}), 1n, p, t, Nt.Ins.run(p, c0, ws2, Ss.Here.state(h2), F.Prog.funs(y, st, ps)))) -> Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, t, Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))):
  match m0:
    case 0n:
      %Equal.sym(Nt.Res, Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)), Nt.Ins.run(n, c0, ws, Ss.Here.state(Ss.Here{m, r, g, new, old}), F.Prog.funs(y, st, ps)), Own9.run.here(m, r, g, new, old, n, c0, ws, F.Prog.funs(y, st, ps), Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)), Own9.fn.run(n, f, n0, c0, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps), Own9.found.none(F.Prog.funs(y, st, ps), f, n0, c0, found), len))) : Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, t, _)
      Sb9.shifted(y, q, max, st, ps, 0n, n, t, Nt.Ins.run(n, c0, ws, Ss.Here.state(Ss.Here{m, r, g, new, old}), F.Prog.funs(y, st, ps)), {==}, body(n, Ss.Here{m, r, g, new, old}, ws, Sh.live.in(y, q, max, st, ps, m, r, g, new, old, live, flats), tight, holds, len))
    case 1n+(+a):
      Sb9.entered(n, y, q, max, st, ps, m, r, g, f, n0, a, c0, ws, xs, t, Ah.enter(y, fine, F.Prog.funs(y, st, ps), Ln.linked(y, st, ps), q, max, m, r, g, new, old, live, flats, f, n0, few, a, small, c0, found, ws, len, xs, pure, holds, asks), body)
