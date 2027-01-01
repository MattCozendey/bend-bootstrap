# rt_kit.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_sim_spec.bend as SsQTz
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/rt_kit.bend as MeTz
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ./told_own_sim_heap.bend as ShQTz
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Shared/proofs/kit.bend as K

def gives.eq(+own9: Ow.Own, -x: Ss.Fix, -a: Nat, -h: Ss.Here, -z: Gc.Tree, -r: Nt.Res, -q: Nt.Res, e: {r == q : Nt.Res}, g: SsQTz.Gives(own9, x, a, h, z, q)) -> SsQTz.Gives(own9, x, a, h, z, r):
  %Equal.sym(Nt.Res, r, q, e) : SsQTz.Gives(own9, x, a, h, z, _)
  g

def gives.old(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, +z: Gc.Tree, +w: Nt.Wd, live: SsQTz.Here.live(own9, x, h), holds: SsQ.Here.holds(own9, h, z, w)) -> SsQTz.Gives(own9, x, a, h, z, Nt.Res.ret{w, SsQ.Here.state(own9, h)}):
  (w, (h, ({==}, (live, (MeTz.after.up(own9, a, h, h, ShQ.after.refl(own9, h)), holds)))))

def gives.after(+own9: Ow.Own, -x: Ss.Fix, +a: Nat, +b: Nat, +h: Ss.Here, +k: Ss.Here, -z: Gc.Tree, -r: Nt.Res, one: SsQ.Here.after(own9, a, h, k), g: SsQTz.Gives(own9, x, b, k, z, r)) -> SsQTz.Gives(own9, x, Nat.add(a, b), h, z, r):
  (+w, (+j, (e, (live, (two, holds))))) = g
  (w, (j, (e, (live, (MeTz.after.join(own9, a, b, h, k, j, one, two), holds)))))

def Cell.go(+own9: Ow.Own, +x: Ss.Fix, +b: Nat, +n: Nat, +t: Nt.Cell, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +z: Gc.Tree) -> Type:
  @+w: Nt.Wd -> @+k: Ss.Here -> SsQTz.Here.live(own9, x, k) -> SsQ.Here.after(own9, Nv.Wds.length(ws), h, k) -> SsQ.Here.holds(own9, k, Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs}, w) ->
    SsQTz.Gives(own9, x, b, k, z, Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, k), Ss.Fix.fs(x)))

def cell.goes(+own9: Ow.Own, +x: Ss.Fix, +b: Nat, +n: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +z: Gc.Tree,
  exps: {Nt.State.exps(SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, made: ShQTz.Made.here(own9, x, h, t, ws, zs), go: Cell.go(own9, x, b, n, t, c, ls, h, ws, zs, z)) ->
  SsQTz.Gives(own9, x, Nat.add(Nv.Wds.length(ws), b), h, z, Nt.Ins.run(n, Nt.Ins.cell{t, es, c}, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x))):
  (+w, (+k, (e, (live, (+after, holds))))) = made
  gives.eq(own9, x, Nat.add(Nv.Wds.length(ws), b), h, z, Nt.Ins.run(n, Nt.Ins.cell{t, es, c}, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, k), Ss.Fix.fs(x)),
    Sr.run.cell(n, t, es, c, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x), ws, w, SsQ.Here.state(own9, k), exps, e), gives.after(own9, x, Nv.Wds.length(ws), b, h, k, z, Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, k), Ss.Fix.fs(x)), after, go(w, k, live, after, holds)))

def cell.last(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +z: Gc.Tree,
  exps: {Nt.State.exps(SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, all: SsQ.Here.all(own9, h, zs, ws), +fr9: Ow.Fresh(own9, t, zs), shape: Hp.Cell.shape(t, ws), room: Ss.Here.room(h, Nv.Wds.length(ws)),
  +tree: {Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs} == z : Gc.Tree}, get: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(ls, w), i) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  SsQTz.Gives(own9, x, Nv.Wds.length(ws), h, z, Nt.Ins.run(n, Nt.Ins.cell{t, es, Nt.Ins.ret{Nt.Exp.loc{i}}}, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x))):
  %K.add.zero(Nv.Wds.length(ws)) : SsQTz.Gives(own9, x, _, h, z, Nt.Ins.run(n, Nt.Ins.cell{t, es, Nt.Ins.ret{Nt.Exp.loc{i}}}, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x)))
  cell.goes(own9, x, 0n, n, t, es, Nt.Ins.ret{Nt.Exp.loc{i}}, ls, h, ws, zs, z, exps, ShQTz.cell(own9, x, fine, h, live, t, ws, zs, all, fr9, shape, room),
    +w => +k => +live2 => +after => +holds => gives.eq(own9, x, 0n, k, z, Nt.Ins.run(n, Nt.Ins.ret{Nt.Exp.loc{i}}, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, k), Ss.Fix.fs(x)), Nt.Res.ret{w, SsQ.Here.state(own9, k)},
      Sr.run.ret(n, Nt.Exp.loc{i}, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, k), Ss.Fix.fs(x), w, MeTz.exp.loc(own9, k, i, Nt.Wds.snoc(ls, w), w, get(w))), gives.old(own9, x, 0n, k, z, w, live2, (%tree : SsQ.Here.holds(own9, k, _, w); holds : SsQ.Here.holds(own9, k, z, w)))))
