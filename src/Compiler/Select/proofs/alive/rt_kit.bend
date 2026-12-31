# rt_kit.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_spec.bend as SsQ
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../sim_spec.bend as Ss
import ../../../Native/impl.bend as Nt
import ../rt_kit.bend as Me9
import ../sim_heap.bend as Sh
import ../../../Native/proofs/view.bend as Nv
import ./sim_heap.bend as ShQ
import ../sim_run.bend as Sr
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K

def gives.eq(-x: Ss.Fix, -a: Nat, -h: Ss.Here, -z: Gc.Tree, -r: Nt.Res, -q: Nt.Res, e: {r == q : Nt.Res}, g: SsQ.Gives(x, a, h, z, q)) -> SsQ.Gives(x, a, h, z, r):
  %Equal.sym(Nt.Res, r, q, e) : SsQ.Gives(x, a, h, z, _)
  g

def gives.old(+x: Ss.Fix, +a: Nat, +h: Ss.Here, +z: Gc.Tree, +w: Nt.Wd, live: SsQ.Here.live(x, h), holds: Ss.Here.holds(h, z, w)) -> SsQ.Gives(x, a, h, z, Nt.Res.ret{w, Ss.Here.state(h)}):
  (w, (h, ({==}, (live, (Me9.after.up(a, h, h, Sh.after.refl(h)), holds)))))

def gives.after(-x: Ss.Fix, +a: Nat, +b: Nat, +h: Ss.Here, +k: Ss.Here, -z: Gc.Tree, -r: Nt.Res, one: Ss.Here.after(a, h, k), g: SsQ.Gives(x, b, k, z, r)) -> SsQ.Gives(x, Nat.add(a, b), h, z, r):
  (+w, (+j, (e, (live, (two, holds))))) = g
  (w, (j, (e, (live, (Me9.after.join(a, b, h, k, j, one, two), holds)))))

def Cell.go(+x: Ss.Fix, +b: Nat, +n: Nat, +t: Nt.Cell, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +z: Gc.Tree) -> Type:
  @+w: Nt.Wd -> @+k: Ss.Here -> SsQ.Here.live(x, k) -> Ss.Here.after(Nv.Wds.length(ws), h, k) -> Ss.Here.holds(k, Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs}, w) ->
    SsQ.Gives(x, b, k, z, Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(k), Ss.Fix.fs(x)))

def cell.goes(+x: Ss.Fix, +b: Nat, +n: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +z: Gc.Tree,
  exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, made: ShQ.Made.here(x, h, t, ws, zs), go: Cell.go(x, b, n, t, c, ls, h, ws, zs, z)) ->
  SsQ.Gives(x, Nat.add(Nv.Wds.length(ws), b), h, z, Nt.Ins.run(n, Nt.Ins.cell{t, es, c}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  (+w, (+k, (e, (live, (+after, holds))))) = made
  gives.eq(x, Nat.add(Nv.Wds.length(ws), b), h, z, Nt.Ins.run(n, Nt.Ins.cell{t, es, c}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(k), Ss.Fix.fs(x)),
    Sr.run.cell(n, t, es, c, ls, Ss.Here.state(h), Ss.Fix.fs(x), ws, w, Ss.Here.state(k), exps, e), gives.after(x, Nv.Wds.length(ws), b, h, k, z, Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(k), Ss.Fix.fs(x)), after, go(w, k, live, after, holds)))

def cell.last(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +n: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.live(x, h), +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +z: Gc.Tree,
  exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, all: Ss.Here.all(h, zs, ws), shape: Hp.Cell.shape(t, ws), room: Ss.Here.room(h, Nv.Wds.length(ws)),
  +tree: {Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs} == z : Gc.Tree}, get: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(ls, w), i) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  SsQ.Gives(x, Nv.Wds.length(ws), h, z, Nt.Ins.run(n, Nt.Ins.cell{t, es, Nt.Ins.ret{Nt.Exp.loc{i}}}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  %K.add.zero(Nv.Wds.length(ws)) : SsQ.Gives(x, _, h, z, Nt.Ins.run(n, Nt.Ins.cell{t, es, Nt.Ins.ret{Nt.Exp.loc{i}}}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
  cell.goes(x, 0n, n, t, es, Nt.Ins.ret{Nt.Exp.loc{i}}, ls, h, ws, zs, z, exps, ShQ.cell(x, fine, h, live, t, ws, zs, all, shape, room),
    +w => +k => +live2 => +after => +holds => gives.eq(x, 0n, k, z, Nt.Ins.run(n, Nt.Ins.ret{Nt.Exp.loc{i}}, Nt.Wds.snoc(ls, w), Ss.Here.state(k), Ss.Fix.fs(x)), Nt.Res.ret{w, Ss.Here.state(k)},
      Sr.run.ret(n, Nt.Exp.loc{i}, Nt.Wds.snoc(ls, w), Ss.Here.state(k), Ss.Fix.fs(x), w, Me9.exp.loc(k, i, Nt.Wds.snoc(ls, w), w, get(w))), gives.old(x, 0n, k, z, w, live2, (%tree : Ss.Here.holds(k, _, w); holds : Ss.Here.holds(k, z, w)))))
