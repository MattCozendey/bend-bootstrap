# rt_kit.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../rt_kit.bend as Me9
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../../../../Shared/proofs/kit.bend as K
import ../sim_heap.bend as Sh
import ../../../Native/impl.bend as Nt
import ./sim_heap.bend as ShQ
import ../../../Native/proofs/view.bend as Nv
import ../sim_run.bend as Sr
import ../rel.bend as Re

def after.join(+own9: Ow.Own, +a: Nat, +b: Nat, h: Ss.Here, k: Ss.Here, j: Ss.Here, one: SsQ.Here.after(own9, a, h, k), two: SsQ.Here.after(own9, b, k, j)) -> SsQ.Here.after(own9, Nat.add(a, b), h, j):
  match h k j one two:
    case Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+n, +s, +i, +new2, +old2} Ss.Here{+o, +t, +u, +new3, +old3} Tuple{ka, Tuple{ga, Tuple{+c, Tuple{+ra, la}}}} Tuple{kb, Tuple{gb, Tuple{+d, Tuple{rb, lb}}}}:
      (Ow.keeps.trans(own9, m, new, old, n, new2, old2, o, new3, old3, ka, kb), (Ah.asked.trans(g, i, u, ga, gb), (d,
        (Equal.trans(Gc.Regs, t, Hp.Regs.at(s, d), Hp.Regs.at(r, d), rb, (%Equal.sym(Gc.Regs, s, Hp.Regs.at(r, c), ra) : {Hp.Regs.at(_, d) == Hp.Regs.at(r, d) : Gc.Regs}; Me9.at.twice(r, c, d) : {Hp.Regs.at(s, d) == Hp.Regs.at(r, d) : Gc.Regs})),
          Me9.sum.le(a, b, Gc.Regs.hp(r), c, d, la, (%Me9.at.hp(r, c) : Gc.Le(d, Nat.add(b, _)); %ra : Gc.Le(d, Nat.add(b, Gc.Regs.hp(_))); lb : Gc.Le(d, Nat.add(b, c))))))))

def after.up(+own9: Ow.Own, +a: Nat, h: Ss.Here, k: Ss.Here, one: SsQ.Here.after(own9, 0n, h, k)) -> SsQ.Here.after(own9, a, h, k):
  match h k one:
    case Ss.Here{_, +r, _, _, _} Ss.Here{_, _, _, _, _} Tuple{keeps, Tuple{e, Tuple{+b, Tuple{s, l}}}}:
      (keeps, (e, (b, (s, K.le.trans(b, Gc.Regs.hp(r), Nat.add(a, Gc.Regs.hp(r)), l, Sh.le.up(a, Gc.Regs.hp(r)))))))

def gives.eq(+own9: Ow.Own, -x: Ss.Fix, -a: Nat, -h: Ss.Here, -z: Gc.Tree, -r: Nt.Res, -q: Nt.Res, e: {r == q : Nt.Res}, g: SsQ.Gives(own9, x, a, h, z, q)) -> SsQ.Gives(own9, x, a, h, z, r):
  %Equal.sym(Nt.Res, r, q, e) : SsQ.Gives(own9, x, a, h, z, _)
  g

def gives.old(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, +z: Gc.Tree, +w: Nt.Wd, live: SsQ.Here.live(own9, x, h), holds: SsQ.Here.holds(own9, h, z, w)) -> SsQ.Gives(own9, x, a, h, z, Nt.Res.ret{w, Ss.Here.state(h)}):
  (w, (h, ({==}, (live, (after.up(own9, a, h, h, ShQ.after.refl(own9, h)), holds)))))

def gives.after(+own9: Ow.Own, -x: Ss.Fix, +a: Nat, +b: Nat, +h: Ss.Here, +k: Ss.Here, -z: Gc.Tree, -r: Nt.Res, one: SsQ.Here.after(own9, a, h, k), g: SsQ.Gives(own9, x, b, k, z, r)) -> SsQ.Gives(own9, x, Nat.add(a, b), h, z, r):
  (+w, (+j, (e, (live, (two, holds))))) = g
  (w, (j, (e, (live, (after.join(own9, a, b, h, k, j, one, two), holds)))))

def Cell.go(+own9: Ow.Own, +x: Ss.Fix, +b: Nat, +n: Nat, +t: Nt.Cell, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +z: Gc.Tree) -> Type:
  @+w: Nt.Wd -> @+k: Ss.Here -> SsQ.Here.live(own9, x, k) -> SsQ.Here.after(own9, Nv.Wds.length(ws), h, k) -> SsQ.Here.holds(own9, k, Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs}, w) ->
    SsQ.Gives(own9, x, b, k, z, Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(k), Ss.Fix.fs(x)))

def cell.goes(+own9: Ow.Own, +x: Ss.Fix, +b: Nat, +n: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +z: Gc.Tree,
  exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, made: ShQ.Made.here(own9, x, h, t, ws, zs), go: Cell.go(own9, x, b, n, t, c, ls, h, ws, zs, z)) ->
  SsQ.Gives(own9, x, Nat.add(Nv.Wds.length(ws), b), h, z, Nt.Ins.run(n, Nt.Ins.cell{t, es, c}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  (+w, (+k, (e, (live, (+after, holds))))) = made
  gives.eq(own9, x, Nat.add(Nv.Wds.length(ws), b), h, z, Nt.Ins.run(n, Nt.Ins.cell{t, es, c}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(k), Ss.Fix.fs(x)),
    Sr.run.cell(n, t, es, c, ls, Ss.Here.state(h), Ss.Fix.fs(x), ws, w, Ss.Here.state(k), exps, e), gives.after(own9, x, Nv.Wds.length(ws), b, h, k, z, Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(k), Ss.Fix.fs(x)), after, go(w, k, live, after, holds)))

def cell.last(+own9: Ow.Own, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +z: Gc.Tree,
  exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, all: SsQ.Here.all(own9, h, zs, ws), shape: Hp.Cell.shape(t, ws), room: Ss.Here.room(h, Nv.Wds.length(ws)),
  +tree: {Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs} == z : Gc.Tree}, get: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(ls, w), i) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  SsQ.Gives(own9, x, Nv.Wds.length(ws), h, z, Nt.Ins.run(n, Nt.Ins.cell{t, es, Nt.Ins.ret{Nt.Exp.loc{i}}}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  %K.add.zero(Nv.Wds.length(ws)) : SsQ.Gives(own9, x, _, h, z, Nt.Ins.run(n, Nt.Ins.cell{t, es, Nt.Ins.ret{Nt.Exp.loc{i}}}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
  cell.goes(own9, x, 0n, n, t, es, Nt.Ins.ret{Nt.Exp.loc{i}}, ls, h, ws, zs, z, exps, ShQ.cell(own9, x, fine, h, live, t, ws, zs, all, shape, room),
    +w => +k => +live2 => +after => +holds => gives.eq(own9, x, 0n, k, z, Nt.Ins.run(n, Nt.Ins.ret{Nt.Exp.loc{i}}, Nt.Wds.snoc(ls, w), Ss.Here.state(k), Ss.Fix.fs(x)), Nt.Res.ret{w, Ss.Here.state(k)},
      Sr.run.ret(n, Nt.Exp.loc{i}, Nt.Wds.snoc(ls, w), Ss.Here.state(k), Ss.Fix.fs(x), w, Me9.exp.loc(k, i, Nt.Wds.snoc(ls, w), w, get(w))), gives.old(own9, x, 0n, k, z, w, live2, (%tree : SsQ.Here.holds(own9, k, _, w); holds : SsQ.Here.holds(own9, k, z, w)))))

def all.two(+own9: Ow.Own, h: Ss.Here, -y: Gc.Tree, -z: Gc.Tree, -v: Nt.Wd, -w: Nt.Wd, a: SsQ.Here.holds(own9, h, y, v), b: SsQ.Here.holds(own9, h, z, w)) -> SsQ.Here.all(own9, h, Re.Pair.trees(y, z), [v, w]):
  match h:
    case Ss.Here{_, _, _, _, _}:
      (a, (b, Unit{}))

def ptr.alt(+own9: Ow.Own, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +j: Nat, +uj: Bool, o: Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, zs}, m, Nt.Wd.ptr{t, d, j, uj}), Ow.Cell(own9, t, d, zs, m, new, old, Nt.Wd.ptr{t, d, j, uj}))) -> Ow.Cell(own9, t, d, zs, m, new, old, Nt.Wd.ptr{t, d, j, uj}):
  match o:
    case Inl{Tuple{_, Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+u, Tuple{e, _}}}}}}}:
      K.ft(Ow.Cell(own9, t, d, zs, m, new, old, Nt.Wd.ptr{t, d, j, uj}), Equal.cong(Nt.Wd, Bool, w => Me9.Is.ptr(w), Nt.Wd.ptr{t, d, j, uj}, Nt.Wd.arr{a, s, k, u}, e))
    case Inr{c}:
      c

def ptr.cell(+own9: Ow.Own, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +j: Nat, +uj: Bool, h: Ow.Holds(own9, Gc.Tree.cell{t, d, zs}, m, new, old, Nt.Wd.ptr{t, d, j, uj})) -> Ow.Cell(own9, t, d, zs, m, new, old, Nt.Wd.ptr{t, d, j, uj}):
  ptr.alt(own9, t, d, zs, m, new, old, j, uj, Ow.open(own9, t, d, zs, m, new, old, Nt.Wd.ptr{t, d, j, uj}, h))
