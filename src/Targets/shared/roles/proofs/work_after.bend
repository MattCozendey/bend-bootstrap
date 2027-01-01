# roles: the heap of a helper after a collection
# ==============================================
#
# collect_any.bend says what the memory has after a collection (Ct.New). Here it is the heap with the slots, as main_kept.bend has them (Stand): after
# the collection, after the two low words of Collect.then, and with the cell of a function that waits.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_reach.bend as Rh
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_list.bend as Li
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../slots.bend as Sl
import ../worker.bend as Wo
import ./slots_table.bend as T
import ./talk_held.bend as Th
import ./collect_keeps.bend as Ck
import ./collect_table.bend as Ct2
import ./collect_pure.bend as Cp
import ./collect_talk.bend as Ct
import ./main_kept.bend as Ke
import ./main_mark.bend as Mm
import ./work_then.bend as Wt
import ./work_heap.bend as Wh
import ./state.bend as Sa

def Ws() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Lq() -> Gc.Lim:
  Gc.Lim.none{}

# After the collection
# --------------------

def spans.at(r: Gc.Regs, +m: Ws(), +g: Hp.Eng, +new: Spots(), +old: Spots(), h: Ck.Spans(r)) -> Sa.Spans.at(Ss.Here{m, r, g, new, old}):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h:
      h

# a low word is the same
def low.same(+a: Nat, +c: Nat, +m: Ws(), +n: Ws(), +la: Gc.Le(40n, a), +low: Ck.Lows(Sl.Slots{a, c}, m, n), +j: Nat, +le: Gc.Le(3n+j, 40n)) -> {Nt.Mem.get(n, 2n+j) == Nt.Mem.get(m, 2n+j) : Nt.Wd}:
  Ct2.low.word(Sl.Slots{a, c}, m, n, j, K.le.trans(3n+j, 40n, Nat.add(a, c), le, K.le.trans(40n, a, Nat.add(a, c), la, K.le.add(a, c))), low)

# what the memory has then, with the registers r and the cells cs
def After(+y: Rt.Layout, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +zs: Gc.Tree, +z: Gc.Tree, +ask: Nat, +m1: Ws(), +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +w: Nt.Wd, +b: Nat) -> Data:
  Hp.Ex(Spots(), cs => Hp.Ex(T.Slots(), sl => Gc.And(Ke.Stand(y, Lq(), max, a, c, ss, sl, m, Hp.Regs.keep(r, w), g, Nil{}, cs), Gc.And(Ah.Holds.list(zs, m, Nil{}, cs, b), Gc.And(Ah.Holds(z, m, Nil{}, cs, w),
    Gc.And(Gc.Regs.room(Hp.Regs.keep(r, w), ask), Gc.And(Ck.Lows(Sl.Slots{a, c}, m1, m), Ck.Past(y, r, Gc.Tree.count(zs), b))))))))

def after.of(+y: Rt.Layout, +max: Nat, +a: Nat, +c: Nat, +la: Gc.Le(40n, a), +ss: Th.Seens(), +zs: Gc.Tree, +z: Gc.Tree, +ask: Nat, +m1: Ws(), +g0: Hp.Eng, +em: {Hp.Eng.max(g0) == max : Nat}, +new: Spots(), +old: Spots(), +bot: Ah.Holds(Re.Frames.tree(Nil{}), m1, new, old, Ts.Turn.frame()), +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +w: Nt.Wd, +b: Nat,
  h: Ct.New(y, Sl.Slots{a, c}, m1, g0, zs, z, ss, ask, m, r, g, w, b)) -> After(y, max, a, c, ss, zs, z, ask, m1, m, r, g, w, b):
  (+cs, (+sl, (+fit, (+pg, (+ok, (+gr, ((+room, _), ((sp, _), (+fl, (hx, (hz, (t, (+low, past))))))))))))) = h
  +rk = Hp.Regs.keep(r, w)
  (cs, (sl, ((((({==}, (fit, (pg, En.engine.heap(g, ok)))), ((Unit{}, Unit{}), Equal.trans(Nat, Hp.Eng.max(g), Hp.Eng.max(g0), max, Rh.max.later(g0, g, gr), em))),
    ((%em : Ah.Flats(m, _); fl), (t, (Wh.bottom.move(m1, new, old, m, Nil{}, cs, low.same(a, c, m1, m, la, low, 0n, {==}), low.same(a, c, m1, m, la, low, 1n, {==}), bot), spans.at(rk, m, g, Nil{}, cs, sp))))),
      (hx, (hz, (room, (low, past))))))))

# The two low words
# -----------------

def low.base() -> Ke.Is.low(39n):
  ({==}, ({==}, {==}))

def low.turns() -> Ke.Is.low(35n):
  ({==}, ({==}, {==}))

def two.stand(+y: Rt.Layout, +max: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +ss: Th.Seens(), +sl: T.Slots(), +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +i: Nat, h: Ke.Stand(y, Lq(), max, a, c, ss, sl, m, r, g, new, old)) ->
  Ke.Stand(y, Lq(), max, a, c, ss, sl, Wt.Low(m, Gc.Regs.hp(r), i), r, g, new, old):
  +w1 = {Nt.Wd.adr{Gc.Regs.hp(r)} : Nt.Wd}
  Ke.low.stand(y, Lq(), max, a, c, ss, sl, Nt.Wds.set(m, 39n, w1), r, g, new, old, in, Ke.low.stand(y, Lq(), max, a, c, ss, sl, m, r, g, new, old, in, h, 39n, w1, low.base()), 35n, Nt.Wd.num{1n+i}, low.turns())

def two.keeps(+y: Rt.Layout, +max: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +i: Nat, +live: Hp.Live(y, Lq(), max, r, g, new, old)) -> Ah.Keeps(m, new, old, Wt.Low(m, Gc.Regs.hp(r), i), new, old):
  +w1 = {Nt.Wd.adr{Gc.Regs.hp(r)} : Nt.Wd}
  +m1 = Nt.Wds.set(m, 39n, w1)
  Ah.keeps.trans(m, new, old, m1, new, old, Wt.Low(m, Gc.Regs.hp(r), i), new, old, Ke.low.keeps(y, Lq(), max, a, c, m, r, g, new, old, in, live, 39n, w1, low.base()), Ke.low.keeps(y, Lq(), max, a, c, m1, r, g, new, old, in, live, 35n, Nt.Wd.num{1n+i}, low.turns()))

# the words of the function are where they were
def two.words(+m: Ws(), +hp: Nat, +i: Nat, +n: Nat, +b: Nat, +le: Gc.Le(40n, b)) -> {Hp.Mem.words(n, Wt.Low(m, hp, i), b) == Hp.Mem.words(n, m, b) : Ws()}:
  +m1 = Nt.Wds.set(m, 39n, Nt.Wd.adr{hp})
  Equal.trans(Ws(), Hp.Mem.words(n, Wt.Low(m, hp, i), b), Hp.Mem.words(n, m1, b), Hp.Mem.words(n, m, b), Wt.words.apart(n, m1, 35n, Nt.Wd.num{1n+i}, b, Inr{K.le.trans(36n, 40n, b, {==}, le)}), Wt.words.apart(n, m, 39n, Nt.Wd.adr{hp}, b, Inr{le}))

# and hold its trees
def two.all(+zs: Gc.Tree, +m: Ws(), +new: Spots(), +old: Spots(), +hp: Nat, +i: Nat, +b: Nat, +le: Gc.Le(40n, b), +kp: Ah.Keeps(m, new, old, Wt.Low(m, hp, i), new, old), +h: Ah.Holds.list(zs, m, new, old, b)) -> Ah.Holds.all(zs, Wt.Low(m, hp, i), new, old, Hp.Mem.words(Gc.Tree.count(zs), Wt.Low(m, hp, i), b)):
  +n = Gc.Tree.count(zs)
  +m2 = Wt.Low(m, hp, i)
  %Equal.sym(Ws(), Hp.Mem.words(n, m2, b), Hp.Mem.words(n, m, b), two.words(m, hp, i, n, b, le)) : Ah.Holds.all(zs, m2, new, old, _)
  Ah.keep.all(zs, m, new, old, m2, new, old, kp, Hp.Mem.words(n, m, b), Ah.words.hold(zs, m, new, old, b, h))

# The cell of a function that waits
# ---------------------------------

def cell.all(+b: Nat, +n: Nat, +f: Nt.Fn, +zs: Gc.Tree, +m: Ws(), +new: Spots(), +old: Spots(), +ws: Ws(), h: Ah.Holds.all(zs, m, new, old, ws)) ->
  Ah.Holds.all(Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+n, Nt.Fn.rt{Wo.Code.resume(b, n)}}}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{0n, f}}, zs}}, m, new, old, Wt.Cell(b, n, f, ws)):
  (Inl{({==}, {==})}, (Inl{({==}, {==})}, h))

# what the heap is with the cell of the words ws at Reg.hp
def Kept(+y: Rt.Layout, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +sl: T.Slots(), +b: Nat, +f: Nt.Fn, +zs: Gc.Tree, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Ws()) -> Data:
  +n = Gc.Tree.count(zs)
  +hp = Gc.Regs.hp(r)
  +m2 = Nt.Mem.put(Wt.Cell(b, n, f, ws), m, hp)
  Hp.Ex(Spots(), ns => Hp.Ex(Spots(), os => Gc.And(Ke.Stand(y, Lq(), max, a, c, ss, sl, m2, Hp.Regs.at(r, Nat.add(2n+n, hp)), g, ns, os), Gc.And(Ah.Keeps(m, new, old, m2, ns, os), Ah.Holds(Sa.Stop.cell(b, f, zs), m2, ns, os, Wt.Cell.wd(hp))))))

def cell.kept(+y: Rt.Layout, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +sl: T.Slots(), +b: Nat, +f: Nt.Fn, +zs: Gc.Tree, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Ws(), +len: {Nv.Wds.length(ws) == Gc.Tree.count(zs) : Nat},
  h: Gc.And(Ah.Cell.made(y, Lq(), max, m, r, g, new, old, Nt.Cell.frame{}, Wt.Cell(b, Gc.Tree.count(zs), f, ws), Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Gc.Tree.count(zs), Nt.Fn.rt{Wo.Code.resume(b, Gc.Tree.count(zs))}}}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{0n, f}}, zs}}),
    Ke.Stand(y, Lq(), max, a, c, ss, sl, Nt.Mem.put(Wt.Cell(b, Gc.Tree.count(zs), f, ws), m, Gc.Regs.hp(r)), Ke.Up(r, Wt.Cell(b, Gc.Tree.count(zs), f, ws)), g, Ke.New(y, r, new, Wt.Cell(b, Gc.Tree.count(zs), f, ws)), Ke.Old(y, r, old, Wt.Cell(b, Gc.Tree.count(zs), f, ws))))) -> Kept(y, max, a, c, ss, sl, b, f, zs, m, r, g, new, old, ws):
  ((_, (_, (kp, hw))), st) = h
  +n = Gc.Tree.count(zs)
  +hp = Gc.Regs.hp(r)
  +cw = Wt.Cell(b, n, f, ws)
  +m2 = Nt.Mem.put(cw, m, hp)
  +ns = Ke.New(y, r, new, cw)
  +os = Ke.Old(y, r, old, cw)
  +xs = {Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+n, Nt.Fn.rt{Wo.Code.resume(b, n)}}}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{0n, f}}, zs}} : Gc.Tree}
  (ns, (os, ((%len : Ke.Stand(y, Lq(), max, a, c, ss, sl, m2, Hp.Regs.at(r, Nat.add(2n+_, hp)), g, ns, os); st), (kp, Wh.bit.off(xs, m2, ns, os, hp, True{}, hw)))))

def limit.le(+n: Nat, +few: Gc.Le(n, 40n)) -> Gc.Le(2n+n, Nt.Cell.limit()):
  K.le.trans(2n+n, 42n, Nt.Cell.limit(), L.lin([n], L.P{L.C{2n}, L.V{0n}}, L.C{42n}, [L.F{L.V{0n}, L.C{40n}}], (few, Unit{}), {==}), {==})

# LEMMA: the code makes this cell
def cell.run(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +max: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +ss: Th.Seens(), +sl: T.Slots(), +b: Nat, +f: Nt.Fn, +zs: Gc.Tree, +few: Gc.Le(Gc.Tree.count(zs), 40n), +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Ws(),
  +st: Ke.Stand(y, Lq(), max, a, c, ss, sl, m, r, g, new, old), +all: Ah.Holds.all(zs, m, new, old, ws), +room: Gc.Le(Nat.add(2n+Gc.Tree.count(zs), Gc.Regs.hp(r)), Hp.Regs.lim(r))) -> Kept(y, max, a, c, ss, sl, b, f, zs, m, r, g, new, old, ws):
  +n = Gc.Tree.count(zs)
  +hp = Gc.Regs.hp(r)
  +len = {Cp.all.count(zs, m, new, old, ws, all) : {Nv.Wds.length(ws) == n : Nat}}
  +back = {Equal.sym(Nat, Nv.Wds.length(ws), n, len) : {n == Nv.Wds.length(ws) : Nat}}
  +cw = Wt.Cell(b, n, f, ws)
  +xs = {Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+n, Nt.Fn.rt{Wo.Code.resume(b, n)}}}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{0n, f}}, zs}} : Gc.Tree}
  cell.kept(y, max, a, c, ss, sl, b, f, zs, m, r, g, new, old, ws, len,
    Ke.cell.stand(y, fine, Lq(), max, a, c, ss, sl, m, r, g, new, old, in, st, Nt.Cell.frame{}, cw, xs, cell.all(b, n, f, zs, m, new, old, ws, all),
      (Equal.cong(Nat, Nat, x => 2n+x, n, Nv.Wds.length(ws), back), (K.le.add(2n, n), limit.le(n, few))), (%back : Gc.Le(Nat.add(2n+_, hp), Hp.Regs.lim(r)); room)))
