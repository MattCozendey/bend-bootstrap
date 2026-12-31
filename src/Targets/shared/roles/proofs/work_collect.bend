# roles: a helper collects
# ========================
#
# The proof of Law of work_room.bend: the code before the collection (Wt.first.exp), the collection with any number of steps (collect_any.bend), and the
# code after it (Wt.then.run). work_after.bend has the heap in between.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sel
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_cells.bend as Ce
import ../../../../Compiler/Runtime/proofs/gc_core.bend as Co2
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wri
import ../../../../Compiler/Runtime/proofs/gc_steps.bend as Sg
import ../../../../Compiler/Runtime/proofs/gc_locals.bend as Lo
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../slots.bend as Sl
import ../collect.bend as Co
import ../main.bend as Ma
import ../worker.bend as Wo
import ./slots_table.bend as T
import ./talk_held.bend as Th
import ./collect_run.bend as Cr
import ./collect_mid.bend as Cm
import ./collect_does.bend as Cd
import ./collect_keeps.bend as Ck
import ./collect_role.bend as Cl
import ./collect_pure.bend as Cp
import ./collect_talk.bend as Ct
import ./collect_work.bend as Cw
import ./collect_any.bend as Ca
import ./code_hole.bend as Ho
import ./main_kept.bend as Ke
import ./main_mark.bend as Mm
import ./work_counts.bend as Wk
import ./work_then.bend as Wt
import ./work_heap.bend as Wh
import ./work_after.bend as Wa
import ./work_room.bend as Wr
import ./state.bend as Sa

def Ws() -> Data:
  List<&2, Nt.Wd>

# the helper, by its parts
def The(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +b: Nat, +sa: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog) -> Sa.Role:
  Sa.Role{Ss.Fix{y, Wa.Lq(), max, st, ps}, gs, b, Sl.Slots{sa, c}, cs, pg}

# The low words
# -------------

# the words that say which calls there are, and how many are done, are in n as in m; and the call made k words up to here
def Same.low(+m: Ws(), +n: Ws(), +k: Nat) -> Data:
  Gc.And(Wk.Same(m, n, 32n), Gc.And(Wk.Same(m, n, 33n), Gc.And(Wk.Same(m, n, 36n), Gc.And(Wk.Same(m, n, 37n), Gc.And(Wk.Same(m, n, 34n), {Nt.Mem.get(n, 38n) == Nt.Wd.num{k} : Nt.Wd})))))

def Mem.first(+m: Ws(), +k: Nat) -> Ws():
  Nt.Wds.set(m, 38n, Nt.Wd.num{k})

# from the code before the collection to that after it
def low.on(+sa: Nat, +c: Nat, +m1: Ws(), +m3: Ws(), +la: Gc.Le(40n, sa), +low: Ck.Lows(Sl.Slots{sa, c}, m1, m3), +hp: Nat, +i: Nat, +j: Nat, +le: Gc.Le(3n+j, 40n), +n9: {Nat.is_eq(39n, 2n+j) == False{} : Bool}, +n5: {Nat.is_eq(35n, 2n+j) == False{} : Bool}) -> Wk.Same(m1, Wt.Low(m3, hp, i), 2n+j):
  +m = Nt.Wds.set(m3, 39n, Nt.Wd.adr{hp})
  Equal.trans(Nt.Wd, Nt.Mem.get(Wt.Low(m3, hp, i), 2n+j), Nt.Mem.get(m, 2n+j), Nt.Mem.get(m1, 2n+j), Me.get.other(m, 35n, 2n+j, Nt.Wd.num{1n+i}, n5),
    Equal.trans(Nt.Wd, Nt.Mem.get(m, 2n+j), Nt.Mem.get(m3, 2n+j), Nt.Mem.get(m1, 2n+j), Me.get.other(m3, 39n, 2n+j, Nt.Wd.adr{hp}, n9), Wa.low.same(sa, c, m1, m3, la, low, j, le)))

def low.from(+m: Ws(), +k: Nat, +n: Ws(), +i: Nat, +ne: {Nat.is_eq(38n, i) == False{} : Bool}, +h: Wk.Same(Mem.first(m, k), n, i)) -> Wk.Same(m, n, i):
  Equal.trans(Nt.Wd, Nt.Mem.get(n, i), Nt.Mem.get(Mem.first(m, k), i), Nt.Mem.get(m, i), h, Me.get.other(m, 38n, i, Nt.Wd.num{k}, ne))

def low.four(+m: Ws(), +k: Nat, +sa: Nat, +c: Nat, +m3: Ws(), +la: Gc.Le(40n, sa), +low: Ck.Lows(Sl.Slots{sa, c}, Mem.first(m, k), m3), +hp: Nat, +i: Nat) -> Same.low(m, Wt.Low(m3, hp, i), k):
  +m1 = Mem.first(m, k)
  +n = Wt.Low(m3, hp, i)
  (low.from(m, k, n, 32n, {==}, low.on(sa, c, m1, m3, la, low, hp, i, 30n, {==}, {==}, {==})), (low.from(m, k, n, 33n, {==}, low.on(sa, c, m1, m3, la, low, hp, i, 31n, {==}, {==}, {==})), (low.from(m, k, n, 36n, {==}, low.on(sa, c, m1, m3, la, low, hp, i, 34n, {==}, {==}, {==})),
    (low.from(m, k, n, 37n, {==}, low.on(sa, c, m1, m3, la, low, hp, i, 35n, {==}, {==}, {==})), (low.from(m, k, n, 34n, {==}, low.on(sa, c, m1, m3, la, low, hp, i, 32n, {==}, {==}, {==})),
      Equal.trans(Nt.Wd, Nt.Mem.get(n, 38n), Nt.Mem.get(m1, 38n), Nt.Wd.num{k}, low.on(sa, c, m1, m3, la, low, hp, i, 36n, {==}, {==}, {==}), Me.get.same(m, 38n, Nt.Wd.num{k})))))))

def is.low(+i: Nat, +a: Gc.Le(4n, i), +b: {Nat.is_eq(31n, i) == False{} : Bool}, +c: Gc.Le(1n+i, 40n)) -> Ke.Is.low(i):
  (a, (b, c))

# a new cell leaves them
def low.cell(+y: Rt.Layout, +max: Nat, +sa: Nat, +c: Nat, +in: Ke.Slots.in(y, sa, c), +m0: Ws(), +k: Nat, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Wa.Spots(), +old: Wa.Spots(), +live: Hp.Live(y, Wa.Lq(), max, r, g, new, old), +ws: Ws(), h: Same.low(m0, m, k)) -> Same.low(m0, Nt.Mem.put(ws, m, Gc.Regs.hp(r)), k):
  (+h2, (+h3, (+h6, (+h7, (+h4, +h8))))) = h
  +n = Nt.Mem.put(ws, m, Gc.Regs.hp(r))
  (Equal.trans(Nt.Wd, Nt.Mem.get(n, 32n), Nt.Mem.get(m, 32n), Nt.Mem.get(m0, 32n), Ke.cell.low(y, Wa.Lq(), max, sa, c, m, r, g, new, old, in, live, ws, 32n, is.low(32n, {==}, {==}, {==})), h2),
    (Equal.trans(Nt.Wd, Nt.Mem.get(n, 33n), Nt.Mem.get(m, 33n), Nt.Mem.get(m0, 33n), Ke.cell.low(y, Wa.Lq(), max, sa, c, m, r, g, new, old, in, live, ws, 33n, is.low(33n, {==}, {==}, {==})), h3),
      (Equal.trans(Nt.Wd, Nt.Mem.get(n, 36n), Nt.Mem.get(m, 36n), Nt.Mem.get(m0, 36n), Ke.cell.low(y, Wa.Lq(), max, sa, c, m, r, g, new, old, in, live, ws, 36n, is.low(36n, {==}, {==}, {==})), h6),
        (Equal.trans(Nt.Wd, Nt.Mem.get(n, 37n), Nt.Mem.get(m, 37n), Nt.Mem.get(m0, 37n), Ke.cell.low(y, Wa.Lq(), max, sa, c, m, r, g, new, old, in, live, ws, 37n, is.low(37n, {==}, {==}, {==})), h7),
          (Equal.trans(Nt.Wd, Nt.Mem.get(n, 34n), Nt.Mem.get(m, 34n), Nt.Mem.get(m0, 34n), Ke.cell.low(y, Wa.Lq(), max, sa, c, m, r, g, new, old, in, live, ws, 34n, is.low(34n, {==}, {==}, {==})), h4),
            Equal.trans(Nt.Wd, Nt.Mem.get(n, 38n), Nt.Mem.get(m, 38n), Nt.Wd.num{k}, Ke.cell.low(y, Wa.Lq(), max, sa, c, m, r, g, new, old, in, live, ws, 38n, is.low(38n, {==}, {==}, {==})), h8))))))

# What the helper keeps
# ---------------------

def made.of(run: List<&2, Th.Call>, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Wa.Spots(), +old: Wa.Spots(), +k: Nat, +sm: Wt.Small(k), +e: {Nt.Mem.get(m, 38n) == Nt.Wd.num{k} : Nt.Wd}) -> Sa.Made.at(run, Ss.Here{m, r, g, new, old}):
  match run:
    case Nil{}:
      Unit{}
    case Con{_, _}:
      (k, (e, sm))

def keeps.of(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +b: Nat, +sa: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +m0: Ws(), +k: Nat, +sm: Wt.Small(k), +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Wa.Spots(), +old: Wa.Spots(), +ss: Th.Seens(), +sl: T.Slots(), h: Ke.Stand(y, Wa.Lq(), max, sa, c, ss, sl, m, r, g, new, old), low: Same.low(m0, m, k), +has: Th.Worker.has(t, cs, run, ds, qs, ss, m0)) ->
  Sa.Work.keeps(The(y, max, st, ps, gs, b, sa, c, cs, pg), t, run, ds, qs, Ss.Here{m, r, g, new, old}):
  (_, (_, (table, floor))) = h
  (+h2, (+h3, (+h6, (+h7, (_, +h8))))) = low
  (made.of(run, m, r, g, new, old, k, sm, h8), (ss, ((sl, table), (Wk.has.keep(t, cs, run, ds, qs, ss, m0, m, h2, h3, h6, h7, has), floor))))

# Rooms
# -----

def room.is(r: Gc.Regs, +n: Nat, h: Gc.Regs.room(r, n)) -> Gc.Le(Nat.add(n, Gc.Regs.hp(r)), Hp.Regs.lim(r)):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h:
      h

def room.of(r: Gc.Regs, +n: Nat, h: Gc.Le(Nat.add(n, Gc.Regs.hp(r)), Hp.Regs.lim(r))) -> Gc.Regs.room(r, n):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h:
      h

def room.less(+r: Gc.Regs, +n: Nat, +a: Nat, h: Gc.Regs.room(r, Nat.add(n, a))) -> Gc.Regs.room(r, a):
  +le = {room.is(r, Nat.add(n, a), h) : Gc.Le(Nat.add(Nat.add(n, a), Gc.Regs.hp(r)), Hp.Regs.lim(r))}
  room.of(r, a, L.lin([n, a, Gc.Regs.hp(r), Hp.Regs.lim(r)], L.P{L.V{1n}, L.V{2n}}, L.V{3n}, [L.F{L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.V{3n}}], (le, Unit{}), {==}))

def room.zero(+r: Gc.Regs, +a: Nat, h: Gc.Regs.room(r, a)) -> Gc.Regs.room(r, 0n):
  +le = {room.is(r, a, h) : Gc.Le(Nat.add(a, Gc.Regs.hp(r)), Hp.Regs.lim(r))}
  room.of(r, 0n, K.le.trans(Gc.Regs.hp(r), Nat.add(a, Gc.Regs.hp(r)), Hp.Regs.lim(r), L.le.up(a, Gc.Regs.hp(r)), le))

# the room that is left past the cell
def room.cell(r: Gc.Regs, +p: Nat, h: Gc.Le(p, Hp.Regs.lim(r))) -> Gc.Regs.room(Hp.Regs.at(r, p), 0n):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h:
      h

def next.at(r: Gc.Regs, +p: Nat, +m: Ws(), +g: Hp.Eng, +new: Wa.Spots(), +old: Wa.Spots(), +z: Gc.Tree, h: Ah.Holds(z, m, new, old, Gc.Regs.next(r))) -> Sa.Next.holds(Ss.Here{m, Hp.Regs.at(r, p), g, new, old}, z):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h:
      h

def next.is(r: Gc.Regs, +m: Ws(), +g: Hp.Eng, +new: Wa.Spots(), +old: Wa.Spots(), +z: Gc.Tree, h: Ah.Holds(z, m, new, old, Gc.Regs.next(r))) -> Sa.Next.holds(Ss.Here{m, r, g, new, old}, z):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h:
      h

def next.of(r: Gc.Regs, +m: Ws(), +g: Hp.Eng, +new: Wa.Spots(), +old: Wa.Spots(), +z: Gc.Tree, h: Sa.Next.holds(Ss.Here{m, r, g, new, old}, z)) -> Ah.Holds(z, m, new, old, Gc.Regs.next(r)):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h:
      h

def next.keep(r: Gc.Regs, +w: Nt.Wd) -> {Gc.Regs.next(Hp.Regs.keep(r, w)) == w : Nt.Wd}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

# How it ends
# -----------

def fuel.of(+x: Nat, +q: Nat) -> Wr.Fuel(Gc.Steps(x), 1n+q, q):
  (K.le.lt(q, 1n+q, K.le.refl(1n+q)), L.lin([q, Nat.double(Nat.double(Nat.mul(x, Nt.Page.words())))], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{64n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==}))

def same.done(-m: Ws(), -n: Ws(), -k: Nat, h: Same.low(m, n, k)) -> Wk.Same(m, n, 34n):
  (_, (_, (_, (_, (e, _))))) = h
  e

# f goes on with its words
def goes.of(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +b: Nat, +sa: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +f: Nt.Fn, +zs: Gc.Tree, +m0: Ws(), +k: Nat, +sm: Wt.Small(k), +z: Gc.Tree, +hd: Sa.Dones.tree(ds, vs, z), +few: Gc.Lt(List.length(&2, Th.Call, ds), Wo.Done.most()), +e34: {Nt.Mem.get(m0, 34n) == Nt.Wd.num{List.length(&2, Th.Call, ds)} : Nt.Wd}, +ss: Th.Seens(), +has: Th.Worker.has(t, cs, run, ds, qs, ss, m0),
  +in: Ke.Slots.in(y, sa, c), +m3: Ws(), +r: Gc.Regs, +g: Hp.Eng, +os: Wa.Spots(), +sl: T.Slots(), +i: Nat, +lt: Gc.Lt(1n+i, Wo.Turns.most()), +bw: Nat, +lb: Gc.Le(40n, bw), +a: Nat, +low: Same.low(m0, Wt.Low(m3, Gc.Regs.hp(r), i), k),
  +sd: Ke.Stand(y, Wa.Lq(), max, sa, c, ss, sl, m3, r, g, Nil{}, os), +hl: Ah.Holds.list(zs, m3, Nil{}, os, bw), +hz: Ah.Holds(z, m3, Nil{}, os, Gc.Regs.next(r)), +room: Gc.Regs.room(r, a), +q: Nat, +e: Nt.Res,
  +run1: {e == Gc.Wd.run(q, Nt.Wd.hdr{0n, f}, Hp.Mem.words(Gc.Tree.count(zs), Wt.Low(m3, Gc.Regs.hp(r), i), bw), Cr.St(Wt.Low(m3, Gc.Regs.hp(r), i), r, g), gs) : Nt.Res}) -> Wr.Goes(The(y, max, st, ps, gs, b, sa, c, cs, pg), t, run, ds, vs, qs, f, zs, a, 1n+q, e):
  +hp = Gc.Regs.hp(r)
  +m4 = Wt.Low(m3, hp, i)
  +live = {Ke.st.live(y, Wa.Lq(), max, sa, c, ss, sl, m3, r, g, Nil{}, os, sd) : Hp.Live(y, Wa.Lq(), max, r, g, Nil{}, os)}
  +kp = {Wa.two.keeps(y, max, sa, c, in, m3, r, g, Nil{}, os, i, live) : Ah.Keeps(m3, Nil{}, os, m4, Nil{}, os)}
  +s4 = {Wa.two.stand(y, max, sa, c, in, ss, sl, m3, r, g, Nil{}, os, i, sd) : Ke.Stand(y, Wa.Lq(), max, sa, c, ss, sl, m4, r, g, Nil{}, os)}
  +h4 = {Ss.Here{m4, r, g, Nil{}, os} : Ss.Here}
  (Hp.Mem.words(Gc.Tree.count(zs), m4, bw), (h4, (q, (run1, (fuel.of(max, q), (room, ((hp, (Equal.trans(Nt.Wd, Nt.Mem.get(m4, 39n), Nt.Mem.get(Nt.Wds.set(m3, 39n, Nt.Wd.adr{hp}), 39n), Nt.Wd.adr{hp}, Me.get.other(Nt.Wds.set(m3, 39n, Nt.Wd.adr{hp}), 35n, 39n, Nt.Wd.num{1n+i}, {==}), Me.get.same(m3, 39n, Nt.Wd.adr{hp})), K.le.refl(hp))),
    (keeps.of(y, max, st, ps, gs, b, sa, c, cs, pg, t, run, ds, vs, qs, m0, k, sm, m4, r, g, Nil{}, os, ss, sl, s4, low, has), ((z, (hd, next.is(r, m4, g, Nil{}, os, z, Ah.keep(z, m3, Nil{}, os, m4, Nil{}, os, kp, Gc.Regs.next(r), hz)))),
      (((((live, Ke.st.flats(y, Wa.Lq(), max, sa, c, ss, sl, m4, r, g, Nil{}, os, s4)), room.zero(r, a, room)), Wa.two.all(zs, m3, Nil{}, os, hp, i, bw, lb, kp, hl))),
        ((Equal.trans(Nt.Wd, Nt.Mem.get(m4, 34n), Nt.Mem.get(m0, 34n), Nt.Wd.num{List.length(&2, Th.Call, ds)}, same.done(m0, m4, k, low), e34), few), (1n+i, (Me.get.same(Nt.Wds.set(m3, 39n, Nt.Wd.adr{hp}), 35n, Nt.Wd.num{1n+i}), lt)))))))))))))

# the step ends with f in a cell
def stops.kept(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +b: Nat, +sa: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +f: Nt.Fn, +zs: Gc.Tree, +m0: Ws(), +k: Nat, +sm: Wt.Small(k), +z: Gc.Tree, +hd: Sa.Dones.tree(ds, vs, z), +few: Gc.Lt(List.length(&2, Th.Call, ds), Wo.Done.most()), +e34: {Nt.Mem.get(m0, 34n) == Nt.Wd.num{List.length(&2, Th.Call, ds)} : Nt.Wd}, +ss: Th.Seens(), +has: Th.Worker.has(t, cs, run, ds, qs, ss, m0),
  +sl: T.Slots(), +m4: Ws(), +r: Gc.Regs, +g: Hp.Eng, +os: Wa.Spots(), +ws: Ws(), +hz: Ah.Holds(z, m4, Nil{}, os, Gc.Regs.next(r)), +room: Gc.Le(Nat.add(2n+Gc.Tree.count(zs), Gc.Regs.hp(r)), Hp.Regs.lim(r)), +low: Same.low(m0, Nt.Mem.put(Wt.Cell(b, Gc.Tree.count(zs), f, ws), m4, Gc.Regs.hp(r)), k), +q: Nat, +e: Nt.Res,
  +run1: {e == Gc.Fn.run(q, Nt.Fn.rt{Wo.Code.finish(b)}, [Wt.Cell.wd(Gc.Regs.hp(r))], Cr.St(Nt.Mem.put(Wt.Cell(b, Gc.Tree.count(zs), f, ws), m4, Gc.Regs.hp(r)), Hp.Regs.at(r, Nat.add(2n+Gc.Tree.count(zs), Gc.Regs.hp(r))), g), gs) : Nt.Res},
  h: Wa.Kept(y, max, sa, c, ss, sl, b, f, zs, m4, r, g, Nil{}, os, ws)) -> Wr.Stops(The(y, max, st, ps, gs, b, sa, c, cs, pg), t, run, ds, vs, qs, f, zs, 1n+q, e):
  (+ns, (+o2, (+s5, (+kp, hw)))) = h
  +n = Gc.Tree.count(zs)
  +hp = Gc.Regs.hp(r)
  +p = Nat.add(2n+n, hp)
  +m5 = Nt.Mem.put(Wt.Cell(b, n, f, ws), m4, hp)
  +r5 = Hp.Regs.at(r, p)
  (Wt.Cell.wd(hp), (Ss.Here{m5, r5, g, ns, o2}, (q, (run1, (fuel.of(max, q), (keeps.of(y, max, st, ps, gs, b, sa, c, cs, pg, t, run, ds, vs, qs, m0, k, sm, m5, r5, g, ns, o2, ss, sl, s5, low, has),
    ((z, (hd, next.at(r, p, m5, g, ns, o2, z, Ah.keep(z, m4, Nil{}, os, m5, ns, o2, kp, Gc.Regs.next(r), hz)))),
      ((((Ke.st.live(y, Wa.Lq(), max, sa, c, ss, sl, m5, r5, g, ns, o2, s5), Ke.st.flats(y, Wa.Lq(), max, sa, c, ss, sl, m5, r5, g, ns, o2, s5)), room.cell(r, p, room)), hw),
        (Equal.trans(Nt.Wd, Nt.Mem.get(m5, 34n), Nt.Mem.get(m0, 34n), Nt.Wd.num{List.length(&2, Th.Call, ds)}, same.done(m0, m5, k, low), e34), few)))))))))

def stops.of(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +b: Nat, +sa: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +f: Nt.Fn, +zs: Gc.Tree, +m0: Ws(), +k: Nat, +sm: Wt.Small(k), +z: Gc.Tree, +hd: Sa.Dones.tree(ds, vs, z), +few: Gc.Lt(List.length(&2, Th.Call, ds), Wo.Done.most()), +e34: {Nt.Mem.get(m0, 34n) == Nt.Wd.num{List.length(&2, Th.Call, ds)} : Nt.Wd}, +ss: Th.Seens(), +has: Th.Worker.has(t, cs, run, ds, qs, ss, m0),
  +fine: Gc.Layout.fine(y), +in: Ke.Slots.in(y, sa, c), +small: Gc.Le(Gc.Tree.count(zs), 40n), +m3: Ws(), +r: Gc.Regs, +g: Hp.Eng, +os: Wa.Spots(), +sl: T.Slots(), +i: Nat, +bw: Nat, +lb: Gc.Le(40n, bw), +low: Same.low(m0, Wt.Low(m3, Gc.Regs.hp(r), i), k),
  +sd: Ke.Stand(y, Wa.Lq(), max, sa, c, ss, sl, m3, r, g, Nil{}, os), +hl: Ah.Holds.list(zs, m3, Nil{}, os, bw), +hz: Ah.Holds(z, m3, Nil{}, os, Gc.Regs.next(r)), +room: Gc.Le(Nat.add(2n+Gc.Tree.count(zs), Gc.Regs.hp(r)), Hp.Regs.lim(r)), +q: Nat, +e: Nt.Res,
  +run1: {e == Gc.Fn.run(q, Nt.Fn.rt{Wo.Code.finish(b)}, [Wt.Cell.wd(Gc.Regs.hp(r))], Cr.St(Nt.Mem.put(Wt.Cell(b, Gc.Tree.count(zs), f, Hp.Mem.words(Gc.Tree.count(zs), Wt.Low(m3, Gc.Regs.hp(r), i), bw)), Wt.Low(m3, Gc.Regs.hp(r), i), Gc.Regs.hp(r)), Hp.Regs.at(r, Nat.add(2n+Gc.Tree.count(zs), Gc.Regs.hp(r))), g), gs) : Nt.Res}) -> Wr.Stops(The(y, max, st, ps, gs, b, sa, c, cs, pg), t, run, ds, vs, qs, f, zs, 1n+q, e):
  +n = Gc.Tree.count(zs)
  +hp = Gc.Regs.hp(r)
  +m4 = Wt.Low(m3, hp, i)
  +ws = Hp.Mem.words(n, m4, bw)
  +live = {Ke.st.live(y, Wa.Lq(), max, sa, c, ss, sl, m3, r, g, Nil{}, os, sd) : Hp.Live(y, Wa.Lq(), max, r, g, Nil{}, os)}
  +kp = {Wa.two.keeps(y, max, sa, c, in, m3, r, g, Nil{}, os, i, live) : Ah.Keeps(m3, Nil{}, os, m4, Nil{}, os)}
  +s4 = {Wa.two.stand(y, max, sa, c, in, ss, sl, m3, r, g, Nil{}, os, i, sd) : Ke.Stand(y, Wa.Lq(), max, sa, c, ss, sl, m4, r, g, Nil{}, os)}
  stops.kept(y, max, st, ps, gs, b, sa, c, cs, pg, t, run, ds, vs, qs, f, zs, m0, k, sm, z, hd, few, e34, ss, has, sl, m4, r, g, os, ws, Ah.keep(z, m3, Nil{}, os, m4, Nil{}, os, kp, Gc.Regs.next(r), hz), room, low.cell(y, max, sa, c, in, m0, k, m4, r, g, Nil{}, os, live, Wt.Cell(b, n, f, ws), low), q, e, run1,
    Wa.cell.run(y, fine, max, sa, c, in, ss, sl, b, f, zs, small, m4, r, g, Nil{}, os, ws, s4, Wa.two.all(zs, m3, Nil{}, os, hp, i, bw, lb, kp, hl), room))

# The code before the collection
# ------------------------------

def is.eq(+a: Nat, +b: Nat, +e: {b == a : Nat}) -> {Nat.is_eq(a, b) == True{} : Bool}:
  %Equal.sym(Nat, b, a, e) : {Nat.is_eq(a, _) == True{} : Bool}
  K.eq.refl(a)

def Then(+b: Nat, +n: Nat) -> Nt.Ins:
  Wo.Collect.then(Wo.Code.alloc(b), n, Rt.L(4n+n))

def Found(+b: Nat, +s: Sl.Slots, +fs: Cr.Fs(), +n: Nat) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Sel.Rt.collect(n)}) == Some{Co.Fun.collect(Wo.Code.alloc(b), s, n => Wo.Collect.room(n), c => Wo.Collect.first(c), a => n => x => Wo.Collect.then(a, n, x), n)} : Maybe<&2, Nt.Fun>}

# the function is at the collection, with the word 38
def Began(+b: Nat, +s: Sl.Slots, +fs: Cr.Fs(), +n: Nat, +ls: Ws(), +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +p: Nat) -> Data:
  Hp.Ex(Nat, k => Gc.And(Wt.Small(k), {Gc.Fn.run(p, Nt.Fn.rt{Sel.Rt.collect(n)}, ls, Cr.St(m, r, g), fs) == Nt.Ins.run(p, Cd.Code(n, s, 2n+n, Then(b, n)), ls, Cr.St(Mem.first(m, k), r, g), fs) : Nt.Res}))

def began.of(+b: Nat, +s: Sl.Slots, +fs: Cr.Fs(), +n: Nat, +ls: Ws(), +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +p: Nat, +found: Found(b, s, fs, n), +len: {Nv.Wds.length(ls) == 2n+n : Nat}, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Gc.Le(40n, end), h: Wt.First(m, r, g, ls)) -> Began(b, s, fs, n, ls, m, r, g, p):
  (+k, (+ex, +sm)) = h
  +c = Cd.Code(n, s, 2n+n, Then(b, n))
  +w = {Nt.Wd.num{k} : Nt.Wd}
  (k, (sm, Equal.trans(Nt.Res, Gc.Fn.run(p, Nt.Fn.rt{Sel.Rt.collect(n)}, ls, Cr.St(m, r, g), fs), Nt.Ins.run(p, Nt.Ins.store{Rt.A(38n), 0n, Wt.First.exp(), c}, ls, Cr.St(m, r, g), fs), Nt.Ins.run(p, c, ls, Cr.St(Mem.first(m, k), r, g), fs),
    Sg.fun.code(Co.Fun.collect(Wo.Code.alloc(b), s, n => Wo.Collect.room(n), c => Wo.Collect.first(c), a => n => x => Wo.Collect.then(a, n, x), n), p, ls, Cr.St(m, r, g), fs, found, is.eq(2n+n, Nv.Wds.length(ls), len)),
    Ho.store.step(p, Rt.A(38n), 0n, Wt.First.exp(), c, ls, Cr.St(m, r, g), fs, 38n, w, Cr.St(Mem.first(m, k), r, g), {==}, ex, O.store(m, r, g, end, 38n, w, pg, K.le.trans(39n, 40n, end, {==}, le), {==})))))

# what the low words say of the words of the call that runs
def counted.of(run: List<&2, Th.Call>, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Wa.Spots(), +old: Wa.Spots(), +has: Th.Busy.has(run, m), +made: Sa.Made.at(run, Ss.Here{m, r, g, new, old}), +base: Wr.Based(run, Ss.Here{m, r, g, new, old})) -> Wt.Counted(m, r):
  match run has made base:
    case Nil{} +has _ _:
      Inl{has}
    case Con{Th.Call{U32{+w}, _}, Nil{}} Tuple{+e, _} +made +base:
      Inr{(e, (made, base))}
    case Con{_, Con{_, _}} none _ _:
      match none:

def has.busy(t: Ro.Talk, -cs: List<&2, Cu.Cut>, -run: List<&2, Th.Call>, -ds: List<&2, Th.Call>, -qs: Th.Nexts(), -ss: Th.Seens(), -m: Ws(), h: Th.Worker.has(t, cs, run, ds, qs, ss, m)) -> Th.Busy.has(run, m):
  match t h:
    case Ro.Talk{_, _, _, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{Tuple{c, _}, _}}}:
      c

# After it
# --------

def past.keep(+y: Rt.Layout, r: Gc.Regs, +w: Nt.Wd, +n: Nat, +b: Nat, h: Ck.Past(y, r, n, b)) -> Ck.Past(y, Hp.Regs.keep(r, w), n, b):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h:
      h

def far.of(+n: Nat, +a: Nat, +hp: Nat, +lim: Nat, +spare: Nat, +b: Nat, +room: Gc.Le(Nat.add(Nat.add(2n+n, a), hp), lim), h: Gc.Alt(Gc.Le(Nat.add(n, b), hp), Gc.Le(Nat.add(spare, lim), b))) -> Wt.Far(n, 0n, b, hp):
  match h:
    case Inl{+le}:
      Inl{le}
    case Inr{+le}:
      Inr{L.lin([n, a, hp, lim, spare, b], L.P{L.V{0n}, L.P{L.C{2n}, L.V{2n}}}, L.V{5n}, [L.F{L.P{L.P{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}, L.V{2n}}, L.V{3n}}, L.F{L.P{L.V{4n}, L.V{3n}}, L.V{5n}}], (room, (le, Unit{})), {==})}

def spare.some(+y: Rt.Layout, fine: Gc.Layout.fine(y)) -> Gc.Le(1n, Rt.Layout.spare(y)):
  (_, (+h, _)) = fine
  K.le.trans(1n, 32n, Rt.Layout.spare(y), {==}, h)

def cell.end(+n: Nat, +a: Nat, +hp: Nat, +lim: Nat, +spare: Nat, +end: Nat, +room: Gc.Le(Nat.add(Nat.add(2n+n, a), hp), lim), +one: Gc.Le(1n, spare), +most: Gc.Le(Nat.add(spare, lim), end)) -> Gc.Le(Nat.add(3n+n, hp), end):
  L.lin([n, a, hp, lim, spare, end], L.P{L.P{L.C{3n}, L.V{0n}}, L.V{2n}}, L.V{5n}, [L.F{L.P{L.P{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}, L.V{2n}}, L.V{3n}}, L.F{L.C{1n}, L.V{4n}}, L.F{L.P{L.V{4n}, L.V{3n}}, L.V{5n}}], (room, (one, (most, Unit{}))), {==})

def cell.room(+n: Nat, +a: Nat, +hp: Nat, +lim: Nat, +room: Gc.Le(Nat.add(Nat.add(2n+n, a), hp), lim)) -> Gc.Le(Nat.add(2n+n, hp), lim):
  L.lin([n, a, hp, lim], L.P{L.P{L.C{2n}, L.V{0n}}, L.V{2n}}, L.V{3n}, [L.F{L.P{L.P{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}, L.V{2n}}, L.V{3n}}], (room, Unit{}), {==})

# the code after the collection can run
def fit.of(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +max: Nat, +sa: Nat, +c: Nat, +in: Ke.Slots.in(y, sa, c), +n: Nat, +f: Nt.Fn, +a: Nat, +ws: Ws(), +len: {Nv.Wds.length(ws) == n : Nat}, +r: Gc.Regs, +g: Hp.Eng, +new: Wa.Spots(), +old: Wa.Spots(), +live: Hp.Live(y, Wa.Lq(), max, r, g, new, old),
  +bw: Nat, +end: Nat, +ends: Cr.Ends(g, end), +le: Gc.Le(Nat.add(n, bw), end), +room: Gc.Regs.room(r, Nat.add(2n+n, a)), +past: Ck.Past(y, r, n, bw), +ls2: Ws(), +isb: Cm.Is(ls2, 4n+n, Nt.Wd.adr{bw}), +l2: {Nv.Wds.length(ls2) == 4n+Nv.Wds.length(Cl.Ls(ws, a, f)) : Nat}, ext: Hp.Ex(Ws(), us => {ls2 == Lo.app(Cl.Ls(ws, a, f), us) : Ws()})) -> Wt.Fit(n, f, r, g, bw, ls2, end):
  (+us, +eu) = ext
  +hp = Gc.Regs.hp(r)
  +e1 = {L.fst({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Ft.Cap(Gc.Pages.most(), end), ends) : {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}}
  +e2 = {Ke.end.of(y, Wa.Lq(), max, r, g, new, old, live) : {Gc.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}}
  +e3 = {Equal.trans(Nat, Gc.Regs.end(r), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), end, e2, Equal.sym(Nat, end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), e1)) : {Gc.Regs.end(r) == end : Nat}}
  +top = Nat.add(c, Nat.add(sa, c))
  +sa40 = {Ke.in.a(y, sa, c, in) : Gc.Le(40n, sa)}
  +t40 = {L.lin([sa, c], L.C{40n}, L.P{L.V{1n}, L.P{L.V{0n}, L.V{1n}}}, [L.F{L.C{40n}, L.V{0n}}], (sa40, Unit{}), {==}) : Gc.Le(40n, top)}
  +thp = {Ke.top.hp(y, Wa.Lq(), max, sa, c, r, g, new, old, in, live) : Gc.Le(top, hp)}
  +rm = {room.is(r, Nat.add(2n+n, a), room) : Gc.Le(Nat.add(Nat.add(2n+n, a), hp), Hp.Regs.lim(r))}
  +most = {L.snd(Gc.Le(4n, Gc.Regs.end(r)), Gc.Le(Hp.Regs.most(y, r), Gc.Regs.end(r)), Ce.end.of(y, fine, r, new, old, Wri.live.fit(y, Wa.Lq(), max, r, g, new, old, live))) : Gc.Le(Hp.Regs.most(y, r), Gc.Regs.end(r))}
  +i1 = {Lo.local(ws, n, 1n, [Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}], len) : Cm.Is(Cl.Ls(ws, a, f), 1n+n, Nt.Wd.hdr{0n, f})}
  (ends, ((%e3 : Gc.Le(40n, _); K.le.trans(40n, top, Gc.Regs.end(r), t40, Ke.top.end(y, Wa.Lq(), max, sa, c, r, g, new, old, in, live))),
    (((%Equal.sym(Ws(), ls2, Lo.app(Cl.Ls(ws, a, f), us), eu) : Cm.Is(_, 1n+n, Nt.Wd.hdr{0n, f}); Wh.is.app(Cl.Ls(ws, a, f), us, 1n+n, Nt.Wd.hdr{0n, f}, i1)), (isb, Equal.trans(Nat, Nv.Wds.length(ls2), 4n+Nv.Wds.length(Cl.Ls(ws, a, f)), 6n+n, l2, Equal.cong(Nat, Nat, x => 4n+x, Nv.Wds.length(Cl.Ls(ws, a, f)), 2n+n, Cl.len.ls(ws, a, f, n, len))))),
      (le, ((%e3 : Gc.Le(Nat.add(3n+n, hp), _); cell.end(n, a, hp, Hp.Regs.lim(r), Rt.Layout.spare(y), Gc.Regs.end(r), rm, spare.some(y, fine), most)), (K.le.trans(2n, top, hp, K.le.trans(2n, 40n, top, {==}, t40), thp),
        far.of(n, a, hp, Hp.Regs.lim(r), Rt.Layout.spare(y), bw, rm, L.snd(Gc.Le(Rt.Layout.old(y), bw), Gc.Alt(Gc.Le(Nat.add(n, bw), hp), Gc.Le(Hp.Regs.most(y, r), bw)), past))))))))

# the end of the run after the collection
def then.ends(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +b: Nat, +sa: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +f: Nt.Fn, +zs: Gc.Tree, +m0: Ws(), +k: Nat, +sm: Wt.Small(k), +z: Gc.Tree, +hd: Sa.Dones.tree(ds, vs, z), +few: Gc.Lt(List.length(&2, Th.Call, ds), Wo.Done.most()), +e34: {Nt.Mem.get(m0, 34n) == Nt.Wd.num{List.length(&2, Th.Call, ds)} : Nt.Wd}, +ss: Th.Seens(), +has: Th.Worker.has(t, cs, run, ds, qs, ss, m0),
  +fine: Gc.Layout.fine(y), +in: Ke.Slots.in(y, sa, c), +small: Gc.Le(Gc.Tree.count(zs), 40n), +m3: Ws(), +r: Gc.Regs, +g: Hp.Eng, +os: Wa.Spots(), +sl: T.Slots(), +i: Nat, +bw: Nat, +lb: Gc.Le(40n, bw), +a: Nat, +low: Same.low(m0, Wt.Low(m3, Gc.Regs.hp(r), i), k),
  +sd: Ke.Stand(y, Wa.Lq(), max, sa, c, ss, sl, m3, r, g, Nil{}, os), +hl: Ah.Holds.list(zs, m3, Nil{}, os, bw), +hz: Ah.Holds(z, m3, Nil{}, os, Gc.Regs.next(r)), +room: Gc.Regs.room(r, Nat.add(2n+Gc.Tree.count(zs), a)), +q: Nat, +e: Nt.Res, +x: Nt.Res, +ex: {e == x : Nt.Res},
  h: Wt.Ends(b, Gc.Tree.count(zs), f, i, m3, r, g, bw, q, gs, x)) -> Wr.Ends(The(y, max, st, ps, gs, b, sa, c, cs, pg), t, run, ds, vs, qs, f, zs, a, 1n+q, e):
  match h:
    case Inl{Tuple{+e2, +lt}}:
      Inr{Inr{Inl{goes.of(y, max, st, ps, gs, b, sa, c, cs, pg, t, run, ds, vs, qs, f, zs, m0, k, sm, z, hd, few, e34, ss, has, in, m3, r, g, os, sl, i, lt, bw, lb, a, low, sd, hl, hz, room.less(r, 2n+Gc.Tree.count(zs), a, room), q, e, Equal.trans(Nt.Res, e, x, Gc.Wd.run(q, Nt.Wd.hdr{0n, f}, Hp.Mem.words(Gc.Tree.count(zs), Wt.Low(m3, Gc.Regs.hp(r), i), bw), Cr.St(Wt.Low(m3, Gc.Regs.hp(r), i), r, g), gs), ex, e2))}}}
    case Inr{+e2}:
      +n = Gc.Tree.count(zs)
      +hp = Gc.Regs.hp(r)
      +m4 = Wt.Low(m3, hp, i)
      Inr{Inr{Inr{stops.of(y, max, st, ps, gs, b, sa, c, cs, pg, t, run, ds, vs, qs, f, zs, m0, k, sm, z, hd, few, e34, ss, has, fine, in, small, m3, r, g, os, sl, i, bw, lb, low, sd, hl, hz, cell.room(n, a, hp, Hp.Regs.lim(r), room.is(r, Nat.add(2n+n, a), room)), q, e,
        Equal.trans(Nt.Res, e, x, Gc.Fn.run(q, Nt.Fn.rt{Wo.Code.finish(b)}, [Wt.Cell.wd(hp)], Cr.St(Nt.Mem.put(Wt.Cell(b, n, f, Hp.Mem.words(n, m4, bw)), m4, hp), Hp.Regs.at(r, Nat.add(2n+n, hp)), g), gs), ex, e2))}}}

def then.any(+b: Nat, +n: Nat, +f: Nt.Fn, +i: Nat, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +q: Nat, +fs: Cr.Fs(), +ls: Ws(), +end: Nat, +fit: Wt.Fit(n, f, r, g, a, ls, end), nil: Wh.Nil.test(Gc.Regs.next(r)), +hi: {Nt.Mem.get(m, 35n) == Nt.Wd.num{i} : Nt.Wd}, +few: Gc.Lt(i, Wo.Turns.most())) ->
  Wt.Ends(b, n, f, i, m, r, g, a, q, fs, Nt.Ins.run(1n+q, Then(b, n), ls, Cr.St(m, r, g), fs)):
  (+bn, +e) = nil
  Wt.then.run(b, n, f, i, bn, m, r, g, a, q, fs, ls, end, fit, e, hi, few)

# all that holds after the collection, for the end of the run
def after.ends(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +b: Nat, +sa: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +f: Nt.Fn, +zs: Gc.Tree, +m0: Ws(), +k: Nat, +sm: Wt.Small(k), +z: Gc.Tree, +hd: Sa.Dones.tree(ds, vs, z), +few: Gc.Lt(List.length(&2, Th.Call, ds), Wo.Done.most()), +e34: {Nt.Mem.get(m0, 34n) == Nt.Wd.num{List.length(&2, Th.Call, ds)} : Nt.Wd}, +ss: Th.Seens(), +has: Th.Worker.has(t, cs, run, ds, qs, ss, m0),
  +fine: Gc.Layout.fine(y), +in: Ke.Slots.in(y, sa, c), +small: Gc.Le(Gc.Tree.count(zs), 40n), +i: Nat, +e35: {Nt.Mem.get(m0, 35n) == Nt.Wd.num{i} : Nt.Wd}, +li: Gc.Lt(i, Wo.Turns.most()), +a: Nat, +ws: Ws(), +len: {Nv.Wds.length(ws) == Gc.Tree.count(zs) : Nat}, +q: Nat, +e: Nt.Res,
  +m3: Ws(), +r3: Gc.Regs, +g: Hp.Eng, +w: Nt.Wd, +bw: Nat, +end: Nat, +ls2: Ws(), +e1: {e == Nt.Ins.run(1n+q, Then(b, Gc.Tree.count(zs)), ls2, Cr.St(m3, Hp.Regs.keep(r3, w), g), gs) : Nt.Res}, +ends: Cr.Ends(g, end), +le: Gc.Le(Nat.add(Gc.Tree.count(zs), bw), end),
  +isb: Cm.Is(ls2, 4n+Gc.Tree.count(zs), Nt.Wd.adr{bw}), +l2: {Nv.Wds.length(ls2) == 4n+Nv.Wds.length(Cl.Ls(ws, a, f)) : Nat}, +ext: Hp.Ex(Ws(), us => {ls2 == Lo.app(Cl.Ls(ws, a, f), us) : Ws()}),
  h: Wa.After(y, max, sa, c, ss, zs, z, Nat.add(2n+Gc.Tree.count(zs), a), Mem.first(m0, k), m3, r3, g, w, bw)) -> Wr.Ends(The(y, max, st, ps, gs, b, sa, c, cs, pg), t, run, ds, vs, qs, f, zs, a, 1n+q, e):
  (+os, (+sl, (+sd, (+hl, (+hw, (+room, (+low, +past))))))) = h
  +n = Gc.Tree.count(zs)
  +r = Hp.Regs.keep(r3, w)
  +sa40 = {Ke.in.a(y, sa, c, in) : Gc.Le(40n, sa)}
  +lb = {K.le.trans(40n, Rt.Layout.old(y), bw, K.le.trans(40n, Nat.add(c, Nat.add(sa, c)), Rt.Layout.old(y), L.lin([sa, c], L.C{40n}, L.P{L.V{1n}, L.P{L.V{0n}, L.V{1n}}}, [L.F{L.C{40n}, L.V{0n}}], (sa40, Unit{}), {==}), Ke.in.old(y, sa, c, in)), L.fst(Gc.Le(Rt.Layout.old(y), bw), Gc.Alt(Gc.Le(Nat.add(n, bw), Gc.Regs.hp(r3)), Gc.Le(Hp.Regs.most(y, r3), bw)), past)) : Gc.Le(40n, bw)}
  +live = {Ke.st.live(y, Wa.Lq(), max, sa, c, ss, sl, m3, r, g, Nil{}, os, sd) : Hp.Live(y, Wa.Lq(), max, r, g, Nil{}, os)}
  +hz = {(%Equal.sym(Nt.Wd, Gc.Regs.next(r), w, next.keep(r3, w)) : Ah.Holds(z, m3, Nil{}, os, _); hw) : Ah.Holds(z, m3, Nil{}, os, Gc.Regs.next(r))}
  +h35 = {Equal.trans(Nt.Wd, Nt.Mem.get(m3, 35n), Nt.Mem.get(Mem.first(m0, k), 35n), Nt.Wd.num{i}, Wa.low.same(sa, c, Mem.first(m0, k), m3, sa40, low, 33n, {==}), Equal.trans(Nt.Wd, Nt.Mem.get(Mem.first(m0, k), 35n), Nt.Mem.get(m0, 35n), Nt.Wd.num{i}, Me.get.other(m0, 38n, 35n, Nt.Wd.num{k}, {==}), e35)) : {Nt.Mem.get(m3, 35n) == Nt.Wd.num{i} : Nt.Wd}}
  then.ends(y, max, st, ps, gs, b, sa, c, cs, pg, t, run, ds, vs, qs, f, zs, m0, k, sm, z, hd, few, e34, ss, has, fine, in, small, m3, r, g, os, sl, i, bw, lb, a, low.four(m0, k, sa, c, m3, sa40, low, Gc.Regs.hp(r), i), sd, hl, hz, room, q, e,
    Nt.Ins.run(1n+q, Then(b, n), ls2, Cr.St(m3, r, g), gs), e1,
    then.any(b, n, f, i, m3, r, g, bw, q, gs, ls2, end, fit.of(y, fine, max, sa, c, in, n, f, a, ws, len, r, g, Nil{}, os, live, bw, end, ends, le, room, past.keep(y, r3, w, n, bw, past), ls2, isb, l2, ext), Wh.dones.test(ds, vs, z, hd, m3, Nil{}, os, Gc.Regs.next(r), hz), h35, li))

# how many steps the collector may take
def Big(+g: Hp.Eng) -> Nat:
  8n+Nat.double(Nat.double(Nat.mul(Hp.Eng.max(g), Nt.Page.words())))

def big.lt(+x: Nat, +q: Nat, h: Gc.Lt(q, 12n+Nat.double(Nat.double(Nat.mul(x, Nt.Page.words()))))) -> Gc.Lt(1n+q, Gc.Steps(x)):
  +l = {K.lt.le(q, 12n+Nat.double(Nat.double(Nat.mul(x, Nt.Page.words()))), h) : Gc.Le(1n+q, 12n+Nat.double(Nat.double(Nat.mul(x, Nt.Page.words()))))}
  K.le.lt(1n+q, Gc.Steps(x), L.lin([q, Nat.double(Nat.double(Nat.mul(x, Nt.Page.words())))], L.P{L.C{2n}, L.V{0n}}, L.P{L.C{64n}, L.V{1n}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{12n}, L.V{1n}}}], (l, Unit{}), {==}))

# from the collection to its end
def ca.ends(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +b: Nat, +sa: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +f: Nt.Fn, +zs: Gc.Tree, +m0: Ws(), +k: Nat, +sm: Wt.Small(k), +z: Gc.Tree, +hd: Sa.Dones.tree(ds, vs, z), +few: Gc.Lt(List.length(&2, Th.Call, ds), Wo.Done.most()), +e34: {Nt.Mem.get(m0, 34n) == Nt.Wd.num{List.length(&2, Th.Call, ds)} : Nt.Wd}, +ss: Th.Seens(), +has: Th.Worker.has(t, cs, run, ds, qs, ss, m0),
  +fine: Gc.Layout.fine(y), +in: Ke.Slots.in(y, sa, c), +small: Gc.Le(Gc.Tree.count(zs), 40n), +i: Nat, +e35: {Nt.Mem.get(m0, 35n) == Nt.Wd.num{i} : Nt.Wd}, +li: Gc.Lt(i, Wo.Turns.most()), +a: Nat, +ws: Ws(), +len: {Nv.Wds.length(ws) == Gc.Tree.count(zs) : Nat}, +q: Nat, +e: Nt.Res, +x: Nt.Res, +ex: {e == x : Nt.Res},
  +g0: Hp.Eng, +em: {Hp.Eng.max(g0) == max : Nat}, +new: Wa.Spots(), +old: Wa.Spots(), +bot: Ah.Holds(Re.Frames.tree(Nil{}), Mem.first(m0, k), new, old, Ts.Turn.frame()),
  h: Ca.Ends(y, Sl.Slots{sa, c}, q, 4n+Big(g0), gs, Mem.first(m0, k), g0, zs, z, ss, Nat.add(2n+Gc.Tree.count(zs), a), Cl.Ls(ws, a, f), 4n+Gc.Tree.count(zs), Then(b, Gc.Tree.count(zs)), x)) -> Wr.Ends(The(y, max, st, ps, gs, b, sa, c, cs, pg), t, run, ds, vs, qs, f, zs, a, 1n+q, e):
  match h:
    case Inl{Tuple{+e2, +lt}}:
      Inl{(Equal.trans(Nt.Res, e, x, Nt.Res.more{}, ex, e2), big.lt(max, q, (%em : Gc.Lt(q, 12n+Nat.double(Nat.double(Nat.mul(_, Nt.Page.words())))); lt)))}
    case Inr{Inl{Tuple{+t2, +e2}}}:
      Inr{Inl{(t2, Equal.trans(Nt.Res, e, x, Nt.Res.ret{Nt.Status.memory(), t2}, ex, e2))}}
    case Inr{Inr{Tuple{+ls2, Tuple{+bw, Tuple{+m3, Tuple{+r3, Tuple{+g, Tuple{+w, Tuple{+end, Tuple{+e1, Tuple{+ends, Tuple{+le, Tuple{+nw, Tuple{+isb, Tuple{+l2, +ext}}}}}}}}}}}}}}}:
      after.ends(y, max, st, ps, gs, b, sa, c, cs, pg, t, run, ds, vs, qs, f, zs, m0, k, sm, z, hd, few, e34, ss, has, fine, in, small, i, e35, li, a, ws, len, q, e, m3, r3, g, w, bw, end, ls2,
        Equal.trans(Nt.Res, e, x, Nt.Ins.run(1n+q, Then(b, Gc.Tree.count(zs)), ls2, Cr.St(m3, Hp.Regs.keep(r3, w), g), gs), ex, e1), ends, le, isb, l2, ext,
        Wa.after.of(y, max, sa, c, Ke.in.a(y, sa, c, in), ss, zs, z, Nat.add(2n+Gc.Tree.count(zs), a), Mem.first(m0, k), g0, em, new, old, bot, m3, r3, g, w, bw, nw))

def low.first() -> Ke.Is.low(38n):
  ({==}, ({==}, {==}))

def ask.small(+n: Nat, +a: Nat, +few: Gc.Le(n, 40n), +h: Gc.Le(Nat.add(42n, a), U32.to_nat(Gc.Ask.most()))) -> Gc.Le(Nat.add(2n+n, a), U32.to_nat(Gc.Ask.most())):
  K.le.trans(Nat.add(2n+n, a), Nat.add(42n, a), U32.to_nat(Gc.Ask.most()), L.lin([n, a], L.P{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}, L.P{L.C{42n}, L.V{1n}}, [L.F{L.V{0n}, L.C{40n}}], (few, Unit{}), {==}), h)

def room.few(+y: Rt.Layout, +s: Sl.Slots, +n: Nat, +few: Gc.Le(n, 40n), h: Ct.Room(y, s, 40n)) -> Ct.Room(y, s, n):
  (g, (le, +f)) = h
  +u = Sl.Slots.most(s)
  (g, (le, K.le.trans(Cm.Size(n, u), Cm.Size(40n, u), U32.to_nat(Co2.Many()), L.lin([n, u], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.C{41n}, L.V{1n}}, [L.F{L.V{0n}, L.C{40n}}], (few, Unit{}), {==}), f)))

def bot.is(+m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Wa.Spots(), +old: Wa.Spots(), h: Sa.Floor.at(Ss.Here{m, r, g, new, old})) -> Ah.Holds(Re.Frames.tree(Nil{}), m, new, old, Ts.Turn.frame()):
  (b, _) = h
  b

# with the number of steps, once the word 38 is there
def ran.of(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +b: Nat, +sa: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +f: Nt.Fn, +zs: Gc.Tree, +m0: Ws(), +z: Gc.Tree, +hd: Sa.Dones.tree(ds, vs, z), +few: Gc.Lt(List.length(&2, Th.Call, ds), Wo.Done.most()), +e34: {Nt.Mem.get(m0, 34n) == Nt.Wd.num{List.length(&2, Th.Call, ds)} : Nt.Wd}, +ss: Th.Seens(), +has: Th.Worker.has(t, cs, run, ds, qs, ss, m0),
  +fine: Gc.Layout.fine(y), +core: Co2.Core(y, gs), +in: Ke.Slots.in(y, sa, c), +rm: Ct.Room(y, Sl.Slots{sa, c}, 40n), +small: Gc.Le(Gc.Tree.count(zs), 40n), +pz: Ak.Pure(zs), +i: Nat, +e35: {Nt.Mem.get(m0, 35n) == Nt.Wd.num{i} : Nt.Wd}, +li: Gc.Lt(i, Wo.Turns.most()), +a: Nat, +la: Gc.Le(Nat.add(42n, a), U32.to_nat(Gc.Ask.most())), +ws: Ws(),
  +r: Gc.Regs, +g: Hp.Eng, +new: Wa.Spots(), +old: Wa.Spots(), +sl: T.Slots(), +sd: Ke.Stand(y, Wa.Lq(), max, sa, c, ss, sl, m0, r, g, new, old), +hx: Ah.Holds.all(zs, m0, new, old, ws), +hz: Ah.Holds(z, m0, new, old, Gc.Regs.next(r)), n: Nat,
  h: Began(b, Sl.Slots{sa, c}, gs, Gc.Tree.count(zs), Cl.Ls(ws, a, f), m0, r, g, n)) -> Wr.Ends(The(y, max, st, ps, gs, b, sa, c, cs, pg), t, run, ds, vs, qs, f, zs, a, n, Gc.Fn.run(n, Nt.Fn.rt{Sel.Rt.collect(Gc.Tree.count(zs))}, Cl.Ls(ws, a, f), Cr.St(m0, r, g), gs)):
  match n h:
    case 0n Tuple{_, Tuple{_, +e}}:
      Inl{(e, {==})}
    case 1n+(+q) Tuple{+k, Tuple{+sm, +e}}:
      +n = Gc.Tree.count(zs)
      +s = {Sl.Slots{sa, c} : Sl.Slots}
      +w = {Nt.Wd.num{k} : Nt.Wd}
      +m = Mem.first(m0, k)
      +live = {Ke.st.live(y, Wa.Lq(), max, sa, c, ss, sl, m0, r, g, new, old, sd) : Hp.Live(y, Wa.Lq(), max, r, g, new, old)}
      +em = {Gr.live.max(y, Wa.Lq(), max, r, g, new, old, live) : {Hp.Eng.max(g) == max : Nat}}
      +s1 = {Ke.low.stand(y, Wa.Lq(), max, sa, c, ss, sl, m0, r, g, new, old, in, sd, 38n, w, low.first()) : Ke.Stand(y, Wa.Lq(), max, sa, c, ss, sl, m, r, g, new, old)}
      +kp = {Ke.low.keeps(y, Wa.Lq(), max, sa, c, m0, r, g, new, old, in, live, 38n, w, low.first()) : Ah.Keeps(m0, new, old, m, new, old)}
      +fl = {Ke.st.flats(y, Wa.Lq(), max, sa, c, ss, sl, m, r, g, new, old, s1) : Ah.Flats(m, max)}
      ca.ends(y, max, st, ps, gs, b, sa, c, cs, pg, t, run, ds, vs, qs, f, zs, m0, k, sm, z, hd, few, e34, ss, has, fine, in, small, i, e35, li, a, ws, Cp.all.count(zs, m0, new, old, ws, hx), q, Gc.Fn.run(1n+q, Nt.Fn.rt{Sel.Rt.collect(n)}, Cl.Ls(ws, a, f), Cr.St(m0, r, g), gs),
        Nt.Ins.run(1n+q, Cd.Code(n, s, 2n+n, Then(b, n)), Cl.Ls(ws, a, f), Cr.St(m, r, g), gs), e, g, em, new, old, bot.is(m, r, g, new, old, Ke.st.floor(y, Wa.Lq(), max, sa, c, ss, sl, m, r, g, new, old, s1)),
        Ca.run(y, s, Big(g), gs, core, m, r, g, new, old, ws, zs, z, ss, sl, a, f, 2n+n, Then(b, n),
          (fine, (Wri.live.fit(y, Wa.Lq(), max, r, g, new, old, live), (Ke.end.of(y, Wa.Lq(), max, r, g, new, old, live), (Gr.live.engine(y, Wa.Lq(), max, r, g, new, old, live), K.le.refl(Big(g)))))), pz, Wh.dones.pure(ds, vs, z, hd),
          (%Equal.sym(Nat, Hp.Eng.max(g), max, em) : Ah.Flats(m, _); fl), Ah.keep.all(zs, m0, new, old, m, new, old, kp, ws, hx), Ah.keep(z, m0, new, old, m, new, old, kp, Gc.Regs.next(r), hz),
          Ke.st.table(y, Wa.Lq(), max, sa, c, ss, sl, m, r, g, new, old, s1), room.few(y, s, n, small, rm), ask.small(n, a, small, la), q))

# The law
# -------

# Law of work_room.bend, for one helper
def Does(+r: Sa.Role) -> Type:
  @+t: Ro.Talk -> @+run: List<&2, Th.Call> -> @+ds: List<&2, Th.Call> -> @+vs: List<&2, Maybe<&2, Fl.Val>> -> @+qs: Th.Nexts() -> @+f: Nt.Fn -> @+zs: Gc.Tree -> Ak.Pure(zs) -> Gc.Le(Gc.Tree.count(zs), 40n) ->
  @+ws: Ws() -> @+h: Ss.Here -> Wr.Holding(r, t, run, ds, vs, qs, zs, ws, h) -> Wr.Based(run, h) -> @+a: Nat -> Gc.Le(Nat.add(42n, a), U32.to_nat(Gc.Ask.most())) -> @+n: Nat ->
  Wr.Ends(r, t, run, ds, vs, qs, f, zs, a, n, Gc.Fn.run(n, Nt.Fn.rt{Sel.Rt.collect(Gc.Tree.count(zs))}, Cl.Ls(ws, a, f), Ss.Here.state(h), Wr.Role.funs(r)))

def forty.end(+y: Rt.Layout, +max: Nat, +sa: Nat, +c: Nat, +in: Ke.Slots.in(y, sa, c), +r: Gc.Regs, +g: Hp.Eng, +new: Wa.Spots(), +old: Wa.Spots(), +live: Hp.Live(y, Wa.Lq(), max, r, g, new, old)) -> Gc.Le(40n, Gc.Regs.end(r)):
  +top = Nat.add(c, Nat.add(sa, c))
  +sa40 = {Ke.in.a(y, sa, c, in) : Gc.Le(40n, sa)}
  +t40 = {L.lin([sa, c], L.C{40n}, L.P{L.V{1n}, L.P{L.V{0n}, L.V{1n}}}, [L.F{L.C{40n}, L.V{0n}}], (sa40, Unit{}), {==}) : Gc.Le(40n, top)}
  K.le.trans(40n, top, Gc.Regs.end(r), t40, Ke.top.end(y, Wa.Lq(), max, sa, c, r, g, new, old, in, live))

def began.at(+b: Nat, +s: Sl.Slots, +fs: Cr.Fs(), +n: Nat, +ls: Ws(), +y: Rt.Layout, +max: Nat, +sa: Nat, +c: Nat, +in: Ke.Slots.in(y, sa, c), +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Wa.Spots(), +old: Wa.Spots(), +p: Nat, +found: Found(b, s, fs, n), +len: {Nv.Wds.length(ls) == 2n+n : Nat},
  +live: Hp.Live(y, Wa.Lq(), max, r, g, new, old), +h: Wt.Counted(m, r)) -> Began(b, s, fs, n, ls, m, r, g, p):
  +end = Gc.Regs.end(r)
  +pg = {Ke.end.of(y, Wa.Lq(), max, r, g, new, old, live) : {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}}
  +le = {forty.end(y, max, sa, c, in, r, g, new, old, live) : Gc.Le(40n, end)}
  began.of(b, s, fs, n, ls, m, r, g, p, found, len, end, pg, le, Wt.first.exp(m, r, g, ls, end, pg, Ke.cap.of(y, Wa.Lq(), max, r, g, new, old, live), le, Ke.hp.end(y, Wa.Lq(), max, r, g, new, old, live), h))

def does.ran(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +b: Nat, +sa: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +f: Nt.Fn, +zs: Gc.Tree, +pz: Ak.Pure(zs), +small: Gc.Le(Gc.Tree.count(zs), 40n), +ws: Ws(), +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Wa.Spots(), +old: Wa.Spots(), +fine: Gc.Layout.fine(y), +core: Co2.Core(y, gs), +in: Ke.Slots.in(y, sa, c), +rm: Ct.Room(y, Sl.Slots{sa, c}, 40n), +found: Found(b, Sl.Slots{sa, c}, gs, Gc.Tree.count(zs)),
  +made: Sa.Made.at(run, Ss.Here{m, r, g, new, old}), +base: Wr.Based(run, Ss.Here{m, r, g, new, old}), +ss: Th.Seens(), +sl: T.Slots(), +has: Th.Worker.has(t, cs, run, ds, qs, ss, m), +sd: Ke.Stand(y, Wa.Lq(), max, sa, c, ss, sl, m, r, g, new, old), +z: Gc.Tree, +hd: Sa.Dones.tree(ds, vs, z), +nx: Sa.Next.holds(Ss.Here{m, r, g, new, old}, z),
  +hx: Ah.Holds.all(zs, m, new, old, ws), +e34: {Nt.Mem.get(m, 34n) == Nt.Wd.num{List.length(&2, Th.Call, ds)} : Nt.Wd}, +few: Gc.Lt(List.length(&2, Th.Call, ds), Wo.Done.most()), +i: Nat, +e35: {Nt.Mem.get(m, 35n) == Nt.Wd.num{i} : Nt.Wd}, +li: Gc.Lt(i, Wo.Turns.most()), +a: Nat, +la: Gc.Le(Nat.add(42n, a), U32.to_nat(Gc.Ask.most())), +n: Nat) ->
  Wr.Ends(The(y, max, st, ps, gs, b, sa, c, cs, pg), t, run, ds, vs, qs, f, zs, a, n, Gc.Fn.run(n, Nt.Fn.rt{Sel.Rt.collect(Gc.Tree.count(zs))}, Cl.Ls(ws, a, f), Cr.St(m, r, g), gs)):
  ran.of(y, max, st, ps, gs, b, sa, c, cs, pg, t, run, ds, vs, qs, f, zs, m, z, hd, few, e34, ss, has, fine, core, in, rm, small, pz, i, e35, li, a, la, ws, r, g, new, old, sl, sd, hx, next.of(r, m, g, new, old, z, nx), n,
    began.at(b, Sl.Slots{sa, c}, gs, Gc.Tree.count(zs), Cl.Ls(ws, a, f), y, max, sa, c, in, m, r, g, new, old, n, found, Cl.len.ls(ws, a, f, Gc.Tree.count(zs), Cp.all.count(zs, m, new, old, ws, hx)), Ke.st.live(y, Wa.Lq(), max, sa, c, ss, sl, m, r, g, new, old, sd),
      counted.of(run, m, r, g, new, old, has.busy(t, cs, run, ds, qs, ss, m, has), made, base)))

def does.at(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +b: Nat, +sa: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +f: Nt.Fn, +zs: Gc.Tree, +pz: Ak.Pure(zs), +small: Gc.Le(Gc.Tree.count(zs), 40n), +ws: Ws(), +h: Ss.Here, +fine: Gc.Layout.fine(y), +core: Co2.Core(y, gs), +in: Ke.Slots.in(y, sa, c), +rm: Ct.Room(y, Sl.Slots{sa, c}, 40n), +found: Found(b, Sl.Slots{sa, c}, gs, Gc.Tree.count(zs)),
  hold: Wr.Holding(The(y, max, st, ps, gs, b, sa, c, cs, pg), t, run, ds, vs, qs, zs, ws, h), base: Wr.Based(run, h), +a: Nat, +la: Gc.Le(Nat.add(42n, a), U32.to_nat(Gc.Ask.most())), +n: Nat) -> Wr.Ends(The(y, max, st, ps, gs, b, sa, c, cs, pg), t, run, ds, vs, qs, f, zs, a, n, Gc.Fn.run(n, Nt.Fn.rt{Sel.Rt.collect(Gc.Tree.count(zs))}, Cl.Ls(ws, a, f), Ss.Here.state(h), gs)):
  match h hold base:
    case Ss.Here{+m, +r, +g, +new, +old} Tuple{Tuple{+made, Tuple{+ss, Tuple{Tuple{+sl, +tb}, Tuple{+has, +floor}}}}, Tuple{Tuple{+z, Tuple{+hd, +nx}}, Tuple{Tuple{Tuple{Tuple{+live, +fl}, _}, +hx}, Tuple{Tuple{+e34, +few}, Tuple{+i, Tuple{+e35, +li}}}}}} +base:
      does.ran(y, max, st, ps, gs, b, sa, c, cs, pg, t, run, ds, vs, qs, f, zs, pz, small, ws, m, r, g, new, old, fine, core, in, rm, found, made, base, ss, sl, has, (live, (fl, (tb, floor))), z, hd, nx, hx, e34, few, i, e35, li, a, la, n)

def start.old(+y: Rt.Layout) -> Gc.Le(Rt.Layout.start(y), Rt.Layout.old(y)):
  K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y))

def in.of(+y: Rt.Layout, +sa: Nat, +c: Nat, +la: Gc.Le(40n, sa), h: Ct.Room(y, Sl.Slots{sa, c}, 40n)) -> Ke.Slots.in(y, sa, c):
  (_, (+le, _)) = h
  (la, (le, K.le.trans(Nat.add(c, Nat.add(sa, c)), Rt.Layout.start(y), Rt.Layout.old(y), le, start.old(y))))

def law.of(+y: Rt.Layout, +r: Sa.Role, h: Wr.Role.asks(y, r)) -> Does(r):
  match r h:
    case Sa.Role{Ss.Fix{+z, +l, +max, +st, +ps}, +gs, +b, Sl.Slots{+sa, +c}, +cs, +pg} Tuple{Tuple{+ez, Tuple{+es, +el}}, Tuple{Tuple{+fine, _}, Tuple{+linked, Tuple{+la0, +rm0}}}}:
      +s = {Sl.Slots{sa, c} : Sl.Slots}
      +sback = {Equal.sym(Sl.Slots, s, Sl.Slots.of(y), es) : {Sl.Slots.of(y) == s : Sl.Slots}}
      +zback = {Equal.sym(Rt.Layout, z, Sl.Layout.role(y), ez) : {Sl.Layout.role(y) == z : Rt.Layout}}
      +la = {(%sback : Gc.Le(40n, Sl.Slots.states(_)); la0) : Gc.Le(40n, sa)}
      +rm1 = {(%sback : Ct.Room(Sl.Layout.role(y), _, 40n); rm0) : Ct.Room(Sl.Layout.role(y), s, 40n)}
      +rm = {(%zback : Ct.Room(_, s, 40n); rm1) : Ct.Room(z, s, 40n)}
      +core = {(%zback : Co2.Core(_, gs); Cw.core(b, y, gs, linked)) : Co2.Core(z, gs)}
      %Equal.sym(Gc.Lim, l, Gc.Lim.none{}, el) : Does(Sa.Role{Ss.Fix{z, _, max, st, ps}, gs, b, s, cs, pg})
      +t => +run => +ds => +vs => +qs => +f => +zs => +pz => +small => +ws => +h => +hold => +base => +a => +ask => +n =>
        does.at(z, max, st, ps, gs, b, sa, c, cs, pg, t, run, ds, vs, qs, f, zs, pz, small, ws, h, fine, core, in.of(z, sa, c, la, rm), rm, (%sback : Found(b, _, gs, Gc.Tree.count(zs)); Cw.collect(b, y, gs, linked, Gc.Tree.count(zs), small)), hold, base, a, ask, n)

# LEMMA: the law of work_room.bend
def proof() -> Wr.Law():
  +y => +r => +h => law.of(y, r, h)
