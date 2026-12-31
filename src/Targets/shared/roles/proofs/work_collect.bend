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
