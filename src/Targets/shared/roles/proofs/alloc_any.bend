# roles: Rt.alloc of a role, for each number of steps
# ===================================================
#
# alloc.run of collect_talk.bend has enough steps, and holds for a main only: its Rt.alloc is Fun.start. Both functions of a role that give a
# row end with a word. So with fewer steps they end in the same way, or the steps are too few (gc_steps.bend, later). LEMMA collect: the
# function that collects. LEMMA alloc: Rt.alloc, when its first code ends as Goal of collect_start.bend says, in a main or in a helper.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_steps.bend as Sg
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_core.bend as Gc
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../slots.bend as Ss
import ../collect.bend as Co
import ./slots_table.bend as T
import ./talk_held.bend as Th
import ./collect_run.bend as Cr
import ./collect_heap.bend as Ch
import ./collect_mid.bend as Cm
import ./collect_keeps.bend as Ck
import ./collect_does.bend as Cd
import ./collect_role.bend as Cl
import ./collect_start.bend as Cs
import ./collect_pure.bend as Cp
import ./collect_talk.bend as Ct

def Ws() -> Data:
  List<&2, Nt.Wd>

# how the function that collects ends with n steps. k: those that are enough for the collector
def Late(+y: Rt.Layout, +s: Ss.Slots, +m: Ws(), +g: Hp.Eng, +z: Sp.Tree, +ss: Th.Seens(), +b: Nat, +n: Nat, +k: Nat, +res: Nt.Res) -> Data:
  Sp.Alt(Sp.And({res == Nt.Res.more{} : Nt.Res}, Sp.Lt(n, 5n+k)), Ct.RowEnds(y, s, m, g, z, ss, b, res))

# and Rt.alloc
def Ran(+y: Rt.Layout, +s: Ss.Slots, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +z: Sp.Tree, +ss: Th.Seens(), +b: Nat, +n: Nat, +k: Nat, +res: Nt.Res) -> Data:
  Sp.Alt(Sp.And({res == Nt.Res.more{} : Nt.Res}, Sp.Lt(n, 6n+k)), Sp.Alt(Cs.Free(y, m, r, g, new, old, b, res), Ct.RowEnds(y, s, m, g, z, ss, b, res)))

# With enough steps
# -----------------

def pure.of(+y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs), +b0: Nat, +other: {Nt.Fun.find(fs, Nt.Fn.rt{Co.Code.alloc(b0)}) == Some{Co.Fun.alloc(b0, s, y)} : Maybe<&2, Nt.Fun>}, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +z: Sp.Tree, +vs: Sp.Tree, +b: Nat,
  +le: Cl.Ask(y, b), +heap: Ck.Heap(y, r, g, new, old, k), +sl: Ck.Slots(y, s, m, Sp.Tree.count(vs)), +few: Gc.Few(Ck.Lq(), 1n+Sp.Tree.count(vs)), +ds: List<&2, A.Blk>, +x1: Sp.Tree, +z1: Sp.Tree, +v1: Sp.Tree, +ex: {x1 == Sp.Tree.nil{} : Sp.Tree},
  +raw0: Cp.Raw(Hp.Eng.max(g), Sp.Tree.nil{}, z, vs, x1, z1, v1, ds, Nt.Mem.get(m, Nt.Flat.at())), +hold0: Ck.Holds(s, m, r, new, old, Nil{}, x1, z1, v1), +arr0: Ck.Arrays(m, g, x1, z1, v1, ds), +e2: {Sp.Tree.count(v1) == Sp.Tree.count(vs) : Nat}) ->
  Cp.RowEnds(y, s, m, g, z, vs, b, Cs.Collect(5n+k, b0, b, m, r, g, fs)):
  +fw = Nt.Mem.get(m, Nt.Flat.at())
  +raw = {(%ex : Cp.Raw(Hp.Eng.max(g), Sp.Tree.nil{}, z, vs, _, z1, v1, ds, fw); raw0) : Cp.Raw(Hp.Eng.max(g), Sp.Tree.nil{}, z, vs, Sp.Tree.nil{}, z1, v1, ds, fw)}
  +hold = {(%ex : Ck.Holds(s, m, r, new, old, Nil{}, _, z1, v1); hold0) : Ck.Holds(s, m, r, new, old, Nil{}, Sp.Tree.nil{}, z1, v1)}
  +arr = {(%ex : Ck.Arrays(m, g, _, z1, v1, ds); arr0) : Ck.Arrays(m, g, Sp.Tree.nil{}, z1, v1, ds)}
  Cp.ends.up(y, s, m, g, z, vs, z1, v1, ds, fw, raw, b, Cs.Collect(5n+k, b0, b, m, r, g, fs),
    Cl.alloc.run(y, s, k, fs, core, b0, other, m, r, g, new, old, z1, v1, ds, b, le, heap, hold, arr, (%Equal.sym(Nat, Sp.Tree.count(v1), Sp.Tree.count(vs), e2) : Ck.Slots(y, s, m, _); sl), (%Equal.sym(Nat, Sp.Tree.count(v1), Sp.Tree.count(vs), e2) : Gc.Few(Ck.Lq(), 1n+_); few)))

def pure.based(+y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs), +b0: Nat, +other: {Nt.Fun.find(fs, Nt.Fn.rt{Co.Code.alloc(b0)}) == Some{Co.Fun.alloc(b0, s, y)} : Maybe<&2, Nt.Fun>}, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +z: Sp.Tree, +vs: Sp.Tree, +b: Nat,
  +le: Cl.Ask(y, b), +heap: Ck.Heap(y, r, g, new, old, k), +sl: Ck.Slots(y, s, m, Sp.Tree.count(vs)), +few: Gc.Few(Ck.Lq(), 1n+Sp.Tree.count(vs)), h: Cp.Based(s, m, r, g, new, old, Nil{}, Sp.Tree.nil{}, z, vs)) ->
  Cp.RowEnds(y, s, m, g, z, vs, b, Cs.Collect(5n+k, b0, b, m, r, g, fs)):
  (+ds, (+x1, (+z1, (+v1, (+raw, (+hold, +arr)))))) = h
  pure.of(y, s, k, fs, core, b0, other, m, r, g, new, old, z, vs, b, le, heap, sl, few, ds, x1, z1, v1, Cp.nil.only(x1, m, new, old, Cp.holds.first(s, m, r, new, old, Nil{}, x1, z1, v1, hold)), raw, hold, arr,
    Cp.raw.last(Hp.Eng.max(g), Sp.Tree.nil{}, z, vs, x1, z1, v1, ds, Nt.Mem.get(m, Nt.Flat.at()), raw))

# over what the slots stand for
def talk.of(+y: Rt.Layout, +s: Ss.Slots, +good: Ct.Good(s), +m0: Ws(), +g0: Hp.Eng, +z: Sp.Tree, +ss: Th.Seens(), +sl: T.Slots(), +new: Ch.Spots(), +old: Ch.Spots(), +t: Ct.Table(s, ss, sl, m0, new, old), +b: Nat, +res: Nt.Res, h: Cp.RowEnds(y, s, m0, g0, z, Ct.Trees(ss), b, res)) -> Ct.RowEnds(y, s, m0, g0, z, ss, b, res):
  match h:
    case Inl{stop}:
      Inl{stop}
    case Inr{Tuple{+hp, Tuple{+m, Tuple{+r, Tuple{+g, Tuple{run, row}}}}}}:
      Inr{(hp, (m, (r, (g, (run, Ct.row.of(y, s, good, m0, g0, z, ss, sl, new, old, t, b, hp, m, r, g, row))))))}

def enough(+y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs), +b0: Nat, +other: {Nt.Fun.find(fs, Nt.Fn.rt{Co.Code.alloc(b0)}) == Some{Co.Fun.alloc(b0, s, y)} : Maybe<&2, Nt.Fun>}, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +z: Sp.Tree, +ss: Th.Seens(), +sl: T.Slots(), +b: Nat,
  +le: Cl.Ask(y, b), +heap: Ck.Heap(y, r, g, new, old, k), +pz: Ak.Pure(z), +flats: Ah.Flats(m, Hp.Eng.max(g)), +hz: Ah.Holds(z, m, new, old, Sp.Regs.next(r)), +t: Ct.Table(s, ss, sl, m, new, old), +room: Ct.Room(y, s, 0n)) ->
  Ct.RowEnds(y, s, m, g, z, ss, b, Cs.Collect(5n+k, b0, b, m, r, g, fs)):
  +vs = Ct.Trees(ss)
  +both = {Ct.slots.ok(y, s, ss, sl, m, new, old, 0n, t, room) : Sp.And(Ck.Slots(y, s, m, Sp.Tree.count(vs)), Gc.Few(Ck.Lq(), Cm.Size(0n, Sp.Tree.count(vs))))}
  talk.of(y, s, Ct.room.good(y, s, 0n, room), m, g, z, ss, sl, new, old, t, b, Cs.Collect(5n+k, b0, b, m, r, g, fs),
    pure.based(y, s, k, fs, core, b0, other, m, r, g, new, old, z, vs, b, le, heap, L.fst(Ck.Slots(y, s, m, Sp.Tree.count(vs)), Gc.Few(Ck.Lq(), Cm.Size(0n, Sp.Tree.count(vs))), both), L.snd(Ck.Slots(y, s, m, Sp.Tree.count(vs)), Gc.Few(Ck.Lq(), Cm.Size(0n, Sp.Tree.count(vs))), both),
      Cp.based(s, m, r, g, new, old, Nil{}, Sp.Tree.nil{}, z, vs, Cd.heap.engine(y, r, g, new, old, k, heap), (Unit{}, (pz, Ct.pure(ss))), flats, (Unit{}, (hz, Ct.table.list(s, ss, sl, m, new, old, t))))))

# With any number of steps
# ------------------------

def late.stop(+y: Rt.Layout, +s: Ss.Slots, +m: Ws(), +g: Hp.Eng, +z: Sp.Tree, +ss: Th.Seens(), +b: Nat, +n: Nat, +k: Nat, +run: Nt.Res, +t: Nt.State, st: Cd.Stopped(y, g, t), l: Sg.Later(n, 5n+k, run, Nt.Res.ret{Nt.Wd.none{}, t})) -> Late(y, s, m, g, z, ss, b, n, k, run):
  match l:
    case Inl{e}:
      Inr{Inl{(t, (e, st))}}
    case Inr{more}:
      Inl{more}

def late.row(+y: Rt.Layout, +s: Ss.Slots, +m: Ws(), +g: Hp.Eng, +z: Sp.Tree, +ss: Th.Seens(), +b: Nat, +n: Nat, +k: Nat, +run: Nt.Res, +hp: Nat, +m2: Ws(), +r2: Sp.Regs, +g2: Hp.Eng, row: Ct.Row(y, s, m, g, z, ss, b, hp, m2, r2, g2), l: Sg.Later(n, 5n+k, run, Nt.Res.ret{Nt.Wd.adr{hp}, Cr.St(m2, r2, g2)})) ->
  Late(y, s, m, g, z, ss, b, n, k, run):
  match l:
    case Inl{e}:
      Inr{Inr{(hp, (m2, (r2, (g2, (e, row)))))}}
    case Inr{more}:
      Inl{more}

def late.of(+y: Rt.Layout, +s: Ss.Slots, +m: Ws(), +g: Hp.Eng, +z: Sp.Tree, +ss: Th.Seens(), +b: Nat, +n: Nat, +k: Nat, +b0: Nat, +r: Sp.Regs, +fs: Cr.Fs(), h: Ct.RowEnds(y, s, m, g, z, ss, b, Cs.Collect(5n+k, b0, b, m, r, g, fs))) -> Late(y, s, m, g, z, ss, b, n, k, Cs.Collect(n, b0, b, m, r, g, fs)):
  match h:
    case Inl{Tuple{+t, Tuple{e, st}}}:
      late.stop(y, s, m, g, z, ss, b, n, k, Cs.Collect(n, b0, b, m, r, g, fs), t, st, Sg.later(n, 5n+k, Nt.Fn.rt{Co.Code.alloc(b0)}, [Nt.Wd.num{b}], Cr.St(m, r, g), fs, Nt.Wd.none{}, t, e))
    case Inr{Tuple{+hp, Tuple{+m2, Tuple{+r2, Tuple{+g2, Tuple{e, row}}}}}}:
      late.row(y, s, m, g, z, ss, b, n, k, Cs.Collect(n, b0, b, m, r, g, fs), hp, m2, r2, g2, row, Sg.later(n, 5n+k, Nt.Fn.rt{Co.Code.alloc(b0)}, [Nt.Wd.num{b}], Cr.St(m, r, g), fs, Nt.Wd.adr{hp}, Cr.St(m2, r2, g2), e))

# LEMMA: the function that collects, with q steps
def collect(+y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs), +b0: Nat, +other: {Nt.Fun.find(fs, Nt.Fn.rt{Co.Code.alloc(b0)}) == Some{Co.Fun.alloc(b0, s, y)} : Maybe<&2, Nt.Fun>}, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +z: Sp.Tree, +ss: Th.Seens(), +sl: T.Slots(), +b: Nat,
  +le: Cl.Ask(y, b), +heap: Ck.Heap(y, r, g, new, old, k), +spans: Ck.Spans(r), +pz: Ak.Pure(z), +flats: Ah.Flats(m, Hp.Eng.max(g)), +hz: Ah.Holds(z, m, new, old, Sp.Regs.next(r)), +t: Ct.Table(s, ss, sl, m, new, old), +room: Ct.Room(y, s, 0n), +q: Nat) ->
  Late(y, s, m, g, z, ss, b, q, k, Cs.Collect(q, b0, b, m, r, g, fs)):
  late.of(y, s, m, g, z, ss, b, q, k, b0, r, fs, enough(y, s, k, fs, core, b0, other, m, r, g, new, old, z, ss, sl, b, le, heap, pz, flats, hz, t, room))

# Rt.alloc
# --------

# the row before the limit (role.of of collect_start.bend)
def free.of(+y: Rt.Layout, +b: Nat, +some: Sp.Le(1n, b), +fine: Sp.Layout.fine(y), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +fit: Sp.Regs.fit(y, r, new, old), ar: Cs.Around(y, r), +lt: Sp.Le(1n+Cs.Sum(b, Sp.Regs.hp(r)), Rt.Layout.lim(y)), +res: Nt.Res,
  run: {res == Nt.Res.ret{Nt.Wd.adr{Sp.Regs.hp(r)}, Cr.St(m, Hp.Regs.at(r, Nat.add(Nt.Byte.words(b), Sp.Regs.hp(r))), g)} : Nt.Res}) -> Cs.Free(y, m, r, g, new, old, b, res):
  (+st, (_, (+lm, (+me, +li)))) = ar
  +hp = Sp.Regs.hp(r)
  +w = Nt.Byte.words(b)
  +le = {Cs.sum.lim(b, hp, Rt.Layout.lim(y), lt) : Sp.Le(Nat.add(w, hp), Rt.Layout.lim(y))}
  +wm = {K.le.trans(Nat.add(w, hp), Rt.Layout.lim(y), Hp.Regs.most(y, r), le, lm) : Sp.Le(Nat.add(w, hp), Hp.Regs.most(y, r))}
  (run, (Wr.fit.move(y, fine, r, new, old, fit, Nat.add(w, hp), L.le.up(w, hp), wm), (K.le.trans(Nat.add(w, hp), Hp.Regs.most(y, r), Sp.Regs.end(r), wm, me),
    Cs.with.room(new, old, hp, w, Cl.Behind(y, Hp.Regs.at(r, Nat.add(w, hp)), b, hp), Cl.behind.of(y, r, b, Cs.room.after(r, b, Rt.Layout.lim(y), some, li, lt), st, Cs.room.sum(r, b, Rt.Layout.lim(y), li, lt)), Hp.apart.hp(y, fine, r, new, old, fit, hp, w, K.le.refl(hp), Inl{wm})))))

def ran.late(+y: Rt.Layout, +s: Ss.Slots, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +z: Sp.Tree, +ss: Th.Seens(), +b: Nat, +q: Nat, +k: Nat, +res: Nt.Res, h: Late(y, s, m, g, z, ss, b, q, k, res)) -> Ran(y, s, m, r, g, new, old, z, ss, b, 1n+q, k, res):
  match h:
    case Inl{more}:
      Inl{more}
    case Inr{ends}:
      Inr{Inr{ends}}

def ran.of(+y: Rt.Layout, +s: Ss.Slots, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +z: Sp.Tree, +ss: Th.Seens(), +b: Nat, +q: Nat, +k: Nat, +b0: Nat, +fs: Cr.Fs(), +one: Sp.Le(1n, b), +fine: Sp.Layout.fine(y), +fit: Sp.Regs.fit(y, r, new, old),
  late: Late(y, s, m, g, z, ss, b, q, k, Cs.Collect(q, b0, b, m, r, g, fs)), goal: Cs.Goal(q, b0, y, fs, b, m, r, g)) -> Ran(y, s, m, r, g, new, old, z, ss, b, 1n+q, k, Cs.Alloc(1n+q, b, m, r, g, fs)):
  match goal:
    case Inl{Tuple{+lt, run}}:
      Inr{Inl{free.of(y, b, one, fine, m, r, g, new, old, fit, Cs.around.of(y, fine, r, new, old, fit), lt, Cs.Alloc(1n+q, b, m, r, g, fs), run)}}
    case Inr{+run}:
      %Equal.sym(Nt.Res, Cs.Alloc(1n+q, b, m, r, g, fs), Cs.Collect(q, b0, b, m, r, g, fs), run) : Ran(y, s, m, r, g, new, old, z, ss, b, 1n+q, k, _)
      ran.late(y, s, m, r, g, new, old, z, ss, b, q, k, Cs.Collect(q, b0, b, m, r, g, fs), late)

# LEMMA: Rt.alloc with 1 + q steps. goal: what its first code does, which is not the same in a main and in a helper
def alloc(+y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs), +b0: Nat, +other: {Nt.Fun.find(fs, Nt.Fn.rt{Co.Code.alloc(b0)}) == Some{Co.Fun.alloc(b0, s, y)} : Maybe<&2, Nt.Fun>}, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +z: Sp.Tree, +ss: Th.Seens(), +sl: T.Slots(), +b: Nat,
  +le: Cl.Ask(y, b), +heap: Ck.Heap(y, r, g, new, old, k), +spans: Ck.Spans(r), +pz: Ak.Pure(z), +flats: Ah.Flats(m, Hp.Eng.max(g)), +hz: Ah.Holds(z, m, new, old, Sp.Regs.next(r)), +t: Ct.Table(s, ss, sl, m, new, old), +room: Ct.Room(y, s, 0n), +q: Nat, +goal: Cs.Goal(q, b0, y, fs, b, m, r, g)) ->
  Ran(y, s, m, r, g, new, old, z, ss, b, 1n+q, k, Cs.Alloc(1n+q, b, m, r, g, fs)):
  (+fine, (+fit, _)) = heap
  ran.of(y, s, m, r, g, new, old, z, ss, b, q, k, b0, fs, Cs.ask.some(y, b, le), fine, fit, collect(y, s, k, fs, core, b0, other, m, r, g, new, old, z, ss, sl, b, le, heap, spans, pz, flats, hz, t, room, q), goal)
