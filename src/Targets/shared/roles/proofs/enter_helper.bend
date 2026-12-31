# roles: from the bytes of the row to Rt.run in a helper
# ======================================================
#
# LEMMA enter: Work.enter.law of steps.bend, with Steps as the steps that are enough. It takes two facts of a collection as parameters
# (Alloc.any, Collect.any): what Rt.alloc and the function behind it come to, with any number of steps.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Se
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_core.bend as Co2
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_more.bend as Mo
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_bytes.bend as Gb
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_tidy.bend as Ti
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Select/proofs/rel_pure.bend as Rp
import ../../../../Compiler/Select/proofs/run_start.bend as Rs
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../target.bend as T
import ../../../Pair/Model/impl.bend as F
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../../Pair/tuning.bend as Tu
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Tus
import ../collect.bend as Co
import ../cut.bend as Cu
import ../names.bend as Nm
import ../slots.bend as Sl
import ../worker.bend as Wo
import ./collect_keeps.bend as Ck
import ./collect_laid.bend as Cg
import ./collect_role.bend as Cl
import ./collect_room.bend as Cm
import ./collect_run.bend as Cr
import ./collect_start.bend as Cs
import ./collect_talk.bend as Ck2
import ./collect_work.bend as Cw
import ./commands_held.bend as Ch
import ./enter_ends.bend as Ee
import ./enter_first.bend as Ei
import ./enter_free.bend as Ef
import ./enter_funs.bend as Eu
import ./enter_low.bend as El
import ./enter_way.bend as Ew
import ./enter_work.bend as Ek
import ./main_end_spec.bend as Wm
import ./main_row_spec.bend as Ms
import ./mark.bend as Mk
import ./role_fine.bend as Rf
import ./slots_table.bend as St
import ./state.bend as Sa
import ./steps.bend as Sp
import ./talk_held.bend as Th
import ./work_row_spec.bend as Wr

def Ws() -> Data:
  List<&2, Nt.Wd>

# What a collection gives
# -----------------------

# Rt.alloc with n steps. k: those that are enough for the collector
def Ran(+y: Rt.Layout, +s: Sl.Slots, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +z: Gc.Tree, +ss: Th.Seens(), +b: Nat, +n: Nat, +k: Nat, +res: Nt.Res) -> Data:
  Gc.Alt(Gc.And({res == Nt.Res.more{} : Nt.Res}, Gc.Lt(n, 6n+k)), Gc.Alt(Cs.Free(y, m, r, g, new, old, b, res), Ck2.RowEnds(y, s, m, g, z, ss, b, res)))

# the function behind it
def Late(+y: Rt.Layout, +s: Sl.Slots, +m: Ws(), +g: Hp.Eng, +z: Gc.Tree, +ss: Th.Seens(), +b: Nat, +n: Nat, +k: Nat, +res: Nt.Res) -> Data:
  Gc.Alt(Gc.And({res == Nt.Res.more{} : Nt.Res}, Gc.Lt(n, 5n+k)), Ck2.RowEnds(y, s, m, g, z, ss, b, res))

# y: the layout of the role
def Alloc.any() -> Type:
  @+y: Rt.Layout -> @+s: Sl.Slots -> @+k: Nat -> @+fs: Cr.Fs() -> @+core: Co2.Core(y, fs) -> @+b0: Nat -> @+other: {Nt.Fun.find(fs, Nt.Fn.rt{Co.Code.alloc(b0)}) == Some{Co.Fun.alloc(b0, s, y)} : Maybe<&2, Nt.Fun>} ->
  @+m: Ws() -> @+r: Gc.Regs -> @+g: Hp.Eng -> @+new: Ch.Spots() -> @+old: Ch.Spots() -> @+z: Gc.Tree -> @+ss: Th.Seens() -> @+sl: St.Slots() -> @+b: Nat ->
  @+le: Cl.Ask(y, b) -> @+heap: Ck.Heap(y, r, g, new, old, k) -> @+spans: Ck.Spans(r) -> @+pz: Ak.Pure(z) -> @+flats: Ah.Flats(m, Hp.Eng.max(g)) -> @+hz: Ah.Holds(z, m, new, old, Gc.Regs.next(r)) -> @+t: Ck2.Table(s, ss, sl, m, new, old) -> @+room: Ck2.Room(y, s, 0n) ->
  @+q: Nat -> @+goal: Cs.Goal(q, b0, y, fs, b, m, r, g) -> Ran(y, s, m, r, g, new, old, z, ss, b, 1n+q, k, Cs.Alloc(1n+q, b, m, r, g, fs))

def Collect.any() -> Type:
  @+y: Rt.Layout -> @+s: Sl.Slots -> @+k: Nat -> @+fs: Cr.Fs() -> @+core: Co2.Core(y, fs) -> @+b0: Nat -> @+other: {Nt.Fun.find(fs, Nt.Fn.rt{Co.Code.alloc(b0)}) == Some{Co.Fun.alloc(b0, s, y)} : Maybe<&2, Nt.Fun>} ->
  @+m: Ws() -> @+r: Gc.Regs -> @+g: Hp.Eng -> @+new: Ch.Spots() -> @+old: Ch.Spots() -> @+z: Gc.Tree -> @+ss: Th.Seens() -> @+sl: St.Slots() -> @+b: Nat ->
  @+le: Cl.Ask(y, b) -> @+heap: Ck.Heap(y, r, g, new, old, k) -> @+spans: Ck.Spans(r) -> @+pz: Ak.Pure(z) -> @+flats: Ah.Flats(m, Hp.Eng.max(g)) -> @+hz: Ah.Holds(z, m, new, old, Gc.Regs.next(r)) -> @+t: Ck2.Table(s, ss, sl, m, new, old) -> @+room: Ck2.Room(y, s, 0n) ->
  @+q: Nat -> Late(y, s, m, g, z, ss, b, q, k, Cs.Collect(q, b0, b, m, r, g, fs))

# Less steps
# ----------

def fn.more(+n: Nat, +j: Nat, +f: Nt.Fn, +ws: Ws(), +s: Nt.State, +fs: Cr.Fs()) -> Mo.Same(Gc.Fn.run(n, f, ws, s, fs), Gc.Fn.run(Nat.add(n, j), f, ws, s, fs)):
  Mo.same.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), c => Nt.Ins.run(n, c, ws, s, fs), c => Nt.Ins.run(Nat.add(n, j), c, ws, s, fs), +c => Mo.more.go(n, c, j, ws, s, fs))

def less.got(+y: Rt.Layout, +bs: T.Bytes(), -at: Ss.Here -> Data, +b: Nat, +n: Nat, +n2: Nat, +res: Nt.Res, lt: Gc.Lt(n, b), got: Ew.Got(y, bs, at, b, n2, res)) -> Ew.Got(y, bs, at, b, n, res):
  match got:
    case Inl{none}:
      Inl{none}
    case Inr{Inl{Tuple{e, _}}}:
      Inr{Inl{(e, lt)}}
    case Inr{Inr{h}}:
      Inr{Inr{h}}

def less(+y: Rt.Layout, +bs: T.Bytes(), -at: Ss.Here -> Data, +b: Nat, +n: Nat, +n2: Nat, +res: Nt.Res, +res2: Nt.Res, lt: Gc.Lt(n, b), same: Mo.Same(res, res2), got: Ew.Got(y, bs, at, b, n2, res2)) -> Ew.Got(y, bs, at, b, n, res):
  match same:
    case Inl{e}:
      Inr{Inl{(e, lt)}}
    case Inr{e}:
      less.got(y, bs, at, b, n, n2, res, lt, (%e : Ew.Got(y, bs, at, b, n2, _); got))

# from two steps on it is enough
def from.two(n: Nat, +y: Rt.Layout, +bs: T.Bytes(), -at: Ss.Here -> Data, +k: Nat, +f: Nt.Fn, +ws: Ws(), +s: Nt.State, +fs: Cr.Fs(), two: @+q: Nat -> Ew.Got(y, bs, at, 6n+k, 2n+q, Gc.Fn.run(2n+q, f, ws, s, fs))) -> Ew.Got(y, bs, at, 6n+k, n, Gc.Fn.run(n, f, ws, s, fs)):
  match n:
    case 0n:
      less(y, bs, at, 6n+k, 0n, 2n, Gc.Fn.run(0n, f, ws, s, fs), Gc.Fn.run(2n, f, ws, s, fs), K.le.add(1n, 5n+k), fn.more(0n, 2n, f, ws, s, fs), two(0n))
    case 1n+0n:
      less(y, bs, at, 6n+k, 1n, 2n, Gc.Fn.run(1n, f, ws, s, fs), Gc.Fn.run(2n, f, ws, s, fs), K.le.add(2n, 4n+k), fn.more(1n, 1n, f, ws, s, fs), two(0n))
    case 1n+(1n+(+q)):
      two(q)

# Between two steps
# -----------------

def cell.pure(+u: Nat, +f: Nt.Fn, +zs: Gc.Tree, h: Ak.Pure(zs)) -> Ak.Pure(Sa.Stop.cell(u, f, zs)):
  ({==}, ({==}, h))

def stop.pure(+u: Nat, c: Sa.Stop) -> Ak.Pure(Sa.Stop.tree(u, c)):
  match c:
    case Sa.Stop.none{}:
      {==}
    case Sa.Stop.next{}:
      cell.pure(u, Nt.Fn.rt{Wo.Code.next(u)}, Gc.Tree.nil{}, Unit{})
    case Sa.Stop.refused{}:
      cell.pure(u, Cu.Hook.fn(), Sa.Refused.trees(), ({==}, ({==}, Unit{})))
    case Sa.Stop.at{+d}:
      cell.pure(u, Ss.Call.fn(d), Ss.Call.trees(d), Rp.call(d))

# what is known of the layout y of a target
def Fits(+y: Rt.Layout) -> Data:
  Gc.And(Cm.Laid(y), Gc.And(Gc.Le(4n, Nat.sub(Rt.Layout.nursery(Ef.Lay(y)), Rt.Layout.spare(Ef.Lay(y)))), Gc.Le(40n, Nat.mul(Rt.Layout.pages(y), Nt.Page.words()))))

def laid.low(+y: Rt.Layout, h: Cm.Laid(y)) -> El.Laid(Ef.Lay(y), Sl.Slots.of(y)):
  (lo, (+e, _)) = h
  +c = U32.to_nat(Sl.Slots.count())
  (lo, L.eq.le(Nat.add(c, Nat.add(Rt.Layout.start(y), c)), Rt.Layout.start(Ef.Lay(y)), e))

# the role: y is the layout of the target, u the number of its first function
def Has(+y: Rt.Layout, +u: Nat, +fs: Cr.Fs()) -> Data:
  Gc.And(Gc.Funs.in(Cw.Funs(u, y), fs), {Nt.Fun.find(fs, Nt.Fn.rt{Co.Code.alloc(Wo.Code.alloc(u))}) == Some{Co.Fun.alloc(Wo.Code.alloc(u), Sl.Slots.of(y), Ef.Lay(y))} : Maybe<&2, Nt.Fun>})

def Enough(+max: Nat) -> Nat:
  8n+Nat.double(Nat.double(Nat.mul(max, Nt.Page.words())))

def much(+g: Hp.Eng, +max: Nat, +em: {Hp.Eng.max(g) == max : Nat}) -> Ti.Much(g, Enough(max)):
  %em : Gc.Le(8n+Nat.double(Nat.double(Nat.mul(Hp.Eng.max(g), Nt.Page.words()))), Enough(_))
  K.le.refl(8n+Nat.double(Nat.double(Nat.mul(Hp.Eng.max(g), Nt.Page.words()))))

def ran.got(+z: Rt.Layout, +fine: Gc.Layout.fine(z), +max: Nat, +st: Ek.Bls(), +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +u: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +c: Sa.Stop, +qs: Th.Nexts(), +ss: Th.Seens(), +laid: El.Laid(z, s), talk: Sa.Work.talk(t),
  +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), same: El.Same(cs, Ss.Fix.bs(Ek.Fix(z, max, st, ps)), t, us, run, c, qs, ss, Ss.Here{m, r, g, new, old}), own: El.Own(Ek.Fix(z, max, st, ps), s, u, c, ss, Ss.Here{m, r, g, new, old}),
  +bs: T.Bytes(), +some: Gc.Le(1n, By.len(bs)), +n: Nat, +k: Nat, +res: Nt.Res, h: Ran(z, s, m, r, g, new, old, Sa.Stop.tree(u, c), ss, By.len(bs), n, k, res)) -> Ew.Got(z, bs, e => Ek.Enter(Ek.Fix(z, max, st, ps), gs, u, s, cs, q, t, us, e), 6n+k, n, res):
  match h:
    case Inl{more}:
      Inr{Inl{more}}
    case Inr{Inl{free}}:
      Ek.free(z, fine, max, st, ps, gs, u, s, cs, q, t, us, run, c, qs, ss, laid, talk, m, r, g, new, old, same, own, bs, some, n, 6n+k, res, free)
    case Inr{Inr{Inl{Tuple{+w, Tuple{e, _}}}}}:
      Inl{(w, e)}
    case Inr{Inr{Inr{Tuple{+a, Tuple{+m2, Tuple{+r2, Tuple{+g2, Tuple{e, row}}}}}}}}:
      Ek.moved(z, fine, max, st, ps, gs, u, s, cs, q, t, us, run, c, qs, ss, laid, talk, m, r, g, new, old, same, own, bs, some, n, 6n+k, res, a, m2, r2, g2, e, row)

# a row that is not too long
def small.two(any: Alloc.any(), +y: Rt.Layout, +fits: Fits(y), +fine: Gc.Layout.fine(Ef.Lay(y)), +max: Nat, +st: Ek.Bls(), +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +u: Nat, +has: Has(y, u, gs), +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +c: Sa.Stop, +qs: Th.Nexts(), +ss: Th.Seens(), talk: Sa.Work.talk(t),
  +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), same: El.Same(cs, Ss.Fix.bs(Ek.Fix(Ef.Lay(y), max, st, ps)), t, us, run, c, qs, ss, Ss.Here{m, r, g, new, old}),
  +sl: St.Slots(), +table: Th.Table(ss, sl, m, new, old, Sl.Slots.states(Sl.Slots.of(y)), Sl.Slots.most(Sl.Slots.of(y))), +floor: Sa.Bottom.at(Ss.Here{m, r, g, new, old}), +spans: Sa.Spans.at(Ss.Here{m, r, g, new, old}), +live: Hp.Live(Ef.Lay(y), Gc.Lim.none{}, max, r, g, new, old), +flats: Ah.Flats(m, max), +next: Sa.Next.holds(Ss.Here{m, r, g, new, old}, Sa.Stop.tree(u, c)),
  +bs: T.Bytes(), +some: Gc.Le(1n, By.len(bs)), +le: Gc.Le(By.len(bs), Rt.Layout.input(Ef.Lay(y))), +n: Nat) -> Ew.Got(Ef.Lay(y), bs, e => Ek.Enter(Ek.Fix(Ef.Lay(y), max, st, ps), gs, u, Sl.Slots.of(y), cs, q, t, us, e), 6n+Enough(max), 1n+n, Cs.Alloc(1n+n, By.len(bs), m, r, g, gs)):
  (+laid, (+four, _)) = fits
  (+linked, +other) = has
  +z = Ef.Lay(y)
  +s = Sl.Slots.of(y)
  +b = By.len(bs)
  +b0 = Wo.Code.alloc(u)
  +fit = {Ee.live.fit(z, Gc.Lim.none{}, max, r, g, new, old, live) : Gc.Regs.fit(z, r, new, old)}
  +pg = {Ee.live.pages(z, Gc.Lim.none{}, max, r, g, new, old, live) : {Gc.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}}
  +em = {Ee.live.max(z, Gc.Lim.none{}, max, r, g, new, old, live) : {Hp.Eng.max(g) == max : Nat}}
  +ok = {Gr.live.engine(z, Gc.Lim.none{}, max, r, g, new, old, live) : En.Engine(g)}
  +sp = {Ek.spans.from(r, m, g, new, old, spans) : Ck.Spans(r)}
  +k = Enough(max)
  ran.got(z, fine, max, st, ps, gs, u, s, cs, q, t, us, run, c, qs, ss, laid.low(y, laid), talk, m, r, g, new, old, same, ((sl, table), ((floor, spans), ((live, flats), next))), bs, some, 1n+n, k, Cs.Alloc(1n+n, b, m, r, g, gs),
    any(z, s, k, gs, Cw.core(u, y, gs, linked), b0, other, m, r, g, new, old, Sa.Stop.tree(u, c), ss, sl, b, (le, (some, four)), (fine, (fit, (pg, (ok, much(g, max, em))))), sp, stop.pure(u, c), (%Equal.sym(Nat, Hp.Eng.max(g), max, em) : Ah.Flats(m, _); flats),
      (%Equal.sym(Nt.Wd, Gc.Regs.next(r), Mk.Regs.next(r), Ek.next.same(r)) : Ah.Holds(Sa.Stop.tree(u, c), m, new, old, _); next), table, Cm.room(y, laid, 0n, {==}), n,
      Ef.either.run(n, u, y, fine, gs, Cw.start(u, y, gs, linked), b, le, Gb.alloc.ask(z, fine, b, le), m, r, g, sp, En.cap.of(g, Gc.Regs.end(r), ok, pg), Cs.around.of(z, fine, r, new, old, fit))))

def any.two(any: Alloc.any(), +y: Rt.Layout, +fits: Fits(y), +fine: Gc.Layout.fine(Ef.Lay(y)), +max: Nat, +st: Ek.Bls(), +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +u: Nat, +has: Has(y, u, gs), +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +c: Sa.Stop, +qs: Th.Nexts(), +ss: Th.Seens(), talk: Sa.Work.talk(t),
  +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), same: El.Same(cs, Ss.Fix.bs(Ek.Fix(Ef.Lay(y), max, st, ps)), t, us, run, c, qs, ss, Ss.Here{m, r, g, new, old}),
  +sl: St.Slots(), +table: Th.Table(ss, sl, m, new, old, Sl.Slots.states(Sl.Slots.of(y)), Sl.Slots.most(Sl.Slots.of(y))), +floor: Sa.Bottom.at(Ss.Here{m, r, g, new, old}), +spans: Sa.Spans.at(Ss.Here{m, r, g, new, old}), +live: Hp.Live(Ef.Lay(y), Gc.Lim.none{}, max, r, g, new, old), +flats: Ah.Flats(m, max), +next: Sa.Next.holds(Ss.Here{m, r, g, new, old}, Sa.Stop.tree(u, c)),
  +bs: T.Bytes(), +some: Gc.Le(1n, By.len(bs)), +n: Nat, o: Gc.Alt(Gc.Le(By.len(bs), Rt.Layout.input(Ef.Lay(y))), Gc.Le(1n+Rt.Layout.input(Ef.Lay(y)), By.len(bs)))) ->
  Ew.Got(Ef.Lay(y), bs, e => Ek.Enter(Ek.Fix(Ef.Lay(y), max, st, ps), gs, u, Sl.Slots.of(y), cs, q, t, us, e), 6n+Enough(max), 2n+n, Cs.Alloc(2n+n, By.len(bs), m, r, g, gs)):
  match o:
    case Inl{+le}:
      small.two(any, y, fits, fine, max, st, ps, gs, u, has, cs, q, t, us, run, c, qs, ss, talk, m, r, g, new, old, same, sl, table, floor, spans, live, flats, next, bs, some, le, 1n+n)
    case Inr{+big}:
      Inl{(Cr.St(m, r, g), Ef.big.run(n, u, y, gs, Cw.start(u, y, gs, L.fst(Gc.Funs.in(Cw.Funs(u, y), gs), {Nt.Fun.find(gs, Nt.Fn.rt{Co.Code.alloc(Wo.Code.alloc(u))}) == Some{Co.Fun.alloc(Wo.Code.alloc(u), Sl.Slots.of(y), Ef.Lay(y))} : Maybe<&2, Nt.Fun>}, has)),
        L.snd(Gc.Funs.in(Cw.Funs(u, y), gs), {Nt.Fun.find(gs, Nt.Fn.rt{Co.Code.alloc(Wo.Code.alloc(u))}) == Some{Co.Fun.alloc(Wo.Code.alloc(u), Sl.Slots.of(y), Ef.Lay(y))} : Maybe<&2, Nt.Fun>}, has), By.len(bs), big, m, r, g,
        Cl.hp.start(Ef.Lay(y), r, new, old, Ee.live.fit(Ef.Lay(y), Gc.Lim.none{}, max, r, g, new, old, live))))}

# LEMMA: Rt.alloc between two steps of a helper
def between(any: Alloc.any(), +y: Rt.Layout, +fits: Fits(y), +fine: Gc.Layout.fine(Ef.Lay(y)), +max: Nat, +st: Ek.Bls(), +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +u: Nat, +has: Has(y, u, gs), +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +c: Sa.Stop, +qs: Th.Nexts(), +talk: Sa.Work.talk(t),
  h: Ss.Here, p: El.Parts(Ek.Fix(Ef.Lay(y), max, st, ps), Sl.Slots.of(y), u, cs, t, us, run, c, qs, h), +bs: T.Bytes(), +some: Gc.Le(1n, By.len(bs)), +n: Nat) ->
  Ew.Got(Ef.Lay(y), bs, e => Ek.Enter(Ek.Fix(Ef.Lay(y), max, st, ps), gs, u, Sl.Slots.of(y), cs, q, t, us, e), 6n+Enough(max), n, Ew.Alloc(gs, n, bs, Ss.Here.state(h))):
  match h p:
    case Ss.Here{+m, +r, +g, +new, +old} Tuple{+ss, Tuple{+same, Tuple{Tuple{+sl, +table}, Tuple{Tuple{+floor, +spans}, Tuple{Tuple{+live, +flats}, +next}}}}}:
      from.two(n, Ef.Lay(y), bs, e => Ek.Enter(Ek.Fix(Ef.Lay(y), max, st, ps), gs, u, Sl.Slots.of(y), cs, q, t, us, e), Enough(max), Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{By.len(bs)}], Cr.St(m, r, g), gs,
        +i => any.two(any, y, fits, fine, max, st, ps, gs, u, has, cs, q, t, us, run, c, qs, ss, talk, m, r, g, new, old, same, sl, table, floor, spans, live, flats, next, bs, some, i, M.le.or(By.len(bs), Rt.Layout.input(Ef.Lay(y)))))

# The first row
# -------------

def late.got(+z: Rt.Layout, +fine: Gc.Layout.fine(z), +max: Nat, +st: Ek.Bls(), +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +u: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +rs: List<&2, T.Bytes()>, +laid: El.Laid(z, s), +g0: Hp.Eng, +em: {Hp.Eng.max(g0) == max : Nat},
  +bs: T.Bytes(), +some: Gc.Le(1n, By.len(bs)), +n: Nat, +k: Nat, +res: Nt.Res, h: Late(z, s, Ef.First.mem(Nil{}), g0, Gc.Tree.leaf{Nt.Wd.nil{}}, Nil{}, By.len(bs), n, k, res)) ->
  Ew.Got(z, bs, e => Ek.Enter(Ek.Fix(z, max, st, ps), gs, u, s, cs, q, Ro.Talk.new(False{}, rs), Nil{}, e), 6n+k, 1n+n, res):
  match h:
    case Inl{more}:
      Inr{Inl{more}}
    case Inr{Inl{Tuple{+w, Tuple{e, _}}}}:
      Inl{(w, e)}
    case Inr{Inr{Tuple{+a, Tuple{+m2, Tuple{+r2, Tuple{+g2, Tuple{e, row}}}}}}}:
      Ei.fresh(z, fine, max, st, ps, gs, u, s, cs, q, rs, laid, g0, em, bs, some, 1n+n, 6n+k, res, a, m2, r2, g2, e, row)

def pages.role(+y: Rt.Layout, +max: Nat, h: Cm.Laid(y), +le: Gc.Le(Rt.Layout.pages(y), max)) -> Gc.Le(Rt.Layout.pages(Ef.Lay(y)), max):
  (_, (_, (_, (_, +ep)))) = h
  %Equal.sym(Nat, Rt.Layout.pages(Ef.Lay(y)), Rt.Layout.pages(y), ep) : Gc.Le(_, max)
  le

def first.two(late: Collect.any(), +y: Rt.Layout, +fits: Fits(y), +fine: Gc.Layout.fine(Ef.Lay(y)), +max: Nat, +st: Ek.Bls(), +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +u: Nat, +has: Has(y, u, gs), +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +rs: List<&2, T.Bytes()>, +oks: List<&2, Bool>, +le: Gc.Le(Rt.Layout.pages(y), max), +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())),
  +bs: T.Bytes(), +some: Gc.Le(1n, By.len(bs)), +n: Nat, o: Gc.Alt(Gc.Le(By.len(bs), Rt.Layout.input(Ef.Lay(y))), Gc.Le(1n+Rt.Layout.input(Ef.Lay(y)), By.len(bs)))) ->
  Ew.Got(Ef.Lay(y), bs, e => Ek.Enter(Ek.Fix(Ef.Lay(y), max, st, ps), gs, u, Sl.Slots.of(y), cs, q, Ro.Talk.new(False{}, rs), Nil{}, e), 6n+Enough(max), 2n+n, Cs.Collect(1n+n, Wo.Code.alloc(u), By.len(bs), Ef.First.mem(Nil{}), Cm.First.regs(y), Ei.Eng(y, max, oks), gs)):
  match fits has o:
    case Tuple{+laid, Tuple{+four, _}} Tuple{+linked, +other} Inl{+small}:
      +z = Ef.Lay(y)
      +s = Sl.Slots.of(y)
      +m = Ef.First.mem(Nil{})
      +g = Ei.Eng(y, max, oks)
      +k = Enough(max)
      +both = {Cm.first.heap(y, laid, fine, max, oks, le, most, k, much(g, max, {==})) : Gc.And(Ck.Heap(z, Cm.First.regs(y), g, Nil{}, Nil{}, k), Ck.Spans(Cm.First.regs(y)))}
      +flats = {Ah.flats.move(Nil{}, m, max, {==}, Rs.start.flats(z, fine, max, pages.role(y, max, laid, le))) : Ah.Flats(m, max)}
      late.got(z, fine, max, st, ps, gs, u, s, cs, q, rs, laid.low(y, laid), g, {==}, bs, some, 1n+n, k, Cs.Collect(1n+n, Wo.Code.alloc(u), By.len(bs), m, Cm.First.regs(y), g, gs),
        late(z, s, k, gs, Cw.core(u, y, gs, linked), Wo.Code.alloc(u), other, m, Cm.First.regs(y), g, Nil{}, Nil{}, Gc.Tree.leaf{Nt.Wd.nil{}}, Nil{}, Nil{}, By.len(bs), (small, (some, four)), L.fst(Ck.Heap(z, Cm.First.regs(y), g, Nil{}, Nil{}, k), Ck.Spans(Cm.First.regs(y)), both),
          L.snd(Ck.Heap(z, Cm.First.regs(y), g, Nil{}, Nil{}, k), Ck.Spans(Cm.First.regs(y)), both), {==}, flats, Inl{({==}, {==})}, (({==}, (K.le.of_zero(Sl.Slots.most(s)), Unit{})), (Unit{}, Unit{})), Cm.room(y, laid, 0n, {==}), 1n+n))
    case _ Tuple{_, +other} Inr{+big}:
      +m = Ef.First.mem(Nil{})
      +g = Ei.Eng(y, max, oks)
      Inl{(Cr.St(m, Cm.First.regs(y), g), Ef.big.collect(n, u, y, gs, other, By.len(bs), big, m, Cm.First.regs(y), g))}

# LEMMA: Rt.alloc before the first row
def begins(late: Collect.any(), +y: Rt.Layout, +fits: Fits(y), +fine: Gc.Layout.fine(Ef.Lay(y)), +max: Nat, +st: Ek.Bls(), +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +u: Nat, +has: Has(y, u, gs), +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +rs: List<&2, T.Bytes()>, +oks: List<&2, Bool>, +le: Gc.Le(Rt.Layout.pages(y), max), +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())),
  +bs: T.Bytes(), +some: Gc.Le(1n, By.len(bs)), +n: Nat) ->
  Ew.Got(Ef.Lay(y), bs, e => Ek.Enter(Ek.Fix(Ef.Lay(y), max, st, ps), gs, u, Sl.Slots.of(y), cs, q, Ro.Talk.new(False{}, rs), Nil{}, e), 6n+Enough(max), n, Ew.Alloc(gs, n, bs, Gc.Start.state(y, max, oks))):
  (+laid, (_, +l40)) = fits
  (+linked, _) = has
  +b = By.len(bs)
  from.two(n, Ef.Lay(y), bs, e => Ek.Enter(Ek.Fix(Ef.Lay(y), max, st, ps), gs, u, Sl.Slots.of(y), cs, q, Ro.Talk.new(False{}, rs), Nil{}, e), Enough(max), Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{b}], Gc.Start.state(y, max, oks), gs,
    +i => (%Equal.sym(Nt.Res, Gc.Fn.run(2n+i, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{b}], Gc.Start.state(y, max, oks), gs), Cs.Collect(1n+i, Wo.Code.alloc(u), b, Ef.First.mem(Nil{}), Cm.First.regs(y), Ei.Eng(y, max, oks), gs), Ei.starts(1n+i, u, y, laid, l40, gs, Cw.start(u, y, gs, linked), b, max, oks)) :
        Ew.Got(Ef.Lay(y), bs, e => Ek.Enter(Ek.Fix(Ef.Lay(y), max, st, ps), gs, u, Sl.Slots.of(y), cs, q, Ro.Talk.new(False{}, rs), Nil{}, e), 6n+Enough(max), 2n+i, _);
      first.two(late, y, (laid, L.snd(Cm.Laid(y), Gc.And(Gc.Le(4n, Nat.sub(Rt.Layout.nursery(Ef.Lay(y)), Rt.Layout.spare(Ef.Lay(y)))), Gc.Le(40n, Nat.mul(Rt.Layout.pages(y), Nt.Page.words()))), fits)), fine, max, st, ps, gs, u, has, cs, q, rs, oks, le, most, bs, some, i, M.le.or(b, Rt.Layout.input(Ef.Lay(y))))))

# The row has a byte
# ------------------

def write.some(last: Bool, +n: Nat, +tail: T.Bytes(), more: Nat -> T.Bytes() -> T.Bytes()) -> Gc.Le(1n, By.len(F.Field.write(last, n, tail, more))):
  match last:
    case True{}:
      K.le.add(1n, By.len(tail))
    case False{}:
      K.le.of_zero(By.len(more(Nat.div(n, 128n), tail)))

def go.some(k: Nat, +n: Nat, +tail: T.Bytes()) -> Gc.Le(1n, By.len(F.Field.go(k, n, tail))):
  match k:
    case 0n:
      K.le.add(1n, By.len(tail))
    case 1n+(+j):
      write.some(Nat.is_lt(n, 128n), n, tail, m => bs => F.Field.go(j, m, bs))

def put.some(+n: Nat, +tail: T.Bytes()) -> Gc.Le(1n, By.len(F.Field.put(n, tail))):
  go.some(n, n, tail)

def say.some(s: Ro.Say<T.Bytes()>, +tail: T.Bytes()) -> Gc.Le(1n, By.len(Ro.Say.put(s, tail))):
  match s:
    case Ro.Say.begin{+i}:
      put.some(1n, Ro.Bytes.put(i, tail))
    case Ro.Say.response{+r}:
      put.some(2n, Ro.Bytes.put(r, tail))
    case Ro.Say.submit{+t, +h}:
      put.some(3n, Ro.Name.put(t, Ro.Handle.put(h, tail)))
    case Ro.Say.cancel{+t}:
      put.some(4n, Ro.Name.put(t, tail))
    case Ro.Say.local{+t}:
      put.some(6n, Ro.Name.put(t, tail))
    case Ro.Say.value{+t, +h}:
      put.some(7n, Ro.Name.put(t, Ro.Handle.put(h, tail)))
    case Ro.Say.evict{+cells}:
      put.some(9n, Ro.Names.list(cells, tail))
    case Ro.Say.welcome{+yes}:
      put.some(Bool.pick(Nat, yes, 11n, 12n), tail)

def row.some(ss: List<&2, Ro.Say<T.Bytes()>>) -> Gc.Le(1n, By.len(Ro.Says.bytes(ss))):
  match ss:
    case Nil{}:
      put.some(0n, Nil{})
    case Con{s, +rest}:
      say.some(s, Ro.Says.bytes(rest))

# The law
# -------

# the steps that are enough, for each row
def Steps(r: Sa.Role) -> Nat -> Nat:
  _ => 6n+Enough(Ss.Fix.max(Sa.Role.fix(r)))

def funs.same(~memory: Rt.Layout, src: Rup.Source) -> {Ew.Source.funs(src) == Rf.Src.funs(~memory, src) : Cr.Fs()}:
  match src:
    case Rup.Source{_, _, _}:
      {==}

# what Enters says of the heap
def At(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +h: Ss.Here) -> Data:
  Hp.Ex(List<&2, Th.Call>, js => Hp.Ex(Sa.Stop, c => Hp.Ex(Th.Nexts(), qs => Wr.Work.steps(r, t, us, js, c, qs, h))))

def fix.layout(-z: Rt.Layout, -q: Gc.Lim, -max: Nat, -st: Ek.Bls(), -ps: List<&2, Fs.Part>, h: Ss.Fix.fine(Ss.Fix{z, q, max, st, ps})) -> Gc.Layout.fine(z):
  (f, _) = h
  f

def lay.is(+y: Rt.Layout) -> {Sl.Layout.role(y) == Ef.Lay(y) : Rt.Layout}:
  {==}

# the state before the row
def state.got(any: Alloc.any(), late: Collect.any(), +y: Rt.Layout, +fits: Fits(y), +fine: Gc.Layout.fine(Ef.Lay(y)), +max: Nat, +st: Ek.Bls(), +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +u: Nat, +has: Has(y, u, gs), +cs: List<&2, Cu.Cut>, +q: Fs.Prog, run: Ro.Run, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +s: Nt.State,
  h: Gc.Alt(Gc.And(Sa.Role.starts(y, max, False{}, run, t, s), {us == Nil{} : Ro.Table(Pa.Offer)}), Gc.And(Sa.Work.talk(t), Sa.Work.is_at(Sa.Role{Ek.Fix(Ef.Lay(y), max, st, ps), gs, u, Sl.Slots.of(y), cs, q}, t, s, us))), +bs: T.Bytes(), +some: Gc.Le(1n, By.len(bs)), +n: Nat) ->
  Ew.Got(Ef.Lay(y), bs, e => Ek.Enter(Ek.Fix(Ef.Lay(y), max, st, ps), gs, u, Sl.Slots.of(y), cs, q, t, us, e), 6n+Enough(max), n, Ew.Alloc(gs, n, bs, s)):
  match run h:
    case Ro.Run{_, _, _, +rs} Inl{Tuple{Tuple{+et, Tuple{+oks, Tuple{+es, Tuple{+le, +most}}}}, +eu}}:
      %Equal.sym(Ro.Talk, t, Ro.Talk.new(False{}, rs), et) : Ew.Got(Ef.Lay(y), bs, e => Ek.Enter(Ek.Fix(Ef.Lay(y), max, st, ps), gs, u, Sl.Slots.of(y), cs, q, _, us, e), 6n+Enough(max), n, Ew.Alloc(gs, n, bs, s))
      %Equal.sym(Ro.Table(Pa.Offer), us, Nil{}, eu) : Ew.Got(Ef.Lay(y), bs, e => Ek.Enter(Ek.Fix(Ef.Lay(y), max, st, ps), gs, u, Sl.Slots.of(y), cs, q, Ro.Talk.new(False{}, rs), _, e), 6n+Enough(max), n, Ew.Alloc(gs, n, bs, s))
      %Equal.sym(Nt.State, s, Gc.Start.state(y, max, oks), es) : Ew.Got(Ef.Lay(y), bs, e => Ek.Enter(Ek.Fix(Ef.Lay(y), max, st, ps), gs, u, Sl.Slots.of(y), cs, q, Ro.Talk.new(False{}, rs), Nil{}, e), 6n+Enough(max), n, Ew.Alloc(gs, n, bs, _))
      begins(late, y, fits, fine, max, st, ps, gs, u, has, cs, q, rs, oks, le, most, bs, some, n)
    case _ Inr{Tuple{+talk, Tuple{+js, Tuple{+c, Tuple{+qs, Tuple{+h, Tuple{+es, rests}}}}}}}:
      %Equal.sym(Nt.State, s, Ss.Here.state(h), es) : Ew.Got(Ef.Lay(y), bs, e => Ek.Enter(Ek.Fix(Ef.Lay(y), max, st, ps), gs, u, Sl.Slots.of(y), cs, q, t, us, e), 6n+Enough(max), n, Ew.Alloc(gs, n, bs, _))
      between(any, y, fits, fine, max, st, ps, gs, u, has, cs, q, t, us, js, c, qs, talk, h, El.parts(Ek.Fix(Ef.Lay(y), max, st, ps), gs, u, Sl.Slots.of(y), cs, q, t, us, js, c, qs, h, rests), bs, some, n)

def Role.of(~memory: Rt.Layout, ~limits: Cfg.Limits, +q: Fs.Prog, +src: Rup.Source, +max: Nat) -> Sa.Role:
  Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max)

def role.enter(~memory: Rt.Layout, ~limits: Cfg.Limits, any: Alloc.any(), late: Collect.any(), +fits: Fits(memory), +src: Rup.Source, +max: Nat, +names: B.Names, q: Fs.Prog, +run: Ro.Run, e: {Wo.Prog.worker(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>},
  fine: Rf.Role.fine(Role.of(~memory, ~limits, q, src, max)), built: Wr.Work.built(memory, Nm.Prog.names(q), names, Role.of(~memory, ~limits, q, src, max)), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +st: Nt.State, h: Sp.Work.before(~memory, Role.of(~memory, ~limits, q, src, max), run, t, us, st), +ss: List<&2, Ro.Say<T.Bytes()>>, +n: Nat) ->
  Sp.Enters(Rf.Src.funs(~memory, src), Ef.Lay(memory), ss, x => At(Role.of(~memory, ~limits, q, src, max), t, us, x), 6n+Enough(max), n, Nt.Program.turn(n, Rup.Source.program(~memory, src), Ro.Says.bytes(ss), st)):
  match q fine built h:
    case Fs.Prog{+s0, +ps} Tuple{fix, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, own}}}} h:
      +p = {Fs.Prog{s0, ps} : Fs.Prog}
      +gs = Rf.Src.funs(~memory, src)
      +u = Rf.First(~limits, p)
      +cs = Rf.Prog.cuts(p, Cu.End.call{})
      +bs = Ro.Says.bytes(ss)
      +e1 = Se.Home.blocks(~limits, s0)
      +e2 = Rf.Homes(~limits, ps, Cu.End.call{})
      +has = {(Eu.linked(~memory, ~limits, Fs.Prog{s0, ps}, src, e), Eu.collects(u, memory, Nm.Prog.names(p), Wo.Cuts.parts(cs, Nm.Prog.names(p)), gs, own)) : Has(memory, u, gs)}
      Ew.way(~memory, src, gs, funs.same(~memory, src), Ef.Lay(memory), ss, x => At(Role.of(~memory, ~limits, p, src, max), t, us, x), 6n+Enough(max), n, st,
        _ => state.got(any, late, memory, fits, (%lay.is(memory) : Gc.Layout.fine(_); fix.layout(Sl.Layout.role(memory), Gc.Lim.none{}, max, e1, e2, fix)), max, e1, e2, gs, u, has, cs, p, run, t, us, st, h, bs, row.some(ss), n))

# the same with the parts of the role by their names
def enter.role(~memory: Rt.Layout, ~limits: Cfg.Limits, +src: Rup.Source, +max: Nat, q: Fs.Prog, +ss: List<&2, Ro.Say<T.Bytes()>>, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +n: Nat, +st: Nt.State,
  h: Sp.Enters(Rf.Src.funs(~memory, src), Ef.Lay(memory), ss, x => At(Role.of(~memory, ~limits, q, src, max), t, us, x), 6n+Enough(max), n, Nt.Program.turn(n, Rup.Source.program(~memory, src), Ro.Says.bytes(ss), st))) ->
  Sp.Enters(Wm.Role.funs(Role.of(~memory, ~limits, q, src, max)), Ms.Role.y(Role.of(~memory, ~limits, q, src, max)), ss, x => At(Role.of(~memory, ~limits, q, src, max), t, us, x), Steps(Role.of(~memory, ~limits, q, src, max))(By.len(Ro.Says.bytes(ss))), n, Nt.Program.turn(n, Rup.Source.program(~memory, src), Ro.Says.bytes(ss), st)):
  match q h:
    case Fs.Prog{_, _} h:
      h

def enter.of(~memory: Rt.Layout, ~limits: Cfg.Limits, any: Alloc.any(), late: Collect.any(), +fits: Fits(memory), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, is_of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +st: Nt.State, h: Sp.Work.before(~memory, r, run, t, us, st), +ss: List<&2, Ro.Say<T.Bytes()>>, +n: Nat) ->
  Sp.Enters(Wm.Role.funs(r), Ms.Role.y(r), ss, x => At(r, t, us, x), Steps(r)(By.len(Ro.Says.bytes(ss))), n, Nt.Program.turn(n, Rup.Source.program(~memory, src), Ro.Says.bytes(ss), st)):
  match run is_of h:
    case Ro.Run{+q, +p, +i, +rs} Tuple{Tuple{_, e}, Tuple{+er, more}} h:
      +R = Role.of(~memory, ~limits, q, src, max)
      +tail = {(%er : Gc.And(Rf.Role.fine(_), Wr.Work.built(memory, Nm.Prog.names(q), names, _)); more) : Gc.And(Rf.Role.fine(R), Wr.Work.built(memory, Nm.Prog.names(q), names, R))}
      +before = {(%er : Sp.Work.before(~memory, _, Ro.Run{q, p, i, rs}, t, us, st); h) : Sp.Work.before(~memory, R, Ro.Run{q, p, i, rs}, t, us, st)}
      %Equal.sym(Sa.Role, r, R, er) : Sp.Enters(Wm.Role.funs(_), Ms.Role.y(_), ss, x => At(_, t, us, x), Steps(_)(By.len(Ro.Says.bytes(ss))), n, Nt.Program.turn(n, Rup.Source.program(~memory, src), Ro.Says.bytes(ss), st))
      enter.role(~memory, ~limits, src, max, q, ss, t, us, n, st, role.enter(~memory, ~limits, any, late, fits, src, max, names, q, Ro.Run{q, p, i, rs}, e, L.fst(Rf.Role.fine(R), Wr.Work.built(memory, Nm.Prog.names(q), names, R), tail), L.snd(Rf.Role.fine(R), Wr.Work.built(memory, Nm.Prog.names(q), names, R), tail), t, us, st, before, ss, n))

# LEMMA: Work.enter.law, from the two facts of a collection
def enter(~memory: Rt.Layout, ~limits: Cfg.Limits, any: Alloc.any(), late: Collect.any(), +fits: Fits(memory)) -> Sp.Work.enter.law(~memory, ~limits, ~(r => Steps(r))):
  +src => +max => +names => +r => +run => whole => +t => +us => +st => h => +ss => +n => enter.of(~memory, ~limits, any, late, fits, src, max, names, r, run, whole, t, us, st, h, ss, n)

# For the targets
# ---------------

def fits.wasm() -> Fits(Tune.layout()):
  (Cg.wasm(), ({==}, {==}))

def fits.spirv() -> Fits(Tus.layout()):
  (Cg.spirv(), ({==}, {==}))

def wasm(any: Alloc.any(), late: Collect.any()) -> Sp.Work.enter.law(~Tune.layout(), ~Tune.limits(), ~(r => Steps(r))):
  enter(~Tune.layout(), ~Tune.limits(), any, late, fits.wasm())

def spirv(any: Alloc.any(), late: Collect.any()) -> Sp.Work.enter.law(~Tus.layout(), ~Tus.limits(), ~(r => Steps(r))):
  enter(~Tus.layout(), ~Tus.limits(), any, late, fits.spirv())
