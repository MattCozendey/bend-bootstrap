# roles: Finish.law of steps.bend
# ===============================
#
# FACT finish: a helper ends its step with a message that has a note for each call that is done, and it is right for the calls that are left.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_alloc.bend as Al
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/impl.bend as Sel
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../../Pair/tuning.bend as Tu
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Stu
import ../../target.bend as Tg
import ../cut.bend as Cu
import ../names.bend as Nm
import ../slots.bend as Sl
import ../message.bend as Ms
import ../block.bend as Bl
import ../worker.bend as Wk
import ./closed.bend as Cl
import ./names_spec.bend as Ns
import ./block_spec.bend as S
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./said_base.bend as Sb
import ./offer_levels.bend as Lv
import ./offer_sums.bend as Om
import ./talk_held.bend as Th
import ./keep_state.bend as Ks
import ./tail_run.bend as Tr
import ./pack_spec.bend as Ps
import ./pack_write.bend as Pw
import ./pack_end.bend as Pe
import ./pack_inv.bend as Pi
import ./pack_run.bend as Prn
import ./pack_tree.bend as Pt
import ./finish_run.bend as Fr
import ./finish_found.bend as Ff
import ./finish_state.bend as Fst
import ./work_blocks.bend as Wb
import ./work_row_spec.bend as Ws
import ./collect_work.bend as Cw
import ./role_fine.bend as Rf
import ./asks_role.bend as Ar
import ./state.bend as Sa
import ./steps.bend as St

# With any number of steps
# ------------------------

# the longest loop is over the pages, over the words of a block with the labels of the program, or over the fields of the message
def Longest(+max: Nat, +ns: Nm.Names) -> Nat:
  Nat.add(2n+max, Nat.add(S.Steps(Pw.V(), ns), Nat.add(Pe.Fields(), 7n)))

def Finish.steps(+max: Nat, +ns: Nm.Names) -> Nat:
  66n+Longest(max, ns)

def packs.with(+y0: Rt.Layout, +fine: Gc.Layout.fine(Sl.Layout.role(y0)), +max: Nat, +b: Nat, +gs: R.Funs(), +ns: Nm.Names, +nf: Ns.Names.fine(ns), +us: List<&2, B.Func>, +fz: Unit, +fe: Sb.Has.ensure(Sl.Layout.role(y0), gs), +new: Lv.Spots(), +old: Lv.Spots(), +r: Gc.Regs, +cs: Ps.Calls(), +c: Nat, +ec: {Pi.Cost(cs, 1n) == c : Nat},
  +w: Nt.Wd, +m: T.Mem(), +g: Hp.Eng, +after: Gc.Le(40n, Rt.Layout.start(Sl.Layout.role(y0))), +live0: Hp.Live(Sl.Layout.role(y0), Gc.Lim.none{}, max, r, g, new, old), +few: Gc.Le(c, 64n), +hc: {Nt.Mem.get(m, 34n) == Nt.Wd.num{c} : Nt.Wd}, +dn: Ps.Done(cs, m, new, old, Hp.Regs.free(Sl.Layout.role(y0), r), Gc.Regs.next(r)), +kk: Nat, +k1: Gc.Le(2n+max, kk), +k2: Gc.Le(S.Steps(Pw.V(), ns), kk), +k3: Gc.Le(Nat.add(Pe.Fields(), 7n), kk), h: Ff.Found(b, y0, ns, gs)) -> Ps.Packs(Sl.Layout.role(y0), Gc.Lim.none{}, max, Ns.Names.of(ns, us), cs, 0n, Nil{}, Nil{}, 0n, Fr.B0(Sl.Layout.role(y0), r, c), m, Hp.Regs.keep(r, w), new, old, Gc.Fn.run(1n+Nat.add(Pi.Cost(cs, 1n), 1n+kk), Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), gs)):
  ((+fi, +pa), ((+te, (+sz, +fl)), (+wr, +bl))) = h
  Fr.finish.run(Sl.Layout.role(y0), fine, Gc.Lim.none{}, max, b, gs, ns, Wk.Read.call(b), bl, nf, us, new, old, r, pa, fi, fe, te, sz, fl, wr, kk, k1, k2, k3, cs, c, ec, w, m, g, after, live0, few, hc, dn, Inl{{==}})

# LEMMA: with enough of them
def packs.big(+y0: Rt.Layout, +fine: Gc.Layout.fine(Sl.Layout.role(y0)), +max: Nat, +b: Nat, +gs: R.Funs(), +ns: Nm.Names, +nf: Ns.Names.fine(ns), +us: List<&2, B.Func>, +fd: Ff.Found(b, y0, ns, gs), +fe: Sb.Has.ensure(Sl.Layout.role(y0), gs), +new: Lv.Spots(), +old: Lv.Spots(), +r: Gc.Regs, +cs: Ps.Calls(), +c: Nat, +ec: {Pi.Cost(cs, 1n) == c : Nat},
  +w: Nt.Wd, +m: T.Mem(), +g: Hp.Eng, +after: Gc.Le(40n, Rt.Layout.start(Sl.Layout.role(y0))), +live0: Hp.Live(Sl.Layout.role(y0), Gc.Lim.none{}, max, r, g, new, old), +few: Gc.Le(c, 64n), +hc: {Nt.Mem.get(m, 34n) == Nt.Wd.num{c} : Nt.Wd}, +dn: Ps.Done(cs, m, new, old, Hp.Regs.free(Sl.Layout.role(y0), r), Gc.Regs.next(r)), +kk: Nat, +le: Gc.Le(Longest(max, ns), kk)) -> Ps.Packs(Sl.Layout.role(y0), Gc.Lim.none{}, max, Ns.Names.of(ns, us), cs, 0n, Nil{}, Nil{}, 0n, Fr.B0(Sl.Layout.role(y0), r, c), m, Hp.Regs.keep(r, w), new, old, Gc.Fn.run(1n+Nat.add(Pi.Cost(cs, 1n), 1n+kk), Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), gs)):
  +s1 = {S.Steps(Pw.V(), ns) : Nat}
  +s2 = {Nat.add(Pe.Fields(), 7n) : Nat}
  +rest = {K.le.trans(Nat.add(s1, s2), Longest(max, ns), kk, L.le.up(2n+max, Nat.add(s1, s2)), le) : Gc.Le(Nat.add(s1, s2), kk)}
  packs.with(y0, fine, max, b, gs, ns, nf, us, Unit{}, fe, new, old, r, cs, c, ec, w, m, g, after, live0, few, hc, dn, kk, K.le.trans(2n+max, Longest(max, ns), kk, K.le.add(2n+max, Nat.add(s1, s2)), le), K.le.trans(s1, Nat.add(s1, s2), kk, K.le.add(s1, s2), rest), K.le.trans(s2, Nat.add(s1, s2), kk, L.le.up(s1, s2), rest), fd)

def Any(+max: Nat, +ns: Nm.Names, +n: Nat, -p: Data, +run: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Finish.steps(max, ns), n, run), p)

# the run with n steps is the one with more
def any.of(+y0: Rt.Layout, +fine: Gc.Layout.fine(Sl.Layout.role(y0)), +max: Nat, +b: Nat, +gs: R.Funs(), +ns: Nm.Names, +nf: Ns.Names.fine(ns), +us: List<&2, B.Func>, +fd: Ff.Found(b, y0, ns, gs), +fe: Sb.Has.ensure(Sl.Layout.role(y0), gs), +new: Lv.Spots(), +old: Lv.Spots(), +r: Gc.Regs, +cs: Ps.Calls(), +c: Nat, +ec: {Pi.Cost(cs, 1n) == c : Nat},
  +w: Nt.Wd, +m: T.Mem(), +g: Hp.Eng, +after: Gc.Le(40n, Rt.Layout.start(Sl.Layout.role(y0))), +live0: Hp.Live(Sl.Layout.role(y0), Gc.Lim.none{}, max, r, g, new, old), +few: Gc.Le(c, 64n), +hc: {Nt.Mem.get(m, 34n) == Nt.Wd.num{c} : Nt.Wd}, +dn: Ps.Done(cs, m, new, old, Hp.Regs.free(Sl.Layout.role(y0), r), Gc.Regs.next(r)), +n: Nat, +lt: Gc.Lt(n, Finish.steps(max, ns)), +e: {1n+Nat.add(Pi.Cost(cs, 1n), 1n+Nat.add(Longest(max, ns), n)) == Nat.add(2n+Nat.add(Pi.Cost(cs, 1n), Longest(max, ns)), n) : Nat}, o: Gc.Alt({Gc.Fn.run(n, Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}, {Gc.Fn.run(Nat.add(2n+Nat.add(Pi.Cost(cs, 1n), Longest(max, ns)), n), Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), gs) == Gc.Fn.run(n, Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), gs) : Nt.Res}),
  h: Ps.Packs(Sl.Layout.role(y0), Gc.Lim.none{}, max, Ns.Names.of(ns, us), cs, 0n, Nil{}, Nil{}, 0n, Fr.B0(Sl.Layout.role(y0), r, c), m, Hp.Regs.keep(r, w), new, old, Gc.Fn.run(1n+Nat.add(Pi.Cost(cs, 1n), 1n+Nat.add(Longest(max, ns), n)), Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), gs))) -> Any(max, ns, n, Ps.Packs(Sl.Layout.role(y0), Gc.Lim.none{}, max, Ns.Names.of(ns, us), cs, 0n, Nil{}, Nil{}, 0n, Fr.B0(Sl.Layout.role(y0), r, c), m, Hp.Regs.keep(r, w), new, old, Gc.Fn.run(n, Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), gs)), Gc.Fn.run(n, Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), gs)):
  match o:
    case Inl{+q}:
      Inl{(q, lt)}
    case Inr{+q}:
      Inr{(%q : Ps.Packs(Sl.Layout.role(y0), Gc.Lim.none{}, max, Ns.Names.of(ns, us), cs, 0n, Nil{}, Nil{}, 0n, Fr.B0(Sl.Layout.role(y0), r, c), m, Hp.Regs.keep(r, w), new, old, _); (%e : Ps.Packs(Sl.Layout.role(y0), Gc.Lim.none{}, max, Ns.Names.of(ns, us), cs, 0n, Nil{}, Nil{}, 0n, Fr.B0(Sl.Layout.role(y0), r, c), m, Hp.Regs.keep(r, w), new, old, Gc.Fn.run(_, Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), gs)); h))}

def sum.more(+a: Nat, +k: Nat, +n: Nat) -> {1n+Nat.add(a, 1n+Nat.add(k, n)) == Nat.add(2n+Nat.add(a, k), n) : Nat}:
  L.ring([a, k, n], L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{2n}}}}}, L.P{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, {==}, {==})

def any.if(+y0: Rt.Layout, +fine: Gc.Layout.fine(Sl.Layout.role(y0)), +max: Nat, +b: Nat, +gs: R.Funs(), +ns: Nm.Names, +nf: Ns.Names.fine(ns), +us: List<&2, B.Func>, +fd: Ff.Found(b, y0, ns, gs), +fe: Sb.Has.ensure(Sl.Layout.role(y0), gs), +new: Lv.Spots(), +old: Lv.Spots(), +r: Gc.Regs, +cs: Ps.Calls(), +c: Nat, +ec: {Pi.Cost(cs, 1n) == c : Nat},
  +w: Nt.Wd, +m: T.Mem(), +g: Hp.Eng, +after: Gc.Le(40n, Rt.Layout.start(Sl.Layout.role(y0))), +live0: Hp.Live(Sl.Layout.role(y0), Gc.Lim.none{}, max, r, g, new, old), +few: Gc.Le(c, 64n), +hc: {Nt.Mem.get(m, 34n) == Nt.Wd.num{c} : Nt.Wd}, +dn: Ps.Done(cs, m, new, old, Hp.Regs.free(Sl.Layout.role(y0), r), Gc.Regs.next(r)), +n: Nat, t: Bool, +et: {Nat.is_lt(n, Finish.steps(max, ns)) == t : Bool}) -> Any(max, ns, n, Ps.Packs(Sl.Layout.role(y0), Gc.Lim.none{}, max, Ns.Names.of(ns, us), cs, 0n, Nil{}, Nil{}, 0n, Fr.B0(Sl.Layout.role(y0), r, c), m, Hp.Regs.keep(r, w), new, old, Gc.Fn.run(n, Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), gs)), Gc.Fn.run(n, Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), gs)):
  match t:
    case True{}:
      any.of(y0, fine, max, b, gs, ns, nf, us, fd, fe, new, old, r, cs, c, ec, w, m, g, after, live0, few, hc, dn, n, et, sum.more(Pi.Cost(cs, 1n), Longest(max, ns), n), Tr.fn.more(n, 2n+Nat.add(Pi.Cost(cs, 1n), Longest(max, ns)), Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), gs),
        packs.big(y0, fine, max, b, gs, ns, nf, us, fd, fe, new, old, r, cs, c, ec, w, m, g, after, live0, few, hc, dn, Nat.add(Longest(max, ns), n), K.le.add(Longest(max, ns), n)))
    case False{}:
      +le = {K.lt.not(n, Finish.steps(max, ns), et) : Gc.Le(Finish.steps(max, ns), n)}
      +co = {(%Equal.sym(Nat, Pi.Cost(cs, 1n), c, ec) : Gc.Le(_, 64n); few) : Gc.Le(Pi.Cost(cs, 1n), 64n)}
      +cn = {K.le.trans(2n+Pi.Cost(cs, 1n), 66n, n, co, K.le.trans(66n, Finish.steps(max, ns), n, K.le.add(66n, Longest(max, ns)), le)) : Gc.Le(2n+Pi.Cost(cs, 1n), n)}
      +kk = Nat.sub(n, 2n+Pi.Cost(cs, 1n))
      +en = {K.le.sub(2n+Pi.Cost(cs, 1n), n, cn) : {Nat.add(2n+Pi.Cost(cs, 1n), kk) == n : Nat}}
      +l2 = {(%Equal.sym(Nat, Nat.add(2n+Pi.Cost(cs, 1n), kk), n, en) : Gc.Le(Finish.steps(max, ns), _); le) : Gc.Le(Finish.steps(max, ns), Nat.add(2n+Pi.Cost(cs, 1n), kk))}
      +lk = {L.lin([Pi.Cost(cs, 1n), Longest(max, ns), kk], L.V{1n}, L.V{2n}, [L.F{L.V{0n}, L.C{64n}}, L.F{L.P{L.C{66n}, L.V{1n}}, L.P{L.P{L.C{2n}, L.V{0n}}, L.V{2n}}}], (co, (l2, Unit{})), {==}) : Gc.Le(Longest(max, ns), kk)}
      Inr{(%en : Ps.Packs(Sl.Layout.role(y0), Gc.Lim.none{}, max, Ns.Names.of(ns, us), cs, 0n, Nil{}, Nil{}, 0n, Fr.B0(Sl.Layout.role(y0), r, c), m, Hp.Regs.keep(r, w), new, old, Gc.Fn.run(_, Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), gs)); (%K.add.succ(Pi.Cost(cs, 1n), kk) : Ps.Packs(Sl.Layout.role(y0), Gc.Lim.none{}, max, Ns.Names.of(ns, us), cs, 0n, Nil{}, Nil{}, 0n, Fr.B0(Sl.Layout.role(y0), r, c), m, Hp.Regs.keep(r, w), new, old, Gc.Fn.run(1n+_, Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), gs)); packs.big(y0, fine, max, b, gs, ns, nf, us, fd, fe, new, old, r, cs, c, ec, w, m, g, after, live0, few, hc, dn, kk, lk)))}

# LEMMA: how the step ends with n steps
def any(+y0: Rt.Layout, +fine: Gc.Layout.fine(Sl.Layout.role(y0)), +max: Nat, +b: Nat, +gs: R.Funs(), +ns: Nm.Names, +nf: Ns.Names.fine(ns), +us: List<&2, B.Func>, +fd: Ff.Found(b, y0, ns, gs), +fe: Sb.Has.ensure(Sl.Layout.role(y0), gs), +new: Lv.Spots(), +old: Lv.Spots(), +r: Gc.Regs, +cs: Ps.Calls(), +c: Nat, +ec: {Pi.Cost(cs, 1n) == c : Nat},
  +w: Nt.Wd, +m: T.Mem(), +g: Hp.Eng, +after: Gc.Le(40n, Rt.Layout.start(Sl.Layout.role(y0))), +live0: Hp.Live(Sl.Layout.role(y0), Gc.Lim.none{}, max, r, g, new, old), +few: Gc.Le(c, 64n), +hc: {Nt.Mem.get(m, 34n) == Nt.Wd.num{c} : Nt.Wd}, +dn: Ps.Done(cs, m, new, old, Hp.Regs.free(Sl.Layout.role(y0), r), Gc.Regs.next(r)), +n: Nat) -> Any(max, ns, n, Ps.Packs(Sl.Layout.role(y0), Gc.Lim.none{}, max, Ns.Names.of(ns, us), cs, 0n, Nil{}, Nil{}, 0n, Fr.B0(Sl.Layout.role(y0), r, c), m, Hp.Regs.keep(r, w), new, old, Gc.Fn.run(n, Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), gs)), Gc.Fn.run(n, Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), gs)):
  any.if(y0, fine, max, b, gs, ns, nf, us, fd, fe, new, old, r, cs, c, ec, w, m, g, after, live0, few, hc, dn, n, Nat.is_lt(n, Finish.steps(max, ns)), {==})

# The message
# -----------

def small(+cs: Ps.Calls(), +os: Ps.Outs(), +c: Nat, +few: Gc.Le(c, 64n), +lc: {List.length(&2, Ps.Call, cs) == c : Nat}) -> Gc.Le(List.length(&2, Ro.Entry, Ps.Entries(cs, os, 0n, Nil{})), Wk.Done.most()):
  %Equal.sym(List<&2, Ro.Entry>, Ps.Entries(cs, os, 0n, Nil{}), Wb.Ents(cs, os, 0n), Wb.ents(cs, os, 0n, Nil{})) : Gc.Le(List.length(&2, Ro.Entry, _), 64n)
  K.le.trans(List.length(&2, Ro.Entry, Wb.Ents(cs, os, 0n)), List.length(&2, Ps.Call, cs), 64n, Pt.entries.few(cs, os, 0n), (%Equal.sym(Nat, List.length(&2, Ps.Call, cs), c, lc) : Gc.Le(_, 64n); few))

# the words from 1 up to k are the same
def low.same(+k: Nat, +p: Nat, +m: T.Mem(), +n: T.Mem(), +v: Nt.Wd, +le: Gc.Le(k, p), +k1: Gc.Le(1n, k), +same: S.Same.below(p, m, n)) -> {Hp.Mem.words(Nat.sub(k, 1n), Nt.Wds.set(n, 0n, v), 1n) == Hp.Mem.words(Nat.sub(k, 1n), m, 1n) : T.Mem()}:
  +j = Nat.sub(k, 1n)
  +e = {Equal.trans(Nat, Nat.add(j, 1n), Nat.add(1n, j), k, K.add.comm(j, 1n), K.le.sub(1n, k, k1)) : {Nat.add(j, 1n) == k : Nat}}
  Equal.trans(T.Mem(), Hp.Mem.words(j, Nt.Wds.set(n, 0n, v), 1n), Hp.Mem.words(j, n, 1n), Hp.Mem.words(j, m, 1n), Me.words.high(j, n, 0n, v, 1n, {==}), Om.below.part(j, 1n, p, m, n, (%Equal.sym(Nat, Nat.add(j, 1n), k, e) : Gc.Le(_, p); le), same))

def tells.of(+y0: Rt.Layout, +fine: Gc.Layout.fine(Sl.Layout.role(y0)), +max: Nat, +b: Nat, +gs: R.Funs(), +ns: Nm.Names, +nf: Ns.Names.fine(ns), +us: List<&2, B.Func>, +fd: Ff.Found(b, y0, ns, gs), +fe: Sb.Has.ensure(Sl.Layout.role(y0), gs), +new: Lv.Spots(), +old: Lv.Spots(), +r: Gc.Regs, +cs: Ps.Calls(), +c: Nat, +ec: {Pi.Cost(cs, 1n) == c : Nat},
  +w: Nt.Wd, +m: T.Mem(), +g: Hp.Eng, +after: Gc.Le(40n, Rt.Layout.start(Sl.Layout.role(y0))), +live0: Hp.Live(Sl.Layout.role(y0), Gc.Lim.none{}, max, r, g, new, old), +few: Gc.Le(c, 64n), +hc: {Nt.Mem.get(m, 34n) == Nt.Wd.num{c} : Nt.Wd}, +dn: Ps.Done(cs, m, new, old, Hp.Regs.free(Sl.Layout.role(y0), r), Gc.Regs.next(r)),
  +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +cuts: List<&2, Cu.Cut>, +q: Fs.Prog, +front: Ks.Front(Sl.Layout.role(y0), Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())), +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, Tg.Bytes()>, +asked: List<&2, Tg.Bytes()>,
  +ut: Ro.Table(Pa.Offer), +js: List<&2, Th.Call>, +sc: Sa.Stop, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +keeps: Sa.Work.keeps(Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cuts, q}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, js, ds, qs, Ss.Here{m, r, g, new, old}), +stops: Sa.Stop.fine(js, sc, cuts, Ss.Fix.bs(Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}), ut), +flats: Ah.Flats(m, max), +hold: Ah.Holds(Sa.Stop.tree(b, sc), m, new, old, w),
  +lc: {List.length(&2, Ps.Call, cs) == c : Nat}, +match9: Wb.Same(cs, ds, vs), +prog: Nt.Program,
  +e: Nt.Res, +os: Ps.Outs(), +i: Hp.Eng, +end: Nat, +n: T.Mem(), +z: Nat, +run: {e == Nt.Res.ret{Nt.Status.more(), R.St(Nt.Wds.set(n, 0n, Sb.Slot(Ro.Tell.bytes(Ps.Tell(cs, os, 0n, Nil{}, Nil{})), z)), Hp.Regs.ended(Hp.Regs.keep(r, w), end), i)} : Nt.Res}, +says: Sb.Says(Ps.Tell(cs, os, 0n, Nil{}, Nil{}), R.St(Nt.Wds.set(n, 0n, Sb.Slot(Ro.Tell.bytes(Ps.Tell(cs, os, 0n, Nil{}, Nil{})), z)), Hp.Regs.ended(Hp.Regs.keep(r, w), end), i)), +live2: Hp.Live(Sl.Layout.role(y0), Gc.Lim.none{}, max, Hp.Regs.ended(Hp.Regs.keep(r, w), end), i, new, old), +blocks: Ps.Blocks(cs, os, Nt.Wds.set(n, 0n, Sb.Slot(Ro.Tell.bytes(Ps.Tell(cs, os, 0n, Nil{}, Nil{})), z)), Ns.Names.of(ns, us), end),
  +up: Gc.Le(Gc.Regs.end(Hp.Regs.keep(r, w)), end), +kn: Ah.Keeps(m, new, old, n, new, old), +same: S.Same.below(Hp.Regs.free(Sl.Layout.role(y0), Hp.Regs.keep(r, w)), m, n), s: Ro.Sent, +es: {Wb.Put(cs, os, 0n, sent, lent) == s : Ro.Sent}) -> St.Work.tells(Ns.Names.of(ns, us), prog, Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cuts, q}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, ut, ds, vs, Ss.Here{m, r, g, new, old}, e):
  match s es:
    case Ro.Sent{+sent2, +lent2} +es:
      +y = {Sl.Layout.role(y0) : Rt.Layout}
      +ep = {Prn.pages.of(Sl.Layout.role(y0), Gc.Lim.none{}, max, Hp.Regs.keep(r, w), end, i, new, old, live2) : {end == Nat.mul(Hp.Eng.pages(i), Nt.Page.words()) : Nat}}
      +bl = {(%ep : Ps.Blocks(cs, os, Nt.Wds.set(n, 0n, Sb.Slot(Ro.Tell.bytes(Ps.Tell(cs, os, 0n, Nil{}, Nil{})), z)), Ns.Names.of(ns, us), _); blocks) : Ps.Blocks(cs, os, Nt.Wds.set(n, 0n, Sb.Slot(Ro.Tell.bytes(Ps.Tell(cs, os, 0n, Nil{}, Nil{})), z)), Ns.Names.of(ns, us), Nat.mul(Hp.Eng.pages(i), Nt.Page.words()))}
      +fit = {Wr.live.fit(Sl.Layout.role(y0), Gc.Lim.none{}, max, r, g, new, old, live0) : Gc.Regs.fit(Sl.Layout.role(y0), r, new, old)}
      +sp = {(%Equal.sym(Nat, Hp.Regs.free(Sl.Layout.role(y0), Hp.Regs.keep(r, w)), Hp.Regs.free(Sl.Layout.role(y0), r), Fr.keep.free(Sl.Layout.role(y0), r, w)) : Gc.Le(Rt.Layout.start(Sl.Layout.role(y0)), _); Sb.free.start(Sl.Layout.role(y0), fine, r, new, old, fit)) : Gc.Le(Rt.Layout.start(Sl.Layout.role(y0)), Hp.Regs.free(Sl.Layout.role(y0), Hp.Regs.keep(r, w)))}
      (Ps.Entries(cs, os, 0n, Nil{}), (Ps.Notes(cs, os, 0n, Nil{}), (Ro.Sent{sent2, lent2}, (R.St(Nt.Wds.set(n, 0n, Sb.Slot(Ro.Tell.bytes(Ps.Tell(cs, os, 0n, Nil{}, Nil{})), z)), Hp.Regs.ended(Hp.Regs.keep(r, w), end), i), (((run, (says, small(cs, os, c, few, lc))), low.same(Rt.Layout.start(Sl.Layout.role(y0)), Hp.Regs.free(Sl.Layout.role(y0), Hp.Regs.keep(r, w)), m, n, Sb.Slot(Ro.Tell.bytes(Ps.Tell(cs, os, 0n, Nil{}, Nil{})), z), sp, K.le.trans(1n, 40n, Rt.Layout.start(Sl.Layout.role(y0)), {==}, after), same)),
        ((%es : {Wb.Read(Ps.Entries(cs, os, 0n, Nil{}), Ns.Names.of(ns, us), Wb.At(prog, Nt.Wds.set(n, 0n, Sb.Slot(Ro.Tell.bytes(Ps.Tell(cs, os, 0n, Nil{}, Nil{})), z)), Hp.Regs.ended(Hp.Regs.keep(r, w), end), i), Some{Ro.Sent{sent, lent}}) == Some{_} : Maybe<&2, Ro.Sent>}; Wb.reads(cs, os, sent, lent, Ns.Names.of(ns, us), prog, Nt.Wds.set(n, 0n, Sb.Slot(Ro.Tell.bytes(Ps.Tell(cs, os, 0n, Nil{}, Nil{})), z)), Hp.Regs.ended(Hp.Regs.keep(r, w), end), i, bl)),
          ((%es : Wb.Tells(Ps.Notes(cs, os, 0n, Nil{}), List.reverse(&2, Th.Call, ds), List.reverse(&2, Maybe<&2, Fl.Val>, vs), _); Wb.tells(cs, os, ds, vs, sent, lent, Nt.Wds.set(n, 0n, Sb.Slot(Ro.Tell.bytes(Ps.Tell(cs, os, 0n, Nil{}, Nil{})), z)), Ns.Names.of(ns, us), end, (%Equal.sym(Nat, List.length(&2, Ps.Call, cs), c, lc) : Gc.Le(_, 64n); few), blocks, Wb.owned(cs, os, Nt.Wds.set(n, 0n, Sb.Slot(Ro.Tell.bytes(Ps.Tell(cs, os, 0n, Nil{}, Nil{})), z)), Ns.Names.of(ns, us), end, blocks), match9)),
            (js, (sc, (qs, (Ss.Here{Nt.Wds.set(n, 0n, Sb.Slot(Ro.Tell.bytes(Ps.Tell(cs, os, 0n, Nil{}, Nil{})), z)), Hp.Regs.ended(Hp.Regs.keep(r, w), end), i, new, old}, ({==}, Fst.rests(Sl.Layout.role(y0), fine, max, st, ps, gs, b, Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count()), cuts, q, front, got, sent, lent, wait, open, work, rest, asked, ut, js, sc, ds, qs, m, r, g, new, old, fit, w, n, Sb.Slot(Ro.Tell.bytes(Ps.Tell(cs, os, 0n, Nil{}, Nil{})), z), end, i, Hp.Regs.free(Sl.Layout.role(y0), Hp.Regs.keep(r, w)), sp, same, kn, up, live2, sent2, lent2, stops, flats, hold, keeps)))))))))))))

# LEMMA: the law for a role by its parts
def ends.of(+y0: Rt.Layout, +fine: Gc.Layout.fine(Sl.Layout.role(y0)), +max: Nat, +b: Nat, +gs: R.Funs(), +ns: Nm.Names, +nf: Ns.Names.fine(ns), +us: List<&2, B.Func>, +fd: Ff.Found(b, y0, ns, gs), +fe: Sb.Has.ensure(Sl.Layout.role(y0), gs), +new: Lv.Spots(), +old: Lv.Spots(), +r: Gc.Regs, +cs: Ps.Calls(), +c: Nat, +ec: {Pi.Cost(cs, 1n) == c : Nat},
  +w: Nt.Wd, +m: T.Mem(), +g: Hp.Eng, +after: Gc.Le(40n, Rt.Layout.start(Sl.Layout.role(y0))), +live0: Hp.Live(Sl.Layout.role(y0), Gc.Lim.none{}, max, r, g, new, old), +few: Gc.Le(c, 64n), +hc: {Nt.Mem.get(m, 34n) == Nt.Wd.num{c} : Nt.Wd}, +dn: Ps.Done(cs, m, new, old, Hp.Regs.free(Sl.Layout.role(y0), r), Gc.Regs.next(r)),
  +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +cuts: List<&2, Cu.Cut>, +q: Fs.Prog, +front: Ks.Front(Sl.Layout.role(y0), Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())), +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, Tg.Bytes()>, +asked: List<&2, Tg.Bytes()>,
  +ut: Ro.Table(Pa.Offer), +js: List<&2, Th.Call>, +sc: Sa.Stop, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +keeps: Sa.Work.keeps(Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cuts, q}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, js, ds, qs, Ss.Here{m, r, g, new, old}), +stops: Sa.Stop.fine(js, sc, cuts, Ss.Fix.bs(Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}), ut), +flats: Ah.Flats(m, max), +hold: Ah.Holds(Sa.Stop.tree(b, sc), m, new, old, w),
  +lc: {List.length(&2, Ps.Call, cs) == c : Nat}, +match9: Wb.Same(cs, ds, vs), +prog: Nt.Program, +k: Nat, +e: Nt.Res, +ee: {e == Gc.Fn.run(k, Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), gs) : Nt.Res}, h: Any(max, ns, k, Ps.Packs(Sl.Layout.role(y0), Gc.Lim.none{}, max, Ns.Names.of(ns, us), cs, 0n, Nil{}, Nil{}, 0n, Fr.B0(Sl.Layout.role(y0), r, c), m, Hp.Regs.keep(r, w), new, old, Gc.Fn.run(k, Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), gs)), Gc.Fn.run(k, Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), gs))) -> Gc.Alt(Ss.Ends.more(Finish.steps(max, ns), k, e), Gc.Alt(St.Gives.up(e), St.Work.tells(Ns.Names.of(ns, us), prog, Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cuts, q}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, ut, ds, vs, Ss.Here{m, r, g, new, old}, e))):
  match h:
    case Inl{Tuple{+a, +lt}}:
      Inl{(Equal.trans(Nt.Res, e, Gc.Fn.run(k, Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), gs), Nt.Res.more{}, ee, a), lt)}
    case Inr{Inl{Tuple{_, Tuple{+s, +a}}}}:
      Inr{Inl{Inl{(s, Equal.trans(Nt.Res, e, Gc.Fn.run(k, Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), gs), Nt.Res.ret{Nt.Status.memory(), s}, ee, a))}}}
    case Inr{Inr{Tuple{+os, Tuple{+i, Tuple{+end, Tuple{+n, Tuple{+z, Tuple{+run, Tuple{+says, Tuple{+live2, Tuple{+blocks, Tuple{Tuple{_, +up}, Tuple{_, Tuple{+kn, +same}}}}}}}}}}}}}}:
      Inr{Inr{tells.of(y0, fine, max, b, gs, ns, nf, us, fd, fe, new, old, r, cs, c, ec, w, m, g, after, live0, few, hc, dn, st, ps, cuts, q, front, got, sent, lent, wait, open, work, rest, asked, ut, js, sc, ds, vs, qs, keeps, stops, flats, hold, lc, match9, prog, e, os, i, end, n, z, Equal.trans(Nt.Res, e, Gc.Fn.run(k, Nt.Fn.rt{Wk.Code.finish(b)}, [w], R.St(m, r, g), gs), Nt.Res.ret{Nt.Status.more(), R.St(Nt.Wds.set(n, 0n, Sb.Slot(Ro.Tell.bytes(Ps.Tell(cs, os, 0n, Nil{}, Nil{})), z)), Hp.Regs.ended(Hp.Regs.keep(r, w), end), i)}, ee, run), says, live2, blocks, up, kn, same, Wb.Put(cs, os, 0n, sent, lent), {==})}}
