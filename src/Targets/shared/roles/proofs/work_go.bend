# roles: a helper goes on after its commands
# ==========================================
#
# Go.law of steps.bend, from what the row leaves (Work.goes of work_row_spec.bend). The cell of the stop has a function with its words, and
# Fun.resume runs it, in one step: Fun.next, the hook for a call that could not be read, or the call that did not come to its end. With no such
# cell the run is at Fun.next at once, and what comes then is Next.law.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_begin.bend as Sbg
import ../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../slots.bend as Sl2
import ../worker.bend as Wo
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./talk_held.bend as Th
import ./mark.bend as Mk
import ./state.bend as St
import ./steps.bend as Sb
import ./work_row_spec.bend as Ro2
import ./main_goes.bend as Mg
import ./work_counts.bend as Wk
import ./work_start.bend as Ws
import ./work_resume.bend as Wr
import ./work_next.bend as Wn

# What the row leaves
# -------------------

# no call is done. run: the call that goes on
def Went(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +run: List<&2, Th.Call>, +qs: Th.Nexts(), +k: Ss.Here) -> Data:
  Gc.And(St.Work.keeps(St.Role{x, gs, b, s, cs, pg}, t, run, Nil{}, qs, k), Gc.And(Hp.Ex(Gc.Tree, z => Gc.And(St.Dones.tree(Nil{}, Nil{}, z), St.Next.holds(k, z))), Gc.And(Ss.Here.tight(x, k), Gc.And(St.Counts.at(Nil{}, k), St.Work.talk(t)))))

def nil.holds(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +e: {Mk.Regs.next(r) == Nt.Wd.nil{} : Nt.Wd}) -> Hp.Ex(Gc.Tree, z => Gc.And(St.Dones.tree(Nil{}, Nil{}, z), St.Next.holds(Ss.Here{m, r, g, new, old}, z))):
  (Gc.Tree.leaf{Nt.Wd.nil{}}, ({==}, (%Equal.sym(Nt.Wd, Mk.Regs.next(r), Nt.Wd.nil{}, e) : Ah.Holds(Gc.Tree.leaf{Nt.Wd.nil{}}, m, new, old, _); Sp.leaf.here(Ss.Here{m, r, g, new, old}, Nt.Wd.nil{}, {==}))))

def went(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +c: St.Stop, +qs: Th.Nexts(), +h: Ss.Here, k: Ss.Here, sp: St.Spans.at(k), base: St.Base.at(k), w: Ro2.Work.goes(St.Role{x, gs, b, s, cs, pg}, t, us, run, c, qs, h, k)) ->
  Went(x, gs, b, s, cs, pg, t, run, qs, k):
  match k sp base w:
    case Ss.Here{+m, +r, +g, +new, +old} sp base Tuple{Tuple{tk, Tuple{Tuple{+ss, Tuple{tb, has}}, _}}, Tuple{Tuple{e34, Tuple{e35, Tuple{_, md}}}, Tuple{ti, Tuple{+nn, bt}}}}:
      ((md, (ss, (tb, (has, (bt, sp))))), (nil.holds(m, r, g, new, old, nn), (ti, (((e34, {==}), ((0n, (e35, {==})), base)), tk))))

# Too few steps
# -------------

def few(+r: St.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +a: Sb.Near, +most: Nat, +some: Gc.Le(1n, most), +z: Nt.Res, +e: {z == Nt.Res.more{} : Nt.Res}) -> Sb.Work.next(r, t, us, a, most, 0n, z):
  Inr{Inl{(e, K.le.lt(0n, most, some))}}

def Start.near(+qs: Th.Nexts()) -> Sb.Near:
  Sb.Near{1n+List.length(&2, Th.Next, qs), 0n, 0n}

# The three stops with a cell
# ---------------------------

# the call goes on
def at.goes(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +d: Ss.Call, +qs: Th.Nexts(), +h: Ss.Here, +u: Nat, +z: Nt.Res, +most: Nat, +some: Gc.Le(1n, most), w: Went(x, gs, b, s, cs, pg, t, [Th.Call{k, o}], qs, h), job: Hp.Ex(Nat, n => St.Jobs.at(cs, Ss.Fix.bs(x), us, k, n, d)), a: Wr.At(x, gs, d, h, u, z)) ->
  Sb.Work.next(St.Role{x, gs, b, s, cs, pg}, t, us, Start.near(qs), most, 1n+u, z):
  match w job a:
    case Tuple{ke, Tuple{dn, Tuple{_, cn}}} Tuple{+i, +jb} Tuple{+go, Tuple{+ws, Tuple{+e, +at}}}:
      Inr{Inr{Inr{Inl{(k, (o, (i, (d, (Nil{}, (Nil{}, (qs, (go, (ws, (h, (u, (e, (Wn.fuel.one(most, some, u), (Inl{K.lt.next(List.length(&2, Th.Next, qs))}, (ke, ((jb, Unit{}), (dn, (at, cn))))))))))))))))))}}}}

def job.good(+cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +us: Ro.Table(Pa.Offer), +k: U32, +d: Ss.Call, h: Hp.Ex(Nat, n => St.Jobs.at(cs, bs, us, k, n, d))) -> Ss.T(Ss.Call.is_good(d)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{g, _}}}}}: g

def went.tight(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +run: List<&2, Th.Call>, +qs: Th.Nexts(), +k: Ss.Here, w: Went(x, gs, b, s, cs, pg, t, run, qs, k)) -> Ss.Here.tight(x, k):
  match w:
    case Tuple{_, Tuple{_, Tuple{a, _}}}: a

def at.steps(p: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +d: Ss.Call, +qs: Th.Nexts(), +h: Ss.Here, +most: Nat, +some: Gc.Le(1n, most), +found: Mg.Name(gs, Wo.Fun.resume(b, Gc.Tree.count(Ss.Call.trees(d)))), +wd: Nt.Wd,
  +holds: Ss.Here.holds(h, St.Stop.tree(b, St.Stop.at{d}), wd), +w: Went(x, gs, b, s, cs, pg, t, [Th.Call{k, o}], qs, h), +job: Hp.Ex(Nat, n => St.Jobs.at(cs, Ss.Fix.bs(x), us, k, n, d))) ->
  Sb.Work.next(St.Role{x, gs, b, s, cs, pg}, t, us, Start.near(qs), most, p, Gc.Fn.run(p, Nt.Fn.rt{Wo.Code.resume(b, Gc.Tree.count(Ss.Call.trees(d)))}, [wd], Ss.Here.state(h), gs)):
  match p:
    case 0n:
      few(St.Role{x, gs, b, s, cs, pg}, t, us, Start.near(qs), most, some, Gc.Fn.run(0n, Nt.Fn.rt{Wo.Code.resume(b, Gc.Tree.count(Ss.Call.trees(d)))}, [wd], Ss.Here.state(h), gs),
        Wr.none(x, fine, gs, b, Ss.Call.fn(d), Ss.Call.trees(d), Wr.listed.call(d), wd, h, found, Sh.tight.live(x, h, went.tight(x, gs, b, s, cs, pg, t, [Th.Call{k, o}], qs, h, w)), holds))
    case 1n+(+u):
      at.goes(x, gs, b, s, cs, pg, t, us, k, o, d, qs, h, u, Gc.Fn.run(1n+u, Nt.Fn.rt{Wo.Code.resume(b, Gc.Tree.count(Ss.Call.trees(d)))}, [wd], Ss.Here.state(h), gs), most, some, w, job,
        Wr.resume(x, fine, gs, b, d, wd, h, u, found, went.tight(x, gs, b, s, cs, pg, t, [Th.Call{k, o}], qs, h, w), job.good(cs, Ss.Fix.bs(x), us, k, d, job), holds))

# the call has no value
def refused.goes(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +qs: Th.Nexts(), +h: Ss.Here, +u: Nat, +z: Nt.Res, +most: Nat, +some: Gc.Le(1n, most), w: Went(x, gs, b, s, cs, pg, t, [Th.Call{k, o}], qs, h), a: Wr.Goes(gs, Cu.Hook.fn(), St.Refused.trees(), h, u, z)) ->
  Sb.Work.next(St.Role{x, gs, b, s, cs, pg}, t, us, Start.near(qs), most, 1n+u, z):
  match w a:
    case Tuple{ke, Tuple{dn, Tuple{ti, cn}}} Tuple{+ws, Tuple{+e, +all}}:
      Inr{Inr{Inr{Inr{Inl{(k, (o, (Nil{}, (Nil{}, (qs, (Wr.Fun.goto(Cu.Hook.fn()), (ws, (h, (u, (e, (Wn.fuel.one(most, some, u), (Inl{K.lt.next(List.length(&2, Th.Next, qs))}, (ke, (Unit{}, (dn, (({==}, (ti, all)), cn))))))))))))))))}}}}}

def refused.steps(p: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +qs: Th.Nexts(), +h: Ss.Here, +most: Nat, +some: Gc.Le(1n, most), +found: Mg.Name(gs, Wo.Fun.resume(b, 2n)), +wd: Nt.Wd,
  +holds: Ss.Here.holds(h, St.Stop.tree(b, St.Stop.refused{}), wd), +w: Went(x, gs, b, s, cs, pg, t, [Th.Call{k, o}], qs, h)) ->
  Sb.Work.next(St.Role{x, gs, b, s, cs, pg}, t, us, Start.near(qs), most, p, Gc.Fn.run(p, Nt.Fn.rt{Wo.Code.resume(b, 2n)}, [wd], Ss.Here.state(h), gs)):
  match p:
    case 0n:
      few(St.Role{x, gs, b, s, cs, pg}, t, us, Start.near(qs), most, some, Gc.Fn.run(0n, Nt.Fn.rt{Wo.Code.resume(b, 2n)}, [wd], Ss.Here.state(h), gs),
        Wr.none(x, fine, gs, b, Cu.Hook.fn(), St.Refused.trees(), ({==}, ({==}, Unit{})), wd, h, found, Sh.tight.live(x, h, went.tight(x, gs, b, s, cs, pg, t, [Th.Call{k, o}], qs, h, w)), holds))
    case 1n+(+u):
      refused.goes(x, gs, b, s, cs, pg, t, us, k, o, qs, h, u, Gc.Fn.run(1n+u, Nt.Fn.rt{Wo.Code.resume(b, 2n)}, [wd], Ss.Here.state(h), gs), most, some, w,
        Wr.goes(x, fine, gs, b, Cu.Hook.fn(), St.Refused.trees(), ({==}, ({==}, Unit{})), wd, h, u, found, Sh.tight.live(x, h, went.tight(x, gs, b, s, cs, pg, t, [Th.Call{k, o}], qs, h, w)), holds))

# no call ran
def nil.words(h: Ss.Here, ws: T.Mem(), a: Ss.Here.all(h, Gc.Tree.nil{}, ws)) -> {ws == Nil{} : T.Mem()}:
  match h ws a:
    case Ss.Here{_, _, _, _, _} Nil{} _: {==}
    case Ss.Here{_, _, _, _, _} Con{+w, +rest} no: Empty.absurd({Con{w, rest} == Nil{} : T.Mem()}, no)

def next.word(+u: Nat, +b: Nat, +s: Sl2.Slots, +gs: R.Funs(), +n: Mg.Name(gs, Wo.Fun.next(b, s)), +h: Ss.Here, +ws: T.Mem(), +e: {ws == Nil{} : T.Mem()}) -> {Ss.Go.run(u, Wr.Fun.goto(Nt.Fn.rt{Wo.Code.next(b)}), ws, Ss.Here.state(h), gs) == Gc.Fn.run(u, Nt.Fn.rt{Wo.Code.next(b)}, Nil{}, Ss.Here.state(h), gs) : Nt.Res}:
  %Equal.sym(T.Mem(), ws, Nil{}, e) : {Ss.Go.run(u, Wr.Fun.goto(Nt.Fn.rt{Wo.Code.next(b)}), _, Ss.Here.state(h), gs) == Gc.Fn.run(u, Nt.Fn.rt{Wo.Code.next(b)}, Nil{}, Ss.Here.state(h), gs) : Nt.Res}
  Sbg.go.run.of(Wr.Fun.goto(Nt.Fn.rt{Wo.Code.next(b)}), u, Nt.Fn.rt{Wo.Code.next(b)}, {==}, 0n, Do.Fun.body(Wo.Fun.next(b, s)), Nil{}, Ss.Here.state(h), gs, n, {==})

def went.idle(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +qs: Th.Nexts(), +h: Ss.Here, w: Went(x, gs, b, s, cs, pg, t, Nil{}, qs, h)) -> Sb.Work.idle(St.Role{x, gs, b, s, cs, pg}, t, us, Nil{}, Nil{}, qs, h):
  match w:
    case Tuple{ke, Tuple{dn, Tuple{ti, Tuple{Tuple{d, Tuple{tu, _}}, tk}}}}: (ke, (Unit{}, (dn, (ti, ((d, tu), tk)))))

def next.goes(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +qs: Th.Nexts(), +h: Ss.Here, +u: Nat, +z: Nt.Res, +most: Nat, +some: Gc.Le(1n, most), +n: Mg.Name(gs, Wo.Fun.next(b, s)), +w: Went(x, gs, b, s, cs, pg, t, Nil{}, qs, h), a: Wr.Goes(gs, Nt.Fn.rt{Wo.Code.next(b)}, Gc.Tree.nil{}, h, u, z)) ->
  Sb.Work.next(St.Role{x, gs, b, s, cs, pg}, t, us, Start.near(qs), most, 1n+u, z):
  match a:
    case Tuple{+ws, Tuple{+e, +all}}:
      Inr{Inr{Inr{Inr{Inr{Inl{(Nil{}, (Nil{}, (qs, (h, (u, (Equal.trans(Nt.Res, z, Ss.Go.run(u, Wr.Fun.goto(Nt.Fn.rt{Wo.Code.next(b)}), ws, Ss.Here.state(h), gs), Gc.Fn.run(u, Nt.Fn.rt{Wo.Code.next(b)}, Nil{}, Ss.Here.state(h), gs), e, next.word(u, b, s, gs, n, h, ws, nil.words(h, ws, all))),
        (Wn.fuel.one(most, some, u), (Inl{K.lt.next(List.length(&2, Th.Next, qs))}, went.idle(x, gs, b, s, cs, pg, t, us, qs, h, w)))))))))}}}}}}

def next.steps(p: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +qs: Th.Nexts(), +h: Ss.Here, +most: Nat, +some: Gc.Le(1n, most), +n: Mg.Name(gs, Wo.Fun.next(b, s)), +found: Mg.Name(gs, Wo.Fun.resume(b, 0n)), +wd: Nt.Wd,
  +holds: Ss.Here.holds(h, St.Stop.tree(b, St.Stop.next{}), wd), +w: Went(x, gs, b, s, cs, pg, t, Nil{}, qs, h)) ->
  Sb.Work.next(St.Role{x, gs, b, s, cs, pg}, t, us, Start.near(qs), most, p, Gc.Fn.run(p, Nt.Fn.rt{Wo.Code.resume(b, 0n)}, [wd], Ss.Here.state(h), gs)):
  match p:
    case 0n:
      few(St.Role{x, gs, b, s, cs, pg}, t, us, Start.near(qs), most, some, Gc.Fn.run(0n, Nt.Fn.rt{Wo.Code.resume(b, 0n)}, [wd], Ss.Here.state(h), gs),
        Wr.none(x, fine, gs, b, Nt.Fn.rt{Wo.Code.next(b)}, Gc.Tree.nil{}, Unit{}, wd, h, found, Sh.tight.live(x, h, went.tight(x, gs, b, s, cs, pg, t, Nil{}, qs, h, w)), holds))
    case 1n+(+u):
      next.goes(x, gs, b, s, cs, pg, t, us, qs, h, u, Gc.Fn.run(1n+u, Nt.Fn.rt{Wo.Code.resume(b, 0n)}, [wd], Ss.Here.state(h), gs), most, some, n, w,
        Wr.goes(x, fine, gs, b, Nt.Fn.rt{Wo.Code.next(b)}, Gc.Tree.nil{}, Unit{}, wd, h, u, found, Sh.tight.live(x, h, went.tight(x, gs, b, s, cs, pg, t, Nil{}, qs, h, w)), holds))
