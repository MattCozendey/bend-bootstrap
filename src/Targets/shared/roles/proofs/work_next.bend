# roles: how a helper goes on, for the laws
# =========================================
#
# The lemmas of work_reply.bend and work_resume.bend in the form of Work.next of steps.bend: for each number of steps n. Each comes to the next
# place in one step, so one step is enough.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../slots.bend as Sl2
import ../pays.bend as Py
import ../worker.bend as Wo
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./talk_held.bend as Th
import ./mark.bend as Mk
import ./state.bend as St
import ./steps.bend as Sb
import ./main_goes.bend as Mg
import ./main_rests.bend as Mr
import ./work_counts.bend as Wk
import ./work_start.bend as Ws
import ./work_reply.bend as Wp

# Steps
# -----

def fuel.one(+b: Nat, +some: Gc.Le(1n, b), +u: Nat) -> Sb.Fuel(b, 1n+u, u):
  (K.lt.next(u), L.lin([b, u], L.P{L.C{1n}, L.V{1n}}, L.P{L.V{0n}, L.V{1n}}, [L.F{L.C{1n}, L.V{0n}}], (some, Unit{}), {==}))

# The next place
# --------------

# with the most calls, the step ends
def last.of(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), h: Ss.Here, w: Wp.Work.between(St.Role{x, gs, b, s, cs, q}, t, us, ds, vs, qs, h)) ->
  Sb.Work.last(St.Role{x, gs, b, s, cs, q}, t, us, Nil{}, St.Stop.none{}, ds, vs, qs, Nt.Wd.nil{}, h):
  match h w:
    case Ss.Here{+m, +r, +g, +new, +old} Tuple{ke, Tuple{fd, Tuple{dn, Tuple{ti, Tuple{Tuple{d, _}, tk}}}}}:
      ((ke, Unit{}), (fd, (dn, ((ti, Sp.leaf.here(Ss.Here{m, r, g, new, old}, Nt.Wd.nil{}, {==})), (d, tk)))))

def idle.of(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), h: Ss.Here, +few: Gc.Le(1n+Wk.Len(ds), Wo.Done.most()), w: Wp.Work.between(St.Role{x, gs, b, s, cs, q}, t, us, ds, vs, qs, h)) ->
  Sb.Work.idle(St.Role{x, gs, b, s, cs, q}, t, us, ds, vs, qs, h):
  match h w:
    case Ss.Here{+m, +r, +g, +new, +old} Tuple{ke, Tuple{fd, Tuple{dn, Tuple{ti, Tuple{Tuple{Tuple{d, _}, tu}, tk}}}}}:
      (ke, (fd, (dn, (ti, (((d, K.le.lt(Wk.Len(ds), Wo.Done.most(), few)), tu), tk)))))

# LEMMA: what the hook comes to is an end of Work.next. i: the steps of the call that ran
def next.of(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +i: Nat, +most: Nat, +some: Gc.Le(1n, most), p: Nat, +z: Nt.Res, h: Wp.Stepped(St.Role{x, gs, b, s, cs, q}, t, us, ds, vs, qs, p, z)) ->
  Sb.Work.next(St.Role{x, gs, b, s, cs, q}, t, us, Sb.Runs.near(qs, i), most, p, z):
  match p h:
    case 0n h: Inr{Inl{(h, K.le.lt(0n, most, some))}}
    case 1n+(+u) Tuple{+k, Tuple{+w, Inl{Tuple{_, +e}}}}:
      Inr{Inr{Inr{Inr{Inr{Inr{(Nil{}, (St.Stop.none{}, (ds, (vs, (qs, (Nt.Wd.nil{}, (k, (u, (e, (fuel.one(most, some, u), (Inr{({==}, Inl{{==}})}, last.of(x, gs, b, s, cs, q, t, us, ds, vs, qs, k, w))))))))))))}}}}}}
    case 1n+(+u) Tuple{+k, Tuple{+w, Inr{Tuple{+few, +e}}}}:
      Inr{Inr{Inr{Inr{Inr{Inl{(ds, (vs, (qs, (k, (u, (e, (fuel.one(most, some, u), (Inr{({==}, Inl{{==}})}, idle.of(x, gs, b, s, cs, q, t, us, ds, vs, qs, k, few, w)))))))))}}}}}}

# The hook, with room for its cell
# --------------------------------

def refuses.holds(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +g: Ss.Go, +ws: T.Mem(), +h: Ss.Here, w: St.Work.refuses(St.Role{x, gs, b, s, cs, pg}, t, us, k, o, ds, vs, qs, g, ws, h)) ->
  Ws.Work.holds(St.Role{x, gs, b, s, cs, pg}, t, us, k, o, ds, vs, qs, h):
  match w:
    case Tuple{a, Tuple{f, Tuple{n, Tuple{Tuple{_, Tuple{tight, _}}, rest}}}}: (a, (f, (n, (tight, rest))))

def refused.of(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +found: Mg.Name(gs, Wo.Fun.reply(b, pays)), +sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +g: Ss.Go, +ws: T.Mem(), +h: Ss.Here, +fine: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, sl), +room: Ss.Here.room(h, 5n), +p: Nat,
  +wh: Ws.Work.holds(St.Role{x, gs, b, sl, cs, pg}, t, us, k, o, ds, vs, qs, h), w: St.Work.refuses(St.Role{x, gs, b, sl, cs, pg}, t, us, k, o, ds, vs, qs, g, ws, h)) ->
  Wp.Stepped(St.Role{x, gs, b, sl, cs, pg}, t, us, Con{Th.Call{k, o}, ds}, Con{None{}, vs}, qs, p, Ss.Go.run(p, g, ws, Ss.Here.state(h), gs)):
  match w:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+names, Tuple{_, +all}}, _}}}}:
      Wp.reply.words(x, gs, b, pays, found, sl, cs, pg, t, us, k, o, ds, vs, qs, g, ws, h, fine, in, wh, room, None{}, Gc.Tree.leaf{Nt.Wd.nil{}}, Unit{}, names, all, p)

# LEMMA: Refuse.law of steps.bend with room for 5 words
def refused(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +found: Mg.Name(gs, Wo.Fun.reply(b, pays)), +sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +g: Ss.Go, +ws: T.Mem(), +h: Ss.Here, +fine: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, sl), +room: Ss.Here.room(h, 5n),
  +w: St.Work.refuses(St.Role{x, gs, b, sl, cs, pg}, t, us, k, o, ds, vs, qs, g, ws, h), +most: Nat, +some: Gc.Le(1n, most), +p: Nat) ->
  Sb.Work.next(St.Role{x, gs, b, sl, cs, pg}, t, us, Sb.Runs.near(qs, 0n), most, p, Ss.Go.run(p, g, ws, Ss.Here.state(h), gs)):
  next.of(x, gs, b, sl, cs, pg, t, us, Con{Th.Call{k, o}, ds}, Con{None{}, vs}, qs, 0n, most, some, p, Ss.Go.run(p, g, ws, Ss.Here.state(h), gs),
    refused.of(x, gs, b, pays, found, sl, cs, pg, t, us, k, o, ds, vs, qs, g, ws, h, fine, in, room, p, refuses.holds(x, gs, b, sl, cs, pg, t, us, k, o, ds, vs, qs, g, ws, h, w), w))

# a call that ends with a value that is no term is none that the program needs
def loose(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +us: Ro.Table(Pa.Offer), +k: U32, +i: Nat, +v: Fl.Val, +no: {Fl.Val.is_term(v) == False{} : Bool}, h: St.Jobs.at(cs, Ss.Fix.bs(x), us, k, i, Ss.Give.call(v, [St.Hook.frame()]))) -> St.Works.wrong(St.Role{x, gs, b, s, cs, pg}, us):
  match h:
    case Tuple{+o, Tuple{+e, Tuple{+j, _}}}: (k, (o, (e, Inr{Inl{(i, (v, (j, no)))}})))

def runs.job(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +g: Ss.Go, +ws: T.Mem(), +h: Ss.Here, w: St.Work.runs(St.Role{x, gs, b, s, cs, pg}, t, us, k, o, i, c, ds, vs, qs, g, ws, h)) ->
  St.Jobs.at(cs, Ss.Fix.bs(x), us, k, i, c):
  match w:
    case Tuple{_, Tuple{Tuple{+j, _}, _}}: j

def replied.if(d: Bool, +x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +found: Mg.Name(gs, Wo.Fun.reply(b, pays)), +sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +i: Nat, +v: Fl.Val, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +g: Ss.Go, +ws: T.Mem(), +h: Ss.Here, +fine: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, sl), +room: Ss.Here.room(h, 5n),
  +w: St.Work.runs(St.Role{x, gs, b, sl, cs, pg}, t, us, k, o, i, Ss.Give.call(v, [St.Hook.frame()]), ds, vs, qs, g, ws, h), +most: Nat, +some: Gc.Le(1n, most), +p: Nat, +e: {Fl.Val.is_term(v) == d : Bool}) ->
  Sb.Work.next(St.Role{x, gs, b, sl, cs, pg}, t, us, Sb.Runs.near(qs, i), most, p, Ss.Go.run(p, g, ws, Ss.Here.state(h), gs)):
  match d:
    case False{}: Inl{loose(x, gs, b, sl, cs, pg, us, k, i, v, e, runs.job(x, gs, b, sl, cs, pg, t, us, k, o, i, Ss.Give.call(v, [St.Hook.frame()]), ds, vs, qs, g, ws, h, w))}
    case True{}:
      next.of(x, gs, b, sl, cs, pg, t, us, Con{Th.Call{k, o}, ds}, Con{Some{v}, vs}, qs, i, most, some, p, Ss.Go.run(p, g, ws, Ss.Here.state(h), gs),
        Wp.reply(x, gs, b, pays, found, sl, cs, pg, t, us, k, o, ds, vs, qs, g, ws, h, fine, in, v, e, i, w, room, p))

# LEMMA: Reply.law of steps.bend with room for 5 words
def replied(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +found: Mg.Name(gs, Wo.Fun.reply(b, pays)), +sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +i: Nat, +v: Fl.Val, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +g: Ss.Go, +ws: T.Mem(), +h: Ss.Here, +fine: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, sl), +room: Ss.Here.room(h, 5n),
  +w: St.Work.runs(St.Role{x, gs, b, sl, cs, pg}, t, us, k, o, i, Ss.Give.call(v, [St.Hook.frame()]), ds, vs, qs, g, ws, h), +most: Nat, +some: Gc.Le(1n, most), +p: Nat) ->
  Sb.Work.next(St.Role{x, gs, b, sl, cs, pg}, t, us, Sb.Runs.near(qs, i), most, p, Ss.Go.run(p, g, ws, Ss.Here.state(h), gs)):
  replied.if(Fl.Val.is_term(v), x, gs, b, pays, found, sl, cs, pg, t, us, k, o, i, v, ds, vs, qs, g, ws, h, fine, in, room, w, most, some, p, {==})
