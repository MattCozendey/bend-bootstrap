# roles: the three functions of a helper that ask for room
# =========================================================
#
# Law of work_room.bend (proven in work_collect.bend), in the words of steps.bend: for a call that runs (Work.runs), for Fun.next (Work.idle), and
# for a call that could not be read (Work.refuses). Each goes on where it was, now with the room, or the step ends with its stop (Work.last), or
# there is no more memory.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sel
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/rel_pure.bend as Rp
import ../../../Pair/role.bend as Ro
import ../../../Pair/partner.bend as Pa
import ../cut.bend as Cu
import ../slots.bend as Sl
import ../worker.bend as Wo
import ./talk_held.bend as Th
import ./collect_role.bend as Cl
import ./work_heap.bend as Wh
import ./work_room.bend as Wr
import ./work_collect.bend as Wc
import ./state.bend as Sa
import ./steps.bend as St

def Ws() -> Data:
  List<&2, Nt.Wd>

# What it does
# ------------

# the function f with the words ws asks for a words, in the heap h with n steps
def Asked(+r: Sa.Role, +f: Nt.Fn, +zs: Gc.Tree, +ws: Ws(), +a: Nat, +h: Ss.Here, +n: Nat) -> Nt.Res:
  Gc.Fn.run(n, Nt.Fn.rt{Sel.Rt.collect(Gc.Tree.count(zs))}, Cl.Ls(ws, a, f), Ss.Here.state(h), Wr.Role.funs(r))

# the step ends with the stop c
def Closes(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +c: Sa.Stop, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +n: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Ss.Here, h => Hp.Ex(Nat, m => Gc.And({e == Wr.Finish.run(r, m, w, h) : Nt.Res}, Gc.And(Wr.Fuel(Wr.Steps(r), n, m), St.Work.last(r, t, us, run, c, ds, vs, qs, w, h))))))

# or it does not get to its end
def Ends(+r: Sa.Role, +n: Nat, +e: Nt.Res, go: Data, stop: Data) -> Data:
  Gc.Alt(Ss.Ends.more(Wr.Steps(r), n, e), Gc.Alt(Wr.Full(e), Gc.Alt(go, stop)))

# the call that runs goes on at c
def Runs(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +u: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +a: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(Ss.Go, o => Hp.Ex(Ws(), ws => Hp.Ex(Ss.Here, h => Hp.Ex(Nat, m => Gc.And({e == Ss.Go.run(m, o, ws, Ss.Here.state(h), Wr.Role.funs(r)) : Nt.Res}, Gc.And(Wr.Fuel(Wr.Steps(r), n, m),
    Gc.And(Ss.Here.room(h, a), Sa.Work.runs(r, t, us, k, u, i, c, ds, vs, qs, o, ws, h))))))))

# Fun.next goes on (word.call: as Fun.next itself)
def Idles(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +a: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(Ss.Here, h => Hp.Ex(Nat, m => Gc.And({e == Gc.Wd.run(m, Nt.Wd.hdr{0n, Nt.Fn.rt{Wo.Code.next(Wr.Role.first(r))}}, Nil{}, Ss.Here.state(h), Wr.Role.funs(r)) : Nt.Res}, Gc.And(Wr.Fuel(Wr.Steps(r), n, m), Gc.And(Ss.Here.room(h, a), St.Work.idle(r, t, us, ds, vs, qs, h))))))

# the hook goes on, for a call that has no value
def Refuses(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +u: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +a: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(Ss.Go, o => Hp.Ex(Ws(), ws => Hp.Ex(Ss.Here, h => Hp.Ex(Nat, m => Gc.And({e == Ss.Go.run(m, o, ws, Ss.Here.state(h), Wr.Role.funs(r)) : Nt.Res}, Gc.And(Wr.Fuel(Wr.Steps(r), n, m),
    Gc.And(Ss.Here.room(h, a), Sa.Work.refuses(r, t, us, k, u, ds, vs, qs, o, ws, h))))))))

# The end of a step
# -----------------

def closes.of(+x: Ss.Fix, +gs: List<&2, Nt.Fun>, +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +c: Sa.Stop, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +f: Nt.Fn, +zs: Gc.Tree, +ec: {Sa.Stop.cell(b, f, zs) == Sa.Stop.tree(b, c) : Gc.Tree}, +fine: Sa.Stop.fine(run, c, cs, Ss.Fix.bs(x), us), +df: Sa.Dones.fine(ds, vs, cs, Ss.Fix.bs(x), us), +talk: Sa.Work.talk(t), +n: Nat, +e: Nt.Res,
  h: Wr.Stops(Sa.Role{x, gs, b, s, cs, q}, t, run, ds, vs, qs, f, zs, n, e)) -> Closes(Sa.Role{x, gs, b, s, cs, q}, t, us, run, c, ds, vs, qs, n, e):
  (+w, (+h, (+m, (+e1, (+fuel, (+keeps, (+nx, ((+tight, +hw), (+low, +lt)))))))))  = h
  +d = List.length(&2, Th.Call, ds)
  (w, (h, (m, (e1, (fuel, ((keeps, fine), (df, (nx, ((tight, (%ec : Ss.Here.holds(h, _, w); hw)), ((low, K.lt.weak(d, Wo.Done.most(), lt)), talk))))))))))

# The call that runs
# ------------------

def runs.of(+x: Ss.Fix, +gs: List<&2, Nt.Fun>, +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +u: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +jobs: Sa.Jobs.at(cs, Ss.Fix.bs(x), us, k, i, c), +df: Sa.Dones.fine(ds, vs, cs, Ss.Fix.bs(x), us), +good: Ss.T(Ss.Call.is_good(c)), +talk: Sa.Work.talk(t), +few: Gc.Lt(Gc.Tree.count(Ss.Call.trees(c)), Wo.Words.most()), +a: Nat, +n: Nat, +e: Nt.Res,
  h: Wr.Ends(Sa.Role{x, gs, b, s, cs, q}, t, [Th.Call{k, u}], ds, vs, qs, Ss.Call.fn(c), Ss.Call.trees(c), a, n, e)) -> Ends(Sa.Role{x, gs, b, s, cs, q}, n, e, Runs(Sa.Role{x, gs, b, s, cs, q}, t, us, k, u, i, c, ds, vs, qs, a, n, e), Closes(Sa.Role{x, gs, b, s, cs, q}, t, us, [Th.Call{k, u}], Sa.Stop.at{c}, ds, vs, qs, n, e)):
  match h:
    case Inl{more}:
      Inl{more}
    case Inr{Inl{full}}:
      Inr{Inl{full}}
    case Inr{Inr{Inl{Tuple{+ws, Tuple{+h, Tuple{+m, Tuple{+e1, Tuple{+fuel, Tuple{+room, Tuple{+base, Tuple{+keeps, Tuple{+nx, Tuple{Tuple{+tight, +all}, Tuple{+cnt, +turns}}}}}}}}}}}}}}:
      Inr{Inr{Inl{(Ss.Go.goto{Nt.Wd.hdr{0n, Ss.Call.fn(c)}}, (ws, (h, (m, (e1, (fuel, (room, (keeps, ((jobs, df), (nx, ((({==}, {==}), (tight, (all, good))), ((cnt, (turns, base)), talk))))))))))))}}}
    case Inr{Inr{Inr{+stops}}}:
      Inr{Inr{Inr{closes.of(x, gs, b, s, cs, q, t, us, [Th.Call{k, u}], Sa.Stop.at{c}, ds, vs, qs, Ss.Call.fn(c), Ss.Call.trees(c), {==}, ((i, jobs), few), df, talk, n, e, stops)}}}

# LEMMA: when the function of a call that runs asks for room
def runs(+y: Rt.Layout, r: Sa.Role, +asks: Wr.Role.asks(y, r), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +u: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +o: Ss.Go, +ws: Ws(), +h: Ss.Here, at0: Sa.Work.runs(r, t, us, k, u, i, c, ds, vs, qs, o, ws, h), +few: Gc.Lt(Gc.Tree.count(Ss.Call.trees(c)), Wo.Words.most()),
  +a: Nat, +la: Gc.Le(Nat.add(42n, a), U32.to_nat(Gc.Ask.most())), +n: Nat) -> Ends(r, n, Asked(r, Ss.Call.fn(c), Ss.Call.trees(c), ws, a, h, n), Runs(r, t, us, k, u, i, c, ds, vs, qs, a, n, Asked(r, Ss.Call.fn(c), Ss.Call.trees(c), ws, a, h, n)), Closes(r, t, us, [Th.Call{k, u}], Sa.Stop.at{c}, ds, vs, qs, n, Asked(r, Ss.Call.fn(c), Ss.Call.trees(c), ws, a, h, n))):
  match r asks at0:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q} +asks Tuple{+keeps, Tuple{Tuple{+jobs, +df}, Tuple{+nx, Tuple{Tuple{_, Tuple{+tight, Tuple{+all, +good}}}, Tuple{Tuple{+cnt, Tuple{+turns, +base}}, +talk}}}}}:
      +zs = Ss.Call.trees(c)
      runs.of(x, gs, b, s, cs, q, t, us, k, u, i, c, ds, vs, qs, jobs, df, good, talk, few, a, n, Asked(Sa.Role{x, gs, b, s, cs, q}, Ss.Call.fn(c), zs, ws, a, h, n),
        Wc.law.of(y, Sa.Role{x, gs, b, s, cs, q}, asks)(t, [Th.Call{k, u}], ds, vs, qs, Ss.Call.fn(c), zs, Rp.call(c), K.lt.le(Gc.Tree.count(zs), Wo.Words.most(), few), ws, h, (keeps, (nx, ((tight, all), (cnt, turns)))), base, a, la, n))

# Fun.next
# --------

def none.of(ws: Ws(), h: Ss.Here, a: Ss.Here.all(h, Gc.Tree.nil{}, ws)) -> {ws == Nil{} : Ws()}:
  match ws h a:
    case Nil{} _ _:
      {==}
    case Con{_, _} Ss.Here{_, _, _, _, _} no:
      match no:

def none.all(h: Ss.Here) -> Ss.Here.all(h, Gc.Tree.nil{}, Nil{}):
  match h:
    case Ss.Here{_, _, _, _, _}:
      Unit{}

def idles.of(+x: Ss.Fix, +gs: List<&2, Nt.Fun>, +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +df: Sa.Dones.fine(ds, vs, cs, Ss.Fix.bs(x), us), +talk: Sa.Work.talk(t), +a: Nat, +n: Nat, +e: Nt.Res,
  h: Wr.Ends(Sa.Role{x, gs, b, s, cs, q}, t, Nil{}, ds, vs, qs, Nt.Fn.rt{Wo.Code.next(b)}, Gc.Tree.nil{}, a, n, e)) -> Ends(Sa.Role{x, gs, b, s, cs, q}, n, e, Idles(Sa.Role{x, gs, b, s, cs, q}, t, us, ds, vs, qs, a, n, e), Closes(Sa.Role{x, gs, b, s, cs, q}, t, us, Nil{}, Sa.Stop.next{}, ds, vs, qs, n, e)):
  match h:
    case Inl{more}:
      Inl{more}
    case Inr{Inl{full}}:
      Inr{Inl{full}}
    case Inr{Inr{Inl{Tuple{+ws, Tuple{+h, Tuple{+m, Tuple{+e1, Tuple{+fuel, Tuple{+room, Tuple{+base, Tuple{+keeps, Tuple{+nx, Tuple{Tuple{+tight, +all}, Tuple{+cnt, +turns}}}}}}}}}}}}}}:
      +f = {Nt.Fn.rt{Wo.Code.next(b)} : Nt.Fn}
      Inr{Inr{Inl{(h, (m, ((%none.of(ws, h, all) : {e == Gc.Wd.run(m, Nt.Wd.hdr{0n, f}, _, Ss.Here.state(h), gs) : Nt.Res}; e1), (fuel, (room, (keeps, (df, (nx, (tight, ((cnt, turns), talk))))))))))}}}
    case Inr{Inr{Inr{+stops}}}:
      Inr{Inr{Inr{closes.of(x, gs, b, s, cs, q, t, us, Nil{}, Sa.Stop.next{}, ds, vs, qs, Nt.Fn.rt{Wo.Code.next(b)}, Gc.Tree.nil{}, {==}, Unit{}, df, talk, n, e, stops)}}}

# a word that names a function of no words runs it
def word.call(+m: Nat, +f: Nt.Fn, +c: Nt.Ins, +z: Nt.State, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, 0n, c}} : Maybe<&2, Nt.Fun>}) -> {Gc.Wd.run(m, Nt.Wd.hdr{0n, f}, Nil{}, z, fs) == Gc.Fn.run(m, f, Nil{}, z, fs) : Nt.Res}:
  +back = {Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, 0n, c}}, found) : {Some{Nt.Fun{f, 0n, c}} == Nt.Fun.find(fs, f) : Maybe<&2, Nt.Fun>}}
  %back : {Nt.Res.goto(_, 0n, d => Nt.Ins.run(m, d, Nil{}, z, fs)) == Nt.Res.code(Nt.Fun.code(_, 0n), d => Nt.Ins.run(m, d, Nil{}, z, fs)) : Nt.Res}
  {==}

# LEMMA: when Fun.next asks for room
def idle(+y: Rt.Layout, r: Sa.Role, +asks: Wr.Role.asks(y, r), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +h: Ss.Here, at0: St.Work.idle(r, t, us, ds, vs, qs, h),
  +a: Nat, +la: Gc.Le(Nat.add(42n, a), U32.to_nat(Gc.Ask.most())), +n: Nat) -> Ends(r, n, Asked(r, Nt.Fn.rt{Wo.Code.next(Wr.Role.first(r))}, Gc.Tree.nil{}, Nil{}, a, h, n), Idles(r, t, us, ds, vs, qs, a, n, Asked(r, Nt.Fn.rt{Wo.Code.next(Wr.Role.first(r))}, Gc.Tree.nil{}, Nil{}, a, h, n)), Closes(r, t, us, Nil{}, Sa.Stop.next{}, ds, vs, qs, n, Asked(r, Nt.Fn.rt{Wo.Code.next(Wr.Role.first(r))}, Gc.Tree.nil{}, Nil{}, a, h, n))):
  match r asks at0:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q} +asks Tuple{+keeps, Tuple{+df, Tuple{+nx, Tuple{+tight, Tuple{Tuple{+cnt, +turns}, +talk}}}}}:
      idles.of(x, gs, b, s, cs, q, t, us, ds, vs, qs, df, talk, a, n, Asked(Sa.Role{x, gs, b, s, cs, q}, Nt.Fn.rt{Wo.Code.next(b)}, Gc.Tree.nil{}, Nil{}, a, h, n),
        Wc.law.of(y, Sa.Role{x, gs, b, s, cs, q}, asks)(t, Nil{}, ds, vs, qs, Nt.Fn.rt{Wo.Code.next(b)}, Gc.Tree.nil{}, Unit{}, {==}, Nil{}, h, (keeps, (nx, ((tight, none.all(h)), (cnt, turns)))), Unit{}, a, la, n))

# A call that could not be read
# -----------------------------

def refused.pure() -> Ak.Pure(Sa.Refused.trees()):
  (Wh.done.pure(None{}), ({==}, Unit{}))

def refuses.of(+x: Ss.Fix, +gs: List<&2, Nt.Fun>, +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +u: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +df: Sa.Dones.fine(ds, vs, cs, Ss.Fix.bs(x), us), +talk: Sa.Work.talk(t), +a: Nat, +n: Nat, +e: Nt.Res,
  h: Wr.Ends(Sa.Role{x, gs, b, s, cs, q}, t, [Th.Call{k, u}], ds, vs, qs, Cu.Hook.fn(), Sa.Refused.trees(), a, n, e)) -> Ends(Sa.Role{x, gs, b, s, cs, q}, n, e, Refuses(Sa.Role{x, gs, b, s, cs, q}, t, us, k, u, ds, vs, qs, a, n, e), Closes(Sa.Role{x, gs, b, s, cs, q}, t, us, [Th.Call{k, u}], Sa.Stop.refused{}, ds, vs, qs, n, e)):
  match h:
    case Inl{more}:
      Inl{more}
    case Inr{Inl{full}}:
      Inr{Inl{full}}
    case Inr{Inr{Inl{Tuple{+ws, Tuple{+h, Tuple{+m, Tuple{+e1, Tuple{+fuel, Tuple{+room, Tuple{+base, Tuple{+keeps, Tuple{+nx, Tuple{Tuple{+tight, +all}, Tuple{+cnt, +turns}}}}}}}}}}}}}}:
      Inr{Inr{Inl{(Ss.Go.goto{Nt.Wd.hdr{0n, Cu.Hook.fn()}}, (ws, (h, (m, (e1, (fuel, (room, (keeps, (df, (nx, (({==}, (tight, all)), ((cnt, (turns, base)), talk))))))))))))}}}
    case Inr{Inr{Inr{+stops}}}:
      Inr{Inr{Inr{closes.of(x, gs, b, s, cs, q, t, us, [Th.Call{k, u}], Sa.Stop.refused{}, ds, vs, qs, Cu.Hook.fn(), Sa.Refused.trees(), {==}, Unit{}, df, talk, n, e, stops)}}}

# LEMMA: when Fun.reply asks for room for a call that has no value
def refuses(+y: Rt.Layout, r: Sa.Role, +asks: Wr.Role.asks(y, r), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +u: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +o: Ss.Go, +ws: Ws(), +h: Ss.Here, at0: Sa.Work.refuses(r, t, us, k, u, ds, vs, qs, o, ws, h),
  +a: Nat, +la: Gc.Le(Nat.add(42n, a), U32.to_nat(Gc.Ask.most())), +n: Nat) -> Ends(r, n, Asked(r, Cu.Hook.fn(), Sa.Refused.trees(), ws, a, h, n), Refuses(r, t, us, k, u, ds, vs, qs, a, n, Asked(r, Cu.Hook.fn(), Sa.Refused.trees(), ws, a, h, n)), Closes(r, t, us, [Th.Call{k, u}], Sa.Stop.refused{}, ds, vs, qs, n, Asked(r, Cu.Hook.fn(), Sa.Refused.trees(), ws, a, h, n))):
  match r asks at0:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q} +asks Tuple{+keeps, Tuple{+df, Tuple{+nx, Tuple{Tuple{_, Tuple{+tight, +all}}, Tuple{Tuple{+cnt, Tuple{+turns, +base}}, +talk}}}}}:
      refuses.of(x, gs, b, s, cs, q, t, us, k, u, ds, vs, qs, df, talk, a, n, Asked(Sa.Role{x, gs, b, s, cs, q}, Cu.Hook.fn(), Sa.Refused.trees(), ws, a, h, n),
        Wc.law.of(y, Sa.Role{x, gs, b, s, cs, q}, asks)(t, [Th.Call{k, u}], ds, vs, qs, Cu.Hook.fn(), Sa.Refused.trees(), refused.pure(), {==}, ws, h, (keeps, (nx, ((tight, all), (cnt, turns)))), base, a, la, n))
