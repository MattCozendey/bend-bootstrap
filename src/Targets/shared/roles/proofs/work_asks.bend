# roles: a function of a helper has no room
# =========================================
#
# Where a function asks for more words than there are, it jumps to Rt.collect with its words, the number of words that it asks for, and its own
# name. Asks says how that ends: too few steps, no more memory, the function goes on with room, or the step ends with the function in a cell
# (Wo.Collect.then). run: the call that runs, if one does. Held is what both ends keep.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../worker.bend as Wo
import ./slots_table.bend as T
import ./talk_held.bend as Th
import ./state.bend as St
import ./steps.bend as Sb
import ./main_end_spec.bend as Me

# only a call that runs has an address from which its words count
def Run.base(run: List<&2, Th.Call>, +h: Ss.Here) -> Data:
  match run:
    case Nil{}: Unit
    case Con{_, _}: St.Base.at(h)

# a helper within its step: the calls of ds are done, with the values vs, and there is place for one more
def Held(r: St.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +h: Ss.Here) -> Data:
  match r:
    case St.Role{+x, +gs, +b, +s, +cs, +q}:
      Gc.And(St.Work.keeps(St.Role{x, gs, b, s, cs, q}, t, run, ds, qs, h), Gc.And(St.Dones.fine(ds, vs, cs, Ss.Fix.bs(x), us), Gc.And(Hp.Ex(Gc.Tree, z => Gc.And(St.Dones.tree(ds, vs, z), St.Next.holds(h, z))),
        Gc.And(Ss.Here.tight(x, h), Gc.And(Gc.And(Sb.Idle.counts(ds, h), Run.base(run, h)), St.Work.talk(t))))))

# the word of the function f, which Select gives to Rt.collect
def Back(+f: Nt.Fn) -> Ss.Go:
  Ss.Go.goto{Nt.Wd.hdr{0n, f}}

# there is no more memory
def Full(+e: Nt.Res) -> Data:
  Hp.Ex(Nt.State, z => {e == Nt.Res.ret{Nt.Status.memory(), z} : Nt.Res})

# the function f goes on with room for a words, and with m steps
def Goes(+r: St.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +f: Nt.Fn, +zs: Gc.Tree, +a: Nat, +big: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(T.Mem(), ws => Hp.Ex(Ss.Here, h => Hp.Ex(Nat, m => Gc.And({e == Ss.Go.run(m, Back(f), ws, Ss.Here.state(h), Me.Role.funs(r)) : Nt.Res}, Gc.And(Sb.Fuel(big, n, m),
    Gc.And(Ss.Here.room(h, a), Gc.And(Held(r, t, us, run, ds, vs, qs, h), Ss.Here.all(h, zs, ws))))))))

# what Fun.finish gets: w has the cell of f and its words
def Lasts(r: St.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +f: Nt.Fn, +zs: Gc.Tree, +w: Nt.Wd, +h: Ss.Here) -> Data:
  match r:
    case St.Role{+x, +gs, +b, +s, +cs, +q}:
      +n = List.length(&2, Th.Call, ds)
      Gc.And(St.Work.keeps(St.Role{x, gs, b, s, cs, q}, t, run, ds, qs, h), Gc.And(St.Dones.fine(ds, vs, cs, Ss.Fix.bs(x), us), Gc.And(Hp.Ex(Gc.Tree, z => Gc.And(St.Dones.tree(ds, vs, z), St.Next.holds(h, z))),
        Gc.And(Gc.And(Ss.Here.tight(x, h), Ss.Here.holds(h, St.Stop.cell(b, f, zs), w)), Gc.And(Gc.And(St.Low.at(h, Wo.Done.at(), n), Gc.Le(n, Wo.Done.most())), St.Work.talk(t))))))

def Stops(+r: St.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +f: Nt.Fn, +zs: Gc.Tree, +big: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Ss.Here, h => Hp.Ex(Nat, m => Gc.And({e == Sb.Role.call(r, u => Wo.Code.finish(u), m, [w], h) : Nt.Res}, Gc.And(Sb.Fuel(big, n, m), Lasts(r, t, us, run, ds, vs, qs, f, zs, w, h))))))

# HOW IT ENDS, with n steps. big: enough of them for a collection and what is around it
def Asks(+r: St.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +f: Nt.Fn, +zs: Gc.Tree, +a: Nat, +big: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(big, n, e), Gc.Alt(Full(e), Gc.Alt(Goes(r, t, us, run, ds, vs, qs, f, zs, a, big, n, e), Stops(r, t, us, run, ds, vs, qs, f, zs, big, n, e))))

# the run of Rt.collect that asks for a words for f, whose words ws are those of zs
def Asks.run(+r: St.Role, +f: Nt.Fn, +zs: Gc.Tree, +a: Nat, +ws: T.Mem(), +h: Ss.Here, +n: Nat) -> Nt.Res:
  Gc.Fn.run(n, Nt.Fn.rt{Sl.Rt.collect(Gc.Tree.count(zs))}, List.append(&2, Nt.Wd, ws, [Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}]), Ss.Here.state(h), Me.Role.funs(r))
