# roles: a function of a helper asks for room
# ===========================================
#
# A function that has no room for its cells jumps to Rt.collect with its words (Sl.Fun.of). In a helper this is Fun.collect of
# ../collect.bend, with Wo.Collect.first before the collection and Wo.Collect.then after it. The function goes on with the room, or the step
# ends here with the function in a cell, or there is no more memory.
#
# Three functions ask: a block of the call that runs (Work.runs of state.bend), Fun.next between two calls (Work.idle of steps.bend), and
# Fun.reply for a call that could not be read (Work.refuses). Law is one text for all: f is the function, and its words hold the trees zs. This is
# the statement. The proof is in work_collect.bend, and the three uses in work_asks.bend.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/role.bend as Ro
import ../slots.bend as Sl2
import ../worker.bend as Wo
import ./talk_held.bend as Th
import ./collect_talk.bend as Ct
import ./collect_role.bend as Cl
import ./collect_work.bend as Cw
import ./state.bend as Sa

def Ws() -> Data:
  List<&2, Nt.Wd>

# What the helper is
# ------------------

# r is the helper of Wo.Worker.of for the layout y of the target. Its functions of the runtime are there, nothing is known of what the
# engine gives, and there is place for the slots and for the words of any function (Ct.Room)
def Role.asks(+y: Rt.Layout, r: Sa.Role) -> Data:
  match r:
    case Sa.Role{Ss.Fix{+z, +l, +max, +st, +ps}, +gs, +b, +s, +cs, +q}:
      Gc.And(Gc.And({z == Sl2.Layout.role(y) : Rt.Layout}, Gc.And({s == Sl2.Slots.of(y) : Sl2.Slots}, {l == Gc.Lim.none{} : Gc.Lim})), Gc.And(Ss.Fix.fine(Ss.Fix{z, l, max, st, ps}),
        Gc.And(Gc.Funs.in(Cw.Funs(b, y), gs), Gc.And(Gc.Le(40n, Rt.Layout.start(y)), Ct.Room(Sl2.Layout.role(y), Sl2.Slots.of(y), 40n)))))

def Role.funs(r: Sa.Role) -> List<&2, Nt.Fun>:
  match r:
    case Sa.Role{_, gs, _, _, _, _}:
      gs

# enough steps for a collection and what is around it
def Steps(r: Sa.Role) -> Nat:
  Gc.Steps(Ss.Fix.max(Sa.Role.fix(r)))

# Before and after
# ----------------

# how many calls are done in this step, and how many collections it had
def Numbers(+ds: List<&2, Th.Call>, +h: Ss.Here) -> Data:
  +n = List.length(&2, Th.Call, ds)
  Gc.And(Gc.And(Sa.Low.at(h, Wo.Done.at(), n), Gc.Lt(n, Wo.Done.most())), Hp.Ex(Nat, i => Gc.And(Sa.Low.at(h, Wo.Turns.at(), i), Gc.Lt(i, Wo.Turns.most()))))

# WHAT A HELPER HAS AT ANY FUNCTION, whose words ws hold the trees zs. run: the call that runs, if one does; ds: those that are done, with the values vs
def Holding(+r: Sa.Role, +t: Ro.Talk, +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +zs: Gc.Tree, +ws: Ws(), +h: Ss.Here) -> Data:
  Gc.And(Sa.Work.keeps(r, t, run, ds, qs, h), Gc.And(Hp.Ex(Gc.Tree, z => Gc.And(Sa.Dones.tree(ds, vs, z), Sa.Next.holds(h, z))),
    Gc.And(Gc.And(Ss.Here.tight(Sa.Role.fix(r), h), Ss.Here.all(h, zs, ws)), Numbers(ds, h))))

# a call that runs counts its words from an address on
def Based(run: List<&2, Th.Call>, +h: Ss.Here) -> Data:
  match run:
    case Nil{}:
      Unit
    case Con{_, _}:
      Sa.Base.at(h)

# m steps are left of n: at least one is gone, and at most b (Fuel of steps.bend)
def Fuel(+b: Nat, +n: Nat, +m: Nat) -> Data:
  Gc.And(Gc.Lt(m, n), Gc.Le(n, Nat.add(b, m)))

# How it ends
# -----------

# f goes on, in a heap with room for a words
def Goes(+r: Sa.Role, +t: Ro.Talk, +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +f: Nt.Fn, +zs: Gc.Tree, +a: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(Ws(), ws => Hp.Ex(Ss.Here, h => Hp.Ex(Nat, m => Gc.And({e == Gc.Wd.run(m, Nt.Wd.hdr{0n, f}, ws, Ss.Here.state(h), Role.funs(r)) : Nt.Res},
    Gc.And(Fuel(Steps(r), n, m), Gc.And(Ss.Here.room(h, a), Gc.And(Sa.Base.at(h), Holding(r, t, run, ds, vs, qs, zs, ws, h))))))))

# the end of a step with the word w (Wo.Fun.finish)
def Finish.run(r: Sa.Role, +n: Nat, +w: Nt.Wd, h: Ss.Here) -> Nt.Res:
  match r:
    case Sa.Role{_, +gs, +b, _, _, _}:
      Gc.Fn.run(n, Nt.Fn.rt{Wo.Code.finish(b)}, [w], Ss.Here.state(h), gs)

def Role.first(r: Sa.Role) -> Nat:
  match r:
    case Sa.Role{_, _, b, _, _, _}:
      b

# the word w is the cell in which f waits for the next step
def Stopped(+r: Sa.Role, +t: Ro.Talk, +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +f: Nt.Fn, +zs: Gc.Tree, +w: Nt.Wd, +h: Ss.Here) -> Data:
  +n = List.length(&2, Th.Call, ds)
  Gc.And(Sa.Work.keeps(r, t, run, ds, qs, h), Gc.And(Hp.Ex(Gc.Tree, z => Gc.And(Sa.Dones.tree(ds, vs, z), Sa.Next.holds(h, z))),
    Gc.And(Gc.And(Ss.Here.tight(Sa.Role.fix(r), h), Ss.Here.holds(h, Sa.Stop.cell(Role.first(r), f, zs), w)), Gc.And(Sa.Low.at(h, Wo.Done.at(), n), Gc.Lt(n, Wo.Done.most())))))

# the step comes to its message, with this cell
def Stops(+r: Sa.Role, +t: Ro.Talk, +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +f: Nt.Fn, +zs: Gc.Tree, +n: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Ss.Here, h => Hp.Ex(Nat, m => Gc.And({e == Finish.run(r, m, w, h) : Nt.Res}, Gc.And(Fuel(Steps(r), n, m), Stopped(r, t, run, ds, vs, qs, f, zs, w, h))))))

# there is no more memory
def Full(+e: Nt.Res) -> Data:
  Hp.Ex(Nt.State, z => {e == Nt.Res.ret{Nt.Status.memory(), z} : Nt.Res})

def Ends(+r: Sa.Role, +t: Ro.Talk, +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +f: Nt.Fn, +zs: Gc.Tree, +a: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Steps(r), n, e), Gc.Alt(Full(e), Gc.Alt(Goes(r, t, run, ds, vs, qs, f, zs, a, n, e), Stops(r, t, run, ds, vs, qs, f, zs, n, e))))

# WHAT A HELPER DOES WHEN f ASKS FOR a WORDS, with n steps. A function has at most 40 words. The cell in which f waits needs 2 words more than f has,
# and they are asked for with the others
def Law() -> Type:
  @+y: Rt.Layout -> @+r: Sa.Role -> Role.asks(y, r) ->
  @+t: Ro.Talk -> @+run: List<&2, Th.Call> -> @+ds: List<&2, Th.Call> -> @+vs: List<&2, Maybe<&2, Fl.Val>> -> @+qs: Th.Nexts() -> @+f: Nt.Fn -> @+zs: Gc.Tree -> Ak.Pure(zs) -> Gc.Le(Gc.Tree.count(zs), 40n) ->
  @+ws: Ws() -> @+h: Ss.Here -> Holding(r, t, run, ds, vs, qs, zs, ws, h) -> Based(run, h) -> @+a: Nat -> Gc.Le(Nat.add(42n, a), U32.to_nat(Gc.Ask.most())) -> @+n: Nat ->
  Ends(r, t, run, ds, vs, qs, f, zs, a, n, Gc.Fn.run(n, Nt.Fn.rt{Sl.Rt.collect(Gc.Tree.count(zs))}, Cl.Ls(ws, a, f), Ss.Here.state(h), Role.funs(r)))
