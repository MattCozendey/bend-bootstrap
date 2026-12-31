# roles: a function of a helper asks for room
# ===========================================
#
# A block that has no room for its cells jumps to Rt.collect with its words (Select, Fun.of). In a helper this is Fun.collect of
# ../collect.bend, with Wo.Collect.first before the collection and Wo.Collect.then after it. The call goes on with the room, or the step
# ends here with the call in a cell, or there is no more memory. This is the statement; the proof is in work_collect.bend.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../slots.bend as Sl2
import ../worker.bend as Wo
import ./talk_held.bend as Th
import ./collect_talk.bend as Ct
import ./collect_work.bend as Cw
import ./state.bend as Sa

# What the helper is
# ------------------

# r is the helper of Wo.Worker.of for the layout y of the target, as Ws.Work.built says it. Its functions of the runtime are there, nothing
# is known of what the engine gives, and there is place for the slots and for the words of any function (Ct.Room)
def Role.asks(+y: Rt.Layout, r: Sa.Role) -> Data:
  match r:
    case Sa.Role{Ss.Fix{+z, +l, +max, +st, +ps}, +gs, +b, +s, +cs, +q}:
      Gc.And(Gc.And({z == Sl2.Layout.role(y) : Rt.Layout}, Gc.And({s == Sl2.Slots.of(y) : Sl2.Slots}, {l == Gc.Lim.none{} : Gc.Lim})), Gc.And(Ss.Fix.fine(Ss.Fix{z, l, max, st, ps}),
        Gc.And(Gc.Funs.in(Cw.Funs(b, y), gs), Gc.And(Gc.Le(40n, Rt.Layout.start(y)), Ct.Room(Sl2.Layout.role(y), Sl2.Slots.of(y), 40n)))))

def Role.max(r: Sa.Role) -> Nat:
  match r:
    case Sa.Role{x, _, _, _, _, _}:
      Ss.Fix.max(x)

def Role.funs(r: Sa.Role) -> List<&2, Nt.Fun>:
  match r:
    case Sa.Role{_, gs, _, _, _, _}:
      gs

# m steps are left of n: at least one is gone, and at most b (Fuel of steps.bend)
def Fuel(+b: Nat, +n: Nat, +m: Nat) -> Data:
  Gc.And(Gc.Lt(m, n), Gc.Le(n, Nat.add(b, m)))

# the end of a step with the word w (Wo.Fun.finish)
def Finish.run(r: Sa.Role, +n: Nat, +w: Nt.Wd, h: Ss.Here) -> Nt.Res:
  match r:
    case Sa.Role{_, +gs, +b, _, _, _}:
      Gc.Fn.run(n, Nt.Fn.rt{Wo.Code.finish(b)}, [w], Ss.Here.state(h), gs)

# enough steps for a collection and what is around it
def Steps(r: Sa.Role) -> Nat:
  Gc.Steps(Role.max(r))

# How it ends
# -----------

# the word that Select gives Rt.collect for the function to go on with
def Back(c: Ss.Call) -> Nt.Wd:
  Nt.Wd.hdr{0n, Ss.Call.fn(c)}

# the same call c goes on, in a heap with room for a words
def Goes(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +u: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +a: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Ss.Here, h => Hp.Ex(Nat, m => Gc.And({e == Ss.Go.run(m, Ss.Go.goto{Back(c)}, ws, Ss.Here.state(h), Role.funs(r)) : Nt.Res},
    Gc.And(Fuel(Steps(r), n, m), Gc.And(Ss.Here.room(h, a), Sa.Work.runs(r, t, us, k, u, i, c, ds, vs, qs, Ss.Go.goto{Back(c)}, ws, h)))))))

# the cell of the call c that stops: Sa.Stop.tree, but with the word that the code has for the function
def Stop.tree(+b: Nat, +c: Ss.Call) -> Gc.Tree:
  +zs = Ss.Call.trees(c)
  +n = Gc.Tree.count(zs)
  Sa.Kept.tree(Nt.Wd.hdr{2n+n, Nt.Fn.rt{Wo.Code.resume(b, n)}}, Gc.Tree.con{Gc.Tree.leaf{Back(c)}, zs})

# Work.last of steps.bend for the call c that stops
def Last(r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +u: Pa.Offer, +c: Ss.Call, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +w: Nt.Wd, +h: Ss.Here) -> Data:
  match r:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q}:
      +n = List.length(&2, Th.Call, ds)
      Gc.And(Gc.And(Sa.Work.keeps(Sa.Role{x, gs, b, s, cs, q}, t, [Th.Call{k, u}], ds, qs, h), Sa.Stop.fine([Th.Call{k, u}], Some{c}, cs, Ss.Fix.bs(x), us)), Gc.And(Sa.Dones.fine(ds, vs, cs, Ss.Fix.bs(x), us),
        Gc.And(Hp.Ex(Gc.Tree, z => Gc.And(Sa.Dones.tree(ds, vs, z), Sa.Next.holds(h, z))), Gc.And(Gc.And(Ss.Here.tight(x, h), Ss.Here.holds(h, Stop.tree(b, c), w)),
          Gc.And(Gc.And(Sa.Low.at(h, Wo.Done.at(), n), Gc.Le(n, Wo.Done.most())), Sa.Work.talk(t))))))

# the step comes to its message, with this cell
def Stops(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +u: Pa.Offer, +c: Ss.Call, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +n: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Ss.Here, h => Hp.Ex(Nat, m => Gc.And({e == Finish.run(r, m, w, h) : Nt.Res}, Gc.And(Fuel(Steps(r), n, m), Last(r, t, us, k, u, c, ds, vs, qs, w, h))))))

# there is no more memory
def Full(+e: Nt.Res) -> Data:
  Hp.Ex(Nt.State, z => {e == Nt.Res.ret{Nt.Status.memory(), z} : Nt.Res})

def Ends(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +u: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +a: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Steps(r), n, e), Gc.Alt(Full(e), Gc.Alt(Goes(r, t, us, k, u, i, c, ds, vs, qs, a, n, e), Stops(r, t, us, k, u, c, ds, vs, qs, n, e))))

# WHAT THE HELPER DOES WHEN THE CALL c ASKS FOR a WORDS, with n steps. A call has at most 40 words. The cell of a call that stops needs
# 2 words more than the call has, and they are asked for with the others
def Law() -> Type:
  @+y: Rt.Layout -> @+r: Sa.Role -> Role.asks(y, r) ->
  @+t: Ro.Talk -> @+us: Ro.Table(Pa.Offer) -> @+k: U32 -> @+u: Pa.Offer -> @+i: Nat -> @+c: Ss.Call -> @+ds: List<&2, Th.Call> -> @+vs: List<&2, Maybe<&2, Fl.Val>> -> @+qs: Th.Nexts() ->
  @+o: Ss.Go -> @+ws: List<&2, Nt.Wd> -> @+h: Ss.Here -> Sa.Work.runs(r, t, us, k, u, i, c, ds, vs, qs, o, ws, h) ->
  Gc.Le(Gc.Tree.count(Ss.Call.trees(c)), 40n) -> @+a: Nat -> Gc.Le(Nat.add(42n, a), U32.to_nat(Gc.Ask.most())) -> @+n: Nat ->
  Ends(r, t, us, k, u, i, c, ds, vs, qs, a, n, Gc.Fn.run(n, Nt.Fn.rt{Sl.Rt.collect(Gc.Tree.count(Ss.Call.trees(c)))}, List.append(&2, Nt.Wd, ws, [Nt.Wd.num{a}, Back(c)]), Ss.Here.state(h), Role.funs(r)))

# the text is in a book only when something uses it
def Said() -> Type:
  Law()
