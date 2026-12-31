# roles: Fun.next of a helper, with room or without
# =================================================
#
# helper.next (queue_laws.bend) says what Fun.next does when there is room for a cell of 2 words (Q.Place.room). Here is the rest: from Work.idle with
# any number of steps there is that room at once, or after a collection, or the step ends with Stop.next (work_uses.idle), or there is no more memory.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sel
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../Compiler/Runtime/proofs/gc_cells.bend as Ce
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wri
import ../../../../Compiler/Runtime/proofs/gc_enter.bend as Gen
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/role.bend as Ro
import ../../../Pair/partner.bend as Pa
import ../cut.bend as Cu
import ../slots.bend as Sl
import ../worker.bend as Wo
import ./queue_spec.bend as Q
import ./talk_held.bend as Th
import ./work_room.bend as Wr
import ./work_uses.bend as Wu
import ./state.bend as Sa
import ./steps.bend as St

# How it comes out
# ----------------

# the place of helper.next, for the heap h
def Place(r: Sa.Role, h: Ss.Here) -> Q.Place:
  match r h:
    case Sa.Role{_, gs, b, s, cs, _} Ss.Here{_, +r, +g, new, old}:
      Q.Place{b, Sl.Slots.states(s), Gc.Regs.end(r), r, g, new, old, cs, gs}

# Fun.next with n steps
def Run(r: Sa.Role, +n: Nat, h: Ss.Here) -> Nt.Res:
  match r:
    case Sa.Role{_, +gs, +b, _, _, _}:
      Gc.Fn.run(n, Nt.Fn.rt{Wo.Code.next(b)}, Nil{}, Ss.Here.state(h), gs)

# the function is there
def Has(r: Sa.Role) -> Data:
  match r:
    case Sa.Role{_, +gs, +b, +s, _, _}:
      {Nt.Fun.find(gs, Nt.Fn.rt{Wo.Code.next(b)}) == Some{Wo.Fun.next(b, s)} : Maybe<&2, Nt.Fun>}

def Steps(+r: Sa.Role) -> Nat:
  1n+Wr.Steps(r)

# m of the n steps are left, and it has the room
def Roomy(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +n: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(Ss.Here, h => Hp.Ex(Nat, m => Gc.And({e == Run(r, m, h) : Nt.Res}, Gc.And(Gc.And(Gc.Le(m, n), Gc.Le(n, Nat.add(Steps(r), m))), Gc.And(Q.Place.room(Place(r, h)), St.Work.idle(r, t, us, ds, vs, qs, h))))))

def Closes(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +n: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Ss.Here, h => Hp.Ex(Nat, m => Gc.And({e == Wr.Finish.run(r, m, w, h) : Nt.Res}, Gc.And(Wr.Fuel(Steps(r), n, m), St.Work.last(r, t, us, Nil{}, Sa.Stop.next{}, ds, vs, qs, w, h))))))

def Ends(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +n: Nat, +e: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Steps(r), n, e), Gc.Alt(Wr.Full(e), Gc.Alt(Roomy(r, t, us, ds, vs, qs, n, e), Closes(r, t, us, ds, vs, qs, n, e))))

# The room
# --------

def Hr(h: Ss.Here) -> Gc.Regs:
  match h:
    case Ss.Here{_, r, _, _, _}:
      r

def lim.end(+x: Ss.Fix, h: Ss.Here, fine: Ss.Fix.fine(x), tight: Ss.Here.tight(x, h)) -> Gc.Le(Hp.Regs.lim(Hr(h)), Gc.Regs.end(Hr(h))):
  match x h fine tight:
    case Ss.Fix{+y, +q, +max, _, _} Ss.Here{_, +r, +g, +new, +old} Tuple{+fine, _} Tuple{Tuple{+live, _}, _}:
      K.le.trans(Hp.Regs.lim(r), Hp.Regs.most(y, r), Gc.Regs.end(r), L.le.up(Rt.Layout.spare(y), Hp.Regs.lim(r)), L.snd(Gc.Le(4n, Gc.Regs.end(r)), Gc.Le(Hp.Regs.most(y, r), Gc.Regs.end(r)), Ce.end.of(y, fine, r, new, old, Wri.live.fit(y, q, max, r, g, new, old, live))))

def place.room(+x: Ss.Fix, +gs: List<&2, Nt.Fun>, +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, h: Ss.Here, room: Ss.Here.room(h, 2n), le: Gc.Le(Hp.Regs.lim(Hr(h)), Gc.Regs.end(Hr(h)))) -> Q.Place.room(Place(Sa.Role{x, gs, b, s, cs, pg}, h)):
  match h room le:
    case Ss.Here{_, _, _, _, _} room le:
      (room, le)

# there is room for 2 words, or the function asks for it
def Head(+gs: List<&2, Nt.Fun>, +b: Nat, +h: Ss.Here, +n: Nat) -> Data:
  +f = {Nt.Fn.rt{Wo.Code.next(b)} : Nt.Fn}
  Gc.Alt(Ss.Here.room(h, 2n), Gc.Alt(Gc.And({n == 0n : Nat}, {Gc.Fn.run(n, f, Nil{}, Ss.Here.state(h), gs) == Nt.Res.more{} : Nt.Res}),
    Hp.Ex(Nat, p => Gc.And({n == 1n+p : Nat}, {Gc.Fn.run(n, f, Nil{}, Ss.Here.state(h), gs) == Gc.Fn.run(p, Nt.Fn.rt{Sel.Rt.collect(0n)}, [Nt.Wd.num{2n}, Nt.Wd.hdr{0n, f}], Ss.Here.state(h), gs) : Nt.Res}))))

# the code after the test for room
def Else(c: Nt.Ins) -> Nt.Ins:
  match c:
    case Nt.Ins.if{_, _, _, _, m}:
      m
    case d:
      d

def Rest(+b: Nat, +s: Sl.Slots) -> Nt.Ins:
  Else(D.Fun.body(Wo.Fun.next(b, s)))

def head.if(ok: Bool, n: Nat, +gs: List<&2, Nt.Fun>, +b: Nat, +s: Sl.Slots, +found: {Nt.Fun.find(gs, Nt.Fn.rt{Wo.Code.next(b)}) == Some{Wo.Fun.next(b, s)} : Maybe<&2, Nt.Fun>}, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +fits: {Nt.Nat.fits(Nat.add(2n, Gc.Regs.hp(r))) == True{} : Bool}, +e: {Nat.is_lt(Hp.Regs.lim(r), Nat.add(2n, Gc.Regs.hp(r))) == ok : Bool}) -> Head(gs, b, Ss.Here{m, r, g, new, old}, n):
  match ok n:
    case False{} _:
      Inl{Gen.room.of(r, 2n, K.lt.not(Hp.Regs.lim(r), Nat.add(2n, Gc.Regs.hp(r)), e))}
    case True{} 0n:
      Inr{Inl{({==}, Gen.body.ask(0n, 1n, Nt.Fn.rt{Wo.Code.next(b)}, 0n, Rest(b, s), Nil{}, {==}, m, r, g, gs, found, fits, K.lt.le(Hp.Regs.lim(r), Nat.add(2n, Gc.Regs.hp(r)), e)))}}
    case True{} 1n+(+p):
      Inr{Inr{(p, ({==}, Gen.fun.ask(p, 1n, Nt.Fn.rt{Wo.Code.next(b)}, 0n, Rest(b, s), Nil{}, {==}, m, r, g, gs, found, fits, K.lt.le(Hp.Regs.lim(r), Nat.add(2n, Gc.Regs.hp(r)), e))))}}

def head(+x: Ss.Fix, +gs: List<&2, Nt.Fun>, +b: Nat, +s: Sl.Slots, +found: {Nt.Fun.find(gs, Nt.Fn.rt{Wo.Code.next(b)}) == Some{Wo.Fun.next(b, s)} : Maybe<&2, Nt.Fun>}, h: Ss.Here, +n: Nat, fine: Ss.Fix.fine(x), tight: Ss.Here.tight(x, h)) -> Head(gs, b, h, n):
  match x h fine tight:
    case Ss.Fix{+y, +q, +max, _, _} Ss.Here{+m, +r, +g, +new, +old} Tuple{+fine, _} Tuple{Tuple{+live, _}, _}:
      head.if(Nat.is_lt(Hp.Regs.lim(r), Nat.add(2n, Gc.Regs.hp(r))), n, gs, b, s, found, m, r, g, new, old, Gen.ask.fits(y, fine, q, max, r, g, new, old, live, 1n, {==}), {==})

# Fun.next
# --------

def idle.tight(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +h: Ss.Here, at0: St.Work.idle(r, t, us, ds, vs, qs, h)) -> Ss.Here.tight(Sa.Role.fix(r), h):
  match r at0:
    case Sa.Role{_, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{tight, _}}}}:
      tight

def le.more(+n: Nat, +b: Nat, h: Gc.Lt(n, b)) -> Gc.Lt(1n+n, 1n+b):
  h

def fuel.up(+b: Nat, +p: Nat, +m: Nat, h: Wr.Fuel(b, p, m)) -> Wr.Fuel(1n+b, 1n+p, m):
  (+a, +c) = h
  (K.lt.succ(m, p, a), c)

# after a collection
def next.collected(+x: Ss.Fix, +gs: List<&2, Nt.Fun>, +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +fine: Ss.Fix.fine(x), +found: Has(Sa.Role{x, gs, b, s, cs, pg}), +p: Nat, +e: Nt.Res, +e2: Nt.Res, +ee: {e == e2 : Nt.Res},
  h: Wu.Ends(Sa.Role{x, gs, b, s, cs, pg}, p, e2, Wu.Idles(Sa.Role{x, gs, b, s, cs, pg}, t, us, ds, vs, qs, 2n, p, e2), Wu.Closes(Sa.Role{x, gs, b, s, cs, pg}, t, us, Nil{}, Sa.Stop.next{}, ds, vs, qs, p, e2))) -> Ends(Sa.Role{x, gs, b, s, cs, pg}, t, us, ds, vs, qs, 1n+p, e):
  match h:
    case Inl{Tuple{+m, +lt}}:
      Inl{(Equal.trans(Nt.Res, e, e2, Nt.Res.more{}, ee, m), le.more(p, Wr.Steps(Sa.Role{x, gs, b, s, cs, pg}), lt))}
    case Inr{Inl{Tuple{+z, +ez}}}:
      Inr{Inl{(z, Equal.trans(Nt.Res, e, e2, Nt.Res.ret{Nt.Status.memory(), z}, ee, ez))}}
    case Inr{Inr{Inl{Tuple{+h2, Tuple{+m, Tuple{+e3, Tuple{Tuple{+lt, +le}, Tuple{+room, +at2}}}}}}}}:
      +f = {Nt.Fn.rt{Wo.Code.next(b)} : Nt.Fn}
      +z = Ss.Here.state(h2)
      Inr{Inr{Inl{(h2, (m, (Equal.trans(Nt.Res, e, e2, Gc.Fn.run(m, f, Nil{}, z, gs), ee, Equal.trans(Nt.Res, e2, Gc.Wd.run(m, Nt.Wd.hdr{0n, f}, Nil{}, z, gs), Gc.Fn.run(m, f, Nil{}, z, gs), e3, Wu.word.call(m, f, D.Fun.body(Wo.Fun.next(b, s)), z, gs, found))),
        ((K.le.trans(m, p, 1n+p, K.lt.weak(m, p, lt), L.le.up(1n, p)), le), (place.room(x, gs, b, s, cs, pg, h2, room, lim.end(x, h2, fine, idle.tight(Sa.Role{x, gs, b, s, cs, pg}, t, us, ds, vs, qs, h2, at2))), at2)))))}}}
    case Inr{Inr{Inr{Tuple{+w, Tuple{+h2, Tuple{+m, Tuple{+e3, Tuple{+fuel, +last}}}}}}}}:
      Inr{Inr{Inr{(w, (h2, (m, (Equal.trans(Nt.Res, e, e2, Wr.Finish.run(Sa.Role{x, gs, b, s, cs, pg}, m, w, h2), ee, e3), (fuel.up(Wr.Steps(Sa.Role{x, gs, b, s, cs, pg}), p, m, fuel), last)))))}}}

def next.of(+y: Rt.Layout, +x: Ss.Fix, +gs: List<&2, Nt.Fun>, +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +asks: Wr.Role.asks(y, Sa.Role{x, gs, b, s, cs, pg}), +fine: Ss.Fix.fine(x), +found: Has(Sa.Role{x, gs, b, s, cs, pg}), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +h: Ss.Here, +at0: St.Work.idle(Sa.Role{x, gs, b, s, cs, pg}, t, us, ds, vs, qs, h), +n: Nat, k: Head(gs, b, h, n)) ->
  Ends(Sa.Role{x, gs, b, s, cs, pg}, t, us, ds, vs, qs, n, Gc.Fn.run(n, Nt.Fn.rt{Wo.Code.next(b)}, Nil{}, Ss.Here.state(h), gs)):
  match k:
    case Inl{+room}:
      Inr{Inr{Inl{(h, (n, ({==}, ((K.le.refl(n), L.le.up(Steps(Sa.Role{x, gs, b, s, cs, pg}), n)), (place.room(x, gs, b, s, cs, pg, h, room, lim.end(x, h, fine, idle.tight(Sa.Role{x, gs, b, s, cs, pg}, t, us, ds, vs, qs, h, at0))), at0)))))}}}
    case Inr{Inl{Tuple{+e0, +e}}}:
      Inl{(e, (%Equal.sym(Nat, n, 0n, e0) : Gc.Lt(_, Steps(Sa.Role{x, gs, b, s, cs, pg})); {==}))}
    case Inr{Inr{Tuple{+p, Tuple{+ep, +e}}}}:
      +f = {Nt.Fn.rt{Wo.Code.next(b)} : Nt.Fn}
      +z = Ss.Here.state(h)
      +e1 = Gc.Fn.run(n, f, Nil{}, z, gs)
      +e2 = Wu.Asked(Sa.Role{x, gs, b, s, cs, pg}, f, Gc.Tree.nil{}, Nil{}, 2n, h, p)
      %Equal.sym(Nat, n, 1n+p, ep) : Ends(Sa.Role{x, gs, b, s, cs, pg}, t, us, ds, vs, qs, _, e1)
      next.collected(x, gs, b, s, cs, pg, t, us, ds, vs, qs, fine, found, p, e1, e2, e, Wu.idle(y, Sa.Role{x, gs, b, s, cs, pg}, asks, t, us, ds, vs, qs, h, at0, 2n, {==}, p))

def asks.fine(+y: Rt.Layout, +r: Sa.Role, h: Wr.Role.asks(y, r)) -> Ss.Fix.fine(Sa.Role.fix(r)):
  match r h:
    case Sa.Role{Ss.Fix{_, _, _, _, _}, _, _, _, _, _} Tuple{_, Tuple{fine, _}}:
      fine

# LEMMA: Fun.next, with any number of steps: helper.next goes on from Roomy
def next(+y: Rt.Layout, r: Sa.Role, +asks: Wr.Role.asks(y, r), +has: Has(r), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +h: Ss.Here, +at0: St.Work.idle(r, t, us, ds, vs, qs, h), +n: Nat) -> Ends(r, t, us, ds, vs, qs, n, Run(r, n, h)):
  match r asks has at0:
    case Sa.Role{+x, +gs, +b, +s, +cs, +pg} +asks +has +at0:
      +fine = {asks.fine(y, Sa.Role{x, gs, b, s, cs, pg}, asks) : Ss.Fix.fine(x)}
      next.of(y, x, gs, b, s, cs, pg, asks, fine, has, t, us, ds, vs, qs, h, at0, n, head(x, gs, b, s, has, h, n, fine, idle.tight(Sa.Role{x, gs, b, s, cs, pg}, t, us, ds, vs, qs, h, at0)))
