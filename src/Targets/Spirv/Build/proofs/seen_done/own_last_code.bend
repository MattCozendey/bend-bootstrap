# last_code.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen_done.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Select/proofs/own/last_code.bend as Me0
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_free.bend as Gf
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../../Compiler/Select/proofs/own/last.bend as Ls
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L

def exp.run(+l: Ls.Lane(), +y: Rt.Layout, +m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, +ls: List<&2, Nt.Wd>, h: {Nt.Nat.fits(Nat.add(Rt.Layout.spare(y), Gc.Regs.hp(r))) == True{} : Bool}) ->
  {Gv9.State.exp(Ls.own(l), Ow.state(Ls.own(l), m, r, g), Me0.Exp.free(l, y), ls) == Some{Nt.Wd.adr{Ls.Free(l, r, y)}} : Maybe<&2, Nt.Wd>}:
  match r:
    case Gc.Regs{+hp, +lim, _, _, +top, _, _, _}:
      +s = Nat.add(Rt.Layout.spare(y), hp)
      +p = Lm.Lim(Ls.q(l))
      %Equal.sym(Bool, Nt.Nat.fits(s), True{}, h) :
        {Nt.Exp.if.run(Some{Nat.is_eq(lim, p)}, Some{Nt.Wd.adr{top}}, Nt.Op.fit(_, Nt.Wd.adr{s})) == Some{Nt.Wd.adr{Bool.pick(Nat, Nat.is_eq(lim, p), top, s)}} : Maybe<&2, Nt.Wd>}
      Gf.pick.run(Nat.is_eq(lim, p), top, s)

def exp(+l: Ls.Lane(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ls.Live(l, y, q, max, r, g, new, old), +ls: List<&2, Nt.Wd>) ->
  {Gv9.State.exp(Ls.own(l), Ow.state(Ls.own(l), m, r, g), Me0.Exp.free(l, y), ls) == Some{Nt.Wd.adr{Ls.Free(l, r, y)}} : Maybe<&2, Nt.Wd>}:
  exp.run(l, y, m, r, g, ls, Ls.near.live(l, y, q, max, r, g, new, old, live, Nat.add(Rt.Layout.spare(y), Gc.Regs.hp(r)),
    Gf.free.sum(Rt.Layout.spare(y), Gc.Regs.hp(r), Hp.Regs.lim(r), Gc.Regs.end(r), Nat.mul(Hp.Eng.max(g), Nt.Page.words()), U32.to_nat(Gc.Ask.most()), Ow.lane.most(y, Ls.q(l), r, new, old, Ls.lane.fits(l, y, q, max, r, g, new, old, live)),
      (%Equal.sym(Nat, Gc.Regs.end(r), Ow.Top(g), Ls.end.is(l, y, q, max, r, g, new, old, live)) : Gc.Le(Hp.Regs.most(y, r), _); L.snd(Gc.Le(4n, Ow.Top(g)), Gc.Le(Hp.Regs.most(y, r), Ow.Top(g)), Ow.top.of(Ls.at(l, r, Hp.Eng.pages(g)), y, fine, q, max, r, g, new, old, Ls.block(l, y, q, max, r, g, new, old, live)))),
      Ls.end.cap(l, y, q, max, r, g, new, old, live))))
