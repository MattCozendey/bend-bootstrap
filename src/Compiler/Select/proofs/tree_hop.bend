# selection: hp goes on by 8 words, as if there were a new cell
# =============================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ../../Runtime/proofs/gc_layout.bend as Y
import ../../Runtime/proofs/gc_ops.bend as O
import ../../Runtime/proofs/gc_fits.bend as Ft
import ../../Runtime/proofs/gc_write.bend as Wr
import ../../Runtime/proofs/gc_cells.bend as Ce
import ../../Runtime/proofs/gc_size.bend as Gz
import ../../Runtime/proofs/gc_ensure.bend as En
import ../../Runtime/proofs/gc_grow.bend as Gr
import ../../Runtime/proofs/arr_hold.bend as Ah
import ../../Runtime/proofs/arr_write.bend as Aw
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./rt_kit.bend as Rk
import ./rt_norm.bend as Rn

def Here.hp(h: Ss.Here) -> Nat:
  match h:
    case Ss.Here{_, r, _, _, _}:
      Gc.Regs.hp(r)

# h with hp 8 words further
def Hop(h: Ss.Here) -> Ss.Here:
  match h:
    case Ss.Here{m, +r, g, new, old}:
      Ss.Here{m, Hp.Regs.at(r, 8n+Gc.Regs.hp(r)), g, new, old}

def hop.live(x: Ss.Fix, fine: Ss.Fix.fine(x), h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 8n)) -> Ss.Here.live(x, Hop(h)):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      Sh.live.in(y, q, max, st, ps, m, Hp.Regs.at(r, 8n+Gc.Regs.hp(r)), g, new, old,
        Hp.up(y, layout, q, max, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live), 8n+Gc.Regs.hp(r), L.le.up(8n, Gc.Regs.hp(r)), Sh.cell.most(y, r, 8n, room)), Sh.live.flats(y, q, max, st, ps, m, r, g, new, old, live))

def hop.after(h: Ss.Here) -> Ss.Here.after(8n, h, Hop(h)):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      (Ah.keeps.refl(m, new, old), (Ah.asked.refl(g), (8n+Gc.Regs.hp(r), ({==}, K.le.refl(8n+Gc.Regs.hp(r))))))

def hop.holds(h: Ss.Here, +z: Gc.Tree, +w: Nt.Wd, holds: Ss.Here.holds(h, z, w)) -> Ss.Here.holds(Hop(h), z, w):
  match h:
    case Ss.Here{_, _, _, _, _}:
      holds

def Next.wd(+h: Ss.Here) -> Nt.Wd:
  Nt.Wd.adr{8n+Here.hp(h)}

def hp.fits(x: Ss.Fix, fine: Ss.Fix.fine(x), h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 8n)) -> {Nt.Nat.fits(8n+Here.hp(h)) == True{} : Bool}:
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      +live0 = {Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live) : Hp.Live(y, q, max, r, g, new, old)}
      +end = Gc.Regs.end(r)
      +top = K.p2.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Ce.end.of(y, layout, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live0)))
      Ft.below(8n+Gc.Regs.hp(r), end, En.cap.of(g, end, Gr.live.engine(y, q, max, r, g, new, old, live0), Gr.live.pages(y, q, max, r, g, new, old, live0)),
        K.le.trans(8n+Gc.Regs.hp(r), Hp.Regs.most(y, r), end, Sh.cell.most(y, r, 8n, room), top))

def next.of(h: Ss.Here, +ls: List<&2, Nt.Wd>, f: {Nt.Nat.fits(8n+Here.hp(h)) == True{} : Bool}) -> Aw.Next.is(Ss.Here.state(h), ls, Next.wd(h)):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      Rk.exp.op(Ss.Here{m, r, g, new, old}, Nt.Op.plus{}, Rt.Reg(Nt.Reg.hp()), Rt.N(8n), ls, Nt.Wd.adr{Gc.Regs.hp(r)}, Nt.Wd.num{8n}, Some{Nt.Wd.adr{8n+Gc.Regs.hp(r)}}, Rn.reg.hp(m, r, g, ls), Rk.exp.imm(Ss.Here{m, r, g, new, old}, Nt.Wd.num{8n}, ls), O.plus(Gc.Regs.hp(r), 8n, f))

def set.of(h: Ss.Here) -> {Nt.State.set(Ss.Here.state(h), Nt.Reg.hp(), Next.wd(h)) == Ss.Here.state(Hop(h)) : Nt.State}:
  match h:
    case Ss.Here{+m, +r, +g, _, _}:
      Hp.set.hp(m, r, g, 8n+Gc.Regs.hp(r))

# LAW: the step, in any code
def hop.run(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 8n), +n: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>) ->
  {Nt.Ins.run(n, Nt.Ins.set{Nt.Reg.hp(), Aw.Next.exp(), c}, ls, Ss.Here.state(h), Ss.Fix.fs(x)) == Nt.Ins.run(n, c, ls, Ss.Here.state(Hop(h)), Ss.Fix.fs(x)) : Nt.Res}:
  Equal.trans(Nt.Res, Nt.Ins.run(n, Nt.Ins.set{Nt.Reg.hp(), Aw.Next.exp(), c}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, c, ls, Nt.State.set(Ss.Here.state(h), Nt.Reg.hp(), Next.wd(h)), Ss.Fix.fs(x)), Nt.Ins.run(n, c, ls, Ss.Here.state(Hop(h)), Ss.Fix.fs(x)),
    Rk.run.set(n, Nt.Reg.hp(), Aw.Next.exp(), c, ls, Ss.Here.state(h), Ss.Fix.fs(x), Next.wd(h), next.of(h, ls, hp.fits(x, fine, h, live, room))),
    Equal.cong(Nt.State, Nt.Res, s => Nt.Ins.run(n, c, ls, s, Ss.Fix.fs(x)), Nt.State.set(Ss.Here.state(h), Nt.Reg.hp(), Next.wd(h)), Ss.Here.state(Hop(h)), set.of(h)))
