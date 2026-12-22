# selection: the last call of a turn
# ==================================
#
# Rt.done ends the turn as Flow does (law ends, done_spec.bend). It reads its value as a
# constructor. For Do{req, k} it puts k in Reg.next and calls Rt.output with req. Any other value
# goes to Rt.output itself, which ends the turn (law output, done_goal.bend).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Session/impl.bend as Sn
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_free.bend as Gf
import ../../Runtime/proofs/gc_write.bend as Wr
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_begin.bend as Sb
import ./sim_take.bend as Tk
import ./sim_arm.bend as Sm
import ./rt_kit.bend as Rk
import ./rt_fields.bend as Rf
import ./done_spec.bend as Ds
import ./done_read.bend as Dr
import ./done_ask.bend as Da
import ./done_parts.bend as Dp
import ./done_later.bend as Dl
import ./done_grow.bend as Dg
import ./done_cases.bend as Dc
import ./done_goal.bend as Dn
import ./done_loop.bend as Do
import ./ctor_open.bend as Co
import ./byte.bend as Bt

# The code
# --------

def Layout.of(x: Ss.Fix) -> Rt.Layout:
  match x:
    case Ss.Fix{y, _, _, _, _}:
      y

# call Rt.output with the word of e, and the status s for the end of the turn
def Out.code(+y: Rt.Layout, +e: Nt.Exp, +s: Nt.Wd) -> Nt.Ins:
  Rt.Go(Rt.Rt.output(), [e, Rt.Exp.free(y), Rt.N(0n), Rt.W(s)])

# the local 2 is Do{req, k}
def Ask.code(+y: Rt.Layout) -> Nt.Ins:
  Nt.Ins.let{Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 0n}, Nt.Ins.let{Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), Out.code(y, Rt.L(3n), Nt.Status.more())}}}

def Open.code(+y: Rt.Layout) -> Nt.Ins:
  Rt.If.ctor(Sn.Session.name.do(), 2n, Rt.L(2n), Ask.code(y), Out.code(y, Rt.L(0n), Nt.Status.ok()))

def Done.code(+y: Rt.Layout) -> Nt.Ins:
  Rt.Ctor(Rt.L(0n), Open.code(y))

def done.found(x: Ss.Fix) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Sl.Rt.done()}) == Some{Nt.Fun{Nt.Fn.rt{Sl.Rt.done()}, 2n, Done.code(Layout.of(x))}} : Maybe<&2, Nt.Fun>}:
  match x:
    case Ss.Fix{_, _, _, _, _}:
      {==}

# Where the bytes go
# ------------------

def Free.at(x: Ss.Fix, h: Ss.Here) -> Nat:
  match x h:
    case Ss.Fix{+y, _, _, _, _} Ss.Here{_, +r, _, _, _}:
      Hp.Regs.free(y, r)

# in the nursery hp is below the old space, and the bytes go past this space
def nursery.sum(+room: Nat, +hp: Nat, +lim: Nat, +spare: Nat, +old: Nat, +top: Nat, +b: Gc.Le(room, spare), +c: Gc.Le(hp, lim), +e: Gc.Le(Nat.add(spare, lim), old), +t: Gc.Le(old, top)) -> Gc.Le(Nat.add(room, hp), top):
  L.lin([room, hp, lim, spare, old, top], L.P{L.V{0n}, L.V{1n}}, L.V{5n}, [L.F{L.V{0n}, L.V{3n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.P{L.V{3n}, L.V{2n}}, L.V{4n}}, L.F{L.V{4n}, L.V{5n}}], (b, (c, (e, (t, Unit{})))), {==})

def lim.old(+y: Rt.Layout, +fine: Gc.Layout.fine(y)) -> Gc.Le(Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y)), Rt.Layout.old(y)):
  (_, (_, (n, _))) = fine
  L.le.eq(Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y)), Rt.Layout.old(y), K.le.sub(Rt.Layout.spare(y), Rt.Layout.old(y), K.le.trans(Rt.Layout.spare(y), Rt.Layout.nursery(y), Rt.Layout.old(y), n, L.le.up(Rt.Layout.start(y), Rt.Layout.nursery(y)))))

def free.le(+y: Rt.Layout, r: Gc.Regs, -small: Bool, +a: Nat, e: {Hp.Regs.is_small(y, r) == small : Bool}, h: Gc.Le(a, Bool.pick(Nat, small, Gf.Regs.top(r), Nat.add(Rt.Layout.spare(y), Gc.Regs.hp(r))))) -> Gc.Le(a, Hp.Regs.free(y, r)):
  %Equal.sym(Nat, Hp.Regs.free(y, r), Bool.pick(Nat, small, Gf.Regs.top(r), Nat.add(Rt.Layout.spare(y), Gc.Regs.hp(r))), Gf.free.of(y, r, small, e)) : Gc.Le(a, _)
  h

def spare.room(+y: Rt.Layout, fine: Gc.Layout.fine(y)) -> Gc.Le(Fl.Split.room(), Rt.Layout.spare(y)):
  (_, (s, _)) = fine
  s

def spare.here(+y: Rt.Layout, +fine: Gc.Layout.fine(y), r: Gc.Regs, room: Gc.Regs.room(r, 0n)) -> Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r)):
  match r:
    case Gc.Regs{+hp, +lim, _, _, _, _, _, _}:
      L.le.both(Fl.Split.room(), Rt.Layout.spare(y), hp, lim, spare.room(y, fine), room)

def past.free(+y: Rt.Layout, +fine: Gc.Layout.fine(y), r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Gc.Regs.fit(y, r, new, old), +room: Gc.Regs.room(r, 0n)) -> Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.free(y, r)):
  match r fit:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inl{in}:
      (el, (_, (_, (fo, _)))) = in
      +rs = {Gc.Regs{hp, lim, from, to, top, full, end, next} : Gc.Regs}
      free.le(y, rs, True{}, Nat.add(Fl.Split.room(), hp), Wr.small.yes(y, rs, new, old, in),
        nursery.sum(Fl.Split.room(), hp, lim, Rt.Layout.spare(y), Rt.Layout.old(y), top, spare.room(y, fine), room, (%Equal.sym(Nat, lim, Rt.Layout.lim(y), el) : Gc.Le(Nat.add(Rt.Layout.spare(y), _), Rt.Layout.old(y)); lim.old(y, fine)), Wr.fit.le(old, Rt.Layout.old(y), top, fo)))
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inr{in}:
      +rs = {Gc.Regs{hp, lim, from, to, top, full, end, next} : Gc.Regs}
      free.le(y, rs, False{}, Nat.add(Fl.Split.room(), hp), Wr.small.no(y, fine, rs, new, old, in), L.le.both(Fl.Split.room(), Rt.Layout.spare(y), hp, hp, spare.room(y, fine), K.le.refl(hp)))

# LEMMA: what Rt.output asks for is so at the end of a turn, but for Reg.next
def frame(x: Ss.Fix, fine: Ss.Fix.fine(x), h: Ss.Here, tight: Ss.Here.tight(x, h)) -> Dl.Frame(x, h, Free.at(x, h), None{}):
  match x fine h tight:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Tuple{+live, +room}:
      (spare.here(y, layout, r, room), (past.free(y, layout, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live)), room), ({==}, Unit{})))
