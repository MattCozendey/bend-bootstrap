# The room for the bytes of a turn, where memory is counted
# =========================================================
#
# FACT need: a lane that has the memory of its program (Gc.Lim.fits) has room for its value as bytes behind what lives, with a grow to spare.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Mm
import ../../../../Compiler/Runtime/proofs/gc_free.bend as Fe
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Select/proofs/own/last.bend as Ls

def two(+a: Nat, +b: Nat, h: Gc.Le(Nat.add(a, a), Nat.add(b, b)), or: Gc.Alt(Gc.Le(a, b), Gc.Le(1n+b, a))) -> Gc.Le(a, b):
  match or:
    case Inl{le}:
      le
    case Inr{+lt}:
      K.ff(Gc.Le(a, b), L.lin([a, b], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}, L.F{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{1n}, L.V{1n}}}], (lt, (lt, (h, Unit{}))), {==}))

def halve(+a: Nat, +b: Nat, h: Gc.Le(Nat.add(a, a), Nat.add(b, b))) -> Gc.Le(a, b):
  two(a, b, h, Mm.le.or(a, b))

# the numbers of the layout y
def fine.grow(+y: Rt.Layout, fine: Gc.Layout.fine(y)) -> Gc.Le(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nat.mul(2n, Rt.Layout.nursery(y))):
  (_, (_, (_, (_, (_, (_, (_, (_, (g, _))))))))) = fine
  g

def Two(+e: L.E) -> L.E:
  L.P{e, L.P{e, L.C{0n}}}

# twice what is asked for, and twice the memory
def NG() -> L.E:
  L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}}

def NW() -> L.E:
  L.P{L.V{3n}, L.V{3n}}

def Six(+e: L.E) -> L.E:
  L.P{e, L.P{e, L.P{e, L.P{e, L.P{e, L.P{e, L.C{0n}}}}}}}

# Need.words
def FN() -> L.F:
  L.F{L.P{L.P{L.V{4n}, L.P{L.V{4n}, L.P{L.V{4n}, L.C{0n}}}}, L.P{Two(L.V{5n}), L.P{L.V{6n}, L.P{Two(L.P{L.V{7n}, L.P{L.V{8n}, L.V{9n}}}), L.P{Six(L.V{10n}), L.V{0n}}}}}}, L.V{3n}}

# Full.most
def FF() -> L.F:
  L.F{L.V{12n}, L.P{L.V{6n}, L.P{L.P{L.V{10n}, L.V{4n}}, L.P{L.V{11n}, L.V{7n}}}}}

def FA() -> L.F:
  L.F{L.V{2n}, L.P{L.V{9n}, L.V{14n}}}

# at an address a that is not above t and the spare part, where t is within the bounds
def room.at(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Nat, +k: Nat, +full: Nat, +end: Nat, +t: Nat, +a: Nat, +n: Nat, +w: Nat, +nl: Gc.Le(n, l), +ew: Gc.Le(end, w), +nd: Gc.Le(Gc.Need.words(y, l, k), w), +fu: Gc.Le(full, Gc.Full.most(y, l)), +at: Gc.Le(a, Nat.add(Rt.Layout.spare(y), t)),
  h: Gc.Alt(Gc.Le(t, Nat.add(k, full)), Gc.Regs.ready(y, t, end))) -> Gc.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nat.add(n, a)), w):
  match h:
    case Inl{+lo}:
      +pw = Nat.mul(Rt.Layout.grow(y), Nt.Page.words())
      +old = Rt.Layout.old(y)
      +sl = Rt.Layout.slack(y)
      +nu = Rt.Layout.nursery(y)
      +sp = Rt.Layout.spare(y)
      +rm = Gc.Roots.most()
      +hx = Nt.Nat.half(Nat.add(rm, l))
      +gr = fine.grow(y, fine)
      halve(Nat.add(pw, Nat.add(n, a)), w, L.lin([pw, n, a, w, l, k, old, sl, nu, sp, rm, hx, full, end, t], NG(), NW(), [FN(), FF(), FA(), FA(), L.F{L.V{1n}, L.V{4n}}, L.F{L.V{1n}, L.V{4n}}, L.F{L.P{L.V{11n}, L.V{11n}}, L.P{L.V{10n}, L.V{4n}}}, L.F{L.V{14n}, L.P{L.V{5n}, L.V{12n}}}, L.F{L.V{14n}, L.P{L.V{5n}, L.V{12n}}}, FF(), FN()],
        (nd, (fu, (at, (at, (nl, (nl, (Fe.half.le(Nat.add(rm, l)), (lo, (lo, (fu, (nd, Unit{}))))))))))), {==}))
    case Inr{+re}:
      +pw = Nat.mul(Rt.Layout.grow(y), Nt.Page.words())
      +old = Rt.Layout.old(y)
      +sl = Rt.Layout.slack(y)
      +nu = Rt.Layout.nursery(y)
      +sp = Rt.Layout.spare(y)
      +rm = Gc.Roots.most()
      +hx = Nt.Nat.half(Nat.add(rm, l))
      +gr = fine.grow(y, fine)
      halve(Nat.add(pw, Nat.add(n, a)), w, L.lin([pw, n, a, w, l, k, old, sl, nu, sp, rm, hx, full, end, t], NG(), NW(), [FN(), FA(), FA(), L.F{L.V{1n}, L.V{4n}}, L.F{L.V{1n}, L.V{4n}}, L.F{L.P{L.P{L.V{14n}, L.V{14n}}, L.P{Two(L.P{L.V{8n}, L.V{9n}}), L.C{126n}}}, L.P{L.V{6n}, L.V{13n}}}, L.F{L.V{13n}, L.V{3n}}, L.F{L.V{0n}, Two(L.V{8n})}],
        (nd, (at, (at, (nl, (nl, (re, (ew, (gr, Unit{})))))))), {==}))

def pick.need(b: Bool, +g: Nat, +n: Nat, +p: Nat, +q: Nat, +w: Nat, +hp: Gc.Le(Nat.add(g, Nat.add(n, p)), w), +hq: Gc.Le(Nat.add(g, Nat.add(n, q)), w)) -> Gc.Le(Nat.add(g, Nat.add(n, Bool.pick(Nat, b, p, q))), w):
  match b:
    case True{}:
      hp
    case False{}:
      hq

def both(-A: Data, -B: Data, -C: Data, -D: Data, h: Gc.Alt(Gc.And(A, B), Gc.And(C, D))) -> Gc.And(Gc.Alt(A, C), Gc.Alt(B, D)):
  match h:
    case Inl{Tuple{a, b}}:
      (Inl{a}, Inl{b})
    case Inr{Tuple{c, d}}:
      (Inr{c}, Inr{d})

# FACT need
def need(lq: Gc.Lim, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: R.Places, r: Gc.Regs, +max: Nat, +oks: List<&2, Bool>, +n: Nat, few: Lm.Within(lq, n), gr: Gc.Lim.grants(y, lq, max, oks), bo: Gc.Lim.bounds(y, lq, r), room: Gc.Regs.room(r, 0n), +end: Gc.Le(Gc.Regs.end(r), Nat.mul(max, Nt.Page.words()))) -> Ls.Need.of(y, lq, max, Ls.Free.of(q, r, y), n):
  match lq r few gr bo room end:
    case Gc.Lim.none{} _ _ _ _ _ _:
      Unit{}
    case Gc.Lim.most{+l, +k} Gc.Regs{+hp, +lim, +from, +to, +top, +full, +en, +next} +nl Tuple{_, +nd} Tuple{+fu, alt} +ro +ew:
      +w = Nat.mul(max, Nt.Page.words())
      +sp = Rt.Layout.spare(y)
      +al2 = {both(Gc.Le(top, Nat.add(k, full)), Gc.Le(lim, Nat.add(k, full)), Gc.Regs.ready(y, top, en), Gc.Regs.ready(y, lim, en), alt) : Gc.And(Gc.Alt(Gc.Le(top, Nat.add(k, full)), Gc.Regs.ready(y, top, en)), Gc.Alt(Gc.Le(lim, Nat.add(k, full)), Gc.Regs.ready(y, lim, en)))}
      pick.need(Nat.is_eq(lim, Lm.Lim(q)), Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), n, top, Nat.add(sp, hp), w,
        room.at(y, fine, l, k, full, en, top, top, n, w, nl, ew, nd, fu, L.le.up(sp, top), L.fst(Gc.Alt(Gc.Le(top, Nat.add(k, full)), Gc.Regs.ready(y, top, en)), Gc.Alt(Gc.Le(lim, Nat.add(k, full)), Gc.Regs.ready(y, lim, en)), al2)),
        room.at(y, fine, l, k, full, en, lim, Nat.add(sp, hp), n, w, nl, ew, nd, fu, K.le.mono(sp, hp, lim, ro), L.snd(Gc.Alt(Gc.Le(top, Nat.add(k, full)), Gc.Regs.ready(y, top, en)), Gc.Alt(Gc.Le(lim, Nat.add(k, full)), Gc.Regs.ready(y, lim, en)), al2)))
