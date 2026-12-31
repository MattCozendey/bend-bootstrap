# The limits of the memory, for the first lane
# ============================================
#
# With a limit (Lim.most) no request is refused: lane_collect.bend says so for a lane with the places of one lane. A checkpoint is a state with its limit. What a lane does behind a checkpoint has
# none, and a stop has none (lane_stopped.bend). So the first lane needs a limit again when the program has the memory of one lane again:
#   back   after the way back to the checkpoint: the registers are those of the checkpoint, and there may be more pages than then
#   ended  after the last stop of a turn: the old space has only what lives, and the nursery is the one of one lane
# never: then a collection is not refused.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/bits.bend as Bi
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_need.bend as Ne
import ./arr_spec.bend as A
import ./lane_regs.bend as R
import ./lane_collect.bend as C

# the registers r have the limit lq, on an engine of max pages. No word of the memory counts here
def Limited(+y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +oks: List<&2, Bool>, +r: Sp.Regs) -> Data:
  Sp.And(Sp.Lim.grants(y, lq, max, oks), Sp.Lim.bounds(y, lq, r))

# that is what Lim.fits says
def limited(+y: Rt.Layout, +lq: Sp.Lim, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, h: Sp.Lim.fits(y, lq, Hp.State.of(m, r, g), r)) -> Limited(y, lq, Hp.Eng.max(g), Hp.Eng.oks(g), r):
  h

def fits(+y: Rt.Layout, +lq: Sp.Lim, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, h: Limited(y, lq, Hp.Eng.max(g), Hp.Eng.oks(g), r)) -> Sp.Lim.fits(y, lq, Hp.State.of(m, r, g), r):
  h

# More pages
# ----------

def ready.more(+y: Rt.Layout, +a: Nat, +end: Nat, +end2: Nat, +le: Sp.Le(end, end2), h: Sp.Regs.ready(y, a, end)) -> Sp.Regs.ready(y, a, end2):
  K.le.trans(Nat.add(Nat.add(a, a), Rt.Layout.again(y)), Nat.add(Rt.Layout.old(y), end), Nat.add(Rt.Layout.old(y), end2), h, K.le.mono(Rt.Layout.old(y), end, end2, le))

def bounds.more(+y: Rt.Layout, lq: Sp.Lim, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +end2: Nat, +next2: Nt.Wd, +le: Sp.Le(end, end2),
  h: Sp.Lim.bounds(y, lq, Sp.Regs{hp, lim, from, to, top, full, end, next})) -> Sp.Lim.bounds(y, lq, Sp.Regs{hp, lim, from, to, top, full, end2, next2}):
  match lq h:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{_, _} Tuple{f, Inl{b}}:
      (f, Inl{b})
    case Sp.Lim.most{_, _} Tuple{f, Inr{Tuple{a, b}}}:
      (f, Inr{(ready.more(y, top, end, end2, le, a), ready.more(y, lim, end, end2, le, b))})

# LAW: the way back
def back(+y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +oks: List<&2, Bool>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +end2: Nat, +next2: Nt.Wd, +le: Sp.Le(end, end2),
  h: Limited(y, lq, max, oks, Sp.Regs{hp, lim, from, to, top, full, end, next})) -> Limited(y, lq, max, oks, Sp.Regs{hp, lim, from, to, top, full, end2, next2}):
  (g, b) = h
  (g, bounds.more(y, lq, hp, lim, from, to, top, full, end, next, end2, next2, le, b))

# The last stop
# -------------

# the old space has at most the roots and what lives: x words. full is as Rt.major leaves it
def ended.bounds(+y: Rt.Layout, +l: Nat, +a: Nat, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +x: Nat, +end: Nat, +next: Nt.Wd, +hx: Sp.Le(x, Nat.add(Sp.Roots.most(), l)), +hl: Sp.Le(lim, Rt.Layout.old(y))) ->
  Sp.Lim.bounds(y, Sp.Lim.most{l, a}, Sp.Regs{hp, lim, from, to, Nat.add(Rt.Layout.old(y), x), Nat.add(Rt.Layout.old(y), Nat.add(x, Nat.add(Nt.Nat.half(x), Rt.Layout.slack(y)))), end, next}):
  +o = {Rt.Layout.old(y) : Nat}
  +s = {Rt.Layout.slack(y) : Nat}
  +w = {Nat.add(Sp.Roots.most(), l) : Nat}
  +hs = {Bi.le.add2(Nt.Nat.half(x), s, Nt.Nat.half(w), s, Ne.half.mono(x, w, hx), K.le.refl(s)) : Sp.Le(Nat.add(Nt.Nat.half(x), s), Nat.add(Nt.Nat.half(w), s))}
  +f = {Nat.add(o, Nat.add(x, Nat.add(Nt.Nat.half(x), s))) : Nat}
  +ot = {K.le.mono(o, x, Nat.add(x, Nat.add(Nt.Nat.half(x), s)), K.le.add(x, Nat.add(Nt.Nat.half(x), s))) : Sp.Le(Nat.add(o, x), f)}
  +up = {K.le.right(a, f) : Sp.Le(f, Nat.add(a, f))}
  (K.le.mono(o, Nat.add(x, Nat.add(Nt.Nat.half(x), s)), Nat.add(w, Nat.add(Nt.Nat.half(w), s)), Bi.le.add2(x, Nat.add(Nt.Nat.half(x), s), w, Nat.add(Nt.Nat.half(w), s), hx, hs)),
    Inl{(K.le.trans(Nat.add(o, x), f, Nat.add(a, f), ot, up),
      K.le.trans(lim, o, Nat.add(a, f), hl, K.le.trans(o, Nat.add(o, x), Nat.add(a, f), K.le.add(o, x), K.le.trans(Nat.add(o, x), f, Nat.add(a, f), ot, up))))})

# LAW: after the last stop. The engine is one of the limit, as it was: no stop changes the most pages
def ended(+y: Rt.Layout, +l: Nat, +a: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +x: Nat, +end: Nat, +next: Nt.Wd, +hx: Sp.Le(x, Nat.add(Sp.Roots.most(), l)), +hl: Sp.Le(lim, Rt.Layout.old(y)),
  g: Sp.Lim.grants(y, Sp.Lim.most{l, a}, max, oks)) ->
  Limited(y, Sp.Lim.most{l, a}, max, oks, Sp.Regs{hp, lim, from, to, Nat.add(Rt.Layout.old(y), x), Nat.add(Rt.Layout.old(y), Nat.add(x, Nat.add(Nt.Nat.half(x), Rt.Layout.slack(y)))), end, next}):
  (g, ended.bounds(y, l, a, hp, lim, from, to, x, end, next, hx, hl))

# No refusal
# ----------

# whether a collection of a lane has got what it asked for
def goes(e: C.End) -> Bool:
  match e:
    case C.End.goes{_, _, _, _, _, _, _}:
      True{}
    case C.End.full{_, _, _}:
      False{}

# LAW: with a limit each collection gets it
def never(+y: Rt.Layout, +q: R.Places, +l: Nat, +a0: Nat, +ks: List<&2, Sp.Spot>, +w: Nat, +x: Nat, +m0: List<&2, Nt.Wd>, +g0: Hp.Eng, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, e: C.End,
  h: C.End.is(y, q, Sp.Lim.most{l, a0}, ks, w, x, m0, g0, ws, xs, zs, a, ds, e)) -> {goes(e) == True{} : Bool}:
  match e h:
    case C.End.goes{_, _, _, _, _, _, _} _:
      {==}
    case C.End.full{_, _, _} Tuple{_, Tuple{n, _}}:
      K.ff({False{} == True{} : Bool}, n)
