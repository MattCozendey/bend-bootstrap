# Counted memory and an engine that may refuse
# ============================================
#
# collect.asks of lane_asked.bend gives the bounds of the registers (Sp.Lim.bounds) only for an engine that refuses nothing. An engine may refuse the pages of a leap: then the program asks for
# fewer, and the memory ends earlier than it does without the refusal. LEMMA collect says the same for each engine:
#   the collection ends, and the registers are in the bounds again; or there is no memory, and then the last question, for Layout.grow pages, was for no more than Need.words in all.
# The premises are those of collect.asks with no count (Lim.none) in the space, with the bounds of the registers beside it. The folder told has the proof of collect.asks again, with that in place of
# {oks == Nil} (handover/inside/told.py makes it).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_steps.bend as St
import ./arr_spec.bend as A
import ./lane_regs.bend as R
import ./lane_gather.bend as G
import ./lane_collect.bend as C
import ./lane_asked.bend as As
import ./told/told_gc_reach.bend as Re0
import ./told/told_lane_collect.bend as C0
import ./told/told_lane_asked.bend as As0

def Spots() -> Data:
  List<&2, Sp.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

def Most(+l: Nat, +m0: Nat) -> Sp.Lim:
  Sp.Lim.most{l, m0}

# what the bounds say at the end
def Held(+y: Rt.Layout, +l: Nat, +m0: Nat, e: C.End) -> Data:
  match e:
    case C.End.goes{_, +r, _, _, _, _, _}:
      Sp.Lim.bounds(y, Most(l, m0), r)
    case C.End.full{_, _, +g}:
      Sp.Le(Nat.mul(Nat.add(Rt.Layout.grow(y), Hp.Eng.pages(g)), Nt.Page.words()), Sp.Need.words(y, l, m0))

# C.Collected of a memory with no count, and Held
def Collected(+y: Rt.Layout, +q: R.Places, +l: Nat, +m0: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +ws: Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>) -> Type:
  Sigma<&1, &1, C.End, e => Sigma<&1, &1, Sp.And(C.End.is(y, q, Sp.Lim.none{}, ks, w, x, m, g, ws, xs, zs, a, ds, e), Held(y, l, m0, e)), u =>
    (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), C.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), C.End.res(e, us, p, f, fs)))>>

def space.of(+y: Rt.Layout, +q: R.Places, +l: Nat, +m0: Nat, +ks: Spots(), +w: Nat, +x: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +xs: Sp.Tree, +zs: Sp.Tree, +lb: Sp.Lim.bounds(y, Most(l, m0), r), h: C.Space(y, q, Sp.Lim.none{}, ks, w, x, m, r, g, new, old, ws, xs, zs)) ->
  C0.Space(y, q, Most(l, m0), ks, w, x, m, r, g, new, old, ws, xs, zs):
  (fi, (pg, (en, (ps, (_, rest))))) = h
  (fi, (pg, (en, (ps, ((({==}, K.le.refl(Sp.Need.words(y, l, m0))), lb), rest)))))

def end.of(+y: Rt.Layout, +q: R.Places, +l: Nat, +m0: Nat, +ks: Spots(), +w: Nat, +x: Nat, +m: Words(), +g: Hp.Eng, +ws: Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, e: C.End, h: C0.End.is(y, q, Most(l, m0), ks, w, x, m, g, ws, xs, zs, a, ds, e)) ->
  Sp.And(C.End.is(y, q, Sp.Lim.none{}, ks, w, x, m, g, ws, xs, zs, a, ds, e), Held(y, l, m0, e)):
  match e h:
    case C.End.goes{+m2, +r2, +g2, +cs, +vs, +ys, +fs} Tuple{Tuple{fi, Tuple{pg, Tuple{en, Tuple{ps, Tuple{Tuple{_, lb}, sp}}}}}, rest}:
      (((fi, (pg, (en, (ps, ((Unit{}, Unit{}), sp))))), rest), lb)
    case C.End.full{_, _, _} Tuple{gr, Tuple{ga, why}}:
      ((gr, ({==}, why)), ga)

def done(+y: Rt.Layout, +q: R.Places, +l: Nat, +m0: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +ws: Words(),
  c: C0.Collected(y, q, Most(l, m0), ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds)) -> Collected(y, q, l, m0, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  (+e, (h, run)) = c
  (e, (end.of(y, q, l, m0, ks, w, x, m, g, ws, xs, zs, a, ds, e, h), run))

# LEMMA: a collection of a lane outside of a stop, where memory is counted, for each engine
def collect(+y: Rt.Layout, +q: R.Places, +l: Nat, +m0: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(),
  +asks: C.Asks(y, Most(l, m0), fs, Sp.Tree.count(xs), x, a, zs), +place: C.Place(y, q, Most(l, m0), ks, us, w, G.Most(g)), +lb: Sp.Lim.bounds(y, Most(l, m0), r), +space: C.Space(y, q, Sp.Lim.none{}, ks, w, x, m, r, g, new, old, ws, xs, zs), +arrays: C.Arrays(m, g, xs, zs, ds),
  +most: Sp.Lim.asks(Most(l, m0), xs, a), +watches: As.Watches(Most(l, m0), w, m, ws, xs, zs)) -> Collected(y, q, l, m0, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  done(y, q, l, m0, ks, us, fs, w, x, xs, zs, a, f, ds, m, r, g, ws, As0.collect.asks(y, q, Most(l, m0), ks, us, fs, w, x, xs, zs, a, f, ds, m, r, g, new, old, ws, asks, place, space.of(y, q, l, m0, ks, w, x, m, r, g, new, old, ws, xs, zs, lb, space), arrays, most, watches))
