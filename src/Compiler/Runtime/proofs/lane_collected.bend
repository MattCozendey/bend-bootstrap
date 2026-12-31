# collector of a lane: the lemma of Rt.collect
# ============================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/nums.bend as Nu
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../../Select/impl.bend as Sel
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_write.bend as Wr
import ./gc_marks.bend as Mk
import ./gc_sim.bend as Sm
import ./gc_fits.bend as Ft
import ./gc_list.bend as Li
import ./gc_copy.bend as Cp
import ./gc_back.bend as Bk
import ./gc_steps.bend as St
import ./gc_locals.bend as Lo
import ./gc_code.bend as Co
import ./gc_funs.bend as Fu
import ./gc_ensure.bend as En
import ./gc_reach.bend as Re
import ./gc_room.bend as Rm
import ./gc_major.bend as Mj
import ./gc_gather.bend as Ga
import ./gc_reserve.bend as Rs
import ./gc_tidy.bend as Ti
import ./gc_kept.bend as Ke
import ./gc_olds.bend as Ol
import ./gc_collect.bend as Cl
import ./gc_core.bend as Cr
import ./arr_spec.bend as A
import ./lane_regs.bend as R
import ./lane_shown.bend as Sh
import ./lane_room.bend as Lm
import ./lane_major.bend as Ma
import ./lane_whole.bend as W
import ./lane_gather.bend as G
import ./lane_sweep.bend as Sw
import ./lane_tidied.bend as Td
import ./lane_reserve.bend as Rv
import ./lane_hold.bend as H
import ./lane_code.bend as Lc
import ./lane_collect.bend as C
import ./lane_rooted.bend as Ro
import ./lane_back.bend as Ba

def Spots() -> Data:
  List<&2, Sp.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

# How many frames are kept
# ------------------------

def room.sub(+n: Nat, +x: Nat, +hn: Sp.Le(n, Nu.n40()), +hx: Sp.Le(x, 24n)) -> Sp.Le(n, Nat.sub(64n, x)):
  K.le.trans(n, 40n, Nat.sub(64n, x), hn, L.le.less(x, 40n, Nat.sub(64n, x), (%Equal.sym(Nat, Nat.add(x, Nat.sub(64n, x)), 64n, K.le.sub(x, 64n, K.le.trans(x, 24n, 64n, hx, {==}))) : Sp.Le(Nat.add(x, 40n), _); L.lin([x], L.P{L.V{0n}, L.C{40n}}, L.C{64n}, [L.F{L.V{0n}, L.C{24n}}], (hx, Unit{}), {==}))))

def keep.all(b: Bool, +t: Nat, +all: Nat, e: {Nat.is_lt(t, all) == b : Bool}) -> Sp.Le(Bool.pick(Nat, b, t, all), all):
  match b:
    case True{}:
      K.lt.weak(t, all, e)
    case False{}:
      K.le.refl(all)

def keep.most(b: Bool, +t: Nat, +all: Nat, e: {Nat.is_lt(t, all) == b : Bool}) -> Sp.Le(Bool.pick(Nat, b, t, all), t):
  match b:
    case True{}:
      K.le.refl(t)
    case False{}:
      K.lt.not(t, all, e)

def keep.count(+x: Nat, +xs: Sp.Tree, +zs: Sp.Tree) -> {Lc.Keep(x, Sp.Tree.count(xs), Sp.Tree.count(zs)) == Sp.Tree.count(C.Keep(x, xs, zs)) : Nat}:
  +t = Lc.Most(x, Sp.Tree.count(xs))
  +k = Lc.Keep(x, Sp.Tree.count(xs), Sp.Tree.count(zs))
  Equal.sym(Nat, Sp.Tree.count(C.Keep(x, xs, zs)), k, Ro.take.count(k, zs, keep.all(Nat.is_lt(t, Sp.Tree.count(zs)), t, Sp.Tree.count(zs), {==})))

# all words that are kept
def keep.few(+x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +hn: Sp.Le(Sp.Tree.count(xs), Nat.sub(64n, x))) -> Sp.Le(Nat.add(Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs))), Nat.sub(64n, x)):
  +n = Sp.Tree.count(xs)
  +t = Lc.Most(x, n)
  %K.le.sub(n, Nat.sub(64n, x), hn) : Sp.Le(Nat.add(n, Sp.Tree.count(C.Keep(x, xs, zs))), _)
  K.le.mono(n, Sp.Tree.count(C.Keep(x, xs, zs)), t, (%keep.count(x, xs, zs) : Sp.Le(_, t); keep.most(Nat.is_lt(t, Sp.Tree.count(zs)), t, Sp.Tree.count(zs), {==})))

def few.le(lq: Sp.Lim, +n: Nat, +t: Nat, h: Lm.Few(lq, t), +le: Sp.Le(n, t)) -> Lm.Few(lq, n):
  match lq h:
    case Sp.Lim.none{} e:
      K.le.trans(n, t, U32.to_nat(Cr.Many()), le, e)
    case Sp.Lim.most{_, _} e:
      K.le.trans(n, t, Nu.n40(), le, e)

# Rt.reserve
# ----------

def pre.fits(+k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +lq: Sp.Lim, +al: Lm.Alone(lq, y, q), +us: Words(), +placed: R.Placed(us, q), +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve()}) == Some{Rv.Reserve.fun()} : Maybe<&2, Nt.Fun>}, +n: Nat, +m: Words(),
  r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), fit: C.Fits(y, q, r, new, old), +b: Sp.Lim.bounds(y, lq, r)) ->
  Hp.Ex(Rs.Pre, p => Sp.And(Rv.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p), {Rv.Reserve(1n+k, n, m, r, g, us, fs) == Rv.From(k, n, m, Rv.Pre.regs(q, p, r), g, us, fs) : Nt.Res})):
  match r fit:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inl{Tuple{e, Tuple{fn, Tuple{ho, Tuple{fo, te}}}}}:
      Rv.pre.nursery(k, y, fine, q, lq, al, us, placed, fs, found, n, m, hp, lim, from, to, top, full, end, next, g, new, old, e, fn, ho, fo, te, b)
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inr{Tuple{ne, Tuple{hs, Tuple{_, Tuple{en, Tuple{fo, Tuple{x, te}}}}}}}:
      Rv.pre.room(k, y, fine, q, lq, al, us, placed, fs, found, n, m, hp, lim, from, to, top, full, end, next, g, new, old, ne, hs, en, fo, x, te, b)

# Shown cells
# -----------

def far.one(+c: Nat, +k: Nat, +lo: Nat, +hi: Nat, +hp: Nat, +le: Sp.Le(hp, hi), h: Sp.Alt(Sp.Le(Nat.add(k, c), lo), Sp.Le(hi, c))) -> Sp.Alt(Sp.Le(Nat.add(k, c), lo), Sp.Le(hp, c)):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{e}:
      Inr{K.le.trans(hp, hi, c, le, e)}

def far.hi(ks: Spots(), +lo: Nat, +hi: Nat, +hp: Nat, +at: Nat, +ens: Nat, +le: Sp.Le(hp, hi), h: Sm.Spots.far(ks, lo, hi, at, ens)) -> Sm.Spots.far(ks, lo, hp, at, ens):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+c, +k}, +rest} Tuple{o, Tuple{e, t}}:
      (far.one(c, k, lo, hi, hp, le, o), (e, far.hi(rest, lo, hi, hp, at, ens, le, t)))

# the two numbers are before the nursery
def base.marks(+w: Nat, +s: Nat, +base: Sp.Le(Nat.add(Rl.Watch.back(), w), s)) -> Sp.And(Sp.Le(1n+w, s), Sp.Le(1n+Nat.add(959n, w), s)):
  (K.le.trans(1n+w, Nat.add(Rl.Watch.back(), w), s, L.le.right(1n, Rl.Watch.back(), w, {==}), base), base)

def marked.far(+ks: Spots(), +w: Nat, +s: Nat, +hp: Nat, +o: Nat, +ens: Nat, +so: Sp.Le(s, o), two: Sp.And(Sp.Le(1n+w, s), Sp.Le(1n+Nat.add(959n, w), s)), h: Sm.Spots.far(ks, s, hp, o, ens)) -> Sm.Spots.far(C.Marked(ks, w), s, hp, o, ens):
  (+e1, +e2) = two
  (Inl{e1}, (Inl{K.le.trans(1n+w, s, o, e1, so)}, (Inl{e2}, (Inl{K.le.trans(1n+Nat.add(959n, w), s, o, e2, so)}, h))))

def marked.quiet(+f: Nt.Wd, +ks: Spots(), +w: Nat, +o: Nat, two: Sp.And(Sp.Le(1n+w, o), Sp.Le(1n+Nat.add(959n, w), o)), h: Td.Quiet(f, ks, o)) -> Td.Quiet(f, C.Marked(ks, w), o):
  match two h:
    case _ Inl{e}:
      Inl{e}
    case Tuple{e1, e2} Inr{b}:
      Inr{(e1, (e2, b))}
