# collector of a lane: the lemma of Rt.collect
# ============================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/nums.bend as Nu
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../../Select/impl.bend as Sel
import ./gc_slide.bend as Sl
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./lane_major.bend as Mr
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
import ./gc_keep.bend as Kp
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
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inr{Tuple{ne, Tuple{hs, Tuple{_, Tuple{en, Tuple{fo, Tuple{x, Tuple{te, _}}}}}}}}:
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

# The premises in one
# -------------------

# The places q and the registers us of the lane, and q2 and vs, which it has at the end. The 960 words before the base are before the nursery and before each old space, and the shown
# cells ks are outside of all
def Lane(+y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +w: Nat, +most: Nat) -> Data:
  +base = Nat.add(Rl.Watch.back(), w)
  Sp.And(Sp.And(R.Placed(us, q), Sp.And(R.Placed(vs, q2), {Nt.Wds.get(us, 11n) == Some{Nt.Wd.adr{base}} : Maybe<&2, Nt.Wd>})), Sp.And(Lm.Alone(lq, y, q), Sp.And(Sp.And(Sp.Le(4n, w), Sp.And(Sp.Le(base, Lm.Start(q)), Sp.And(Sp.Le(base, Lm.Old(q)), Sp.Le(base, Lm.Old(q2))))),
    Sp.And(Sp.And(Sh.Cells(ks), Sh.High(ks)), Sp.And(Hp.Spots.apart(ks, w, Rl.Watch.back()), Hp.Ex(Nat, e => Sm.Spots.far(ks, Lm.Start(q), e, Lm.Old(q), most)))))))

def Given(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words()) -> Data:
  Sp.And(C.Asks(y, lq, fs, Sp.Tree.count(xs), x, a, zs), Sp.And(Lane(y, q, q2, lq, ks, us, vs, w, G.Most(g)), Sp.And(C.State(y, lq, ks, w, x, m, r, g, new, old, ws, xs, zs), Sp.And(C.Arrays(m, g, xs, zs, ds), Ti.Much(g, k)))))

# outside of a stop: then the end has the places and the registers of the start
def Side(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words()) -> Data:
  Sp.And(C.Asks(y, lq, fs, Sp.Tree.count(xs), x, a, zs), Sp.And(C.Place(y, q, lq, ks, us, w, G.Most(g)), Sp.And(C.Space(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs), Sp.And(Lm.Within(lq, Nat.add(Mk.Size(new), Mk.Size(old))), Sp.And(C.Arrays(m, g, xs, zs, ds), Ti.Much(g, k))))))

# the words and the frames that are kept, as Rt.reserve and Rt.tidy count them
def Count(+x: Nat, +xs: Sp.Tree, +zs: Sp.Tree) -> Nat:
  Nat.add(Sp.Tree.count(C.Keep(x, xs, zs)), Sp.Tree.count(xs))

def Roots(+x: Nat, +xs: Sp.Tree, +zs: Sp.Tree) -> Sp.Tree:
  Li.Tree.app(xs, C.Keep(x, xs, zs))

def roots.count(+x: Nat, +xs: Sp.Tree, +zs: Sp.Tree) -> {Sp.Tree.count(Roots(x, xs, zs)) == Count(x, xs, zs) : Nat}:
  Equal.trans(Nat, Sp.Tree.count(Roots(x, xs, zs)), Nat.add(Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs))), Count(x, xs, zs), Li.count.app(xs, C.Keep(x, xs, zs)), K.add.comm(Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs))))

def count.le(+x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +hn: Sp.Le(Sp.Tree.count(xs), Nu.n40()), +hx: Sp.Le(x, 24n)) -> Sp.Le(Count(x, xs, zs), Nat.sub(64n, x)):
  %K.add.comm(Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs))) : Sp.Le(_, Nat.sub(64n, x))
  keep.few(x, xs, zs, room.sub(Sp.Tree.count(xs), x, hn, hx))

def kept.most(zs: Sp.Tree, +x: Nat, +hx: Sp.Le(x, 24n)) -> Sp.Le(C.Kept.most(zs, x), 64n):
  match zs:
    case Sp.Tree.nil{}:
      {==}
    case Sp.Tree.leaf{_}:
      Sl.sub.le(64n, x, K.le.trans(x, 24n, 64n, hx, {==}))
    case Sp.Tree.cell{_, _, _}:
      Sl.sub.le(64n, x, K.le.trans(x, 24n, 64n, hx, {==}))
    case Sp.Tree.con{_, _}:
      Sl.sub.le(64n, x, K.le.trans(x, 24n, 64n, hx, {==}))

def take.none(k: Nat) -> {Sp.Tree.count(C.take(k, Sp.Tree.nil{})) == 0n : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+_:
      {==}

# no frames: the words of the call are all that is kept
def count.kept(+x: Nat, +xs: Sp.Tree, zs: Sp.Tree, +hn: Sp.Le(Sp.Tree.count(xs), Nu.n40()), +hx: Sp.Le(x, 24n)) -> Sp.Le(Count(x, xs, zs), C.Kept.most(zs, x)):
  match zs:
    case Sp.Tree.con{+z, +rest}:
      count.le(x, xs, Sp.Tree.con{z, rest}, hn, hx)
    case Sp.Tree.nil{}:
      %Equal.sym(Nat, Sp.Tree.count(C.take(Lc.Keep(x, Sp.Tree.count(xs), 0n), Sp.Tree.nil{})), 0n, take.none(Lc.Keep(x, Sp.Tree.count(xs), 0n))) : Sp.Le(Nat.add(_, Sp.Tree.count(xs)), 40n)
      hn
    case Sp.Tree.leaf{+w}:
      count.le(x, xs, Sp.Tree.leaf{w}, hn, hx)
    case Sp.Tree.cell{+t, +d, +ys}:
      count.le(x, xs, Sp.Tree.cell{t, d, ys}, hn, hx)

def x.le(+x: Nat, +hx: Sp.Le(x, 24n)) -> Sp.Le(x, 64n):
  K.le.trans(x, 24n, 64n, hx, {==})

def count.small(+x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +hn: Sp.Le(Sp.Tree.count(xs), Nu.n40()), +hx: Sp.Le(x, 24n)) -> Sp.Le(Count(x, xs, zs), 64n):
  K.le.trans(Count(x, xs, zs), Nat.sub(64n, x), 64n, count.le(x, xs, zs, hn, hx), Sl.sub.le(64n, x, x.le(x, hx)))

def take.valid(k: Nat, zs: Sp.Tree, +ds: List<&2, A.Blk>, h: Ke.Valid(zs, ds)) -> Ke.Valid(C.take(k, zs), ds):
  match k zs h:
    case 1n+p Sp.Tree.con{_, +rest} Tuple{v, t}:
      (v, take.valid(p, rest, ds, t))
    case 0n Sp.Tree.con{_, _} _:
      Unit{}
    case _ Sp.Tree.nil{} _:
      Unit{}
    case _ Sp.Tree.leaf{_} _:
      Unit{}
    case _ Sp.Tree.cell{_, _, _} _:
      Unit{}

# Rt.reserve for the words and the frames
# ---------------------------------------

# the memory with the number of the frames that are kept
def Told(+m: Words(), +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree) -> Words():
  Nt.Wds.set(m, w, Nt.Wd.num{Sp.Tree.count(C.Keep(x, xs, zs))})

def reserve.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +side: Side(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws)) -> Rv.Reserved(y, q, lq, 2n+k, Count(x, xs, zs), Told(m, w, x, xs, zs), r, g, us, new, old, fs):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, _), (+al, ((_, (_, (+bo, _))), _))),
    ((+fit, (+pg, (+ok, (_, ((+grants, +bounds), _))))), (_, (_, +much))))) = side
  +n = Count(x, xs, zs)
  +m1 = Told(m, w, x, xs, zs)
  Rv.reserved(k, y, fine, q, lq, al, us, placed, Rt.Runtime.funs.of(y), fs, (Sw.funs.self(y), lnew), n, few.le(lq, n, C.Kept.most(zs, x), few, count.kept(x, xs, zs, hn, hx)), m1, r, g, new, old, pg, ok, Ti.enough.much(g, k, much), Cl.bound.of(y, lq, m, r, g, (grants, bounds)), bo,
    pre.fits(1n+k, y, fine, q, lq, al, us, placed, fs, Rv.found.reserve(y, fs, lnew, wide), n, m1, r, g, new, old, fit, bounds))

# The numbers and the cells
# -------------------------

# what Rt.reserve gives: the nursery goes to hp, and the roots go to top; the engine is h, whose memory ends at end1
def Given.up(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat) -> Data:
  Sp.And(Rv.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), Rs.Pre{hp, top}), Sp.And({end1 == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, Sp.And(En.Grown(g, h), Sp.And(Sp.Le(Sp.Regs.end(r), end1), Sp.Le(Rv.Arg(Lm.Start(q), hp, Count(x, xs, zs), top), end1)))))

def roots.end(+u: Nat, +j: Nat, +n: Nat, +t: Nat, +end: Nat, +h: Sp.Le(Nat.add(u, Nat.add(Nat.add(j, n), t)), end)) -> Sp.Le(Nat.add(j, Nat.add(n, t)), end):
  L.lin([u, j, n, t, end], L.P{L.V{1n}, L.P{L.V{2n}, L.V{3n}}}, L.V{4n}, [L.F{L.P{L.V{0n}, L.P{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}}, L.V{4n}}], (h, Unit{}), {==})

# the nursery and the old space end before the roots
def Order(+q: R.Places, +hp: Nat, +top: Nat) -> Data:
  Sp.And(Sp.And(Sp.Le(Lm.Start(q), top), Sp.Le(hp, top)), Sp.Le(Lm.Old(q), top))

# outside of a stop, the nursery is before the old space
def Apart.order(+q: R.Places, +hp: Nat) -> Data:
  Sp.And(Sp.Le(Lm.Start(q), Lm.Old(q)), Sp.Le(hp, Lm.Old(q)))

def order.apart(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +new: Spots(), +old: Spots(), +r: Sp.Regs, +bo: Rv.Before(y, q), +hp: Nat, +top: Nat, +pre: Rv.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), Rs.Pre{hp, top})) -> Apart.order(q, hp):
  (+fn, (+ho, _)) = pre
  +hpo = {K.le.trans(hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), ho, bo) : Sp.Le(hp, Lm.Old(q))}
  (K.le.trans(Lm.Start(q), hp, Lm.Old(q), Wr.fit.le(new, Lm.Start(q), hp, fn), hpo), hpo)

def order.of(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +new: Spots(), +old: Spots(), +r: Sp.Regs, +hp: Nat, +top: Nat, +pre: Rv.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), Rs.Pre{hp, top}), ap: Apart.order(q, hp)) -> Order(q, hp, top):
  (_, (_, (+fo, _))) = pre
  (+so, +hpo) = ap
  +oa = {Wr.old.le(Rs.Regs.from(r), Rs.Regs.to(r), old, Lm.Old(q), top, fo) : Sp.Le(Lm.Old(q), top)}
  ((K.le.trans(Lm.Start(q), Lm.Old(q), top, so, oa), K.le.trans(hp, Lm.Old(q), top, hpo, oa)), oa)

def most.eq(+g: Hp.Eng, +h: Hp.Eng, +gr: En.Grown(g, h)) -> {G.Most(h) == G.Most(g) : Nat}:
  Equal.cong(Nat, Nat, n => Nat.mul(n, Nt.Page.words()), Hp.Eng.max(h), Hp.Eng.max(g), Re.max.later(g, h, gr))

def small.keep(+x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +hn: Sp.Le(Sp.Tree.count(xs), Nu.n40()), +hx: Sp.Le(x, 24n)) -> Sp.Le(Sp.Tree.count(C.Keep(x, xs, zs)), 64n):
  K.le.trans(Sp.Tree.count(C.Keep(x, xs, zs)), Count(x, xs, zs), 64n, K.le.add(Sp.Tree.count(C.Keep(x, xs, zs)), Sp.Tree.count(xs)), count.small(x, xs, zs, hn, hx))

def Placed.all(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp: Nat, +top: Nat, +h: Hp.Eng) -> Data:
  Sp.And(Ro.Nums(w, Lm.Start(q), hp, Lm.Old(q), top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), G.Most(h)), Ro.Cells(new, old, ks, w, Lm.Start(q), hp, Lm.Old(q), top, Sp.Wd.place(Rs.Regs.from(r)), G.Most(h)))

def placed.all(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Order(q, hp, top)) -> Placed.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  ((+fn, (+ho, (+fo, (+te, +rt)))), (+pg1, (+gr, (+ee, +le)))) = up
  (+sh, +oa) = or
  ((four, ((base, bo1), (sh, (oa, (small.keep(x, xs, zs, hn, hx), K.le.trans(Nat.add(Sp.Tree.count(C.Keep(x, xs, zs)), Nat.add(Sp.Tree.count(xs), top)), end1, G.Most(h), roots.end(Nat.sub(hp, Lm.Start(q)), Sp.Tree.count(C.Keep(x, xs, zs)), Sp.Tree.count(xs), top, end1, le), Rm.end.most(h, end1, Re.engine.later(g, h, gr, ok), pg1))))))),
    (fn, (Wr.old.aged(Rs.Regs.from(r), Rs.Regs.to(r), old, Lm.Old(q), top, fo), (ak, (%Equal.sym(Nat, G.Most(h), G.Most(g), most.eq(g, h, gr)) : Hp.Ex(Nat, e => Sm.Spots.far(ks, Lm.Start(q), e, Lm.Old(q), _)); far)))))

# The memory with the roots
# -------------------------

def Filled(+m: Words(), +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +ws: Words(), +top: Nat) -> Words():
  Ro.Mem(ws, Sp.Tree.count(xs), m, w, Sp.Tree.count(C.Keep(x, xs, zs)), top)

def Rooted.all(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +top: Nat) -> Data:
  +m2 = Filled(m, w, x, xs, zs, ws, top)
  Sp.And(H.Same(new, old, ks, m, m2), Sp.And(Lc.Marks(m2, w, Sp.Tree.count(C.Keep(x, xs, zs)), x), Sp.And(Sp.And({Hp.Mem.words(Sp.Tree.count(xs), m2, top) == ws : Words()}, {Hp.Mem.words(Sp.Tree.count(C.Keep(x, xs, zs)), m2, Nat.add(Sp.Tree.count(xs), top)) == Hp.Mem.words(Sp.Tree.count(C.Keep(x, xs, zs)), m, 1n+w) : Words()}),
    Sp.And(Sh.Sees.list(Roots(x, xs, zs), m2, new, old, C.Marked(ks, w), top), {Nt.Mem.get(m2, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}))))

def filled.flat(+m: Words(), +w: Nat, +ws: Words(), +n: Nat, +j: Nat, +at: Nat, +ha: Sp.Le(2n, at), +hw: Sp.Le(2n, w)) -> {Nt.Mem.get(Ro.Mem(ws, n, m, w, j, at), Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}:
  +m1 = Nt.Wds.set(m, w, Nt.Wd.num{j})
  +mp = Nt.Mem.put(ws, m1, at)
  Equal.trans(Nt.Wd, Nt.Mem.get(Ro.Mem(ws, n, m, w, j, at), 1n), Nt.Mem.get(mp, 1n), Nt.Mem.get(m, 1n), M.get.low(Hp.Mem.words(j, mp, 1n+w), mp, Nat.add(n, at), 1n, K.le.trans(2n, at, Nat.add(n, at), ha, L.le.up(n, at))),
    Equal.trans(Nt.Wd, Nt.Mem.get(mp, 1n), Nt.Mem.get(m1, 1n), Nt.Mem.get(m, 1n), M.get.low(ws, m1, at, 1n, ha), M.get.other(m, w, 1n, Nt.Wd.num{j}, M.ne.gt(w, 1n, hw))))

def rooted.all(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +h: Hp.Eng, +all: Placed.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h)) -> Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  (+nums, +cells) = all
  (_, (_, ((+sa, _), (_, (+js, _))))) = nums
  +n = Sp.Tree.count(xs)
  +j = Sp.Tree.count(C.Keep(x, xs, zs))
  +len = {Ro.all.count(xs, m, new, old, ks, ws, seex) : {Nv.Wds.length(ws) == n : Nat}}
  +m2 = Filled(m, w, x, xs, zs, ws, top)
  +bt = {K.le.trans(Nat.add(Rl.Watch.back(), w), Lm.Start(q), top, base, sa) : Sp.Le(Nat.add(Rl.Watch.back(), w), top)}
  +wt = {K.le.trans(w, Nat.add(Rl.Watch.back(), w), top, L.le.up(Rl.Watch.back(), w), bt) : Sp.Le(w, top)}
  +je = {K.le.trans(Nat.add(j, 1n+w), Nat.add(959n, w), top, Ro.watch.end(w, j, Lm.Start(q), js, base), K.le.trans(Nat.add(959n, w), Nat.add(Rl.Watch.back(), w), top, L.le.up(1n, Nat.add(959n, w)), bt)) : Sp.Le(Nat.add(j, 1n+w), top)}
  +same = {Ro.rooted.same(new, old, ks, ws, n, len, m, w, j, top, Lm.Start(q), hp, Lm.Old(q), Sp.Wd.place(Rs.Regs.from(r)), G.Most(h), nums, cells) : H.Same(new, old, ks, m, m2)}
  +e1 = {Ro.rooted.ws(ws, n, len, m, w, j, top) : {Hp.Mem.words(n, m2, top) == ws : Words()}}
  +e2 = {Ro.rooted.zs(ws, n, m, w, j, top, je) : {Hp.Mem.words(j, m2, Nat.add(n, top)) == Hp.Mem.words(j, m, 1n+w) : Words()}}
  +two = {K.le.trans(2n, 4n, w, {==}, four) : Sp.Le(2n, w)}
  (same, (Ro.rooted.marks(ws, n, m, w, Sp.Tree.count(zs), x, j, top, bt, marks), ((e1, e2), (Ro.rooted.sees(new, old, ks, ws, m, m2, w, top, xs, C.Keep(x, xs, zs), same, e1, e2, seex, Ro.take.sees(Lc.Keep(x, n, Sp.Tree.count(zs)), zs, m, new, old, ks, 1n+w, seez)),
    filled.flat(m, w, ws, n, j, top, K.le.trans(2n, w, top, two, wt), two)))))

# Rt.tidy
# -------

def before.end(+u: Nat, +c: Nat, +n: Nat, +t: Nat, +end: Nat, +e: {c == n : Nat}, +h: Sp.Le(Nat.add(u, Nat.add(n, t)), end)) -> Sp.Le(Nat.add(u, Nat.add(c, t)), end):
  %Equal.sym(Nat, c, n, e) : Sp.Le(Nat.add(u, Nat.add(_, t)), end)
  h

def before.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +side: Side(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Given.up(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +ap: Apart.order(q, hp), +ro: Rooted.all(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top), +c: Nat) ->
  G.Before(k, y, q, lq, Nt.Mem.get(m, Nt.Flat.at()), False{}, C.Marked(ks, w), Roots(x, xs, zs), top, Filled(m, w, x, xs, zs, ws, top), Rs.Regs.full(r), Sp.Wd.place(Rs.Regs.from(r)), c, hp, Rs.Regs.full(r), end1, h, new, old):
  ((+fine, _), ((_, (_, ((+four, (+base, (+bo, _))), (_, (_, +far))))), ((_, (_, (+ok, (_, ((+grants, +bounds), _))))), (+within, (_, +much))))) = side
  ((+fn, (+ho, (+fo, (+te, +rt)))), (+pg1, (+gr, (+ee, +le)))) = up
  (+so, +hpo) = ap
  (_, (_, (_, (+sees, +fl)))) = ro
  +st = Lm.Start(q)
  +o = Lm.Old(q)
  +full = Rs.Regs.full(r)
  +end = Sp.Regs.end(r)
  +sl = Nat.add(Rt.Layout.spare(y), Lm.Lim(q))
  +sh = {Wr.fit.le(new, st, hp, fn) : Sp.Le(st, hp)}
  +oa = {Wr.old.le(Rs.Regs.from(r), Rs.Regs.to(r), old, o, top, fo) : Sp.Le(o, top)}
  +oe = {K.le.trans(o, top, end1, oa, K.le.trans(top, end, end1, te, ee)) : Sp.Le(o, end1)}
  +used = Nat.sub(hp, st)
  +max = {most.eq(g, h, gr) : {G.Most(h) == G.Most(g) : Nat}}
  ((pg1, (Re.engine.later(g, h, gr, ok), (Mj.enough.later(g, h, k, gr, Ti.enough.much(g, k, much)), ((K.le.trans(st, hp, sl, sh, ho), K.le.trans(st, o, end1, so, oe)), (K.le.trans(Rt.Layout.spare(y), sl, end1, K.le.add(Rt.Layout.spare(y), Lm.Lim(q)), K.le.trans(sl, o, end1, bo, oe)),
      Re.bound.later(y, lq, g, h, full, gr, Cl.bound.of(y, lq, m, r, g, (grants, bounds)))))))),
    ((K.le.trans(4n, w, st, four, K.le.trans(w, Nat.add(Rl.Watch.back(), w), st, L.le.up(Rl.Watch.back(), w), base)), (fn, (Wr.old.aged(Rs.Regs.from(r), Rs.Regs.to(r), old, o, top, fo), hpo))),
      (before.end(used, Sp.Tree.count(Roots(x, xs, zs)), Count(x, xs, zs), top, end1, roots.count(x, xs, zs), le), ((Ga.rooted.later(y, lq, used, top, full, end, end1, rt, ee), within), (K.le.refl(full), (sees, (fl, (Unit{},
        (%Equal.sym(Nat, G.Most(h), G.Most(g), max) : Sm.Spots.far(C.Marked(ks, w), st, hp, o, _); marked.far(ks, w, st, hp, o, G.Most(g), so, base.marks(w, st, base), far.hi(ks, st, sl, hp, o, G.Most(g), ho, far)))))))))))

def known.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +side: Side(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws)) -> G.Known(y, q, lq, fs, Mr.Major.fun(y), us, C.Marked(ks, w), Roots(x, xs, zs), a):
  ((+fine, (_, ((+lnew, _), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+e6, (_, +ez))), (+al, ((+four, _), ((+ck, +hk), _)))), _)) = side
  +n = Sp.Tree.count(Roots(x, xs, zs))
  (fine, (lnew, ((few.le(lq, n, C.Kept.most(zs, x), few, (%Equal.sym(Nat, n, Count(x, xs, zs), roots.count(x, xs, zs)) : Sp.Le(_, C.Kept.most(zs, x)); count.kept(x, xs, zs, hn, hx))), (asked, ask)), (placed, (e6, ((al, ez), (ck, (four, (K.le.trans(4n, w, Nat.add(959n, w), four, L.le.up(959n, w)), hk)))))))))

def valid.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws)) -> Ke.Valid(Roots(x, xs, zs), ds):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  H.valid.app(xs, C.Keep(x, xs, zs), ds, Ro.all.lists(xs, m, new, old, ks, ws, seex), vx, take.valid(Lc.Keep(x, Sp.Tree.count(xs), Sp.Tree.count(zs)), zs, ds, vz))

# the state after Rt.reserve
def Regs.up(+q: R.Places, +hp: Nat, +top: Nat, +n: Nat, +r: Sp.Regs, +end1: Nat) -> Sp.Regs:
  Rv.Regs.kept(q, Rs.Pre{hp, top}, n, r, end1)

# the registers from 8 on after Rt.tidy: vs when there are words, and else vs or those before it
def Then(+ex: Lm.Aim, +was: Lm.Was, e: Rm.Got, +us: Words(), +vs: Words(), +hs: Words()) -> Data:
  match e:
    case Rm.Got.goes{_, +m, _, _, _}:
      Sp.And({hs == vs : Words()}, Lm.Stay(ex, Lm.Was.mem(was), m))
    case Rm.Got.full{+m, _, _}:
      Sp.And(Lm.Ways(ex, was, us, vs, hs, m), Lm.Stay(ex, Lm.Was.mem(was), m))

def then.refl(was: Lm.Was, e: Rm.Got, +us: Words()) -> Then(Lm.Nothing(), was, e, us, us, us):
  match was e:
    case _ Rm.Got.goes{_, _, _, _, _}:
      ({==}, Unit{})
    case Lm.Was{_, _, _} Rm.Got.full{_, _, _}:
      (Inl{({==}, {==})}, Unit{})

# as Td.Kept, for the places and the registers at the end
def Tidied(+y: Rt.Layout, +q2: R.Places, +lq: Sp.Lim, +max: Nat, +ds: List<&2, A.Blk>, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +m: Words(), +r: Nat, +res: Nt.Res) -> Data:
  Hp.Ex(Rm.Got, e => Hp.Ex(Words(), hs => Hp.Ex(Nt.Wd, f => Hp.Ex(Sp.Tree, ys => Sp.And({res == R.Res.wide(Rm.Got.res(e), hs) : Nt.Res}, Sp.And(Lm.Got.is(y, q2, lq, f, False{}, ks, Lm.Was{m, r, 0n}, g, ys, a, e), Sp.And(Ke.Flat.kept(f, max, ds, xs, ys), Then(ex, Lm.Was{m, r, 0n}, e, us, vs, hs))))))))

def tidied.kept(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +max: Nat, +ds: List<&2, A.Blk>, +ks: Spots(), +us: Words(), +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +m: Words(), +r: Nat, +res: Nt.Res, h: Td.Kept(y, q, lq, max, ds, ks, us, g, xs, a, m, r, res)) -> Tidied(y, q, lq, max, ds, ks, us, us, Lm.Nothing(), g, xs, a, m, r, res):
  (+e, (+f, (+ys, (run, (got, kept))))) = h
  (e, (us, (f, (ys, (run, (got, (kept, then.refl(Lm.Was{m, r, 0n}, e, us))))))))

def Tidied.up(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat) -> Data:
  +r1 = Regs.up(q, hp, top, Count(x, xs, zs), r, end1)
  +m2 = Filled(m, w, x, xs, zs, ws, top)
  Sp.And(Sp.And(Hp.Spots.same(Lm.Aim.ps(ex), m, m2), Lm.Off(ex, w, Rl.Watch.back())), Tidied(y, q2, lq, Hp.Eng.max(h), ds, C.Marked(ks, w), us, vs, ex, h, Roots(x, xs, zs), a, m2, top, Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(r1)), Lm.St(m2, r1, h, us), fs)))

def tidied.as(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +hp0: Nat, +lim0: Nat, +from: Nt.Wd, +to: Nt.Wd, +top0: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +fo: Sp.Regs.aged(from, to, old, Lm.Old(q), top),
  h1: Td.Tidied(4n+k, y, q, lq, ds, C.Marked(ks, w), fs, us, Roots(x, xs, zs), a, top, full, Filled(m, w, x, xs, zs, ws, top), G.Gather.regs(q, Sp.Wd.place(from), Sp.Wd.place(to), hp, Nat.add(Sp.Tree.count(Roots(x, xs, zs)), top), full, end1, next), h)) ->
  Tidied.up(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, lim0, from, to, top0, full, end, next}, g, new, old, ws, hp, top, h, end1):
  (+e1, (+e2, _)) = fo
  +n = Count(x, xs, zs)
  +m2 = Filled(m, w, x, xs, zs, ws, top)
  %Equal.sym(Nt.Wd, from, Nt.Wd.adr{Sp.Wd.place(from)}, e1) : Sp.And(Sp.And(Unit, Unit), Tidied(y, q, lq, Hp.Eng.max(h), ds, C.Marked(ks, w), us, us, Lm.Nothing(), h, Roots(x, xs, zs), a, m2, top, Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(top, n, a, full), Lm.St(m2, Sp.Regs{hp, Lm.Lim(q), _, to, Nat.add(n, top), full, end1, next}, h, us), fs)))
  %Equal.sym(Nt.Wd, to, Nt.Wd.adr{Sp.Wd.place(to)}, e2) : Sp.And(Sp.And(Unit, Unit), Tidied(y, q, lq, Hp.Eng.max(h), ds, C.Marked(ks, w), us, us, Lm.Nothing(), h, Roots(x, xs, zs), a, m2, top, Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(top, n, a, full), Lm.St(m2, Sp.Regs{hp, Lm.Lim(q), Nt.Wd.adr{Sp.Wd.place(from)}, _, Nat.add(n, top), full, end1, next}, h, us), fs)))
  %roots.count(x, xs, zs) : Sp.And(Sp.And(Unit, Unit), Tidied(y, q, lq, Hp.Eng.max(h), ds, C.Marked(ks, w), us, us, Lm.Nothing(), h, Roots(x, xs, zs), a, m2, top, Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(top, _, a, full), Lm.St(m2, Sp.Regs{hp, Lm.Lim(q), Nt.Wd.adr{Sp.Wd.place(from)}, Nt.Wd.adr{Sp.Wd.place(to)}, Nat.add(_, top), full, end1, next}, h, us), fs)))
  ((Unit{}, Unit{}), tidied.kept(y, q, lq, Hp.Eng.max(h), ds, C.Marked(ks, w), us, h, Roots(x, xs, zs), a, m2, top, Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(top, Sp.Tree.count(Roots(x, xs, zs)), a, full), Lm.St(m2, Sp.Regs{hp, Lm.Lim(q), Nt.Wd.adr{Sp.Wd.place(from)}, Nt.Wd.adr{Sp.Wd.place(to)}, Nat.add(Sp.Tree.count(Roots(x, xs, zs)), top), full, end1, next}, h, us), fs), h1))

def tidied.with(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +side: Side(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Given.up(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +sp1: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(h)), +so1: Sp.Le(1n+Rt.Layout.start(y), Lm.Old(q)), +before: G.Before(k, y, q, lq, Nt.Mem.get(m, Nt.Flat.at()), False{}, C.Marked(ks, w), Roots(x, xs, zs), top, Filled(m, w, x, xs, zs, ws, top), Rs.Regs.full(r), Sp.Wd.place(Rs.Regs.from(r)), Sp.Wd.place(Rs.Regs.to(r)), hp, Rs.Regs.full(r), end1, h, new, old),
  +much: Ti.Much(h, k), +vd: Ke.Valid(Roots(x, xs, zs), ds), +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, Hp.Eng.max(h)), +fo: Sp.Regs.aged(Rs.Regs.from(r), Rs.Regs.to(r), old, Lm.Old(q), top)) -> Tidied.up(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1):
  match r side up before fo:
    case Sp.Regs{+hp0, +lim0, +from, +to, +top0, +full, +end, +next} +gv _ +bf +fo0:
      tidied.as(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp, top, h, end1, hp0, lim0, from, to, top0, full, end, next, fo0, Td.tidy.lane(k, y, q, lq, Nt.Mem.get(m, Nt.Flat.at()), ds, C.Marked(ks, w), fs, us, Roots(x, xs, zs), a, known.of(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, lim0, from, to, top0, full, end, next}, g, new, old, ws, gv), top, Filled(m, w, x, xs, zs, ws, top), full, Sp.Wd.place(from), Sp.Wd.place(to), hp, full, end1, next, h, new, old,
        sp1, so1, bf, much, flat, vd))

def tidied.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +side: Side(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Given.up(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +ap: Apart.order(q, hp), +ro: Rooted.all(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top)) -> Tidied.up(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1):
  ((_, (_, (_, ((+hn, _), _)))), ((_, (_, ((_, (_, (_, +so1))), _))), ((_, (_, (_, (+sp, (_, (_, (_, +seex))))))), (_, ((+flat, (+vx, +vz)), +much))))) = side
  ((_, (_, (+fo, _))), (_, (+gr, _))) = up
  (_, (+pp, _)) = gr
  +before = {before.of(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, side, hp, top, h, end1, up, ap, ro, Sp.Wd.place(Rs.Regs.to(r))) : G.Before(k, y, q, lq, Nt.Mem.get(m, Nt.Flat.at()), False{}, C.Marked(ks, w), Roots(x, xs, zs), top, Filled(m, w, x, xs, zs, ws, top), Rs.Regs.full(r), Sp.Wd.place(Rs.Regs.from(r)), Sp.Wd.place(Rs.Regs.to(r)), hp, Rs.Regs.full(r), end1, h, new, old)}
  tidied.with(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, side, hp, top, h, end1, up, K.le.trans(Rt.Layout.pages(y), Hp.Eng.pages(g), Hp.Eng.pages(h), sp, pp), so1, before, Cl.much.later(g, h, k, gr, much), H.valid.app(xs, C.Keep(x, xs, zs), ds, Ro.all.lists(xs, m, new, old, ks, ws, seex), vx, take.valid(Lc.Keep(x, Sp.Tree.count(xs), Sp.Tree.count(zs)), zs, ds, vz)), (%Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), Re.max.later(g, h, gr)) : A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, _); flat), fo)
# Each number of steps
# --------------------

def Locals.of(+f: Nt.Fn, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ws: Words(), +vs: Words()) -> Words():
  Lc.Ls(ws, a, f, Lc.Locals(w, Sp.Tree.count(C.Keep(x, xs, zs)), vs))

def code.of(+n: Nat, +ws: Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Sel.Rt.collect(n)}) == Some{Lc.Collect.fun(n)} : Maybe<&2, Nt.Fun>}, +p: Nat) ->
  {Sp.Fn.run(p, Nt.Fn.rt{Sel.Rt.collect(n)}, Lc.Ls(ws, a, f, Nil{}), s, fs) == Nt.Ins.run(p, Lc.Code.all(n), Lc.Ls(ws, a, f, Nil{}), s, fs) : Nt.Res}:
  St.fun.code(Lc.Collect.fun(n), p, Lc.Ls(ws, a, f, Nil{}), s, fs, found,
    (%Equal.sym(Nat, Nv.Wds.length(Lc.Ls(ws, a, f, Nil{})), 2n+n, Lo.len.two(ws, n, Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}, len)) : {Nat.is_eq(2n+n, _) == True{} : Bool}; K.eq.refl(n) : {Nat.is_eq(2n+n, Nv.Wds.length(Lc.Ls(ws, a, f, Nil{}))) == True{} : Bool}))

# the base of the lane is in the memory
def base.end(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp: Nat, +top: Nat, +or: Order(q, hp, top), +te: Sp.Le(top, Sp.Regs.end(r)), +base: Sp.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q))) -> Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)):
  ((+sa, _), _) = or
  K.le.trans(Nat.add(Rl.Watch.back(), w), Lm.Start(q), Sp.Regs.end(r), base, K.le.trans(Lm.Start(q), top, Sp.Regs.end(r), sa, te))

def count.fits(+n: Nat, +w: Nat, +end: Nat, +small: Sp.Le(n, 64n), +be: Sp.Le(Nat.add(Rl.Watch.back(), w), end), +c: Ft.Cap(Sp.Pages.most(), end)) -> {Nt.Nat.fits(n) == True{} : Bool}:
  Ft.below(n, end, c, K.le.trans(n, 64n, end, small, K.le.trans(64n, Nat.add(Rl.Watch.back(), w), end, K.le.trans(64n, Rl.Watch.back(), Nat.add(Rl.Watch.back(), w), {==}, K.le.add(Rl.Watch.back(), w)), be)))

# Rt.reserve ends with v, and the code after it ends with res
def run.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +be: Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)), +v: Nt.Wd, +t: Nt.State, +run: {Rv.Reserve(2n+k, Count(x, xs, zs), Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{v, t} : Nt.Res}, +res: Nt.Res, +p: Nat,
  next: Lc.Ends(p, 4n+k, Lc.Code.saved(Sp.Tree.count(xs)), Locals.of(f, w, x, xs, zs, a, ws, [v]), t, fs, res)) -> St.Later(p, 4n+k, C.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), res):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  +n = Sp.Tree.count(xs)
  +c = Count(x, xs, zs)
  +end = Sp.Regs.end(r)
  +cap = En.cap.of(g, end, ok, pg)
  +len = {Ro.all.count(xs, m, new, old, ks, ws, seex) : {Nv.Wds.length(ws) == n : Nat}}
  +s = Lm.St(m, r, g, us)
  Lc.ends.eq(p, 4n+k, C.Collect(1n+p, n, ws, a, f, m, r, g, us, fs), Nt.Ins.run(1n+p, Lc.Code.all(n), Lc.Ls(ws, a, f, Nil{}), s, fs), res, code.of(n, ws, len, a, f, s, fs, found, 1n+p),
    Lc.ends.all(p, 4n+k, n, ws, len, a, f, w, Sp.Tree.count(zs), x, m, r, g, us, fs, end, pg, cap, be, K.le.trans(2n, 4n, w, {==}, four), e11, marks, x.le(x, hx), room.sub(n, x, hn, hx), Sp.Tree.count(C.Keep(x, xs, zs)), keep.count(x, xs, zs), count.fits(c, w, end, count.small(x, xs, zs, hn, hx), be, cap),
      v, t, res, Lc.later.up(p, 2n+k, 4n+k, Rv.Reserve(p, c, Told(m, w, x, xs, zs), r, g, us, fs), Nt.Res.ret{v, t}, L.le.up(2n, 2n+k), St.later(p, 2n+k, Nt.Fn.rt{Rt.Rt.reserve()}, [Nt.Wd.num{c}], Lm.St(Told(m, w, x, xs, zs), r, g, us), fs, v, t, run)), next))

def steps.for(+g: Hp.Eng, +k: Nat, +n: Nat, +end: Nat, +ok: En.Engine(g), +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +much: Ti.Much(g, k), +ne: Sp.Le(n, end)) -> Sp.Le(1n+n, 4n+k):
  K.le.trans(1n+n, 1n+k, 4n+k, W.enough.words(g, k, n, end, ok, pg, Ti.enough.much(g, k, much), ne), L.le.up(3n, 1n+k))

# both runs of Rt.copy, which is the same function on a lane
def copy.lane(+p: Nat, +k: Nat, +y: Rt.Layout, +q: R.Places, +us: Words(), +placed: R.Placed(us, q), +fs: List<&2, Nt.Fun>, +lnew: Sp.Funs.in(W.Funs(y), fs), +n: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +a: Nat, +b: Nat,
  run: {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.num{n}], Hp.State.of(m, r, g), Rt.Runtime.funs.of(y)) == Cp.Done(n, m, r, g, a, b) : Nt.Res}) ->
  St.Later(p, k, Sp.Fn.run(p, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.num{n}], Lm.St(m, r, g, us), fs), Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(Cp.Copied(n, m, a, b), r, g, us)}):
  +ws = {[Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.num{n}] : Words()}
  St.later(p, k, Nt.Fn.rt{Rt.Rt.copy()}, ws, Lm.St(m, r, g, us), fs, Nt.Wd.num{0n}, Lm.St(Cp.Copied(n, m, a, b), r, g, us), W.lane.ret(9n, k, ws, m, r, g, us, q, placed, y, Rt.Runtime.funs.of(y), fs, (Sw.funs.self(y), lnew), {==}, Cp.Done(n, m, r, g, a, b), run))

def copy.found(+y: Rt.Layout) -> {Nt.Fun.find(Rt.Runtime.funs.of(y), Nt.Fn.rt{Rt.Rt.copy()}) == Some{Rt.Fun.copy()} : Maybe<&2, Nt.Fun>}:
  Fu.copy(y, Rt.Runtime.funs.of(y), Sw.funs.self(y))

def sum.end(+j: Nat, +n: Nat, +t: Nat, +end: Nat, +h: Sp.Le(Nat.add(j, Nat.add(n, t)), end)) -> Sp.And(Sp.Le(j, end), Sp.Le(Nat.add(n, t), end)):
  (K.le.trans(j, Nat.add(j, Nat.add(n, t)), end, K.le.add(j, Nat.add(n, t)), h), K.le.trans(Nat.add(n, t), Nat.add(j, Nat.add(n, t)), end, L.le.up(j, Nat.add(n, t)), h))

# the frames lie before each address from the start of the lane on
def frames.below(+w: Nat, +j: Nat, +start: Nat, +b: Nat, +n: Nat, +js: Sp.Le(j, 64n), +base: Sp.Le(Nat.add(Rl.Watch.back(), w), start), +sb: Sp.Le(start, b)) -> Sp.Le(Nat.add(j, 1n+w), Nat.add(n, b)):
  K.le.trans(Nat.add(j, 1n+w), Nat.add(959n, w), Nat.add(n, b), Ro.watch.end(w, j, start, js, base), K.le.trans(Nat.add(959n, w), Nat.add(Rl.Watch.back(), w), Nat.add(n, b), L.le.up(1n, Nat.add(959n, w)), K.le.trans(Nat.add(Rl.Watch.back(), w), start, Nat.add(n, b), base, K.le.trans(start, b, Nat.add(n, b), sb, L.le.up(n, b)))))

# Rt.tidy ends with v2, and the code after it with res
def saved.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Order(q, hp, top), +v2: Nt.Wd, +t2: Nt.State,
  +run: {Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(Regs.up(q, hp, top, Count(x, xs, zs), r, end1))), Lm.St(Filled(m, w, x, xs, zs, ws, top), Regs.up(q, hp, top, Count(x, xs, zs), r, end1), h, us), fs) == Nt.Res.ret{v2, t2} : Nt.Res}, +res: Nt.Res, +p: Nat,
  next: Lc.Ends(p, 4n+k, Lc.Code.tidied(Sp.Tree.count(xs)), Locals.of(f, w, x, xs, zs, a, ws, [Nt.Wd.adr{top}, Nt.Wd.num{0n}, v2]), t2, fs, res)) ->
  Lc.Ends(p, 4n+k, Lc.Code.saved(Sp.Tree.count(xs)), Locals.of(f, w, x, xs, zs, a, ws, [Nt.Wd.adr{top}]), Lm.St(Told(m, w, x, xs, zs), Regs.up(q, hp, top, Count(x, xs, zs), r, end1), h, us), fs, res):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  (_, (+pg1, (+gr, (_, +le)))) = up
  ((+sa, _), _) = or
  +n = Sp.Tree.count(xs)
  +j = Sp.Tree.count(C.Keep(x, xs, zs))
  +r1 = Regs.up(q, hp, top, Count(x, xs, zs), r, end1)
  +m1 = Told(m, w, x, xs, zs)
  +mp = Nt.Mem.put(ws, m1, top)
  +ok1 = {Re.engine.later(g, h, gr, ok) : En.Engine(h)}
  +cap = {En.cap.of(h, end1, ok1, pg1) : Ft.Cap(Sp.Pages.most(), end1)}
  +all = {roots.end(Nat.sub(hp, Lm.Start(q)), j, n, top, end1, le) : Sp.Le(Nat.add(j, Nat.add(n, top)), end1)}
  +two = {sum.end(j, n, top, end1, all) : Sp.And(Sp.Le(j, end1), Sp.Le(Nat.add(n, top), end1))}
  +je = {L.fst(Sp.Le(j, end1), Sp.Le(Nat.add(n, top), end1), two) : Sp.Le(j, end1)}
  +nt = {L.snd(Sp.Le(j, end1), Sp.Le(Nat.add(n, top), end1), two) : Sp.Le(Nat.add(n, top), end1)}
  +wt = {K.le.trans(w, Nat.add(Rl.Watch.back(), w), top, L.le.up(Rl.Watch.back(), w), K.le.trans(Nat.add(Rl.Watch.back(), w), Lm.Start(q), top, base, sa)) : Sp.Le(w, top)}
  +tt = {K.le.trans(2n, w, top, K.le.trans(2n, 4n, w, {==}, four), wt) : Sp.Le(2n, top)}
  +cj = {K.le.trans(Count(x, xs, zs), Nat.add(Nat.sub(hp, Lm.Start(q)), Nat.add(Count(x, xs, zs), top)), end1, K.le.trans(Count(x, xs, zs), Nat.add(Count(x, xs, zs), top), Nat.add(Nat.sub(hp, Lm.Start(q)), Nat.add(Count(x, xs, zs), top)), K.le.add(Count(x, xs, zs), top), L.le.up(Nat.sub(hp, Lm.Start(q)), Nat.add(Count(x, xs, zs), top))), le) : Sp.Le(Count(x, xs, zs), end1)}
  Lc.ends.saved(p, 4n+k, n, ws, Ro.all.count(xs, m, new, old, ks, ws, seex), a, f, w, j, top, m1, r1, h, us, fs, end1, pg1, nt, tt, Ft.below(Nat.add(n, top), end1, cap, nt), Ft.below(Count(x, xs, zs), end1, cap, cj),
    copy.lane(p, 4n+k, y, q, us, placed, fs, lnew, j, mp, r1, h, 1n+w, Nat.add(n, top), Cp.copy.run(4n+k, j, mp, r1, h, Rt.Runtime.funs.of(y), copy.found(y), 1n+w, Nat.add(n, top), end1, pg1, cap, (frames.below(w, j, Lm.Start(q), top, n, small.keep(x, xs, zs, hn, hx), base, sa), all), K.le.trans(2n, top, Nat.add(n, top), tt, L.le.up(n, top)),
      steps.for(h, k, j, end1, ok1, pg1, Cl.much.later(g, h, k, gr, much), je))), v2, t2, res, St.later(p, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, n, j, a, Rs.Regs.full(r1)), Lm.St(Filled(m, w, x, xs, zs, ws, top), r1, h, us), fs, v2, t2, run), next)

# the frames go back, and the function f goes on
def back.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +top: Nat, +b: Nat, +m3: Words(), +rg: Sp.Regs, +h2: Hp.Eng, +ok2: En.Engine(h2), +pg2: {Sp.Regs.end(rg) == Nat.mul(Hp.Eng.pages(h2), Nt.Page.words()) : Nat}, +gr2: En.Grown(g, h2), +sb: Sp.Le(Lm.Old(q2), b), +all: Sp.Le(Nat.add(Sp.Tree.count(C.Keep(x, xs, zs)), Nat.add(Sp.Tree.count(xs), b)), Sp.Regs.end(rg)), +p: Nat) ->
  Lc.Ends(p, 4n+k, Lc.Code.tidied(Sp.Tree.count(xs)), Locals.of(f, w, x, xs, zs, a, ws, [Nt.Wd.adr{top}, Nt.Wd.num{0n}, Nt.Wd.adr{b}]), Lm.St(m3, rg, h2, vs), fs, Lc.Goes(p, Sp.Tree.count(xs), f, b, Lm.St(Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b), rg, h2, vs), Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b), fs)):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  +n = Sp.Tree.count(xs)
  +j = Sp.Tree.count(C.Keep(x, xs, zs))
  +end = Sp.Regs.end(rg)
  +cap = {En.cap.of(h2, end, ok2, pg2) : Ft.Cap(Sp.Pages.most(), end)}
  +two = {sum.end(j, n, b, end, all) : Sp.And(Sp.Le(j, end), Sp.Le(Nat.add(n, b), end))}
  +je = {L.fst(Sp.Le(j, end), Sp.Le(Nat.add(n, b), end), two) : Sp.Le(j, end)}
  +nb = {L.snd(Sp.Le(j, end), Sp.Le(Nat.add(n, b), end), two) : Sp.Le(Nat.add(n, b), end)}
  Lc.ends.back(p, 4n+k, n, ws, Ro.all.count(xs, m, new, old, ks, ws, seex), a, f, w, j, top, b, m3, rg, h2, vs, fs, end, pg2, nb, Ft.below(Nat.add(n, b), end, cap, nb), Ba.Mem(m3, w, n, j, b),
    copy.lane(p, 4n+k, y, q2, vs, placed2, fs, lnew, j, m3, rg, h2, Nat.add(n, b), 1n+w, Bk.back.run(4n+k, j, m3, rg, h2, Rt.Runtime.funs.of(y), copy.found(y), Nat.add(n, b), 1n+w, end, pg2, cap, (frames.below(w, j, Lm.Old(q2), b, n, small.keep(x, xs, zs, hn, hx), bo2, sb), all),
      K.le.trans(2n, w, 1n+w, K.le.trans(2n, 4n, w, {==}, four), L.le.up(1n, w)), steps.for(h2, k, j, end, ok2, pg2, Cl.much.later(g, h2, k, gr2, much), je))))

# LEMMA COLLECT
# -------------

# as C.End. hs: the registers from 8 on when there is no more memory
type Out is Data:
  Out.goes{m: Words(), r: Sp.Regs, g: Hp.Eng, cs: Spots(), vs: Words(), ys: Sp.Tree, fs: Sp.Tree}
  Out.full{m: Words(), r: Sp.Regs, g: Hp.Eng, hs: Words()}

def Out.res(e: Out, +vs: Words(), +p: Nat, +f: Nt.Fn, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  match e:
    case Out.goes{+m, +r, +g, _, +ws, _, _}:
      Sp.Wd.run(p, Nt.Wd.hdr{0n, f}, ws, Lm.St(m, r, g, vs), fs)
    case Out.full{+m, +r, +g, +hs}:
      Nt.Res.ret{Nt.Status.memory(), Lm.St(m, r, g, hs)}

# as C.End.is, for the places q2 and the registers vs at the end
def Out.is(+y: Rt.Layout, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +w: Nat, +x: Nat, +m0: Words(), +g0: Hp.Eng, +ws: Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, e: Out) -> Data:
  match e:
    case Out.goes{+m, +r, +g, +cs, +vs1, +ys, +fs}:
      Sp.And(Ba.Landed(y, q2, lq, ks, w, x, m0, g0, ws, xs, C.Keep(x, xs, zs), a, ds, m, r, g, cs, vs1, ys, fs), Lm.Stay(ex, m0, m))
    case Out.full{+m, _, +g, +hs}:
      Sp.And(Sp.And(En.Grown(g0, g), Sp.And({Hp.Lim.is_none(lq) == True{} : Bool}, Sp.And(En.Stopped(y, g0, g), Sh.Stays(ks, m0, m)))), Sp.And(Lm.Ways(ex, Lm.Was{m0, 0n, 0n}, us, vs, hs, m), Lm.Stay(ex, m0, m)))

# THE STATEMENT for both: the places may change
def Finished(+y: Rt.Layout, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +ws: Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>) -> Type:
  Sigma<&1, &1, Out, e => Sigma<&1, &1, Out.is(y, q2, lq, ks, us, vs, ex, w, x, m, g, ws, xs, zs, a, ds, e), u =>
    (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), C.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), Out.res(e, vs, p, f, fs)))>>

def Done(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +f: Nt.Fn) -> Type:
  Finished(y, q2, lq, ks, us, vs, ex, fs, w, x, m, r, g, ws, xs, zs, a, f, ds)

def from.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +ro: Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top)) ->
  Ba.From(y, q2, lq, ks, w, x, m, Filled(m, w, x, xs, zs, ws, top), top, g, h, ws, xs, C.Keep(x, xs, zs), new, old):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  (_, (_, (+gr, _))) = up
  (+same, (+mk, (+es, _))) = ro
  ((four, (bo2, small.keep(x, xs, zs, hn, hx))), ((ck, ak), (same, (mk, (es, ((seex, Ro.take.sees(Lc.Keep(x, Sp.Tree.count(xs), Sp.Tree.count(zs)), zs, m, new, old, ks, 1n+w, seez)), (sp, (gr, grants))))))))

def goes.end(+n: Nat, +j: Nat, +c: Nat, +b: Nat, +end: Nat, +e: {c == Nat.add(j, n) : Nat}, +h: Sp.Le(Nat.add(c, b), end)) -> Sp.Le(Nat.add(j, Nat.add(n, b)), end):
  +h2 = {(%e : Sp.Le(Nat.add(_, b), end); h) : Sp.Le(Nat.add(Nat.add(j, n), b), end)}
  L.lin([j, n, b, end], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}, [L.F{L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.V{3n}}], (h2, Unit{}), {==})

# the end with the words, once the state is one of the lane
def goes.pack(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +b: Nat, +m3: Words(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Spots(), lands: Ba.Lands(y, q2, lq, ks, w, x, m, g, ws, xs, C.Keep(x, xs, zs), a, ds, b, m3, rg, h2, cs), +sy: Lm.Stay(ex, m, Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b)),
  runs: @+p: Nat -> St.Later(p, 4n+k, C.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), Lc.Goes(p, Sp.Tree.count(xs), f, b, Lm.St(Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b), rg, h2, vs), Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b), fs))) -> Done(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  (+y1, (+y2, +fact)) = lands
  +m4 = Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b)
  (Out.goes{m4, rg, h2, cs, Hp.Mem.words(Sp.Tree.count(xs), m4, b), y1, y2}, ((fact, sy), +p => Cl.runs(p, 4n+k, Hp.Eng.max(g), C.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), Lc.Goes(p, Sp.Tree.count(xs), f, b, Lm.St(m4, rg, h2, vs), m4, fs), steps, runs(p))))

def full.pack(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +m3: Words(), +rg: Sp.Regs, +h2: Hp.Eng, +hs: Words(), +fact: Sp.And(En.Grown(g, h2), Sp.And({Hp.Lim.is_none(lq) == True{} : Bool}, Sp.And(En.Stopped(y, g, h2), Sh.Stays(ks, m, m3)))), +eh: Sp.And(Lm.Ways(ex, Lm.Was{m, 0n, 0n}, us, vs, hs, m3), Lm.Stay(ex, m, m3)),
  runs: @+p: Nat -> St.Later(p, 4n+k, C.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), Nt.Res.ret{Nt.Status.memory(), Lm.St(m3, rg, h2, hs)})) -> Done(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  (Out.full{m3, rg, h2, hs}, ((fact, eh), +p => Cl.runs(p, 4n+k, Hp.Eng.max(g), C.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), Nt.Res.ret{Nt.Status.memory(), Lm.St(m3, rg, h2, hs)}, steps, runs(p))))

def stay.of(ex: Lm.Aim, +m: Words(), +n: Words(), h: Hp.Spots.same(Lm.Aim.ps(ex), m, n)) -> Lm.Stay(ex, m, n):
  match ex h:
    case Lm.Aim{_, _, True{}} s:
      s
    case Lm.Aim{_, _, False{}} _:
      Unit{}

def stay.join(ex: Lm.Aim, +m: Words(), +m2: Words(), +n: Words(), h: Hp.Spots.same(Lm.Aim.ps(ex), m, m2), g: Lm.Stay(ex, m2, n)) -> Lm.Stay(ex, m, n):
  match ex h g:
    case Lm.Aim{_, +ps, True{}} s t:
      Kp.same.trans(ps, m, m2, n, s, t)
    case Lm.Aim{_, _, False{}} _ _:
      Unit{}

def same.third(+ps: Spots(), +cs: Spots(), +m: Words(), +n: Words(), h: H.Same(Nil{}, cs, ps, m, n)) -> Hp.Spots.same(ps, m, n):
  (_, (_, (s, _))) = h
  s

# words that stay up to m3 stay to the end: only the watched frames are written after that
def stay.back(ex: Lm.Aim, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +k: Nat, +r: Sp.Regs, given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +m2: Words(), +m3: Words(), +rg: Sp.Regs, +cs: Spots(), +tp: Lm.Topped(q2, rg, cs), +b: Nat,
  sf: Hp.Spots.same(Lm.Aim.ps(ex), m, m2), af: Lm.Off(ex, w, Rl.Watch.back()), s3: Lm.Stay(ex, m2, m3)) -> Lm.Stay(ex, m, Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b)):
  match ex given sf af s3:
    case Lm.Aim{_, _, False{}} _ _ _ _:
      Unit{}
    case Lm.Aim{_, +ps, True{}} Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+hn, Tuple{+hx, _}}, _}}}}, Tuple{Tuple{_, Tuple{_, Tuple{Tuple{+four, Tuple{_, Tuple{_, +bo2}}}, _}}}, _}} s1 +ap s2:
      +n = Sp.Tree.count(xs)
      +j = Sp.Tree.count(C.Keep(x, xs, zs))
      +m4 = Ba.Mem(m3, w, n, j, b)
      Kp.same.trans(ps, m, m3, m4, Kp.same.trans(ps, m, m2, m3, s1, s2), same.third(ps, cs, m3, m4, Ba.back.same(cs, ps, m3, w, n, j, b, Lm.Old(q2), Rm.Top(rg), Ba.topped.aged(q2, rg, cs, tp), four, bo2, small.keep(x, xs, zs, hn, hx), ap)))

def goes.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Order(q, hp, top), +ro: Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top), +be: Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)),
  +rs: {Rv.Reserve(2n+k, Count(x, xs, zs), Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(Told(m, w, x, xs, zs), Regs.up(q, hp, top, Count(x, xs, zs), r, end1), h, us)} : Nt.Res}, +fl: Nt.Wd, +ys: Sp.Tree, +kept: Ke.Flat.kept(fl, Hp.Eng.max(h), ds, Roots(x, xs, zs), ys), +gr: En.Grown(g, h), +li: H.Lists(xs),
  +b: Nat, +m3: Words(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Spots(), +run: {Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(Regs.up(q, hp, top, Count(x, xs, zs), r, end1))), Lm.St(Filled(m, w, x, xs, zs, ws, top), Regs.up(q, hp, top, Count(x, xs, zs), r, end1), h, us), fs) == Nt.Res.ret{Nt.Wd.adr{b}, Lm.St(m3, rg, h2, vs)} : Nt.Res},
  +got: Lm.Got.is(y, q2, lq, fl, False{}, C.Marked(ks, w), Lm.Was{Filled(m, w, x, xs, zs, ws, top), top, 0n}, h, ys, a, Rm.Got.goes{b, m3, rg, h2, cs}), +sf: Hp.Spots.same(Lm.Aim.ps(ex), m, Filled(m, w, x, xs, zs, ws, top)), +af: Lm.Off(ex, w, Rl.Watch.back()), +s3: Lm.Stay(ex, Filled(m, w, x, xs, zs, ws, top), m3)) -> Done(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  (_, ((+ob, _), (_, (+pg2, (+ok2, (+gr2, (_, (_, (_, (+low, (+topped2, (+te2, _)))))))))))) = got
  +le2 = K.le.trans(Nat.add(Sp.Tree.count(ys), b), Rm.Top(rg), Sp.Regs.end(rg), low, te2)
  +m2 = Filled(m, w, x, xs, zs, ws, top)
  +ec = {Equal.trans(Nat, Sp.Tree.count(ys), Sp.Tree.count(Roots(x, xs, zs)), Count(x, xs, zs), Cl.kept.count(fl, Hp.Eng.max(h), ds, Roots(x, xs, zs), ys, kept), roots.count(x, xs, zs)) : {Sp.Tree.count(ys) == Count(x, xs, zs) : Nat}}
  +all = {goes.end(Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), Sp.Tree.count(ys), b, Sp.Regs.end(rg), ec, le2) : Sp.Le(Nat.add(Sp.Tree.count(C.Keep(x, xs, zs)), Nat.add(Sp.Tree.count(xs), b)), Sp.Regs.end(rg))}
  +m4 = Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b)
  goes.pack(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f, steps, b, m3, rg, h2, cs, Ba.landed(y, q2, lq, ks, w, x, m, m2, top, g, h, ws, xs, C.Keep(x, xs, zs), new, old, from.of(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, h, end1, up, ro), a, ds, fl, ys, b, m3, rg, h2, cs, got, li, kept),
    stay.back(ex, y, q, q2, lq, ks, us, vs, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, k, r, given, m2, m3, rg, cs, topped2, b, sf, af, s3),
    +p => run.of(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, be, Nt.Wd.adr{top}, Lm.St(Told(m, w, x, xs, zs), Regs.up(q, hp, top, Count(x, xs, zs), r, end1), h, us), rs, Lc.Goes(p, Sp.Tree.count(xs), f, b, Lm.St(m4, rg, h2, vs), m4, fs), p,
      saved.of(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, hp, top, h, end1, up, or, Nt.Wd.adr{b}, Lm.St(m3, rg, h2, vs), run, Lc.Goes(p, Sp.Tree.count(xs), f, b, Lm.St(m4, rg, h2, vs), m4, fs), p, back.of(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, top, b, m3, rg, h2, ok2, pg2, Re.grown.join(g, h, h2, gr, gr2), ob, all, p))))

# the words that stay when Rt.tidy finds no more memory
def full.stays(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +top: Nat, +m3: Words(), ro: Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top),
  st: Sh.Stays(C.Marked(ks, w), Filled(m, w, x, xs, zs, ws, top), m3)) -> Sh.Stays(ks, m, m3):
  (same, _) = ro
  ((_, (_, s)), bot) = st
  +m2 = Filled(m, w, x, xs, zs, ws, top)
  Lm.stays.trans(ks, m, m2, m3, Ba.stays.of(new, old, ks, m, m2, same), (s, bot))

# and when Rt.reserve finds none: only the number of the watched frames is there
def told.full(+y: Rt.Layout, +lq: Sp.Lim, +ks: Spots(), +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +m: Words(), +g: Hp.Eng, +h: Hp.Eng, +four: Sp.Le(4n, w), +ak: Hp.Spots.apart(ks, w, Rl.Watch.back()), fact: Sp.And(En.Grown(g, h), Sp.And({Hp.Lim.is_none(lq) == True{} : Bool}, En.Stopped(y, g, h)))) ->
  Sp.And(En.Grown(g, h), Sp.And({Hp.Lim.is_none(lq) == True{} : Bool}, Sp.And(En.Stopped(y, g, h), Sh.Stays(ks, m, Told(m, w, x, xs, zs))))):
  (gr, (no, why)) = fact
  (gr, (no, (why, Ba.stays.of(Nil{}, Nil{}, ks, m, Told(m, w, x, xs, zs), Ro.same.put(m, Nil{}, Nil{}, ks, [Nt.Wd.num{Sp.Tree.count(C.Keep(x, xs, zs))}], w, four, Unit{}, Unit{}, Ro.apart.part(ks, w, Rl.Watch.back(), w, 1n, ak, K.le.refl(w), L.le.right(1n, Rl.Watch.back(), w, {==})))))))

def tidied.end(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Order(q, hp, top), +ro: Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top), +be: Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)),
  +rs: {Rv.Reserve(2n+k, Count(x, xs, zs), Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(Told(m, w, x, xs, zs), Regs.up(q, hp, top, Count(x, xs, zs), r, end1), h, us)} : Nt.Res}, +fl: Nt.Wd, +ys: Sp.Tree, +kept: Ke.Flat.kept(fl, Hp.Eng.max(h), ds, Roots(x, xs, zs), ys), +ok1: En.Engine(h), +gr: En.Grown(g, h), +li: H.Lists(xs), +len: {Nv.Wds.length(ws) == Sp.Tree.count(xs) : Nat},
  +hs: Words(), e: Rm.Got, +run: {Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(Regs.up(q, hp, top, Count(x, xs, zs), r, end1))), Lm.St(Filled(m, w, x, xs, zs, ws, top), Regs.up(q, hp, top, Count(x, xs, zs), r, end1), h, us), fs) == R.Res.wide(Rm.Got.res(e), hs) : Nt.Res},
  +got: Lm.Got.is(y, q2, lq, fl, False{}, C.Marked(ks, w), Lm.Was{Filled(m, w, x, xs, zs, ws, top), top, 0n}, h, ys, a, e), +af: Lm.Off(ex, w, Rl.Watch.back()), +th: Then(ex, Lm.Was{Filled(m, w, x, xs, zs, ws, top), top, 0n}, e, us, vs, hs), sf: Hp.Spots.same(Lm.Aim.ps(ex), m, Filled(m, w, x, xs, zs, ws, top))) -> Done(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  match e run got th sf:
    case Rm.Got.goes{+b, +m3, +rg, +h2, +cs} +run2 +fact Tuple{+eh, +s3} +sf0:
      goes.of(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, steps, hp, top, h, end1, up, or, ro, be, rs, fl, ys, kept, gr, li, b, m3, rg, h2, cs, (%eh : {Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(Regs.up(q, hp, top, Count(x, xs, zs), r, end1))), Lm.St(Filled(m, w, x, xs, zs, ws, top), Regs.up(q, hp, top, Count(x, xs, zs), r, end1), h, us), fs) == Nt.Res.ret{Nt.Wd.adr{b}, Lm.St(m3, rg, h2, _)} : Nt.Res}; run2), fact, sf0, af, s3)
    case Rm.Got.full{+m3, +rg, +h2} +run2 Tuple{gr2, Tuple{no, Tuple{why, st}}} Tuple{eh, s3} +sf0:
      +t = Lm.St(m3, rg, h2, hs)
      +gg = {gr2 : En.Grown(h, h2)}
      full.pack(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f, steps, m3, rg, h2, hs, (Re.grown.join(g, h, h2, gr, gg), (no, (Re.stopped.join(y, g, h, h2, gr, why), full.stays(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top, m3, ro, st)))), (Lm.ways.before(ex, m, Filled(m, w, x, xs, zs, ws, top), top, us, vs, hs, m3, sf0, eh), stay.join(ex, m, Filled(m, w, x, xs, zs, ws, top), m3, sf0, s3)), +p => run.of(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, be, Nt.Wd.adr{top}, Lm.St(Told(m, w, x, xs, zs), Regs.up(q, hp, top, Count(x, xs, zs), r, end1), h, us), rs, Nt.Res.ret{Nt.Status.memory(), t}, p,
        saved.of(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, hp, top, h, end1, up, or, Nt.Wd.none{}, t, run2, Nt.Res.ret{Nt.Status.memory(), t}, p, Lc.ends.none(p, 4n+k, Sp.Tree.count(xs), ws, len, a, f, w, Sp.Tree.count(C.Keep(x, xs, zs)), top, t, fs))))

def tidied.open(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Order(q, hp, top), +ro: Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top),
  +rs: {Rv.Reserve(2n+k, Count(x, xs, zs), Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(Told(m, w, x, xs, zs), Regs.up(q, hp, top, Count(x, xs, zs), r, end1), h, us)} : Nt.Res}, ti: Tidied.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1)) -> Done(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  ((_, (_, (_, (+te, _)))), (_, (+gr, _))) = up
  ((+sf, +af), (+e, (+hs, (+fl, (+ys, (+run, (+got, (+kept, +th)))))))) = ti
  tidied.end(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, steps, hp, top, h, end1, up, or, ro, base.end(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, or, te, base), rs, fl, ys, kept, Re.engine.later(g, h, gr, ok), gr, Ro.all.lists(xs, m, new, old, ks, ws, seex), Ro.all.count(xs, m, new, old, ks, ws, seex), hs, e, run, got, af, th, sf)

def reserved.goes(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1),
  +rs: {Rv.Reserve(2n+k, Count(x, xs, zs), Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(Told(m, w, x, xs, zs), Regs.up(q, hp, top, Count(x, xs, zs), r, end1), h, us)} : Nt.Res}, +or: Order(q, hp, top), ti: @+up1: Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1) -> @+ro1: Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top) -> Tidied.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1)) -> Done(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  +ro = {rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, h, placed.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, h, end1, up, or)) : Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top)}
  tidied.open(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, steps, hp, top, h, end1, up, or, ro, rs, ti(up)(ro))

# Rt.reserve finds no more memory
def reserved.full(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +be: Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)), +h: Hp.Eng, +rg: Sp.Regs,
  +rs: {Rv.Reserve(2n+k, Count(x, xs, zs), Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.none{}, Lm.St(Told(m, w, x, xs, zs), rg, h, us)} : Nt.Res}, +fact: Sp.And(En.Grown(g, h), Sp.And({Hp.Lim.is_none(lq) == True{} : Bool}, En.Stopped(y, g, h))), +tl: Hp.Spots.same(Lm.Aim.ps(ex), m, Told(m, w, x, xs, zs))) -> Done(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  +t = Lm.St(Told(m, w, x, xs, zs), rg, h, us)
  +len = {Ro.all.count(xs, m, new, old, ks, ws, seex) : {Nv.Wds.length(ws) == Sp.Tree.count(xs) : Nat}}
  full.pack(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f, steps, Told(m, w, x, xs, zs), rg, h, us, told.full(y, lq, ks, w, x, xs, zs, m, g, h, four, ak, fact), (Lm.ways.none(ex, m, us, vs, Told(m, w, x, xs, zs), tl), stay.of(ex, m, Told(m, w, x, xs, zs), tl)), +p => run.of(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, be, Nt.Wd.none{}, t, rs, Nt.Res.ret{Nt.Status.memory(), t}, p, Lc.ends.short(p, 4n+k, Sp.Tree.count(xs), ws, len, a, f, w, Sp.Tree.count(C.Keep(x, xs, zs)), t, fs)))

# where the roots go, and what Rt.tidy does with them
def Orders(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +new: Spots(), +old: Spots(), +r: Sp.Regs) -> Type:
  @+hp: Nat -> @+top: Nat -> @+pre: Rv.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), Rs.Pre{hp, top}) -> Order(q, hp, top)

def Tidies(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp: Nat, +top: Nat) -> Type:
  @+h: Hp.Eng -> @+end1: Nat -> @+up: Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1) -> @+ro: Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top) -> Tidied.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1)

def base.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +te: Sp.Le(top, Sp.Regs.end(r)), +or: Order(q, hp, top)) -> Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  base.end(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, or, te, base)

def pre.end(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +new: Spots(), +old: Spots(), +r: Sp.Regs, +hp: Nat, +top: Nat, pre: Rv.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), Rs.Pre{hp, top})) -> Sp.Le(top, Sp.Regs.end(r)):
  (_, (_, (_, (te, _)))) = pre
  te

def reserved.end(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), p: Rs.Pre, +pre: Rv.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p),
  kept: Rv.Kept(y, q, lq, p, Count(x, xs, zs), Told(m, w, x, xs, zs), r, g, us, Rv.Reserve(2n+k, Count(x, xs, zs), Told(m, w, x, xs, zs), r, g, us, fs)), ord: Order(q, Rs.Pre.hp(p), Rs.Pre.top(p)), ti: Tidies(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, Rs.Pre.hp(p), Rs.Pre.top(p)), +tl: Hp.Spots.same(Lm.Aim.ps(ex), m, Told(m, w, x, xs, zs))) -> Done(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  match p pre kept ord ti:
    case Rs.Pre{+hp, +top} +pr Inl{Tuple{+h, Tuple{+end1, Tuple{+run, Tuple{pg1, Tuple{gr, Tuple{ee, le}}}}}}} or0 ti0:
      reserved.goes(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, steps, hp, top, h, end1, (pr, (pg1, (gr, (ee, le)))), run, or0, ti0(h)(end1))
    case Rs.Pre{+hp, +top} +pr Inr{Tuple{+h, Tuple{+rg, Tuple{+run, +fact}}}} or0 _:
      reserved.full(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, steps, base.of(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, pre.end(y, q, lq, new, old, r, hp, top, pr), or0), h, rg, run, fact, tl)

def finished.with(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), p: Rs.Pre, +pre: Rv.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p),
  kept: Rv.Kept(y, q, lq, p, Count(x, xs, zs), Told(m, w, x, xs, zs), r, g, us, Rv.Reserve(2n+k, Count(x, xs, zs), Told(m, w, x, xs, zs), r, g, us, fs)), ord: Orders(y, q, lq, new, old, r), ti: @+hp: Nat -> @+top: Nat -> Tidies(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top), +tl: Hp.Spots.same(Lm.Aim.ps(ex), m, Told(m, w, x, xs, zs))) -> Done(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  match p pre kept:
    case Rs.Pre{+hp, +top} +pr +kp:
      reserved.end(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, steps, Rs.Pre{hp, top}, pr, kp, ord(hp)(top)(pr), ti(hp)(top), tl)

# LEMMA: with what Rt.reserve and Rt.tidy do, in a stop and outside of one
def finished(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +vs: Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), re: Rv.Reserved(y, q, lq, 2n+k, Count(x, xs, zs), Told(m, w, x, xs, zs), r, g, us, new, old, fs), ord: Orders(y, q, lq, new, old, r), ti: @+hp: Nat -> @+top: Nat -> Tidies(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top), +tl: Hp.Spots.same(Lm.Aim.ps(ex), m, Told(m, w, x, xs, zs))) -> Done(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  (+p, (+pre, kept)) = re
  finished.with(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, steps, p, pre, kept, ord, ti, tl)

# Outside of a stop
# -----------------

def start.old(+y: Rt.Layout, +q: R.Places, r: Sp.Regs, +new: Spots(), +old: Spots(), +bo: Rv.Before(y, q), h: C.Fits(y, q, r, new, old)) -> Sp.Le(Lm.Start(q), Lm.Old(q)):
  match r h:
    case Sp.Regs{+hp, _, _, _, _, _, _, _} Inl{Tuple{_, Tuple{+fn, Tuple{+ho, _}}}}:
      K.le.trans(Lm.Start(q), hp, Lm.Old(q), Wr.fit.le(new, Lm.Start(q), hp, fn), K.le.trans(hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), ho, bo))
    case Sp.Regs{_, _, _, _, _, _, _, _} Inr{Tuple{_, Tuple{+hs, _}}}:
      K.le.trans(Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), hs, bo)

def base.old(+y: Rt.Layout, +q: R.Places, +r: Sp.Regs, +new: Spots(), +old: Spots(), +b: Nat, +bo: Rv.Before(y, q), +base: Sp.Le(b, Lm.Start(q)), +h: C.Fits(y, q, r, new, old)) -> Sp.Le(b, Lm.Old(q)):
  K.le.trans(b, Lm.Start(q), Lm.Old(q), base, start.old(y, q, r, new, old, bo, h))

def place.before(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +w: Nat, +most: Nat, h: C.Place(y, q, lq, ks, us, w, most)) -> Rv.Before(y, q):
  (_, (_, ((_, (_, (bo, _))), _))) = h
  bo

def space.fits(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +w: Nat, +x: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +xs: Sp.Tree, +zs: Sp.Tree, h: C.Space(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs)) -> C.Fits(y, q, r, new, old):
  (fit, _) = h
  fit

def tidied.side(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +side: Side(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +bo: Rv.Before(y, q), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Given.up(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +ro: Rooted.all(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top)) -> Tidied.up(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1):
  (+pre, _) = up
  tidied.of(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, side, hp, top, h, end1, up, order.apart(y, q, lq, new, old, r, bo, hp, top, pre), ro)

def given.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), side: Side(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws)) -> Given(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws):
  (asks, (((+placed, (_, (e11, _))), (al, ((four, (+base, (+bo, +so1))), (cells, (ak, far))))), ((+fit, state), (_, (arrays, much))))) = side
  +bs = {base.old(y, q, r, new, old, Nat.add(Rl.Watch.back(), w), bo, base, fit) : Sp.Le(Nat.add(Rl.Watch.back(), w), Lm.Old(q))}
  (asks, (((placed, (placed, e11)), (al, ((four, (base, (bs, bs))), (cells, (ak, (Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), far)))))), (state, (arrays, much))))

def end.of(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +ws: Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +so: Sp.Le(Lm.Start(q), Lm.Old(q)), e: Out, ok: Out.is(y, q, lq, ks, us, us, Lm.Nothing(), w, x, m, g, ws, xs, zs, a, ds, e),
  runs: @+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), C.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), Out.res(e, us, p, f, fs))) -> C.Collected(y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  match e ok:
    case Out.goes{+m1, +r1, +g1, +cs, +vs1, +ys, +fs1} Tuple{Tuple{Tuple{Tuple{fit, topped}, state}, Tuple{_, rest}}, _}:
      (C.End.goes{m1, r1, g1, cs, vs1, ys, fs1}, (((Ba.fits.of(y, q, r1, cs, so, topped, fit), state), rest), runs))
    case Out.full{+m1, +r1, +g1, +hs} Tuple{fact, Tuple{Inl{Tuple{+eh, _}}, _}}:
      (C.End.full{m1, r1, g1}, (fact, (%eh : (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), C.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), Nt.Res.ret{Nt.Status.memory(), Lm.St(m1, r1, g1, _)})); runs)))
    case Out.full{+m1, +r1, +g1, +hs} Tuple{fact, Tuple{Inr{Tuple{+eh, _}}, _}}:
      (C.End.full{m1, r1, g1}, (fact, (%eh : (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), C.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), Nt.Res.ret{Nt.Status.memory(), Lm.St(m1, r1, g1, _)})); runs)))

def outside(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +ws: Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +so: Sp.Le(Lm.Start(q), Lm.Old(q)), h: Finished(y, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, m, r, g, ws, xs, zs, a, f, ds)) ->
  C.Collected(y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  match h:
    case Tuple{+e, Tuple{ok, runs}}:
      end.of(y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds, so, e, ok, runs)

def collect.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +side: Side(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +bo: Rv.Before(y, q), +fit: C.Fits(y, q, r, new, old), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g)))) -> C.Collected(y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  outside(y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds, start.old(y, q, r, new, old, bo, fit), finished(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given.of(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, side), f, steps, reserve.of(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, side),
    +hp => +top => +pre => order.of(y, q, lq, new, old, r, hp, top, pre, order.apart(y, q, lq, new, old, r, bo, hp, top, pre)),
    +hp => +top => +h => +end1 => +up => +ro => tidied.side(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, side, bo, hp, top, h, end1, up, ro), Unit{}))

# with k steps, a number that is large enough for the memory
def collect.with(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>) -> C.Collects(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, f, ds):
  +m => +r => +g => +new => +old => +ws => +asks => +place => +space => +within => +arrays => +much => +steps =>
    collect.of(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, (asks, (place, (space, (within, (arrays, much))))), place.before(y, q, lq, ks, us, w, G.Most(g), place), space.fits(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs, space), f, steps)

# LEMMA: a collection of a lane outside of a stop, with the words of its cells counted
def collect.lane(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(),
  +asks: C.Asks(y, lq, fs, Sp.Tree.count(xs), x, a, zs), +place: C.Place(y, q, lq, ks, us, w, G.Most(g)), +space: C.Space(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs), +within: Lm.Within(lq, Nat.add(Mk.Size(new), Mk.Size(old))), +arrays: C.Arrays(m, g, xs, zs, ds)) -> C.Collected(y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  collect.with(Cl.Steps.of(g), y, q, lq, ks, us, fs, w, x, xs, zs, a, f, ds, m, r, g, new, old, ws, asks, place, space, within, arrays, Cl.much.of(g), Cl.steps.of(g))
