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

# The premises in one
# -------------------

def Given(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words()) -> Data:
  Sp.And(C.Asks(y, lq, fs, Sp.Tree.count(xs), x, a), Sp.And(C.Place(y, q, lq, ks, us, w, G.Most(g)), Sp.And(C.Space(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs), Sp.And(Lm.Within(lq, Nat.add(Mk.Size(new), Mk.Size(old))), Sp.And(C.Arrays(m, g, xs, zs, ds), Ti.Much(g, k))))))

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

def reserve.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +given: Given(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws)) -> Rv.Reserved(y, q, lq, 2n+k, Count(x, xs, zs), Told(m, w, x, xs, zs), r, g, us, new, old, fs):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+e6, +e11)), (+al, ((+four, (+base, (+bo, +so1))), ((+ck, +hk), (+ak, +far))))),
    ((+fit, (+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex))))))), (+within, ((+flat, (+vx, +vz)), +much))))) = given
  +n = Count(x, xs, zs)
  +m1 = Told(m, w, x, xs, zs)
  Rv.reserved(k, y, fine, q, lq, al, us, placed, Rt.Runtime.funs.of(y), fs, (Sw.funs.self(y), lnew), n, few.le(lq, n, Nat.sub(64n, x), few, count.le(x, xs, zs, hn, hx)), m1, r, g, new, old, pg, ok, Ti.enough.much(g, k, much), Cl.bound.of(y, lq, m, r, g, (grants, bounds)), bo,
    pre.fits(1n+k, y, fine, q, lq, al, us, placed, fs, Rv.found.reserve(y, fs, lnew, wide), n, m1, r, g, new, old, fit, bounds))

# The numbers and the cells
# -------------------------

# what Rt.reserve gives: the nursery goes to hp, and the roots go to top; the engine is h, whose memory ends at end1
def Given.up(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat) -> Data:
  Sp.And(Rv.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), Rs.Pre{hp, top}), Sp.And({end1 == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, Sp.And(En.Grown(g, h), Sp.And(Sp.Le(Sp.Regs.end(r), end1), Sp.Le(Rv.Arg(Lm.Start(q), hp, Count(x, xs, zs), top), end1)))))

def roots.end(+u: Nat, +j: Nat, +n: Nat, +t: Nat, +end: Nat, +h: Sp.Le(Nat.add(u, Nat.add(Nat.add(j, n), t)), end)) -> Sp.Le(Nat.add(j, Nat.add(n, t)), end):
  L.lin([u, j, n, t, end], L.P{L.V{1n}, L.P{L.V{2n}, L.V{3n}}}, L.V{4n}, [L.F{L.P{L.V{0n}, L.P{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}}, L.V{4n}}], (h, Unit{}), {==})

# the start of the lane, the end of its nursery, its old space and the roots, in this order
def Order(+q: R.Places, +hp: Nat, +top: Nat) -> Data:
  Sp.And(Sp.Le(Lm.Start(q), Lm.Old(q)), Sp.And(Sp.Le(hp, Lm.Old(q)), Sp.Le(Lm.Old(q), top)))

def order.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +given: Given(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Given.up(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1)) -> Order(q, hp, top):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+e6, +e11)), (+al, ((+four, (+base, (+bo, +so1))), ((+ck, +hk), (+ak, +far))))),
    ((+fit, (+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex))))))), (+within, ((+flat, (+vx, +vz)), +much))))) = given
  ((+fn, (+ho, (+fo, (+te, +rt)))), _) = up
  +hpo = K.le.trans(hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), ho, bo)
  (K.le.trans(Lm.Start(q), hp, Lm.Old(q), Wr.fit.le(new, Lm.Start(q), hp, fn), hpo), (hpo, Wr.old.le(Rs.Regs.from(r), Rs.Regs.to(r), old, Lm.Old(q), top, fo)))

def most.eq(+g: Hp.Eng, +h: Hp.Eng, +gr: En.Grown(g, h)) -> {G.Most(h) == G.Most(g) : Nat}:
  Equal.cong(Nat, Nat, n => Nat.mul(n, Nt.Page.words()), Hp.Eng.max(h), Hp.Eng.max(g), Re.max.later(g, h, gr))

def small.keep(+x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +hn: Sp.Le(Sp.Tree.count(xs), Nu.n40()), +hx: Sp.Le(x, 24n)) -> Sp.Le(Sp.Tree.count(C.Keep(x, xs, zs)), 64n):
  K.le.trans(Sp.Tree.count(C.Keep(x, xs, zs)), Count(x, xs, zs), 64n, K.le.add(Sp.Tree.count(C.Keep(x, xs, zs)), Sp.Tree.count(xs)), count.small(x, xs, zs, hn, hx))

def Placed.all(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp: Nat, +top: Nat, +h: Hp.Eng) -> Data:
  Sp.And(Ro.Nums(w, Lm.Start(q), hp, Lm.Old(q), top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), G.Most(h)), Ro.Cells(new, old, ks, w, Lm.Start(q), hp, Lm.Old(q), top, Sp.Wd.place(Rs.Regs.from(r)), G.Most(h)))

def placed.all(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +given: Given(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Given.up(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Order(q, hp, top)) -> Placed.all(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+e6, +e11)), (+al, ((+four, (+base, (+bo, +so1))), ((+ck, +hk), (+ak, +far))))),
    ((+fit, (+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex))))))), (+within, ((+flat, (+vx, +vz)), +much))))) = given
  ((+fn, (+ho, (+fo, (+te, +rt)))), (+pg1, (+gr, (+ee, +le)))) = up
  (+so, (+hpo, +oa)) = or
  ((four, (base, (so, (hpo, (oa, (small.keep(x, xs, zs, hn, hx), K.le.trans(Nat.add(Sp.Tree.count(C.Keep(x, xs, zs)), Nat.add(Sp.Tree.count(xs), top)), end1, G.Most(h), roots.end(Nat.sub(hp, Lm.Start(q)), Sp.Tree.count(C.Keep(x, xs, zs)), Sp.Tree.count(xs), top, end1, le), Rm.end.most(h, end1, Re.engine.later(g, h, gr, ok), pg1)))))))),
    (fn, (Wr.old.aged(Rs.Regs.from(r), Rs.Regs.to(r), old, Lm.Old(q), top, fo), (ak, (Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), (%Equal.sym(Nat, G.Most(h), G.Most(g), most.eq(g, h, gr)) : Sm.Spots.far(ks, Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), _); far))))))

# The memory with the roots
# -------------------------

def Filled(+m: Words(), +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +ws: Words(), +top: Nat) -> Words():
  Ro.Mem(ws, Sp.Tree.count(xs), m, w, Sp.Tree.count(C.Keep(x, xs, zs)), top)

def Rooted.all(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +top: Nat) -> Data:
  +m2 = Filled(m, w, x, xs, zs, ws, top)
  Sp.And(H.Same(new, old, ks, m, m2), Sp.And(Lc.Marks(m2, w, Sp.Tree.count(C.Keep(x, xs, zs)), x), Sp.And(Sp.And({Hp.Mem.words(Sp.Tree.count(xs), m2, top) == ws : Words()}, {Hp.Mem.words(Sp.Tree.count(C.Keep(x, xs, zs)), m2, Nat.add(Sp.Tree.count(xs), top)) == Hp.Mem.words(Sp.Tree.count(C.Keep(x, xs, zs)), m, 1n+w) : Words()}),
    Sp.And(Sh.Sees.list(Roots(x, xs, zs), m2, new, old, C.Marked(ks, w), top), {Nt.Mem.get(m2, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}))))

def filled.flat(+m: Words(), +w: Nat, +ws: Words(), +n: Nat, +j: Nat, +at: Nat, +ha: Sp.Le(2n, at), +hw: Sp.Le(2n, w)) -> {Nt.Mem.get(Ro.Mem(ws, n, m, w, j, at), Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}:
  +m1 = Nt.Wds.set(m, w, Nt.Wd.num{j})
  +mp = Nt.Mem.put(ws, m1, at)
  Equal.trans(Nt.Wd, Nt.Mem.get(Ro.Mem(ws, n, m, w, j, at), 1n), Nt.Mem.get(mp, 1n), Nt.Mem.get(m, 1n), M.get.low(Hp.Mem.words(j, mp, 1n+w), mp, Nat.add(n, at), 1n, K.le.trans(2n, at, Nat.add(n, at), ha, L.le.up(n, at))),
    Equal.trans(Nt.Wd, Nt.Mem.get(mp, 1n), Nt.Mem.get(m1, 1n), Nt.Mem.get(m, 1n), M.get.low(ws, m1, at, 1n, ha), M.get.other(m, w, 1n, Nt.Wd.num{j}, M.ne.gt(w, 1n, hw))))

def rooted.all(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +given: Given(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +h: Hp.Eng, +all: Placed.all(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h)) -> Rooted.all(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+e6, +e11)), (+al, ((+four, (+base, (+bo, +so1))), ((+ck, +hk), (+ak, +far))))),
    ((+fit, (+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex))))))), (+within, ((+flat, (+vx, +vz)), +much))))) = given
  (+nums, +cells) = all
  (_, (_, (+so, (_, (+oa, (+js, _)))))) = nums
  +n = Sp.Tree.count(xs)
  +j = Sp.Tree.count(C.Keep(x, xs, zs))
  +len = {Ro.all.count(xs, m, new, old, ks, ws, seex) : {Nv.Wds.length(ws) == n : Nat}}
  +m2 = Filled(m, w, x, xs, zs, ws, top)
  +sa = {K.le.trans(Lm.Start(q), Lm.Old(q), top, so, oa) : Sp.Le(Lm.Start(q), top)}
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

def before.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +given: Given(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Given.up(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Order(q, hp, top), +ro: Rooted.all(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top), +c: Nat) ->
  G.Before(k, y, q, lq, Nt.Mem.get(m, Nt.Flat.at()), False{}, C.Marked(ks, w), Roots(x, xs, zs), top, Filled(m, w, x, xs, zs, ws, top), Rs.Regs.full(r), Sp.Wd.place(Rs.Regs.from(r)), c, hp, Rs.Regs.full(r), end1, h, new, old):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+e6, +e11)), (+al, ((+four, (+base, (+bo, +so1))), ((+ck, +hk), (+ak, +far))))),
    ((+fit, (+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex))))))), (+within, ((+flat, (+vx, +vz)), +much))))) = given
  ((+fn, (+ho, (+fo, (+te, +rt)))), (+pg1, (+gr, (+ee, +le)))) = up
  (+so, (+hpo, +oa)) = or
  (_, (_, (_, (+sees, +fl)))) = ro
  +st = Lm.Start(q)
  +o = Lm.Old(q)
  +full = Rs.Regs.full(r)
  +end = Sp.Regs.end(r)
  +sl = Nat.add(Rt.Layout.spare(y), Lm.Lim(q))
  +sh = {Wr.fit.le(new, st, hp, fn) : Sp.Le(st, hp)}
  +oe = {K.le.trans(o, top, end1, oa, K.le.trans(top, end, end1, te, ee)) : Sp.Le(o, end1)}
  +used = Nat.sub(hp, st)
  +max = {most.eq(g, h, gr) : {G.Most(h) == G.Most(g) : Nat}}
  ((pg1, (Re.engine.later(g, h, gr, ok), (Mj.enough.later(g, h, k, gr, Ti.enough.much(g, k, much)), ((K.le.trans(st, hp, sl, sh, ho), K.le.trans(st, o, end1, so, oe)), (K.le.trans(Rt.Layout.spare(y), sl, end1, K.le.add(Rt.Layout.spare(y), Lm.Lim(q)), K.le.trans(sl, o, end1, bo, oe)),
      Re.bound.later(y, lq, g, h, full, gr, Cl.bound.of(y, lq, m, r, g, (grants, bounds)))))))),
    ((K.le.trans(4n, w, st, four, K.le.trans(w, Nat.add(Rl.Watch.back(), w), st, L.le.up(Rl.Watch.back(), w), base)), (fn, (Wr.old.aged(Rs.Regs.from(r), Rs.Regs.to(r), old, o, top, fo), hpo))),
      (before.end(used, Sp.Tree.count(Roots(x, xs, zs)), Count(x, xs, zs), top, end1, roots.count(x, xs, zs), le), ((Ga.rooted.later(y, lq, used, top, full, end, end1, rt, ee), within), (K.le.refl(full), (sees, (fl, (Unit{},
        (%Equal.sym(Nat, G.Most(h), G.Most(g), max) : Sm.Spots.far(C.Marked(ks, w), st, hp, o, _); marked.far(ks, w, st, hp, o, G.Most(g), so, base.marks(w, st, base), far.hi(ks, st, sl, hp, o, G.Most(g), ho, far)))))))))))

def known.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +given: Given(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws)) -> G.Known(y, q, lq, fs, Mr.Major.fun(y), us, C.Marked(ks, w), Roots(x, xs, zs), a):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+e6, +e11)), (+al, ((+four, (+base, (+bo, +so1))), ((+ck, +hk), (+ak, +far))))),
    ((+fit, (+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex))))))), (+within, ((+flat, (+vx, +vz)), +much))))) = given
  +n = Sp.Tree.count(Roots(x, xs, zs))
  (fine, (lnew, ((few.le(lq, n, Nat.sub(64n, x), few, (%Equal.sym(Nat, n, Count(x, xs, zs), roots.count(x, xs, zs)) : Sp.Le(_, Nat.sub(64n, x)); count.le(x, xs, zs, hn, hx))), (asked, ask)), (placed, (e6, (al, (ck, (four, (K.le.trans(4n, w, Nat.add(959n, w), four, L.le.up(959n, w)), hk)))))))))

def valid.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +given: Given(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws)) -> Ke.Valid(Roots(x, xs, zs), ds):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+e6, +e11)), (+al, ((+four, (+base, (+bo, +so1))), ((+ck, +hk), (+ak, +far))))),
    ((+fit, (+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex))))))), (+within, ((+flat, (+vx, +vz)), +much))))) = given
  H.valid.app(xs, C.Keep(x, xs, zs), ds, Ro.all.lists(xs, m, new, old, ks, ws, seex), vx, take.valid(Lc.Keep(x, Sp.Tree.count(xs), Sp.Tree.count(zs)), zs, ds, vz))

# the state after Rt.reserve
def Regs.up(+q: R.Places, +hp: Nat, +top: Nat, +n: Nat, +r: Sp.Regs, +end1: Nat) -> Sp.Regs:
  Rv.Regs.kept(q, Rs.Pre{hp, top}, n, r, end1)

def Tidied.up(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat) -> Data:
  +r1 = Regs.up(q, hp, top, Count(x, xs, zs), r, end1)
  +m2 = Filled(m, w, x, xs, zs, ws, top)
  Td.Kept(y, q, lq, Hp.Eng.max(h), ds, C.Marked(ks, w), us, h, Roots(x, xs, zs), a, m2, top, Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(r1)), Lm.St(m2, r1, h, us), fs))

def tidied.as(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +hp0: Nat, +lim0: Nat, +from: Nt.Wd, +to: Nt.Wd, +top0: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +fo: Sp.Regs.aged(from, to, old, Lm.Old(q), top),
  h1: Td.Tidied(4n+k, y, q, lq, ds, C.Marked(ks, w), fs, us, Roots(x, xs, zs), a, top, full, Filled(m, w, x, xs, zs, ws, top), G.Gather.regs(q, Sp.Wd.place(from), Sp.Wd.place(to), hp, Nat.add(Sp.Tree.count(Roots(x, xs, zs)), top), full, end1, next), h)) ->
  Tidied.up(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, lim0, from, to, top0, full, end, next}, g, new, old, ws, hp, top, h, end1):
  (+e1, (+e2, _)) = fo
  +n = Count(x, xs, zs)
  +m2 = Filled(m, w, x, xs, zs, ws, top)
  %Equal.sym(Nt.Wd, from, Nt.Wd.adr{Sp.Wd.place(from)}, e1) : Td.Kept(y, q, lq, Hp.Eng.max(h), ds, C.Marked(ks, w), us, h, Roots(x, xs, zs), a, m2, top, Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(top, n, a, full), Lm.St(m2, Sp.Regs{hp, Lm.Lim(q), _, to, Nat.add(n, top), full, end1, next}, h, us), fs))
  %Equal.sym(Nt.Wd, to, Nt.Wd.adr{Sp.Wd.place(to)}, e2) : Td.Kept(y, q, lq, Hp.Eng.max(h), ds, C.Marked(ks, w), us, h, Roots(x, xs, zs), a, m2, top, Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(top, n, a, full), Lm.St(m2, Sp.Regs{hp, Lm.Lim(q), Nt.Wd.adr{Sp.Wd.place(from)}, _, Nat.add(n, top), full, end1, next}, h, us), fs))
  %roots.count(x, xs, zs) : Td.Kept(y, q, lq, Hp.Eng.max(h), ds, C.Marked(ks, w), us, h, Roots(x, xs, zs), a, m2, top, Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(top, _, a, full), Lm.St(m2, Sp.Regs{hp, Lm.Lim(q), Nt.Wd.adr{Sp.Wd.place(from)}, Nt.Wd.adr{Sp.Wd.place(to)}, Nat.add(_, top), full, end1, next}, h, us), fs))
  h1

def tidied.with(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +given: Given(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Given.up(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +sp1: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(h)), +so1: Sp.Le(1n+Rt.Layout.start(y), Lm.Old(q)), +before: G.Before(k, y, q, lq, Nt.Mem.get(m, Nt.Flat.at()), False{}, C.Marked(ks, w), Roots(x, xs, zs), top, Filled(m, w, x, xs, zs, ws, top), Rs.Regs.full(r), Sp.Wd.place(Rs.Regs.from(r)), Sp.Wd.place(Rs.Regs.to(r)), hp, Rs.Regs.full(r), end1, h, new, old),
  +much: Ti.Much(h, k), +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, Hp.Eng.max(h)), +fo: Sp.Regs.aged(Rs.Regs.from(r), Rs.Regs.to(r), old, Lm.Old(q), top)) -> Tidied.up(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1):
  match r given up before fo:
    case Sp.Regs{+hp0, +lim0, +from, +to, +top0, +full, +end, +next} +gv _ +bf +fo0:
      tidied.as(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp, top, h, end1, hp0, lim0, from, to, top0, full, end, next, fo0, Td.tidy.lane(k, y, q, lq, Nt.Mem.get(m, Nt.Flat.at()), ds, C.Marked(ks, w), fs, us, Roots(x, xs, zs), a, known.of(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, lim0, from, to, top0, full, end, next}, g, new, old, ws, gv), top, Filled(m, w, x, xs, zs, ws, top), full, Sp.Wd.place(from), Sp.Wd.place(to), hp, full, end1, next, h, new, old,
        sp1, so1, bf, much, flat, valid.of(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, lim0, from, to, top0, full, end, next}, g, new, old, ws, gv)))

def tidied.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +given: Given(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Given.up(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Order(q, hp, top), +ro: Rooted.all(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top)) -> Tidied.up(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+e6, +e11)), (+al, ((+four, (+base, (+bo, +so1))), ((+ck, +hk), (+ak, +far))))),
    ((+fit, (+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex))))))), (+within, ((+flat, (+vx, +vz)), +much))))) = given
  ((_, (_, (+fo, _))), (_, (+gr, _))) = up
  (_, (+pp, _)) = gr
  +before = {before.of(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, h, end1, up, or, ro, Sp.Wd.place(Rs.Regs.to(r))) : G.Before(k, y, q, lq, Nt.Mem.get(m, Nt.Flat.at()), False{}, C.Marked(ks, w), Roots(x, xs, zs), top, Filled(m, w, x, xs, zs, ws, top), Rs.Regs.full(r), Sp.Wd.place(Rs.Regs.from(r)), Sp.Wd.place(Rs.Regs.to(r)), hp, Rs.Regs.full(r), end1, h, new, old)}
  tidied.with(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, h, end1, up, K.le.trans(Rt.Layout.pages(y), Hp.Eng.pages(g), Hp.Eng.pages(h), sp, pp), so1, before, Cl.much.later(g, h, k, gr, much), (%Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), Re.max.later(g, h, gr)) : A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, _); flat), fo)
