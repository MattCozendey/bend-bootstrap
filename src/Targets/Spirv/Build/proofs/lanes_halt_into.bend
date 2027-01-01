# The way into a stop: the places
# ===============================
#
# The first lane stops the others at a call. Its nursery stays; the old space of the stop starts at o, where the checkpoint ends, or where the memory of one lane starts. Here: when the shown cells
# lie on one side of o, and the cells and the gaps behind o are apart, the places are those of a stop (Halted.places of lanes_now.bend), and the words of the call and the watched frames hold what
# they held.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_stopped.bend as Sd
import ./lanes_state.bend as S
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_halt_cells.bend as Hc
import ./lanes_halt_moves.bend as Hm

def Spots() -> Data:
  List<&2, Gc.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

# The shown cells on the two sides of o
# -------------------------------------

def Low(ks: Spots(), +o: Nat) -> Spots():
  match ks:
    case Nil{}:
      Nil{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      Bool.pick(Spots(), Nat.is_le(o, a), Low(rest, o), Con{Gc.Spot{a, n}, Low(rest, o)})

def High(ks: Spots(), +o: Nat) -> Spots():
  match ks:
    case Nil{}:
      Nil{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      Bool.pick(Spots(), Nat.is_le(o, a), Con{Gc.Spot{a, n}, High(rest, o)}, High(rest, o))

# each shown cell is in the memory behind lo, and on one side of o
def Sides(ks: Spots(), +lo: Nat, +o: Nat) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(Gc.And(Gc.Le(1n, n), Gc.And(Gc.Le(lo, a), Gc.Alt(Gc.Le(Nat.add(n, a), o), Gc.Le(o, a)))), Sides(rest, lo, o))

# what Low has: cells from lo to o
def low.pick(c: Bool, +a: Nat, n: Nat, +ls: Spots(), +lo: Nat, +o: Nat, one: Gc.Le(1n, n), +la: Gc.Le(lo, a), s: Hc.Side(c, a, o), t: Gc.Alt(Gc.Le(Nat.add(n, a), o), Gc.Le(o, a)), +ih: Gc.And(Sh.Cells(ls), Ap.Within(ls, lo, o))) ->
  Gc.And(Sh.Cells(Bool.pick(Spots(), c, ls, Con{Gc.Spot{a, n}, ls})), Ap.Within(Bool.pick(Spots(), c, ls, Con{Gc.Spot{a, n}, ls}), lo, o)):
  match c n one s t ih:
    case True{} _ _ _ _ ih0:
      ih0
    case False{} 0n e _ _ _:
      K.ff(Gc.And(Sh.Cells(Con{Gc.Spot{a, 0n}, ls}), Ap.Within(Con{Gc.Spot{a, 0n}, ls}, lo, o)), e)
    case False{} 1n+(+k) _ _ Inl{e} Tuple{cs, ws}:
      (cs, ((la, e), ws))
    case False{} 1n+(+k) _ +s0 Inr{+e} _:
      K.ff(Gc.And(Sh.Cells(Con{Gc.Spot{a, 1n+k}, ls}), Ap.Within(Con{Gc.Spot{a, 1n+k}, ls}, lo, o)), L.le.cycle(a, o, s0, e))

def low.of(ks: Spots(), +lo: Nat, +o: Nat, h: Sides(ks, lo, o)) -> Gc.And(Sh.Cells(Low(ks, o)), Ap.Within(Low(ks, o), lo, o)):
  match ks h:
    case Nil{} _:
      (Unit{}, Unit{})
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{Tuple{one, Tuple{la, t}}, hr}:
      low.pick(Nat.is_le(o, a), a, n, Low(rest, o), lo, o, one, la, Hc.side(o, a), t, low.of(rest, lo, o, hr))

# Each cell is there
# ------------------

def sub.covers(ps: Spots(), +qs: Spots(), s: Sh.Sub(ps, qs)) -> Hm.Covers(ps, qs):
  match ps s:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, 0n}, +rest} Tuple{_, r}:
      sub.covers(rest, qs, r)
    case Con{Gc.Spot{_, 1n+_}, +rest} Tuple{g, r}:
      (g, sub.covers(rest, qs, r))

def covers.sort(ps: Spots(), +qs: Spots(), c: Hm.Covers(ps, qs)) -> Hm.Covers(ps, Hc.Sort(qs)):
  match ps c:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, 0n}, +rest} r:
      covers.sort(rest, qs, r)
    case Con{Gc.Spot{+a, 1n+(+k)}, +rest} Tuple{g, r}:
      (Hc.sort.has(qs, a, 1n+k, Hc.zero(k), g), covers.sort(rest, qs, r))

def split.pick(c: Bool, +a: Nat, n: Nat, +ls: Spots(), +hs: Spots(), +rest: Spots(), +olds: Spots(), +low: Spots(), +one: Gc.Le(1n, n), x: Hm.Covers(Bool.pick(Spots(), c, Con{Gc.Spot{a, n}, hs}, hs), olds), y: Hm.Covers(Bool.pick(Spots(), c, ls, Con{Gc.Spot{a, n}, ls}), low),
  ih: Hm.Covers(hs, olds) -> Hm.Covers(ls, low) -> Hm.Covers(rest, Kp.app(olds, low))) -> Hm.Covers(Con{Gc.Spot{a, n}, rest}, Kp.app(olds, low)):
  match c n one x y:
    case True{} 0n e _ _:
      K.ff(Hm.Covers(Con{Gc.Spot{a, 0n}, rest}, Kp.app(olds, low)), e)
    case False{} 0n e _ _:
      K.ff(Hm.Covers(Con{Gc.Spot{a, 0n}, rest}, Kp.app(olds, low)), e)
    case True{} 1n+(+k) _ Tuple{g, xs} ys:
      (Sh.has.left(olds, low, a, 1n+k, g), ih(xs, ys))
    case False{} 1n+(+k) _ xs Tuple{g, ys}:
      (Kp.has.app(olds, low, a, 1n+k, g), ih(xs, ys))

def split(ks: Spots(), +lo: Nat, +o: Nat, +olds: Spots(), +low: Spots(), h: Sides(ks, lo, o), x: Hm.Covers(High(ks, o), olds), y: Hm.Covers(Low(ks, o), low)) -> Hm.Covers(ks, Kp.app(olds, low)):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{Tuple{+one, _}, +hr}:
      split.pick(Nat.is_le(o, a), a, n, Low(rest, o), High(rest, o), rest, olds, low, one, x, y, x0 => y0 => split(rest, lo, o, olds, low, hr, x0, y0))

# The old space of the stop
# -------------------------

# the shown cells behind o, and the old cells of the lane
def Olds(+ks: Spots(), +old: Spots(), +o: Nat) -> Spots():
  Hc.Sort(Kp.app(High(ks, o), old))

def fit.cells(qs: Spots(), +lo: Nat, +hi: Nat, h: Hc.Fit(qs, lo, hi)) -> Sh.Cells(qs):
  match qs h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, 0n}, +rest} Tuple{e, _}:
      K.ff(Sh.Cells(Con{Gc.Spot{a, 0n}, rest}), e)
    case Con{Gc.Spot{+a, 1n+_}, +rest} Tuple{_, Tuple{_, r}}:
      fit.cells(rest, lo, a, r)

def fit.high(qs: Spots(), +lo: Nat, +hi: Nat, +four: Gc.Le(4n, lo), h: Hc.Fit(qs, lo, hi)) -> Sh.High(qs):
  match qs h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, _}, +rest} Tuple{_, Tuple{_, +r}}:
      (K.le.trans(4n, lo, a, four, K.le.trans(lo, Nat.add(Mk.Size(rest), lo), a, L.le.up(Mk.Size(rest), lo), Hc.fit.size(rest, lo, a, r))), fit.high(rest, lo, a, four, r))

def within.high(ks: Spots(), +lo: Nat, +o: Nat, +four: Gc.Le(4n, lo), h: Ap.Within(ks, lo, o)) -> Sh.High(ks):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, _}, +rest} Tuple{Tuple{l, _}, r}:
      (K.le.trans(4n, lo, a, four, l), within.high(rest, lo, o, four, r))

def high.app(ps: Spots(), +qs: Spots(), a: Sh.High(ps), b: Sh.High(qs)) -> Sh.High(Kp.app(ps, qs)):
  match ps a:
    case Nil{} _:
      b
    case Con{Gc.Spot{_, _}, +rest} Tuple{e, r}:
      (e, high.app(rest, qs, r, b))

def fine.go(+m: Words(), +ks: Spots(), +old: Spots(), +lo: Nat, +o: Nat, +top: Nat, +four: Gc.Le(4n, lo), +up: Gc.Le(lo, o), +sides: Sides(ks, lo, o), +closed: Sh.Closed(Low(ks, o), Low(ks, o), m), +fit: Hc.Fit(Olds(ks, old, o), o, top), lows: Gc.And(Sh.Cells(Low(ks, o)), Ap.Within(Low(ks, o), lo, o))) -> Hm.Fine(m, ks, Olds(ks, old, o), Low(ks, o)):
  (+cl, +wi) = lows
  +hs = High(ks, o)
  +ls = Low(ks, o)
  +hl = within.high(ls, lo, o, four, wi)
  ((split(ks, lo, o, Olds(ks, old, o), ls, sides, covers.sort(hs, Kp.app(hs, old), sub.covers(hs, Kp.app(hs, old), Sh.sub.left(hs, hs, old, Sh.sub.refl(hs)))), sub.covers(ls, ls, Sh.sub.refl(ls))), (fit.cells(Olds(ks, old, o), o, top, fit), cl)),
    (closed, (high.app(Olds(ks, old, o), ls, fit.high(Olds(ks, old, o), o, top, K.le.trans(4n, lo, o, four, up), fit), hl), hl)))

# LEMMA: what Fine of lanes_halt_moves.bend asks for, so that each word holds in the stop what it held
def fine(+m: Words(), +ks: Spots(), +old: Spots(), +lo: Nat, +o: Nat, +top: Nat, +four: Gc.Le(4n, lo), +up: Gc.Le(lo, o), +sides: Sides(ks, lo, o), +closed: Sh.Closed(Low(ks, o), Low(ks, o), m), +fit: Hc.Fit(Olds(ks, old, o), o, top)) -> Hm.Fine(m, ks, Olds(ks, old, o), Low(ks, o)):
  fine.go(m, ks, old, lo, o, top, four, up, sides, closed, fit, low.of(ks, lo, o, sides))

# the old cells of the lane are there too
def covers.old(+ks: Spots(), +old: Spots(), +o: Nat) -> Hm.Covers(old, Olds(ks, old, o)):
  covers.sort(old, Kp.app(High(ks, o), old), sub.covers(old, Kp.app(High(ks, o), old), Sh.sub.right(old, High(ks, o), old, Sh.sub.refl(old))))

# The places
# ----------

def miss.less(ps: Spots(), +a: Nat, +n: Nat, +j: Nat, +le: Gc.Le(Nat.add(j, a), Nat.add(n, a)), h: Hc.Miss(ps, a, n)) -> Hc.Miss(ps, a, j):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, 0n}, +rest} r:
      miss.less(rest, a, n, j, le, r)
    case Con{Gc.Spot{+b, 1n+_}, +rest} Tuple{Inl{e}, r}:
      (Inl{K.le.trans(Nat.add(j, a), Nat.add(n, a), b, le, e)}, miss.less(rest, a, n, j, le, r))
    case Con{Gc.Spot{_, 1n+_}, +rest} Tuple{Inr{e}, r}:
      (Inr{e}, miss.less(rest, a, n, j, le, r))

def miss.apart(ps: Spots(), +a: Nat, +n: Nat, c: Sh.Cells(ps), h: Hc.Miss(ps, a, n)) -> Hp.Spots.apart(ps, a, n):
  match ps c h:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{_, 0n}, _} c0 _:
      match c0:
    case Con{Gc.Spot{_, 1n+_}, +rest} cr Tuple{e, r}:
      (e, miss.apart(rest, a, n, cr, r))

# the watched frames of the first lane are before all cells
def watch.apart(ps: Spots(), +w: Nat, +n: Nat, +lo: Nat, +o: Nat, +end: Gc.Le(Nat.add(n, w), lo), h: Ap.Within(ps, lo, o)) -> Hp.Spots.apart(ps, w, n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, _}, +rest} Tuple{Tuple{l, _}, r}:
      (Inl{K.le.trans(Nat.add(n, w), lo, a, end, l)}, watch.apart(rest, w, n, lo, o, end, r))

def fit.le(+qs: Spots(), +lo: Nat, +hi: Nat, h: Hc.Fit(qs, lo, hi)) -> Gc.Le(lo, hi):
  K.le.trans(lo, Nat.add(Mk.Size(qs), lo), hi, L.le.up(Mk.Size(qs), lo), Hc.fit.size(qs, lo, hi, h))

def aged.le(ps: Spots(), +lo: Nat, +hi: Nat, +b: Nat, h: Gc.Spots.aged(ps, lo, hi, b)) -> Gc.Le(lo, hi):
  match ps h:
    case Nil{} Tuple{_, e}:
      e
    case Con{Gc.Spot{+a, 0n}, +rest} Tuple{_, Tuple{e, r}}:
      K.le.trans(lo, a, hi, fit.le(rest, lo, a, r), e)
    case Con{Gc.Spot{+a, 1n+(+k)}, +rest} Tuple{e, r}:
      K.le.trans(lo, a, hi, aged.le(rest, lo, a, b, r), K.le.trans(a, Nat.add(1n+k, a), hi, L.le.up(1n+k, a), e))

def miss.left(ps: Spots(), +qs: Spots(), +a: Nat, +n: Nat, h: Hc.Miss(Kp.app(ps, qs), a, n)) -> Hc.Miss(ps, a, n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, 0n}, +rest} r:
      miss.left(rest, qs, a, n, r)
    case Con{Gc.Spot{_, 1n+_}, +rest} Tuple{e, r}:
      (e, miss.left(rest, qs, a, n, r))

def apart.left(ps: Spots(), +qs: Spots(), +lo: Nat, +hi: Nat, h: Hc.Apart(Kp.app(ps, qs), lo, hi)) -> Hc.Apart(ps, lo, hi):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, 0n}, +rest} r:
      apart.left(rest, qs, lo, hi, r)
    case Con{Gc.Spot{+a, 1n+(+k)}, +rest} Tuple{e, Tuple{m, r}}:
      (e, (miss.left(rest, qs, a, 1n+k, m), apart.left(rest, qs, lo, hi, r)))

def size.app(ps: Spots(), +qs: Spots()) -> {Mk.Size(Kp.app(ps, qs)) == Nat.add(Mk.Size(ps), Mk.Size(qs)) : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{Gc.Spot{_, +n}, +rest}:
      %Equal.sym(Nat, Mk.Size(Kp.app(rest, qs)), Nat.add(Mk.Size(rest), Mk.Size(qs)), size.app(rest, qs)) : {Nat.add(n, _) == Nat.add(Nat.add(n, Mk.Size(rest)), Mk.Size(qs)) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(n, Mk.Size(rest)), Mk.Size(qs)), Nat.add(n, Nat.add(Mk.Size(rest), Mk.Size(qs))), K.add.assoc(n, Mk.Size(rest), Mk.Size(qs)))

# the cells and the gaps have room from o to top
def count(+cs: Spots(), +gs: Spots(), +o: Nat, +top: Nat, +le: Gc.Le(o, top), +h: Hc.Apart(Kp.app(cs, gs), o, top)) -> Gc.Le(Nat.add(Mk.Size(gs), Mk.Size(Hc.Sort(cs))), Nat.sub(top, o)):
  +x = Mk.Size(gs)
  +c = Mk.Size(cs)
  +e = {(%size.app(cs, gs) : Gc.Le(Nat.add(_, o), top); Hc.room(Kp.app(cs, gs), o, top, le, h)) : Gc.Le(Nat.add(Nat.add(c, x), o), top)}
  %Equal.sym(Nat, Mk.Size(Hc.Sort(cs)), c, Hc.sort.size(cs)) : Gc.Le(Nat.add(x, _), Nat.sub(top, o))
  L.le.less(o, Nat.add(x, c), Nat.sub(top, o), (%Equal.sym(Nat, Nat.add(o, Nat.sub(top, o)), top, K.le.sub(o, top, le)) : Gc.Le(Nat.add(o, Nat.add(x, c)), _);
    L.lin([x, c, o, top], L.P{L.V{2n}, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}, [L.F{L.P{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, L.V{3n}}], (e, Unit{}), {==})))

# where the nursery and the old space end: in a room at the end of the old space the nursery is empty
def Top.of(b: Bool, +hp: Nat, +top: Nat) -> Nat:
  match b:
    case True{}:
      top
    case False{}:
      hp

# the cells and the gaps gs behind o are apart, and no cell is in the nursery. w: the words of the nursery, or more
def Behind(+ks: Spots(), +old: Spots(), +gs: Spots(), +o: Nat, +top: Nat, +start: Nat, +w: Nat) -> Data:
  Gc.And(Hc.Apart(Kp.app(Kp.app(High(ks, o), old), gs), o, top), Hc.Miss(Kp.app(High(ks, o), old), start, w))

def Fitting(+y: Rt.Layout, +ks: Spots(), +new: Spots(), +old: Spots(), +gs: Spots(), +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +hp: Nat, +l: Nat, +top: Nat, +end: Nat, +next: Nt.Wd) -> Data:
  Hp.Ex(Nat, h => Hp.Ex(Nat, t => Gc.And(Gc.Le(start, Nat.add(Rt.Layout.spare(y), lim)), Sd.Fits(y, start, lim, o, z, Mk.Size(gs), hp, l, top, end, next, new, Olds(ks, old, o), h, t))))

def fits.at(+y: Rt.Layout, +ks: Spots(), +new: Spots(), +old: Spots(), +gs: Spots(), +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +hp: Nat, +l: Nat, +top: Nat, +end: Nat, +next: Nt.Wd, +w: Nat, +h: Nat, +t: Nat,
  +way: Gc.Alt(Gc.And({l == lim : Nat}, Gc.And({hp == h : Nat}, {top == t : Nat})), Gc.And({Nat.is_eq(l, lim) == False{} : Bool}, Gc.And({start == h : Nat}, {hp == t : Nat}))),
  +news: Gc.Spots.fit(new, start, h), +hl: Gc.Le(h, Nat.add(Rt.Layout.spare(y), lim)), +ht: Gc.Le(h, t), +zt: Gc.Le(z, t), +te: Gc.Le(t, end), +ot: Gc.Le(o, t), +sh: Gc.Le(start, h), +wide: Gc.Le(Nat.add(Rt.Layout.spare(y), lim), Nat.add(w, start)), b: Behind(ks, old, gs, o, t, start, w)) ->
  Fitting(y, ks, new, old, gs, start, lim, o, z, hp, l, top, end, next):
  (+ap, +mi) = b
  +cs = Kp.app(High(ks, o), old)
  +fo = Hc.sort.fit(cs, o, t, ot, apart.left(cs, gs, o, t, ap))
  +j = Nat.sub(h, start)
  +je = {(%Equal.sym(Nat, Nat.add(j, start), h, Equal.trans(Nat, Nat.add(j, start), Nat.add(start, j), h, K.add.comm(j, start), K.le.sub(start, h, sh))) : Gc.Le(_, Nat.add(w, start)); K.le.trans(h, Nat.add(Rt.Layout.spare(y), lim), Nat.add(w, start), hl, wide)) : Gc.Le(Nat.add(j, start), Nat.add(w, start))}
  (h, (t, (K.le.trans(start, h, Nat.add(Rt.Layout.spare(y), lim), sh, hl), (way, ((news, (fo, miss.apart(Hc.Sort(cs), start, j, fit.cells(Hc.Sort(cs), o, t, fo), Hc.sort.miss(cs, start, j, miss.less(cs, start, w, j, je, mi))))), ((hl, (ht, (zt, te))), count(cs, gs, o, t, ot, ap)))))))

def Eq(+l: Nat, +lim: Nat) -> Bool:
  Nat.is_eq(l, lim)

def fits(+y: Rt.Layout, +ks: Spots(), +new: Spots(), +old: Spots(), +gs: Spots(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +o: Nat, +z: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +w: Nat,
  +sp: Gc.Le(Nat.add(Rt.Layout.spare(y), lim), od), +os: Gc.Le(o, start), +zo: Gc.Le(z, od), +wide: Gc.Le(Nat.add(Rt.Layout.spare(y), lim), Nat.add(w, start)), +b: Behind(ks, old, gs, o, Top.of(Eq(l, lim), hp, top), start, w),
  h: S.Space.fit(y, S.Space{start, lim, base, od, Gc.Regs{hp, l, from, to, top, full, end, next}, S.Lay{new, old}})) -> Fitting(y, ks, new, old, gs, start, lim, o, z, hp, l, top, end, next):
  match h:
    case Tuple{_, Inl{Tuple{+el, Tuple{+fn, Tuple{+hl, Tuple{Tuple{_, Tuple{_, ag}}, +te}}}}}}:
      +dt = aged.le(old, od, top, Gc.Wd.place(from), ag)
      +sh = fit.le(new, start, hp, fn)
      +ho = K.le.trans(hp, Nat.add(Rt.Layout.spare(y), lim), od, hl, sp)
      +bb = {(%Equal.trans(Bool, Eq(l, lim), Eq(lim, lim), True{}, Equal.cong(Nat, Bool, n => Eq(n, lim), l, lim, el), K.eq.refl(lim)) : Behind(ks, old, gs, o, Top.of(_, hp, top), start, w); b) : Behind(ks, old, gs, o, top, start, w)}
      fits.at(y, ks, new, old, gs, start, lim, o, z, hp, l, top, end, next, w, hp, top, Inl{(el, ({==}, {==}))}, fn, hl, K.le.trans(hp, od, top, ho, dt), K.le.trans(z, od, top, zo, dt), te,
        K.le.trans(o, start, top, os, K.le.trans(start, hp, top, sh, K.le.trans(hp, od, top, ho, dt))), sh, wide, bb)
    case Tuple{_, Inr{Tuple{+ne, Tuple{+sl, Tuple{_, Tuple{+en, Tuple{Tuple{_, Tuple{_, ag}}, Tuple{+hs, Tuple{+se, _}}}}}}}}}:
      +dt = aged.le(old, od, hp, Gc.Wd.place(from), ag)
      +so = K.le.trans(start, Nat.add(Rt.Layout.spare(y), lim), od, sl, sp)
      +st = K.le.trans(start, od, hp, so, dt)
      +bb = {(%ne : Behind(ks, old, gs, o, Top.of(_, hp, top), start, w); b) : Behind(ks, old, gs, o, hp, start, w)}
      +fn = {(%Equal.sym(Spots(), new, Nil{}, en) : Gc.Spots.fit(_, start, start); K.le.refl(start)) : Gc.Spots.fit(new, start, start)}
      fits.at(y, ks, new, old, gs, start, lim, o, z, hp, l, top, end, next, w, start, hp, Inr{(ne, ({==}, {==}))}, fn, sl, st, K.le.trans(z, od, hp, zo, dt), K.le.trans(hp, Nat.add(Rt.Layout.spare(y), l), end, hs, se),
        K.le.trans(o, start, hp, os, st), K.le.refl(start), wide, bb)

def within.more(ks: Spots(), +lo: Nat, +lo2: Nat, +o: Nat, +le: Gc.Le(lo2, lo), h: Ap.Within(ks, lo, o)) -> Ap.Within(ks, lo2, o):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, _}, +rest} Tuple{Tuple{l, e}, r}:
      ((K.le.trans(lo2, lo, a, le, l), e), within.more(rest, lo, lo2, o, le, r))

def places.go(+y: Rt.Layout, +ks: Spots(), +new: Spots(), +old: Spots(), +gs: Spots(), +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +hp: Nat, +l: Nat, +top: Nat, +end: Nat, +next: Nt.Wd,
  +low: Gc.Le(Nat.add(4n, S.Watch.words()), base), +eb: {base == Rt.Layout.start(y) : Nat}, +up: Gc.Le(Rt.Layout.start(y), o), +os: Gc.Le(o, start), +oz: Gc.Le(Nat.add(Rt.Layout.spare(y), o), z), +en: Gc.Le(Nat.add(Rt.Layout.spare(y), lim), end), f: Fitting(y, ks, new, old, gs, start, lim, o, z, hp, l, top, end, next),
  lows: Gc.And(Sh.Cells(Low(ks, o)), Ap.Within(Low(ks, o), Rt.Layout.start(y), o))) ->
  N.Halted.places(y, Low(ks, o), new, Olds(ks, old, o), start, lim, base, o, z, Mk.Size(gs), Gc.Regs{hp, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top, 0n, end, next}):
  (+h, (+t, (+sl, +fi))) = f
  (+cl, +wi) = lows
  +ww = S.Watch.words()
  +lb = K.le.trans(ww, Nat.add(4n, ww), base, L.le.up(4n, ww), low)
  +wl = {L.le.eq(Nat.add(ww, Nat.sub(base, ww)), base, K.le.sub(ww, base, lb)) : Gc.Le(Nat.add(ww, Nat.sub(base, ww)), base)}
  +by = L.le.eq(base, Rt.Layout.start(y), eb)
  (({==}, ({==}, {==})), ((h, (t, fi)), ((low, (by, (up, (os, (sl, (oz, en)))))), ((cl, within.more(Low(ks, o), Rt.Layout.start(y), 32n, o, K.le.trans(32n, Nat.add(4n, ww), Rt.Layout.start(y), {==}, K.le.trans(Nat.add(4n, ww), base, Rt.Layout.start(y), low, by)), wi)),
    watch.apart(Low(ks, o), Nat.sub(base, ww), ww, Rt.Layout.start(y), o, K.le.trans(Nat.add(ww, Nat.sub(base, ww)), base, Rt.Layout.start(y), wl, by), wi)))))

# LEMMA: the places of the first lane are those of a stop from o on. gs: gaps behind o
def places(+y: Rt.Layout, +ks: Spots(), +new: Spots(), +old: Spots(), +gs: Spots(), +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +hp: Nat, +l: Nat, +top: Nat, +end: Nat, +next: Nt.Wd,
  +low: Gc.Le(Nat.add(4n, S.Watch.words()), base), +eb: {base == Rt.Layout.start(y) : Nat}, +up: Gc.Le(Rt.Layout.start(y), o), +os: Gc.Le(o, start), +oz: Gc.Le(Nat.add(Rt.Layout.spare(y), o), z), +en: Gc.Le(Nat.add(Rt.Layout.spare(y), lim), end), +sides: Sides(ks, Rt.Layout.start(y), o), f: Fitting(y, ks, new, old, gs, start, lim, o, z, hp, l, top, end, next)) ->
  N.Halted.places(y, Low(ks, o), new, Olds(ks, old, o), start, lim, base, o, z, Mk.Size(gs), Gc.Regs{hp, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top, 0n, end, next}):
  places.go(y, ks, new, old, gs, start, lim, base, o, z, hp, l, top, end, next, low, eb, up, os, oz, en, f, low.of(ks, Rt.Layout.start(y), o, sides))
