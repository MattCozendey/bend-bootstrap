# selection: the pairs that Rt.split makes
# ========================================
#
# Rt.split makes a new pair for each field of a constructor. Rt.norm takes the fields out
# of these pairs again and drops the pairs. So a proof needs two views of the memory after
# Rt.split: the one with all cells, and the one with the cells from before the call only.
# In the second one the components of the pairs hold their values too (Links).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_keep.bend as Hk
import ../../Runtime/proofs/gc_mem.bend as M
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_write.bend as Wr
import ../../Runtime/proofs/gc_cells.bend as Ce
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_val.bend as Sv
import ./sim_pt.bend as Sp
import ./sim_atoms.bend as Sa
import ./rt_kit.bend as Rk
import ../../../Shared/proofs/nums.bend as Nu

# The chain of pairs
# ------------------

# t is a chain of pairs of the value v, with its cells from the address lo to hi. Their first
# components hold values with the cells new and old
def Links(v: Fl.Val, +t: Nt.Wd, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +lo: Nat, +hi: Nat) -> Data:
  match v:
    case Fl.Val.tup{_, +a, +b}:
      Hp.Ex(Bool, d => Hp.Ex(Nat, j => Hp.Ex(Nt.Wd, wa => Hp.Ex(Nt.Wd, wb => Gc.And({t == Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}} : Nt.Wd},
        Gc.And({Hp.Mem.words(2n, m, j) == [wa, wb] : List<&2, Nt.Wd>}, Gc.And(Gc.And(Gc.Le(lo, j), Gc.Le(2n+j, hi)), Gc.And(Ah.Holds(Re.Tree.of(a), m, new, old, wa), Links(b, wb, m, new, old, lo, hi)))))))))
    case v0:
      {t == Sl.Wd.of(v0) : Nt.Wd}

# the words vs are written at a: past the cells of the chain, or below them
def Far(+vs: List<&2, Nt.Wd>, +a: Nat, +lo: Nat, +hi: Nat) -> Data:
  Gc.Alt(Gc.Le(hi, a), Gc.Le(Nat.add(M.len(vs), a), lo))

def far.words(+vs: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +a: Nat, +lo: Nat, +hi: Nat, +j: Nat, far: Far(vs, a, lo, hi), +low: Gc.Le(lo, j), +high: Gc.Le(2n+j, hi)) ->
  {Hp.Mem.words(2n, Nt.Mem.put(vs, m, a), j) == Hp.Mem.words(2n, m, j) : List<&2, Nt.Wd>}:
  match far:
    case Inl{h}:
      M.put.low(vs, 2n, m, a, j, K.le.trans(2n+j, hi, a, high, h))
    case Inr{h}:
      M.put.high(vs, 2n, m, a, j, K.le.trans(Nat.add(M.len(vs), a), lo, j, h, low))

# such a write leaves the chain as it is
def links.put(v: Fl.Val, +t: Nt.Wd, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +lo: Nat, +hi: Nat, +hi2: Nat, +vs: List<&2, Nt.Wd>, +a: Nat, +far: Far(vs, a, lo, hi), +up: Gc.Le(hi, hi2),
  +keeps: Ah.Keeps(m, new, old, Nt.Mem.put(vs, m, a), new, old), h: Links(v, t, m, new, old, lo, hi)) -> Links(v, t, Nt.Mem.put(vs, m, a), new, old, lo, hi2):
  match v h:
    case Fl.Val.tup{_, +c, +b} Tuple{d, Tuple{+j, Tuple{+wa, Tuple{+wb, Tuple{e, Tuple{w, Tuple{+range, Tuple{+ha, more}}}}}}}}:
      +low = L.fst(Gc.Le(lo, j), Gc.Le(2n+j, hi), range)
      +high = L.snd(Gc.Le(lo, j), Gc.Le(2n+j, hi), range)
      (d, (j, (wa, (wb, (e, (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(2n, Nt.Mem.put(vs, m, a), j), Hp.Mem.words(2n, m, j), [wa, wb], far.words(vs, m, a, lo, hi, j, far, low, high), w),
        ((low, K.le.trans(2n+j, hi, hi2, high, up)), (Ah.keep(Re.Tree.of(c), m, new, old, Nt.Mem.put(vs, m, a), new, old, keeps, wa, ha), links.put(b, wb, m, new, old, lo, hi, hi2, vs, a, far, up, keeps, more)))))))))
    case Fl.Val.lab{_} g:
      g
    case Fl.Val.rfl{} g:
      g
    case Fl.Val.opq{} g:
      g
    case Fl.Val.ctor{_, _} g:
      g
    case Fl.Val.nat{_} g:
      g
    case Fl.Val.u32{_} g:
      g
    case Fl.Val.word{_, _} g:
      g
    case Fl.Val.odd{_} g:
      g
    case Fl.Val.fun{_, _} g:
      g
    case Fl.Val.exp{_, _} g:
      g
    case Fl.Val.nil{} g:
      g
    case Fl.Val.con{_, _} g:
      g

# The cells from before the call
# ------------------------------

# what is kept with more cells is kept with the same ones too
def keeps.narrow(+m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +n: List<&2, Nt.Wd>, +new2: List<&2, Gc.Spot>, +old2: List<&2, Gc.Spot>, h: Ah.Keeps(m, new, old, n, new2, old2)) -> Ah.Keeps(m, new, old, n, new, old):
  ((sn, (so, (_, (_, sb)))), g) = h
  ((sn, (so, (Hk.more.refl(new), (Hk.more.refl(old), sb)))), g)

# and what the old cells hold in the new memory, all cells hold there
def keeps.wide(+m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +n: List<&2, Nt.Wd>, +new2: List<&2, Gc.Spot>, +old2: List<&2, Gc.Spot>, h: Ah.Keeps(m, new, old, n, new2, old2)) -> Ah.Keeps(n, new, old, n, new2, old2):
  ((_, (_, (mn, (mo, _)))), _) = h
  ((Hk.same.refl(new, n), (Hk.same.refl(old, n), (mn, (mo, {==})))), Ah.grows.refl(n))

# The words that are written
# --------------------------

# the words ws go to the address a
type Write is Data:
  Write{a: Nat, ws: List<&2, Nt.Wd>}

# m after the writes us, of which the first one is the last
def Writes.put(us: List<&2, Write>, m: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  match us:
    case Nil{}:
      m
    case Con{Write{a, ws}, rest}:
      Nt.Mem.put(ws, Writes.put(rest, m), a)

def Writes.fit(us: List<&2, Write>, +lo: Nat, +hi: Nat) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{Write{+a, +ws}, rest}:
      Gc.And(Gc.And(Gc.Le(lo, a), Gc.Le(Nat.add(M.len(ws), a), hi)), Writes.fit(rest, lo, hi))

# n is m but for some words from the address lo to hi
def Wrote(+m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat) -> Data:
  Hp.Ex(List<&2, Write>, us => Gc.And({n == Writes.put(us, m) : List<&2, Nt.Wd>}, Writes.fit(us, lo, hi)))

def wrote.none(-m: List<&2, Nt.Wd>, -lo: Nat, -hi: Nat) -> Wrote(m, m, lo, hi):
  (Nil{}, ({==}, Unit{}))

def fit.up(us: List<&2, Write>, +lo: Nat, +hi: Nat, +hi2: Nat, +up: Gc.Le(hi, hi2), h: Writes.fit(us, lo, hi)) -> Writes.fit(us, lo, hi2):
  match us h:
    case Nil{} _:
      Unit{}
    case Con{Write{+a, +ws}, +rest} Tuple{Tuple{low, high}, t}:
      ((low, K.le.trans(Nat.add(M.len(ws), a), hi, hi2, high, up)), fit.up(rest, lo, hi, hi2, up, t))

# one write more
def wrote.more(+m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat, +hi2: Nat, +ws: List<&2, Nt.Wd>, +a: Nat, w: Wrote(m, n, lo, hi), low: Gc.Le(lo, a), high: Gc.Le(Nat.add(M.len(ws), a), hi2), +up: Gc.Le(hi, hi2)) -> Wrote(m, Nt.Mem.put(ws, n, a), lo, hi2):
  (+us, (e, fit)) = w
  (Con{Write{a, ws}, us}, (Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, l => Nt.Mem.put(ws, l, a), n, Writes.put(us, m), e), ((low, high), fit.up(us, lo, hi, hi2, up, fit))))

def writes.words(us: List<&2, Write>, +m: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat, +a: Nat, +k: Nat, +far: Gc.Alt(Gc.Le(Nat.add(k, a), lo), Gc.Le(hi, a)), fit: Writes.fit(us, lo, hi)) -> {Hp.Mem.words(k, Writes.put(us, m), a) == Hp.Mem.words(k, m, a) : List<&2, Nt.Wd>}:
  match us far fit:
    case Nil{} _ _:
      {==}
    case Con{Write{+b, +ws}, +rest} Inl{+h} Tuple{Tuple{low, _}, t}:
      +n = Writes.put(rest, m)
      Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, Nt.Mem.put(ws, n, b), a), Hp.Mem.words(k, n, a), Hp.Mem.words(k, m, a), M.put.low(ws, k, n, b, a, K.le.trans(Nat.add(k, a), lo, b, h, low)), writes.words(rest, m, lo, hi, a, k, Inl{h}, t))
    case Con{Write{+b, +ws}, +rest} Inr{+h} Tuple{Tuple{_, high}, t}:
      +n = Writes.put(rest, m)
      Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, Nt.Mem.put(ws, n, b), a), Hp.Mem.words(k, n, a), Hp.Mem.words(k, m, a), M.put.high(ws, k, n, b, a, K.le.trans(Nat.add(M.len(ws), b), hi, a, high, h)), writes.words(rest, m, lo, hi, a, k, Inr{h}, t))

# LAW: the k words at a stay when they lie below lo, or from hi on
def wrote.words(+m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat, w: Wrote(m, n, lo, hi), +a: Nat, +k: Nat, +far: Gc.Alt(Gc.Le(Nat.add(k, a), lo), Gc.Le(hi, a))) -> {Hp.Mem.words(k, n, a) == Hp.Mem.words(k, m, a) : List<&2, Nt.Wd>}:
  (+us, (e, fit)) = w
  %Equal.sym(List<&2, Nt.Wd>, n, Writes.put(us, m), e) : {Hp.Mem.words(k, _, a) == Hp.Mem.words(k, m, a) : List<&2, Nt.Wd>}
  writes.words(us, m, lo, hi, a, k, far, fit)

# A new pair
# ----------

# the memory of c, where the word w holds z with the cells of h only
def Old.holds(h: Ss.Here, c: Ss.Here, +z: Gc.Tree, +w: Nt.Wd) -> Data:
  match h c:
    case Ss.Here{_, _, _, +new, +old} Ss.Here{+m, _, _, _, _}:
      Ah.Holds(z, m, new, old, w)

# the heap k has at most a new words more than h, and nothing was asked of the engine
def Cells.after(+a: Nat, h: Ss.Here, k: Ss.Here) -> Data:
  match h k:
    case Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+n, +s, +i, +new2, +old2}:
      Gc.And(Ah.Keeps(m, new, old, n, new2, old2), Gc.And({i == g : Hp.Eng}, Hp.Ex(Nat, b => Gc.And({s == Hp.Regs.at(r, b) : Gc.Regs}, Gc.Le(b, Nat.add(a, Gc.Regs.hp(r)))))))

def cells.after(-a: Nat, h: Ss.Here, k: Ss.Here, c: Cells.after(a, h, k)) -> Ss.Here.after(a, h, k):
  match h k c:
    case Ss.Here{_, _, +g, _, _} Ss.Here{_, _, +i, _, _} Tuple{keeps, Tuple{e, more}}:
      (keeps, ((%e : Ah.Asked(_, i); Ah.asked.refl(i)), more))

# after some new pairs the heap h is c, where t holds their value v. Only the words of the
# pairs are written, and there are need words left of those that Rt.split may take
def Linked(+x: Ss.Fix, +need: Nat, h: Ss.Here, c: Ss.Here, +v: Fl.Val, +t: Nt.Wd) -> Data:
  match h c:
    case Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+mc, +rc, +gc, +nc, +oc}:
      Gc.And(Ss.Here.live(x, Ss.Here{mc, rc, gc, nc, oc}), Gc.And(Cells.after(Fl.Split.room(), Ss.Here{m, r, g, new, old}, Ss.Here{mc, rc, gc, nc, oc}),
        Gc.And(Gc.And(Gc.Le(Gc.Regs.hp(r), Gc.Regs.hp(rc)), Gc.Le(Nat.add(need, Gc.Regs.hp(rc)), Nat.add(Fl.Split.room(), Gc.Regs.hp(r)))),
          Gc.And(Gc.And(Wrote(m, mc, Gc.Regs.hp(r), Gc.Regs.hp(rc)), Ah.Holds(Re.Tree.of(v), mc, nc, oc, t)), Links(v, t, mc, new, old, Gc.Regs.hp(r), Gc.Regs.hp(rc))))))

# Rt.split can take its words, some of them past the room for cells
def Split.fits(x: Ss.Fix, h: Ss.Here) -> Data:
  match x h:
    case Ss.Fix{+y, _, _, _, _} Ss.Here{_, +r, _, _, _}:
      Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r))

def Link.made(+x: Ss.Fix, +need: Nat, +h: Ss.Here, +c: Ss.Here, +u: Fl.Val, +rest: Fl.Val, +v: Nt.Wd, +t: Nt.Wd) -> Data:
  Hp.Ex(Nt.Wd, t2 => Hp.Ex(Ss.Here, c2 => Gc.And({Nt.State.cell(Ss.Here.state(c), Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t]) == Nt.Made{t2, Ss.Here.state(c2)} : Nt.Made}, Linked(x, need, h, c2, Fl.Val.tup{Bk.Quan.Q1{}, u, rest}, t2))))

def data.at(+u: Fl.Val, +w: Nt.Wd, +term: Ss.T(Fl.Val.is_term(u)), +good: Ss.T(Re.Val.is_good(u, Re.Place.value{})), e: Hp.Ex(Sv.Ad, j => {w == Sv.Tree.word(Re.Tree.of(u), j) : Nt.Wd})) -> {Nt.Wd.is_data(w) == Fl.Val.is_data(u) : Bool}:
  (+j, ew) = e
  %Equal.sym(Nt.Wd, w, Sv.Tree.word(Re.Tree.of(u), j), ew) : {Nt.Wd.is_data(_) == Fl.Val.is_data(u) : Bool}
  Sv.word.data(u, j, term, good)

# the word of u says whether u is Data
def data.of(+h: Ss.Here, +u: Fl.Val, +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(u), w), +term: Ss.T(Fl.Val.is_term(u)), +good: Ss.T(Re.Val.is_good(u, Re.Place.value{}))) -> {Nt.Wd.is_data(w) == Fl.Val.is_data(u) : Bool}:
  data.at(u, w, term, good, Sv.tree.word(Re.Tree.of(u), h, w, Sp.tree.value(u), holds))

def pair.tree(+u: Fl.Val, +rest: Fl.Val, +v: Nt.Wd, +t: Nt.Wd, eu: {Nt.Wd.is_data(v) == Fl.Val.is_data(u) : Bool}, er: {Nt.Wd.is_data(t) == Fl.Val.is_data(rest) : Bool}) ->
  {Gc.Tree.cell{Nt.Cell.pair{Bk.Quan.Q1{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t]), Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(rest))} == Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, u, rest}) : Gc.Tree}:
  %Equal.sym(Bool, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t]), Fl.Val.is_data(Fl.Val.tup{Bk.Quan.Q1{}, u, rest}), Sa.pair.data(Bk.Quan.Q1{}, u, rest, v, t, eu, er)) :
    {Gc.Tree.cell{Nt.Cell.pair{Bk.Quan.Q1{}}, _, Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(rest))} == Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, u, rest}) : Gc.Tree}
  {==}

# The sums. s: the words for Rt.split
def two.le(+need: Nat, +s: Nat, +hp: Nat, +hc: Nat, +h: Gc.Le(Nat.add(2n+need, hc), Nat.add(s, hp))) -> Gc.Le(2n+hc, Nat.add(s, hp)):
  L.lin([need, s, hp, hc], L.P{L.C{2n}, L.V{3n}}, L.P{L.V{1n}, L.V{2n}}, [L.F{L.P{L.P{L.C{2n}, L.V{0n}}, L.V{3n}}, L.P{L.V{1n}, L.V{2n}}}], (h, Unit{}), {==})

def two.need(+need: Nat, +s: Nat, +hp: Nat, +hc: Nat, +h: Gc.Le(Nat.add(2n+need, hc), Nat.add(s, hp))) -> Gc.Le(Nat.add(need, 2n+hc), Nat.add(s, hp)):
  L.lin([need, s, hp, hc], L.P{L.V{0n}, L.P{L.C{2n}, L.V{3n}}}, L.P{L.V{1n}, L.V{2n}}, [L.F{L.P{L.P{L.C{2n}, L.V{0n}}, L.V{3n}}, L.P{L.V{1n}, L.V{2n}}}], (h, Unit{}), {==})

def at.most(+y: Rt.Layout, r: Gc.Regs, -b: Nat) -> {Hp.Regs.most(y, Hp.Regs.at(r, b)) == Hp.Regs.most(y, r) : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def le.two(+n: Nat) -> Gc.Le(n, 2n+n):
  K.le.trans(n, 1n+n, 2n+n, K.le.succ(n, n, K.le.refl(n)), K.le.succ(1n+n, 1n+n, K.le.refl(1n+n)))

# the new memory and registers after the pair [v, t] at the next free address
def link.new(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +need: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old),
  +mc: List<&2, Nt.Wd>, +rc: Gc.Regs, +gc: Hp.Eng, +nc: List<&2, Gc.Spot>, +oc: List<&2, Gc.Spot>, +keeps: Ah.Keeps(m, new, old, mc, nc, oc), +eg: {gc == g : Hp.Eng}, +b: Nat, +er: {rc == Hp.Regs.at(r, b) : Gc.Regs},
  +low: Gc.Le(Gc.Regs.hp(r), Gc.Regs.hp(rc)), +nd: Gc.Le(Nat.add(2n+need, Gc.Regs.hp(rc)), Nat.add(Fl.Split.room(), Gc.Regs.hp(r))), +room: Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r)),
  +u: Fl.Val, +rest: Fl.Val, +v: Nt.Wd, +t: Nt.Wd, +hv: Ah.Holds(Re.Tree.of(u), mc, new, old, v), +wr: Wrote(m, mc, Gc.Regs.hp(r), Gc.Regs.hp(rc)), +links: Links(rest, t, mc, new, old, Gc.Regs.hp(r), Gc.Regs.hp(rc)), +tree: {Gc.Tree.cell{Nt.Cell.pair{Bk.Quan.Q1{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t]), Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(rest))} == Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, u, rest}) : Gc.Tree},
  +fl: Ah.Flats(mc, max), made: Ah.Cell.made(y, q, max, mc, rc, gc, nc, oc, Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t], Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(rest)))) ->
  Link.made(Ss.Fix{y, q, max, st, ps}, need, Ss.Here{m, r, g, new, old}, Ss.Here{mc, rc, gc, nc, oc}, u, rest, v, t):
  (e, (live2, (keeps2, holds2))) = made
  +a = Gc.Regs.hp(rc)
  +ws = {[v, t] : List<&2, Nt.Wd>}
  +pq = {Nt.Cell.pair{Bk.Quan.Q1{}} : Nt.Cell}
  +d = Nt.Cell.is_data(pq, ws)
  +m2 = Nt.Mem.put(ws, mc, a)
  +small = Hp.Regs.is_small(y, rc)
  +n2 = Hp.New.add(small, Gc.Spot{a, 2n}, nc)
  +o2 = Hp.Old.add(small, Gc.Spot{a, 2n}, oc)
  +r2 = Hp.Regs.at(rc, 2n+a)
  +hp2 = Rk.at.hp(rc, 2n+a)
  +two = two.le(need, Fl.Split.room(), Gc.Regs.hp(r), a, nd)
  +fit = Wr.live.fit(y, q, max, r, g, new, old, live0)
  +ap = Hp.apart.hp(y, layout, r, new, old, fit, a, 2n, low, Inl{K.le.trans(2n+a, Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r), two, room)})
  +ap2 = L.snd(Gc.Le(4n, a), Gc.And(Hp.Spots.apart(new, a, 2n), Hp.Spots.apart(old, a, 2n)), ap)
  +own = Ah.put(mc, new, old, ws, a, L.fst(Gc.Le(4n, a), Gc.And(Hp.Spots.apart(new, a, 2n), Hp.Spots.apart(old, a, 2n)), ap), L.fst(Hp.Spots.apart(new, a, 2n), Hp.Spots.apart(old, a, 2n), ap2), L.snd(Hp.Spots.apart(new, a, 2n), Hp.Spots.apart(old, a, 2n), ap2))
  +up = {(%Equal.sym(Nat, Gc.Regs.hp(r2), 2n+a, hp2) : Gc.Le(a, _); le.two(a)) : Gc.Le(a, Gc.Regs.hp(r2))}
  +high = {(%Equal.sym(Nat, Gc.Regs.hp(r2), 2n+a, hp2) : Gc.Le(2n+a, _); K.le.refl(2n+a)) : Gc.Le(2n+a, Gc.Regs.hp(r2))}
  (Nt.Wd.ptr{pq, d, a, True{}}, (Ss.Here{m2, r2, gc, n2, o2}, (e, (Sh.made.live(y, q, max, st, ps, mc, rc, gc, nc, oc, ws, live2, Ah.flats.put(ws, mc, a, max, L.fst(Gc.Le(4n, a), Gc.And(Hp.Spots.apart(new, a, 2n), Hp.Spots.apart(old, a, 2n)), ap), fl)),
    ((Ah.keeps.trans(m, new, old, mc, nc, oc, m2, n2, o2, keeps, keeps2), (eg, (2n+a, ((%Equal.sym(Gc.Regs, rc, Hp.Regs.at(r, b), er) : {Hp.Regs.at(_, 2n+a) == Hp.Regs.at(r, 2n+a) : Gc.Regs}; Rk.at.twice(r, b, 2n+a) : {r2 == Hp.Regs.at(r, 2n+a) : Gc.Regs}), two)))),
      ((K.le.trans(Gc.Regs.hp(r), a, Gc.Regs.hp(r2), low, up), (%Equal.sym(Nat, Gc.Regs.hp(r2), 2n+a, hp2) : Gc.Le(Nat.add(need, _), Nat.add(Fl.Split.room(), Gc.Regs.hp(r))); two.need(need, Fl.Split.room(), Gc.Regs.hp(r), a, nd))),
        ((wrote.more(m, mc, Gc.Regs.hp(r), a, Gc.Regs.hp(r2), ws, a, wr, low, high, up), (%tree : Ah.Holds(_, m2, n2, o2, Nt.Wd.ptr{pq, d, a, True{}}); holds2 : Ah.Holds(Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, u, rest}), m2, n2, o2, Nt.Wd.ptr{pq, d, a, True{}}))),
          (d, (a, (v, (t, ({==}, (Hp.put.words(ws, mc, a), ((low, high),
            (Ah.keep(Re.Tree.of(u), mc, new, old, m2, new, old, own, v, hv), links.put(rest, t, mc, new, old, Gc.Regs.hp(r), a, Gc.Regs.hp(r2), ws, a, Inl{K.le.refl(a)}, up, own, links))))))))))))))))

def link.room(+y: Rt.Layout, +need: Nat, +hp: Nat, +rc: Gc.Regs, +r: Gc.Regs, +b: Nat, +er: {rc == Hp.Regs.at(r, b) : Gc.Regs}, +nd: Gc.Le(Nat.add(2n+need, Gc.Regs.hp(rc)), Nat.add(Fl.Split.room(), hp)), +room: Gc.Le(Nat.add(Fl.Split.room(), hp), Hp.Regs.most(y, r))) ->
  Gc.Le(2n+Gc.Regs.hp(rc), Hp.Regs.most(y, rc)):
  %Equal.sym(Nat, Hp.Regs.most(y, rc), Hp.Regs.most(y, r), (%Equal.sym(Gc.Regs, rc, Hp.Regs.at(r, b), er) : {Hp.Regs.most(y, _) == Hp.Regs.most(y, r) : Nat}; at.most(y, r, b) : {Hp.Regs.most(y, rc) == Hp.Regs.most(y, r) : Nat})) : Gc.Le(2n+Gc.Regs.hp(rc), _)
  K.le.trans(2n+Gc.Regs.hp(rc), Nat.add(Fl.Split.room(), hp), Hp.Regs.most(y, r), two.le(need, Fl.Split.room(), hp, Gc.Regs.hp(rc), nd), room)

# LAW: with the pair of the value u, whose word v holds it with the old cells, and the rest t of
# the chain, the chain goes on
def link.step(x: Ss.Fix, +fine: Ss.Fix.fine(x), +need: Nat, h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Split.fits(x, h), c: Ss.Here, +u: Fl.Val, +rest: Fl.Val, +v: Nt.Wd, +t: Nt.Wd, +ln: Linked(x, 2n+need, h, c, rest, t), +hv: Old.holds(h, c, Re.Tree.of(u), v),
  +t1: Ss.T(Fl.Val.is_term(u)), +g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t2: Ss.T(Fl.Val.is_term(rest)), +g2: Ss.T(Re.Val.is_good(rest, Re.Place.value{}))) -> Link.made(x, need, h, c, u, rest, v, t):
  match x fine h c ln:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+mc, +rc, +gc, +nc, +oc} Tuple{+live, Tuple{Tuple{+keeps, Tuple{eg, Tuple{+b, Tuple{+er, _}}}}, Tuple{Tuple{low, +nd}, Tuple{Tuple{wr, +ht}, links}}}}:
      +hf = Ah.keep(Re.Tree.of(u), mc, new, old, mc, nc, oc, keeps.wide(m, new, old, mc, nc, oc, keeps), v, hv)
      +k = {Ss.Here{mc, rc, gc, nc, oc} : Ss.Here}
      link.new(y, layout, q, max, st, ps, need, m, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live0), mc, rc, gc, nc, oc, keeps, eg, b, er, low, nd, room, u, rest, v, t, hv, wr, links,
        pair.tree(u, rest, v, t, data.of(k, u, v, hf, t1, g1), data.of(k, rest, t, ht, t2, g2)),
        Sh.live.flats(y, q, max, st, ps, mc, rc, gc, nc, oc, live), Ah.cell(y, layout, q, max, mc, rc, gc, nc, oc, Sh.live.out(y, q, max, st, ps, mc, rc, gc, nc, oc, live), Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t], Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(rest)), (hf, (ht, Unit{})), {==}, link.room(y, need, Gc.Regs.hp(r), rc, r, b, er, nd, room)))

# where a chain starts: at the label () for no fields
def link.none(x: Ss.Fix, h: Ss.Here, +live: Ss.Here.live(x, h)) -> Linked(x, Fl.Split.room(), h, h, Fl.Val.lab{Pg.Program.name.unit()}, Nt.Wd.lab{Pg.Program.name.unit()}):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      (live, ((Ah.keeps.refl(m, new, old), ({==}, (Gc.Regs.hp(r), (Sh.regs.same(r), K.le.trans(Gc.Regs.hp(r), Gc.Regs.hp(r), Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), K.le.refl(Gc.Regs.hp(r)), L.lin([Gc.Regs.hp(r)], L.V{0n}, L.P{L.C{Nu.n32()}, L.V{0n}}, Nil{}, Unit{}, {==})))))), ((K.le.refl(Gc.Regs.hp(r)), K.le.refl(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)))), ((wrote.none(m, Gc.Regs.hp(r), Gc.Regs.hp(r)), Inl{({==}, {==})}), {==}))))
