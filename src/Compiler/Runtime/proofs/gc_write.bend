# collector: writes, registers and new cells
# ==========================================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_keep.bend as Kp

# Cells between two addresses
# ---------------------------

def fit.le(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, h: Sp.Spots.fit(ps, lo, hi)) -> Sp.Le(lo, hi):
  match ps h:
    case Nil{} h0:
      h0
    case Con{Sp.Spot{+a, +n}, rest} Tuple{_, Tuple{le, t}}:
      L.lin([lo, a, n, hi], L.V{0n}, L.V{3n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{2n}, L.V{1n}}, L.V{3n}}], (fit.le(rest, lo, a, t), (le, Unit{})), {==})

# the cells fit up to a higher address
def fit.up(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +top: Nat, h: Sp.Spots.fit(ps, lo, hi), le: Sp.Le(hi, top)) -> Sp.Spots.fit(ps, lo, top):
  match ps h:
    case Nil{} h0:
      K.le.trans(lo, hi, top, h0, le)
    case Con{Sp.Spot{+a, +n}, _} Tuple{some, Tuple{g, t}}:
      (some, (K.le.trans(Nat.add(n, a), hi, top, g, le), t))

def has.fit(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +a: Nat, +k: Nat, h: Sp.Spots.fit(ps, lo, hi), g: Sp.Spots.has(ps, a, k)) ->
  Sp.And(Sp.Le(1n, k), Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(k, a), hi))):
  match ps h g:
    case Nil{} _ g0:
      match g0:
    case Con{Sp.Spot{+b, +j}, +rest} Tuple{some, Tuple{le, t}} Inl{Tuple{e, f}}:
      %e : Sp.And(Sp.Le(1n, k), Sp.And(Sp.Le(lo, _), Sp.Le(Nat.add(k, _), hi)))
      %f : Sp.And(Sp.Le(1n, _), Sp.And(Sp.Le(lo, b), Sp.Le(Nat.add(_, b), hi)))
      (some, (fit.le(rest, lo, b, t), le))
    case Con{Sp.Spot{+b, +j}, rest} Tuple{_, Tuple{+le, t}} Inr{g0}:
      has.fit(rest, lo, hi, a, k, fit.up(rest, lo, b, hi, t, L.lin([j, b, hi], L.V{1n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (le, Unit{}), {==})), g0)

def has.end(+ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +a: Nat, +k: Nat, h: Sp.Spots.fit(ps, lo, hi), g: Sp.Spots.has(ps, a, k)) -> Sp.Le(Nat.add(k, a), hi):
  L.snd(Sp.Le(lo, a), Sp.Le(Nat.add(k, a), hi), L.snd(Sp.Le(1n, k), Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(k, a), hi)), has.fit(ps, lo, hi, a, k, h, g)))

def has.start(+ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +a: Nat, +k: Nat, h: Sp.Spots.fit(ps, lo, hi), g: Sp.Spots.has(ps, a, k)) -> Sp.Le(lo, a):
  L.fst(Sp.Le(lo, a), Sp.Le(Nat.add(k, a), hi), L.snd(Sp.Le(1n, k), Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(k, a), hi)), has.fit(ps, lo, hi, a, k, h, g)))

# its first word is below hi
def has.below(+ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +a: Nat, +k: Nat, +h: Sp.Spots.fit(ps, lo, hi), +g: Sp.Spots.has(ps, a, k)) -> Sp.Le(1n+a, hi):
  K.le.trans(1n+a, Nat.add(k, a), hi, L.le.right(1n, k, a, L.fst(Sp.Le(1n, k), Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(k, a), hi)), has.fit(ps, lo, hi, a, k, h, g))), has.end(ps, lo, hi, a, k, h, g))

def Hp.apart.below(ps, lo, hi, fit, a, n, le):
  match ps fit:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{_, Tuple{_, +t}}:
      (Inl{K.le.trans(Nat.add(n, a), lo, b, le, fit.le(rest, lo, b, t))}, Hp.apart.below(rest, lo, b, t, a, n, le))

def Hp.apart.above(ps, lo, hi, fit, a, n, le):
  match ps fit:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{_, Tuple{+g, +t}}:
      (Inr{K.le.trans(Nat.add(k, b), hi, a, g, le)}, Hp.apart.above(rest, lo, b, t, a, n,
        L.lin([k, b, hi, a], L.V{1n}, L.V{3n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}], (g, (le, Unit{})), {==})))

# Writes
# ------

def same.put(ps: List<&2, Sp.Spot>, +m: List<&2, Nt.Wd>, +vs: List<&2, Nt.Wd>, +a: Nat, h: Hp.Spots.apart(ps, a, M.len(vs))) -> Hp.Spots.same(ps, m, Nt.Mem.put(vs, m, a)):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+b, +k}, rest} Tuple{Inl{g}, t}:
      (M.put.high(vs, k, m, a, b, g), same.put(rest, m, vs, a, t))
    case Con{Sp.Spot{+b, +k}, rest} Tuple{Inr{g}, t}:
      (M.put.low(vs, k, m, a, b, g), same.put(rest, m, vs, a, t))

def Hp.put(m, new, old, vs, a, low, n, o):
  (same.put(new, m, vs, a, n), (same.put(old, m, vs, a, o), (Kp.more.refl(new), (Kp.more.refl(old), M.put.low(vs, 2n, m, a, Rt.Bottom.frame(), low)))))

# The layout
# ----------

# what a proof needs of it: the numbers start (a), nursery (b) and spare (c)
def Nums(+a: Nat, +b: Nat, +c: Nat) -> Data:
  Sp.And(Sp.Le(4n, a), Sp.And(Sp.Le(1n, c), Sp.Le(c, b)))

def fine.some(+y: Rt.Layout, fine: Sp.Layout.fine(y)) -> Sp.Le(1n, Rt.Layout.spare(y)):
  (_, (h, _)) = fine
  K.le.trans(1n, 32n, Rt.Layout.spare(y), {==}, h)

def nums(+y: Rt.Layout, fine: Sp.Layout.fine(y)) -> Nums(Rt.Layout.start(y), Rt.Layout.nursery(y), Rt.Layout.spare(y)):
  (a, (b, (c, _))) = fine
  (K.le.trans(4n, 24n, Rt.Layout.start(y), {==}, a), (K.le.trans(1n, 32n, Rt.Layout.spare(y), {==}, b), c))

# the end of the room for cells of the nursery and the spare words make the old
# space's start
def lim.eq(+y: Rt.Layout, fine: Sp.Layout.fine(y)) -> {Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y)) == Rt.Layout.old(y) : Nat}:
  (_, (_, (c, _))) = fine
  K.le.sub(Rt.Layout.spare(y), Rt.Layout.old(y), L.lin([Rt.Layout.start(y), Rt.Layout.nursery(y), Rt.Layout.spare(y)], L.V{2n}, L.P{L.V{0n}, L.V{1n}}, [L.F{L.V{2n}, L.V{1n}}], (c, Unit{}), {==}))

def lim.lt(+y: Rt.Layout, +fine: Sp.Layout.fine(y)) -> Sp.Le(1n+Rt.Layout.lim(y), Rt.Layout.old(y)):
  L.lin([Rt.Layout.spare(y), Rt.Layout.lim(y), Rt.Layout.old(y)], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [L.F{L.C{1n}, L.V{0n}}, L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}],
    (fine.some(y, fine), (L.le.eq(Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y)), Rt.Layout.old(y), lim.eq(y, fine)), Unit{})), {==})

# Registers
# ---------

def live.fit(-y: Rt.Layout, -q: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, live: Hp.Live(y, q, max, r, g, new, old)) -> Sp.Regs.fit(y, r, new, old):
  ((_, (fit, _)), _) = live
  fit

# hp changes, and the cells with it. Each part goes by itself: a fact on both the
# registers and the largest memory would have Bend count its pages
def live.at(+y: Rt.Layout, q: Sp.Lim, +max: Nat, r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +a: Nat, +new2: List<&2, Sp.Spot>, +old2: List<&2, Sp.Spot>,
  live: Hp.Live(y, q, max, r, g, new, old), fit: Sp.Regs.fit(y, Hp.Regs.at(r, a), new2, old2)) -> Hp.Live(y, q, max, Hp.Regs.at(r, a), g, new2, old2):
  match q r live:
    case Sp.Lim.none{} Sp.Regs{_, _, _, _, _, _, _, _} Tuple{Tuple{_, Tuple{_, Tuple{e, Tuple{p, m}}}}, Tuple{Tuple{b, c}, x}}:
      (({==}, (fit, (e, (p, m)))), ((b, c), x))
    case Sp.Lim.most{_, _} Sp.Regs{_, _, _, _, _, _, _, _} Tuple{Tuple{_, Tuple{_, Tuple{e, Tuple{p, m}}}}, Tuple{Tuple{b, c}, x}}:
      (({==}, (fit, (e, (p, m)))), ((b, c), x))

def Hp.next(y, q, max, r, g, new, old, live, w):
  match q r live:
    case Sp.Lim.none{} Sp.Regs{_, _, _, _, _, _, _, _} Tuple{Tuple{_, Tuple{f, Tuple{e, Tuple{p, m}}}}, Tuple{Tuple{b, c}, x}}:
      (({==}, (f, (e, (p, m)))), ((b, c), x))
    case Sp.Lim.most{_, _} Sp.Regs{_, _, _, _, _, _, _, _} Tuple{Tuple{_, Tuple{f, Tuple{e, Tuple{p, m}}}}, Tuple{Tuple{b, c}, x}}:
      (({==}, (f, (e, (p, m)))), ((b, c), x))

def Hp.set.hp(m, r, g, a):
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

def Hp.set.next(m, r, g, w):
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

# where new cells go says which of the two modes holds
def small.yes(+y: Rt.Layout, r: Sp.Regs, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, h: Sp.Regs.in_nursery(y, r, new, old)) -> {Hp.Regs.is_small(y, r) == True{} : Bool}:
  match r:
    case Sp.Regs{+hp, +lim, _, _, _, _, _, _}:
      (e, _) = h
      %Equal.sym(Nat, lim, Rt.Layout.lim(y), e) : {Nat.is_eq(_, Rt.Layout.lim(y)) == True{} : Bool}
      K.eq.refl(Rt.Layout.lim(y))

def small.no(+y: Rt.Layout, +fine: Sp.Layout.fine(y), r: Sp.Regs, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, h: Sp.Regs.in_room(y, r, new, old)) -> {Hp.Regs.is_small(y, r) == False{} : Bool}:
  match r:
    case Sp.Regs{_, +lim, _, _, _, _, _, _}:
      (le, _) = h
      M.ne.gt(lim, Rt.Layout.lim(y), K.le.trans(1n+Rt.Layout.lim(y), Rt.Layout.old(y), lim, lim.lt(y, fine), le))

# hp moves up to a, with the cell of n words at hp, or none
def fit.move(+y: Rt.Layout, +fine: Sp.Layout.fine(y), r: Sp.Regs, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, h: Sp.Regs.fit(y, r, new, old), +a: Nat,
  +past: Sp.Le(Sp.Regs.hp(r), a), +room: Sp.Le(a, Hp.Regs.most(y, r))) -> Sp.Regs.fit(y, Hp.Regs.at(r, a), new, old):
  match r h:
    case Sp.Regs{+hp, +lim, _, _, +top, _, +end, _} Inl{Tuple{+e, Tuple{fn, Tuple{_, rest}}}}:
      Inl{(e, (fit.up(new, Rt.Layout.start(y), hp, a, fn, past),
        ((%lim.eq(y, fine) : Sp.Le(a, _); %e : Sp.Le(a, Nat.add(Rt.Layout.spare(y), _)); room : Sp.Le(a, Rt.Layout.old(y))), rest)))}
    case Sp.Regs{+hp, +lim, _, _, _, _, +end, _} Inr{Tuple{le, Tuple{e, Tuple{fo, Tuple{_, last}}}}}:
      Inr{(le, (e, (fit.up(old, Rt.Layout.old(y), hp, a, fo, past), (room, last))))}

def Hp.up(y, fine, q, max, r, g, new, old, live, a, past, room):
  live.at(y, q, max, r, g, new, old, a, new, old, live, fit.move(y, fine, r, new, old, live.fit(y, q, max, r, g, new, old, live), a, past, room))

def fit.cell(+y: Rt.Layout, +fine: Sp.Layout.fine(y), r: Sp.Regs, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +h: Sp.Regs.fit(y, r, new, old), +n: Nat, +some: Sp.Le(1n, n), +a: Nat,
  +past: Sp.Le(Nat.add(n, Sp.Regs.hp(r)), a), +room: Sp.Le(a, Hp.Regs.most(y, r))) ->
  Sp.Regs.fit(y, Hp.Regs.at(r, a), Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), n}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), n}, old)):
  match r h:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inl{in}:
      (e, (fn, (_, rest))) = in
      %Equal.sym(Bool, Hp.Regs.is_small(y, Sp.Regs{hp, lim, from, to, top, full, end, next}), True{}, small.yes(y, Sp.Regs{hp, lim, from, to, top, full, end, next}, new, old, in)) :
        Sp.Regs.fit(y, Sp.Regs{a, lim, from, to, top, full, end, next}, Hp.New.add(_, Sp.Spot{hp, n}, new), Hp.Old.add(_, Sp.Spot{hp, n}, old))
      Inl{(e, ((some, (past, fn)), ((%lim.eq(y, fine) : Sp.Le(a, _); %e : Sp.Le(a, Nat.add(Rt.Layout.spare(y), _)); room : Sp.Le(a, Rt.Layout.old(y))), rest)))}
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inr{in}:
      (le, (e, (fo, (_, last)))) = in
      %Equal.sym(Bool, Hp.Regs.is_small(y, Sp.Regs{hp, lim, from, to, top, full, end, next}), False{}, small.no(y, fine, Sp.Regs{hp, lim, from, to, top, full, end, next}, new, old, in)) :
        Sp.Regs.fit(y, Sp.Regs{a, lim, from, to, top, full, end, next}, Hp.New.add(_, Sp.Spot{hp, n}, new), Hp.Old.add(_, Sp.Spot{hp, n}, old))
      Inr{(le, (e, ((some, (past, fo)), (room, last))))}

def Hp.up.cell(y, fine, q, max, r, g, new, old, live, n, some, a, past, room):
  +small = Hp.Regs.is_small(y, r)
  live.at(y, q, max, r, g, new, old, a, Hp.New.add(small, Sp.Spot{Sp.Regs.hp(r), n}, new), Hp.Old.add(small, Sp.Spot{Sp.Regs.hp(r), n}, old), live,
    fit.cell(y, fine, r, new, old, live.fit(y, q, max, r, g, new, old, live), n, some, a, past, room))
