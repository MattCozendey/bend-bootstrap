# selection: the heap after a function of arrays
# ==============================================
#
# A function of arrays changes only the word for the memory of arrays, and the answers of
# the engine that are left. So the heap is live after it, and each word holds its tree.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Runtime/impl.bend as Rt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_mem.bend as M
import ../../Runtime/proofs/gc_write.bend as Wr
import ../../Runtime/proofs/gc_cells.bend as Gce
import ../../Runtime/proofs/arr_spec.bend as A
import ../../Runtime/proofs/arr_state.bend as As
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh

# The word 1 is in no cell
# ------------------------

def rest.apart(-a: Gc.Spot, -ps: List<&2, Gc.Spot>, -b: Nat, -n: Nat, -P: Data, h: Gc.And(P, Hp.Spots.apart(ps, b, n))) -> Hp.Spots.apart(ps, b, n):
  (_, r) = h
  r

def below.fit(+ps: List<&2, Gc.Spot>, +lo: Nat, +hi: Nat, +h: Gc.Spots.fit(ps, lo, hi), +a: Nat, +n: Nat, +t: Gc.Le(Nat.add(n, a), lo)) -> Hp.Spots.apart(ps, a, n):
  rest.apart(Gc.Spot{hi, 0n}, ps, a, n, Gc.Alt(Gc.Le(Nat.add(n, a), hi), Gc.Le(Nat.add(0n, hi), a)), Wr.mark.below(ps, lo, hi, h, a, n, t))

def start.two(+y: Rt.Layout, +fine: Gc.Layout.fine(y)) -> Gc.Le(2n, Rt.Layout.start(y)):
  K.le.trans(2n, 4n, Rt.Layout.start(y), {==}, Gce.start.four(y, fine))

def old.two(+y: Rt.Layout, +fine: Gc.Layout.fine(y)) -> Gc.Le(2n, Rt.Layout.old(y)):
  K.le.trans(2n, Rt.Layout.start(y), Rt.Layout.old(y), start.two(y, fine), K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)))

def Low(+new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>) -> Data:
  Gc.And(Hp.Spots.apart(new, 1n, 1n), Hp.Spots.apart(old, 1n, 1n))

def low(+y: Rt.Layout, +fine: Gc.Layout.fine(y), r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, fit: Gc.Regs.fit(y, r, new, old)) -> Low(new, old):
  match r fit:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inl{Tuple{_, Tuple{+fn, Tuple{_, Tuple{fo, _}}}}}:
      (below.fit(new, Rt.Layout.start(y), hp, fn, 1n, 1n, start.two(y, fine)), Wr.old.below(from, to, old, Rt.Layout.old(y), top, fo, 1n, 1n, old.two(y, fine)))
    case Gc.Regs{+hp, +lim, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{e, Tuple{fo, _}}}}:
      ((%Equal.sym(List<&2, Gc.Spot>, new, Nil{}, e) : Hp.Spots.apart(_, 1n, 1n); Unit{} : Hp.Spots.apart(new, 1n, 1n)), Wr.old.below(from, to, old, Rt.Layout.old(y), hp, fo, 1n, 1n, old.two(y, fine)))

# Words that stay
# ---------------

def keeps.put(+m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +f: Nt.Wd, apart: Low(new, old), refl: Hp.Keeps(m, new, old, m, new, old)) -> Hp.Keeps(m, new, old, Nt.Mem.put([f], m, 1n), new, old):
  (a, b) = apart
  (_, (_, (c, (d, _)))) = refl
  (Wr.same.put(new, m, [f], 1n, a), (Wr.same.put(old, m, [f], 1n, b), (c, (d, M.put.high([f], 2n, m, 1n, 2n, {==})))))

def keeps(+m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, apart: Low(new, old), only: As.Only(m, n)) -> Hp.Keeps(m, new, old, n, new, old):
  match only:
    case Inl{e}:
      %Equal.sym(List<&2, Nt.Wd>, n, m, e) : Hp.Keeps(m, new, old, _, new, old)
      Hp.keeps.refl(m, new, old)
    case Inr{Tuple{+f, e}}:
      %Equal.sym(List<&2, Nt.Wd>, n, Nt.Wds.set(m, Nt.Flat.at(), f), e) : Hp.Keeps(m, new, old, _, new, old)
      keeps.put(m, new, old, f, apart, Hp.keeps.refl(m, new, old))

# The heap after it
# -----------------

def grants(+y: Rt.Layout, q: Gc.Lim, +max: Nat, +oks: List<&2, Bool>, +ans: List<&2, Bool>, d: As.Drops(oks, ans), h: Gc.Lim.grants(y, q, max, oks)) -> Gc.Lim.grants(y, q, max, ans):
  match q h:
    case Gc.Lim.none{} _:
      Unit{}
    case Gc.Lim.most{+l, +m} Tuple{+e, le}:
      ((%e : As.Drops(_, ans); d), le)

def Here.mem(h: Ss.Here) -> List<&2, Nt.Wd>:
  match h:
    case Ss.Here{m, _, _, _, _}:
      m

# the state t is that of a heap k, where the flat arrays are xs
def After(+x: Ss.Fix, +h: Ss.Here, +t: Nt.State, +xs: List<&2, A.Blk>) -> Data:
  Hp.Ex(Ss.Here, k => Gc.And({t == Ss.Here.state(k) : Nt.State}, Gc.And(Ss.Here.live(x, k), Gc.And(Ss.Here.after(0n, h, k), Ah.Dir.of(Here.mem(k), xs)))))

def state.eq(+n: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +hs: List<&2, Nt.Wd>, +p: Nat, +p2: Nat, +a: Nat, +a2: Nat, +ans: List<&2, Bool>, e1: {hs == gs : List<&2, Nt.Wd>}, e2: {p2 == p : Nat}, e3: {a2 == a : Nat}) ->
  {Nt.State{n, hs, p2, a2, ans} == Nt.State{n, gs, p, a, ans} : Nt.State}:
  %Equal.sym(List<&2, Nt.Wd>, hs, gs, e1) : {Nt.State{n, _, p2, a2, ans} == Nt.State{n, gs, p, a, ans} : Nt.State}
  %Equal.sym(Nat, p2, p, e2) : {Nt.State{n, gs, _, a2, ans} == Nt.State{n, gs, p, a, ans} : Nt.State}
  %Equal.sym(Nat, a2, a, e3) : {Nt.State{n, gs, p, _, ans} == Nt.State{n, gs, p, a, ans} : Nt.State}
  {==}

def live.after(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +p: Nat, +a: Nat, +oks: List<&2, Bool>, +ans: List<&2, Bool>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, live: Hp.Live(y, q, max, r, Hp.Eng{p, a, oks}, new, old), d: As.Drops(oks, ans)) ->
  Hp.Live(y, q, max, r, Hp.Eng{p, a, ans}, new, old):
  (h, ((g, b), e)) = live
  (h, ((grants(y, q, a, oks, ans, d, g), b), e))

def goes.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Gc.Layout.fine(y), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +p: Nat, +a: Nat, +oks: List<&2, Bool>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +live: Hp.Live(y, q, max, r, Hp.Eng{p, a, oks}, new, old), +n: List<&2, Nt.Wd>, +hs: List<&2, Nt.Wd>, +p2: Nat, +a2: Nat, +ans: List<&2, Bool>, +ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +from: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max),
  +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), only: As.Only(m, n), e1: {hs == Gc.Regs.words(r) : List<&2, Nt.Wd>}, e2: {p2 == p : Nat}, e3: {a2 == a : Nat}, +d: As.Drops(oks, ans), +to: A.Flat.is(Nt.Mem.get(n, Nt.Flat.at()), xs, max), more: A.Dir.after(ds, xs)) ->
  After(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, Hp.Eng{p, a, oks}, new, old}, Nt.State{n, hs, p2, a2, ans}, xs):
  +g = {Hp.Eng{p, a, ans} : Hp.Eng}
  (Ss.Here{n, r, g, new, old}, (state.eq(n, Gc.Regs.words(r), hs, p, p2, a, a2, ans, e1, e2, e3),
    (Sh.live.in(y, q, max, st, ps, n, r, g, new, old, live.after(y, q, max, r, p, a, oks, ans, new, old, live, d), (xs, to)),
      (((keeps(m, n, new, old, low(y, fine, r, new, old, Wr.live.fit(y, q, max, r, Hp.Eng{p, a, oks}, new, old, live)), only), Inr{(ds, (xs, (Ah.dir.in(m, ds, max, most, from), (Ah.dir.in(n, xs, max, most, to), more))))}),
        (({==}, ({==}, d)), (Gc.Regs.hp(r), (Sh.regs.same(r), K.le.refl(Gc.Regs.hp(r)))))), Ah.dir.in(n, xs, max, most, to)))))

def goes.at(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Gc.Layout.fine(y), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +p: Nat, +a: Nat, +oks: List<&2, Bool>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +live: Hp.Live(y, q, max, r, Hp.Eng{p, a, oks}, new, old), t: Nt.State, +ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +from: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max),
  +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), mv: As.Moves(Nt.State{m, Gc.Regs.words(r), p, a, oks}, t), to: A.Flat.is(Nt.State.flat(t), xs, max), more: A.Dir.after(ds, xs)) -> After(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, Hp.Eng{p, a, oks}, new, old}, t, xs):
  match t mv:
    case Nt.State{+n, +hs, +p2, +a2, +ans} Tuple{only, Tuple{e1, Tuple{e2, Tuple{e3, d}}}}:
      goes.of(y, q, max, st, ps, fine, m, r, p, a, oks, new, old, live, n, hs, p2, a2, ans, ds, xs, from, most, only, e1, e2, e3, d, to, more)

def fix.max(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ss.Fix.max(Ss.Fix{y, q, max, st, ps}) == max : Nat}:
  {==}

# LAW: a function of arrays leaves such a heap
def goes(x: Ss.Fix, fine: Ss.Fix.fine(x), h: Ss.Here, live: Ss.Here.live(x, h), +t: Nt.State, +ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +from: A.Flat.is(Nt.Mem.get(Here.mem(h), Nt.Flat.at()), ds, Ss.Fix.max(x)),
  +most: Gc.Le(Ss.Fix.max(x), U32.to_nat(Gc.Pages.most())), mv: As.Moves(Ss.Here.state(h), t), to: A.Flat.is(Nt.State.flat(t), xs, Ss.Fix.max(x)), more: A.Dir.after(ds, xs)) -> After(x, h, t, xs):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, Hp.Eng{+p, +a, +oks}, +new, +old}:
      goes.at(y, q, max, st, ps, layout, m, r, p, a, oks, new, old, Sh.live.out(y, q, max, st, ps, m, r, Hp.Eng{p, a, oks}, new, old, live), t, ds, xs, from, (%fix.max(y, q, max, st, ps) : Gc.Le(_, U32.to_nat(Gc.Pages.most())); most), mv, to, more)
