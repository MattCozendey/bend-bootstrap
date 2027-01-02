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

def start.two(+y: Rt.Layout, +fine: Gc.Layout.fine(y)) -> Gc.Le(2n, Rt.Layout.start(y)):
  K.le.trans(2n, 4n, Rt.Layout.start(y), {==}, Gce.start.four(y, fine))

def old.two(+y: Rt.Layout, +fine: Gc.Layout.fine(y)) -> Gc.Le(2n, Rt.Layout.old(y)):
  K.le.trans(2n, Rt.Layout.start(y), Rt.Layout.old(y), start.two(y, fine), K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)))

def Low(+new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>) -> Data:
  Gc.And(Hp.Spots.apart(new, 1n, 1n), Hp.Spots.apart(old, 1n, 1n))

def low(+y: Rt.Layout, +fine: Gc.Layout.fine(y), r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, fit: Gc.Regs.fit(y, r, new, old)) -> Low(new, old):
  match r fit:
    case Gc.Regs{+hp, _, +from, +to, +top, _, _, _} Inl{Tuple{_, Tuple{+fn, Tuple{_, Tuple{fo, _}}}}}:
      ({\{Tuple: _ => r2 => r2; \{}} : @h2: Gc.And(Gc.Alt(Gc.Le(Nat.add(1n, 1n), hp), Gc.Le(Nat.add(0n, hp), 1n)), Hp.Spots.apart(new, 1n, 1n)) -> Hp.Spots.apart(new, 1n, 1n)}(Wr.mark.below(new, Rt.Layout.start(y), hp, fn, 1n, 1n, start.two(y, fine))), Wr.old.below(from, to, old, Rt.Layout.old(y), top, fo, 1n, 1n, old.two(y, fine)))
    case Gc.Regs{+hp, _, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{e, Tuple{fo, _}}}}:
      ((%Equal.sym(List<&2, Gc.Spot>, new, Nil{}, e) : Hp.Spots.apart(_, 1n, 1n); Unit{} : Hp.Spots.apart(new, 1n, 1n)), Wr.old.below(from, to, old, Rt.Layout.old(y), hp, fo, 1n, 1n, old.two(y, fine)))

def Here.mem(h: Ss.Here) -> List<&2, Nt.Wd>:
  match h:
    case Ss.Here{m, _, _, _, _}:
      m

# the state t is that of a heap k, where the flat arrays are xs
def After(+x: Ss.Fix, +h: Ss.Here, +t: Nt.State, +xs: List<&2, A.Blk>) -> Data:
  Hp.Ex(Ss.Here, k => Gc.And({t == Ss.Here.state(k) : Nt.State}, Gc.And(Ss.Here.live(x, k), Gc.And(Ss.Here.after(0n, h, k), Ah.Dir.of(Here.mem(k), xs)))))

def fix.max(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ss.Fix.max(Ss.Fix{y, q, max, st, ps}) == max : Nat}:
  {==}

# LAW: a function of arrays leaves such a heap
def goes(x: Ss.Fix, fine: Ss.Fix.fine(x), h: Ss.Here, +live: Ss.Here.live(x, h), +t: Nt.State, +ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +from: A.Flat.is(Nt.Mem.get(Here.mem(h), Nt.Flat.at()), ds, Ss.Fix.max(x)),
  +most: Gc.Le(Ss.Fix.max(x), U32.to_nat(Gc.Pages.most())), mv: As.Moves(Ss.Here.state(h), t), +to: A.Flat.is(Nt.State.flat(t), xs, Ss.Fix.max(x)), more: A.Dir.after(ds, xs)) -> After(x, h, t, xs):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, +_} Ss.Here{+m, +r, Hp.Eng{+p, +a, +oks}, +new, +old}:
      match t mv:
        case Nt.State{+n, +hs, +p2, +a2, +ans} Tuple{only, Tuple{e1, Tuple{e2, Tuple{e3, +d}}}}:
          +g = {Hp.Eng{p, a, ans} : Hp.Eng}
          (Ss.Here{n, r, g, new, old}, ((%Equal.sym(List<&2, Nt.Wd>, hs, Gc.Regs.words(r), e1) : {Nt.State{n, _, p2, a2, ans} == Nt.State{n, Gc.Regs.words(r), p, a, ans} : Nt.State}; %Equal.sym(Nat, p2, p, e2) : {Nt.State{n, Gc.Regs.words(r), _, a2, ans} == Nt.State{n, Gc.Regs.words(r), p, a, ans} : Nt.State}; %Equal.sym(Nat, a2, a, e3) : {Nt.State{n, Gc.Regs.words(r), p, _, ans} == Nt.State{n, Gc.Regs.words(r), p, a, ans} : Nt.State}; {==}), (Sh.live.in(y, q, max, st, ps, n, r, g, new, old, {\{Tuple: h3 => \{Tuple: \{Tuple: g2 => b2 => e4 => (h3, (({\{Gc.Lim.none: _ => Unit{}; \{Gc.Lim.most: _ => _ => \{Tuple: +e22 => le => ((%e22 : As.Drops(_, ans); d), le); \{}}; \{}}} : @q2: Gc.Lim -> @h2: Gc.Lim.grants(y, q2, a, oks) -> Gc.Lim.grants(y, q2, a, ans)}(q, g2), b2), e4)); \{}}; \{}}; \{}} : @live2: Hp.Live(y, q, max, r, Hp.Eng{p, a, oks}, new, old) -> Hp.Live(y, q, max, r, Hp.Eng{p, a, ans}, new, old)}(Sh.live.out(y, q, max, st, ps, m, r, Hp.Eng{p, a, oks}, new, old, live)), (xs, to)), ((({\{Inl: e => (%Equal.sym(List<&2, Nt.Wd>, n, m, e) : Hp.Keeps(m, new, old, _, new, old); Hp.keeps.refl(m, new, old)); \{Inr: \{Tuple: +f => e => (%Equal.sym(List<&2, Nt.Wd>, n, Nt.Wds.set(m, Nt.Flat.at(), f), e) : Hp.Keeps(m, new, old, _, new, old); {\{Tuple: a3 => b => \{Tuple: _ => \{Tuple: _ => \{Tuple: c => \{Tuple: d2 => _ => (Wr.same.put(new, m, [f], 1n, a3), (Wr.same.put(old, m, [f], 1n, b), (c, (d2, M.put.high([f], 2n, m, 1n, 2n, {==}))))); \{}}; \{}}; \{}}; \{}}; \{}} : @apart2: Low(new, old) -> @refl2: Hp.Keeps(m, new, old, m, new, old) -> Hp.Keeps(m, new, old, Nt.Mem.put([f], m, 1n), new, old)}(low(y, layout, r, new, old, Wr.live.fit(y, q, max, r, Hp.Eng{p, a, oks}, new, old, Sh.live.out(y, q, max, st, ps, m, r, Hp.Eng{p, a, oks}, new, old, live))), Hp.keeps.refl(m, new, old))); \{}}; \{}}} : @only2: As.Only(m, n) -> Hp.Keeps(m, new, old, n, new, old)}(only), Inr{(ds, (xs, (Ah.dir.in(m, ds, max, (%fix.max(y, q, max, st, ps) : Gc.Le(_, U32.to_nat(Gc.Pages.most())); most), from), (Ah.dir.in(n, xs, max, (%fix.max(y, q, max, st, ps) : Gc.Le(_, U32.to_nat(Gc.Pages.most())); most), to), more))))}), (({==}, ({==}, d)), (Gc.Regs.hp(r), (Sh.regs.same(r), K.le.refl(Gc.Regs.hp(r)))))), Ah.dir.in(n, xs, max, (%fix.max(y, q, max, st, ps) : Gc.Le(_, U32.to_nat(Gc.Pages.most())); most), to)))))
