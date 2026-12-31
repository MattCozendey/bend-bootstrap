# sim_flat.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/impl.bend as Rt
import ../../../../Shared/proofs/kit.bend as K
import ../../../Runtime/proofs/gc_alive.bend as Al
import ../sim_flat.bend as Me9
import ./sim_spec.bend as SsQ
import ../../../Runtime/proofs/arr_spec.bend as A
import ../sim_spec.bend as Ss
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../../../Runtime/proofs/arr_state.bend as As
import ./sim_heap.bend as ShQ
import ../../../Flow/impl.bend as Fl
import ../sim_heap.bend as Sh
import ../../../Flow/spec.bend as Fs

def start.two(+y: Rt.Layout, +fine: Al.Fine(y)) -> Gc.Le(2n, Rt.Layout.start(y)):
  K.le.trans(2n, 4n, Rt.Layout.start(y), {==}, Al.start.four(y, fine))

def low(+y: Rt.Layout, +top: Nat, +fine: Al.Fine(y), +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, fit: Al.Fit(y, top, r, new, old)) -> Me9.Low(new, old):
  Al.below(y, top, r, new, old, fit, 1n, 1n, start.two(y, fine))

def After(+x: Ss.Fix, +h: Ss.Here, +t: Nt.State, +xs: List<&2, A.Blk>) -> Data:
  Hp.Ex(Ss.Here, k => Gc.And({t == Ss.Here.state(k) : Nt.State}, Gc.And(SsQ.Here.live(x, k), Gc.And(Ss.Here.after(0n, h, k), Ah.Dir.of(Me9.Here.mem(k), xs)))))

def live.after(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +p: Nat, +a: Nat, +oks: List<&2, Bool>, +ans: List<&2, Bool>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, live: Al.Alive(y, q, max, r, Hp.Eng{p, a, oks}, new, old), d: As.Drops(oks, ans)) ->
  Al.Alive(y, q, max, r, Hp.Eng{p, a, ans}, new, old):
  (h, (c, ((g, b), e))) = live
  (h, (c, ((Me9.grants(y, q, a, oks, ans, d, g), b), e)))

def goes.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Al.Fine(y), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +p: Nat, +a: Nat, +oks: List<&2, Bool>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +live: Al.Alive(y, q, max, r, Hp.Eng{p, a, oks}, new, old), +n: List<&2, Nt.Wd>, +hs: List<&2, Nt.Wd>, +p2: Nat, +a2: Nat, +ans: List<&2, Bool>, +ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +from: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max),
  +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), only: As.Only(m, n), e1: {hs == Gc.Regs.words(r) : List<&2, Nt.Wd>}, e2: {p2 == p : Nat}, e3: {a2 == a : Nat}, +d: As.Drops(oks, ans), +to: A.Flat.is(Nt.Mem.get(n, Nt.Flat.at()), xs, max), more: A.Dir.after(ds, xs)) ->
  After(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, Hp.Eng{p, a, oks}, new, old}, Nt.State{n, hs, p2, a2, ans}, xs):
  +g = {Hp.Eng{p, a, ans} : Hp.Eng}
  (Ss.Here{n, r, g, new, old}, (Me9.state.eq(n, Gc.Regs.words(r), hs, p, p2, a, a2, ans, e1, e2, e3),
    (ShQ.live.in(y, q, max, st, ps, n, r, g, new, old, live.after(y, q, max, r, p, a, oks, ans, new, old, live, d), (xs, to)),
      (((Me9.keeps(m, n, new, old, low(y, Al.Top(Hp.Eng{p, a, oks}), fine, r, new, old, Al.fit(y, q, max, r, Hp.Eng{p, a, oks}, new, old, live)), only), Inr{(ds, (xs, (Ah.dir.in(m, ds, max, most, from), (Ah.dir.in(n, xs, max, most, to), more))))}),
        (({==}, ({==}, d)), (Gc.Regs.hp(r), (Sh.regs.same(r), K.le.refl(Gc.Regs.hp(r)))))), Ah.dir.in(n, xs, max, most, to)))))

def goes.at(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Al.Fine(y), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +p: Nat, +a: Nat, +oks: List<&2, Bool>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +live: Al.Alive(y, q, max, r, Hp.Eng{p, a, oks}, new, old), t: Nt.State, +ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +from: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max),
  +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), mv: As.Moves(Nt.State{m, Gc.Regs.words(r), p, a, oks}, t), to: A.Flat.is(Nt.State.flat(t), xs, max), more: A.Dir.after(ds, xs)) -> After(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, Hp.Eng{p, a, oks}, new, old}, t, xs):
  match t mv:
    case Nt.State{+n, +hs, +p2, +a2, +ans} Tuple{only, Tuple{e1, Tuple{e2, Tuple{e3, d}}}}:
      goes.of(y, q, max, st, ps, fine, m, r, p, a, oks, new, old, live, n, hs, p2, a2, ans, ds, xs, from, most, only, e1, e2, e3, d, to, more)

def goes(x: Ss.Fix, fine: SsQ.Fix.fine(x), h: Ss.Here, live: SsQ.Here.live(x, h), +t: Nt.State, +ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +from: A.Flat.is(Nt.Mem.get(Me9.Here.mem(h), Nt.Flat.at()), ds, Ss.Fix.max(x)),
  +most: Gc.Le(Ss.Fix.max(x), U32.to_nat(Gc.Pages.most())), mv: As.Moves(Ss.Here.state(h), t), to: A.Flat.is(Nt.State.flat(t), xs, Ss.Fix.max(x)), more: A.Dir.after(ds, xs)) -> After(x, h, t, xs):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, Hp.Eng{+p, +a, +oks}, +new, +old}:
      goes.at(y, q, max, st, ps, layout, m, r, p, a, oks, new, old, ShQ.live.out(y, q, max, st, ps, m, r, Hp.Eng{p, a, oks}, new, old, live), t, ds, xs, from, (%Me9.fix.max(y, q, max, st, ps) : Gc.Le(_, U32.to_nat(Gc.Pages.most())); most), mv, to, more)
