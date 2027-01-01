# The collection of a stop, up to the function that comes
# =======================================================
#
# halted.end and collect.stop of ./stopped.bend, for the run up to its first jump (../../../../../Compiler/Native/proofs/leg.bend), with the rule of ../../../../../Compiler/Runtime/proofs/wide_seen.bend: so the run is a part of a hop, which Ways.law takes. far: whether the host has put more pages already (../lane_far.bend).

import Base
import ../../../../../Compiler/Runtime/proofs/lane_stopped.bend as Me0
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/lane_gather.bend as G
import ../../../../../Compiler/Runtime/proofs/lane_halted.bend as Hd
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/gc_reserve.bend as Rs
import ../../../../../Compiler/Runtime/proofs/lane_collect.bend as C
import ../../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_collect.bend as Cl
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gw9
import ../seen_far/plain_lane_start.bend as Ls0
import ../lane_far.bend as Fa
import ./stopped.bend as So0

# the rule of the run: that of the stop, and its piece has the most pages of g
def Side(+own9: Gw9.Wide, +w: Nat, +g: Hp.Eng) -> Data:
  Sp.And(So0.All(Gw9.low(own9), w), {Gw9.Wide.pg(own9) == Hp.Eng.max(g) : Nat})

def halted.end(+own9: Gw9.Wide, +far: Maybe<&2, Nat>, +ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +halted: Me0.Halted(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top), +spared: Me0.Spared(ex, y, a, z, w, start, hp, top), +la: Me0.Lasting(ex, o, G.Most(g)), +sk9: Side(own9, w, g), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g)) ->
  Ls0.Finished(own9, far, y, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), ex, fs, w, x, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, ws, xs, zs, a, f, ds):
  Ls0.reserved.end(own9, far, k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), ex, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, So0.given.of(Gw9.low(own9), ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted, L.fst(So0.All(Gw9.low(own9), w), {Gw9.Wide.pg(own9) == Hp.Eng.max(g) : Nat}, sk9)), has, fo, f, steps, Rs.Pre{hp, top}, Me0.pre.of(ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted), So0.reserved(Gw9.low(own9), ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted), Me0.order.of(ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted),
    +h => +end1 => +up => +ro => So0.tidies(Gw9.low(own9), ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted, h, end1, up, spared, la, ro, L.fst(So0.All(Gw9.low(own9), w), {Gw9.Wide.pg(own9) == Hp.Eng.max(g) : Nat}, sk9)), Me0.told.of(ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted, spared), (So0.side.of(Gw9.low(own9), w, ks, start, Nat.add(Rt.Layout.spare(y), lim), o, L.fst(So0.All(Gw9.low(own9), w), {Gw9.Wide.pg(own9) == Hp.Eng.max(g) : Nat}, sk9)), L.snd(So0.All(Gw9.low(own9), w), {Gw9.Wide.pg(own9) == Hp.Eng.max(g) : Nat}, sk9)))

def collect.stop(+own9: Gw9.Wide, +far: Maybe<&2, Nat>, +ps: Me0.Spots(), +on: Bool, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, +f: Nt.Fn,
  +asks: C.Asks(y, Hd.None(), fs, Sp.Tree.count(xs), x, a, zs), +place: Me0.Place(y, start, lim, o, z, gp, ks, us, w, G.Most(g)), +fits: Me0.Fits(y, start, lim, o, z, gp, hp0, l, top0, end, next, new, old, hp, top), +state: C.State(y, Hd.None(), ks, w, x, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, xs, zs),
  +arrays: C.Arrays(m, g, xs, zs, ds), +cp: Sh.Cells(ps), +op: Sm.Spots.out(ps, start, hp, top), +ap: Hp.Spots.apart(ps, w, Rl.Watch.back()), +la: Me0.Lasting(Me0.Aim(y, a, z, top, ps, on), o, G.Most(g)), +sk9: Side(own9, w, g), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g)) ->
  Ls0.Finished(own9, far, y, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), Me0.Aim(y, a, z, top, ps, on), fs, w, x, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, ws, xs, zs, a, f, ds):
  halted.end(own9, far, Me0.Aim(y, a, z, top, ps, on), Cl.Steps.of(g), y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, f, Cl.steps.of(g), (asks, (place, (fits, (state, (arrays, Cl.much.of(g)))))), ({==}, (cp, (op, ap))), la, sk9, has, fo)
