# What Halt begins on
# ===================
#
# The state at the call of a first lane, as Halt needs it (Cells.have and Call.have of ./lanes_halts_assemble.bend), on the buffers with the cap word set to zero (./lanes_halts_cap.bend).

import Base
import ../../Machine/proofs/group.bend as Gp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/rel.bend as Lr
import ./lanes_words.bend as Lw
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ./lanes_state.bend as S
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_next_call.bend as Nc
import ./lanes_home_kept.bend as Hk
import ./lanes_ground.bend as E
import ./lanes_ground_turn.bend as Gt
import ./lanes_next_notes.bend as Nn
import ./lanes_watch.bend as Wa
import ./lanes_make_numbers.bend as Mn
import ./lanes_due_places.bend as Dp
import ./lanes_enter_links.bend as Lk
import ./lanes_halts_near.bend as Ne
import ./lanes_halts_move.bend as Mv
import ./lanes_halt_settle.bend as Hz
import ./lanes_next_view.bend as Nv2
import ./lanes_rest_join.bend as Rj
import ./lanes_halt_text.bend as Hh
import ./lanes_halt_state.bend as Hst
import ./lanes_halt_start.bend as Hs
import ./lanes_halts_assemble.bend as As
import ./lanes_halts_memory.bend as Om
import ./lanes_halts_cap.bend as Cp
import ./lanes_halts_here.bend as He
import ./lanes_shows_word.bend as Lsw
import ./lanes_saves_on.bend as So
import ./lanes_halts_same.bend as Sa
import ./lanes_halts_check.bend as Hc
import ./lanes_memory.bend as Em

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Lanes() -> Data:
  List<&2, S.Lane>

# The buffers
# -----------

def both.back(n: Nat, +i: Nat, +u: Bs(), +v: Bs(), h: S.Words.both(n, u, 0, i, v, 0, i)) -> S.Words.both(n, v, 0, i, u, 0, i):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{e, r}:
      (Equal.sym(Mu(), Me.Read(u, 0, Gr.U(Nat.add(i, p))), Me.Read(v, 0, Gr.U(Nat.add(i, p))), e), both.back(p, i, u, v, r))

def both.then(n: Nat, +i: Nat, +u: Bs(), +v: Bs(), +w: Bs(), a: S.Words.both(n, u, 0, i, v, 0, i), b: S.Words.both(n, v, 0, i, w, 0, i)) -> S.Words.both(n, u, 0, i, w, 0, i):
  match n a b:
    case 0n _ _:
      Unit{}
    case 1n++p Tuple{e, r} Tuple{f, s}:
      (Equal.trans(Mu(), Me.Read(u, 0, Gr.U(Nat.add(i, p))), Me.Read(v, 0, Gr.U(Nat.add(i, p))), Me.Read(w, 0, Gr.U(Nat.add(i, p))), e, f), both.then(p, i, u, v, w, r, s))

# the words of the machine, in what the first lane sees
def view.low(n: Nat, +two: Nat, +v: Bs(), +bw: Bs(), +hn: Gc.Le(n, 48n), +sz: So.Sized(two, v), +h: S.View.of(bw, 0n, two, v)) -> S.Words.both(n, v, 0, 16n, bw, 0, 16n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (Sa.seen(two, bw, v, 16n+p, Sa.low.in(two, v, 16n+p, hn, sz), h), view.low(p, two, v, bw, K.le.trans(p, 1n+p, 48n, K.le.right(1n, p), hn), sz, h))

# from the words that a call stands on to the real ones
def ctl.call(+two: Nat, +u: Bs(), +v: Bs(), +bw: Bs(), +sz: So.Sized(two, v), +vw: S.View.of(bw, 0n, two, v), h: S.Words.both(Nat.sub(Gp.Slice.links(two), 16n), u, 0, 16n, v, 0, 16n)) -> Ne.Ctl(u, bw):
  +n = Nat.sub(Gp.Slice.links(two), 16n)
  both.then(48n, 16n, bw, v, u, both.back(48n, 16n, v, bw, view.low(48n, two, v, bw, {==}, sz, vw)), both.back(48n, 16n, u, v, Nv2.less(n, 48n, u, 0, 16n, v, 0, 16n, Nv2.mono(16n, 64n, Gp.Slice.links(two), Lsw.links.low(Gp.Slice.links(two), So.links.of(two, v, sz))), h)))

def space(+n: Lr.Nums, +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +v: Bs(), +u: Bs(), +e: Ne.Ctl(v, u), h: S.Space.at(n, v, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds))) -> S.Space.at(n, u, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)):
  ((b1, (b2, (b3, (b4, (b5, (b6, (b7, (b8, _)))))))), (a2, (a3, (a4, (a5, a6))))) = h
  ((Ne.has(n, Nt.Wd.adr{hp}, 8n, v, u, Ne.ctl(v, u, 0n, {==}, e), Ne.ctl(v, u, 1n, {==}, e), b1), (Ne.has(n, Nt.Wd.adr{l}, 9n, v, u, Ne.ctl(v, u, 2n, {==}, e), Ne.ctl(v, u, 3n, {==}, e), b2), (Ne.has(n, from, 10n, v, u, Ne.ctl(v, u, 4n, {==}, e), Ne.ctl(v, u, 5n, {==}, e), b3), (Ne.has(n, to, 11n, v, u, Ne.ctl(v, u, 6n, {==}, e), Ne.ctl(v, u, 7n, {==}, e), b4), (Ne.has(n, Nt.Wd.adr{top}, 12n, v, u, Ne.ctl(v, u, 8n, {==}, e), Ne.ctl(v, u, 9n, {==}, e), b5), (Ne.has(n, Nt.Wd.adr{full}, 13n, v, u, Ne.ctl(v, u, 10n, {==}, e), Ne.ctl(v, u, 11n, {==}, e), b6), (Ne.has(n, Nt.Wd.adr{end}, 14n, v, u, Ne.ctl(v, u, 12n, {==}, e), Ne.ctl(v, u, 13n, {==}, e), b7), (Ne.has(n, next, 15n, v, u, Ne.ctl(v, u, 14n, {==}, e), Ne.ctl(v, u, 15n, {==}, e), b8), Unit{})))))))),
    (Ne.has(n, Nt.Wd.adr{start}, 20n, v, u, Ne.ctl(v, u, 24n, {==}, e), Ne.ctl(v, u, 25n, {==}, e), a2), (Ne.has(n, Nt.Wd.adr{od}, 21n, v, u, Ne.ctl(v, u, 26n, {==}, e), Ne.ctl(v, u, 27n, {==}, e), a3), (Ne.has(n, Nt.Wd.num{0n}, 22n, v, u, Ne.ctl(v, u, 28n, {==}, e), Ne.ctl(v, u, 29n, {==}, e), a4), (Ne.has(n, Nt.Wd.adr{lim}, 25n, v, u, Ne.ctl(v, u, 34n, {==}, e), Ne.ctl(v, u, 35n, {==}, e), a5), Ne.has(n, Nt.Wd.adr{base}, 27n, v, u, Ne.ctl(v, u, 38n, {==}, e), Ne.ctl(v, u, 39n, {==}, e), a6))))))

# The cells
# ---------

def old.start(+bk: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +c: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +d: Ss.Call, +bw: Bs(), +mo: U32, h: N.Check.now(N.Prog{bk, nn, y, tp, two, ms}, fx, S.Cells{c, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}, bw, mo, Some{d})) -> Gc.Le(Rt.Layout.old(y), start):
  (+b, (+at, (+kp, _))) = h
  +g = {N.Prog{bk, nn, y, tp, two, ms} : N.Prog}
  +ss = {Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest} : Lanes()}
  +r = {Gc.Regs{hp, l, from, to, top, full, end, next} : Gc.Regs}
  K.le.trans(Rt.Layout.old(y), b, start, Gt.held.old(g, fx, c, bw, d, b, E.held(g, fx, c, ks, notes, ss, bw, d, b, at)),
    Hc.start.past(start, lim, base, od, r, S.Lay{new, olds}, rest, b, K.p2.fst(N.Spaces.past(ss, b), Hp.Spots.apart(List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, y)), Rt.Layout.old(y), Nat.sub(b, Rt.Layout.old(y))), Hc.past.of(y, d, b, mo, c, ks, notes, ss, kp))))

def real.of(+y: Rt.Layout, +d: Ss.Call, +b: Nat, +m: U32, cs: S.Cells, h: N.Check.kept(y, Some{d}, b, m, cs)) -> N.Shown.real(Se.Cells.shown(cs), y):
  match cs h:
    case S.Cells{_, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{r, _}}}}:
      r

def shown.real(+bk: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +c: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +d: Ss.Call, +bw: Bs(), +mo: U32, h: N.Check.now(N.Prog{bk, nn, y, tp, two, ms}, fx, S.Cells{c, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}, bw, mo, Some{d})) -> N.Shown.real(ks, y):
  (+b, (_, (+kp, _))) = h
  real.of(y, d, b, mo, S.Cells{c, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}, kp)

def link.to(+two: Nat, +a: Nat, +bw: Bs(), +i: U32, +x: U32, +t: Cp.Can(a, bw), h: S.Link.is(bw, two, i, x)) -> S.Link.is(Cp.Out(a, bw), two, i, x):
  Equal.trans(Mu(), S.Link(Cp.Out(a, bw), two, i), S.Link(bw, two, i), Some{x}, Cp.low(a, bw, U32.add(Gr.U(Gp.Slice.links(two)), i), t), h)

def class.to(+two: Nat, +a: Nat, +bw: Bs(), +t: Cp.Can(a, bw), h: N.Class.now(bw, two)) -> N.Class.now(Cp.Out(a, bw), two):
  (+c, (+x, y)) = h
  (c, (link.to(two, a, bw, G.At.class(), c, t, x), y))

def pieces.to(+two: Nat, +a: Nat, +bw: Bs(), +m: U32, +p: U32, +k: U32, +c: U32, +cs: S.Cells, +t: Cp.Can(a, bw), h: N.Pieces.are(bw, two, m, p, k, c, cs)) -> N.Pieces.are(Cp.Out(a, bw), two, m, p, k, c, cs):
  match h:
    case Inl{Tuple{x, Tuple{y, Tuple{z, Tuple{w, r}}}}}:
      Inl{(x, (link.to(two, a, bw, G.At.base(), p, t, y), (link.to(two, a, bw, G.At.many(), k, t, z), (link.to(two, a, bw, G.At.class(), c, t, w), r))))}
    case Inr{x}:
      Inr{x}

def hears.to(+two: Nat, +a: Nat, +bw: Bs(), +m: U32, +p: U32, +k: U32, +c: U32, cs: S.Cells, +t: Cp.Can(a, bw), h: Hh.Hears(bw, two, m, cs, p, k, c)) -> Hh.Hears(Cp.Out(a, bw), two, m, cs, p, k, c):
  match cs h:
    case S.Cells{_, _, _, _} Tuple{+us, Tuple{+used, Tuple{+aw, Tuple{x, Tuple{y, r}}}}}:
      (us, (used, (aw, (link.to(two, a, bw, G.At.used(), used, t, x), (link.to(two, a, bw, G.At.away.now(), aw, t, y), r)))))

# LEMMA
def cells(+bk: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +c: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +d: Ss.Call, +bw: Bs(), +mo: U32, +p: U32, +n1: U32, +cl: U32, +la: Hst.Laid(y), +ns: Mn.Near(start), +t: Cp.Can(He.Cap(base), bw), fi: S.Cells.fine(y, S.Cells{c, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}), or: N.Spaces.order(Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, y),
  +ck: N.Check.now(N.Prog{bk, nn, y, tp, two, ms}, fx, S.Cells{c, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}, bw, mo, Some{d}), pg: N.Spaces.pages(Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, y), +li: N.Root.limits(Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, y, fx, Some{d}), co: N.Class.now(bw, two), pi: N.Pieces.are(bw, two, mo, p, n1, cl, S.Cells{c, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}), he: Hh.Hears(bw, two, mo, S.Cells{c, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}, p, n1, cl)) -> As.Cells.have(y, c, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, d, Cp.Out(He.Cap(base), bw), mo, p, n1, cl):
  +bu = Cp.Out(He.Cap(base), bw)
  +r = {Gc.Regs{hp, l, from, to, top, full, end, next} : Gc.Regs}
  +os = {old.start(bk, nn, y, tp, two, ms, fx, c, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, d, bw, mo, ck) : Gc.Le(Rt.Layout.old(y), start)}
  +bb = {As.based(y, base, K.p2.fst({base == Rt.Layout.start(y) : Nat}, Em.First(fx, Some{d}, r), li), la) : Gc.And(Gc.Le(964n, base), Gc.Le(base, Rt.Layout.old(y)))}
  +lo = {K.p2.fst(Gc.Le(964n, base), Gc.Le(base, Rt.Layout.old(y)), bb) : Gc.Le(964n, base)}
  +hi = {K.p2.snd(Gc.Le(964n, base), Gc.Le(base, Rt.Layout.old(y)), bb) : Gc.Le(base, Rt.Layout.old(y))}
  ((fi, (or, (pg, li))), ((Mv.check(N.Prog{bk, nn, y, tp, two, ms}, fx, c, ks, notes, start, lim, base, od, r, S.Lay{new, olds}, rest, bw, bu, mo, d, Cp.links(Gt.Marks(), He.Cap(base), bw, two, t), Ne.ups(bw, bu, Cp.ctl(He.Cap(base), bw, t)),
    Cp.regions(y, He.Cap(base), bw, start, ns, He.cap.low(base, Rt.Layout.old(y), K.le.trans(960n, 964n, base, {==}, lo), hi), os, t), ck), shown.real(bk, nn, y, tp, two, ms, fx, c, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, d, bw, mo, ck)),
    (class.to(two, He.Cap(base), bw, t, co), (pieces.to(two, He.Cap(base), bw, mo, p, n1, cl, S.Cells{c, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}, t, pi), hears.to(two, He.Cap(base), bw, mo, p, n1, cl, S.Cells{c, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}, t, he)))))
