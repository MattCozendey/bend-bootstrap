# The way back as passes of the shader
# ====================================
#
# The first lane at the stage 11 (Backs of ./lanes_lane.bend): 1 + p passes on its slice take the parked place back. LEMMA whole joins the two things that are known of their end, which is one run: Home of ./lanes_place_slice.bend, what is
# in the slice and in the cells, and Waiting (`arrives` of ./lanes_back_arrives.bend), what the state says of a lane at its call beside.

import Base
import ../../Shader/proofs/code.bend as C
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/park_among.bend as Am
import ../../Machine/proofs/park_away.bend as Aw
import ../../Machine/proofs/park_back.bend as Bk
import ../../Machine/proofs/park_home.bend as Ho
import ../../Machine/proofs/park_kept.bend as Pt
import ../../Machine/proofs/park_out.bend as Po
import ../../Machine/proofs/park_pass.bend as Pp
import ../../Machine/proofs/park_regs.bend as Re
import ../../Machine/proofs/park_round.bend as Ro
import ../../Machine/proofs/park_rows.bend as Pr
import ../../Machine/proofs/park_show.bend as Sw
import ../../Machine/proofs/park_top.bend as Tq
import ../../Machine/proofs/park_turn.bend as Tu
import ../../Machine/proofs/park_twin.bend as Tw
import ../../Machine/proofs/park_whole.bend as Pk
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/passes_step.bend as Ps
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Machine/proofs/stores.bend as St
import ../../Link/proofs/rel.bend as Lr
import ../../Code/impl.bend as Cd
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_show.bend as Shw
import ./lanes_watch.bend as Wa
import ./lanes_note_law.bend as Nl
import ./lanes_stack.bend as Sk
import ./lanes_clean_code.bend as Cc
import ./lanes_atop.bend as At
import ./lanes_back_last.bend as La
import ./lanes_back_clean.bend as Cn
import ./lanes_back_place.bend as Bp
import ./lanes_enter_control.bend as Ec
import ./lanes_top.bend as Tp
import ./lanes_steps.bend as T
import ./lanes_now.bend as Nw
import ./lanes_places.bend as Pl
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_sees.bend as Se
import ./lanes_topped.bend as Td2
import ./lanes_back_memory.bend as Bm
import ./lanes_waiting.bend as Wt
import ./lanes_back_top.bend as Tb
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Link/proofs/state.bend as Ls
import ./lanes_back_waits.bend as Bw
import ./lanes_looks.bend as Lk
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_park_slice.bend as Pls
import ./lanes_place_slice.bend as Hs
import ./lanes_back_arrives.bend as Av

def Vals() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

# the lane waits, with a memory of now. x: how many words a collection may keep
def Waits(+es: List<&2, S.Entry>, +id: Nat, +gs: S.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +b: Nat, +qg: Nat, +ks: H.Spots(), +m1: H.Mem(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +zs: Vals(), +d: Mm.Buffers) -> Data:
  Hp.Ex(Nat, x => Gc.And(Gc.Le(x, 24n), Wt.Waiting(None{}, es, id, gs, zs, d, n, ms, two, S.Cells{Bm.Now(qg, b, 1n+Bw.Len(es), x, ks, m1), ks, notes, ss}, s)))

def waits.of(+es: List<&2, S.Entry>, +id: Nat, +gs: S.Frames(), +ws: Vals(), +w: Mm.Buffers, +xs: Vals(), +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +b: Nat, +qg: Nat, +ks: H.Spots(), +m1: H.Mem(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +zs: Vals(), +d: Mm.Buffers, +run: {Me.Code.run(G.Park.pass(), 0, 0, 0, ws, w) == Some{Me.St{zs, d}} : End()},
  h: Av.Arrived(es, id, gs, ws, w, xs, n, ms, two, b, qg, ks, m1, notes, ss, s)) -> Waits(es, id, gs, n, ms, two, b, qg, ks, m1, notes, ss, s, zs, d):
  (+ys, (+e, (+run2, +wt))) = h
  +x = At.Keep(xs)
  +same = {K.some.inj(Me.St, Me.St{ys, e}, Me.St{zs, d}, Equal.trans(End(), Some{Me.St{ys, e}}, Me.Code.run(G.Park.pass(), 0, 0, 0, ws, w), Some{Me.St{zs, d}}, Equal.sym(End(), Me.Code.run(G.Park.pass(), 0, 0, 0, ws, w), Some{Me.St{ys, e}}, run2), run)) : {Me.St{ys, e} == Me.St{zs, d} : Me.St}}
  (x, (Td2.keep.few(Td2.Alone(T.D(xs, G.Me()), T.D(xs, G.Mode()))),
    (%Equal.cong(Me.St, Vals(), z => C.St.vs(z), Me.St{ys, e}, Me.St{zs, d}, same) : Wt.Waiting(None{}, es, id, gs, _, d, n, ms, two, S.Cells{Bm.Now(qg, b, 1n+Bw.Len(es), x, ks, m1), ks, notes, ss}, s);
      (%Equal.cong(Me.St, Mm.Buffers, z => C.St.bs(z), Me.St{ys, e}, Me.St{zs, d}, same) : Wt.Waiting(None{}, es, id, gs, ys, _, n, ms, two, S.Cells{Bm.Now(qg, b, 1n+Bw.Len(es), x, ks, m1), ks, notes, ss}, s); wt))))

# what the last pass leaves. u: the buffers of the lane as it parked, v: the view of its slice as the way back began
def Back(+es: List<&2, S.Entry>, +id: Nat, +gs: S.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +b: Nat, +rs: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +u: Mm.Buffers, +v: Mm.Buffers, +qg: Nat, +ks: H.Spots(), +m1: H.Mem(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +zs: Vals(), +d: Mm.Buffers) -> Type:
  +k = {1n+Bw.Len(es) : Nat}
  Hs.Home(two, Nat.add(960n, b), Sk.Slots(b), Sk.Slots(b), k, Gr.U(k), Gr.U(k), rs, fp, al, ac, pc, u, v, zs, d) & Waits(es, id, gs, n, ms, two, b, qg, ks, m1, notes, ss, s, zs, d)

def last(+es: List<&2, S.Entry>, +id: Nat, +gs: S.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +b: Nat, +rs: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +u: Mm.Buffers, +v: Mm.Buffers, +qg: Nat, +ks: H.Spots(), +m1: H.Mem(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +ws: Vals(), +w: Mm.Buffers, +xs: Vals(),
  a: Av.Arrived(es, id, gs, ws, w, xs, n, ms, two, b, qg, ks, m1, notes, ss, s), h: Pls.Last(ws, w, zs => d => Hs.Home(two, Nat.add(960n, b), Sk.Slots(b), Sk.Slots(b), 1n+Bw.Len(es), Gr.U(1n+Bw.Len(es)), Gr.U(1n+Bw.Len(es)), rs, fp, al, ac, pc, u, v, zs, d))) ->
  Pls.Last(ws, w, zs => d => Back(es, id, gs, n, ms, two, b, rs, fp, al, ac, pc, u, v, qg, ks, m1, notes, ss, s, zs, d)):
  (+zs, (+d, (+run, g))) = h
  (zs, (d, (run, (g, waits.of(es, id, gs, ws, w, xs, n, ms, two, b, qg, ks, m1, notes, ss, s, zs, d, run, a)))))

# what every pass finds in the variables
def Runs(+two: Nat) -> Le.Sets():
  [Le.Known{Ma.Run(), 1}, Le.Known{Ma.Two(), Gr.U(two)}, Le.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, Le.Known{G.On(), 1}]

def turning(+two: Nat, +ws: Vals(), h: Le.Has.all(Runs(two), ws)) -> Le.Has.all(Ho.Turning(two), ws):
  (a, (b, (c, _))) = h
  (a, (b, (c, Unit{})))

def is.on(+two: Nat, +ws: Vals(), h: Le.Has.all(Runs(two), ws)) -> S.Vars.has(ws, G.On(), 1):
  (_, (_, (_, (x, _)))) = h
  x

# the passes of ./lanes_park_slice.bend with fewer names
def less(+p: Nat, +two: Nat, +a: Nat, +v: Mm.Buffers, +c1: Nat, +ws: Vals(), +w: Mm.Buffers, h: Am.At(p, False{}, two, a, Runs(two), 0n, v, v, c1, ws, w)) -> Am.At(p, False{}, two, a, Ho.Turning(two), 0n, v, v, c1, ws, w):
  (e, (g, (n, (u, r)))) = h
  (e, (g, (n, (turning(two, ws, u), r))))

def on.of(+p: Nat, +two: Nat, +a: Nat, +v: Mm.Buffers, +c1: Nat, +ws: Vals(), +w: Mm.Buffers, h: Am.At(p, False{}, two, a, Runs(two), 0n, v, v, c1, ws, w)) -> S.Vars.has(ws, G.On(), 1):
  (_, (_, (_, (u, _)))) = h
  is.on(two, ws, u)

def begins(+p: Nat, +two: Nat, +a: Nat, +v: Mm.Buffers, +c1: Nat, +ws: Vals(), +w: Mm.Buffers, +ew: {w == Pp.Moved(Ro.Words(p), False{}, two, a, 0n, v) : Mm.Buffers}, +h: Am.At(p, False{}, two, a, Ho.Turning(two), 0n, v, v, c1, ws, w)) -> Tb.Begins(p, two, a, Ho.Turning(two), v, c1, ws, w):
  (_, (_, (_, (u, r)))) = h
  (h, (ew, (u, r)))

# LEMMA whole. start: where the slice of the lane begins, bs: the buffers when the way back begins, v: the view of the slice then, q0: any word of control
def whole(+p: Nat, +start: U32, +size: Nat, +bs: Mm.Buffers, +q0: U32, +two: Nat, +a: Nat, +b: Nat, +es: List<&2, S.Entry>, +id: Nat, +gs: S.Frames(), +rs: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +u: Mm.Buffers, +vs: Vals(), +v: Mm.Buffers, +k0: Nat, +s0: Nat, +lim: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, +n: Lr.Nums, +ms: Lw.Marks(), +qg: Nat, +ks: H.Spots(), +m1: H.Mem(), +notes: H.Spots(), +ss: List<&2, S.Lane>,
  +fz: Sc.Yes(N.fits(Nu.n32(), size)), +hb: Sc.Based(vs, start), +vw: Sc.View(v, bs, start, size), +h: Ho.Returning(p, two, a, Nat.add(960n, b), Sk.Slots(b), Sk.Slots(b), 1n+Bw.Len(es), Gr.U(1n+Bw.Len(es)), Gr.U(1n+Bw.Len(es)), rs, fp, al, ac, pc, u, vs, v), +hon: S.Vars.has(vs, G.On(), 1),
  +fq: Wa.Fits16(qg), +pg: Wa.Pages(v, qg), +le: Nl.Long(b, qg), +h64: Gc.Le(64n, b), +lj: Gc.Le(1n+Bw.Len(es), 8n), +ek: {Cd.Low8(k0) == Cc.Slack8() : U32}, +ls: Cc.Lows(k0, s0, lim, Nat.add(960n, b), old, end), +idl: Cc.Idle(n, v, s0, lim, Nat.add(960n, b), old, end, next), +se: Av.Seen(es, id, gs, two, b, qg, u, v, n, ms, ks, m1)) ->
  Pls.Gets(1n+p, 0, start, size, vs, bs, q0, zs => d => Back(es, id, gs, n, ms, two, b, rs, fp, al, ac, pc, u, v, qg, ks, m1, notes, ss, Tb.Space(k0, s0, lim, b, old, end, next), zs, d)):
  (((+s1, (+s2, (+s3, (+s4, (+s5, _))))), +rv), ((+pl, +lk), (+gd, ((+l8, +fw), +en)))) = h
  +r = Sk.Slots(b)
  +c = Nat.add(960n, b)
  +j = {1n+Bw.Len(es) : Nat}
  +rm = {Aw.rooms.of(two, a, r, v, Ho.ground.memory(two, a, c, r, v, gd)) : Pp.Rooms(v, two, a)}
  +fi = {Aw.fine.of(two, a, c, r, Ho.ground.nums(two, a, c, r, v, gd)) : Ro.Fine(two, a)}
  +go = {((11, (s1, {==})), (rm, ((s4, s5), (s2, lk)))) : Ro.Goes(False{}, vs, two, a, 0n, v)}
  Pls.passes(p, 11, False{}, 0, start, size, two, a, Runs(two), 0n, vs, v, bs, v, q0, zs => d => Back(es, id, gs, n, ms, two, b, rs, fp, al, ac, pc, u, v, qg, ks, m1, notes, ss, Tb.Space(k0, s0, lim, b, old, end, next), zs, d), fz, (({==}, {==}), ({==}, {==})), (s3, (s1, Unit{})), hb, vw, go, fi, Am.near.refl(two, a, v), rm, Aw.middle(p, two, en), (s3, (s4, (s5, (hon, Unit{})))), rv, {==},
    +c1 => +v1 => +u1 => +t => +ew =>
      +tt = {less(p, two, a, v, c1, v1, u1, t) : Am.At(p, False{}, two, a, Ho.Turning(two), 0n, v, v, c1, v1, u1)}
      last(es, id, gs, n, ms, two, b, rs, fp, al, ac, pc, u, v, qg, ks, m1, notes, ss, Tb.Space(k0, s0, lim, b, old, end, next), v1, u1, Tb.Vars(p, two, j, rs, fp, al, ac, pc, old, v1),
        Av.arrives(p, two, a, b, es, id, gs, rs, fp, al, ac, pc, u, vs, v, Ho.Turning(two), c1, v1, u1, k0, s0, lim, old, end, next, n, ms, qg, ks, m1, notes, ss, fq, pg, le, h64, lj, h, begins(p, two, a, v, c1, v1, u1, ew, tt), on.of(p, two, a, v, c1, v1, u1, t), ek, ls, idl, se),
        Hs.last(two, a, c, r, r, j, Gr.U(j), Gr.U(j), rs, fp, al, ac, pc, u, v, v1, u1, Ro.Words(p), rm, ew, Ho.come(p, 0, two, a, c, r, r, j, Gr.U(j), Gr.U(j), rs, fp, al, ac, pc, u, v, c1, v1, u1, gd, pl, lk, fi, en, l8, fw, tt))))
