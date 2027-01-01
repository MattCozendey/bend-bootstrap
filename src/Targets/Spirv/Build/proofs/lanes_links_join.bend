# The state behind a pass in which the lane wrote base or many
# ============================================================
#
# Open: what Called.by of ./lanes_lane_call.bend says of the memory that the lane saves. LEMMA on: it goes from the memory u to the memory w, where the lane wrote base or many.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Shader/proofs/code.bend as C
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_boots.bend as Bo
import ./lanes_grown.bend as Gw
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_named.bend as Ln
import ./lanes_main.bend as M
import ./lanes_next_call.bend as Nc
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_told.bend as Td
import ./lanes_rest_quiet.bend as Qu
import ./lanes_state.bend as S
import ./lanes_links_lens.bend as Le
import ./lanes_links_on.bend as On
import ./lanes_links_open.bend as Op
import ./lanes_links_rest.bend as Rs
import ./lanes_told_rise.bend as Ri
import ./lanes_links_same.bend as Sm
import ./lanes_links_slice.bend as Is
import ./lanes_links_sim.bend as Ms
import ./lanes_links_tasks.bend as Tt
import ./lanes_went.bend as We
import ./lanes_went_still.bend as Sl

def Mu() -> Data:
  Maybe<&2, U32>

# What counts
# -----------

def keeps(+li: Bool, +i: Nat, +g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, h: Le.Wrote(g, 1n+i, cs, li, u, w)) -> Sl.Keeps(N.Prog.two(g), u, w, G.At.short()):
  ((_, ro), (z, _)) = h
  Qu.link(g, 1n+i, Nil{}, [Is.Li(li)], Nil{}, cs, u, w, 89n, Rs.fine(li), ro, {==}, {==}, z)

# neither link is a number that counts
def full(+g: N.Prog, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +h: Le.Wrote(g, 0n, cs, li, u, w)) -> Sl.Keeps(N.Prog.two(g), u, w, G.At.short()):
  Equal.sym(Mu(), S.Link(w, N.Prog.two(g), G.At.short()), S.Link(u, N.Prog.two(g), G.At.short()), On.first(g, cs, li, u, w, G.At.short(), {==}, Is.free(li, G.At.short(), {==}, {==}), h))

# LEMMA
def grown(l: Nat, li: Bool, +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +wd: Nat, +cs: S.Cells, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, +w: Mm.Buffers, k: Op.Write(g, l, cs, li, u, w), h: Gw.Grown(N.Turn{g, x, s, r0, e, wd}, l, a, r, bs, b, q, u)) ->
  Gw.Grown(N.Turn{g, x, s, r0, e, wd}, l, a, r, bs, b, q, w):
  match l li k h:
    case 0n +li Tuple{+k, +m} h:
      Ri.grown(g, x, s, r0, e, wd, 0n, a, r, bs, b, q, u, w, Sm.same(g, 0n, cs, li, u, w, (k, m)), full(g, cs, li, u, w, k), h)
    case 1n++i +li Tuple{+k, +m} h:
      Ri.grown(g, x, s, r0, e, wd, 1n+i, a, r, bs, b, q, u, w, Sm.same(g, 1n+i, cs, li, u, w, (k, m)), keeps(li, i, g, cs, u, w, k), h)

# LEMMA
def went(l: Nat, li: Bool, +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +wd: Nat, +cs: S.Cells, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +o: S.All.once(b), k: Op.Write(g, l, cs, li, u, w), h: We.Went(N.Turn{g, x, s, r0, e, wd}, l, a, r, bs, We.Seen(N.Prog.two(g), b, u), q, u)) ->
  We.Went(N.Turn{g, x, s, r0, e, wd}, l, a, r, bs, We.Seen(N.Prog.two(g), b, w), q, w):
  match l li k h:
    case 0n +li Tuple{+k, +m} h:
      Ri.went(g, x, s, r0, e, wd, 0n, a, r, bs, b, q, u, w, o, Sm.same(g, 0n, cs, li, u, w, (k, m)), full(g, cs, li, u, w, k), h)
    case 1n++i +li Tuple{+k, +m} h:
      Ri.went(g, x, s, r0, e, wd, 1n+i, a, r, bs, b, q, u, w, o, Sm.same(g, 1n+i, cs, li, u, w, (k, m)), keeps(li, i, g, cs, u, w, k), h)

# The state
# ---------

# cs, b, i: the cells, the tasks and the way of the lane. u: what the lane saves
def Open(+h: L.Here, +u: Mm.Buffers, +z: Me.St, +cs: S.Cells, +b: S.All, +i: N.Far) -> Type:
  N.Means(L.Here.t(h), b) & Ln.Called.grown(h, b, i, Me.St{Nil{}, u}) & Ln.Called.open(h, z, cs, b, i, Me.St{Nil{}, u})

def once(t: N.Turn, b: S.All, m: N.Means(t, b)) -> S.All.once(b) & N.Means(t, b):
  match t b m:
    case N.Turn{+g, +x, +s, +r0, +e, +wd} S.All{+ts, +ss, +ck} Tuple{Tuple{f, Tuple{sf, Tuple{+o, Tuple{na, c}}}}, re}:
      (o, ((f, (sf, (o, (na, c)))), re))

def same.key(+y: Me.St, +z: Me.St) -> Data:
  {Me.At(U32, C.St.vs(z), G.KF(), 0) == Me.At(U32, C.St.vs(y), G.KF(), 0) : Maybe<&2, U32>}

# what the turn needs
def Fine(t: N.Turn, +w0: Nat) -> Data:
  match t:
    case N.Turn{_, _, _, +r, _, +wd}:
      Gc.And(Gc.Le(wd, 64n), Gc.And(Gc.Le(w0, 64n), S.Yes(U32.is_lt(r, 2))))

def H(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +bs: Mm.Buffers) -> L.Here:
  L.Here{N.Turn{g, x, s, r0, e, wd}, d, l, w0, most, a, j, bs}

def on.of(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +bs: Mm.Buffers, +li: Bool, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +y: Me.St, +z: Me.St, +b: S.All, +i: N.Far,
  fi: Fine(N.Turn{g, x, s, r0, e, wd}, w0), kf: same.key(y, z), wr: Op.Writes(g, l, li, u, w), +k: Op.Write(g, l, cs, li, u, w), +k1: Le.Wrote(g, l, cs, li, u, w), +mo: S.Link.is(u, N.Prog.two(g), G.At.mode(), G.Mode.none()), +be: Ms.Begins(l, Some{i}), me: S.All.once(b) & N.Means(N.Turn{g, x, s, r0, e, wd}, b),
  gr: Gw.Grown(N.Turn{g, x, s, r0, e, wd}, l, We.Seen(N.Prog.two(g), a, N.Now(l, N.Prog.two(g), bs)), We.Left(most, j), N.Now(l, N.Prog.two(g), bs), b, We.Left(most, i), u), op: Ln.Opens.at(i, N.Turn{g, x, s, r0, e, wd}, l, w0, cs, b, u, y), ft: M.Fits(d, N.Prog.two(g), wd, u), sz: Bo.Sizes(bs, u), nr: Gc.And(We.Near(most, i), L.Walked(True{}, l, i)),
  we: L.Went.now(True{}, N.Turn{g, x, s, r0, e, wd}, l, We.Seen(N.Prog.two(g), a, N.Now(l, N.Prog.two(g), bs)), We.Left(most, j), N.Now(l, N.Prog.two(g), bs), We.Seen(N.Prog.two(g), b, u), We.Left(most, i), u)) -> Open(H(g, x, s, r0, e, wd, d, l, w0, most, a, j, bs), w, z, cs, b, i):
  match fi me:
    case Tuple{hw, Tuple{h0, hr}} Tuple{+o, m}:
      (m, (grown(l, li, g, x, s, r0, e, wd, cs, We.Seen(N.Prog.two(g), a, N.Now(l, N.Prog.two(g), bs)), We.Left(most, j), N.Now(l, N.Prog.two(g), bs), b, We.Left(most, i), u, w, k, gr),
        (Op.opens.at(i, g, x, s, r0, e, wd, l, w0, b, cs, li, u, w, y, z, hw, h0, hr, kf, wr, mo, be, op), (Sm.fits(d, g, wd, l, cs, li, u, w, k, k1, ft), (Nc.sizes(bs, u, w, sz, Sm.sizes(g, l, cs, li, u, w, k1)),
          (nr, went(l, li, g, x, s, r0, e, wd, cs, We.Seen(N.Prog.two(g), a, N.Now(l, N.Prog.two(g), bs)), We.Left(most, j), N.Now(l, N.Prog.two(g), bs), b, We.Left(most, i), u, w, o, k, we)))))))

# LEMMA
def on(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +bs: Mm.Buffers, +li: Bool, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +y: Me.St, +z: Me.St, +b: S.All, +i: N.Far,
  fi: Fine(N.Turn{g, x, s, r0, e, wd}, w0), kf: same.key(y, z), wr: Op.Writes(g, l, li, u, w), +k: Op.Write(g, l, cs, li, u, w), +mo: S.Link.is(u, N.Prog.two(g), G.At.mode(), G.Mode.none()), +be: Ms.Begins(l, Some{i}), o: Open(H(g, x, s, r0, e, wd, d, l, w0, most, a, j, bs), u, y, cs, b, i)) -> Open(H(g, x, s, r0, e, wd, d, l, w0, most, a, j, bs), w, z, cs, b, i):
  match o:
    case Tuple{me, Tuple{gr, Tuple{op, Tuple{ft, Tuple{sz, Tuple{nr, we}}}}}}:
      on.of(g, x, s, r0, e, wd, d, l, w0, most, a, j, bs, li, cs, u, w, y, z, b, i, fi, kf, wr, k, Sm.prior(Le.Wrote(g, l, cs, li, u, w), Tt.Moved(N.Prog.two(g), l, u, w), k), mo, be, once(N.Turn{g, x, s, r0, e, wd}, b, me), gr, op, ft, sz, nr, we)
