# The state behind a pass in which the lane wrote full or short
# =============================================================
#
# Open: what Called.by of ./lanes_lane_call.bend says of the memory that the lane saves. LEMMA on: it goes from the memory u to the memory w, where the lane wrote full or short.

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
import ./lanes_main.bend as M
import ./lanes_next_call.bend as Nc
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_told.bend as Td
import ./lanes_rest_quiet.bend as Qu
import ./lanes_state.bend as S
import ./lanes_told_lens.bend as Le
import ./lanes_told_open.bend as Op
import ./lanes_told_rest.bend as Rs
import ./lanes_told_rise.bend as Ri
import ./lanes_told_same.bend as Sm
import ./lanes_told_slice.bend as Is
import ./lanes_told_sim.bend as Ms
import ./lanes_told_tasks.bend as Tt
import ./lanes_went.bend as We
import ./lanes_went_still.bend as Sl

def Mu() -> Data:
  Maybe<&2, U32>

# What counts
# -----------

# short was 0, when the first lane writes it, and else it is there
def Was(l: Nat, li: Bool, +two: Nat, +u: Mm.Buffers) -> Data:
  match l li:
    case 0n True{}:
      S.Link.is(u, two, G.At.short(), 0)
    case 0n False{}:
      Hp.Ex(U32, p => S.Link.is(u, two, G.At.short(), p))
    case 1n+_ _:
      Unit

def number(+two: Nat, +u: Mm.Buffers, +x: U32, h: S.Link.is(u, two, G.At.short(), x)) -> {We.At(two, u, G.At.short()) == U32.to_nat(x) : Nat}:
  Equal.cong(Mu(), Nat, y => U32.to_nat(Maybe.default(&2, U32, y, 0)), S.Link(u, two, G.At.short()), Some{x}, h)

def small(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, h: Le.Wrote(g, l, cs, li, u, w)) -> Sw.Small(N.Prog.two(g)):
  ((_, ro), _) = h
  Td.small(N.Prog.two(g), ro)

def rise(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +h: Le.Wrote(g, 0n, cs, True{}, u, w), m: Tt.Moved(N.Prog.two(g), 0n, u, w), z: S.Link.is(u, N.Prog.two(g), G.At.short(), 0)) -> Ri.Rise(N.Prog.two(g), u, w):
  ((_, +ro), (_, (_, t))) = h
  +two = N.Prog.two(g)
  (Sm.same(g, 0n, cs, True{}, u, w, (h, m)), (number(two, u, 0, z), number(two, w, 1, Rs.first.short(two, w, Td.small(two, ro), t))))

def keeps(+li: Bool, +i: Nat, +g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, h: Le.Wrote(g, 1n+i, cs, li, u, w)) -> Sl.Keeps(N.Prog.two(g), u, w, G.At.short()):
  ((_, ro), (z, _)) = h
  Qu.link(g, 1n+i, Nil{}, [Is.Li(li)], Nil{}, cs, u, w, 89n, Rs.fine(li), ro, {==}, {==}, z)

# full is no number that counts
def full(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +h: Le.Wrote(g, 0n, cs, False{}, u, w), z: Hp.Ex(U32, p => S.Link.is(u, N.Prog.two(g), G.At.short(), p))) -> Sl.Keeps(N.Prog.two(g), u, w, G.At.short()):
  (+p, +a) = z
  Equal.trans(Mu(), S.Link(u, N.Prog.two(g), G.At.short()), Some{p}, S.Link(w, N.Prog.two(g), G.At.short()), a, Equal.sym(Mu(), S.Link(w, N.Prog.two(g), G.At.short()), Some{p}, Rs.link(g, cs, False{}, u, w, G.At.short(), p, {==}, {==}, h, a)))

# LEMMA
def grown(l: Nat, li: Bool, +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +wd: Nat, +cs: S.Cells, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, +w: Mm.Buffers, k: Op.Write(g, l, cs, li, u, w), z: Was(l, li, N.Prog.two(g), u), h: Gw.Grown(N.Turn{g, x, s, r0, e, wd}, l, a, r, bs, b, q, u)) ->
  Gw.Grown(N.Turn{g, x, s, r0, e, wd}, l, a, r, bs, b, q, w):
  match l li k z h:
    case 0n True{} Tuple{+k, +m} z h:
      Ri.grown.rise(g, x, s, r0, e, wd, a, r, bs, b, q, u, w, small(g, 0n, cs, True{}, u, w, k), rise(g, cs, u, w, k, m, z), h)
    case 0n False{} Tuple{+k, +m} z h:
      Ri.grown(g, x, s, r0, e, wd, 0n, a, r, bs, b, q, u, w, Sm.same(g, 0n, cs, False{}, u, w, (k, m)), full(g, cs, u, w, k, z), h)
    case 1n++i +li Tuple{+k, +m} _ h:
      Ri.grown(g, x, s, r0, e, wd, 1n+i, a, r, bs, b, q, u, w, Sm.same(g, 1n+i, cs, li, u, w, (k, m)), keeps(li, i, g, cs, u, w, k), h)

# LEMMA
def went(l: Nat, li: Bool, +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +wd: Nat, +cs: S.Cells, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +o: S.All.once(b), k: Op.Write(g, l, cs, li, u, w), z: Was(l, li, N.Prog.two(g), u), h: We.Went(N.Turn{g, x, s, r0, e, wd}, l, a, r, bs, We.Seen(N.Prog.two(g), b, u), q, u)) ->
  We.Went(N.Turn{g, x, s, r0, e, wd}, l, a, r, bs, We.Seen(N.Prog.two(g), b, w), q, w):
  match l li k z h:
    case 0n True{} Tuple{+k, +m} z h:
      Ri.went.rise(g, x, s, r0, e, wd, a, r, bs, b, q, u, w, o, rise(g, cs, u, w, k, m, z), h)
    case 0n False{} Tuple{+k, +m} z h:
      Ri.went(g, x, s, r0, e, wd, 0n, a, r, bs, b, q, u, w, o, Sm.same(g, 0n, cs, False{}, u, w, (k, m)), full(g, cs, u, w, k, z), h)
    case 1n++i +li Tuple{+k, +m} _ h:
      Ri.went(g, x, s, r0, e, wd, 1n+i, a, r, bs, b, q, u, w, o, Sm.same(g, 1n+i, cs, li, u, w, (k, m)), keeps(li, i, g, cs, u, w, k), h)

# The state
# ---------

def Open(+h: L.Here, +u: Mm.Buffers, +z: Me.St) -> Type:
  Sigma<&2, &1, S.All, b => Sigma<&2, &1, N.Far, i => N.Means(L.Here.t(h), b) & Gw.Grown(L.Here.t(h), L.Here.l(h), We.Seen(L.Here.two(h), L.Here.a(h), L.Here.now(h)), We.Left(L.Here.most(h), L.Here.j(h)), L.Here.now(h), b, We.Left(L.Here.most(h), i), u) &
    Gc.And(Lc.Opens(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), b, u, z), Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), u),
    Gc.And(Bo.Sizes(L.Here.bs(h), u), Gc.And(Gc.And(We.Near(L.Here.most(h), i), L.Walked(True{}, L.Here.l(h), i)), L.Went.now(True{}, L.Here.t(h), L.Here.l(h), We.Seen(L.Here.two(h), L.Here.a(h), L.Here.now(h)), We.Left(L.Here.most(h), L.Here.j(h)), L.Here.now(h), We.Seen(L.Here.two(h), b, u), We.Left(L.Here.most(h), i), u)))))>>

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
  fi: Fine(N.Turn{g, x, s, r0, e, wd}, w0), kf: same.key(y, z), wr: Op.Writes(g, l, li, u, w), +k: Op.Write(g, l, cs, li, u, w), +k1: Le.Wrote(g, l, cs, li, u, w), +wa: Was(l, li, N.Prog.two(g), u), +mo: Ms.Many(l, N.Prog.two(g), u), me: S.All.once(b) & N.Means(N.Turn{g, x, s, r0, e, wd}, b),
  gr: Gw.Grown(N.Turn{g, x, s, r0, e, wd}, l, We.Seen(N.Prog.two(g), a, N.Now(l, N.Prog.two(g), bs)), We.Left(most, j), N.Now(l, N.Prog.two(g), bs), b, We.Left(most, i), u), op: Lc.Opens(Some{i}, N.Turn{g, x, s, r0, e, wd}, l, w0, b, u, y), ft: M.Fits(d, N.Prog.two(g), wd, u), sz: Bo.Sizes(bs, u), nr: Gc.And(We.Near(most, i), L.Walked(True{}, l, i)),
  we: L.Went.now(True{}, N.Turn{g, x, s, r0, e, wd}, l, We.Seen(N.Prog.two(g), a, N.Now(l, N.Prog.two(g), bs)), We.Left(most, j), N.Now(l, N.Prog.two(g), bs), We.Seen(N.Prog.two(g), b, u), We.Left(most, i), u)) -> Open(H(g, x, s, r0, e, wd, d, l, w0, most, a, j, bs), w, z):
  match fi me:
    case Tuple{hw, Tuple{h0, hr}} Tuple{+o, m}:
      (b, (i, (m, (grown(l, li, g, x, s, r0, e, wd, cs, We.Seen(N.Prog.two(g), a, N.Now(l, N.Prog.two(g), bs)), We.Left(most, j), N.Now(l, N.Prog.two(g), bs), b, We.Left(most, i), u, w, k, wa, gr),
        (Op.opens(i, g, x, s, r0, e, wd, l, w0, b, li, u, w, y, z, hw, h0, hr, kf, wr, mo, op), (Sm.fits(d, g, wd, l, cs, li, u, w, k, k1, ft), (Nc.sizes(bs, u, w, sz, Sm.sizes(g, l, cs, li, u, w, k1)),
          (nr, went(l, li, g, x, s, r0, e, wd, cs, We.Seen(N.Prog.two(g), a, N.Now(l, N.Prog.two(g), bs)), We.Left(most, j), N.Now(l, N.Prog.two(g), bs), b, We.Left(most, i), u, w, o, k, wa, we)))))))))

# LEMMA
def on(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +bs: Mm.Buffers, +li: Bool, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +y: Me.St, +z: Me.St,
  fi: Fine(N.Turn{g, x, s, r0, e, wd}, w0), kf: same.key(y, z), wr: Op.Writes(g, l, li, u, w), +k: Op.Write(g, l, cs, li, u, w), +wa: Was(l, li, N.Prog.two(g), u), +mo: Ms.Many(l, N.Prog.two(g), u), o: Open(H(g, x, s, r0, e, wd, d, l, w0, most, a, j, bs), u, y)) -> Open(H(g, x, s, r0, e, wd, d, l, w0, most, a, j, bs), w, z):
  match o:
    case Tuple{+b, Tuple{+i, Tuple{me, Tuple{gr, Tuple{op, Tuple{ft, Tuple{sz, Tuple{nr, we}}}}}}}}:
      on.of(g, x, s, r0, e, wd, d, l, w0, most, a, j, bs, li, cs, u, w, y, z, b, i, fi, kf, wr, k, Sm.prior(Le.Wrote(g, l, cs, li, u, w), Tt.Moved(N.Prog.two(g), l, u, w), k), wa, mo, once(N.Turn{g, x, s, r0, e, wd}, b, me), gr, op, ft, sz, nr, we)
