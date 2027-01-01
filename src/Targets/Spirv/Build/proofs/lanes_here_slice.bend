# What the slice of a call has, from the state
# ============================================
#
# Slice of ./lanes_stands_first.bend and of ./lanes_stands_piece.bend: the program and the sizes of the buffers, where the call c of the task begins. N.Loaded says it of the buffers of now. No turn and no answer of the host writes the program, so it was there at the call too.
#
#   LEMMA few       the program has few blocks for its start (Fix.few of ./lanes_here_state.bend): the linker takes no two functions with one name
#   LEMMA back      the buffer 3 of now is that of the call
#   LEMMA first     Slice for the first lane
#   LEMMA piece     Slice for a lane with a piece, whose word of the arrays counts no more pages than a layout

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/code_kept.bend as Ckd
import ./lanes_words.bend as Lw
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as St
import ../../Link/proofs/grow.bend as Gw
import ./lane_funs.bend as La
import ./lane_named.bend as Na
import ./lanes_few.bend as Fw
import ./lanes_program.bend as Pr
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_own_view.bend as O
import ./lanes_walk_turn.bend as Wt
import ./lanes_follow.bend as Fo
import ./lanes_turns.bend as Tu
import ./lanes_solo_call.bend as Ca
import ./lanes_still_loaded.bend as Ld
import ./lanes_next_joined.bend as Jo
import ./lanes_next_call.bend as Ne
import ./lanes_stands_first.bend as Fi
import ./lanes_stands_piece.bend as Pi
import ./lanes_here_state.bend as He

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Mu() -> Data:
  Maybe<&2, U32>

def Words() -> Data:
  List<&2, Nt.Wd>

# The names
# ---------

def few.at(q: Ss.Fix, +blocks: Pr.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +v: Mm.Buffers, h: Pr.Loaded(q, blocks, n, y, top, two, ms, v), f: Na.Fix.fine(q)) -> He.Fix.few(q):
  match q h f:
    case Ss.Fix{_, _, _, +st, +ps} Tuple{_, Tuple{_, Tuple{_, Tuple{+ds, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+d, _}}}}}}}}}}} Tuple{_, Tuple{Tuple{+nm, _}, _}}:
      Fw.few(y, st, ps, nm, d)

# LEMMA
def few(g: N.Prog, +x: Ss.Fix, +v: Mm.Buffers, h: Tu.Prog.has(g, x, v), f: Na.Fix.fine(x)) -> He.Fix.few(x):
  match g h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} h:
      few.at(x, bs, n, y, top, two, ms, v, h, f)

# The way back
# ------------

# the program of w is that of u
def Same(+u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  {Mm.Buffers.at(w, 3) == Mm.Buffers.at(u, 3) : Mb()}

def then(+u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, a: Same(u, v), b: Same(v, w)) -> Same(u, w):
  Equal.trans(Mb(), Mm.Buffers.at(w, 3), Mm.Buffers.at(v, 3), Mm.Buffers.at(u, 3), b, a)

def turned(+two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, h: N.Turned(two, vs, v, ws, u)) -> Same(v, u):
  (_, e) = h
  Ckd.code(Ma.Turn(), 0, 0, 0, vs, v, 3, Me.St{ws, u}, {==}, e)

def bulk(+two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, h: N.Bulk(two, vs, v, ws, u)) -> Same(v, u):
  (+xs, (+ys, (_, (_, (_, e))))) = h
  Ckd.code(G.Group.turn(), 0, 0, 0, List.append(&2, U32, vs, xs), v, 3, Me.St{List.append(&2, U32, ws, ys), u}, {==}, e)

def within(j: Nat, +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +vs: List<&2, U32>, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: N.Within.go(j, a, la, l, g, vs, v, d, w, hs)) -> Same(v, w):
  match j h:
    case 0n Tuple{_, Tuple{+e, _}}:
      %Equal.sym(Mm.Buffers, w, v, e) : Same(v, _)
      {==}
    case 1n+(+k) Inl{Tuple{+ws, Tuple{+u, Tuple{+gs, Tuple{Tuple{t, _}, Tuple{_, rest}}}}}}:
      then(v, u, w, turned(N.Prog.two(g), vs, v, ws, u, t), within(k, False{}, la, l, g, ws, u, d, w, gs, rest))
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{t, _}, rest}}}}}:
      then(v, u, w, bulk(N.Prog.two(g), vs, v, ws, u, t), within(k, False{}, la, l, g, ws, u, d, w, hs, rest))
    case 1n+(+k) Inr{Inr{Tuple{+u, Tuple{+b, Tuple{Tuple{t, _}, rest}}}}}:
      then(v, u, w, Ca.host.code(N.Prog.two(g), v, u, t), within(k, b, la, l, g, vs, u, d, w, hs, rest))

def since(j: Nat, +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +vs: List<&2, U32>, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: N.Since.go(j, a, la, l, g, vs, v, d, w, hs)) -> Same(v, w):
  match j h:
    case 0n h:
      within(0n, a, la, l, g, vs, v, d, w, hs, h)
    case 1n+(+k) Inl{h}:
      within(1n+k, a, la, l, g, vs, v, d, w, hs, h)
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{t, _}, rest}}}}}:
      then(v, u, w, turned(N.Prog.two(g), vs, v, ws, u, t), since(k, False{}, la, l, g, ws, u, d, w, hs, rest))
    case 1n+(+k) Inr{Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{t, _}, rest}}}}}}:
      then(v, u, w, bulk(N.Prog.two(g), vs, v, ws, u, t), since(k, False{}, la, l, g, ws, u, d, w, hs, rest))
    case 1n+(+k) Inr{Inr{Inr{Tuple{+u, Tuple{+b, Tuple{Tuple{t, _}, rest}}}}}}:
      then(v, u, w, Ca.host.code(N.Prog.two(g), v, u, t), since(k, b, la, l, g, vs, u, d, w, hs, rest))

def noted.of(+w: Mm.Buffers, +t: Mm.Buffers, +ys: N.Halfs(), +n: Nat, +s: S.Space, h: Hp.Ex(O.Ps(), ps => Gc.And(Wt.Kept(ys, n, s, ps), {O.Puts(ps, w) == Some{t} : O.Ms()}))) -> Same(w, t):
  (+ps, (k, e)) = h
  Jo.puts(ps, w, t, 3, {==}, e, Jo.ones.kept(ys, n, s, ps, k))

def noted(+w: Mm.Buffers, +t: Mm.Buffers, +ys: N.Halfs(), +n: Nat, +s: S.Space, h: N.Notes.kept(ys, n, s, w, t)) -> Same(w, t):
  noted.of(w, t, ys, n, s, Wt.kept.to(ys, n, s, w, t, h))

def viewed(+l: Nat, +y: Rt.Layout, +ks: List<&2, Gc.Spot>, +cs: S.Cells, +s: S.Space, +m: Words(), +t: Mm.Buffers, +v: Mm.Buffers, +two: Nat, h: Se.Lane.held(l, y, ks, cs, s, m, t, v, two)) -> Same(v, t):
  (_, (_, (_, (_, (e, _))))) = h
  e

# LEMMA. u: the buffers at the call, v: those of now
def back(+j: Nat, +la: Bool, +l: Nat, +g: N.Prog, +x: S.Cpu, +u: Mm.Buffers, +z: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +t: Mm.Buffers, +y: Rt.Layout, +ks: List<&2, Gc.Spot>, +cs: S.Cells, +m: Words(), +v: Mm.Buffers, +two: Nat, a: N.Since(j, l, g, x, u, z, w, la, hs), b: N.Notes.kept(ys, n, s, w, t), c: Se.Lane.held(l, y, ks, cs, s, m, t, v, two)) -> Same(v, u):
  Equal.sym(Mb(), Mm.Buffers.at(v, 3), Mm.Buffers.at(u, 3), then(u, t, v, then(u, w, t, since(j, False{}, la, l, g, S.Cpu.vars(x, Gr.U(N.Prog.two(g))), u, z, w, hs, a), noted(w, t, ys, n, s, b)), Equal.sym(Mb(), Mm.Buffers.at(t, 3), Mm.Buffers.at(v, 3), viewed(l, y, ks, cs, s, m, t, v, two, c))))

# The program
# -----------

def has.fix(g: N.Prog, x: Ss.Fix, +n: Nat, +v: Mm.Buffers, h: Tu.Prog.has(g, x, v)) -> Tu.Prog.has(g, He.With(x, n), v):
  match g x h:
    case N.Prog{_, _, _, _, _, _} Ss.Fix{_, _, _, _, _} h:
      h

def has(g: N.Prog, +x: Ss.Fix, +v: Mm.Buffers, +u: Mm.Buffers, +e: Same(v, u), h: Tu.Prog.has(g, x, v)) -> Tu.Prog.has(g, x, u):
  match g h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} h:
      Ld.program(x, bs, n, y, top, two, ms, v, u, e, h)

# The sizes
# ---------

def small(+p: U32, h: {U32.is_lt(p, 65536) == True{} : Bool}) -> Gc.Le(U32.to_nat(p), N.Pages.most()):
  K.le.trans(U32.to_nat(p), 1n+U32.to_nat(p), U32.to_nat(65536), K.le.right(1n, U32.to_nat(p)), K.lt.le(U32.to_nat(p), U32.to_nat(65536), Q.lt.nat(p, 65536, h)))

def pages.of(+q: Nat, +u: Mm.Buffers, +b: U32, +l: {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}, e: {W.Size(u, b) == Some{U32.mul(U32.from_nat(q), 16384)} : Mu()}) -> Hp.Ex(U32, p => Gc.And(Fo.Pages(u, b, p), Gc.Le(U32.to_nat(p), N.Pages.most()))):
  +s = Gw.page.small(q, l)
  (U32.from_nat(q), ((s, e), small(U32.from_nat(q), s)))

def pages(+h: Bool, +u: Mm.Buffers, +b: U32, +i: Nat, +p: Nat, c: St.Counts(h, u, b, i, p)) -> Hp.Ex(U32, q => Gc.And(Fo.Pages(u, b, q), Gc.Le(U32.to_nat(q), N.Pages.most()))):
  (+q, (_, (l, (e, _)))) = c
  pages.of(q, u, b, l, e)

def four(+v: Mm.Buffers, +u: Mm.Buffers, +two: Nat, +e: Same(v, u), h: {Me.Read(v, 3, 4) == Some{Gr.U(two)} : Mu()}) -> {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}:
  Ld.read3(v, u, 4, Gr.U(two), e, h)

def arrays(+n: Lr.Nums, +u: Mm.Buffers, +m: Words(), s: S.Space, h: S.Arrays.at(0n, n, u, m, s)) -> Tu.Arrays.fit(0n, u, m):
  match s h:
    case S.Space{_, _, _, _, _, _} Tuple{Tuple{Tuple{_, c}, z}, Tuple{+p, Tuple{_, d}}}:
      (z, (pages(True{}, u, 1, 16n, p, d), pages(Lr.Nums.has_host(n), u, 2, Nm.n18(), Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())), c)))

# LEMMA. v: the buffers of now, e: LEMMA back. The words 3, 4 and f come from Fits of the dispatch
def first(+g: N.Prog, +x: Ss.Fix, +v: Mm.Buffers, +u: Mm.Buffers, +m: Words(), +s: S.Space, h: Tu.Prog.has(g, x, v), +e: Same(v, u), r: {Me.Read(v, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Mu()}, f: {Nu.fits(Nm.n30(), Sl.Slice.size(N.Prog.two(g))) == True{} : Bool}, c: N.Calls.in(u, N.Prog.two(g)), a: S.Arrays.at(0n, N.Prog.nums(g), u, m, s)) -> Fi.Slice(g, He.With(x, N.Pages.most()), u, m):
  (_, z) = c
  (has.fix(g, x, N.Pages.most(), u, has(g, x, v, u, e, h)), ((z, f), (four(v, u, N.Prog.two(g), e, r), arrays(N.Prog.nums(g), u, m, s, a))))

# LEMMA
def piece(+g: N.Prog, +x: Ss.Fix, +j: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Words(), h: Tu.Prog.has(g, x, v), +e: Same(v, u), r: {Me.Read(v, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Mu()}, f: {Nu.fits(Nm.n30(), Sl.Slice.size(N.Prog.two(g))) == True{} : Bool}, c: N.Calls.in(u, N.Prog.two(g)),
  p: Gc.Le(Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())), Rt.Layout.pages(N.Prog.layout(g)))) -> Pi.Slice(g, He.With(x, 0n), j, u, m):
  (_, z) = c
  (has.fix(g, x, 0n, u, has(g, x, v, u, e, h)), (((z, f), (four(v, u, N.Prog.two(g), e, r), Unit{})), p))
