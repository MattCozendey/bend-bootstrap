# The lane at its call, when the state goes on
# ============================================
#
# From what the state says of a lane in its call c (Start.is and Goes.on of ./lanes_inside_ahead.bend) to the premise of Next.law and Meets.law: the lane stands at c with the cells that it knows there (Thin of ./lanes_here_thin.bend). A helper has the memory Fresh(m) of ./lanes_here_flat.bend
# in place of m, and all that the state says of m holds for it. LEMMA at: for both, from Facts of ./lanes_stands_now.bend.
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nl
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/proofs/group.bend as Gp
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../tuning.bend as Tn
import ./lane_named.bend as Nn
import ./lanes_apart.bend as Ap
import ./lanes_here_flat.bend as Hf
import ./lanes_here_slice.bend as Sl
import ./lanes_here_state.bend as He
import ./lanes_holds.bend as H
import ./lanes_next_frames.bend as Nf
import ./lanes_next_joined.bend as Jo
import ./lanes_next_memory.bend as Nm
import ./lanes_next_watched.bend as Nw
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_stands_now.bend as No
import ./lanes_stands_piece.bend as Pi
import ./lanes_stands_watch.bend as Wt
import ./lanes_state.bend as S
import ./lanes_turns.bend as Tu
import ./lanes_watch.bend as Wa
import ./lanes_words.bend as Lw
import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_here_piece.bend as Hp2
import ./lanes_here_thin.bend as Ht

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Lp() -> Data:
  List<&2, S.Entry>

# the lane at c with the memory m: what the state says of it, and the premise of the walk
def Stands(+g: N.Prog, +x: Ss.Fix, +cs: S.Cells, +l: Nat, +s: S.Space, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +ks: Spots(), +own: Maybe<&2, S.Own>, +es: Lp(), +xs: List<&2, S.Noted>, +ys: N.Halfs(), +w: Mm.Buffers, +m: Words()) -> Data:
  Gc.And(Gc.And(Se.Lane.memory(ks, cs, m), Gc.And(N.Task.words(own, c, k, es, xs, ys, w, N.Prog.two(g), Se.Cells.seen(cs, m, ks), s), N.Prog.calls(g, l, c, k, z, u, Se.Cells.seen(cs, m, ks), s))),
    Hp.Ex(Nat, pg => He.At(g, He.With(x, pg), l, c, k, m, s, Wt.Trees(No.Kinds(own, c, es, xs)), z, u, Ht.Thin(l, m, ks, s))))

def helper(+g: N.Prog, +x: Ss.Fix, +cs: S.Cells, +j: Nat, +v: Mm.Buffers, +mo: U32, +p: U32, +kk: U32, +cl: U32, +ck: Maybe<&2, Ss.Call>, +q: Ss.Fix, +s: S.Space, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(), +own: Maybe<&2, S.Own>, +es: Lp(), +xs: List<&2, S.Noted>, +ys: N.Halfs(), +w: Mm.Buffers,
  +fa: No.Facts(g, q, cs, v, mo, p, kk, cl, ck), +he: N.Helper.far(1n+j, N.Prog.layout(g), u, ks, s), +of: {S.Spaces.of(N.Cells.lanes(cs), 1n+j) == Some{s} : Maybe<&2, S.Space>}, +t: S.Call.suits(N.Prog.blocks(g), c), +h: Tu.Prog.has(g, x, v), +fi: Nn.Fix.fine(x), +e: Sl.Same(v, u), +r: {Me.Read(v, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Maybe<&2, U32>}, +f: {Nu.fits(Nl.n30(), Gp.Slice.size(N.Prog.two(g))) == True{} : Bool},
  +ca: N.Calls.in(u, N.Prog.two(g)), +st: Hp2.Still(g, cs, j, s, c, k, z, u, m, ks, own, es, xs, ys, w, N.Prog.two(g))) -> Stands(g, x, cs, 1n+j, s, c, k, z, u, ks, own, es, xs, ys, w, Hf.Fresh(m)):
  (+me, (+wa, +a)) = st
  ((me, (wa, a)), Ht.piece(g, x, cs, j, v, mo, p, kk, cl, ck, q, s, c, k, z, u, Hf.Fresh(m), ks, own, es, xs, ys, w, N.Prog.two(g), fa, he, of, Hp2.shown.more(ks, cs, Hf.Fresh(m), me), wa, a,
    Sl.piece(g, x, j, v, u, Hf.Fresh(m), h, e, r, f, ca, Hf.pages(m, N.Prog.layout(g), He.layout.of(g, q, cs, v, mo, p, kk, cl, ck, fa))), Sl.few(g, x, v, h, fi), fi, L.fst(N.Scan.none(u, N.Prog.two(g)), {W.Size(u, 0) == Some{Gr.U(Gp.Slice.size(N.Prog.two(g)))} : Maybe<&2, U32>}, ca), t))

def arrays(g: N.Prog, +c: Ss.Call, +k: Nt.Wd, z: S.Cpu, +u: Mm.Buffers, cs: S.Cells, +m: Words(), +ks: Spots(), +s: S.Space, h: N.Prog.calls(g, 0n, c, k, z, u, Se.Cells.seen(cs, m, ks), s)) -> S.Arrays.at(0n, N.Prog.nums(g), u, m, s):
  match g z cs h:
    case N.Prog{_, _, _, _, _, _} S.Cpu{_, _, _, _, _} S.Cells{_, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+a, _}}}}}}}}}}}}:
      a

def first(+g: N.Prog, +x: Ss.Fix, +cs: S.Cells, +v: Mm.Buffers, +mo: U32, +p: U32, +kk: U32, +cl: U32, +ck: Maybe<&2, Ss.Call>, +q: Ss.Fix, +s: S.Space, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(), +own: Maybe<&2, S.Own>, +es: Lp(), +xs: List<&2, S.Noted>, +ys: N.Halfs(), +w: Mm.Buffers,
  +fa: No.Facts(g, q, cs, v, mo, p, kk, cl, ck), +of: {S.Spaces.of(N.Cells.lanes(cs), 0n) == Some{s} : Maybe<&2, S.Space>}, +t: S.Call.suits(N.Prog.blocks(g), c), +h: Tu.Prog.has(g, x, v), +fi: Nn.Fix.fine(x), +e: Sl.Same(v, u), +r: {Me.Read(v, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Maybe<&2, U32>}, +f: {Nu.fits(Nl.n30(), Gp.Slice.size(N.Prog.two(g))) == True{} : Bool},
  +ca: N.Calls.in(u, N.Prog.two(g)), +me: Se.Lane.memory(ks, cs, m), +wa: N.Task.words(own, c, k, es, xs, ys, w, N.Prog.two(g), Se.Cells.seen(cs, m, ks), s), +a: N.Prog.calls(g, 0n, c, k, z, u, Se.Cells.seen(cs, m, ks), s)) -> Stands(g, x, cs, 0n, s, c, k, z, u, ks, own, es, xs, ys, w, m):
  ((me, (wa, a)), (N.Pages.most(), Ht.first(g, x, cs, v, mo, p, kk, cl, ck, q, s, c, k, z, u, m, ks, own, es, xs, ys, w, N.Prog.two(g), fa, of, Hp2.shown.more(ks, cs, m, me), wa, a,
    Sl.first(g, x, v, u, m, s, h, e, r, f, ca, arrays(g, c, k, z, u, cs, m, ks, s, a)), Sl.few(g, x, v, h, fi), fi, L.fst(N.Scan.none(u, N.Prog.two(g)), {W.Size(u, 0) == Some{Gr.U(Gp.Slice.size(N.Prog.two(g)))} : Maybe<&2, U32>}, ca), t)))

# the memory that the lane l has at its call
def Mem(l: Nat, +m: Words()) -> Words():
  match l:
    case 0n:
      m
    case 1n+_:
      Hf.Fresh(m)

# LEMMA
def at(l: Nat, +g: N.Prog, +x: Ss.Fix, +cs: S.Cells, +v: Mm.Buffers, +mo: U32, +p: U32, +kk: U32, +cl: U32, +ck: Maybe<&2, Ss.Call>, +q: Ss.Fix, +s: S.Space, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(), +own: Maybe<&2, S.Own>, +es: Lp(), +xs: List<&2, S.Noted>, +ys: N.Halfs(), +w: Mm.Buffers,
  +fa: No.Facts(g, q, cs, v, mo, p, kk, cl, ck), +he: N.Helper.far(l, N.Prog.layout(g), u, ks, s), +of: {S.Spaces.of(N.Cells.lanes(cs), l) == Some{s} : Maybe<&2, S.Space>}, +t: S.Call.suits(N.Prog.blocks(g), c), +h: Tu.Prog.has(g, x, v), +fi: Nn.Fix.fine(x), +e: Sl.Same(v, u), +r: {Me.Read(v, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Maybe<&2, U32>}, +f: {Nu.fits(Nl.n30(), Gp.Slice.size(N.Prog.two(g))) == True{} : Bool},
  +ca: N.Calls.in(u, N.Prog.two(g)), +me: Se.Lane.memory(ks, cs, m), +wa: N.Task.words(own, c, k, es, xs, ys, w, N.Prog.two(g), Se.Cells.seen(cs, m, ks), s), +a: N.Prog.calls(g, l, c, k, z, u, Se.Cells.seen(cs, m, ks), s)) -> Stands(g, x, cs, l, s, c, k, z, u, ks, own, es, xs, ys, w, Mem(l, m)):
  match l he of a:
    case 0n _ +of +a:
      first(g, x, cs, v, mo, p, kk, cl, ck, q, s, c, k, z, u, m, ks, own, es, xs, ys, w, fa, of, t, h, fi, e, r, f, ca, me, wa, a)
    case 1n+(+j) +he +of +a:
      helper(g, x, cs, j, v, mo, p, kk, cl, ck, q, s, c, k, z, u, m, ks, own, es, xs, ys, w, fa, he, of, t, h, fi, e, r, f, ca, Hp2.still(g, cs, j, v, mo, p, kk, cl, ck, q, s, c, k, z, u, m, ks, own, es, xs, ys, w, N.Prog.two(g), fa, of, me, wa, a, t))
