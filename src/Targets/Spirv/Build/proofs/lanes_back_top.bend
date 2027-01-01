# What Top finds when a lane that left works again
# ================================================
#
# Top of ../../Machine/group.bend writes two words of the memory: how many entries the lane has, and how many fewer than 64 roots a collection keeps. LEMMA tops: the lane that left has written the same two values when it took its last entry (Room.count of ./lanes_now.bend, Cap.now of ./lanes_sees.bend).
# So the pass changes no value there. Top: as Top of ./lanes_left_reads.bend, with these values.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/top_text.bend as To
import ../../Link/proofs/ins_step.bend as Is
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_goes_forks.bend as Gf
import ./lanes_left_again.bend as La
import ./lanes_left_reads.bend as Ld
import ./lanes_left_watch.bend as Wa
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_places.bend as Mp
import ./lanes_noted_left.bend as Nd
import ./lanes_now.bend as N
import ./lanes_rest_notes.bend as Rn
import ./lanes_sees.bend as Se
import ./lanes_state.bend as S
import ./lanes_takes_on.bend as Tk

def Mu() -> Data:
  Maybe<&2, U32>

# The two words in the slice
# --------------------------

# n: the entries
def Two(+n: Nat, +v: Mm.Buffers, s: S.Space) -> Data:
  match s:
    case S.Space{_, _, +base, _, _, _}:
      Gc.And({Me.Read(v, 1, Gr.U(Nat.add(Nat.double(Nat.sub(base, 960n)), 0n))) == Some{U32.from_nat(n)} : Mu()}, {Me.Read(v, 1, Gr.U(Nat.add(Nat.double(Nat.sub(base, 960n)), 1918n))) == Some{0} : Mu()})

def count(+n: Lr.Nums, +k: Nat, +u: Mm.Buffers, +base: Nat, +f: Gc.Le(960n, base), h: Ls.Has(n, Nt.Wd.num{k}, u, 1, Nat.sub(Nat.add(Nat.sub(base, 959n), 0n), 1n))) -> {Me.Read(u, 1, Gr.U(Nat.add(Nat.double(Nat.sub(base, 960n)), 0n))) == Some{U32.from_nat(k)} : Mu()}:
  match h:
    case (+lo, (+hi, (+r, (+x, _)))):
      +a = Nat.sub(base, 960n)
      %Equal.sym(Nat, Nat.add(Nat.double(a), 0n), Nat.double(a), K.add.zero(Nat.double(a))) : {Me.Read(u, 1, Gr.U(_)) == Some{U32.from_nat(k)} : Mu()}
      %Ls.at.u(a) : {Me.Read(u, 1, _) == Some{U32.from_nat(k)} : Mu()}
      %Gf.watch.base(base, f) : {Me.Read(u, 1, Ls.At(_)) == Some{U32.from_nat(k)} : Mu()}
      %Is.wd.num.lo(n, k, lo, hi, r) : {Me.Read(u, 1, Ls.At(Nat.sub(Nat.add(Nat.sub(base, 959n), 0n), 1n))) == Some{_} : Mu()}
      x

def two.of(+n: Lr.Nums, +y: Rt.Layout, +i: Nat, +l: Nat, +two: Nat, +ks: List<&2, Gc.Spot>, +cs: S.Cells, +m: List<&2, Nt.Wd>, +u: Mm.Buffers, +v: Mm.Buffers, s: S.Space, +q: Nat, p: Wa.Placed(q, s), h: Se.Lane.held(1n+l, y, ks, cs, s, m, u, v, two), c: N.Room.count(n, i, u, s)) -> Two(i, v, s):
  match s p h c:
    case S.Space{+start, +lim, +base, +old, +rr, +yy} Tuple{Tuple{+a4, _}, _} Tuple{Tuple{_, +cap}, Tuple{_, Tuple{Tuple{+w, _}, _}}} +c:
      +a = Nat.sub(base, 960n)
      (Equal.trans(Mu(), Me.Read(v, 1, Gr.U(Nat.add(Nat.double(a), 0n))), Me.Read(u, 1, Gr.U(Nat.add(Nat.double(a), 0n))), Some{U32.from_nat(i)}, Equal.sym(Mu(), Me.Read(u, 1, Gr.U(Nat.add(Nat.double(a), 0n))), Me.Read(v, 1, Gr.U(Nat.add(Nat.double(a), 0n))), Rn.pick(1920n, 0n, u, v, Nat.double(a), {==}, w)),
        count(n, i, u, base, Wa.under(base, 960n, K.le.trans(1n, 4n, a, {==}, a4)), c)), cap)

# LEMMA
def two(+g: N.Prog, +k: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +r: Nc.Beside, +fs: S.Frames(), +id: Nat, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, +q: Nat, +p: Wa.Placed(q, s), h: N.Lane.leaves(g, 1n+k, own, es, r, fs, id, cs, s, v)) -> Two(Nat.add(S.Own.count(own), 1n+List.length(&2, S.Entry, es)), v, s):
  match h:
    case Tuple{_, Tuple{+u, Tuple{+m, Tuple{+ks, Tuple{+b1, Tuple{_, Tuple{_, Tuple{Tuple{_, +c}, _}}}}}}}}:
      two.of(N.Prog.nums(g), N.Prog.layout(g), Nat.add(S.Own.count(own), 1n+List.length(&2, S.Entry, es)), k, N.Prog.two(g), ks, cs, m, u, v, s, q, p, b1, c)

# What Top reads
# --------------

def Tops(+k: Nat, +two: Nat, +j: Nat, +cs: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, sa => Hp.Ex(Nat, a => Hp.Ex(A.Val, wa => Hp.Ex(A.Val, ph => Gc.And({Me.Read(v, 0, G.Reg.start()) == Some{sa} : Mu()}, Ld.Top(k, two, j, cs, sa, La.Tops{a, U32.from_nat(1n+j), 0, wa, ph}))))))

def note(+two: Nat, +l: Nat, +a: Nat, +i: Nat, +x: U32, +cs: Mm.Buffers, +v: Mm.Buffers, +vw: S.View.of(cs, l, two, v), +h: {Me.Read(v, 1, Gr.U(Nat.add(Nat.double(a), i))) == Some{x} : Mu()}) -> S.Note.is(cs, a, Gr.U(i), x):
  %Equal.sym(U32, Ls.At(a), Gr.U(Nat.double(a)), Ls.at.u(a)) : {Me.Read(cs, 1, U32.add(_, Gr.U(i))) == Some{x} : Mu()}
  %Gr.nat(Nat.double(a), i) : {Me.Read(cs, 1, _) == Some{x} : Mu()}
  Tk.other(v, cs, l, two, Gr.U(Nat.add(Nat.double(a), i)), x, vw, h)

def all(+k: Nat, +two: Nat, +j: Nat, +a: Nat, +cs: Mm.Buffers, +v: Mm.Buffers, +sa: U32, +hs: {Me.Read(v, 0, 40) == Some{sa} : Mu()}, +nz: {U32.is_ne(sa, 0) == True{} : Bool}, +ft: A.Areas.fine(To.Areas(Y.Halves(two), a)), +hb: V.Holds(0n, G.Reg.base(), A.Real(A.Ptr{2n, 1920}, To.Areas(Y.Halves(two), a)), To.Areas(Y.Halves(two), a), Ln.Start(1n+k, two), cs),
    +e0: S.Note.is(cs, a, 0, U32.from_nat(1n+j)), +e1: S.Note.is(cs, a, 1918, 0), hl: Wa.Last.words(two, a, j, Ln.Start(1n+k, two), cs)) -> Tops(k, two, j, cs, v):
  match hl:
    case Tuple{+wa, Tuple{+ph, +la}}:
      (sa, (a, (wa, (ph, (hs, (ft, (nz, (hb, (Wa.hold(a, two, Ln.Start(1n+k, two), 0, U32.from_nat(1n+j), cs, e0, {==}), (Wa.hold(a, two, Ln.Start(1n+k, two), 1918, 0, cs, e1, {==}), la))))))))))

def reads.of(s: S.Space, +k: Nat, +two: Nat, +j: Nat, +n: Lr.Nums, +cs: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +z: Nd.Sized(cs, q), +lt: {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}, +sm: Sw.Small(two), +vw: S.View.of(cs, 1n+k, two, v), +h8: Gc.Le(1n+j, 8n), p: Wa.Placed(q, s), r: Wa.Regs(n, v, s), t: Two(1n+j, v, s)) -> Tops(k, two, j, cs, v):
  match s p r t:
    case S.Space{+start, +lim, +base, +old, +rr, +yy} Tuple{Tuple{+a4, +le}, Tuple{+s4, +sl}} Tuple{+hs, +hb} Tuple{+t0, +t1}:
      +a = Nat.sub(base, 960n)
      all(k, two, j, a, cs, v, S.Bytes(start), Mp.low(n, start, v, 20n, hs), Wa.far(start, q, lt, s4, sl), Wa.three(two, a, Ln.fine(two, sm), Wa.fits(a, q, lt, a4, le)), Wa.base.at(two, 1n+k, a, base, cs, v, sm, vw, Wa.back(base, a4), Mp.low(n, base, v, 27n, hb)),
        note(two, 1n+k, a, 0n, U32.from_nat(1n+j), cs, v, vw, t0), note(two, 1n+k, a, 1918n, 0, cs, v, vw, t1), Wa.last(two, k, a, j, v, cs, sm, vw, h8, Wa.word(cs, a, Nat.add(2n, Nat.double(j)), q, le, Wa.even(j, h8), z)))

def sized(+g: N.Prog, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +r: Nc.Beside, +fs: S.Frames(), +id: Nat, +cl: S.Cells, +k: Nat, +j: Nat, +s: S.Space, +cs: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +h8: Gc.Le(1n+j, 8n), +h: N.Cells.real(N.Prog.layout(g), cs, cl), +e: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{s} : Maybe<&2, S.Space>}, +rg: Wa.Regs(N.Prog.nums(g), v, s), +ej: {Nat.add(S.Own.count(own), 1n+List.length(&2, S.Entry, es)) == 1n+j : Nat}, ll: N.Lane.leaves(g, 1n+k, own, es, r, fs, id, cl, s, v), z: Hp.Ex(Nat, q => Nd.Sized(cs, q))) -> Tops(k, N.Prog.two(g), j, cs, v):
  match z:
    case Tuple{+q, Tuple{+sz, +lt}}:
      +p = {Wa.placed(N.Prog.layout(g), cl, cs, 1n+k, s, q, (sz, lt), h, e) : Wa.Placed(q, s)}
      reads.of(s, k, N.Prog.two(g), j, N.Prog.nums(g), cs, v, q, (sz, lt), lt, sm, vw, h8, p, rg, (%ej : Two(_, v, s); two(g, k, own, es, r, fs, id, cl, s, v, q, p, ll)))

# LEMMA. cl: the cells of the state, and s the memory of the lane 1 + k, which has 1 + j entries
def tops(+g: N.Prog, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +r: Nc.Beside, +fs: S.Frames(), +id: Nat, +cl: S.Cells, +k: Nat, +j: Nat, +s: S.Space, +cs: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +h8: Gc.Le(1n+j, 8n), +h: N.Cells.real(N.Prog.layout(g), cs, cl), +wh: M.Whole(cs, 1), +e: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{s} : Maybe<&2, S.Space>}, +rg: Wa.Regs(N.Prog.nums(g), v, s), +ej: {Nat.add(S.Own.count(own), 1n+List.length(&2, S.Entry, es)) == 1n+j : Nat}, ll: N.Lane.leaves(g, 1n+k, own, es, r, fs, id, cl, s, v)) -> Tops(k, N.Prog.two(g), j, cs, v):
  sized(g, own, es, r, fs, id, cl, k, j, s, cs, v, sm, vw, h8, h, e, rg, ej, ll, Nd.pages(cs, wh))
