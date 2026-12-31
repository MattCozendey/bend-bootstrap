import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice_view.bend as Sv
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/refs.bend as Rf
import ./lanes_first.bend as Fi
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_state.bend as S

# What the host gives
# ===================
#
# M.Fits of ./lanes_main.bend, taken apart: the number of the turns, the size of a slice, and that each link of the first lane can be read.

def Given(+two: Nat, +w: Nat, +bs: Mm.Buffers) -> Data:
  Gc.And(Sw.Small(two), Gc.And(Gc.Le(w, N.Lanes.most()), Gc.And({Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, Gc.And(Hp.Ex(U32, t => {Me.Read(bs, 0, 2) == Some{t} : Maybe<&2, U32>}), Gc.And(M.Whole(bs, 1), Hp.Ex(U32, n => Gc.And({W.Size(bs, 0) == Some{n} : Maybe<&2, U32>}, Gc.And({Nu.fits(Nm.n30(), U32.to_nat(n)) == True{} : Bool}, Gc.Le(Sl.Slice.size(two), U32.to_nat(n))))))))))

def slices(+z: Nat) -> Gc.Le(z, Nat.add(Nat.mul(N.Lanes.most(), z), N.Lanes.most())):
  K.le.trans(z, Nat.mul(N.Lanes.most(), z), Nat.add(Nat.mul(N.Lanes.most(), z), N.Lanes.most()), K.le.add(z, Nat.mul(63n, z)), K.le.add(Nat.mul(N.Lanes.most(), z), N.Lanes.most()))

# LEMMA
def given(d: M.Disp, +two: Nat, +w: Nat, +bs: Mm.Buffers, h: M.Fits(d, two, w, bs)) -> Given(two, w, bs):
  match d h:
    case M.Disp{+n, +size, +k} Tuple{+e, Tuple{_, Tuple{Tuple{+s, +f}, Tuple{+le, Tuple{+c4, Tuple{Tuple{+t, Tuple{+c2, _}}, Tuple{+wh, _}}}}}}}:
      (Sw.small(two, size, le), ((%Equal.sym(Nat, w, M.Wide(n), e) : Gc.Le(_, N.Lanes.most()); Mx.min.l(N.Lanes.most(), Nat.pow(2n, U32.log2(Gr.U(n))))), (c4, ((t, c2), (wh, (size, (s, (f, K.le.trans(Sl.Slice.size(two), Nat.add(Nat.mul(N.Lanes.most(), Sl.Slice.size(two)), N.Lanes.most()), U32.to_nat(size), slices(Sl.Slice.size(two)), le)))))))))

def in.of(+two: Nat, +bs: Mm.Buffers, +i: Nat, +n: U32, +hi: Gc.Le(1n+i, 128n), +s: {W.Size(bs, 0) == Some{n} : Maybe<&2, U32>}, +f: {Nu.fits(Nm.n30(), U32.to_nat(n)) == True{} : Bool}, +le: Gc.Le(Sl.Slice.size(two), U32.to_nat(n))) -> W.In(bs, 0, Gr.U(Nat.add(Sl.Slice.links(two), i))):
  +j = {Nat.add(Sl.Slice.links(two), i) : Nat}
  +m = U32.to_nat(n)
  +b = {K.le.trans(1n+j, Sl.Slice.size(two), m, Fi.link.lt(i, two, hi), le) : Gc.Le(1n+j, m)}
  +g = {Nu.fits.le(Nm.n30(), j, m, K.le.trans(j, 1n+j, m, K.le.right(1n, j), b), f) : {Nu.fits(Nm.n30(), j) == True{} : Bool}}
  +e = {Equal.trans(U32, Gr.U(m), U32.from_nat(m), n, Equal.sym(U32, U32.from_nat(m), Gr.U(m), Nu.u32.from(m)), Na.from.to(n)) : {Gr.U(m) == n : U32}}
  (n, (s, K.and.i(U32.is_lt(Gr.U(j), 1073741824), U32.is_lt(Gr.U(j), n), Fm.lt.pow30(j, g), (%e : {U32.is_lt(Gr.U(j), _) == True{} : Bool}; Sv.u.lt(j, m, Nu.fits.more(Nm.n30(), 2n, j, g), Nu.fits.more(Nm.n30(), 2n, m, f), K.le.lt(j, m, b))))))

def Known(+two: Nat, +bs: Mm.Buffers, +i: U32) -> Data:
  Hp.Ex(U32, x => S.Link.is(bs, two, i, x))

# LEMMA: a link of the first lane. q: its number, written out
def link(+two: Nat, +w: Nat, +bs: Mm.Buffers, +i: Nat, +q: U32, +hi: Gc.Le(1n+i, 128n), +e: {Gr.U(i) == q : U32}, h: Given(two, w, bs)) -> Known(two, bs, q):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+n, Tuple{+s, Tuple{+f, +le}}}}}}}}:
      %e : Known(two, bs, _)
      %Gr.nat(Sl.Slice.links(two), i) : Sigma<&2, &2, U32, x => {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}>
      Rf.read.in(bs, 0, Gr.U(Nat.add(Sl.Slice.links(two), i)), in.of(two, bs, i, n, hi, s, f, le))

# how many lanes are free, in the bank b
def free(+two: Nat, +w: Nat, +bs: Mm.Buffers, b: Bool, +h: Given(two, w, bs)) -> Known(two, bs, U32.add(G.At.free.said(), Me.Bit(b))):
  match b:
    case True{}:
      link(two, w, bs, 108n, 108, {==}, {==}, h)
    case False{}:
      link(two, w, bs, 107n, 107, {==}, {==}, h)
