# A Road goes on from other buffers
# =================================
#
# At the end of a dispatch the first lane writes words that its Road does not read: Near of ./lanes_boots.bend after such a step is Near from before it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/impl.bend as Sv
import ../../Model/proofs/up.bend as Up
import ../../Model/proofs/pages.bend as Pg
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_view.bend as Sw
import ../../Machine/proofs/wait_host.bend as Wh
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/settle.bend as Se
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as Hh
import ./lanes_boots_near.bend as Ne

def Mu2() -> Data:
  Maybe<&2, U32>

# the same words as Near, but none of them changes, and no other buffer
def Step(+keep: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  +o = Sl.Slice.links(two)
  Gc.And({Me.Read(v, 0, 0) == Me.Read(u, 0, 0) : Maybe<&2, U32>}, Gc.And(Gc.Alt({keep == False{} : Bool}, S.Words.both(2n, v, 0, 3n, u, 0, 3n)), Gc.And(Gc.And(S.Words.both(18n, v, 0, 16n, u, 0, 16n), Gc.And(S.Words.both(3n, v, 0, 35n, u, 0, 35n), S.Words.both(Nat.sub(o, 39n), v, 0, 39n, u, 0, 39n))),
    Gc.And(Gc.And({Me.Read(v, 0, 34) == Me.Read(u, 0, 34) : Maybe<&2, U32>}, {Me.Read(v, 0, 38) == Me.Read(u, 0, 38) : Maybe<&2, U32>}), Gc.And(S.Words.both(4n, v, 0, Nat.add(o, 96n), u, 0, Nat.add(o, 96n)),
      Gc.And({Mm.Buffers.at(v, 1) == Mm.Buffers.at(u, 1) : Maybe<&2, Mm.Buffer>}, Gc.And({Mm.Buffers.at(v, 2) == Mm.Buffers.at(u, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(v, 3) == Mm.Buffers.at(u, 3) : Maybe<&2, Mm.Buffer>})))))))

def pages(+v: Mm.Buffers, +u: Mm.Buffers, +x: Mm.Buffers, +i: U32, +b: U32, +e: {Me.Read(v, 0, i) == Me.Read(u, 0, i) : Maybe<&2, U32>}, h: B.Pages.near(u, x, i, b)) -> B.Pages.near(v, x, i, b):
  match h:
    case Inl{+f}:
      Inl{Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, i), Me.Read(u, 0, i), Me.Read(x, 0, i), e, f)}
    case Inr{+f}:
      Inr{f}

def word(+v: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, +e: {Mm.Buffers.at(v, b) == Mm.Buffers.at(u, b) : Maybe<&2, Mm.Buffer>}) -> {Me.Read(v, b, i) == Me.Read(u, b, i) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, i)), Mm.Buffers.at(v, b), Mm.Buffers.at(u, b), e)

def spare(+v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +eb: {Me.Read(v, 0, G.Reg.base()) == Me.Read(u, 0, G.Reg.base()) : Maybe<&2, U32>}, h: B.Spare.is(u, i)) -> B.Spare.is(v, i):
  match h:
    case Tuple{+b, Tuple{+a, +e}}:
      (b, (Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, G.Reg.base()), Me.Read(u, 0, G.Reg.base()), Some{b}, eb, a), e))

def memory.words(n: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +x: Mm.Buffers, +e: {Mm.Buffers.at(v, 1) == Mm.Buffers.at(u, 1) : Maybe<&2, Mm.Buffer>}, +eb: {Me.Read(v, 0, G.Reg.base()) == Me.Read(u, 0, G.Reg.base()) : Maybe<&2, U32>}, h: B.Memory.words(n, u, x)) -> B.Memory.words(n, v, x):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{Inl{+f}, more}:
      (Inl{Equal.trans(Maybe<&2, U32>, Me.Read(v, 1, Gr.U(p)), Me.Read(u, 1, Gr.U(p)), Me.Read(x, 1, Gr.U(p)), word(v, u, 1, Gr.U(p), e), f)}, memory.words(p, v, u, x, e, eb, more))
    case 1n++p Tuple{Inr{Tuple{+s, +f}}, more}:
      (Inr{(spare(v, u, Gr.U(p), eb, s), f)}, memory.words(p, v, u, x, e, eb, more))

def size(+v: Mm.Buffers, +u: Mm.Buffers, +b: U32, +e: {Mm.Buffers.at(v, b) == Mm.Buffers.at(u, b) : Maybe<&2, Mm.Buffer>}) -> {W.Size(v, b) == W.Size(u, b) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => W.Size.of(m), Mm.Buffers.at(v, b), Mm.Buffers.at(u, b), e)

def sized(+v: Mm.Buffers, +u: Mm.Buffers, +x: Mm.Buffers, +b: U32, +e: {Mm.Buffers.at(v, b) == Mm.Buffers.at(u, b) : Maybe<&2, Mm.Buffer>}, h: B.Sized(u, x, b)) -> B.Sized(v, x, b):
  Hh.sized.back(v, u, x, b, size(v, u, b, e), h)

def memory(+v: Mm.Buffers, +u: Mm.Buffers, +x: Mm.Buffers, +e: {Mm.Buffers.at(v, 1) == Mm.Buffers.at(u, 1) : Maybe<&2, Mm.Buffer>}, +eb: {Me.Read(v, 0, G.Reg.base()) == Me.Read(u, 0, G.Reg.base()) : Maybe<&2, U32>}, h: B.Memory.near(u, x)) -> B.Memory.near(v, x):
  match h:
    case Inl{+f}:
      Inl{Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 1), Mm.Buffers.at(u, 1), Mm.Buffers.at(x, 1), e, f)}
    case Inr{Tuple{+n, Tuple{+s, Tuple{+z, +w}}}}:
      Inr{(n, (Equal.trans(Maybe<&2, U32>, W.Size(v, 1), W.Size(u, 1), Some{n}, size(v, u, 1, e), s), (sized(v, u, x, 1, e, z), memory.words(U32.to_nat(n), v, u, x, e, eb, w))))}

def grown(+v: Mm.Buffers, +u: Mm.Buffers, +x: Mm.Buffers, +b: U32, +e: {Mm.Buffers.at(v, b) == Mm.Buffers.at(u, b) : Maybe<&2, Mm.Buffer>}, h: B.Grown(u, x, b)) -> B.Grown(v, x, b):
  match h:
    case Inl{+f}:
      Inl{Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, b), Mm.Buffers.at(u, b), Mm.Buffers.at(x, b), e, f)}
    case Inr{Tuple{+z, Tuple{+n, Tuple{+s, +w}}}}:
      Inr{(Equal.trans(Maybe<&2, U32>, W.Size(x, b), W.Size(u, b), W.Size(v, b), z, Equal.sym(Maybe<&2, U32>, W.Size(v, b), W.Size(u, b), size(v, u, b, e))), (n, (Equal.trans(Maybe<&2, U32>, W.Size(v, b), W.Size(u, b), Some{n}, size(v, u, b, e), s), Hh.same.words(U32.to_nat(n), v, u, x, b, e, w))))}

def low.mid(+two: Nat) -> {Nat.is_lt(15n, Nat.sub(Sl.Slice.links(two), 39n)) == True{} : Bool}:
  {==}

# LEMMA. The first lane does not ask for itself in v
def near(+keep: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +x: Mm.Buffers, +sh: B.Short.is(two, v, False{}), a: Step(keep, two, v, u), n: B.Near(keep, two, u, x)) -> B.Near(keep, two, v, x):
  match a n:
    case Tuple{+a0, Tuple{+ak, Tuple{Tuple{+a1, Tuple{+a2, +a3}}, Tuple{Tuple{+a4, +a5}, Tuple{+a6, Tuple{+m1, Tuple{+m2, +m3}}}}}}} Tuple{+n0, Tuple{+nk, Tuple{Tuple{+n1, Tuple{+n2, +n3}}, Tuple{Tuple{+n4, +n5}, Tuple{+n6, Tuple{+g1, Tuple{+g2, +g3}}}}}}}:
      +o = Sl.Slice.links(two)
      (Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 0), Me.Read(u, 0, 0), Me.Read(x, 0, 0), a0, n0), (Hh.low.back(keep, v, u, x, size(v, u, 1, m1), ak, nk), ((Hh.both.trans(18n, v, u, x, 16n, a1, n1), (Hh.both.trans(3n, v, u, x, 35n, a2, n2), Hh.both.trans(Nat.sub(o, 39n), v, u, x, 39n, a3, n3))),
        ((Hh.count.back(B.Told.all(two, u), B.Told.all(two, v), v, u, x, a4, size(v, u, 1, m1), _ => Inl{sh}, n4), pages(v, u, x, 38, 2, a5, n5)), (Hh.both.trans(4n, v, u, x, Nat.add(o, 96n), a6, n6), (memory(v, u, x, m1, Hh.both.at(Nat.sub(o, 39n), 15n, v, 0, 39n, u, low.mid(two), a3), g1), (grown(v, u, x, 2, m2, g2), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 3), Mm.Buffers.at(u, 3), Mm.Buffers.at(x, 3), m3, g3))))))))

# LEMMA. The Road goes on after such a step
def road(k: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +keep: Bool, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +sh: B.Short.is(N.Prog.two(g), v, False{}), +a: Step(keep, N.Prog.two(g), v, u), h: B.Road(k, d, g, fx, s, keep, o, xs, z, v)) -> B.Road(k, d, g, fx, s, keep, o, xs, z, u):
  match k h:
    case 0n no:
      no
    case 1n+p Tuple{pl, f}:
      (pl, +x => n => f(x)(near(keep, N.Prog.two(g), v, u, x, sh, a, n)))
