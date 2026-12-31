import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R

# What a run by areas says of its end
# ===================================

# a run has one end
def Kept(+bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32) -> Data:
  Gc.And({Me.Read(cs, 0, j) == Me.Read(bs, 0, j) : Maybe<&2, U32>}, {W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>})

def Bs.of(+bs: Mm.Buffers, m: Maybe<&2, Me.St>) -> Mm.Buffers:
  match m:
    case Some{Me.St{_, cs}}:
      cs
    case None{}:
      bs

def kept.of(z: R.State, +m: Maybe<&2, Me.St>, +vs: List<&2, U32>, +fs: V.Facts(), +bs: Mm.Buffers, +rs: Ar.Areas(), +s: U32, +j: U32, +cs: Mm.Buffers, e: {m == Some{Me.St{L.Puts(V.Un(R.State.us(z), rs), vs), cs}} : Maybe<&2, Me.St>}, q: R.Ends(m, z, vs, fs, bs, rs, s, 0, j)) -> Kept(bs, cs, j):
  match z e q:
    case R.State{+us, _} e Tuple{+ds, (run, (_, (_, k)))}:
      +ws = L.Puts(V.Un(us, rs), vs)
      %Equal.cong(Maybe<&2, Me.St>, Mm.Buffers, z => Bs.of(bs, z), Some{Me.St{ws, ds}}, Some{Me.St{ws, cs}}, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{ws, ds}}, m, Some{Me.St{ws, cs}}, Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{ws, ds}}, run), e)) : Kept(bs, _, j)
      k

def open(z: R.State, +m: Maybe<&2, Me.St>, +vs: List<&2, U32>, +fs: V.Facts(), +bs: Mm.Buffers, +rs: Ar.Areas(), +s: U32, +i: U32, +j: U32, q: R.Ends(m, z, vs, fs, bs, rs, s, i, j)) ->
  Hp.Ex(Mm.Buffers, cs => Gc.And({m == Some{Me.St{L.Puts(V.Un(R.State.us(z), rs), vs), cs}} : Maybe<&2, Me.St>}, Gc.And(V.All(R.State.ps(z), rs, s, cs), {Me.Read(cs, i, j) == Me.Read(bs, i, j) : Maybe<&2, U32>}))):
  match z q:
    case R.State{_, _} Tuple{+cs, (run, ((_, (_, (_, al))), (_, (k, _))))}:
      (cs, (run, (al, k)))
