# Arrays.at of lanes_state.bend says of the word 1 of the memory only that the buffer 2 has its words and its pages. It does not say that the word is a memory of arrays: here its word 4,
# which counts the words of the gaps, is no number, and there is no list of blocks for it. A collection needs one (C.Arrays, A.Flat.is), also with no array in the program.
import Base
import ../src/Shared/proofs/kit.bend as K
import ../src/Shared/proofs/nums.bend as Nms
import ../src/Compiler/Native/impl.bend as Nt
import ../src/Compiler/Runtime/proofs/arr_spec.bend as A
import ../src/Targets/Spirv/Model/shared/memory.bend as Mm
import ../src/Targets/Spirv/Link/proofs/rel.bend as Lr
import ../src/Targets/Spirv/Link/proofs/state.bend as Ls

def Row() -> List<&2, Nt.Wd>:
  +o = {Nt.Wd.num{0n} : Nt.Wd}
  [o, o, o, o, Nt.Wd.none{}]

def Bad() -> Nt.Wd:
  Nt.Wd.flat{Row(), 1n}

def said(+n: Lr.Nums, +v: Mm.Buffers, ws: Ls.Words(Row(), n, v, 2, 0n), h: Ls.Counts(v, 2, Nms.n18(), 1n)) -> Ls.Arrays(Bad(), n, v):
  (ws, h)

def Is.num(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.num{_}:
      True{}
    case _:
      False{}

def none(+ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(Bad(), ds, max)) -> Empty:
  (_, ((_, (_, ((+n, (e, _)), _))), _)) = h
  K.ff(Empty, Equal.cong(Nt.Wd, Bool, w => Is.num(w), Nt.Wd.none{}, Nt.Wd.num{n}, e))
