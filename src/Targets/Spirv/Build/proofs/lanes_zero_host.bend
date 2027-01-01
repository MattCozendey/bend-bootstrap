# The words behind the last array are 0, also after the host gave more pages (N.Arrays.stay of lanes_now.bend)
# ===========================================================================================================

import Base
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Vi
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Mt
import ../../Link/proofs/cells.bend as Ce
import ./lanes_state.bend as S
import ./lanes_now.bend as N

def All() -> Data:
  Maybe<&2, Mt.Tree<Word(Nms.n32())>>

def zero.of(a: Maybe<&2, Mm.Buffer>, b: Maybe<&2, Mm.Buffer>, +k: Nat, e: {N.Buffer.all(b) == N.Buffer.all(a) : All()}, z: Ce.BufTreeZero(a, k)) -> Ce.BufTreeZero(b, k):
  match a b:
    case _ None{}:
      Unit{}
    case None{} Some{Mm.Buffer{_, +ws, _}}:
      K.none.some(Mt.Tree<Word(Nms.n32())>, Ce.TreeZero(ws, Nms.n32(), 0n, 1n, k), ws, Equal.sym(All(), Some{ws}, None{}, e))
    case Some{Mm.Buffer{_, +us, _}} Some{Mm.Buffer{_, +ws, _}}:
      %K.some.inj(Mt.Tree<Word(Nms.n32())>, us, ws, Equal.sym(All(), Some{ws}, Some{us}, e)) : Ce.TreeZero(_, Nms.n32(), 0n, 1n, k)
      z

# LEMMA
def host(+v: Mm.Buffers, +w: Mm.Buffers, +a: Nt.Wd, e: N.Arrays.stay(v, w), z: S.Arrays.zero(v, a)) -> S.Arrays.zero(w, a):
  zero.of(Mm.Buffers.at(v, 2), Mm.Buffers.at(w, 2), Nat.double(Vi.Wds.length(Nt.Flat.ws(a))), e, z)
