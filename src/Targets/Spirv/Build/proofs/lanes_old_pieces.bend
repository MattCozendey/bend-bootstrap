# The pieces when the program halts or goes back
# ==============================================
#
# The first lane that halts, or goes back to its checkpoint, writes none of the words base, many and class, and not the word of the pieces of the bank that it read. So what the state had of the pieces while the program ran (N.Read.pieces and
# N.Pieces.are) is N.Old.pieces after it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_went_still.bend as Ws

def keep(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +x: U32, +e: Ws.Keeps(two, v, u, i), h: S.Link.is(v, two, i, x)) -> S.Link.is(u, two, i, x):
  Equal.trans(Maybe<&2, U32>, S.Link(u, two, i), S.Link(v, two, i), Some{x}, Equal.sym(Maybe<&2, U32>, S.Link(v, two, i), S.Link(u, two, i), e), h)

# the three words of the pieces stay
def Same(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Ws.Keeps(two, v, u, G.At.base()), Gc.And(Ws.Keeps(two, v, u, G.At.many()), Ws.Keeps(two, v, u, G.At.class())))

def are(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, +cs: S.Cells, +s: Same(two, v, u), h: N.Pieces.are(v, two, m, p, k, c, cs)) -> N.Pieces.are(u, two, m, p, k, c, cs):
  match s h:
    case Tuple{+a, Tuple{+b, +d}} Inl{Tuple{e, Tuple{x, Tuple{y, Tuple{z, r}}}}}:
      Inl{(e, (keep(two, v, u, G.At.base(), p, a, x), (keep(two, v, u, G.At.many(), k, b, y), (keep(two, v, u, G.At.class(), c, d, z), r))))}
    case _ Inr{x}:
      Inr{x}

def read(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +b: U32, +p: U32, +k: U32, +c: U32, +cs: S.Cells, +e: Ws.Keeps(two, v, u, U32.add(G.At.pieces(), b)), h: N.Read.pieces(v, two, b, p, k, c, cs)) -> N.Read.pieces(u, two, b, p, k, c, cs):
  match h:
    case Inl{Tuple{x, r}}:
      Inl{(keep(two, v, u, U32.add(G.At.pieces(), b), N.Pieces.word(G.Mode.many(), p, k, c), e, x), r)}
    case Inr{Tuple{x, r}}:
      Inr{(keep(two, v, u, U32.add(G.At.pieces(), b), 0, e, x), r)}

# LEMMA
def old(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +b: U32, +m: U32, +p: U32, +k: U32, +c: U32, +cs: S.Cells, +s: Same(two, v, u), +e: Ws.Keeps(two, v, u, U32.add(G.At.pieces(), b)), r: N.Read.pieces(v, two, b, p, k, c, cs), h: N.Pieces.are(v, two, m, p, k, c, cs)) -> N.Old.pieces(u, two, b, p, k, c, cs):
  (read(two, v, u, b, p, k, c, cs, e, r), (m, are(two, v, u, m, p, k, c, cs, s, h)))
