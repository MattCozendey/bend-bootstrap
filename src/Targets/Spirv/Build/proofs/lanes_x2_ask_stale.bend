# The word of the pages may be old, and N.Counted lets it be
# =========================================================
#
# The program asks for memory in the first module, and the host gives it: the word 34 stays as it was (made.count of ./lanes_solo_serve.bend) until the program writes it itself. The module of many lanes may come before that.
#
# LEMMA stale: with p in the word 34 and q pages, no fewer, N.Counted holds. LEMMA old: but the word is not the number of the pages when p is not q.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_ways.bend as Wy
import ./lanes_done_told.bend as To

def Mu() -> Data:
  Maybe<&2, U32>

# LEMMA
def stale(+u: Mm.Buffers, +p: U32, +q: U32, +h34: S.Control.is(u, 34, p), +lp: S.Yes(U32.is_lt(p, 65536)), +pa: N.Pages.are(u, 1, q), +le: S.Yes(U32.is_le(p, q))) -> N.Counted(u):
  (+lq, +sz) = pa
  (p, (U32.mul(q, 16384), (h34, (sz, (lp, (q, ((lq, {==}), le)))))))

# LEMMA
def old(+u: Mm.Buffers, +p: U32, +q: U32, +h34: S.Control.is(u, 34, p), +pa: N.Pages.are(u, 1, q), no: {p == q : U32} -> Empty, h: Wy.Count.true(u, 34, 1)) -> Empty:
  (+lq, +sz) = pa
  (+x, (+ex, (+lx, +sx))) = h
  no(Equal.trans(U32, p, x, q, K.some.inj(U32, p, x, Equal.trans(Mu(), Some{p}, Me.Read(u, 0, 34), Some{x}, Equal.sym(Mu(), Me.Read(u, 0, 34), Some{p}, h34), ex)), To.one(x, q, lx, lq, W.Size(u, 1), sx, sz)))
