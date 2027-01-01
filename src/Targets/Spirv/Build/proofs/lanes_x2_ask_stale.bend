# Change.law of ./lanes_x2_ask.bend is not true: the word of the pages may be old
# =================================================================================
#
# The program asks for memory in the first module, and the host gives it: the word 34 stays as it was (made.count of ./lanes_solo_serve.bend) until the program writes it itself. On.Waits
# lets this state be. When the module of many lanes comes now, no lane is at work, as each such state counts the pages of the memory (N.Counted).
#
# LEMMA stale: with p in the word 34 and q pages, p not q, X.Work does not hold.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_first.bend as Fi
import ./lanes_x2.bend as X
import ./lanes_x2_act.bend as Ac
import ./lanes_done_told.bend as To
import ./lanes_x2_ask_heard.bend as He

def Mu() -> Data:
  Maybe<&2, U32>

def same(+u: Mm.Buffers, +p: U32, +q: U32, +h34: S.Control.is(u, 34, p), +pa: N.Pages.are(u, 1, q), h: N.Counted(u)) -> {p == q : U32}:
  (+lq, +sz) = pa
  (+x, (+n, (+ex, (+en, (+lx, +exact))))) = h
  +e = {To.one(x, q, lx, lq, W.Size(u, 1), (%exact : {W.Size(u, 1) == Some{_} : Mu()}; en), sz) : {x == q : U32}}
  Equal.trans(U32, p, x, q, K.some.inj(U32, p, x, Equal.trans(Mu(), Some{p}, Me.Read(u, 0, 34), Some{x}, Equal.sym(Mu(), Me.Read(u, 0, 34), Some{p}, h34), ex)), e)

# LEMMA
def stale(+z: X.Fixed, +t: N.Turn, +bs: Mm.Buffers, +c: Maybe<&2, Nat>, +p: U32, +q: U32, +o: Fi.Zero(128n, Mm.Buffers.settle(bs), X.Fixed.two(z)), +h34: S.Control.is(Mm.Buffers.settle(bs), 34, p), +pa: N.Pages.are(Mm.Buffers.settle(bs), 1, q), no: {p == q : U32} -> Empty, h: X.Work(True{}, z, t, bs, c)) -> Empty:
  (+a, (_, ((+b, _), _))) = h
  +u = Mm.Buffers.settle(bs)
  no(same(u, p, q, h34, pa, Ac.counted(t, a, u, (%He.started(X.Fixed.two(z), u, o) : N.Between(t, a, _); b))))
