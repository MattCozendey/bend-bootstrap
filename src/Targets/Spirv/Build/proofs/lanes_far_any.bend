# The state without the number of the first lane
# ==============================================
#
# A clause of the state with a number i of the first lane (the forms .far of ./lanes_now.bend) says what its plain form says, and more.

import Base
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N

def goes(i: Maybe<&2, N.Far>, g: N.Prog, l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: N.Lane.goes.far(i, g, l, own, c, es, cs, s, v)) -> N.Lane.goes(g, l, own, c, es, cs, s, v):
  match i g l h:
    case None{} N.Prog{_, _, _, _, _, _} _ h:
      h
    case Some{_} N.Prog{_, _, _, _, _, _} 0n Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+hs, Tuple{+k, Tuple{+last, Tuple{_, b}}}}}}}}}}}:
      (x, (z, (u, (w, (m, (ks, (j, (hs, (k, (last, b))))))))))
    case Some{_} N.Prog{_, _, _, _, _, _} 1n+_ h:
      h

def comes(i: Maybe<&2, N.Far>, g: N.Prog, l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: N.Lane.comes.far(i, g, l, own, c, es, cs, s, v)) -> N.Lane.comes(g, l, own, c, es, cs, s, v):
  match i g l h:
    case None{} N.Prog{_, _, _, _, _, _} _ h:
      h
    case Some{_} N.Prog{_, _, _, _, _, _} 0n Tuple{a, Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+j, Tuple{+k, Tuple{_, b}}}}}}}}:
      (a, (x, (z, (u, (w, (j, (k, b)))))))
    case Some{_} N.Prog{_, _, _, _, _, _} 1n+_ h:
      h

def gathers(i: Maybe<&2, N.Far>, g: N.Prog, l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: N.Lane.gathers.far(i, g, l, own, c, es, cs, s, v)) -> N.Lane.gathers(g, l, own, c, es, cs, s, v):
  match i g l h:
    case None{} N.Prog{_, _, _, _, _, _} _ h:
      h
    case Some{_} N.Prog{_, _, _, _, _, _} 0n Tuple{a, Tuple{a2, Tuple{+x0, Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+k, Tuple{+last, Tuple{_, b}}}}}}}}}}}}}:
      (a, (a2, (x0, (x, (z, (u, (w, (m, (ks, (j, (k, (last, b))))))))))))
    case Some{_} N.Prog{_, _, _, _, _, _} 1n+_ h:
      h

def ways(+i: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers,
  h: Gc.Alt(N.Lane.goes.far(i, g, l, own, c, es, cs, s, v), Gc.Alt(N.Lane.comes.far(i, g, l, own, c, es, cs, s, v), N.Lane.gathers.far(i, g, l, own, c, es, cs, s, v)))) ->
    Gc.Alt(N.Lane.goes(g, l, own, c, es, cs, s, v), Gc.Alt(N.Lane.comes(g, l, own, c, es, cs, s, v), N.Lane.gathers(g, l, own, c, es, cs, s, v))):
  match h:
    case Inl{a}:
      Inl{goes(i, g, l, own, c, es, cs, s, v, a)}
    case Inr{Inl{a}}:
      Inr{Inl{comes(i, g, l, own, c, es, cs, s, v, a)}}
    case Inr{Inr{a}}:
      Inr{Inr{gathers(i, g, l, own, c, es, cs, s, v, a)}}

# LEMMA
def task(+i: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, h: N.Task.goes.far(i, g, e, said, cs, bs, S.Task{own, S.Hand.runs{l}, S.Point.call{c}, es})) ->
  N.Task.goes(g, e, said, cs, bs, S.Task{own, S.Hand.runs{l}, S.Point.call{c}, es}):
  match h:
    case (re, (+v, (a, (b, (d, (+s, (f, k))))))):
      (re, (v, (a, (b, (d, (s, (f, ways(i, g, l, own, c, es, cs, s, v, k))))))))
