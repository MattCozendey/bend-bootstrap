# The start of a dispatch in the module of many lanes, as the module of one has it
# ================================================================================
#
# LEMMA near: B.Near of ./lanes_boots.bend gives So.Near of ./lanes_solo.bend, which says less: nothing of the words 46 to 49, and not why the memory has as many pages as before.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ./lanes_state.bend as S
import ./lanes_boots.bend as B
import ./lanes_boots_loop.bend as Blo
import ./lanes_solo.bend as So

def words(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +h: S.Words.both(Nat.sub(Sl.Slice.links(two), 39n), v, 0, 39n, u, 0, 39n)) -> Gc.And(S.Words.both(7n, v, 0, 39n, u, 0, 39n), S.Words.both(Nat.sub(Sl.Slice.links(two), 50n), v, 0, 50n, u, 0, 50n)):
  +n = Nat.sub(Sl.Slice.links(two), 39n)
  (Blo.tail(7n, n, v, 39n, 0n, u, {==}, h), Blo.tail(Nat.sub(Sl.Slice.links(two), 50n), n, v, 39n, 11n, u, K.le.refl(n), h))

def pages(-why: Data, +v: Mm.Buffers, +u: Mm.Buffers, h: B.Memory.pages(why, v, u)) -> B.Memory.pages(Unit, v, u):
  match h:
    case Inl{+a}:
      Inl{a}
    case Inr{Tuple{+e, Inl{Tuple{+s, _}}}}:
      Inr{(e, Inl{(s, Unit{})})}
    case Inr{Tuple{+e, Inr{+o}}}:
      Inr{(e, Inr{o})}

# LEMMA
def near(+keep: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: B.Near(keep, two, v, u)) -> So.Near(keep, two, v, u):
  (+a, (+b, ((+c, (+d, +e)), ((+f, +g), +r)))) = h
  (a, (b, ((c, (d, words(two, v, u, e))), ((pages(B.Told.all(two, v), v, u, f), g), r))))
