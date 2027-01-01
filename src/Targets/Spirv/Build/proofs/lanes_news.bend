import Base
import ./lanes_block.bend as Bl
import ./lanes_meets.bend as Mt
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss

# The new frame of ./lanes_block.bend, in the words of ./lanes_meets.bend
# =======================================================================
#
# LEMMA new: Frames.new, which Is.next of ./lanes_block.bend says, is Frames.new of ./lanes_meets.bend. So New.law of ./lanes_road_law.bend is no premise any more: next.any has Cells.new in hand.

def lacks(xs: Bl.Words(), +w: Nt.Wd, h: Bl.Lacks(xs, w)) -> Mt.Lacks(xs, w):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{_, rest} Tuple{a, l}:
      (a, lacks(rest, w, l))

def frames(+w: Nat, +i: Nat, +c: Ss.Call, +d: Ss.Call, +w2: Nt.Wd, +n: Bl.Words(), h: Bl.Frames.new(w, i, c, d, w2, n)) -> Mt.Frames.new(w, i, c, d, w2, n):
  match h:
    case Inl{l}:
      Inl{l}
    case Inr{l}:
      Inr{lacks(Hp.Mem.words(i, n, 1n+w), w2, l)}

def at(p: Bl.Where, +i: Nat, +c: Ss.Call, +d: Ss.Call, +us: Bl.Words(), k: Ss.Here) -> Data:
  match p k:
    case Bl.Where{_, _, _, +w, _, _} Ss.Here{+n, _, _, _, _}:
      Mt.Frames.new(w, i, c, d, N.Call.word(d, us), n)

# LEMMA
def new(p: Bl.Where, +i: Nat, +c: Ss.Call, +d: Ss.Call, +us: Bl.Words(), k: Ss.Here, h: Bl.Cells.new(p, i, c, d, us, k)) -> at(p, i, c, d, us, k):
  match p k h:
    case Bl.Where{_, _, _, +w, _, _} Ss.Here{+n, _, _, _, _} +h:
      frames(w, i, c, d, N.Call.word(d, us), n, h)
