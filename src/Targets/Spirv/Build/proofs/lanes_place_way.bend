# The frames of the lane stay apart from the watched ones
# =======================================================
#
# The lane began above b frames that waited. LEMMA hop: over one block, the next call has no more than b frames, or its word is at none of the watched places. It needs the text Kept (GAP 6 of handover/gaps/INSIDE.txt), which is stronger than Frames.new of ./lanes_meets.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as S
import ./lanes_block.bend as Bl
import ./lanes_meets.bend as Mt
import ./lanes_next_way.bend as Nw

# The word w is at the place of one of these words
def Meet(w: Nt.Wd, x: Nt.Wd) -> Data:
  match w x:
    case Nt.Wd.ptr{_, _, +a, _} Nt.Wd.ptr{_, _, +b, _}:
      {Nat.is_eq(a, b) == True{} : Bool}
    case _ _:
      Empty

def Meets(xs: Bl.Words(), +w: Nt.Wd) -> Data:
  match xs:
    case Nil{}:
      Empty
    case Con{+x, rest}:
      Gc.Alt(Meet(w, x), Meets(rest, w))

def meet.not(w: Nt.Wd, x: Nt.Wd, h: Mt.Apart(w, x), k: Meet(w, x)) -> Empty:
  match w x h k:
    case Nt.Wd.ptr{_, _, +a, _} Nt.Wd.ptr{_, _, +b, _} +h +k:
      K.ft(Empty, Equal.trans(Bool, True{}, Nat.is_eq(a, b), False{}, Equal.sym(Bool, Nat.is_eq(a, b), True{}, k), h))
    case _ _ _ k:
      k

def meets.not(xs: Bl.Words(), +w: Nt.Wd, h: Mt.Lacks(xs, w), k: Meets(xs, w)) -> Empty:
  match xs h k:
    case Nil{} _ k:
      k
    case Con{+x, +rest} Tuple{h, _} Inl{k}:
      meet.not(w, x, h, k)
    case Con{+x, +rest} Tuple{_, h} Inr{k}:
      meets.not(rest, w, h, k)

# the text: the frames of the next call are at none of the watched places, but when they are the frames that waited, and these were at one
def Kept(+ws0: Nat, +i: Nat, +c: Ss.Call, +w: Nt.Wd, +m: Bl.Words(), +d: Ss.Call, +w2: Nt.Wd, +n: Bl.Words()) -> Data:
  Gc.Alt(Gc.And(Gc.Le(Bl.Len(S.Call.frames(d)), Bl.Len(Bl.Call.below(c))), Meets(Hp.Mem.words(i, m, 1n+ws0), Bl.Call.under(c, m, w))), Mt.Lacks(Hp.Mem.words(i, n, 1n+ws0), w2))

# the frames that wait at the call c, and those that it has
def Waits(+b: Nat, +ws0: Nat, +i: Nat, +c: Ss.Call, +w: Nt.Wd, +m: Bl.Words()) -> Data:
  Gc.Alt(Gc.Le(Bl.Len(Bl.Call.below(c)), b), Mt.Lacks(Hp.Mem.words(i, m, 1n+ws0), Bl.Call.under(c, m, w)))

def Far(+b: Nat, +ws0: Nat, +i: Nat, +d: Ss.Call, +w: Nt.Wd, +n: Bl.Words()) -> Data:
  Gc.Alt(Gc.Le(Bl.Len(S.Call.frames(d)), b), Mt.Lacks(Hp.Mem.words(i, n, 1n+ws0), w))

# LEMMA
def hop(+b: Nat, +ws0: Nat, +i: Nat, +c: Ss.Call, +w: Nt.Wd, +m: Bl.Words(), +d: Ss.Call, +w2: Nt.Wd, +n: Bl.Words(), h: Waits(b, ws0, i, c, w, m), k: Kept(ws0, i, c, w, m, d, w2, n)) -> Far(b, ws0, i, d, w2, n):
  match h k:
    case _ Inr{k}:
      Inr{k}
    case Inl{+h} Inl{Tuple{+le, _}}:
      Inl{K.le.trans(Bl.Len(S.Call.frames(d)), Bl.Len(Bl.Call.below(c)), b, le, h)}
    case Inr{+h} Inl{Tuple{_, +k}}:
      Empty.absurd(Far(b, ws0, i, d, w2, n), meets.not(Hp.Mem.words(i, m, 1n+ws0), Bl.Call.under(c, m, w), h, k))

# a call that gives no value to a frame: all its frames wait
def waits(+b: Nat, +ws0: Nat, +i: Nat, c: Ss.Call, +w: Nt.Wd, +m: Bl.Words(), t: {Mt.Takes(c) == False{} : Bool}, h: Far(b, ws0, i, c, w, m)) -> Waits(b, ws0, i, c, w, m):
  match c t h:
    case Ss.Call.done{_} _ h:
      h
    case Ss.Call.block{_, Fl.Way.frame{}, _, _} +t _:
      K.ft(Waits(b, ws0, i, c, w, m), t)
    case Ss.Call.block{_, Fl.Way.fun{_}, _, _} _ h:
      h
