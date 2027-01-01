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

def apart(w: Nt.Wd, x: Nt.Wd, h: Bl.Apart(w, x)) -> Mt.Apart(w, x):
  match w x h:
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.ptr{_, _, _, _} h:
      h
    case Nt.Wd.ctor{_} _ _:
      Unit{}
    case Nt.Wd.odd{_} _ _:
      Unit{}
    case Nt.Wd.lab{_} _ _:
      Unit{}
    case Nt.Wd.rfl{} _ _:
      Unit{}
    case Nt.Wd.opq{} _ _:
      Unit{}
    case Nt.Wd.nil{} _ _:
      Unit{}
    case Nt.Wd.nat{_} _ _:
      Unit{}
    case Nt.Wd.word{_, _} _ _:
      Unit{}
    case Nt.Wd.u32{_} _ _:
      Unit{}
    case Nt.Wd.fun{_} _ _:
      Unit{}
    case Nt.Wd.exp{_} _ _:
      Unit{}
    case Nt.Wd.none{} _ _:
      Unit{}
    case Nt.Wd.hdr{_, _} _ _:
      Unit{}
    case Nt.Wd.fwd{_} _ _:
      Unit{}
    case Nt.Wd.adr{_} _ _:
      Unit{}
    case Nt.Wd.num{_} _ _:
      Unit{}
    case Nt.Wd.arr{_, _, _, _} _ _:
      Unit{}
    case Nt.Wd.flat{_, _} _ _:
      Unit{}
    case Nt.Wd.slot{_, _} _ _:
      Unit{}
    case Nt.Wd.raw{_} _ _:
      Unit{}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.ctor{_} _:
      Unit{}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.odd{_} _:
      Unit{}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.lab{_} _:
      Unit{}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.rfl{} _:
      Unit{}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.opq{} _:
      Unit{}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.nil{} _:
      Unit{}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.nat{_} _:
      Unit{}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.word{_, _} _:
      Unit{}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.u32{_} _:
      Unit{}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.fun{_} _:
      Unit{}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.exp{_} _:
      Unit{}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.none{} _:
      Unit{}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.hdr{_, _} _:
      Unit{}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.fwd{_} _:
      Unit{}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.adr{_} _:
      Unit{}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.num{_} _:
      Unit{}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.arr{_, _, _, _} _:
      Unit{}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.flat{_, _} _:
      Unit{}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.slot{_, _} _:
      Unit{}
    case Nt.Wd.ptr{_, _, _, _} Nt.Wd.raw{_} _:
      Unit{}

def lacks(xs: Bl.Words(), +w: Nt.Wd, h: Bl.Lacks(xs, w)) -> Mt.Lacks(xs, w):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{x, rest} Tuple{a, l}:
      (apart(w, x, a), lacks(rest, w, l))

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
