# The forks of a way, noted
# =========================
#
# The lane noted the first ones of the forks that it pushed on its way to the call d. LEMMA forks: each of them is a frame of d, above the one before it, and the lane has the two halves of its word.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_words.bend as Lw
import ./lanes_frame.bend as Fr
import ./lanes_block.bend as Bl
import ./lanes_next_frames.bend as Nf
import ./lanes_next_notes.bend as No

def Joint(+ys: N.Halfs(), +zs: N.Halfs()) -> N.Halfs():
  List.append(&2, N.Half, ys, zs)

def Out(+ys: N.Halfs(), +d: Ss.Call, +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +w: Nt.Wd, +k: Nat) -> Data:
  Hp.Ex(No.Noteds(), zs => Gc.And(N.Noted.fine(zs, d, k), No.Heads(ys, zs, n, ms, Nf.Len(S.Call.frames(d)), m, w)))

def sames(y: S.Lay, +m: H.Mem()) -> Nf.Sames(m, m, y):
  match y:
    case S.Lay{+new, +old}:
      (Kp.same.refl(new, m), Kp.same.refl(old, m))

def snd(-A: Data, -B: Data, h: Gc.And(A, B)) -> B:
  (_, b) = h
  b

def one(+d: Ss.Call, +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +shown: H.Spots(), +s: S.Space, +w: Nt.Wd, +f: Fl.Frame, +fs: S.Frames(), +lo: U32, +hi: U32, +on: N.On(S.Call.frames(d), Con{f, fs}), hx: Lr.Is(n, No.Ptr(Nf.Len(S.Call.frames(d)), m, w, fs), lo, hi), +h: S.Holds(m, S.Space.lay(s), shown, Re.Frames.tree(S.Call.frames(d)), w)) ->
  Lw.Is(n, ms, No.Ptr(Nf.Len(S.Call.frames(d)), m, w, fs), lo, hi):
  +i = Nat.sub(Nf.Len(S.Call.frames(d)), 1n+Nf.Len(fs))
  Fr.held(S.Cells{m, shown, Nil{}, Nil{}}, s, f, fs, n, ms, No.Ptr(Nf.Len(S.Call.frames(d)), m, w, fs), lo, hi, hx,
    snd({N.Frame.down(i, m, w) == N.Frame.down(i, m, w) : Nt.Wd}, S.Holds(m, S.Space.lay(s), shown, Re.Frames.tree(Con{f, fs}), No.Ptr(Nf.Len(S.Call.frames(d)), m, w, fs)), Nf.down(S.Call.frames(d), Con{f, fs}, m, m, S.Space.lay(s), shown, w, sames(S.Space.lay(s), m), Kp.same.refl(shown, m), on, h)))

def out.con(+ys: N.Halfs(), +d: Ss.Call, +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +w: Nt.Wd, +k: Nat, +f: Fl.Frame, +fs: S.Frames(), +lo: U32, +hi: U32, on: N.On(S.Call.frames(d), Con{f, fs}), l: Gc.Le(k, Nf.Len(fs)), hx: Lw.Is(n, ms, No.Ptr(Nf.Len(S.Call.frames(d)), m, w, fs), lo, hi), r: Out(ys, d, n, ms, m, w, 1n+Nf.Len(fs))) -> Out(Con{N.Half{lo, hi}, ys}, d, n, ms, m, w, k):
  match r:
    case Tuple{+zs, Tuple{a, b}}:
      (Con{S.Noted{f, fs}, zs}, (((on, l), a), (hx, b)))

def go(ys: N.Halfs(), +zs: N.Halfs(), +d: Ss.Call, +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +shown: H.Spots(), +s: S.Space, +w: Nt.Wd, +k: Nat, h: Bl.Forks.at(Joint(ys, zs), n, d, m, w, k), +x: S.Holds(m, S.Space.lay(s), shown, Re.Frames.tree(S.Call.frames(d)), w)) -> Out(ys, d, n, ms, m, w, k):
  match ys h:
    case Nil{} _:
      (Nil{}, (Unit{}, Unit{}))
    case Con{N.Half{+lo, +hi}, +rest} Tuple{+f, Tuple{+fs, Tuple{+on, Tuple{l, Tuple{hx, r}}}}}:
      out.con(rest, d, n, ms, m, w, k, f, fs, lo, hi, on, l, one(d, n, ms, m, shown, s, w, f, fs, lo, hi, on, hx, x), go(rest, zs, d, n, ms, m, shown, s, w, 1n+Nf.Len(fs), r, x))

# LEMMA
def forks(+ys: N.Halfs(), +hs: N.Halfs(), +d: Ss.Call, +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +shown: H.Spots(), +s: S.Space, +w: Nt.Wd, +k: Nat, st: N.Halves.start(ys, hs), +h: Bl.Forks.at(hs, n, d, m, w, k), +x: S.Holds(m, S.Space.lay(s), shown, Re.Frames.tree(S.Call.frames(d)), w)) -> Out(ys, d, n, ms, m, w, k):
  match st:
    case Tuple{+zs, +e}:
      go(ys, zs, d, n, ms, m, shown, s, w, k, (%e : Bl.Forks.at(_, n, d, m, w, k); h), x)
