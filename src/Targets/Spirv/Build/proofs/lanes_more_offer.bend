# The offer of a frame that waits, when its header has the flag 1
# ===============================================================
#
# choose: the frame f with a quiet block has an offer that is fine, with the call beside it or without one. known: the program has the block of each frame that waits in a task, since each such frame waits in the
# program, or in the work for an offer of it (./lanes_offer_real.bend), or it only calls.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/forks.bend as Fk
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ./lanes_state.bend as T
import ./lanes_tasks_entries.bend as E
import ./lanes_blank.bend as Bl
import ./lanes_live.bend as V
import ./lanes_offer_real.bend as R
import ./lanes_quiet_choice.bend as Qc
import ./lanes_sizes.bend as Z

def Fine(+bs: T.Blocks(), +f: Fl.Frame) -> Data:
  Hp.Ex(Nc.Beside, b => T.Offer.fine(bs, T.Offer{f, b}))

def chosen(+bs: T.Blocks(), +g: Nt.Fn, +vs: Fl.Val, +a: Fl.Block, +e: {Fl.Block.find(bs, g) == Some{a} : Maybe<&2, Fl.Block>}, +q: {Fk.Block.is_quiet(a) == True{} : Bool}, x: Maybe<&2, Nc.Beside>, +i: {Nc.Frame.beside(Z.Block.size(a), bs, [0n], Fl.Frame{g, vs}, Fl.Val.opq{}) == x : Maybe<&2, Nc.Beside>}) -> Fine(bs, Fl.Frame{g, vs}):
  match x:
    case Some{+b}:
      (b, Inl{(Z.Block.size(a), i)})
    case None{}:
      (T.Offer.none(Fl.Frame{g, vs}), Inr{({==}, (a, (e, (q, i))))})

# LEMMA
def choose(+bs: T.Blocks(), +g: Nt.Fn, +vs: Fl.Val, +a: Fl.Block, +e: {Fl.Block.find(bs, g) == Some{a} : Maybe<&2, Fl.Block>}, +q: {Fk.Block.is_quiet(a) == True{} : Bool}) -> Fine(bs, Fl.Frame{g, vs}):
  chosen(bs, g, vs, a, e, q, Nc.Frame.beside(Z.Block.size(a), bs, [0n], Fl.Frame{g, vs}, Fl.Val.opq{}), {==})

def calls(+bs: T.Blocks(), f: Fl.Frame, h: R.Frame.calls(bs, f)) -> V.Known(bs, f):
  match f:
    case Fl.Frame{+g, _}:
      (+t, +e) = h
      (Fl.Block.apply(t), e)

# the program has the block, or the frame waits there
def Why(+bs: T.Blocks(), +s: Fl.Step, +f: Fl.Frame) -> Data:
  Gc.Alt(V.Known(bs, f), V.Waited(bs, s, f))

def at(+own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +f: Fl.Frame, +fs: T.Frames(), +n: Gc.Le(T.Own.depth(own), E.Len(fs)), +c: Bl.Sure(own, bs), +r: R.Own.real(bs, s, own), a: R.At(own, bs, s, f, fs)) -> Why(bs, s, f):
  match a:
    case Inl{+l}:
      E.no.longer(Why(bs, s, f), E.Len(fs), K.le.trans(1n+E.Len(fs), T.Own.depth(own), E.Len(fs), l, n))
    case Inr{Inl{w}}:
      Inl{calls(bs, f, w)}
    case Inr{Inr{w}}:
      Inr{R.real.is(own, bs, s, f, c, r, w)}

# LEMMA
def known(+own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, +f: Fl.Frame, +fs: T.Frames(), +n: Gc.Le(T.Own.depth(own), E.Len(fs)), +l: P.Over(T.Point.stay(p), Con{f, fs}), +d: Bl.Sure(own, bs),
  +r: Gc.And(R.Own.real(bs, s, own), R.Held(R.Point.all(p), own, bs, s))) -> Why(bs, s, f):
  (+r1, +h) = r
  at(own, bs, s, f, fs, n, d, r1, R.held.first(f, fs, own, bs, s, R.held.down(R.Point.all(p), Con{f, fs}, own, bs, s, E.over.trans(R.Point.all(p), T.Point.stay(p), Con{f, fs}, R.all.over(p), l), h)))
