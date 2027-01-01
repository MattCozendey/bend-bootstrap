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

def right.last(+bs: T.Blocks(), +s: Fl.Step, r: V.Right(bs, s)) -> @+f: Fl.Frame -> V.Waited(bs, s, f) -> V.Known(bs, f):
  (_, (_, (_, k))) = r
  k

def at(+own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +f: Fl.Frame, +fs: T.Frames(), +n: Gc.Le(T.Own.depth(own), E.Len(fs)), +c: Bl.Sure(own, bs), +r: R.Own.real(bs, s, own), right: V.Right(bs, s), a: R.At(own, bs, s, f, fs)) -> V.Known(bs, f):
  match a:
    case Inl{+l}:
      E.no.longer(V.Known(bs, f), E.Len(fs), K.le.trans(1n+E.Len(fs), T.Own.depth(own), E.Len(fs), l, n))
    case Inr{Inl{w}}:
      calls(bs, f, w)
    case Inr{Inr{w}}:
      right.last(bs, s, right)(f)(R.real.is(own, bs, s, f, c, r, w))

def known.sure(+own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, +f: Fl.Frame, +fs: T.Frames(), +n: Gc.Le(T.Own.depth(own), E.Len(fs)), +l: P.Over(T.Point.stay(p), Con{f, fs}), c: T.Task.comes(bs, s, own, p) & Bl.Sure(own, bs),
  r: Gc.And(R.Own.real(bs, s, own), R.Held(R.Point.all(p), own, bs, s)), right: V.Right(bs, s)) -> V.Known(bs, f):
  (_, +d) = c
  (+r1, +h) = r
  at(own, bs, s, f, fs, n, d, r1, right, R.held.first(f, fs, own, bs, s, R.held.down(R.Point.all(p), Con{f, fs}, own, bs, s, E.over.trans(R.Point.all(p), T.Point.stay(p), Con{f, fs}, R.all.over(p), l), h)))

# LEMMA
def known(+own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, +f: Fl.Frame, +fs: T.Frames(), +n: Gc.Le(T.Own.depth(own), E.Len(fs)), +l: P.Over(T.Point.stay(p), Con{f, fs}), c: T.Task.comes(bs, s, own, p),
  r: Gc.And(R.Own.real(bs, s, own), R.Held(R.Point.all(p), own, bs, s)), right: V.Right(bs, s)) -> V.Known(bs, f):
  known.sure(own, bs, s, p, f, fs, n, l, Bl.sure(own, bs, s, p, Bl.deep(p, f, fs, T.Own.depth(own), n, l), c), r, right)
