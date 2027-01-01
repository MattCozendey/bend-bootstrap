# After the last call: Boots
# ==========================

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_over.bend as La
import ./lanes_boots.bend as B

# the turn after this one, when it ended with v and the host has xs
def Next(t: N.Turn, +v: Fl.Val, +xs: Md.Bytes()) -> N.Turn:
  match t:
    case N.Turn{g, q, s, r, e, w}:
      N.Turn{g, q, B.Start.next(Fs.Step.turn(Fl.Step.done{v}), xs, s), r, e, w}

def Goes(+k: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +d: B.Driver, +v: Fl.Val, +xs: Md.Bytes(), +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers) -> Type:
  B.Boots(False{}, k, d, B.Says.gives{Fs.Step.turn(Fl.Step.done{v})}, N.Turn{g, q, B.Start.next(Fs.Step.turn(Fl.Step.done{v}), xs, s), r, e, w}, xs, bs)

def last.of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +d: B.Driver, +v: Fl.Val, +xs: Md.Bytes(), +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers, right: M.Right(N.Turn{g, q, s, r, e, w}), means: N.Means(N.Turn{g, q, s, r, e, w}, La.Over(v)), works: N.Works.now(N.Turn{g, q, s, r, e, w}, La.Over(v), Mm.Buffers.settle(bs)),
  p: B.Pages.most(Mm.Buffers.settle(bs), B.Driver.most(d)), h: Sigma<Nat, k => @+r2: U32 -> @+e2: U32 -> @+w2: Nat -> @+b2: Mm.Buffers -> M.Right(N.Turn{g, q, s, r2, e2, w2}) -> N.Means(N.Turn{g, q, s, r2, e2, w2}, La.Over(v)) ->
    N.Works.now(N.Turn{g, q, s, r2, e2, w2}, La.Over(v), Mm.Buffers.settle(b2)) -> B.Pages.most(Mm.Buffers.settle(b2), B.Driver.most(d)) -> Goes(k, g, q, s, d, v, xs, r2, e2, w2, b2)>) -> Sigma<Nat, k => Goes(k, g, q, s, d, v, xs, r, e, w, bs)>:
  (k, f) = h
  (k, f(r)(e)(w)(bs)(right)(means)(works)(p))

# LAW: a dispatch that ends after the last call ends in Boots, for each input that the host may have
def last(t: N.Turn, +d: B.Driver, +xs: Md.Bytes(), +bs: Mm.Buffers, done: B.Done.law(), no: {B.Driver.free(d) == False{} : Bool}, right: M.Right(t), h: La.Last(t, bs), p: B.Pages.most(Mm.Buffers.settle(bs), B.Driver.most(d))) ->
  Sigma<Fl.Val, v => Sigma<Nat, k => B.Boots(False{}, k, d, B.Says.gives{Fs.Step.turn(Fl.Step.done{v})}, Next(t, v, xs), xs, bs)>>:
  match t right h:
    case N.Turn{+g, +q, +s, +r, +e, +w} right0 Tuple{+v, Tuple{means, Tuple{works, _}}}:
      (v, last.of(g, q, s, d, v, xs, r, e, w, bs, right0, means, works, p, done(g)(q)(s)(d)(v)(xs)(no)))
