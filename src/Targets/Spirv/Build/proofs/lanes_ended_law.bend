import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/passes.bend as Pa
import ./lanes_after_at.bend as At
import ./lanes_ended_pass.bend as Ep
import ./lanes_lane.bend as La
import ./lanes_left_law.bend as Ll
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_stay_ways.bend as Wz

# A lane whose work nobody needs any more decides
# ===============================================
#
# Decide.law(Way.ended{}) of ./lanes_lane.bend, from two premises on the state: what the lane reads (Reads.law), and that the state is right after the pass (After.law). The run is ./lanes_ended_pass.bend. The lane has no turn: it is done, and
# when it saves its words, its work failed.

def Xs() -> Data:
  List<&2, U32>

def Reads.right(+i: Ep.Words, +l: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Gc.And({Ep.Lane(i) == l : Nat}, Ep.Found(i, vs, bs))

# WHAT THE LANE READS. Open
def Reads.law() -> Type:
  @+h: La.Here -> @+x: Me.St -> Gc.Le(1n+La.Here.l(h), M.Turn.w(La.Here.t(h))) -> {La.Way.of(h, x) == La.Way.ended{} : La.Way} -> Ll.Seen(h, x) -> Hp.Ex(Ep.Words, i => Reads.right(i, La.Here.l(h), C.St.vs(x), C.St.bs(x)))

# THE STATE RIGHT AFTER THE PASS. Open
def After.law() -> Type:
  @+h: La.Here -> @+x: Me.St -> @+u: Me.St -> @+wc: Wz.Cells() -> M.Right(La.Here.t(h)) -> Gc.Le(1n+La.Here.l(h), M.Turn.w(La.Here.t(h))) -> {La.Way.of(h, x) == La.Way.ended{} : La.Way} -> N.Means(La.Here.t(h), La.Here.a(h)) -> Wz.Decides(wc, h, x, u) -> @+i: Ep.Words -> Reads.right(i, La.Here.l(h), C.St.vs(x), C.St.bs(x)) ->
    @+y: Me.St -> {La.Run(Pa.Pass(), La.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>} -> At.Saved(True{}, h, wc, C.St.bs(u), y)

# The law
# -------

def go.rests(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, +u: Me.St, +wc: Wz.Cells(), +ru: Bt.Vars.has(vs, Ma.Run(), 1), g: Ep.Rests(La.Here.n(h), vs, bs), after: @+y: Me.St -> {La.Run(Pa.Pass(), La.Here.n(h), Me.St{vs, bs}) == Some{y} : Maybe<&2, Me.St>} -> At.Saved(True{}, h, wc, C.St.bs(u), y)) -> Wz.Decided(h, Me.St{vs, bs}, u, wc):
  match g:
    case Tuple{+ys, Tuple{+cs, Tuple{+go, Tuple{_, Tuple{+r0, _}}}}}:
      At.stopped(h, Me.St{vs, bs}, u, wc, Me.St{ys, cs}, ((1, (ru, {==})), go), r0, after(Me.St{ys, cs})(go))

def runs(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, s: Ll.Seen(h, Me.St{vs, bs})) -> Bt.Vars.has(vs, Ma.Run(), 1):
  match s:
    case Tuple{Tuple{Tuple{_, Tuple{a, _}}, _}, _}:
      a

def found(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, +u: Me.St, +wc: Wz.Cells(), +ru: Bt.Vars.has(vs, Ma.Run(), 1), w: Hp.Ex(Ep.Words, i => Reads.right(i, La.Here.l(h), vs, bs)),
    after: @+i: Ep.Words -> Reads.right(i, La.Here.l(h), vs, bs) -> @+y: Me.St -> {La.Run(Pa.Pass(), La.Here.n(h), Me.St{vs, bs}) == Some{y} : Maybe<&2, Me.St>} -> At.Saved(True{}, h, wc, C.St.bs(u), y)) -> Wz.Decided(h, Me.St{vs, bs}, u, wc):
  match w:
    case Tuple{+i, Tuple{+e, +f}}:
      go.rests(h, vs, bs, u, wc, ru, (%e : Ep.Rests(Gr.U(_), vs, bs); Ep.rests(i, vs, bs, f)), after(i)((e, f)))

def go(reads: Reads.law(), after: After.law(), +h: La.Here, x: Me.St, +u: Me.St, +wc: Wz.Cells(), right: M.Right(La.Here.t(h)), +le: Gc.Le(1n+La.Here.l(h), M.Turn.w(La.Here.t(h))), +e: {La.Way.of(h, x) == La.Way.ended{} : La.Way}, me: N.Means(La.Here.t(h), La.Here.a(h)), +d: Wz.Decides(wc, h, x, u)) -> Wz.Decided(h, x, u, wc):
  match x e d:
    case Me.St{+vs, +bs} +e +d:
      found(h, vs, bs, u, wc, runs(h, vs, bs, Ll.seen(h, Me.St{vs, bs}, u, wc, d)), reads(h)(Me.St{vs, bs})(le)(e)(Ll.seen(h, Me.St{vs, bs}, u, wc, d)), after(h)(Me.St{vs, bs})(u)(wc)(right)(le)(e)(me)(d))

# LEMMA: Way.at of this way, from what the lane reads and the state after it
def ended(reads: Reads.law(), after: After.law()) -> Wz.Way.at(La.Way.ended{}):
  +h => +x => +u => +wc => right => +le => +e => me => +d => go(reads, after, h, x, u, wc, right, le, e, me, d)
