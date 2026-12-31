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
import ./lanes_ended_pass.bend as Ep
import ./lanes_lane.bend as La
import ./lanes_left_law.bend as Ll
import ./lanes_main.bend as M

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
  @+h: La.Here -> @+x: Me.St -> M.Right(La.Here.t(h)) -> Gc.Le(1n+La.Here.l(h), M.Turn.w(La.Here.t(h))) -> {La.Way.of(h, x) == La.Way.ended{} : La.Way} -> La.Decides(h, x) -> @+i: Ep.Words -> Reads.right(i, La.Here.l(h), C.St.vs(x), C.St.bs(x)) ->
    @+y: Me.St -> {La.Run(Pa.Pass(), La.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>} -> La.Saved(True{}, h, y)

# The law
# -------

def go.rests(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, +ru: Bt.Vars.has(vs, Ma.Run(), 1), g: Ep.Rests(La.Here.n(h), vs, bs), after: @+y: Me.St -> {La.Run(Pa.Pass(), La.Here.n(h), Me.St{vs, bs}) == Some{y} : Maybe<&2, Me.St>} -> La.Saved(True{}, h, y)) -> La.Decided(h, Me.St{vs, bs}):
  match g:
    case Tuple{+ys, Tuple{+cs, Tuple{+go, Tuple{_, Tuple{+r0, _}}}}}:
      (Me.St{ys, cs}, (((1, (ru, {==})), go), Inl{Inr{(r0, after(Me.St{ys, cs})(go))}}))

def runs(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, s: Ll.Seen(h, Me.St{vs, bs})) -> Bt.Vars.has(vs, Ma.Run(), 1):
  match s:
    case Tuple{Tuple{Tuple{_, Tuple{a, _}}, _}, _}:
      a

def found(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, +ru: Bt.Vars.has(vs, Ma.Run(), 1), w: Hp.Ex(Ep.Words, i => Reads.right(i, La.Here.l(h), vs, bs)),
    after: @+i: Ep.Words -> Reads.right(i, La.Here.l(h), vs, bs) -> @+y: Me.St -> {La.Run(Pa.Pass(), La.Here.n(h), Me.St{vs, bs}) == Some{y} : Maybe<&2, Me.St>} -> La.Saved(True{}, h, y)) -> La.Decided(h, Me.St{vs, bs}):
  match w:
    case Tuple{+i, Tuple{+e, +f}}:
      go.rests(h, vs, bs, ru, (%e : Ep.Rests(Gr.U(_), vs, bs); Ep.rests(i, vs, bs, f)), after(i)((e, f)))

def go(reads: Reads.law(), after: After.law(), +h: La.Here, x: Me.St, right: M.Right(La.Here.t(h)), +le: Gc.Le(1n+La.Here.l(h), M.Turn.w(La.Here.t(h))), +e: {La.Way.of(h, x) == La.Way.ended{} : La.Way}, b: Ll.Both(h, x)) -> La.Decided(h, x):
  match x e b:
    case Me.St{+vs, +bs} +e Tuple{+s, d}:
      found(h, vs, bs, runs(h, vs, bs, s), reads(h)(Me.St{vs, bs})(le)(e)(s), after(h)(Me.St{vs, bs})(right)(le)(e)(d))

# LEMMA: Decide.law of this way, from what the lane reads and the state after it
def ended(reads: Reads.law(), after: After.law()) -> La.Decide.law(La.Way.ended{}):
  +h => +x => right => +le => +e => d => go(reads, after, h, x, right, le, e, Ll.both(h, x, d))
