import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/slice_view.bend as Vw
import ../../Link/proofs/state.bend as Ls
import ./lanes_links.bend as Ln
import ./lanes_run_ends.bend as En
import ../../Machine/proofs/wrong_text.bend as P
import ../../Machine/proofs/wrong.bend as Wr

# A lane that comes to a jump with a wrong number of words, in the words of the state
# =====================================================================================
#
# Wrong of ../../Machine/group.bend. end: the first word of the control of the lane; 6 says that a jump had a wrong number of words.

# the host does not hear of it
def Took(+cs: Mm.Buffers, +two: Nat, +l: Nat) -> Data:
  Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, l, two, u), S.Control.is(u, 0, 0)))

# STATEMENT. A lane that does the work of an offer has failed then. i and j: any other word
def Wrong.law() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+n: U32 -> @+me: U32 -> @+aside: U32 -> @+end: U32 -> @+v: Mm.Buffers -> @+i: U32 -> @+j: U32 -> {P.Is.wrong(me, aside, end) == True{} : Bool} -> Sw.Small(two) -> L.Room(vs) -> L.Has.all(V.Un(P.Facts(Ln.Start(l, two), me, aside), P.Areas()), vs) -> S.View.of(bs, l, two, v) -> S.Control.is(v, 0, end) -> R.Miss(P.Words(0), P.Areas(), Ln.Start(l, two), i, j) ->
    Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Wrong()), n, 0, 0, vs, bs) == Some{Me.St{Me.With(U32, vs, G.Fail(), 0, 1), cs}} : Maybe<&2, Me.St>}, Gc.And(Took(cs, two, l), Gc.And({Me.Read(cs, i, j) == Me.Read(bs, i, j) : Maybe<&2, U32>}, {W.Size(cs, i) == W.Size(bs, i) : Maybe<&2, U32>}))))

# STATEMENT. Else nothing changes
def Right.law() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+n: U32 -> @+me: U32 -> @+aside: U32 -> @+end: U32 -> @+v: Mm.Buffers -> {P.Is.wrong(me, aside, end) == False{} : Bool} -> Sw.Small(two) -> L.Room(vs) -> L.Has.all(V.Un(P.Facts(Ln.Start(l, two), me, aside), P.Areas()), vs) -> S.View.of(bs, l, two, v) -> S.Control.is(v, 0, end) ->
    {Me.Code.run(G.Group.slice(G.Wrong()), n, 0, 0, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}

# Their proofs
# ------------

def took(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +sm: Sw.Small(two), +al: V.All(P.Words(0), P.Areas(), Ln.Start(l, two), cs), s: Sigma<&2, &2, Mm.Buffers, u => S.View.of(cs, l, two, u)>) -> Took(cs, two, l):
  match al s:
    case Tuple{(+h, _), _} Tuple{+u, (+w, more)}:
      (u, ((w, more), Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 0), Me.Read(cs, 0, U32.add(Ln.Start(l, two), 0)), Some{0}, Sc.word.at(u, cs, Ln.Start(l, two), Sl.Slice.size(two), 0, Ln.fits(two, sm), Vw.u.lt(0n, Sl.Slice.size(two), {==}, Ln.fits(two, sm), {==}), w), h)))

def both(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +al: V.All(P.Words(0), P.Areas(), Ln.Start(l, two), cs), k: En.Kept(bs, cs, Ar.Addr(P.Areas(), Ln.Start(l, two), 0n, 1))) -> Took(cs, two, l):
  match k:
    case Tuple{_, +ks}:
      took(bs, cs, two, l, sm, al, Sw.view.move(l, two, v, bs, cs, sm, vw, ks))

def ended(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +n: U32, +me: U32, +aside: U32, +end: U32, +v: Mm.Buffers, +i: U32, +j: U32, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +one: R.Ends(Me.Code.run(G.Group.slice(G.Wrong()), n, 0, 0, vs, bs), R.State{[V.Fact{G.Fail(), Ar.Num{1}}], P.Words(0)}, vs, P.Facts(Ln.Start(l, two), me, aside), bs, P.Areas(), Ln.Start(l, two), 0, Ar.Addr(P.Areas(), Ln.Start(l, two), 0n, 1)), q: R.Ends(Me.Code.run(G.Group.slice(G.Wrong()), n, 0, 0, vs, bs), R.State{[V.Fact{G.Fail(), Ar.Num{1}}], P.Words(0)}, vs, P.Facts(Ln.Start(l, two), me, aside), bs, P.Areas(), Ln.Start(l, two), i, j)) -> Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Wrong()), n, 0, 0, vs, bs) == Some{Me.St{Me.With(U32, vs, G.Fail(), 0, 1), cs}} : Maybe<&2, Me.St>}, Gc.And(Took(cs, two, l), Gc.And({Me.Read(cs, i, j) == Me.Read(bs, i, j) : Maybe<&2, U32>}, {W.Size(cs, i) == W.Size(bs, i) : Maybe<&2, U32>})))):
  match q:
    case (+cs, (+run, ((_, (_, (_, +al))), (_, (+kr, +kz))))):
      (cs, (run, (both(bs, cs, two, l, v, sm, vw, al, En.kept.of(R.State{[V.Fact{G.Fail(), Ar.Num{1}}], P.Words(0)}, Me.Code.run(G.Group.slice(G.Wrong()), n, 0, 0, vs, bs), vs, P.Facts(Ln.Start(l, two), me, aside), bs, P.Areas(), Ln.Start(l, two), Ar.Addr(P.Areas(), Ln.Start(l, two), 0n, 1), cs, run, one)), (kr, kz))))

# the next word is another one
def apart(+s: U32, +end: U32) -> R.Miss(P.Words(end), P.Areas(), s, 0, Ar.Addr(P.Areas(), s, 0n, 1)):
  (R.apart(P.Areas(), s, 0n, 0, 0n, 1, Wr.fine(), {==}, {==}, {==}), Unit{})

def wrong() -> Wrong.law():
  +vs => +bs => +two => +l => +n => +me => +aside => +end => +v => +i => +j => +e => +sm => +r => +ha => +vw => +hc => +mi =>
    +al = {((Sc.read.zero(v, bs, Ln.Start(l, two), Sl.Slice.size(two), 0, end, Ln.fits(two, sm), vw, hc), {==}), Unit{}) : V.All(P.Words(end), P.Areas(), Ln.Start(l, two), bs)}
    ended(vs, bs, two, l, n, me, aside, end, v, i, j, sm, vw, Wr.wrongs()(vs)(bs)(Ln.Start(l, two))(n)(me)(aside)(end)(0)(Ar.Addr(P.Areas(), Ln.Start(l, two), 0n, 1))(e)(r)(ha)(al)(apart(Ln.Start(l, two), end)), Wr.wrongs()(vs)(bs)(Ln.Start(l, two))(n)(me)(aside)(end)(i)(j)(e)(r)(ha)(al)(mi))

def right() -> Right.law():
  +vs => +bs => +two => +l => +n => +me => +aside => +end => +v => +e => +sm => +r => +ha => +vw => +hc =>
    Wr.rights()(vs)(bs)(Ln.Start(l, two))(n)(me)(aside)(end)(e)(r)(ha)(((Sc.read.zero(v, bs, Ln.Start(l, two), Sl.Slice.size(two), 0, end, Ln.fits(two, sm), vw, hc), {==}), Unit{}))
