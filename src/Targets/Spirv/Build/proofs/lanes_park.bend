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
import ./lanes_leave.bend as Lv
import ./lanes_run_ends.bend as En
import ../../Machine/proofs/park_look_text.bend as P
import ../../Machine/proofs/park_look.bend as Pl

# The first lane looks whether it goes back to its place, in the words of the state
# ===================================================================================
#
# Park.look of ../../Machine/group.bend. id: the record that the lane waits for; x: what it says in the bank b, which this dispatch reads; a: where the parked place is.

# idle: how often the lane looked, with this time
def Looked(+cs: Mm.Buffers, +two: Nat, +l: Nat, +id: Nat, +a: Nat, +idle: U32, +solo: U32) -> Data:
  Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, l, two, u), Gc.And(S.Link.is(u, two, G.At.wait(), S.Bytes(id)), Gc.And(S.Link.is(u, two, G.At.idle(), idle), Gc.And(S.Link.is(u, two, G.At.solo(), solo), S.Link.is(u, two, G.At.park(), S.Bytes(a)))))))

# the word j of the buffer i is none that Park.look reads or writes, and not At.park
def Other(+two: Nat, +l: Nat, +id: Nat, +b: Bool, +i: U32, +j: U32) -> Data:
  R.Miss(P.Words(b, 0, 0, 0, 0), P.Areas(Ln.Halves(two), id), Ln.Start(l, two), i, j)

# STATEMENT. i and j: any other word
def Look.law() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+n: U32 -> @+id: Nat -> @+a: Nat -> @+b: Bool -> @+x: U32 -> @+wish: U32 -> @+idle: U32 -> @+solo: U32 -> @+i: U32 -> @+j: U32 -> @+v: Mm.Buffers -> Sw.Small(two) -> Ar.Areas.fine(P.Areas(Ln.Halves(two), id)) -> L.Room(vs) -> L.Has.all(V.Un(P.Facts(Ln.Start(l, two), b, wish), P.Areas(Ln.Halves(two), id)), vs) -> S.View.of(bs, l, two, v) -> S.Link.is(v, two, G.At.wait(), S.Bytes(id)) -> S.Link.is(v, two, G.At.idle(), idle) -> S.Link.is(v, two, G.At.solo(), solo) -> S.Link.is(v, two, G.At.park(), S.Bytes(a)) -> S.Note.is(bs, id, U32.add(2, Me.Bit(b)), x) -> Other(two, l, id, b, i, j) ->
    Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Park.look()), n, 0, 0, vs, bs) == Some{Me.St{L.Puts(V.Un(P.Sets(P.Is.back(x, P.Tired(wish, U32.add(idle, 1))), P.Tired(wish, U32.add(idle, 1))), P.Areas(Ln.Halves(two), id)), vs), cs}} : Maybe<&2, Me.St>}, Gc.And(Looked(cs, two, l, id, a, U32.add(idle, 1), Bool.pick(U32, P.Is.back(x, P.Tired(wish, U32.add(idle, 1))), P.Alone(x, P.Tired(wish, U32.add(idle, 1))), solo)), Gc.And({Me.Read(cs, i, j) == Me.Read(bs, i, j) : Maybe<&2, U32>}, {W.Size(cs, i) == W.Size(bs, i) : Maybe<&2, U32>}))))

# STATEMENT. When it goes back, the passes of the way back can start: Stage is 11 and not 10, no word came yet, and the lane runs
def Back.law() -> Type:
  @+vs: List<&2, U32> -> @+two: Nat -> @+id: Nat -> @+t: U32 -> L.Room(vs) -> S.Vars.has(vs, Ma.Two(), Gr.U(two)) -> S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))) ->
    L.Has.all([L.Known{G.Stage(), 11}, L.Known{G.CH(), 0}, L.Known{Ma.Run(), 1}, L.Known{Ma.Two(), Gr.U(two)}, L.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}], L.Puts(V.Un(P.Sets(True{}, t), P.Areas(Ln.Halves(two), id)), vs))

# Their proofs
# ------------

def cell(b: Bool, +bs: Mm.Buffers, +two: Nat, +l: Nat, +id: Nat, +x: U32, hx: S.Note.is(bs, id, U32.add(2, Me.Bit(b)), x)) -> V.Holds(2n, U32.add(2, Me.Bit(b)), x, P.Areas(Ln.Halves(two), id), Ln.Start(l, two), bs):
  match b:
    case True{}:
      Lv.note(bs, P.Areas(Ln.Halves(two), id), Ln.Start(l, two), 2n, id, 0n, 3n, x, hx, {==}, {==}, {==})
    case False{}:
      Lv.note(bs, P.Areas(Ln.Halves(two), id), Ln.Start(l, two), 2n, id, 0n, 2n, x, hx, {==}, {==}, {==})

def done(+cs: Mm.Buffers, +two: Nat, +l: Nat, +id: Nat, +a: Nat, +b: Bool, +x: U32, +wish: U32, +idle: U32, +solo: U32, +sm: Sw.Small(two), +al: V.All(P.Words(b, x, U32.add(idle, 1), Bool.pick(U32, P.Is.back(x, P.Tired(wish, U32.add(idle, 1))), P.Alone(x, P.Tired(wish, U32.add(idle, 1))), solo), S.Bytes(a)), P.Areas(Ln.Halves(two), id), Ln.Start(l, two), cs), s: Sigma<&2, &2, Mm.Buffers, u => S.View.of(cs, l, two, u)>) -> Looked(cs, two, l, id, a, U32.add(idle, 1), Bool.pick(U32, P.Is.back(x, P.Tired(wish, U32.add(idle, 1))), P.Alone(x, P.Tired(wish, U32.add(idle, 1))), solo)):
  match s:
    case (+u, +vw):
      (u, (vw, ((%Lv.bare(S.Bytes(id)) : S.Link.is(u, two, 120, _); Ln.link([V.Cell{1n, 120, Ar.Num{U32.add(S.Bytes(id), 0)}}], cs, two, l, Ln.Halves(two), u, 120n, U32.add(S.Bytes(id), 0), Ln.halves(two), sm, vw, {==}, (V.find(P.Words(b, x, U32.add(idle, 1), Bool.pick(U32, P.Is.back(x, P.Tired(wish, U32.add(idle, 1))), P.Alone(x, P.Tired(wish, U32.add(idle, 1))), solo), S.Bytes(a)), 1n, 120, Ar.Ptr{2n, 0}, P.Areas(Ln.Halves(two), id), Ln.Start(l, two), cs, al, {==}), Unit{}), {==})), (Ln.link([V.Cell{1n, 121, Ar.Num{U32.add(idle, 1)}}], cs, two, l, Ln.Halves(two), u, 121n, U32.add(idle, 1), Ln.halves(two), sm, vw, {==}, (V.find(P.Words(b, x, U32.add(idle, 1), Bool.pick(U32, P.Is.back(x, P.Tired(wish, U32.add(idle, 1))), P.Alone(x, P.Tired(wish, U32.add(idle, 1))), solo), S.Bytes(a)), 1n, 121, Ar.Num{U32.add(idle, 1)}, P.Areas(Ln.Halves(two), id), Ln.Start(l, two), cs, al, {==}), Unit{}), {==}), (Ln.link([V.Cell{1n, 122, Ar.Num{Bool.pick(U32, P.Is.back(x, P.Tired(wish, U32.add(idle, 1))), P.Alone(x, P.Tired(wish, U32.add(idle, 1))), solo)}}], cs, two, l, Ln.Halves(two), u, 122n, Bool.pick(U32, P.Is.back(x, P.Tired(wish, U32.add(idle, 1))), P.Alone(x, P.Tired(wish, U32.add(idle, 1))), solo), Ln.halves(two), sm, vw, {==}, (V.find(P.Words(b, x, U32.add(idle, 1), Bool.pick(U32, P.Is.back(x, P.Tired(wish, U32.add(idle, 1))), P.Alone(x, P.Tired(wish, U32.add(idle, 1))), solo), S.Bytes(a)), 1n, 122, Ar.Num{Bool.pick(U32, P.Is.back(x, P.Tired(wish, U32.add(idle, 1))), P.Alone(x, P.Tired(wish, U32.add(idle, 1))), solo)}, P.Areas(Ln.Halves(two), id), Ln.Start(l, two), cs, al, {==}), Unit{}), {==}), Ln.link([V.Cell{1n, 119, Ar.Num{S.Bytes(a)}}], cs, two, l, Ln.Halves(two), u, 119n, S.Bytes(a), Ln.halves(two), sm, vw, {==}, (V.find(P.Words(b, x, U32.add(idle, 1), Bool.pick(U32, P.Is.back(x, P.Tired(wish, U32.add(idle, 1))), P.Alone(x, P.Tired(wish, U32.add(idle, 1))), solo), S.Bytes(a)), 1n, 119, Ar.Num{S.Bytes(a)}, P.Areas(Ln.Halves(two), id), Ln.Start(l, two), cs, al, {==}), Unit{}), {==}))))))

def both(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +id: Nat, +a: Nat, +b: Bool, +x: U32, +wish: U32, +idle: U32, +solo: U32, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +al: V.All(P.Words(b, x, U32.add(idle, 1), Bool.pick(U32, P.Is.back(x, P.Tired(wish, U32.add(idle, 1))), P.Alone(x, P.Tired(wish, U32.add(idle, 1))), solo), S.Bytes(a)), P.Areas(Ln.Halves(two), id), Ln.Start(l, two), cs), k: En.Kept(bs, cs, Ar.Addr(P.Areas(Ln.Halves(two), id), Ln.Start(l, two), 1n, 47))) -> Looked(cs, two, l, id, a, U32.add(idle, 1), Bool.pick(U32, P.Is.back(x, P.Tired(wish, U32.add(idle, 1))), P.Alone(x, P.Tired(wish, U32.add(idle, 1))), solo)):
  match k:
    case Tuple{_, +ks}:
      done(cs, two, l, id, a, b, x, wish, idle, solo, sm, al, Sw.view.move(l, two, v, bs, cs, sm, vw, ks))

def free(b: Bool, +x: U32, +idle: U32, +solo: U32, +a: Nat, +two: Nat, +id: Nat) -> L.Yes(Ln.Free(P.Words(b, x, idle, solo, S.Bytes(a)), 47, P.Areas(Ln.Halves(two), id))):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def ended(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +n: U32, +id: Nat, +a: Nat, +b: Bool, +x: U32, +wish: U32, +idle: U32, +solo: U32, +i: U32, +j: U32, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +e47: R.Ends(Me.Code.run(G.Group.slice(G.Park.look()), n, 0, 0, vs, bs), P.After(b, x, wish, U32.add(idle, 1), solo, S.Bytes(a)), vs, P.Facts(Ln.Start(l, two), b, wish), bs, P.Areas(Ln.Halves(two), id), Ln.Start(l, two), 0, Ar.Addr(P.Areas(Ln.Halves(two), id), Ln.Start(l, two), 1n, 47)), q: R.Ends(Me.Code.run(G.Group.slice(G.Park.look()), n, 0, 0, vs, bs), P.After(b, x, wish, U32.add(idle, 1), solo, S.Bytes(a)), vs, P.Facts(Ln.Start(l, two), b, wish), bs, P.Areas(Ln.Halves(two), id), Ln.Start(l, two), i, j)) -> Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Park.look()), n, 0, 0, vs, bs) == Some{Me.St{L.Puts(V.Un(P.Sets(P.Is.back(x, P.Tired(wish, U32.add(idle, 1))), P.Tired(wish, U32.add(idle, 1))), P.Areas(Ln.Halves(two), id)), vs), cs}} : Maybe<&2, Me.St>}, Gc.And(Looked(cs, two, l, id, a, U32.add(idle, 1), Bool.pick(U32, P.Is.back(x, P.Tired(wish, U32.add(idle, 1))), P.Alone(x, P.Tired(wish, U32.add(idle, 1))), solo)), Gc.And({Me.Read(cs, i, j) == Me.Read(bs, i, j) : Maybe<&2, U32>}, {W.Size(cs, i) == W.Size(bs, i) : Maybe<&2, U32>})))):
  match q:
    case (+cs, (+run, ((_, (_, (_, +al))), (_, (+kr, +kz))))):
      (cs, (run, (both(bs, cs, two, l, id, a, b, x, wish, idle, solo, v, sm, vw, al, En.kept.of(P.After(b, x, wish, U32.add(idle, 1), solo, S.Bytes(a)), Me.Code.run(G.Group.slice(G.Park.look()), n, 0, 0, vs, bs), vs, P.Facts(Ln.Start(l, two), b, wish), bs, P.Areas(Ln.Halves(two), id), Ln.Start(l, two), Ar.Addr(P.Areas(Ln.Halves(two), id), Ln.Start(l, two), 1n, 47), cs, run, e47)), (kr, kz))))

def look() -> Look.law():
  +vs => +bs => +two => +l => +n => +id => +a => +b => +x => +wish => +idle => +solo => +i => +j => +v => +sm => +fi => +r => +ha => +vw => +kw => +ki => +ks => +kp => +hx => +mi =>
    +al = {((%Equal.sym(U32, U32.add(S.Bytes(id), 0), S.Bytes(id), Lv.bare(S.Bytes(id))) : V.Holds(1n, 120, _, P.Areas(Ln.Halves(two), id), Ln.Start(l, two), bs); Ln.holds(bs, two, l, Ln.Halves(two), v, 120n, S.Bytes(id), Ln.halves(two), sm, vw, kw, {==})), (Ln.holds(bs, two, l, Ln.Halves(two), v, 121n, idle, Ln.halves(two), sm, vw, ki, {==}), (Ln.holds(bs, two, l, Ln.Halves(two), v, 122n, solo, Ln.halves(two), sm, vw, ks, {==}), (Ln.holds(bs, two, l, Ln.Halves(two), v, 119n, S.Bytes(a), Ln.halves(two), sm, vw, kp, {==}), (cell(b, bs, two, l, id, x, hx), Unit{}))))) : V.All(P.Words(b, x, idle, solo, S.Bytes(a)), P.Areas(Ln.Halves(two), id), Ln.Start(l, two), bs)}
    ended(vs, bs, two, l, n, id, a, b, x, wish, idle, solo, i, j, v, sm, vw, Pl.proven()(vs)(bs)(Ln.Halves(two))(id)(Ln.Start(l, two))(n)(b)(x)(wish)(idle)(solo)(S.Bytes(a))(0)(Ar.Addr(P.Areas(Ln.Halves(two), id), Ln.Start(l, two), 1n, 47))(fi)(r)(ha)(al)(Ln.misses(P.Words(b, x, idle, solo, S.Bytes(a)), 47, P.Areas(Ln.Halves(two), id), Ln.Start(l, two), fi, {==}, {==}, free(b, x, idle, solo, a, two, id))), Pl.proven()(vs)(bs)(Ln.Halves(two))(id)(Ln.Start(l, two))(n)(b)(x)(wish)(idle)(solo)(S.Bytes(a))(i)(j)(fi)(r)(ha)(al)(mi))

def back() -> Back.law():
  +vs => +two => +id => +t => +r => +ht => +hr =>
    +us = V.Un(P.Sets(True{}, t), P.Areas(Ln.Halves(two), id))
    (L.knows(us, vs, G.Stage(), 11, r, {==}, {==}), (L.knows(us, vs, G.CH(), 0, r, {==}, {==}), (L.knows(us, vs, Ma.Run(), 1, r, {==}, {==}), (L.knows(us, vs, Ma.Two(), Gr.U(two), r, {==}, ht), (L.knows(us, vs, G.Rel(), Gr.U(Sl.Slice.links(two)), r, {==}, hr), Unit{})))))
