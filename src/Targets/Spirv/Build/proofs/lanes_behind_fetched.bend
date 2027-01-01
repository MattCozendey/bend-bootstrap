# The instruction that the lane fetched
# =====================================
#
# The lane loads the word at pc on its slice (L.Fetch.code). The program is not in the slice, so this is the word that the machine has there. LEMMA word: the variable Code is the low byte of it.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/bulk_slide.bend as Bsl
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/run.bend as R
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_lane.bend as L
import ./lanes_over_run.bend as Ov
import ./lanes_steps.bend as T
import ./lanes_turn_last.bend as Tl

def Vs() -> Data:
  List<&2, U32>

def Middle() -> Sh.Code:
  G.Group.slice(La.Head.mid())

def coded() -> {G.Group.slice(L.Fetch.code()) == Ks.Seq(La.Head.one(), Ks.Seq(Middle(), La.Head.end())) : Sh.Code}:
  {==}

def ran(+n: U32, +vs: Vs(), +bs: Mm.Buffers) -> {L.Does(L.Fetch.code(), n, Me.St{vs, bs}) == R.Run(Ks.Seq(La.Head.one(), Ks.Seq(Middle(), La.Head.end())), 0, 0, vs, bs) : R.End()}:
  {==}

def middle.code(+vs: Vs(), +v: Mm.Buffers, +k: U32, +ws: Vs(), +u: Mm.Buffers, +c: La.V(vs, Ma.Code(), k), run: {R.Run(Ks.Seq(Middle(), La.Head.end()), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}) -> La.V(ws, Ma.Code(), U32.and(k, 255)):
  C.ran(La.V(ws, Ma.Code(), U32.and(k, 255)), R.Run(Middle(), 0, 0, vs, v), xs => ds => R.Run(La.Head.end(), 0, 0, xs, ds), Me.St{ws, u},
    Equal.trans(R.End(), R.Then(R.Run(Middle(), 0, 0, vs, v), La.Head.end(), 0, 0), R.Run(Ks.Seq(Middle(), La.Head.end()), 0, 0, vs, v), Some{Me.St{ws, u}},
      Equal.sym(R.End(), R.Run(Ks.Seq(Middle(), La.Head.end()), 0, 0, vs, v), R.Then(R.Run(Middle(), 0, 0, vs, v), La.Head.end(), 0, 0), Gt.seq(Middle(), La.Head.end(), 0, 0, vs, v, {==})), run),
    +xs => +y => +p => +q => Ov.end.code(xs, y, k, ws, u, La.stays(Middle(), 0, 0, Ma.Code(), k, vs, v, xs, y, {==}, p, c), q))

def Told(+v: Mm.Buffers, +pc: U32, +ws: Vs()) -> Data:
  Hp.Ex(U32, k => Gc.And({Me.Read(v, 3, pc) == Some{k} : Maybe<&2, U32>}, La.V(ws, Ma.Code(), U32.and(k, 255))))

def first(+vs: Vs(), +v: Mm.Buffers, +pc: U32, +ws: Vs(), +u: Mm.Buffers, +r: Le.Room(vs), +hp: La.V(vs, Ma.Pc(), pc), +run: {R.Run(Ks.Seq(La.Head.one(), Ks.Seq(Middle(), La.Head.end())), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}) -> Told(v, pc, ws):
  X.given(U32, Me.St, Told(v, pc, ws), Me.Exp.eval(Sh.Exp.at{3, Ma.V(Ma.Pc())}, 0, vs, v), k => R.Run(Ks.Seq(Middle(), La.Head.end()), 0, 0, Me.With(U32, vs, Ma.Code(), 0, k), v), Me.St{ws, u}, run,
    +k => +p => +q => (k, ((%hp : {Maybe.bind(&2, U32, U32, _, j => Me.Read(v, 3, j)) == Some{k} : Maybe<&2, U32>}; p), middle.code(Me.With(U32, vs, Ma.Code(), 0, k), v, k, ws, u, Bsl.with.same(vs, Ma.Code(), 0, k, T.D(vs, Ma.Code()), T.held(vs, Ma.Code(), r, {==})), q))))

# LEMMA. y: the lane behind the fetch
def word(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +pc: U32, y: Me.St, +l: Tl.Long(Me.St{vs, bs}), +hp: La.V(vs, Ma.Pc(), pc), +e: {L.Does(L.Fetch.code(), n, Me.St{vs, bs}) == Some{y} : Maybe<&2, Me.St>}) -> Told(bs, pc, C.St.vs(y)):
  match y e:
    case Me.St{+ws, +u} +e:
      first(vs, bs, pc, ws, u, T.room(vs, l), hp, Equal.trans(R.End(), R.Run(Ks.Seq(La.Head.one(), Ks.Seq(Middle(), La.Head.end())), 0, 0, vs, bs), L.Does(L.Fetch.code(), n, Me.St{vs, bs}), Some{Me.St{ws, u}}, Equal.sym(R.End(), L.Does(L.Fetch.code(), n, Me.St{vs, bs}), R.Run(Ks.Seq(La.Head.one(), Ks.Seq(Middle(), La.Head.end())), 0, 0, vs, bs), ran(n, vs, bs)), e))
