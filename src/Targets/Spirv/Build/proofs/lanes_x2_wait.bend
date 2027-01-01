# What the host starts for the first module
# ========================================
#
# As ./lanes_x2_module.bend, for the module of Wait.shader. LEMMA served: one of its dispatches ends in time, in each order of the lanes, and leaves what G.Wait.shader leaves: ./lanes_wait_starts.bend for the host of a run.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/decode.bend as De
import ../../Model/shared/valid.bend as Va
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/impl.bend as Sv
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/shader.bend as Ss
import ../../Machine/group.bend as G
import ../../Machine/proofs/group_long.bend as Gg
import ../../Machine/proofs/wait.bend as Wa
import ../../Machine/proofs/wait_tree.bend as Gt
import ../../Machine/proofs/wait_lanes.bend as Gl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/one.bend as On
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_state.bend as S
import ./lanes_host_starts.bend as Hs
import ./lanes_wait_starts.bend as Wt
import ./lanes_x2.bend as X
import ./lanes_x2_module.bend as Mo

def Len() -> Nat:
  List.length(&2, U32, G.Wait.words())

def long(-u: Unit) -> {Gg.Long(1n, G.Wait.words()) == True{} : Bool}:
  {==}

def long.of(+ws: List<&2, U32>, h: {Gg.Long(1n, ws) == True{} : Bool}) -> Li.Le(1249n, List.length(&2, U32, ws)):
  K.le.trans(1249n, 4097n, List.length(&2, U32, ws), {==}, Gg.long.le(1n, ws, h))

def words() -> Li.Le(1249n, Len()):
  long.of(G.Wait.words(), long(Unit{}))

# the words are a parameter, so that nobody computes them
def part.is(+ws: List<&2, U32>, +n: Nat, +b: Sv.Spirv.Part, +e: {De.Module.decode(ws, [1852399981, 0]) == Some{Gt.Module(n)} : Maybe<&2, Sx.Module>}, +h: {Sv.Spirv.part(ws) == Some{b} : Maybe<&2, Sv.Spirv.Part>}) -> {Wt.Wait.part(n) == b : Sv.Spirv.Part}:
  Mo.part.valid(Va.Module.is_valid(ws, [1852399981, 0]), De.Module.decode(ws, [1852399981, 0]), Gt.Module(n), b, e, h)

# what is known of the first module
def One(+z: X.Fixed) -> Data:
  Sigma<&2, &2, Sv.Spirv.Part, a => Sigma<&2, &2, Sv.Spirv.Part, b => K.P2({Sv.Spirv.part(G.Wait.words()) == Some{a} : Maybe<&2, Sv.Spirv.Part>}, K.P2({X.Made.parts(X.Fixed.m(z)) == [a, b] : List<&2, Sv.Spirv.Part>}, Hs.Enough(X.Made.b(X.Fixed.m(z)))))>>

def one.of(+z: X.Fixed, fine: X.Fixed.fine(z)) -> One(z):
  match fine:
    case Tuple{Tuple{_, Tuple{_, Tuple{+a, Tuple{+b, Tuple{Tuple{ea, Tuple{_, ep}}, Tuple{em, _}}}}}}, _}:
      (a, (b, (ea, (ep, em))))

# after the dispatch of bs for the round of ts comes w2
def Served(+z: X.Fixed, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +xs: X.Bs(), +qs: X.Bs(), +bs: Mm.Buffers, +w2: Mm.Buffers) -> Type:
  Sigma<Ln.Code, c => On.Served(X.Fixed.b(z), X.Fixed.host(z), c, w2, Sv.Spirv.dispatch(X.Fixed.host(z), bs, order, ts, gs, xs, qs), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs)>

def Parts(+z: X.Fixed, +ps: List<&2, Sv.Spirv.Part>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +xs: X.Bs(), +qs: X.Bs(), +bs: Mm.Buffers, +w2: Mm.Buffers, +c: Ln.Code) -> Type:
  On.Served(X.Fixed.b(z), Sv.Spirv.Host{ps, X.Fixed.groups(z), X.Fixed.most(z)}, c, w2, Sv.Spirv.dispatch(Sv.Spirv.Host{ps, X.Fixed.groups(z), X.Fixed.most(z)}, bs, order, ts, gs, xs, qs), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs)

def First(+bs: Mm.Buffers, +ts: X.Rounds()) -> Mm.Buffers:
  Mm.Buffers.settle(On.Fresh(bs, Sv.Spirv.turn(ts)))

def served.at(+z: X.Fixed, +n: Nat, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +xs: X.Bs(), +qs: X.Bs(), +bs: Mm.Buffers, +s: Nat, +j: Nat, +vs: List<&2, U32>, +w2: Mm.Buffers, +hw: Li.Le(1249n, n), +de: {De.Module.decode(G.Wait.words(), [1852399981, 0]) == Some{Gt.Module(n)} : Maybe<&2, Sx.Module>},
  +rm: Wa.Room(s), +es: {W.Size(First(bs, ts), 0) == Some{Gr.U(s)} : Maybe<&2, U32>}, +zero: S.Control.is(First(bs, ts), 1, 0), +hj: Li.Le(j, 1n+Wt.Seen(Sv.Spirv.turn(ts))), +run: {Ss.Shader.run(G.Wait.shader(), j, 0, First(bs, ts)) == Some{Me.St{vs, w2}} : Maybe<&2, Me.St>}, h: One(z)) -> Served(z, order, ts, gs, xs, qs, bs, w2):
  match h:
    case Tuple{+a, Tuple{+b, Tuple{+ea, Tuple{+ep, +em}}}}:
      +e1 = {part.is(G.Wait.words(), n, a, de, ea) : {Wt.Wait.part(n) == a : Sv.Spirv.Part}}
      +e2 = {(%Equal.sym(Sv.Spirv.Part, Wt.Wait.part(n), a, e1) : {X.Made.parts(X.Fixed.m(z)) == [_, b] : List<&2, Sv.Spirv.Part>}; ep) : {X.Made.parts(X.Fixed.m(z)) == [Wt.Wait.part(n), b] : List<&2, Sv.Spirv.Part>}}
      Tuple{Gl.Code(n), (%Equal.sym(List<&2, Sv.Spirv.Part>, X.Made.parts(X.Fixed.m(z)), [Wt.Wait.part(n), b], e2) : Parts(z, _, order, ts, gs, xs, qs, bs, w2, Gl.Code(n));
        Wt.served(b, n, X.Fixed.groups(z), X.Fixed.most(z), X.Fixed.b(z), order, ts, gs, xs, qs, bs, s, j, vs, w2, hw, em, Mo.groups.live(z, ts), rm, es, zero, hj, run))}

# LEMMA
def served(+z: X.Fixed, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +xs: X.Bs(), +qs: X.Bs(), +bs: Mm.Buffers, +s: Nat, +j: Nat, +vs: List<&2, U32>, +w2: Mm.Buffers, +fine: X.Fixed.fine(z),
  +rm: Wa.Room(s), +es: {W.Size(First(bs, ts), 0) == Some{Gr.U(s)} : Maybe<&2, U32>}, +zero: S.Control.is(First(bs, ts), 1, 0), +hj: Li.Le(j, 1n+Wt.Seen(Sv.Spirv.turn(ts))), +run: {Ss.Shader.run(G.Wait.shader(), j, 0, First(bs, ts)) == Some{Me.St{vs, w2}} : Maybe<&2, Me.St>}) -> Served(z, order, ts, gs, xs, qs, bs, w2):
  served.at(z, Len(), order, ts, gs, xs, qs, bs, s, j, vs, w2, words(), Gt.tree(), rm, es, zero, hj, run, one.of(z, fine))
