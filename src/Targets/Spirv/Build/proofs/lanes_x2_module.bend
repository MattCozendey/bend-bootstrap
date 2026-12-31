import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../Model/impl.bend as Sv
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/decode.bend as De
import ../../Model/shared/valid.bend as Va
import ../../Model/shared/dispatch.bend as Ds
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/group_tree.bend as Gt
import ../../Machine/proofs/group_long.bend as Gg
import ../../Machine/proofs/host/one.bend as On
import ../../Machine/proofs/host/run.bend as Rn
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_host_starts.bend as Hs
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L

# What the host starts for the module of many lanes
# =================================================
#
# Module.law of ./lanes_x2_laws.bend, from started of ./lanes_host_starts.bend.

# what Sv.Spirv.part gives, when it gives something: the module that the words decode to
def Part.of(v: Bool, d: Maybe<&2, Sx.Module>) -> Maybe<&2, Sv.Spirv.Part>:
  Bool.pick(Maybe<&2, Sv.Spirv.Part>, v, Maybe.bind(&2, Sx.Module, Sv.Spirv.Part, d, +m => Bool.pick(Maybe<&2, Sv.Spirv.Part>, Sv.Spirv.are_bound(Va.Globals.bindings(Sv.Spirv.globals(m))), Some{Sv.Spirv.Part{m, Ds.Code.of(m)}}, None{})), None{})

def part.bound(q: Bool, +m: Sx.Module, +b: Sv.Spirv.Part, h: {Bool.pick(Maybe<&2, Sv.Spirv.Part>, q, Some{Sv.Spirv.Part{m, Ds.Code.of(m)}}, None{}) == Some{b} : Maybe<&2, Sv.Spirv.Part>}) -> {Sv.Spirv.Part{m, Ds.Code.of(m)} == b : Sv.Spirv.Part}:
  match q:
    case True{}:
      K.some.inj(Sv.Spirv.Part, Sv.Spirv.Part{m, Ds.Code.of(m)}, b, h)
    case False{}:
      K.none.some(Sv.Spirv.Part, {Sv.Spirv.Part{m, Ds.Code.of(m)} == b : Sv.Spirv.Part}, b, h)

def part.valid(v: Bool, +d: Maybe<&2, Sx.Module>, +m: Sx.Module, +b: Sv.Spirv.Part, +e: {d == Some{m} : Maybe<&2, Sx.Module>}, +h: {Part.of(v, d) == Some{b} : Maybe<&2, Sv.Spirv.Part>}) -> {Sv.Spirv.Part{m, Ds.Code.of(m)} == b : Sv.Spirv.Part}:
  match v:
    case True{}:
      part.bound(Sv.Spirv.are_bound(Va.Globals.bindings(Sv.Spirv.globals(m))), m, b, (%e : {Part.of(True{}, _) == Some{b} : Maybe<&2, Sv.Spirv.Part>}; h))
    case False{}:
      K.none.some(Sv.Spirv.Part, {Sv.Spirv.Part{m, Ds.Code.of(m)} == b : Sv.Spirv.Part}, b, h)

# the words are a parameter, so that nobody computes them
def part.is(+ws: List<&2, U32>, +n: Nat, +b: Sv.Spirv.Part, +e: {De.Module.decode(ws, [1852399981, 0]) == Some{Gt.Module(n)} : Maybe<&2, Sx.Module>}, +h: {Sv.Spirv.part(ws) == Some{b} : Maybe<&2, Sv.Spirv.Part>}) -> {Hs.Lanes.part(n) == b : Sv.Spirv.Part}:
  part.valid(Va.Module.is_valid(ws, [1852399981, 0]), De.Module.decode(ws, [1852399981, 0]), Gt.Module(n), b, e, h)

# the parts of the host are [a, b]
def with.parts(+z: X.Fixed, +n: Nat, +a: Sv.Spirv.Part, +b: Sv.Spirv.Part, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +xs: X.Bs(), +qs: X.Bs(), +bs: Mm.Buffers, +ep: {X.Made.parts(X.Fixed.m(z)) == [a, b] : List<&2, Sv.Spirv.Part>}, +eb: {Hs.Lanes.part(n) == b : Sv.Spirv.Part},
  h: Hs.Started(Sv.Spirv.Host{[a, Hs.Lanes.part(n)], X.Fixed.groups(z), X.Fixed.most(z)}, X.Fixed.b(z), X.Fixed.two(z), order, ts, gs, xs, qs, bs)) -> L.Started(z, order, ts, gs, xs, qs, bs):
  +e2 = {(%Equal.sym(Sv.Spirv.Part, Hs.Lanes.part(n), b, eb) : {X.Made.parts(X.Fixed.m(z)) == [a, _] : List<&2, Sv.Spirv.Part>}; ep) : {X.Made.parts(X.Fixed.m(z)) == [a, Hs.Lanes.part(n)] : List<&2, Sv.Spirv.Part>}}
  %Equal.sym(List<&2, Sv.Spirv.Part>, X.Made.parts(X.Fixed.m(z)), [a, Hs.Lanes.part(n)], e2) : Hs.Started(Sv.Spirv.Host{_, X.Fixed.groups(z), X.Fixed.most(z)}, X.Fixed.b(z), X.Fixed.two(z), order, ts, gs, xs, qs, bs)
  h

def groups.live(z: X.Fixed, +ts: X.Rounds()) -> {U32.is_lt(0, Sv.Spirv.groups(ts, X.Fixed.groups(z))) == True{} : Bool}:
  match z:
    case X.Fixed{_, _, _, +k, _}:
      Rn.groups.live(ts, U32.inc(U32{Sd.Word.pad(16n, 16n, k)}), Rn.groups.pos(k))

# what is known of the two modules
def Two(+z: X.Fixed) -> Data:
  Sigma<&2, &2, Sv.Spirv.Part, a => Sigma<&2, &2, Sv.Spirv.Part, b => K.P2(K.P2({Sv.Spirv.part(G.Group.words()) == Some{b} : Maybe<&2, Sv.Spirv.Part>}, {X.Made.parts(X.Fixed.m(z)) == [a, b] : List<&2, Sv.Spirv.Part>}), K.P2(Hs.Enough(X.Made.b(X.Fixed.m(z))), Li.Le(N.Prog.two(X.Made.g(X.Fixed.m(z))), 512n)))>>

def two.of(+z: X.Fixed, fine: X.Fixed.fine(z)) -> Two(z):
  match fine:
    case Tuple{Tuple{_, Tuple{sm, Tuple{+a, Tuple{+b, Tuple{Tuple{_, Tuple{eg, ep}}, Tuple{em, _}}}}}}, _}:
      (a, (b, ((eg, ep), (em, sm))))

def module.in(+z: X.Fixed, +n: Nat, +a: Sv.Spirv.Part, +b: Sv.Spirv.Part, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +xs: X.Bs(), +qs: X.Bs(), +bs: Mm.Buffers, +hw: Li.Le(81921n, n), +eb: {Hs.Lanes.part(n) == b : Sv.Spirv.Part}, +ep: {X.Made.parts(X.Fixed.m(z)) == [a, b] : List<&2, Sv.Spirv.Part>},
  +en: Hs.Enough(X.Made.b(X.Fixed.m(z))), +sm: Li.Le(N.Prog.two(X.Made.g(X.Fixed.m(z))), 512n), +one: S.Control.is(Mm.Buffers.settle(On.Fresh(bs, Sv.Spirv.turn(ts))), 1, 1), sz: X.Sized(z, Mm.Buffers.settle(On.Fresh(bs, Sv.Spirv.turn(ts))))) -> L.Started(z, order, ts, gs, xs, qs, bs):
  match sz:
    case Tuple{Tuple{+size, Tuple{+es, Tuple{+small, +le}}}, Tuple{+r3, Tuple{Tuple{+w1, +w2}, _}}}:
      with.parts(z, n, a, b, order, ts, gs, xs, qs, bs, ep, eb, Hs.started(a, n, X.Fixed.groups(z), X.Fixed.most(z), X.Fixed.b(z), X.Fixed.two(z), order, ts, gs, xs, qs, bs, size, hw, en, sm, groups.live(z, ts), one, es, small, le, r3, w1, w2))

def module.at(+z: X.Fixed, +n: Nat, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +xs: X.Bs(), +qs: X.Bs(), +bs: Mm.Buffers, +hw: Li.Le(81921n, n), +de: {De.Module.decode(G.Group.words(), [1852399981, 0]) == Some{Gt.Module(n)} : Maybe<&2, Sx.Module>},
  +one: S.Control.is(Mm.Buffers.settle(On.Fresh(bs, Sv.Spirv.turn(ts))), 1, 1), sz: X.Sized(z, Mm.Buffers.settle(On.Fresh(bs, Sv.Spirv.turn(ts)))), h: Two(z)) -> L.Started(z, order, ts, gs, xs, qs, bs):
  match h:
    case Tuple{+a, Tuple{+b, Tuple{Tuple{+eg, +ep}, Tuple{+en, +sm}}}}:
      module.in(z, n, a, b, order, ts, gs, xs, qs, bs, hw, part.is(G.Group.words(), n, b, de, eg), ep, en, sm, one, sz)

# LAW
def module() -> L.Module.law():
  +z => +order => +ts => +gs => +xs => +qs => +bs => fine => +one => sz => module.at(z, List.length(&2, U32, G.Group.words()), order, ts, gs, xs, qs, bs, Gg.words(), Gt.tree(), one, sz, two.of(z, fine))
