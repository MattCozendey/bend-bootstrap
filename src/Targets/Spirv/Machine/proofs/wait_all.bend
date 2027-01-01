import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/order.bend as Od
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/proofs/shader.bend as S
import ../impl.bend as Ma
import ../group.bend as G
import ./ks.bend as Ks
import ./together.bend as T
import ./together_goal.bend as Tg
import ./together_order.bend as Or
import ./together_law.bend as Lw
import ./host/settle.bend as Se
import ./start_all.bend as Sl
import ./wait_lanes.bend as Gl
import ./wait_starts.bend as Ws
import ./wait_host.bend as Wh

# All lanes of the first module of a program with forks
# =====================================================
#
# The lane 0 does what G.Wait.shader says. Each other lane touches nothing, so the lanes leave, in each order, what the lane 0 leaves.

def EndOf() -> Data:
  Maybe<&2, Me.St>

def Differs(+n: U32) -> Data:
  {U32.is_ne(n, 0) == True{} : Bool}

# The other lanes
# ---------------

def if.touch(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +h: Differs(n)) -> {T.Code.touches(Sh.Code.if{Sh.Exp.lane{}, Ma.End(), c, Ma.End()}, n, 0, 0, vs, m) == Nil{} : T.Touches()}:
  %Equal.sym(Bool, U32.is_ne(n, 0), True{}, h) : {T.Both(Bool.pick(T.Touches(), _, Nil{}, T.Code.touches(c, n, 0, 0, vs, m)), T.After(Bool.pick(EndOf(), _, Some{Me.St{vs, m}}, Me.Code.run(c, n, 0, 0, vs, m)), ws => cs => Nil{})) == Nil{} : T.Touches()}
  {==}

def if.run(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +h: Differs(n)) -> {Me.Code.run(Sh.Code.if{Sh.Exp.lane{}, Ma.End(), c, Ma.End()}, n, 0, 0, vs, m) == Some{Me.St{vs, m}} : EndOf()}:
  %Equal.sym(Bool, U32.is_ne(n, 0), True{}, h) : {Me.St.then(Bool.pick(EndOf(), _, Some{Me.St{vs, m}}, Me.Code.run(c, n, 0, 0, vs, m)), ws => cs => Some{Me.St{ws, cs}}) == Some{Me.St{vs, m}} : EndOf()}
  {==}

def idle.touch(k: Nat, +n: U32, +w: U32, +z: U32, +m: Mm.Buffers) -> {T.Loop.touches(k, Ma.V(Ma.Run()), Ma.Turn(), n, Gl.Begin(w, z), m) == Nil{} : T.Touches()}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      {==}

def idle.run(k: Nat, +n: U32, +w: U32, +z: U32, +m: Mm.Buffers) -> {Lo.Loop.run(k, Ma.V(Ma.Run()), Ma.Turn(), n, Gl.Begin(w, z), m) == Some{Me.St{Gl.Begin(w, z), m}} : EndOf()}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      {==}

def Still(+s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +n: U32, +m: Mm.Buffers) -> Data:
  K.P2({T.Touched(s, vs, k, n, m) == Nil{} : T.Touches()}, {T.Run(s, vs, k, n, m) == Some{Me.St{vs, m}} : EndOf()})

def still.of(+v: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +vs: List<&2, U32>, +k: Nat, +n: U32, +m: Mm.Buffers,
  ta: {T.Code.touches(a, n, 0, 0, vs, m) == Nil{} : T.Touches()}, +ra: {Me.Code.run(a, n, 0, 0, vs, m) == Some{Me.St{vs, m}} : EndOf()}, tl: {T.Loop.touches(k, t, b, n, vs, m) == Nil{} : T.Touches()},
  +rl: {Lo.Loop.run(k, t, b, n, vs, m) == Some{Me.St{vs, m}} : EndOf()}, tc: {T.Code.touches(c, n, 0, 0, vs, m) == Nil{} : T.Touches()}, rc: {Me.Code.run(c, n, 0, 0, vs, m) == Some{Me.St{vs, m}} : EndOf()}) -> Still(Sh.Shader{v, a, t, b, c}, vs, k, n, m):
  (
    (%Equal.sym(T.Touches(), T.Code.touches(a, n, 0, 0, vs, m), Nil{}, ta) : {T.Both(_, T.Both(T.After(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => T.Loop.touches(k, t, b, n, ws, bs)), T.After(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => T.Code.touches(c, n, 0, 0, ws, bs)))) == Nil{} : T.Touches()};
     %Equal.sym(EndOf(), Me.Code.run(a, n, 0, 0, vs, m), Some{Me.St{vs, m}}, ra) : {T.Both(T.After(_, ws => bs => T.Loop.touches(k, t, b, n, ws, bs)), T.After(Me.St.then(_, ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => T.Code.touches(c, n, 0, 0, ws, bs))) == Nil{} : T.Touches()};
     %Equal.sym(T.Touches(), T.Loop.touches(k, t, b, n, vs, m), Nil{}, tl) : {T.Both(_, T.After(Lo.Loop.run(k, t, b, n, vs, m), ws => bs => T.Code.touches(c, n, 0, 0, ws, bs))) == Nil{} : T.Touches()};
     %Equal.sym(EndOf(), Lo.Loop.run(k, t, b, n, vs, m), Some{Me.St{vs, m}}, rl) : {T.After(_, ws => bs => T.Code.touches(c, n, 0, 0, ws, bs)) == Nil{} : T.Touches()};
     tc),
    (%Equal.sym(EndOf(), Me.Code.run(a, n, 0, 0, vs, m), Some{Me.St{vs, m}}, ra) : {Me.St.then(Me.St.then(_, ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => Me.Code.run(c, n, 0, 0, ws, bs)) == Some{Me.St{vs, m}} : EndOf()};
     %Equal.sym(EndOf(), Lo.Loop.run(k, t, b, n, vs, m), Some{Me.St{vs, m}}, rl) : {Me.St.then(_, ws => bs => Me.Code.run(c, n, 0, 0, ws, bs)) == Some{Me.St{vs, m}} : EndOf()};
     rc))

# LEMMA: a lane that is not the first one touches nothing
def still(+w: U32, +z: U32, +k: Nat, +n: U32, +m: Mm.Buffers, +h: Differs(n)) -> Still(G.Wait.shader(), Gl.Begin(w, z), k, n, m):
  +a = G.Seq(G.Wait.start(), Ma.Machine.resume(Sh.Exp.at{0, Ma.K(2)}))
  +c = G.Seq(Ma.Machine.save(), G.Wait.end())
  +vs = Gl.Begin(w, z)
  still.of(Ma.Vars.count(), Sh.Code.if{Sh.Exp.lane{}, Ma.End(), a, Ma.End()}, Ma.V(Ma.Run()), Ma.Turn(), Sh.Code.if{Sh.Exp.lane{}, Ma.End(), c, Ma.End()}, vs, k, n, m,
    if.touch(a, n, vs, m, h), if.run(a, n, vs, m, h), idle.touch(k, n, w, z, m), idle.run(k, n, w, z, m), if.touch(c, n, vs, m, h), if.run(c, n, vs, m, h))

# the lane l of less than w
def other(+l: Nat, +w: U32, +h: L.Le(2n+l, U32.to_nat(w))) -> Differs(Gr.U(1n+l)):
  Sl.me.yes(l, N.fits.le(Nu.n32(), 1n+l, U32.to_nat(w), K.le.trans(1n+l, 2n+l, U32.to_nat(w), K.le.right(1n, 1n+l), h), Nt.to.fits(w)))

# All of them
# -----------

def Vs(+w: U32, +z: U32) -> List<&2, U32>:
  Gl.Begin(w, z)

def up(+l: Nat, +p: Nat, +w: Nat, h: L.Le(Nat.add(1n+l, 1n+p), w)) -> L.Le(2n+l, w):
  Ws.le.first(1n+l, p, w, h)

def some.of(+a: EndOf(), +x: Me.St, h: {a == Some{x} : EndOf()}) -> {Maybe.is_some(&2, Me.St, a) == True{} : Bool}:
  %Equal.sym(EndOf(), a, Some{x}, h) : {Maybe.is_some(&2, Me.St, _) == True{} : Bool}
  {==}

def stand.rest(c: Nat, +l: Nat, +words: Nat, +w: U32, +left: Nat, +z: U32, +k: Nat, +bs: Mm.Buffers, +le: L.Le(Gl.Cost(k), left), +e: Ws.Long(Mm.Buffers.settle(bs), z), +h: L.Le(Nat.add(1n+l, c), U32.to_nat(w))) ->
  Lw.All.stand(c, 1n+l, Ws.Lanes(c, words, w, left, 1n+l), G.Wait.shader(), Vs(w, z), k, Gl.Code(words), Gl.Bound(k), Mm.Buffers.settle(bs)):
  match c:
    case 0n:
      Unit{}
    case 1n++p:
      (Ws.stands(words, w, left, 1n+l, z, k, bs, le, e, some.of(T.Run(G.Wait.shader(), Gl.Begin(w, z), k, Gr.U(1n+l), Mm.Buffers.settle(bs)), Me.St{Gl.Begin(w, z), Mm.Buffers.settle(bs)},
          K.p2.snd({T.Touched(G.Wait.shader(), Gl.Begin(w, z), k, Gr.U(1n+l), Mm.Buffers.settle(bs)) == Nil{} : T.Touches()}, {T.Run(G.Wait.shader(), Gl.Begin(w, z), k, Gr.U(1n+l), Mm.Buffers.settle(bs)) == Some{Me.St{Gl.Begin(w, z), Mm.Buffers.settle(bs)}} : EndOf()},
            still(w, z, k, Gr.U(1n+l), Mm.Buffers.settle(bs), other(l, w, up(l, p, U32.to_nat(w), h)))))),
        stand.rest(p, 1n+l, words, w, left, z, k, bs, le, e, Ws.le.rest(1n+l, p, U32.to_nat(w), h)))

def alones(c: Nat, +l: Nat, +words: Nat, +w: U32, +left: Nat, +z: U32, +k: Nat, +bs: Mm.Buffers, +le: L.Le(Gl.Cost(k), left), +e: Ws.Long(bs, z)) ->
  Lw.Alones(c, l, Ws.Lanes(c, words, w, left, l), G.Wait.shader(), Vs(w, z), k, Gl.Code(words), Gl.Bound(k), bs):
  match c:
    case 0n:
      Unit{}
    case 1n++p:
      (Ws.alone(words, w, left, l, z, k, bs, le, e), alones(p, 1n+l, words, w, left, z, k, bs, le, e))

def none.in(xs: T.Touches()) -> T.Touches.apart(xs, Nil{}):
  match xs:
    case Nil{}:
      Unit{}
    case Con{x, rest}:
      (Unit{}, none.in(rest))

def from.none(c: Nat, +l: Nat, +ts: T.Touches(), +w: U32, +z: U32, +k: Nat, +m: Mm.Buffers, +h: L.Le(Nat.add(1n+l, c), U32.to_nat(w))) -> Or.From(ts, Lw.Touches.of(c, 1n+l, G.Wait.shader(), Vs(w, z), k, m)):
  match c:
    case 0n:
      Unit{}
    case 1n++p:
      ((%Equal.sym(T.Touches(), T.Touched(G.Wait.shader(), Gl.Begin(w, z), k, Gr.U(1n+l), m), Nil{},
          K.p2.fst({T.Touched(G.Wait.shader(), Gl.Begin(w, z), k, Gr.U(1n+l), m) == Nil{} : T.Touches()}, {T.Run(G.Wait.shader(), Gl.Begin(w, z), k, Gr.U(1n+l), m) == Some{Me.St{Gl.Begin(w, z), m}} : EndOf()}, still(w, z, k, Gr.U(1n+l), m, other(l, w, up(l, p, U32.to_nat(w), h))))) : T.Touches.apart(ts, _);
          none.in(ts)),
        from.none(p, 1n+l, ts, w, z, k, m, Ws.le.rest(1n+l, p, U32.to_nat(w), h)))

def apart.rest(c: Nat, +l: Nat, +w: U32, +z: U32, +k: Nat, +m: Mm.Buffers, +h: L.Le(Nat.add(1n+l, c), U32.to_nat(w))) -> Or.Apart(Lw.Touches.of(c, 1n+l, G.Wait.shader(), Vs(w, z), k, m)):
  match c:
    case 0n:
      Unit{}
    case 1n++p:
      (from.none(p, 1n+l, T.Touched(G.Wait.shader(), Gl.Begin(w, z), k, Gr.U(1n+l), m), w, z, k, m, Ws.le.rest(1n+l, p, U32.to_nat(w), h)), apart.rest(p, 1n+l, w, z, k, m, Ws.le.rest(1n+l, p, U32.to_nat(w), h)))

# one after the other they leave what the first one leaves
def runs.rest(c: Nat, +l: Nat, +w: U32, +z: U32, +k: Nat, +m: Mm.Buffers, +h: L.Le(Nat.add(1n+l, c), U32.to_nat(w))) -> {T.Runs(c, 1n+l, G.Wait.shader(), Vs(w, z), k, m) == Some{m} : Maybe<&2, Mm.Buffers>}:
  match c:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(EndOf(), T.Run(G.Wait.shader(), Gl.Begin(w, z), k, Gr.U(1n+l), m), Some{Me.St{Gl.Begin(w, z), m}},
          K.p2.snd({T.Touched(G.Wait.shader(), Gl.Begin(w, z), k, Gr.U(1n+l), m) == Nil{} : T.Touches()}, {T.Run(G.Wait.shader(), Gl.Begin(w, z), k, Gr.U(1n+l), m) == Some{Me.St{Gl.Begin(w, z), m}} : EndOf()}, still(w, z, k, Gr.U(1n+l), m, other(l, w, up(l, p, U32.to_nat(w), h))))) :
        {Maybe.bind(&2, Me.St, Mm.Buffers, _, x => T.Runs(p, 2n+l, G.Wait.shader(), Vs(w, z), k, T.St.buffers(x))) == Some{m} : Maybe<&2, Mm.Buffers>}
      runs.rest(p, 1n+l, w, z, k, m, Ws.le.rest(1n+l, p, U32.to_nat(w), h))

def runs.all(+p: Nat, +w: U32, +z: U32, +k: Nat, +m: Mm.Buffers, +vs: List<&2, U32>, +w2: Mm.Buffers, +h: L.Le(1n+p, U32.to_nat(w)), run: {T.Run(G.Wait.shader(), Gl.Begin(w, z), k, 0, m) == Some{Me.St{vs, w2}} : EndOf()}) ->
  {T.Runs(1n+p, 0n, G.Wait.shader(), Vs(w, z), k, m) == Some{w2} : Maybe<&2, Mm.Buffers>}:
  %Equal.sym(EndOf(), T.Run(G.Wait.shader(), Gl.Begin(w, z), k, 0, m), Some{Me.St{vs, w2}}, run) : {Maybe.bind(&2, Me.St, Mm.Buffers, _, x => T.Runs(p, 1n, G.Wait.shader(), Vs(w, z), k, T.St.buffers(x))) == Some{w2} : Maybe<&2, Mm.Buffers>}
  runs.rest(p, 0n, w, z, k, w2, h)

def Ends(+n: Nat, +words: Nat, +w: U32, +left: Nat, +k: Nat, +bs: Mm.Buffers, +order: List<&2, Nat>, +t: Mm.Buffers) -> Type:
  Od.Done(Nat.mul(n, Gl.Bound(k)), Gl.Code(words), t, Ds.Run.on{Ws.Lanes(n, words, w, left, 0n), Mm.Buffers.settle(bs)}, order)

def ends.of(+p: Nat, +words: Nat, +w: U32, +left: Nat, +z: U32, +k: Nat, +bs: Mm.Buffers, +order: List<&2, Nat>, +w2: Mm.Buffers, +r: {T.Runs(1n+p, 0n, G.Wait.shader(), Vs(w, z), k, Mm.Buffers.settle(bs)) == Some{w2} : Maybe<&2, Mm.Buffers>},
  g: Tg.Goal(G.Wait.shader(), Vs(w, z), k, Gl.Code(words), Gl.Bound(k), 1n+p, Ws.Lanes(1n+p, words, w, left, 0n), bs, order)) -> Ends(1n+p, words, w, left, k, bs, order, w2):
  match g:
    case Tuple{+t, Tuple{+e, d}}:
      %K.some.inj(Mm.Buffers, t, w2, Equal.trans(Maybe<&2, Mm.Buffers>, Some{t}, T.Runs(1n+p, 0n, G.Wait.shader(), Vs(w, z), k, Mm.Buffers.settle(bs)), Some{w2}, Equal.sym(Maybe<&2, Mm.Buffers>, T.Runs(1n+p, 0n, G.Wait.shader(), Vs(w, z), k, Mm.Buffers.settle(bs)), Some{t}, e), r)) : Ends(1n+p, words, w, left, k, bs, order, _)
      d

# LEMMA: the lanes of the dispatch end in each order, and leave what the lane 0 leaves. run: what G.Wait.shader does, on its own variables
def ends(n: Nat, +words: Nat, +w: U32, +left: Nat, +z: U32, +k: Nat, +bs: Mm.Buffers, +order: List<&2, Nat>, +vs: List<&2, U32>, +w2: Mm.Buffers, +lo: L.Le(1n, n), +h: L.Le(n, U32.to_nat(w)), +le: L.Le(Gl.Cost(k), left), +e: Ws.Long(Mm.Buffers.settle(bs), z),
  +run: {S.Shader.run(G.Wait.shader(), k, 0, Mm.Buffers.settle(bs)) == Some{Me.St{vs, w2}} : EndOf()}) -> Ends(n, words, w, left, k, bs, order, w2):
  match n:
    case 0n:
      K.ff(Ends(0n, words, w, left, k, bs, order, w2), lo)
    case 1n++p:
      +m = Mm.Buffers.settle(bs)
      +r0 : {T.Run(G.Wait.shader(), Gl.Begin(w, z), k, 0, m) == Some{Me.St{List.append(&2, U32, vs, [w, z]), w2}} : EndOf()} = Wh.module(k, [w, z], m, vs, w2, run)
      ends.of(p, words, w, left, z, k, bs, order, w2, runs.all(p, w, z, k, m, List.append(&2, U32, vs, [w, z]), w2, h, r0),
        Lw.any_order(G.Wait.shader(), Vs(w, z), k, Gl.Code(words), Gl.Bound(k), 1n+p, Ws.Lanes(1n+p, words, w, left, 0n), bs, order,
          (Ws.stands(words, w, left, 0n, z, k, bs, le, e, some.of(T.Run(G.Wait.shader(), Gl.Begin(w, z), k, 0, m), Me.St{List.append(&2, U32, vs, [w, z]), w2}, r0)), stand.rest(p, 0n, words, w, left, z, k, bs, le, e, h)),
          alones(1n+p, 0n, words, w, left, z, k, m, le, e),
          (from.none(p, 0n, T.Touched(G.Wait.shader(), Gl.Begin(w, z), k, 0, m), w, z, k, m, h), apart.rest(p, 0n, w, z, k, m, h))))
