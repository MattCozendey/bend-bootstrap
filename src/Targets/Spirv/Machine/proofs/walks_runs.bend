# A walk that is no walk to the parked place does not end the run
# ==============================================================
#
# LEMMAS: a pass over the frames (learn), and a pass back from the parked place (back), leave Run as it is. Only the last pass of the walk to the parked place sets it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../impl.bend as Ma
import ../group.bend as G
import ../../Shader/proofs/exp.bend as X
import ./turn_same.bend as Ts
import ./slice.bend as Sc
import ./walks_begin.bend as Wb

def Us() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

def Same(+vs: Us(), +ws: Us()) -> Data:
  {Me.At(U32, ws, Ma.Run(), 0) == Me.At(U32, vs, Ma.Run(), 0) : Mu()}

def learn(+vs: Us(), +v: Mm.Buffers, +ws: Us(), +u: Mm.Buffers, +run: {Me.Code.run(G.Learn.pass(), 0, 0, 0, vs, v) == Some{Me.St{ws, u}} : End()}) -> Same(vs, ws):
  Ts.stays(G.Learn.pass(), 0, 0, Ma.Run(), vs, v, Me.St{ws, u}, {==}, run)

def Away(+c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.if{_, _, b, _}:
      b
    case _:
      Ma.End()

def Out(+c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.if{_, a, _, _}:
      a
    case _:
      Ma.End()

def Back() -> Sh.Code:
  Away(Wb.Home())

def home.is() -> {Wb.Home() == Sh.Code.if{Ma.Eq(G.V(G.Stage()), G.K(10)), Out(Wb.Home()), Back(), Ma.End()} : Sh.Code}:
  {==}

def home(+ws: Us(), +u: Mm.Buffers, +x: Me.St, +hs: {Me.At(U32, ws, G.Stage(), 0) == Some{11} : Mu()}, +run: {Me.Code.run(Wb.Home(), 0, 0, 0, ws, u) == Some{x} : End()}) -> Same(ws, Wb.St.vs(x)):
  +q = {(%hs : {Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, _, y => Me.Bin.eval(Sh.Bin.eq{}, y, 10)), z => Me.St.then(Bool.pick(End(), U32.is_ne(z, 0), Me.Code.run(Out(Wb.Home()), 0, 0, 0, ws, u), Me.Code.run(Back(), 0, 0, 0, ws, u)), as => cs => Some{Me.St{as, cs}})) == Some{x} : End()}; run) : {Me.St.then(Me.Code.run(Back(), 0, 0, 0, ws, u), as => cs => Some{Me.St{as, cs}}) == Some{x} : End()}}
  C.ran(Same(ws, Wb.St.vs(x)), Me.Code.run(Back(), 0, 0, 0, ws, u), as => cs => Some{Me.St{as, cs}}, x, q, +as => +cs => +p => +e =>
    %K.some.inj(Me.St, Me.St{as, cs}, x, e) : Same(ws, Wb.St.vs(_))
    Ts.stays(Back(), 0, 0, Ma.Run(), ws, u, Me.St{as, cs}, {==}, p))

def on.by(b: Bool, +ws: Us(), +u: Mm.Buffers, +x: Me.St, +hs: {Me.At(U32, ws, G.Stage(), 0) == Some{11} : Mu()}, +run: {Me.St.then(Bool.pick(End(), U32.is_ne(Me.Bit(b), 0), Me.Code.run(Wb.Home(), 0, 0, 0, ws, u), Some{Me.St{ws, u}}), ws => cs => Some{Me.St{ws, cs}}) == Some{x} : End()}) -> Same(ws, Wb.St.vs(x)):
  match b:
    case True{}:
      C.ran(Same(ws, Wb.St.vs(x)), Me.Code.run(Wb.Home(), 0, 0, 0, ws, u), ws => cs => Some{Me.St{ws, cs}}, x, run, +xs => +w => +p => +e =>
        %K.some.inj(Me.St, Me.St{xs, w}, x, e) : Same(ws, Wb.St.vs(_))
        home(ws, u, Me.St{xs, w}, hs, p))
    case False{}:
      %K.some.inj(Me.St, Me.St{ws, u}, x, run) : Same(ws, Wb.St.vs(_))
      {==}

def more(+vs: Us(), +ws: Us(), +u: Mm.Buffers, +x: Me.St, +c0: U32, +y: U32, +t: U32, +n: U32, +a: Same(vs, ws), +hs: {Me.At(U32, ws, G.Stage(), 0) == Some{11} : Mu()}, +hc: {Me.At(U32, ws, G.CH(), 0) == Some{c0} : Mu()}, +ht: {Me.At(U32, ws, Ma.Two(), 0) == Some{t} : Mu()}, +en: {Me.Bin.eval(Sh.Bin.shl{}, t, 1) == Some{n} : Mu()},
  +run: {Me.Code.run(G.When(Ma.Ge(G.V(G.CH()), G.Park.frames()), Wb.Home()), 0, 0, 0, Me.With(U32, ws, G.CH(), 0, y), u) == Some{x} : End()}) -> Same(vs, Wb.St.vs(x)):
  +xs = {Me.With(U32, ws, G.CH(), 0, y) : Us()}
  +h1 = {Equal.trans(Mu(), Me.At(U32, xs, G.Stage(), 0), Me.At(U32, ws, G.Stage(), 0), Some{11}, Sc.with.other(ws, G.CH(), 0, y, G.Stage(), {==}), hs) : {Me.At(U32, xs, G.Stage(), 0) == Some{11} : Mu()}}
  +h2 = {Wb.with.same(ws, G.CH(), 0, y, c0, hc) : {Me.At(U32, xs, G.CH(), 0) == Some{y} : Mu()}}
  +h3 = {Equal.trans(Mu(), Me.At(U32, xs, Ma.Two(), 0), Me.At(U32, ws, Ma.Two(), 0), Some{t}, Sc.with.other(ws, G.CH(), 0, y, Ma.Two(), {==}), ht) : {Me.At(U32, xs, Ma.Two(), 0) == Some{t} : Mu()}}
  Equal.trans(Mu(), Me.At(U32, Wb.St.vs(x), Ma.Run(), 0), Me.At(U32, xs, Ma.Run(), 0), Me.At(U32, vs, Ma.Run(), 0),
    on.by(U32.is_ge(y, n), xs, u, x, h1, (%Wb.test.is(xs, u, y, t, n, h2, h3, en) : {Maybe.bind(&2, U32, Me.St, _, +z => Me.St.then(Bool.pick(End(), U32.is_ne(z, 0), Me.Code.run(Wb.Home(), 0, 0, 0, xs, u), Some{Me.St{xs, u}}), ws => cs => Some{Me.St{ws, cs}})) == Some{x} : End()}; run)),
    Equal.trans(Mu(), Me.At(U32, xs, Ma.Run(), 0), Me.At(U32, ws, Ma.Run(), 0), Me.At(U32, vs, Ma.Run(), 0), Sc.with.other(ws, G.CH(), 0, y, Ma.Run(), {==}), a))

def back(+vs: Us(), +v: Mm.Buffers, +x: Me.St, +ch: U32, +t: U32, +n: U32, +hs: {Me.At(U32, vs, G.Stage(), 0) == Some{11} : Mu()}, +hc: {Me.At(U32, vs, G.CH(), 0) == Some{ch} : Mu()}, +ht: {Me.At(U32, vs, Ma.Two(), 0) == Some{t} : Mu()}, +en: {Me.Bin.eval(Sh.Bin.shl{}, t, 1) == Some{n} : Mu()}, +run: {Me.Code.run(G.Park.pass(), 0, 0, 0, vs, v) == Some{x} : End()}) -> Same(vs, Wb.St.vs(x)):
  C.ran(Same(vs, Wb.St.vs(x)), Me.Code.run(Wb.Moves(), 0, 0, 0, vs, v), ws => cs => Me.Code.run(Ma.Let(G.CH(), Ma.Add(G.V(G.CH()), G.K(8)), G.When(Ma.Ge(G.V(G.CH()), G.Park.frames()), Wb.Home())), 0, 0, 0, ws, cs), x, run, +ws => +u => +p => +r =>
    X.given(U32, Me.St, Same(vs, Wb.St.vs(x)), Me.Exp.eval(Ma.Add(G.V(G.CH()), G.K(8)), 0, ws, u), y => Me.Code.run(G.When(Ma.Ge(G.V(G.CH()), G.Park.frames()), Wb.Home()), 0, 0, 0, Me.With(U32, ws, G.CH(), 0, y), u), x, r, +y => +e => +r2 =>
      more(vs, ws, u, x, ch, y, t, n, Ts.stays(Wb.Moves(), 0, 0, Ma.Run(), vs, v, Me.St{ws, u}, {==}, p), Wb.kept(G.Stage(), 11, vs, v, ws, u, {==}, p, hs), Wb.kept(G.CH(), ch, vs, v, ws, u, {==}, p, hc), Wb.kept(Ma.Two(), t, vs, v, ws, u, {==}, p, ht), en, r2)))
