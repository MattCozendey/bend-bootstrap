# X2: the invariant of a run goes over a dispatch and what the host does after it
# ==============================================================================
#
# step: Lo.Step.law of lanes_loop.bend for the invariant of lanes_x2.bend, from its two laws as premises: Dispatch.law and Host.law. Nothing here knows what holds in one of the three places.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../shared/outcome.bend as Oc
import ../../../shared/target.bend as T
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Shader/proofs/lane.bend as L
import ../../Machine/proofs/host/one.bend as On
import ./lanes_loop.bend as Lo
import ./lanes_x2.bend as X

def Step(+z: X.Fixed, +w: X.Pos, +x: Sv.Spirv.Next) -> Type:
  Lo.Step(~X.Fixed, ~X.Pos, ~X.Inv, ~X.Left, ~X.Good, z, X.Fixed.host(z), X.Fixed.b(z), w, x)

# with one fewer from a to b, and as many in c as in b
def falls.of(+a: Maybe<&2, Nat>, +b: Maybe<&2, Nat>, +c: Maybe<&2, Nat>, +n: Nat, +k: Nat, +ea: {a == Some{n} : Maybe<&2, Nat>}, +le: Lo.Le(n, k), f: X.Fewer(a, b), +ec: {c == b : Maybe<&2, Nat>}) -> Sigma<&2, &2, Nat, j => K.P2({k == 1n+j : Nat}, Hp.Ex(Nat, m => Gc.And({c == Some{m} : Maybe<&2, Nat>}, Lo.Le(m, j))))>:
  match b k:
    case None{} _:
      Empty.absurd(Sigma<&2, &2, Nat, j => K.P2({k == 1n+j : Nat}, Hp.Ex(Nat, m => Gc.And({c == Some{m} : Maybe<&2, Nat>}, Lo.Le(m, j))))>, (%ea : X.Fewer(_, None{}); f))
    case Some{+m} 0n:
      K.ff(Sigma<&2, &2, Nat, j => K.P2({0n == 1n+j : Nat}, Hp.Ex(Nat, m => Gc.And({c == Some{m} : Maybe<&2, Nat>}, Lo.Le(m, j))))>, K.le.trans(1n+m, n, 0n, (%ea : X.Fewer(_, Some{m}); f), le))
    case Some{+m} 1n+j:
      Tuple{j, Tuple{{==}, Tuple{m, Tuple{ec, K.le.trans(1n+m, n, 1n+j, (%ea : X.Fewer(_, Some{m}); f), le)}}}}

# from the text of Left
def falls.left(+z: X.Fixed, +w: X.Pos, +v: X.Pos, +v2: X.Pos, +k: Nat, f: X.Fewer(X.Pos.left(w), X.Pos.left(v)), +el: {X.Pos.left(v2) == X.Pos.left(v) : Maybe<&2, Nat>}, l: X.Left(z, k, w)) -> Sigma<&2, &2, Nat, j => K.P2({k == 1n+j : Nat}, X.Left(z, j, v2))>:
  match l:
    case Tuple{+n, Tuple{+e, +le}}:
      falls.of(X.Pos.left(w), X.Pos.left(v), X.Pos.left(v2), n, k, e, le, f, el)

def After(+z: X.Fixed, +w: X.Pos, +y: Sv.Spirv.Next) -> Type:
  Lo.After(~X.Fixed, ~X.Pos, ~X.Inv, ~X.Left, ~X.Good, z, X.Fixed.host(z), X.Fixed.b(z), w, y)

# w: before the dispatch, v: after it
def hosted(+z: X.Fixed, +w: X.Pos, +v: X.Pos, +y: Sv.Spirv.Next, +f: X.Fewer(X.Pos.left(w), X.Pos.left(v)), h: X.Hosted.any(z, v, y)) -> After(z, w, y):
  match h:
    case Inl{Inl{Tuple{+o, Tuple{e, g}}}}:
      Inl{Tuple{o, Tuple{e, g}}}
    case Inl{Inr{Tuple{+v2, Tuple{Tuple{+el, eg}, r}}}}:
      Inr{Inl{Tuple{v2, Tuple{eg, Tuple{Tuple{Tuple{{==}, {==}}, r}, +k => l => falls.left(z, w, v, v2, k, f, el, l)}}}}}
    case Inr{kn}:
      Inr{Inr{Tuple{v, Tuple{kn, +k => l => falls.left(z, w, v, v, k, f, {==}, l)}}}}

# what the host does with the buffers ds, when it still has xs and got qs
def Serve(+z: X.Fixed, +xs: X.Bs(), +qs: X.Bs(), +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers) -> Sv.Spirv.Next:
  Sv.Spirv.serve(Sv.Spirv.control(ds, 0), X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)

def Serve.same(+z: X.Fixed, +v: X.Pos, +xs: X.Bs(), +qs: X.Bs(), +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, +ex: {X.Pos.xs(v) == xs : X.Bs()}, +eq: {X.Pos.qs(v) == qs : X.Bs()}, h: X.Hosted.any(z, v, X.Serves(z, v, order, ts, gs, ds))) -> X.Hosted.any(z, v, Serve(z, xs, qs, order, ts, gs, ds)):
  %ex : X.Hosted.any(z, v, Serve(z, _, qs, order, ts, gs, ds))
  %eq : X.Hosted.any(z, v, Serve(z, X.Pos.xs(v), _, order, ts, gs, ds))
  h

def dispatched(+z: X.Fixed, +w: X.Pos, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +x: Sv.Spirv.Next, +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), host: X.Host.law(), d: X.Dispatched(z, w, order, ts, gs, x)) -> Step(z, w, x):
  match d:
    case Tuple{+c, Tuple{+u, Tuple{+v, Tuple{Tuple{+n, Tuple{+ds, Tuple{Tuple{+le, +end}, go}}}, Tuple{h, Tuple{+f, Tuple{+ex, +eq}}}}}}}:
      +o2 = {List.drop(&2, Nat, order, n) : List<&2, Nat>}
      +t2 = {Sv.Spirv.rest(Sv.Spirv.Round, ts) : X.Rounds()}
      +y = {Serve(z, X.Pos.xs(w), X.Pos.qs(w), o2, t2, gs, ds) : Sv.Spirv.Next}
      Tuple{n, Tuple{y, Tuple{le, Tuple{+i => go(1n+i), hosted(z, w, v, y, f, Serve.same(z, v, X.Pos.xs(w), X.Pos.qs(w), o2, t2, gs, ds, ex, eq, host(z)(v)(o2)(t2)(gs)(ds)(gr)((%Equal.sym(Mm.Buffers, Mm.Buffers.settle(ds), u, end) : X.Held(False{}, z, v, _); h))))}}}}

def ready(+z: X.Fixed, +w: X.Pos, +x: Sv.Spirv.Next, disp: X.Dispatch.law(), host: X.Host.law(),
  i: Sigma<List<&2, Nat>, order => Sigma<X.Rounds(), ts => Sigma<X.Grows(), gs => Sigma<Mm.Buffers, bs => X.Ready(z, w, order, ts, gs, bs, x)>>>>) -> Step(z, w, x):
  match i:
    case Tuple{+order, Tuple{+ts, Tuple{+gs, Tuple{+bs, Tuple{h, Tuple{+e, +gr}}}}}}:
      %Equal.sym(Sv.Spirv.Next, x, X.Goes(z, w, order, ts, gs, bs), e) : Step(z, w, _)
      dispatched(z, w, order, ts, gs, X.Goes(z, w, order, ts, gs, bs), gr, host, disp(z)(w)(order)(ts)(gs)(bs)(h))

def step.at(+z: X.Fixed, +h: Sv.Spirv.Host, +b: Nat, +w: X.Pos, +x: Sv.Spirv.Next, disp: X.Dispatch.law(), host: X.Host.law(), i: X.Inv(z, h, b, w, x)) -> Lo.Step(~X.Fixed, ~X.Pos, ~X.Inv, ~X.Left, ~X.Good, z, h, b, w, x):
  match i:
    case Tuple{Tuple{+eh, +eb}, r}:
      %Equal.sym(Sv.Spirv.Host, h, X.Fixed.host(z), eh) : Lo.Step(~X.Fixed, ~X.Pos, ~X.Inv, ~X.Left, ~X.Good, z, _, b, w, x)
      %Equal.sym(Nat, b, X.Fixed.b(z), eb) : Lo.Step(~X.Fixed, ~X.Pos, ~X.Inv, ~X.Left, ~X.Good, z, X.Fixed.host(z), _, w, x)
      ready(z, w, x, disp, host, r)

# LAW: a step of the run
def step(disp: X.Dispatch.law(), host: X.Host.law()) -> Lo.Step.law(~X.Fixed, ~X.Pos, ~X.Inv, ~X.Left, ~X.Good):
  +z => +h => +b => +w => +x => i => step.at(z, h, b, w, x, disp, host, i)
