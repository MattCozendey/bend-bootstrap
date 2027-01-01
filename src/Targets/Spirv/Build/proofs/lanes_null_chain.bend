# One lane after the other, and none has a turn
# =============================================
#
# What a lane touches is asked of the deal at the start of a dispatch, but the state before a lane speaks of what the lanes before it wrote (./lanes_stay_dispatch.bend). So here is the same dispatch in which each lane before it only starts, decides and
# ends (`land` of ./lanes_null_land.bend). The state holds there too, and it names the cells and the tasks: Chain says how they come from those of the start, lane by lane. Nothing of it is in control that another lane may read, so
# the lane does the same there as after the real lanes.
#
#   Stands     the state before a lane, for these cells
#   Did        what one lane did: from the cells w to v
#   LEMMA step one lane, by Start.law and Way.at of ./lanes_stay_ways.bend

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as Cd
import ./lanes_state.bend as S
import ./lanes_all.bend as Tl
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_rest.bend as Re
import ./lanes_lane_call.bend as Lc
import ./lanes_next_call.bend as Nc
import ./lanes_next_opens.bend as Nx
import ./lanes_inside_law.bend as I
import ./lanes_boots.bend as Bo
import ./lanes_went.bend as We
import ./lanes_sees.bend as Se
import ./lanes_pieces.bend as P
import ../../Machine/group.bend as G
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/impl.bend as Ma
import ./lanes_stay_kind.bend as Ki
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_still_state.bend as As
import ./lanes_end_law.bend as El
import ./lanes_null_tells.bend as Nl
import ./lanes_null_land.bend as La
import ./lanes_stay_ways.bend as Wy

def Cells() -> Data:
  Maybe<&2, S.Cells>

# The state before a lane
# -----------------------

def Stands(+w: Cells(), +h: L.Here) -> Data:
  Gc.And(Wy.Before(w, h), Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), L.Here.bs(h)), M.Ready(L.Here.l(h), L.Here.two(h), L.Here.bs(h))))

# the next lane
def After(+h: L.Here, +b: S.All, +i: N.Far, +z: Mm.Buffers) -> L.Here:
  L.Here{L.Here.t(h), L.Here.d(h), 1n+L.Here.l(h), L.Here.w0(h), L.Here.most(h), b, i, z}

# One lane
# --------

# it starts and comes to x, and decides at y, where the state has the cells c and the buffers u
def Began(+h: L.Here, +w: Cells(), +y: Me.St, +u: Me.St, +c: Cells()) -> Data:
  Gc.And(Hp.Ex(Me.St, x => Gc.And({Me.Code.run(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)) == Some{x} : Maybe<&2, Me.St>}, Hp.Ex(Nat, j => L.Passes(j, L.Here.n(h), x, y)))),
    Gc.And(Wy.Decides(c, h, y, u), Wy.Moved(w, c, h, N.Now(L.Here.l(h), L.Here.two(h), L.Here.bs(h)))))

# the pass goes from y to p, where the lane saves z, and ends with n
def Landed(+h: L.Here, +y: Me.St, +u: Me.St, +c: Cells(), +v: Cells(), +b: S.All, +i: N.Far, +p: Me.St, +z: Me.St, +n: Mm.Buffers) -> Data:
  Gc.And(Gc.And(L.Pass(L.Here.n(h), y, p), Ki.With(v, h, i, b, Cd.St.bs(z))), Gc.And(Gc.And(Wy.Moved(c, v, h, Cd.St.bs(u)), Wy.Tasked(c, L.Here.l(h), N.All.tasks(L.Here.a(h)), N.All.tasks(b))),
    Gc.And(Wy.Lands(h, p, z, b, i), La.Null(v, L.Here.t(h), L.Here.l(h), L.Here.w0(h), i, b, Cd.St.bs(z), n))))

def Did(+h: L.Here, +w: Cells(), +v: Cells(), +b: S.All, +i: N.Far, +n: Mm.Buffers) -> Data:
  Hp.Ex(Me.St, y => Hp.Ex(Me.St, u => Hp.Ex(Cells(), c => Gc.And(Began(h, w, y, u, c), Hp.Ex(Me.St, p => Hp.Ex(Me.St, z => Landed(h, y, u, c, v, b, i, p, z, n)))))))

# The state behind it
# -------------------

def new.facts(+moved: Bool, +h: L.Here, +y: Me.St, +z: Me.St, +b: S.All, +i: N.Far, n: I.New(moved, h, y, z, b, i)) -> Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), Cd.St.bs(z)), We.Near(L.Here.most(h), i)):
  match n:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{f, Tuple{_, Tuple{Tuple{ne, _}, _}}}}}}:
      (f, ne)

def lands.facts(+h: L.Here, +y: Me.St, +z: Me.St, +b: S.All, +i: N.Far, n: Wy.Lands(h, y, z, b, i)) -> Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), Cd.St.bs(z)), We.Near(L.Here.most(h), i)):
  match n:
    case Inl{Tuple{_, n}}:
      new.facts(False{}, h, y, z, b, i, n)
    case Inr{Inl{Tuple{_, n}}}:
      new.facts(True{}, h, y, z, b, i, n)
    case Inr{Inr{Inl{Tuple{_, n}}}}:
      new.facts(False{}, h, y, z, b, i, n)
    case Inr{Inr{Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{f, Tuple{_, Tuple{Tuple{ne, _}, _}}}}}}}}}:
      (f, ne)

def fits.of(+h: L.Here, +r: Bool, +yb: Mm.Buffers, +z: Mm.Buffers, +an: As.Ended(L.Here.l(h), r, L.Here.two(h), yb, z), f: M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), yb), s: Gc.And({Wr.Size(z, 0) == Wr.Size(yb, 0) : Maybe<&2, U32>}, Sc.Shared.same(z, yb))) -> M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), z):
  match s:
    case Tuple{+e, sh}:
      El.fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), L.Here.l(h), r, yb, z, an, e, sh, f)

def stands(+h: L.Here, +v: Cells(), +b: S.All, +i: N.Far, +yb: Mm.Buffers, +z: Mm.Buffers, u: La.Null(v, L.Here.t(h), L.Here.l(h), L.Here.w0(h), i, b, yb, z), f: Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), yb), We.Near(L.Here.most(h), i))) -> Stands(v, After(h, b, i, z)):
  match u f:
    case Tuple{+r, Tuple{_, Tuple{Tuple{+an, _}, Tuple{_, m}}}} Tuple{fi, ne}:
      ((m, ne), (fits.of(h, r, yb, z, an, fi, El.near.shared(L.Here.l(h), r, L.Here.two(h), yb, z, an)), Inl{K.le.both(0n, L.Here.l(h), K.le.of_zero(L.Here.l(h)))}))

# A lane
# ------

def Step(+h: L.Here, +w: Cells()) -> Type:
  Sigma<&2, &1, Cells(), v => Sigma<&2, &1, S.All, b => Sigma<&2, &1, N.Far, i => Sigma<&2, &1, Mm.Buffers, n => N.Means(L.Here.t(h), b) & Gc.And(Did(h, w, v, b, i, n), Stands(v, After(h, b, i, n)))>>>>

def step.null(+h: L.Here, +w: Cells(), +y: Me.St, +u: Me.St, +c: Cells(), +bg: Began(h, w, y, u, c), +v: Cells(), +b: S.All, +i: N.Far, +p: Me.St, +z: Me.St, me: N.Means(L.Here.t(h), b), +ps: L.Pass(L.Here.n(h), y, p), +wi: Ki.With(v, h, i, b, Cd.St.bs(z)), +mv: Wy.Moved(c, v, h, Cd.St.bs(u)), +ta: Wy.Tasked(c, L.Here.l(h), N.All.tasks(L.Here.a(h)), N.All.tasks(b)), +ld: Wy.Lands(h, p, z, b, i),
  g: Hp.Ex(Mm.Buffers, n => La.Null(v, L.Here.t(h), L.Here.l(h), L.Here.w0(h), i, b, Cd.St.bs(z), n))) -> Step(h, w):
  match g:
    case Tuple{+n, +k}:
      (v, (b, (i, (n, (me, ((y, (u, (c, (bg, (p, (z, ((ps, wi), ((mv, ta), (ld, k))))))))), stands(h, v, b, i, Cd.St.bs(z), n, k, lands.facts(h, p, z, b, i, ld))))))))

def step.decided(+h: L.Here, +w: Cells(), +y: Me.St, +u: Me.St, +c: Cells(), +bg: Began(h, w, y, u, c), +hl: I.Wide(h), g: Wy.Decided(h, y, u, c)) -> Step(h, w):
  match g:
    case Tuple{+p, Tuple{+z, Tuple{+b, Tuple{+i, Tuple{me, Tuple{+ps, Tuple{+v, Tuple{Tuple{+wi, +mv}, Tuple{+ta, +ld}}}}}}}}}:
      step.null(h, w, y, u, c, bg, v, b, i, p, z, me, ps, wi, mv, ta, ld, La.land(v, h, p, z, b, i, hl, wi, ld))

def step.started(+h: L.Here, +w: Cells(), way: @+q: L.Way -> Wy.Way.at(q), right: M.Right(L.Here.t(h)), +hl: I.Wide(h), me: N.Means(L.Here.t(h), L.Here.a(h)), g: Wy.Started(h, w)) -> Step(h, w):
  match g:
    case Tuple{+x, Tuple{+r, Tuple{+j, Tuple{+y, Tuple{+u, Tuple{+c, Tuple{+ps, Tuple{+d, +mv}}}}}}}}:
      step.decided(h, w, y, u, c, ((x, (r, (j, ps))), (d, mv)), hl, way(L.Way.of(h, y))(h)(y)(u)(c)(right)(hl)({==})(me)(d))

# LEMMA
def step(+h: L.Here, +w: Cells(), start: Wy.Start.law(), way: @+q: L.Way -> Wy.Way.at(q), right: M.Right(L.Here.t(h)), +hl: I.Wide(h), me: N.Means(L.Here.t(h), L.Here.a(h)), s: Stands(w, h)) -> Step(h, w):
  match s:
    case Tuple{b, Tuple{f, y}}:
      step.started(h, w, way, right, hl, me, start(h)(w)(hl)(f)(y)(b))

# The lanes before one
# --------------------

# from the cells w0 and the state of h0 the first k lanes came to w and h. Each of them had a state before it
def Chain(k: Nat, +h0: L.Here, +w0: Cells(), +h: L.Here, +w: Cells()) -> Data:
  match k:
    case 0n:
      Gc.And({h == h0 : L.Here}, {w == w0 : Cells()})
    case 1n+p:
      Hp.Ex(L.Here, g => Hp.Ex(Cells(), v => Hp.Ex(S.All, b => Hp.Ex(N.Far, i => Hp.Ex(Mm.Buffers, n => Gc.And(Gc.And(Gc.And({h == After(g, b, i, n) : L.Here}, {L.Here.l(g) == p : Nat}), Gc.And(Gc.And(Stands(v, g), I.Wide(g)), Did(g, v, w, b, i, n))), Chain(p, h0, w0, g, v)))))))

# one lane more
def more(+h0: L.Here, +w0: Cells(), +h: L.Here, +w: Cells(), +v: Cells(), +b: S.All, +i: N.Far, +n: Mm.Buffers, +st: Stands(w, h), +hl: I.Wide(h), +d: Did(h, w, v, b, i, n), +c: Chain(L.Here.l(h), h0, w0, h, w)) -> Chain(1n+L.Here.l(h), h0, w0, After(h, b, i, n), v):
  (h, (w, (b, (i, (n, ((({==}, {==}), ((st, hl), d)), c))))))

# the lanes are of one dispatch
def Alike(+h0: L.Here, +h: L.Here) -> Data:
  Gc.And(Gc.And({L.Here.t(h) == L.Here.t(h0) : N.Turn}, {L.Here.d(h) == L.Here.d(h0) : M.Disp}), Gc.And({L.Here.w0(h) == L.Here.w0(h0) : Nat}, {L.Here.most(h) == L.Here.most(h0) : Nat}))

def alike(k: Nat, +h0: L.Here, +w0: Cells(), +h: L.Here, +w: Cells(), c: Chain(k, h0, w0, h, w)) -> Alike(h0, h):
  match k c:
    case 0n Tuple{+e, _}:
      %Equal.sym(L.Here, h, h0, e) : Alike(h0, _)
      (({==}, {==}), ({==}, {==}))
    case 1n++p Tuple{+g, Tuple{+v, Tuple{+b, Tuple{+i, Tuple{+n, Tuple{Tuple{Tuple{+e, _}, _}, c}}}}}}:
      %Equal.sym(L.Here, h, After(g, b, i, n), e) : Alike(h0, _)
      alike(p, h0, w0, g, v, c)
