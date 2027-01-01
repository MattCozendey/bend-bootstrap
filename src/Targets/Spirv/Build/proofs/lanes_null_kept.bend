# A lane leaves what a later lane may touch
# =========================================
#
# Kept.law of ./lanes_null_agree.bend, from the touches: all that the lane touches while it starts, decides and saves is in its own zones, and the null end behind it is ./lanes_null_deal.bend.
#
#   Land.touch   PREMISE: the code that saves the lane, where the pass of the decision lands
#   kept         LEMMA Kept.law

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
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/together_same.bend as Sa
import ../../Machine/proofs/together_seq.bend as Sq
import ./lanes_stay_one.bend as So
import ./lanes_null_chain.bend as Ch
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_means_two.bend as Mt
import ./lanes_lane_proof.bend as Lj
import ./lanes_stay_lane.bend as Sl
import ./lanes_null_agree.bend as Ag

import ../../Shader/impl.bend as Sh
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ./lanes_stay_deal.bend as De
import ./lanes_stay_mine.bend as Mi
import ./lanes_stay_laws.bend as Ws
import ./lanes_null_deal.bend as Nd
import ./lanes_most_turns.bend as Tn

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Cells() -> Data:
  Maybe<&2, S.Cells>

def Mst() -> Data:
  Maybe<&2, Me.St>

# What a code may touch
# ---------------------

def Touched(+c: Sh.Code, +n: U32, +x: Me.St, +zs: Zo.Zones()) -> Data:
  Zo.Inside(T.Code.touches(c, n, 0, 0, Cd.St.vs(x), Cd.St.bs(x)), zs)

# the code that the lane saves itself with. p: where it lands, z: what it saves
def Saved(+c: Sh.Code, +n: U32, +p: Me.St, +z: Me.St, +zs: Zo.Zones()) -> Data:
  Gc.And({L.Does(c, n, p) == Some{z} : Mst()}, Touched(G.Group.slice(c), n, p, zs))

def Save(+n: U32, +p: Me.St, +z: Me.St, +zs: Zo.Zones()) -> Data:
  Gc.Alt(Saved(L.Save.code(), n, p, z, zs), Saved(L.Left.code(), n, p, z, zs))

# LAW, open
def Land.touch(-Of: So.Rel()) -> Type:
  @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> @+h: L.Here -> @+w: Cells() -> @+zs: Zo.Zones() -> @+y: Me.St -> @+u: Me.St -> @+c: Cells() -> @+p: Me.St -> @+z: Me.St -> @+b: S.All -> @+i: N.Far -> Mi.Place(Of, h0, c0, ds, h, w, zs) ->
    Ch.Began(h, w, y, u, c) -> L.Pass(L.Here.n(h), y, p) -> Wy.Ends(h, u, c, p, z, b, i) -> Mi.Same(h, Cd.St.bs(u)) -> Mi.Same(h, Cd.St.bs(z)) -> Save(L.Here.n(h), p, z, zs)

# What stays
# ----------

def run(ts: T.Touches(), +c: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, +zs: Zo.Zones(), +ys: Zo.Zones(), +r: {Me.Code.run(c, n, 0, 0, vs, m) == Some{s} : Mst()}, +i: Zo.Inside(T.Code.touches(c, n, 0, 0, vs, m), zs), +o: Yes(Zo.Zones.are_apart(zs, ys)), h: Zo.Inside(ts, ys)) -> Sa.Agree(ts, Cd.St.bs(s), m):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{+w, +b, +j}, +rest} Tuple{+a, t}:
      (K.p2.fst({Me.Read(Cd.St.bs(s), b, j) == Me.Read(m, b, j) : Maybe<&2, U32>}, {Wr.Size(Cd.St.bs(s), b) == Wr.Size(m, b) : Maybe<&2, U32>}, Sp.code(c, n, 0, 0, vs, m, s, b, j, r, Sq.all(T.Code.touches(c, n, 0, 0, vs, m), zs, ys, w, b, j, i, a, o))),
        run(rest, c, n, vs, m, s, zs, ys, r, i, o, t))

def pass(+ts: T.Touches(), +n: U32, +x: Me.St, +y: Me.St, +zs: Zo.Zones(), +ys: Zo.Zones(), e: L.Pass(n, x, y), +i: Tt.Touches(n, x, zs), +o: Yes(Zo.Zones.are_apart(zs, ys)), +h: Zo.Inside(ts, ys)) -> Sa.Agree(ts, Cd.St.bs(y), Cd.St.bs(x)):
  match e:
    case Tuple{_, r}:
      run(ts, Pa.Pass(), n, Cd.St.vs(x), Cd.St.bs(x), y, zs, ys, r, i, o, h)

def within(j: Nat, +ts: T.Touches(), +n: U32, +x: Me.St, +y: Me.St, +zs: Zo.Zones(), +ys: Zo.Zones(), w: Sl.Within(j, n, x, y, zs), +o: Yes(Zo.Zones.are_apart(zs, ys)), +h: Zo.Inside(ts, ys)) -> Sa.Agree(ts, Cd.St.bs(y), Cd.St.bs(x)):
  match j w:
    case 0n e:
      %e : Sa.Agree(ts, Cd.St.bs(_), Cd.St.bs(x))
      Sq.agree.refl(ts, Cd.St.bs(x))
    case 1n+i Tuple{+z, Tuple{Tuple{+t, +p}, more}}:
      Sq.agree.trans(ts, Cd.St.bs(y), Cd.St.bs(z), Cd.St.bs(x), within(i, ts, n, z, y, zs, ys, more, o, h), pass(ts, n, x, z, zs, ys, p, t, o, h))

def save(+ts: T.Touches(), +n: U32, +p: Me.St, +z: Me.St, +zs: Zo.Zones(), +ys: Zo.Zones(), s: Save(n, p, z, zs), +o: Yes(Zo.Zones.are_apart(zs, ys)), +h: Zo.Inside(ts, ys)) -> Sa.Agree(ts, Cd.St.bs(z), Cd.St.bs(p)):
  match s:
    case Inl{Tuple{+e, +i}}:
      run(ts, G.Group.slice(L.Save.code()), n, Cd.St.vs(p), Cd.St.bs(p), z, zs, ys, e, i, o, h)
    case Inr{Tuple{+e, +i}}:
      run(ts, G.Group.slice(L.Left.code()), n, Cd.St.vs(p), Cd.St.bs(p), z, zs, ys, e, i, o, h)

# The chain keeps the turn and the bound
# --------------------------------------

def Held(+h0: L.Here, +h: L.Here) -> Data:
  Gc.And({L.Here.t(h) == L.Here.t(h0) : N.Turn}, {L.Here.most(h) == L.Here.most(h0) : Nat})

def held(k: Nat, +h0: L.Here, +c0: Cells(), +h: L.Here, +w: Cells(), c: Ch.Chain(k, h0, c0, h, w)) -> Held(h0, h):
  match k c:
    case 0n Tuple{+e, _}:
      %Equal.sym(L.Here, h, h0, e) : Held(h0, _)
      ({==}, {==})
    case 1n+p Tuple{+g, Tuple{+v, Tuple{+b, Tuple{+i, Tuple{+n, Tuple{Tuple{Tuple{+e, _}, _}, c}}}}}}:
      %Equal.sym(L.Here, h, Ch.After(g, b, i, n), e) : Held(h0, _)
      held(p, h0, c0, g, v, c)

def bounds.by(+h0: L.Here, +h: L.Here, k: Held(h0, h), b: L.Bounds(h0)) -> L.Bounds(h):
  match k b:
    case Tuple{_, +e} Tuple{+t, Tuple{+g, +m}}:
      (t, (g, Equal.trans(Nat, L.Here.most(h), L.Here.most(h0), Tn.Most(t), e, m)))

def bounds(-Of: So.Rel(), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), k: Ag.Knows(Of, h0, c0, ds, h, w)) -> L.Bounds(h):
  match k:
    case Tuple{Tuple{Tuple{_, Tuple{Tuple{_, b}, _}}, c}, _}:
      bounds.by(h0, h, held(L.Here.l(h), h0, c0, h, w, c), b)

def Form(+h: L.Here, +ds: D.Deals()) -> Data:
  Hp.Ex(Nat, code => Hp.Ex(Nat, arr => Hp.Ex(Dd.Places(), xs => De.Shaped(L.Here.t(h), code, arr, xs, ds))))

def form.by(-R: De.Rel(), +t: N.Turn, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +ds: D.Deals(), +h: L.Here, +e: {L.Here.t(h) == t : N.Turn}, o: De.Of(R)(t)(w0)(a)(bs)(ds)) -> Form(h, ds):
  match o:
    case Tuple{+xs, Tuple{+s, _}}:
      (De.Code(bs), (De.Arrays(bs), (xs, (%Equal.sym(N.Turn, L.Here.t(h), t, e) : De.Shaped(_, De.Code(bs), De.Arrays(bs), xs, ds); s))))

def form(-R: De.Rel(), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), k: Ag.Knows(De.Of(R), h0, c0, ds, h, w)) -> Form(h, ds):
  match k:
    case Tuple{Tuple{Tuple{Tuple{_, s}, _}, +c}, _}:
      form.by(R, L.Here.t(h0), L.Here.w0(h0), L.Here.a(h0), L.Here.bs(h0), ds, h, K.p2.fst({L.Here.t(h) == L.Here.t(h0) : N.Turn}, {L.Here.most(h) == L.Here.most(h0) : Nat}, held(L.Here.l(h), h0, c0, h, w, c)),
        De.of.start(L.Here.t(h0), L.Here.d(h0), L.Here.w0(h0), L.Here.a(h0), L.Here.bs(h0), ds, De.Of(R), s))

def fine(-Of: So.Rel(), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), k: Ag.Knows(Of, h0, c0, ds, h, w)) -> Yes(D.Deals.fine(ds)):
  match k:
    case Tuple{Tuple{r, _}, _}:
      Ag.fine.of(Of, h0, c0, ds, r)

def wide(-Of: So.Rel(), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), k: Ag.Knows(Of, h0, c0, ds, h, w)) -> Gc.And(I.Wide(h), Gc.Le(M.Turn.w(L.Here.t(h)), 64n)):
  match k:
    case Tuple{_, Tuple{Tuple{_, Tuple{f, _}}, hl}}:
      (hl, Nd.low(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), L.Here.bs(h), f))

# The lane
# --------

def null(+h: L.Here, +v: Cells(), +b: S.All, +i: N.Far, +zb: Mm.Buffers, +n: Mm.Buffers, +ds: D.Deals(), +j: Nat, +ts: T.Touches(), +lt: Yes(Nat.is_lt(L.Here.l(h), j)), +fi: Yes(D.Deals.fine(ds)), wi: Gc.And(I.Wide(h), Gc.Le(M.Turn.w(L.Here.t(h)), 64n)), +z: Zo.Inside(ts, D.Zones(j, ds)), f: Form(h, ds),
  e: La.Null(v, L.Here.t(h), L.Here.l(h), L.Here.w0(h), i, b, zb, n)) -> Sa.Agree(ts, n, zb):
  match wi f:
    case Tuple{+hl, +hw} Tuple{+code, Tuple{+arr, Tuple{+xs, +sh}}}:
      Nd.null(v, L.Here.t(h), L.Here.l(h), L.Here.w0(h), i, b, zb, n, code, arr, xs, ds, j, ts, hl, hw, lt, sh, fi, z, e)

def started(+ts: T.Touches(), +h: L.Here, +x: Me.St, +k: Nat, +y: Me.St, +zs: Zo.Zones(), +ys: Zo.Zones(), +e: {Me.Code.run(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)) == Some{x} : Mst()}, +o: Yes(Zo.Zones.are_apart(zs, ys)), +z: Zo.Inside(ts, ys),
  t: Gc.And(Zo.Inside(T.Code.touches(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)), zs), Sl.Within(k, L.Here.n(h), x, y, zs))) -> Sa.Agree(ts, Cd.St.bs(y), L.Here.bs(h)):
  match t:
    case Tuple{+i, w}:
      Sq.agree.trans(ts, Cd.St.bs(y), Cd.St.bs(x), L.Here.bs(h), within(k, ts, L.Here.n(h), x, y, zs, ys, w, o, z), run(ts, Pa.Start(), L.Here.n(h), M.Vars(L.Here.d(h)), L.Here.bs(h), x, zs, ys, e, i, o, z))

# what the lane touches up to where it decides
def Begun(+h: L.Here, +zs: Zo.Zones(), +y: Me.St) -> Data:
  Hp.Ex(Me.St, x => Hp.Ex(Nat, k => Gc.And({Me.Code.run(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)) == Some{x} : Mst()}, Gc.And(Zo.Inside(T.Code.touches(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)), zs), Sl.Within(k, L.Here.n(h), x, y, zs)))))

def begun(-Of: So.Rel(), start: Mi.Start.touch(Of), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +zs: Zo.Zones(), +y: Me.St, +u: Me.St, +c: Cells(), +pl: Mi.Place(Of, h0, c0, ds, h, w, zs), g: Ch.Began(h, w, y, u, c)) -> Begun(h, zs, y):
  match g:
    case Tuple{Tuple{+x, Tuple{+e, Tuple{+k, +ps}}}, Tuple{+de, +mo}}:
      (x, (k, (e, start(h0)(c0)(ds)(h)(w)(zs)(x)(k)(y)(u)(c)(pl)(e)(ps)(de)(mo))))

def begins(+h: L.Here, +ts: T.Touches(), +zs: Zo.Zones(), +ys: Zo.Zones(), +y: Me.St, +o: Yes(Zo.Zones.are_apart(zs, ys)), +z: Zo.Inside(ts, ys), g: Begun(h, zs, y)) -> Sa.Agree(ts, Cd.St.bs(y), L.Here.bs(h)):
  match g:
    case Tuple{+x, Tuple{+k, Tuple{+e, t}}}:
      started(ts, h, x, k, y, zs, ys, e, o, z, t)

# the word of the first lane, up to where it decides and to what it saves there
def same.kept(-Of: So.Rel(), same: Mi.Same.law(Of), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +zs: Zo.Zones(), +pl: Mi.Place(Of, h0, c0, ds, h, w, zs), +y: Me.St, +u: Me.St, +sv: Mi.Saves(h, y, u), g: Begun(h, zs, y)) -> Mi.Same(h, Cd.St.bs(u)):
  match g:
    case Tuple{+x, Tuple{+k, Tuple{+e, Tuple{+t1, +t2}}}}:
      same(h0)(c0)(ds)(h)(w)(zs)(pl)(3n)(L.Here.bs(h))(Cd.St.bs(u))((Cd.St.bs(x), (Inl{(x, ((e, t1), ({==}, {==})))}, (Cd.St.bs(y), (Inr{Inl{(k, (x, (y, (t2, ({==}, {==})))))}}, (Cd.St.bs(u), (Inr{Inr{(y, (u, (sv, Inl{({==}, {==})})))}}, {==})))))))

# and through its pass
def same.end(-Of: So.Rel(), same: Mi.Same.law(Of), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +zs: Zo.Zones(), +pl: Mi.Place(Of, h0, c0, ds, h, w, zs), +y: Me.St, +p: Me.St, +z: Me.St, +ps: L.Pass(L.Here.n(h), y, p), +tt: Tt.Touches(L.Here.n(h), y, zs), +sv: Mi.Saves(h, p, z), g: Begun(h, zs, y)) -> Mi.Same(h, Cd.St.bs(z)):
  match g:
    case Tuple{+x, Tuple{+k, Tuple{+e, Tuple{+t1, +t2}}}}:
      same(h0)(c0)(ds)(h)(w)(zs)(pl)(4n)(L.Here.bs(h))(Cd.St.bs(z))((Cd.St.bs(x), (Inl{(x, ((e, t1), ({==}, {==})))}, (Cd.St.bs(y), (Inr{Inl{(k, (x, (y, (t2, ({==}, {==})))))}}, (Cd.St.bs(p), (Inr{Inl{(1n, (y, (p, ((p, ((tt, ps), {==})), ({==}, {==})))))}}, (Cd.St.bs(z), (Inr{Inr{(p, (z, (sv, Inl{({==}, {==})})))}}, {==})))))))))

def did.with(-Of: So.Rel(), sames: Mi.Same.law(Of) & Mi.Same.law(Of), land: Land.touch(Of), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +v: Cells(), +b: S.All, +i: N.Far, +n: Mm.Buffers, +ts: T.Touches(), +j: Nat, +zs: Zo.Zones(), +ez: {zs == D.Zones(L.Here.l(h), ds) : Zo.Zones()},
  +pl: Mi.Place(Of, h0, c0, ds, h, w, zs), +fi: Yes(D.Deals.fine(ds)), +wi: Gc.And(I.Wide(h), Gc.Le(M.Turn.w(L.Here.t(h)), 64n)), +fo: Form(h, ds), +lt: Yes(Nat.is_lt(L.Here.l(h), j)), +o: Yes(Zo.Zones.are_apart(zs, D.Zones(j, ds))), +z: Zo.Inside(ts, D.Zones(j, ds)),
  +y: Me.St, +u: Me.St, +c: Cells(), +g: Ch.Began(h, w, y, u, c), +p: Me.St, +x: Me.St, +ps: L.Pass(L.Here.n(h), y, p), +en: Wy.Ends(h, u, c, p, x, b, i), +la: Wy.Lands(h, p, x, b, i), +nu: La.Null(v, L.Here.t(h), L.Here.l(h), L.Here.w0(h), i, b, Cd.St.bs(x), n), +bg: Begun(h, zs, y), +tt: Tt.Touches(L.Here.n(h), y, zs)) -> Sa.Agree(ts, n, L.Here.bs(h)):
  match sames:
    case Tuple{s1, s2}:
      +ys = {D.Zones(j, ds) : Zo.Zones()}
      Sq.agree.trans(ts, n, Cd.St.bs(x), L.Here.bs(h), null(h, v, b, i, Cd.St.bs(x), n, ds, j, ts, lt, fi, wi, z, fo, nu),
        Sq.agree.trans(ts, Cd.St.bs(x), Cd.St.bs(p), L.Here.bs(h), save(ts, L.Here.n(h), p, x, zs, ys, land(h0)(c0)(ds)(h)(w)(zs)(y)(u)(c)(p)(x)(b)(i)(pl)(g)(ps)(en)(same.kept(Of, s1, h0, c0, ds, h, w, zs, pl, y, u, Ws.saves.kept(h, y, u, c, Ws.decides.of(h, w, y, u, c, g)), bg))(same.end(Of, s2, h0, c0, ds, h, w, zs, pl, y, p, x, ps, tt, Ws.saves.lands(h, p, x, b, i, la), bg)), o, z),
          Sq.agree.trans(ts, Cd.St.bs(p), Cd.St.bs(y), L.Here.bs(h), pass(ts, L.Here.n(h), y, p, zs, ys, ps, tt, o, z), begins(h, ts, zs, ys, y, o, z, bg))))

def did(-Of: So.Rel(), start: Mi.Start.touch(Of), decide: @+q: L.Way -> Mi.Decide.touch(Of, q), land: Land.touch(Of), sames: Mi.Same.law(Of) & Mi.Same.law(Of), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +v: Cells(), +b: S.All, +i: N.Far, +n: Mm.Buffers, +ts: T.Touches(), +j: Nat,
  +pl: Mi.Place(Of, h0, c0, ds, h, w, D.Zones(L.Here.l(h), ds)), +fi: Yes(D.Deals.fine(ds)), +wi: Gc.And(I.Wide(h), Gc.Le(M.Turn.w(L.Here.t(h)), 64n)), +fo: Form(h, ds), +lt: Yes(Nat.is_lt(L.Here.l(h), j)), +o: Yes(Zo.Zones.are_apart(D.Zones(L.Here.l(h), ds), D.Zones(j, ds))), +z: Zo.Inside(ts, D.Zones(j, ds)), d: Ch.Did(h, w, v, b, i, n)) ->
  Sa.Agree(ts, n, L.Here.bs(h)):
  match d:
    case Tuple{+y, Tuple{+u, Tuple{+c, Tuple{+g, Tuple{+p, Tuple{+x, Tuple{Tuple{+ps, +ki}, Tuple{Tuple{+mo, +ta}, Tuple{+la, +nu}}}}}}}}}:
      +zs = {D.Zones(L.Here.l(h), ds) : Zo.Zones()}
      +en = {(v, ((ki, mo), (ta, la))) : Wy.Ends(h, u, c, p, x, b, i)}
      did.with(Of, sames, land, h0, c0, ds, h, w, v, b, i, n, ts, j, zs, {==}, pl, fi, wi, fo, lt, o, z, y, u, c, g, p, x, ps, en, la, nu, begun(Of, start, h0, c0, ds, h, w, zs, y, u, c, pl, g), decide(L.Way.of(h, y))(h0)(c0)(ds)(h)(w)(zs)(y)(u)(c)(p)(x)(b)(i)(pl)(g)({==})(ps)(en))

# LEMMA
def kept(-R: De.Rel(), start: Mi.Start.touch(De.Of(R)), decide: @+q: L.Way -> Mi.Decide.touch(De.Of(R), q), land: Land.touch(De.Of(R)), sames: Mi.Same.law(De.Of(R)) & Mi.Same.law(De.Of(R))) -> Ag.Kept.law(De.Of(R)):
  +h0 => +c0 => +ds => +h => +w => +v => +b => +i => +n => +ts => +j => +k => d => +lt => +z =>
    +fi = {fine(De.Of(R), h0, c0, ds, h, w, k) : Yes(D.Deals.fine(ds))}
    did(De.Of(R), start, decide, land, sames, h0, c0, ds, h, w, v, b, i, n, ts, j, ({==}, (k, bounds(De.Of(R), h0, c0, ds, h, w, k))), fi, wide(De.Of(R), h0, c0, ds, h, w, k), form(R, h0, c0, ds, h, w, k), lt, D.two(ds, L.Here.l(h), j, Sq.not.same(L.Here.l(h), j, lt), fi), z, d)
