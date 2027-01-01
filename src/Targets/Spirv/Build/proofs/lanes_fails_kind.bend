# Kind.law of a lane that fails
# =============================
#
# Kind.law(fails) of ./lanes_stay_kind.bend: the turn stops the lane, and the cells behind it are said against those before. The way is that of ./lanes_turn_fails.bend and ./lanes_fails_law.bend, with the state of the lane by its parts.
#
#   Gives.law   MINE: LEMMA gives of ./lanes_quits_law.bend, with the cells before and behind named. The cells behind are one step of the cells before (Cells.step of ./lanes_rest.bend), the record of the offer and the one of the task are the places that go
#   Lent.law    of the session INSIDE: Lent.law of ./lanes_place_lent.bend, where the state of the lane is given by its parts

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Nop
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl0
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/fail_stops.bend as Fs
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_fail_writes.bend as Fw
import ./lanes_fail_lent.bend as Fl
import ./lanes_fails_law.bend as Fa
import ./lanes_inside_law.bend as I
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_place_lane.bend as Pl
import ./lanes_place_law.bend as Pw
import ./lanes_quits_done.bend as Qd
import ./lanes_quits_law.bend as Ql
import ./lanes_quits_pair.bend as Qpr
import ./lanes_quits_wide.bend as Wi
import ./lanes_settles_law.bend as Sl
import ./lanes_state.bend as S
import ./lanes_stay_kind.bend as Skd
import ./lanes_steps.bend as T
import ./lanes_turn_fails.bend as Tf

def Vs() -> Data:
  List<&2, U32>

# The state behind the turn
# -------------------------

def Stands(+h: L.Here, +w: Skd.Cells(), +u: Me.St, +y: Me.St, +z: Me.St, +b: S.All, +i: N.Far) -> Data:
  Gc.And(Hp.Ex(Skd.Cells(), v => Gc.And(Skd.With(v, h, i, b, C.St.bs(z)), Skd.Turned(w, v, h, C.St.bs(u)))), I.New(True{}, h, y, z, b, i))

def Ended(+h: L.Here, +w: Skd.Cells(), +u: Me.St, +y: Me.St) -> Type:
  Sigma<&2, &1, Me.St, z => Sigma<&2, &1, S.All, b => Sigma<&2, &1, N.Far, i => N.Means(L.Here.t(h), b) & Stands(h, w, u, y, z, b, i)>>>

# the state before the turn, by its parts
def Old(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +w: Skd.Cells()) -> Data:
  Gc.And(I.Works(h, x), Gc.And(I.Saves(h, x, u), Gc.And(I.Old(h, a, i, C.St.bs(u)), Skd.With(w, h, i, a, C.St.bs(u)))))

# LAW, open, MINE
def Gives.law() -> Type:
  @+ps: Wi.Ps() -> @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+w: Skd.Cells() -> N.Means(L.Here.t(h), a) -> I.Wide(h) -> Old(h, x, u, a, i, w) -> @+y: Me.St -> Fa.Fails(h, x, y) ->
    Qd.Turned(ps, C.St.vs(x), C.St.bs(x), C.St.vs(y), C.St.bs(y)) -> Qpr.Pr(L.Here.l(h), ps, L.Here.two(h), C.St.bs(x)) -> Fa.Lent(C.St.vs(x)) -> Ended(h, w, u, y)

# the parts of the state that are no data
def Ri(+h: L.Here, +a: S.All) -> Type:
  M.Right(L.Here.t(h)) & N.Means(L.Here.t(h), a)

# LAW, open, of INSIDE
def Lent.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+w: Skd.Cells() -> Ri(h, a) -> I.Wide(h) -> Old(h, x, u, a, i, w) -> @+m: Me.St -> Fa.Headed(h, x, m) -> Fa.Lent(C.St.vs(m)) -> @+j: U32 -> L.Var(x, G.Join(), j) -> {U32.is_eq(j, 0) == False{} : Bool} ->
    S.Vars.has(C.St.vs(m), Ma.Code(), Fw.Goto()) -> @+z: U32 -> S.Vars.has(C.St.vs(m), Ma.XHi(), z) -> {U32.is_eq(z, 1920) == False{} : Bool} -> Pw.Past(C.St.vs(m)) & Ri(h, a)

# Where the lane stands behind the head
# -------------------------------------

def Out(+h: L.Here, +a: S.All, +xs: Vs()) -> Type:
  Gc.Alt(Fa.Collected(xs), Fa.Placed(xs)) & Ri(h, a)

def joins.past(+h: L.Here, +a: S.All, +xs: Vs(), +x: U32, +k: U32, +hc: S.Vars.has(xs, Ma.Code(), Fw.Goto()), +ax: S.Vars.has(xs, Ma.XL(), x), +ak: S.Vars.has(xs, G.KL(), k), +fi: Fw.Grd.now(Fw.Grd.first{}, xs), +mo: Fw.Grd.now(Fw.Grd.mode{}, xs), +ld: Pl.Lends(xs),
  r: Pw.Past(xs) & Ri(h, a)) -> Out(h, a, xs):
  match r:
    case (+p, rest):
      (Inr{(Inr{(fi, Inr{Inl{(Inr{Pw.under(xs, x, k, hc, ax, ak, p)}, mo)}})}, Pw.lent.or(xs, ld))}, rest)

def joins(past: Lent.law(), +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +uu: Me.St, +a: S.All, +i: N.Far, +w: Skd.Cells(), ri: Ri(h, a), +le: I.Wide(h), +wk: Old(h, Me.St{vs, bs}, uu, a, i, w), +xs: Vs(), +u: Mm.Buffers, +e: Pw.Run(L.Here.n(h), vs, bs, xs, u), +j: U32, +hj: S.Vars.has(vs, G.Join(), j), +nj: {U32.is_eq(j, 0) == False{} : Bool},
  +hc: S.Vars.has(xs, Ma.Code(), Fw.Goto()), +z: U32, +hz: S.Vars.has(xs, Ma.XHi(), z), +nz: {U32.is_eq(z, 1920) == False{} : Bool}, +fi: Fw.Grd.now(Fw.Grd.first{}, xs), hx: Hp.Ex(U32, x => S.Vars.has(xs, Ma.XL(), x)), hk: Hp.Ex(U32, x => S.Vars.has(xs, G.KL(), x)), +ld: Pl.Lends(xs), l2: Pl.Lends(xs)) -> Out(h, a, xs):
  match hx hk l2:
    case _ _ Inl{+f}:
      (Inr{(Inr{(fi, Inr{Inr{f}})}, Pw.lent.or(xs, ld))}, ri)
    case Tuple{+x, +ax} Tuple{+k, +ak} Inr{Tuple{+mo, +lt}}:
      joins.past(h, a, xs, x, k, hc, ax, ak, fi, mo, ld, past(h)(Me.St{vs, bs})(uu)(a)(i)(w)(ri)(le)(wk)(Me.St{xs, u})(e)(lt)(j)(hj)(nj)(hc)(z)(hz)(nz))

def join.if(q: Bool, past: Lent.law(), +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +uu: Me.St, +a: S.All, +i: N.Far, +w: Skd.Cells(), ri: Ri(h, a), +le: I.Wide(h), +wk: Old(h, Me.St{vs, bs}, uu, a, i, w), +xs: Vs(), +u: Mm.Buffers, +e: Pw.Run(L.Here.n(h), vs, bs, xs, u), +rm: Le.Room(xs), +j: U32, +hj: S.Vars.has(vs, G.Join(), j), +ej: {U32.is_eq(j, 0) == q : Bool},
  +hc: S.Vars.has(xs, Ma.Code(), Fw.Goto()), +z: U32, +hz: S.Vars.has(xs, Ma.XHi(), z), +nz: {U32.is_eq(z, 1920) == False{} : Bool}, +fi: Fw.Grd.now(Fw.Grd.first{}, xs), +ld: Pl.Lends(xs)) -> Out(h, a, xs):
  match q ej:
    case True{} +e1:
      (Inr{(Inr{(fi, Inl{Pw.over(G.Join(), 0, L.Here.n(h), vs, bs, xs, u, {==}, e, (%Nop.eq.of(j, 0, e1) : S.Vars.has(vs, G.Join(), _); hj))})}, Pw.lent.or(xs, ld))}, ri)
    case False{} +e1:
      joins(past, h, vs, bs, uu, a, i, w, ri, le, wk, xs, u, e, j, hj, e1, hc, z, hz, nz, fi, Pw.val(xs, Ma.XL(), rm, {==}), Pw.val(xs, G.KL(), rm, {==}), ld, ld)

def first.if(q: Bool, past: Lent.law(), +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +uu: Me.St, +a: S.All, +i: N.Far, +w: Skd.Cells(), ri: Ri(h, a), +le: I.Wide(h), +wk: Old(h, Me.St{vs, bs}, uu, a, i, w), +xs: Vs(), +u: Mm.Buffers, +e: Pw.Run(L.Here.n(h), vs, bs, xs, u), +rm: Le.Room(xs), hj: Hp.Ex(U32, j => S.Vars.has(vs, G.Join(), j)),
  +hc: S.Vars.has(xs, Ma.Code(), Fw.Goto()), +z: U32, +hz: S.Vars.has(xs, Ma.XHi(), z), +ez: {U32.is_eq(z, 1920) == q : Bool}, +ld: Pl.Lends(xs)) -> Out(h, a, xs):
  match q ez hj:
    case True{} +e1 _:
      (Inl{(Fw.Goto(), (z, (hc, (hz, e1))))}, ri)
    case False{} +e1 Tuple{+j, +aj}:
      join.if(U32.is_eq(j, 0), past, h, vs, bs, uu, a, i, w, ri, le, wk, xs, u, e, rm, j, aj, {==}, hc, z, hz, e1, (Fw.Goto(), (z, (hc, (hz, Pw.and.false(U32.is_eq(Fw.Goto(), Fw.Goto()), U32.is_eq(z, 1920), e1))))), ld)

def goto.if(q: Bool, past: Lent.law(), +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +uu: Me.St, +a: S.All, +i: N.Far, +w: Skd.Cells(), ri: Ri(h, a), +le: I.Wide(h), +wk: Old(h, Me.St{vs, bs}, uu, a, i, w), +xs: Vs(), +u: Mm.Buffers, +e: Pw.Run(L.Here.n(h), vs, bs, xs, u), +rm: Le.Room(xs), hj: Hp.Ex(U32, j => S.Vars.has(vs, G.Join(), j)),
  +c: U32, +hc: S.Vars.has(xs, Ma.Code(), c), +ec: {U32.is_eq(c, Fw.Goto()) == q : Bool}, hz: Hp.Ex(U32, z => S.Vars.has(xs, Ma.XHi(), z)), +ld: Pl.Lends(xs)) -> Out(h, a, xs):
  match q ec hz:
    case True{} +e1 Tuple{+z, +az}:
      first.if(U32.is_eq(z, 1920), past, h, vs, bs, uu, a, i, w, ri, le, wk, xs, u, e, rm, hj, (%Nop.eq.of(c, Fw.Goto(), e1) : S.Vars.has(xs, Ma.Code(), _); hc), z, az, {==}, ld)
    case False{} +e1 _:
      (Inr{(Inl{(c, (hc, e1))}, Pw.lent.or(xs, ld))}, ri)

def code(past: Lent.law(), +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +uu: Me.St, +a: S.All, +i: N.Far, +w: Skd.Cells(), ri: Ri(h, a), +le: I.Wide(h), +wk: Old(h, Me.St{vs, bs}, uu, a, i, w), +xs: Vs(), +u: Mm.Buffers, +e: Pw.Run(L.Here.n(h), vs, bs, xs, u), +r0: Le.Room(vs), +rm: Le.Room(xs), +ld: Pl.Lends(vs), hc: Hp.Ex(U32, c => S.Vars.has(xs, Ma.Code(), c))) -> Out(h, a, xs):
  match hc:
    case Tuple{+c, +ac}:
      goto.if(U32.is_eq(c, Fw.Goto()), past, h, vs, bs, uu, a, i, w, ri, le, wk, xs, u, e, rm, Pw.val(vs, G.Join(), r0, {==}), c, ac, {==}, Pw.val(xs, Ma.XHi(), rm, {==}), Pw.lends(L.Here.n(h), vs, bs, xs, u, e, ld))

# what the lane lends
def lends(h: L.Here, x: Me.St, u: Me.St, +a: S.All, +i: N.Far, +w: Skd.Cells(), +le: I.Wide(h), +o: Old(h, x, u, a, i, w)) -> Pl.Lends(C.St.vs(x)):
  match h x u le o:
    case L.Here{N.Turn{+g, +q, +s, +r, +e, +wd}, +d, +l, +w0, +most, +a0, +j, +b0} Me.St{+vs, +bs} Me.St{+yv, +yb} +le0 Tuple{+ws, Tuple{+sv, Tuple{Tuple{+op, Tuple{+ft, _}}, _}}}:
      Pl.facts(i, g, q, s, r, e, wd, d, l, w0, most, a0, j, b0, a, vs, bs, yv, yb, le0, ft, sv, op, Pl.told(L.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a0, j, b0}, Me.St{vs, bs}, ws))

def long(+h: L.Here, +x: Me.St, w: I.Works(h, x)) -> {List.length(&2, U32, C.St.vs(x)) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}:
  match w:
    case Tuple{_, Tuple{_, Tuple{Tuple{+kn, _}, _}}}:
      Tf.room.known(h, x, kn)

def place(past: Lent.law(), +h: L.Here, x: Me.St, +uu: Me.St, +a: S.All, +i: N.Far, +w: Skd.Cells(), ri: Ri(h, a), +le: I.Wide(h), +wk: Old(h, x, uu, a, i, w), +ln: {List.length(&2, U32, C.St.vs(x)) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, m: Me.St, +e: Fa.Headed(h, x, m)) -> Out(h, a, C.St.vs(m)):
  match x wk ln m e:
    case Me.St{+vs, +bs} +wk1 +ln1 Me.St{+xs, +u} +e0:
      +rm = {Tf.room.after(Fw.Head(), L.Here.n(h), vs, bs, xs, u, e0, ln1) : Le.Room(xs)}
      code(past, h, vs, bs, uu, a, i, w, ri, le, wk1, xs, u, e0, T.room(vs, ln1), rm, lends(h, Me.St{vs, bs}, uu, a, i, w, le, wk1), Pw.val(xs, Ma.Code(), rm, {==}))

# The instruction behind a collection
# -----------------------------------

def collected.got(gives: Gives.law(), +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +a: S.All, +i: N.Far, +w: Skd.Cells(), me: N.Means(L.Here.t(h), a), +le: I.Wide(h), +o: Old(h, Me.St{vs, bs}, u, a, i, w), +ys: Vs(), +ds: Mm.Buffers, +f: Fa.Fails(h, Me.St{vs, bs}, Me.St{ys, ds}), g: Sl.Got(L.Here.l(h), L.Here.two(h), vs, bs, ys, ds)) -> Ended(h, w, u, Me.St{ys, ds}):
  match g:
    case Tuple{+ps, Tuple{+t, Tuple{+p, +lt}}}:
      gives(ps)(h)(Me.St{vs, bs})(u)(a)(i)(w)(me)(le)(o)(Me.St{ys, ds})(f)(t)(p)(lt)

def collected(gives: Gives.law(), h: L.Here, x: Me.St, uu: Me.St, +a: S.All, +i: N.Far, +w: Skd.Cells(), me: N.Means(L.Here.t(h), a), +le: I.Wide(h), +o: Old(h, x, uu, a, i, w), y: Me.St, +f: Fa.Fails(h, x, y), m: Me.St, +e: Fa.Headed(h, x, m), +c: Fa.Collected(C.St.vs(m))) -> Ended(h, w, uu, y):
  match h x uu me le o y f m e c:
    case L.Here{N.Turn{+g, +q, +s, +r, +e0, +wd}, +d, +l, +w0, +most, +a0, +j, +b0} Me.St{+vs, +bs} Me.St{+yv, +yb} me +le0 Tuple{Tuple{+st, Tuple{+z1, Tuple{+kn, +z2}}}, Tuple{+sv, Tuple{Tuple{+op, Tuple{+ft, +re}}, +wi}}} Me.St{+ys, +ds} Tuple{+rn, +fa} Me.St{+us, +u} +e1 +c1:
      +h1 = {L.Here{N.Turn{g, q, s, r, e0, wd}, d, l, w0, most, a0, j, b0} : L.Here}
      +ro = {Sl.rest.of(h1, vs, bs, kn) : Gc.And(Ql.Kn(h1, vs, bs), Sl.Rest(vs))}
      collected.got(gives, h1, vs, bs, Me.St{yv, yb}, a, i, w, me, le0, ((st, (z1, (kn, z2))), (sv, ((op, (ft, re)), wi))), ys, ds, (rn, fa),
        Sl.turn(i, g, q, s, r, e0, wd, d, l, w0, a, vs, bs, yv, yb, us, u, ys, ds, le0, ft, sv, Sl.kept.of(h1, vs, bs, K.p2.fst(Ql.Kn(h1, vs, bs), Sl.Rest(vs), ro)), op, K.p2.snd(Ql.Kn(h1, vs, bs), Sl.Rest(vs), ro), fa,
          (e1, (c1, Sl.run.of(Gr.U(l), vs, bs, Me.St{us, u}, Me.St{ys, ds}, st, rn, e1)))))

# Every other instruction
# -----------------------

def placed(gives: Gives.law(), +h: L.Here, x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +w: Skd.Cells(), me: N.Means(L.Here.t(h), a), +le: I.Wide(h), +o: Old(h, x, u, a, i, w), y: Me.St, +f: Fa.Fails(h, x, y), +r: Le.Room(C.St.vs(x)), +wr: Fa.Wrote(x, y), +lt: Fa.Lent(C.St.vs(x))) -> Ended(h, w, u, y):
  match x o y f r wr lt:
    case Me.St{+vs, +bs} +o1 Me.St{+ys, +ds} +f1 +r1 +wr1 +lt1:
      gives(Nil{})(h)(Me.St{vs, bs})(u)(a)(i)(w)(me)(le)(o1)(Me.St{ys, ds})(f1)(Ql.turned.of(vs, bs, ys, ds, r1, wr1))(Inl{{==}})(lt1)

# The state behind the turn, from where the lane stands
# -----------------------------------------------------

def by.place(gives: Gives.law(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +w: Skd.Cells(), +le: I.Wide(h), +o: Old(h, x, u, a, i, w), +y: Me.St, +f: Fa.Fails(h, x, y), +m: Me.St, +r: Le.Room(C.St.vs(x)), +ws: Fw.Rests(C.St.vs(x)), +e: Fa.Headed(h, x, m), +s: {Me.Code.run(G.Group.slice(Gt.Group.sw()), L.Here.n(h), 0, 0, C.St.vs(m), C.St.bs(m)) == Some{y} : Fa.End()},
  p: Out(h, a, C.St.vs(m))) -> Ended(h, w, u, y):
  match f p:
    case +f1 Tuple{Inl{+c}, Tuple{_, me}}:
      collected(gives, h, x, u, a, i, w, me, le, o, y, f1, m, e, c)
    case Tuple{+q, +n} Tuple{Inr{Tuple{+c, q2}}, Tuple{_, me}}:
      placed(gives, h, x, u, a, i, w, me, le, o, y, (q, n), r, Fa.wrote(h, x, y, m, r, ws, e, c, s, n), Fa.lent(h, x, y, m, r, ws, e, c, q2, s, n))

def by.parts(past: Lent.law(), gives: Gives.law(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +w: Skd.Cells(), ri: Ri(h, a), +le: I.Wide(h), +o: Old(h, x, u, a, i, w), +y: Me.St, +f: Fa.Fails(h, x, y), +ln: {List.length(&2, U32, C.St.vs(x)) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +r: Le.Room(C.St.vs(x)), +ws: Fw.Rests(C.St.vs(x)),
  p: Fw.Parts(Fw.Head(), G.Group.slice(Gt.Group.sw()), L.Here.n(h), C.St.vs(x), C.St.bs(x), y)) -> Ended(h, w, u, y):
  match p:
    case Tuple{+m, Tuple{+e, +s}}:
      by.place(gives, h, x, u, a, i, w, le, o, y, f, m, r, ws, e, s, place(past, h, x, u, a, i, w, ri, le, o, ln, m, e))

def after(past: Lent.law(), gives: Gives.law(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +w: Skd.Cells(), ri: Ri(h, a), +le: I.Wide(h), +o: Old(h, x, u, a, i, w), +y: Me.St, +e: {L.Run(Pa.Pass(), L.Here.n(h), x) == Some{y} : Fa.End()}, +fa: Tf.Fails(C.St.vs(y)), wk: I.Works(h, x)) -> Ended(h, w, u, y):
  match wk:
    case Tuple{+st, Tuple{+r1, Tuple{Tuple{+kn, Tuple{+lo, Tuple{+wa, Tuple{+f0, Tuple{+go, Tuple{+ag, +re}}}}}}, +wt}}}:
      +vs = C.St.vs(x)
      +n = L.Here.n(h)
      +ln = {Tf.room.known(h, x, kn) : {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}}
      +r = {T.room(vs, ln) : Le.Room(vs)}
      +run = {Equal.trans(Fa.End(), Me.Code.run(G.Group.slice(G.Group.turn()), n, 0, 0, vs, C.St.bs(x)), Me.Code.run(Pa.Pass(), n, 0, 0, vs, C.St.bs(x)), Some{y}, Equal.sym(Fa.End(), Me.Code.run(Pa.Pass(), n, 0, 0, vs, C.St.bs(x)), Me.Code.run(G.Group.slice(G.Group.turn()), n, 0, 0, vs, C.St.bs(x)), Tf.turn(n, vs, C.St.bs(x), st)), e) : {Me.Code.run(G.Group.slice(G.Group.turn()), n, 0, 0, vs, C.St.bs(x)) == Some{y} : Fa.End()}}
      by.parts(past, gives, h, x, u, a, i, w, ri, le, o, y, (e, fa), ln, r, Fa.rests(vs, r, f0, go, ag),
        Fw.parts(Fw.Head(), G.Group.slice(Gt.Group.sw()), n, vs, C.St.bs(x), y, Fw.line(), (%Fw.split() : {Me.Code.run(_, n, 0, 0, vs, C.St.bs(x)) == Some{y} : Fa.End()}; run)))

# The turn
# --------

def close(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +w: Skd.Cells(), +y: Me.St, +p: L.Turns(1n, L.Here.n(h), x, y), +sp: L.Stopped(L.Here.n(h), y), e: Ended(h, w, u, y)) -> Skd.Goes(h, x, u, a, w):
  match e:
    case Tuple{+z, Tuple{+b, Tuple{+i, Tuple{me, Tuple{Tuple{+v, Tuple{+s, +t}}, +nw}}}}}:
      (0n, (y, (z, (b, (i, (me, (p, (v, ((s, t), Inr{(sp, nw)})))))))))

def ended(past: Lent.law(), gives: Gives.law(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +w: Skd.Cells(), ri: Ri(h, a), +le: I.Wide(h), +o: Old(h, x, u, a, i, w), +ws: Vs(), +bs: Mm.Buffers, +l: {List.length(&2, U32, C.St.vs(x)) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat},
  +st: S.Vars.has(C.St.vs(x), G.Stage(), 0), +r1: S.Vars.has(C.St.vs(x), Ma.Run(), 1), +f0: S.Vars.has(C.St.vs(x), G.Fail(), 0), +e: {L.Run(Pa.Pass(), L.Here.n(h), x) == Some{Me.St{ws, bs}} : Fa.End()}, +fa: Tf.Fails(ws), f2: Tf.Fails(ws), +wk: I.Works(h, x)) -> Skd.Goes(h, x, u, a, w):
  match f2:
    case Tuple{+f, Tuple{+hf, +nz}}:
      +n = L.Here.n(h)
      +vs = C.St.vs(x)
      +m = C.St.bs(x)
      close(h, x, u, a, w, Me.St{ws, bs}, (Me.St{ws, bs}, (((1, (r1, {==})), e), {==})), Fs.stops(n, vs, m, ws, bs, f, T.room(vs, l), f0,
        Equal.trans(Fa.End(), Me.Code.run(G.Group.slice(G.Group.turn()), n, 0, 0, vs, m), Me.Code.run(Pa.Pass(), n, 0, 0, vs, m), Some{Me.St{ws, bs}}, Equal.sym(Fa.End(), Me.Code.run(Pa.Pass(), n, 0, 0, vs, m), Me.Code.run(G.Group.slice(G.Group.turn()), n, 0, 0, vs, m), Tf.turn(n, vs, m, st)), e), hf, nz),
        after(past, gives, h, x, u, a, i, w, ri, le, o, Me.St{ws, bs}, e, fa, wk))

def by.end(r: Fa.End(), past: Lent.law(), gives: Gives.law(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +w: Skd.Cells(), ri: Ri(h, a), +le: I.Wide(h), +o: Old(h, x, u, a, i, w), +l: {List.length(&2, U32, C.St.vs(x)) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat},
  +st: S.Vars.has(C.St.vs(x), G.Stage(), 0), +r1: S.Vars.has(C.St.vs(x), Ma.Run(), 1), +f0: S.Vars.has(C.St.vs(x), G.Fail(), 0), +e: {L.Run(Pa.Pass(), L.Here.n(h), x) == r : Fa.End()}, +q: {L.Is(G.V(G.Fail()), L.Here.n(h), L.From(r, x)) == True{} : Bool}, +wk: I.Works(h, x)) -> Skd.Goes(h, x, u, a, w):
  match r e q:
    case None{} _ +q1:
      Tf.no.fail(Skd.Goes(h, x, u, a, w), C.St.vs(x), f0, Tf.asked(L.Here.n(h), x, T.room(C.St.vs(x), l), q1))
    case Some{Me.St{+ws, +bs}} +e1 +q1:
      +fa = {Tf.asked(L.Here.n(h), Me.St{ws, bs}, Tf.room.after(Pa.Pass(), L.Here.n(h), C.St.vs(x), C.St.bs(x), ws, bs, e1, l), q1) : Tf.Fails(ws)}
      ended(past, gives, h, x, u, a, i, w, ri, le, o, ws, bs, l, st, r1, f0, e1, fa, fa, wk)

def go(past: Lent.law(), gives: Gives.law(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +w: Skd.Cells(), ri: Ri(h, a), +le: I.Wide(h), +e: {L.Deed.of(L.Here.n(h), x) == L.Deed.fails{} : L.Deed}, +o: Old(h, x, u, a, i, w), wk: I.Works(h, x)) -> Skd.Goes(h, x, u, a, w):
  match wk:
    case Tuple{+st, Tuple{+r1, Tuple{Tuple{+kn, Tuple{+lo, Tuple{+wa, Tuple{+f0, +ga}}}}, +wt}}}:
      by.end(L.Run(Pa.Pass(), L.Here.n(h), x), past, gives, h, x, u, a, i, w, ri, le, o, Tf.room.known(h, x, kn), st, r1, f0, {==}, Tf.failed(L.Here.n(h), x, e), (st, (r1, ((kn, (lo, (wa, (f0, ga)))), wt))))

# LAW
def fails(past: Lent.law(), gives: Gives.law()) -> Skd.Kind.law(L.Deed.fails{}):
  +h => +x => +u => +a => +i => +w => ri => me => +le => _ => +e => +wk => +su => +old => +wi => go(past, gives, h, x, u, a, i, w, (ri, me), le, e, (wk, (su, (old, wi))), wk)
