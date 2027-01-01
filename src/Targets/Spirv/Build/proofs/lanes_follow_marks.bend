# The model and the lane make the same turn with the cells
# ========================================================
#
# For Bulk.law of ./lanes_follow_way.bend. At such a turn the rule lets the model touch no word of control that may differ (Touches.may of ../../Machine/proofs/host/mark.bend), so the lane makes the same turn. LEMMA goes: behind it the two are
# as like as before.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_law.bend as Tl
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/code_kept.bend as Ckd
import ../../Machine/proofs/like_flow.bend as Lf
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/like_bulk.bend as Lk
import ../../Machine/proofs/like_turn.bend as Lt
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/mark.bend as Mk
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_like.bend as L
import ./lanes_like_rest.bend as Lr
import ./lanes_inside_phase.bend as Ip
import ./lanes_follow_near.bend as Fn
import ./lanes_follow_blind.bend as Fb
import ./lanes_follow_outer.bend as Fo

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# The words below 16 stay
# -----------------------

def differ(z: Bool, +i: U32, +j: U32, +ez: {U32.is_eq(j, i) == z : Bool}, +l: Yes(U32.is_lt(j, 16)), h: Yes(U32.is_le(16, i))) -> Yes(Bool.not(z)):
  match z:
    case False{}:
      {==}
    case True{}:
      K.ft(Yes(False{}), Equal.trans(Bool, True{}, U32.is_lt(j, 16), False{}, Equal.sym(Bool, U32.is_lt(j, 16), True{}, l), Q.le.not(16, j, (%Equal.sym(U32, j, i, Q.eq.of(j, i, ez)) : Yes(U32.is_le(16, _)); h))))

def apart.if(c: Bool, +b: U32, +i: U32, +j: U32, +ec: {U32.is_eq(0, b) == c : Bool}, +l: Yes(U32.is_lt(j, 16)), h: Yes(Bool.not(U32.is_eq(b, 0)) || Fo.May(i))) -> Yes(Bool.or(Bool.not(c), Bool.not(U32.is_eq(j, i)))):
  match c:
    case False{}:
      {==}
    case True{}:
      differ(U32.is_eq(j, i), i, j, {==}, l, K.and.l(U32.is_le(16, i), Bool.not(My.Among([34, 38, 46, 47, 48, 49], i)), (%Q.eq.sym(0, b, True{}, ec) : Yes(Bool.not(_) || Fo.May(i)); h)))

def touch.spares(t: T.Touch, +j: U32, +l: Yes(U32.is_lt(j, 16)), h: Yes(Mk.Touch.may(t))) -> Yes(Sp.Touch.spares(t, 0, j)):
  match t h:
    case T.Touch{False{}, _, _} _:
      {==}
    case T.Touch{True{}, +b, +i} h0:
      apart.if(U32.is_eq(0, b), b, i, j, {==}, l, h0)

def spares(ts: T.Touches(), +j: U32, +l: Yes(U32.is_lt(j, 16)), +h: Yes(Mk.Touches.may(ts))) -> Yes(Sp.Spares(ts, 0, j)):
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      K.and.i(Sp.Touch.spares(t, 0, j), Sp.Spares(rest, 0, j), touch.spares(t, j, l, K.and.l(Mk.Touch.may(t), Mk.Touches.may(rest), h)), spares(rest, j, l, K.and.r(Mk.Touch.may(t), Mk.Touches.may(rest), h)))

def Touches(+vs: Tr.Vs(), +m: Mm.Buffers) -> T.Touches():
  T.Code.touches(G.Group.turn(), 0, 0, 0, vs, m)

def Runs(+vs: Tr.Vs(), +m: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers) -> Data:
  {R.Run(G.Group.turn(), 0, 0, vs, m) == Some{Me.St{ws, m2}} : R.End()}

def stays(+vs: Tr.Vs(), +m: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +j: U32, +run: Runs(vs, m, ws, m2), +l: Yes(U32.is_lt(j, 16)), +h: Yes(Mk.Touches.may(Touches(vs, m)))) -> {Me.Read(m2, 0, j) == Me.Read(m, 0, j) : Mu()}:
  K.p2.fst({Me.Read(m2, 0, j) == Me.Read(m, 0, j) : Mu()}, {W.Size(m2, 0) == W.Size(m, 0) : Mu()}, Sp.code(G.Group.turn(), 0, 0, 0, vs, m, Me.St{ws, m2}, 0, j, run, spares(Touches(vs, m), j, l, h)))

# What the turn reads is the same
# -------------------------------

def there(x: Mu(), +two: Nat, +a: Bool, +waits: Bool, +m: Mm.Buffers, +y: Mm.Buffers, +i: U32, +ex: {Me.Read(m, 0, i) == x : Mu()}, +e: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, h: Yes(Fo.May(i)), w: L.Words(two, a, waits, m, y)) -> Sa.There(m, y, i):
  match x:
    case None{}:
      Inr{ex}
    case Some{+c}:
      Inl{L.word.is(two, a, waits, m, y, i, w, e, Ip.in.read(m, i, c, ex), Fo.outer(i, a, waits, h))}

def seen.one(z: Bool, +two: Nat, +a: Bool, +waits: Bool, +m: Mm.Buffers, +y: Mm.Buffers, +b: U32, +i: U32, +ez: {U32.is_eq(b, 0) == z : Bool}, +e: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, h: Yes(Bool.not(z) || Fo.May(i)), w: L.Words(two, a, waits, m, y)) -> Sa.Alt(Off(U32.is_eq(b, 0)), Sa.There(m, y, i)):
  match z:
    case False{}:
      Inl{ez}
    case True{}:
      Inr{there(Me.Read(m, 0, i), two, a, waits, m, y, i, {==}, e, h, w)}

def seen(ts: T.Touches(), +two: Nat, +a: Bool, +waits: Bool, +m: Mm.Buffers, +y: Mm.Buffers, +e: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +h: Yes(Mk.Touches.may(ts)), +w: L.Words(two, a, waits, m, y)) -> Sa.Seen(ts, m, y):
  match ts:
    case Nil{}:
      Unit{}
    case Con{T.Touch{False{}, +b, +i}, +rest}:
      (seen.one(U32.is_eq(b, 0), two, a, waits, m, y, b, i, {==}, e, K.and.l(Mk.Touch.may(T.Touch{False{}, b, i}), Mk.Touches.may(rest), h), w), seen(rest, two, a, waits, m, y, e, K.and.r(Mk.Touch.may(T.Touch{False{}, b, i}), Mk.Touches.may(rest), h), w))
    case Con{T.Touch{True{}, +b, +i}, +rest}:
      seen(rest, two, a, waits, m, y, e, K.and.r(Mk.Touch.may(T.Touch{True{}, b, i}), Mk.Touches.may(rest), h), w)

def start(+two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +ts: T.Touches(), +m: Mm.Buffers, +y: Mm.Buffers, b: Fn.Near(two, n, waits, hs, m, y), +h: Yes(Mk.Touches.may(ts))) -> Sa.Same(Sa.Run{m, y, n, ts, hs}, m, y):
  (w, b1) = b
  (mt, b2) = b1
  (ms, mt1) = mt
  (w2, ls) = mt1
  (fx, _) = b2
  (+es, f1) = fx
  (e3, f2) = f1
  (_, f3) = f2
  (_, f4) = f3
  (_, en) = f4
  (Fn.refl(n, m, y), (ms, (w2, (e3, (({==}, ({==}, {==})), (({==}, ({==}, {==})), (ls, (seen(ts, two, False{}, waits, m, y, es, h, w), en))))))))

# Behind the turn
# ---------------

def word.after(+m: Mm.Buffers, +y: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, +i: U32, c: Sa.Ctl(Sa.View{m, y, m2, u}, i), +h: F.Word.same(m, y, i)) -> F.Word.same(m2, u, i):
  match c:
    case Inl{x}:
      Equal.sym(Mu(), Me.Read(m2, 0, i), Me.Read(u, 0, i), x)
    case Inr{Tuple{a, b}}:
      K.trans3(Mu(), Me.Read(u, 0, i), Me.Read(y, 0, i), Me.Read(m, 0, i), Me.Read(m2, 0, i), b, h, Equal.sym(Mu(), Me.Read(m2, 0, i), Me.Read(m, 0, i), a))

def pages(host: Bool, +m: Mm.Buffers, +y: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, v0: S.Control.is(y, 0, 0), a: Sa.Sizes(m, m2), b: Sa.Sizes(y, u), c34: Sa.Ctl(Sa.View{m, y, m2, u}, 34), c38: Sa.Ctl(Sa.View{m, y, m2, u}, 38), h: F.Pages.like(host, m, y)) -> F.Pages.like(host, m2, u):
  match host h:
    case True{} h0:
      Fb.pages.after(m, y, m2, u, v0, a, b, c34, c38, h0)
    case False{} Tuple{x, z}:
      (word.after(m, y, m2, u, 34, c34, x), word.after(m, y, m2, u, 38, c38, z))

def behind(+host: Bool, +two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +ts: T.Touches(), +m: Mm.Buffers, +y: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, +ws: Tr.Vs(), b: Fn.Near(two, n, waits, hs, m, y), pg: F.Pages.like(host, m, y), r: Sa.Same(Sa.Run{m, y, n, ts, hs}, m2, u),
  +b3: {Mm.Buffers.at(m2, 3) == Mm.Buffers.at(m, 3) : Maybe<&2, Mm.Buffer>}, +o1: {Me.Read(m2, 0, 1) == Me.Read(m, 0, 1) : Mu()}, +o0: {Me.Read(m2, 0, 0) == Me.Read(m, 0, 0) : Mu()}, +p0: {Me.Read(u, 0, 0) == Me.Read(y, 0, 0) : Mu()}) -> L.Sim(host, two, n, False{}, hs, m2, u):
  (w, b1) = b
  (_, b2) = b1
  (fx, b4) = b2
  (+z1, +z2) = b4
  (+c, s1) = r
  (ms, s2) = s1
  (w2, s3) = s2
  (e3, s4) = s3
  (+sz, s5) = s4
  (+sy, s6) = s5
  (ls, s7) = s6
  (_, +en) = s7
  +m0 = {Equal.trans(Mu(), Me.Read(m2, 0, 0), Me.Read(m, 0, 0), Some{0}, o0, z1) : S.Control.is(m2, 0, 0)}
  +u0 = {Equal.trans(Mu(), Me.Read(u, 0, 0), Me.Read(y, 0, 0), Some{0}, p0, z2) : S.Control.is(u, 0, 0)}
  +s0 = {K.p2.fst(Sa.Size.is(m, m2, 0), K.P2(Sa.Size.is(m, m2, 1), Sa.Size.is(m, m2, 2)), sz) : Sa.Size.is(m, m2, 0)}
  (Fn.words.of(two, n, waits, m, y, m2, u, ws, (0, m0), Equal.trans(Mu(), Me.Read(m2, 0, 0), Some{0}, Me.Read(u, 0, 0), m0, Equal.sym(Mu(), Me.Read(u, 0, 0), Some{0}, u0)), Inl{(%Equal.sym(Mu(), Me.Read(m2, 0, 0), Some{0}, m0) : Yes(Lt.Nope(_)); {==})}, en, c, w),
    ((pages(host, m, y, m2, u, z2, sz, sy, Fn.ctl.at(n, 34, Sa.View{m, y, m2, u}, en, c), Fn.ctl.at(n, 38, Sa.View{m, y, m2, u}, en, c), pg), Lr.even.no(host, m2, u, Lr.asked.is(u, 0, u0))),
      ((ms, (w2, Fn.lesses(m, y, m2, u, sz, sy, ls))), Fn.fixed.of(two, n, m, y, m2, u, s0, b3, e3, o1, fx))))

def Goes(+host: Bool, +two: Nat, +n: Nat, +hs: L.Hs(), +y: Mm.Buffers, +m: Mm.Buffers, +vs: Tr.Vs(), +ws: Tr.Vs(), +m2: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, u => K.P2(Runs(vs, y, ws, u), K.P2({Touches(vs, y) == Touches(vs, m) : T.Touches()}, L.Sim(host, two, n, False{}, hs, m2, u)))>

def gone(+host: Bool, +two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +m: Mm.Buffers, +y: Mm.Buffers, +vs: Tr.Vs(), +ws: Tr.Vs(), +m2: Mm.Buffers, +b: Fn.Near(two, n, waits, hs, m, y), +pg: F.Pages.like(host, m, y), +h: Yes(Mk.Touches.may(Touches(vs, m))), +run: Runs(vs, m, ws, m2),
  g: Lf.Out(~Sa.Run, ~Unit, ~Lk.Rel, Sa.Run{m, y, n, Touches(vs, m), hs}, Unit{}, Me.Code.run(G.Group.turn(), 0, 0, 0, vs, y), Touches(vs, y), Touches(vs, m), Me.St{ws, m2})) -> Goes(host, two, n, hs, y, m, vs, ws, m2):
  (+u, g0) = g
  (+e, g1) = g0
  (r, +t) = g1
  (u, (e, (t, behind(host, two, n, waits, hs, Touches(vs, m), m, y, m2, u, ws, b, pg, r, Ckd.code(G.Group.turn(), 0, 0, 0, vs, m, 3, Me.St{ws, m2}, {==}, run), stays(vs, m, ws, m2, 1, run, {==}, h), stays(vs, m, ws, m2, 0, run, {==}, h), stays(vs, y, ws, u, 0, e, {==}, (%Equal.sym(T.Touches(), Touches(vs, y), Touches(vs, m), t) : Yes(Mk.Touches.may(_)); h))))))

# LEMMA
def goes(+host: Bool, +two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +m: Mm.Buffers, +y: Mm.Buffers, +vs: Tr.Vs(), +ws: Tr.Vs(), +m2: Mm.Buffers, +b: Fn.Near(two, n, waits, hs, m, y), +pg: F.Pages.like(host, m, y), +h: Yes(Mk.Touches.may(Touches(vs, m))), +run: Runs(vs, m, ws, m2)) -> Goes(host, two, n, hs, y, m, vs, ws, m2):
  gone(host, two, n, waits, hs, m, y, vs, ws, m2, b, pg, h, run, Lk.turn(Sa.Run{m, y, n, Touches(vs, m), hs}, vs, m, y, Me.St{ws, m2}, run, Tl.subs.all(Touches(vs, m)), start(two, n, waits, hs, Touches(vs, m), m, y, b, h)))
