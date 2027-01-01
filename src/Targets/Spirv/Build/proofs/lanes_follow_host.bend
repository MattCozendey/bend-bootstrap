# The turn of the lane beside that of the model, for each host
# ============================================================
#
# For Turn.law of ./lanes_follow_way.bend, from ./lanes_follow_take.bend. LEMMA host: the rule of a turn says yes to the turn of the model, with the number that the lane alone says in the round.
# Then the lane makes the same turn.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/may_pages.bend as Pg
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Su
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_like.bend as L
import ./lanes_like_rest.bend as Lr
import ./lanes_follow_grant.bend as Gt
import ./lanes_follow_near.bend as Fn
import ./lanes_follow_hat.bend as Fh
import ./lanes_follow_blind.bend as Fb
import ./lanes_follow_take.bend as Ft

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def no.and3(a: Bool, b: Bool, c: Bool, h: Yes(Bool.not((a && b) && c)), g: Yes(b)) -> Sa.Alt(Off(a), Off(c)):
  match a b c:
    case False{} _ _:
      Inl{{==}}
    case True{} True{} False{}:
      Inr{{==}}
    case True{} True{} True{}:
      K.ff(Sa.Alt(Off(True{}), Off(True{})), h)
    case True{} False{} _:
      K.ff(Sa.Alt(Off(True{}), Off(c)), g)

def dry.of(+us: Tr.Vs(), +z: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +most: U32, +run: Fb.Turned(us, z, ws, m2), g: Yes(Md.Gives(most)), h: Yes(Su.Turn.dry(us, z, most))) -> Fb.Dry(us, z, ws, m2):
  %run : Sa.Alt(Off(Su.Asks.of(_)), Off(Ls.Touches.pages(F.Turn.touches(us, z))))
  no.and3(Su.Asks(us, z), Md.Gives(most), Ls.Touches.pages(F.Turn.touches(us, z)), h, g)

def or.offs(a: Bool, b: Bool, h: Off(a || b)) -> K.P2(Off(a), Off(b)):
  match a b:
    case False{} False{}:
      ({==}, {==})
    case False{} True{}:
      K.ft(K.P2(Off(False{}), Off(True{})), h)
    case True{} _:
      K.ft(K.P2(Off(True{}), Off(b)), h)

# What the rule gives of the turn
# -------------------------------

def Rule(+two: Nat, +most: U32, +waits: Bool, +us: Tr.Vs(), +z: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers) -> Data:
  K.P2(Yes(Ls.Touches.may(Gr.U(two), F.Turn.touches(us, z))), K.P2(Fb.Turned(us, z, ws, m2), K.P2(Sa.Alt(Yes(waits), Off(Fn.Answers(F.Turn.touches(us, z)))), Yes(Su.Turn.counts(us, z, most)))))

def rule.run(+two: Nat, +most: U32, +waits: Bool, +us: Tr.Vs(), +z: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, h: Rule(two, most, waits, us, z, ws, m2)) -> Fb.Turned(us, z, ws, m2):
  (_, h1) = h
  (r, _) = h1
  r

def known(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +us: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +eg: Yes(Md.Gives(most)), +b: Fn.Near(two, n, waits, hs, z, v), s2: F.Size.same(z, v, 2), h8: Fb.Rel38(z, v), h: Rule(two, most, waits, us, z, ws, m2)) -> Fb.Known(two, n, waits, hs, us, z, v, ws, m2):
  (a, h1) = h
  (r, h2) = h1
  (rd, c) = h2
  (b, (a, (r, (rd, Fb.counts.if(Ls.Touches.arrays(F.Turn.touches(us, z)), us, z, v, most, {==}, eg, K.p2.fst(Lo.Big(z), Lo.Big(v), K.p2.fst(K.P2(Lo.Big(z), Lo.Big(v)), S.Control.is(v, 0, 0), Fb.near.parts(two, n, waits, hs, z, v, b))), c, s2, h8)))))

def big.v(+two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +z: Mm.Buffers, +v: Mm.Buffers, b: Fn.Near(two, n, waits, hs, z, v)) -> Lo.Big(v):
  K.p2.snd(Lo.Big(z), Lo.Big(v), K.p2.fst(K.P2(Lo.Big(z), Lo.Big(v)), S.Control.is(v, 0, 0), Fb.near.parts(two, n, waits, hs, z, v, b)))

def big.m(+two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +z: Mm.Buffers, +v: Mm.Buffers, b: Fn.Near(two, n, waits, hs, z, v)) -> Lo.Big(z):
  K.p2.fst(Lo.Big(z), Lo.Big(v), K.p2.fst(K.P2(Lo.Big(z), Lo.Big(v)), S.Control.is(v, 0, 0), Fb.near.parts(two, n, waits, hs, z, v, b)))

# A turn that looks how many pages there are
# ------------------------------------------

def Hat2(+z: Mm.Buffers, +v: Mm.Buffers, +q: U32) -> Data:
  K.P2(K.P2(S.Control.is(z, 34, q), F.Pages(z, 1, q)), K.P2(F.Size.same(z, v, 2), Fb.Rel38(z, v)))

def go.asks(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +vs: Tr.Vs(), +us: Tr.Vs(), +d: S.Cpu, +f: Tr.From(two, vs, d), +g: Tr.From(two, us, d), +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +q: U32, +eh: {Md.Has.host(most) == True{} : Bool}, +eg: Yes(Md.Gives(most)), +b: Fn.Near(two, n, waits, hs, z, v), +pv: F.Pages(v, 1, q), h2: Hat2(z, v, q), ru: Rule(two, most, waits, us, z, ws, m2), +dry: Fb.Dry(us, z, ws, m2), yes: Yes(Fb.Wish(vs, v, q))) -> Fb.Out(True{}, two, most, n, hs, us, z, v, ws, m2):
  (ha, hb) = h2
  (+z4, +pz) = ha
  (+s2, +h8) = hb
  Fb.asks(two, most, n, waits, hs, vs, us, d, f, g, z, v, ws, m2, q, eh, known(two, most, n, waits, hs, us, z, v, ws, m2, eg, b, s2, h8, ru), Fb.wrote(v, q, big.v(two, n, waits, hs, z, v, b)), z4, pz, pv, s2, h8, dry, yes)

def go.calm(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +vs: Tr.Vs(), +us: Tr.Vs(), +d: S.Cpu, +f: Tr.From(two, vs, d), +g: Tr.From(two, us, d), +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +q: U32, +x: U32, +eh: {Md.Has.host(most) == True{} : Bool}, +eg: Yes(Md.Gives(most)), +b: Fn.Near(two, n, waits, hs, z, v), +v0: S.Control.is(v, 0, 0), +v4: S.Control.is(v, 34, x), +l: Yes(U32.is_le(x, q)), +pv: F.Pages(v, 1, q), h2: Hat2(z, v, x), ru: Rule(two, most, waits, us, z, ws, m2), +dry: Fb.Dry(us, z, ws, m2), +no: Off(Fb.Wish(vs, v, q))) -> Fb.Out(True{}, two, most, n, hs, us, z, v, ws, m2):
  (ha, hb) = h2
  (+z4, +pz) = ha
  (+s2, +h8) = hb
  Fb.calm(two, most, n, waits, hs, vs, us, d, f, g, z, v, ws, m2, q, x, eh, known(two, most, n, waits, hs, us, z, v, ws, m2, eg, b, s2, h8, ru), v0, Fb.wrote(v, q, big.v(two, n, waits, hs, z, v, b)), l, z4, v4, pz, pv, s2, h8, dry, no)

def go(b: Bool, +two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +vs: Tr.Vs(), +us: Tr.Vs(), +d: S.Cpu, +f: Tr.From(two, vs, d), +g: Tr.From(two, us, d), +m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +q: U32, +x: U32, +eb: {Fb.Wish(vs, v, q) == b : Bool}, +eh: {Md.Has.host(most) == True{} : Bool}, +eg: Yes(Md.Gives(most)),
  +bn: Fn.Near(two, n, waits, hs, m, v), +v0: S.Control.is(v, 0, 0), +v4: S.Control.is(v, 34, x), +l: Yes(U32.is_le(x, q)), +pv: F.Pages(v, 1, q), s2: F.Size.same(m, v, 2), h8: Fb.Rel38(m, v), +hz: Fh.Hatted(two, m, z, Bool.pick(U32, b, q, x)), ru: Rule(two, most, waits, us, z, ws, m2), +dry: Fb.Dry(us, z, ws, m2)) -> Fb.Out(True{}, two, most, n, hs, us, z, v, ws, m2):
  match b:
    case True{}:
      go.asks(two, most, n, waits, hs, vs, us, d, f, g, z, v, ws, m2, q, eh, eg, Fh.near(two, n, waits, hs, m, z, v, q, q, Lr.le.same(q), pv, hz, bn), pv, Ft.hat.two(two, m, z, v, q, hz, s2, h8), ru, dry, eb)
    case False{}:
      go.calm(two, most, n, waits, hs, vs, us, d, f, g, z, v, ws, m2, q, x, eh, eg, Fh.near(two, n, waits, hs, m, z, v, x, q, l, pv, hz, bn), v0, v4, l, pv, Ft.hat.two(two, m, z, v, x, hz, s2, h8), ru, dry, eb)

def pick.le(b: Bool, +p: U32, +q: U32, +x: U32, h: Yes(U32.is_le(p, q)), g: Yes(U32.is_le(p, x))) -> Yes(U32.is_le(p, Bool.pick(U32, b, q, x))):
  match b:
    case True{}:
      h
    case False{}:
      g

def pick.lt(b: Bool, +q: U32, +x: U32, h: Yes(U32.is_lt(q, 65536)), g: Yes(U32.is_lt(x, 65536))) -> Yes(U32.is_lt(Bool.pick(U32, b, q, x), 65536)):
  match b:
    case True{}:
      h
    case False{}:
      g

def goal.is(+vs: Tr.Vs(), +v: Mm.Buffers, +q: U32, +x: U32, a: {Fb.Pv(v) == q : U32}, b: {Sv.Spirv.control(v, 34) == x : U32}) -> {Bool.pick(U32, Fb.Wish(vs, v, q), q, x) == Fb.Goal(vs, v) : U32}:
  %Equal.sym(U32, Fb.Pv(v), q, a) : {Bool.pick(U32, Fb.Wish(vs, v, q), q, x) == Bool.pick(U32, Fb.Wish(vs, v, _), _, Sv.Spirv.control(v, 34)) : U32}
  %Equal.sym(U32, Sv.Spirv.control(v, 34), x, b) : {Bool.pick(U32, Fb.Wish(vs, v, q), q, x) == Bool.pick(U32, Fb.Wish(vs, v, q), q, _) : U32}
  {==}

def Round(+vs: Tr.Vs(), +v: Mm.Buffers, +ts: Su.Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes()) -> Md.Rest:
  Ft.Rest(Fh.Half(Fb.Goal(vs, v)), False{}, ts, gs, xs, x, qs)

def lt.pages(+v: Mm.Buffers, +b: U32, +q: U32, h: F.Pages(v, b, q)) -> Yes(U32.is_lt(q, 65536)):
  (l, _) = h
  l

# the buffers of the turn have that many pages
def hat(+two: Nat, +vs: Tr.Vs(), +us: Tr.Vs(), +m: Mm.Buffers, +v: Mm.Buffers, +most: U32, +ts: Su.Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +eg: Yes(Md.Gives(most)), +el: Yes(Su.Looks(us, m)), +bg: Lo.Big(m), +p: U32, +q: U32, +x: U32, +pm: F.Pages(m, 1, p), +m4: S.Control.is(m, 34, p), +m5: S.Control.is(m, 35, 0), +pv: F.Pages(v, 1, q), +v4: S.Control.is(v, 34, x), +l: Yes(U32.is_le(p, q)), +l1: Yes(U32.is_le(p, x)), +l2: Yes(U32.is_le(x, q))) ->
  Fh.Hatted(two, m, Su.Turn.sees(us, m, Round(vs, v, ts, gs, xs, c, qs), most), Bool.pick(U32, Fb.Wish(vs, v, q), q, x)):
  %Ft.sees.yes(us, m, Round(vs, v, ts, gs, xs, c, qs), most, el, eg) : Fh.Hatted(two, m, _, Bool.pick(U32, Fb.Wish(vs, v, q), q, x))
  %goal.is(vs, v, q, x, Fb.pv(v, q, pv), Lo.control(v, 34, x, v4)) : Fh.Hatted(two, m, Su.Given(m, Su.Gift(m, Su.Blind(us, m), Ft.Rest(Fh.Half(_), False{}, ts, gs, xs, c, qs)), most), Bool.pick(U32, Fb.Wish(vs, v, q), q, x))
  Ft.hatted.of(two, m, most, p, Bool.pick(U32, Fb.Wish(vs, v, q), q, x), Su.Blind(us, m), False{}, ts, gs, xs, c, qs, eg, pick.lt(Fb.Wish(vs, v, q), q, x, lt.pages(v, 1, q, pv), Q.le.lt.trans(x, q, 65536, l2, lt.pages(v, 1, q, pv))), pick.le(Fb.Wish(vs, v, q), p, q, x, l, l1), bg, pm, m4, m5, Gt.there(m, 1, p, pm))

def Out(+host: Bool, +two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +us: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers) -> Data:
  K.P2(S.Control.is(z, 0, 0), Fb.Out(host, two, most, n, hs, us, z, v, ws, m2))

def near.zero(+two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +z: Mm.Buffers, +v: Mm.Buffers, b: Fn.Near(two, n, waits, hs, z, v)) -> S.Control.is(z, 0, 0):
  (_, b1) = b
  (_, b2) = b1
  (_, b3) = b2
  (a, _) = b3
  a

def hat.zero(+two: Nat, +m: Mm.Buffers, +z: Mm.Buffers, +q: U32, h: Fh.Hatted(two, m, z, q), m0: S.Control.is(m, 0, 0)) -> S.Control.is(z, 0, 0):
  (a, _) = h
  Equal.trans(Mu(), Me.Read(z, 0, 0), Me.Read(m, 0, 0), Some{0}, Fh.wo.not(m, z, 0, {==}, Sa.all.at(~Fh.Pr, ~Fh.Wo, Fh.Pr{m, z}, Sl.Slice.size(two), 0, a, {==})), m0)

def like.parts(+z: Mm.Buffers, +v: Mm.Buffers, h: F.Pages.like(True{}, z, v)) -> K.P2(F.Size.same(z, v, 2), Fb.Rel38(z, v)):
  (a, _) = h
  a

def looks.go(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +vs: Tr.Vs(), +us: Tr.Vs(), +d: S.Cpu, +f: Tr.From(two, vs, d), +g: Tr.From(two, us, d), +m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +ts: Su.Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +c: List<&2, Word(8n)>, +qs: Md.Bytes(),
  +eh: {Md.Has.host(most) == True{} : Bool}, +eg: Yes(Md.Gives(most)), +el: Yes(Su.Looks(us, m)), +ez: {Su.Turn.sees(us, m, Round(vs, v, ts, gs, xs, c, qs), most) == z : Mm.Buffers}, +bn: Fn.Near(two, n, waits, hs, m, v), +v0: S.Control.is(v, 0, 0), sp: K.P2(F.Size.same(m, v, 2), Fb.Rel38(m, v)), t: Fb.Tell(m, v), ru: Rule(two, most, waits, us, z, ws, m2), +dry: Fb.Dry(us, z, ws, m2)) -> Out(True{}, two, most, n, hs, us, z, v, ws, m2):
  (+s2, +h8) = sp
  (+p, t1) = t
  (+q, t2) = t1
  (+x, t3) = t2
  (ta, tb) = t3
  (+pm, ta1) = ta
  (+m4, +m5) = ta1
  (tc, te) = tb
  (+pv, +v4) = tc
  (+l, tf) = te
  (+l1, +l2) = tf
  +hz = {(%ez : Fh.Hatted(two, m, _, Bool.pick(U32, Fb.Wish(vs, v, q), q, x)); hat(two, vs, us, m, v, most, ts, gs, xs, c, qs, eg, el, big.m(two, n, waits, hs, m, v, bn), p, q, x, pm, m4, m5, pv, v4, l, l1, l2)) : Fh.Hatted(two, m, z, Bool.pick(U32, Fb.Wish(vs, v, q), q, x))}
  (hat.zero(two, m, z, Bool.pick(U32, Fb.Wish(vs, v, q), q, x), hz, near.zero(two, n, waits, hs, m, v, bn)), go(Fb.Wish(vs, v, q), two, most, n, waits, hs, vs, us, d, f, g, m, z, v, ws, m2, q, x, {==}, eh, eg, bn, v0, v4, l2, pv, s2, h8, hz, ru, dry))

def told.of(a: Bool, b: Bool, +t: Bool, +p: Bool, +y: Bool, ea: Yes(a), eb: Yes(b), h: Yes(Bool.not(a && b) || (t && (p && y)))) -> K.P2(Yes(t), Yes(y)):
  match a b:
    case True{} True{}:
      +k = {h : Yes(t && (p && y))}
      (K.and.l(t, p && y, k), K.and.r(p, y, K.and.r(t, p && y, k)))
    case True{} False{}:
      K.ff(K.P2(Yes(t), Yes(y)), eb)
    case False{} _:
      K.ff(K.P2(Yes(t), Yes(y)), ea)

def looks.in(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +vs: Tr.Vs(), +us: Tr.Vs(), +d: S.Cpu, +f: Tr.From(two, vs, d), +g: Tr.From(two, us, d), +m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +ts: Su.Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +c: List<&2, Word(8n)>, +qs: Md.Bytes(),
  +eh: {Md.Has.host(most) == True{} : Bool}, +eg: Yes(Md.Gives(most)), +el: Yes(Su.Looks(us, m)), +ez: {Su.Turn.sees(us, m, Round(vs, v, ts, gs, xs, c, qs), most) == z : Mm.Buffers}, +bn: Fn.Near(two, n, waits, hs, m, v), +v0: S.Control.is(v, 0, 0), +pg: F.Pages.like(True{}, m, v), ru: Rule(two, most, waits, us, z, ws, m2), +run: Fb.Turned(us, z, ws, m2), t: K.P2(Yes(Su.Told(m)), Yes(Su.Turn.dry(us, z, most)))) -> Out(True{}, two, most, n, hs, us, z, v, ws, m2):
  (a, b) = t
  looks.go(two, most, n, waits, hs, vs, us, d, f, g, m, z, v, ws, m2, ts, gs, xs, c, qs, eh, eg, el, ez, bn, v0, like.parts(m, v, pg), Fb.tell(m, v, big.m(two, n, waits, hs, m, v, bn), v0, pg, a), ru, dry.of(us, z, ws, m2, most, run, eg, b))

# A turn that does not look: the pages wait, and the model and the lane go on as they are
# ---------------------------------------------------------------------------------------

def no.asks(+us: Tr.Vs(), +z: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +run: Fb.Turned(us, z, ws, m2), no: Off(Su.Asks(us, z)), +q: Yes(Su.Asks.of(Some{Me.St{ws, m2}}))) -> Empty:
  K.ft(Empty, Equal.trans(Bool, True{}, Su.Asks.of(Some{Me.St{ws, m2}}), False{}, Equal.sym(Bool, Su.Asks.of(Some{Me.St{ws, m2}}), True{}, q), (%run : Off(Su.Asks.of(_)); no)))

def quiet(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +us: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +eh: {Md.Has.host(most) == True{} : Bool}, +eg: Yes(Md.Gives(most)), +bn: Fn.Near(two, n, waits, hs, z, v), +v0: S.Control.is(v, 0, 0), +pg: F.Pages.like(True{}, z, v), sp: K.P2(F.Size.same(z, v, 2), Fb.Rel38(z, v)), ru: Rule(two, most, waits, us, z, ws, m2), +run: Fb.Turned(us, z, ws, m2), no: K.P2(Off(Ls.Touches.pages(F.Turn.touches(us, z))), Off(Su.Asks(us, z)))) -> Out(True{}, two, most, n, hs, us, z, v, ws, m2):
  (s2, h8) = sp
  (a, +b) = no
  (near.zero(two, n, waits, hs, z, v, bn), Fb.still(two, most, n, waits, hs, us, z, v, ws, m2, eh, bn, v0, pg, +q => no.asks(us, z, ws, m2, run, b, q), Fb.known.goes(two, n, waits, hs, us, z, v, ws, m2, known(two, most, n, waits, hs, us, z, v, ws, m2, eg, bn, s2, h8, ru), Inr{a})))

# A host that gives no pages
# --------------------------

def ctl.same(+z: Mm.Buffers, +v: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, +i: U32, c: Sa.Ctl(Fb.V(z, v, m2, u), i), h: F.Word.same(z, v, i)) -> F.Word.same(m2, u, i):
  match c:
    case Inl{s}:
      Equal.sym(Mu(), Me.Read(m2, 0, i), Me.Read(u, 0, i), s)
    case Inr{Tuple{a, b}}:
      Fb.after.same(z, v, m2, u, i, a, b, h)

def ctls.same(+z: Mm.Buffers, +v: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, c: K.P2(Sa.Ctl(Fb.V(z, v, m2, u), 34), Sa.Ctl(Fb.V(z, v, m2, u), 38)), h: F.Pages.like(False{}, z, v)) -> F.Pages.like(False{}, m2, u):
  (a, b) = c
  (x, y) = h
  (ctl.same(z, v, m2, u, 34, a, x), ctl.same(z, v, m2, u, 38, b, y))

def bare.in(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +us: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +eh: {Md.Has.host(most) == False{} : Bool}, +bn: Fn.Near(two, n, waits, hs, z, v), +pg: F.Pages.like(False{}, z, v), g: Fn.Goes(two, n, hs, z, v, us, ws, m2)) -> Out(False{}, two, most, n, hs, us, z, v, ws, m2):
  (+u, g1) = g
  (r, g2) = g1
  (t, +p) = g2
  (near.zero(two, n, waits, hs, z, v, bn), (u, (r, (t, (Fb.sim.of(False{}, two, n, hs, z, v, ws, m2, u, p, ctls.same(z, v, m2, u, Fb.post.ctl(two, n, hs, z, v, ws, m2, u, p), pg), Unit{}), Fb.sights.same(two, most, n, waits, hs, us, z, v, bn, (%Equal.sym(Bool, Md.Has.host(most), False{}, eh) : F.Pages.like(_, z, v); pg)))))))

def bare(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +us: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +eh: {Md.Has.host(most) == False{} : Bool}, +bn: Fn.Near(two, n, waits, hs, z, v), +pg: F.Pages.like(False{}, z, v), ru: Rule(two, most, waits, us, z, ws, m2)) -> Out(False{}, two, most, n, hs, us, z, v, ws, m2):
  (+a, r1) = ru
  (+r, r2) = r1
  (rd, _) = r2
  bare.in(two, most, n, waits, hs, us, z, v, ws, m2, eh, bn, pg, Fn.goes(two, n, waits, hs, z, v, us, ws, m2, bn, a, (rd, (Inl{Equal.sym(Mu(), Me.Read(v, 0, 34), Me.Read(z, 0, 34), K.p2.fst(F.Word.same(z, v, 34), F.Word.same(z, v, 38), pg))}, Inl{Equal.sym(Mu(), Me.Read(v, 0, 38), Me.Read(z, 0, 38), K.p2.snd(F.Word.same(z, v, 34), F.Word.same(z, v, 38), pg))})), r))

# Each host
# ---------

def host.is(+most: U32, +b: Bool, ep: Off(Md.Plain(most)), eg: {Md.Gives(most) == b : Bool}) -> {Md.Has.host(most) == b : Bool}:
  %Equal.sym(Bool, Md.Plain(most), False{}, ep) : {(_ || Md.Gives(most)) == b : Bool}
  eg

def sees.bare(+us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32, e: Off(Md.Gives(most))) -> {m == Su.Turn.sees(us, m, r, most) : Mm.Buffers}:
  %Equal.sym(Bool, Md.Gives(most), False{}, e) : {m == Bool.pick(Mm.Buffers, Su.Looks(us, m) && _, Su.Given(m, Su.Gift(m, Su.Blind(us, m), r), most), m) : Mm.Buffers}
  %Equal.sym(Bool, Su.Looks(us, m) && False{}, False{}, K.and.f(Su.Looks(us, m))) : {m == Bool.pick(Mm.Buffers, _, Su.Given(m, Su.Gift(m, Su.Blind(us, m), r), most), m) : Mm.Buffers}
  {==}

def host.if(gv: Bool, lk: Bool, +two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +vs: Tr.Vs(), +us: Tr.Vs(), +d: S.Cpu, +f: Tr.From(two, vs, d), +g: Tr.From(two, us, d), +m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +ts: Su.Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +c: List<&2, Word(8n)>, +qs: Md.Bytes(),
  +eg: {Md.Gives(most) == gv : Bool}, +el: {Su.Looks(us, m) == lk : Bool}, +eh: {Md.Has.host(most) == gv : Bool}, +ez: {Su.Turn.sees(us, m, Round(vs, v, ts, gs, xs, c, qs), most) == z : Mm.Buffers}, +bn: Fn.Near(two, n, waits, hs, m, v), +v0: S.Control.is(v, 0, 0), +pg: F.Pages.like(gv, m, v), +ru: Rule(two, most, waits, us, z, ws, m2), +fit: Yes(Su.Turn.told(us, m, z, most))) -> Out(gv, two, most, n, hs, us, z, v, ws, m2):
  match gv lk:
    case True{} True{}:
      looks.in(two, most, n, waits, hs, vs, us, d, f, g, m, z, v, ws, m2, ts, gs, xs, c, qs, eh, eg, el, ez, bn, v0, pg, ru, rule.run(two, most, waits, us, z, ws, m2, ru), told.of(Su.Looks(us, m), Md.Gives(most), Su.Told(m), Pg.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z)), Su.Turn.dry(us, z, most), el, eg, fit))
    case True{} False{}:
      +e = {Equal.trans(Mm.Buffers, m, Su.Turn.sees(us, m, Round(vs, v, ts, gs, xs, c, qs), most), z, Ft.sees.no(us, m, Round(vs, v, ts, gs, xs, c, qs), most, el), ez) : {m == z : Mm.Buffers}}
      +pz = {(%e : F.Pages.like(True{}, _, v); pg) : F.Pages.like(True{}, z, v)}
      quiet(two, most, n, waits, hs, us, z, v, ws, m2, eh, eg, (%e : Fn.Near(two, n, waits, hs, _, v); bn), v0, pz, like.parts(z, v, pz), ru, rule.run(two, most, waits, us, z, ws, m2, ru), or.offs(Ls.Touches.pages(F.Turn.touches(us, z)), Su.Asks(us, z), (%e : Off(Su.Looks(us, _)); el)))
    case False{} _:
      +e = {Equal.trans(Mm.Buffers, m, Su.Turn.sees(us, m, Round(vs, v, ts, gs, xs, c, qs), most), z, sees.bare(us, m, Round(vs, v, ts, gs, xs, c, qs), most, eg), ez) : {m == z : Mm.Buffers}}
      bare(two, most, n, waits, hs, us, z, v, ws, m2, eh, (%e : Fn.Near(two, n, waits, hs, _, v); bn), (%e : F.Pages.like(False{}, _, v); pg), ru)

# LEMMA
def host(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +vs: Tr.Vs(), +us: Tr.Vs(), +d: S.Cpu, +f: Tr.From(two, vs, d), +g: Tr.From(two, us, d), +m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +ts: Su.Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +c: List<&2, Word(8n)>, +qs: Md.Bytes(),
  ep: Off(Md.Plain(most)), +ez: {Su.Turn.sees(us, m, Round(vs, v, ts, gs, xs, c, qs), most) == z : Mm.Buffers}, +bn: Fn.Near(two, n, waits, hs, m, v), +v0: S.Control.is(v, 0, 0), +pg: F.Pages.like(Md.Has.host(most), m, v), +ru: Rule(two, most, waits, us, z, ws, m2), +fit: Yes(Su.Turn.told(us, m, z, most))) -> Out(Md.Has.host(most), two, most, n, hs, us, z, v, ws, m2):
  +eh = {host.is(most, Md.Gives(most), ep, {==}) : {Md.Has.host(most) == Md.Gives(most) : Bool}}
  %Equal.sym(Bool, Md.Has.host(most), Md.Gives(most), eh) : Out(_, two, most, n, hs, us, z, v, ws, m2)
  host.if(Md.Gives(most), Su.Looks(us, m), two, most, n, waits, hs, vs, us, d, f, g, m, z, v, ws, m2, ts, gs, xs, c, qs, {==}, {==}, eh, ez, bn, v0, (%eh : F.Pages.like(_, m, v); pg), ru, fit)
