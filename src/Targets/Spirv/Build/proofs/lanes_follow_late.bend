# The turn of the lane behind the last round of the model
# =======================================================
#
# For Tail.law of ./lanes_follow_way.bend. There the rest of the model has no round more, and its inputs say how many pages come: x for a turn that reads the word 34, and q0 for one that asks (Keeps of ./lanes_follow_keeps.bend).
# LEMMA late: as LEMMA host of ./lanes_follow_host.bend, with this rest.

import Base
import ../../../../Shared/proofs/order.bend as Od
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
import ../../../../Shared/shared.bend as Sd
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/host/rule.bend as Qr
import ./lanes_follow_gave.bend as Fv
import ./lanes_follow_host.bend as Fo
import ./lanes_follow_blank.bend as Fk
import ./lanes_follow_keeps.bend as Kp

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# The rest
# --------

def Bytes.of(n: Nat) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Word.zero(8n), Bytes.of(p)}

def Rows.of(n: Nat) -> Md.Bytes():
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Nil{}, Rows.of(p)}

def bytes.size(n: Nat) -> {List.length(&2, Word(8n), Bytes.of(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, Word(8n), Bytes.of(p)), p, bytes.size(p))

def rows.size(n: Nat) -> {List.length(&2, List<&2, Word(8n)>, Rows.of(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, List<&2, Word(8n)>, Rows.of(p)), p, rows.size(p))

# h0: an input that is too long to be taken
def Inputs(+h0: List<&2, Word(8n)>, +q0: U32, +x: U32) -> Md.Bytes():
  Con{h0, Con{Bytes.of(U32.to_nat(q0)), Rows.of(U32.to_nat(x))}}

def Rest(+h0: List<&2, Word(8n)>, +q0: U32, +x: U32, +c: List<&2, Word(8n)>, +qs: Md.Bytes()) -> Md.Rest:
  Md.Rest{Nil{}, Nil{}, Inputs(h0, q0, x), Con{c, qs}}

def Goal(a: Bool, +q0: U32, +x: U32) -> U32:
  match a:
    case True{}:
      q0
    case False{}:
      x

def goal(a: Bool, +h0: List<&2, Word(8n)>, +q0: U32, +x: U32, +c: List<&2, Word(8n)>, +qs: Md.Bytes()) -> {Su.Goal(a, Rest(h0, q0, x, c, qs)) == U32.to_nat(Goal(a, q0, x)) : Nat}:
  match a:
    case True{}:
      bytes.size(U32.to_nat(q0))
    case False{}:
      rows.size(U32.to_nat(x))

# The pages that come
# -------------------

def sub.none(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.sub(a, b) == 0n : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n++p 0n:
      K.ff({Nat.sub(1n+p, 0n) == 0n : Nat}, h)
    case 1n+p 1n+q:
      sub.none(p, q, h)

def sub.max(b: Bool, +p: U32, +g: U32, +e: {U32.is_le(p, g) == b : Bool}) -> {Nat.sub(U32.to_nat(Bool.pick(U32, b, g, p)), U32.to_nat(p)) == Nat.sub(U32.to_nat(g), U32.to_nat(p)) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.trans(Nat, Nat.sub(U32.to_nat(p), U32.to_nat(p)), 0n, Nat.sub(U32.to_nat(g), U32.to_nat(p)), sub.none(U32.to_nat(p), U32.to_nat(p), Q.le.nat(p, p, Lr.le.same(p))),
        Equal.sym(Nat, Nat.sub(U32.to_nat(g), U32.to_nat(p)), 0n, sub.none(U32.to_nat(g), U32.to_nat(p), Q.le.nat(g, p, Kp.le.or(p, g, e)))))

def pages.nat(+m: Mm.Buffers, +p: U32, t: Gt.There(m, 1, p)) -> {Su.Pages.of(Mm.Buffers.at(m, 1)) == U32.to_nat(p) : Nat}:
  (+d, t1) = t
  (e, ep) = t1
  Equal.trans(Nat, Su.Pages.of(Mm.Buffers.at(m, 1)), U32.to_nat(Sv.Spirv.pages(d)), U32.to_nat(p), Equal.cong(Maybe<&2, Mm.Buffer>, Nat, y => Su.Pages.of(y), Mm.Buffers.at(m, 1), Some{d}, e), Equal.cong(U32, Nat, y => U32.to_nat(y), Sv.Spirv.pages(d), p, ep))

def gift(+a: Bool, +m: Mm.Buffers, +p: U32, +h0: List<&2, Word(8n)>, +q0: U32, +x: U32, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +pm: F.Pages(m, 1, p), +lt: Yes(U32.is_lt(Kp.Max(p, Goal(a, q0, x)), 65536))) ->
  {Su.Gift(m, a, Ft.Rest(Fh.Half(Kp.Max(p, Goal(a, q0, x))), False{}, Nil{}, Nil{}, Nil{}, c, qs)) == Su.Gift(m, a, Rest(h0, q0, x, c, qs)) : Nat}:
  +g = Goal(a, q0, x)
  %Equal.sym(Nat, Su.Goal(a, Rest(h0, q0, x, c, qs)), U32.to_nat(g), goal(a, h0, q0, x, c, qs)) : {Su.Gift(m, a, Ft.Rest(Fh.Half(Kp.Max(p, g)), False{}, Nil{}, Nil{}, Nil{}, c, qs)) == Nat.sub(_, Su.Pages.of(Mm.Buffers.at(m, 1))) : Nat}
  %Equal.sym(U32, U32{Sd.Word.pad(16n, 16n, Fh.Half(Kp.Max(p, g)))}, Kp.Max(p, g), Fh.half(Kp.Max(p, g), lt)) : {Nat.sub(U32.to_nat(_), Su.Pages.of(Mm.Buffers.at(m, 1))) == Nat.sub(U32.to_nat(g), Su.Pages.of(Mm.Buffers.at(m, 1))) : Nat}
  %Equal.sym(Nat, Su.Pages.of(Mm.Buffers.at(m, 1)), U32.to_nat(p), pages.nat(m, p, Gt.there(m, 1, p, pm))) : {Nat.sub(U32.to_nat(Kp.Max(p, g)), _) == Nat.sub(U32.to_nat(g), _) : Nat}
  sub.max(U32.is_le(p, g), p, g, {==})

# LEMMA
def hatted(+a: Bool, +two: Nat, +most: U32, +m: Mm.Buffers, +p: U32, +h0: List<&2, Word(8n)>, +q0: U32, +x: U32, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +eg: Yes(Md.Gives(most)), +bg: Lo.Big(m), +pm: F.Pages(m, 1, p), +m4: S.Control.is(m, 34, p), +m5: S.Control.is(m, 35, 0), +lt: Yes(U32.is_lt(Kp.Max(p, Goal(a, q0, x)), 65536))) ->
  Fh.Hatted(two, m, Su.Given(m, Su.Gift(m, a, Rest(h0, q0, x, c, qs)), most), Kp.Max(p, Goal(a, q0, x))):
  %gift(a, m, p, h0, q0, x, c, qs, pm, lt) : Fh.Hatted(two, m, Su.Given(m, _, most), Kp.Max(p, Goal(a, q0, x)))
  Ft.hatted.of(two, m, most, p, Kp.Max(p, Goal(a, q0, x)), a, False{}, Nil{}, Nil{}, Nil{}, c, qs, eg, lt, Kp.max.ge(p, Goal(a, q0, x)), bg, pm, m4, m5, Gt.there(m, 1, p, pm))

# What the turn gives
# -------------------

def Inv(host: Bool, +q0: U32, +x: U32, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match host:
    case True{}:
      Kp.Keeps(q0, x, waits, m, v)
    case False{}:
      Unit

def Out(+host: Bool, +two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +us: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +q0: U32, +x: U32) -> Data:
  K.P2(S.Control.is(z, 0, 0), Sigma<&2, &2, Mm.Buffers, u => K.P2(Fb.Turned(us, v, ws, u), K.P2({F.Turn.touches(us, v) == F.Turn.touches(us, z) : T.Touches()}, K.P2(L.Sim(host, two, n, False{}, hs, m2, u), K.P2(F.Sights(two, most, us, z, v), Inv(host, q0, x, False{}, m2, u)))))>)

def sim.pages(+two: Nat, +n: Nat, +hs: L.Hs(), +m2: Mm.Buffers, +u: Mm.Buffers, s: L.Sim(True{}, two, n, False{}, hs, m2, u)) -> F.Pages.like(True{}, m2, u):
  (_, s1) = s
  (a, _) = s1
  (p, _) = a
  p

def with.keeps(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +us: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +q0: U32, +x: U32, +lx: Yes(U32.is_le(x, q0)), +bz: Lo.Big(z), +v0: S.Control.is(v, 0, 0), +rz: Fb.Turned(us, z, ws, m2), +p: U32, +q: U32, a: Kp.Ahead(q0, x, us, z, v, p, q), o: Fo.Out(True{}, two, most, n, hs, us, z, v, ws, m2)) -> Out(True{}, two, most, n, hs, us, z, v, ws, m2, q0, x):
  (z0, o1) = o
  (+u, o2) = o1
  (+rv, o3) = o2
  (+te, o4) = o3
  (+sm, sg) = o4
  (z0, (u, (rv, (te, (sm, (sg, Kp.after(q0, x, lx, us, z, v, ws, m2, u, bz, v0, rz, rv, te, sim.pages(two, n, hs, m2, u, sm), p, q, a)))))))

# A turn that asks
# ----------------

def blind.parts(+us: Tr.Vs(), +m: Mm.Buffers, +h: Yes(Su.Blind(us, m))) -> K.P2(Yes(Su.Asks(us, m)), Off(Ls.Touches.pages(Su.Turn.touches(us, m)))):
  (K.and.l(Su.Asks(us, m), Bool.not(Ls.Touches.pages(Su.Turn.touches(us, m))), h), K.not.t(Ls.Touches.pages(Su.Turn.touches(us, m)), K.and.r(Su.Asks(us, m), Bool.not(Ls.Touches.pages(Su.Turn.touches(us, m))), h)))

def ask.up(+two: Nat, +most: U32, +us: Tr.Vs(), +m: Mm.Buffers, +z: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +g: Nat, +p: U32, +q: U32, +ez: {Su.Given(m, g, most) == z : Mm.Buffers}, +bg: Lo.Big(m), +l: Yes(U32.is_le(p, q)), +pm: F.Pages(m, 1, p), +hz: Fh.Hatted(two, m, z, q), +rz: Fb.Turned(us, z, ws, m2), h: K.P2(Yes(Su.Asks(us, m)), Off(Ls.Touches.pages(Su.Turn.touches(us, m))))) -> Yes(Su.Asks.of(Some{Me.St{ws, m2}})):
  (a, n) = h
  %rz : Yes(Su.Asks.of(_))
  %ez : Yes(Su.Asks(us, _))
  Fk.up(us, two, m, g, most, p, q, bg, l, pm, (%Equal.sym(Mm.Buffers, Su.Given(m, g, most), z, ez) : Fh.Hatted(two, m, _, q); hz), n, a)

def asks.in(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +us: Tr.Vs(), +m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +q0: U32, +x: U32, +h0: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +lx: Yes(U32.is_le(x, q0)), +eh: {Md.Has.host(most) == True{} : Bool}, +eg: Yes(Md.Gives(most)), +bn: Fn.Near(two, n, waits, hs, m, v), +v0: S.Control.is(v, 0, 0), +q: U32, +pv: F.Pages(v, 1, q), +lq: Yes(U32.is_le(q0, q)), +m0: S.Control.is(m, 0, 0), +hz: Fh.Hatted(two, m, z, q), h2: Fo.Hat2(z, v, q), +ru: Fo.Rule(two, most, waits, us, z, ws, m2), +dry: Fb.Dry(us, z, ws, m2), +a: Yes(Su.Asks.of(Some{Me.St{ws, m2}}))) -> Out(True{}, two, most, n, hs, us, z, v, ws, m2, q0, x):
  (ha, hb) = h2
  (+z4, +pz) = ha
  (+s2, +h8) = hb
  +b = {Fh.near(two, n, waits, hs, m, z, v, q, q, Lr.le.same(q), pv, hz, bn) : Fn.Near(two, n, waits, hs, z, v)}
  +w = {Fb.wrote(v, q, Fo.big.v(two, n, waits, hs, z, v, b)) : Fv.Wrote(v, 34, q, Fh.With(v, q))}
  +v2 = Fh.With(v, q)
  +off = {Fb.dry.use(us, z, ws, m2, dry, a) : Off(Ls.Touches.pages(F.Turn.touches(us, z)))}
  +k = {Fo.known(two, most, n, waits, hs, us, z, v, ws, m2, eg, b, s2, h8, ru) : Fb.Known(two, n, waits, hs, us, z, v, ws, m2)}
  with.keeps(two, most, n, hs, us, z, v, ws, m2, q0, x, lx, Fo.big.m(two, n, waits, hs, z, v, b), v0, Fo.rule.run(two, most, waits, us, z, ws, m2, ru), q, q, ((pz, pv), ((Lr.le.same(q), lq), (Inr{{==}}, Inl{{==}}))),
    (Fo.hat.zero(two, m, z, q, hz, m0), Fb.asks.go(two, most, n, waits, hs, us, z, v, ws, m2, q, w, Fb.known.near(two, n, waits, hs, us, z, v2, ws, m2, Fb.known.with(two, n, waits, hs, us, z, v, ws, m2, q, w, k)), (%Equal.sym(Bool, Md.Has.host(most), True{}, eh) : F.Pages.like(_, z, v2); Fb.like.with(z, v, q, w, z4, pz, pv, s2, h8)), pz, pv, s2, h8, a, off, Fb.known.goes(two, n, waits, hs, us, z, v, ws, m2, k, Inr{off}))))

# One that does not
# -----------------

def no.blind(+two: Nat, +most: U32, +us: Tr.Vs(), +m: Mm.Buffers, +z: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +g: Nat, +p: U32, +q: U32, +ez: {Su.Given(m, g, most) == z : Mm.Buffers}, +bg: Lo.Big(m), +l: Yes(U32.is_le(p, q)), +pm: F.Pages(m, 1, p), +hz: Fh.Hatted(two, m, z, q), +lk: Yes(Su.Looks(us, m)), +dry: Fb.Dry(us, z, ws, m2), +nb: Off(Su.Blind(us, m)), +a: Yes(Su.Asks.of(Some{Me.St{ws, m2}}))) -> Empty:
  K.ft(Empty, Equal.trans(Bool, True{}, Su.Blind(us, m), False{}, Equal.sym(Bool, Su.Blind(us, m), True{}, Fk.down(us, two, m, g, most, p, q, bg, l, pm, (%Equal.sym(Mm.Buffers, Su.Given(m, g, most), z, ez) : Fh.Hatted(two, m, _, q); hz), lk,
    (%Equal.sym(Mm.Buffers, Su.Given(m, g, most), z, ez) : Off(Ls.Touches.pages(Su.Turn.touches(us, _))); Fb.dry.use(us, z, ws, m2, dry, a)))), nb))

def max.same(+p: U32, +q: U32, +x: U32, +l: Yes(U32.is_le(x, q)), +e: {p == q : U32}) -> {Kp.Max(p, x) == q : U32}:
  Equal.trans(U32, Kp.Max(p, x), p, q, Kp.max.left(p, x, (%Equal.sym(U32, p, q, e) : Yes(U32.is_le(x, _)); l)), e)

def late.at(+p: U32, +q: U32, +x: U32, +m: Mm.Buffers, +z: Mm.Buffers, +e8: Sa.Is(z, m, 0, 38), +l: Yes(U32.is_le(x, q)), h: Sa.Alt({p == q : U32}, F.Untold(m, 38))) -> Sa.Alt({Kp.Max(p, x) == q : U32}, F.Untold(z, 38)):
  match h:
    case Inl{+e}:
      Inl{max.same(p, q, x, l, e)}
    case Inr{u}:
      Inr{Equal.trans(Mu(), Me.Read(z, 0, 38), Me.Read(m, 0, 38), Some{65536}, e8, u)}

def even.to(+p: U32, +q: U32, +q0: U32, +x: U32, +l: Yes(U32.is_le(x, q)), e: Sa.Alt({q == q0 : U32}, {p == q : U32})) -> Sa.Alt({q == q0 : U32}, {Kp.Max(p, x) == q : U32}):
  match e:
    case Inl{f}:
      Inl{f}
    case Inr{+f}:
      Inr{max.same(p, q, x, l, f)}

def open.with(+us: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +x: U32, +p: U32, +q: U32, sd: Kp.Said(p, x, z, v), h: Sa.Alt({p == q : U32}, Yes(Sp.Spares(F.Turn.touches(us, z), 0, 34)))) -> Sa.Alt({p == q : U32}, K.P2(Kp.Said(p, x, z, v), Yes(Sp.Spares(F.Turn.touches(us, z), 0, 34)))):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{s}:
      Inr{(sd, s)}

def open.to(+us: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +x: U32, +y: U32, +q: U32, v4: S.Control.is(v, 34, Kp.Max(y, x)), h: Sa.Alt({y == q : U32}, Yes(Sp.Spares(F.Turn.touches(us, z), 0, 34)))) -> Sa.Alt({y == q : U32}, K.P2(Kp.Said(y, x, z, v), Yes(Sp.Spares(F.Turn.touches(us, z), 0, 34)))):
  open.with(us, z, v, x, y, q, Inr{Inr{v4}}, h)

def word38(+two: Nat, +m: Mm.Buffers, +z: Mm.Buffers, +q: U32, h: Fh.Hatted(two, m, z, q)) -> Sa.Is(z, m, 0, 38):
  (a, _) = h
  Fh.wo.not(m, z, 38, {==}, Sa.all.at(~Fh.Pr, ~Fh.Wo, Fh.Pr{m, z}, Sl.Slice.size(two), 38, a, {==}))

def late.hat(waits: Bool, +p: U32, +q: U32, +x: U32, +m: Mm.Buffers, +z: Mm.Buffers, +e8: Sa.Is(z, m, 0, 38), +l: Yes(U32.is_le(x, q)), h: Kp.Late(waits, p, q, m)) -> Kp.Late(waits, Kp.Max(p, x), q, z):
  match waits:
    case False{}:
      Unit{}
    case True{}:
      late.at(p, q, x, m, z, e8, l, h)

def calm.in(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +us: Tr.Vs(), +m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +q0: U32, +x: U32, +h0: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +lx: Yes(U32.is_le(x, q0)), +eh: {Md.Has.host(most) == True{} : Bool}, +eg: Yes(Md.Gives(most)), +bn: Fn.Near(two, n, waits, hs, m, v), +v0: S.Control.is(v, 0, 0), +p: U32, +q: U32, +pv: F.Pages(v, 1, q), +lp: Yes(U32.is_le(p, q)), +lq: Yes(U32.is_le(q0, q)), e: Sa.Alt({q == q0 : U32}, {p == q : U32}), lt: Kp.Late(waits, p, q, m), +v4: S.Control.is(v, 34, Kp.Max(p, x)), +m0: S.Control.is(m, 0, 0), +hz: Fh.Hatted(two, m, z, Kp.Max(p, x)), h2: Fo.Hat2(z, v, Kp.Max(p, x)), +ru: Fo.Rule(two, most, waits, us, z, ws, m2), +my: Kp.May(waits, us, z), f: @+a: Yes(Su.Asks.of(Some{Me.St{ws, m2}})) -> Empty) -> Out(True{}, two, most, n, hs, us, z, v, ws, m2, q0, x):
  (ha, hb) = h2
  (+z4, +pz) = ha
  (+s2, +h8) = hb
  +y = Kp.Max(p, x)
  +lxq = {Od.le.trans(x, q0, q, lx, lq) : Yes(U32.is_le(x, q))}
  +ly = {Kp.max.le(p, x, q, lp, lxq) : Yes(U32.is_le(y, q))}
  +b = {Fh.near(two, n, waits, hs, m, z, v, y, q, ly, pv, hz, bn) : Fn.Near(two, n, waits, hs, z, v)}
  +k = {Fo.known(two, most, n, waits, hs, us, z, v, ws, m2, eg, b, s2, h8, ru) : Fb.Known(two, n, waits, hs, us, z, v, ws, m2)}
  with.keeps(two, most, n, hs, us, z, v, ws, m2, q0, x, lx, Fo.big.m(two, n, waits, hs, z, v, b), v0, Fo.rule.run(two, most, waits, us, z, ws, m2, ru), y, q,
    ((pz, pv), ((ly, lq), (even.to(p, q, q0, x, lxq, e), open.to(us, z, v, x, y, q, (%Equal.sym(U32, Kp.Max(y, x), y, Kp.max.again(p, x)) : S.Control.is(v, 34, _); v4), Kp.write(waits, us, z, y, q, late.hat(waits, p, q, x, m, z, word38(two, m, z, y, hz), lxq, lt), my))))),
    (Fo.hat.zero(two, m, z, y, hz, m0), Fb.still(two, most, n, waits, hs, us, z, v, ws, m2, eh, b, v0, Fb.like.same(z, v, y, q, ly, z4, v4, pz, pv, s2, h8), f,
      Fb.known.goes(two, n, waits, hs, us, z, v, ws, m2, k, Inl{Equal.trans(Mu(), Me.Read(z, 0, 34), Some{y}, Me.Read(v, 0, 34), z4, Equal.sym(Mu(), Me.Read(v, 0, 34), Some{y}, v4))}))))

# A turn that looks
# -----------------

def told.two(+m: Mm.Buffers, +p: U32, +b: Lo.Big(m), +pm: F.Pages(m, 1, p), t: K.P2(F.Pages(m, 1, Sv.Spirv.control(m, 34)), Yes(U32.is_eq(Sv.Spirv.control(m, 35), 0)))) -> K.P2(S.Control.is(m, 34, p), S.Control.is(m, 35, 0)):
  (+a, +e) = t
  ((%Lr.pages.same(m, 1, Sv.Spirv.control(m, 34), p, a, pm) : S.Control.is(m, 34, _); Fb.told(m, 34, b, {==})), Fb.read(m, 35, 0, b, {==}, e))

def told.of(+m: Mm.Buffers, +p: U32, +b: Lo.Big(m), +pm: F.Pages(m, 1, p), t: Yes(Su.Told(m))) -> K.P2(S.Control.is(m, 34, p), S.Control.is(m, 35, 0)):
  told.two(m, p, b, pm, Fb.told.pages(Mm.Buffers.at(m, 1), m, Sv.Spirv.control(m, 34), Sv.Spirv.control(m, 35), {==}, t))

def said.is(+p: U32, +x: U32, +m: Mm.Buffers, +v: Mm.Buffers, +m4: S.Control.is(m, 34, p), +v0: S.Control.is(v, 0, 0), h: Kp.Said(p, x, m, v)) -> S.Control.is(v, 34, Kp.Max(p, x)):
  match h:
    case Inl{w}:
      Fb.wants.not(S.Control.is(v, 34, Kp.Max(p, x)), v, v0, w)
    case Inr{Inl{e}}:
      K.ft(S.Control.is(v, 34, Kp.Max(p, x)), Equal.trans(Bool, True{}, U32.is_eq(Sv.Spirv.control(m, 34), p), False{}, (%Equal.sym(U32, Sv.Spirv.control(m, 34), p, Lo.control(m, 34, p, m4)) : {True{} == U32.is_eq(_, p) : Bool}; Equal.sym(Bool, U32.is_eq(p, p), True{}, Q.eq.same(p))), e))
    case Inr{Inr{e}}:
      e

def all.pages(+p: U32, +q: U32, +q0: U32, +l: Yes(U32.is_le(p, q)), +lq: Yes(U32.is_le(q0, q)), e: Sa.Alt({q == q0 : U32}, {p == q : U32})) -> {Kp.Max(p, q0) == q : U32}:
  match e:
    case Inl{+f}:
      %f : {Kp.Max(p, _) == q : U32}
      Kp.max.right(p, q, l)
    case Inr{+f}:
      max.same(p, q, q0, lq, f)

def looks.in(b: Bool, +two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +us: Tr.Vs(), +m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +q0: U32, +x: U32, +h0: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +lx: Yes(U32.is_le(x, q0)), +eb: {Su.Blind(us, m) == b : Bool}, +eh: {Md.Has.host(most) == True{} : Bool}, +eg: Yes(Md.Gives(most)), +el: Yes(Su.Looks(us, m)), +ez: {Su.Given(m, Su.Gift(m, b, Rest(h0, q0, x, c, qs)), most) == z : Mm.Buffers}, +bn: Fn.Near(two, n, waits, hs, m, v), +v0: S.Control.is(v, 0, 0), sp: K.P2(F.Size.same(m, v, 2), Fb.Rel38(m, v)), +p: U32, +q: U32, +pm: F.Pages(m, 1, p), +pv: F.Pages(v, 1, q), +lp: Yes(U32.is_le(p, q)), +lq: Yes(U32.is_le(q0, q)), +e: Sa.Alt({q == q0 : U32}, {p == q : U32}), lt: Kp.Late(waits, p, q, m), sd: Kp.Said(p, x, m, v), to: K.P2(S.Control.is(m, 34, p), S.Control.is(m, 35, 0)),
  +ru: Fo.Rule(two, most, waits, us, z, ws, m2), +my: Kp.May(waits, us, z), +dry: Fb.Dry(us, z, ws, m2)) -> Out(True{}, two, most, n, hs, us, z, v, ws, m2, q0, x):
  match b:
    case True{}:
      (+s2, +h8) = sp
      (+m4, +m5) = to
      +bg = {Fo.big.m(two, n, waits, hs, m, v, bn) : Lo.Big(m)}
      +eq = {all.pages(p, q, q0, lp, lq, e) : {Kp.Max(p, q0) == q : U32}}
      +hz = {(%ez : Fh.Hatted(two, m, _, q); (%eq : Fh.Hatted(two, m, Su.Given(m, Su.Gift(m, True{}, Rest(h0, q0, x, c, qs)), most), _); hatted(True{}, two, most, m, p, h0, q0, x, c, qs, eg, bg, pm, m4, m5, (%Equal.sym(U32, Kp.Max(p, q0), q, eq) : Yes(U32.is_lt(_, 65536)); Kp.lt.of(v, 1, q, pv))))) : Fh.Hatted(two, m, z, q)}
      asks.in(two, most, n, waits, hs, us, m, z, v, ws, m2, q0, x, h0, c, qs, lx, eh, eg, bn, v0, q, pv, lq, Fo.near.zero(two, n, waits, hs, m, v, bn), hz, Ft.hat.two(two, m, z, v, q, hz, s2, h8), ru, dry,
        ask.up(two, most, us, m, z, ws, m2, Su.Gift(m, True{}, Rest(h0, q0, x, c, qs)), p, q, ez, bg, lp, pm, hz, Fo.rule.run(two, most, waits, us, z, ws, m2, ru), blind.parts(us, m, eb)))
    case False{}:
      (+s2, +h8) = sp
      (+m4, +m5) = to
      +bg = {Fo.big.m(two, n, waits, hs, m, v, bn) : Lo.Big(m)}
      +y = Kp.Max(p, x)
      +ly = {Kp.max.le(p, x, q, lp, Od.le.trans(x, q0, q, lx, lq)) : Yes(U32.is_le(y, q))}
      +hz = {(%ez : Fh.Hatted(two, m, _, y); hatted(False{}, two, most, m, p, h0, q0, x, c, qs, eg, bg, pm, m4, m5, Q.le.lt.trans(y, q, 65536, ly, Kp.lt.of(v, 1, q, pv)))) : Fh.Hatted(two, m, z, y)}
      calm.in(two, most, n, waits, hs, us, m, z, v, ws, m2, q0, x, h0, c, qs, lx, eh, eg, bn, v0, p, q, pv, lp, lq, e, lt, said.is(p, x, m, v, m4, v0, sd), Fo.near.zero(two, n, waits, hs, m, v, bn), hz, Ft.hat.two(two, m, z, v, y, hz, s2, h8), ru, my,
        +a => no.blind(two, most, us, m, z, ws, m2, Su.Gift(m, False{}, Rest(h0, q0, x, c, qs)), p, y, ez, bg, Kp.max.ge(p, x), pm, hz, el, dry, eb, a))

def looks(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +us: Tr.Vs(), +m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +q0: U32, +x: U32, +h0: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +lx: Yes(U32.is_le(x, q0)), +eh: {Md.Has.host(most) == True{} : Bool}, +eg: Yes(Md.Gives(most)), +el: Yes(Su.Looks(us, m)), +ez: {Su.Given(m, Su.Gift(m, Su.Blind(us, m), Rest(h0, q0, x, c, qs)), most) == z : Mm.Buffers}, +bn: Fn.Near(two, n, waits, hs, m, v), +v0: S.Control.is(v, 0, 0), +pg: F.Pages.like(True{}, m, v), ru: Fo.Rule(two, most, waits, us, z, ws, m2), +run: Fb.Turned(us, z, ws, m2), +my: Kp.May(waits, us, z), t: K.P2(Yes(Su.Told(m)), Yes(Su.Turn.dry(us, z, most))), h: Kp.Keeps(q0, x, waits, m, v)) -> Out(True{}, two, most, n, hs, us, z, v, ws, m2, q0, x):
  (+a, +b) = t
  (+p, h1) = h
  (+q, h2) = h1
  (pp, h3) = h2
  (+pm, +pv) = pp
  (ll, h4) = h3
  (+lp, +lq) = ll
  (+e, h5) = h4
  (lt, sd) = h5
  looks.in(Su.Blind(us, m), two, most, n, waits, hs, us, m, z, v, ws, m2, q0, x, h0, c, qs, lx, {==}, eh, eg, el, ez, bn, v0, Fo.like.parts(m, v, pg), p, q, pm, pv, lp, lq, e, lt, sd, told.of(m, p, Fo.big.m(two, n, waits, hs, m, v, bn), pm, a), ru, my, Fo.dry.of(us, z, ws, m2, most, run, eg, b))

# One that does not look
# ----------------------

def quiet.ahead(+q0: U32, +x: U32, +waits: Bool, +us: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +my: Kp.May(waits, us, z), h: Kp.Keeps(q0, x, waits, z, v)) -> Sigma<&2, &2, U32, p => Sigma<&2, &2, U32, q => Kp.Ahead(q0, x, us, z, v, p, q)>>:
  (+p, h1) = h
  (+q, h2) = h1
  (pp, h3) = h2
  (ll, h4) = h3
  (e, h5) = h4
  (lt, sd) = h5
  (p, (q, (pp, (ll, (e, open.with(us, z, v, x, p, q, sd, Kp.write(waits, us, z, p, q, lt, my)))))))

def quiet(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +us: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +q0: U32, +x: U32, +lx: Yes(U32.is_le(x, q0)), +bn: Fn.Near(two, n, waits, hs, z, v), +v0: S.Control.is(v, 0, 0), +run: Fb.Turned(us, z, ws, m2), h: Sigma<&2, &2, U32, p => Sigma<&2, &2, U32, q => Kp.Ahead(q0, x, us, z, v, p, q)>>, o: Fo.Out(True{}, two, most, n, hs, us, z, v, ws, m2)) -> Out(True{}, two, most, n, hs, us, z, v, ws, m2, q0, x):
  (+p, h1) = h
  (+q, h2) = h1
  with.keeps(two, most, n, hs, us, z, v, ws, m2, q0, x, lx, Fo.big.m(two, n, waits, hs, z, v, bn), v0, run, p, q, h2, o)

def no.host(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +us: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +q0: U32, +x: U32, o: Fo.Out(False{}, two, most, n, hs, us, z, v, ws, m2)) -> Out(False{}, two, most, n, hs, us, z, v, ws, m2, q0, x):
  (z0, o1) = o
  (+u, o2) = o1
  (rv, o3) = o2
  (te, o4) = o3
  (sm, sg) = o4
  (z0, (u, (rv, (te, (sm, (sg, Unit{}))))))

# LEMMA
def late.if(gv: Bool, lk: Bool, +two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +us: Tr.Vs(), +m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +q0: U32, +x: U32, +h0: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +lx: Yes(U32.is_le(x, q0)), +eg: {Md.Gives(most) == gv : Bool}, +el: {Su.Looks(us, m) == lk : Bool}, +eh: {Md.Has.host(most) == gv : Bool}, +ez: {Su.Turn.sees(us, m, Rest(h0, q0, x, c, qs), most) == z : Mm.Buffers}, +bn: Fn.Near(two, n, waits, hs, m, v), +v0: S.Control.is(v, 0, 0), +pg: F.Pages.like(gv, m, v), +ru: Fo.Rule(two, most, waits, us, z, ws, m2), +my: Kp.May(waits, us, z), +fit: Yes(Su.Turn.told(us, m, z, most)), +h: Inv(gv, q0, x, waits, m, v)) -> Out(gv, two, most, n, hs, us, z, v, ws, m2, q0, x):
  match gv lk:
    case True{} True{}:
      looks(two, most, n, waits, hs, us, m, z, v, ws, m2, q0, x, h0, c, qs, lx, eh, eg, el, Equal.trans(Mm.Buffers, Su.Given(m, Su.Gift(m, Su.Blind(us, m), Rest(h0, q0, x, c, qs)), most), Su.Turn.sees(us, m, Rest(h0, q0, x, c, qs), most), z, Ft.sees.yes(us, m, Rest(h0, q0, x, c, qs), most, el, eg), ez), bn, v0, pg, ru, Fo.rule.run(two, most, waits, us, z, ws, m2, ru), my,
        Fo.told.of(Su.Looks(us, m), Md.Gives(most), Su.Told(m), Pg.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z)), Su.Turn.dry(us, z, most), el, eg, fit), h)
    case True{} False{}:
      +e = {Equal.trans(Mm.Buffers, m, Su.Turn.sees(us, m, Rest(h0, q0, x, c, qs), most), z, Ft.sees.no(us, m, Rest(h0, q0, x, c, qs), most, el), ez) : {m == z : Mm.Buffers}}
      +pz = {(%e : F.Pages.like(True{}, _, v); pg) : F.Pages.like(True{}, z, v)}
      +bz = {(%e : Fn.Near(two, n, waits, hs, _, v); bn) : Fn.Near(two, n, waits, hs, z, v)}
      +run = {Fo.rule.run(two, most, waits, us, z, ws, m2, ru) : Fb.Turned(us, z, ws, m2)}
      quiet(two, most, n, waits, hs, us, z, v, ws, m2, q0, x, lx, bz, v0, run, quiet.ahead(q0, x, waits, us, z, v, my, (%e : Kp.Keeps(q0, x, waits, _, v); h)),
        Fo.quiet(two, most, n, waits, hs, us, z, v, ws, m2, eh, eg, bz, v0, pz, Fo.like.parts(z, v, pz), ru, run, Fo.or.offs(Ls.Touches.pages(F.Turn.touches(us, z)), Su.Asks(us, z), (%e : Off(Su.Looks(us, _)); el))))
    case False{} _:
      +e = {Equal.trans(Mm.Buffers, m, Su.Turn.sees(us, m, Rest(h0, q0, x, c, qs), most), z, Fo.sees.bare(us, m, Rest(h0, q0, x, c, qs), most, eg), ez) : {m == z : Mm.Buffers}}
      no.host(two, most, n, hs, us, z, v, ws, m2, q0, x, Fo.bare(two, most, n, waits, hs, us, z, v, ws, m2, eh, (%e : Fn.Near(two, n, waits, hs, _, v); bn), (%e : F.Pages.like(False{}, _, v); pg), ru))

def late(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +us: Tr.Vs(), +m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +q0: U32, +x: U32, +h0: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +lx: Yes(U32.is_le(x, q0)), ep: Off(Md.Plain(most)), +ez: {Su.Turn.sees(us, m, Rest(h0, q0, x, c, qs), most) == z : Mm.Buffers}, +bn: Fn.Near(two, n, waits, hs, m, v), +v0: S.Control.is(v, 0, 0), +pg: F.Pages.like(Md.Has.host(most), m, v), +ru: Fo.Rule(two, most, waits, us, z, ws, m2), +my: Kp.May(waits, us, z), +fit: Yes(Su.Turn.told(us, m, z, most)), +h: Inv(Md.Has.host(most), q0, x, waits, m, v)) -> Out(Md.Has.host(most), two, most, n, hs, us, z, v, ws, m2, q0, x):
  +eh = {Fo.host.is(most, Md.Gives(most), ep, {==}) : {Md.Has.host(most) == Md.Gives(most) : Bool}}
  %Equal.sym(Bool, Md.Has.host(most), Md.Gives(most), eh) : Out(_, two, most, n, hs, us, z, v, ws, m2, q0, x)
  late.if(Md.Gives(most), Su.Looks(us, m), two, most, n, waits, hs, us, m, z, v, ws, m2, q0, x, h0, c, qs, lx, {==}, {==}, eh, ez, bn, v0, (%eh : F.Pages.like(_, m, v); pg), ru, my, fit, (%eh : Inv(_, q0, x, waits, m, v); h))
