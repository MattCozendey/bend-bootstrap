# A turn with the cells keeps the rule of the host
# ================================================
#
# Mark.may of ../../Machine/proofs/host/mark.bend asks two things of a turn at a mark. LEMMA touches: it touches no word of control that the host writes, and none that says how many pages there are. LEMMA kept: a word of the memory that the
# rule does not let be written is as it was, when the places that the turn writes (Bm.Fn.writes) are allowed.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32.bend as Us
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/dispatch.bend as Di
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/passes_step.bend as Ps
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/note_code.bend as Nc
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/known_touches.bend as Kt
import ../../Machine/proofs/bulk_touched.bend as Bt
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_own_view.bend as O
import ./lanes_own_notes.bend as On
import ./lanes_scan_view.bend as Sv
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/sure.bend as Su
import ../../Machine/proofs/passes_count.bend as Pc
import ./lanes_mark_step.bend as Ms
import ./lanes_bulk_touches.bend as Tt
import ./lanes_bulk_fn.bend as Bf
import ./lanes_mark_rounds.bend as Mr
import ../../Link/proofs/scan_spec.bend as Sp
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/writes.bend as W
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Machine/proofs/may.bend as My
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Nn

# The words of control
# --------------------

# of the fixed words only 16 to 33
def Zones() -> Kt.Zones():
  [Kt.Zone.cells{}, Kt.Zone{Nil{}, 16, 18}, Kt.Zone{[3], 0, 8}, Kt.Zone{[4], 96, 4}]

def fair.slide() -> Bt.Fair(1, Zones()):
  {==}

def fair.scan() -> Bt.Fair(2, Zones()):
  {==}

def May(+i: U32) -> Data:
  {(U32.is_le(16, i) && Bool.not(My.Among([34, 38, 46, 47, 48, 49], i))) == True{} : Bool}

def all(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n++p:
      (U32.is_le(16, U32.add(Gr.U(p), 16)) && Bool.not(My.Among([34, 38, 46, 47, 48, 49], U32.add(Gr.U(p), 16)))) && all(p)

def all.ok() -> {all(18n) == True{} : Bool}:
  {==}

def all.if(b: Bool, +n: Nat, +p: Nat, e: {Nat.is_eq(p, n) == b : Bool}, +l: {Nat.is_lt(p, 1n+n) == True{} : Bool}, a: May(U32.add(Gr.U(n), 16)), next: {Nat.is_lt(p, n) == True{} : Bool} -> May(U32.add(Gr.U(p), 16))) -> May(U32.add(Gr.U(p), 16)):
  match b:
    case True{}:
      %Equal.sym(Nat, p, n, K.eq.nat(p, n, e)) : May(U32.add(Gr.U(_), 16))
      a
    case False{}:
      next(K.lt.before(p, n, l, e))

def all.at(n: Nat, +p: Nat, +h: {all(n) == True{} : Bool}, +l: {Nat.is_lt(p, n) == True{} : Bool}) -> May(U32.add(Gr.U(p), 16)):
  match n:
    case 0n:
      K.ft(May(U32.add(Gr.U(p), 16)), Equal.trans(Bool, True{}, Nat.is_lt(p, 0n), False{}, Equal.sym(Bool, Nat.is_lt(p, 0n), True{}, l), K.lt.none(p)))
    case 1n++m:
      +y = U32.is_le(16, U32.add(Gr.U(m), 16)) && Bool.not(My.Among([34, 38, 46, 47, 48, 49], U32.add(Gr.U(m), 16)))
      all.if(Nat.is_eq(p, m), m, p, {==}, l, K.and.l(y, all(m), h), g => all.at(m, p, K.and.r(y, all(m), h), g))

# one of the words 16 to 33
def small(+d: U32, +l: Kt.Yes(U32.is_lt(U32.sub(d, 16), 18))) -> May(d):
  +x = U32.sub(d, 16)
  %Gr.back(d, 16) : May(_)
  %Equal.sym(U32, x, Gr.U(U32.to_nat(x)), Tt.to.u(x)) : May(U32.add(_, 16))
  all.at(18n, U32.to_nat(x), all.ok(), K.le.lt(U32.to_nat(x), 18n, Di.less.nat(x, 18, l)))

# the word n, past 49
def one(+n: Nat, +k: Nat, +f: Pc.Fits(n), +fk: Pc.Fits(k), +l: Li.Le(1n+k, n)) -> {U32.is_eq(Gr.U(k), Gr.U(n)) == False{} : Bool}:
  Su.other.word(k, n, fk, f, K.lt.ne(k, n, K.le.lt(k, n, l)))

def far(+n: Nat, +f: Pc.Fits(n), +l: Li.Le(50n, n)) -> May(Gr.U(n)):
  +i = Gr.U(n)
  +low = {K.trans3(Bool, U32.is_le(16, i), Nat.is_le(16n, U32.to_nat(i)), Nat.is_le(16n, n), True{}, Nn.le.to(16, i), Equal.cong(Nat, Bool, z => Nat.is_le(16n, z), U32.to_nat(i), n, Pc.to.u(n, f)), K.le.trans(16n, 50n, n, {==}, l)) : {U32.is_le(16, i) == True{} : Bool}}
  %Equal.sym(Bool, U32.is_le(16, i), True{}, low) : {(_ && Bool.not(My.Among([34, 38, 46, 47, 48, 49], i))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(34, i), False{}, one(n, 34n, f, {==}, K.le.trans(35n, 50n, n, {==}, l))) : {Bool.not(_ || My.Among([38, 46, 47, 48, 49], i)) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(38, i), False{}, one(n, 38n, f, {==}, K.le.trans(39n, 50n, n, {==}, l))) : {Bool.not(_ || My.Among([46, 47, 48, 49], i)) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(46, i), False{}, one(n, 46n, f, {==}, K.le.trans(47n, 50n, n, {==}, l))) : {Bool.not(_ || My.Among([47, 48, 49], i)) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(47, i), False{}, one(n, 47n, f, {==}, K.le.trans(48n, 50n, n, {==}, l))) : {Bool.not(_ || My.Among([48, 49], i)) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(48, i), False{}, one(n, 48n, f, {==}, K.le.trans(49n, 50n, n, {==}, l))) : {Bool.not(_ || My.Among([49], i)) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(49, i), False{}, one(n, 49n, f, {==}, l)) : {Bool.not(_ || False{}) == True{} : Bool}
  {==}

# the lane is a slice of control, and its frames start behind the word 64
def Wide(+g: Nat, +two: Nat) -> Data:
  Gc.And(Li.Le(56n, g), Pc.Fits(Nat.add(Sl.Slice.links(two), 100n)))

def past(+n: Nat, +two: Nat, +i: U32, +f: Pc.Fits(Nat.add(Sl.Slice.links(two), 100n)), +l: Li.Le(50n, n), +u: Li.Le(n, Nat.add(Sl.Slice.links(two), 100n)), e: {i == Gr.U(n) : U32}) -> May(i):
  %Equal.sym(U32, i, Gr.U(n), e) : May(_)
  far(n, Nm.fits.le(Nu.n32(), n, Nat.add(Sl.Slice.links(two), 100n), u, f), l)

def local.low(+g: Nat, +p: Nat, +a: Li.Le(56n, g)) -> Li.Le(50n, Nat.add(Tt.First(g), p)):
  Li.le([g, p], [Li.Two{Li.E.k{56n}, Li.E.v{0n}}], Li.E.k{50n}, Li.E.a{Li.E.a{Li.E.k{16n}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Li.E.v{1n}}, (a, Unit{}), {==})

def local.high(+g: Nat, +p: Nat, +two: Nat, +r: Li.Le(Nat.add(Nat.add(g, g), 8n), Nat.add(112n, Nat.mul(32n, two))), +q: Li.Le(1n+p, 8n)) -> Li.Le(Nat.add(Tt.First(g), p), Nat.add(Sl.Slice.links(two), 100n)):
  Li.le([g, p, Nat.mul(32n, two)], [Li.Two{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.E.a{Li.E.k{112n}, Li.E.v{2n}}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{8n}}], Li.E.a{Li.E.a{Li.E.k{16n}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Li.E.v{1n}}, Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{2n}}, Li.E.k{100n}}, (r, (q, Unit{})), {==})

def local.is(+g: Nat, +i: U32, +d: U32, e: {i == U32.add(U32.add(Gr.U(Tt.First(g)), 0), d) : U32}) -> {i == Gr.U(Nat.add(Tt.First(g), U32.to_nat(U32.sub(d, 0)))) : U32}:
  +p = U32.to_nat(U32.sub(d, 0))
  K.trans3(U32, i, U32.add(U32.add(Gr.U(Tt.First(g)), 0), d), U32.add(Gr.U(Tt.First(g)), d), Gr.U(Nat.add(Tt.First(g), p)), e, Equal.cong(U32, U32, z => U32.add(z, d), U32.add(Gr.U(Tt.First(g)), 0), Gr.U(Tt.First(g)), Gr.zero(Gr.U(Tt.First(g)))),
    Equal.trans(U32, U32.add(Gr.U(Tt.First(g)), d), Gr.U(Nat.add(Nat.add(Tt.First(g), 0n), p)), Gr.U(Nat.add(Tt.First(g), p)), Tt.spot(Tt.First(g), 0n, d),
      Equal.cong(Nat, U32, z => Gr.U(Nat.add(z, p)), Nat.add(Tt.First(g), 0n), Tt.First(g), K.add.zero(Tt.First(g)))))

def may.local(+two: Nat, +g: Nat, +i: U32, +r: Tt.Room(g, two), +w: Wide(g, two), +d: U32, +l: Kt.Yes(U32.is_lt(U32.sub(d, 0), 8)), e: {i == U32.add(U32.add(Gr.U(Tt.First(g)), 0), d) : U32}) -> May(i):
  (+a, +f) = w
  +p = U32.to_nat(U32.sub(d, 0))
  past(Nat.add(Tt.First(g), p), two, i, f, local.low(g, p, a), local.high(g, p, two, r, Di.less.nat(U32.sub(d, 0), 8, l)), local.is(g, i, d, e))

def may.scan(+two: Nat, +i: U32, +f: Pc.Fits(Nat.add(Sl.Slice.links(two), 100n)), +d: U32, +l: Kt.Yes(U32.is_lt(U32.sub(d, 96), 4)), e: {i == U32.add(U32.add(Gr.U(Sl.Slice.links(two)), 0), d) : U32}) -> May(i):
  +p = U32.to_nat(U32.sub(d, 96))
  +t = Sl.Slice.links(two)
  past(Nat.add(Nat.add(t, 96n), p), two, i, f,
    Li.le([Nat.mul(32n, two), p], Nil{}, Li.E.k{50n}, Li.E.a{Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{0n}}, Li.E.k{96n}}, Li.E.v{1n}}, Unit{}, {==}),
    Li.le([Nat.mul(32n, two), p], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{4n}}], Li.E.a{Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{0n}}, Li.E.k{96n}}, Li.E.v{1n}}, Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{0n}}, Li.E.k{100n}}, (Di.less.nat(U32.sub(d, 96), 4, l), Unit{}), {==}),
    K.trans3(U32, i, U32.add(U32.add(Gr.U(t), 0), d), U32.add(Gr.U(t), d), Gr.U(Nat.add(Nat.add(t, 96n), p)), e, Equal.cong(U32, U32, z => U32.add(z, d), U32.add(Gr.U(t), 0), Gr.U(t), Gr.zero(Gr.U(t))), Tt.spot(t, 96n, d)))

def may.control(+pc: U32, +g: Nat, +two: Nat, +i: U32, +r: Tt.Room(g, two), +w: Wide(g, two), +f: Pc.Fits(Nat.add(Sl.Slice.links(two), 100n)), h: Kt.Placed(Zones(), Tt.Words(pc, g, two), i)) -> May(i):
  match h:
    case Inl{Tuple{+d, Tuple{+l, +e}}}:
      %Equal.sym(U32, i, d, Equal.trans(U32, i, U32.add(0, d), d, e, Gr.zero.l(d))) : May(_)
      small(d, l)
    case Inr{Inl{Tuple{+d, Tuple{+l, +e}}}}:
      may.local(two, g, i, r, w, d, l, e)
    case Inr{Inr{Inl{Tuple{+d, Tuple{+l, +e}}}}}:
      may.scan(two, i, f, d, l, e)
    case Inr{Inr{Inr{z}}}:
      Empty.absurd(May(i), z)

def fit.of(+g: Nat, +two: Nat, w: Wide(g, two)) -> Pc.Fits(Nat.add(Sl.Slice.links(two), 100n)):
  (_, f) = w
  f

def true.and(a: Bool, +b: Bool, h: {a == True{} : Bool}, g: {b == True{} : Bool}) -> {(a && b) == True{} : Bool}:
  K.and.i(a, b, h, g)

def touch.at(+b: U32, +i: U32, +n: U32, e: {b == n : U32}, h: {(Bool.not(U32.is_eq(n, 0)) || (U32.is_le(16, i) && Bool.not(My.Among([34, 38, 46, 47, 48, 49], i)))) == True{} : Bool}) -> {Mk.Touch.may(T.Touch{True{}, b, i}) == True{} : Bool}:
  %Equal.sym(U32, b, n, e) : {(Bool.not(U32.is_eq(_, 0)) || (U32.is_le(16, i) && Bool.not(My.Among([34, 38, 46, 47, 48, 49], i)))) == True{} : Bool}
  h

def touches.may(ts: T.Touches(), +pc: U32, +g: Nat, +two: Nat, +r: Tt.Room(g, two), +w: Wide(g, two), h: Kt.All(ts, Zones(), Tt.Words(pc, g, two))) -> {Mk.Touches.may(ts) == True{} : Bool}:
  match ts h:
    case Nil{} _:
      {==}
    case Con{T.Touch{_, +b, +i}, +rest} Tuple{Inl{Tuple{e, _}}, q}:
      true.and(Mk.Touch.may(T.Touch{True{}, b, i}), Mk.Touches.may(rest), touch.at(b, i, 1, e, {==}), touches.may(rest, pc, g, two, r, w, q))
    case Con{T.Touch{_, +b, +i}, +rest} Tuple{Inr{Inl{e}}, q}:
      true.and(Mk.Touch.may(T.Touch{True{}, b, i}), Mk.Touches.may(rest), touch.at(b, i, 3, e, {==}), touches.may(rest, pc, g, two, r, w, q))
    case Con{T.Touch{_, +b, +i}, +rest} Tuple{Inr{Inr{Tuple{e, p}}}, q}:
      true.and(Mk.Touch.may(T.Touch{True{}, b, i}), Mk.Touches.may(rest), touch.at(b, i, 0, e, may.control(pc, g, two, i, r, w, fit.of(g, two, w), p)), touches.may(rest, pc, g, two, r, w, q))

# LEMMA: k is 1 (Rt.slide) or 2 (Rt.scan)
def touches(+zs: Gt.Vars(), +m: Mm.Buffers, +pc: U32, +g: Nat, +two: Nat, +k: U32, +f: La.Fits(zs), +h: Tt.Has(zs, pc, g, two), +c: Tt.Code(m, pc, k), +r: Tt.Room(g, two), +w: Wide(g, two), +fair: Bt.Fair(k, Zones())) -> {Mk.Touches.may(T.Code.touches(G.Group.turn(), 0, 0, 0, zs, m)) == True{} : Bool}:
  touches.may(T.Code.touches(G.Group.turn(), 0, 0, 0, zs, m), pc, g, two, r, w,
    Kt.code(G.Group.turn(), Bt.Vars(), Nil{}, Nil{}, Bt.Side(k), Zones(), 0, 0, 0, zs, m, Tt.Words(pc, g, two), fair, Tt.vars(zs, pc, g, two, f, h), Unit{}, Unit{}, Tt.side(m, pc, g, two, k, c)))

# The words of the memory
# -----------------------

def same.refl(x: Maybe<&2, U32>) -> {Mk.Same(x, x) == True{} : Bool}:
  match x:
    case Some{+a}:
      Q.eq.same(a)
    case None{}:
      {==}

def half.if(b: Bool, +k: Nat, +s: U32, +m: Mm.Buffers, +u: Mm.Buffers, +e: {Nat.is_lt(k, U32.to_nat(s)) == b : Bool}, h: {Nat.is_lt(k, U32.to_nat(s)) == True{} : Bool} -> {Me.Read(u, 1, Gr.U(k)) == Me.Read(m, 1, Gr.U(k)) : Maybe<&2, U32>}) -> {Mk.Half.kept(k, U32.to_nat(s), m, u) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, Nat.is_lt(k, U32.to_nat(s)), True{}, e) : {(Bool.not(_) || Mk.Same(Me.Read(u, 1, Gr.U(k)), Me.Read(m, 1, Gr.U(k)))) == True{} : Bool}
      %Equal.sym(Maybe<&2, U32>, Me.Read(u, 1, Gr.U(k)), Me.Read(m, 1, Gr.U(k)), h(e)) : {Mk.Same(_, Me.Read(m, 1, Gr.U(k))) == True{} : Bool}
      same.refl(Me.Read(m, 1, Gr.U(k)))
    case False{}:
      %Equal.sym(Bool, Nat.is_lt(k, U32.to_nat(s)), False{}, e) : {(Bool.not(_) || Mk.Same(Me.Read(u, 1, Gr.U(k)), Me.Read(m, 1, Gr.U(k)))) == True{} : Bool}
      {==}

# a word that may not be written is in no place that may
def less.of(+x: Nat, +p: Nat, l: Li.Le(x, p), e: {Nat.is_eq(p, x) == False{} : Bool}) -> Li.Le(1n+x, p):
  K.lt.le(x, p, K.lt.before(x, p, K.le.lt(x, 1n+p, K.le.both(x, p, l)), Equal.trans(Bool, Nat.is_eq(x, p), Nat.is_eq(p, x), False{}, Q.neq.sym(x, p), e)))

def Away(+p: Nat, +a: Nat, +n: Nat) -> Data:
  Gc.Alt(Li.Le(1n+p, a), Li.Le(Nat.add(n, a), p))

def away.more(+p: Nat, +a: Nat, +n: Nat, b: Bool, e: {Nat.is_eq(p, Nat.add(n, a)) == b : Bool}, +zo: Ck.Rule, +x: {Ck.Put.ok(zo, p) == False{} : Bool}, +o: {Ck.Put.ok(zo, Nat.add(n, a)) == True{} : Bool}, h: Away(p, a, n)) -> Away(p, a, 1n+n):
  match b h:
    case True{} _:
      K.ft(Away(p, a, 1n+n), Equal.trans(Bool, True{}, Ck.Put.ok(zo, p), False{}, Equal.sym(Bool, Ck.Put.ok(zo, p), True{}, (%Equal.sym(Nat, p, Nat.add(n, a), K.eq.nat(p, Nat.add(n, a), e)) : {Ck.Put.ok(zo, _) == True{} : Bool}; o)), x))
    case False{} Inl{l}:
      Inl{l}
    case False{} Inr{l}:
      Inr{less.of(Nat.add(n, a), p, l, e)}

def away.zero(b: Bool, +p: Nat, +a: Nat, e: {Nat.is_lt(p, a) == b : Bool}) -> Away(p, a, 0n):
  match b:
    case True{}:
      Inl{K.lt.le(p, a, e)}
    case False{}:
      Inr{K.lt.not(p, a, e)}

def away(n: Nat, +p: Nat, +a: Nat, +zo: Ck.Rule, +x: {Ck.Put.ok(zo, p) == False{} : Bool}, +h: {Ck.Puts.ok(zo, a, n) == True{} : Bool}) -> Away(p, a, n):
  match n:
    case 0n:
      away.zero(Nat.is_lt(p, a), p, a, {==})
    case 1n++q:
      away.more(p, a, q, Nat.is_eq(p, Nat.add(q, a)), {==}, zo, x, K.and.l(Ck.Put.ok(zo, Nat.add(q, a)), Ck.Puts.ok(zo, a, q), h), away(q, p, a, zo, x, K.and.r(Ck.Put.ok(zo, Nat.add(q, a)), Ck.Puts.ok(zo, a, q), h)))

# the halves of the word p: d is 0 or 1
def off.low(+p: Nat, +d: Nat, +a: Nat, +d1: Li.Le(d, 1n), +l: Li.Le(1n+p, a)) -> Li.Le(1n+Nat.add(d, Nat.add(p, p)), Nat.double(a)):
  %Equal.sym(Nat, Nat.double(a), Nat.add(a, a), Q.twice(a)) : Li.Le(1n+Nat.add(d, Nat.add(p, p)), _)
  Li.le([p, d, a], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}}, Li.Two{Li.E.v{1n}, Li.E.k{1n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}}, Li.E.a{Li.E.v{2n}, Li.E.v{2n}}, (l, (l, (d1, Unit{}))), {==})

def off.high(+p: Nat, +d: Nat, +e: Nat, +l: Li.Le(e, p)) -> Li.Le(Nat.double(e), Nat.add(d, Nat.add(p, p))):
  %Equal.sym(Nat, Nat.double(e), Nat.add(e, e), Q.twice(e)) : Li.Le(_, Nat.add(d, Nat.add(p, p)))
  Li.le([p, d, e], [Li.Two{Li.E.v{2n}, Li.E.v{0n}}, Li.Two{Li.E.v{2n}, Li.E.v{0n}}], Li.E.a{Li.E.v{2n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, (l, (l, Unit{})), {==})

def half.off(+p: Nat, +d: Nat, +a: Nat, +n: Nat, +o: U32, +e: {U32.to_nat(o) == Nat.add(d, Nat.add(p, p)) : Nat}, +d1: Li.Le(d, 1n), h: Away(p, a, n)) -> Sp.Off(o, a, Nat.add(n, a)):
  match h:
    case Inl{+l}:
      Inl{K.le.trans(1n+U32.to_nat(o), 1n+Nat.add(d, Nat.add(p, p)), Nat.double(a), Mr.le.eq(U32.to_nat(o), Nat.add(d, Nat.add(p, p)), e), off.low(p, d, a, d1, l))}
    case Inr{+l}:
      Inr{K.le.trans(Nat.double(Nat.add(n, a)), Nat.add(d, Nat.add(p, p)), U32.to_nat(o), off.high(p, d, Nat.add(n, a), l), Mr.le.eq(Nat.add(d, Nat.add(p, p)), U32.to_nat(o), Equal.sym(Nat, U32.to_nat(o), Nat.add(d, Nat.add(p, p)), e)))}

def all.off(ps: List<&2, Gc.Spot>, +p: Nat, +d: Nat, +o: U32, +e: {U32.to_nat(o) == Nat.add(d, Nat.add(p, p)) : Nat}, +d1: Li.Le(d, 1n), +zo: Ck.Rule, +x: {Ck.Put.ok(zo, p) == False{} : Bool}, +h: {Ck.Spots.ok(zo, ps) == True{} : Bool}) -> Bf.Off.all(ps, o):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +r}:
      (half.off(p, d, a, n, o, e, d1, away(n, p, a, zo, x, K.and.l(Ck.Puts.ok(zo, a, n), Ck.Spots.ok(zo, r), h))), all.off(r, p, d, o, e, d1, zo, x, K.and.r(Ck.Puts.ok(zo, a, n), Ck.Spots.ok(zo, r), h)))

def half.fits(+k: Nat, +s: U32, h: {Nat.is_lt(k, U32.to_nat(s)) == True{} : Bool}) -> {U32.to_nat(Gr.U(k)) == k : Nat}:
  Pc.to.u(k, Nm.fits.le(Nu.n32(), k, U32.to_nat(s), K.lt.weak(k, U32.to_nat(s), h), Fn.to.fits(s)))

def half(+p: Nat, +d: Nat, +d1: Li.Le(d, 1n), +ps: List<&2, Gc.Spot>, +two: Nat, +fp: Nat, +n: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +s: U32, +zo: Ck.Rule, +x: {Ck.Put.ok(zo, p) == False{} : Bool}, +h: {Ck.Spots.ok(zo, ps) == True{} : Bool}, k: Bf.Keeps(ps, two, fp, n, m, u)) -> {Mk.Half.kept(Nat.add(d, Nat.add(p, p)), U32.to_nat(s), m, u) == True{} : Bool}:
  +o = Nat.add(d, Nat.add(p, p))
  half.if(Nat.is_lt(o, U32.to_nat(s)), o, s, m, u, {==}, +l => k(1)(Gr.U(o))(all.off(ps, p, d, Gr.U(o), half.fits(o, s, l), d1, zo, x, h)))

# a half word that is not kept
def Lost(+zo: Ck.Rule, +size: Nat, +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Hp.Ex(Nat, p => Hp.Ex(Nat, d => Gc.And(Li.Le(d, 1n), Gc.And({Ck.Put.ok(zo, p) == False{} : Bool}, {Mk.Half.kept(Nat.add(d, Nat.add(p, p)), size, m, u) == False{} : Bool}))))

def lost.if(a: Bool, b: Bool, c: Bool, +p: Nat, +zo: Ck.Rule, +size: Nat, +m: Mm.Buffers, +u: Mm.Buffers, ea: {Ck.Put.ok(zo, p) == a : Bool}, eb: {Mk.Half.kept(Nat.add(p, p), size, m, u) == b : Bool}, ec: {Mk.Half.kept(1n+Nat.add(p, p), size, m, u) == c : Bool}, next: {Mk.Words.kept(p, zo, size, m, u) == False{} : Bool} -> Lost(zo, size, m, u),
  h: {((a || (b && c)) && Mk.Words.kept(p, zo, size, m, u)) == False{} : Bool}) -> Lost(zo, size, m, u):
  match a b c ea eb ec h:
    case True{} _ _ _ _ _ g:
      next(g)
    case False{} True{} True{} _ _ _ g:
      next(g)
    case False{} False{} _ x y _ _:
      (p, (0n, ({==}, (x, y))))
    case False{} True{} False{} x _ y _:
      (p, (1n, ({==}, (x, y))))

def lost(n: Nat, +zo: Ck.Rule, +size: Nat, +m: Mm.Buffers, +u: Mm.Buffers, h: {Mk.Words.kept(n, zo, size, m, u) == False{} : Bool}) -> Lost(zo, size, m, u):
  match n:
    case 0n:
      K.ft(Lost(zo, size, m, u), h)
    case 1n++p:
      lost.if(Ck.Put.ok(zo, p), Mk.Half.kept(Nat.add(p, p), size, m, u), Mk.Half.kept(1n+Nat.add(p, p), size, m, u), p, zo, size, m, u, {==}, {==}, {==}, g => lost(p, zo, size, m, u, g), h)

def not.lost(+ps: List<&2, Gc.Spot>, +two: Nat, +fp: Nat, +n: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +s: U32, +zo: Ck.Rule, +h: {Ck.Spots.ok(zo, ps) == True{} : Bool}, k: Bf.Keeps(ps, two, fp, n, m, u), l: Lost(zo, U32.to_nat(s), m, u)) -> Empty:
  (+p, (+d, (d1, (x, y)))) = l
  K.ft(Empty, Equal.trans(Bool, True{}, Mk.Half.kept(Nat.add(d, Nat.add(p, p)), U32.to_nat(s), m, u), False{}, Equal.sym(Bool, Mk.Half.kept(Nat.add(d, Nat.add(p, p)), U32.to_nat(s), m, u), True{}, half(p, d, d1, ps, two, fp, n, m, u, s, zo, x, h, k)), y))

def kept.if(b: Bool, +ps: List<&2, Gc.Spot>, +two: Nat, +fp: Nat, +n: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +s: U32, +zo: Ck.Rule, +h: {Ck.Spots.ok(zo, ps) == True{} : Bool}, k: Bf.Keeps(ps, two, fp, n, m, u), +e: {Mk.Words.kept(U32.to_nat(s), zo, U32.to_nat(s), m, u) == b : Bool}) -> {Mk.Words.kept(U32.to_nat(s), zo, U32.to_nat(s), m, u) == True{} : Bool}:
  match b:
    case True{}:
      e
    case False{}:
      Empty.absurd({Mk.Words.kept(U32.to_nat(s), zo, U32.to_nat(s), m, u) == True{} : Bool}, not.lost(ps, two, fp, n, m, u, s, zo, h, k, lost(U32.to_nat(s), zo, U32.to_nat(s), m, u, e)))

def kept.at(x: Maybe<&2, U32>, +ps: List<&2, Gc.Spot>, +two: Nat, +fp: Nat, +n: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +zo: Ck.Rule, +h: {Ck.Spots.ok(zo, ps) == True{} : Bool}, k: Bf.Keeps(ps, two, fp, n, m, u)) -> {Mk.Words.kept(Mk.Size(x), zo, Mk.Size(x), m, u) == True{} : Bool}:
  match x:
    case Some{+s}:
      kept.if(Mk.Words.kept(U32.to_nat(s), zo, U32.to_nat(s), m, u), ps, two, fp, n, m, u, s, zo, h, k, {==})
    case None{}:
      {==}

# LEMMA
def kept(+ps: List<&2, Gc.Spot>, +two: Nat, +fp: Nat, +n: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +zo: Ck.Rule, +h: {Ck.Spots.ok(zo, ps) == True{} : Bool}, k: Bf.Keeps(ps, two, fp, n, m, u)) -> {Mk.Mem.kept(zo, m, u) == True{} : Bool}:
  kept.at(W.Size(m, 1), ps, two, fp, n, m, u, zo, h, k)
