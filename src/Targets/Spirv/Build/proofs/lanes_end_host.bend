# What the first lane tells the others and the host
# =================================================
#
# yb: the buffers when it has saved its words, z: after Owner.end. In the bank of the next dispatch stand the words of the epoch, the number of lanes and the pieces (N.Firsts), and the words 0, 3, 4 and 5 ask the host for memory or say
# for how many lanes there is work (N.Question.now).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/owner_text.bend as Tx
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_exact_word.bend as Xw
import ../../Machine/proofs/writes.bend as W
import ./lanes_lane.bend as L
import ./lanes_owner.bend as Ob
import ./lanes_end_first.bend as Fw
import ./lanes_end_ids.bend as Id
import ./lanes_end_move.bend as Em

def Vals.m(v: Fw.Vals) -> U32:
  match v:
    case Fw.Vals{m, _, _, _, _}:
      m

# b: the bank that the lane read. 2^c lanes take part
def Tells(+w: Fw.Words, +v: Fw.Vals, +two: Nat, +b: Bool, +c: Nat, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Gc.And(C.All(Fw.Cells(w), 0, Fw.Links(two), yb), Gc.And(Fw.Ended(w, v, two, b, c, cs, z, 2, 0), S.Link.is(yb, two, G.At.mode(), Vals.m(v))))

# The words for the others
# ------------------------

def Zero(+m: U32) -> Data:
  {U32.is_eq(m, G.Mode.many()) == False{} : Bool}

def word.none(+m: U32, +p: U32, +k: U32, +c: U32, +h: Zero(m)) -> {N.Pieces.word(m, p, k, c) == 0 : U32}:
  %Equal.sym(Bool, U32.is_eq(m, G.Mode.many()), False{}, h) : {Bool.pick(U32, _, U32.or(p, U32.or(U32.shln(k, 16n), U32.shln(c, 24n))), 0) == 0 : U32}
  {==}

# other names of the same words
def firsts.to(+z: Mm.Buffers, +two: Nat, +b: U32, +e: U32, +w: Nat, +m: U32, +p: U32, +k: U32, +c: U32, +m0: U32, +p0: U32, +k0: U32, +c0: U32, +no: Gc.Alt({m == m0 : U32}, Zero(m0)), +eq: {N.Pieces.word(m, p, k, c) == N.Pieces.word(m0, p0, k0, c0) : U32}, h: N.Firsts(z, two, b, e, w, m, p, k, c)) -> N.Firsts(z, two, b, e, w, m0, p0, k0, c0):
  match no h:
    case _ Tuple{a, Tuple{Inr{d}, x}}:
      (a, (Inr{d}, (%eq : S.Link.is(z, two, U32.add(G.At.pieces(), b), _); x)))
    case Inl{+f} Tuple{a, Tuple{Inl{Tuple{n, y}}, x}}:
      (a, (Inl{((%f : Zero(_); n), y)}, (%eq : S.Link.is(z, two, U32.add(G.At.pieces(), b), _); x)))
    case Inr{+f} Tuple{a, Tuple{Inl{Tuple{_, y}}, x}}:
      (a, (Inl{(f, y)}, (%eq : S.Link.is(z, two, U32.add(G.At.pieces(), b), _); x)))

def firsts.at(w: Fw.Words, v: Fw.Vals, +two: Nat, +b: Bool, +c: Nat, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +ez: U32, +mz: U32, +pz: U32, +kz: U32, +cz: U32, +ep: S.Link.is(yb, two, G.At.epoch(), ez), +em: S.Link.is(yb, two, G.At.mode(), mz), pi: Gc.Alt(Gc.And({mz == G.Mode.many() : U32}, Gc.And(S.Link.is(yb, two, G.At.base(), pz), Gc.And(S.Link.is(yb, two, G.At.many(), kz), S.Link.is(yb, two, G.At.class(), cz)))), Zero(mz)), h: Tells(w, v, two, b, c, yb, cs, z)) ->
    N.Firsts(z, two, Me.Bit(Bool.not(b)), ez, Bn.Pow(c), mz, pz, kz, cz):
  match w v pi h:
    case Fw.Words{+st, +a3, +a4, +of, +tu, +a14, +a15, +e, +e0, +e1, +f0, +f1, +w0, +w1, +p0, +p1, +fr, +pg, +k, +ls, +cl, +q, +y0, +y1, +y2, +y3, +y4, +y5} Fw.Vals{+m, +tn, +lf, +ag, +en} Inl{Tuple{+q0, Tuple{+x1, Tuple{+x2, +x3}}}} Tuple{Tuple{+c0, Tuple{+c3, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+l47, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+l54, Tuple{+l55, Tuple{_, Tuple{+l100, Tuple{+l89, _}}}}}}}}}}}}}}}}}}}}}}, Tuple{Tuple{+f, _}, +mo}}:
      +ee = {Id.link.one(yb, two, G.At.epoch(), e, ez, Ob.link(yb, two, G.At.epoch(), e, l47), ep) : {e == ez : U32}}
      +mm = {Id.link.one(yb, two, G.At.mode(), m, mz, mo, em) : {m == mz : U32}}
      %ee : N.Firsts(z, two, Me.Bit(Bool.not(b)), _, Bn.Pow(c), mz, pz, kz, cz)
      %mm : N.Firsts(z, two, Me.Bit(Bool.not(b)), e, Bn.Pow(c), _, pz, kz, cz)
      %Id.link.one(yb, two, G.At.base(), pg, pz, Ob.link(yb, two, G.At.base(), pg, l54), x1) : N.Firsts(z, two, Me.Bit(Bool.not(b)), e, Bn.Pow(c), m, _, kz, cz)
      %Id.link.one(yb, two, G.At.many(), k, kz, Ob.link(yb, two, G.At.many(), k, l55), x2) : N.Firsts(z, two, Me.Bit(Bool.not(b)), e, Bn.Pow(c), m, pg, _, cz)
      %Id.link.one(yb, two, G.At.class(), cl, cz, Ob.link(yb, two, G.At.class(), cl, l100), x3) : N.Firsts(z, two, Me.Bit(Bool.not(b)), e, Bn.Pow(c), m, pg, k, _)
      f
    case Fw.Words{+st, +a3, +a4, +of, +tu, +a14, +a15, +e, +e0, +e1, +f0, +f1, +w0, +w1, +p0, +p1, +fr, +pg, +k, +ls, +cl, +q, +y0, +y1, +y2, +y3, +y4, +y5} Fw.Vals{+m, +tn, +lf, +ag, +en} Inr{+n} Tuple{Tuple{+c0, Tuple{+c3, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+l47, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+l54, Tuple{+l55, Tuple{_, Tuple{+l100, Tuple{+l89, _}}}}}}}}}}}}}}}}}}}}}}, Tuple{Tuple{+f, _}, +mo}}:
      +ee = {Id.link.one(yb, two, G.At.epoch(), e, ez, Ob.link(yb, two, G.At.epoch(), e, l47), ep) : {e == ez : U32}}
      +mm = {Id.link.one(yb, two, G.At.mode(), m, mz, mo, em) : {m == mz : U32}}
      %ee : N.Firsts(z, two, Me.Bit(Bool.not(b)), _, Bn.Pow(c), mz, pz, kz, cz)
      firsts.to(z, two, Me.Bit(Bool.not(b)), e, Bn.Pow(c), m, pg, k, cl, mz, pz, kz, cz, Inr{n}, Equal.trans(U32, N.Pieces.word(m, pg, k, cl), 0, N.Pieces.word(mz, pz, kz, cz), word.none(m, pg, k, cl, (%Equal.sym(U32, m, mz, mm) : Zero(_); n)), Equal.sym(U32, N.Pieces.word(mz, pz, kz, cz), 0, word.none(mz, pz, kz, cz, n))), f)

# LEMMA. While the program runs
def firsts.on(+w: Fw.Words, +v: Fw.Vals, +two: Nat, +b: Bool, +c: Nat, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +e: U32, +m: U32, +p: U32, +k: U32, +cl: U32, +ep: S.Link.is(yb, two, G.At.epoch(), e), +em: S.Link.is(yb, two, G.At.mode(), m), +h: Tells(w, v, two, b, c, yb, cs, z), +ks: S.Cells, pi: N.Pieces.are(yb, two, m, p, k, cl, ks)) -> N.Firsts(z, two, Me.Bit(Bool.not(b)), e, Bn.Pow(c), m, p, k, cl):
  match pi:
    case Inl{Tuple{q0, Tuple{x1, Tuple{x2, Tuple{x3, _}}}}}:
      firsts.at(w, v, two, b, c, yb, cs, z, e, m, p, k, cl, ep, em, Inl{(q0, (x1, (x2, x3)))}, h)
    case Inr{Tuple{a, _}}:
      firsts.at(w, v, two, b, c, yb, cs, z, e, m, p, k, cl, ep, em, Inr{a}, h)

# LEMMA. In a mode without pieces, and with any name m1 of such a mode
def firsts.none(+w: Fw.Words, +v: Fw.Vals, +two: Nat, +b: Bool, +c: Nat, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +e: U32, +m: U32, +m1: U32, +n: Zero(m), +n1: Zero(m1), +ep: S.Link.is(yb, two, G.At.epoch(), e), +em: S.Link.is(yb, two, G.At.mode(), m), +h: Tells(w, v, two, b, c, yb, cs, z)) -> N.Firsts(z, two, Me.Bit(Bool.not(b)), e, Bn.Pow(c), m1, 0, 0, 0):
  firsts.to(z, two, Me.Bit(Bool.not(b)), e, Bn.Pow(c), m, 0, 0, 0, m1, 0, 0, 0, Inr{n1}, Equal.trans(U32, N.Pieces.word(m, 0, 0, 0), 0, N.Pieces.word(m1, 0, 0, 0), word.none(m, 0, 0, 0, n), Equal.sym(U32, N.Pieces.word(m1, 0, 0, 0), 0, word.none(m1, 0, 0, 0, n1))), firsts.at(w, v, two, b, c, yb, cs, z, e, m, 0, 0, 0, ep, em, Inr{n}, h))

# The words for the host
# ----------------------

def not.eq(+x: U32, +y: U32, +c: U32, +e: {x == y : U32}, h: {U32.is_eq(x, c) == False{} : Bool}) -> {U32.is_eq(y, c) == False{} : Bool}:
  %e : {U32.is_eq(_, c) == False{} : Bool}
  h

# what is asked now, by the words of before
def Asks(+s: U32, +x: U32, +a: U32, +p: U32, +m: U32) -> Data:
  Gc.Alt(Gc.And({U32.is_eq(s, 4) == False{} : Bool}, Gc.And({a == 0 : U32}, Gc.And({U32.is_eq(p, 2) == False{} : Bool}, {U32.is_eq(m, G.Mode.asked()) == False{} : Bool}))),
    Gc.Alt(Gc.And({s == 4 : U32}, Gc.And({x == 1 : U32}, Gc.And({a == 0 : U32}, Gc.Alt(Gc.And({m == G.Mode.asked() : U32}, {U32.is_eq(p, 2) == False{} : Bool}), Gc.And({U32.is_eq(m, G.Mode.asked()) == False{} : Bool}, {p == 2 : U32}))))),
      Gc.And({s == 4 : U32}, Gc.And(Gc.And({x == a : U32}, Gc.Alt({a == 1 : U32}, {a == 2 : U32})), Gc.And({U32.is_eq(p, 2) == False{} : Bool}, {U32.is_eq(m, G.Mode.asked()) == False{} : Bool})))))

def Was(+s: U32, +x: U32, +a: U32, +p: U32, +m: U32) -> Data:
  Gc.And({U32.is_eq(p, 2) == False{} : Bool}, Gc.Alt(Gc.And({U32.is_eq(s, 4) == False{} : Bool}, Gc.And({a == 0 : U32}, {U32.is_eq(m, G.Mode.asked()) == False{} : Bool})),
    Gc.And({s == 4 : U32}, Gc.Alt(Gc.And({x == 1 : U32}, Gc.And({a == 0 : U32}, {m == G.Mode.asked() : U32})), Gc.And(Gc.And({x == a : U32}, Gc.Alt({a == 1 : U32}, {a == 2 : U32})), {U32.is_eq(m, G.Mode.asked()) == False{} : Bool})))))

def Rest(+s: U32, +m: U32, -l20: Data) -> Data:
  Gc.Alt({s == 0 : U32}, Gc.Alt({s == 4 : U32}, Gc.Alt(Gc.Alt({s == 5 : U32}, {s == 6 : U32}), Gc.And(Gc.Alt({m == G.Mode.none() : U32}, {m == G.Mode.new() : U32}), l20))))

def asks.no(+s: U32, +x: U32, +a: U32, +p: U32, +m: U32, h: Was(s, x, a, p, m)) -> Asks(s, x, a, p, m):
  match h:
    case Tuple{+n, Inl{Tuple{b, Tuple{c, d}}}}:
      Inl{(b, (c, (n, d)))}
    case Tuple{+n, Inr{Tuple{b, Inl{Tuple{c, Tuple{d, e}}}}}}:
      Inr{Inl{(b, (c, (d, Inl{(e, n)})))}}
    case Tuple{+n, Inr{Tuple{b, Inr{Tuple{c, d}}}}}:
      Inr{Inr{(b, (c, (n, d)))}}

# the lane is short of memory, and asks for it now
def asks.yes(+s: U32, +x: U32, +a: U32, +p: U32, +m: U32, +e: {s == 0 : U32}, h: Was(s, x, a, p, m)) -> Asks(4, 1, a, 2, m):
  match h:
    case Tuple{_, Inl{Tuple{_, Tuple{c, d}}}}:
      Inr{Inl{({==}, ({==}, (c, Inr{(d, {==})})))}}
    case Tuple{_, Inr{Tuple{+b, _}}}:
      K.ff(Asks(4, 1, a, 2, m), (%e : {U32.is_eq(_, 4) == True{} : Bool}; %Equal.sym(U32, s, 4, b) : {U32.is_eq(_, 4) == True{} : Bool}; {==}))

def Ask(+s: U32, +q: U32) -> Bool:
  U32.is_eq(q, 1) && U32.is_eq(s, 0)

def asks(b: Bool, +s: U32, +x: U32, +a: U32, +p: U32, +m: U32, +e: {Ask(s, p) == b : Bool}, h: Was(s, x, a, p, m)) -> Asks(Bool.pick(U32, b, 4, s), Bool.pick(U32, b, 1, x), a, Bool.pick(U32, b, 2, p), m):
  match b:
    case True{}:
      asks.yes(s, x, a, p, m, No.eq.of(s, 0, K.and.r(U32.is_eq(p, 1), U32.is_eq(s, 0), e)), h)
    case False{}:
      asks.no(s, x, a, p, m, h)

def rest(b: Bool, +s: U32, +m: U32, -A: Data, -D: Data, f: A -> D, h: Rest(s, m, A)) -> Rest(Bool.pick(U32, b, 4, s), m, D):
  match b h:
    case True{} _:
      Inr{Inl{{==}}}
    case False{} Inl{a}:
      Inl{a}
    case False{} Inr{Inl{a}}:
      Inr{Inl{a}}
    case False{} Inr{Inr{Inl{a}}}:
      Inr{Inr{Inl{a}}}
    case False{} Inr{Inr{Inr{Tuple{a, c}}}}:
      Inr{Inr{Inr{(a, f(c))}}}

# with a question there is no offer of work
def off(+s: U32, +m: U32, +ag: U32, +en: U32, +ls: U32, +of: U32, +e: {U32.is_eq(s, 0) == False{} : Bool}) -> {Tx.Offer(s, m, ag, en, ls, of) == 0 : U32}:
  %Equal.sym(Bool, U32.is_eq(s, 0), False{}, e) : {Me.Pick(Me.Bit(_), Me.Pick(Me.Bit(U32.is_eq(m, G.Mode.off())), 1, Me.Pick(U32.and(Me.Bit(U32.is_ne(ag, 0)), Me.Bit(U32.is_ne(en, 0))), O.Right(64, U32.to_nat(U32.and(ls, 31))), Me.Pick(en, of, Me.Bit(U32.is_ne(of, 0))))), 0) == 0 : U32}
  {==}

def ctl.one(+v: Mm.Buffers, +i: U32, +x: U32, +y: U32, a: S.Control.is(v, i, x), b: S.Control.is(v, i, y)) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, Me.Read(v, 0, i), Some{y}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, i), Some{x}, a), b))

def offer.if(b: Bool, +s: U32, +m: U32, +ag: U32, +en: U32, +ls: U32, +of: U32, +z: Mm.Buffers, +e: {U32.is_eq(s, 0) == b : Bool}, h: S.Control.is(z, 5, Tx.Offer(s, m, ag, en, ls, of))) -> Gc.Alt({s == 0 : U32}, S.Control.is(z, 5, 0)):
  match b:
    case True{}:
      Inl{No.eq.of(s, 0, e)}
    case False{}:
      Inr{(%off(s, m, ag, en, ls, of, e) : S.Control.is(z, 5, _); h)}

# Links that stay
# ---------------

def Stays(+two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +q: Nat) -> Data:
  Em.Same(0n, two, Nat.add(Sl.Slice.links(two), q), yb, z)

def stay(+two: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +q: Nat, +x: U32, +e: Stays(two, yb, z, q), h: S.Link.is(yb, two, Gr.U(q), x)) -> S.Link.is(z, two, Gr.U(q), x):
  +n = {Nat.add(Sl.Slice.links(two), q) : Nat}
  +j = {Equal.trans(U32, U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(q)), Gr.U(n), Em.At.word(0n, two, n), Equal.sym(U32, Gr.U(n), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(q)), Gr.nat(Sl.Slice.links(two), q)), Equal.sym(U32, Em.At.word(0n, two, n), Gr.U(n), Gr.zero.l(Gr.U(n)))) : {U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(q)) == Em.At.word(0n, two, n) : U32}}
  %Equal.sym(U32, U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(q)), Em.At.word(0n, two, n), j) : {Me.Read(z, 0, _) == Some{x} : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>, Me.Read(z, 0, Em.At.word(0n, two, n)), Me.Read(yb, 0, Em.At.word(0n, two, n)), Some{x}, e, (%j : {Me.Read(yb, 0, _) == Some{x} : Maybe<&2, U32>}; h))

# what the clause on the pages says, by the words of after
def asks.pages(+z: Mm.Buffers, +s: U32, +st: U32, +p: U32, +q: U32, +m: U32, +es: {s == st : U32}, +eq: {p == q : U32}, h: N.Question.pages(z, 2, Bool.pick(U32, Ask(s, p), 2, p), m)) -> N.Question.pages(z, 2, Bool.pick(U32, Ask(st, q), 2, q), m):
  %es : N.Question.pages(z, 2, Bool.pick(U32, Ask(_, q), 2, q), m)
  %eq : N.Question.pages(z, 2, Bool.pick(U32, Ask(s, _), 2, _), m)
  h

def question.of(w: Fw.Words, v: Fw.Vals, +two: Nat, +b: Bool, +c: Nat, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +s: U32, +x: U32, +a: U32, +p: U32, +m: U32, +k1: Stays(two, yb, z, 123n), +k2: Stays(two, yb, z, 49n), +k3: Stays(two, yb, z, 20n), +hs: S.Control.is(yb, 0, s), +hx: S.Control.is(yb, 3, x), +ha: S.Link.is(yb, two, G.At.asks(), a), +hp: S.Link.is(yb, two, G.At.short(), p), +hm: S.Link.is(yb, two, G.At.mode(), m), wa: Was(s, x, a, p, m), re: Rest(s, m, S.Link.is(yb, two, 20, 0)), ex34: N.Question.pages(z, 2, Bool.pick(U32, Ask(s, p), 2, p), m), h: Tells(w, v, two, b, c, yb, cs, z)) -> N.Question.now(z, two):
  match w v h:
    case Fw.Words{+st, +a3, +a4, +of, +tu, +a14, +a15, +e, +e0, +e1, +f0, +f1, +w0, +w1, +p0, +p1, +fr, +pg, +k, +ls, +cl, +q, +y0, +y1, +y2, +y3, +y4, +y5} Fw.Vals{+m2, +tn, +lf, +ag, +en} Tuple{Tuple{+c0, Tuple{+c3, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+l47, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+l54, Tuple{+l55, Tuple{_, Tuple{+l100, Tuple{+l89, _}}}}}}}}}}}}}}}}}}}}}}, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+h0, Tuple{+h3, Tuple{_, Tuple{+h5, _}}}}, Tuple{+h89, _}}}}}, _}}:
      +g = Ask(st, q)
      +es = {ctl.one(yb, 0, s, st, hs, Ob.control(yb, Fw.Links(two), 0, st, c0)) : {s == st : U32}}
      +ex = {ctl.one(yb, 3, x, a3, hx, Ob.control(yb, Fw.Links(two), 3, a3, c3)) : {x == a3 : U32}}
      +eq = {Id.link.one(yb, two, G.At.short(), p, q, hp, Ob.link(yb, two, G.At.short(), q, l89)) : {p == q : U32}}
      +s1 = {Bool.pick(U32, g, 4, st) : U32}
      (s1, (Bool.pick(U32, g, 1, a3), (a, (Bool.pick(U32, g, 2, q), (m, ((h0, (h3, (stay(two, yb, z, 123n, a, k1, ha), (h89, stay(two, yb, z, 49n, m, k2, hm))))),
        (asks(g, st, a3, a, q, m, {==}, (%es : Was(_, a3, a, q, m); %ex : Was(s, _, a, q, m); %eq : Was(s, x, a, _, m); wa)), (offer.if(U32.is_eq(s1, 0), s1, m2, ag, en, ls, of, z, {==}, h5), (rest(g, st, m, S.Link.is(yb, two, 20, 0), S.Link.is(z, two, 20, 0), y => stay(two, yb, z, 20n, 0, k3, y), (%es : Rest(_, m, S.Link.is(yb, two, 20, 0)); re)), asks.pages(z, s, st, p, q, m, es, eq, ex34))))))))))

# LEMMA
def question(+w: Fw.Words, +v: Fw.Vals, +two: Nat, +b: Bool, +c: Nat, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +k1: Stays(two, yb, z, 123n), +k2: Stays(two, yb, z, 49n), +k3: Stays(two, yb, z, 20n), +h: Tells(w, v, two, b, c, yb, cs, z), f: @+q: U32 -> S.Control.is(yb, 34, q) -> S.Control.is(z, 34, q), +sz: {W.Size(z, 1) == W.Size(yb, 1) : Maybe<&2, U32>}, o: L.Question.open(yb, two)) -> N.Question.now(z, two):
  match o:
    case (+s, (+x, (+a, (+p, (+m, ((+hs, (+hx, (+ha, (+hp, +hm)))), ((+n2, wa), (re, pg)))))))):
      question.of(w, v, two, b, c, yb, cs, z, s, x, a, p, m, k1, k2, k3, hs, hx, ha, hp, hm, (n2, wa), re, Xw.ends(yb, z, s, p, m, n2, f, sz, pg), h)

# The question fits the program
# -----------------------------

def Going(-p: Data, +q: U32) -> Data:
  Gc.Alt({q == 0 : U32}, Gc.Alt({q == 4 : U32}, Gc.Alt({q == 5 : U32}, Gc.And({q == 6 : U32}, p))))

def going(-p: Data, b: Bool, +s: U32, h: Going(p, s)) -> Going(p, Bool.pick(U32, b, 4, s)):
  match b:
    case True{}:
      Inr{Inl{{==}}}
    case False{}:
      h

def goes.of(-p: Data, w: Fw.Words, v: Fw.Vals, +two: Nat, +b: Bool, +c: Nat, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +s: U32, +hs: S.Control.is(yb, 0, s), g: Going(p, s), h: Tells(w, v, two, b, c, yb, cs, z)) -> N.Goes(p, z):
  match w v h:
    case Fw.Words{+st, +a3, +a4, +of, +tu, +a14, +a15, +e, +e0, +e1, +f0, +f1, +w0, +w1, +p0, +p1, +fr, +pg, +k, +ls, +cl, +q, +y0, +y1, +y2, +y3, +y4, +y5} Fw.Vals{+m2, +tn, +lf, +ag, +en} Tuple{Tuple{+c0, _}, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+h0, _}, _}}}}, _}}:
      (Bool.pick(U32, Ask(st, q), 4, st), (h0, going(p, Ask(st, q), st, (%ctl.one(yb, 0, s, st, hs, Ob.control(yb, Fw.Links(two), 0, st, c0)) : Going(p, _); g))))

def fit(-p: Data, +w: Fw.Words, +v: Fw.Vals, +two: Nat, +b: Bool, +c: Nat, +a: S.All, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +k2: Stays(two, yb, z, 49n), h: Tells(w, v, two, b, c, yb, cs, z), f: N.Asks.fit(p, two, a, yb)) -> N.Asks.fit(p, two, a, z):
  match f:
    case Inl{Tuple{+s, Tuple{+hs, g}}}:
      Inl{goes.of(p, w, v, two, b, c, yb, cs, z, s, hs, g, h)}
    case Inr{Tuple{x, Tuple{+y, Tuple{d, e}}}}:
      Inr{(x, (y, (stay(two, yb, z, 49n, y, k2, d), e)))}
