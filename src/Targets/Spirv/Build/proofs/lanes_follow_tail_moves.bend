import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/order.bend as Od
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_state.bend as S
import ./lanes_follow.bend as F
import ./lanes_like_rest.bend as Lr
import ./lanes_follow_blind.bend as Fb
import ./lanes_follow_keeps.bend as Kp
import ./lanes_follow_late.bend as Lt
import ./lanes_follow_end.bend as Fe
import ./lanes_follow_ask.bend as Fk
import ./lanes_follow_answer.bend as An

# What the steps behind the way leave alone
# =========================================
#
# Inv of ./lanes_follow_late.bend goes on over each step of Tail.law that is no turn: over an end of a dispatch and a step with cells (LEMMA stays), and over an answer of the host (LEMMA paid).

def Mu() -> Data:
  Maybe<&2, U32>

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

# LEMMA: a step that leaves the number of pages and its word alone, on both sides
def stays(host: Bool, +q0: U32, +x: U32, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, +bg: Lo.Big(m), +v0: S.Control.is(v, 0, 0), +a: F.Word.same(m, m2, 34), +b: F.Word.same(v, u, 34), +sm: F.Size.same(m, m2, 1), +sv: F.Size.same(v, u, 1), h: Lt.Inv(host, q0, x, waits, m, v)) -> Lt.Inv(host, q0, x, False{}, m2, u):
  match host h:
    case False{} _:
      Unit{}
    case True{} Tuple{+p, Tuple{+q, Tuple{Tuple{pm, pv}, Tuple{l, Tuple{+e, Tuple{_, t}}}}}}:
      (p, (q, ((Lr.pages.move(m, m2, 1, p, pm, sm), Lr.pages.move(v, u, 1, q, pv, sv)), (l, (e, (Unit{}, Kp.word.stays(p, x, m, v, m2, u, bg, v0, a, b, t)))))))

# the word 34 of the model is not told
def untold(+p: U32, +x: U32, +z: Mm.Buffers, +w: Mm.Buffers, +lt: {U32.is_lt(p, 65536) == True{} : Bool}, +e: F.Untold(z, 34)) -> Kp.Said(p, x, z, w):
  Inr{Inl{(%Equal.sym(U32, Sv.Spirv.control(z, 34), 65536, Lo.control(z, 34, 65536, e)) : Off(U32.is_eq(_, p)); Q.eq.sym(p, 65536, False{}, Q.lt.ne(p, 65536, lt)))}}

def three(-G: Type, +v: Mm.Buffers, +a: S.Control.is(v, 3, 1), +b: S.Control.is(v, 3, 2)) -> G:
  K.ft(G, Equal.trans(Bool, True{}, U32.is_eq(1, 1), False{}, {==}, (%K.some.inj(U32, 2, 1, Equal.trans(Mu(), Some{2}, Me.Read(v, 0, 3), Some{1}, Equal.sym(Mu(), Me.Read(v, 0, 3), Some{2}, b), a)) : {U32.is_eq(_, 1) == False{} : Bool}; {==})))

def said.back(+p: U32, +x: U32, +m: Mm.Buffers, +v: Mm.Buffers, +z: Mm.Buffers, +w: Mm.Buffers, +bg: Lo.Big(z), +v3: S.Control.is(v, 3, 2), +a: F.Word.same(m, z, 34), +b: F.Word.same(v, w, 34), +bm: Lo.Big(m), h: Kp.Said(p, x, m, v)) -> Kp.Said(p, x, z, w):
  match h:
    case Inl{Tuple{_, o}}:
      three(Kp.Said(p, x, z, w), v, o, v3)
    case Inr{Inl{e}}:
      Inr{Inl{(%Kp.control.same(z, m, bm, a) : Off(U32.is_eq(_, p)); e)}}
    case Inr{Inr{e}}:
      Inr{Inr{Equal.trans(Mu(), Me.Read(w, 0, 34), Me.Read(v, 0, 34), Some{Kp.Max(p, x)}, b, e)}}

def arrays(+q0: U32, +x: U32, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +z: Mm.Buffers, +bz: Lo.Big(z), +bm: Lo.Big(m), +v3: S.Control.is(v, 3, 2), +sv: F.Size.same(v, w, 1), +wv: F.Word.same(v, w, 34), +sm: F.Size.same(m, z, 1), +wm: F.Word.same(m, z, 34), +e8: F.Untold(z, 38), h: Kp.Keeps(q0, x, False{}, m, v)) -> Kp.Keeps(q0, x, True{}, z, w):
  (+p, h1) = h
  (+q, h2) = h1
  (h3, h4) = h2
  (pm, pv) = h3
  (+l, h5) = h4
  (+e, h6) = h5
  (_, t) = h6
  (p, (q, ((Lr.pages.move(m, z, 1, p, pm, sm), Lr.pages.move(v, w, 1, q, pv, sv)), (l, (e, (Inr{e8}, said.back(p, x, m, v, z, w, bz, v3, wm, wv, bm, t)))))))

def pages(+q0: U32, +x: U32, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +z: Mm.Buffers, +p1: U32, +q1: U32, +k: U32, +pv: F.Pages(v, 1, p1), +pw: F.Pages(w, 1, q1), +l: {U32.is_le(p1, q1) == True{} : Bool}, +zk: F.Pages(z, 1, k), +wk: F.Pages(w, 1, k), +un: F.Untold(z, 34), h: Kp.Keeps(q0, x, False{}, m, v)) -> Kp.Keeps(q0, x, True{}, z, w):
  (+p, h1) = h
  (+q, h2) = h1
  (h3, h4) = h2
  (_, +qv) = h3
  (h5, _) = h4
  (_, +l0) = h5
  +e1 = {Lr.pages.same(v, 1, q, p1, qv, pv) : {q == p1 : U32}}
  +e2 = {Lr.pages.same(w, 1, q1, k, pw, wk) : {q1 == k : U32}}
  +lk = {(%e2 : {U32.is_le(p1, _) == True{} : Bool}; l) : {U32.is_le(p1, k) == True{} : Bool}}
  +lq = {(%e1 : {U32.is_le(q0, _) == True{} : Bool}; l0) : {U32.is_le(q0, p1) == True{} : Bool}}
  (k, (k, ((zk, wk), ((Lr.le.same(k), Od.le.trans(q0, p1, k, lq, lk)), (Inr{{==}}, (Inl{{==}}, untold(k, x, z, w, Kp.lt.of(z, 1, k, zk), un)))))))

def one(+q0: U32, +x: U32, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +z: Mm.Buffers, +b: U32, +p: U32, +q: U32, f: Gc.Alt({b == 1 : U32}, {b == 2 : U32}), +v3: S.Control.is(v, 3, b), +o: S.Control.is(v, 3, 1), pv: F.Pages(v, b, p), pw: F.Pages(w, b, q), me: An.Memory(v, w, p, q), +k: U32, +zk: F.Pages(z, 1, k), +wk: F.Pages(w, 1, k), +un: F.Untold(z, 34), +h: Kp.Keeps(q0, x, False{}, m, v)) -> Kp.Keeps(q0, x, True{}, z, w):
  match f me:
    case Inr{+e} _:
      three(Kp.Keeps(q0, x, True{}, z, w), v, o, (%e : S.Control.is(v, 3, _); v3))
    case Inl{+e} Inl{Tuple{_, l}}:
      pages(q0, x, m, v, w, z, p, q, k, (%e : F.Pages(v, _, p); pv), (%e : F.Pages(w, _, q); pw), l, zk, wk, un, h)
    case Inl{e} Inr{Tuple{t, _}}:
      three(Kp.Keeps(q0, x, True{}, z, w), v, o, t)

def two.me(+q0: U32, +x: U32, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +z: Mm.Buffers, +p: U32, +q: U32, me: An.Memory(v, w, p, q), +v3: S.Control.is(v, 3, 2), +bz: Lo.Big(z), +bm: Lo.Big(m), +sm: F.Size.same(m, z, 1), +wm: F.Word.same(m, z, 34), +e8: F.Untold(z, 38), +h: Kp.Keeps(q0, x, False{}, m, v)) -> Kp.Keeps(q0, x, True{}, z, w):
  match me:
    case Inl{Tuple{o, _}}:
      three(Kp.Keeps(q0, x, True{}, z, w), v, o, v3)
    case Inr{Tuple{_, Tuple{a, b}}}:
      arrays(q0, x, m, v, w, z, bz, bm, v3, a, b, sm, wm, e8, h)

def nums(+most: U32, +q0: U32, +x: U32, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +z: Mm.Buffers, +bz: Lo.Big(z), +bm: Lo.Big(m), +hh: {Md.Has.host(most) == True{} : Bool}, nu: An.Nums(most, v, w), pd: Fk.Paid(most, m, v, w, z), +h: Kp.Keeps(q0, x, False{}, m, v)) -> Kp.Keeps(q0, x, True{}, z, w):
  match nu pd:
    case _ Inl{e}:
      K.ft(Kp.Keeps(q0, x, True{}, z, w), Equal.trans(Bool, True{}, Md.Has.host(most), False{}, Equal.sym(Bool, Md.Has.host(most), True{}, hh), e))
    case Tuple{+b, Tuple{+y, Tuple{+p, Tuple{+q, Tuple{Tuple{f, Tuple{v3, _}}, Tuple{Tuple{pv, pw}, Tuple{_, Tuple{_, me}}}}}}}} Inr{Inl{Tuple{o, Tuple{+k, Tuple{Tuple{zk, wk}, un}}}}}:
      one(q0, x, m, v, w, z, b, p, q, f, v3, o, pv, pw, me, k, zk, wk, un, h)
    case Tuple{+b, Tuple{+y, Tuple{+p, Tuple{+q, Tuple{_, Tuple{_, Tuple{_, Tuple{_, me}}}}}}}} Inr{Inr{Tuple{+v3, Tuple{+sm, Tuple{+wm, +e8}}}}}:
      two.me(q0, x, m, v, w, z, p, q, me, v3, bz, bm, sm, wm, e8, h)

# LEMMA: the answer of the host, which is the one of ./lanes_follow_answer.bend
def paid(host: Bool, +most: U32, +q0: U32, +x: U32, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +z: Mm.Buffers, +bz: Lo.Big(z), +bm: Lo.Big(m), +hh: {Md.Has.host(most) == host : Bool}, nu: Gc.Alt({Md.Has.host(most) == False{} : Bool}, An.Nums(most, v, w)), pd: Fk.Paid(most, m, v, w, z), h: Lt.Inv(host, q0, x, False{}, m, v)) -> Lt.Inv(host, q0, x, True{}, z, w):
  match host hh nu h:
    case False{} _ _ _:
      Unit{}
    case True{} hh Inl{e} _:
      K.ft(Kp.Keeps(q0, x, True{}, z, w), Equal.trans(Bool, True{}, Md.Has.host(most), False{}, Equal.sym(Bool, Md.Has.host(most), True{}, hh), e))
    case True{} +hh Inr{nu} +h:
      nums(most, q0, x, m, v, w, z, bz, bm, hh, nu, pd, h)
