# lanes: the memory with a record
# ===============================
#
# What ./lanes_record_code.bend writes to the buffer of the cells, as words of 64 bits: the first of the six is the pointer to the frame, the same word as in the watched frames. Of the others the code sets some
# halves to 0, and nobody asks which word that is: it is any word.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/slice_view.bend as Vw
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_record_code.bend as Rc
import ./lanes_records.bend as Rs

# Places
# ------

# any word
def Any() -> Nt.Wd:
  Nt.Wd.raw{Nil{}}

# the half j of the word k behind a
def half(+a: Nat, +k: Nat, +j: Nat, +f: Pc.Fits(Nat.mul(8n, a))) -> {Rc.Spot(S.Bytes(a), Gr.U(Nat.add(Nat.double(k), j))) == U32.add(Ls.At(Nat.add(k, a)), Gr.U(j)) : U32}:
  +i = Nat.add(Nat.double(k), j)
  Equal.trans(U32, Rc.Spot(S.Bytes(a), Gr.U(i)), Gr.U(Nat.add(Nat.double(a), i)), U32.add(Ls.At(Nat.add(k, a)), Gr.U(j)), Rs.spot(a, i, f),
    (%Equal.sym(U32, Ls.At(Nat.add(k, a)), Gr.U(Nat.double(Nat.add(k, a))), Ls.at.u(Nat.add(k, a))) : {Gr.U(Nat.add(Nat.double(a), i)) == U32.add(_, Gr.U(j)) : U32};
      %Gr.nat(Nat.double(Nat.add(k, a)), j) : {Gr.U(Nat.add(Nat.double(a), i)) == _ : U32};
      Equal.cong(Nat, U32, m => Gr.U(m), Nat.add(Nat.double(a), i), Nat.add(Nat.double(Nat.add(k, a)), j),
        Li.eq([a, k, j], [], Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.v{2n}}}, Li.E.a{Li.E.d{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Li.E.v{2n}}, Unit{}, {==}, {==}))))

def zero(+a: Nat, +k: Nat, +f: Pc.Fits(Nat.mul(8n, a))) -> {Rc.Spot(S.Bytes(a), Gr.U(Nat.add(Nat.double(k), 0n))) == Ls.At(Nat.add(k, a)) : U32}:
  Equal.trans(U32, Rc.Spot(S.Bytes(a), Gr.U(Nat.add(Nat.double(k), 0n))), U32.add(Ls.At(Nat.add(k, a)), 0), Ls.At(Nat.add(k, a)), half(a, k, 0n, f), Gr.zero(Ls.At(Nat.add(k, a))))

# Writes to one word
# ------------------

def P(+q: Nat) -> Nat:
  Q.times2(13n, q)

# one write, to the half j of the word k
def Low(+a: Nat, +k: Nat, +x: U32) -> St.Stores():
  [St.Store{1, Rc.Spot(S.Bytes(a), Gr.U(Nat.add(Nat.double(k), 0n))), x}]

def High(+a: Nat, +k: Nat, +y: U32) -> St.Stores():
  [St.Store{1, Rc.Spot(S.Bytes(a), Gr.U(Nat.add(Nat.double(k), 1n))), y}]

def Both(+a: Nat, +k: Nat, +x: U32, +y: U32) -> St.Stores():
  [St.Store{1, Rc.Spot(S.Bytes(a), Gr.U(Nat.add(Nat.double(k), 1n))), y}, St.Store{1, Rc.Spot(S.Bytes(a), Gr.U(Nat.add(Nat.double(k), 0n))), x}]

def Slots(j: Nat, +v: Mm.Buffers, +a: Nat) -> Data:
  match j:
    case 0n:
      Unit
    case 1n++p:
      K.P2(W.In(v, 1, Rc.Spot(S.Bytes(a), Gr.U(p))), Slots(p, v, a))

# what a write needs of the buffers, and what stays: the words of the memory m, its pages, and the places of the record
def Has(+v: Mm.Buffers, +m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +q: Nat, +a: Nat) -> Data:
  K.P2(Lw.Words(m, n, ms, v, 1, 0n), K.P2(Wa.Pages(v, q), Slots(12n, v, a)))

def slots.after(j: Nat, +cs: St.Stores(), +v: Mm.Buffers, +a: Nat, +t: St.There(cs, v), h: Slots(j, v, a)) -> Slots(j, St.After(cs, v), a):
  match j h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{x, more}:
      (St.after.in(cs, v, 1, Rc.Spot(S.Bytes(a), Gr.U(p)), t, x), slots.after(p, cs, v, a, t, more))

# the word k behind a becomes w
def put(+cs: St.Stores(), +v: Mm.Buffers, +m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +q: Nat, +a: Nat, +k: Nat, +w: Nt.Wd, +fq: Wa.Fits16(q), +t: St.There(cs, v), +c: Wa.Near(cs, Nat.add(k, a)), +lk: Gc.Le(1n+Nat.add(k, a), P(q)), +x: Lw.Has(n, ms, w, St.After(cs, v), 1, Nat.add(k, a)), h: Has(v, m, n, ms, q, a)) ->
  Has(St.After(cs, v), Nt.Wds.set(m, Nat.add(k, a), w), n, ms, q, a):
  (+hw, (+hp, hs)) = h
  (Wa.put(m, Nat.add(k, a), n, ms, cs, v, q, w, t, fq, hp, c, lk, x, hw), (Equal.trans(Maybe<&2, U32>, W.Size(St.After(cs, v), 1), W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, St.after.size(cs, v, 1, t), hp), slots.after(12n, cs, v, a, t, hs)))

def pages(+cs: St.Stores(), +v: Mm.Buffers, +m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +q: Nat, +a: Nat, +t: St.There(cs, v), h: Has(v, m, n, ms, q, a)) -> Wa.Pages(St.After(cs, v), q):
  (_, (+hp, _)) = h
  Equal.trans(Maybe<&2, U32>, W.Size(St.After(cs, v), 1), W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, St.after.size(cs, v, 1, t), hp)

def any(+cs: St.Stores(), +v: Mm.Buffers, +m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +q: Nat, +a: Nat, +k: Nat, +fq: Wa.Fits16(q), +t: St.There(cs, v), +c: Wa.Near(cs, Nat.add(k, a)), +lk: Gc.Le(1n+Nat.add(k, a), P(q)), +h: Has(v, m, n, ms, q, a)) -> Has(St.After(cs, v), Nt.Wds.set(m, Nat.add(k, a), Any()), n, ms, q, a):
  put(cs, v, m, n, ms, q, a, k, Any(), fq, t, c, lk, Wa.blank(n, ms, St.After(cs, v), q, Nat.add(k, a), fq, pages(cs, v, m, n, ms, q, a, t, h), lk), h)

def near.both(+a: Nat, +k: Nat, +x: U32, +y: U32, +f: Pc.Fits(Nat.mul(8n, a))) -> Wa.Near(Both(a, k, x, y), Nat.add(k, a)):
  (({==}, Inr{half(a, k, 1n, f)}), (({==}, Inl{zero(a, k, f)}), Unit{}))

# The record
# ----------

# the memory with a record at a of the frame that the word w points to
def Mem(+m: H.Mem(), +a: Nat, +w: Nt.Wd) -> H.Mem():
  Nt.Wds.set(Nt.Wds.set(Nt.Wds.set(Nt.Wds.set(Nt.Wds.set(m, Nat.add(1n, a), Any()), Nat.add(3n, a), Any()), Nat.add(4n, a), Any()), Nat.add(5n, a), Any()), a, w)

# the two halves of the pointer are there
def named(+a: Nat, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +w: Nt.Wd, +fl: U32, +fh: U32, +f: Pc.Fits(Nat.mul(8n, a)), +ne: {U32.is_eq(Rc.Spot(S.Bytes(a), 1), Rc.Spot(S.Bytes(a), 0)) == False{} : Bool}, +t: St.There(Both(a, 0n, fl, fh), v), i: Lw.Is(n, ms, w, fl, fh)) ->
  Lw.Has(n, ms, w, St.After(Both(a, 0n, fl, fh), v), 1, a):
  +s0 = Rc.Spot(S.Bytes(a), 0)
  +s1 = Rc.Spot(S.Bytes(a), 1)
  +cs = Both(a, 0n, fl, fh)
  (fl, (fh, (i, ((%zero(a, 0n, f) : {Me.Read(St.After(cs, v), 1, _) == Some{fl} : Maybe<&2, U32>}; Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, v), 1, s0), St.Get(cs, v, 1, s0), Some{fl}, St.get(cs, v, 1, s0, t),
      (%Equal.sym(Bool, U32.is_eq(s1, s0), False{}, ne) : {Bool.pick(Maybe<&2, U32>, _, Some{fh}, Bool.pick(Maybe<&2, U32>, U32.is_eq(s0, s0), Some{fl}, Me.Read(v, 1, s0))) == Some{fl} : Maybe<&2, U32>};
        %Equal.sym(Bool, U32.is_eq(s0, s0), True{}, Q.eq.same(s0)) : {Bool.pick(Maybe<&2, U32>, _, Some{fl}, Me.Read(v, 1, s0)) == Some{fl} : Maybe<&2, U32>}; {==}))),
    (%half(a, 0n, 1n, f) : {Me.Read(St.After(cs, v), 1, _) == Some{fh} : Maybe<&2, U32>}; Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, v), 1, s1), St.Get(cs, v, 1, s1), Some{fh}, St.get(cs, v, 1, s1, t),
      (%Equal.sym(Bool, U32.is_eq(s1, s1), True{}, Q.eq.same(s1)) : {Bool.pick(Maybe<&2, U32>, _, Some{fh}, Bool.pick(Maybe<&2, U32>, U32.is_eq(s0, s1), Some{fl}, Me.Read(v, 1, s1))) == Some{fh} : Maybe<&2, U32>}; {==})))))))

# the two halves of the first word are two
def lt.next(+a: Nat, +q: Nat, +fq: Wa.Fits16(q), +f: Pc.Fits(Nat.mul(8n, a)), +le: Gc.Le(Nat.add(6n, a), P(q))) -> {U32.is_eq(Rc.Spot(S.Bytes(a), 1), Rc.Spot(S.Bytes(a), 0)) == False{} : Bool}:
  +d = Nat.double(a)
  +f1 = {Q.fits.bit(True{}, a, Nu.n31(), Wa.fits31(a, q, fq, K.le.trans(a, Nat.add(6n, a), P(q), K.le.right(6n, a), le))) : Pc.Fits(1n+d)}
  +e1 = {(%K.add.comm(d, 1n) : {Rc.Spot(S.Bytes(a), 1) == Gr.U(_) : U32}; Rs.spot(a, 1n, f)) : {Rc.Spot(S.Bytes(a), 1) == Gr.U(1n+d) : U32}}
  +e0 = {(%K.add.zero(d) : {Rc.Spot(S.Bytes(a), 0) == Gr.U(_) : U32}; Rs.spot(a, 0n, f)) : {Rc.Spot(S.Bytes(a), 0) == Gr.U(d) : U32}}
  %Equal.sym(U32, Rc.Spot(S.Bytes(a), 1), Gr.U(1n+d), e1) : {U32.is_eq(_, Rc.Spot(S.Bytes(a), 0)) == False{} : Bool}
  %Equal.sym(U32, Rc.Spot(S.Bytes(a), 0), Gr.U(d), e0) : {U32.is_eq(Gr.U(1n+d), _) == False{} : Bool}
  Q.eq.sym(Gr.U(d), Gr.U(1n+d), False{}, Vw.u.ne.if(U32.is_eq(Gr.U(d), Gr.U(1n+d)), d, 1n+d, N.fits.le(Nu.n32(), d, 1n+d, Li.le([d], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), f1), f1, K.lt.next(d), {==}))

def up(+a: Nat, +k: Nat, +q: Nat, +l: Gc.Le(1n+k, 6n), +le: Gc.Le(Nat.add(6n, a), P(q))) -> Gc.Le(1n+Nat.add(k, a), P(q)):
  Li.le([a, k, P(q)], [Li.Two{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{6n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Li.E.v{2n}, (le, (l, Unit{})), {==})

def slot.if(b: Bool, +j: Nat, +p: Nat, +v: Mm.Buffers, +a: Nat, +e: {Nat.is_eq(p, j) == b : Bool}, +l: {Nat.is_lt(p, 1n+j) == True{} : Bool}, x: W.In(v, 1, Rc.Spot(S.Bytes(a), Gr.U(j))), next: {Nat.is_lt(p, j) == True{} : Bool} -> W.In(v, 1, Rc.Spot(S.Bytes(a), Gr.U(p)))) -> W.In(v, 1, Rc.Spot(S.Bytes(a), Gr.U(p))):
  match b:
    case True{}:
      %Equal.sym(Nat, p, j, K.eq.nat(p, j, e)) : W.In(v, 1, Rc.Spot(S.Bytes(a), Gr.U(_)))
      x
    case False{}:
      next(K.lt.before(p, j, l, e))

def slot(j: Nat, +p: Nat, +v: Mm.Buffers, +a: Nat, +l: {Nat.is_lt(p, j) == True{} : Bool}, h: Slots(j, v, a)) -> W.In(v, 1, Rc.Spot(S.Bytes(a), Gr.U(p))):
  match j h:
    case 0n _:
      K.lt.zero((W.In(v, 1, Rc.Spot(S.Bytes(a), Gr.U(p)))), p, l)
    case 1n++i Tuple{x, +more}:
      slot.if(Nat.is_eq(p, i), i, p, v, a, {==}, l, x, g => slot(i, p, v, a, g, more))

def one(+a: Nat, +k: Nat, +y: U32, +v: Mm.Buffers, +m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +q: Nat, +l: {Nat.is_lt(Nat.add(Nat.double(k), 1n), 12n) == True{} : Bool}, h: Has(v, m, n, ms, q, a)) -> St.There(High(a, k, y), v):
  (_, (_, s)) = h
  (slot(12n, Nat.add(Nat.double(k), 1n), v, a, l, s), Unit{})

def two(+a: Nat, +k: Nat, +x: U32, +y: U32, +v: Mm.Buffers, +m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +q: Nat, +l1: {Nat.is_lt(Nat.add(Nat.double(k), 1n), 12n) == True{} : Bool}, +l0: {Nat.is_lt(Nat.add(Nat.double(k), 0n), 12n) == True{} : Bool}, h: Has(v, m, n, ms, q, a)) -> St.There(Both(a, k, x, y), v):
  (_, (_, +s)) = h
  (slot(12n, Nat.add(Nat.double(k), 1n), v, a, l1, s), (slot(12n, Nat.add(Nat.double(k), 0n), v, a, l0, s), Unit{}))

def low(+a: Nat, +k: Nat, +y: U32, +v: Mm.Buffers, +m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +q: Nat, +l: {Nat.is_lt(Nat.add(Nat.double(k), 0n), 12n) == True{} : Bool}, h: Has(v, m, n, ms, q, a)) -> St.There(Low(a, k, y), v):
  (_, (_, s)) = h
  (slot(12n, Nat.add(Nat.double(k), 0n), v, a, l, s), Unit{})

def near.low(+a: Nat, +k: Nat, +y: U32, +f: Pc.Fits(Nat.mul(8n, a))) -> Wa.Near(Low(a, k, y), Nat.add(k, a)):
  (({==}, Inl{zero(a, k, f)}), Unit{})

def near.high(+a: Nat, +k: Nat, +y: U32, +f: Pc.Fits(Nat.mul(8n, a))) -> Wa.Near(High(a, k, y), Nat.add(k, a)):
  (({==}, Inr{half(a, k, 1n, f)}), Unit{})

# LEMMA: after the writes of a record at a the buffer holds the memory with it
def record(+v: Mm.Buffers, +m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +q: Nat, +a: Nat, +w: Nt.Wd, +fl: U32, +fh: U32, +fq: Wa.Fits16(q), +f: Pc.Fits(Nat.mul(8n, a)), +le: Gc.Le(Nat.add(6n, a), P(q)), +i: Lw.Is(n, ms, w, fl, fh), +h: Has(v, m, n, ms, q, a)) ->
  Has(St.After(Rc.Written(S.Bytes(a), fl, fh), v), Mem(m, a, w), n, ms, q, a):
  +c1 = Both(a, 1n, 0, 0)
  +v1 = St.After(c1, v)
  +m1 = Nt.Wds.set(m, Nat.add(1n, a), Any())
  +t1 = two(a, 1n, 0, 0, v, m, n, ms, q, {==}, {==}, h)
  +h1 = any(c1, v, m, n, ms, q, a, 1n, fq, t1, near.both(a, 1n, 0, 0, f), up(a, 1n, q, {==}, le), h)
  +c2 = Both(a, 3n, 0, 0)
  +v2 = St.After(c2, v1)
  +m2 = Nt.Wds.set(m1, Nat.add(3n, a), Any())
  +t2 = two(a, 3n, 0, 0, v1, m1, n, ms, q, {==}, {==}, h1)
  +h2 = any(c2, v1, m1, n, ms, q, a, 3n, fq, t2, near.both(a, 3n, 0, 0, f), up(a, 3n, q, {==}, le), h1)
  +c3 = High(a, 4n, 0)
  +v3 = St.After(c3, v2)
  +m3 = Nt.Wds.set(m2, Nat.add(4n, a), Any())
  +t3 = one(a, 4n, 0, v2, m2, n, ms, q, {==}, h2)
  +h3 = any(c3, v2, m2, n, ms, q, a, 4n, fq, t3, near.high(a, 4n, 0, f), up(a, 4n, q, {==}, le), h2)
  +c4 = Low(a, 5n, 0)
  +v4 = St.After(c4, v3)
  +m4 = Nt.Wds.set(m3, Nat.add(5n, a), Any())
  +t4 = low(a, 5n, 0, v3, m3, n, ms, q, {==}, h3)
  +h4 = any(c4, v3, m3, n, ms, q, a, 5n, fq, t4, near.low(a, 5n, 0, f), up(a, 5n, q, {==}, le), h3)
  +t5 = two(a, 0n, fl, fh, v4, m4, n, ms, q, {==}, {==}, h4)
  put(Both(a, 0n, fl, fh), v4, m4, n, ms, q, a, 0n, w, fq, t5, near.both(a, 0n, fl, fh, f), up(a, 0n, q, {==}, le), named(a, v4, n, ms, w, fl, fh, f, lt.next(a, q, fq, f, le), t5, i), h4)
