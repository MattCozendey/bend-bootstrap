# The words of control behind a step of the host
# =============================================
#
# The host writes the status, the question and its answer, and the words that the program does not read. What the other words of the model and of the lane have in common (Words of ./lanes_like.bend) stays. LEMMA words

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/like_same.bend as Sa
import ./lanes_lists.bend as Ll
import ./lanes_state.bend as S
import ./lanes_follow.bend as F
import ./lanes_like.bend as L
import ./lanes_like_free.bend as Lf

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Is(+m: Mm.Buffers, +v: Mm.Buffers, +i: U32) -> Data:
  {Me.Read(m, 0, i) == Me.Read(v, 0, i) : Mu()}

# m and v before the step, z and w behind it
type Four is Data:
  Four{m: Mm.Buffers, v: Mm.Buffers, z: Mm.Buffers, w: Mm.Buffers, a: Bool, b: Bool, c: Bool, d: Bool}

def Old(p: Four, +i: U32) -> Data:
  match p:
    case Four{+m, +v, _, _, +a, +b, _, _}:
      L.Wd(L.Pt{m, v, a, b}, i)

def New(p: Four, +i: U32) -> Data:
  match p:
    case Four{_, _, +z, +w, _, _, +c, +d}:
      L.Wd(L.Pt{z, w, c, d}, i)

# the words that the host may write are the same now, or free
def Talks(+p: Four) -> Data:
  K.P2(New(p, 0), K.P2(New(p, 3), K.P2(New(p, 4), New(p, 5))))

# the model keeps the others, or the program never reads them
def Keep(p: Four, +i: U32) -> Data:
  match p:
    case Four{+m, _, +z, _, _, _, _, _}:
      Gc.Alt(Yes(Lf.Talk(i)), Gc.Alt(Yes(F.Free(i, False{}, False{})), Is(z, m, i)))

def Lane(p: Four, +i: U32) -> Data:
  match p:
    case Four{_, +v, _, +w, _, _, _, _}:
      Is(v, w, i)

def to(-A: U32 -> Data, +i: U32, +k: U32, e: Yes(U32.is_eq(i, k)), x: A(k)) -> A(i):
  %Equal.sym(U32, i, k, Q.eq.of(i, k, e)) : A(_)
  x

def pick.last(b: Bool, +p: Four, +i: U32, +e: {U32.is_eq(i, 4) == b : Bool}, h: Yes(U32.is_eq(i, 4) || U32.is_eq(i, 5)), t4: New(p, 4), t5: New(p, 5)) -> New(p, i):
  match b:
    case True{}:
      to(x => New(p, x), i, 4, e, t4)
    case False{}:
      to(x => New(p, x), i, 5, (%e : Yes(_ || U32.is_eq(i, 5)); h), t5)

def pick.next(b: Bool, +p: Four, +i: U32, +e: {U32.is_eq(i, 3) == b : Bool}, h: Yes(U32.is_eq(i, 3) || (U32.is_eq(i, 4) || U32.is_eq(i, 5))), t3: New(p, 3), +t: K.P2(New(p, 4), New(p, 5))) -> New(p, i):
  match b:
    case True{}:
      to(x => New(p, x), i, 3, e, t3)
    case False{}:
      pick.last(U32.is_eq(i, 4), p, i, {==}, (%e : Yes(_ || (U32.is_eq(i, 4) || U32.is_eq(i, 5))); h), K.p2.fst(New(p, 4), New(p, 5), t), K.p2.snd(New(p, 4), New(p, 5), t))

def pick(b: Bool, +p: Four, +i: U32, +e: {U32.is_eq(i, 0) == b : Bool}, h: Yes(Lf.Talk(i)), +t: K.P2(New(p, 0), K.P2(New(p, 3), K.P2(New(p, 4), New(p, 5))))) -> New(p, i):
  match b:
    case True{}:
      to(x => New(p, x), i, 0, e, K.p2.fst(New(p, 0), K.P2(New(p, 3), K.P2(New(p, 4), New(p, 5))), t))
    case False{}:
      pick.next(U32.is_eq(i, 3), p, i, {==}, (%e : Yes(_ || (U32.is_eq(i, 3) || (U32.is_eq(i, 4) || U32.is_eq(i, 5)))); h), K.p2.fst(New(p, 3), K.P2(New(p, 4), New(p, 5)), K.p2.snd(New(p, 0), K.P2(New(p, 3), K.P2(New(p, 4), New(p, 5))), t)), K.p2.snd(New(p, 3), K.P2(New(p, 4), New(p, 5)), K.p2.snd(New(p, 0), K.P2(New(p, 3), K.P2(New(p, 4), New(p, 5))), t)))

def other(+m: Mm.Buffers, +v: Mm.Buffers, +z: Mm.Buffers, +w: Mm.Buffers, +a: Bool, +b: Bool, +c: Bool, +d: Bool, +i: U32, +n: {Lf.Talk(i) == False{} : Bool}, o: L.Wd(L.Pt{m, v, a, b}, i), x: Gc.Alt(Yes(Lf.Talk(i)), Gc.Alt(Yes(F.Free(i, False{}, False{})), Is(z, m, i))), y: Is(v, w, i)) -> L.Wd(L.Pt{z, w, c, d}, i):
  match o x:
    case _ Inl{t}:
      K.ft(L.Wd(L.Pt{z, w, c, d}, i), Equal.trans(Bool, True{}, Lf.Talk(i), False{}, Equal.sym(Bool, Lf.Talk(i), True{}, t), n))
    case _ Inr{Inl{f}}:
      Inl{(%Lf.free.any(i, False{}, False{}, c, d, n) : Yes(_); f)}
    case Inl{f} Inr{Inr{_}}:
      Inl{(%Lf.free.any(i, a, b, c, d, n) : Yes(_); f)}
    case Inr{g} Inr{Inr{x}}:
      Inr{K.trans3(Mu(), Me.Read(z, 0, i), Me.Read(m, 0, i), Me.Read(v, 0, i), Me.Read(w, 0, i), x, g, y)}

def item(t: Bool, +p: Four, +i: U32, +e: {Lf.Talk(i) == t : Bool}, ts: Talks(p), k: Keep(p, i), o: Old(p, i), y: Lane(p, i)) -> New(p, i):
  match t p:
    case True{} +p:
      pick(U32.is_eq(i, 0), p, i, {==}, e, ts)
    case False{} Four{+m, +v, +z, +w, +a, +b, +c, +d}:
      other(m, v, z, w, a, b, c, d, i, e, o, k, y)

def old.at(+p: Four, +n: Nat, +i: Nat, h: Sa.All(~Four, ~Old, p, n), l: Gc.Le(1n+i, n)) -> Old(p, Gr.U(i)):
  Sa.all.at(~Four, ~Old, p, n, Gr.U(i), h, K.le.lt.lt(U32.to_nat(Gr.U(i)), i, n, Ll.number.le(i), K.le.lt(i, n, l)))

def keep.at(+p: Four, +n: Nat, +i: Nat, h: Sa.All(~Four, ~Keep, p, n), l: Gc.Le(1n+i, n)) -> Keep(p, Gr.U(i)):
  Sa.all.at(~Four, ~Keep, p, n, Gr.U(i), h, K.le.lt.lt(U32.to_nat(Gr.U(i)), i, n, Ll.number.le(i), K.le.lt(i, n, l)))

def Both(k: Nat, p: Four, +a: Nat) -> Data:
  match p:
    case Four{_, +v, _, +w, _, _, _, _}:
      S.Words.both(k, v, 0, a, w, 0, a)

def both.at(p: Four, +k: Nat, +a: Nat, h: Both(1n+k, p, a)) -> K.P2(Lane(p, Gr.U(Nat.add(k, a))), Both(k, p, a)):
  match p:
    case Four{+m, +v, +z, +w, +x, +y, +c, +d}:
      (g, r) = h
      ((%K.add.comm(a, k) : Is(v, w, Gr.U(_)); g), r)

# k words more, from a on
def seg(k: Nat, +p: Four, +a: Nat, +n: Nat, +ts: Talks(p), +kp: Sa.All(~Four, ~Keep, p, n), +o: Sa.All(~Four, ~Old, p, n), h: Both(k, p, a), +l: Gc.Le(Nat.add(k, a), n), r: Sa.All(~Four, ~New, p, a)) -> Sa.All(~Four, ~New, p, Nat.add(k, a)):
  match k:
    case 0n:
      r
    case 1n++k:
      +x = {both.at(p, k, a, h) : K.P2(Lane(p, Gr.U(Nat.add(k, a))), Both(k, p, a))}
      +i = Nat.add(k, a)
      (item(Lf.Talk(Gr.U(i)), p, Gr.U(i), {==}, ts, keep.at(p, n, i, kp, l), old.at(p, n, i, o, l), K.p2.fst(Lane(p, Gr.U(i)), Both(k, p, a), x)),
        seg(k, p, a, n, ts, kp, o, K.p2.snd(Lane(p, Gr.U(i)), Both(k, p, a), x), K.le.trans(i, 1n+i, n, K.le.succ(i, i, K.le.refl(i)), l), r))

def free(p: Four, +i: U32, f: @+a: Bool -> @+b: Bool -> Yes(F.Free(i, a, b))) -> New(p, i):
  match p:
    case Four{_, _, _, _, _, _, +c, +d}:
      Inl{f(c)(d)}

def first(+p: Four, t: Talks(p)) -> Sa.All(~Four, ~New, p, 11n):
  (t0, t1) = t
  (t3, t2) = t1
  (t4, t5) = t2
  (free(p, 10, _ => _ => {==}), (free(p, 9, _ => _ => {==}), (free(p, 8, _ => _ => {==}), (free(p, 7, _ => _ => {==}), (free(p, 6, _ => _ => {==}), (t5, (t4, (t3, (free(p, 2, _ => _ => {==}), (free(p, 1, _ => _ => {==}), (t0, Unit{})))))))))))

def size(+two: Nat) -> {Nat.add(Nat.sub(Sl.Slice.size(two), 39n), 39n) == Sl.Slice.size(two) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.sub(Sl.Slice.size(two), 39n), 39n), Nat.add(39n, Nat.sub(Sl.Slice.size(two), 39n)), Sl.Slice.size(two), K.add.comm(Nat.sub(Sl.Slice.size(two), 39n), 39n), K.le.sub(39n, Sl.Slice.size(two), {==}))

# LEMMA
def words(+p: Four, +two: Nat, +ts: Talks(p), +kp: Sa.All(~Four, ~Keep, p, Sl.Slice.size(two)), +o: Sa.All(~Four, ~Old, p, Sl.Slice.size(two)), a: Both(23n, p, 11n), b: Both(3n, p, 35n), c: Both(Nat.sub(Sl.Slice.size(two), 39n), p, 39n)) -> Sa.All(~Four, ~New, p, Sl.Slice.size(two)):
  +n = Sl.Slice.size(two)
  +s1 = {seg(23n, p, 11n, n, ts, kp, o, a, {==}, first(p, ts)) : Sa.All(~Four, ~New, p, 34n)}
  +s2 = {seg(3n, p, 35n, n, ts, kp, o, b, {==}, (free(p, 34, _ => _ => {==}), s1)) : Sa.All(~Four, ~New, p, 38n)}
  +s3 = {seg(Nat.sub(n, 39n), p, 39n, n, ts, kp, o, c, (%Equal.sym(Nat, Nat.add(Nat.sub(n, 39n), 39n), n, size(two)) : Gc.Le(_, n); K.le.refl(n)), (free(p, 38, _ => _ => {==}), s2)) : Sa.All(~Four, ~New, p, Nat.add(Nat.sub(n, 39n), 39n))}
  %size(two) : Sa.All(~Four, ~New, p, _)
  s3
