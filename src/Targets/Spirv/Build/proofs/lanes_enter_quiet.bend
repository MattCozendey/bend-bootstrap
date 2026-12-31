# Enter does not write into the record of its offer
# =================================================
#
# At the end of its first pass the lane asks if somebody still needs its work: the word 9 of the record, or the word 10 for the other bank. Enter writes into the memory only the first watched frame of the lane (Rest.links of
# ./lanes_enter.bend), and the records are apart from all watched frames. So the word is as it was: Quiet of ./lanes_enter_pass.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_watch.bend as Wa
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_enter.bend as E
import ./lanes_enter_pass.bend as Ep

# the word 9, and the word 10
def nine(+id: Nat) -> {U32.add(Ls.At(id), 9) == U32.add(Ls.At(4n+id), 1) : U32}:
  %Equal.sym(U32, Ls.At(id), Gr.U(Nat.double(id)), Ls.at.u(id)) : {U32.add(_, 9) == U32.add(Ls.At(4n+id), 1) : U32}
  %Equal.sym(U32, Ls.At(4n+id), Gr.U(Nat.double(4n+id)), Ls.at.u(4n+id)) : {U32.add(Gr.U(Nat.double(id)), 9) == U32.add(_, 1) : U32}
  Gr.eq([id], [], Gr.G.a{Gr.G.n{Li.E.d{Li.E.v{0n}}}, Gr.G.k{9}}, Gr.G.a{Gr.G.n{Li.E.d{Li.E.a{Li.E.k{4n}, Li.E.v{0n}}}}, Gr.G.k{1}}, {==})

def ten(+id: Nat) -> {U32.add(Ls.At(id), 10) == Ls.At(5n+id) : U32}:
  %Equal.sym(U32, Ls.At(id), Gr.U(Nat.double(id)), Ls.at.u(id)) : {U32.add(_, 10) == Ls.At(5n+id) : U32}
  %Equal.sym(U32, Ls.At(5n+id), Gr.U(Nat.double(5n+id)), Ls.at.u(5n+id)) : {U32.add(Gr.U(Nat.double(id)), 10) == _ : U32}
  Gr.eq([id], [], Gr.G.a{Gr.G.n{Li.E.d{Li.E.v{0n}}}, Gr.G.k{10}}, Gr.G.n{Li.E.d{Li.E.a{Li.E.k{5n}, Li.E.v{0n}}}}, {==})

def misses(+a: U32, +i: U32, +x: {U32.is_eq(a, i) == False{} : Bool}, +y: {U32.is_eq(U32.add(a, 1), i) == False{} : Bool}) -> {T.Miss([a, U32.inc(a)], i) == True{} : Bool}:
  %Oi.u32.inc_eq(a) : {T.Miss([a, _], i) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(a, i), False{}, x) : {Bool.and(Bool.not(_), Bool.and(Bool.not(U32.is_eq(U32.add(a, 1), i)), True{})) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(U32.add(a, 1), i), False{}, y) : {Bool.and(Bool.not(False{}), Bool.and(Bool.not(_), True{})) == True{} : Bool}
  {==}

def Halves(+a: U32, +j: Nat) -> Data:
  Gc.And({U32.is_eq(a, Ls.At(j)) == False{} : Bool}, {U32.is_eq(a, U32.add(Ls.At(j), 1)) == False{} : Bool})

def low(+a: U32, +j: Nat, h: Halves(a, j)) -> {U32.is_eq(a, Ls.At(j)) == False{} : Bool}:
  (x, _) = h
  x

def high(+a: U32, +j: Nat, h: Halves(a, j)) -> {U32.is_eq(a, U32.add(Ls.At(j), 1)) == False{} : Bool}:
  (_, x) = h
  x

def apart(+id: Nat, +j: Nat, +w: Nat, +lo: Gc.Le(id, j), +hi: Gc.Le(1n+j, 6n+id), h: Gc.Alt(Gc.Le(6n+id, w), Gc.Le(1n+w, id))) -> {Nat.is_eq(j, w) == False{} : Bool}:
  match h:
    case Inl{e}:
      K.lt.ne(j, w, K.le.lt(j, w, K.le.trans(1n+j, 6n+id, w, hi, e)))
    case Inr{e}:
      Wa.ne.above(w, j, K.le.trans(1n+w, id, j, e, lo))

def word(+id: Nat, +w: Nat, b: Bool, +f4: Wa.Fit31(4n+id), +f5: Wa.Fit31(5n+id), +fw: Wa.Fit31(w), +h: Gc.Alt(Gc.Le(6n+id, w), Gc.Le(1n+w, id))) -> {T.Miss([Ls.At(w), U32.inc(Ls.At(w))], U32.add(Ls.At(id), U32.add(9, Me.Bit(b)))) == True{} : Bool}:
  match b:
    case False{}:
      +a = Ls.At(w)
      +j = {4n+id : Nat}
      +ne = apart(id, j, w, K.le.right(4n, id), K.le.right(1n, 5n+id), h)
      %Equal.sym(U32, U32.add(Ls.At(id), 9), U32.add(Ls.At(j), 1), nine(id)) : {T.Miss([a, U32.inc(a)], _) == True{} : Bool}
      misses(a, U32.add(Ls.At(j), 1), high(a, j, Wa.off.at(a, w, j, fw, f4, ne, Inl{{==}})), high(U32.add(a, 1), j, Wa.off.at(U32.add(a, 1), w, j, fw, f4, ne, Inr{{==}})))
    case True{}:
      +a = Ls.At(w)
      +j = {5n+id : Nat}
      +ne = apart(id, j, w, K.le.right(5n, id), K.le.refl(6n+id), h)
      %Equal.sym(U32, U32.add(Ls.At(id), 10), Ls.At(j), ten(id)) : {T.Miss([a, U32.inc(a)], _) == True{} : Bool}
      misses(a, Ls.At(j), low(a, j, Wa.off.at(a, w, j, fw, f5, ne, Inl{{==}})), low(U32.add(a, 1), j, Wa.off.at(U32.add(a, 1), w, j, fw, f5, ne, Inr{{==}})))

def kept(+u1: Mm.Buffers, +u: Mm.Buffers, +two: Nat, +top: Nat, +s: S.Space, +id: Nat, +b: Bool, +a: U32, +m: {T.Miss([Ls.At(S.Space.watch(s, 0n)), U32.inc(Ls.At(S.Space.watch(s, 0n)))], U32.add(Ls.At(id), U32.add(9, Me.Bit(b)))) == True{} : Bool}, x: S.Note.is(u1, id, U32.add(9, Me.Bit(b)), a),
  w: J.Writes(u1, u, E.Rest.links(two, top), [J.Root(s, 0n), U32.inc(J.Root(s, 0n))])) -> S.Note.is(u, id, U32.add(9, Me.Bit(b)), a):
  +i = U32.add(Ls.At(id), U32.add(9, Me.Bit(b)))
  Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, i), Me.Read(u1, 1, i), Some{a}, T.stay(u1, u, E.Rest.links(two, top), [J.Root(s, 0n), U32.inc(J.Root(s, 0n))], 1, i, ({==}, m), w), x)

# LEMMA. h: the record is apart from the first watched frame of the lane; x: the word when the lane has its memory
def quiet(+u1: Mm.Buffers, +two: Nat, +top: Nat, +s: S.Space, +id: Nat, +b: Bool, +f4: Wa.Fit31(4n+id), +f5: Wa.Fit31(5n+id), +fw: Wa.Fit31(S.Space.watch(s, 0n)), +h: Gc.Alt(Gc.Le(6n+id, S.Space.watch(s, 0n)), Gc.Le(1n+S.Space.watch(s, 0n), id)), +x: S.Note.is(u1, id, U32.add(9, Me.Bit(b)), 0)) -> Ep.Quiet(u1, two, top, s, id, b):
  +u => w => kept(u1, u, two, top, s, id, b, 0, word(id, S.Space.watch(s, 0n), b, f4, f5, fw, h), x, w)
