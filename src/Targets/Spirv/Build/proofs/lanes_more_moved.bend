# What the lane had in its memory before it counted
# =================================================
#
# At its end a turn writes two words of the memory (Puts of ./lanes_shows_late.bend): how many entries there are, and how many it keeps. u: the memory before, and v: after. All other words are the same.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Link/proofs/state.bend as Ls
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_view.bend as Vw
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/blind.bend as Bl
import ./lanes_more_writes.bend as Mw
import ./lanes_shows_late.bend as La
import ./lanes_topped.bend as Td2

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def Moved(+u: Bs(), +v: Bs(), +bb: Nat) -> Data:
  Hp.Ex(La.Two, p => Hp.Ex(U32, t => Gc.And(Mw.Two(t, bb), Gc.And(St.There(La.Puts(p, t), u), Sc.Buffer.same(St.After(La.Puts(p, t), u), v, 1)))))

def Far(+x: Nat, +k: Nat) -> Data:
  Gc.Alt(Gc.Le(1n+x, Nat.double(k)), Gc.Le(1n+Nat.double(k), x))

def apart(+x: Nat, +k: Nat, +fx: Pc.Fits(x), +fk: Pc.Fits(Nat.double(k)), h: Far(x, k)) -> {U32.is_eq(Ls.At(k), Gr.U(x)) == False{} : Bool}:
  match h:
    case Inl{+l}:
      %Equal.sym(U32, Ls.At(k), Gr.U(Nat.double(k)), Ls.at.u(k)) : {U32.is_eq(_, Gr.U(x)) == False{} : Bool}
      %Bl.flip.eq(Gr.U(x), Gr.U(Nat.double(k))) : {_ == False{} : Bool}
      Vw.u.ne.if(U32.is_eq(Gr.U(x), Gr.U(Nat.double(k))), x, Nat.double(k), fx, fk, K.le.lt(x, Nat.double(k), l), {==})
    case Inr{+l}:
      %Equal.sym(U32, Ls.At(k), Gr.U(Nat.double(k)), Ls.at.u(k)) : {U32.is_eq(_, Gr.U(x)) == False{} : Bool}
      Vw.u.ne.if(U32.is_eq(Gr.U(Nat.double(k)), Gr.U(x)), Nat.double(k), x, fk, fx, K.le.lt(Nat.double(k), x, l), {==})

def not(p: La.Two, +t: U32, +bb: Nat, +x: U32, e: Mw.Two(t, bb), +a: {U32.is_eq(Ls.At(bb), x) == False{} : Bool}, +b: {U32.is_eq(Ls.At(Td2.Late(bb)), x) == False{} : Bool}) -> {St.Not(La.Puts(p, t), 1, x) == True{} : Bool}:
  match p e:
    case La.Two.none{} _:
      {==}
    case La.Two.both{_, _} Tuple{+e1, +e2}:
      %Equal.sym(U32, U32.sub(t, 1920), Ls.At(bb), e1) : {Bool.and(Bool.not(Bool.and(U32.is_eq(1, 1), U32.is_eq(U32.sub(t, 2), x))), Bool.and(Bool.not(Bool.and(U32.is_eq(1, 1), U32.is_eq(_, x))), True{})) == True{} : Bool}
      %Equal.sym(U32, U32.sub(t, 2), Ls.At(Td2.Late(bb)), e2) : {Bool.and(Bool.not(Bool.and(U32.is_eq(1, 1), U32.is_eq(_, x))), Bool.and(Bool.not(Bool.and(U32.is_eq(1, 1), U32.is_eq(Ls.At(bb), x))), True{})) == True{} : Bool}
      %Equal.sym(Bool, U32.is_eq(Ls.At(bb), x), False{}, a) : {Bool.and(Bool.not(Bool.and(U32.is_eq(1, 1), U32.is_eq(Ls.At(Td2.Late(bb)), x))), Bool.and(Bool.not(Bool.and(U32.is_eq(1, 1), _)), True{})) == True{} : Bool}
      %Equal.sym(Bool, U32.is_eq(Ls.At(Td2.Late(bb)), x), False{}, b) : {Bool.and(Bool.not(Bool.and(U32.is_eq(1, 1), _)), True{}) == True{} : Bool}
      {==}

def read(+u: Bs(), +v: Bs(), +bb: Nat, +x: Nat, +y: U32, m: Moved(u, v, bb), +fx: Pc.Fits(x), +f1: Pc.Fits(Nat.double(bb)), +f2: Pc.Fits(Nat.double(Td2.Late(bb))), +a: Far(x, bb), +b: Far(x, Td2.Late(bb)), +h: {Me.Read(v, 1, Gr.U(x)) == Some{y} : Mu()}) -> {Me.Read(u, 1, Gr.U(x)) == Some{y} : Mu()}:
  (+p, (+t, (+e, (+th, +sm)))) = m
  +w = St.After(La.Puts(p, t), u)
  +n = {not(p, t, bb, Gr.U(x), e, apart(x, bb, fx, f1, a), apart(x, Td2.Late(bb), fx, f2, b)) : {St.Not(La.Puts(p, t), 1, Gr.U(x)) == True{} : Bool}}
  Equal.trans(Mu(), Me.Read(u, 1, Gr.U(x)), St.Get(La.Puts(p, t), u, 1, Gr.U(x)), Some{y}, Equal.sym(Mu(), St.Get(La.Puts(p, t), u, 1, Gr.U(x)), Me.Read(u, 1, Gr.U(x)), St.get.not(La.Puts(p, t), u, 1, Gr.U(x), n)),
    Equal.trans(Mu(), St.Get(La.Puts(p, t), u, 1, Gr.U(x)), Me.Read(w, 1, Gr.U(x)), Some{y}, Equal.sym(Mu(), Me.Read(w, 1, Gr.U(x)), St.Get(La.Puts(p, t), u, 1, Gr.U(x)), St.get(La.Puts(p, t), u, 1, Gr.U(x), th)),
      Sc.read.other(1, v, w, Gr.U(x), y, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 1), Mm.Buffers.at(v, 1), sm), h)))

# An odd word
# -----------

def odd.if(q: Bool, +a: Nat, +k: Nat, +e: {Nat.is_lt(a, k) == q : Bool}) -> Far(Nat.add(Nat.double(a), 1n), k):
  match q:
    case True{}:
      Inl{Li.le([a, k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{1n}}}, Li.E.d{Li.E.v{1n}}, (K.lt.le(a, k, e), (K.lt.le(a, k, e), Unit{})), {==})}
    case False{}:
      Inr{Li.le([a, k], [Li.Two{Li.E.v{1n}, Li.E.v{0n}}, Li.Two{Li.E.v{1n}, Li.E.v{0n}}], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{1n}}}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{1n}}, (K.lt.not(a, k, e), (K.lt.not(a, k, e), Unit{})), {==})}

# LEMMA
def odd(+u: Bs(), +v: Bs(), +bb: Nat, +a: Nat, +y: U32, +m: Moved(u, v, bb), +fx: Pc.Fits(Nat.add(Nat.double(a), 1n)), +f1: Pc.Fits(Nat.double(bb)), +f2: Pc.Fits(Nat.double(Td2.Late(bb))), +h: {Me.Read(v, 1, Gr.U(Nat.add(Nat.double(a), 1n))) == Some{y} : Mu()}) -> {Me.Read(u, 1, Gr.U(Nat.add(Nat.double(a), 1n))) == Some{y} : Mu()}:
  read(u, v, bb, Nat.add(Nat.double(a), 1n), y, m, fx, f1, f2, odd.if(Nat.is_lt(a, bb), a, bb, {==}), odd.if(Nat.is_lt(a, Td2.Late(bb)), a, Td2.Late(bb), {==}), h)

# LEMMA. Between the two
def even(+u: Bs(), +v: Bs(), +bb: Nat, +b: Nat, +y: U32, +m: Moved(u, v, bb), +fx: Pc.Fits(Nat.double(b)), +f1: Pc.Fits(Nat.double(bb)), +f2: Pc.Fits(Nat.double(Td2.Late(bb))), +lo: Gc.Le(1n+bb, b), +hi: Gc.Le(1n+b, Td2.Late(bb)), +h: {Me.Read(v, 1, Gr.U(Nat.double(b))) == Some{y} : Mu()}) -> {Me.Read(u, 1, Gr.U(Nat.double(b))) == Some{y} : Mu()}:
  read(u, v, bb, Nat.double(b), y, m, fx, f1, f2, Inr{Li.le([bb, b], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Li.E.d{Li.E.v{1n}}, (lo, (lo, Unit{})), {==})},
    Inl{Li.le([bb, b], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.a{Li.E.k{959n}, Li.E.v{0n}}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.a{Li.E.k{959n}, Li.E.v{0n}}}], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{1n}}}, Li.E.d{Li.E.a{Li.E.k{959n}, Li.E.v{0n}}}, (hi, (hi, Unit{})), {==})}, h)
