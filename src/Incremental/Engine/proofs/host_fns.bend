# The host: the functions that a step sends
# =========================================
#
# A step sends the functions of some homes, but for those that were at the same number with
# the same bytes. So each function of such a home is among the patches, or it was there
# (homes.sent), and the patches say nothing but the bytes of these functions (homes.gives).

import Base
import ../../../Compiler/Wasm/shared/bytes.bend as By
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Emit/impl.bend as Em
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Shared/proofs/kit.bend as K
import ./host_at.bend as A
import ./host_sent.bend as S
import ../../../Shared/proofs/order.bend as Ord

def Bodies() -> Data:
  List<&2, Ob.Body>

def u32.is(+a: U32, +b: U32, h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  Ord.u32.eq(a, b, E.is.eq(U32.cmp(a, b), h))

# The same bytes
# --------------

def same.l(a: Bool, -r: Unit -> Bool, h: {Lk.Same.if(a, r) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff({False{} == True{} : Bool}, h)

def same.r(a: Bool, -r: Unit -> Bool, h: {Lk.Same.if(a, r) == True{} : Bool}) -> {r(Unit{}) == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.ff({r(Unit{}) == True{} : Bool}, h)

def parts.same(ps: List<&2, Ob.Part>, qs: List<&2, Ob.Part>, +t: Ob.Rows, +u: Ob.Rows, +r: A.Bs(), h: {Lk.Parts.same(ps, qs, t, u) == True{} : Bool}) -> {Ob.Parts.bytes(ps, t, r) == Ob.Parts.bytes(qs, u, r) : A.Bs()}:
  match ps qs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{Ob.Part.byte{+b0}, +qs2}:
      K.ff({r == Ob.Parts.bytes(Con{Ob.Part.byte{b0}, qs2}, u, r) : A.Bs()}, h)
    case Nil{} Con{Ob.Part.four{+b0}, +qs2}:
      K.ff({r == Ob.Parts.bytes(Con{Ob.Part.four{b0}, qs2}, u, r) : A.Bs()}, h)
    case Nil{} Con{Ob.Part.two{+b0}, +qs2}:
      K.ff({r == Ob.Parts.bytes(Con{Ob.Part.two{b0}, qs2}, u, r) : A.Bs()}, h)
    case Nil{} Con{Ob.Part.three{+b0}, +qs2}:
      K.ff({r == Ob.Parts.bytes(Con{Ob.Part.three{b0}, qs2}, u, r) : A.Bs()}, h)
    case Nil{} Con{Ob.Part.fn{+b0, +b1, +b2}, +qs2}:
      K.ff({r == Ob.Parts.bytes(Con{Ob.Part.fn{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Nil{} Con{Ob.Part.kind{+b0}, +qs2}:
      K.ff({r == Ob.Parts.bytes(Con{Ob.Part.kind{b0}, qs2}, u, r) : A.Bs()}, h)
    case Nil{} Con{Ob.Part.fn_low{+b0, +b1, +b2}, +qs2}:
      K.ff({r == Ob.Parts.bytes(Con{Ob.Part.fn_low{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Nil{} Con{Ob.Part.kind_low{+b0}, +qs2}:
      K.ff({r == Ob.Parts.bytes(Con{Ob.Part.kind_low{b0}, qs2}, u, r) : A.Bs()}, h)
    case Nil{} Con{Ob.Part.ctor{+b0, +b1, +b2}, +qs2}:
      K.ff({r == Ob.Parts.bytes(Con{Ob.Part.ctor{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Nil{} Con{Ob.Part.eight{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7}, +qs2}:
      K.ff({r == Ob.Parts.bytes(Con{Ob.Part.eight{b0, b1, b2, b3, b4, b5, b6, b7}, qs2}, u, r) : A.Bs()}, h)
    case Nil{} Con{Ob.Part.half{+b0, +b1, +b2, +b3}, +qs2}:
      K.ff({r == Ob.Parts.bytes(Con{Ob.Part.half{b0, b1, b2, b3}, qs2}, u, r) : A.Bs()}, h)
    case Nil{} Con{Ob.Part.pair{+b0, +b1}, +qs2}:
      K.ff({r == Ob.Parts.bytes(Con{Ob.Part.pair{b0, b1}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.byte{+a0}, +ps2} Nil{}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.byte{a0}, ps2}, t, r) == r : A.Bs()}, h)
    case Con{Ob.Part.four{+a0}, +ps2} Nil{}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.four{a0}, ps2}, t, r) == r : A.Bs()}, h)
    case Con{Ob.Part.two{+a0}, +ps2} Nil{}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.two{a0}, ps2}, t, r) == r : A.Bs()}, h)
    case Con{Ob.Part.three{+a0}, +ps2} Nil{}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.three{a0}, ps2}, t, r) == r : A.Bs()}, h)
    case Con{Ob.Part.fn{+a0, +a1, +a2}, +ps2} Nil{}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.fn{a0, a1, a2}, ps2}, t, r) == r : A.Bs()}, h)
    case Con{Ob.Part.kind{+a0}, +ps2} Nil{}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.kind{a0}, ps2}, t, r) == r : A.Bs()}, h)
    case Con{Ob.Part.fn_low{+a0, +a1, +a2}, +ps2} Nil{}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.fn_low{a0, a1, a2}, ps2}, t, r) == r : A.Bs()}, h)
    case Con{Ob.Part.kind_low{+a0}, +ps2} Nil{}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.kind_low{a0}, ps2}, t, r) == r : A.Bs()}, h)
    case Con{Ob.Part.ctor{+a0, +a1, +a2}, +ps2} Nil{}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.ctor{a0, a1, a2}, ps2}, t, r) == r : A.Bs()}, h)
    case Con{Ob.Part.eight{+a0, +a1, +a2, +a3, +a4, +a5, +a6, +a7}, +ps2} Nil{}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.eight{a0, a1, a2, a3, a4, a5, a6, a7}, ps2}, t, r) == r : A.Bs()}, h)
    case Con{Ob.Part.half{+a0, +a1, +a2, +a3}, +ps2} Nil{}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.half{a0, a1, a2, a3}, ps2}, t, r) == r : A.Bs()}, h)
    case Con{Ob.Part.pair{+a0, +a1}, +ps2} Nil{}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.pair{a0, a1}, ps2}, t, r) == r : A.Bs()}, h)
    case Con{Ob.Part.byte{+a0}, +ps2} Con{Ob.Part.byte{+b0}, +qs2}:
      +h0 = h
      %u32.is(a0, b0, same.l(U32.is_eq(a0, b0), z => Lk.Parts.same(ps2, qs2, t, u), h0)) : {Ob.Parts.bytes(ps2, t, By.Put(a0, r)) == Ob.Parts.bytes(qs2, u, By.Put(_, r)) : A.Bs()}
      parts.same(ps2, qs2, t, u, By.Put(a0, r), same.r(U32.is_eq(a0, b0), z => Lk.Parts.same(ps2, qs2, t, u), h0))
    case Con{Ob.Part.byte{+a0}, +ps2} Con{Ob.Part.four{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.byte{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.four{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.byte{+a0}, +ps2} Con{Ob.Part.two{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.byte{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.two{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.byte{+a0}, +ps2} Con{Ob.Part.three{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.byte{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.three{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.byte{+a0}, +ps2} Con{Ob.Part.fn{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.byte{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.byte{+a0}, +ps2} Con{Ob.Part.kind{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.byte{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.byte{+a0}, +ps2} Con{Ob.Part.fn_low{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.byte{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn_low{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.byte{+a0}, +ps2} Con{Ob.Part.kind_low{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.byte{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind_low{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.byte{+a0}, +ps2} Con{Ob.Part.ctor{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.byte{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.ctor{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.byte{+a0}, +ps2} Con{Ob.Part.eight{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.byte{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.eight{b0, b1, b2, b3, b4, b5, b6, b7}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.byte{+a0}, +ps2} Con{Ob.Part.half{+b0, +b1, +b2, +b3}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.byte{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.half{b0, b1, b2, b3}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.byte{+a0}, +ps2} Con{Ob.Part.pair{+b0, +b1}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.byte{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.pair{b0, b1}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.four{+a0}, +ps2} Con{Ob.Part.byte{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.four{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.byte{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.four{+a0}, +ps2} Con{Ob.Part.four{+b0}, +qs2}:
      +h0 = h
      %u32.is(a0, b0, same.l(U32.is_eq(a0, b0), z => Lk.Parts.same(ps2, qs2, t, u), h0)) : {Ob.Parts.bytes(ps2, t, Ob.Four(a0, r)) == Ob.Parts.bytes(qs2, u, Ob.Four(_, r)) : A.Bs()}
      parts.same(ps2, qs2, t, u, Ob.Four(a0, r), same.r(U32.is_eq(a0, b0), z => Lk.Parts.same(ps2, qs2, t, u), h0))
    case Con{Ob.Part.four{+a0}, +ps2} Con{Ob.Part.two{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.four{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.two{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.four{+a0}, +ps2} Con{Ob.Part.three{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.four{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.three{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.four{+a0}, +ps2} Con{Ob.Part.fn{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.four{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.four{+a0}, +ps2} Con{Ob.Part.kind{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.four{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.four{+a0}, +ps2} Con{Ob.Part.fn_low{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.four{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn_low{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.four{+a0}, +ps2} Con{Ob.Part.kind_low{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.four{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind_low{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.four{+a0}, +ps2} Con{Ob.Part.ctor{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.four{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.ctor{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.four{+a0}, +ps2} Con{Ob.Part.eight{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.four{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.eight{b0, b1, b2, b3, b4, b5, b6, b7}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.four{+a0}, +ps2} Con{Ob.Part.half{+b0, +b1, +b2, +b3}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.four{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.half{b0, b1, b2, b3}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.four{+a0}, +ps2} Con{Ob.Part.pair{+b0, +b1}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.four{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.pair{b0, b1}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.two{+a0}, +ps2} Con{Ob.Part.byte{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.two{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.byte{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.two{+a0}, +ps2} Con{Ob.Part.four{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.two{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.four{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.two{+a0}, +ps2} Con{Ob.Part.two{+b0}, +qs2}:
      +h0 = h
      %u32.is(a0, b0, same.l(U32.is_eq(a0, b0), z => Lk.Parts.same(ps2, qs2, t, u), h0)) : {Ob.Parts.bytes(ps2, t, By.Put(a0, By.Put(U32.shrn(a0, 8n), r))) == Ob.Parts.bytes(qs2, u, By.Put(_, By.Put(U32.shrn(_, 8n), r))) : A.Bs()}
      parts.same(ps2, qs2, t, u, By.Put(a0, By.Put(U32.shrn(a0, 8n), r)), same.r(U32.is_eq(a0, b0), z => Lk.Parts.same(ps2, qs2, t, u), h0))
    case Con{Ob.Part.two{+a0}, +ps2} Con{Ob.Part.three{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.two{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.three{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.two{+a0}, +ps2} Con{Ob.Part.fn{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.two{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.two{+a0}, +ps2} Con{Ob.Part.kind{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.two{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.two{+a0}, +ps2} Con{Ob.Part.fn_low{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.two{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn_low{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.two{+a0}, +ps2} Con{Ob.Part.kind_low{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.two{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind_low{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.two{+a0}, +ps2} Con{Ob.Part.ctor{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.two{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.ctor{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.two{+a0}, +ps2} Con{Ob.Part.eight{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.two{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.eight{b0, b1, b2, b3, b4, b5, b6, b7}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.two{+a0}, +ps2} Con{Ob.Part.half{+b0, +b1, +b2, +b3}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.two{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.half{b0, b1, b2, b3}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.two{+a0}, +ps2} Con{Ob.Part.pair{+b0, +b1}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.two{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.pair{b0, b1}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.three{+a0}, +ps2} Con{Ob.Part.byte{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.three{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.byte{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.three{+a0}, +ps2} Con{Ob.Part.four{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.three{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.four{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.three{+a0}, +ps2} Con{Ob.Part.two{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.three{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.two{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.three{+a0}, +ps2} Con{Ob.Part.three{+b0}, +qs2}:
      +h0 = h
      %u32.is(a0, b0, same.l(U32.is_eq(a0, b0), z => Lk.Parts.same(ps2, qs2, t, u), h0)) : {Ob.Parts.bytes(ps2, t, By.Put(a0, By.Put(U32.shrn(a0, 8n), By.Put(U32.shrn(a0, 16n), r)))) == Ob.Parts.bytes(qs2, u, By.Put(_, By.Put(U32.shrn(_, 8n), By.Put(U32.shrn(_, 16n), r)))) : A.Bs()}
      parts.same(ps2, qs2, t, u, By.Put(a0, By.Put(U32.shrn(a0, 8n), By.Put(U32.shrn(a0, 16n), r))), same.r(U32.is_eq(a0, b0), z => Lk.Parts.same(ps2, qs2, t, u), h0))
    case Con{Ob.Part.three{+a0}, +ps2} Con{Ob.Part.fn{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.three{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.three{+a0}, +ps2} Con{Ob.Part.kind{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.three{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.three{+a0}, +ps2} Con{Ob.Part.fn_low{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.three{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn_low{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.three{+a0}, +ps2} Con{Ob.Part.kind_low{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.three{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind_low{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.three{+a0}, +ps2} Con{Ob.Part.ctor{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.three{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.ctor{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.three{+a0}, +ps2} Con{Ob.Part.eight{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.three{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.eight{b0, b1, b2, b3, b4, b5, b6, b7}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.three{+a0}, +ps2} Con{Ob.Part.half{+b0, +b1, +b2, +b3}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.three{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.half{b0, b1, b2, b3}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.three{+a0}, +ps2} Con{Ob.Part.pair{+b0, +b1}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.three{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.pair{b0, b1}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.fn{+a0, +a1, +a2}, +ps2} Con{Ob.Part.byte{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.fn{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.byte{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.fn{+a0, +a1, +a2}, +ps2} Con{Ob.Part.four{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.fn{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.four{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.fn{+a0, +a1, +a2}, +ps2} Con{Ob.Part.two{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.fn{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.two{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.fn{+a0, +a1, +a2}, +ps2} Con{Ob.Part.three{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.fn{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.three{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.fn{+a0, +a1, +a2}, +ps2} Con{Ob.Part.fn{+b0, +b1, +b2}, +qs2}:
      +h0 = h
      %u32.is(Ob.Rows.fn(a0, a1, a2, t), Ob.Rows.fn(b0, b1, b2, u), same.l(U32.is_eq(Ob.Rows.fn(a0, a1, a2, t), Ob.Rows.fn(b0, b1, b2, u)), z => Lk.Parts.same(ps2, qs2, t, u), h0)) : {Ob.Parts.bytes(ps2, t, Ob.Leb4(Ob.Rows.fn(a0, a1, a2, t), r)) == Ob.Parts.bytes(qs2, u, Ob.Leb4(_, r)) : A.Bs()}
      parts.same(ps2, qs2, t, u, Ob.Leb4(Ob.Rows.fn(a0, a1, a2, t), r), same.r(U32.is_eq(Ob.Rows.fn(a0, a1, a2, t), Ob.Rows.fn(b0, b1, b2, u)), z => Lk.Parts.same(ps2, qs2, t, u), h0))
    case Con{Ob.Part.fn{+a0, +a1, +a2}, +ps2} Con{Ob.Part.kind{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.fn{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.fn{+a0, +a1, +a2}, +ps2} Con{Ob.Part.fn_low{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.fn{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn_low{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.fn{+a0, +a1, +a2}, +ps2} Con{Ob.Part.kind_low{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.fn{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind_low{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.fn{+a0, +a1, +a2}, +ps2} Con{Ob.Part.ctor{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.fn{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.ctor{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.fn{+a0, +a1, +a2}, +ps2} Con{Ob.Part.eight{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.fn{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.eight{b0, b1, b2, b3, b4, b5, b6, b7}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.fn{+a0, +a1, +a2}, +ps2} Con{Ob.Part.half{+b0, +b1, +b2, +b3}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.fn{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.half{b0, b1, b2, b3}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.fn{+a0, +a1, +a2}, +ps2} Con{Ob.Part.pair{+b0, +b1}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.fn{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.pair{b0, b1}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.kind{+a0}, +ps2} Con{Ob.Part.byte{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.kind{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.byte{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.kind{+a0}, +ps2} Con{Ob.Part.four{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.kind{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.four{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.kind{+a0}, +ps2} Con{Ob.Part.two{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.kind{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.two{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.kind{+a0}, +ps2} Con{Ob.Part.three{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.kind{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.three{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.kind{+a0}, +ps2} Con{Ob.Part.fn{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.kind{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.kind{+a0}, +ps2} Con{Ob.Part.kind{+b0}, +qs2}:
      +h0 = h
      %u32.is(Ob.Rows.kind(a0, t), Ob.Rows.kind(b0, u), same.l(U32.is_eq(Ob.Rows.kind(a0, t), Ob.Rows.kind(b0, u)), z => Lk.Parts.same(ps2, qs2, t, u), h0)) : {Ob.Parts.bytes(ps2, t, Ob.Leb4(Ob.Rows.kind(a0, t), r)) == Ob.Parts.bytes(qs2, u, Ob.Leb4(_, r)) : A.Bs()}
      parts.same(ps2, qs2, t, u, Ob.Leb4(Ob.Rows.kind(a0, t), r), same.r(U32.is_eq(Ob.Rows.kind(a0, t), Ob.Rows.kind(b0, u)), z => Lk.Parts.same(ps2, qs2, t, u), h0))
    case Con{Ob.Part.kind{+a0}, +ps2} Con{Ob.Part.fn_low{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.kind{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn_low{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.kind{+a0}, +ps2} Con{Ob.Part.kind_low{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.kind{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind_low{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.kind{+a0}, +ps2} Con{Ob.Part.ctor{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.kind{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.ctor{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.kind{+a0}, +ps2} Con{Ob.Part.eight{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.kind{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.eight{b0, b1, b2, b3, b4, b5, b6, b7}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.kind{+a0}, +ps2} Con{Ob.Part.half{+b0, +b1, +b2, +b3}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.kind{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.half{b0, b1, b2, b3}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.kind{+a0}, +ps2} Con{Ob.Part.pair{+b0, +b1}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.kind{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.pair{b0, b1}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.fn_low{+a0, +a1, +a2}, +ps2} Con{Ob.Part.byte{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.fn_low{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.byte{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.fn_low{+a0, +a1, +a2}, +ps2} Con{Ob.Part.four{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.fn_low{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.four{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.fn_low{+a0, +a1, +a2}, +ps2} Con{Ob.Part.two{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.fn_low{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.two{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.fn_low{+a0, +a1, +a2}, +ps2} Con{Ob.Part.three{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.fn_low{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.three{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.fn_low{+a0, +a1, +a2}, +ps2} Con{Ob.Part.fn{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.fn_low{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.fn_low{+a0, +a1, +a2}, +ps2} Con{Ob.Part.kind{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.fn_low{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.fn_low{+a0, +a1, +a2}, +ps2} Con{Ob.Part.fn_low{+b0, +b1, +b2}, +qs2}:
      +h0 = h
      %u32.is(Ob.Rows.fn(a0, a1, a2, t), Ob.Rows.fn(b0, b1, b2, u), same.l(U32.is_eq(Ob.Rows.fn(a0, a1, a2, t), Ob.Rows.fn(b0, b1, b2, u)), z => Lk.Parts.same(ps2, qs2, t, u), h0)) : {Ob.Parts.bytes(ps2, t, Ob.Low4(Ob.Rows.fn(a0, a1, a2, t), r)) == Ob.Parts.bytes(qs2, u, Ob.Low4(_, r)) : A.Bs()}
      parts.same(ps2, qs2, t, u, Ob.Low4(Ob.Rows.fn(a0, a1, a2, t), r), same.r(U32.is_eq(Ob.Rows.fn(a0, a1, a2, t), Ob.Rows.fn(b0, b1, b2, u)), z => Lk.Parts.same(ps2, qs2, t, u), h0))
    case Con{Ob.Part.fn_low{+a0, +a1, +a2}, +ps2} Con{Ob.Part.kind_low{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.fn_low{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind_low{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.fn_low{+a0, +a1, +a2}, +ps2} Con{Ob.Part.ctor{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.fn_low{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.ctor{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.fn_low{+a0, +a1, +a2}, +ps2} Con{Ob.Part.eight{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.fn_low{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.eight{b0, b1, b2, b3, b4, b5, b6, b7}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.fn_low{+a0, +a1, +a2}, +ps2} Con{Ob.Part.half{+b0, +b1, +b2, +b3}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.fn_low{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.half{b0, b1, b2, b3}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.fn_low{+a0, +a1, +a2}, +ps2} Con{Ob.Part.pair{+b0, +b1}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.fn_low{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.pair{b0, b1}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.kind_low{+a0}, +ps2} Con{Ob.Part.byte{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.kind_low{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.byte{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.kind_low{+a0}, +ps2} Con{Ob.Part.four{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.kind_low{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.four{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.kind_low{+a0}, +ps2} Con{Ob.Part.two{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.kind_low{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.two{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.kind_low{+a0}, +ps2} Con{Ob.Part.three{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.kind_low{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.three{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.kind_low{+a0}, +ps2} Con{Ob.Part.fn{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.kind_low{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.kind_low{+a0}, +ps2} Con{Ob.Part.kind{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.kind_low{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.kind_low{+a0}, +ps2} Con{Ob.Part.fn_low{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.kind_low{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn_low{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.kind_low{+a0}, +ps2} Con{Ob.Part.kind_low{+b0}, +qs2}:
      +h0 = h
      %u32.is(Ob.Rows.kind(a0, t), Ob.Rows.kind(b0, u), same.l(U32.is_eq(Ob.Rows.kind(a0, t), Ob.Rows.kind(b0, u)), z => Lk.Parts.same(ps2, qs2, t, u), h0)) : {Ob.Parts.bytes(ps2, t, Ob.Low4(Ob.Rows.kind(a0, t), r)) == Ob.Parts.bytes(qs2, u, Ob.Low4(_, r)) : A.Bs()}
      parts.same(ps2, qs2, t, u, Ob.Low4(Ob.Rows.kind(a0, t), r), same.r(U32.is_eq(Ob.Rows.kind(a0, t), Ob.Rows.kind(b0, u)), z => Lk.Parts.same(ps2, qs2, t, u), h0))
    case Con{Ob.Part.kind_low{+a0}, +ps2} Con{Ob.Part.ctor{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.kind_low{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.ctor{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.kind_low{+a0}, +ps2} Con{Ob.Part.eight{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.kind_low{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.eight{b0, b1, b2, b3, b4, b5, b6, b7}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.kind_low{+a0}, +ps2} Con{Ob.Part.half{+b0, +b1, +b2, +b3}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.kind_low{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.half{b0, b1, b2, b3}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.kind_low{+a0}, +ps2} Con{Ob.Part.pair{+b0, +b1}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.kind_low{a0}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.pair{b0, b1}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.ctor{+a0, +a1, +a2}, +ps2} Con{Ob.Part.byte{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.ctor{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.byte{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.ctor{+a0, +a1, +a2}, +ps2} Con{Ob.Part.four{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.ctor{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.four{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.ctor{+a0, +a1, +a2}, +ps2} Con{Ob.Part.two{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.ctor{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.two{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.ctor{+a0, +a1, +a2}, +ps2} Con{Ob.Part.three{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.ctor{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.three{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.ctor{+a0, +a1, +a2}, +ps2} Con{Ob.Part.fn{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.ctor{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.ctor{+a0, +a1, +a2}, +ps2} Con{Ob.Part.kind{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.ctor{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.ctor{+a0, +a1, +a2}, +ps2} Con{Ob.Part.fn_low{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.ctor{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn_low{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.ctor{+a0, +a1, +a2}, +ps2} Con{Ob.Part.kind_low{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.ctor{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind_low{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.ctor{+a0, +a1, +a2}, +ps2} Con{Ob.Part.ctor{+b0, +b1, +b2}, +qs2}:
      +h0 = h
      +x = U32.is_eq(Ob.Rows.kind(a0, t), Ob.Rows.kind(b0, u))
      +y = U32.is_eq(a1, b1)
      +z = U32.is_eq(a2, b2)
      +e = {same.l(Bool.and(x, Bool.and(y, z)), v => Lk.Parts.same(ps2, qs2, t, u), h0) : {Bool.and(x, Bool.and(y, z)) == True{} : Bool}}
      +f = {K.and.r(x, Bool.and(y, z), e) : {Bool.and(y, z) == True{} : Bool}}
      %u32.is(Ob.Rows.kind(a0, t), Ob.Rows.kind(b0, u), K.and.l(x, Bool.and(y, z), e)) : {Ob.Parts.bytes(ps2, t, Ob.Ctor.bytes(Em.Hi(Ob.Rows.kind(a0, t), a1), a2, r)) == Ob.Parts.bytes(qs2, u, Ob.Ctor.bytes(Em.Hi(_, b1), b2, r)) : A.Bs()}
      %u32.is(a1, b1, K.and.l(y, z, f)) : {Ob.Parts.bytes(ps2, t, Ob.Ctor.bytes(Em.Hi(Ob.Rows.kind(a0, t), a1), a2, r)) == Ob.Parts.bytes(qs2, u, Ob.Ctor.bytes(Em.Hi(Ob.Rows.kind(a0, t), _), b2, r)) : A.Bs()}
      %u32.is(a2, b2, K.and.r(y, z, f)) : {Ob.Parts.bytes(ps2, t, Ob.Ctor.bytes(Em.Hi(Ob.Rows.kind(a0, t), a1), a2, r)) == Ob.Parts.bytes(qs2, u, Ob.Ctor.bytes(Em.Hi(Ob.Rows.kind(a0, t), a1), _, r)) : A.Bs()}
      parts.same(ps2, qs2, t, u, Ob.Ctor.bytes(Em.Hi(Ob.Rows.kind(a0, t), a1), a2, r), same.r(Bool.and(x, Bool.and(y, z)), v => Lk.Parts.same(ps2, qs2, t, u), h0))
    case Con{Ob.Part.ctor{+a0, +a1, +a2}, +ps2} Con{Ob.Part.eight{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.ctor{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.eight{b0, b1, b2, b3, b4, b5, b6, b7}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.ctor{+a0, +a1, +a2}, +ps2} Con{Ob.Part.half{+b0, +b1, +b2, +b3}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.ctor{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.half{b0, b1, b2, b3}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.ctor{+a0, +a1, +a2}, +ps2} Con{Ob.Part.pair{+b0, +b1}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.ctor{a0, a1, a2}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.pair{b0, b1}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.eight{+a0, +a1, +a2, +a3, +a4, +a5, +a6, +a7}, +ps2} Con{Ob.Part.byte{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.eight{a0, a1, a2, a3, a4, a5, a6, a7}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.byte{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.eight{+a0, +a1, +a2, +a3, +a4, +a5, +a6, +a7}, +ps2} Con{Ob.Part.four{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.eight{a0, a1, a2, a3, a4, a5, a6, a7}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.four{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.eight{+a0, +a1, +a2, +a3, +a4, +a5, +a6, +a7}, +ps2} Con{Ob.Part.two{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.eight{a0, a1, a2, a3, a4, a5, a6, a7}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.two{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.eight{+a0, +a1, +a2, +a3, +a4, +a5, +a6, +a7}, +ps2} Con{Ob.Part.three{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.eight{a0, a1, a2, a3, a4, a5, a6, a7}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.three{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.eight{+a0, +a1, +a2, +a3, +a4, +a5, +a6, +a7}, +ps2} Con{Ob.Part.fn{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.eight{a0, a1, a2, a3, a4, a5, a6, a7}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.eight{+a0, +a1, +a2, +a3, +a4, +a5, +a6, +a7}, +ps2} Con{Ob.Part.kind{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.eight{a0, a1, a2, a3, a4, a5, a6, a7}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.eight{+a0, +a1, +a2, +a3, +a4, +a5, +a6, +a7}, +ps2} Con{Ob.Part.fn_low{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.eight{a0, a1, a2, a3, a4, a5, a6, a7}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn_low{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.eight{+a0, +a1, +a2, +a3, +a4, +a5, +a6, +a7}, +ps2} Con{Ob.Part.kind_low{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.eight{a0, a1, a2, a3, a4, a5, a6, a7}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind_low{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.eight{+a0, +a1, +a2, +a3, +a4, +a5, +a6, +a7}, +ps2} Con{Ob.Part.ctor{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.eight{a0, a1, a2, a3, a4, a5, a6, a7}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.ctor{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.eight{+a0, +a1, +a2, +a3, +a4, +a5, +a6, +a7}, +ps2} Con{Ob.Part.eight{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7}, +qs2}:
      +h0 = h
      +he = same.l(Lk.Eight.is_eq(a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7), z => Lk.Parts.same(ps2, qs2, t, u), h0)
      +hl = K.and.l(Bool.and(Bool.and(U32.is_eq(a0, b0), U32.is_eq(a1, b1)), Bool.and(U32.is_eq(a2, b2), U32.is_eq(a3, b3))), Bool.and(Bool.and(U32.is_eq(a4, b4), U32.is_eq(a5, b5)), Bool.and(U32.is_eq(a6, b6), U32.is_eq(a7, b7))), he)
      +hr = K.and.r(Bool.and(Bool.and(U32.is_eq(a0, b0), U32.is_eq(a1, b1)), Bool.and(U32.is_eq(a2, b2), U32.is_eq(a3, b3))), Bool.and(Bool.and(U32.is_eq(a4, b4), U32.is_eq(a5, b5)), Bool.and(U32.is_eq(a6, b6), U32.is_eq(a7, b7))), he)
      +hab = K.and.l(Bool.and(U32.is_eq(a0, b0), U32.is_eq(a1, b1)), Bool.and(U32.is_eq(a2, b2), U32.is_eq(a3, b3)), hl)
      +hcd = K.and.r(Bool.and(U32.is_eq(a0, b0), U32.is_eq(a1, b1)), Bool.and(U32.is_eq(a2, b2), U32.is_eq(a3, b3)), hl)
      +hef = K.and.l(Bool.and(U32.is_eq(a4, b4), U32.is_eq(a5, b5)), Bool.and(U32.is_eq(a6, b6), U32.is_eq(a7, b7)), hr)
      +hgh = K.and.r(Bool.and(U32.is_eq(a4, b4), U32.is_eq(a5, b5)), Bool.and(U32.is_eq(a6, b6), U32.is_eq(a7, b7)), hr)
      +q0 = u32.is(a0, b0, K.and.l(U32.is_eq(a0, b0), U32.is_eq(a1, b1), hab))
      +q1 = u32.is(a1, b1, K.and.r(U32.is_eq(a0, b0), U32.is_eq(a1, b1), hab))
      +q2 = u32.is(a2, b2, K.and.l(U32.is_eq(a2, b2), U32.is_eq(a3, b3), hcd))
      +q3 = u32.is(a3, b3, K.and.r(U32.is_eq(a2, b2), U32.is_eq(a3, b3), hcd))
      +q4 = u32.is(a4, b4, K.and.l(U32.is_eq(a4, b4), U32.is_eq(a5, b5), hef))
      +q5 = u32.is(a5, b5, K.and.r(U32.is_eq(a4, b4), U32.is_eq(a5, b5), hef))
      +q6 = u32.is(a6, b6, K.and.l(U32.is_eq(a6, b6), U32.is_eq(a7, b7), hgh))
      +q7 = u32.is(a7, b7, K.and.r(U32.is_eq(a6, b6), U32.is_eq(a7, b7), hgh))
      %q0 : {Ob.Parts.bytes(ps2, t, Ob.Four(a7, Ob.Four(a6, Ob.Four(a5, Ob.Four(a4, Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r))))))))) == Ob.Parts.bytes(qs2, u, Ob.Four(b7, Ob.Four(b6, Ob.Four(b5, Ob.Four(b4, Ob.Four(b3, Ob.Four(b2, Ob.Four(b1, Ob.Four(_, r))))))))) : A.Bs()}
      %q1 : {Ob.Parts.bytes(ps2, t, Ob.Four(a7, Ob.Four(a6, Ob.Four(a5, Ob.Four(a4, Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r))))))))) == Ob.Parts.bytes(qs2, u, Ob.Four(b7, Ob.Four(b6, Ob.Four(b5, Ob.Four(b4, Ob.Four(b3, Ob.Four(b2, Ob.Four(_, Ob.Four(a0, r))))))))) : A.Bs()}
      %q2 : {Ob.Parts.bytes(ps2, t, Ob.Four(a7, Ob.Four(a6, Ob.Four(a5, Ob.Four(a4, Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r))))))))) == Ob.Parts.bytes(qs2, u, Ob.Four(b7, Ob.Four(b6, Ob.Four(b5, Ob.Four(b4, Ob.Four(b3, Ob.Four(_, Ob.Four(a1, Ob.Four(a0, r))))))))) : A.Bs()}
      %q3 : {Ob.Parts.bytes(ps2, t, Ob.Four(a7, Ob.Four(a6, Ob.Four(a5, Ob.Four(a4, Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r))))))))) == Ob.Parts.bytes(qs2, u, Ob.Four(b7, Ob.Four(b6, Ob.Four(b5, Ob.Four(b4, Ob.Four(_, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r))))))))) : A.Bs()}
      %q4 : {Ob.Parts.bytes(ps2, t, Ob.Four(a7, Ob.Four(a6, Ob.Four(a5, Ob.Four(a4, Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r))))))))) == Ob.Parts.bytes(qs2, u, Ob.Four(b7, Ob.Four(b6, Ob.Four(b5, Ob.Four(_, Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r))))))))) : A.Bs()}
      %q5 : {Ob.Parts.bytes(ps2, t, Ob.Four(a7, Ob.Four(a6, Ob.Four(a5, Ob.Four(a4, Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r))))))))) == Ob.Parts.bytes(qs2, u, Ob.Four(b7, Ob.Four(b6, Ob.Four(_, Ob.Four(a4, Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r))))))))) : A.Bs()}
      %q6 : {Ob.Parts.bytes(ps2, t, Ob.Four(a7, Ob.Four(a6, Ob.Four(a5, Ob.Four(a4, Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r))))))))) == Ob.Parts.bytes(qs2, u, Ob.Four(b7, Ob.Four(_, Ob.Four(a5, Ob.Four(a4, Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r))))))))) : A.Bs()}
      %q7 : {Ob.Parts.bytes(ps2, t, Ob.Four(a7, Ob.Four(a6, Ob.Four(a5, Ob.Four(a4, Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r))))))))) == Ob.Parts.bytes(qs2, u, Ob.Four(_, Ob.Four(a6, Ob.Four(a5, Ob.Four(a4, Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r))))))))) : A.Bs()}
      parts.same(ps2, qs2, t, u, Ob.Four(a7, Ob.Four(a6, Ob.Four(a5, Ob.Four(a4, Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r)))))))), same.r(Lk.Eight.is_eq(a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7), z => Lk.Parts.same(ps2, qs2, t, u), h0))
    case Con{Ob.Part.eight{+a0, +a1, +a2, +a3, +a4, +a5, +a6, +a7}, +ps2} Con{Ob.Part.half{+b0, +b1, +b2, +b3}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.eight{a0, a1, a2, a3, a4, a5, a6, a7}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.half{b0, b1, b2, b3}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.eight{+a0, +a1, +a2, +a3, +a4, +a5, +a6, +a7}, +ps2} Con{Ob.Part.pair{+b0, +b1}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.eight{a0, a1, a2, a3, a4, a5, a6, a7}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.pair{b0, b1}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.half{+a0, +a1, +a2, +a3}, +ps2} Con{Ob.Part.byte{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.half{a0, a1, a2, a3}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.byte{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.half{+a0, +a1, +a2, +a3}, +ps2} Con{Ob.Part.four{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.half{a0, a1, a2, a3}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.four{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.half{+a0, +a1, +a2, +a3}, +ps2} Con{Ob.Part.two{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.half{a0, a1, a2, a3}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.two{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.half{+a0, +a1, +a2, +a3}, +ps2} Con{Ob.Part.three{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.half{a0, a1, a2, a3}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.three{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.half{+a0, +a1, +a2, +a3}, +ps2} Con{Ob.Part.fn{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.half{a0, a1, a2, a3}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.half{+a0, +a1, +a2, +a3}, +ps2} Con{Ob.Part.kind{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.half{a0, a1, a2, a3}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.half{+a0, +a1, +a2, +a3}, +ps2} Con{Ob.Part.fn_low{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.half{a0, a1, a2, a3}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn_low{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.half{+a0, +a1, +a2, +a3}, +ps2} Con{Ob.Part.kind_low{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.half{a0, a1, a2, a3}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind_low{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.half{+a0, +a1, +a2, +a3}, +ps2} Con{Ob.Part.ctor{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.half{a0, a1, a2, a3}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.ctor{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.half{+a0, +a1, +a2, +a3}, +ps2} Con{Ob.Part.eight{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.half{a0, a1, a2, a3}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.eight{b0, b1, b2, b3, b4, b5, b6, b7}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.half{+a0, +a1, +a2, +a3}, +ps2} Con{Ob.Part.half{+b0, +b1, +b2, +b3}, +qs2}:
      +h0 = h
      +he = same.l(Lk.Half.is_eq(a0, a1, a2, a3, b0, b1, b2, b3), z => Lk.Parts.same(ps2, qs2, t, u), h0)
      +hab = K.and.l(Bool.and(U32.is_eq(a0, b0), U32.is_eq(a1, b1)), Bool.and(U32.is_eq(a2, b2), U32.is_eq(a3, b3)), he)
      +hcd = K.and.r(Bool.and(U32.is_eq(a0, b0), U32.is_eq(a1, b1)), Bool.and(U32.is_eq(a2, b2), U32.is_eq(a3, b3)), he)
      +q0 = u32.is(a0, b0, K.and.l(U32.is_eq(a0, b0), U32.is_eq(a1, b1), hab))
      +q1 = u32.is(a1, b1, K.and.r(U32.is_eq(a0, b0), U32.is_eq(a1, b1), hab))
      +q2 = u32.is(a2, b2, K.and.l(U32.is_eq(a2, b2), U32.is_eq(a3, b3), hcd))
      +q3 = u32.is(a3, b3, K.and.r(U32.is_eq(a2, b2), U32.is_eq(a3, b3), hcd))
      %q0 : {Ob.Parts.bytes(ps2, t, Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r))))) == Ob.Parts.bytes(qs2, u, Ob.Four(b3, Ob.Four(b2, Ob.Four(b1, Ob.Four(_, r))))) : A.Bs()}
      %q1 : {Ob.Parts.bytes(ps2, t, Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r))))) == Ob.Parts.bytes(qs2, u, Ob.Four(b3, Ob.Four(b2, Ob.Four(_, Ob.Four(a0, r))))) : A.Bs()}
      %q2 : {Ob.Parts.bytes(ps2, t, Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r))))) == Ob.Parts.bytes(qs2, u, Ob.Four(b3, Ob.Four(_, Ob.Four(a1, Ob.Four(a0, r))))) : A.Bs()}
      %q3 : {Ob.Parts.bytes(ps2, t, Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r))))) == Ob.Parts.bytes(qs2, u, Ob.Four(_, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r))))) : A.Bs()}
      parts.same(ps2, qs2, t, u, Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r)))), same.r(Lk.Half.is_eq(a0, a1, a2, a3, b0, b1, b2, b3), z => Lk.Parts.same(ps2, qs2, t, u), h0))
    case Con{Ob.Part.half{+a0, +a1, +a2, +a3}, +ps2} Con{Ob.Part.pair{+b0, +b1}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.half{a0, a1, a2, a3}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.pair{b0, b1}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.pair{+a0, +a1}, +ps2} Con{Ob.Part.byte{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.pair{a0, a1}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.byte{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.pair{+a0, +a1}, +ps2} Con{Ob.Part.four{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.pair{a0, a1}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.four{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.pair{+a0, +a1}, +ps2} Con{Ob.Part.two{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.pair{a0, a1}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.two{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.pair{+a0, +a1}, +ps2} Con{Ob.Part.three{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.pair{a0, a1}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.three{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.pair{+a0, +a1}, +ps2} Con{Ob.Part.fn{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.pair{a0, a1}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.pair{+a0, +a1}, +ps2} Con{Ob.Part.kind{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.pair{a0, a1}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.pair{+a0, +a1}, +ps2} Con{Ob.Part.fn_low{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.pair{a0, a1}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn_low{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.pair{+a0, +a1}, +ps2} Con{Ob.Part.kind_low{+b0}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.pair{a0, a1}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind_low{b0}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.pair{+a0, +a1}, +ps2} Con{Ob.Part.ctor{+b0, +b1, +b2}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.pair{a0, a1}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.ctor{b0, b1, b2}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.pair{+a0, +a1}, +ps2} Con{Ob.Part.eight{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.pair{a0, a1}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.eight{b0, b1, b2, b3, b4, b5, b6, b7}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.pair{+a0, +a1}, +ps2} Con{Ob.Part.half{+b0, +b1, +b2, +b3}, +qs2}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.pair{a0, a1}, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.half{b0, b1, b2, b3}, qs2}, u, r) : A.Bs()}, h)
    case Con{Ob.Part.pair{+a0, +a1}, +ps2} Con{Ob.Part.pair{+b0, +b1}, +qs2}:
      +h0 = h
      +he = same.l(Bool.and(U32.is_eq(a0, b0), U32.is_eq(a1, b1)), z => Lk.Parts.same(ps2, qs2, t, u), h0)
      +q0 = u32.is(a0, b0, K.and.l(U32.is_eq(a0, b0), U32.is_eq(a1, b1), he))
      +q1 = u32.is(a1, b1, K.and.r(U32.is_eq(a0, b0), U32.is_eq(a1, b1), he))
      %q0 : {Ob.Parts.bytes(ps2, t, Ob.Four(a1, Ob.Four(a0, r))) == Ob.Parts.bytes(qs2, u, Ob.Four(b1, Ob.Four(_, r))) : A.Bs()}
      %q1 : {Ob.Parts.bytes(ps2, t, Ob.Four(a1, Ob.Four(a0, r))) == Ob.Parts.bytes(qs2, u, Ob.Four(_, Ob.Four(a0, r))) : A.Bs()}
      parts.same(ps2, qs2, t, u, Ob.Four(a1, Ob.Four(a0, r)), same.r(Bool.and(U32.is_eq(a0, b0), U32.is_eq(a1, b1)), z => Lk.Parts.same(ps2, qs2, t, u), h0))

# FACT: when the linker finds two functions the same, they are the same bytes
def body.same(b: Ob.Body, c: Ob.Body, +t: Ob.Rows, +u: Ob.Rows, h: {Lk.Body.same(b, c, t, u) == True{} : Bool}) -> {Ob.Body.bytes(b, t, Nil{}) == Ob.Body.bytes(c, u, Nil{}) : A.Bs()}:
  match b c:
    case Ob.Body{_, +m, +ps} Ob.Body{_, +n, +qs}:
      +h0 = h
      %K.eq.nat(m, n, same.l(Nat.is_eq(m, n), x => Lk.Parts.same(ps, qs, t, u), h0)) : {By.Uleb.nat(m, Ob.Parts.bytes(ps, t, Nil{})) == By.Uleb.nat(_, Ob.Parts.bytes(qs, u, Nil{})) : A.Bs()}
      %parts.same(ps, qs, t, u, Nil{}, same.r(Nat.is_eq(m, n), x => Lk.Parts.same(ps, qs, t, u), h0)) : {By.Uleb.nat(m, Ob.Parts.bytes(ps, t, Nil{})) == By.Uleb.nat(m, _) : A.Bs()}
      {==}

# What a home has
# ---------------

def Code.bodies(c: Lk.Code) -> Bodies():
  match c:
    case Lk.Code{bs, _, _}:
      bs

def Code.numbers(c: Lk.Code) -> Lk.Numbers:
  match c:
    case Lk.Code{_, ns, _}:
      ns

def Code.rows(c: Lk.Code) -> Ob.Rows:
  match c:
    case Lk.Code{_, _, t}:
      t

def At(bs: Bodies(), k: Nat) -> Maybe<&2, Ob.Body>:
  List.get(&2, Ob.Body, bs, k)

# the function b with the number x and the rows t was o among cs, with the number y and the
# rows s, and the same bytes
def Same(+cs: Bodies(), +k: Nat, +x: U32, +y: U32, +b: Ob.Body, +t: Ob.Rows, +s: Ob.Rows) -> Data:
  Sigma<&2, &2, Ob.Body, o => K.P2({At(cs, k) == Some{o} : Maybe<&2, Ob.Body>}, K.P2({x == y : U32}, {Ob.Body.bytes(b, t, Nil{}) == Ob.Body.bytes(o, s, Nil{}) : A.Bs()}))>

def Sent(+qs: A.Patches(), +cs: Bodies(), +k: Nat, +x: U32, +y: U32, +b: Ob.Body, +t: Ob.Rows, +s: Ob.Rows) -> Data:
  Either<&2, &2, {A.Makes(qs, x) == True{} : Bool}, Same(cs, k, x, y, b, t, s)>

# Functions of a home
# -------------------

def patch.makes(b: Bool, +i: U32, -c: Ob.Body, -t: Ob.Rows, +r: A.Patches(), +x: U32, h: {A.Makes(r, x) == True{} : Bool}) -> {A.Makes(Lk.Body.patch(b, i, c, t, r), x) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      S.or.r(U32.is_eq(x, i), A.Makes(r, x), h)

def bodies.makes(bs: Bodies(), cs: Bodies(), +u: Nat, +ns: Lk.Numbers, +ms: Lk.Numbers, +t: Ob.Rows, +s: Ob.Rows, +r: A.Patches(), +x: U32, h: {A.Makes(r, x) == True{} : Bool}) -> {A.Makes(Lk.Bodies.patches(bs, cs, u, ns, ms, t, s, r), x) == True{} : Bool}:
  match bs cs:
    case Nil{} Nil{}:
      h
    case Nil{} Con{_, _}:
      h
    case Con{+b, +rest} Nil{}:
      S.or.r(U32.is_eq(x, Lk.Numbers.at(ns, u)), A.Makes(Lk.Bodies.patches(rest, Nil{}, 1n+u, ns, ms, t, s, r), x), bodies.makes(rest, Nil{}, 1n+u, ns, ms, t, s, r, x, h))
    case Con{+b, +rest} Con{+c, +more}:
      +i = Lk.Numbers.at(ns, u)
      patch.makes(Lk.Same.if(U32.is_eq(i, Lk.Numbers.at(ms, u)), y => Lk.Body.same(b, c, t, s)), i, b, t, Lk.Bodies.patches(rest, more, 1n+u, ns, ms, t, s, r), x, bodies.makes(rest, more, 1n+u, ns, ms, t, s, r, x, h))

def here.if(same: Bool, +b: Ob.Body, +c: Ob.Body, +more: Bodies(), +i: U32, +j: U32, +t: Ob.Rows, +s: Ob.Rows, +r: A.Patches(), es: {Lk.Same.if(U32.is_eq(i, j), y => Lk.Body.same(b, c, t, s)) == same : Bool}) ->
  Sent(Lk.Body.patch(same, i, b, t, r), Con{c, more}, 0n, i, j, b, t, s):
  match same:
    case True{}:
      +h0 = es
      Inr{(c, ({==}, (u32.is(i, j, same.l(U32.is_eq(i, j), y => Lk.Body.same(b, c, t, s), h0)), body.same(b, c, t, s, same.r(U32.is_eq(i, j), y => Lk.Body.same(b, c, t, s), h0)))))}
    case False{}:
      Inl{(%Equal.sym(Bool, U32.is_eq(i, i), True{}, S.u32.refl(i)) : {Bool.or(_, A.Makes(r, i)) == True{} : Bool}; {==})}

def sent.up(+same: Bool, +i: U32, +c: Ob.Body, +t0: Ob.Rows, +r: A.Patches(), +o0: Ob.Body, -cs: Bodies(), -k: Nat, +x: U32, -y: U32, -b: Ob.Body, -t: Ob.Rows, -s: Ob.Rows, h: Sent(r, cs, k, x, y, b, t, s)) -> Sent(Lk.Body.patch(same, i, c, t0, r), Con{o0, cs}, 1n+k, x, y, b, t, s):
  match h:
    case Inl{e}:
      Inl{patch.makes(same, i, c, t0, r, x, e)}
    case Inr{w}:
      Inr{w}

def at.nil(k: Nat) -> {At(Nil{}, k) == None{} : Maybe<&2, Ob.Body>}:
  match k:
    case 0n:
      {==}
    case 1n+_:
      {==}

def none.same(-G: Type, +k: Nat, -x: U32, -y: U32, -b: Ob.Body, -t: Ob.Rows, -s: Ob.Rows, h: Same(Nil{}, k, x, y, b, t, s)) -> G:
  match h:
    case Tuple{+o, Tuple{e, _}}:
      K.none.some(Ob.Body, G, o, Equal.trans(Maybe<&2, Ob.Body>, None{}, At(Nil{}, k), Some{o}, Equal.sym(Maybe<&2, Ob.Body>, At(Nil{}, k), None{}, at.nil(k)), e))

def sent.new(+i: U32, +c: Ob.Body, +t0: Ob.Rows, +r: A.Patches(), +k: Nat, +x: U32, -y: U32, -b: Ob.Body, -t: Ob.Rows, -s: Ob.Rows, h: Sent(r, Nil{}, k, x, y, b, t, s)) -> Sent(Con{Lk.Patch.fn{i, c, t0}, r}, Nil{}, 1n+k, x, y, b, t, s):
  match h:
    case Inl{e}:
      Inl{S.or.r(U32.is_eq(x, i), A.Makes(r, x), e)}
    case Inr{w}:
      none.same(Sent(Con{Lk.Patch.fn{i, c, t0}, r}, Nil{}, 1n+k, x, y, b, t, s), k, x, y, b, t, s, w)

# the function k of bs, which has the number k more than u
def bodies.sent(bs: Bodies(), cs: Bodies(), k: Nat, +u: Nat, +ns: Lk.Numbers, +ms: Lk.Numbers, +t: Ob.Rows, +s: Ob.Rows, +r: A.Patches(), +b: Ob.Body, e: {At(bs, k) == Some{b} : Maybe<&2, Ob.Body>}) ->
  Sent(Lk.Bodies.patches(bs, cs, u, ns, ms, t, s, r), cs, k, Lk.Numbers.at(ns, Nat.add(k, u)), Lk.Numbers.at(ms, Nat.add(k, u)), b, t, s):
  match bs cs k:
    case Nil{} +ds +j:
      K.none.some(Ob.Body, Sent(r, ds, j, Lk.Numbers.at(ns, Nat.add(j, u)), Lk.Numbers.at(ms, Nat.add(j, u)), b, t, s), b, e)
    case Con{+c, +rest} Nil{} 0n:
      +i = Lk.Numbers.at(ns, u)
      %K.some.inj(Ob.Body, c, b, e) : Sent(Con{Lk.Patch.fn{i, c, t}, Lk.Bodies.patches(rest, Nil{}, 1n+u, ns, ms, t, s, r)}, Nil{}, 0n, i, Lk.Numbers.at(ms, u), _, t, s)
      Inl{(%Equal.sym(Bool, U32.is_eq(i, i), True{}, S.u32.refl(i)) : {Bool.or(_, A.Makes(Lk.Bodies.patches(rest, Nil{}, 1n+u, ns, ms, t, s, r), i)) == True{} : Bool}; {==})}
    case Con{+c, +rest} Nil{} 1n++j:
      %K.add.succ(j, u) : Sent(Con{Lk.Patch.fn{Lk.Numbers.at(ns, u), c, t}, Lk.Bodies.patches(rest, Nil{}, 1n+u, ns, ms, t, s, r)}, Nil{}, 1n+j, Lk.Numbers.at(ns, _), Lk.Numbers.at(ms, _), b, t, s)
      sent.new(Lk.Numbers.at(ns, u), c, t, Lk.Bodies.patches(rest, Nil{}, 1n+u, ns, ms, t, s, r), j, Lk.Numbers.at(ns, Nat.add(j, 1n+u)), Lk.Numbers.at(ms, Nat.add(j, 1n+u)), b, t, s, bodies.sent(rest, Nil{}, j, 1n+u, ns, ms, t, s, r, b, e))
    case Con{+c, +rest} Con{+d, +more} 0n:
      +i = Lk.Numbers.at(ns, u)
      +j = Lk.Numbers.at(ms, u)
      %K.some.inj(Ob.Body, c, b, e) : Sent(Lk.Body.patch(Lk.Same.if(U32.is_eq(i, j), y => Lk.Body.same(c, d, t, s)), i, c, t, Lk.Bodies.patches(rest, more, 1n+u, ns, ms, t, s, r)), Con{d, more}, 0n, i, j, _, t, s)
      here.if(Lk.Same.if(U32.is_eq(i, j), y => Lk.Body.same(c, d, t, s)), c, d, more, i, j, t, s, Lk.Bodies.patches(rest, more, 1n+u, ns, ms, t, s, r), {==})
    case Con{+c, +rest} Con{+d, +more} 1n++j:
      +i = Lk.Numbers.at(ns, u)
      %K.add.succ(j, u) : Sent(Lk.Body.patch(Lk.Same.if(U32.is_eq(i, Lk.Numbers.at(ms, u)), y => Lk.Body.same(c, d, t, s)), i, c, t, Lk.Bodies.patches(rest, more, 1n+u, ns, ms, t, s, r)), Con{d, more}, 1n+j, Lk.Numbers.at(ns, _), Lk.Numbers.at(ms, _), b, t, s)
      sent.up(Lk.Same.if(U32.is_eq(i, Lk.Numbers.at(ms, u)), y => Lk.Body.same(c, d, t, s)), i, c, t, Lk.Bodies.patches(rest, more, 1n+u, ns, ms, t, s, r), d, more, j, Lk.Numbers.at(ns, Nat.add(j, 1n+u)), Lk.Numbers.at(ms, Nat.add(j, 1n+u)), b, t, s, bodies.sent(rest, more, j, 1n+u, ns, ms, t, s, r, b, e))

def code.sent(c: Lk.Code, d: Lk.Code, +k: Nat, +r: A.Patches(), +b: Ob.Body, e: {At(Code.bodies(c), k) == Some{b} : Maybe<&2, Ob.Body>}) ->
  Sent(Lk.Code.patches(c, d, r), Code.bodies(d), k, Lk.Numbers.at(Code.numbers(c), k), Lk.Numbers.at(Code.numbers(d), k), b, Code.rows(c), Code.rows(d)):
  match c d:
    case Lk.Code{+bs, +ns, +t} Lk.Code{+cs, +ms, +s}:
      %K.add.zero(k) : Sent(Lk.Bodies.patches(bs, cs, 0n, ns, ms, t, s, r), cs, k, Lk.Numbers.at(ns, _), Lk.Numbers.at(ms, _), b, t, s)
      bodies.sent(bs, cs, k, 0n, ns, ms, t, s, r, b, e)

def code.makes(c: Lk.Code, d: Lk.Code, +r: A.Patches(), +x: U32, h: {A.Makes(r, x) == True{} : Bool}) -> {A.Makes(Lk.Code.patches(c, d, r), x) == True{} : Bool}:
  match c d:
    case Lk.Code{+bs, +ns, +t} Lk.Code{+cs, +ms, +s}:
      bodies.makes(bs, cs, 0n, ns, ms, t, s, r, x, h)

# Homes
# -----

def Homes() -> Data:
  List<&2, Nt.Home>

def Mem(hs: Homes(), +h: Nt.Home) -> Data:
  match hs:
    case Nil{}:
      {False{} == True{} : Bool}
    case Con{i, rest}:
      Either<&2, &2, {i == h : Nt.Home}, Mem(rest, h)>

# the number of the function u of h in the program l
def Num(l: Lk.Linked, +h: Nt.Home, u: Nat) -> U32:
  Lk.Numbers.at(Code.numbers(Lk.Home.code(h, l)), u)

# the bytes of the function b of h in l
def Bytes(l: Lk.Linked, +h: Nt.Home, b: Ob.Body) -> A.Bs():
  Ob.Body.bytes(b, Code.rows(Lk.Home.code(h, l)), Nil{})

# the function u of h is b in the program l
def Is(l: Lk.Linked, +h: Nt.Home, +u: Nat, +b: Ob.Body) -> Data:
  {At(Code.bodies(Lk.Home.code(h, l)), u) == Some{b} : Maybe<&2, Ob.Body>}

# the function u of h, which is b in l, is among the patches, or it was in the program o
def Goes(+qs: A.Patches(), +o: Lk.Linked, +l: Lk.Linked, +h: Nt.Home, +u: Nat, +b: Ob.Body) -> Data:
  Sent(qs, Code.bodies(Lk.Home.code(h, o)), u, Num(l, h, u), Num(o, h, u), b, Code.rows(Lk.Home.code(h, l)), Code.rows(Lk.Home.code(h, o)))

def goes.up(+c: Lk.Code, +d: Lk.Code, +r: A.Patches(), -cs: Bodies(), -k: Nat, +x: U32, -y: U32, -b: Ob.Body, -t: Ob.Rows, -s: Ob.Rows, h: Sent(r, cs, k, x, y, b, t, s)) -> Sent(Lk.Code.patches(c, d, r), cs, k, x, y, b, t, s):
  match h:
    case Inl{e}:
      Inl{code.makes(c, d, r, x, e)}
    case Inr{w}:
      Inr{w}

# FACT: each function of the homes that go out is among the patches, or it was there
def homes.sent(hs: Homes(), +o: Lk.Linked, +l: Lk.Linked, +r: A.Patches(), +h: Nt.Home, +u: Nat, +b: Ob.Body, +e: Is(l, h, u, b), m: Mem(hs, h)) -> Goes(Lk.Homes.patches(hs, o, l, r), o, l, h, u, b):
  match hs m:
    case Nil{} +z:
      K.ff(Goes(r, o, l, h, u, b), z)
    case Con{+i, +rest} Inl{q}:
      %Equal.sym(Nt.Home, i, h, q) : Goes(Lk.Code.patches(Lk.Home.code(_, l), Lk.Home.code(_, o), Lk.Homes.patches(rest, o, l, r)), o, l, h, u, b)
      code.sent(Lk.Home.code(h, l), Lk.Home.code(h, o), u, Lk.Homes.patches(rest, o, l, r), b, e)
    case Con{+i, +rest} Inr{n}:
      goes.up(Lk.Home.code(i, l), Lk.Home.code(i, o), Lk.Homes.patches(rest, o, l, r), Code.bodies(Lk.Home.code(h, o)), u, Num(l, h, u), Num(o, h, u), b, Code.rows(Lk.Home.code(h, l)), Code.rows(Lk.Home.code(h, o)),
        homes.sent(rest, o, l, r, h, u, b, e, n))

# What they say
# -------------

# each function of bs with the number x has the bytes w. u: the first one
def Bodies.give(bs: Bodies(), +u: Nat, +ns: Lk.Numbers, +t: Ob.Rows, +x: U32, +w: A.Bs()) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2(A.When(U32.is_eq(x, Lk.Numbers.at(ns, u)), {Ob.Body.bytes(b, t, Nil{}) == w : A.Bs()}), Bodies.give(rest, 1n+u, ns, t, x, w))

def Code.give(c: Lk.Code, +x: U32, +w: A.Bs()) -> Data:
  match c:
    case Lk.Code{bs, ns, t}:
      Bodies.give(bs, 0n, ns, t, x, w)

def Homes.give(hs: Homes(), +l: Lk.Linked, +x: U32, +w: A.Bs()) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{h, rest}:
      K.P2(Code.give(Lk.Home.code(h, l), x, w), Homes.give(rest, l, x, w))

def patch.gives(b: Bool, -i: U32, -c: Ob.Body, -t: Ob.Rows, -r: A.Patches(), -x: U32, -w: A.Bs(), g: A.When(U32.is_eq(x, i), {Ob.Body.bytes(c, t, Nil{}) == w : A.Bs()}), o: A.Gives(r, x, w)) -> A.Gives(Lk.Body.patch(b, i, c, t, r), x, w):
  match b:
    case True{}:
      o
    case False{}:
      (g, o)

def bodies.gives(bs: Bodies(), cs: Bodies(), +u: Nat, +ns: Lk.Numbers, +ms: Lk.Numbers, +t: Ob.Rows, +s: Ob.Rows, +r: A.Patches(), +x: U32, +w: A.Bs(), g: Bodies.give(bs, u, ns, t, x, w), o: A.Gives(r, x, w)) -> A.Gives(Lk.Bodies.patches(bs, cs, u, ns, ms, t, s, r), x, w):
  match bs cs:
    case Nil{} Nil{}:
      o
    case Nil{} Con{_, _}:
      o
    case Con{+b, +rest} Nil{}:
      (g1, g2) = g
      (g1, bodies.gives(rest, Nil{}, 1n+u, ns, ms, t, s, r, x, w, g2, o))
    case Con{+b, +rest} Con{+c, +more}:
      (g1, g2) = g
      +i = Lk.Numbers.at(ns, u)
      patch.gives(Lk.Same.if(U32.is_eq(i, Lk.Numbers.at(ms, u)), y => Lk.Body.same(b, c, t, s)), i, b, t, Lk.Bodies.patches(rest, more, 1n+u, ns, ms, t, s, r), x, w, g1, bodies.gives(rest, more, 1n+u, ns, ms, t, s, r, x, w, g2, o))

def code.gives(c: Lk.Code, d: Lk.Code, +r: A.Patches(), +x: U32, +w: A.Bs(), g: Code.give(c, x, w), o: A.Gives(r, x, w)) -> A.Gives(Lk.Code.patches(c, d, r), x, w):
  match c d:
    case Lk.Code{+bs, +ns, +t} Lk.Code{+cs, +ms, +s}:
      bodies.gives(bs, cs, 0n, ns, ms, t, s, r, x, w, g, o)

# FACT: the patches give the bytes of these functions
def homes.gives(hs: Homes(), +o: Lk.Linked, +l: Lk.Linked, +r: A.Patches(), +x: U32, +w: A.Bs(), g: Homes.give(hs, l, x, w), z: A.Gives(r, x, w)) -> A.Gives(Lk.Homes.patches(hs, o, l, r), x, w):
  match hs:
    case Nil{}:
      z
    case Con{+h, +rest}:
      (g1, g2) = g
      code.gives(Lk.Home.code(h, l), Lk.Home.code(h, o), Lk.Homes.patches(rest, o, l, r), x, w, g1, homes.gives(rest, o, l, r, x, w, g2, z))

# Functions only
# --------------

def Patch.is_fn(p: Lk.Patch) -> Bool:
  match p:
    case Lk.Patch.fn{_, _, _}:
      True{}
    case _:
      False{}

def Fns(qs: A.Patches()) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{p, rest}:
      K.P2({Patch.is_fn(p) == True{} : Bool}, Fns(rest))

def patch.fns(b: Bool, -i: U32, -c: Ob.Body, -t: Ob.Rows, -r: A.Patches(), f: Fns(r)) -> Fns(Lk.Body.patch(b, i, c, t, r)):
  match b:
    case True{}:
      f
    case False{}:
      ({==}, f)

def bodies.fns(bs: Bodies(), cs: Bodies(), +u: Nat, +ns: Lk.Numbers, +ms: Lk.Numbers, +t: Ob.Rows, +s: Ob.Rows, +r: A.Patches(), f: Fns(r)) -> Fns(Lk.Bodies.patches(bs, cs, u, ns, ms, t, s, r)):
  match bs cs:
    case Nil{} Nil{}:
      f
    case Nil{} Con{_, _}:
      f
    case Con{+b, +rest} Nil{}:
      ({==}, bodies.fns(rest, Nil{}, 1n+u, ns, ms, t, s, r, f))
    case Con{+b, +rest} Con{+c, +more}:
      +i = Lk.Numbers.at(ns, u)
      patch.fns(Lk.Same.if(U32.is_eq(i, Lk.Numbers.at(ms, u)), y => Lk.Body.same(b, c, t, s)), i, b, t, Lk.Bodies.patches(rest, more, 1n+u, ns, ms, t, s, r), bodies.fns(rest, more, 1n+u, ns, ms, t, s, r, f))

def code.fns(c: Lk.Code, d: Lk.Code, +r: A.Patches(), f: Fns(r)) -> Fns(Lk.Code.patches(c, d, r)):
  match c d:
    case Lk.Code{+bs, +ns, +t} Lk.Code{+cs, +ms, +s}:
      bodies.fns(bs, cs, 0n, ns, ms, t, s, r, f)

# FACT: the homes send functions only
def homes.fns(hs: Homes(), +o: Lk.Linked, +l: Lk.Linked, +r: A.Patches(), f: Fns(r)) -> Fns(Lk.Homes.patches(hs, o, l, r)):
  match hs:
    case Nil{}:
      f
    case Con{+h, +rest}:
      code.fns(Lk.Home.code(h, l), Lk.Home.code(h, o), Lk.Homes.patches(rest, o, l, r), homes.fns(rest, o, l, r, f))

def fn.only(p: Lk.Patch, -q: Lk.Part, -n: Lk.Naming, f: {Patch.is_fn(p) == True{} : Bool}) -> A.Patch.only(p, q, n):
  match p:
    case Lk.Patch.count{_, _}:
      Unit{}
    case Lk.Patch.start{_, _, _}:
      Unit{}
    case Lk.Patch.table{_, _, _}:
      Unit{}
    case Lk.Patch.code{_, _}:
      Unit{}
    case Lk.Patch.names{_, _}:
      Unit{}
    case Lk.Patch.part{+p0, +m}:
      K.ff(A.Patch.only(Lk.Patch.part{p0, m}, q, n), f)
    case Lk.Patch.fn{_, _, _}:
      Unit{}

def fn.low(p: Lk.Patch, f: {Patch.is_fn(p) == True{} : Bool}) -> {A.Patch.is_low(p) == True{} : Bool}:
  match p:
    case Lk.Patch.count{_, _}:
      f
    case Lk.Patch.start{_, _, _}:
      f
    case Lk.Patch.table{_, _, _}:
      f
    case Lk.Patch.code{_, _}:
      f
    case Lk.Patch.names{_, _}:
      f
    case Lk.Patch.part{_, _}:
      {==}
    case Lk.Patch.fn{_, _, _}:
      {==}

# FACT: a function is no part, and no head
def fns.only(qs: A.Patches(), +q: Lk.Part, +n: Lk.Naming, f: Fns(qs)) -> A.Only(qs, q, n):
  match qs:
    case Nil{}:
      Unit{}
    case Con{+p, +rest}:
      (a, b) = f
      (fn.only(p, q, n, a), fns.only(rest, q, n, b))

def fns.low(qs: A.Patches(), f: Fns(qs)) -> A.Low(qs):
  match qs:
    case Nil{}:
      Unit{}
    case Con{+p, +rest}:
      (a, b) = f
      (fn.low(p, a), fns.low(rest, b))
