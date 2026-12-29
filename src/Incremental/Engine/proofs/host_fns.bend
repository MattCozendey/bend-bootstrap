# The host: the functions that a step sends
# =========================================
#
# A step sends the functions of some homes, but for those that were at the same number with
# the same bytes. So each function of such a home is among the patches, or it was there
# (homes.sent), and the patches say nothing but the bytes of these functions (homes.gives).

import Base
import ../../../Targets/Wasm/shared/bytes.bend as By
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Emit/impl.bend as Em
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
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

def same.u32(+a: U32, +b: U32, +ps2: List<&2, Ob.Part>, +qs2: List<&2, Ob.Part>, +t: Ob.Rows, +u: Ob.Rows, f: @+x: U32 -> A.Bs(),
  +h: {Lk.Same.if(U32.is_eq(a, b), z => Lk.Parts.same(ps2, qs2, t, u)) == True{} : Bool},
  rec: @+r0: A.Bs() -> {Lk.Parts.same(ps2, qs2, t, u) == True{} : Bool} -> {Ob.Parts.bytes(ps2, t, r0) == Ob.Parts.bytes(qs2, u, r0) : A.Bs()}) -> {Ob.Parts.bytes(ps2, t, f(a)) == Ob.Parts.bytes(qs2, u, f(b)) : A.Bs()}:
  %u32.is(a, b, same.l(U32.is_eq(a, b), z => Lk.Parts.same(ps2, qs2, t, u), h)) : {Ob.Parts.bytes(ps2, t, f(a)) == Ob.Parts.bytes(qs2, u, f(_)) : A.Bs()}
  rec(f(a), same.r(U32.is_eq(a, b), z => Lk.Parts.same(ps2, qs2, t, u), h))

def same.pair(+a0: U32, +a1: U32, +b0: U32, +b1: U32, +ps2: List<&2, Ob.Part>, +qs2: List<&2, Ob.Part>, +t: Ob.Rows, +u: Ob.Rows, f: U32 -> U32 -> A.Bs(),
  +h: {Lk.Same.if(Bool.and(U32.is_eq(a0, b0), U32.is_eq(a1, b1)), z => Lk.Parts.same(ps2, qs2, t, u)) == True{} : Bool},
  rec: @+r0: A.Bs() -> {Lk.Parts.same(ps2, qs2, t, u) == True{} : Bool} -> {Ob.Parts.bytes(ps2, t, r0) == Ob.Parts.bytes(qs2, u, r0) : A.Bs()}) -> {Ob.Parts.bytes(ps2, t, f(a0, a1)) == Ob.Parts.bytes(qs2, u, f(b0, b1)) : A.Bs()}:
  +he = same.l(Bool.and(U32.is_eq(a0, b0), U32.is_eq(a1, b1)), z => Lk.Parts.same(ps2, qs2, t, u), h)
  %u32.is(a0, b0, K.and.l(U32.is_eq(a0, b0), U32.is_eq(a1, b1), he)) : {Ob.Parts.bytes(ps2, t, f(a0, a1)) == Ob.Parts.bytes(qs2, u, f(_, b1)) : A.Bs()}
  %u32.is(a1, b1, K.and.r(U32.is_eq(a0, b0), U32.is_eq(a1, b1), he)) : {Ob.Parts.bytes(ps2, t, f(a0, a1)) == Ob.Parts.bytes(qs2, u, f(a0, _)) : A.Bs()}
  rec(f(a0, a1), same.r(Bool.and(U32.is_eq(a0, b0), U32.is_eq(a1, b1)), z => Lk.Parts.same(ps2, qs2, t, u), h))

def same.half(+a0: U32, +a1: U32, +a2: U32, +a3: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +r: A.Bs(),
  h: {Lk.Half.is_eq(a0, a1, a2, a3, b0, b1, b2, b3) == True{} : Bool}) -> {Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r)))) == Ob.Four(b3, Ob.Four(b2, Ob.Four(b1, Ob.Four(b0, r)))) : A.Bs()}:
  +h0 = h
  +hab = K.and.l(Bool.and(U32.is_eq(a0, b0), U32.is_eq(a1, b1)), Bool.and(U32.is_eq(a2, b2), U32.is_eq(a3, b3)), h0)
  +hcd = K.and.r(Bool.and(U32.is_eq(a0, b0), U32.is_eq(a1, b1)), Bool.and(U32.is_eq(a2, b2), U32.is_eq(a3, b3)), h0)
  %u32.is(a0, b0, K.and.l(U32.is_eq(a0, b0), U32.is_eq(a1, b1), hab)) : {Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r)))) == Ob.Four(b3, Ob.Four(b2, Ob.Four(b1, Ob.Four(_, r)))) : A.Bs()}
  %u32.is(a1, b1, K.and.r(U32.is_eq(a0, b0), U32.is_eq(a1, b1), hab)) : {Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r)))) == Ob.Four(b3, Ob.Four(b2, Ob.Four(_, Ob.Four(a0, r)))) : A.Bs()}
  %u32.is(a2, b2, K.and.l(U32.is_eq(a2, b2), U32.is_eq(a3, b3), hcd)) : {Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r)))) == Ob.Four(b3, Ob.Four(_, Ob.Four(a1, Ob.Four(a0, r)))) : A.Bs()}
  %u32.is(a3, b3, K.and.r(U32.is_eq(a2, b2), U32.is_eq(a3, b3), hcd)) : {Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r)))) == Ob.Four(_, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r)))) : A.Bs()}
  {==}

def part.no(-p: Ob.Part, -q: Ob.Part, -ps2: List<&2, Ob.Part>, -qs2: List<&2, Ob.Part>, -t: Ob.Rows, -u: Ob.Rows, -r: A.Bs(),
  h: {Lk.Parts.same(Con{p, ps2}, Con{q, qs2}, t, u) == True{} : Bool},
  e: {Lk.Parts.same(Con{p, ps2}, Con{q, qs2}, t, u) == False{} : Bool}) -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{q, qs2}, u, r) : A.Bs()}:
  K.ff({Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{q, qs2}, u, r) : A.Bs()}, Equal.trans(Bool, False{}, Lk.Parts.same(Con{p, ps2}, Con{q, qs2}, t, u), True{}, Equal.sym(Bool, Lk.Parts.same(Con{p, ps2}, Con{q, qs2}, t, u), False{}, e), h))

def part.nil(p: Ob.Part, -ps2: List<&2, Ob.Part>, -t: Ob.Rows, -u: Ob.Rows, -r: A.Bs(),
  h: {Lk.Parts.same(Con{p, ps2}, Nil{}, t, u) == True{} : Bool}) -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == r : A.Bs()}:
  match p:
    case Ob.Part.four{a0}: K.ff({Ob.Parts.bytes(Con{Ob.Part.four{a0}, ps2}, t, r) == r : A.Bs()}, h)
    case Ob.Part.eight{a0, a1, a2, a3, a4, a5, a6, a7}: K.ff({Ob.Parts.bytes(Con{Ob.Part.eight{a0, a1, a2, a3, a4, a5, a6, a7}, ps2}, t, r) == r : A.Bs()}, h)
    case Ob.Part.half{a0, a1, a2, a3}: K.ff({Ob.Parts.bytes(Con{Ob.Part.half{a0, a1, a2, a3}, ps2}, t, r) == r : A.Bs()}, h)
    case Ob.Part.pair{a0, a1}: K.ff({Ob.Parts.bytes(Con{Ob.Part.pair{a0, a1}, ps2}, t, r) == r : A.Bs()}, h)
    case Ob.Part.byte{a0}: K.ff({Ob.Parts.bytes(Con{Ob.Part.byte{a0}, ps2}, t, r) == r : A.Bs()}, h)
    case Ob.Part.two{a0}: K.ff({Ob.Parts.bytes(Con{Ob.Part.two{a0}, ps2}, t, r) == r : A.Bs()}, h)
    case Ob.Part.three{a0}: K.ff({Ob.Parts.bytes(Con{Ob.Part.three{a0}, ps2}, t, r) == r : A.Bs()}, h)
    case Ob.Part.fn{a0, a1, a2}: K.ff({Ob.Parts.bytes(Con{Ob.Part.fn{a0, a1, a2}, ps2}, t, r) == r : A.Bs()}, h)
    case Ob.Part.fn_low{a0, a1, a2}: K.ff({Ob.Parts.bytes(Con{Ob.Part.fn_low{a0, a1, a2}, ps2}, t, r) == r : A.Bs()}, h)
    case Ob.Part.kind{a0}: K.ff({Ob.Parts.bytes(Con{Ob.Part.kind{a0}, ps2}, t, r) == r : A.Bs()}, h)
    case Ob.Part.kind_low{a0}: K.ff({Ob.Parts.bytes(Con{Ob.Part.kind_low{a0}, ps2}, t, r) == r : A.Bs()}, h)
    case Ob.Part.ctor{a0, a1, a2}: K.ff({Ob.Parts.bytes(Con{Ob.Part.ctor{a0, a1, a2}, ps2}, t, r) == r : A.Bs()}, h)

def part.check(q: Ob.Part, -p: Ob.Part, -ps2: List<&2, Ob.Part>, -qs2: List<&2, Ob.Part>, -t: Ob.Rows, -u: Ob.Rows, -r: A.Bs(),
  +h: {Lk.Parts.same(Con{p, ps2}, Con{q, qs2}, t, u) == True{} : Bool},
  f_four: @+b0: U32 -> {Lk.Parts.same(Con{p, ps2}, Con{Ob.Part.four{b0}, qs2}, t, u) == True{} : Bool} -> ({Lk.Parts.same(Con{p, ps2}, Con{Ob.Part.four{b0}, qs2}, t, u) == False{} : Bool} -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.four{b0}, qs2}, u, r) : A.Bs()}) -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.four{b0}, qs2}, u, r) : A.Bs()},
  f_eight: @+b0: U32 -> @+b1: U32 -> @+b2: U32 -> @+b3: U32 -> @+b4: U32 -> @+b5: U32 -> @+b6: U32 -> @+b7: U32 -> {Lk.Parts.same(Con{p, ps2}, Con{Ob.Part.eight{b0, b1, b2, b3, b4, b5, b6, b7}, qs2}, t, u) == True{} : Bool} -> ({Lk.Parts.same(Con{p, ps2}, Con{Ob.Part.eight{b0, b1, b2, b3, b4, b5, b6, b7}, qs2}, t, u) == False{} : Bool} -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.eight{b0, b1, b2, b3, b4, b5, b6, b7}, qs2}, u, r) : A.Bs()}) -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.eight{b0, b1, b2, b3, b4, b5, b6, b7}, qs2}, u, r) : A.Bs()},
  f_half: @+b0: U32 -> @+b1: U32 -> @+b2: U32 -> @+b3: U32 -> {Lk.Parts.same(Con{p, ps2}, Con{Ob.Part.half{b0, b1, b2, b3}, qs2}, t, u) == True{} : Bool} -> ({Lk.Parts.same(Con{p, ps2}, Con{Ob.Part.half{b0, b1, b2, b3}, qs2}, t, u) == False{} : Bool} -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.half{b0, b1, b2, b3}, qs2}, u, r) : A.Bs()}) -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.half{b0, b1, b2, b3}, qs2}, u, r) : A.Bs()},
  f_pair: @+b0: U32 -> @+b1: U32 -> {Lk.Parts.same(Con{p, ps2}, Con{Ob.Part.pair{b0, b1}, qs2}, t, u) == True{} : Bool} -> ({Lk.Parts.same(Con{p, ps2}, Con{Ob.Part.pair{b0, b1}, qs2}, t, u) == False{} : Bool} -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.pair{b0, b1}, qs2}, u, r) : A.Bs()}) -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.pair{b0, b1}, qs2}, u, r) : A.Bs()},
  f_byte: @+b0: U32 -> {Lk.Parts.same(Con{p, ps2}, Con{Ob.Part.byte{b0}, qs2}, t, u) == True{} : Bool} -> ({Lk.Parts.same(Con{p, ps2}, Con{Ob.Part.byte{b0}, qs2}, t, u) == False{} : Bool} -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.byte{b0}, qs2}, u, r) : A.Bs()}) -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.byte{b0}, qs2}, u, r) : A.Bs()},
  f_two: @+b0: U32 -> {Lk.Parts.same(Con{p, ps2}, Con{Ob.Part.two{b0}, qs2}, t, u) == True{} : Bool} -> ({Lk.Parts.same(Con{p, ps2}, Con{Ob.Part.two{b0}, qs2}, t, u) == False{} : Bool} -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.two{b0}, qs2}, u, r) : A.Bs()}) -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.two{b0}, qs2}, u, r) : A.Bs()},
  f_three: @+b0: U32 -> {Lk.Parts.same(Con{p, ps2}, Con{Ob.Part.three{b0}, qs2}, t, u) == True{} : Bool} -> ({Lk.Parts.same(Con{p, ps2}, Con{Ob.Part.three{b0}, qs2}, t, u) == False{} : Bool} -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.three{b0}, qs2}, u, r) : A.Bs()}) -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.three{b0}, qs2}, u, r) : A.Bs()},
  f_fn: @+b0: Nt.Side -> @+b1: Ob.Place -> @+b2: Nat -> {Lk.Parts.same(Con{p, ps2}, Con{Ob.Part.fn{b0, b1, b2}, qs2}, t, u) == True{} : Bool} -> ({Lk.Parts.same(Con{p, ps2}, Con{Ob.Part.fn{b0, b1, b2}, qs2}, t, u) == False{} : Bool} -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn{b0, b1, b2}, qs2}, u, r) : A.Bs()}) -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn{b0, b1, b2}, qs2}, u, r) : A.Bs()},
  f_fn_low: @+b0: Nt.Side -> @+b1: Ob.Place -> @+b2: Nat -> {Lk.Parts.same(Con{p, ps2}, Con{Ob.Part.fn_low{b0, b1, b2}, qs2}, t, u) == True{} : Bool} -> ({Lk.Parts.same(Con{p, ps2}, Con{Ob.Part.fn_low{b0, b1, b2}, qs2}, t, u) == False{} : Bool} -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn_low{b0, b1, b2}, qs2}, u, r) : A.Bs()}) -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn_low{b0, b1, b2}, qs2}, u, r) : A.Bs()},
  f_kind: @+b0: Ob.Place -> {Lk.Parts.same(Con{p, ps2}, Con{Ob.Part.kind{b0}, qs2}, t, u) == True{} : Bool} -> ({Lk.Parts.same(Con{p, ps2}, Con{Ob.Part.kind{b0}, qs2}, t, u) == False{} : Bool} -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind{b0}, qs2}, u, r) : A.Bs()}) -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind{b0}, qs2}, u, r) : A.Bs()},
  f_kind_low: @+b0: Ob.Place -> {Lk.Parts.same(Con{p, ps2}, Con{Ob.Part.kind_low{b0}, qs2}, t, u) == True{} : Bool} -> ({Lk.Parts.same(Con{p, ps2}, Con{Ob.Part.kind_low{b0}, qs2}, t, u) == False{} : Bool} -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind_low{b0}, qs2}, u, r) : A.Bs()}) -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind_low{b0}, qs2}, u, r) : A.Bs()},
  f_ctor: @+b0: Ob.Place -> @+b1: U32 -> @+b2: U32 -> {Lk.Parts.same(Con{p, ps2}, Con{Ob.Part.ctor{b0, b1, b2}, qs2}, t, u) == True{} : Bool} -> ({Lk.Parts.same(Con{p, ps2}, Con{Ob.Part.ctor{b0, b1, b2}, qs2}, t, u) == False{} : Bool} -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.ctor{b0, b1, b2}, qs2}, u, r) : A.Bs()}) -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{Ob.Part.ctor{b0, b1, b2}, qs2}, u, r) : A.Bs()}) -> {Ob.Parts.bytes(Con{p, ps2}, t, r) == Ob.Parts.bytes(Con{q, qs2}, u, r) : A.Bs()}:
  match q:
    case Ob.Part.four{+b0}: f_four(b0, h, e => part.no(p, Ob.Part.four{b0}, ps2, qs2, t, u, r, h, e))
    case Ob.Part.eight{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7}: f_eight(b0, b1, b2, b3, b4, b5, b6, b7, h, e => part.no(p, Ob.Part.eight{b0, b1, b2, b3, b4, b5, b6, b7}, ps2, qs2, t, u, r, h, e))
    case Ob.Part.half{+b0, +b1, +b2, +b3}: f_half(b0, b1, b2, b3, h, e => part.no(p, Ob.Part.half{b0, b1, b2, b3}, ps2, qs2, t, u, r, h, e))
    case Ob.Part.pair{+b0, +b1}: f_pair(b0, b1, h, e => part.no(p, Ob.Part.pair{b0, b1}, ps2, qs2, t, u, r, h, e))
    case Ob.Part.byte{+b0}: f_byte(b0, h, e => part.no(p, Ob.Part.byte{b0}, ps2, qs2, t, u, r, h, e))
    case Ob.Part.two{+b0}: f_two(b0, h, e => part.no(p, Ob.Part.two{b0}, ps2, qs2, t, u, r, h, e))
    case Ob.Part.three{+b0}: f_three(b0, h, e => part.no(p, Ob.Part.three{b0}, ps2, qs2, t, u, r, h, e))
    case Ob.Part.fn{+b0, +b1, +b2}: f_fn(b0, b1, b2, h, e => part.no(p, Ob.Part.fn{b0, b1, b2}, ps2, qs2, t, u, r, h, e))
    case Ob.Part.fn_low{+b0, +b1, +b2}: f_fn_low(b0, b1, b2, h, e => part.no(p, Ob.Part.fn_low{b0, b1, b2}, ps2, qs2, t, u, r, h, e))
    case Ob.Part.kind{+b0}: f_kind(b0, h, e => part.no(p, Ob.Part.kind{b0}, ps2, qs2, t, u, r, h, e))
    case Ob.Part.kind_low{+b0}: f_kind_low(b0, h, e => part.no(p, Ob.Part.kind_low{b0}, ps2, qs2, t, u, r, h, e))
    case Ob.Part.ctor{+b0, +b1, +b2}: f_ctor(b0, b1, b2, h, e => part.no(p, Ob.Part.ctor{b0, b1, b2}, ps2, qs2, t, u, r, h, e))

def parts.same(ps: List<&2, Ob.Part>, qs: List<&2, Ob.Part>, +t: Ob.Rows, +u: Ob.Rows, +r: A.Bs(), h: {Lk.Parts.same(ps, qs, t, u) == True{} : Bool}) -> {Ob.Parts.bytes(ps, t, r) == Ob.Parts.bytes(qs, u, r) : A.Bs()}:
  match ps qs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.ff({Ob.Parts.bytes(ps, t, r) == Ob.Parts.bytes(qs, u, r) : A.Bs()}, h)
    case Con{p, +ps2} Nil{}:
      part.nil(p, ps2, t, u, r, h)
    case Con{Ob.Part.four{+a0}, +ps2} Con{q, +qs2}:
      part.check(q, Ob.Part.four{a0}, ps2, qs2, t, u, r, h,
        +b0 => h0 => _ => same.u32(a0, b0, ps2, qs2, t, u, +x => Ob.Four(x, r), h0, +r0 => h1 => parts.same(ps2, qs2, t, u, r0, h1)),
        _ => _ => _ => _ => _ => _ => _ => _ => _ => no => no({==}), _ => _ => _ => _ => _ => no => no({==}), _ => _ => _ => no => no({==}),
        _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => _ => _ => no => no({==}),
        _ => _ => _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => _ => _ => no => no({==}))
    case Con{Ob.Part.eight{+a0, +a1, +a2, +a3, +a4, +a5, +a6, +a7}, +ps2} Con{q, +qs2}:
      part.check(q, Ob.Part.eight{a0, a1, a2, a3, a4, a5, a6, a7}, ps2, qs2, t, u, r, h,
        _ => _ => no => no({==}),
        +b0 => +b1 => +b2 => +b3 => +b4 => +b5 => +b6 => +b7 => h0 => _ => (
          +h1 = h0
          +he = same.l(Lk.Eight.is_eq(a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7), z => Lk.Parts.same(ps2, qs2, t, u), h1)
          %same.half(a0, a1, a2, a3, b0, b1, b2, b3, r, K.and.l(Lk.Half.is_eq(a0, a1, a2, a3, b0, b1, b2, b3), Lk.Half.is_eq(a4, a5, a6, a7, b4, b5, b6, b7), he)) : {Ob.Parts.bytes(ps2, t, Ob.Four(a7, Ob.Four(a6, Ob.Four(a5, Ob.Four(a4, Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r))))))))) == Ob.Parts.bytes(qs2, u, Ob.Four(b7, Ob.Four(b6, Ob.Four(b5, Ob.Four(b4, _))))) : A.Bs()}
          %same.half(a4, a5, a6, a7, b4, b5, b6, b7, Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r)))), K.and.r(Lk.Half.is_eq(a0, a1, a2, a3, b0, b1, b2, b3), Lk.Half.is_eq(a4, a5, a6, a7, b4, b5, b6, b7), he)) : {Ob.Parts.bytes(ps2, t, Ob.Four(a7, Ob.Four(a6, Ob.Four(a5, Ob.Four(a4, Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r))))))))) == Ob.Parts.bytes(qs2, u, _) : A.Bs()}
          parts.same(ps2, qs2, t, u, Ob.Four(a7, Ob.Four(a6, Ob.Four(a5, Ob.Four(a4, Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r)))))))), same.r(Lk.Eight.is_eq(a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7), z => Lk.Parts.same(ps2, qs2, t, u), h1))),
        _ => _ => _ => _ => _ => no => no({==}), _ => _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => no => no({==}),
        _ => _ => no => no({==}), _ => _ => _ => _ => no => no({==}), _ => _ => _ => _ => no => no({==}), _ => _ => no => no({==}),
        _ => _ => no => no({==}), _ => _ => _ => _ => no => no({==}))
    case Con{Ob.Part.half{+a0, +a1, +a2, +a3}, +ps2} Con{q, +qs2}:
      part.check(q, Ob.Part.half{a0, a1, a2, a3}, ps2, qs2, t, u, r, h,
        _ => _ => no => no({==}), _ => _ => _ => _ => _ => _ => _ => _ => _ => no => no({==}),
        +b0 => +b1 => +b2 => +b3 => h0 => _ => (
          +h1 = h0
          %same.half(a0, a1, a2, a3, b0, b1, b2, b3, r, same.l(Lk.Half.is_eq(a0, a1, a2, a3, b0, b1, b2, b3), z => Lk.Parts.same(ps2, qs2, t, u), h1)) : {Ob.Parts.bytes(ps2, t, Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r))))) == Ob.Parts.bytes(qs2, u, _) : A.Bs()}
          parts.same(ps2, qs2, t, u, Ob.Four(a3, Ob.Four(a2, Ob.Four(a1, Ob.Four(a0, r)))), same.r(Lk.Half.is_eq(a0, a1, a2, a3, b0, b1, b2, b3), z => Lk.Parts.same(ps2, qs2, t, u), h1))),
        _ => _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => no => no({==}),
        _ => _ => _ => _ => no => no({==}), _ => _ => _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => no => no({==}),
        _ => _ => _ => _ => no => no({==}))
    case Con{Ob.Part.pair{+a0, +a1}, +ps2} Con{q, +qs2}:
      part.check(q, Ob.Part.pair{a0, a1}, ps2, qs2, t, u, r, h,
        _ => _ => no => no({==}), _ => _ => _ => _ => _ => _ => _ => _ => _ => no => no({==}), _ => _ => _ => _ => _ => no => no({==}),
        +b0 => +b1 => h0 => _ => same.pair(a0, a1, b0, b1, ps2, qs2, t, u, x => y => Ob.Four(y, Ob.Four(x, r)), h0, +r0 => h1 => parts.same(ps2, qs2, t, u, r0, h1)),
        _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => _ => _ => no => no({==}),
        _ => _ => _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => _ => _ => no => no({==}))
    case Con{Ob.Part.byte{+a0}, +ps2} Con{q, +qs2}:
      part.check(q, Ob.Part.byte{a0}, ps2, qs2, t, u, r, h,
        _ => _ => no => no({==}), _ => _ => _ => _ => _ => _ => _ => _ => _ => no => no({==}), _ => _ => _ => _ => _ => no => no({==}), _ => _ => _ => no => no({==}),
        +b0 => h0 => _ => same.u32(a0, b0, ps2, qs2, t, u, +x => By.Put(x, r), h0, +r0 => h1 => parts.same(ps2, qs2, t, u, r0, h1)),
        _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => _ => _ => no => no({==}), _ => _ => _ => _ => no => no({==}),
        _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => _ => _ => no => no({==}))
    case Con{Ob.Part.two{+a0}, +ps2} Con{q, +qs2}:
      part.check(q, Ob.Part.two{a0}, ps2, qs2, t, u, r, h,
        _ => _ => no => no({==}), _ => _ => _ => _ => _ => _ => _ => _ => _ => no => no({==}), _ => _ => _ => _ => _ => no => no({==}),
        _ => _ => _ => no => no({==}), _ => _ => no => no({==}),
        +b0 => h0 => _ => same.u32(a0, b0, ps2, qs2, t, u, +x => By.Put(x, By.Put(U32.shrn(x, 8n), r)), h0, +r0 => h1 => parts.same(ps2, qs2, t, u, r0, h1)),
        _ => _ => no => no({==}), _ => _ => _ => _ => no => no({==}), _ => _ => _ => _ => no => no({==}), _ => _ => no => no({==}),
        _ => _ => no => no({==}), _ => _ => _ => _ => no => no({==}))
    case Con{Ob.Part.three{+a0}, +ps2} Con{q, +qs2}:
      part.check(q, Ob.Part.three{a0}, ps2, qs2, t, u, r, h,
        _ => _ => no => no({==}), _ => _ => _ => _ => _ => _ => _ => _ => _ => no => no({==}), _ => _ => _ => _ => _ => no => no({==}),
        _ => _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => no => no({==}),
        +b0 => h0 => _ => same.u32(a0, b0, ps2, qs2, t, u, +x => By.Put(x, By.Put(U32.shrn(x, 8n), By.Put(U32.shrn(x, 16n), r))), h0, +r0 => h1 => parts.same(ps2, qs2, t, u, r0, h1)),
        _ => _ => _ => _ => no => no({==}), _ => _ => _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => no => no({==}),
        _ => _ => _ => _ => no => no({==}))
    case Con{Ob.Part.fn{+a0, +a1, +a2}, +ps2} Con{q, +qs2}:
      part.check(q, Ob.Part.fn{a0, a1, a2}, ps2, qs2, t, u, r, h,
        _ => _ => no => no({==}), _ => _ => _ => _ => _ => _ => _ => _ => _ => no => no({==}), _ => _ => _ => _ => _ => no => no({==}),
        _ => _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => no => no({==}),
        +b0 => +b1 => +b2 => h0 => _ => same.u32(Ob.Rows.fn(a0, a1, a2, t), Ob.Rows.fn(b0, b1, b2, u), ps2, qs2, t, u, +x => Ob.Leb4(x, r), h0, +r0 => h1 => parts.same(ps2, qs2, t, u, r0, h1)),
        _ => _ => _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => _ => _ => no => no({==}))
    case Con{Ob.Part.fn_low{+a0, +a1, +a2}, +ps2} Con{q, +qs2}:
      part.check(q, Ob.Part.fn_low{a0, a1, a2}, ps2, qs2, t, u, r, h,
        _ => _ => no => no({==}), _ => _ => _ => _ => _ => _ => _ => _ => _ => no => no({==}), _ => _ => _ => _ => _ => no => no({==}),
        _ => _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => _ => _ => no => no({==}),
        +b0 => +b1 => +b2 => h0 => _ => same.u32(Ob.Rows.fn(a0, a1, a2, t), Ob.Rows.fn(b0, b1, b2, u), ps2, qs2, t, u, +x => Ob.Low4(x, r), h0, +r0 => h1 => parts.same(ps2, qs2, t, u, r0, h1)),
        _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => _ => _ => no => no({==}))
    case Con{Ob.Part.kind{+a0}, +ps2} Con{q, +qs2}:
      part.check(q, Ob.Part.kind{a0}, ps2, qs2, t, u, r, h,
        _ => _ => no => no({==}), _ => _ => _ => _ => _ => _ => _ => _ => _ => no => no({==}), _ => _ => _ => _ => _ => no => no({==}),
        _ => _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => _ => _ => no => no({==}),
        _ => _ => _ => _ => no => no({==}),
        +b0 => h0 => _ => same.u32(Ob.Rows.kind(a0, t), Ob.Rows.kind(b0, u), ps2, qs2, t, u, +x => Ob.Leb4(x, r), h0, +r0 => h1 => parts.same(ps2, qs2, t, u, r0, h1)),
        _ => _ => no => no({==}), _ => _ => _ => _ => no => no({==}))
    case Con{Ob.Part.kind_low{+a0}, +ps2} Con{q, +qs2}:
      part.check(q, Ob.Part.kind_low{a0}, ps2, qs2, t, u, r, h,
        _ => _ => no => no({==}), _ => _ => _ => _ => _ => _ => _ => _ => _ => no => no({==}), _ => _ => _ => _ => _ => no => no({==}),
        _ => _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => _ => _ => no => no({==}),
        _ => _ => _ => _ => no => no({==}), _ => _ => no => no({==}),
        +b0 => h0 => _ => same.u32(Ob.Rows.kind(a0, t), Ob.Rows.kind(b0, u), ps2, qs2, t, u, +x => Ob.Low4(x, r), h0, +r0 => h1 => parts.same(ps2, qs2, t, u, r0, h1)),
        _ => _ => _ => _ => no => no({==}))
    case Con{Ob.Part.ctor{+a0, +a1, +a2}, +ps2} Con{q, +qs2}:
      part.check(q, Ob.Part.ctor{a0, a1, a2}, ps2, qs2, t, u, r, h,
        _ => _ => no => no({==}), _ => _ => _ => _ => _ => _ => _ => _ => _ => no => no({==}), _ => _ => _ => _ => _ => no => no({==}),
        _ => _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => _ => _ => no => no({==}),
        _ => _ => _ => _ => no => no({==}), _ => _ => no => no({==}), _ => _ => no => no({==}),
        +b0 => +b1 => +b2 => h0 => _ => (
          +h1 = h0
          +x = U32.is_eq(Ob.Rows.kind(a0, t), Ob.Rows.kind(b0, u))
          +y = U32.is_eq(a1, b1)
          +z = U32.is_eq(a2, b2)
          +e = {same.l(Bool.and(x, Bool.and(y, z)), v => Lk.Parts.same(ps2, qs2, t, u), h1) : {Bool.and(x, Bool.and(y, z)) == True{} : Bool}}
          +f = {K.and.r(x, Bool.and(y, z), e) : {Bool.and(y, z) == True{} : Bool}}
          %u32.is(Ob.Rows.kind(a0, t), Ob.Rows.kind(b0, u), K.and.l(x, Bool.and(y, z), e)) : {Ob.Parts.bytes(ps2, t, Ob.Ctor.bytes(Em.Hi(Ob.Rows.kind(a0, t), a1), a2, r)) == Ob.Parts.bytes(qs2, u, Ob.Ctor.bytes(Em.Hi(_, b1), b2, r)) : A.Bs()}
          %u32.is(a1, b1, K.and.l(y, z, f)) : {Ob.Parts.bytes(ps2, t, Ob.Ctor.bytes(Em.Hi(Ob.Rows.kind(a0, t), a1), a2, r)) == Ob.Parts.bytes(qs2, u, Ob.Ctor.bytes(Em.Hi(Ob.Rows.kind(a0, t), _), b2, r)) : A.Bs()}
          %u32.is(a2, b2, K.and.r(y, z, f)) : {Ob.Parts.bytes(ps2, t, Ob.Ctor.bytes(Em.Hi(Ob.Rows.kind(a0, t), a1), a2, r)) == Ob.Parts.bytes(qs2, u, Ob.Ctor.bytes(Em.Hi(Ob.Rows.kind(a0, t), a1), _, r)) : A.Bs()}
          parts.same(ps2, qs2, t, u, Ob.Ctor.bytes(Em.Hi(Ob.Rows.kind(a0, t), a1), a2, r), same.r(Bool.and(x, Bool.and(y, z)), v => Lk.Parts.same(ps2, qs2, t, u), h1))))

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
