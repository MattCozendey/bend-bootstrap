# Link: a write of a byte
# =======================
#
# put: Ins.put does what Native says, when the code after it does (ih).

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/memw.bend as Mw
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/grow.bend as Gw
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./compare.bend as Cm
import ./place.bend as Pc
import ./state.bend as Sa
import ./sim_op.bend as Op
import ./sim_read.bend as Sr
import ./sim_load.bend as Sl
import ./sim_part.bend as Pa
import ./does.bend as Do
import ./moves.bend as Mo
import ./live.bend as Li
import ./ends.bend as En
import ./writes.bend as Wr

# The byte that Native puts
# -------------------------

def len.snoc(bs: Re.Bs(), -b: Word(8n)) -> {List.length(&2, Word(8n), List.append(&2, Word(8n), bs, [b])) == 1n+List.length(&2, Word(8n), bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, Word(8n), List.append(&2, Word(8n), rest, [b])), 1n+List.length(&2, Word(8n), rest), len.snoc(rest, b))

def raw.next(c: Bool, +bs: Re.Bs(), +k: Nat, +b: Word(8n), +w: Nt.Wd, -n: Nu.Nums, +v: Word(64n), +ec: {Nat.is_eq(List.length(&2, Word(8n), bs), 1n+k) == c : Bool}, +l: {Nat.is_lt(1n+k, 8n) == True{} : Bool}, h: Re.Bytes(bs, 0n, v), e: {Nt.Raw.put.if(c, bs, b) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))):
  match c:
    case True{}:
      +x = Mw.nth.put(1n+k, 8n, v, b)
      +el = {K.eq.nat(List.length(&2, Word(8n), bs), 1n+k, ec) : {List.length(&2, Word(8n), bs) == 1n+k : Nat}}
      %K.some.inj(Nt.Wd, Nt.Wd.raw{List.append(&2, Word(8n), bs, [b])}, w, e) : Re.Is(n, _, H.hi(x), H.lo(x))
      ((%Equal.sym(Nat, List.length(&2, Word(8n), List.append(&2, Word(8n), bs, [b])), 1n+List.length(&2, Word(8n), bs), len.snoc(bs, b)) : {Nat.is_le(_, 8n) == True{} : Bool};
          %Equal.sym(Nat, List.length(&2, Word(8n), bs), 1n+k, el) : {Nat.is_le(1n+_, 8n) == True{} : Bool}; K.lt.le(1n+k, 8n, l)
          : {Nat.is_le(List.length(&2, Word(8n), List.append(&2, Word(8n), bs, [b])), 8n) == True{} : Bool}),
        (%Equal.sym(Word(64n), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : Re.Bytes(List.append(&2, Word(8n), bs, [b]), 0n, _);
         Wr.bytes.snoc(bs, 0n, 1n+k, v, b, Equal.trans(Nat, Nat.add(List.length(&2, Word(8n), bs), 0n), List.length(&2, Word(8n), bs), 1n+k, K.add.zero(List.length(&2, Word(8n), bs)), el), l, h)
         : Re.Bytes(List.append(&2, Word(8n), bs, [b]), 0n, H.W64(H.hi(x), H.lo(x)))))
    case False{}:
      K.none.some(Nt.Wd, Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))), w, e)

# the word g with the byte b in the place i
def raw.new(i: Nat, g: Nt.Wd, +b: Word(8n), +w: Nt.Wd, -n: Nu.Nums, +v: Word(64n), +l: {Nat.is_lt(i, 8n) == True{} : Bool}, h: Re.Is(n, g, H.hi(v), H.lo(v)), e: {Nt.Raw.put(i, g, b) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Re.Is(n, w, H.hi(Mw.nth.put(i, 8n, v, b)), H.lo(Mw.nth.put(i, 8n, v, b))):
  match i g:
    case 0n Nt.Wd.ptr{_, _, _, _}:
      +x = Mw.nth.put(0n, 8n, v, b)
      %K.some.inj(Nt.Wd, Nt.Wd.raw{[b]}, w, e) : Re.Is(n, _, H.hi(x), H.lo(x))
      ({==}, ((%Equal.sym(Word(64n), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : {Mw.nth(0n, 8n, _) == b : Word(8n)}; Mw.nth.same(0n, 8n, v, b, l) : {Mw.nth(0n, 8n, H.W64(H.hi(x), H.lo(x))) == b : Word(8n)}), Unit{}))
    case 0n Nt.Wd.ctor{_}:
      +x = Mw.nth.put(0n, 8n, v, b)
      %K.some.inj(Nt.Wd, Nt.Wd.raw{[b]}, w, e) : Re.Is(n, _, H.hi(x), H.lo(x))
      ({==}, ((%Equal.sym(Word(64n), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : {Mw.nth(0n, 8n, _) == b : Word(8n)}; Mw.nth.same(0n, 8n, v, b, l) : {Mw.nth(0n, 8n, H.W64(H.hi(x), H.lo(x))) == b : Word(8n)}), Unit{}))
    case 0n Nt.Wd.odd{_}:
      +x = Mw.nth.put(0n, 8n, v, b)
      %K.some.inj(Nt.Wd, Nt.Wd.raw{[b]}, w, e) : Re.Is(n, _, H.hi(x), H.lo(x))
      ({==}, ((%Equal.sym(Word(64n), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : {Mw.nth(0n, 8n, _) == b : Word(8n)}; Mw.nth.same(0n, 8n, v, b, l) : {Mw.nth(0n, 8n, H.W64(H.hi(x), H.lo(x))) == b : Word(8n)}), Unit{}))
    case 0n Nt.Wd.lab{_}:
      +x = Mw.nth.put(0n, 8n, v, b)
      %K.some.inj(Nt.Wd, Nt.Wd.raw{[b]}, w, e) : Re.Is(n, _, H.hi(x), H.lo(x))
      ({==}, ((%Equal.sym(Word(64n), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : {Mw.nth(0n, 8n, _) == b : Word(8n)}; Mw.nth.same(0n, 8n, v, b, l) : {Mw.nth(0n, 8n, H.W64(H.hi(x), H.lo(x))) == b : Word(8n)}), Unit{}))
    case 0n Nt.Wd.rfl{}:
      +x = Mw.nth.put(0n, 8n, v, b)
      %K.some.inj(Nt.Wd, Nt.Wd.raw{[b]}, w, e) : Re.Is(n, _, H.hi(x), H.lo(x))
      ({==}, ((%Equal.sym(Word(64n), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : {Mw.nth(0n, 8n, _) == b : Word(8n)}; Mw.nth.same(0n, 8n, v, b, l) : {Mw.nth(0n, 8n, H.W64(H.hi(x), H.lo(x))) == b : Word(8n)}), Unit{}))
    case 0n Nt.Wd.opq{}:
      +x = Mw.nth.put(0n, 8n, v, b)
      %K.some.inj(Nt.Wd, Nt.Wd.raw{[b]}, w, e) : Re.Is(n, _, H.hi(x), H.lo(x))
      ({==}, ((%Equal.sym(Word(64n), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : {Mw.nth(0n, 8n, _) == b : Word(8n)}; Mw.nth.same(0n, 8n, v, b, l) : {Mw.nth(0n, 8n, H.W64(H.hi(x), H.lo(x))) == b : Word(8n)}), Unit{}))
    case 0n Nt.Wd.nil{}:
      +x = Mw.nth.put(0n, 8n, v, b)
      %K.some.inj(Nt.Wd, Nt.Wd.raw{[b]}, w, e) : Re.Is(n, _, H.hi(x), H.lo(x))
      ({==}, ((%Equal.sym(Word(64n), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : {Mw.nth(0n, 8n, _) == b : Word(8n)}; Mw.nth.same(0n, 8n, v, b, l) : {Mw.nth(0n, 8n, H.W64(H.hi(x), H.lo(x))) == b : Word(8n)}), Unit{}))
    case 0n Nt.Wd.nat{_}:
      +x = Mw.nth.put(0n, 8n, v, b)
      %K.some.inj(Nt.Wd, Nt.Wd.raw{[b]}, w, e) : Re.Is(n, _, H.hi(x), H.lo(x))
      ({==}, ((%Equal.sym(Word(64n), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : {Mw.nth(0n, 8n, _) == b : Word(8n)}; Mw.nth.same(0n, 8n, v, b, l) : {Mw.nth(0n, 8n, H.W64(H.hi(x), H.lo(x))) == b : Word(8n)}), Unit{}))
    case 0n Nt.Wd.word{_, _}:
      +x = Mw.nth.put(0n, 8n, v, b)
      %K.some.inj(Nt.Wd, Nt.Wd.raw{[b]}, w, e) : Re.Is(n, _, H.hi(x), H.lo(x))
      ({==}, ((%Equal.sym(Word(64n), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : {Mw.nth(0n, 8n, _) == b : Word(8n)}; Mw.nth.same(0n, 8n, v, b, l) : {Mw.nth(0n, 8n, H.W64(H.hi(x), H.lo(x))) == b : Word(8n)}), Unit{}))
    case 0n Nt.Wd.u32{_}:
      +x = Mw.nth.put(0n, 8n, v, b)
      %K.some.inj(Nt.Wd, Nt.Wd.raw{[b]}, w, e) : Re.Is(n, _, H.hi(x), H.lo(x))
      ({==}, ((%Equal.sym(Word(64n), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : {Mw.nth(0n, 8n, _) == b : Word(8n)}; Mw.nth.same(0n, 8n, v, b, l) : {Mw.nth(0n, 8n, H.W64(H.hi(x), H.lo(x))) == b : Word(8n)}), Unit{}))
    case 0n Nt.Wd.fun{_}:
      +x = Mw.nth.put(0n, 8n, v, b)
      %K.some.inj(Nt.Wd, Nt.Wd.raw{[b]}, w, e) : Re.Is(n, _, H.hi(x), H.lo(x))
      ({==}, ((%Equal.sym(Word(64n), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : {Mw.nth(0n, 8n, _) == b : Word(8n)}; Mw.nth.same(0n, 8n, v, b, l) : {Mw.nth(0n, 8n, H.W64(H.hi(x), H.lo(x))) == b : Word(8n)}), Unit{}))
    case 0n Nt.Wd.exp{_}:
      +x = Mw.nth.put(0n, 8n, v, b)
      %K.some.inj(Nt.Wd, Nt.Wd.raw{[b]}, w, e) : Re.Is(n, _, H.hi(x), H.lo(x))
      ({==}, ((%Equal.sym(Word(64n), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : {Mw.nth(0n, 8n, _) == b : Word(8n)}; Mw.nth.same(0n, 8n, v, b, l) : {Mw.nth(0n, 8n, H.W64(H.hi(x), H.lo(x))) == b : Word(8n)}), Unit{}))
    case 0n Nt.Wd.none{}:
      +x = Mw.nth.put(0n, 8n, v, b)
      %K.some.inj(Nt.Wd, Nt.Wd.raw{[b]}, w, e) : Re.Is(n, _, H.hi(x), H.lo(x))
      ({==}, ((%Equal.sym(Word(64n), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : {Mw.nth(0n, 8n, _) == b : Word(8n)}; Mw.nth.same(0n, 8n, v, b, l) : {Mw.nth(0n, 8n, H.W64(H.hi(x), H.lo(x))) == b : Word(8n)}), Unit{}))
    case 0n Nt.Wd.hdr{_, _}:
      +x = Mw.nth.put(0n, 8n, v, b)
      %K.some.inj(Nt.Wd, Nt.Wd.raw{[b]}, w, e) : Re.Is(n, _, H.hi(x), H.lo(x))
      ({==}, ((%Equal.sym(Word(64n), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : {Mw.nth(0n, 8n, _) == b : Word(8n)}; Mw.nth.same(0n, 8n, v, b, l) : {Mw.nth(0n, 8n, H.W64(H.hi(x), H.lo(x))) == b : Word(8n)}), Unit{}))
    case 0n Nt.Wd.fwd{_}:
      +x = Mw.nth.put(0n, 8n, v, b)
      %K.some.inj(Nt.Wd, Nt.Wd.raw{[b]}, w, e) : Re.Is(n, _, H.hi(x), H.lo(x))
      ({==}, ((%Equal.sym(Word(64n), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : {Mw.nth(0n, 8n, _) == b : Word(8n)}; Mw.nth.same(0n, 8n, v, b, l) : {Mw.nth(0n, 8n, H.W64(H.hi(x), H.lo(x))) == b : Word(8n)}), Unit{}))
    case 0n Nt.Wd.adr{_}:
      +x = Mw.nth.put(0n, 8n, v, b)
      %K.some.inj(Nt.Wd, Nt.Wd.raw{[b]}, w, e) : Re.Is(n, _, H.hi(x), H.lo(x))
      ({==}, ((%Equal.sym(Word(64n), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : {Mw.nth(0n, 8n, _) == b : Word(8n)}; Mw.nth.same(0n, 8n, v, b, l) : {Mw.nth(0n, 8n, H.W64(H.hi(x), H.lo(x))) == b : Word(8n)}), Unit{}))
    case 0n Nt.Wd.num{_}:
      +x = Mw.nth.put(0n, 8n, v, b)
      %K.some.inj(Nt.Wd, Nt.Wd.raw{[b]}, w, e) : Re.Is(n, _, H.hi(x), H.lo(x))
      ({==}, ((%Equal.sym(Word(64n), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : {Mw.nth(0n, 8n, _) == b : Word(8n)}; Mw.nth.same(0n, 8n, v, b, l) : {Mw.nth(0n, 8n, H.W64(H.hi(x), H.lo(x))) == b : Word(8n)}), Unit{}))
    case 0n Nt.Wd.slot{_, _}:
      +x = Mw.nth.put(0n, 8n, v, b)
      %K.some.inj(Nt.Wd, Nt.Wd.raw{[b]}, w, e) : Re.Is(n, _, H.hi(x), H.lo(x))
      ({==}, ((%Equal.sym(Word(64n), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : {Mw.nth(0n, 8n, _) == b : Word(8n)}; Mw.nth.same(0n, 8n, v, b, l) : {Mw.nth(0n, 8n, H.W64(H.hi(x), H.lo(x))) == b : Word(8n)}), Unit{}))
    case 0n Nt.Wd.raw{_}:
      +x = Mw.nth.put(0n, 8n, v, b)
      %K.some.inj(Nt.Wd, Nt.Wd.raw{[b]}, w, e) : Re.Is(n, _, H.hi(x), H.lo(x))
      ({==}, ((%Equal.sym(Word(64n), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : {Mw.nth(0n, 8n, _) == b : Word(8n)}; Mw.nth.same(0n, 8n, v, b, l) : {Mw.nth(0n, 8n, H.W64(H.hi(x), H.lo(x))) == b : Word(8n)}), Unit{}))
    case 1n++k Nt.Wd.ptr{_, _, _, _}:
      K.none.some(Nt.Wd, Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))), w, e)
    case 1n++k Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))), w, e)
    case 1n++k Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))), w, e)
    case 1n++k Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))), w, e)
    case 1n++k Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))), w, e)
    case 1n++k Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))), w, e)
    case 1n++k Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))), w, e)
    case 1n++k Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))), w, e)
    case 1n++k Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))), w, e)
    case 1n++k Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))), w, e)
    case 1n++k Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))), w, e)
    case 1n++k Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))), w, e)
    case 1n++k Nt.Wd.none{}:
      K.none.some(Nt.Wd, Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))), w, e)
    case 1n++k Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))), w, e)
    case 1n++k Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))), w, e)
    case 1n++k Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))), w, e)
    case 1n++k Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))), w, e)
    case 1n++k Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))), w, e)
    case 1n++k Nt.Wd.raw{+bs}:
      (_, y) = h
      raw.next(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+k), bs, k, b, w, n, v, {==}, l, (%H.eta(v) : Re.Bytes(bs, 0n, _); y : Re.Bytes(bs, 0n, v)), e)
    case 1n++k Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))), w, e)
    case 0n Nt.Wd.flat{_, _}:
      +x = Mw.nth.put(0n, 8n, v, b)
      %K.some.inj(Nt.Wd, Nt.Wd.raw{[b]}, w, e) : Re.Is(n, _, H.hi(x), H.lo(x))
      ({==}, ((%Equal.sym(Word(64n), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : {Mw.nth(0n, 8n, _) == b : Word(8n)}; Mw.nth.same(0n, 8n, v, b, l) : {Mw.nth(0n, 8n, H.W64(H.hi(x), H.lo(x))) == b : Word(8n)}), Unit{}))
    case 1n++k Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))), w, e)
    case 0n Nt.Wd.arr{_, _, _, _}:
      +x = Mw.nth.put(0n, 8n, v, b)
      %K.some.inj(Nt.Wd, Nt.Wd.raw{[b]}, w, e) : Re.Is(n, _, H.hi(x), H.lo(x))
      ({==}, ((%Equal.sym(Word(64n), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : {Mw.nth(0n, 8n, _) == b : Word(8n)}; Mw.nth.same(0n, 8n, v, b, l) : {Mw.nth(0n, 8n, H.W64(H.hi(x), H.lo(x))) == b : Word(8n)}), Unit{}))

# The code
# --------

# the byte is on the stack, after its address
def put.byte(+b0: Bool, +b1: Bool, +b2: Bool, +y: U32, +j: Nat, +b: Word(8n), +w: Nt.Wd, +r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +c0: R.Cfg, +q0: Nat, +hi: U32, +lo: U32, +has: A.Has(pages, j), +ne: {Nat.is_eq(j, Nt.Flat.at()) == False{} : Bool}, hw: Re.Is(n, w, H.hi(Wr.New(b0, b1, b2, j, Ms.Two.b(mem), b)), H.lo(Wr.New(b0, b1, b2, j, Ms.Two.b(mem), b))), ey: @has: A.Has(pages, j) -> {y == U32.from_nat(A.Addr(b0, b1, b2, j)) : U32}, rb: Re.Is(n, Nt.Wd.word{8n, b}, hi, lo), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{y}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Con{Em.Instr.store8{}, ys}, n, z)), ih: @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, Nt.Wds.set(m, j, w), gs, pages, max) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) -> Do.Does(r, k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  (_, rb2) = rb
  (e1, e2) = rb2
  +mem2 = {Ms.Mem.byte.set(b0, b1, b2, j, mem, b) : Ms.Two}
  +few = Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
  +pre2 = {(%ey(has) : R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{3344, Ms.Byte(b)}, Con{Fg.El.u{_}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Con{Em.Instr.store8{}, ys}, n, z)); %e1 : R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{_, Ms.Byte(b)}, Con{Fg.El.u{y}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Con{Em.Instr.store8{}, ys}, n, z)); %e2 : R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{hi, _}, Con{Fg.El.u{y}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Con{Em.Instr.store8{}, ys}, n, z)); pre : R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{y}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Con{Em.Instr.store8{}, ys}, n, z))) : R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{3344, Ms.Byte(b)}, Con{Fg.El.u{U32.from_nat(A.Addr(b0, b1, b2, j))}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Con{Em.Instr.store8{}, ys}, n, z))}
  En.go(r, k, fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{3344, Ms.Byte(b)}, Con{Fg.El.u{U32.from_nat(A.Addr(b0, b1, b2, j))}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), En.Depth(bs), q0, Mo.Cost(Con{Em.Instr.store8{}, ys}, n, z), o, n, callers, cs, pre2, 
    En.go(r, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{3344, Ms.Byte(b)}, Con{Fg.El.u{U32.from_nat(A.Addr(b0, b1, b2, j))}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem2, oks)), En.Depth(bs), Mo.Cost(Con{Em.Instr.store8{}, ys}, n, z), Mo.Cost(ys, n, z), o, n, callers, cs, 
      Mo.store8(fx, S.Env{bs, 1n, callers, cs}, n, z, base, ls, t, h, l, o, gl, pages, mem, oks, b0, b1, b2, j, 3344, b, ys, Nil{}, few, has), 
      ih(mem2, h, l, Li.make(fx, n, hp, ws, ls, t, gl, mem2, Nt.Wds.set(m, j, w), gs, pages, max, Li.locs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.regs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), (%K.add.zero(j) : Sa.Mems(Nt.Wds.set(m, j, w), 0n, A.Mem.byte.set(b0, b1, b2, _, Ms.Two.b(mem), b), n); Wr.mems.byte(m, j, 0n, pages, Ms.Two.b(mem), w, b, b0, b1, b2, n, few, (%Equal.sym(Nat, Nat.add(j, 0n), j, K.add.zero(j)) : A.Has(pages, _); has : A.Has(pages, Nat.add(j, 0n))), Li.in.first(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.mems(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), (%Equal.sym(Nat, Nat.add(j, 0n), j, K.add.zero(j)) : Re.Is(n, w, H.hi(Wr.New(b0, b1, b2, _, Ms.Two.b(mem), b)), H.lo(Wr.New(b0, b1, b2, _, Ms.Two.b(mem), b))); hw : Re.Is(n, w, H.hi(Wr.New(b0, b1, b2, Nat.add(j, 0n), Ms.Two.b(mem), b)), H.lo(Wr.New(b0, b1, b2, Nat.add(j, 0n), Ms.Two.b(mem), b))))) : Sa.Mems(Nt.Wds.set(m, j, w), 0n, A.Mem.byte.set(b0, b1, b2, j, Ms.Two.b(mem), b), n)), Wr.within.set(m, j, w, pages, max, mem, A.Mem.byte.set(b0, b1, b2, j, Ms.Two.b(mem), b), n, has, ne, Li.in(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), K.p2.fst({Nat.is_le(pages, max) == True{} : Bool}, {max == Gw.Limit(Ex.Wasm.Fixed.pages(fx)) : Nat}, Li.most(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), Li.fixed(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.shape(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)))))

def store.is(c: Bool, +b0: Bool, +b1: Bool, +b2: Bool, +y: U32, +j: Nat, +b: Word(8n), +w: Nt.Wd, f: Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +c0: R.Cfg, +q0: Nat, +hi: U32, +lo: U32, +ec: {(Nt.Mem.has(j, pages) && Bool.not(Nat.is_eq(j, Nt.Flat.at()))) == c : Bool}, hw: Re.Is(n, w, H.hi(Wr.New(b0, b1, b2, j, Ms.Two.b(mem), b)), H.lo(Wr.New(b0, b1, b2, j, Ms.Two.b(mem), b))), ey: @has: A.Has(pages, j) -> {y == U32.from_nat(A.Addr(b0, b1, b2, j)) : U32}, rb: Re.Is(n, Nt.Wd.word{8n, b}, hi, lo), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{y}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Con{Em.Instr.store8{}, ys}, n, z)), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) -> Do.Does(Nt.Res.state(Nt.State.store.if(c, j, w, m, gs, pages, max, oks), f), k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  match c:
    case True{}:
      put.byte(b0, b1, b2, y, j, b, w, f(Nt.State{Nt.Wds.set(m, j, w), gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys, tl, md, lv, c0, q0, hi, lo, (%Sr.has.eq(j, pages) : {_ == True{} : Bool}; K.and.l(Nt.Mem.has(j, pages), Bool.not(Nat.is_eq(j, Nt.Flat.at())), ec) : A.Has(pages, j)), Wr.not.true(Nat.is_eq(j, Nt.Flat.at()), K.and.r(Nt.Mem.has(j, pages), Bool.not(Nat.is_eq(j, Nt.Flat.at())), ec)), hw, ey, rb, pre, ih(Nt.Wds.set(m, j, w)))
    case False{}:
      Unit{}

# a: the word with the new byte
def put.word(a: Maybe<&2, Nt.Wd>, +b0: Bool, +b1: Bool, +b2: Bool, +y: U32, +j: Nat, +b: Word(8n), f: Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +c0: R.Cfg, +q0: Nat, +hi: U32, +lo: U32, +ea: {Nt.Raw.put(Mw.place(b0, b1, b2), Nt.Mem.get(m, j), b) == a : Maybe<&2, Nt.Wd>}, +li: {Nat.is_lt(Mw.place(b0, b1, b2), 8n) == True{} : Bool},
  +hg: Re.Is(n, Nt.Mem.get(m, j), H.hi(Ms.Mem.word(j, mem)), H.lo(Ms.Mem.word(j, mem))), ey: @has: A.Has(pages, j) -> {y == U32.from_nat(A.Addr(b0, b1, b2, j)) : U32}, rb: Re.Is(n, Nt.Wd.word{8n, b}, hi, lo), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{y}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Con{Em.Instr.store8{}, ys}, n, z)), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) -> Do.Does(Nt.Res.state(Nt.State.put.of(a, Nt.State{m, gs, pages, max, oks}, j), f), k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  match a:
    case Some{+w}:
      store.is(Nt.Mem.has(j, pages) && Bool.not(Nat.is_eq(j, Nt.Flat.at())), b0, b1, b2, y, j, b, w, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys, tl, md, lv, c0, q0, hi, lo, {==}, raw.new(Mw.place(b0, b1, b2), Nt.Mem.get(m, j), b, w, n, Ms.Mem.word(j, mem), li, hg, ea), ey, rb, pre, ih)
    case None{}:
      Unit{}

# the word of the last expression must be a byte
def put.len(q: Nat, +b: Word(q), +b0: Bool, +b1: Bool, +b2: Bool, +y: U32, +j: Nat, f: Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +c0: R.Cfg, +q0: Nat, +hi: U32, +lo: U32, +li: {Nat.is_lt(Mw.place(b0, b1, b2), 8n) == True{} : Bool},
  +hg: Re.Is(n, Nt.Mem.get(m, j), H.hi(Ms.Mem.word(j, mem)), H.lo(Ms.Mem.word(j, mem))), ey: @has: A.Has(pages, j) -> {y == U32.from_nat(A.Addr(b0, b1, b2, j)) : U32}, rb: Re.Is(n, Nt.Wd.word{q, b}, hi, lo), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{y}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Con{Em.Instr.store8{}, ys}, n, z)), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) -> Do.Does(Nt.Res.byte(Some{Nt.Wd.word{q, b}}, b => Nt.Res.state(Nt.State.put(Nt.State{m, gs, pages, max, oks}, Nt.Place{j, Mw.place(b0, b1, b2)}, b), f)), k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  match q:
    case 0n:
      Unit{}
    case 1n:
      Unit{}
    case 2n:
      Unit{}
    case 3n:
      Unit{}
    case 4n:
      Unit{}
    case 5n:
      Unit{}
    case 6n:
      Unit{}
    case 7n:
      Unit{}
    case 8n:
      put.word(Nt.Raw.put(Mw.place(b0, b1, b2), Nt.Mem.get(m, j), b), b0, b1, b2, y, j, b, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys, tl, md, lv, c0, q0, hi, lo, {==}, li, hg, ey, rb, pre, ih)
    case 9n+_:
      Unit{}

def put.at(c: Nt.Wd, +b0: Bool, +b1: Bool, +b2: Bool, +y: U32, +j: Nat, f: Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +c0: R.Cfg, +q0: Nat, +hi: U32, +lo: U32, +li: {Nat.is_lt(Mw.place(b0, b1, b2), 8n) == True{} : Bool},
  +hg: Re.Is(n, Nt.Mem.get(m, j), H.hi(Ms.Mem.word(j, mem)), H.lo(Ms.Mem.word(j, mem))), ey: @has: A.Has(pages, j) -> {y == U32.from_nat(A.Addr(b0, b1, b2, j)) : U32}, rb: Re.Is(n, c, hi, lo), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{y}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Con{Em.Instr.store8{}, ys}, n, z)), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) -> Do.Does(Nt.Res.byte(Some{c}, b => Nt.Res.state(Nt.State.put(Nt.State{m, gs, pages, max, oks}, Nt.Place{j, Mw.place(b0, b1, b2)}, b), f)), k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  match c:
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{+q, +b}:
      put.len(q, b, b0, b1, b2, y, j, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys, tl, md, lv, c0, q0, hi, lo, li, hg, ey, rb, pre, ih)
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{_}:
      Unit{}
    case Nt.Wd.num{_}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}

def put.got(+c: Nt.Wd, +b0: Bool, +b1: Bool, +b2: Bool, +y: U32, +j: Nat, f: Nt.State -> Nt.Res, +e: Nt.Exp, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +c0: R.Cfg, +q0: Nat, +li: {Nat.is_lt(Mw.place(b0, b1, b2), 8n) == True{} : Bool}, +hg: Re.Is(n, Nt.Mem.get(m, j), H.hi(Ms.Mem.word(j, mem)), H.lo(Ms.Mem.word(j, mem))), ey: @has: A.Has(pages, j) -> {y == U32.from_nat(A.Addr(b0, b1, b2, j)) : U32}, pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{y}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}), n, z)), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys), q: Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{y}, Nil{}}, h, l, Con{Em.Instr.store8{}, ys}, Con{Fg.El.u{y}, Nil{}}, c)) -> Do.Does(Nt.Res.byte(Some{c}, b => Nt.Res.state(Nt.State.put(Nt.State{m, gs, pages, max, oks}, Nt.Place{j, Mw.place(b0, b1, b2)}, b), f)), k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  (+hi, q1) = q
  (+lo, q2) = q1
  (ri, q3) = q2
  (+h2, q4) = q3
  (+l2, to) = q4
  put.at(c, b0, b1, b2, y, j, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h2, l2, ws, m, gs, pages, max, oks, hp, ys, tl, md, lv, c0, q0, hi, lo, li, hg, ey, ri, R.trans(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{y}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{y}, Nil{}}}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}), n, z), Mo.Cost(Con{Em.Instr.store8{}, ys}, n, z), pre, to), ih)

# the address is on the stack: the code of the byte, and its write
def put.val(d: Maybe<&2, Nt.Wd>, -d0: Maybe<&2, Nt.Wd>, +ed: {d0 == d : Maybe<&2, Nt.Wd>}, +b0: Bool, +b1: Bool, +b2: Bool, +y: U32, +j: Nat, f: Nt.State -> Nt.Res, +e: Nt.Exp, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +c0: R.Cfg, +q0: Nat, +li: {Nat.is_lt(Mw.place(b0, b1, b2), 8n) == True{} : Bool}, +hg: Re.Is(n, Nt.Mem.get(m, j), H.hi(Ms.Mem.word(j, mem)), H.lo(Ms.Mem.word(j, mem))), ey: @has: A.Has(pages, j) -> {y == U32.from_nat(A.Addr(b0, b1, b2, j)) : U32}, ge: @+c: Nt.Wd -> @ec: {d0 == Some{c} : Maybe<&2, Nt.Wd>} -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{y}, Nil{}}, h2, l2, Con{Em.Instr.store8{}, ys}, Con{Fg.El.u{y}, Nil{}}, c), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{y}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}), n, z)), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) -> Do.Does(Nt.Res.byte(d, b => Nt.Res.state(Nt.State.put(Nt.State{m, gs, pages, max, oks}, Nt.Place{j, Mw.place(b0, b1, b2)}, b), f)), k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  match d:
    case Some{+c}:
      put.got(c, b0, b1, b2, y, j, f, e, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys, tl, md, lv, c0, q0, li, hg, ey, pre, ih, ge(c, ed, h, l))
    case None{}:
      Unit{}

# the byte i of the word j
def put.nth(i: Nat, +j: Nat, +a0: Nat, +c0: Nat, +d: Maybe<&2, Nt.Wd>, -d0: Maybe<&2, Nt.Wd>, +ed: {d0 == d : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +e: Nt.Exp, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +c1: R.Cfg, +q1: Nat, +fb: {N.fits(32n, a0) == True{} : Bool}, +fc: {N.fits(32n, c0) == True{} : Bool},
  +es: {Nat.add(c0, Q.times2(3n, a0)) == Nat.add(i, Q.times2(3n, j)) : Nat}, +li: {Nat.is_lt(i, 8n) == True{} : Bool}, +hg: Re.Is(n, Nt.Mem.get(m, j), H.hi(Ms.Mem.word(j, mem)), H.lo(Ms.Mem.word(j, mem))), ge: @+c: Nt.Wd -> @ec: {d0 == Some{c} : Maybe<&2, Nt.Wd>} -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{U32.add(Op.Al(a0), U32.from_nat(c0))}, Nil{}}, h2, l2, Con{Em.Instr.store8{}, ys}, Con{Fg.El.u{U32.add(Op.Al(a0), U32.from_nat(c0))}, Nil{}}, c), pre: R.Goes(fx, c1, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{U32.add(Op.Al(a0), U32.from_nat(c0))}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q1, Mo.Cost(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}), n, z)), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) -> Do.Does(Nt.Res.place(Some{Nt.Place{j, i}}, p => Nt.Res.byte(d, b => Nt.Res.state(Nt.State.put(Nt.State{m, gs, pages, max, oks}, p, b), f))), k, fx, c1, Nat.add(En.Depth(bs), q1), o, n, callers, cs):
  match i:
    case 0n:
      put.val(d, d0, ed, False{}, False{}, False{}, U32.add(Op.Al(a0), U32.from_nat(c0)), j, f, e, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys, tl, md, lv, c1, q1, {==}, hg, has => Sl.byte.low(False{}, False{}, False{}, j, a0, c0, fb, fc, Ms.has.byte(False{}, False{}, False{}, pages, j, Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), has), es), ge, pre, ih)
    case 1n:
      put.val(d, d0, ed, True{}, False{}, False{}, U32.add(Op.Al(a0), U32.from_nat(c0)), j, f, e, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys, tl, md, lv, c1, q1, {==}, hg, has => Sl.byte.low(True{}, False{}, False{}, j, a0, c0, fb, fc, Ms.has.byte(True{}, False{}, False{}, pages, j, Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), has), es), ge, pre, ih)
    case 2n:
      put.val(d, d0, ed, False{}, True{}, False{}, U32.add(Op.Al(a0), U32.from_nat(c0)), j, f, e, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys, tl, md, lv, c1, q1, {==}, hg, has => Sl.byte.low(False{}, True{}, False{}, j, a0, c0, fb, fc, Ms.has.byte(False{}, True{}, False{}, pages, j, Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), has), es), ge, pre, ih)
    case 3n:
      put.val(d, d0, ed, True{}, True{}, False{}, U32.add(Op.Al(a0), U32.from_nat(c0)), j, f, e, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys, tl, md, lv, c1, q1, {==}, hg, has => Sl.byte.low(True{}, True{}, False{}, j, a0, c0, fb, fc, Ms.has.byte(True{}, True{}, False{}, pages, j, Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), has), es), ge, pre, ih)
    case 4n:
      put.val(d, d0, ed, False{}, False{}, True{}, U32.add(Op.Al(a0), U32.from_nat(c0)), j, f, e, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys, tl, md, lv, c1, q1, {==}, hg, has => Sl.byte.low(False{}, False{}, True{}, j, a0, c0, fb, fc, Ms.has.byte(False{}, False{}, True{}, pages, j, Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), has), es), ge, pre, ih)
    case 5n:
      put.val(d, d0, ed, True{}, False{}, True{}, U32.add(Op.Al(a0), U32.from_nat(c0)), j, f, e, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys, tl, md, lv, c1, q1, {==}, hg, has => Sl.byte.low(True{}, False{}, True{}, j, a0, c0, fb, fc, Ms.has.byte(True{}, False{}, True{}, pages, j, Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), has), es), ge, pre, ih)
    case 6n:
      put.val(d, d0, ed, False{}, True{}, True{}, U32.add(Op.Al(a0), U32.from_nat(c0)), j, f, e, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys, tl, md, lv, c1, q1, {==}, hg, has => Sl.byte.low(False{}, True{}, True{}, j, a0, c0, fb, fc, Ms.has.byte(False{}, True{}, True{}, pages, j, Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), has), es), ge, pre, ih)
    case 7n:
      put.val(d, d0, ed, True{}, True{}, True{}, U32.add(Op.Al(a0), U32.from_nat(c0)), j, f, e, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys, tl, md, lv, c1, q1, {==}, hg, has => Sl.byte.low(True{}, True{}, True{}, j, a0, c0, fb, fc, Ms.has.byte(True{}, True{}, True{}, pages, j, Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), has), es), ge, pre, ih)
    case 8n++i0:
      K.lt.zero(Do.Does(Nt.Res.place(Some{Nt.Place{j, 8n+i0}}, p => Nt.Res.byte(d, b => Nt.Res.state(Nt.State.put(Nt.State{m, gs, pages, max, oks}, p, b), f))), k, fx, c1, Nat.add(En.Depth(bs), q1), o, n, callers, cs), i0, li)

def put.place(pl: Nt.Place, +a0: Nat, +c0: Nat, +d: Maybe<&2, Nt.Wd>, -d0: Maybe<&2, Nt.Wd>, +ed: {d0 == d : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +e: Nt.Exp, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +c1: R.Cfg, +q1: Nat, +fb: {N.fits(32n, a0) == True{} : Bool}, +fc: {N.fits(32n, c0) == True{} : Bool},
  +ep: {Nt.Place.of(c0, a0) == pl : Nt.Place}, ge: @+c: Nt.Wd -> @ec: {d0 == Some{c} : Maybe<&2, Nt.Wd>} -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{U32.add(Op.Al(a0), U32.from_nat(c0))}, Nil{}}, h2, l2, Con{Em.Instr.store8{}, ys}, Con{Fg.El.u{U32.add(Op.Al(a0), U32.from_nat(c0))}, Nil{}}, c), pre: R.Goes(fx, c1, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{U32.add(Op.Al(a0), U32.from_nat(c0))}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q1, Mo.Cost(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}), n, z)), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) -> Do.Does(Nt.Res.place(Some{pl}, p => Nt.Res.byte(d, b => Nt.Res.state(Nt.State.put(Nt.State{m, gs, pages, max, oks}, p, b), f))), k, fx, c1, Nat.add(En.Depth(bs), q1), o, n, callers, cs):
  match pl:
    case Nt.Place{+j, +i}:
      put.nth(i, j, a0, c0, d, d0, ed, f, e, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys, tl, md, lv, c1, q1, fb, fc,
        (%ep : {Nat.add(c0, Q.times2(3n, a0)) == Nat.add(Op.Place.rest(_), Q.times2(3n, Op.Place.word(_))) : Nat}; Op.place.sum(c0, a0) : {Nat.add(c0, Q.times2(3n, a0)) == Nat.add(i, Q.times2(3n, j)) : Nat}),
        (%ep : {Nat.is_lt(Op.Place.rest(_), 8n) == True{} : Bool}; Op.place.few(c0, a0) : {Nat.is_lt(i, 8n) == True{} : Bool}),
        Sa.sees.word(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, hp, ws, m, gs, pages, j, Li.sees(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, o, z, S.Env{bs, 1n, callers, cs}, base, oks, lv)), ge, pre, ih)

# the code adds the two words
def put.num(+a0: Nat, +c0: Nat, +d: Maybe<&2, Nt.Wd>, -d0: Maybe<&2, Nt.Wd>, +ed: {d0 == d : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +e: Nt.Exp, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +c1: R.Cfg, +q1: Nat, +hx: U32, +lx: U32, +hy: U32, +ly: U32, rx: Re.Is(n, Nt.Wd.adr{a0}, hx, lx), ry: Re.Is(n, Nt.Wd.num{c0}, hy, ly), ge: @+c: Nt.Wd -> @ec: {d0 == Some{c} : Maybe<&2, Nt.Wd>} -> @+y: U32 -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{y}, Nil{}}, h2, l2, Con{Em.Instr.store8{}, ys}, Con{Fg.El.u{y}, Nil{}}, c), pre: R.Goes(fx, c1, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q1, Mo.Cost(Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), n, z)), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) -> Do.Does(Nt.Res.place(Nt.Wd.place(Some{Nt.Wd.adr{a0}}, Some{Nt.Wd.num{c0}}), p => Nt.Res.byte(d, b => Nt.Res.state(Nt.State.put(Nt.State{m, gs, pages, max, oks}, p, b), f))), k, fx, c1, Nat.add(En.Depth(bs), q1), o, n, callers, cs):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  +pre2 = {(%K.p2.fst({hx == Op.Ah(a0) : U32}, {lx == Op.Al(a0) : U32}, qx) : R.Goes(fx, c1, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), Con{Fg.El.w{0, U32.from_nat(c0)}, Con{Fg.El.w{_, Op.Al(a0)}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q1, Mo.Cost(Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), n, z)); %K.p2.snd({hx == Op.Ah(a0) : U32}, {lx == Op.Al(a0) : U32}, qx) : R.Goes(fx, c1, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), Con{Fg.El.w{0, U32.from_nat(c0)}, Con{Fg.El.w{hx, _}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q1, Mo.Cost(Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), n, z)); %K.p2.fst({hy == 0 : U32}, {ly == U32.from_nat(c0) : U32}, qy) : R.Goes(fx, c1, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), Con{Fg.El.w{_, U32.from_nat(c0)}, Con{Fg.El.w{hx, lx}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q1, Mo.Cost(Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), n, z)); %K.p2.snd({hy == 0 : U32}, {ly == U32.from_nat(c0) : U32}, qy) : R.Goes(fx, c1, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), Con{Fg.El.w{hy, _}, Con{Fg.El.w{hx, lx}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q1, Mo.Cost(Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), n, z)); pre : R.Goes(fx, c1, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q1, Mo.Cost(Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), n, z))) : R.Goes(fx, c1, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), Con{Fg.El.w{0, U32.from_nat(c0)}, Con{Fg.El.w{Op.Ah(a0), Op.Al(a0)}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q1, Mo.Cost(Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), n, z))}
  put.place(Nt.Place.of(c0, a0), a0, c0, d, d0, ed, f, e, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys, tl, md, lv, c1, q1, Cm.adr.fits(a0, n, ox), Cm.num.fits(c0, n, oy), {==}, c => ec => h2 => l2 => ge(c, ec, U32.add(Op.Al(a0), U32.from_nat(c0)), h2, l2),
    R.trans(fx, c1, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), Con{Fg.El.w{0, U32.from_nat(c0)}, Con{Fg.El.w{Op.Ah(a0), Op.Al(a0)}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{U32.add(Op.Al(a0), U32.from_nat(c0))}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q1, Mo.Cost(Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), n, z), Mo.Cost(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}), n, z), pre2, Pa.frag(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}), [Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}, Fg.Fr.as{C.As.op{C.Op.wrap{}}}], Con{Fg.El.w{0, U32.from_nat(c0)}, Con{Fg.El.w{Op.Ah(a0), Op.Al(a0)}, Nil{}}}, h, l, Con{Fg.El.u{U32.add(Op.Al(a0), U32.from_nat(c0))}, Nil{}}, h, l, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), {==}, {==})), ih)

def put.y(b: Nt.Wd, +a0: Nat, +d: Maybe<&2, Nt.Wd>, -d0: Maybe<&2, Nt.Wd>, +ed: {d0 == d : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +e: Nt.Exp, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +c1: R.Cfg, +q1: Nat, +hx: U32, +lx: U32, +hy: U32, +ly: U32, rx: Re.Is(n, Nt.Wd.adr{a0}, hx, lx), ry: Re.Is(n, b, hy, ly), ge: @+c: Nt.Wd -> @ec: {d0 == Some{c} : Maybe<&2, Nt.Wd>} -> @+y: U32 -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{y}, Nil{}}, h2, l2, Con{Em.Instr.store8{}, ys}, Con{Fg.El.u{y}, Nil{}}, c), pre: R.Goes(fx, c1, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q1, Mo.Cost(Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), n, z)), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) -> Do.Does(Nt.Res.place(Nt.Wd.place(Some{Nt.Wd.adr{a0}}, Some{b}), p => Nt.Res.byte(d, b => Nt.Res.state(Nt.State.put(Nt.State{m, gs, pages, max, oks}, p, b), f))), k, fx, c1, Nat.add(En.Depth(bs), q1), o, n, callers, cs):
  match b:
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{_}:
      Unit{}
    case Nt.Wd.num{+c0}:
      put.num(a0, c0, d, d0, ed, f, e, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys, tl, md, lv, c1, q1, hx, lx, hy, ly, rx, ry, ge, pre, ih)
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}

def put.yw(+b: Nt.Wd, +a0: Nat, +d: Maybe<&2, Nt.Wd>, -d0: Maybe<&2, Nt.Wd>, +ed: {d0 == d : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +e: Nt.Exp, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +xs: Pc.Is(), +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +c1: R.Cfg, +q1: Nat, +hx: U32, +lx: U32, rx: Re.Is(n, Nt.Wd.adr{a0}, hx, lx), ge: @+c: Nt.Wd -> @ec: {d0 == Some{c} : Maybe<&2, Nt.Wd>} -> @+y: U32 -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{y}, Nil{}}, h2, l2, Con{Em.Instr.store8{}, ys}, Con{Fg.El.u{y}, Nil{}}, c), pre: R.Goes(fx, c1, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, xs, Con{Fg.El.w{hx, lx}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q1, Mo.Cost(xs, n, z)), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys), u: Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Con{Fg.El.w{hx, lx}, Nil{}}, h, l, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), Con{Fg.El.w{hx, lx}, Nil{}}, b)) -> Do.Does(Nt.Res.place(Nt.Wd.place(Some{Nt.Wd.adr{a0}}, Some{b}), p => Nt.Res.byte(d, b => Nt.Res.state(Nt.State.put(Nt.State{m, gs, pages, max, oks}, p, b), f))), k, fx, c1, Nat.add(En.Depth(bs), q1), o, n, callers, cs):
  (+hi, u1) = u
  (+lo, u2) = u1
  (ri, u3) = u2
  (+h2, u4) = u3
  (+l2, to) = u4
  put.y(b, a0, d, d0, ed, f, e, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h2, l2, ws, m, gs, pages, max, oks, hp, ys, tl, md, lv, c1, q1, hx, lx, hi, lo, rx, ri, ge, R.trans(fx, c1, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, xs, Con{Fg.El.w{hx, lx}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), Con{Fg.El.w{hi, lo}, Con{Fg.El.w{hx, lx}, Nil{}}}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), q1, Mo.Cost(xs, n, z), Mo.Cost(Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), n, z), pre, to), ih)

def put.yo(b: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, +a0: Nat, +d: Maybe<&2, Nt.Wd>, -d0: Maybe<&2, Nt.Wd>, +ed: {d0 == d : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +e: Nt.Exp, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +xs: Pc.Is(), +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +c1: R.Cfg, +q1: Nat, +hx: U32, +lx: U32, rx: Re.Is(n, Nt.Wd.adr{a0}, hx, lx), gy: @+w: Nt.Wd -> @ew: {y0 == Some{w} : Maybe<&2, Nt.Wd>} -> @+st: Pc.Els() -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, st, h2, l2, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), st, w), ge: @+c: Nt.Wd -> @ec: {d0 == Some{c} : Maybe<&2, Nt.Wd>} -> @+y: U32 -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{y}, Nil{}}, h2, l2, Con{Em.Instr.store8{}, ys}, Con{Fg.El.u{y}, Nil{}}, c), pre: R.Goes(fx, c1, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, xs, Con{Fg.El.w{hx, lx}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q1, Mo.Cost(xs, n, z)), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) -> Do.Does(Nt.Res.place(Nt.Wd.place(Some{Nt.Wd.adr{a0}}, b), p => Nt.Res.byte(d, b => Nt.Res.state(Nt.State.put(Nt.State{m, gs, pages, max, oks}, p, b), f))), k, fx, c1, Nat.add(En.Depth(bs), q1), o, n, callers, cs):
  match b:
    case Some{+w}:
      put.yw(w, a0, d, d0, ed, f, e, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, xs, ys, tl, md, lv, c1, q1, hx, lx, rx, ge, pre, ih, gy(w, eb, Con{Fg.El.w{hx, lx}, Nil{}}, h, l))
    case None{}:
      Unit{}

def put.x(a: Nt.Wd, +b: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, +d: Maybe<&2, Nt.Wd>, -d0: Maybe<&2, Nt.Wd>, +ed: {d0 == d : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +e: Nt.Exp, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +xs: Pc.Is(), +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +c1: R.Cfg, +q1: Nat, +hx: U32, +lx: U32, rx: Re.Is(n, a, hx, lx), gy: @+w: Nt.Wd -> @ew: {y0 == Some{w} : Maybe<&2, Nt.Wd>} -> @+st: Pc.Els() -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, st, h2, l2, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), st, w), ge: @+c: Nt.Wd -> @ec: {d0 == Some{c} : Maybe<&2, Nt.Wd>} -> @+y: U32 -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{y}, Nil{}}, h2, l2, Con{Em.Instr.store8{}, ys}, Con{Fg.El.u{y}, Nil{}}, c), pre: R.Goes(fx, c1, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, xs, Con{Fg.El.w{hx, lx}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q1, Mo.Cost(xs, n, z)), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) -> Do.Does(Nt.Res.place(Nt.Wd.place(Some{a}, b), p => Nt.Res.byte(d, b => Nt.Res.state(Nt.State.put(Nt.State{m, gs, pages, max, oks}, p, b), f))), k, fx, c1, Nat.add(En.Depth(bs), q1), o, n, callers, cs):
  match a:
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{+a0}:
      put.yo(b, y0, eb, a0, d, d0, ed, f, e, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, xs, ys, tl, md, lv, c1, q1, hx, lx, rx, gy, ge, pre, ih)
    case Nt.Wd.num{_}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}

def put.xw(+a: Nt.Wd, +b: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, +d: Maybe<&2, Nt.Wd>, -d0: Maybe<&2, Nt.Wd>, +ed: {d0 == d : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +e: Nt.Exp, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +us: Pc.Is(), +xs: Pc.Is(), +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), gy: @+w: Nt.Wd -> @ew: {y0 == Some{w} : Maybe<&2, Nt.Wd>} -> @+st: Pc.Els() -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, st, h2, l2, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), st, w), ge: @+c: Nt.Wd -> @ec: {d0 == Some{c} : Maybe<&2, Nt.Wd>} -> @+y: U32 -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{y}, Nil{}}, h2, l2, Con{Em.Instr.store8{}, ys}, Con{Fg.El.u{y}, Nil{}}, c), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys), q: Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, us, Nil{}, h, l, xs, Nil{}, a)) -> En.Code(Nt.Res.place(Nt.Wd.place(Some{a}, b), p => Nt.Res.byte(d, b => Nt.Res.state(Nt.State.put(Nt.State{m, gs, pages, max, oks}, p, b), f))), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, us):
  (+hi, q1) = q
  (+lo, q2) = q1
  (ri, q3) = q2
  (+h2, q4) = q3
  (+l2, to) = q4
  put.x(a, b, y0, eb, d, d0, ed, f, e, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h2, l2, ws, m, gs, pages, max, oks, hp, xs, ys, tl, md, lv, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, us, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(us, n, z), hi, lo, ri, gy, ge, to, ih)

# Ins.put. a, b, d: the words of its expressions; f: what comes after it
def put(a: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, +b: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, +d: Maybe<&2, Nt.Wd>, -d0: Maybe<&2, Nt.Wd>, +ed: {d0 == d : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +e: Nt.Exp, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +us: Pc.Is(), +xs: Pc.Is(), +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), gx: @+w: Nt.Wd -> @ew: {x0 == Some{w} : Maybe<&2, Nt.Wd>} -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, us, Nil{}, h, l, xs, Nil{}, w), gy: @+w: Nt.Wd -> @ew: {y0 == Some{w} : Maybe<&2, Nt.Wd>} -> @+st: Pc.Els() -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, st, h2, l2, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), st, w), ge: @+c: Nt.Wd -> @ec: {d0 == Some{c} : Maybe<&2, Nt.Wd>} -> @+y: U32 -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{y}, Nil{}}, h2, l2, Con{Em.Instr.store8{}, ys}, Con{Fg.El.u{y}, Nil{}}, c), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) -> En.Code(Nt.Res.place(Nt.Wd.place(a, b), p => Nt.Res.byte(d, b => Nt.Res.state(Nt.State.put(Nt.State{m, gs, pages, max, oks}, p, b), f))), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, us):
  match a:
    case Some{+w}:
      put.xw(w, b, y0, eb, d, d0, ed, f, e, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, us, xs, ys, tl, md, lv, gy, ge, ih, gx(w, ea))
    case None{}:
      Unit{}
