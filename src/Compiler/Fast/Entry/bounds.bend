import Base
import ../../../Wasm/impl.bend as W
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_host.bend as H
import ../../Cir/simulation_write_frame.bend as F
import ../../Cir/simulation_alloc_emit.bend as A
import ../../Cir/module_round_trip.bend as R
import ../../Machine/shared.bend as K
import ../../need_big.bend as N
import ../Lookup/raw.bend as U
import ./check.bend as C
import ./proof.bend as P
import ./words.bend as T

def size(+xs: List<&2, Word(8n)>, +n: U32, sized: {W.Wasm.length32(xs) == Some{n} : Maybe<&2, U32>}) ->
  {List.length(&2, Word(8n), xs) == U32.to_nat(n) : Nat}:
  +q = List.length(&2, Word(8n), xs)
  +h = H.L32.go(xs, 0, n, Z.H.W(32n), {==}, sized)
  Equal.sym(Nat, U32.to_nat(n), q, Equal.trans(Nat, U32.to_nat(n), Nat.add(q, 0n), q,
    U.snd({n == Z.incn(q, 0) : U32}, {U32.to_nat(n) == Nat.add(q, 0n) : Nat}, h), N.add_zero(q)))

def same(+input: List<&2, Word(8n)>, +template: List<&2, Word(8n)>, +n: U32, +len: U32,
  sized: {W.Wasm.length32(input) == Some{n} : Maybe<&2, U32>},
  templated: {W.Wasm.length32(template) == Some{len} : Maybe<&2, U32>}, eq: {n == len : U32}) ->
  {List.length(&2, Word(8n), input) == List.length(&2, Word(8n), template) : Nat}:
  %Equal.sym(Nat, List.length(&2, Word(8n), template), U32.to_nat(len), size(template, len, templated)) : {List.length(&2, Word(8n), input) == _ : Nat}
  %eq : {List.length(&2, Word(8n), input) == U32.to_nat(_) : Nat}
  size(input, n, sized)

# Recover a natural page bound from the Wasm host's fit test, including
# an empty span at address zero where there is no last byte.
def limit(t: Nat, +pg: U32, +e: U32, +eq: {U32.to_nat(e) == t : Nat},
  h: {W.Wasm.fits.end(False{}, pg, e) == True{} : Bool}) -> N.Le(t, Q.PB(pg)):
  match t:
    case 0n: N.le_zero(Q.PB(pg))
    case 1n++k:
      +p = U32.to_nat(pg)
      +v = U32.sub(e, 1)
      +u = U32.shrn(v, 16n)
      +pos = N.le_rw_r(1n, 1n+k, U32.to_nat(e), Equal.sym(Nat, U32.to_nat(e), 1n+k, eq), N.le_zero(k))
      +last : {U32.is_lt(u, pg) == True{} : Bool} =
        (%Z.nz.to(e, pos) : {Bool.or(_, U32.is_lt(u, pg)) == True{} : Bool}
         h)
      N.le_rw_l(1n+U32.to_nat(v), 1n+k, Q.PB(pg), Equal.trans(Nat, 1n+U32.to_nat(v), U32.to_nat(e), 1n+k,
        Z.dec.nat(e, pos), eq), N.le_trans(1n+U32.to_nat(v), N.D(16n, 1n+U32.to_nat(u)), Q.PB(pg),
          A.shrn.up(16n, v), R.D_mono(16n, 1n+U32.to_nat(u), p, Z.lt.of(u, pg, last))))

def room(+pg: U32, +a: U32, +n: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  fit: {W.Wasm.fits(pg, a, n) == True{} : Bool}, +upper: N.Le(1n+Nat.add(U32.to_nat(n), U32.to_nat(a)), w)) ->
  N.Le(Nat.add(U32.to_nat(n), U32.to_nat(a)), Q.PB(pg)):
  +e = U32.add(a, n)
  +x = U32.to_nat(a)
  +b = U32.to_nat(n)
  +eq = F.add.nat(a, n, w, hw, upper)
  +nowrap = Z.nlt.of(e, a, N.le_rw_r(x, Nat.add(b, x), U32.to_nat(e),
    Equal.sym(Nat, U32.to_nat(e), Nat.add(b, x), eq), N.le_add_l(b, x)))
  limit(Nat.add(b, x), pg, e, eq, (%nowrap : {W.Wasm.fits.end(_, pg, e) == True{} : Bool}
    fit))

def hi(+a: U32, +n: U32, +w: Nat, upper: N.Le(1n+Nat.add(U32.to_nat(n), U32.to_nat(a)), w),
  large: N.Le(154n, U32.to_nat(n))) -> N.Le(155n+U32.to_nat(a), w):
  N.le_trans(155n+U32.to_nat(a), 1n+Nat.add(U32.to_nat(n), U32.to_nat(a)), w,
    Z.le.add_r(154n, U32.to_nat(n), U32.to_nat(a), large), upper)

def ok(+pg: U32, +a: U32, +n: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  fit: {W.Wasm.fits(pg, a, n) == True{} : Bool}, +upper: N.Le(1n+Nat.add(U32.to_nat(n), U32.to_nat(a)), w),
  large: N.Le(154n, U32.to_nat(n))) -> N.Le(Nat.add(U32.to_nat(a), 154n), Q.PB(pg)):
  +x = U32.to_nat(a)
  +b = U32.to_nat(n)
  %Z.add.comm(154n, x) : N.Le(_, Q.PB(pg))
  N.le_trans(154n+x, Nat.add(b, x), Q.PB(pg), Z.le.add_r(154n, b, x, large), room(pg, a, n, w, hw, fit, upper))

def inside(+pg: U32, +a: U32, +n: U32, +off: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +end: N.Le(Nat.add(U32.to_nat(n), U32.to_nat(a)), Q.PB(pg)), +upper: N.Le(1n+Nat.add(U32.to_nat(n), U32.to_nat(a)), w),
  here: N.Le(4n+U32.to_nat(off), U32.to_nat(n))) -> {W.Wasm.inside(pg, a, off, 4) == True{} : Bool}:
  +x = U32.to_nat(a)
  +b = U32.to_nat(n)
  +j = U32.to_nat(off)
  +u = Nat.add(Nat.add(x, j), 4n)
  +v = Nat.add(b, x)
  +bound : N.Le(u, v) = (%Z.add.comm(4n, Nat.add(x, j)) : N.Le(_, v)
    %Z.add.comm(j, x) : N.Le(4n+_, v)
    %N.add_assoc(4n, j, x) : N.Le(_, v)
    Z.le.add_r(4n+j, b, x, here))
  Z.inside.lt(pg, a, off, 4, w, hw, Unit{}, N.le_trans(u, v, Q.PB(pg), bound, end),
    N.le_trans(1n+u, 1n+v, w, bound, upper))

def checked(r: Maybe<List<&2, C.Check>>, +pg: U32, +a: U32) -> Data:
  match r:
    case None{}: Unit
    case Some{ts}: P.bounds(ts, pg, a)

def prepend(+off: U32, mask: U32, value: U32, r: Maybe<List<&2, C.Check>>, +pg: U32, +a: U32,
  first: {W.Wasm.inside(pg, a, off, 4) == True{} : Bool}, rest: checked(r, pg, a)) ->
  checked(T.prepend(C.Check{off, mask, value}, r), pg, a):
  match r:
    case None{}: Unit{}
    case Some{_}: (first, rest)

def loop(+xs: List<&2, Word(8n)>, +pg: U32, +a: U32, +n: U32, +off: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +end: N.Le(Nat.add(U32.to_nat(n), U32.to_nat(a)), Q.PB(pg)), +upper: N.Le(1n+Nat.add(U32.to_nat(n), U32.to_nat(a)), w),
  +bound: N.Le(Nat.add(List.length(&2, Word(8n), xs), U32.to_nat(off)), U32.to_nat(n))) -> checked(T.loop(xs, off), pg, a):
  match xs:
    case Nil{}: Unit{}
    case Con{+i, Con{+j, Con{+k, Con{+l, +tail}}}}:
      +q = List.length(&2, Word(8n), tail)
      +z = U32.to_nat(off)
      +b = U32.to_nat(n)
      +next = U32.add(off, 4)
      +here = N.le_trans(4n+z, 4n+Nat.add(q, z), b, N.le_add_l(q, z), bound)
      +eq = F.add.nat(off, 4, w, hw, N.le_trans(5n+z, 1n+b, w, here, Z.u32.w(n, w, hw)))
      +more : N.Le(Nat.add(q, U32.to_nat(next)), b) =
        (%Equal.sym(Nat, U32.to_nat(next), 4n+z, eq) : N.Le(Nat.add(q, _), b)
         %N.add_swap(4n, q, z) : N.Le(_, b)
         bound)
      +mask = T.mask(T.keep(i), T.keep(k))
      prepend(off, mask, U32.and(mask, T.pack(i, j, k, l)), T.loop(tail, next), pg, a,
        inside(pg, a, n, off, w, hw, end, upper, here), loop(tail, pg, a, n, next, w, hw, end, upper, more))
    case Con{_, Nil{}}: Unit{}
    case Con{_, Con{_, Nil{}}}: Unit{}
    case Con{_, Con{_, Con{_, Nil{}}}}: Unit{}

def safe(+template: List<&2, Word(8n)>, +tests: List<&2, C.Check>, +len: U32, +pg: U32, +a: U32, +n: U32,
  +w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +made: {T.plan(template) == Some{tests} : Maybe<List<&2, C.Check>>},
  +sized: {W.Wasm.length32(template) == Some{len} : Maybe<&2, U32>}, +fit: {W.Wasm.fits(pg, a, n) == True{} : Bool},
  +upper: N.Le(1n+Nat.add(U32.to_nat(n), U32.to_nat(a)), w)) -> P.safe(len, tests, pg, a, n):
  +q = List.length(&2, Word(8n), template)
  +end = room(pg, a, n, w, hw, fit, upper)
  K.bool.case(U32.is_ne(n, len), P.safe(len, tests, pg, a, n),
    wrong => Inl{wrong},
    matchlen => Inr{(%made : checked(_, pg, a)
      loop(template, pg, a, n, 0, w, hw, end, upper,
        (%Equal.sym(U32, n, len, P.equal(n, len, matchlen)) : N.Le(Nat.add(q, 0n), U32.to_nat(_))
         %size(template, len, sized) : N.Le(Nat.add(q, 0n), _)
         %Equal.sym(Nat, Nat.add(q, 0n), q, N.add_zero(q)) : N.Le(_, q)
         N.le_refl(q))))})
