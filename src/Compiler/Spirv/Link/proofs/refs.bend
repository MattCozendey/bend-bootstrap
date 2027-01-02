import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../Native/impl.bend as Nt
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/writes.bend as W
import ../../../../Shared/proofs/lin.bend as L
import ../../Machine/proofs/floats/group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./state.bend as St
import ./frames.bend as Fr
import ../../../../Shared/proofs/double.bend as Dou
import ./terms.bend as Te

# Pointer address arithmetic, cell operands, and general Wds.set updates
# ======================================================================

# Pointer shift arithmetic: Low8(a) >> 2 == At(a)
# -----------------------------------------------

def op.fit.true(+b: Bool, +w: Nt.Wd, +v: Nt.Wd, h: {Nt.Op.fit(b, w) == Some{v} : Maybe<&2, Nt.Wd>}) -> K.Yes(b):
  match b h:
    case True{} _:
      {==}
    case False{} h0:
      K.none.some(Nt.Wd, K.Yes(b), v, h0)

# LAW: Low8(a) >> 2 == At(a) whenever a fits in 29 bits (8*a < 2^32)
def low8.right2(+a: Nat, +h: Q.Yes.fits(a)) -> {O.Right(Cd.Low8(a), 2n) == St.At(a) : U32}:
  -t1 = Gr.U(Q.times2(3n, a))
  +e1 : {Cd.Low8(a) == t1 : U32} =
    %N.u32.from(Q.times2(3n, a)) : {Cd.Low8(a) == _ : U32}
    Q.u32.shl(3n, a)
  %Equal.sym(U32, Cd.Low8(a), t1, e1) : {O.Right(_, 2n) == St.At(a) : U32}
  %Equal.sym(U32, St.At(a), Gr.U(Nat.double(a)), St.at.u(a)) : {O.Right(t1, 2n) == _ : U32}
  %Equal.cong(Nat, U32, x => Gr.U(x), Q.halved(2n, Q.times2(3n, a)), Nat.double(a), (%Q.times2.out(2n, a) : {Q.halved(2n, _) == Nat.double(a) : Nat}; %Q.times2.out(1n, a) : {Q.halved(2n, Nat.double(_)) == Nat.double(a) : Nat}; %Q.times2.out(0n, a) : {Q.halved(2n, Nat.double(Nat.double(_))) == Nat.double(a) : Nat}; (%Dou.half.double(Nat.double(a)) : {Q.half(Q.half(Te.double.of2(a))) == _ : Nat}; %Dou.half.double(Nat.double(Nat.double(a))) : {Q.half(Q.half(Te.double.of2(a))) == Q.half(_) : Nat}; {==}))) : {O.Right(t1, 2n) == _ : U32}
  Nu.right(2n, Q.times2(3n, a), h)

# LAW: (Low8(a) >> 2) + (i << 1) == At(a + i)
def cell.addr(+a: Nat, +i: Nat, +h: Q.Yes.fits(a)) ->
  {U32.add(O.Right(Cd.Low8(a), 2n), O.Left(U32.from_nat(i), 1n)) == St.At(Nat.add(a, i)) : U32}:
  -t2 = St.At(Nat.add(a, i))
  -t1 = U32.add(Gr.U(Nat.double(a)), Gr.U(Nat.double(i)))
  %Equal.sym(U32, O.Right(Cd.Low8(a), 2n), St.At(a), low8.right2(a, h)) : {U32.add(_, St.At(i)) == t2 : U32}
  %Equal.sym(U32, St.At(a), Gr.U(Nat.double(a)), St.at.u(a)) : {U32.add(_, St.At(i)) == t2 : U32}
  %Equal.sym(U32, St.At(i), Gr.U(Nat.double(i)), St.at.u(i)) : {U32.add(Gr.U(Nat.double(a)), _) == t2 : U32}
  %Equal.sym(U32, t2, Gr.U(Nat.double(Nat.add(a, i))), St.at.u(Nat.add(a, i))) : {t1 == _ : U32}
  %Equal.sym(Nat, Nat.double(Nat.add(a, i)), Te.add.of4(a, i), Dou.double.add(a, i)) :
    {t1 == Gr.U(_) : U32}
  Equal.sym(U32, Gr.U(Te.add.of4(a, i)), t1, Gr.nat(Nat.double(a), Nat.double(i)))

# Wds.get == List.get
# -------------------

def wds.get.eq(ws: List<&2, Nt.Wd>, i: Nat) -> {Nt.Wds.get(ws, i) == List.get(&2, Nt.Wd, ws, i) : Maybe<&2, Nt.Wd>}:
  match ws i:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      wds.get.eq(rest, p)

def read.in(+m: Mm.Buffers, +b: U32, +i: U32, h: W.In(m, b, i)) -> Sigma<&2, &2, U32, x => {Me.Read(m, b, i) == Some{x} : Maybe<&2, U32>}>:
  (+sz, h1) = h
  (e, l) = h1
  {\{Tuple: +d => (+t1 = Mm.Buffer.word(d, i); \{Tuple: a => g => (U32{t1}, (%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, b), Some{d}, a) : {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, i)) == Some{U32{t1}} : Maybe<&2, U32>}; %Equal.sym(Bool, Me.Has(d, i), True{}, g) : {Bool.pick(Maybe<&2, U32>, _, Some{U32{t1}}, None{}) == Some{U32{t1}} : Maybe<&2, U32>}; {==})); \{}}); \{}} : @h2: Sigma<&2, &2, Mm.Buffer, d2 => K.P2({Mm.Buffers.at(m, b) == Some{d2} : Maybe<&2, Mm.Buffer>}, K.Yes(Me.Has(d2, i)))> -> Sigma<&2, &2, U32, x3 => {Me.Read(m, b, i) == Some{x3} : Maybe<&2, U32>}>}(W.in.of(Mm.Buffers.at(m, b), i, sz, e, l))

# Any in-bounds 64-bit slot in buffer b holds Nt.Wd.raw{Nil{}} (since Re.Is(..., raw{Nil{}}, lo, hi) == Unit)
def has.raw.nil(+n: Re.Nums, +m: Mm.Buffers, +b: U32, +k: Nat,
  h0: W.In(m, b, St.At(k)), h1: W.In(m, b, U32.add(St.At(k), 1))) ->
  St.Has(n, Nt.Wd.raw{Nil{}}, m, b, k):
  {\{Tuple: lo => r0 => \{Tuple: hi => r1 => (lo, (hi, (Unit{}, (r0, r1)))); \{}}; \{}} : @h02: Sigma<&2, &2, U32, lo2 => {Me.Read(m, b, St.At(k)) == Some{lo2} : Maybe<&2, U32>}> -> @h12: Sigma<&2, &2, U32, hi2 => {Me.Read(m, b, U32.add(St.At(k), 1)) == Some{hi2} : Maybe<&2, U32>}> -> St.Has(n, Nt.Wd.raw{Nil{}}, m, b, k)}(read.in(m, b, St.At(k), h0), read.in(m, b, U32.add(St.At(k), 1), h1))

# Buffer b with q pages (q < 2^16) has every slot k < 8192*q in bounds
def buf.in.slot(+m: Mm.Buffers, +b: U32, +q: Nat, +k: Nat,
  +sz: {W.Size(m, b) == Some{Te.mul.of2(q)} : Maybe<&2, U32>},
  +fq: K.Yes(N.fits(16n, q)),
  +ltq: L.Le(1n+k, Q.times2(13n, q))) ->
  K.P2(W.In(m, b, St.At(k)), W.In(m, b, U32.add(St.At(k), 1))):
  -t4 = Gr.U(1n+Nat.double(k))
  -t3 = Nat.add(Q.times2(13n, q), Q.times2(13n, q))
  -t2 = Nat.double(Q.times2(13n, q))
  +t1 = Gr.U(Q.times2(14n, q))
  +f30q = Dou.fits.times2(14n, 16n, q, fq)
  +f32q = Nu.small(30n, Q.times2(14n, q), {==}, f30q)
  +le0 : L.Le(1n+Nat.double(k), Q.times2(14n, q)) =
    (%Q.times2.out(13n, q) : L.Le(1n+Nat.double(k), _);
     %Equal.sym(Nat, Nat.double(k), Nat.add(k, k), Q.twice(k)) : L.Le(1n+_, t2);
     %Equal.sym(Nat, t2, t3, Q.twice(Q.times2(13n, q))) : L.Le(1n+Nat.add(k, k), _);
     L.le([k, Q.times2(13n, q)], [L.f.P(), L.f.P()], L.p.C7(), L.P{L.V{1n}, L.V{1n}}, (ltq, (ltq, {==}))))
  +le1 : L.Le(2n+Nat.double(k), Q.times2(14n, q)) =
    (%Q.times2.out(13n, q) : L.Le(2n+Nat.double(k), _);
     %Equal.sym(Nat, Nat.double(k), Nat.add(k, k), Q.twice(k)) : L.Le(2n+_, t2);
     %Equal.sym(Nat, t2, t3, Q.twice(Q.times2(13n, q))) : L.Le(2n+Nat.add(k, k), _);
     L.le([k, Q.times2(13n, q)], [L.f.P(), L.f.P()], L.P{L.C{2n}, L.P{L.V{0n}, L.V{0n}}}, L.P{L.V{1n}, L.V{1n}}, (ltq, (ltq, {==}))))
  +f30_0 = N.fits.le(30n, Nat.double(k), Q.times2(14n, q), L.le([Nat.double(k), Q.times2(14n, q)], [L.f.P()], L.V{0n}, L.V{1n}, (le0, {==})), f30q)
  +f30_1 = N.fits.le(30n, 1n+Nat.double(k), Q.times2(14n, q), L.le([1n+Nat.double(k), Q.times2(14n, q)], [L.f.P()], L.V{0n}, L.V{1n}, (le1, {==})), f30q)
  +emq = Fr.u32.mul.page(q, fq)
  +sz2 = {Equal.trans(Maybe<&2, U32>, W.Size(m, b), Some{Te.mul.of2(q)}, Some{t1}, sz, (%emq : {Some{Te.mul.of2(q)} == Some{_} : Maybe<&2, U32>}; {==})) : {W.Size(m, b) == Some{t1} : Maybe<&2, U32>}}
  +in0 = {(t1, (sz2,
    (%Equal.sym(U32, St.At(k), Gr.U(Nat.double(k)), St.at.u(k)) : K.Yes(Bool.and(U32.is_lt(_, 1073741824), U32.is_lt(_, t1)));
     %Equal.sym(Bool, U32.is_lt(Gr.U(Nat.double(k)), 1073741824), True{}, Fr.lt.pow30(Nat.double(k), f30_0)) : K.Yes(Bool.and(_, U32.is_lt(Gr.U(Nat.double(k)), t1)));
     Nu.lt.yes(Nat.double(k), Q.times2(14n, q), Nu.small(30n, Nat.double(k), {==}, f30_0), f32q, le0)))) : W.In(m, b, St.At(k))}
  +in1 = {(t1, (sz2,
    (%Equal.sym(U32, U32.add(St.At(k), 1), t4, St.at.next.u(k)) : K.Yes(Bool.and(U32.is_lt(_, 1073741824), U32.is_lt(_, t1)));
     %Equal.sym(Bool, U32.is_lt(t4, 1073741824), True{}, Fr.lt.pow30(1n+Nat.double(k), f30_1)) : K.Yes(Bool.and(_, U32.is_lt(t4, t1)));
     Nu.lt.yes(1n+Nat.double(k), Q.times2(14n, q), Nu.small(30n, 1n+Nat.double(k), {==}, f30_1), f32q, le1)))) : W.In(m, b, U32.add(St.At(k), 1))}
  (in0, in1)

def buf.can(+m: Mm.Buffers, +b: U32, +q: Nat, +k: Nat, +lo: U32, +hi: U32,
  +sz: {W.Size(m, b) == Some{Te.mul.of2(q)} : Maybe<&2, U32>},
  +fq: K.Yes(N.fits(16n, q)),
  +ltq: L.Le(1n+k, Q.times2(13n, q))) -> W.Can.two(m, b, St.At(k), lo, hi):
  {\{Tuple: in0 => in1 => W.puts.can(m, b, St.At(k), lo, hi, in0, in1); \{}} : @h2: K.P2(W.In(m, b, St.At(k)), W.In(m, b, U32.add(St.At(k), 1))) -> W.Can.two(m, b, St.At(k), lo, hi)}(buf.in.slot(m, b, q, k, sz, fq, ltq))

# General Wds.set update (handles BOTH in-place overwrite and raw-Nil padding!)
# -----------------------------------------------------------------------------

def words.put.below(ws: List<&2, Nt.Wd>, +m: Mm.Buffers, +b: U32, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +n: Re.Nums, +i: Nat,
  +p: W.Put(m, b, St.At(k), l0, h0, m2), +hk: K.Yes(N.fits(31n, k)),
  +hf: K.Yes(N.fits(31n, Te.add.of2(ws, i))),
  +hlt: L.Le(1n+k, i), h: St.Words(ws, n, m, b, i)) -> St.Words(ws, n, m2, b, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{+w, +rest} Tuple{x, more}:
      +hi = N.fits.le(31n, i, 1n+Te.add.of2(rest, i),
        L.le([i, List.length(&2, Nt.Wd, rest)], [], L.V{0n}, L.p.C6(), {==}), hf)
      +hne = Equal.trans(Bool, Nat.is_eq(i, k), Nat.is_eq(k, i), False{}, Q.neq.sym(i, k), K.lt.ne(k, i, K.le.lt(k, i, hlt)))
      +hf2 = {(%Equal.sym(Nat, Te.add.of3(rest, i), 1n+Te.add.of2(rest, i), K.add.succ(List.length(&2, Nt.Wd, rest), i)) : K.Yes(N.fits(31n, _)); hf) : K.Yes(N.fits(31n, Te.add.of3(rest, i)))}
      (St.word.put.at(m, b, k, l0, h0, m2, n, w, i, p, hk, hi, hne, x),
       words.put.below(rest, m, b, k, l0, h0, m2, n, 1n+i, p, hk, hf2, K.le.succ(1n+k, i, hlt), more))

def raw.nil.in(+n: Re.Nums, +m2: Mm.Buffers, +b: U32, +i: Nat, h: K.P2(W.In(m2, b, St.At(i)), W.In(m2, b, U32.add(St.At(i), 1)))) ->
  St.Has(n, Nt.Wd.raw{Nil{}}, m2, b, i):
  (in0, in1) = h
  has.raw.nil(n, m2, b, i, in0, in1)

def words.put.set.go(ws: List<&2, Nt.Wd>, k: Nat, +m: Mm.Buffers, +b: U32, +q: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +n: Re.Nums, +w: Nt.Wd, +i: Nat,
  +p: W.Put(m, b, St.At(Nat.add(k, i)), l0, h0, m2),
  +sz: {W.Size(m2, b) == Some{Te.mul.of2(q)} : Maybe<&2, U32>},
  +fq: K.Yes(N.fits(16n, q)),
  +f31q: K.Yes(N.fits(31n, Q.times2(13n, q))),
  +hfk: N.Yes.fits3(k, i),
  +hki: L.Le(1n+Nat.add(k, i), Q.times2(13n, q)),
  +hf: K.Yes(N.fits(31n, Te.add.of2(ws, i))),
  hr: Re.Is(n, w, l0, h0), h: St.Words(ws, n, m, b, i)) -> St.Words(Nt.Wds.set(ws, k, w), n, m2, b, i):
  match ws k h:
    case Nil{} 0n _:
      ((l0, (h0, (hr, W.puts.there(m, b, St.At(i), l0, h0, m2, St.at.ne.next(i, hfk), p)))), Unit{})
    case Nil{} 1n++j _:
      +hi_lt = L.le([i, j, Q.times2(13n, q)], [L.f.P9()], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, (hki, {==}))
      +ek = K.add.succ(j, i)
      (raw.nil.in(n, m2, b, i, buf.in.slot(m2, b, q, i, sz, fq, hi_lt)),
       words.put.set.go(ws, j, m, b, q, l0, h0, m2, n, w, 1n+i,
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : W.Put(m, b, St.At(_), l0, h0, m2); p),
         sz, fq, f31q,
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : K.Yes(N.fits(31n, _)); hfk),
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : L.Le(1n+_, Q.times2(13n, q)); hki),
         N.fits.le(31n, 1n+i, Q.times2(13n, q), hi_lt, f31q), hr, Unit{}))
    case Con{_, +rest} 0n Tuple{_, more}:
      +hf2 = {(%Equal.sym(Nat, Te.add.of3(rest, i), 1n+Te.add.of2(rest, i), K.add.succ(List.length(&2, Nt.Wd, rest), i)) : K.Yes(N.fits(31n, _)); hf) : K.Yes(N.fits(31n, Te.add.of3(rest, i)))}
      ((l0, (h0, (hr, W.puts.there(m, b, St.At(i), l0, h0, m2, St.at.ne.next(i, hfk), p)))),
       words.put.below(rest, m, b, i, l0, h0, m2, n, 1n+i, p, hfk, hf2, K.le.refl(1n+i), more))
    case Con{+v, +rest} 1n++j Tuple{x, more}:
      +hi = N.fits.le(31n, i, 1n+Nat.add(j, i), L.le([i, j], [], L.V{0n}, L.p.C6(), {==}), hfk)
      +hne = K.lt.ne(i, 1n+Nat.add(j, i), K.le.lt(i, 1n+Nat.add(j, i), L.le([i, j], [], L.P{L.C{1n}, L.V{0n}}, L.p.C6(), {==})))
      +ek = K.add.succ(j, i)
      +hf2 = {(%Equal.sym(Nat, Te.add.of3(rest, i), 1n+Te.add.of2(rest, i), K.add.succ(List.length(&2, Nt.Wd, rest), i)) : K.Yes(N.fits(31n, _)); hf) : K.Yes(N.fits(31n, Te.add.of3(rest, i)))}
      (St.word.put.at(m, b, 1n+Nat.add(j, i), l0, h0, m2, n, v, i, p, hfk, hi, hne, x),
       words.put.set.go(rest, j, m, b, q, l0, h0, m2, n, w, 1n+i,
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : W.Put(m, b, St.At(_), l0, h0, m2); p),
         sz, fq, f31q,
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : K.Yes(N.fits(31n, _)); hfk),
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : L.Le(1n+_, Q.times2(13n, q)); hki),
         hf2, hr, more))

# LAW: writing (l0, h0) at At(k + i) updates St.Words(ws, ..., i) to St.Words(Nt.Wds.set(ws, k, w), ..., i)
# Works for BOTH k < len(ws) (overwrite) and k >= len(ws) (pads with Wd.raw{Nil{}} using buffer size q pages).
def words.put.set(ws: List<&2, Nt.Wd>, +k: Nat, +m: Mm.Buffers, +b: U32, +q: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +n: Re.Nums, +w: Nt.Wd, +i: Nat,
  +p: W.Put(m, b, St.At(Nat.add(k, i)), l0, h0, m2),
  +sz: {W.Size(m2, b) == Some{Te.mul.of2(q)} : Maybe<&2, U32>},
  +fq: K.Yes(N.fits(16n, q)),
  +hki: L.Le(1n+Nat.add(k, i), Q.times2(13n, q)),
  +hf: K.Yes(N.fits(31n, Te.add.of2(ws, i))),
  hr: Re.Is(n, w, l0, h0), h: St.Words(ws, n, m, b, i)) -> St.Words(Nt.Wds.set(ws, k, w), n, m2, b, i):
  +f29q = Dou.fits.times2(13n, 16n, q, fq)
  +f31q = {N.fits.more(29n, 2n, Q.times2(13n, q), f29q) : K.Yes(N.fits(31n, Q.times2(13n, q)))}
  +hfk = N.fits.le(31n, Nat.add(k, i), Q.times2(13n, q), L.le([Nat.add(k, i), Q.times2(13n, q)], [L.f.P()], L.V{0n}, L.V{1n}, (hki, {==})), f31q)
  words.put.set.go(ws, k, m, b, q, l0, h0, m2, n, w, i, p, sz, fq, f31q, hfk, hki, hf, hr, h)
def fits.u32.nat(+n: Nat) -> {Nt.Nat.fits(n) == N.fits(32n, n) : Bool}:
  %Equal.sym(U32, U32.from_nat(n), Gr.U(n), N.u32.from(n)) : {Nat.is_eq(U32.to_nat(_), n) == N.fits(32n, n) : Bool}
  {==}
