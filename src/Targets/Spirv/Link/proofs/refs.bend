import Base
import ../../../../Shared/proofs/double.bend as Dou
import ../../../shared/proofs/word.bend as Wp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/writes.bend as W
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./state.bend as St
import ./frames.bend as Fr
import ../../../../Shared/proofs/nums.bend as Nms

# Pointer address arithmetic, cell operands, and general Wds.set updates
# ======================================================================

# Pointer shift arithmetic: Low8(a) >> 2 == At(a)
# -----------------------------------------------

def fits8.fits(+a: Nat, h: {Nt.Nat.fits8(a) == True{} : Bool}) -> {N.fits(Nms.n32(), Q.times2(3n, a)) == True{} : Bool}:
  %Q.times2.out(2n, a) : {N.fits(Nms.n32(), _) == True{} : Bool}
  %Q.times2.out(1n, a) : {N.fits(Nms.n32(), Nat.double(_)) == True{} : Bool}
  %Q.times2.out(0n, a) : {N.fits(Nms.n32(), Nat.double(Nat.double(_))) == True{} : Bool}
  Equal.trans(Bool, N.fits(Nms.n32(), Nat.double(Nat.double(Nat.double(a)))), Nt.Nat.fits8(a), True{},
    Equal.sym(Bool, Nt.Nat.fits8(a), N.fits(Nms.n32(), Nat.double(Nat.double(Nat.double(a)))), Wp.nat.fits.eq(Nat.double(Nat.double(Nat.double(a))))), h)

def half.double(x: Nat) -> {Q.half(Nat.double(x)) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, y => 1n+y, Q.half(Nat.double(p)), p, half.double(p))

def halved2.times2_3(+a: Nat) -> {Q.halved(2n, Q.times2(3n, a)) == Nat.double(a) : Nat}:
  %Q.times2.out(2n, a) : {Q.halved(2n, _) == Nat.double(a) : Nat}
  %Q.times2.out(1n, a) : {Q.halved(2n, Nat.double(_)) == Nat.double(a) : Nat}
  %Q.times2.out(0n, a) : {Q.halved(2n, Nat.double(Nat.double(_))) == Nat.double(a) : Nat}
  Equal.trans(Nat, Q.half(Q.half(Nat.double(Nat.double(Nat.double(a))))), Q.half(Nat.double(Nat.double(a))), Nat.double(a),
    Equal.cong(Nat, Nat, x => Q.half(x), Q.half(Nat.double(Nat.double(Nat.double(a)))), Nat.double(Nat.double(a)), half.double(Nat.double(Nat.double(a)))),
    half.double(Nat.double(a)))

# LAW: Low8(a) >> 2 == At(a) whenever a fits in 29 bits (8*a < 2^32)
def low8.right2(+a: Nat, +h: {N.fits(Nms.n32(), Q.times2(3n, a)) == True{} : Bool}) -> {O.Right(Cd.Low8(a), 2n) == St.At(a) : U32}:
  +e1 : {Cd.Low8(a) == Gr.U(Q.times2(3n, a)) : U32} =
    Equal.trans(U32, Cd.Low8(a), U32.from_nat(Q.times2(3n, a)), Gr.U(Q.times2(3n, a)),
      Q.u32.shl(3n, a), N.u32.from(Q.times2(3n, a)))
  %Equal.sym(U32, Cd.Low8(a), Gr.U(Q.times2(3n, a)), e1) : {O.Right(_, 2n) == St.At(a) : U32}
  %Equal.sym(U32, St.At(a), Gr.U(Nat.double(a)), St.at.u(a)) : {O.Right(Gr.U(Q.times2(3n, a)), 2n) == _ : U32}
  Equal.trans(U32, O.Right(Gr.U(Q.times2(3n, a)), 2n), Gr.U(Q.halved(2n, Q.times2(3n, a))), Gr.U(Nat.double(a)),
    Nu.right(2n, Q.times2(3n, a), h),
    Equal.cong(Nat, U32, x => Gr.U(x), Q.halved(2n, Q.times2(3n, a)), Nat.double(a), halved2.times2_3(a)))

# LAW: (Low8(a) >> 2) + (i << 1) == At(a + i)
def cell.addr(+a: Nat, +i: Nat, +h: {N.fits(Nms.n32(), Q.times2(3n, a)) == True{} : Bool}) ->
  {U32.add(O.Right(Cd.Low8(a), 2n), O.Left(U32.from_nat(i), 1n)) == St.At(Nat.add(a, i)) : U32}:
  %Equal.sym(U32, O.Right(Cd.Low8(a), 2n), St.At(a), low8.right2(a, h)) : {U32.add(_, St.At(i)) == St.At(Nat.add(a, i)) : U32}
  %Equal.sym(U32, St.At(a), Gr.U(Nat.double(a)), St.at.u(a)) : {U32.add(_, St.At(i)) == St.At(Nat.add(a, i)) : U32}
  %Equal.sym(U32, St.At(i), Gr.U(Nat.double(i)), St.at.u(i)) : {U32.add(Gr.U(Nat.double(a)), _) == St.At(Nat.add(a, i)) : U32}
  %Equal.sym(U32, St.At(Nat.add(a, i)), Gr.U(Nat.double(Nat.add(a, i))), St.at.u(Nat.add(a, i))) : {U32.add(Gr.U(Nat.double(a)), Gr.U(Nat.double(i))) == _ : U32}
  %Equal.sym(Nat, Nat.double(Nat.add(a, i)), Nat.add(Nat.double(a), Nat.double(i)), Dou.double.add(a, i)) :
    {U32.add(Gr.U(Nat.double(a)), Gr.U(Nat.double(i))) == Gr.U(_) : U32}
  Equal.sym(U32, Gr.U(Nat.add(Nat.double(a), Nat.double(i))), U32.add(Gr.U(Nat.double(a)), Gr.U(Nat.double(i))), Gr.nat(Nat.double(a), Nat.double(i)))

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

# Cell operand decoding: Ref.cell{j, i} -> O.Arg(O.Mode.cell{Low8(a)}, ...)
# -------------------------------------------------------------------------

# Reading an existing slot in buffer b (for raw{Nil{}} padding in Wds.set)
# ------------------------------------------------------------------------

def read.of(+m: Mm.Buffers, +b: U32, +i: U32,
  h: Sigma<&2, &2, Mm.Buffer, d => K.P2({Mm.Buffers.at(m, b) == Some{d} : Maybe<&2, Mm.Buffer>}, {Me.Has(d, i) == True{} : Bool})>) ->
  Sigma<&2, &2, U32, x => {Me.Read(m, b, i) == Some{x} : Maybe<&2, U32>}>:
  (+d, h1) = h
  (a, g) = h1
  (U32{Mm.Buffer.word(d, i)}, (%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, b), Some{d}, a) : {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, i)) == Some{U32{Mm.Buffer.word(d, i)}} : Maybe<&2, U32>};
    %Equal.sym(Bool, Me.Has(d, i), True{}, g) : {Bool.pick(Maybe<&2, U32>, _, Some{U32{Mm.Buffer.word(d, i)}}, None{}) == Some{U32{Mm.Buffer.word(d, i)}} : Maybe<&2, U32>};
    {==}))

def read.in(+m: Mm.Buffers, +b: U32, +i: U32, h: W.In(m, b, i)) -> Sigma<&2, &2, U32, x => {Me.Read(m, b, i) == Some{x} : Maybe<&2, U32>}>:
  (+sz, h1) = h
  (e, l) = h1
  read.of(m, b, i, W.in.of(Mm.Buffers.at(m, b), i, sz, e, l))

def has.raw.nil.of(+n: Re.Nums, +m: Mm.Buffers, +b: U32, +k: Nat,
  h0: Sigma<&2, &2, U32, lo => {Me.Read(m, b, St.At(k)) == Some{lo} : Maybe<&2, U32>}>,
  h1: Sigma<&2, &2, U32, hi => {Me.Read(m, b, U32.add(St.At(k), 1)) == Some{hi} : Maybe<&2, U32>}>) ->
  St.Has(n, Nt.Wd.raw{Nil{}}, m, b, k):
  (+lo, r0) = h0
  (+hi, r1) = h1
  (lo, (hi, (Unit{}, (r0, r1))))

# Any in-bounds 64-bit slot in buffer b holds Nt.Wd.raw{Nil{}} (since Re.Is(..., raw{Nil{}}, lo, hi) == Unit)
def has.raw.nil(+n: Re.Nums, +m: Mm.Buffers, +b: U32, +k: Nat,
  h0: W.In(m, b, St.At(k)), h1: W.In(m, b, U32.add(St.At(k), 1))) ->
  St.Has(n, Nt.Wd.raw{Nil{}}, m, b, k):
  has.raw.nil.of(n, m, b, k, read.in(m, b, St.At(k), h0), read.in(m, b, U32.add(St.At(k), 1), h1))

# Buffer b with q pages (q < 2^16) has every slot k < 8192*q in bounds
def buf.in.slot(+m: Mm.Buffers, +b: U32, +q: Nat, +k: Nat,
  +sz: {W.Size(m, b) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  +fq: {N.fits(Nms.n16(), q) == True{} : Bool},
  +ltq: Li.Le(1n+k, Q.times2(13n, q))) ->
  K.P2(W.In(m, b, St.At(k)), W.In(m, b, U32.add(St.At(k), 1))):
  +f30q = Dou.fits.times2(14n, Nms.n16(), q, fq)
  +f32q = Nu.small(Nms.n30(), Q.times2(14n, q), {==}, f30q)
  +le0 : Li.Le(1n+Nat.double(k), Q.times2(14n, q)) =
    (%Q.times2.out(13n, q) : Li.Le(1n+Nat.double(k), _);
     %Equal.sym(Nat, Nat.double(k), Nat.add(k, k), Q.twice(k)) : Li.Le(1n+_, Nat.double(Q.times2(13n, q)));
     %Equal.sym(Nat, Nat.double(Q.times2(13n, q)), Nat.add(Q.times2(13n, q), Q.times2(13n, q)), Q.twice(Q.times2(13n, q))) : Li.Le(1n+Nat.add(k, k), _);
     Li.le([k, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}],
       Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Li.E.a{Li.E.v{1n}, Li.E.v{1n}}, (ltq, (ltq, Unit{})), {==}))
  +le1 : Li.Le(2n+Nat.double(k), Q.times2(14n, q)) =
    (%Q.times2.out(13n, q) : Li.Le(2n+Nat.double(k), _);
     %Equal.sym(Nat, Nat.double(k), Nat.add(k, k), Q.twice(k)) : Li.Le(2n+_, Nat.double(Q.times2(13n, q)));
     %Equal.sym(Nat, Nat.double(Q.times2(13n, q)), Nat.add(Q.times2(13n, q), Q.times2(13n, q)), Q.twice(Q.times2(13n, q))) : Li.Le(2n+Nat.add(k, k), _);
     Li.le([k, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}],
       Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Li.E.a{Li.E.v{1n}, Li.E.v{1n}}, (ltq, (ltq, Unit{})), {==}))
  +f30_0 = N.fits.le(Nms.n30(), Nat.double(k), Q.times2(14n, q), Li.le([Nat.double(k), Q.times2(14n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (le0, Unit{}), {==}), f30q)
  +f30_1 = N.fits.le(Nms.n30(), 1n+Nat.double(k), Q.times2(14n, q), Li.le([1n+Nat.double(k), Q.times2(14n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (le1, Unit{}), {==}), f30q)
  +emq = Fr.u32.mul.page(q, fq)
  +sz2 = {Equal.trans(Maybe<&2, U32>, W.Size(m, b), Some{U32.mul(U32.from_nat(q), 16384)}, Some{Gr.U(Q.times2(14n, q))}, sz, Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.mul(U32.from_nat(q), 16384), Gr.U(Q.times2(14n, q)), emq)) : {W.Size(m, b) == Some{Gr.U(Q.times2(14n, q))} : Maybe<&2, U32>}}
  +in0 = {(Gr.U(Q.times2(14n, q)), (sz2,
    (%Equal.sym(U32, St.At(k), Gr.U(Nat.double(k)), St.at.u(k)) : {Bool.and(U32.is_lt(_, 1073741824), U32.is_lt(_, Gr.U(Q.times2(14n, q)))) == True{} : Bool};
     %Equal.sym(Bool, U32.is_lt(Gr.U(Nat.double(k)), 1073741824), True{}, Fr.lt.pow30(Nat.double(k), f30_0)) : {Bool.and(_, U32.is_lt(Gr.U(Nat.double(k)), Gr.U(Q.times2(14n, q)))) == True{} : Bool};
     Nu.lt.yes(Nat.double(k), Q.times2(14n, q), Nu.small(Nms.n30(), Nat.double(k), {==}, f30_0), f32q, le0)))) : W.In(m, b, St.At(k))}
  +in1 = {(Gr.U(Q.times2(14n, q)), (sz2,
    (%Equal.sym(U32, U32.add(St.At(k), 1), Gr.U(1n+Nat.double(k)), St.at.next.u(k)) : {Bool.and(U32.is_lt(_, 1073741824), U32.is_lt(_, Gr.U(Q.times2(14n, q)))) == True{} : Bool};
     %Equal.sym(Bool, U32.is_lt(Gr.U(1n+Nat.double(k)), 1073741824), True{}, Fr.lt.pow30(1n+Nat.double(k), f30_1)) : {Bool.and(_, U32.is_lt(Gr.U(1n+Nat.double(k)), Gr.U(Q.times2(14n, q)))) == True{} : Bool};
     Nu.lt.yes(1n+Nat.double(k), Q.times2(14n, q), Nu.small(Nms.n30(), 1n+Nat.double(k), {==}, f30_1), f32q, le1)))) : W.In(m, b, U32.add(St.At(k), 1))}
  (in0, in1)

def buf.can.of(+m: Mm.Buffers, +b: U32, +k: Nat, +lo: U32, +hi: U32, h: K.P2(W.In(m, b, St.At(k)), W.In(m, b, U32.add(St.At(k), 1)))) -> W.Can.two(m, b, St.At(k), lo, hi):
  (in0, in1) = h
  W.puts.can(m, b, St.At(k), lo, hi, in0, in1)

def buf.can(+m: Mm.Buffers, +b: U32, +q: Nat, +k: Nat, +lo: U32, +hi: U32,
  +sz: {W.Size(m, b) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  +fq: {N.fits(Nms.n16(), q) == True{} : Bool},
  +ltq: Li.Le(1n+k, Q.times2(13n, q))) -> W.Can.two(m, b, St.At(k), lo, hi):
  buf.can.of(m, b, k, lo, hi, buf.in.slot(m, b, q, k, sz, fq, ltq))

# General Wds.set update (handles BOTH in-place overwrite and raw-Nil padding!)
# -----------------------------------------------------------------------------

def words.put.below(ws: List<&2, Nt.Wd>, +m: Mm.Buffers, +b: U32, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +n: Re.Nums, +i: Nat,
  +p: W.Put(m, b, St.At(k), l0, h0, m2), +hk: {N.fits(Nms.n31(), k) == True{} : Bool},
  +hf: {N.fits(Nms.n31(), Nat.add(Nv.Wds.length(ws), i)) == True{} : Bool},
  +hlt: Li.Le(1n+k, i), h: St.Words(ws, n, m, b, i)) -> St.Words(ws, n, m2, b, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{+w, +rest} Tuple{x, more}:
      +hi = N.fits.le(Nms.n31(), i, 1n+Nat.add(Nv.Wds.length(rest), i),
        Li.le([i, Nv.Wds.length(rest)], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Unit{}, {==}), hf)
      +hne = Equal.trans(Bool, Nat.is_eq(i, k), Nat.is_eq(k, i), False{}, Q.neq.sym(i, k), K.lt.ne(k, i, K.le.lt(k, i, hlt)))
      +hf2 = {(%Equal.sym(Nat, Nat.add(Nv.Wds.length(rest), 1n+i), 1n+Nat.add(Nv.Wds.length(rest), i), K.add.succ(Nv.Wds.length(rest), i)) : {N.fits(Nms.n31(), _) == True{} : Bool}; hf) : {N.fits(Nms.n31(), Nat.add(Nv.Wds.length(rest), 1n+i)) == True{} : Bool}}
      (St.word.put.at(m, b, k, l0, h0, m2, n, w, i, p, hk, hi, hne, x),
       words.put.below(rest, m, b, k, l0, h0, m2, n, 1n+i, p, hk, hf2, K.le.succ(1n+k, i, hlt), more))

def raw.nil.in(+n: Re.Nums, +m2: Mm.Buffers, +b: U32, +i: Nat, h: K.P2(W.In(m2, b, St.At(i)), W.In(m2, b, U32.add(St.At(i), 1)))) ->
  St.Has(n, Nt.Wd.raw{Nil{}}, m2, b, i):
  (in0, in1) = h
  has.raw.nil(n, m2, b, i, in0, in1)

def words.put.set.go(ws: List<&2, Nt.Wd>, k: Nat, +m: Mm.Buffers, +b: U32, +e: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +n: Re.Nums, +w: Nt.Wd, +i: Nat,
  +p: W.Put(m, b, St.At(Nat.add(k, i)), l0, h0, m2),
  +sp: Fr.Space(m2, b, e),
  +fe: {N.fits(Nms.n31(), e) == True{} : Bool},
  +hfk: {N.fits(Nms.n31(), Nat.add(k, i)) == True{} : Bool},
  +hki: Li.Le(1n+Nat.add(k, i), e),
  +hf: {N.fits(Nms.n31(), Nat.add(Nv.Wds.length(ws), i)) == True{} : Bool},
  hr: Re.Is(n, w, l0, h0), h: St.Words(ws, n, m, b, i)) -> St.Words(Nt.Wds.set(ws, k, w), n, m2, b, i):
  match ws k h:
    case Nil{} 0n _:
      ((l0, (h0, (hr, W.puts.there(m, b, St.At(i), l0, h0, m2, St.at.ne.next(i, hfk), p)))), Unit{})
    case Nil{} 1n++j _:
      +hi_lt = Li.le([i, j, e], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hki, Unit{}), {==})
      +ek = K.add.succ(j, i)
      (raw.nil.in(n, m2, b, i, Fr.space.in(m2, b, e, i, sp, hi_lt)),
       words.put.set.go(Nil{}, j, m, b, e, l0, h0, m2, n, w, 1n+i,
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : W.Put(m, b, St.At(_), l0, h0, m2); p),
         sp, fe,
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : {N.fits(Nms.n31(), _) == True{} : Bool}; hfk),
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : Li.Le(1n+_, e); hki),
         N.fits.le(Nms.n31(), 1n+i, e, hi_lt, fe), hr, Unit{}))
    case Con{_, +rest} 0n Tuple{_, more}:
      +hf2 = {(%Equal.sym(Nat, Nat.add(Nv.Wds.length(rest), 1n+i), 1n+Nat.add(Nv.Wds.length(rest), i), K.add.succ(Nv.Wds.length(rest), i)) : {N.fits(Nms.n31(), _) == True{} : Bool}; hf) : {N.fits(Nms.n31(), Nat.add(Nv.Wds.length(rest), 1n+i)) == True{} : Bool}}
      ((l0, (h0, (hr, W.puts.there(m, b, St.At(i), l0, h0, m2, St.at.ne.next(i, hfk), p)))),
       words.put.below(rest, m, b, i, l0, h0, m2, n, 1n+i, p, hfk, hf2, K.le.refl(1n+i), more))
    case Con{+v, +rest} 1n++j Tuple{x, more}:
      +hi = N.fits.le(Nms.n31(), i, 1n+Nat.add(j, i), Li.le([i, j], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Unit{}, {==}), hfk)
      +hne = K.lt.ne(i, 1n+Nat.add(j, i), K.le.lt(i, 1n+Nat.add(j, i), Li.le([i, j], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Unit{}, {==})))
      +ek = K.add.succ(j, i)
      +hf2 = {(%Equal.sym(Nat, Nat.add(Nv.Wds.length(rest), 1n+i), 1n+Nat.add(Nv.Wds.length(rest), i), K.add.succ(Nv.Wds.length(rest), i)) : {N.fits(Nms.n31(), _) == True{} : Bool}; hf) : {N.fits(Nms.n31(), Nat.add(Nv.Wds.length(rest), 1n+i)) == True{} : Bool}}
      (St.word.put.at(m, b, 1n+Nat.add(j, i), l0, h0, m2, n, v, i, p, hfk, hi, hne, x),
       words.put.set.go(rest, j, m, b, e, l0, h0, m2, n, w, 1n+i,
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : W.Put(m, b, St.At(_), l0, h0, m2); p),
         sp, fe,
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : {N.fits(Nms.n31(), _) == True{} : Bool}; hfk),
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : Li.Le(1n+_, e); hki),
         hf2, hr, more))

# The same with a space of e slots
def words.put.space(ws: List<&2, Nt.Wd>, +k: Nat, +m: Mm.Buffers, +b: U32, +e: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +n: Re.Nums, +w: Nt.Wd, +i: Nat,
  +p: W.Put(m, b, St.At(Nat.add(k, i)), l0, h0, m2),
  +sp: Fr.Space(m2, b, e),
  +hki: Li.Le(1n+Nat.add(k, i), e),
  +hf: {N.fits(Nms.n31(), Nat.add(Nv.Wds.length(ws), i)) == True{} : Bool},
  hr: Re.Is(n, w, l0, h0), h: St.Words(ws, n, m, b, i)) -> St.Words(Nt.Wds.set(ws, k, w), n, m2, b, i):
  +fe = Fr.space.fits(m2, b, e, sp)
  +hfk = N.fits.le(Nms.n31(), Nat.add(k, i), e, Li.le([Nat.add(k, i), e], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hki, Unit{}), {==}), fe)
  words.put.set.go(ws, k, m, b, e, l0, h0, m2, n, w, i, p, sp, fe, hfk, hki, hf, hr, h)

# LAW: writing (l0, h0) at At(k + i) updates St.Words(ws, ..., i) to St.Words(Nt.Wds.set(ws, k, w), ..., i)
# Works for BOTH k < len(ws) (overwrite) and k >= len(ws) (pads with Wd.raw{Nil{}} using buffer size q pages).
def words.put.set(ws: List<&2, Nt.Wd>, +k: Nat, +m: Mm.Buffers, +b: U32, +q: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +n: Re.Nums, +w: Nt.Wd, +i: Nat,
  +p: W.Put(m, b, St.At(Nat.add(k, i)), l0, h0, m2),
  +sz: {W.Size(m2, b) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  +fq: {N.fits(Nms.n16(), q) == True{} : Bool},
  +hki: Li.Le(1n+Nat.add(k, i), Q.times2(13n, q)),
  +hf: {N.fits(Nms.n31(), Nat.add(Nv.Wds.length(ws), i)) == True{} : Bool},
  hr: Re.Is(n, w, l0, h0), h: St.Words(ws, n, m, b, i)) -> St.Words(Nt.Wds.set(ws, k, w), n, m2, b, i):
  +e = Q.times2(13n, q)
  words.put.space(ws, k, m, b, e, l0, h0, m2, n, w, i, p, Fr.space.pages(m2, b, e, q, sz, fq, K.le.refl(e)), hki, hf, hr, h)
