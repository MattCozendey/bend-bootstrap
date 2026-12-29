# Link: loads and bytes
# =====================
#
# When Native gives the word of a cell or a byte of the host, the code pushes it.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./compare.bend as Cm
import ./place.bend as Pc
import ./sim_op.bend as Op
import ./good.bend as Go
import ./steps.bend as Ps
import ./state.bend as Sa
import ./sim_read.bend as Sr
import ./ops_tag.bend as Ot
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/memw.bend as Mw
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/code.bend as C
import ../../Model/shared/shared/syntax.bend as Sx

# Loads
# -----

def low.is(-n: Nu.Nums, -x: Nt.Wd, -hx: U32, -lx: U32, -a: Nat, w: Re.Whole(n, x, hx, lx), e: {Re.Lw(n, x) == Em.Eight(a) : U32}) -> {lx == Em.Eight(a) : U32}:
  (_, q) = w
  (_, b) = q
  Equal.trans(U32, lx, Re.Lw(n, x), Em.Eight(a), b, e)

# the word i of the cell at the word x
def load(x: Nt.Wd, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +r: Pc.Ready(p), +w: Nt.Wd, +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Mem.load(m, pages, x, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +uw1669}:
      Sr.load.adr(p, a, i, ps, st, h, l, hx, lx, r, w, hp, ws, m, gs, pages, few, s, low.is(Pc.Pl.n(p), Nt.Wd.ptr{t, d, a, uw1669}, hx, lx, a, rx, Ot.cell.lo(t, d, a, uw1669, Pc.Pl.n(p))), e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.adr{+a}:
      Sr.load.adr(p, a, i, ps, st, h, l, hx, lx, r, w, hp, ws, m, gs, pages, few, s, low.is(Pc.Pl.n(p), Nt.Wd.adr{a}, hx, lx, a, rx, {==}), e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)

# Bytes
# -----

# the byte i of a word whose bytes from j on are bs
def bytes.get(bs: Re.Bs(), i: Nat, +j: Nat, +v: Word(64n), +b: Word(8n), h: Re.Bytes(bs, j, v), e: {List.get(&2, Word(8n), bs, i) == Some{b} : Maybe<&2, Word(8n)>}) -> {Mw.nth(Nat.add(i, j), 8n, v) == b : Word(8n)}:
  match bs i:
    case Nil{} +i0:
      K.none.some(Word(8n), {Mw.nth(Nat.add(i0, j), 8n, v) == b : Word(8n)}, b, e)
    case Con{+c, _} 0n:
      (a, _) = h
      Equal.trans(Word(8n), Mw.nth(j, 8n, v), c, b, a, K.some.inj(Word(8n), c, b, e))
    case Con{_, +rest} 1n++k:
      (_, d) = h
      %K.add.succ(k, j) : {Mw.nth(_, 8n, v) == b : Word(8n)}
      bytes.get(rest, k, 1n+j, v, b, d, e)

def raw.at(m: Maybe<&2, Word(8n)>, +bs: Re.Bs(), +i: Nat, -w: Nt.Wd, +v: Word(64n), h: Re.Bytes(bs, 0n, v), +em: {List.get(&2, Word(8n), bs, i) == m : Maybe<&2, Word(8n)>}, e: {Maybe.map(&2, Word(8n), Nt.Wd, b => Nt.Wd.word{8n, b}, m) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}:
  match m:
    case Some{+b}:
      %K.add.zero(i) : {Some{Nt.Wd.word{8n, Mw.nth(_, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}
      %Equal.sym(Word(8n), Mw.nth(Nat.add(i, 0n), 8n, v), b, bytes.get(bs, i, 0n, v, b, h, em)) : {Some{Nt.Wd.word{8n, _}} == Some{w} : Maybe<&2, Nt.Wd>}
      e
    case None{}:
      K.none.some(Nt.Wd, {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)

# what Native reads: the byte i of a word of bytes
def raw.is(g: Nt.Wd, +i: Nat, -w: Nt.Wd, -n: Nu.Nums, +v: Word(64n), h: Re.Is(n, g, H.hi(v), H.lo(v)), e: {Nt.Raw.get(Some{g}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}:
  match g:
    case Nt.Wd.ptr{_, _, _, _}:
      K.none.some(Nt.Wd, {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.raw{+bs}:
      (_, q) = h
      raw.at(List.get(&2, Word(8n), bs, i), bs, i, w, v, (%H.eta(v) : Re.Bytes(bs, 0n, _); q : Re.Bytes(bs, 0n, v)), {==}, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)

# the code after the two words of Nt.Exp.byte
def Byte.put(ps: Pc.Is()) -> Pc.Is():
  Em.Put.add(Em.Put.wrap(Con{Em.Instr.load8{}, Em.I64(3344, 0, Em.Put.or(ps))}))

def byte.low(+b0: Bool, +b1: Bool, +b2: Bool, +a: Nat, +b: Nat, +c: Nat, +fb: {N.fits(32n, b) == True{} : Bool}, +fc: {N.fits(32n, c) == True{} : Bool}, +f: {N.fits(32n, A.Addr(b0, b1, b2, a)) == True{} : Bool}, +es: {Nat.add(c, Q.times2(3n, b)) == A.Addr(b0, b1, b2, a) : Nat}) ->
  {U32.add(Op.Al(b), U32.from_nat(c)) == U32.from_nat(A.Addr(b0, b1, b2, a)) : U32}:
  +n = A.Addr(b0, b1, b2, a)
  +hi = H.plus(Op.Ah(b), 0, H.carry(Op.Al(b), U32.from_nat(c)))
  +lo = U32.add(Op.Al(b), U32.from_nat(c))
  K.p2.snd({hi == 0 : U32}, {lo == U.U(n) : U32}, H.inj(hi, lo, 0, U.U(n), Op.to.num(n, H.W64(hi, lo), f,
    (%es : {H.W64(hi, lo) == N.from(64n, _) : Word(64n)}; %K.add.comm(Q.times2(3n, b), c) : {H.W64(hi, lo) == N.from(64n, _) : Word(64n)};
     Op.sum(Op.Ah(b), Op.Al(b), Q.times2(3n, b), 0, U32.from_nat(c), c, Op.eight(b, fb), Op.num(c, fc))
     : {H.W64(hi, lo) == N.from(64n, n) : Word(64n)}))))

def byte.run(+p: Pc.Pl, +b0: Bool, +b1: Bool, +b2: Bool, +a: Nat, +b: Nat, +c: Nat, +x: Word(8n), +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +fb: {N.fits(32n, b) == True{} : Bool}, +fc: {N.fits(32n, c) == True{} : Bool},
  +es: {Nat.add(c, Q.times2(3n, b)) == A.Addr(b0, b1, b2, a) : Nat}, +few: A.Few(Ps.Pl.pages(p)), +has: A.Has(Ps.Pl.pages(p), a), +eb: {Ps.Byte.at(p, b0, b1, b2, a) == x : Word(8n)}) ->
  Pc.Runs(p, Byte.put(ps), Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{Op.Ah(b), Op.Al(b)}, st}}, h, l, ps, Con{Fg.El.w{3344, Ms.Byte(x)}, st}):
  +f = Ms.has.byte(b0, b1, b2, Ps.Pl.pages(p), a, few, has)
  +ys = {Em.I64(3344, 0, Em.Put.or(ps)) : Pc.Is()}
  +xs = {Con{Em.Instr.load8{}, ys} : Pc.Is()}
  +n = A.Addr(b0, b1, b2, a)
  Pc.then(p, Byte.put(ps), Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{Op.Ah(b), Op.Al(b)}, st}}, h, l, xs, Con{Fg.El.u{U32.from_nat(n)}, st}, ps, Con{Fg.El.w{3344, Ms.Byte(x)}, st},
    (%byte.low(b0, b1, b2, a, b, c, fb, fc, f, es) : Pc.Runs(p, Byte.put(ps), Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{Op.Ah(b), Op.Al(b)}, st}}, h, l, xs, Con{Fg.El.u{_}, st});
     Pc.frag(p, Byte.put(ps), xs, [Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}, Fg.Fr.as{C.As.op{C.Op.wrap{}}}], Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{Op.Ah(b), Op.Al(b)}, st}}, h, l, Con{Fg.El.u{U32.add(Op.Al(b), U32.from_nat(c))}, st}, h, l, r, {==}, {==})
     : Pc.Runs(p, Byte.put(ps), Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{Op.Ah(b), Op.Al(b)}, st}}, h, l, xs, Con{Fg.El.u{U32.from_nat(n)}, st})),
    h2 => l2 => Pc.then(p, xs, Con{Fg.El.u{U32.from_nat(n)}, st}, h2, l2, ys, Con{Fg.El.w{0, Ms.Byte(x)}, st}, ps, Con{Fg.El.w{3344, Ms.Byte(x)}, st},
      Ps.load8(p, b0, b1, b2, a, x, ys, st, h2, l2, few, has, eb),
      h3 => l3 => (%H.u32.or.zero(Ms.Byte(x)) : Pc.Runs(p, ys, Con{Fg.El.w{0, Ms.Byte(x)}, st}, h3, l3, ps, Con{Fg.El.w{3344, _}, st});
        Pc.frag(p, ys, ps, [Fg.Fr.as{C.As.i64{3344, 0}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.or{}}}}], Con{Fg.El.w{0, Ms.Byte(x)}, st}, h3, l3, Con{Fg.El.w{3344, U32.or(Ms.Byte(x), 0)}, st}, h3, l3, r, {==}, {==})
        : Pc.Runs(p, ys, Con{Fg.El.w{0, Ms.Byte(x)}, st}, h3, l3, ps, Con{Fg.El.w{3344, Ms.Byte(x)}, st}))))

# the byte as a part of its word
def byte.at(p: Pc.Pl, -b0: Bool, -b1: Bool, -b2: Bool, -j: Nat) -> {Ps.Byte.at(p, b0, b1, b2, j) == Mw.nth(Mw.place(b0, b1, b2), 8n, Ps.Pl.word(p, j)) : Word(8n)}:
  match p:
    case Pc.Pl{_, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def byte.bits(+b0: Bool, +b1: Bool, +b2: Bool, +p: Pc.Pl, +a: Nat, +b: Nat, +c: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +w: Nt.Wd, +fb: {N.fits(32n, b) == True{} : Bool}, +fc: {N.fits(32n, c) == True{} : Bool}, +few: A.Few(Ps.Pl.pages(p)), +has: A.Has(Ps.Pl.pages(p), a), +es: {Nat.add(c, Q.times2(3n, b)) == A.Addr(b0, b1, b2, a) : Nat}, +e: {Some{Nt.Wd.word{8n, Mw.nth(Mw.place(b0, b1, b2), 8n, Ps.Pl.word(p, a))}} == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{Op.Ah(b), Op.Al(b)}, st}}, h, l, ps, st, w):
  +x = Mw.nth(Mw.place(b0, b1, b2), 8n, Ps.Pl.word(p, a))
  %K.some.inj(Nt.Wd, Nt.Wd.word{8n, x}, w, e) : Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{Op.Ah(b), Op.Al(b)}, st}}, h, l, ps, st, _)
  (3344, (Ms.Byte(x), ((({==}, Unit{}), ({==}, {==})), byte.run(p, b0, b1, b2, a, b, c, x, ps, st, h, l, r, fb, fc, es, few, has, byte.at(p, b0, b1, b2, a)))))

# the byte i of the word a
def byte.nth(i: Nat, +p: Pc.Pl, +a: Nat, +b: Nat, +c: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +w: Nt.Wd, +fb: {N.fits(32n, b) == True{} : Bool}, +fc: {N.fits(32n, c) == True{} : Bool}, +few: A.Few(Ps.Pl.pages(p)), +has: A.Has(Ps.Pl.pages(p), a), +es: {Nat.add(c, Q.times2(3n, b)) == Nat.add(i, Q.times2(3n, a)) : Nat}, +e: {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, Ps.Pl.word(p, a))}} == Some{w} : Maybe<&2, Nt.Wd>}, +li: {Nat.is_lt(i, 8n) == True{} : Bool}) -> Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{Op.Ah(b), Op.Al(b)}, st}}, h, l, ps, st, w):
  match i:
    case 0n:
      byte.bits(False{}, False{}, False{}, p, a, b, c, ps, st, h, l, r, w, fb, fc, few, has, es, e)
    case 1n:
      byte.bits(True{}, False{}, False{}, p, a, b, c, ps, st, h, l, r, w, fb, fc, few, has, es, e)
    case 2n:
      byte.bits(False{}, True{}, False{}, p, a, b, c, ps, st, h, l, r, w, fb, fc, few, has, es, e)
    case 3n:
      byte.bits(True{}, True{}, False{}, p, a, b, c, ps, st, h, l, r, w, fb, fc, few, has, es, e)
    case 4n:
      byte.bits(False{}, False{}, True{}, p, a, b, c, ps, st, h, l, r, w, fb, fc, few, has, es, e)
    case 5n:
      byte.bits(True{}, False{}, True{}, p, a, b, c, ps, st, h, l, r, w, fb, fc, few, has, es, e)
    case 6n:
      byte.bits(False{}, True{}, True{}, p, a, b, c, ps, st, h, l, r, w, fb, fc, few, has, es, e)
    case 7n:
      byte.bits(True{}, True{}, True{}, p, a, b, c, ps, st, h, l, r, w, fb, fc, few, has, es, e)
    case 8n++j:
      K.lt.zero(Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{Op.Ah(b), Op.Al(b)}, st}}, h, l, ps, st, w), j, li)

def byte.if(b: Bool, -m: Sa.Wds(), -a: Nat, -i: Nat, -w: Nt.Wd, e: {Nt.Raw.get(Nt.Mem.load.if(b, m, a), i) == Some{w} : Maybe<&2, Nt.Wd>}) -> K.P2({b == True{} : Bool}, {Nt.Raw.get(Some{Nt.Mem.get(m, a)}, i) == Some{w} : Maybe<&2, Nt.Wd>}):
  match b:
    case True{}:
      ({==}, e)
    case False{}:
      K.none.some(Nt.Wd, K.P2({False{} == True{} : Bool}, {Nt.Raw.get(Some{Nt.Mem.get(m, a)}, i) == Some{w} : Maybe<&2, Nt.Wd>}), w, e)

# the byte i of the word a, when the byte c after the address b is there
def byte.place(pl: Nt.Place, +p: Pc.Pl, +b: Nat, +c: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +w: Nt.Wd, +fb: {N.fits(32n, b) == True{} : Bool}, +fc: {N.fits(32n, c) == True{} : Bool}, +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +ep: {Nt.Place.of(c, b) == pl : Nt.Place}, +e: {Nt.Mem.byte(m, pages, pl) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{Op.Ah(b), Op.Al(b)}, st}}, h, l, ps, st, w):
  match pl:
    case Nt.Place{+a, +i}:
      +n = Pc.Pl.n(p)
      +v = Ps.Pl.word(p, a)
      +ee = {e : {Nt.Raw.get(Nt.Mem.load.if(Nt.Mem.has(a, pages), m, a), i) == Some{w} : Maybe<&2, Nt.Wd>}}
      +q = {byte.if(Nt.Mem.has(a, pages), m, a, i, w, ee) : K.P2({Nt.Mem.has(a, pages) == True{} : Bool}, {Nt.Raw.get(Some{Nt.Mem.get(m, a)}, i) == Some{w} : Maybe<&2, Nt.Wd>})}
      +ha = {(%Sr.has.eq(a, pages) : {_ == True{} : Bool}; K.p2.fst({Nt.Mem.has(a, pages) == True{} : Bool}, {Nt.Raw.get(Some{Nt.Mem.get(m, a)}, i) == Some{w} : Maybe<&2, Nt.Wd>}, q) : A.Has(pages, a)) : A.Has(pages, a)}
      +eg = Sa.sees.pages(p, hp, ws, m, gs, pages, s)
      byte.nth(i, p, a, b, c, ps, st, h, l, r, w, fb, fc, (%Equal.sym(Nat, Ps.Pl.pages(p), pages, eg) : A.Few(_); few : A.Few(Ps.Pl.pages(p))), (%Equal.sym(Nat, Ps.Pl.pages(p), pages, eg) : A.Has(_, a); ha : A.Has(Ps.Pl.pages(p), a)),
        (%ep : {Nat.add(c, Q.times2(3n, b)) == Nat.add(Op.Place.rest(_), Q.times2(3n, Op.Place.word(_))) : Nat}; Op.place.sum(c, b) : {Nat.add(c, Q.times2(3n, b)) == Nat.add(i, Q.times2(3n, a)) : Nat}),
        raw.is(Nt.Mem.get(m, a), i, w, n, v, Sa.sees.word(p, hp, ws, m, gs, pages, a, s), K.p2.snd({Nt.Mem.has(a, pages) == True{} : Bool}, {Nt.Raw.get(Some{Nt.Mem.get(m, a)}, i) == Some{w} : Maybe<&2, Nt.Wd>}, q)),
        (%ep : {Nat.is_lt(Op.Place.rest(_), 8n) == True{} : Bool}; Op.place.few(c, b) : {Nat.is_lt(i, 8n) == True{} : Bool}))

def byte.of(+b: Nat, +c: Nat, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +hy: U32, +ly: U32, +r: Pc.Ready(p), +w: Nt.Wd, +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{b}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), Nt.Wd.num{c}, hy, ly), +e: {Nt.Mem.byte(m, pages, Nt.Place.of(c, b)) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w):
  (+ox, +qx) = rx
  (+oy, +qy) = ry
  Go.one(x => y => Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x, y}, st}}, h, l, ps, st, w), hx, lx, Op.Ah(b), Op.Al(b), qx,
    Go.one(x => y => Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{x, y}, Con{Fg.El.w{Op.Ah(b), Op.Al(b)}, st}}, h, l, ps, st, w), hy, ly, 0, U32.from_nat(c), qy,
      byte.place(Nt.Place.of(c, b), p, b, c, ps, st, h, l, r, w, Cm.adr.fits(b, Pc.Pl.n(p), ox), Cm.num.fits(c, Pc.Pl.n(p), oy), hp, ws, m, gs, pages, few, s, {==}, e)))

def byte.y(y: Nt.Wd, +b: Nat, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +hy: U32, +ly: U32, +r: Pc.Ready(p), +w: Nt.Wd, +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.adr{b}, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Exp.byte.run(m, pages, Some{Nt.Wd.adr{b}}, Some{y}) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w):
  match y:
    case Nt.Wd.ptr{_, _, _, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.num{+c}:
      byte.of(b, c, p, ps, st, h, l, hx, lx, hy, ly, r, w, hp, ws, m, gs, pages, few, s, rx, ry, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)

# the byte y after the address x
def byte(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +hy: U32, +ly: U32, +r: Pc.Ready(p), +w: Nt.Wd, +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Exp.byte.run(m, pages, Some{x}, Some{y}) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w):
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.adr{+a}:
      byte.y(y, a, p, ps, st, h, l, hx, lx, hy, ly, r, w, hp, ws, m, gs, pages, few, s, rx, ry, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
