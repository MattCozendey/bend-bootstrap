# A read of bytes that no slice writes
# ====================================
#
# Each word that such a read looks at has a byte that is not safe to write, so the word is protected, and the read gives the same after the slice.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32.bend as U
import ../../../Pair/Model/host.bend as H
import ../host.bend as Sh
import ../impl.bend as S
import ../shared/memory.bend as Mm
import ./keep.bend as Kp
import ./up.bend as Up

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Bs() -> Data:
  List<&2, Word(8n)>

# no byte of the range is safe to write
def Closed(-live: H.Live, -a: Nat, -n: Nat) -> Type:
  @+j: Nat -> {Nat.is_lt(j, n) == True{} : Bool} -> {H.Live.safe(live, Nat.add(a, j), 1n) == False{} : Bool}

# Numbers
# -------

def X4(e: Li.E) -> Li.E:
  match e:
    case +x:
      Li.E.a{x, Li.E.a{x, Li.E.a{x, Li.E.a{x, Li.E.k{0n}}}}}

def V(i: Nat) -> Li.E:
  Li.E.v{i}

# the byte k of the word q + i is the byte j of the range
type Spot is Data:
  Spot{k: Nat, j: Nat}

def Spot.good(+a: Nat, +n: Nat, +w: Nat, s: Spot) -> Data:
  match s:
    case Spot{+k, +j}:
      K.P2({Nat.add(Nat.mul(4n, w), k) == Nat.add(a, j) : Nat}, K.P2(Yes(Nat.is_lt(k, 4n)), Yes(Nat.is_lt(j, n))))

def Spot.of(+s: Nat, i: Nat) -> Spot:
  match i:
    case 0n:
      Spot{s, 0n}
    case 1n+p:
      Spot{0n, Nat.sub(Nat.mul(4n, 1n+p), s)}

# a = 4 q + s, and i is one of the c words of the range
def spot(i: Nat, +a: Nat, +n: Nat, +q: Nat, +s: Nat, +c: Nat, +r: Nat, +ea: {a == Nat.add(Nat.mul(4n, q), s) : Nat}, +hs: Yes(Nat.is_le(s, 3n)), +pos: Yes(Nat.is_le(1n, n)),
  +ec: {3n+Nat.add(n, s) == Nat.add(Nat.mul(4n, c), r) : Nat}, +hi: Yes(Nat.is_lt(i, c))) -> Spot.good(a, n, Nat.add(q, i), Spot.of(s, i)):
  match i:
    case 0n:
      ((%Equal.sym(Nat, a, Nat.add(Nat.mul(4n, q), s), ea) : {Nat.add(Nat.mul(4n, Nat.add(q, 0n)), s) == Nat.add(_, 0n) : Nat};
         Li.eq([q, s], Nil{}, Li.E.a{X4(Li.E.a{V(0n), Li.E.k{0n}}), V(1n)}, Li.E.a{Li.E.a{X4(V(0n)), V(1n)}, Li.E.k{0n}}, Unit{}, {==}, {==})),
        (K.le.lt(s, 4n, hs), K.le.lt(0n, n, pos)))
    case 1n++p:
      +j = Nat.sub(Nat.mul(4n, 1n+p), s)
      +ej = {K.le.sub(s, Nat.mul(4n, 1n+p), K.le.trans(s, 3n, Nat.mul(4n, 1n+p), hs,
          Li.le([p], Nil{}, Li.E.k{3n}, X4(Li.E.a{Li.E.k{1n}, V(0n)}), Unit{}, {==}))) : {Nat.add(s, j) == Nat.mul(4n, 1n+p) : Nat}}
      ((%Equal.sym(Nat, a, Nat.add(Nat.mul(4n, q), s), ea) : {Nat.add(Nat.mul(4n, Nat.add(q, 1n+p)), 0n) == Nat.add(_, j) : Nat};
         Li.eq([q, s, p, j], [Li.Two{X4(Li.E.a{Li.E.k{1n}, V(2n)}), Li.E.a{V(1n), V(3n)}}], Li.E.a{X4(Li.E.a{V(0n), Li.E.a{Li.E.k{1n}, V(2n)}}), Li.E.k{0n}}, Li.E.a{Li.E.a{X4(V(0n)), V(1n)}, V(3n)},
           (Equal.sym(Nat, Nat.add(s, j), Nat.mul(4n, 1n+p), ej), Unit{}), {==}, {==})),
        ({==}, K.le.lt(j, n,
          Li.le([s, p, j, n, c, r],
            [Li.Two{Li.E.a{V(0n), V(2n)}, X4(Li.E.a{Li.E.k{1n}, V(1n)})}, Li.Two{Li.E.a{X4(V(4n)), V(5n)}, Li.E.a{Li.E.k{3n}, Li.E.a{V(3n), V(0n)}}},
             Li.Two{X4(Li.E.a{Li.E.k{2n}, V(1n)}), X4(V(4n))}],
            Li.E.a{Li.E.k{1n}, V(2n)}, V(3n),
            ((%ej : Li.Le(Nat.add(s, j), _); K.le.refl(Nat.add(s, j))), ((%ec : Li.Le(_, 3n+Nat.add(n, s)); K.le.refl(3n+Nat.add(n, s))), (Kp.four.le(2n+p, c, K.lt.le(1n+p, c, hi)), Unit{}))), {==}))))

# Words
# -----

def fits.of(+n: Nat, +h: Yes(S.Spirv.input.fits(n))) -> Yes(N.fits(Nu.n32(), n)):
  %K.eq.nat(U32.to_nat(U32.from_nat(n)), n, h) : Yes(N.fits(Nu.n32(), _))
  Na.to.fits(U32.from_nat(n))

def sub.zero(p: Nat) -> {Nat.sub(p, 0n) == p : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+_:
      {==}

def lt.add(a: Nat, +j: Nat, +n: Nat, h: Yes(Nat.is_lt(j, n))) -> Yes(Nat.is_lt(Nat.add(a, j), Nat.add(a, n))):
  match a:
    case 0n:
      h
    case 1n+p:
      lt.add(p, j, n, h)

def lt.drop(a: Nat, +j: Nat, +n: Nat, h: Yes(Nat.is_lt(Nat.add(a, j), Nat.add(a, n)))) -> Yes(Nat.is_lt(j, n)):
  match a:
    case 0n:
      h
    case 1n+p:
      lt.drop(p, j, n, h)

def below(+x: Nat, end: Nat, h: Yes(Nat.is_lt(x, end))) -> Yes(Nat.is_le(x, Nat.sub(end, 1n))):
  match end:
    case 0n:
      K.lt.zero(Yes(Nat.is_le(x, 0n)), x, h)
    case 1n++p:
      (%Equal.sym(Nat, Nat.sub(p, 0n), p, sub.zero(p)) : Yes(Nat.is_le(x, _)); K.lt.le(x, 1n+p, h))

def shut.spot(s: Spot, +live: H.Live, +a: Nat, +n: Nat, +w: Nat, +fits: Yes(N.fits(Nu.n32(), Nat.sub(Nat.add(a, n), 1n))), h: Closed(live, a, n), +g: Spot.good(a, n, w, s)) -> Kp.Shut(live, 0n, 0n, U32.from_nat(w)):
  match s:
    case Spot{+k, +j}:
      (+e, +t) = g
      +hk = K.p2.fst(Yes(Nat.is_lt(k, 4n)), Yes(Nat.is_lt(j, n)), t)
      +hj = K.p2.snd(Yes(Nat.is_lt(k, 4n)), Yes(Nat.is_lt(j, n)), t)
      +le = {(%e : Yes(Nat.is_le(w, _)); Li.le([w, k], Nil{}, V(0n), Li.E.a{X4(V(0n)), V(1n)}, Unit{}, {==})) : Yes(Nat.is_le(w, Nat.add(a, j)))}
      +f = N.fits.le(Nu.n32(), w, Nat.sub(Nat.add(a, n), 1n), K.le.trans(w, Nat.add(a, j), Nat.sub(Nat.add(a, n), 1n), le, below(Nat.add(a, j), Nat.add(a, n), lt.add(a, j, n, hj))), fits)
      Kp.shut.byte(live, 0n, 0n, U32.from_nat(w), k, hk,
        (%Equal.sym(Nat, U32.to_nat(U32.from_nat(w)), w, U.to.from(w, f)) : {H.Live.safe(live, Nat.add(Nat.mul(4n, _), k), 1n) == False{} : Bool};
         %Equal.sym(Nat, Nat.add(Nat.mul(4n, w), k), Nat.add(a, j), e) : {H.Live.safe(live, _, 1n) == False{} : Bool}; h(j)(hj)))

# The first word that differs
# ---------------------------
# A hypothesis for all words is a function, which a proof may use once. So the proof looks for the first word that differs, and uses the hypothesis there.

def Eq(+b: Mm.Buffer, +d: Mm.Buffer, +w: Nat) -> Bool:
  U32.is_eq(U32{Mm.Buffer.word(d, U32.from_nat(w))}, U32{Mm.Buffer.word(b, U32.from_nat(w))})

def First(c: Nat, +b: Mm.Buffer, +d: Mm.Buffer, +q: Nat) -> Maybe<&2, Nat>:
  match c:
    case 0n:
      None{}
    case 1n+p:
      Bool.pick(Maybe<&2, Nat>, Eq(b, d, q), First(p, b, d, 1n+q), Some{q})

def Four(+w: Word(32n), rest: Bs()) -> Bs():
  Con{Sd.Word.low(8n, 8n, Sd.Word.low(16n, 16n, w)), Con{Sd.Word.high(8n, 8n, Sd.Word.low(16n, 16n, w)), Con{Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w)), Con{Sd.Word.high(8n, 8n, Sd.Word.high(16n, 16n, w)), rest}}}}

def bits(u: U32) -> Word(32n):
  match u:
    case U32{w}:
      w

def Alike(-c: Nat, -b: Mm.Buffer, -d: Mm.Buffer, -q: Nat) -> Data:
  {S.Spirv.bytes(c, U32.from_nat(q), d) == S.Spirv.bytes(c, U32.from_nat(q), b) : Bs()}

def alike.if(t: Bool, +p: Nat, +b: Mm.Buffer, +d: Mm.Buffer, +q: Nat, +et: {Eq(b, d, q) == t : Bool}, h: {Bool.pick(Maybe<&2, Nat>, t, First(p, b, d, 1n+q), Some{q}) == None{} : Maybe<&2, Nat>},
  go: {First(p, b, d, 1n+q) == None{} : Maybe<&2, Nat>} -> Alike(p, b, d, 1n+q)) -> Alike(1n+p, b, d, q):
  match t:
    case False{}:
      K.none.some(Nat, Alike(1n+p, b, d, q), q, Equal.sym(Maybe<&2, Nat>, Some{q}, None{}, h))
    case True{}:
      +wb = Mm.Buffer.word(b, U32.from_nat(q))
      +wd = Mm.Buffer.word(d, U32.from_nat(q))
      +rb = S.Spirv.bytes(p, U32.from_nat(1n+q), b)
      +rd = S.Spirv.bytes(p, U32.from_nat(1n+q), d)
      Equal.trans(Bs(), Four(wd, rd), Four(wb, rd), Four(wb, rb),
        Equal.cong(U32, Bs(), u => Four(bits(u), rd), U32{wd}, U32{wb}, U.u32.eq(U32{wd}, U32{wb}, et)),
        Equal.cong(Bs(), Bs(), r => Four(wb, r), rd, rb, go(h)))

def alike(c: Nat, +b: Mm.Buffer, +d: Mm.Buffer, +q: Nat, h: {First(c, b, d, q) == None{} : Maybe<&2, Nat>}) -> Alike(c, b, d, q):
  match c:
    case 0n:
      {==}
    case 1n++p:
      alike.if(Eq(b, d, q), p, b, d, q, {==}, h, g => alike(p, b, d, 1n+q, g))

# where the first one is
def Found(+c: Nat, +b: Mm.Buffer, +d: Mm.Buffer, +q: Nat, +w: Nat) -> Data:
  K.P2({Eq(b, d, w) == False{} : Bool}, K.P2(Yes(Nat.is_le(q, w)), Yes(Nat.is_lt(w, Nat.add(q, c)))))

def found.next(+p: Nat, +b: Mm.Buffer, +d: Mm.Buffer, +q: Nat, +w: Nat, h: Found(p, b, d, 1n+q, w)) -> Found(1n+p, b, d, q, w):
  (e, t) = h
  (+l, r) = t
  (e, (K.le.trans(q, 1n+q, w, K.le.succ(q, q, K.le.refl(q)), l), (%Equal.sym(Nat, Nat.add(q, 1n+p), 1n+Nat.add(q, p), K.add.succ(q, p)) : Yes(Nat.is_lt(w, _)); r)))

def found.if(t: Bool, +p: Nat, +b: Mm.Buffer, +d: Mm.Buffer, +q: Nat, +w: Nat, +et: {Eq(b, d, q) == t : Bool}, h: {Bool.pick(Maybe<&2, Nat>, t, First(p, b, d, 1n+q), Some{q}) == Some{w} : Maybe<&2, Nat>},
  go: {First(p, b, d, 1n+q) == Some{w} : Maybe<&2, Nat>} -> Found(p, b, d, 1n+q, w)) -> Found(1n+p, b, d, q, w):
  match t:
    case True{}:
      found.next(p, b, d, q, w, go(h))
    case False{}:
      %K.some.inj(Nat, q, w, h) : Found(1n+p, b, d, q, _)
      (et, (K.le.refl(q), (%Equal.sym(Nat, Nat.add(q, 1n+p), 1n+Nat.add(q, p), K.add.succ(q, p)) : Yes(Nat.is_lt(q, _)); K.le.lt(q, 1n+Nat.add(q, p), K.le.add(q, p)))))

def found(c: Nat, +b: Mm.Buffer, +d: Mm.Buffer, +q: Nat, +w: Nat, h: {First(c, b, d, q) == Some{w} : Maybe<&2, Nat>}) -> Found(c, b, d, q, w):
  match c:
    case 0n:
      K.none.some(Nat, Found(0n, b, d, q, w), w, h)
    case 1n++p:
      found.if(Eq(b, d, q), p, b, d, q, w, {==}, h, g => found(p, b, d, 1n+q, w, g))

# The read
# --------

# a protected word does not differ
def clash(+live: H.Live, +b: Mm.Buffer, +d: Mm.Buffer, +w: Nat, k: Kp.Same(live, 0n, 0n, b, d), +no: Kp.Shut(live, 0n, 0n, U32.from_nat(w)), +e: {Eq(b, d, w) == False{} : Bool}, -G: Type) -> G:
  +u = U32.from_nat(w)
  K.ft(G, Equal.trans(Bool, True{}, Eq(b, d, w), False{},
    (%Equal.sym(Word(32n), Mm.Buffer.word(d, u), Mm.Buffer.word(b, u), k(u)(no)) : {True{} == U32.is_eq(U32{_}, U32{Mm.Buffer.word(b, u)}) : Bool};
     Equal.sym(Bool, U32.is_eq(U32{Mm.Buffer.word(b, u)}, U32{Mm.Buffer.word(b, u)}), True{}, Q.eq.same(U32{Mm.Buffer.word(b, u)}))), e))

def words.at(+live: H.Live, +a: Nat, +n: Nat, +b: Mm.Buffer, +d: Mm.Buffer, +q: Nat, +s: Nat, +c: Nat, +r: Nat, +w: Nat, +ea: {a == Nat.add(Nat.mul(4n, q), s) : Nat}, +hs: Yes(Nat.is_le(s, 3n)),
  +pos: Yes(Nat.is_le(1n, n)), +ec: {3n+Nat.add(n, s) == Nat.add(Nat.mul(4n, c), r) : Nat}, +fits: Yes(N.fits(Nu.n32(), Nat.sub(Nat.add(a, n), 1n))),
  h: Closed(live, a, n), k: Kp.Same(live, 0n, 0n, b, d), +f: Found(c, b, d, q, w)) -> Alike(c, b, d, q):
  +e = K.p2.fst({Eq(b, d, w) == False{} : Bool}, K.P2(Yes(Nat.is_le(q, w)), Yes(Nat.is_lt(w, Nat.add(q, c)))), f)
  +t = K.p2.snd({Eq(b, d, w) == False{} : Bool}, K.P2(Yes(Nat.is_le(q, w)), Yes(Nat.is_lt(w, Nat.add(q, c)))), f)
  +l = K.p2.fst(Yes(Nat.is_le(q, w)), Yes(Nat.is_lt(w, Nat.add(q, c))), t)
  +u = K.p2.snd(Yes(Nat.is_le(q, w)), Yes(Nat.is_lt(w, Nat.add(q, c))), t)
  +i = Nat.sub(w, q)
  +ei = {K.le.sub(q, w, l) : {Nat.add(q, i) == w : Nat}}
  +hi = {lt.drop(q, i, c, (%Equal.sym(Nat, Nat.add(q, i), w, ei) : Yes(Nat.is_lt(_, Nat.add(q, c))); u)) : Yes(Nat.is_lt(i, c))}
  clash(live, b, d, w, k, shut.spot(Spot.of(s, i), live, a, n, w, fits, h,
    (%ei : Spot.good(a, n, _, Spot.of(s, i)); spot(i, a, n, q, s, c, r, ea, hs, pos, ec, hi))), e, Alike(c, b, d, q))

def words.of(m: Maybe<&2, Nat>, +live: H.Live, +a: Nat, +n: Nat, +b: Mm.Buffer, +d: Mm.Buffer, +q: Nat, +s: Nat, +c: Nat, +r: Nat, +ea: {a == Nat.add(Nat.mul(4n, q), s) : Nat}, +hs: Yes(Nat.is_le(s, 3n)),
  +pos: Yes(Nat.is_le(1n, n)), +ec: {3n+Nat.add(n, s) == Nat.add(Nat.mul(4n, c), r) : Nat}, +fits: Yes(N.fits(Nu.n32(), Nat.sub(Nat.add(a, n), 1n))),
  h: Closed(live, a, n), k: Kp.Same(live, 0n, 0n, b, d), +em: {First(c, b, d, q) == m : Maybe<&2, Nat>}) -> Alike(c, b, d, q):
  match m:
    case None{}:
      alike(c, b, d, q, em)
    case Some{+w}:
      words.at(live, a, n, b, d, q, s, c, r, w, ea, hs, pos, ec, fits, h, k, found(c, b, d, q, w, em))

def Cut(t: Bool, c: Bs(), size: Nat, skip: Nat) -> Maybe<&2, Bs()>:
  Bool.pick(Unit -> Maybe<&2, Bs()>, t, _ => Some{List.drop(&2, Word(8n), List.take(&2, Word(8n), c, size), skip)}, _ => None{})(Unit{})

def cut.is(t: Bool, -c: Bs(), -size: Nat, -skip: Nat, -bs: Bs(), e: {Cut(t, c, size, skip) == Some{bs} : Maybe<&2, Bs()>}) -> Yes(t):
  match t:
    case True{}:
      {==}
    case False{}:
      K.none.some(Bs(), Yes(False{}), bs, e)

def nothing(c: Bs(), k: Nat) -> {List.drop(&2, Word(8n), List.take(&2, Word(8n), c, k), k) == Nil{} : Bs()}:
  match c k:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+_:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      nothing(rest, p)

def flip(+a: Nat, +q: Nat, +s: Nat, e: {a == Nat.add(Nat.mul(q, 4n), s) : Nat}) -> {a == Nat.add(Nat.mul(4n, q), s) : Nat}:
  %Equal.sym(Nat, Nat.mul(4n, q), Nat.mul(q, 4n), Li.mul.flip(4n, q)) : {a == Nat.add(_, s) : Nat}
  e

def Part(+a: Nat, +n: Nat, +b: Mm.Buffer) -> Bs():
  List.drop(&2, Word(8n), List.take(&2, Word(8n), S.Spirv.bytes(Nat.div(3n+Nat.add(n, Nat.mod(a, 4n)), 4n), U32.from_nat(Nat.div(a, 4n)), b), Nat.add(n, Nat.mod(a, 4n))), Nat.mod(a, 4n))

def part.same(n: Nat, +live: H.Live, +a: Nat, +b: Mm.Buffer, +d: Mm.Buffer, +fits: Yes(N.fits(Nu.n32(), Nat.sub(Nat.add(a, n), 1n))), h: Closed(live, a, n), k: Kp.Same(live, 0n, 0n, b, d)) -> {Part(a, n, d) == Part(a, n, b) : Bs()}:
  match n:
    case 0n:
      +s = Nat.mod(a, 4n)
      +q = U32.from_nat(Nat.div(a, 4n))
      +c = Nat.div(3n+s, 4n)
      Equal.trans(Bs(), Part(a, 0n, d), Nil{}, Part(a, 0n, b), nothing(S.Spirv.bytes(c, q, d), s), Equal.sym(Bs(), Part(a, 0n, b), Nil{}, nothing(S.Spirv.bytes(c, q, b), s)))
    case 1n++p:
      +s = Nat.mod(a, 4n)
      +q = Nat.div(a, 4n)
      +size = Nat.add(1n+p, s)
      +c = Nat.div(3n+size, 4n)
      +r = Nat.mod(3n+size, 4n)
      +i = {Dv.divmod.is(a, 3n) : Dv.Is(a, q, 3n, s)}
      +j = {Dv.divmod.is(3n+size, 3n) : Dv.Is(3n+size, c, 3n, r)}
      Equal.cong(Bs(), Bs(), x => List.drop(&2, Word(8n), List.take(&2, Word(8n), x, size), s), S.Spirv.bytes(c, U32.from_nat(q), d), S.Spirv.bytes(c, U32.from_nat(q), b),
        words.of(First(c, b, d, q), live, a, 1n+p, b, d, q, s, c, r, flip(a, q, s, K.p2.fst({a == Nat.add(Nat.mul(q, 4n), s) : Nat}, Yes(Nat.is_le(s, 3n)), i)),
          K.p2.snd({a == Nat.add(Nat.mul(q, 4n), s) : Nat}, Yes(Nat.is_le(s, 3n)), i), K.le.of_zero(p),
          flip(3n+size, c, r, K.p2.fst({3n+size == Nat.add(Nat.mul(c, 4n), r) : Nat}, Yes(Nat.is_le(r, 3n)), j)), fits, h, k, {==}))

# LEMMA: a range with no byte that is safe to write reads the same from a buffer that is not shorter and has the same protected words
def slice(+live: H.Live, +a: Nat, +n: Nat, +b: Mm.Buffer, +d: Mm.Buffer, +bs: Bs(), +le: Up.Longer(b, d), k: Kp.Same(live, 0n, 0n, b, d), h: Closed(live, a, n), +e: {Sh.Spirv.slice(a, n, b) == Some{bs} : Maybe<&2, Bs()>}) ->
  {Sh.Spirv.slice(a, n, d) == Some{bs} : Maybe<&2, Bs()>}:
  +end = Nat.add(a, n)
  +size = Nat.add(n, Nat.mod(a, 4n))
  +skip = Nat.mod(a, 4n)
  +zb = Nat.mul(4n, U32.to_nat(Mm.Buffer.size(b)))
  +zd = Nat.mul(4n, U32.to_nat(Mm.Buffer.size(d)))
  +fit = S.Spirv.input.fits(Nat.sub(end, 1n))
  +cb = S.Spirv.bytes(Nat.div(3n+size, 4n), U32.from_nat(Nat.div(a, 4n)), b)
  +cd = S.Spirv.bytes(Nat.div(3n+size, 4n), U32.from_nat(Nat.div(a, 4n)), d)
  +ob = {cut.is(Bool.and(Nat.is_le(end, zb), fit), cb, size, skip, bs, e) : Yes(Bool.and(Nat.is_le(end, zb), fit))}
  +hf = {K.and.r(Nat.is_le(end, zb), fit, ob) : Yes(fit)}
  +od = {K.and.i(Nat.is_le(end, zd), fit, K.le.trans(end, zb, zd, K.and.l(Nat.is_le(end, zb), fit, ob), Kp.four.le(U32.to_nat(Mm.Buffer.size(b)), U32.to_nat(Mm.Buffer.size(d)), le)), hf) : Yes(Bool.and(Nat.is_le(end, zd), fit))}
  %Equal.sym(Bool, Bool.and(Nat.is_le(end, zd), fit), True{}, od) : {Cut(_, cd, size, skip) == Some{bs} : Maybe<&2, Bs()>}
  %Equal.sym(Bs(), Part(a, n, d), Part(a, n, b), part.same(n, live, a, b, d, fits.of(Nat.sub(end, 1n), hf), h, k)) : {Some{_} == Some{bs} : Maybe<&2, Bs()>}
  (%ob : {Cut(_, cb, size, skip) == Some{bs} : Maybe<&2, Bs()>}; e)
