# What a code sees of the buffers
# ===============================
#
# A Mm.Buffers has more than its words: marks, and trees that may differ for the same words. A picture has only the sizes and the words of the four buffers. LAW: a code that uses only these buffers does the same on the picture
# (Pic.run) as on the buffers (run). So buffers with the same picture are the same for it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../impl.bend as Sh
import ../../Machine/proofs/writes.bend as W
import ./meaning.bend as Me

def MU() -> Data:
  Maybe<&2, U32>

def Ws() -> Data:
  List<&2, MU()>

type Pic is Data:
  Pic.none{}
  Pic.some{size: U32, ws: Ws()}

type Pics is Data:
  Pics{p0: Pic, p1: Pic, p2: Pic, p3: Pic}

# Words
# -----

# the first n words, from the last one on
def Words(n: Nat, +d: Mm.Buffer) -> Ws():
  match n:
    case 0n:
      Nil{}
    case 1n+(+p):
      Con{Me.Read.of(d, Gr.U(p)), Words(p, d)}

def Look(n: Nat, ws: Ws(), +i: Nat) -> MU():
  match n ws:
    case 1n+(+p) Con{x, r}:
      Bool.pick(MU(), Nat.is_eq(i, p), x, Look(p, r, i))
    case _ _:
      None{}

def Change(n: Nat, ws: Ws(), +i: Nat, +x: MU()) -> Ws():
  match n ws:
    case 1n+(+p) Con{+y, +r}:
      Bool.pick(Ws(), Nat.is_eq(i, p), Con{x, r}, Con{y, Change(p, r, i, x)})
    case _ _:
      Nil{}

def look.if(b: Bool, +p: Nat, +d: Mm.Buffer, +i: Nat, q: {Nat.is_eq(i, p) == b : Bool}, l: {Nat.is_lt(i, 1n+p) == True{} : Bool}, ih: {Nat.is_lt(i, p) == True{} : Bool} -> {Look(p, Words(p, d), i) == Me.Read.of(d, Gr.U(i)) : MU()}) ->
  {Bool.pick(MU(), b, Me.Read.of(d, Gr.U(p)), Look(p, Words(p, d), i)) == Me.Read.of(d, Gr.U(i)) : MU()}:
  match b:
    case True{}:
      Equal.cong(Nat, MU(), z => Me.Read.of(d, Gr.U(z)), p, i, Equal.sym(Nat, i, p, K.eq.nat(i, p, q)))
    case False{}:
      ih(K.lt.before(i, p, l, q))

def look(n: Nat, +d: Mm.Buffer, +i: Nat, +l: {Nat.is_lt(i, n) == True{} : Bool}) -> {Look(n, Words(n, d), i) == Me.Read.of(d, Gr.U(i)) : MU()}:
  match n:
    case 0n:
      K.lt.zero({None{} == Me.Read.of(d, Gr.U(i)) : MU()}, i, l)
    case 1n+(+p):
      look.if(Nat.is_eq(i, p), p, d, i, {==}, l, g => look(p, d, i, g))

def Fits(+n: Nat) -> Data:
  {N.fits(Nu.n32(), n) == True{} : Bool}

def fits.size(+n: U32) -> Fits(U32.to_nat(n)):
  Equal.trans(Bool, N.fits(Nu.n32(), U32.to_nat(n)), Nat.is_eq(U32.to_nat(n), U32.to_nat(n)), True{}, Equal.sym(Bool, Nat.is_eq(U32.to_nat(n), U32.to_nat(n)), N.fits(Nu.n32(), U32.to_nat(n)), Equal.cong(U32, Bool, z => Nat.is_eq(U32.to_nat(z), U32.to_nat(n)), n, Gr.U(U32.to_nat(n)), Dv.U32.nat(n))), K.eq.refl(U32.to_nat(n)))

# two numbers that are not the same are not the same words
def not.same.if(b: Bool, +p: Nat, +i: U32, +f: Fits(p), +n: {Nat.is_eq(U32.to_nat(i), p) == False{} : Bool}, q: {U32.is_eq(Gr.U(p), i) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.trans(Bool, True{}, Nat.is_eq(U32.to_nat(i), p), False{}, Equal.sym(Bool, Nat.is_eq(U32.to_nat(i), p), True{}, (%Q.eq.of(Gr.U(p), i, q) : {Nat.is_eq(U32.to_nat(_), p) == True{} : Bool}; %Equal.sym(Nat, U32.to_nat(Gr.U(p)), p, N.fits.eq(Nu.n32(), p, f)) : {Nat.is_eq(_, p) == True{} : Bool}; K.eq.refl(p))), n)
    case False{}:
      {==}

def not.same(+p: Nat, +i: U32, +f: Fits(p), +n: {Nat.is_eq(U32.to_nat(i), p) == False{} : Bool}) -> {U32.is_eq(Gr.U(p), i) == False{} : Bool}:
  not.same.if(U32.is_eq(Gr.U(p), i), p, i, f, n, {==})

def Put(+d: Mm.Buffer, +i: U32, +x: U32) -> Mm.Buffer:
  Mm.Buffer.with_word(d, i, Me.Word.of(x))

def after.no(a: Nat, b: Nat, l: {Nat.is_le(1n+a, b) == True{} : Bool}) -> {Nat.is_eq(b, a) == False{} : Bool}:
  match a b:
    case 0n 1n+_:
      {==}
    case 1n+(+p) 1n+(+q):
      after.no(p, q, l)
    case 0n 0n:
      K.ff({Nat.is_eq(0n, 0n) == False{} : Bool}, l)
    case 1n+(+p) 0n:
      K.ff({Nat.is_eq(0n, 1n+p) == False{} : Bool}, l)

# words before the one that is new
def set.past(n: Nat, +d: Mm.Buffer, +i: U32, +x: U32, +f: Fits(n), +l: {Nat.is_le(n, U32.to_nat(i)) == True{} : Bool}) -> {Words(n, Put(d, i, x)) == Words(n, d) : Ws()}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +g = {N.fits.pred(Nu.n32(), p, f) : Fits(p)}
      %Equal.sym(MU(), Me.Read.of(Put(d, i, x), Gr.U(p)), Me.Read.of(d, Gr.U(p)), W.word.other(d, i, x, Gr.U(p), not.same(p, i, g, after.no(p, U32.to_nat(i), l)))) : {Con{_, Words(p, Put(d, i, x))} == Con{Me.Read.of(d, Gr.U(p)), Words(p, d)} : Ws()}
      Equal.cong(Ws(), Ws(), z => Con{Me.Read.of(d, Gr.U(p)), z}, Words(p, Put(d, i, x)), Words(p, d), set.past(p, d, i, x, g, K.le.trans(p, 1n+p, U32.to_nat(i), K.le.succ(p, p, K.le.refl(p)), l)))

def set.if(b: Bool, +p: Nat, +d: Mm.Buffer, +i: U32, +x: U32, +g: Fits(p), +q: {Nat.is_eq(U32.to_nat(i), p) == b : Bool}, +h: {Me.Has(d, i) == True{} : Bool}, ih: {Words(p, Put(d, i, x)) == Change(p, Words(p, d), U32.to_nat(i), Some{x}) : Ws()}) ->
  {Con{Me.Read.of(Put(d, i, x), Gr.U(p)), Words(p, Put(d, i, x))} == Bool.pick(Ws(), b, Con{Some{x}, Words(p, d)}, Con{Me.Read.of(d, Gr.U(p)), Change(p, Words(p, d), U32.to_nat(i), Some{x})}) : Ws()}:
  match b:
    case True{}:
      +e = {K.eq.nat(U32.to_nat(i), p, q) : {U32.to_nat(i) == p : Nat}}
      %Equal.sym(Ws(), Words(p, Put(d, i, x)), Words(p, d), set.past(p, d, i, x, g, (%Equal.sym(Nat, U32.to_nat(i), p, e) : {Nat.is_le(p, _) == True{} : Bool}; K.le.refl(p)))) : {Con{Me.Read.of(Put(d, i, x), Gr.U(p)), _} == Con{Some{x}, Words(p, d)} : Ws()}
      Equal.cong(MU(), Ws(), z => Con{z, Words(p, d)}, Me.Read.of(Put(d, i, x), Gr.U(p)), Some{x}, (%e : {Me.Read.of(Put(d, i, x), Gr.U(_)) == Some{x} : MU()}; %Dv.U32.nat(i) : {Me.Read.of(Put(d, i, x), _) == Some{x} : MU()}; W.word.same(d, i, x, h)))
    case False{}:
      %Equal.sym(MU(), Me.Read.of(Put(d, i, x), Gr.U(p)), Me.Read.of(d, Gr.U(p)), W.word.other(d, i, x, Gr.U(p), not.same(p, i, g, q))) : {Con{_, Words(p, Put(d, i, x))} == Con{Me.Read.of(d, Gr.U(p)), Change(p, Words(p, d), U32.to_nat(i), Some{x})} : Ws()}
      Equal.cong(Ws(), Ws(), z => Con{Me.Read.of(d, Gr.U(p)), z}, Words(p, Put(d, i, x)), Change(p, Words(p, d), U32.to_nat(i), Some{x}), ih)

def set(n: Nat, +d: Mm.Buffer, +i: U32, +x: U32, +f: Fits(n), +h: {Me.Has(d, i) == True{} : Bool}) -> {Words(n, Put(d, i, x)) == Change(n, Words(n, d), U32.to_nat(i), Some{x}) : Ws()}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +g = {N.fits.pred(Nu.n32(), p, f) : Fits(p)}
      set.if(Nat.is_eq(U32.to_nat(i), p), p, d, i, x, g, {==}, h, set(p, d, i, x, g, h))

# One buffer
# ----------

def Pic.of(a: Maybe<&2, Mm.Buffer>) -> Pic:
  match a:
    case None{}:
      Pic.none{}
    case Some{+d}:
      Pic.some{Mm.Buffer.size(d), Words(U32.to_nat(Mm.Buffer.size(d)), d)}

def There(+n: U32, +i: U32) -> Bool:
  U32.is_lt(i, 1073741824) && U32.is_lt(i, n)

def Pic.read(q: Pic, +i: U32) -> MU():
  match q:
    case Pic.none{}:
      None{}
    case Pic.some{+n, +ws}:
      Bool.pick(MU(), There(n, i), Look(U32.to_nat(n), ws, U32.to_nat(i)), None{})

def Pic.write(q: Pic, +i: U32, +x: U32) -> Maybe<&2, Pic>:
  match q:
    case Pic.none{}:
      None{}
    case Pic.some{+n, +ws}:
      Bool.pick(Maybe<&2, Pic>, There(n, i), Some{Pic.some{n, Change(U32.to_nat(n), ws, U32.to_nat(i), Some{x})}}, None{})

def read.if(b: Bool, +d: Mm.Buffer, +i: U32, +q: {There(Mm.Buffer.size(d), i) == b : Bool}) -> {Bool.pick(MU(), b, Look(U32.to_nat(Mm.Buffer.size(d)), Words(U32.to_nat(Mm.Buffer.size(d)), d), U32.to_nat(i)), None{}) == Me.Read.of(d, i) : MU()}:
  match b:
    case True{}:
      Equal.trans(MU(), Look(U32.to_nat(Mm.Buffer.size(d)), Words(U32.to_nat(Mm.Buffer.size(d)), d), U32.to_nat(i)), Me.Read.of(d, Gr.U(U32.to_nat(i))), Me.Read.of(d, i),
        look(U32.to_nat(Mm.Buffer.size(d)), d, U32.to_nat(i), Q.lt.nat(i, Mm.Buffer.size(d), K.and.r(U32.is_lt(i, 1073741824), U32.is_lt(i, Mm.Buffer.size(d)), q))), Equal.cong(U32, MU(), z => Me.Read.of(d, z), Gr.U(U32.to_nat(i)), i, Equal.sym(U32, i, Gr.U(U32.to_nat(i)), Dv.U32.nat(i))))
    case False{}:
      Equal.sym(MU(), Me.Read.of(d, i), None{}, Equal.cong(Bool, MU(), z => Bool.pick(MU(), z, Some{U32{Mm.Buffer.word(d, i)}}, None{}), Me.Has(d, i), False{}, q))

def pic.read(a: Maybe<&2, Mm.Buffer>, +i: U32) -> {Pic.read(Pic.of(a), i) == W.Read.at(a, i) : MU()}:
  match a:
    case None{}:
      {==}
    case Some{+d}:
      read.if(There(Mm.Buffer.size(d), i), d, i, {==})

def write.if(b: Bool, +d: Mm.Buffer, +i: U32, +x: U32, +q: {There(Mm.Buffer.size(d), i) == b : Bool}) ->
  {Bool.pick(Maybe<&2, Pic>, b, Some{Pic.some{Mm.Buffer.size(d), Change(U32.to_nat(Mm.Buffer.size(d)), Words(U32.to_nat(Mm.Buffer.size(d)), d), U32.to_nat(i), Some{x})}}, None{}) == Bool.pick(Maybe<&2, Pic>, b, Some{Pic.of(Some{Put(d, i, x)})}, None{}) : Maybe<&2, Pic>}:
  match b:
    case True{}:
      %Equal.sym(U32, Mm.Buffer.size(Put(d, i, x)), Mm.Buffer.size(d), W.word.size(d, i, x)) : {Some{Pic.some{Mm.Buffer.size(d), Change(U32.to_nat(Mm.Buffer.size(d)), Words(U32.to_nat(Mm.Buffer.size(d)), d), U32.to_nat(i), Some{x})}} == Some{Pic.some{_, Words(U32.to_nat(_), Put(d, i, x))}} : Maybe<&2, Pic>}
      Equal.cong(Ws(), Maybe<&2, Pic>, z => Some{Pic.some{Mm.Buffer.size(d), z}}, Change(U32.to_nat(Mm.Buffer.size(d)), Words(U32.to_nat(Mm.Buffer.size(d)), d), U32.to_nat(i), Some{x}), Words(U32.to_nat(Mm.Buffer.size(d)), Put(d, i, x)),
        Equal.sym(Ws(), Words(U32.to_nat(Mm.Buffer.size(d)), Put(d, i, x)), Change(U32.to_nat(Mm.Buffer.size(d)), Words(U32.to_nat(Mm.Buffer.size(d)), d), U32.to_nat(i), Some{x}), set(U32.to_nat(Mm.Buffer.size(d)), d, i, x, fits.size(Mm.Buffer.size(d)), q)))
    case False{}:
      {==}

# Four buffers
# ------------

def Comp(b: Bool, q: Pic, p: Pic) -> Pic:
  Bool.pick(Pic, b, q, p)

def Pics.of(+v: Mm.Buffers) -> Pics:
  Pics{Pic.of(Mm.Buffers.at(v, 0)), Pic.of(Mm.Buffers.at(v, 1)), Pic.of(Mm.Buffers.at(v, 2)), Pic.of(Mm.Buffers.at(v, 3))}

def Pics.at(ps: Pics, +b: U32) -> Pic:
  match ps:
    case Pics{p0, p1, p2, p3}:
      Comp(U32.is_eq(b, 0), p0, Comp(U32.is_eq(b, 1), p1, Comp(U32.is_eq(b, 2), p2, Comp(U32.is_eq(b, 3), p3, Pic.none{}))))

def Pics.with(ps: Pics, +b: U32, +q: Pic) -> Pics:
  match ps:
    case Pics{p0, p1, p2, p3}:
      Pics{Comp(U32.is_eq(0, b), q, p0), Comp(U32.is_eq(1, b), q, p1), Comp(U32.is_eq(2, b), q, p2), Comp(U32.is_eq(3, b), q, p3)}

def Known(+b: U32) -> Bool:
  U32.is_eq(b, 0) || (U32.is_eq(b, 1) || (U32.is_eq(b, 2) || U32.is_eq(b, 3)))

def at.if(e: Bool, +k: U32, +v: Mm.Buffers, +b: U32, +r: Pic, +more: Bool, q: {U32.is_eq(b, k) == e : Bool}, h: {Bool.or(e, more) == True{} : Bool}, f: {more == True{} : Bool} -> {r == Pic.of(Mm.Buffers.at(v, b)) : Pic}) -> {Comp(e, Pic.of(Mm.Buffers.at(v, k)), r) == Pic.of(Mm.Buffers.at(v, b)) : Pic}:
  match e:
    case True{}:
      Equal.cong(U32, Pic, z => Pic.of(Mm.Buffers.at(v, z)), k, b, Equal.sym(U32, b, k, Q.eq.of(b, k, q)))
    case False{}:
      f(h)

def or.last(b: Bool, h: {b == True{} : Bool}) -> {Bool.or(b, False{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def pics.at(+v: Mm.Buffers, +b: U32, h: {Known(b) == True{} : Bool}) -> {Pics.at(Pics.of(v), b) == Pic.of(Mm.Buffers.at(v, b)) : Pic}:
  at.if(U32.is_eq(b, 0), 0, v, b, Comp(U32.is_eq(b, 1), Pic.of(Mm.Buffers.at(v, 1)), Comp(U32.is_eq(b, 2), Pic.of(Mm.Buffers.at(v, 2)), Comp(U32.is_eq(b, 3), Pic.of(Mm.Buffers.at(v, 3)), Pic.none{}))), U32.is_eq(b, 1) || (U32.is_eq(b, 2) || U32.is_eq(b, 3)), {==}, h,
    h1 => at.if(U32.is_eq(b, 1), 1, v, b, Comp(U32.is_eq(b, 2), Pic.of(Mm.Buffers.at(v, 2)), Comp(U32.is_eq(b, 3), Pic.of(Mm.Buffers.at(v, 3)), Pic.none{})), U32.is_eq(b, 2) || U32.is_eq(b, 3), {==}, h1,
      h2 => at.if(U32.is_eq(b, 2), 2, v, b, Comp(U32.is_eq(b, 3), Pic.of(Mm.Buffers.at(v, 3)), Pic.none{}), U32.is_eq(b, 3), {==}, h2,
        h3 => at.if(U32.is_eq(b, 3), 3, v, b, Pic.none{}, False{}, {==}, or.last(U32.is_eq(b, 3), h3), h4 => K.ff({Pic.none{} == Pic.of(Mm.Buffers.at(v, b)) : Pic}, h4)))))

def comp(e: Bool, +k: U32, +v: Mm.Buffers, +b: U32, +d: Mm.Buffer, +q: {U32.is_eq(k, b) == e : Bool}) -> {Pic.of(Mm.Buffers.at(Mm.Buffers.with(v, b, d), k)) == Comp(e, Pic.of(Some{d}), Pic.of(Mm.Buffers.at(v, k))) : Pic}:
  match e:
    case True{}:
      %Equal.sym(U32, k, b, Q.eq.of(k, b, q)) : {Pic.of(Mm.Buffers.at(Mm.Buffers.with(v, b, d), _)) == Pic.of(Some{d}) : Pic}
      Equal.cong(Maybe<&2, Mm.Buffer>, Pic, z => Pic.of(z), Mm.Buffers.at(Mm.Buffers.with(v, b, d), b), Some{d}, W.with.same(v, b, d))
    case False{}:
      Equal.cong(Maybe<&2, Mm.Buffer>, Pic, z => Pic.of(z), Mm.Buffers.at(Mm.Buffers.with(v, b, d), k), Mm.Buffers.at(v, k), W.with.other(v, b, d, k, q))

def pics.with(+v: Mm.Buffers, +b: U32, +d: Mm.Buffer) -> {Pics.of(Mm.Buffers.with(v, b, d)) == Pics.with(Pics.of(v), b, Pic.of(Some{d})) : Pics}:
  +m = Mm.Buffers.with(v, b, d)
  +q = Pic.of(Some{d})
  +C = {Comp(U32.is_eq(1, b), q, Pic.of(Mm.Buffers.at(v, 1))) : Pic}
  +E = {Comp(U32.is_eq(2, b), q, Pic.of(Mm.Buffers.at(v, 2))) : Pic}
  %comp(U32.is_eq(0, b), 0, v, b, d, {==}) : {Pics{Pic.of(Mm.Buffers.at(m, 0)), Pic.of(Mm.Buffers.at(m, 1)), Pic.of(Mm.Buffers.at(m, 2)), Pic.of(Mm.Buffers.at(m, 3))} == Pics{_, C, E, Comp(U32.is_eq(3, b), q, Pic.of(Mm.Buffers.at(v, 3)))} : Pics}
  %comp(U32.is_eq(1, b), 1, v, b, d, {==}) : {Pics{Pic.of(Mm.Buffers.at(m, 0)), Pic.of(Mm.Buffers.at(m, 1)), Pic.of(Mm.Buffers.at(m, 2)), Pic.of(Mm.Buffers.at(m, 3))} == Pics{Pic.of(Mm.Buffers.at(m, 0)), _, E, Comp(U32.is_eq(3, b), q, Pic.of(Mm.Buffers.at(v, 3)))} : Pics}
  %comp(U32.is_eq(2, b), 2, v, b, d, {==}) : {Pics{Pic.of(Mm.Buffers.at(m, 0)), Pic.of(Mm.Buffers.at(m, 1)), Pic.of(Mm.Buffers.at(m, 2)), Pic.of(Mm.Buffers.at(m, 3))} == Pics{Pic.of(Mm.Buffers.at(m, 0)), Pic.of(Mm.Buffers.at(m, 1)), _, Comp(U32.is_eq(3, b), q, Pic.of(Mm.Buffers.at(v, 3)))} : Pics}
  %comp(U32.is_eq(3, b), 3, v, b, d, {==}) : {Pics{Pic.of(Mm.Buffers.at(m, 0)), Pic.of(Mm.Buffers.at(m, 1)), Pic.of(Mm.Buffers.at(m, 2)), Pic.of(Mm.Buffers.at(m, 3))} == Pics{Pic.of(Mm.Buffers.at(m, 0)), Pic.of(Mm.Buffers.at(m, 1)), Pic.of(Mm.Buffers.at(m, 2)), _} : Pics}
  {==}

# Reads and writes
# ----------------

def Pics.read(+ps: Pics, +b: U32, +i: U32) -> MU():
  Pic.read(Pics.at(ps, b), i)

def Pics.write(+ps: Pics, +b: U32, +i: U32, +x: U32) -> Maybe<&2, Pics>:
  Maybe.bind(&2, Pic, Pics, Pic.write(Pics.at(ps, b), i, x), q => Some{Pics.with(ps, b, q)})

def read.at(a: Maybe<&2, Mm.Buffer>, +i: U32) -> {W.Read.at(a, i) == Maybe.bind(&2, Mm.Buffer, U32, a, c => Me.Read.of(c, i)) : MU()}:
  match a:
    case None{}:
      {==}
    case Some{_}:
      {==}

# LEMMA
def reads(+v: Mm.Buffers, +b: U32, +i: U32, +h: {Known(b) == True{} : Bool}) -> {Me.Read(v, b, i) == Pics.read(Pics.of(v), b, i) : MU()}:
  %Equal.sym(Pic, Pics.at(Pics.of(v), b), Pic.of(Mm.Buffers.at(v, b)), pics.at(v, b, h)) : {Me.Read(v, b, i) == Pic.read(_, i) : MU()}
  %Equal.sym(MU(), Pic.read(Pic.of(Mm.Buffers.at(v, b)), i), W.Read.at(Mm.Buffers.at(v, b), i), pic.read(Mm.Buffers.at(v, b), i)) : {Me.Read(v, b, i) == _ : MU()}
  Equal.sym(MU(), W.Read.at(Mm.Buffers.at(v, b), i), Me.Read(v, b, i), read.at(Mm.Buffers.at(v, b), i))

def See(m: Maybe<&2, Mm.Buffers>) -> Maybe<&2, Pics>:
  Maybe.map(&2, Mm.Buffers, Pics, +v => Pics.of(v), m)

def write.put(b: Bool, +v: Mm.Buffers, +k: U32, +d: Mm.Buffer, +i: U32, +x: U32) ->
  {See(Bool.pick(Maybe<&2, Mm.Buffers>, b, Some{Mm.Buffers.with(v, k, Put(d, i, x))}, None{})) == Maybe.bind(&2, Pic, Pics, Bool.pick(Maybe<&2, Pic>, b, Some{Pic.of(Some{Put(d, i, x)})}, None{}), q => Some{Pics.with(Pics.of(v), k, q)}) : Maybe<&2, Pics>}:
  match b:
    case True{}:
      Equal.cong(Pics, Maybe<&2, Pics>, z => Some{z}, Pics.of(Mm.Buffers.with(v, k, Put(d, i, x))), Pics.with(Pics.of(v), k, Pic.of(Some{Put(d, i, x)})), pics.with(v, k, Put(d, i, x)))
    case False{}:
      {==}

def writes.of(a: Maybe<&2, Mm.Buffer>, +v: Mm.Buffers, +b: U32, +i: U32, +x: U32) ->
  {See(Maybe.bind(&2, Mm.Buffer, Mm.Buffers, a, c => Me.Write.of(v, b, i, x, c))) == Maybe.bind(&2, Pic, Pics, Pic.write(Pic.of(a), i, x), q => Some{Pics.with(Pics.of(v), b, q)}) : Maybe<&2, Pics>}:
  match a:
    case None{}:
      {==}
    case Some{+d}:
      %Equal.sym(Maybe<&2, Pic>, Pic.write(Pic.of(Some{d}), i, x), Bool.pick(Maybe<&2, Pic>, There(Mm.Buffer.size(d), i), Some{Pic.of(Some{Put(d, i, x)})}, None{}), write.if(There(Mm.Buffer.size(d), i), d, i, x, {==})) :
        {See(Me.Write.of(v, b, i, x, d)) == Maybe.bind(&2, Pic, Pics, _, q => Some{Pics.with(Pics.of(v), b, q)}) : Maybe<&2, Pics>}
      write.put(Me.Has(d, i), v, b, d, i, x)

# LEMMA
def writes(+v: Mm.Buffers, +b: U32, +i: U32, +x: U32, +h: {Known(b) == True{} : Bool}) -> {See(Me.Write(v, b, i, x)) == Pics.write(Pics.of(v), b, i, x) : Maybe<&2, Pics>}:
  %Equal.sym(Pic, Pics.at(Pics.of(v), b), Pic.of(Mm.Buffers.at(v, b)), pics.at(v, b, h)) : {See(Me.Write(v, b, i, x)) == Maybe.bind(&2, Pic, Pics, Pic.write(_, i, x), q => Some{Pics.with(Pics.of(v), b, q)}) : Maybe<&2, Pics>}
  writes.of(Mm.Buffers.at(v, b), v, b, i, x)

# Expressions
# -----------

def Exp.knows(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      True{}
    case Sh.Exp.var{_}:
      True{}
    case Sh.Exp.at{+b, i}:
      Known(b) && Exp.knows(i)
    case Sh.Exp.op{_, x, y}:
      Exp.knows(x) && Exp.knows(y)
    case Sh.Exp.ones{x}:
      Exp.knows(x)
    case Sh.Exp.pick{c, x, y}:
      Exp.knows(c) && (Exp.knows(x) && Exp.knows(y))
    case Sh.Exp.lane{}:
      True{}

def Code.knows(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, e, d}:
      Exp.knows(e) && Code.knows(d)
    case Sh.Code.put{+b, i, e, d}:
      Known(b) && (Exp.knows(i) && (Exp.knows(e) && Code.knows(d)))
    case Sh.Code.if{t, a, b, d}:
      Exp.knows(t) && (Code.knows(a) && (Code.knows(b) && Code.knows(d)))
    case Sh.Code.switch{e, cs, d}:
      Exp.knows(e) && (Code.knows(cs) && Code.knows(d))
    case Sh.Code.case{a, cs}:
      Code.knows(a) && Code.knows(cs)

# as Me.Exp.eval
def Pic.eval(e: Sh.Exp, +n: U32, +vs: List<&2, U32>, +ps: Pics) -> MU():
  match e:
    case Sh.Exp.k{x}:
      Some{x}
    case Sh.Exp.var{i}:
      Me.At(U32, vs, i, 0)
    case Sh.Exp.at{+b, i}:
      Maybe.bind(&2, U32, U32, Pic.eval(i, n, vs, ps), j => Pics.read(ps, b, j))
    case Sh.Exp.op{+o, x, +y}:
      Maybe.bind(&2, U32, U32, Pic.eval(x, n, vs, ps), +a => Maybe.bind(&2, U32, U32, Pic.eval(y, n, vs, ps), b => Me.Bin.eval(o, a, b)))
    case Sh.Exp.ones{x}:
      Maybe.bind(&2, U32, U32, Pic.eval(x, n, vs, ps), a => Some{Me.Ones(a)})
    case Sh.Exp.pick{c, +x, +y}:
      Maybe.bind(&2, U32, U32, Pic.eval(c, n, vs, ps), +a => Maybe.bind(&2, U32, U32, Pic.eval(x, n, vs, ps), +b => Maybe.bind(&2, U32, U32, Pic.eval(y, n, vs, ps), d => Some{Me.Pick(a, b, d)})))
    case Sh.Exp.lane{}:
      Some{n}

type Seen is Data:
  Seen{vs: List<&2, U32>, ps: Pics}

def Seen.then(m: Maybe<&2, Seen>, f: List<&2, U32> -> Pics -> Maybe<&2, Seen>) -> Maybe<&2, Seen>:
  match m:
    case None{}:
      None{}
    case Some{Seen{vs, ps}}:
      f(vs)(ps)

# as Me.Code.run
def Pic.run(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +ps: Pics) -> Maybe<&2, Seen>:
  match c:
    case Sh.Code.end{}:
      Some{Seen{vs, ps}}
    case Sh.Code.set{+v, e, +d}:
      Maybe.bind(&2, U32, Seen, Pic.eval(e, n, vs, ps), x => Pic.run(d, n, k, i, Me.With(U32, vs, v, 0, x), ps))
    case Sh.Code.put{+b, at, +e, +d}:
      Maybe.bind(&2, U32, Seen, Pic.eval(at, n, vs, ps), +j => Maybe.bind(&2, U32, Seen, Pic.eval(e, n, vs, ps), x => Maybe.bind(&2, Pics, Seen, Pics.write(ps, b, j, x), qs => Pic.run(d, n, k, i, vs, qs))))
    case Sh.Code.if{t, +a, +b, +d}:
      Maybe.bind(&2, U32, Seen, Pic.eval(t, n, vs, ps), x => Seen.then(Bool.pick(Maybe<&2, Seen>, U32.is_ne(x, 0), Pic.run(a, n, k, i, vs, ps), Pic.run(b, n, k, i, vs, ps)), ws => qs => Pic.run(d, n, k, i, ws, qs)))
    case Sh.Code.switch{e, +cs, +d}:
      Maybe.bind(&2, U32, Seen, Pic.eval(e, n, vs, ps), x => Seen.then(Pic.run(cs, n, x, 0, vs, ps), ws => qs => Pic.run(d, n, k, i, ws, qs)))
    case Sh.Code.case{a, rest}:
      Bool.pick(Maybe<&2, Seen>, U32.is_eq(i, k), Pic.run(a, n, k, i, vs, ps), Pic.run(rest, n, k, U32.inc(i), vs, ps))

def bind.same(a: MU(), -f: U32 -> MU(), -g: U32 -> MU(), h: @+x: U32 -> {f(x) == g(x) : MU()}) -> {Maybe.bind(&2, U32, U32, a, f) == Maybe.bind(&2, U32, U32, a, g) : MU()}:
  match a:
    case None{}:
      {==}
    case Some{+x}:
      h(x)

def bind.eq(a: MU(), -b: MU(), -f: U32 -> MU(), -g: U32 -> MU(), e: {a == b : MU()}, h: @+x: U32 -> {f(x) == g(x) : MU()}) -> {Maybe.bind(&2, U32, U32, a, f) == Maybe.bind(&2, U32, U32, b, g) : MU()}:
  %e : {Maybe.bind(&2, U32, U32, a, f) == Maybe.bind(&2, U32, U32, _, g) : MU()}
  bind.same(a, f, g, h)

# LEMMA
def evals(e: Sh.Exp, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +h: {Exp.knows(e) == True{} : Bool}) -> {Me.Exp.eval(e, n, vs, v) == Pic.eval(e, n, vs, Pics.of(v)) : MU()}:
  match e:
    case Sh.Exp.k{+x}:
      {==}
    case Sh.Exp.var{+i}:
      {==}
    case Sh.Exp.at{+b, +i}:
      bind.eq(Me.Exp.eval(i, n, vs, v), Pic.eval(i, n, vs, Pics.of(v)), j => Me.Read(v, b, j), j => Pics.read(Pics.of(v), b, j), evals(i, n, vs, v, K.and.r(Known(b), Exp.knows(i), h)), +j => reads(v, b, j, K.and.l(Known(b), Exp.knows(i), h)))
    case Sh.Exp.op{+o, +x, +y}:
      bind.eq(Me.Exp.eval(x, n, vs, v), Pic.eval(x, n, vs, Pics.of(v)), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, v), b => Me.Bin.eval(o, a, b)), +a => Maybe.bind(&2, U32, U32, Pic.eval(y, n, vs, Pics.of(v)), b => Me.Bin.eval(o, a, b)),
        evals(x, n, vs, v, K.and.l(Exp.knows(x), Exp.knows(y), h)), +a => bind.eq(Me.Exp.eval(y, n, vs, v), Pic.eval(y, n, vs, Pics.of(v)), b => Me.Bin.eval(o, a, b), b => Me.Bin.eval(o, a, b), evals(y, n, vs, v, K.and.r(Exp.knows(x), Exp.knows(y), h)), +b => {==}))
    case Sh.Exp.ones{+x}:
      bind.eq(Me.Exp.eval(x, n, vs, v), Pic.eval(x, n, vs, Pics.of(v)), a => Some{Me.Ones(a)}, a => Some{Me.Ones(a)}, evals(x, n, vs, v, h), +a => {==})
    case Sh.Exp.pick{+c, +x, +y}:
      +h2 = {K.and.r(Exp.knows(c), Exp.knows(x) && Exp.knows(y), h) : {(Exp.knows(x) && Exp.knows(y)) == True{} : Bool}}
      bind.eq(Me.Exp.eval(c, n, vs, v), Pic.eval(c, n, vs, Pics.of(v)), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(x, n, vs, v), +b => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, v), d => Some{Me.Pick(a, b, d)})),
        +a => Maybe.bind(&2, U32, U32, Pic.eval(x, n, vs, Pics.of(v)), +b => Maybe.bind(&2, U32, U32, Pic.eval(y, n, vs, Pics.of(v)), d => Some{Me.Pick(a, b, d)})), evals(c, n, vs, v, K.and.l(Exp.knows(c), Exp.knows(x) && Exp.knows(y), h)),
        +a => bind.eq(Me.Exp.eval(x, n, vs, v), Pic.eval(x, n, vs, Pics.of(v)), +b => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, v), d => Some{Me.Pick(a, b, d)}), +b => Maybe.bind(&2, U32, U32, Pic.eval(y, n, vs, Pics.of(v)), d => Some{Me.Pick(a, b, d)}),
          evals(x, n, vs, v, K.and.l(Exp.knows(x), Exp.knows(y), h2)), +b => bind.eq(Me.Exp.eval(y, n, vs, v), Pic.eval(y, n, vs, Pics.of(v)), d => Some{Me.Pick(a, b, d)}, d => Some{Me.Pick(a, b, d)}, evals(y, n, vs, v, K.and.r(Exp.knows(x), Exp.knows(y), h2)), +d => {==})))
    case Sh.Exp.lane{}:
      {==}

# Code
# ----

def Sees(m: Maybe<&2, Me.St>) -> Maybe<&2, Seen>:
  match m:
    case None{}:
      None{}
    case Some{Me.St{ws, +u}}:
      Some{Seen{ws, Pics.of(u)}}

def MS() -> Data:
  Maybe<&2, Seen>

def sees.bind(a: MU(), -f: U32 -> Maybe<&2, Me.St>, -g: U32 -> MS(), h: @+x: U32 -> {Sees(f(x)) == g(x) : MS()}) -> {Sees(Maybe.bind(&2, U32, Me.St, a, f)) == Maybe.bind(&2, U32, Seen, a, g) : MS()}:
  match a:
    case None{}:
      {==}
    case Some{+x}:
      h(x)

def sees.eval(+e: Sh.Exp, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, -f: U32 -> Maybe<&2, Me.St>, -g: U32 -> MS(), k: {Exp.knows(e) == True{} : Bool}, h: @+x: U32 -> {Sees(f(x)) == g(x) : MS()}) ->
  {Sees(Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, v), f)) == Maybe.bind(&2, U32, Seen, Pic.eval(e, n, vs, Pics.of(v)), g) : MS()}:
  %evals(e, n, vs, v, k) : {Sees(Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, v), f)) == Maybe.bind(&2, U32, Seen, _, g) : MS()}
  sees.bind(Me.Exp.eval(e, n, vs, v), f, g, h)

def sees.see(m: Maybe<&2, Mm.Buffers>, -f: Mm.Buffers -> Maybe<&2, Me.St>, -g: Pics -> MS(), h: @+u: Mm.Buffers -> {Sees(f(u)) == g(Pics.of(u)) : MS()}) -> {Sees(Maybe.bind(&2, Mm.Buffers, Me.St, m, f)) == Maybe.bind(&2, Pics, Seen, See(m), g) : MS()}:
  match m:
    case None{}:
      {==}
    case Some{+u}:
      h(u)

def sees.write(+v: Mm.Buffers, +b: U32, +j: U32, +x: U32, -f: Mm.Buffers -> Maybe<&2, Me.St>, -g: Pics -> MS(), k: {Known(b) == True{} : Bool}, h: @+u: Mm.Buffers -> {Sees(f(u)) == g(Pics.of(u)) : MS()}) ->
  {Sees(Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), f)) == Maybe.bind(&2, Pics, Seen, Pics.write(Pics.of(v), b, j, x), g) : MS()}:
  %writes(v, b, j, x, k) : {Sees(Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), f)) == Maybe.bind(&2, Pics, Seen, _, g) : MS()}
  sees.see(Me.Write(v, b, j, x), f, g, h)

def sees.st(m: Maybe<&2, Me.St>, -f: List<&2, U32> -> Mm.Buffers -> Maybe<&2, Me.St>, -g: List<&2, U32> -> Pics -> MS(), h: @+ws: List<&2, U32> -> @+u: Mm.Buffers -> {Sees(f(ws)(u)) == g(ws)(Pics.of(u)) : MS()}) -> {Sees(Me.St.then(m, f)) == Seen.then(Sees(m), g) : MS()}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{+ws, +u}}:
      h(ws)(u)

def sees.then(m: Maybe<&2, Me.St>, -q: MS(), -f: List<&2, U32> -> Mm.Buffers -> Maybe<&2, Me.St>, -g: List<&2, U32> -> Pics -> MS(), e: {Sees(m) == q : MS()}, h: @+ws: List<&2, U32> -> @+u: Mm.Buffers -> {Sees(f(ws)(u)) == g(ws)(Pics.of(u)) : MS()}) ->
  {Sees(Me.St.then(m, f)) == Seen.then(q, g) : MS()}:
  %e : {Sees(Me.St.then(m, f)) == Seen.then(_, g) : MS()}
  sees.st(m, f, g, h)

def sees.pick(b: Bool, -x: Maybe<&2, Me.St>, -y: Maybe<&2, Me.St>, -p: MS(), -q: MS(), ex: {Sees(x) == p : MS()}, ey: {Sees(y) == q : MS()}) -> {Sees(Bool.pick(Maybe<&2, Me.St>, b, x, y)) == Bool.pick(MS(), b, p, q) : MS()}:
  match b:
    case True{}:
      ex
    case False{}:
      ey

# LAW: what c does with the buffers, it does with their picture
def run(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +h: {Code.knows(c) == True{} : Bool}) -> {Sees(Me.Code.run(c, n, k, i, vs, v)) == Pic.run(c, n, k, i, vs, Pics.of(v)) : MS()}:
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+y, +e, +d}:
      sees.eval(e, n, vs, v, x => Me.Code.run(d, n, k, i, Me.With(U32, vs, y, 0, x), v), x => Pic.run(d, n, k, i, Me.With(U32, vs, y, 0, x), Pics.of(v)), K.and.l(Exp.knows(e), Code.knows(d), h), +x => run(d, n, k, i, Me.With(U32, vs, y, 0, x), v, K.and.r(Exp.knows(e), Code.knows(d), h)))
    case Sh.Code.put{+b, +at, +e, +d}:
      +h1 = {K.and.r(Known(b), Exp.knows(at) && (Exp.knows(e) && Code.knows(d)), h) : {(Exp.knows(at) && (Exp.knows(e) && Code.knows(d))) == True{} : Bool}}
      +h2 = {K.and.r(Exp.knows(at), Exp.knows(e) && Code.knows(d), h1) : {(Exp.knows(e) && Code.knows(d)) == True{} : Bool}}
      sees.eval(at, n, vs, v, +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), u => Me.Code.run(d, n, k, i, vs, u))),
        +j => Maybe.bind(&2, U32, Seen, Pic.eval(e, n, vs, Pics.of(v)), x => Maybe.bind(&2, Pics, Seen, Pics.write(Pics.of(v), b, j, x), qs => Pic.run(d, n, k, i, vs, qs))), K.and.l(Exp.knows(at), Exp.knows(e) && Code.knows(d), h1),
        +j => sees.eval(e, n, vs, v, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), u => Me.Code.run(d, n, k, i, vs, u)), x => Maybe.bind(&2, Pics, Seen, Pics.write(Pics.of(v), b, j, x), qs => Pic.run(d, n, k, i, vs, qs)), K.and.l(Exp.knows(e), Code.knows(d), h2),
          +x => sees.write(v, b, j, x, u => Me.Code.run(d, n, k, i, vs, u), qs => Pic.run(d, n, k, i, vs, qs), K.and.l(Known(b), Exp.knows(at) && (Exp.knows(e) && Code.knows(d)), h), +u => run(d, n, k, i, vs, u, K.and.r(Exp.knows(e), Code.knows(d), h2)))))
    case Sh.Code.if{+t, +a, +b, +d}:
      +h1 = {K.and.r(Exp.knows(t), Code.knows(a) && (Code.knows(b) && Code.knows(d)), h) : {(Code.knows(a) && (Code.knows(b) && Code.knows(d))) == True{} : Bool}}
      +h2 = {K.and.r(Code.knows(a), Code.knows(b) && Code.knows(d), h1) : {(Code.knows(b) && Code.knows(d)) == True{} : Bool}}
      sees.eval(t, n, vs, v, x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, v), Me.Code.run(b, n, k, i, vs, v)), ws => u => Me.Code.run(d, n, k, i, ws, u)),
        x => Seen.then(Bool.pick(MS(), U32.is_ne(x, 0), Pic.run(a, n, k, i, vs, Pics.of(v)), Pic.run(b, n, k, i, vs, Pics.of(v))), ws => qs => Pic.run(d, n, k, i, ws, qs)), K.and.l(Exp.knows(t), Code.knows(a) && (Code.knows(b) && Code.knows(d)), h),
        +x => sees.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, v), Me.Code.run(b, n, k, i, vs, v)), Bool.pick(MS(), U32.is_ne(x, 0), Pic.run(a, n, k, i, vs, Pics.of(v)), Pic.run(b, n, k, i, vs, Pics.of(v))),
          ws => u => Me.Code.run(d, n, k, i, ws, u), ws => qs => Pic.run(d, n, k, i, ws, qs), sees.pick(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, v), Me.Code.run(b, n, k, i, vs, v), Pic.run(a, n, k, i, vs, Pics.of(v)), Pic.run(b, n, k, i, vs, Pics.of(v)),
            run(a, n, k, i, vs, v, K.and.l(Code.knows(a), Code.knows(b) && Code.knows(d), h1)), run(b, n, k, i, vs, v, K.and.l(Code.knows(b), Code.knows(d), h2))), +ws => +u => run(d, n, k, i, ws, u, K.and.r(Code.knows(b), Code.knows(d), h2))))
    case Sh.Code.switch{+e, +cs, +d}:
      +h1 = {K.and.r(Exp.knows(e), Code.knows(cs) && Code.knows(d), h) : {(Code.knows(cs) && Code.knows(d)) == True{} : Bool}}
      sees.eval(e, n, vs, v, x => Me.St.then(Me.Code.run(cs, n, x, 0, vs, v), ws => u => Me.Code.run(d, n, k, i, ws, u)), x => Seen.then(Pic.run(cs, n, x, 0, vs, Pics.of(v)), ws => qs => Pic.run(d, n, k, i, ws, qs)), K.and.l(Exp.knows(e), Code.knows(cs) && Code.knows(d), h),
        +x => sees.then(Me.Code.run(cs, n, x, 0, vs, v), Pic.run(cs, n, x, 0, vs, Pics.of(v)), ws => u => Me.Code.run(d, n, k, i, ws, u), ws => qs => Pic.run(d, n, k, i, ws, qs), run(cs, n, x, 0, vs, v, K.and.l(Code.knows(cs), Code.knows(d), h1)),
          +ws => +u => run(d, n, k, i, ws, u, K.and.r(Code.knows(cs), Code.knows(d), h1))))
    case Sh.Code.case{+a, +cs}:
      sees.pick(U32.is_eq(i, k), Me.Code.run(a, n, k, i, vs, v), Me.Code.run(cs, n, k, U32.inc(i), vs, v), Pic.run(a, n, k, i, vs, Pics.of(v)), Pic.run(cs, n, k, U32.inc(i), vs, Pics.of(v)), run(a, n, k, i, vs, v, K.and.l(Code.knows(a), Code.knows(cs), h)), run(cs, n, k, U32.inc(i), vs, v, K.and.r(Code.knows(a), Code.knows(cs), h)))
