import Base
import ../../Shared/shared.bend as Sd
import ../shared/decode.bend as Dc
import ../i32/impl.bend as Old

# Facts
# =====
#
# Facts about Base's Bool, Nat and Word, and about the combinators that the
# old decoder (Wasm/i32/impl.bend) and the decoder (decode.bend) share, which the
# proofs of decode.bend and valid.bend use.

# Bool
# ----

def T(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def ft.empty(h: {False{} == True{} : Bool}) -> Empty:
  %Equal.sym(Bool, False{}, True{}, h) : T(_)
  Unit{}

# False is not True
def ft(-G: Type, h: {False{} == True{} : Bool}) -> G:
  Empty.absurd(G, ft.empty(h))

# True is not False
def tf(-G: Type, h: {True{} == False{} : Bool}) -> G:
  Empty.absurd(G, ft.empty(Equal.sym(Bool, True{}, False{}, h)))

def and.l(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      {==}

def and.r(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case False{}:
      ft({b == True{} : Bool}, h)
    case True{}:
      h

def not.t(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      ft({True{} == False{} : Bool}, h)

# Words
# -----

def cmp.fin.eq(x: Bool, y: Bool, c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(x, y, c)) == True{} : Bool}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      h
    case EQ{}:
      {==}
    case GT{}:
      h

def cmp.fin.bit(c: Cmp, x: Bool, y: Bool, h: {Cmp.is_eq(Word.cmp.fin(x, y, c)) == True{} : Bool}) -> {x == y : Bool}:
  match c:
    case LT{}:
      ft({x == y : Bool}, h)
    case EQ{}:
      match x y:
        case True{} True{}:
          {==}
        case False{} False{}:
          {==}
        case True{} False{}:
          ft({True{} == False{} : Bool}, h)
        case False{} True{}:
          ft({False{} == True{} : Bool}, h)
    case GT{}:
      ft({x == y : Bool}, h)

# words that compare equal are equal
def Word.cmp_eq(n: Nat, a: Word(n), b: Word(n), +h: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          +c = Word.cmp(p, at, bt)
          %cmp.fin.bit(c, x, y, h) : {WCon{x, at} == WCon{_, bt} : Word(1n+p)}
          %Word.cmp_eq(p, at, bt, cmp.fin.eq(x, y, c, h)) : {WCon{x, at} == WCon{x, _} : Word(1n+p)}
          {==}

# a word's own bits, padded, then cut
def low_pad(n: Nat, -m: Nat, w: Word(n)) -> {Sd.Word.low(n, m, Sd.Word.pad(n, m, w)) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{h, t}:
          %low_pad(p, m, t) : {WCon{h, Sd.Word.low(p, m, Sd.Word.pad(p, m, t))} == WCon{h, _} : Word(1n+p)}
          {==}

# a byte of the value k is the byte of k
def pin(+c: Word(8n), k: U32, h: {U32.is_eq(k, Sd.Byte.to_u32(c)) == True{} : Bool}) -> {c == Sd.Byte.from_u32(k) : Word(8n)}:
  match k:
    case U32{kw}:
      +e = Word.cmp_eq(32n, kw, Sd.Word.pad(8n, 24n, c), h)
      %low_pad(8n, 24n, c) : {_ == Sd.Word.low(8n, 24n, kw) : Word(8n)}
      %e : {Sd.Word.low(8n, 24n, _) == Sd.Word.low(8n, 24n, kw) : Word(8n)}
      {==}

# Decoded values
# --------------

# the decoded value of the old decoder, as the decoder's
def conv(-A: Data, m: Maybe<&2, Old.Wasm.Decoded<A>>) -> Maybe<&2, Dc.Wasm.Decoded<A>>:
  match m:
    case None{}:
      None{}
    case Some{Old.Wasm.Decoded{x, r}}:
      Some{Dc.Wasm.Decoded{x, r}}

# the decoder gives a value x, with the bytes r after it, that g turns into o
def Got(-A: Data, -B: Data, g: A -> Maybe<&2, B>, m: Maybe<&2, Dc.Wasm.Decoded<A>>, o: B, r: List<&2, Word(8n)>) -> Type:
  &x:A -> {m == Some{Dc.Wasm.Decoded{x, r}} : Maybe<&2, Dc.Wasm.Decoded<A>>} & {g(x) == Some{o} : Maybe<&2, B>}

# a value that the old decoder gives, the decoder gives too, when their
# decoded values are the same
def conv.some(-A: Data, -m: Maybe<&2, Old.Wasm.Decoded<A>>, -n: Maybe<&2, Dc.Wasm.Decoded<A>>, -x: A, -r: List<&2, Word(8n)>,
  e: {conv(A, m) == n : Maybe<&2, Dc.Wasm.Decoded<A>>},
  h: {m == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<A>>}
) -> {n == Some{Dc.Wasm.Decoded{x, r}} : Maybe<&2, Dc.Wasm.Decoded<A>>}:
  %e : {_ == Some{Dc.Wasm.Decoded{x, r}} : Maybe<&2, Dc.Wasm.Decoded<A>>}
  %Equal.sym(Maybe<&2, Old.Wasm.Decoded<A>>, m, Some{Old.Wasm.Decoded{x, r}}, h) : {conv(A, _) == Some{Dc.Wasm.Decoded{x, r}} : Maybe<&2, Dc.Wasm.Decoded<A>>}
  {==}

# Shared combinators
# ------------------

def take.cons(+b: Word(8n), m: Maybe<&2, Old.Wasm.Decoded<List<&2, Word(8n)>>>) ->
  {conv(List<&2, Word(8n)>, Old.Wasm.decode.cons(Word(8n), b, m)) == Dc.Wasm.decode.cons(Word(8n), b, conv(List<&2, Word(8n)>, m)) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}:
  match m:
    case None{}:
      {==}
    case Some{Old.Wasm.Decoded{x, r}}:
      {==}

# n bytes
def take(n: Nat, bs: List<&2, Word(8n)>) ->
  {conv(List<&2, Word(8n)>, Old.Wasm.decode.take(n, bs)) == Dc.Wasm.decode.take(n, bs) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      match bs:
        case Nil{}:
          {==}
        case Con{+b, +rest}:
          %take(p, rest) : {conv(List<&2, Word(8n)>, Old.Wasm.decode.cons(Word(8n), b, Old.Wasm.decode.take(p, rest))) ==
            Dc.Wasm.decode.cons(Word(8n), b, _) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}
          take.cons(b, Old.Wasm.decode.take(p, rest))

def has.if(z: Bool, +rest: List<&2, Word(8n)>, +n: U32,
  ih: {Dc.Wasm.has(rest, n) == Old.Wasm.has(rest, n) : Bool}
) -> {Dc.Wasm.has.if(z, u => Dc.Wasm.has(rest, n)) == Old.Wasm.has.if(z, u => Old.Wasm.has(rest, n)) : Bool}:
  match z:
    case True{}:
      {==}
    case False{}:
      ih

# xs holds n bytes
def has(xs: List<&2, Word(8n)>, +n: U32) -> {Dc.Wasm.has(xs, n) == Old.Wasm.has(xs, n) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      has.if(U32.is_zero(n), rest, U32.sub(n, 1), has(rest, U32.sub(n, 1)))

def none.some.empty(-A: Data, -x: A, h: {None{} == Some{x} : Maybe<&2, A>}) -> Empty:
  %Equal.sym(Maybe<&2, A>, None{}, Some{x}, h) : T(Maybe.is_some(&2, A, _))
  Unit{}

# None is not Some
def none.some(-A: Data, -G: Type, -x: A, h: {None{} == Some{x} : Maybe<&2, A>}) -> G:
  Empty.absurd(G, none.some.empty(A, x, h))

# Inversions
# ----------

def od.get(-A: Data, m: Maybe<&2, Old.Wasm.Decoded<A>>, d: A) -> A:
  match m:
    case Some{Old.Wasm.Decoded{x, _}}:
      x
    case None{}:
      d

def od.rest(-A: Data, m: Maybe<&2, Old.Wasm.Decoded<A>>) -> List<&2, Word(8n)>:
  match m:
    case Some{Old.Wasm.Decoded{_, r}}:
      r
    case None{}:
      Nil{}

# the parts of equal decoded values are equal
def od.inj(-A: Data, -G: Type, +x1: A, +r1: List<&2, Word(8n)>, +x2: A, +r2: List<&2, Word(8n)>,
  +h: {Some{Old.Wasm.Decoded{x1, r1}} == Some{Old.Wasm.Decoded{x2, r2}} : Maybe<&2, Old.Wasm.Decoded<A>>},
  k: {x1 == x2 : A} -> {r1 == r2 : List<&2, Word(8n)>} -> G
) -> G:
  k(Equal.cong(Maybe<&2, Old.Wasm.Decoded<A>>, A, m => od.get(A, m, x1), Some{Old.Wasm.Decoded{x1, r1}}, Some{Old.Wasm.Decoded{x2, r2}}, h),
    Equal.cong(Maybe<&2, Old.Wasm.Decoded<A>>, List<&2, Word(8n)>, m => od.rest(A, m), Some{Old.Wasm.Decoded{x1, r1}}, Some{Old.Wasm.Decoded{x2, r2}}, h))

# the value of the old decoder's bind, of its first value
def obind.inv(-A: Data, -B: Data, -G: Type, m: Maybe<&2, Old.Wasm.Decoded<A>>, -f: A -> List<&2, Word(8n)> -> Maybe<&2, Old.Wasm.Decoded<B>>,
  -y: Old.Wasm.Decoded<B>,
  h: {Old.Wasm.decode.bind(A, B, m, f) == Some{y} : Maybe<&2, Old.Wasm.Decoded<B>>},
  k: @x:A -> @r:List<&2, Word(8n)> -> {m == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<A>>} -> {f(x, r) == Some{y} : Maybe<&2, Old.Wasm.Decoded<B>>} -> G
) -> G:
  match m:
    case None{}:
      none.some(Old.Wasm.Decoded<B>, G, y, h)
    case Some{Old.Wasm.Decoded{x, r}}:
      k(x, r, {==}, h)

# the value of a Maybe.bind, of its first value
def mbind.inv(-A: Data, -B: Data, -G: Type, m: Maybe<&2, A>, -f: A -> Maybe<&2, B>, -y: B,
  h: {Maybe.bind(&2, A, B, m, f) == Some{y} : Maybe<&2, B>},
  k: @x:A -> {m == Some{x} : Maybe<&2, A>} -> {f(x) == Some{y} : Maybe<&2, B>} -> G
) -> G:
  match m:
    case None{}:
      none.some(B, G, y, h)
    case Some{x}:
      k(x, {==}, h)

# the parts of what the decoder gives
def got.use(-A: Data, -B: Data, -G: Type, -g: A -> Maybe<&2, B>, -m: Maybe<&2, Dc.Wasm.Decoded<A>>, -o: B, -r: List<&2, Word(8n)>,
  p: Got(A, B, g, m, o, r),
  k: @x:A -> {m == Some{Dc.Wasm.Decoded{x, r}} : Maybe<&2, Dc.Wasm.Decoded<A>>} -> {g(x) == Some{o} : Maybe<&2, B>} -> G
) -> G:
  match p:
    case (x, (e1, e2)):
      k(x, e1, e2)

# the old decoder's bind, as the decoder's, when its parts are
def bind.conv(-A: Data, -B: Data, m: Maybe<&2, Old.Wasm.Decoded<A>>,
  -f: A -> List<&2, Word(8n)> -> Maybe<&2, Old.Wasm.Decoded<B>>,
  -g: A -> List<&2, Word(8n)> -> Maybe<&2, Dc.Wasm.Decoded<B>>,
  k: @x:A -> @r:List<&2, Word(8n)> -> {conv(B, f(x, r)) == g(x, r) : Maybe<&2, Dc.Wasm.Decoded<B>>}
) -> {conv(B, Old.Wasm.decode.bind(A, B, m, f)) == Dc.Wasm.decode.bind(A, B, conv(A, m), g) : Maybe<&2, Dc.Wasm.Decoded<B>>}:
  match m:
    case None{}:
      {==}
    case Some{Old.Wasm.Decoded{x, r}}:
      k(x, r)

# the value of the old decoder's keep
def okeep.inv(-A: Data, -G: Type, z: Bool, +x: A, +r1: List<&2, Word(8n)>, +y: A, +r: List<&2, Word(8n)>,
  +h: {Old.Wasm.decode.keep(A, z, x, r1) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<A>>},
  k: {z == True{} : Bool} -> {x == y : A} -> {r1 == r : List<&2, Word(8n)>} -> G
) -> G:
  match z:
    case False{}:
      none.some(Old.Wasm.Decoded<A>, G, Old.Wasm.Decoded{y, r}, h)
    case True{}:
      od.inj(A, G, x, r1, y, r, h, e1 => e2 => k({==}, e1, e2))

# the byte of the value b that the old decoder reads is the byte of b
def obyte.inv(-G: Type, +b: U32, bs: List<&2, Word(8n)>, +y: U32, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.byte(b, bs) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>},
  k: @rest:List<&2, Word(8n)> -> {Con{Sd.Byte.from_u32(b), rest} == bs : List<&2, Word(8n)>} -> {rest == r : List<&2, Word(8n)>} -> G
) -> G:
  match bs:
    case Nil{}:
      none.some(Old.Wasm.Decoded<U32>, G, Old.Wasm.Decoded{y, r}, h)
    case Con{+c, +rest}:
      okeep.inv(U32, G, U32.is_eq(b, Sd.Byte.to_u32(c)), Sd.Byte.to_u32(c), rest, y, r, h,
        ez => ex => er => k(rest,
          Equal.cong(Word(8n), List<&2, Word(8n)>, d => Con{d, rest}, Sd.Byte.from_u32(b), c, Equal.sym(Word(8n), c, Sd.Byte.from_u32(b), pin(c, b, ez))),
          er))

# a byte whose value is k is the byte of k
def pin.r(+c: Word(8n), k: U32, h: {U32.is_eq(Sd.Byte.to_u32(c), k) == True{} : Bool}) -> {c == Sd.Byte.from_u32(k) : Word(8n)}:
  match k:
    case U32{+kw}:
      +e = Word.cmp_eq(32n, Sd.Word.pad(8n, 24n, c), kw, h)
      %low_pad(8n, 24n, c) : {_ == Sd.Word.low(8n, 24n, kw) : Word(8n)}
      %Equal.sym(Word(32n), Sd.Word.pad(8n, 24n, c), kw, e) : {Sd.Word.low(8n, 24n, _) == Sd.Word.low(8n, 24n, kw) : Word(8n)}
      {==}

# the old decoder's cons, of its items
def ocons.inv(-A: Data, -G: Type, +x: A, m: Maybe<&2, Old.Wasm.Decoded<List<&2, A>>>, +xs: List<&2, A>, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.cons(A, x, m) == Some{Old.Wasm.Decoded{xs, r}} : Maybe<&2, Old.Wasm.Decoded<List<&2, A>>>},
  k: @ys:List<&2, A> -> @r1:List<&2, Word(8n)> -> {m == Some{Old.Wasm.Decoded{ys, r1}} : Maybe<&2, Old.Wasm.Decoded<List<&2, A>>>} ->
    {Con{x, ys} == xs : List<&2, A>} -> {r1 == r : List<&2, Word(8n)>} -> G
) -> G:
  match m:
    case None{}:
      none.some(Old.Wasm.Decoded<List<&2, A>>, G, Old.Wasm.Decoded{xs, r}, h)
    case Some{Old.Wasm.Decoded{+ys, +r1}}:
      od.inj(List<&2, A>, G, Con{x, ys}, r1, xs, r, h, e1 => e2 => k(ys, r1, {==}, e1, e2))

# Nat
# ---

def le.refl(a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      le.refl(p)

def le.succ(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+p 0n:
      ft({Nat.is_le(1n+p, 1n) == True{} : Bool}, h)
    case 1n+p 1n+q:
      le.succ(p, q, h)

def le.lt(a: Nat, b: Nat, c: Nat, h1: {Nat.is_le(a, b) == True{} : Bool}, h2: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case 0n 0n 0n:
      ft({Nat.is_lt(0n, 0n) == True{} : Bool}, h2)
    case 0n 1n+q 0n:
      ft({Nat.is_lt(0n, 0n) == True{} : Bool}, h2)
    case 0n _ 1n+r:
      {==}
    case 1n+p 0n _:
      ft({Nat.is_lt(1n+p, c) == True{} : Bool}, h1)
    case 1n+p 1n+q 0n:
      ft({Nat.is_lt(1n+p, 0n) == True{} : Bool}, h2)
    case 1n+p 1n+q 1n+r:
      le.lt(p, q, r, h1, h2)

def le.trans(a: Nat, b: Nat, c: Nat, h1: {Nat.is_le(a, b) == True{} : Bool}, h2: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_le(a, c) == True{} : Bool}:
  match a b c:
    case 0n _ 0n:
      {==}
    case 0n _ 1n+r:
      {==}
    case 1n+p 0n _:
      ft({Nat.is_le(1n+p, c) == True{} : Bool}, h1)
    case 1n+p 1n+q 0n:
      h2
    case 1n+p 1n+q 1n+r:
      le.trans(p, q, r, h1, h2)

# a value that g turns into o
def MGot(-A: Data, -B: Data, g: A -> Maybe<&2, B>, m: Maybe<&2, A>, o: B) -> Type:
  &x:A -> {m == Some{x} : Maybe<&2, A>} & {g(x) == Some{o} : Maybe<&2, B>}

def mgot.use(-A: Data, -B: Data, -G: Type, -g: A -> Maybe<&2, B>, -m: Maybe<&2, A>, -o: B,
  p: MGot(A, B, g, m, o),
  k: @x:A -> {m == Some{x} : Maybe<&2, A>} -> {g(x) == Some{o} : Maybe<&2, B>} -> G
) -> G:
  match p:
    case (x, (e1, e2)):
      k(x, e1, e2)

# Lengths
# -------

def len(bs: List<&2, Word(8n)>) -> Nat:
  List.length(&2, Word(8n), bs)

# the old decoder gives, of the bytes bs, a value and no more bytes than bs
def Sh(-A: Data, m: Maybe<&2, Old.Wasm.Decoded<A>>, bs: List<&2, Word(8n)>) -> Type:
  @o:A -> @r:List<&2, Word(8n)> -> {m == Some{Old.Wasm.Decoded{o, r}} : Maybe<&2, Old.Wasm.Decoded<A>>} -> {Nat.is_le(len(r), len(bs)) == True{} : Bool}

def sh.keep(-A: Data, z: Bool, +x: A, +rest: List<&2, Word(8n)>, +y: A, +r: List<&2, Word(8n)>,
  +h: {Old.Wasm.decode.keep(A, z, x, rest) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<A>>}
) -> {Nat.is_le(len(r), len(rest)) == True{} : Bool}:
  okeep.inv(A, {Nat.is_le(len(r), len(rest)) == True{} : Bool}, z, x, rest, y, r, h, ez => ex => er =>
    %er : {Nat.is_le(len(_), len(rest)) == True{} : Bool}
    le.refl(len(rest)))

def sh.bind(-A: Data, -B: Data, +bs: List<&2, Word(8n)>, m: Maybe<&2, Old.Wasm.Decoded<A>>, -f: A -> List<&2, Word(8n)> -> Maybe<&2, Old.Wasm.Decoded<B>>,
  +y: B, +r: List<&2, Word(8n)>,
  hm: @o:A -> @r1:List<&2, Word(8n)> -> {m == Some{Old.Wasm.Decoded{o, r1}} : Maybe<&2, Old.Wasm.Decoded<A>>} -> {Nat.is_le(len(r1), len(bs)) == True{} : Bool},
  hf: @o:A -> @r1:List<&2, Word(8n)> -> {f(o, r1) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<B>>} -> {Nat.is_le(len(r), len(r1)) == True{} : Bool},
  h: {Old.Wasm.decode.bind(A, B, m, f) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<B>>}
) -> {Nat.is_le(len(r), len(bs)) == True{} : Bool}:
  obind.inv(A, B, {Nat.is_le(len(r), len(bs)) == True{} : Bool}, m, f, Old.Wasm.Decoded{y, r}, h, +o => +r1 => +e1 => +e2 =>
    le.trans(len(r), len(r1), len(bs), hf(o, r1, e2), hm(o, r1, e1)))

def lt.self(n: Nat) -> {Nat.is_lt(n, 1n+n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      lt.self(p)

# the value of the old decoder's done: what takes all of the bytes
def odone.inv(-A: Data, -G: Type, m: Maybe<&2, Old.Wasm.Decoded<A>>, +y: A,
  h: {Old.Wasm.decode.done(A, m) == Some{y} : Maybe<&2, A>},
  k: {m == Some{Old.Wasm.Decoded{y, Nil{}}} : Maybe<&2, Old.Wasm.Decoded<A>>} -> G
) -> G:
  match m:
    case None{}:
      none.some(A, G, y, h)
    case Some{Old.Wasm.Decoded{x, Nil{}}}:
      k(Equal.cong(A, Maybe<&2, Old.Wasm.Decoded<A>>, z => Some{Old.Wasm.Decoded{z, Nil{}}}, x, y,
        Equal.cong(Maybe<&2, A>, A, z => Maybe.default(&2, A, z, x), Some{x}, Some{y}, h)))
    case Some{Old.Wasm.Decoded{x, Con{_, _}}}:
      none.some(A, G, y, h)

def cons.conv(-A: Data, +x: A, m: Maybe<&2, Old.Wasm.Decoded<List<&2, A>>>) ->
  {conv(List<&2, A>, Old.Wasm.decode.cons(A, x, m)) == Dc.Wasm.decode.cons(A, x, conv(List<&2, A>, m)) : Maybe<&2, Dc.Wasm.Decoded<List<&2, A>>>}:
  match m:
    case None{}:
      {==}
    case Some{Old.Wasm.Decoded{xs, r}}:
      {==}

# the value of a Maybe.map, of its first value
def mmap.inv(-A: Data, -B: Data, -G: Type, m: Maybe<&2, A>, -f: A -> B, -y: B,
  h: {Maybe.map(&2, A, B, f, m) == Some{y} : Maybe<&2, B>},
  k: @x:A -> {m == Some{x} : Maybe<&2, A>} -> {f(x) == y : B} -> G
) -> G:
  match m:
    case None{}:
      none.some(B, G, y, h)
    case Some{+x}:
      k(x, {==}, Equal.cong(Maybe<&2, B>, B, z => Maybe.default(&2, B, z, f(x)), Some{f(x)}, Some{y}, h))

# Some{Nil} is Some{a} only for a = Nil
def od.inj.list(-A: Data, -a: List<&2, A>, h: {Some{Nil{}} == Some{a} : Maybe<&2, List<&2, A>>}) -> {Nil{} == a : List<&2, A>}:
  Equal.cong(Maybe<&2, List<&2, A>>, List<&2, A>, z => Maybe.default(&2, List<&2, A>, z, Nil{}), Some{Nil{}}, Some{a}, h)

# the value of the old decoder's whole: what takes all of its bytes
def owhole.inv(-A: Data, -G: Type, m: Maybe<&2, Old.Wasm.Decoded<A>>, +after: List<&2, Word(8n)>, +y: A, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.whole(A, m, after) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<A>>},
  k: {m == Some{Old.Wasm.Decoded{y, Nil{}}} : Maybe<&2, Old.Wasm.Decoded<A>>} -> {after == r : List<&2, Word(8n)>} -> G
) -> G:
  match m:
    case None{}:
      none.some(Old.Wasm.Decoded<A>, G, Old.Wasm.Decoded{y, r}, h)
    case Some{Old.Wasm.Decoded{+x, Nil{}}}:
      od.inj(A, G, x, after, y, r, h, +ex => +er =>
        k(Equal.cong(A, Maybe<&2, Old.Wasm.Decoded<A>>, z => Some{Old.Wasm.Decoded{z, Nil{}}}, x, y, ex), er))
    case Some{Old.Wasm.Decoded{x, Con{_, _}}}:
      none.some(Old.Wasm.Decoded<A>, G, Old.Wasm.Decoded{y, r}, h)

def lt.le(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_le(1n+a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      h
    case 0n 1n+q:
      match q:
        case 0n:
          {==}
        case 1n+r:
          {==}
    case 1n+p 0n:
      h
    case 1n+p 1n+q:
      lt.le(p, q, h)

def sub.add(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      ft({Nat.add(1n+p, Nat.sub(0n, 1n+p)) == 0n : Nat}, h)
    case 1n+p 1n+(+q):
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, Nat.sub(q, p)), q, sub.add(p, q, h))

# fuel of more than a byte and more is at least 2
def split2(f: Nat, L: Nat, h: {Nat.is_lt(1n+L, f) == True{} : Bool}) -> {f == 2n+Nat.sub(f, 2n) : Nat}:
  match f:
    case 0n:
      ft({0n == 2n+Nat.sub(0n, 2n) : Nat}, h)
    case 1n:
      match L:
        case 0n:
          ft({1n == 2n+Nat.sub(1n, 2n) : Nat}, h)
        case 1n+q:
          ft({1n == 2n+Nat.sub(1n, 2n) : Nat}, h)
    case 2n+g:
      match g:
        case 0n:
          {==}
        case 1n+q:
          {==}

# U32 that compare equal are equal
def u32.eq(+a: U32, +b: U32, h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, w => U32{w}, x, y, Word.cmp_eq(32n, x, y, h))
