# A field and a pair of modules read back
# =======================================

import Base
import ../impl.bend as P
import ../../../shared/target.bend as T
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N

# One byte
# --------

def byte(+n: Nat, h: {Nat.is_le(n, 255n) == True{} : Bool}) -> {Word.to_nat(8n, N.from(8n, n)) == n : Nat}:
  N.fits.eq(8n, n, N.fits.le(8n, n, 255n, h, {==}))

def last(+n: Nat, +tail: T.Bytes(), +h: {Nat.is_lt(n, 128n) == True{} : Bool}) ->
  {P.Field.read(Con{N.from(8n, n), tail}) == Some{P.Field{n, tail}} : Maybe<&2, P.Field>}:
  %Equal.sym(Nat, Word.to_nat(8n, N.from(8n, n)), n, byte(n, K.lt.weak(n, 255n, K.lt.le.lt(n, 128n, 255n, h, {==})))) :
    {P.Field.take(Nat.is_lt(_, 128n), _, tail, _ => P.Field.read(tail)) == Some{P.Field{n, tail}} : Maybe<&2, P.Field>}
  %Equal.sym(Bool, Nat.is_lt(n, 128n), True{}, h) :
    {P.Field.take(_, n, tail, _ => P.Field.read(tail)) == Some{P.Field{n, tail}} : Maybe<&2, P.Field>}
  {==}

# More bytes: n is q times 128, and r more
# ----------------------------------------

# the bytes after the first one hold less
def less(q: Nat, +r: Nat, +n: Nat, +f: Nat, e: {n == Nat.add(Nat.mul(q, 128n), r) : Nat}, h: {Nat.is_le(n, 1n+f) == True{} : Bool}) -> Li.Le(q, f):
  match q:
    case 0n:
      K.le.of_zero(f)
    case 1n++p:
      +g = {(%e : {Nat.is_le(_, 1n+f) == True{} : Bool}; h) : {Nat.is_le(Nat.add(Nat.mul(1n+p, 128n), r), 1n+f) == True{} : Bool}}
      +k = {(%Li.mul.flip(1n+p, 128n) : {Nat.is_le(Nat.add(_, r), 1n+f) == True{} : Bool}; g) : {Nat.is_le(Nat.add(Nat.mul(128n, 1n+p), r), 1n+f) == True{} : Bool}}
      Li.lin([p, r, f], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{128n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}],
        Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (k, {==}))

def high(q: Nat, +r: Nat, +n: Nat, +tail: T.Bytes(), +e: {n == Nat.add(Nat.mul(q, 128n), r) : Nat}, +hr: {Nat.is_le(r, 127n) == True{} : Bool},
  +h: {Nat.is_le(128n, n) == True{} : Bool}) -> {P.Field.high(r, Some{P.Field{q, tail}}) == Some{P.Field{n, tail}} : Maybe<&2, P.Field>}:
  match q:
    case 0n:
      K.ff({P.Field.high(r, Some{P.Field{0n, tail}}) == Some{P.Field{n, tail}} : Maybe<&2, P.Field>},
        K.le.trans(128n, r, 127n, (%e : {Nat.is_le(128n, _) == True{} : Bool}; h), hr))
    case 1n++p:
      Equal.cong(Nat, Maybe<&2, P.Field>, m => Some{P.Field{m, tail}}, Nat.add(r, Nat.mul(128n, 1n+p)), n,
        K.trans3(Nat, Nat.add(r, Nat.mul(128n, 1n+p)), Nat.add(Nat.mul(128n, 1n+p), r), Nat.add(Nat.mul(1n+p, 128n), r), n,
          K.add.comm(r, Nat.mul(128n, 1n+p)),
          Equal.cong(Nat, Nat, m => Nat.add(m, r), Nat.mul(128n, 1n+p), Nat.mul(1n+p, 128n), Li.mul.flip(128n, 1n+p)),
          Equal.sym(Nat, n, Nat.add(Nat.mul(1n+p, 128n), r), e)))

def more(+q: Nat, +r: Nat, +n: Nat, +tail: T.Bytes(), +ys: T.Bytes(), +e: {n == Nat.add(Nat.mul(q, 128n), r) : Nat}, +hr: {Nat.is_le(r, 127n) == True{} : Bool},
  +h: {Nat.is_le(128n, n) == True{} : Bool}, +ih: {P.Field.read(ys) == Some{P.Field{q, tail}} : Maybe<&2, P.Field>}) ->
  {P.Field.read(Con{N.from(8n, Nat.add(128n, r)), ys}) == Some{P.Field{n, tail}} : Maybe<&2, P.Field>}:
  %Equal.sym(Nat, Word.to_nat(8n, N.from(8n, Nat.add(128n, r))), Nat.add(128n, r), byte(Nat.add(128n, r), hr)) :
    {P.Field.take(Nat.is_lt(_, 128n), _, ys, _ => P.Field.read(ys)) == Some{P.Field{n, tail}} : Maybe<&2, P.Field>}
  %Equal.sym(Bool, Nat.is_lt(Nat.add(128n, r), 128n), False{}, K.lt.none(r)) :
    {P.Field.take(_, Nat.add(128n, r), ys, _ => P.Field.read(ys)) == Some{P.Field{n, tail}} : Maybe<&2, P.Field>}
  %Equal.sym(Nat, Nat.sub(Nat.add(128n, r), 128n), r, K.sub.add(128n, r)) :
    {P.Field.high(_, P.Field.read(ys)) == Some{P.Field{n, tail}} : Maybe<&2, P.Field>}
  %Equal.sym(Maybe<&2, P.Field>, P.Field.read(ys), Some{P.Field{q, tail}}, ih) :
    {P.Field.high(r, _) == Some{P.Field{n, tail}} : Maybe<&2, P.Field>}
  high(q, r, n, tail, e, hr, h)

# Fields
# ------

def Goes(+k: Nat, +n: Nat, +tail: T.Bytes()) -> Data:
  {P.Field.read(P.Field.go(k, n, tail)) == Some{P.Field{n, tail}} : Maybe<&2, P.Field>}

def split(b: Bool, +n: Nat, +tail: T.Bytes(), +k: Nat, +hb: {Nat.is_lt(n, 128n) == b : Bool}, +h: {Nat.is_le(n, 1n+k) == True{} : Bool},
  +i: Dv.Is(n, Nat.div(n, 128n), 127n, Nat.mod(n, 128n)), ih: @+m: Nat -> {Nat.is_le(m, k) == True{} : Bool} -> Goes(k, m, tail)) ->
  {P.Field.read(P.Field.write(b, n, tail, m => bs => P.Field.go(k, m, bs))) == Some{P.Field{n, tail}} : Maybe<&2, P.Field>}:
  match b:
    case True{}:
      last(n, tail, hb)
    case False{}:
      (+e, +hr) = i
      more(Nat.div(n, 128n), Nat.mod(n, 128n), n, tail, P.Field.go(k, Nat.div(n, 128n), tail), e, hr, K.lt.not(n, 128n, hb),
        ih(Nat.div(n, 128n), less(Nat.div(n, 128n), Nat.mod(n, 128n), n, k, e, h)))

def goes(k: Nat, +n: Nat, +tail: T.Bytes(), +h: {Nat.is_le(n, k) == True{} : Bool}) -> Goes(k, n, tail):
  match k:
    case 0n:
      %Equal.sym(Nat, n, 0n, K.le.zero(n, h)) : Goes(0n, _, tail)
      {==}
    case 1n++j:
      split(Nat.is_lt(n, 128n), n, tail, j, {==}, h, Dv.divmod.is(n, 127n), m => hm => goes(j, m, tail, hm))

# reading a field gives back its number and the bytes after it
def read_after_put(+n: Nat, +tail: T.Bytes()) -> {P.Field.read(P.Field.put(n, tail)) == Some{P.Field{n, tail}} : Maybe<&2, P.Field>}:
  goes(n, n, tail, K.le.refl(n))

# Modules
# -------

# unpacking gives back both programs
def unpack_after_pack(+ma: T.Bytes(), +he: T.Bytes()) -> {P.Bytes.unpack(P.Bytes.pack(ma, he)) == Some{P.Modules{ma, he}} : Maybe<&2, P.Modules>}:
  +n = List.length(&2, Word(8n), ma)
  +xs = List.append(&2, Word(8n), ma, he)
  +fits = {(%Equal.sym(Nat, List.length(&2, Word(8n), xs), Nat.add(n, List.length(&2, Word(8n), he)), K.len.app(Word(8n), ma, he)) :
    {Nat.is_le(n, _) == True{} : Bool}; K.le.add(n, List.length(&2, Word(8n), he))) : {Nat.is_le(n, List.length(&2, Word(8n), xs)) == True{} : Bool}}
  %Equal.sym(Maybe<&2, P.Field>, P.Field.read(P.Field.put(n, xs)), Some{P.Field{n, xs}}, read_after_put(n, xs)) :
    {P.Bytes.cut(_) == Some{P.Modules{ma, he}} : Maybe<&2, P.Modules>}
  %Equal.sym(Bool, Nat.is_le(n, List.length(&2, Word(8n), xs)), True{}, fits) :
    {Bool.pick(Maybe<&2, P.Modules>, _, Some{P.Modules{List.take(&2, Word(8n), xs, n), List.drop(&2, Word(8n), xs, n)}}, None{}) == Some{P.Modules{ma, he}} : Maybe<&2, P.Modules>}
  K.cong2(T.Bytes(), T.Bytes(), Maybe<&2, P.Modules>, a => b => Some{P.Modules{a, b}}, List.take(&2, Word(8n), xs, n), ma, List.drop(&2, Word(8n), xs, n), he,
    K.take.app(Word(8n), ma, he), K.drop.app(Word(8n), ma, he))
