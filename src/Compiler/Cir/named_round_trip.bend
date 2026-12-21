# compiler: the name section changes no decoding
# ==============================================
#
# Wasm.decode.module reads the module that Wasm.encode.named writes as it
# reads the one that Wasm.encode writes (named.decode, at the end): a
# decoder that reads some bytes reads the same when more bytes follow them
# (the .app lemmas), so the sections of a module that decodes stay as they
# are, with the custom section of the names after them, which
# Wasm.sections.drop_custom drops.

import Base
import ../../Shared/shared.bend as Sd
import ../../Wasm/i32/impl.bend as Wa
import ./impl.bend as Cr
import ./module_round_trip.bend as MO
import ../Machine/routines/input.bend as In
import ../need_big.bend as N

# Decoded values
# --------------

def maybe.T(-A: Data, m: Maybe<&2, A>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{_}:
      Empty

def none.some(-A: Data, -G: Type, -a: A, e: {None{} == Some{a} : Maybe<&2, A>}) -> G:
  Empty.absurd(G, (%e : maybe.T(A, _); Unit{}))

# a decoded value, with the bytes S after its rest
def shift(-A: Data, m: Maybe<&2, Wa.Wasm.Decoded<A>>, +S: List<&2, Word(8n)>) -> Maybe<&2, Wa.Wasm.Decoded<A>>:
  match m:
    case None{}:
      None{}
    case Some{Wa.Wasm.Decoded{x, r}}:
      Some{Wa.Wasm.Decoded{x, List.append(&2, Word(8n), r, S)}}

def shifted(-A: Data, -m1: Maybe<&2, Wa.Wasm.Decoded<A>>, -m2: Maybe<&2, Wa.Wasm.Decoded<A>>, +S: List<&2, Word(8n)>,
  e: {m1 == m2 : Maybe<&2, Wa.Wasm.Decoded<A>>}
) -> {shift(A, m1, S) == shift(A, m2, S) : Maybe<&2, Wa.Wasm.Decoded<A>>}:
  Equal.cong(Maybe<&2, Wa.Wasm.Decoded<A>>, Maybe<&2, Wa.Wasm.Decoded<A>>, m => shift(A, m, S), m1, m2, e)

# Decoders, with bytes after
# --------------------------

def uleb.app.last(z: Bool, ok: Bool, +v: U32, +rest: List<&2, Word(8n)>, +S: List<&2, Word(8n)>, -x: U32, -r: List<&2, Word(8n)>,
  h: {Wa.Wasm.decode.leb.if(z, ok, v, rest, q => None{}) == Some{Wa.Wasm.Decoded{x, r}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
) -> {Wa.Wasm.decode.leb.if(z, ok, v, List.append(&2, Word(8n), rest, S), q => None{}) == Some{Wa.Wasm.Decoded{x, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}:
  match z ok:
    case True{} True{}:
      shifted(U32, Some{Wa.Wasm.Decoded{v, rest}}, Some{Wa.Wasm.Decoded{x, r}}, S, h)
    case True{} False{}:
      none.some(Wa.Wasm.Decoded<U32>, {None{} == Some{Wa.Wasm.Decoded{x, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}, Wa.Wasm.Decoded{x, r}, h)
    case False{} _:
      none.some(Wa.Wasm.Decoded<U32>, {None{} == Some{Wa.Wasm.Decoded{x, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}, Wa.Wasm.Decoded{x, r}, h)

def uleb.app.more.of(m: Maybe<&2, Wa.Wasm.Decoded<U32>>, +v: U32, +S: List<&2, Word(8n)>, -x: U32, -r: List<&2, Word(8n)>,
  -m2: Maybe<&2, Wa.Wasm.Decoded<U32>>,
  ih: @-x2:U32 -> @-r2:List<&2, Word(8n)> -> {m == Some{Wa.Wasm.Decoded{x2, r2}} : Maybe<&2, Wa.Wasm.Decoded<U32>>} ->
    {m2 == Some{Wa.Wasm.Decoded{x2, List.append(&2, Word(8n), r2, S)}} : Maybe<&2, Wa.Wasm.Decoded<U32>>},
  h: {Wa.Wasm.decode.leb.more(v, m) == Some{Wa.Wasm.Decoded{x, r}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
) -> {Wa.Wasm.decode.leb.more(v, m2) == Some{Wa.Wasm.Decoded{x, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}:
  match m:
    case None{}:
      none.some(Wa.Wasm.Decoded<U32>, {Wa.Wasm.decode.leb.more(v, m2) == Some{Wa.Wasm.Decoded{x, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}, Wa.Wasm.Decoded{x, r}, h)
    case Some{Wa.Wasm.Decoded{+x2, +r2}}:
      %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<U32>>, m2, Some{Wa.Wasm.Decoded{x2, List.append(&2, Word(8n), r2, S)}}, ih(x2, r2, {==})) : {Wa.Wasm.decode.leb.more(v, _) == Some{Wa.Wasm.Decoded{x, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
      shifted(U32, Some{Wa.Wasm.Decoded{U32.or(U32.and(v, 127), U32.shln(x2, 7n)), r2}}, Some{Wa.Wasm.Decoded{x, r}}, S, h)

def uleb.app.more(z: Bool, +v: U32, +p: Nat, +rest: List<&2, Word(8n)>, +S: List<&2, Word(8n)>, -x: U32, -r: List<&2, Word(8n)>,
  ih: @-x2:U32 -> @-r2:List<&2, Word(8n)> -> {Wa.Wasm.decode.uleb(1n+p, rest) == Some{Wa.Wasm.Decoded{x2, r2}} : Maybe<&2, Wa.Wasm.Decoded<U32>>} ->
    {Wa.Wasm.decode.uleb(1n+p, List.append(&2, Word(8n), rest, S)) == Some{Wa.Wasm.Decoded{x2, List.append(&2, Word(8n), r2, S)}} : Maybe<&2, Wa.Wasm.Decoded<U32>>},
  h: {Wa.Wasm.decode.leb.if(z, True{}, v, rest, q => Wa.Wasm.decode.leb.more(v, Wa.Wasm.decode.uleb(1n+p, q))) == Some{Wa.Wasm.Decoded{x, r}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
) -> {Wa.Wasm.decode.leb.if(z, True{}, v, List.append(&2, Word(8n), rest, S), q => Wa.Wasm.decode.leb.more(v, Wa.Wasm.decode.uleb(1n+p, q))) == Some{Wa.Wasm.Decoded{x, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}:
  match z:
    case True{}:
      shifted(U32, Some{Wa.Wasm.Decoded{v, rest}}, Some{Wa.Wasm.Decoded{x, r}}, S, h)
    case False{}:
      uleb.app.more.of(Wa.Wasm.decode.uleb(1n+p, rest), v, S, x, r, Wa.Wasm.decode.uleb(1n+p, List.append(&2, Word(8n), rest, S)), ih, h)

def uleb.nil(n: Nat) -> {Wa.Wasm.decode.uleb(n, []) == None{} : Maybe<&2, Wa.Wasm.Decoded<U32>>}:
  match n:
    case 8n+p:
      {==}
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}

# an unsigned LEB128 number
def uleb.app(n: Nat, bs: List<&2, Word(8n)>, +S: List<&2, Word(8n)>, -x: U32, -r: List<&2, Word(8n)>,
  h: {Wa.Wasm.decode.uleb(n, bs) == Some{Wa.Wasm.Decoded{x, r}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
) -> {Wa.Wasm.decode.uleb(n, List.append(&2, Word(8n), bs, S)) == Some{Wa.Wasm.Decoded{x, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}:
  match n bs:
    case _ Nil{}:
      none.some(Wa.Wasm.Decoded<U32>, {Wa.Wasm.decode.uleb(n, S) == Some{Wa.Wasm.Decoded{x, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}, Wa.Wasm.Decoded{x, r},
        Equal.trans(Maybe<&2, Wa.Wasm.Decoded<U32>>, None{}, Wa.Wasm.decode.uleb(n, []), Some{Wa.Wasm.Decoded{x, r}},
          Equal.sym(Maybe<&2, Wa.Wasm.Decoded<U32>>, Wa.Wasm.decode.uleb(n, []), None{}, uleb.nil(n)), h))
    case 8n+(+p) Con{+b, +rest}:
      uleb.app.more(U32.is_lt(Sd.Byte.to_u32(b), 128), Sd.Byte.to_u32(b), p, rest, S, x, r,
        x2 => r2 => e => uleb.app(1n+p, rest, S, x2, r2, e), h)
    case 0n Con{+b, +rest}:
      uleb.app.last(U32.is_lt(Sd.Byte.to_u32(b), 128), U32.is_lt(Sd.Byte.to_u32(b), U32.shln(1, 0n)), Sd.Byte.to_u32(b), rest, S, x, r, h)
    case 1n Con{+b, +rest}:
      uleb.app.last(U32.is_lt(Sd.Byte.to_u32(b), 128), U32.is_lt(Sd.Byte.to_u32(b), U32.shln(1, 1n)), Sd.Byte.to_u32(b), rest, S, x, r, h)
    case 2n Con{+b, +rest}:
      uleb.app.last(U32.is_lt(Sd.Byte.to_u32(b), 128), U32.is_lt(Sd.Byte.to_u32(b), U32.shln(1, 2n)), Sd.Byte.to_u32(b), rest, S, x, r, h)
    case 3n Con{+b, +rest}:
      uleb.app.last(U32.is_lt(Sd.Byte.to_u32(b), 128), U32.is_lt(Sd.Byte.to_u32(b), U32.shln(1, 3n)), Sd.Byte.to_u32(b), rest, S, x, r, h)
    case 4n Con{+b, +rest}:
      uleb.app.last(U32.is_lt(Sd.Byte.to_u32(b), 128), U32.is_lt(Sd.Byte.to_u32(b), U32.shln(1, 4n)), Sd.Byte.to_u32(b), rest, S, x, r, h)
    case 5n Con{+b, +rest}:
      uleb.app.last(U32.is_lt(Sd.Byte.to_u32(b), 128), U32.is_lt(Sd.Byte.to_u32(b), U32.shln(1, 5n)), Sd.Byte.to_u32(b), rest, S, x, r, h)
    case 6n Con{+b, +rest}:
      uleb.app.last(U32.is_lt(Sd.Byte.to_u32(b), 128), U32.is_lt(Sd.Byte.to_u32(b), U32.shln(1, 6n)), Sd.Byte.to_u32(b), rest, S, x, r, h)
    case 7n Con{+b, +rest}:
      uleb.app.last(U32.is_lt(Sd.Byte.to_u32(b), 128), U32.is_lt(Sd.Byte.to_u32(b), U32.shln(1, 7n)), Sd.Byte.to_u32(b), rest, S, x, r, h)

def has.zero(xs: List<&2, Word(8n)>, +n: U32, h: {U32.is_zero(n) == True{} : Bool}) -> {Wa.Wasm.has(xs, n) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{_, +rest}:
      %Equal.sym(Bool, U32.is_zero(n), True{}, h) : {Wa.Wasm.has.if(_, u => Wa.Wasm.has(rest, U32.sub(n, 1))) == True{} : Bool}
      {==}

def has.app.if(z: Bool, -m1: Bool, -m2: Bool, ih: {m1 == True{} : Bool} -> {m2 == True{} : Bool},
  h: {Wa.Wasm.has.if(z, u => m1) == True{} : Bool}
) -> {Wa.Wasm.has.if(z, u => m2) == True{} : Bool}:
  match z:
    case True{}:
      {==}
    case False{}:
      ih(h)

# at least n bytes, with more after them
def has.app(xs: List<&2, Word(8n)>, +S: List<&2, Word(8n)>, +n: U32,
  h: {Wa.Wasm.has(xs, n) == True{} : Bool}
) -> {Wa.Wasm.has(List.append(&2, Word(8n), xs, S), n) == True{} : Bool}:
  match xs:
    case Nil{}:
      has.zero(S, n, h)
    case Con{_, +rest}:
      has.app.if(U32.is_zero(n), Wa.Wasm.has(rest, U32.sub(n, 1)), Wa.Wasm.has(List.append(&2, Word(8n), rest, S), U32.sub(n, 1)),
        e => has.app(rest, S, U32.sub(n, 1), e), h)

def count.app.if(z: Bool, -z2: Bool, +n: U32, +r1: List<&2, Word(8n)>, +S: List<&2, Word(8n)>, -k: Nat, -r: List<&2, Word(8n)>,
  ez: {z == True{} : Bool} -> {z2 == True{} : Bool},
  h: {Wa.Wasm.decode.count.if(z, n, r1) == Some{Wa.Wasm.Decoded{k, r}} : Maybe<&2, Wa.Wasm.Decoded<Nat>>}
) -> {Wa.Wasm.decode.count.if(z2, n, List.append(&2, Word(8n), r1, S)) == Some{Wa.Wasm.Decoded{k, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<Nat>>}:
  match z:
    case True{}:
      %Equal.sym(Bool, z2, True{}, ez({==})) : {Wa.Wasm.decode.count.if(_, n, List.append(&2, Word(8n), r1, S)) == Some{Wa.Wasm.Decoded{k, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<Nat>>}
      shifted(Nat, Some{Wa.Wasm.Decoded{U32.to_nat(n), r1}}, Some{Wa.Wasm.Decoded{k, r}}, S, h)
    case False{}:
      none.some(Wa.Wasm.Decoded<Nat>, {Wa.Wasm.decode.count.if(z2, n, List.append(&2, Word(8n), r1, S)) == Some{Wa.Wasm.Decoded{k, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<Nat>>}, Wa.Wasm.Decoded{k, r}, h)

def count.app.of(m: Maybe<&2, Wa.Wasm.Decoded<U32>>, -m2: Maybe<&2, Wa.Wasm.Decoded<U32>>, +S: List<&2, Word(8n)>, -k: Nat, -r: List<&2, Word(8n)>,
  ih: @-x:U32 -> @-r2:List<&2, Word(8n)> -> {m == Some{Wa.Wasm.Decoded{x, r2}} : Maybe<&2, Wa.Wasm.Decoded<U32>>} ->
    {m2 == Some{Wa.Wasm.Decoded{x, List.append(&2, Word(8n), r2, S)}} : Maybe<&2, Wa.Wasm.Decoded<U32>>},
  h: {Wa.Wasm.decode.bind(U32, Nat, m, +n => +r1 => Wa.Wasm.decode.count.if(Wa.Wasm.has(r1, n), n, r1)) == Some{Wa.Wasm.Decoded{k, r}} : Maybe<&2, Wa.Wasm.Decoded<Nat>>}
) -> {Wa.Wasm.decode.bind(U32, Nat, m2, +n => +r1 => Wa.Wasm.decode.count.if(Wa.Wasm.has(r1, n), n, r1)) == Some{Wa.Wasm.Decoded{k, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<Nat>>}:
  match m:
    case None{}:
      none.some(Wa.Wasm.Decoded<Nat>, {Wa.Wasm.decode.bind(U32, Nat, m2, +n => +r1 => Wa.Wasm.decode.count.if(Wa.Wasm.has(r1, n), n, r1)) == Some{Wa.Wasm.Decoded{k, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<Nat>>}, Wa.Wasm.Decoded{k, r}, h)
    case Some{Wa.Wasm.Decoded{+n, +r1}}:
      %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<U32>>, m2, Some{Wa.Wasm.Decoded{n, List.append(&2, Word(8n), r1, S)}}, ih(n, r1, {==})) : {Wa.Wasm.decode.bind(U32, Nat, _, +n2 => +r2 => Wa.Wasm.decode.count.if(Wa.Wasm.has(r2, n2), n2, r2)) == Some{Wa.Wasm.Decoded{k, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<Nat>>}
      count.app.if(Wa.Wasm.has(r1, n), Wa.Wasm.has(List.append(&2, Word(8n), r1, S), n), n, r1, S, k, r, e => has.app(r1, S, n, e), h)

# the number of bytes before them
def count.app(+bs: List<&2, Word(8n)>, +S: List<&2, Word(8n)>, -k: Nat, -r: List<&2, Word(8n)>,
  h: {Wa.Wasm.decode.count(bs) == Some{Wa.Wasm.Decoded{k, r}} : Maybe<&2, Wa.Wasm.Decoded<Nat>>}
) -> {Wa.Wasm.decode.count(List.append(&2, Word(8n), bs, S)) == Some{Wa.Wasm.Decoded{k, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<Nat>>}:
  count.app.of(Wa.Wasm.decode.u32(bs), Wa.Wasm.decode.u32(List.append(&2, Word(8n), bs, S)), S, k, r,
    x => r2 => e => uleb.app(32n, bs, S, x, r2, e), h)

def take.app.of(+b: Word(8n), m: Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>, -m2: Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>, +S: List<&2, Word(8n)>, -c: List<&2, Word(8n)>, -r: List<&2, Word(8n)>,
  ih: @-c2:List<&2, Word(8n)> -> @-r2:List<&2, Word(8n)> -> {m == Some{Wa.Wasm.Decoded{c2, r2}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>} ->
    {m2 == Some{Wa.Wasm.Decoded{c2, List.append(&2, Word(8n), r2, S)}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>},
  h: {Wa.Wasm.decode.cons(Word(8n), b, m) == Some{Wa.Wasm.Decoded{c, r}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>}
) -> {Wa.Wasm.decode.cons(Word(8n), b, m2) == Some{Wa.Wasm.Decoded{c, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>}:
  match m:
    case None{}:
      none.some(Wa.Wasm.Decoded<List<&2, Word(8n)>>, {Wa.Wasm.decode.cons(Word(8n), b, m2) == Some{Wa.Wasm.Decoded{c, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>}, Wa.Wasm.Decoded{c, r}, h)
    case Some{Wa.Wasm.Decoded{+c2, +r2}}:
      %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>, m2, Some{Wa.Wasm.Decoded{c2, List.append(&2, Word(8n), r2, S)}}, ih(c2, r2, {==})) : {Wa.Wasm.decode.cons(Word(8n), b, _) == Some{Wa.Wasm.Decoded{c, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>}
      shifted(List<&2, Word(8n)>, Some{Wa.Wasm.Decoded{Con{b, c2}, r2}}, Some{Wa.Wasm.Decoded{c, r}}, S, h)

# n bytes
def take.app(n: Nat, bs: List<&2, Word(8n)>, +S: List<&2, Word(8n)>, -c: List<&2, Word(8n)>, -r: List<&2, Word(8n)>,
  h: {Wa.Wasm.decode.take(n, bs) == Some{Wa.Wasm.Decoded{c, r}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>}
) -> {Wa.Wasm.decode.take(n, List.append(&2, Word(8n), bs, S)) == Some{Wa.Wasm.Decoded{c, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>}:
  match n:
    case 0n:
      shifted(List<&2, Word(8n)>, Some{Wa.Wasm.Decoded{Nil{}, bs}}, Some{Wa.Wasm.Decoded{c, r}}, S, h)
    case 1n+(+p):
      match bs:
        case Nil{}:
          none.some(Wa.Wasm.Decoded<List<&2, Word(8n)>>, {Wa.Wasm.decode.take(1n+p, S) == Some{Wa.Wasm.Decoded{c, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>}, Wa.Wasm.Decoded{c, r}, h)
        case Con{+b, +rest}:
          take.app.of(b, Wa.Wasm.decode.take(p, rest), Wa.Wasm.decode.take(p, List.append(&2, Word(8n), rest, S)), S, c, r,
            c2 => r2 => e => take.app(p, rest, S, c2, r2, e), h)

def section.app.take(+id: Word(8n), m: Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>, -m2: Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>, +S: List<&2, Word(8n)>, -x: Wa.Wasm.Section, -r: List<&2, Word(8n)>,
  ih: @-c:List<&2, Word(8n)> -> @-r2:List<&2, Word(8n)> -> {m == Some{Wa.Wasm.Decoded{c, r2}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>} ->
    {m2 == Some{Wa.Wasm.Decoded{c, List.append(&2, Word(8n), r2, S)}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>},
  h: {Wa.Wasm.decode.bind(List<&2, Word(8n)>, Wa.Wasm.Section, m, c2 => r2 => Some{Wa.Wasm.Decoded{Wa.Wasm.Section{Sd.Byte.to_u32(id), c2}, r2}}) == Some{Wa.Wasm.Decoded{x, r}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Section>>}
) -> {Wa.Wasm.decode.bind(List<&2, Word(8n)>, Wa.Wasm.Section, m2, c2 => r2 => Some{Wa.Wasm.Decoded{Wa.Wasm.Section{Sd.Byte.to_u32(id), c2}, r2}}) == Some{Wa.Wasm.Decoded{x, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Section>>}:
  match m:
    case None{}:
      none.some(Wa.Wasm.Decoded<Wa.Wasm.Section>, {Wa.Wasm.decode.bind(List<&2, Word(8n)>, Wa.Wasm.Section, m2, c2 => r2 => Some{Wa.Wasm.Decoded{Wa.Wasm.Section{Sd.Byte.to_u32(id), c2}, r2}}) == Some{Wa.Wasm.Decoded{x, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Section>>}, Wa.Wasm.Decoded{x, r}, h)
    case Some{Wa.Wasm.Decoded{+c, +r2}}:
      %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>, m2, Some{Wa.Wasm.Decoded{c, List.append(&2, Word(8n), r2, S)}}, ih(c, r2, {==})) : {Wa.Wasm.decode.bind(List<&2, Word(8n)>, Wa.Wasm.Section, _, c2 => r2 => Some{Wa.Wasm.Decoded{Wa.Wasm.Section{Sd.Byte.to_u32(id), c2}, r2}}) == Some{Wa.Wasm.Decoded{x, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Section>>}
      shifted(Wa.Wasm.Section, Some{Wa.Wasm.Decoded{Wa.Wasm.Section{Sd.Byte.to_u32(id), c}, r2}}, Some{Wa.Wasm.Decoded{x, r}}, S, h)

def section.app.count(+id: Word(8n), m: Maybe<&2, Wa.Wasm.Decoded<Nat>>, -m2: Maybe<&2, Wa.Wasm.Decoded<Nat>>, +S: List<&2, Word(8n)>, -x: Wa.Wasm.Section, -r: List<&2, Word(8n)>,
  ih: @-k:Nat -> @-r1:List<&2, Word(8n)> -> {m == Some{Wa.Wasm.Decoded{k, r1}} : Maybe<&2, Wa.Wasm.Decoded<Nat>>} ->
    {m2 == Some{Wa.Wasm.Decoded{k, List.append(&2, Word(8n), r1, S)}} : Maybe<&2, Wa.Wasm.Decoded<Nat>>},
  h: {Wa.Wasm.decode.bind(Nat, Wa.Wasm.Section, m, n => r1 =>
    Wa.Wasm.decode.bind(List<&2, Word(8n)>, Wa.Wasm.Section, Wa.Wasm.decode.take(n, r1), c2 => r2 => Some{Wa.Wasm.Decoded{Wa.Wasm.Section{Sd.Byte.to_u32(id), c2}, r2}})) == Some{Wa.Wasm.Decoded{x, r}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Section>>}
) -> {Wa.Wasm.decode.bind(Nat, Wa.Wasm.Section, m2, n => r1 =>
    Wa.Wasm.decode.bind(List<&2, Word(8n)>, Wa.Wasm.Section, Wa.Wasm.decode.take(n, r1), c2 => r2 => Some{Wa.Wasm.Decoded{Wa.Wasm.Section{Sd.Byte.to_u32(id), c2}, r2}})) == Some{Wa.Wasm.Decoded{x, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Section>>}:
  match m:
    case None{}:
      none.some(Wa.Wasm.Decoded<Wa.Wasm.Section>, {Wa.Wasm.decode.bind(Nat, Wa.Wasm.Section, m2, n => r1 =>
        Wa.Wasm.decode.bind(List<&2, Word(8n)>, Wa.Wasm.Section, Wa.Wasm.decode.take(n, r1), c2 => r2 => Some{Wa.Wasm.Decoded{Wa.Wasm.Section{Sd.Byte.to_u32(id), c2}, r2}})) == Some{Wa.Wasm.Decoded{x, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Section>>}, Wa.Wasm.Decoded{x, r}, h)
    case Some{Wa.Wasm.Decoded{+k, +r1}}:
      %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<Nat>>, m2, Some{Wa.Wasm.Decoded{k, List.append(&2, Word(8n), r1, S)}}, ih(k, r1, {==})) : {Wa.Wasm.decode.bind(Nat, Wa.Wasm.Section, _, n => r3 =>
        Wa.Wasm.decode.bind(List<&2, Word(8n)>, Wa.Wasm.Section, Wa.Wasm.decode.take(n, r3), c2 => r2 => Some{Wa.Wasm.Decoded{Wa.Wasm.Section{Sd.Byte.to_u32(id), c2}, r2}})) == Some{Wa.Wasm.Decoded{x, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Section>>}
      section.app.take(id, Wa.Wasm.decode.take(k, r1), Wa.Wasm.decode.take(k, List.append(&2, Word(8n), r1, S)), S, x, r,
        c => r2 => e => take.app(k, r1, S, c, r2, e), h)

# a section
def section.app(bs: List<&2, Word(8n)>, +S: List<&2, Word(8n)>, -x: Wa.Wasm.Section, -r: List<&2, Word(8n)>,
  h: {Wa.Wasm.decode.section(bs) == Some{Wa.Wasm.Decoded{x, r}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Section>>}
) -> {Wa.Wasm.decode.section(List.append(&2, Word(8n), bs, S)) == Some{Wa.Wasm.Decoded{x, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Section>>}:
  match bs:
    case Nil{}:
      none.some(Wa.Wasm.Decoded<Wa.Wasm.Section>, {Wa.Wasm.decode.section(S) == Some{Wa.Wasm.Decoded{x, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Section>>}, Wa.Wasm.Decoded{x, r}, h)
    case Con{+id, +rest}:
      section.app.count(id, Wa.Wasm.decode.count(rest), Wa.Wasm.decode.count(List.append(&2, Word(8n), rest, S)), S, x, r,
        k => r1 => e => count.app(rest, S, k, r1, e), h)

def sections.app.rest(+x: Wa.Wasm.Section, m: Maybe<&2, List<&2, Wa.Wasm.Section>>, -m2: Maybe<&2, List<&2, Wa.Wasm.Section>>, -ss: List<&2, Wa.Wasm.Section>, +ts: List<&2, Wa.Wasm.Section>,
  ih: @-ss2:List<&2, Wa.Wasm.Section> -> {m == Some{ss2} : Maybe<&2, List<&2, Wa.Wasm.Section>>} -> {m2 == Some{List.append(&2, Wa.Wasm.Section, ss2, ts)} : Maybe<&2, List<&2, Wa.Wasm.Section>>},
  h: {Wa.Wasm.decode.sections.cons(x, m) == Some{ss} : Maybe<&2, List<&2, Wa.Wasm.Section>>}
) -> {Wa.Wasm.decode.sections.cons(x, m2) == Some{List.append(&2, Wa.Wasm.Section, ss, ts)} : Maybe<&2, List<&2, Wa.Wasm.Section>>}:
  match m:
    case None{}:
      none.some(List<&2, Wa.Wasm.Section>, {Wa.Wasm.decode.sections.cons(x, m2) == Some{List.append(&2, Wa.Wasm.Section, ss, ts)} : Maybe<&2, List<&2, Wa.Wasm.Section>>}, ss, h)
    case Some{+ss2}:
      %Equal.sym(Maybe<&2, List<&2, Wa.Wasm.Section>>, m2, Some{List.append(&2, Wa.Wasm.Section, ss2, ts)}, ih(ss2, {==})) : {Wa.Wasm.decode.sections.cons(x, _) == Some{List.append(&2, Wa.Wasm.Section, ss, ts)} : Maybe<&2, List<&2, Wa.Wasm.Section>>}
      Equal.cong(Maybe<&2, List<&2, Wa.Wasm.Section>>, Maybe<&2, List<&2, Wa.Wasm.Section>>, q => Maybe.bind(&2, List<&2, Wa.Wasm.Section>, List<&2, Wa.Wasm.Section>, q, l => Some{List.append(&2, Wa.Wasm.Section, l, ts)}), Some{Con{x, ss2}}, Some{ss}, h)

def sections.app.got(m: Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Section>>, -m2: Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Section>>, +p: Nat, +g: Nat, +S: List<&2, Word(8n)>, -ss: List<&2, Wa.Wasm.Section>, +ts: List<&2, Wa.Wasm.Section>,
  ih: @-x:Wa.Wasm.Section -> @-r:List<&2, Word(8n)> -> {m == Some{Wa.Wasm.Decoded{x, r}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Section>>} ->
    {m2 == Some{Wa.Wasm.Decoded{x, List.append(&2, Word(8n), r, S)}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Section>>},
  ihr: @+r:List<&2, Word(8n)> -> @-ss2:List<&2, Wa.Wasm.Section> -> {Wa.Wasm.decode.sections(p, r) == Some{ss2} : Maybe<&2, List<&2, Wa.Wasm.Section>>} ->
    {Wa.Wasm.decode.sections(g, List.append(&2, Word(8n), r, S)) == Some{List.append(&2, Wa.Wasm.Section, ss2, ts)} : Maybe<&2, List<&2, Wa.Wasm.Section>>},
  h: {Wa.Wasm.decode.sections.got(m, r => Wa.Wasm.decode.sections(p, r)) == Some{ss} : Maybe<&2, List<&2, Wa.Wasm.Section>>}
) -> {Wa.Wasm.decode.sections.got(m2, r => Wa.Wasm.decode.sections(g, r)) == Some{List.append(&2, Wa.Wasm.Section, ss, ts)} : Maybe<&2, List<&2, Wa.Wasm.Section>>}:
  match m:
    case None{}:
      none.some(List<&2, Wa.Wasm.Section>, {Wa.Wasm.decode.sections.got(m2, r => Wa.Wasm.decode.sections(g, r)) == Some{List.append(&2, Wa.Wasm.Section, ss, ts)} : Maybe<&2, List<&2, Wa.Wasm.Section>>}, ss, h)
    case Some{Wa.Wasm.Decoded{+x, +r}}:
      %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Section>>, m2, Some{Wa.Wasm.Decoded{x, List.append(&2, Word(8n), r, S)}}, ih(x, r, {==})) : {Wa.Wasm.decode.sections.got(_, r2 => Wa.Wasm.decode.sections(g, r2)) == Some{List.append(&2, Wa.Wasm.Section, ss, ts)} : Maybe<&2, List<&2, Wa.Wasm.Section>>}
      sections.app.rest(x, Wa.Wasm.decode.sections(p, r), Wa.Wasm.decode.sections(g, List.append(&2, Word(8n), r, S)), ss, ts,
        ss2 => e => ihr(r, ss2, e), h)

# the sections of bs, then those of S, which decode alone with any more fuel
def sections.app(f: Nat, bs: List<&2, Word(8n)>, +S: List<&2, Word(8n)>, -ss: List<&2, Wa.Wasm.Section>, +ts: List<&2, Wa.Wasm.Section>,
  hS: @+e:Nat -> {Wa.Wasm.decode.sections(Nat.add(e, List.length(&2, Word(8n), S)), S) == Some{ts} : Maybe<&2, List<&2, Wa.Wasm.Section>>},
  h: {Wa.Wasm.decode.sections(f, bs) == Some{ss} : Maybe<&2, List<&2, Wa.Wasm.Section>>}
) -> {Wa.Wasm.decode.sections(Nat.add(f, List.length(&2, Word(8n), S)), List.append(&2, Word(8n), bs, S)) == Some{List.append(&2, Wa.Wasm.Section, ss, ts)} : Maybe<&2, List<&2, Wa.Wasm.Section>>}:
  match f bs:
    case _ Nil{}:
      +e = Equal.cong(Maybe<&2, List<&2, Wa.Wasm.Section>>, List<&2, Wa.Wasm.Section>, q => Maybe.default(&2, List<&2, Wa.Wasm.Section>, q, []), Some{[]}, Some{ss}, h)
      %e : {Wa.Wasm.decode.sections(Nat.add(f, List.length(&2, Word(8n), S)), S) == Some{List.append(&2, Wa.Wasm.Section, _, ts)} : Maybe<&2, List<&2, Wa.Wasm.Section>>}
      hS(f)
    case 0n Con{_, _}:
      none.some(List<&2, Wa.Wasm.Section>, {Wa.Wasm.decode.sections(List.length(&2, Word(8n), S), List.append(&2, Word(8n), bs, S)) == Some{List.append(&2, Wa.Wasm.Section, ss, ts)} : Maybe<&2, List<&2, Wa.Wasm.Section>>}, ss, h)
    case 1n+(+p) Con{+b, +rest}:
      sections.app.got(Wa.Wasm.decode.section(Con{b, rest}), Wa.Wasm.decode.section(Con{b, List.append(&2, Word(8n), rest, S)}),
        p, Nat.add(p, List.length(&2, Word(8n), S)), S, ss, ts,
        x => r => e => section.app(Con{b, rest}, S, x, r, e),
        r => ss2 => e => sections.app(p, r, S, ss2, ts, hS, e), h)

# Custom sections
# ---------------

def drop_custom.app.if(z: Bool, +s1: Wa.Wasm.Section, -l1: List<&2, Wa.Wasm.Section>, -l2: List<&2, Wa.Wasm.Section>, +ys2: List<&2, Wa.Wasm.Section>,
  ih: {l1 == List.append(&2, Wa.Wasm.Section, l2, ys2) : List<&2, Wa.Wasm.Section>}
) -> {Wa.Wasm.sections.drop_custom.if(z, s1, l1) ==
    List.append(&2, Wa.Wasm.Section, Wa.Wasm.sections.drop_custom.if(z, s1, l2), ys2) : List<&2, Wa.Wasm.Section>}:
  match z:
    case True{}:
      ih
    case False{}:
      Equal.cong(List<&2, Wa.Wasm.Section>, List<&2, Wa.Wasm.Section>, l => Con{s1, l}, l1, List.append(&2, Wa.Wasm.Section, l2, ys2), ih)

def drop_custom.app(xs: List<&2, Wa.Wasm.Section>, +ys: List<&2, Wa.Wasm.Section>) ->
  {Wa.Wasm.sections.drop_custom(List.append(&2, Wa.Wasm.Section, xs, ys)) ==
    List.append(&2, Wa.Wasm.Section, Wa.Wasm.sections.drop_custom(xs), Wa.Wasm.sections.drop_custom(ys)) : List<&2, Wa.Wasm.Section>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+s1, +rest}:
      drop_custom.app.if(Wa.Wasm.section.is_custom(s1), s1,
        Wa.Wasm.sections.drop_custom(List.append(&2, Wa.Wasm.Section, rest, ys)), Wa.Wasm.sections.drop_custom(rest),
        Wa.Wasm.sections.drop_custom(ys), drop_custom.app(rest, ys))

# the name section is a custom section
def names.custom(+ns: List<&2, List<&2, Word(8n)>>) ->
  {Wa.Wasm.section.is_custom(Wa.Wasm.Section{0, Cr.Wasm.encode.names(ns)}) == True{} : Bool}:
  {==}

# its content has fewer bytes than a U32 counts when Wasm.length32 counts them
def names.fits(+c: List<&2, Word(8n)>, +len: U32,
  h: {Wa.Wasm.length32(c) == Some{len} : Maybe<&2, U32>}
) -> {MO.fits.bytes(c) == True{} : Bool}:
  +e = In.in.len32_go_nat(c, 0, len, h)
  MO.fits.of_le(c, len, N.le_rw_l(U32.to_nat(len), List.length(&2, Word(8n), c), U32.to_nat(len),
    Equal.trans(Nat, U32.to_nat(len), Nat.add(U32.to_nat(0), List.length(&2, Word(8n), c)), List.length(&2, Word(8n), c),
      Equal.sym(Nat, Nat.add(U32.to_nat(0), List.length(&2, Word(8n), c)), U32.to_nat(len), e), N.zero_add(List.length(&2, Word(8n), c))),
    N.le_refl(U32.to_nat(len))))

# The round trip
# --------------

def named.sections.of(m: Maybe<&2, List<&2, Wa.Wasm.Section>>, +ys: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, -X: Wa.Wasm.Module,
  fc: {MO.fits.bytes(c) == True{} : Bool},
  cc: {Wa.Wasm.section.is_custom(Wa.Wasm.Section{0, c}) == True{} : Bool},
  em: {Wa.Wasm.decode.sections(List.length(&2, Word(8n), ys), ys) == m : Maybe<&2, List<&2, Wa.Wasm.Section>>},
  rt: {Wa.Wasm.decode.module.sections(m) == Some{X} : Maybe<&2, Wa.Wasm.Module>}
) -> {Wa.Wasm.decode.module.sections(Wa.Wasm.decode.sections(List.length(&2, Word(8n), List.append(&2, Word(8n), ys, Cr.Wasm.encode.section(0, c, []))), List.append(&2, Word(8n), ys, Cr.Wasm.encode.section(0, c, [])))) == Some{X} : Maybe<&2, Wa.Wasm.Module>}:
  match m:
    case None{}:
      none.some(Wa.Wasm.Module, {Wa.Wasm.decode.module.sections(Wa.Wasm.decode.sections(List.length(&2, Word(8n), List.append(&2, Word(8n), ys, Cr.Wasm.encode.section(0, c, []))), List.append(&2, Word(8n), ys, Cr.Wasm.encode.section(0, c, [])))) == Some{X} : Maybe<&2, Wa.Wasm.Module>}, X, rt)
    case Some{+ss}:
      +sec0 = {Wa.Wasm.Section{0, c} : Wa.Wasm.Section}
      hS : @+e:Nat -> {Wa.Wasm.decode.sections(Nat.add(e, List.length(&2, Word(8n), Cr.Wasm.encode.section(0, c, []))), Cr.Wasm.encode.section(0, c, [])) == Some{[sec0]} : Maybe<&2, List<&2, Wa.Wasm.Section>>} =
        e => MO.secs.step(e, 0, c, [], [], fc, MO.secs.nil(Nat.add(Nat.add(e, List.length(&2, Word(8n), Cr.Wasm.encode.sized(c))), 0n)))
      +q = sections.app(List.length(&2, Word(8n), ys), ys, Cr.Wasm.encode.section(0, c, []), ss, [sec0], hS, em)
      +d1 = {(
        %Equal.sym(Bool, Wa.Wasm.section.is_custom(sec0), True{}, cc) :
          {List.append(&2, Wa.Wasm.Section, Wa.Wasm.sections.drop_custom(ss), Wa.Wasm.sections.drop_custom.if(_, sec0, [])) == Wa.Wasm.sections.drop_custom(ss) : List<&2, Wa.Wasm.Section>}
        MO.app.nil(Wa.Wasm.Section, Wa.Wasm.sections.drop_custom(ss))) :
        {List.append(&2, Wa.Wasm.Section, Wa.Wasm.sections.drop_custom(ss), Wa.Wasm.sections.drop_custom([sec0])) == Wa.Wasm.sections.drop_custom(ss) : List<&2, Wa.Wasm.Section>}}
      +e1 = Equal.trans(List<&2, Wa.Wasm.Section>, Wa.Wasm.sections.drop_custom(List.append(&2, Wa.Wasm.Section, ss, [sec0])),
        List.append(&2, Wa.Wasm.Section, Wa.Wasm.sections.drop_custom(ss), Wa.Wasm.sections.drop_custom([sec0])), Wa.Wasm.sections.drop_custom(ss),
        drop_custom.app(ss, [sec0]), d1)
      +e2 = Equal.cong(List<&2, Wa.Wasm.Section>, Maybe<&2, Wa.Wasm.Module>, k => Wa.Wasm.decode.module.if(Wa.Wasm.sections.is_ordered(k, 0), k),
        Wa.Wasm.sections.drop_custom(List.append(&2, Wa.Wasm.Section, ss, [sec0])), Wa.Wasm.sections.drop_custom(ss), e1)
      %Equal.sym(Nat, List.length(&2, Word(8n), List.append(&2, Word(8n), ys, Cr.Wasm.encode.section(0, c, []))),
        Nat.add(List.length(&2, Word(8n), ys), List.length(&2, Word(8n), Cr.Wasm.encode.section(0, c, []))), MO.len.app(Word(8n), ys, Cr.Wasm.encode.section(0, c, []))) :
        {Wa.Wasm.decode.module.sections(Wa.Wasm.decode.sections(_, List.append(&2, Word(8n), ys, Cr.Wasm.encode.section(0, c, [])))) == Some{X} : Maybe<&2, Wa.Wasm.Module>}
      %Equal.sym(Maybe<&2, List<&2, Wa.Wasm.Section>>, Wa.Wasm.decode.sections(Nat.add(List.length(&2, Word(8n), ys), List.length(&2, Word(8n), Cr.Wasm.encode.section(0, c, []))), List.append(&2, Word(8n), ys, Cr.Wasm.encode.section(0, c, []))),
        Some{List.append(&2, Wa.Wasm.Section, ss, [sec0])}, q) :
        {Wa.Wasm.decode.module.sections(_) == Some{X} : Maybe<&2, Wa.Wasm.Module>}
      Equal.trans(Maybe<&2, Wa.Wasm.Module>, Wa.Wasm.decode.module.sections(Some{List.append(&2, Wa.Wasm.Section, ss, [sec0])}),
        Wa.Wasm.decode.module.sections(Some{ss}), Some{X}, e2, rt)

# the sections ys of a module that decodes to X, then a custom section of
# the content c, decode to X
def named.sections(+ys: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, -X: Wa.Wasm.Module,
  fc: {MO.fits.bytes(c) == True{} : Bool},
  cc: {Wa.Wasm.section.is_custom(Wa.Wasm.Section{0, c}) == True{} : Bool},
  rt: {Wa.Wasm.decode.module.sections(Wa.Wasm.decode.sections(List.length(&2, Word(8n), ys), ys)) == Some{X} : Maybe<&2, Wa.Wasm.Module>}
) -> {Wa.Wasm.decode.module.sections(Wa.Wasm.decode.sections(
    List.length(&2, Word(8n), List.append(&2, Word(8n), ys, Cr.Wasm.encode.section(0, c, []))),
    List.append(&2, Word(8n), ys, Cr.Wasm.encode.section(0, c, [])))) == Some{X} : Maybe<&2, Wa.Wasm.Module>}:
  named.sections.of(Wa.Wasm.decode.sections(List.length(&2, Word(8n), ys), ys), ys, c, X, fc, cc, {==}, rt)

def named.bytes.hdr(z: Bool, +rest: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, -X: Wa.Wasm.Module,
  fc: {MO.fits.bytes(c) == True{} : Bool},
  cc: {Wa.Wasm.section.is_custom(Wa.Wasm.Section{0, c}) == True{} : Bool},
  rt: {Wa.Wasm.decode.module.sections(Wa.Wasm.decode.sections.if(z, rest)) == Some{X} : Maybe<&2, Wa.Wasm.Module>}
) -> {Wa.Wasm.decode.module.sections(Wa.Wasm.decode.sections.if(z, List.append(&2, Word(8n), rest, Cr.Wasm.encode.section(0, c, [])))) == Some{X} : Maybe<&2, Wa.Wasm.Module>}:
  match z:
    case True{}:
      named.sections(rest, c, X, fc, cc, rt)
    case False{}:
      none.some(Wa.Wasm.Module, {None{} == Some{X} : Maybe<&2, Wa.Wasm.Module>}, X, rt)

def named.bytes.of(t: Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>, +w: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, -X: Wa.Wasm.Module,
  fc: {MO.fits.bytes(c) == True{} : Bool},
  cc: {Wa.Wasm.section.is_custom(Wa.Wasm.Section{0, c}) == True{} : Bool},
  et: {Wa.Wasm.decode.take(8n, w) == t : Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>},
  rt: {Wa.Wasm.decode.module.header(t) == Some{X} : Maybe<&2, Wa.Wasm.Module>}
) -> {Wa.Wasm.decode.module(List.append(&2, Word(8n), w, Cr.Wasm.encode.section(0, c, []))) == Some{X} : Maybe<&2, Wa.Wasm.Module>}:
  match t:
    case None{}:
      none.some(Wa.Wasm.Module, {Wa.Wasm.decode.module(List.append(&2, Word(8n), w, Cr.Wasm.encode.section(0, c, []))) == Some{X} : Maybe<&2, Wa.Wasm.Module>}, X, rt)
    case Some{Wa.Wasm.Decoded{+h, +rest}}:
      %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>, Wa.Wasm.decode.take(8n, List.append(&2, Word(8n), w, Cr.Wasm.encode.section(0, c, []))), Some{Wa.Wasm.Decoded{h, List.append(&2, Word(8n), rest, Cr.Wasm.encode.section(0, c, []))}},
        take.app(8n, w, Cr.Wasm.encode.section(0, c, []), h, rest, et)) : {Wa.Wasm.decode.module.header(_) == Some{X} : Maybe<&2, Wa.Wasm.Module>}
      named.bytes.hdr(Sd.Name.is_eq(h, Wa.Wasm.header()), rest, c, X, fc, cc, rt)

# the bytes w of a module that decodes to X, then a custom section of the
# content c, decode to X
def named.bytes(+w: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, -X: Wa.Wasm.Module,
  fc: {MO.fits.bytes(c) == True{} : Bool},
  cc: {Wa.Wasm.section.is_custom(Wa.Wasm.Section{0, c}) == True{} : Bool},
  rt: {Wa.Wasm.decode.module(w) == Some{X} : Maybe<&2, Wa.Wasm.Module>}
) -> {Wa.Wasm.decode.module(List.append(&2, Word(8n), w, Cr.Wasm.encode.section(0, c, []))) == Some{X} : Maybe<&2, Wa.Wasm.Module>}:
  named.bytes.of(Wa.Wasm.decode.take(8n, w), w, c, X, fc, cc, {==}, rt)

def named.decode.of(n: Maybe<&2, U32>, m: Wa.Wasm.Module, +c: List<&2, Word(8n)>, -X: Wa.Wasm.Module,
  en: {Wa.Wasm.length32(c) == n : Maybe<&2, U32>},
  cc: {Wa.Wasm.section.is_custom(Wa.Wasm.Section{0, c}) == True{} : Bool},
  rt: {Wa.Wasm.decode.module(Cr.Wasm.encode(m)) == Some{X} : Maybe<&2, Wa.Wasm.Module>}
) -> {Wa.Wasm.decode.module(Cr.Wasm.encode.named.of(n, m, c)) == Some{X} : Maybe<&2, Wa.Wasm.Module>}:
  match n:
    case None{}:
      rt
    case Some{+len}:
      named.bytes(Cr.Wasm.encode(m), c, X, names.fits(c, len, en), cc, rt)

# the module of Wasm.encode.named decodes as that of Wasm.encode does, when
# that one decodes
def named.decode(m: Wa.Wasm.Module, +ns: List<&2, List<&2, Word(8n)>>, -X: Wa.Wasm.Module,
  rt: {Wa.Wasm.decode.module(Cr.Wasm.encode(m)) == Some{X} : Maybe<&2, Wa.Wasm.Module>}
) -> {Wa.Wasm.decode.module(Cr.Wasm.encode.named(m, ns)) == Some{X} : Maybe<&2, Wa.Wasm.Module>}:
  named.decode.of(Wa.Wasm.length32(Cr.Wasm.encode.names(ns)), m, Cr.Wasm.encode.names(ns), X, {==}, names.custom(ns), rt)
