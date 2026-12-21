import Base
import ../../Shared/shared.bend as Sd
import ../shared/shared/syntax.bend as Sx
import ../shared/decode.bend as Dc
import ../i32/impl.bend as Old
import ./down.bend as Down
import ./facts.bend as F
import ./leb.bend as L
import ./decode_shrink.bend as S

# Decoding: the parts of a module
# ===============================
#
# What the old decoder (Wasm/i32/impl.bend) reads of a module's parts, the decoder
# (decode.bend) reads too: the same value where both have it (count, bytes,
# and names), else a value that Down turns into the old one (F.Got).

# Lists and names
# ---------------

def count.if(z: Bool, +n: U32, +r: List<&2, Word(8n)>) ->
  {F.conv(Nat, Old.Wasm.decode.count.if(z, n, r)) == Dc.Wasm.decode.count.if(z, n, r) : Maybe<&2, Dc.Wasm.Decoded<Nat>>}:
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

def count.k(+n: U32, +r: List<&2, Word(8n)>) ->
  {F.conv(Nat, Old.Wasm.decode.count.if(Old.Wasm.has(r, n), n, r)) == Dc.Wasm.decode.count.if(Dc.Wasm.has(r, n), n, r) : Maybe<&2, Dc.Wasm.Decoded<Nat>>}:
  %Equal.sym(Bool, Dc.Wasm.has(r, n), Old.Wasm.has(r, n), F.has(r, n)) :
    {F.conv(Nat, Old.Wasm.decode.count.if(Old.Wasm.has(r, n), n, r)) == Dc.Wasm.decode.count.if(_, n, r) : Maybe<&2, Dc.Wasm.Decoded<Nat>>}
  count.if(Old.Wasm.has(r, n), n, r)

# the length of a list (spec 5.1.3)
def count(+bs: List<&2, Word(8n)>) -> {F.conv(Nat, Old.Wasm.decode.count(bs)) == Dc.Wasm.decode.count(bs) : Maybe<&2, Dc.Wasm.Decoded<Nat>>}:
  %L.u32(bs) : {F.conv(Nat, Old.Wasm.decode.count(bs)) == Dc.Wasm.decode.bind(U32, Nat, _, +n => +r => Dc.Wasm.decode.count.if(Dc.Wasm.has(r, n), n, r)) : Maybe<&2, Dc.Wasm.Decoded<Nat>>}
  F.bind.conv(U32, Nat, Old.Wasm.decode.u32(bs), +n => +r => Old.Wasm.decode.count.if(Old.Wasm.has(r, n), n, r),
    +n => +r => Dc.Wasm.decode.count.if(Dc.Wasm.has(r, n), n, r), n => r => count.k(n, r))

# a list of bytes
def bytes(+bs: List<&2, Word(8n)>) ->
  {F.conv(List<&2, Word(8n)>, Old.Wasm.decode.bytes(bs)) == Dc.Wasm.decode.bytes(bs) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}:
  %count(bs) : {F.conv(List<&2, Word(8n)>, Old.Wasm.decode.bytes(bs)) == Dc.Wasm.decode.bind(Nat, List<&2, Word(8n)>, _, n => r => Dc.Wasm.decode.take(n, r)) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}
  F.bind.conv(Nat, List<&2, Word(8n)>, Old.Wasm.decode.count(bs), n => r => Old.Wasm.decode.take(n, r), n => r => Dc.Wasm.decode.take(n, r),
    n => r => F.take(n, r))

# ASCII is UTF-8
def ascii(xs: List<&2, Word(8n)>, +ch: U32, +min: U32, +h: {Old.Wasm.is_ascii(xs) == True{} : Bool}) ->
  {Dc.Wasm.utf8.go(xs, Dc.Wasm.Char{0n, ch, min}) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +v = Sd.Byte.to_u32(b)
      %Equal.sym(Bool, U32.is_lt(v, 128), True{}, F.and.l(U32.is_lt(v, 128), Old.Wasm.is_ascii(rest), h)) :
        {Dc.Wasm.utf8.if(Dc.Wasm.utf8.first.if(v, _, U32.is_lt(v, 192), U32.is_lt(v, 224), U32.is_lt(v, 240), U32.is_lt(v, 248)),
          c2 => Dc.Wasm.utf8.go(rest, c2)) == True{} : Bool}
      ascii(rest, v, 0, F.and.r(U32.is_lt(v, 128), Old.Wasm.is_ascii(rest), h))

def name.keep(z: Bool, +ys: List<&2, Word(8n)>, +r1: List<&2, Word(8n)>, -xs: List<&2, Word(8n)>, -r: List<&2, Word(8n)>,
  ez: {Old.Wasm.is_ascii(ys) == z : Bool},
  h: {Old.Wasm.decode.keep(List<&2, Word(8n)>, z, ys, r1) == Some{Old.Wasm.Decoded{xs, r}} : Maybe<&2, Old.Wasm.Decoded<List<&2, Word(8n)>>>}
) -> {Dc.Wasm.decode.keep(List<&2, Word(8n)>, Dc.Wasm.utf8.go(ys, Dc.Wasm.Char{0n, 0, 0}), ys, r1) == Some{Dc.Wasm.Decoded{xs, r}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}:
  match z:
    case False{}:
      F.none.some(Old.Wasm.Decoded<List<&2, Word(8n)>>, {Dc.Wasm.decode.keep(List<&2, Word(8n)>, Dc.Wasm.utf8.go(ys, Dc.Wasm.Char{0n, 0, 0}), ys, r1) == Some{Dc.Wasm.Decoded{xs, r}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>},
        Old.Wasm.Decoded{xs, r}, h)
    case True{}:
      %Equal.sym(Bool, Dc.Wasm.utf8.go(ys, Dc.Wasm.Char{0n, 0, 0}), True{}, ascii(ys, 0, 0, ez)) :
        {Dc.Wasm.decode.keep(List<&2, Word(8n)>, _, ys, r1) == Some{Dc.Wasm.Decoded{xs, r}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}
      Equal.cong(Maybe<&2, Old.Wasm.Decoded<List<&2, Word(8n)>>>, Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>, m => F.conv(List<&2, Word(8n)>, m),
        Some{Old.Wasm.Decoded{ys, r1}}, Some{Old.Wasm.Decoded{xs, r}}, h)

# a name (spec 5.2.4): the old decoder's are ASCII, so UTF-8
def name(+bs: List<&2, Word(8n)>, -xs: List<&2, Word(8n)>, -r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.name(bs) == Some{Old.Wasm.Decoded{xs, r}} : Maybe<&2, Old.Wasm.Decoded<List<&2, Word(8n)>>>}
) -> {Dc.Wasm.decode.name(bs) == Some{Dc.Wasm.Decoded{xs, r}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}:
  F.obind.inv(List<&2, Word(8n)>, List<&2, Word(8n)>,
    {Dc.Wasm.decode.name(bs) == Some{Dc.Wasm.Decoded{xs, r}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>},
    Old.Wasm.decode.bytes(bs), +ys => r1 => Old.Wasm.decode.keep(List<&2, Word(8n)>, Old.Wasm.is_ascii(ys), ys, r1), Old.Wasm.Decoded{xs, r}, h,
    +ys => +r1 => e1 => e2 =>
      %bytes(bs) : {Dc.Wasm.decode.bind(List<&2, Word(8n)>, List<&2, Word(8n)>, _,
        +xs => r => Dc.Wasm.decode.keep(List<&2, Word(8n)>, Dc.Wasm.utf8.go(xs, Dc.Wasm.Char{0n, 0, 0}), xs, r)) == Some{Dc.Wasm.Decoded{xs, r}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}
      %Equal.sym(Maybe<&2, Old.Wasm.Decoded<List<&2, Word(8n)>>>, Old.Wasm.decode.bytes(bs), Some{Old.Wasm.Decoded{ys, r1}}, e1) :
        {Dc.Wasm.decode.bind(List<&2, Word(8n)>, List<&2, Word(8n)>, F.conv(List<&2, Word(8n)>, _),
          +xs => r => Dc.Wasm.decode.keep(List<&2, Word(8n)>, Dc.Wasm.utf8.go(xs, Dc.Wasm.Char{0n, 0, 0}), xs, r)) == Some{Dc.Wasm.Decoded{xs, r}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}
      name.keep(Old.Wasm.is_ascii(ys), ys, r1, xs, r, {==}, e2))

# Types
# -----

def results.cons(-ts: List<&2, Sx.Wasm.Valtype>, -k: Nat, g: {Down.results(ts) == Some{k} : Maybe<&2, Nat>}) ->
  {Maybe.map(&2, Nat, Nat, n => 1n+n, Down.results(ts)) == Some{1n+k} : Maybe<&2, Nat>}:
  %Equal.sym(Maybe<&2, Nat>, Down.results(ts), Some{k}, g) : {Maybe.map(&2, Nat, Nat, n => 1n+n, _) == Some{1n+k} : Maybe<&2, Nat>}
  {==}

# n bytes 0x7F are n value types i32
def i32s.items(n: Nat, bs: List<&2, Word(8n)>, +xs: List<&2, Word(8n)>, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.take(n, bs) == Some{Old.Wasm.Decoded{xs, r}} : Maybe<&2, Old.Wasm.Decoded<List<&2, Word(8n)>>>},
  hi: {Old.Wasm.is_i32s(xs) == True{} : Bool}
) -> F.Got(List<&2, Sx.Wasm.Valtype>, Nat, Down.results, Dc.Wasm.decode.items(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, n, bs), List.length(&2, Word(8n), xs), r):
  match n:
    case 0n:
      F.od.inj(List<&2, Word(8n)>, F.Got(List<&2, Sx.Wasm.Valtype>, Nat, Down.results, Some{Dc.Wasm.Decoded{Nil{}, bs}}, List.length(&2, Word(8n), xs), r),
        Nil{}, bs, xs, r, h, e1 => e2 =>
          %e1 : F.Got(List<&2, Sx.Wasm.Valtype>, Nat, Down.results, Some{Dc.Wasm.Decoded{Nil{}, bs}}, List.length(&2, Word(8n), _), r)
          %e2 : F.Got(List<&2, Sx.Wasm.Valtype>, Nat, Down.results, Some{Dc.Wasm.Decoded{Nil{}, bs}}, 0n, _)
          (Nil{}, ({==}, {==})))
    case 1n+(+p):
      match bs:
        case Nil{}:
          F.none.some(Old.Wasm.Decoded<List<&2, Word(8n)>>,
            F.Got(List<&2, Sx.Wasm.Valtype>, Nat, Down.results, Dc.Wasm.decode.items(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, 1n+p, []), List.length(&2, Word(8n), xs), r),
            Old.Wasm.Decoded{xs, r}, h)
        case Con{+b, +rest}:
          F.ocons.inv(Word(8n), F.Got(List<&2, Sx.Wasm.Valtype>, Nat, Down.results, Dc.Wasm.decode.items(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, 1n+p, Con{b, rest}), List.length(&2, Word(8n), xs), r),
            b, Old.Wasm.decode.take(p, rest), xs, r, h, +ys => +r1 => +em => +eys => +er =>
              +hi2 = Equal.trans(Bool, Old.Wasm.is_i32s(Con{b, ys}), Old.Wasm.is_i32s(xs), True{},
                Equal.cong(List<&2, Word(8n)>, Bool, l => Old.Wasm.is_i32s(l), Con{b, ys}, xs, eys), hi)
              +eb = F.pin.r(b, 127, F.and.l(U32.is_eq(Sd.Byte.to_u32(b), 127), Old.Wasm.is_i32s(ys), hi2))
              %er : F.Got(List<&2, Sx.Wasm.Valtype>, Nat, Down.results, Dc.Wasm.decode.items(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, 1n+p, Con{b, rest}), List.length(&2, Word(8n), xs), _)
              %eys : F.Got(List<&2, Sx.Wasm.Valtype>, Nat, Down.results, Dc.Wasm.decode.items(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, 1n+p, Con{b, rest}), List.length(&2, Word(8n), _), r1)
              %Equal.sym(Word(8n), b, Sd.Byte.from_u32(127), eb) :
                F.Got(List<&2, Sx.Wasm.Valtype>, Nat, Down.results, Dc.Wasm.decode.items(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, 1n+p, Con{_, rest}), 1n+List.length(&2, Word(8n), ys), r1)
              F.got.use(List<&2, Sx.Wasm.Valtype>, Nat,
                F.Got(List<&2, Sx.Wasm.Valtype>, Nat, Down.results,
                  Dc.Wasm.decode.cons(Sx.Wasm.Valtype, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, Dc.Wasm.decode.items(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, p, rest)),
                  1n+List.length(&2, Word(8n), ys), r1),
                Down.results, Dc.Wasm.decode.items(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, p, rest), List.length(&2, Word(8n), ys), r1,
                i32s.items(p, rest, ys, r1, em, F.and.r(U32.is_eq(Sd.Byte.to_u32(b), 127), Old.Wasm.is_i32s(ys), hi2)),
                +ts => +g1 => +g2 =>
                  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Valtype>>>, Dc.Wasm.decode.items(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, p, rest), Some{Dc.Wasm.Decoded{ts, r1}}, g1) :
                    F.Got(List<&2, Sx.Wasm.Valtype>, Nat, Down.results, Dc.Wasm.decode.cons(Sx.Wasm.Valtype, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, _), 1n+List.length(&2, Word(8n), ys), r1)
                  (Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, ts}, ({==}, results.cons(ts, List.length(&2, Word(8n), ys), g2)))))

def GotV(m: Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Valtype>>>, k: Nat, r: List<&2, Word(8n)>) -> Type:
  F.Got(List<&2, Sx.Wasm.Valtype>, Nat, Down.results, m, k, r)

# a result type (spec 5.3.6) of the old decoder: i32s
def i32s(+bs: List<&2, Word(8n)>, +k: Nat, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.i32s(bs) == Some{Old.Wasm.Decoded{k, r}} : Maybe<&2, Old.Wasm.Decoded<Nat>>}
) -> GotV(Dc.Wasm.decode.resulttype(bs), k, r):
  F.obind.inv(List<&2, Word(8n)>, Nat, GotV(Dc.Wasm.decode.resulttype(bs), k, r),
    Old.Wasm.decode.bytes(bs), +xs => r => Old.Wasm.decode.keep(Nat, Old.Wasm.is_i32s(xs), List.length(&2, Word(8n), xs), r),
    Old.Wasm.Decoded{k, r}, h, +xs => +r1 => +e1 => +e2 =>
      F.okeep.inv(Nat, GotV(Dc.Wasm.decode.resulttype(bs), k, r), Old.Wasm.is_i32s(xs), List.length(&2, Word(8n), xs), r1, k, r, e2,
        +ez => +ek => +er =>
          F.obind.inv(Nat, List<&2, Word(8n)>, GotV(Dc.Wasm.decode.resulttype(bs), k, r),
            Old.Wasm.decode.count(bs), n => r => Old.Wasm.decode.take(n, r), Old.Wasm.Decoded{xs, r1}, e1, +n => +r0 => +e3 => +e4 =>
              %count(bs) : GotV(Dc.Wasm.decode.bind(Nat, List<&2, Sx.Wasm.Valtype>, _, n => r => Dc.Wasm.decode.items(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, n, r)), k, r)
              %Equal.sym(Maybe<&2, Old.Wasm.Decoded<Nat>>, Old.Wasm.decode.count(bs), Some{Old.Wasm.Decoded{n, r0}}, e3) :
                GotV(Dc.Wasm.decode.bind(Nat, List<&2, Sx.Wasm.Valtype>, F.conv(Nat, _), n => r => Dc.Wasm.decode.items(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, n, r)), k, r)
              %ek : GotV(Dc.Wasm.decode.items(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, n, r0), _, r)
              %er : GotV(Dc.Wasm.decode.items(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, n, r0), List.length(&2, Word(8n), xs), _)
              i32s.items(n, r0, xs, r1, e4, ez))))

def functype.eq(-ps: List<&2, Sx.Wasm.Valtype>, -qs: List<&2, Sx.Wasm.Valtype>, -p: Nat, -q: Nat,
  g2: {Down.results(ps) == Some{p} : Maybe<&2, Nat>}, g4: {Down.results(qs) == Some{q} : Maybe<&2, Nat>}
) -> {Down.functype(Sx.Wasm.Functype{ps, qs}) == Some{Old.Wasm.Type{p, q}} : Maybe<&2, Old.Wasm.Type>}:
  %Equal.sym(Maybe<&2, Nat>, Down.results(ps), Some{p}, g2) :
    {Maybe.bind(&2, Nat, Old.Wasm.Type, _, p => Maybe.map(&2, Nat, Old.Wasm.Type, q => Old.Wasm.Type{p, q}, Down.results(qs))) == Some{Old.Wasm.Type{p, q}} : Maybe<&2, Old.Wasm.Type>}
  %Equal.sym(Maybe<&2, Nat>, Down.results(qs), Some{q}, g4) :
    {Maybe.map(&2, Nat, Old.Wasm.Type, q => Old.Wasm.Type{p, q}, _) == Some{Old.Wasm.Type{p, q}} : Maybe<&2, Old.Wasm.Type>}
  {==}

def GotT(m: Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Functype>>, t: Old.Wasm.Type, r: List<&2, Word(8n)>) -> Type:
  F.Got(Sx.Wasm.Functype, Old.Wasm.Type, Down.functype, m, t, r)

# a function type (spec 5.3.7): 0x60, which the decoder reads as a
# recursive type of one final sub type of no supertypes
def functype(+bs: List<&2, Word(8n)>, +t: Old.Wasm.Type, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.functype(bs) == Some{Old.Wasm.Decoded{t, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Type>>}
) -> GotT(Dc.Wasm.decode.rectype(bs), t, r):
  F.obind.inv(U32, Old.Wasm.Type, GotT(Dc.Wasm.decode.rectype(bs), t, r), Old.Wasm.decode.byte(96, bs),
    t => r => Old.Wasm.decode.bind(Nat, Old.Wasm.Type, Old.Wasm.decode.i32s(r), p => r2 =>
      Old.Wasm.decode.bind(Nat, Old.Wasm.Type, Old.Wasm.decode.i32s(r2), q => r3 => Some{Old.Wasm.Decoded{Old.Wasm.Type{p, q}, r3}})),
    Old.Wasm.Decoded{t, r}, h, +x => +r1 => +e1 => +e2 =>
      F.obyte.inv(GotT(Dc.Wasm.decode.rectype(bs), t, r), 96, bs, x, r1, e1, +rest => +eb => +er =>
        %eb : GotT(Dc.Wasm.decode.rectype(_), t, r)
        %Equal.sym(List<&2, Word(8n)>, rest, r1, er) : GotT(Dc.Wasm.decode.rectype(Con{Sd.Byte.from_u32(96), _}), t, r)
        F.obind.inv(Nat, Old.Wasm.Type, GotT(Dc.Wasm.decode.rectype(Con{Sd.Byte.from_u32(96), r1}), t, r), Old.Wasm.decode.i32s(r1),
          p => r2 => Old.Wasm.decode.bind(Nat, Old.Wasm.Type, Old.Wasm.decode.i32s(r2), q => r3 => Some{Old.Wasm.Decoded{Old.Wasm.Type{p, q}, r3}}),
          Old.Wasm.Decoded{t, r}, e2, +p => +r2 => +e5 => +e6 =>
            F.obind.inv(Nat, Old.Wasm.Type, GotT(Dc.Wasm.decode.rectype(Con{Sd.Byte.from_u32(96), r1}), t, r), Old.Wasm.decode.i32s(r2),
              q => r3 => Some{Old.Wasm.Decoded{Old.Wasm.Type{p, q}, r3}}, Old.Wasm.Decoded{t, r}, e6, +q => +r3 => +e7 => +e8 =>
                F.od.inj(Old.Wasm.Type, GotT(Dc.Wasm.decode.rectype(Con{Sd.Byte.from_u32(96), r1}), t, r), Old.Wasm.Type{p, q}, r3, t, r, e8, +et => +er3 =>
                  %et : GotT(Dc.Wasm.decode.rectype(Con{Sd.Byte.from_u32(96), r1}), _, r)
                  %er3 : GotT(Dc.Wasm.decode.rectype(Con{Sd.Byte.from_u32(96), r1}), Old.Wasm.Type{p, q}, _)
                  F.got.use(List<&2, Sx.Wasm.Valtype>, Nat, GotT(Dc.Wasm.decode.rectype(Con{Sd.Byte.from_u32(96), r1}), Old.Wasm.Type{p, q}, r3),
                    Down.results, Dc.Wasm.decode.resulttype(r1), p, r2, i32s(r1, p, r2, e5), +ps => +g1 => +g2 =>
                      F.got.use(List<&2, Sx.Wasm.Valtype>, Nat, GotT(Dc.Wasm.decode.rectype(Con{Sd.Byte.from_u32(96), r1}), Old.Wasm.Type{p, q}, r3),
                        Down.results, Dc.Wasm.decode.resulttype(r2), q, r3, i32s(r2, q, r3, e7), +qs => +g3 => +g4 =>
                          %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Valtype>>>, Dc.Wasm.decode.resulttype(r1), Some{Dc.Wasm.Decoded{ps, r2}}, g1) :
                            GotT(Dc.Wasm.decode.bind(List<&2, Sx.Wasm.Valtype>, Sx.Wasm.Functype, _, ps => r2 =>
                              Dc.Wasm.decode.map(List<&2, Sx.Wasm.Valtype>, Sx.Wasm.Functype, qs => Sx.Wasm.Functype{ps, qs}, Dc.Wasm.decode.resulttype(r2))), Old.Wasm.Type{p, q}, r3)
                          %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Valtype>>>, Dc.Wasm.decode.resulttype(r2), Some{Dc.Wasm.Decoded{qs, r3}}, g3) :
                            GotT(Dc.Wasm.decode.map(List<&2, Sx.Wasm.Valtype>, Sx.Wasm.Functype, qs => Sx.Wasm.Functype{ps, qs}, _), Old.Wasm.Type{p, q}, r3)
                          (Sx.Wasm.Functype{ps, qs}, ({==}, functype.eq(ps, qs, p, q, g2, g4))))))))))

# Memories
# --------

# the old limits of a memory type (spec 2.3.11): of 32-bit addresses, a
# minimum below 2^32 and no maximum
def memtype.down(mt: Sx.Wasm.Memtype) -> Maybe<&2, Old.Wasm.Limits>:
  match mt:
    case Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{min, None{}}}:
      Maybe.map(&2, U32, Old.Wasm.Limits, x => Old.Wasm.Limits{x}, L.g64(min))
    case _:
      None{}

def GotM(m: Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Memtype>>, l: Old.Wasm.Limits, r: List<&2, Word(8n)>) -> Type:
  F.Got(Sx.Wasm.Memtype, Old.Wasm.Limits, memtype.down, m, l, r)

def limits.eq(-w: Word(64n), -n: U32, g: {L.g64(w) == Some{n} : Maybe<&2, U32>}) ->
  {Maybe.map(&2, U32, Old.Wasm.Limits, x => Old.Wasm.Limits{x}, L.g64(w)) == Some{Old.Wasm.Limits{n}} : Maybe<&2, Old.Wasm.Limits>}:
  %Equal.sym(Maybe<&2, U32>, L.g64(w), Some{n}, g) : {Maybe.map(&2, U32, Old.Wasm.Limits, x => Old.Wasm.Limits{x}, _) == Some{Old.Wasm.Limits{n}} : Maybe<&2, Old.Wasm.Limits>}
  {==}

# a memory type (spec 5.3.12): the flag 0, then a minimum
def limits(+bs: List<&2, Word(8n)>, +l: Old.Wasm.Limits, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.limits(bs) == Some{Old.Wasm.Decoded{l, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Limits>>}
) -> GotM(Dc.Wasm.decode.memtype(bs), l, r):
  F.obind.inv(U32, Old.Wasm.Limits, GotM(Dc.Wasm.decode.memtype(bs), l, r), Old.Wasm.decode.byte(0, bs),
    f => r => Old.Wasm.decode.bind(U32, Old.Wasm.Limits, Old.Wasm.decode.u32(r), n => r2 => Some{Old.Wasm.Decoded{Old.Wasm.Limits{n}, r2}}),
    Old.Wasm.Decoded{l, r}, h, +x => +r1 => +e1 => +e2 =>
      F.obyte.inv(GotM(Dc.Wasm.decode.memtype(bs), l, r), 0, bs, x, r1, e1, +rest => +eb => +er =>
        %eb : GotM(Dc.Wasm.decode.memtype(_), l, r)
        %Equal.sym(List<&2, Word(8n)>, rest, r1, er) : GotM(Dc.Wasm.decode.memtype(Con{Sd.Byte.from_u32(0), _}), l, r)
        F.obind.inv(U32, Old.Wasm.Limits, GotM(Dc.Wasm.decode.memtype(Con{Sd.Byte.from_u32(0), r1}), l, r), Old.Wasm.decode.u32(r1),
          n => r2 => Some{Old.Wasm.Decoded{Old.Wasm.Limits{n}, r2}}, Old.Wasm.Decoded{l, r}, e2, +n => +r2 => +e3 => +e4 =>
            F.od.inj(Old.Wasm.Limits, GotM(Dc.Wasm.decode.memtype(Con{Sd.Byte.from_u32(0), r1}), l, r), Old.Wasm.Limits{n}, r2, l, r, e4, +el => +er2 =>
              %el : GotM(Dc.Wasm.decode.memtype(Con{Sd.Byte.from_u32(0), r1}), _, r)
              %er2 : GotM(Dc.Wasm.decode.memtype(Con{Sd.Byte.from_u32(0), r1}), Old.Wasm.Limits{n}, _)
              F.got.use(Word(64n), U32, GotM(Dc.Wasm.decode.memtype(Con{Sd.Byte.from_u32(0), r1}), Old.Wasm.Limits{n}, r2),
                L.g64, Dc.Wasm.decode.u64(r1), n, r2, L.u64(r1, n, r2, e3), +w => +g1 => +g2 =>
                  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>, Dc.Wasm.decode.u64(r1), Some{Dc.Wasm.Decoded{w, r2}}, g1) :
                    GotM(Dc.Wasm.decode.bind(Word(64n), Sx.Wasm.Memtype, _, n => r => Dc.Wasm.decode.limits.max(False{}, Sx.Wasm.Addrtype.i32{}, n, r)), Old.Wasm.Limits{n}, r2)
                  (Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{w, None{}}}, ({==}, limits.eq(w, n, g2))))))))

# Exports
# -------

def GotE(m: Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Export>>, e: Old.Wasm.Export, r: List<&2, Word(8n)>) -> Type:
  F.Got(Sx.Wasm.Export, Old.Wasm.Export, Down.export, m, e, r)

def export.mem(z: Bool, +y: U32, +nm: List<&2, Word(8n)>, ez: {U32.is_zero(y) == z : Bool}, h: {z == True{} : Bool}) ->
  {Down.export(Sx.Wasm.Export{nm, Sx.Wasm.Externidx.memory{y}}) == Some{Old.Wasm.Export.memory{nm}} : Maybe<&2, Old.Wasm.Export>}:
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_zero(y), True{}, ez) : {Down.keep(Old.Wasm.Export, _, Old.Wasm.Export.memory{nm}) == Some{Old.Wasm.Export.memory{nm}} : Maybe<&2, Old.Wasm.Export>}
      {==}
    case False{}:
      F.ft({Down.export(Sx.Wasm.Export{nm, Sx.Wasm.Externidx.memory{y}}) == Some{Old.Wasm.Export.memory{nm}} : Maybe<&2, Old.Wasm.Export>}, h)

# what an export names, by its kind: 0 a function, 2 the memory 0
def export.kind(k: Nat, +nm: List<&2, Word(8n)>, +rest: List<&2, Word(8n)>, +e: Old.Wasm.Export, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.export.kind(k, nm, rest) == Some{Old.Wasm.Decoded{e, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Export>>}
) -> GotE(Dc.Wasm.decode.map(Sx.Wasm.Externidx, Sx.Wasm.Export, x => Sx.Wasm.Export{nm, x}, Dc.Wasm.decode.externidx.of(k, rest)), e, r):
  match k:
    case 0n:
      F.obind.inv(U32, Old.Wasm.Export, GotE(Dc.Wasm.decode.map(Sx.Wasm.Externidx, Sx.Wasm.Export, x => Sx.Wasm.Export{nm, x}, Dc.Wasm.decode.externidx.of(0n, rest)), e, r),
        Old.Wasm.decode.u32(rest), i => r => Some{Old.Wasm.Decoded{Old.Wasm.Export.func{nm, i}, r}}, Old.Wasm.Decoded{e, r}, h, +i => +r2 => +e3 => +e4 =>
          F.od.inj(Old.Wasm.Export, GotE(Dc.Wasm.decode.map(Sx.Wasm.Externidx, Sx.Wasm.Export, x => Sx.Wasm.Export{nm, x}, Dc.Wasm.decode.externidx.of(0n, rest)), e, r),
            Old.Wasm.Export.func{nm, i}, r2, e, r, e4, +ee => +er =>
              %ee : GotE(Dc.Wasm.decode.map(Sx.Wasm.Externidx, Sx.Wasm.Export, x => Sx.Wasm.Export{nm, x}, Dc.Wasm.decode.externidx.of(0n, rest)), _, r)
              %er : GotE(Dc.Wasm.decode.map(Sx.Wasm.Externidx, Sx.Wasm.Export, x => Sx.Wasm.Export{nm, x}, Dc.Wasm.decode.externidx.of(0n, rest)), Old.Wasm.Export.func{nm, i}, _)
              %L.u32(rest) : GotE(Dc.Wasm.decode.map(Sx.Wasm.Externidx, Sx.Wasm.Export, x => Sx.Wasm.Export{nm, x},
                Dc.Wasm.decode.map(U32, Sx.Wasm.Externidx, x => Sx.Wasm.Externidx.func{x}, _)), Old.Wasm.Export.func{nm, i}, r2)
              %Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, Old.Wasm.decode.u32(rest), Some{Old.Wasm.Decoded{i, r2}}, e3) :
                GotE(Dc.Wasm.decode.map(Sx.Wasm.Externidx, Sx.Wasm.Export, x => Sx.Wasm.Export{nm, x},
                  Dc.Wasm.decode.map(U32, Sx.Wasm.Externidx, x => Sx.Wasm.Externidx.func{x}, F.conv(U32, _))), Old.Wasm.Export.func{nm, i}, r2)
              (Sx.Wasm.Export{nm, Sx.Wasm.Externidx.func{i}}, ({==}, {==}))))
    case 2n:
      F.obind.inv(U32, Old.Wasm.Export, GotE(Dc.Wasm.decode.map(Sx.Wasm.Externidx, Sx.Wasm.Export, x => Sx.Wasm.Export{nm, x}, Dc.Wasm.decode.externidx.of(2n, rest)), e, r),
        Old.Wasm.decode.memidx(rest), i => r => Some{Old.Wasm.Decoded{Old.Wasm.Export.memory{nm}, r}}, Old.Wasm.Decoded{e, r}, h, +x => +r2 => +e3 => +e4 =>
          F.od.inj(Old.Wasm.Export, GotE(Dc.Wasm.decode.map(Sx.Wasm.Externidx, Sx.Wasm.Export, x => Sx.Wasm.Export{nm, x}, Dc.Wasm.decode.externidx.of(2n, rest)), e, r),
            Old.Wasm.Export.memory{nm}, r2, e, r, e4, +ee => +er =>
              %ee : GotE(Dc.Wasm.decode.map(Sx.Wasm.Externidx, Sx.Wasm.Export, x => Sx.Wasm.Export{nm, x}, Dc.Wasm.decode.externidx.of(2n, rest)), _, r)
              %er : GotE(Dc.Wasm.decode.map(Sx.Wasm.Externidx, Sx.Wasm.Export, x => Sx.Wasm.Export{nm, x}, Dc.Wasm.decode.externidx.of(2n, rest)), Old.Wasm.Export.memory{nm}, _)
              F.obind.inv(U32, U32, GotE(Dc.Wasm.decode.map(Sx.Wasm.Externidx, Sx.Wasm.Export, x => Sx.Wasm.Export{nm, x}, Dc.Wasm.decode.externidx.of(2n, rest)), Old.Wasm.Export.memory{nm}, r2),
                Old.Wasm.decode.u32(rest), +x => r => Old.Wasm.decode.keep(U32, U32.is_zero(x), x, r), Old.Wasm.Decoded{x, r2}, e3, +y => +r3 => +e5 => +e6 =>
                  F.okeep.inv(U32, GotE(Dc.Wasm.decode.map(Sx.Wasm.Externidx, Sx.Wasm.Export, x => Sx.Wasm.Export{nm, x}, Dc.Wasm.decode.externidx.of(2n, rest)), Old.Wasm.Export.memory{nm}, r2),
                    U32.is_zero(y), y, r3, x, r2, e6, +ez => +ey => +er3 =>
                      %er3 : GotE(Dc.Wasm.decode.map(Sx.Wasm.Externidx, Sx.Wasm.Export, x => Sx.Wasm.Export{nm, x}, Dc.Wasm.decode.externidx.of(2n, rest)), Old.Wasm.Export.memory{nm}, _)
                      %L.u32(rest) : GotE(Dc.Wasm.decode.map(Sx.Wasm.Externidx, Sx.Wasm.Export, x => Sx.Wasm.Export{nm, x},
                        Dc.Wasm.decode.map(U32, Sx.Wasm.Externidx, x => Sx.Wasm.Externidx.memory{x}, _)), Old.Wasm.Export.memory{nm}, r3)
                      %Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, Old.Wasm.decode.u32(rest), Some{Old.Wasm.Decoded{y, r3}}, e5) :
                        GotE(Dc.Wasm.decode.map(Sx.Wasm.Externidx, Sx.Wasm.Export, x => Sx.Wasm.Export{nm, x},
                          Dc.Wasm.decode.map(U32, Sx.Wasm.Externidx, x => Sx.Wasm.Externidx.memory{x}, F.conv(U32, _))), Old.Wasm.Export.memory{nm}, r3)
                      (Sx.Wasm.Export{nm, Sx.Wasm.Externidx.memory{y}}, ({==}, export.mem(U32.is_zero(y), y, nm, {==}, ez)))))))
    case 1n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Export>,
        GotE(Dc.Wasm.decode.map(Sx.Wasm.Externidx, Sx.Wasm.Export, x => Sx.Wasm.Export{nm, x}, Dc.Wasm.decode.externidx.of(1n, rest)), e, r),
        Old.Wasm.Decoded{e, r}, h)
    case 3n+q:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Export>,
        GotE(Dc.Wasm.decode.map(Sx.Wasm.Externidx, Sx.Wasm.Export, x => Sx.Wasm.Export{nm, x}, Dc.Wasm.decode.externidx.of(3n+q, rest)), e, r),
        Old.Wasm.Decoded{e, r}, h)

def export.of(+nm: List<&2, Word(8n)>, r1: List<&2, Word(8n)>, +e: Old.Wasm.Export, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.export.of(nm, r1) == Some{Old.Wasm.Decoded{e, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Export>>}
) -> GotE(Dc.Wasm.decode.bind(Nat, Sx.Wasm.Export, Dc.Wasm.decode.byte(r1), b => r2 =>
    Dc.Wasm.decode.map(Sx.Wasm.Externidx, Sx.Wasm.Export, x => Sx.Wasm.Export{nm, x}, Dc.Wasm.decode.externidx.of(b, r2))), e, r):
  match r1:
    case Nil{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Export>, GotE(None{}, e, r), Old.Wasm.Decoded{e, r}, h)
    case Con{kind, +rest}:
      export.kind(Word.to_nat(8n, kind), nm, rest, e, r, h)

# an export (spec 5.5.10): a name, then a function or the memory 0
def export(+bs: List<&2, Word(8n)>, +e: Old.Wasm.Export, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.export(bs) == Some{Old.Wasm.Decoded{e, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Export>>}
) -> GotE(Dc.Wasm.decode.export(bs), e, r):
  F.obind.inv(List<&2, Word(8n)>, Old.Wasm.Export, GotE(Dc.Wasm.decode.export(bs), e, r), Old.Wasm.decode.name(bs),
    n => r => Old.Wasm.decode.export.of(n, r), Old.Wasm.Decoded{e, r}, h, +nm => +r1 => +e1 => +e2 =>
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>, Dc.Wasm.decode.name(bs), Some{Dc.Wasm.Decoded{nm, r1}}, name(bs, nm, r1, e1)) :
        GotE(Dc.Wasm.decode.bind(List<&2, Word(8n)>, Sx.Wasm.Export, _, n => r =>
          Dc.Wasm.decode.bind(Nat, Sx.Wasm.Export, Dc.Wasm.decode.byte(r), b => r2 =>
            Dc.Wasm.decode.map(Sx.Wasm.Externidx, Sx.Wasm.Export, x => Sx.Wasm.Export{n, x}, Dc.Wasm.decode.externidx.of(b, r2)))), e, r)
      export.of(nm, r1, e, r, e2))

# Lists of items
# --------------

def each.cons(~A: Data, ~B: Data, ~g: A -> Maybe<&2, B>, +x: A, +xs: List<&2, A>, +o: B, +os: List<&2, B>,
  g2: {g(x) == Some{o} : Maybe<&2, B>}, g4: {Down.each(~A, ~B, ~g, xs) == Some{os} : Maybe<&2, List<&2, B>>}
) -> {Down.each(~A, ~B, ~g, Con{x, xs}) == Some{Con{o, os}} : Maybe<&2, List<&2, B>>}:
  %Equal.sym(Maybe<&2, B>, g(x), Some{o}, g2) : {Down.cons(B, _, Down.each(~A, ~B, ~g, xs)) == Some{Con{o, os}} : Maybe<&2, List<&2, B>>}
  %Equal.sym(Maybe<&2, List<&2, B>>, Down.each(~A, ~B, ~g, xs), Some{os}, g4) : {Down.cons(B, Some{o}, _) == Some{Con{o, os}} : Maybe<&2, List<&2, B>>}
  {==}

def GotL(~A: Data, ~B: Data, ~g: A -> Maybe<&2, B>, m: Maybe<&2, Dc.Wasm.Decoded<List<&2, A>>>, os: List<&2, B>, r: List<&2, Word(8n)>) -> Type:
  F.Got(List<&2, A>, List<&2, B>, l => Down.each(~A, ~B, ~g, l), m, os, r)

# n items: the decoder reads, with the fuel f of more than their bytes, what
# Down turns into the old decoder's
def items(~A: Data, ~B: Data, ~g: A -> Maybe<&2, B>,
  ~dold: List<&2, Word(8n)> -> Maybe<&2, Old.Wasm.Decoded<B>>, ~dn: Nat -> List<&2, Word(8n)> -> Maybe<&2, Dc.Wasm.Decoded<A>>,
  ~hd: @f:Nat -> @bs:List<&2, Word(8n)> -> @o:B -> @r:List<&2, Word(8n)> -> {Nat.is_lt(F.len(bs), f) == True{} : Bool} ->
    {dold(bs) == Some{Old.Wasm.Decoded{o, r}} : Maybe<&2, Old.Wasm.Decoded<B>>} -> F.Got(A, B, g, dn(f, bs), o, r),
  ~hs: @bs:List<&2, Word(8n)> -> @o:B -> @r:List<&2, Word(8n)> -> {dold(bs) == Some{Old.Wasm.Decoded{o, r}} : Maybe<&2, Old.Wasm.Decoded<B>>} ->
    {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool},
  +f: Nat, n: Nat, +bs: List<&2, Word(8n)>, +os: List<&2, B>, +r: List<&2, Word(8n)>,
  +hf: {Nat.is_lt(F.len(bs), f) == True{} : Bool},
  h: {Old.Wasm.decode.items(~B, ~dold, n, bs) == Some{Old.Wasm.Decoded{os, r}} : Maybe<&2, Old.Wasm.Decoded<List<&2, B>>>}
) -> GotL(~A, ~B, ~g, Dc.Wasm.decode.items(~A, ~dn, f, n, bs), os, r):
  match n:
    case 0n:
      F.od.inj(List<&2, B>, GotL(~A, ~B, ~g, Some{Dc.Wasm.Decoded{Nil{}, bs}}, os, r), Nil{}, bs, os, r, h, +eo => +er =>
        %eo : GotL(~A, ~B, ~g, Some{Dc.Wasm.Decoded{Nil{}, bs}}, _, r)
        %er : GotL(~A, ~B, ~g, Some{Dc.Wasm.Decoded{Nil{}, bs}}, Nil{}, _)
        (Nil{}, ({==}, {==})))
    case 1n+(+p):
      F.obind.inv(B, List<&2, B>, GotL(~A, ~B, ~g, Dc.Wasm.decode.items(~A, ~dn, f, 1n+p, bs), os, r), dold(bs),
        x => r => Old.Wasm.decode.cons(B, x, Old.Wasm.decode.items(~B, ~dold, p, r)), Old.Wasm.Decoded{os, r}, h, +o1 => +r1 => +e1 => +e2 =>
          F.ocons.inv(B, GotL(~A, ~B, ~g, Dc.Wasm.decode.items(~A, ~dn, f, 1n+p, bs), os, r), o1, Old.Wasm.decode.items(~B, ~dold, p, r1), os, r, e2,
            +ys => +r2 => +em => +eo => +er =>
              %eo : GotL(~A, ~B, ~g, Dc.Wasm.decode.items(~A, ~dn, f, 1n+p, bs), _, r)
              %er : GotL(~A, ~B, ~g, Dc.Wasm.decode.items(~A, ~dn, f, 1n+p, bs), Con{o1, ys}, _)
              F.got.use(A, B, GotL(~A, ~B, ~g, Dc.Wasm.decode.items(~A, ~dn, f, 1n+p, bs), Con{o1, ys}, r2), g, dn(f, bs), o1, r1,
                hd(f, bs, o1, r1, hf, e1), +x => +g1 => +g2 =>
                  F.got.use(List<&2, A>, List<&2, B>, GotL(~A, ~B, ~g, Dc.Wasm.decode.items(~A, ~dn, f, 1n+p, bs), Con{o1, ys}, r2),
                    l => Down.each(~A, ~B, ~g, l), Dc.Wasm.decode.items(~A, ~dn, f, p, r1), ys, r2,
                    items(~A, ~B, ~g, ~dold, ~dn, ~hd, ~hs, f, p, r1, ys, r2, F.le.lt(F.len(r1), F.len(bs), f, hs(bs, o1, r1, e1), hf), em),
                    +xs => +g3 => +g4 =>
                      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<A>>, dn(f, bs), Some{Dc.Wasm.Decoded{x, r1}}, g1) :
                        GotL(~A, ~B, ~g, Dc.Wasm.decode.bind(A, List<&2, A>, _, x => r => Dc.Wasm.decode.cons(A, x, Dc.Wasm.decode.items(~A, ~dn, f, p, r))), Con{o1, ys}, r2)
                      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, A>>>, Dc.Wasm.decode.items(~A, ~dn, f, p, r1), Some{Dc.Wasm.Decoded{xs, r2}}, g3) :
                        GotL(~A, ~B, ~g, Dc.Wasm.decode.cons(A, x, _), Con{o1, ys}, r2)
                      (Con{x, xs}, ({==}, each.cons(~A, ~B, ~g, x, xs, o1, ys, g2, g4)))))))

# a list of items (spec 5.1.3)
def vec(~A: Data, ~B: Data, ~g: A -> Maybe<&2, B>,
  ~dold: List<&2, Word(8n)> -> Maybe<&2, Old.Wasm.Decoded<B>>, ~dn: Nat -> List<&2, Word(8n)> -> Maybe<&2, Dc.Wasm.Decoded<A>>,
  ~hd: @f:Nat -> @bs:List<&2, Word(8n)> -> @o:B -> @r:List<&2, Word(8n)> -> {Nat.is_lt(F.len(bs), f) == True{} : Bool} ->
    {dold(bs) == Some{Old.Wasm.Decoded{o, r}} : Maybe<&2, Old.Wasm.Decoded<B>>} -> F.Got(A, B, g, dn(f, bs), o, r),
  ~hs: @bs:List<&2, Word(8n)> -> @o:B -> @r:List<&2, Word(8n)> -> {dold(bs) == Some{Old.Wasm.Decoded{o, r}} : Maybe<&2, Old.Wasm.Decoded<B>>} ->
    {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool},
  +f: Nat, +bs: List<&2, Word(8n)>, +os: List<&2, B>, +r: List<&2, Word(8n)>,
  +hf: {Nat.is_lt(F.len(bs), f) == True{} : Bool},
  h: {Old.Wasm.decode.vec(~B, ~dold, bs) == Some{Old.Wasm.Decoded{os, r}} : Maybe<&2, Old.Wasm.Decoded<List<&2, B>>>}
) -> GotL(~A, ~B, ~g, Dc.Wasm.decode.list(~A, ~dn, f, bs), os, r):
  F.obind.inv(Nat, List<&2, B>, GotL(~A, ~B, ~g, Dc.Wasm.decode.list(~A, ~dn, f, bs), os, r), Old.Wasm.decode.count(bs),
    n => r => Old.Wasm.decode.items(~B, ~dold, n, r), Old.Wasm.Decoded{os, r}, h, +n => +r0 => +e3 => +e4 =>
      %count(bs) : GotL(~A, ~B, ~g, Dc.Wasm.decode.bind(Nat, List<&2, A>, _, n => r => Dc.Wasm.decode.items(~A, ~dn, f, n, r)), os, r)
      %Equal.sym(Maybe<&2, Old.Wasm.Decoded<Nat>>, Old.Wasm.decode.count(bs), Some{Old.Wasm.Decoded{n, r0}}, e3) :
        GotL(~A, ~B, ~g, Dc.Wasm.decode.bind(Nat, List<&2, A>, F.conv(Nat, _), n => r => Dc.Wasm.decode.items(~A, ~dn, f, n, r)), os, r)
      items(~A, ~B, ~g, ~dold, ~dn, ~hd, ~hs, f, n, r0, os, r, F.le.lt(F.len(r0), F.len(bs), f, S.count(bs, n, r0, e3), hf), e4))

# n items, of a decoder that needs no fuel
def items0(~A: Data, ~B: Data, ~g: A -> Maybe<&2, B>,
  ~dold: List<&2, Word(8n)> -> Maybe<&2, Old.Wasm.Decoded<B>>, ~dn: Nat -> List<&2, Word(8n)> -> Maybe<&2, Dc.Wasm.Decoded<A>>,
  ~hd: @f:Nat -> @bs:List<&2, Word(8n)> -> @o:B -> @r:List<&2, Word(8n)> ->
    {dold(bs) == Some{Old.Wasm.Decoded{o, r}} : Maybe<&2, Old.Wasm.Decoded<B>>} -> F.Got(A, B, g, dn(f, bs), o, r),
  ~hs: @bs:List<&2, Word(8n)> -> @o:B -> @r:List<&2, Word(8n)> -> {dold(bs) == Some{Old.Wasm.Decoded{o, r}} : Maybe<&2, Old.Wasm.Decoded<B>>} ->
    {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool},
  +f: Nat, n: Nat, +bs: List<&2, Word(8n)>, +os: List<&2, B>, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.items(~B, ~dold, n, bs) == Some{Old.Wasm.Decoded{os, r}} : Maybe<&2, Old.Wasm.Decoded<List<&2, B>>>}
) -> GotL(~A, ~B, ~g, Dc.Wasm.decode.items(~A, ~dn, f, n, bs), os, r):
  match n:
    case 0n:
      F.od.inj(List<&2, B>, GotL(~A, ~B, ~g, Some{Dc.Wasm.Decoded{Nil{}, bs}}, os, r), Nil{}, bs, os, r, h, +eo => +er =>
        %eo : GotL(~A, ~B, ~g, Some{Dc.Wasm.Decoded{Nil{}, bs}}, _, r)
        %er : GotL(~A, ~B, ~g, Some{Dc.Wasm.Decoded{Nil{}, bs}}, Nil{}, _)
        (Nil{}, ({==}, {==})))
    case 1n+(+p):
      F.obind.inv(B, List<&2, B>, GotL(~A, ~B, ~g, Dc.Wasm.decode.items(~A, ~dn, f, 1n+p, bs), os, r), dold(bs),
        x => r => Old.Wasm.decode.cons(B, x, Old.Wasm.decode.items(~B, ~dold, p, r)), Old.Wasm.Decoded{os, r}, h, +o1 => +r1 => +e1 => +e2 =>
          F.ocons.inv(B, GotL(~A, ~B, ~g, Dc.Wasm.decode.items(~A, ~dn, f, 1n+p, bs), os, r), o1, Old.Wasm.decode.items(~B, ~dold, p, r1), os, r, e2,
            +ys => +r2 => +em => +eo => +er =>
              %eo : GotL(~A, ~B, ~g, Dc.Wasm.decode.items(~A, ~dn, f, 1n+p, bs), _, r)
              %er : GotL(~A, ~B, ~g, Dc.Wasm.decode.items(~A, ~dn, f, 1n+p, bs), Con{o1, ys}, _)
              F.got.use(A, B, GotL(~A, ~B, ~g, Dc.Wasm.decode.items(~A, ~dn, f, 1n+p, bs), Con{o1, ys}, r2), g, dn(f, bs), o1, r1,
                hd(f, bs, o1, r1, e1), +x => +g1 => +g2 =>
                  F.got.use(List<&2, A>, List<&2, B>, GotL(~A, ~B, ~g, Dc.Wasm.decode.items(~A, ~dn, f, 1n+p, bs), Con{o1, ys}, r2),
                    l => Down.each(~A, ~B, ~g, l), Dc.Wasm.decode.items(~A, ~dn, f, p, r1), ys, r2,
                    items0(~A, ~B, ~g, ~dold, ~dn, ~hd, ~hs, f, p, r1, ys, r2, em),
                    +xs => +g3 => +g4 =>
                      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<A>>, dn(f, bs), Some{Dc.Wasm.Decoded{x, r1}}, g1) :
                        GotL(~A, ~B, ~g, Dc.Wasm.decode.bind(A, List<&2, A>, _, x => r => Dc.Wasm.decode.cons(A, x, Dc.Wasm.decode.items(~A, ~dn, f, p, r))), Con{o1, ys}, r2)
                      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, A>>>, Dc.Wasm.decode.items(~A, ~dn, f, p, r1), Some{Dc.Wasm.Decoded{xs, r2}}, g3) :
                        GotL(~A, ~B, ~g, Dc.Wasm.decode.cons(A, x, _), Con{o1, ys}, r2)
                      (Con{x, xs}, ({==}, each.cons(~A, ~B, ~g, x, xs, o1, ys, g2, g4)))))))

# a list of items (spec 5.1.3)
def vec0(~A: Data, ~B: Data, ~g: A -> Maybe<&2, B>,
  ~dold: List<&2, Word(8n)> -> Maybe<&2, Old.Wasm.Decoded<B>>, ~dn: Nat -> List<&2, Word(8n)> -> Maybe<&2, Dc.Wasm.Decoded<A>>,
  ~hd: @f:Nat -> @bs:List<&2, Word(8n)> -> @o:B -> @r:List<&2, Word(8n)> ->
    {dold(bs) == Some{Old.Wasm.Decoded{o, r}} : Maybe<&2, Old.Wasm.Decoded<B>>} -> F.Got(A, B, g, dn(f, bs), o, r),
  ~hs: @bs:List<&2, Word(8n)> -> @o:B -> @r:List<&2, Word(8n)> -> {dold(bs) == Some{Old.Wasm.Decoded{o, r}} : Maybe<&2, Old.Wasm.Decoded<B>>} ->
    {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool},
  +f: Nat, +bs: List<&2, Word(8n)>, +os: List<&2, B>, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.vec(~B, ~dold, bs) == Some{Old.Wasm.Decoded{os, r}} : Maybe<&2, Old.Wasm.Decoded<List<&2, B>>>}
) -> GotL(~A, ~B, ~g, Dc.Wasm.decode.list(~A, ~dn, f, bs), os, r):
  F.obind.inv(Nat, List<&2, B>, GotL(~A, ~B, ~g, Dc.Wasm.decode.list(~A, ~dn, f, bs), os, r), Old.Wasm.decode.count(bs),
    n => r => Old.Wasm.decode.items(~B, ~dold, n, r), Old.Wasm.Decoded{os, r}, h, +n => +r0 => +e3 => +e4 =>
      %count(bs) : GotL(~A, ~B, ~g, Dc.Wasm.decode.bind(Nat, List<&2, A>, _, n => r => Dc.Wasm.decode.items(~A, ~dn, f, n, r)), os, r)
      %Equal.sym(Maybe<&2, Old.Wasm.Decoded<Nat>>, Old.Wasm.decode.count(bs), Some{Old.Wasm.Decoded{n, r0}}, e3) :
        GotL(~A, ~B, ~g, Dc.Wasm.decode.bind(Nat, List<&2, A>, F.conv(Nat, _), n => r => Dc.Wasm.decode.items(~A, ~dn, f, n, r)), os, r)
      items0(~A, ~B, ~g, ~dold, ~dn, ~hd, ~hs, f, n, r0, os, r, e4))

def MGotL(~A: Data, ~B: Data, ~g: A -> Maybe<&2, B>, m: Maybe<&2, List<&2, A>>, os: List<&2, B>) -> Type:
  F.MGot(List<&2, A>, List<&2, B>, l => Down.each(~A, ~B, ~g, l), m, os)

# the items of a section (spec 5.5.2), its whole content, if any
def part(~A: Data, ~B: Data, ~g: A -> Maybe<&2, B>,
  ~dold: List<&2, Word(8n)> -> Maybe<&2, Old.Wasm.Decoded<B>>, ~dn: Nat -> List<&2, Word(8n)> -> Maybe<&2, Dc.Wasm.Decoded<A>>,
  ~hd: @f:Nat -> @bs:List<&2, Word(8n)> -> @o:B -> @r:List<&2, Word(8n)> -> {Nat.is_lt(F.len(bs), f) == True{} : Bool} ->
    {dold(bs) == Some{Old.Wasm.Decoded{o, r}} : Maybe<&2, Old.Wasm.Decoded<B>>} -> F.Got(A, B, g, dn(f, bs), o, r),
  ~hs: @bs:List<&2, Word(8n)> -> @o:B -> @r:List<&2, Word(8n)> -> {dold(bs) == Some{Old.Wasm.Decoded{o, r}} : Maybe<&2, Old.Wasm.Decoded<B>>} ->
    {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool},
  c: Maybe<&2, List<&2, Word(8n)>>, +os: List<&2, B>,
  h: {Old.Wasm.decode.part(~B, ~dold, c) == Some{os} : Maybe<&2, List<&2, B>>}
) -> MGotL(~A, ~B, ~g, Dc.Wasm.decode.part(~A, ~dn, c), os):
  match c:
    case None{}:
      (Nil{}, ({==}, h))
    case Some{+bs}:
      F.odone.inv(List<&2, B>, MGotL(~A, ~B, ~g, Dc.Wasm.decode.part(~A, ~dn, Some{bs}), os), Old.Wasm.decode.vec(~B, ~dold, bs), os, h, +e =>
        F.got.use(List<&2, A>, List<&2, B>, MGotL(~A, ~B, ~g, Dc.Wasm.decode.part(~A, ~dn, Some{bs}), os),
          l => Down.each(~A, ~B, ~g, l), Dc.Wasm.decode.list(~A, ~dn, 1n+F.len(bs), bs), os, Nil{},
          vec(~A, ~B, ~g, ~dold, ~dn, ~hd, ~hs, 1n+F.len(bs), bs, os, Nil{}, F.lt.self(F.len(bs)), e), +xs => +g1 => +g2 =>
            %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, A>>>, Dc.Wasm.decode.list(~A, ~dn, 1n+F.len(bs), bs), Some{Dc.Wasm.Decoded{xs, Nil{}}}, g1) :
              MGotL(~A, ~B, ~g, Dc.Wasm.decode.done(List<&2, A>, _), os)
            (xs, ({==}, g2))))

# Sections of the old decoder
# ---------------------------

# the item proofs that part takes, as defs: a λ argument would unfold
# into its ~ parameter, where BendTT cannot type a rewrite's evidence
def functype.hd(f: Nat, bs: List<&2, Word(8n)>, t: Old.Wasm.Type, r: List<&2, Word(8n)>, hf: {Nat.is_lt(F.len(bs), f) == True{} : Bool},
  h: {Old.Wasm.decode.functype(bs) == Some{Old.Wasm.Decoded{t, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Type>>}
) -> GotT(Dc.Wasm.decode.rectype(bs), t, r):
  functype(bs, t, r, h)

def functype.hs(bs: List<&2, Word(8n)>, t: Old.Wasm.Type, r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.functype(bs) == Some{Old.Wasm.Decoded{t, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Type>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  S.functype(bs, t, r, h)

def limits.hd(f: Nat, bs: List<&2, Word(8n)>, l: Old.Wasm.Limits, r: List<&2, Word(8n)>, hf: {Nat.is_lt(F.len(bs), f) == True{} : Bool},
  h: {Old.Wasm.decode.limits(bs) == Some{Old.Wasm.Decoded{l, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Limits>>}
) -> GotM(Dc.Wasm.decode.memtype(bs), l, r):
  limits(bs, l, r, h)

def limits.hs(bs: List<&2, Word(8n)>, l: Old.Wasm.Limits, r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.limits(bs) == Some{Old.Wasm.Decoded{l, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Limits>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  S.limits(bs, l, r, h)

def export.hd(f: Nat, bs: List<&2, Word(8n)>, e: Old.Wasm.Export, r: List<&2, Word(8n)>, hf: {Nat.is_lt(F.len(bs), f) == True{} : Bool},
  h: {Old.Wasm.decode.export(bs) == Some{Old.Wasm.Decoded{e, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Export>>}
) -> GotE(Dc.Wasm.decode.export(bs), e, r):
  export(bs, e, r, h)

def export.hs(bs: List<&2, Word(8n)>, e: Old.Wasm.Export, r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.export(bs) == Some{Old.Wasm.Decoded{e, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Export>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  S.export(bs, e, r, h)

# the type section (spec 5.5.4)
def types(c: Maybe<&2, List<&2, Word(8n)>>, +ts: List<&2, Old.Wasm.Type>,
  h: {Old.Wasm.decode.part(~Old.Wasm.Type, ~Old.Wasm.decode.functype, c) == Some{ts} : Maybe<&2, List<&2, Old.Wasm.Type>>}
) -> MGotL(~Sx.Wasm.Functype, ~Old.Wasm.Type, ~Down.functype, Dc.Wasm.decode.part(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), c), ts):
  part(~Sx.Wasm.Functype, ~Old.Wasm.Type, ~Down.functype, ~Old.Wasm.decode.functype, ~(f => b => Dc.Wasm.decode.rectype(b)),
    ~functype.hd, ~functype.hs, c, ts, h)

# the memory section (spec 5.5.8)
def mems(c: Maybe<&2, List<&2, Word(8n)>>, +ls: List<&2, Old.Wasm.Limits>,
  h: {Old.Wasm.decode.part(~Old.Wasm.Limits, ~Old.Wasm.decode.limits, c) == Some{ls} : Maybe<&2, List<&2, Old.Wasm.Limits>>}
) -> MGotL(~Sx.Wasm.Memtype, ~Old.Wasm.Limits, ~memtype.down, Dc.Wasm.decode.part(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)), c), ls):
  part(~Sx.Wasm.Memtype, ~Old.Wasm.Limits, ~memtype.down, ~Old.Wasm.decode.limits, ~(f => b => Dc.Wasm.decode.memtype(b)),
    ~limits.hd, ~limits.hs, c, ls, h)

# the export section (spec 5.5.10)
def exports(c: Maybe<&2, List<&2, Word(8n)>>, +es: List<&2, Old.Wasm.Export>,
  h: {Old.Wasm.decode.part(~Old.Wasm.Export, ~Old.Wasm.decode.export, c) == Some{es} : Maybe<&2, List<&2, Old.Wasm.Export>>}
) -> MGotL(~Sx.Wasm.Export, ~Old.Wasm.Export, ~Down.export, Dc.Wasm.decode.part(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), c), es):
  part(~Sx.Wasm.Export, ~Old.Wasm.Export, ~Down.export, ~Old.Wasm.decode.export, ~(f => b => Dc.Wasm.decode.export(b)),
    ~export.hd, ~export.hs, c, es, h)
