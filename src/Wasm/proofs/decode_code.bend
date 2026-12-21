import Base
import ../../Shared/shared.bend as Sd
import ../shared/shared/syntax.bend as Sx
import ../shared/decode.bend as Dc
import ../i32/impl.bend as Old
import ./down.bend as Down
import ./facts.bend as F
import ./leb.bend as L
import ./arith.bend as A
import ./decode_shrink.bend as S
import ./decode_parts.bend as P
import ./decode_instrs.bend as I

# Decoding: functions and data
# ============================
#
# What the old decoder (Wasm/i32/impl.bend) reads of the code section and the data
# section, the decoder (decode.bend) reads too, as what Down turns into the
# old functions and data segment.

# Locals
# ------

# the number of a group of locals of i32
def loc.down(l: Dc.Wasm.Locals) -> Maybe<&2, U32>:
  match l:
    case Dc.Wasm.Locals{n, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}}:
      Some{n}
    case _:
      None{}

def GotLoc(m: Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Locals>>, n: U32, r: List<&2, Word(8n)>) -> Type:
  F.Got(Dc.Wasm.Locals, U32, loc.down, m, n, r)

# a group of locals (spec 5.5.13): their number, then i32
def local(+bs: List<&2, Word(8n)>, +n: U32, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.local(bs) == Some{Old.Wasm.Decoded{n, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
) -> GotLoc(Dc.Wasm.decode.local(bs), n, r):
  F.obind.inv(U32, U32, GotLoc(Dc.Wasm.decode.local(bs), n, r), Old.Wasm.decode.u32(bs),
    n => r => Old.Wasm.decode.bind(U32, U32, Old.Wasm.decode.byte(127, r), t => r2 => Some{Old.Wasm.Decoded{n, r2}}),
    Old.Wasm.Decoded{n, r}, h, +x => +r1 => +e1 => +e2 =>
      %L.u32(bs) : GotLoc(Dc.Wasm.decode.bind(U32, Dc.Wasm.Locals, _, n => r =>
        Dc.Wasm.decode.map(Sx.Wasm.Valtype, Dc.Wasm.Locals, t => Dc.Wasm.Locals{n, t}, Dc.Wasm.decode.valtype(r))), n, r)
      %Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, Old.Wasm.decode.u32(bs), Some{Old.Wasm.Decoded{x, r1}}, e1) :
        GotLoc(Dc.Wasm.decode.bind(U32, Dc.Wasm.Locals, F.conv(U32, _), n => r =>
          Dc.Wasm.decode.map(Sx.Wasm.Valtype, Dc.Wasm.Locals, t => Dc.Wasm.Locals{n, t}, Dc.Wasm.decode.valtype(r))), n, r)
      F.obind.inv(U32, U32, GotLoc(Dc.Wasm.decode.map(Sx.Wasm.Valtype, Dc.Wasm.Locals, t => Dc.Wasm.Locals{x, t}, Dc.Wasm.decode.valtype(r1)), n, r),
        Old.Wasm.decode.byte(127, r1), t => r2 => Some{Old.Wasm.Decoded{x, r2}}, Old.Wasm.Decoded{n, r}, e2, +y => +r2 => +e3 => +e4 =>
          F.obyte.inv(GotLoc(Dc.Wasm.decode.map(Sx.Wasm.Valtype, Dc.Wasm.Locals, t => Dc.Wasm.Locals{x, t}, Dc.Wasm.decode.valtype(r1)), n, r),
            127, r1, y, r2, e3, +rest => +eb => +er =>
              %eb : GotLoc(Dc.Wasm.decode.map(Sx.Wasm.Valtype, Dc.Wasm.Locals, t => Dc.Wasm.Locals{x, t}, Dc.Wasm.decode.valtype(_)), n, r)
              F.od.inj(U32, GotLoc(Some{Dc.Wasm.Decoded{Dc.Wasm.Locals{x, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}}, rest}}, n, r), x, r2, n, r, e4, +ex => +er2 =>
                (Dc.Wasm.Locals{x, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}},
                  (Equal.cong(List<&2, Word(8n)>, Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Locals>>, l => Some{Dc.Wasm.Decoded{Dc.Wasm.Locals{x, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}}, l}}, rest, r,
                    Equal.trans(List<&2, Word(8n)>, rest, r2, r, er, er2)),
                   Equal.cong(U32, Maybe<&2, U32>, v => Some{v}, x, n, ex)))))))

# the item proofs that P.vec0 and P.part take, as defs (see P.functype.hd)
def local.hd(f: Nat, bs: List<&2, Word(8n)>, n: U32, r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.local(bs) == Some{Old.Wasm.Decoded{n, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
) -> GotLoc(Dc.Wasm.decode.local(bs), n, r):
  local(bs, n, r, h)

def local.hs(bs: List<&2, Word(8n)>, n: U32, r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.local(bs) == Some{Old.Wasm.Decoded{n, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  S.local(bs, n, r, h)

# the groups of locals of a function
def locals(+bs: List<&2, Word(8n)>, +ns: List<&2, U32>, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.vec(~U32, ~Old.Wasm.decode.local, bs) == Some{Old.Wasm.Decoded{ns, r}} : Maybe<&2, Old.Wasm.Decoded<List<&2, U32>>>}
) -> P.GotL(~Dc.Wasm.Locals, ~U32, ~loc.down, Dc.Wasm.decode.list(~Dc.Wasm.Locals, ~(f => b => Dc.Wasm.decode.local(b)), 0n, bs), ns, r):
  P.vec0(~Dc.Wasm.Locals, ~U32, ~loc.down, ~Old.Wasm.decode.local, ~(f => b => Dc.Wasm.decode.local(b)),
    ~local.hd, ~local.hs, 0n, bs, ns, r, h)

def map.id(R: Maybe<&2, Nat>) -> {R == Maybe.map(&2, Nat, Nat, m => Nat.add(0n, m), R) : Maybe<&2, Nat>}:
  match R:
    case None{}:
      {==}
    case Some{m}:
      {==}

def map.comp(+i: Nat, R: Maybe<&2, Nat>) ->
  {Maybe.map(&2, Nat, Nat, n => 1n+n, Maybe.map(&2, Nat, Nat, m => Nat.add(i, m), R)) == Maybe.map(&2, Nat, Nat, m => Nat.add(1n+i, m), R) : Maybe<&2, Nat>}:
  match R:
    case None{}:
      {==}
    case Some{m}:
      {==}

# the locals of a group of i32, then more
def results.app(j: Nat, +L: List<&2, Sx.Wasm.Valtype>) ->
  {Down.results(List.append(&2, Sx.Wasm.Valtype, List.replicate(Sx.Wasm.Valtype, j, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}), L)) ==
    Maybe.map(&2, Nat, Nat, m => Nat.add(j, m), Down.results(L)) : Maybe<&2, Nat>}:
  match j:
    case 0n:
      map.id(Down.results(L))
    case 1n+(+i):
      %Equal.sym(Maybe<&2, Nat>, Down.results(List.append(&2, Sx.Wasm.Valtype, List.replicate(Sx.Wasm.Valtype, i, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}), L)),
        Maybe.map(&2, Nat, Nat, m => Nat.add(i, m), Down.results(L)), results.app(i, L)) :
        {Maybe.map(&2, Nat, Nat, n => 1n+n, _) == Maybe.map(&2, Nat, Nat, m => Nat.add(1n+i, m), Down.results(L)) : Maybe<&2, Nat>}
      map.comp(i, Down.results(L))

# what the decoder knows of the locals of the groups gs, after acc of them,
# that the old decoder sums to k: no sum wraps, and there are k - acc
def LP(gs: List<&2, Dc.Wasm.Locals>, acc: U32, k: U32) -> Type:
  {Dc.Wasm.locals.fit(gs, acc) == True{} : Bool} &
    {Maybe.map(&2, Nat, Nat, m => Nat.add(U32.to_nat(acc), m), Down.results(Dc.Wasm.locals.of(gs))) == Some{U32.to_nat(k)} : Maybe<&2, Nat>}

def EachL(gs: List<&2, Dc.Wasm.Locals>) -> Maybe<&2, List<&2, U32>>:
  Down.each(~Dc.Wasm.Locals, ~U32, ~loc.down, gs)

def locs.map(R: Maybe<&2, Nat>, +A: Nat, +N: Nat, -Sm: Nat, +K: Nat, es: {Sm == Nat.add(A, N) : Nat},
  h: {Maybe.map(&2, Nat, Nat, m => Nat.add(Sm, m), R) == Some{K} : Maybe<&2, Nat>}
) -> {Maybe.map(&2, Nat, Nat, m => Nat.add(A, m), Maybe.map(&2, Nat, Nat, m => Nat.add(N, m), R)) == Some{K} : Maybe<&2, Nat>}:
  match R:
    case None{}:
      F.none.some(Nat, {None{} == Some{K} : Maybe<&2, Nat>}, K, h)
    case Some{+m}:
      %A.add.assoc(A, N, m) : {Some{_} == Some{K} : Maybe<&2, Nat>}
      %es : {Some{Nat.add(_, m)} == Some{K} : Maybe<&2, Nat>}
      h

def fit.eq(+acc: U32, +n: U32, +rest: List<&2, Dc.Wasm.Locals>, hge: {U32.is_ge(U32.add(acc, n), acc) == True{} : Bool},
  f1: {Dc.Wasm.locals.fit(rest, U32.add(acc, n)) == True{} : Bool}
) -> {Bool.and(U32.is_ge(U32.add(acc, n), acc), Dc.Wasm.locals.fit(rest, U32.add(acc, n))) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_ge(U32.add(acc, n), acc), True{}, hge) : {Bool.and(_, Dc.Wasm.locals.fit(rest, U32.add(acc, n))) == True{} : Bool}
  f1

def locs.res(+acc: U32, +n: U32, +rest: List<&2, Dc.Wasm.Locals>, +k: U32,
  ha: {U32.is_le(acc, 50000) == True{} : Bool}, hn: {U32.is_le(n, 50000) == True{} : Bool},
  f2: {Maybe.map(&2, Nat, Nat, m => Nat.add(U32.to_nat(U32.add(acc, n)), m), Down.results(Dc.Wasm.locals.of(rest))) == Some{U32.to_nat(k)} : Maybe<&2, Nat>}
) -> {Maybe.map(&2, Nat, Nat, m => Nat.add(U32.to_nat(acc), m), Down.results(List.append(&2, Sx.Wasm.Valtype,
    List.replicate(Sx.Wasm.Valtype, U32.to_nat(n), Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}), Dc.Wasm.locals.of(rest)))) == Some{U32.to_nat(k)} : Maybe<&2, Nat>}:
  %Equal.sym(Maybe<&2, Nat>, Down.results(List.append(&2, Sx.Wasm.Valtype, List.replicate(Sx.Wasm.Valtype, U32.to_nat(n), Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}), Dc.Wasm.locals.of(rest))),
    Maybe.map(&2, Nat, Nat, m => Nat.add(U32.to_nat(n), m), Down.results(Dc.Wasm.locals.of(rest))), results.app(U32.to_nat(n), Dc.Wasm.locals.of(rest))) :
    {Maybe.map(&2, Nat, Nat, m => Nat.add(U32.to_nat(acc), m), _) == Some{U32.to_nat(k)} : Maybe<&2, Nat>}
  locs.map(Down.results(Dc.Wasm.locals.of(rest)), U32.to_nat(acc), U32.to_nat(n), U32.to_nat(U32.add(acc, n)), U32.to_nat(k), A.add.small(acc, n, ha, hn), f2)

def locs.i32(+n: U32, +rest: List<&2, Dc.Wasm.Locals>, +acc: U32, +k: U32,
  +hn: {U32.is_le(n, 50000) == True{} : Bool}, +ha: {U32.is_le(acc, 50000) == True{} : Bool}, p: LP(rest, U32.add(acc, n), k)
) -> LP(Con{Dc.Wasm.Locals{n, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}}, rest}, acc, k):
  match p:
    case (f1, f2):
      (fit.eq(acc, n, rest, A.ge.small(acc, n, ha, hn), f1), locs.res(acc, n, rest, k, ha, hn, f2))

def LIH(rest: List<&2, Dc.Wasm.Locals>) -> Type:
  @ns:List<&2, U32> -> @acc:U32 -> @k:U32 -> {EachL(rest) == Some{ns} : Maybe<&2, List<&2, U32>>} ->
    {U32.is_le(acc, 50000) == True{} : Bool} -> {Old.Wasm.locals.sum(ns, acc) == Some{k} : Maybe<&2, U32>} -> LP(rest, acc, k)

def locs.if(-G: Type, z: Bool, +n: U32, +ns2: List<&2, U32>, +acc: U32, +k: U32,
  +ez: {Bool.and(U32.is_le(n, 50000), U32.is_le(U32.add(acc, n), 50000)) == z : Bool},
  h: {Old.Wasm.locals.if(z, u => Old.Wasm.locals.sum(ns2, U32.add(acc, n))) == Some{k} : Maybe<&2, U32>},
  c: {U32.is_le(n, 50000) == True{} : Bool} -> {U32.is_le(U32.add(acc, n), 50000) == True{} : Bool} -> {Old.Wasm.locals.sum(ns2, U32.add(acc, n)) == Some{k} : Maybe<&2, U32>} -> G
) -> G:
  match z:
    case False{}:
      F.none.some(U32, G, k, h)
    case True{}:
      c(F.and.l(U32.is_le(n, 50000), U32.is_le(U32.add(acc, n), 50000), ez), F.and.r(U32.is_le(n, 50000), U32.is_le(U32.add(acc, n), 50000), ez), h)

def locs.nil(+acc: U32, +k: U32, ek: {acc == k : U32}) ->
  {Some{Nat.add(U32.to_nat(acc), 0n)} == Some{U32.to_nat(k)} : Maybe<&2, Nat>}:
  %Equal.sym(Nat, Nat.add(U32.to_nat(acc), 0n), U32.to_nat(acc), A.add.zero(U32.to_nat(acc))) :
    {Some{_} == Some{U32.to_nat(k)} : Maybe<&2, Nat>}
  Equal.cong(U32, Maybe<&2, Nat>, v => Some{U32.to_nat(v)}, acc, k, ek)

def locs.t(t: Sx.Wasm.Valtype, +n: U32, +rest: List<&2, Dc.Wasm.Locals>, +ns: List<&2, U32>, +acc: U32, +k: U32, +n2: U32, +ns2: List<&2, U32>,
  e1: {loc.down(Dc.Wasm.Locals{n, t}) == Some{n2} : Maybe<&2, U32>}, e2: {EachL(rest) == Some{ns2} : Maybe<&2, List<&2, U32>>},
  ens: {Con{n2, ns2} == ns : List<&2, U32>}, +ha: {U32.is_le(acc, 50000) == True{} : Bool},
  hs: {Old.Wasm.locals.sum(ns, acc) == Some{k} : Maybe<&2, U32>}, ih: LIH(rest)
) -> LP(Con{Dc.Wasm.Locals{n, t}, rest}, acc, k):
  match t:
    case Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}:
      +en = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, n), Some{n}, Some{n2}, e1)
      +hs2 = Equal.trans(Maybe<&2, U32>, Old.Wasm.locals.sum(Con{n, ns2}, acc), Old.Wasm.locals.sum(ns, acc), Some{k},
        Equal.cong(List<&2, U32>, Maybe<&2, U32>, l => Old.Wasm.locals.sum(l, acc), Con{n, ns2}, ns,
          Equal.trans(List<&2, U32>, Con{n, ns2}, Con{n2, ns2}, ns, Equal.cong(U32, List<&2, U32>, x => Con{x, ns2}, n, n2, en), ens)), hs)
      locs.if(LP(Con{Dc.Wasm.Locals{n, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}}, rest}, acc, k),
        Bool.and(U32.is_le(n, 50000), U32.is_le(U32.add(acc, n), 50000)), n, ns2, acc, k, {==}, hs2,
        +hn => +hsl => +hsum => locs.i32(n, rest, acc, k, hn, ha, ih(ns2, U32.add(acc, n), k, e2, hsl, hsum)))
    case Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}:
      F.none.some(U32, LP(Con{Dc.Wasm.Locals{n, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}}, rest}, acc, k), n2, e1)
    case Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f32{}}:
      F.none.some(U32, LP(Con{Dc.Wasm.Locals{n, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f32{}}}, rest}, acc, k), n2, e1)
    case Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f64{}}:
      F.none.some(U32, LP(Con{Dc.Wasm.Locals{n, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f64{}}}, rest}, acc, k), n2, e1)
    case Sx.Wasm.Valtype.v128{}:
      F.none.some(U32, LP(Con{Dc.Wasm.Locals{n, Sx.Wasm.Valtype.v128{}}, rest}, acc, k), n2, e1)
    case Sx.Wasm.Valtype.ref{nl, ht}:
      F.none.some(U32, LP(Con{Dc.Wasm.Locals{n, Sx.Wasm.Valtype.ref{nl, ht}}, rest}, acc, k), n2, e1)

# the old decoder's sum of the groups of locals: the decoder finds no wrap,
# and as many locals
def locs(gs: List<&2, Dc.Wasm.Locals>, +ns: List<&2, U32>, +acc: U32, +k: U32,
  he: {EachL(gs) == Some{ns} : Maybe<&2, List<&2, U32>>}, +ha: {U32.is_le(acc, 50000) == True{} : Bool},
  hs: {Old.Wasm.locals.sum(ns, acc) == Some{k} : Maybe<&2, U32>}
) -> LP(gs, acc, k):
  match gs:
    case Nil{}:
      +hs0 = Equal.trans(Maybe<&2, U32>, Some{acc}, Old.Wasm.locals.sum(ns, acc), Some{k},
        Equal.cong(List<&2, U32>, Maybe<&2, U32>, l => Old.Wasm.locals.sum(l, acc), Nil{}, ns, F.od.inj.list(U32, ns, he)), hs)
      ({==}, locs.nil(acc, k, Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, acc), Some{acc}, Some{k}, hs0)))
    case Con{Dc.Wasm.Locals{+n, +t}, +rest}:
      I.dcons.inv(U32, LP(Con{Dc.Wasm.Locals{n, t}, rest}, acc, k), loc.down(Dc.Wasm.Locals{n, t}), EachL(rest), ns, he,
        +n2 => +ns2 => +e1 => +e2 => +ens =>
          locs.t(t, n, rest, ns, acc, k, n2, ns2, e1, e2, ens, ha, hs,
            +a1 => +a2 => +a3 => +a4 => +a5 => a6 => locs(rest, a1, a2, a3, a4, a5, a6)))

# Functions
# ---------

# the old code of a function's code: locals of i32, and old instructions
def code.down(c: Dc.Wasm.Code) -> Maybe<&2, Old.Wasm.Code>:
  match c:
    case Dc.Wasm.Code{ls, b}:
      Maybe.bind(&2, Nat, Old.Wasm.Code, Down.results(ls), n =>
        Maybe.map(&2, List<&2, Old.Wasm.Instr>, Old.Wasm.Code, b2 => Old.Wasm.Code{n, b2}, Down.instrs(b)))

def GotC(m: Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>, oc: Old.Wasm.Code, r: List<&2, Word(8n)>) -> Type:
  F.Got(Dc.Wasm.Code, Old.Wasm.Code, code.down, m, oc, r)

def osum.inv(-G: Type, m: Maybe<&2, U32>, +bs: List<&2, Word(8n)>, +oc: Old.Wasm.Code, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.func.body(m, bs) == Some{Old.Wasm.Decoded{oc, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Code>>},
  k: @n:U32 -> {m == Some{n} : Maybe<&2, U32>} ->
    {Old.Wasm.decode.bind(List<&2, Old.Wasm.Instr>, Old.Wasm.Code, Old.Wasm.decode.instrs(1n+F.len(bs), bs), b => r =>
      Some{Old.Wasm.Decoded{Old.Wasm.Code{U32.to_nat(n), b}, r}}) == Some{Old.Wasm.Decoded{oc, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Code>>} -> G
) -> G:
  match m:
    case None{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Code>, G, Old.Wasm.Decoded{oc, r}, h)
    case Some{n}:
      k(n, {==}, h)

def code.eq(-ls: List<&2, Sx.Wasm.Valtype>, -bs2: List<&2, Sx.Wasm.Instr>, -n: Nat, -b: List<&2, Old.Wasm.Instr>, -oc: Old.Wasm.Code,
  hr: {Down.results(ls) == Some{n} : Maybe<&2, Nat>}, hi: {Down.instrs(bs2) == Some{b} : Maybe<&2, List<&2, Old.Wasm.Instr>>},
  eo: {Old.Wasm.Code{n, b} == oc : Old.Wasm.Code}
) -> {code.down(Dc.Wasm.Code{ls, bs2}) == Some{oc} : Maybe<&2, Old.Wasm.Code>}:
  %Equal.sym(Maybe<&2, Nat>, Down.results(ls), Some{n}, hr) :
    {Maybe.bind(&2, Nat, Old.Wasm.Code, _, n => Maybe.map(&2, List<&2, Old.Wasm.Instr>, Old.Wasm.Code, b2 => Old.Wasm.Code{n, b2}, Down.instrs(bs2))) == Some{oc} : Maybe<&2, Old.Wasm.Code>}
  %Equal.sym(Maybe<&2, List<&2, Old.Wasm.Instr>>, Down.instrs(bs2), Some{b}, hi) :
    {Maybe.map(&2, List<&2, Old.Wasm.Instr>, Old.Wasm.Code, b2 => Old.Wasm.Code{n, b2}, _) == Some{oc} : Maybe<&2, Old.Wasm.Code>}
  Equal.cong(Old.Wasm.Code, Maybe<&2, Old.Wasm.Code>, z => Some{z}, Old.Wasm.Code{n, b}, oc, eo)

def func.lp(+f: Nat, +gs: List<&2, Dc.Wasm.Locals>, +k: U32, +r1: List<&2, Word(8n)>, +oc: Old.Wasm.Code, +r: List<&2, Word(8n)>,
  p: LP(gs, 0, k),
  e3: {Old.Wasm.decode.bind(List<&2, Old.Wasm.Instr>, Old.Wasm.Code, Old.Wasm.decode.instrs(1n+F.len(r1), r1), b => r =>
      Some{Old.Wasm.Decoded{Old.Wasm.Code{U32.to_nat(k), b}, r}}) == Some{Old.Wasm.Decoded{oc, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Code>>},
  +hfr: {Nat.is_le(1n+F.len(r1), f) == True{} : Bool}
) -> GotC(Dc.Wasm.decode.func.if(Dc.Wasm.locals.fit(gs, 0), gs, f, r1), oc, r):
  match p:
    case (f1, f2):
      +hres = Equal.trans(Maybe<&2, Nat>, Down.results(Dc.Wasm.locals.of(gs)),
        Maybe.map(&2, Nat, Nat, m => Nat.add(0n, m), Down.results(Dc.Wasm.locals.of(gs))), Some{U32.to_nat(k)},
        map.id(Down.results(Dc.Wasm.locals.of(gs))), f2)
      %Equal.sym(Bool, Dc.Wasm.locals.fit(gs, 0), True{}, f1) : GotC(Dc.Wasm.decode.func.if(_, gs, f, r1), oc, r)
      +a = {1n+F.len(r1) : Nat}
      F.obind.inv(List<&2, Old.Wasm.Instr>, Old.Wasm.Code,
        GotC(Dc.Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Dc.Wasm.Code, b => Dc.Wasm.Code{Dc.Wasm.locals.of(gs), b}, Dc.Wasm.decode.expr(f, r1)), oc, r),
        Old.Wasm.decode.instrs(a, r1), b => r => Some{Old.Wasm.Decoded{Old.Wasm.Code{U32.to_nat(k), b}, r}}, Old.Wasm.Decoded{oc, r}, e3,
        +b => +r2 => +e4 => +e5 =>
          %F.sub.add(a, f, hfr) : GotC(Dc.Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Dc.Wasm.Code, b => Dc.Wasm.Code{Dc.Wasm.locals.of(gs), b},
            Dc.Wasm.decode.instrs.go(_, r1, Nil{}, Nil{})), oc, r)
          F.got.use(List<&2, Sx.Wasm.Instr>, List<&2, Old.Wasm.Instr>,
            GotC(Dc.Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Dc.Wasm.Code, b => Dc.Wasm.Code{Dc.Wasm.locals.of(gs), b},
              Dc.Wasm.decode.instrs.go(Nat.add(a, Nat.sub(f, a)), r1, Nil{}, Nil{})), oc, r),
            Down.instrs, Dc.Wasm.decode.instrs.go(Nat.add(a, Nat.sub(f, a)), r1, Nil{}, Nil{}), b, r2,
            I.go(a, Nat.sub(f, a), r1, Nil{}, Nil{}, Nil{}, Nil{}, b, r2, {==}, {==}, e4), +bs2 => +gi1 => +gi2 =>
              %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>, Dc.Wasm.decode.instrs.go(Nat.add(a, Nat.sub(f, a)), r1, Nil{}, Nil{}), Some{Dc.Wasm.Decoded{bs2, r2}}, gi1) :
                GotC(Dc.Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Dc.Wasm.Code, b => Dc.Wasm.Code{Dc.Wasm.locals.of(gs), b}, _), oc, r)
              F.od.inj(Old.Wasm.Code, GotC(Some{Dc.Wasm.Decoded{Dc.Wasm.Code{Dc.Wasm.locals.of(gs), bs2}, r2}}, oc, r),
                Old.Wasm.Code{U32.to_nat(k), b}, r2, oc, r, e5, +eo => +er =>
                  (Dc.Wasm.Code{Dc.Wasm.locals.of(gs), bs2},
                    (Equal.cong(List<&2, Word(8n)>, Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>, l => Some{Dc.Wasm.Decoded{Dc.Wasm.Code{Dc.Wasm.locals.of(gs), bs2}, l}}, r2, r, er),
                     code.eq(Dc.Wasm.locals.of(gs), bs2, U32.to_nat(k), b, oc, hres, gi2, eo))))))

# a function's code (spec 5.5.13): its groups of locals, then its body,
# which the decoder reads with the fuel f of more than its bytes
def func(+f: Nat, +c: List<&2, Word(8n)>, +oc: Old.Wasm.Code, +r: List<&2, Word(8n)>,
  hf: {Nat.is_lt(F.len(c), f) == True{} : Bool},
  h: {Old.Wasm.decode.func(c) == Some{Old.Wasm.Decoded{oc, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Code>>}
) -> GotC(Dc.Wasm.decode.func(f, c), oc, r):
  F.obind.inv(List<&2, U32>, Old.Wasm.Code, GotC(Dc.Wasm.decode.func(f, c), oc, r), Old.Wasm.decode.vec(~U32, ~Old.Wasm.decode.local, c),
    ns => r => Old.Wasm.decode.func.body(Old.Wasm.locals.sum(ns, 0), r), Old.Wasm.Decoded{oc, r}, h, +ns => +r1 => +e1 => +e2 =>
      +hfr = F.lt.le(F.len(r1), f, F.le.lt(F.len(r1), F.len(c), f, S.vec(~U32, ~Old.Wasm.decode.local, ~local.hs, c, ns, r1, e1), hf))
      F.got.use(List<&2, Dc.Wasm.Locals>, List<&2, U32>, GotC(Dc.Wasm.decode.func(f, c), oc, r), l => Down.each(~Dc.Wasm.Locals, ~U32, ~loc.down, l),
        Dc.Wasm.decode.list(~Dc.Wasm.Locals, ~(f => b => Dc.Wasm.decode.local(b)), 0n, c), ns, r1, locals(c, ns, r1, e1), +gs => +g1 => +g2 =>
          %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>, Dc.Wasm.decode.list(~Dc.Wasm.Locals, ~(f => b => Dc.Wasm.decode.local(b)), 0n, c), Some{Dc.Wasm.Decoded{gs, r1}}, g1) :
            GotC(Dc.Wasm.decode.bind(List<&2, Dc.Wasm.Locals>, Dc.Wasm.Code, _, +gs => r => Dc.Wasm.decode.func.if(Dc.Wasm.locals.fit(gs, 0), gs, f, r)), oc, r)
          osum.inv(GotC(Dc.Wasm.decode.func.if(Dc.Wasm.locals.fit(gs, 0), gs, f, r1), oc, r), Old.Wasm.locals.sum(ns, 0), r1, oc, r, e2, +k => +esum => +e3 =>
            func.lp(f, gs, k, r1, oc, r, locs(gs, ns, 0, k, g2, {==}, esum), e3, hfr))))

# an entry of the code section (spec 5.5.13): its size, then its code
def code(+f: Nat, +bs: List<&2, Word(8n)>, +oc: Old.Wasm.Code, +r: List<&2, Word(8n)>,
  hf: {Nat.is_lt(F.len(bs), f) == True{} : Bool},
  h: {Old.Wasm.decode.code(bs) == Some{Old.Wasm.Decoded{oc, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Code>>}
) -> GotC(Dc.Wasm.decode.code(f, bs), oc, r):
  F.obind.inv(Nat, Old.Wasm.Code, GotC(Dc.Wasm.decode.code(f, bs), oc, r), Old.Wasm.decode.count(bs),
    n => r => Old.Wasm.decode.bind(List<&2, Word(8n)>, Old.Wasm.Code, Old.Wasm.decode.take(n, r), c => r2 => Old.Wasm.decode.whole(Old.Wasm.Code, Old.Wasm.decode.func(c), r2)),
    Old.Wasm.Decoded{oc, r}, h, +n => +r1 => +e1 => +e2 =>
      %P.count(bs) : GotC(Dc.Wasm.decode.bind(Nat, Dc.Wasm.Code, _, n => r =>
        Dc.Wasm.decode.bind(List<&2, Word(8n)>, Dc.Wasm.Code, Dc.Wasm.decode.take(n, r), c => r2 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(f, c), r2))), oc, r)
      %Equal.sym(Maybe<&2, Old.Wasm.Decoded<Nat>>, Old.Wasm.decode.count(bs), Some{Old.Wasm.Decoded{n, r1}}, e1) :
        GotC(Dc.Wasm.decode.bind(Nat, Dc.Wasm.Code, F.conv(Nat, _), n => r =>
          Dc.Wasm.decode.bind(List<&2, Word(8n)>, Dc.Wasm.Code, Dc.Wasm.decode.take(n, r), c => r2 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(f, c), r2))), oc, r)
      F.obind.inv(List<&2, Word(8n)>, Old.Wasm.Code,
        GotC(Dc.Wasm.decode.bind(List<&2, Word(8n)>, Dc.Wasm.Code, Dc.Wasm.decode.take(n, r1), c => r2 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(f, c), r2)), oc, r),
        Old.Wasm.decode.take(n, r1), c => r2 => Old.Wasm.decode.whole(Old.Wasm.Code, Old.Wasm.decode.func(c), r2), Old.Wasm.Decoded{oc, r}, e2,
        +c => +r2 => +e3 => +e4 =>
          %F.take(n, r1) : GotC(Dc.Wasm.decode.bind(List<&2, Word(8n)>, Dc.Wasm.Code, _, c => r2 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(f, c), r2)), oc, r)
          %Equal.sym(Maybe<&2, Old.Wasm.Decoded<List<&2, Word(8n)>>>, Old.Wasm.decode.take(n, r1), Some{Old.Wasm.Decoded{c, r2}}, e3) :
            GotC(Dc.Wasm.decode.bind(List<&2, Word(8n)>, Dc.Wasm.Code, F.conv(List<&2, Word(8n)>, _), c => r2 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(f, c), r2)), oc, r)
          F.owhole.inv(Old.Wasm.Code, GotC(Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(f, c), r2), oc, r), Old.Wasm.decode.func(c), r2, oc, r, e4,
            +ef => +er =>
              +hfc = F.le.lt(F.len(c), F.len(bs), f,
                F.le.trans(F.len(c), F.len(r1), F.len(bs), S.take.len(n, r1, c, r2, e3), S.count(bs, n, r1, e1)), hf)
              F.got.use(Dc.Wasm.Code, Old.Wasm.Code, GotC(Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(f, c), r2), oc, r), code.down,
                Dc.Wasm.decode.func(f, c), oc, Nil{}, func(f, c, oc, Nil{}, hfc, ef), +x => +g1 => +g2 =>
                  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>, Dc.Wasm.decode.func(f, c), Some{Dc.Wasm.Decoded{x, Nil{}}}, g1) :
                    GotC(Dc.Wasm.decode.whole(Dc.Wasm.Code, _, r2), oc, r)
                  (x, (Equal.cong(List<&2, Word(8n)>, Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>, l => Some{Dc.Wasm.Decoded{x, l}}, r2, r, er), g2))))))

def code.sh(+bs: List<&2, Word(8n)>, +y: Old.Wasm.Code, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.code(bs) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Code>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  F.sh.bind(Nat, Old.Wasm.Code, bs, Old.Wasm.decode.count(bs),
    n => r => Old.Wasm.decode.bind(List<&2, Word(8n)>, Old.Wasm.Code, Old.Wasm.decode.take(n, r), c => r2 => Old.Wasm.decode.whole(Old.Wasm.Code, Old.Wasm.decode.func(c), r2)), y, r,
    +o => +r1 => +e => S.count(bs, o, r1, e),
    +o => +r1 => +e => F.sh.bind(List<&2, Word(8n)>, Old.Wasm.Code, r1, Old.Wasm.decode.take(o, r1), c => r2 => Old.Wasm.decode.whole(Old.Wasm.Code, Old.Wasm.decode.func(c), r2), y, r,
      +c => +r2 => +e2 => S.take(o, r1, c, r2, e2),
      +c => +r2 => +e2 => F.owhole.inv(Old.Wasm.Code, {Nat.is_le(F.len(r), F.len(r2)) == True{} : Bool}, Old.Wasm.decode.func(c), r2, y, r, e2, +ef => +er =>
        %er : {Nat.is_le(F.len(_), F.len(r2)) == True{} : Bool}
        F.le.refl(F.len(r2))), e), h)

def code.hd(f: Nat, bs: List<&2, Word(8n)>, oc: Old.Wasm.Code, r: List<&2, Word(8n)>,
  hf: {Nat.is_lt(F.len(bs), f) == True{} : Bool},
  h: {Old.Wasm.decode.code(bs) == Some{Old.Wasm.Decoded{oc, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Code>>}
) -> GotC(Dc.Wasm.decode.code(f, bs), oc, r):
  code(f, bs, oc, r, hf, h)

def code.hs(bs: List<&2, Word(8n)>, y: Old.Wasm.Code, r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.code(bs) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Code>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  code.sh(bs, y, r, h)

# the code section (spec 5.5.16)
def codes(c: Maybe<&2, List<&2, Word(8n)>>, +cs: List<&2, Old.Wasm.Code>,
  h: {Old.Wasm.decode.part(~Old.Wasm.Code, ~Old.Wasm.decode.code, c) == Some{cs} : Maybe<&2, List<&2, Old.Wasm.Code>>}
) -> P.MGotL(~Dc.Wasm.Code, ~Old.Wasm.Code, ~code.down, Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, c), cs):
  P.part(~Dc.Wasm.Code, ~Old.Wasm.Code, ~code.down, ~Old.Wasm.decode.code, ~Dc.Wasm.decode.code,
    ~code.hd, ~code.hs, c, cs, h)

# a body of old instructions uses no data index (spec 5.5.17)
def blk.inv(-G: Type, loop: Bool, mb: Maybe<&2, Old.Wasm.Blocktype>, mbody: Maybe<&2, List<&2, Old.Wasm.Instr>>, -o: Old.Wasm.Instr,
  h: {Down.block(loop, mb, mbody) == Some{o} : Maybe<&2, Old.Wasm.Instr>},
  k: @bb:List<&2, Old.Wasm.Instr> -> {mbody == Some{bb} : Maybe<&2, List<&2, Old.Wasm.Instr>>} -> G
) -> G:
  match mb mbody:
    case Some{t} Some{bb}:
      k(bb, {==})
    case Some{t} None{}:
      F.none.some(Old.Wasm.Instr, G, o, h)
    case None{} Some{bb}:
      F.none.some(Old.Wasm.Instr, G, o, h)
    case None{} None{}:
      F.none.some(Old.Wasm.Instr, G, o, h)

def or.ff(-a: Bool, -b: Bool, ha: {a == False{} : Bool}, hb: {b == False{} : Bool}) -> {Bool.or(a, b) == False{} : Bool}:
  %Equal.sym(Bool, a, False{}, ha) : {Bool.or(_, b) == False{} : Bool}
  hb

def no_data(xs: List<&2, Sx.Wasm.Instr>, +os: List<&2, Old.Wasm.Instr>,
  h: {Down.instrs(xs) == Some{os} : Maybe<&2, List<&2, Old.Wasm.Instr>>}
) -> {Dc.Wasm.instrs.has_data(xs) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Sx.Wasm.Instr.const{+v}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.const{v}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.const{v}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.unop{+t, +op}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.unop{t, op}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.unop{t, op}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.binop{+t, +op}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.binop{t, op}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.binop{t, op}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.eqz{+t}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.eqz{t}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.eqz{t}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.relop{+t, +op}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.relop{t, op}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.relop{t, op}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.cvtop{+to, +op, +from}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.cvtop{to, op, from}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.cvtop{to, op, from}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.vec{+op}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.vec{op}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.vec{op}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.ref_null{+ht}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.ref_null{ht}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.ref_null{ht}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.ref_is_null{}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.ref_is_null{}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.ref_is_null{}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.ref_as_non_null{}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.ref_as_non_null{}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.ref_as_non_null{}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.ref_func{+x}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.ref_func{x}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.ref_func{x}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.nop{}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.nop{}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.nop{}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.unreachable{}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.unreachable{}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.unreachable{}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.drop{}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.drop{}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.drop{}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.select{+t}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.select{t}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.select{t}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.local_get{+i}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.local_get{i}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.local_get{i}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.local_set{+i}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.local_set{i}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.local_set{i}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.local_tee{+i}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.local_tee{i}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.local_tee{i}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.global_get{+i}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.global_get{i}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.global_get{i}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.global_set{+i}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.global_set{i}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.global_set{i}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.table_get{+x}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.table_get{x}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.table_get{x}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.table_set{+x}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.table_set{x}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.table_set{x}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.table_size{+x}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.table_size{x}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.table_size{x}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.table_grow{+x}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.table_grow{x}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.table_grow{x}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.table_fill{+x}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.table_fill{x}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.table_fill{x}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.table_copy{+x, +y}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.table_copy{x, y}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.table_copy{x, y}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.table_init{+x, +e}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.table_init{x, e}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.table_init{x, e}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.elem_drop{+e}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.elem_drop{e}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.elem_drop{e}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.load{+t, +pack, +ma}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.load{t, pack, ma}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.load{t, pack, ma}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.store{+t, +bits, +ma}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.store{t, bits, ma}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.store{t, bits, ma}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.vload{+how, +ma}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.vload{how, ma}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.vload{how, ma}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.vload_lane{+bits, +ma, +lane}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.vload_lane{bits, ma, lane}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.vload_lane{bits, ma, lane}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.vstore{+ma}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.vstore{ma}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.vstore{ma}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.vstore_lane{+bits, +ma, +lane}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.vstore_lane{bits, ma, lane}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.vstore_lane{bits, ma, lane}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.memory_size{+x}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.memory_size{x}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.memory_size{x}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.memory_grow{+x}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.memory_grow{x}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.memory_grow{x}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.memory_fill{+x}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.memory_fill{x}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.memory_fill{x}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.memory_copy{+x, +y}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.memory_copy{x, y}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.memory_copy{x, y}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.memory_init{+x, +d}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.memory_init{x, d}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.memory_init{x, d}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        F.none.some(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.memory_init{x, d}, rest}) == False{} : Bool}, o, e1))
    case Con{Sx.Wasm.Instr.data_drop{+d}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.data_drop{d}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.data_drop{d}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        F.none.some(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.data_drop{d}, rest}) == False{} : Bool}, o, e1))
    case Con{Sx.Wasm.Instr.block{+bt, +body}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.block{bt, body}, rest}) == False{} : Bool}, Down.block(False{}, Down.blocktype(bt), Down.instrs(body)), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        blk.inv({Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.block{bt, body}, rest}) == False{} : Bool}, False{}, Down.blocktype(bt), Down.instrs(body), o, e1, +bb => +eb =>
          or.ff(Dc.Wasm.instrs.has_data(body), Dc.Wasm.instrs.has_data(rest), no_data(body, bb, eb), no_data(rest, os2, e2))))
    case Con{Sx.Wasm.Instr.loop{+bt, +body}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.loop{bt, body}, rest}) == False{} : Bool}, Down.block(True{}, Down.blocktype(bt), Down.instrs(body)), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        blk.inv({Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.loop{bt, body}, rest}) == False{} : Bool}, True{}, Down.blocktype(bt), Down.instrs(body), o, e1, +bb => +eb =>
          or.ff(Dc.Wasm.instrs.has_data(body), Dc.Wasm.instrs.has_data(rest), no_data(body, bb, eb), no_data(rest, os2, e2))))
    case Con{Sx.Wasm.Instr.if{+bt, +then, +else}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.if{bt, then, else}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.if{bt, then, else}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        F.none.some(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.if{bt, then, else}, rest}) == False{} : Bool}, o, e1))
    case Con{Sx.Wasm.Instr.try_table{+bt, +catches, +body}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.try_table{bt, catches, body}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.try_table{bt, catches, body}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        F.none.some(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.try_table{bt, catches, body}, rest}) == False{} : Bool}, o, e1))
    case Con{Sx.Wasm.Instr.br{+l}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.br{l}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.br{l}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.br_if{+l}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.br_if{l}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.br_if{l}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.br_table{+ls, +d}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.br_table{ls, d}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.br_table{ls, d}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.br_on_null{+l}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.br_on_null{l}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.br_on_null{l}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.br_on_non_null{+l}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.br_on_non_null{l}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.br_on_non_null{l}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.return{}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.return{}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.return{}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.call{+x}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.call{x}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.call{x}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.call_ref{+x}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.call_ref{x}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.call_ref{x}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.call_indirect{+table, +x}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.call_indirect{table, x}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.call_indirect{table, x}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.return_call{+x}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.return_call{x}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.return_call{x}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.return_call_ref{+x}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.return_call_ref{x}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.return_call_ref{x}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.return_call_indirect{+table, +x}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.return_call_indirect{table, x}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.return_call_indirect{table, x}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.throw{+tag}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.throw{tag}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.throw{tag}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))
    case Con{Sx.Wasm.Instr.throw_ref{}, +rest}:
      I.dcons.inv(Old.Wasm.Instr, {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.throw_ref{}, rest}) == False{} : Bool}, Down.instr(Sx.Wasm.Instr.throw_ref{}), Down.instrs(rest), os, h, +o => +os2 => +e1 => +e2 => +ens =>
        no_data(rest, os2, e2))

def EachF(fs: List<&2, Sx.Wasm.Func>) -> Maybe<&2, List<&2, Old.Wasm.Func>>:
  Down.each(~Sx.Wasm.Func, ~Old.Wasm.Func, ~Down.func, fs)

# the old functions use no data index
def funcs.no_data(fs: List<&2, Sx.Wasm.Func>, +ofs: List<&2, Old.Wasm.Func>, h: {EachF(fs) == Some{ofs} : Maybe<&2, List<&2, Old.Wasm.Func>>}) ->
  {Dc.Wasm.funcs.has_data(fs) == False{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{Sx.Wasm.Func{+x, +ls, +body}, +rest}:
      I.dcons.inv(Old.Wasm.Func, {Dc.Wasm.funcs.has_data(Con{Sx.Wasm.Func{x, ls, body}, rest}) == False{} : Bool},
        Down.func(Sx.Wasm.Func{x, ls, body}), EachF(rest), ofs, h, +o => +os2 => +e1 => +e2 => +ens =>
          F.mbind.inv(Nat, Old.Wasm.Func, {Dc.Wasm.funcs.has_data(Con{Sx.Wasm.Func{x, ls, body}, rest}) == False{} : Bool}, Down.results(ls),
            n => Maybe.map(&2, List<&2, Old.Wasm.Instr>, Old.Wasm.Func, b => Old.Wasm.Func{x, n, b}, Down.instrs(body)), o, e1, +n => +en => +e3 =>
              F.mmap.inv(List<&2, Old.Wasm.Instr>, Old.Wasm.Func, {Dc.Wasm.funcs.has_data(Con{Sx.Wasm.Func{x, ls, body}, rest}) == False{} : Bool},
                Down.instrs(body), b => Old.Wasm.Func{x, n, b}, o, e3, +b => +eb => +eo =>
                  or.ff(Dc.Wasm.instrs.has_data(body), Dc.Wasm.funcs.has_data(rest), no_data(body, b, eb), funcs.no_data(rest, os2, e2)))))

def EachC(cs: List<&2, Dc.Wasm.Code>) -> Maybe<&2, List<&2, Old.Wasm.Code>>:
  Down.each(~Dc.Wasm.Code, ~Old.Wasm.Code, ~code.down, cs)

def MGotF(m: Maybe<&2, List<&2, Sx.Wasm.Func>>, fs: List<&2, Old.Wasm.Func>) -> Type:
  F.MGot(List<&2, Sx.Wasm.Func>, List<&2, Old.Wasm.Func>, l => EachF(l), m, fs)

def ofcons.inv(-G: Type, +f: Old.Wasm.Func, m: Maybe<&2, List<&2, Old.Wasm.Func>>, +fs: List<&2, Old.Wasm.Func>,
  h: {Old.Wasm.funcs.cons(f, m) == Some{fs} : Maybe<&2, List<&2, Old.Wasm.Func>>},
  k: @fs2:List<&2, Old.Wasm.Func> -> {m == Some{fs2} : Maybe<&2, List<&2, Old.Wasm.Func>>} -> {Con{f, fs2} == fs : List<&2, Old.Wasm.Func>} -> G
) -> G:
  match m:
    case None{}:
      F.none.some(List<&2, Old.Wasm.Func>, G, fs, h)
    case Some{+fs2}:
      k(fs2, {==}, Equal.cong(Maybe<&2, List<&2, Old.Wasm.Func>>, List<&2, Old.Wasm.Func>, z => Maybe.default(&2, List<&2, Old.Wasm.Func>, z, Con{f, fs2}), Some{Con{f, fs2}}, Some{fs}, h))

def func.eq(+x: U32, -ls: List<&2, Sx.Wasm.Valtype>, -body: List<&2, Sx.Wasm.Instr>, -n: Nat, -b: List<&2, Old.Wasm.Instr>,
  hr: {Down.results(ls) == Some{n} : Maybe<&2, Nat>}, hi: {Down.instrs(body) == Some{b} : Maybe<&2, List<&2, Old.Wasm.Instr>>}
) -> {Down.func(Sx.Wasm.Func{x, ls, body}) == Some{Old.Wasm.Func{x, n, b}} : Maybe<&2, Old.Wasm.Func>}:
  %Equal.sym(Maybe<&2, Nat>, Down.results(ls), Some{n}, hr) :
    {Maybe.bind(&2, Nat, Old.Wasm.Func, _, n => Maybe.map(&2, List<&2, Old.Wasm.Instr>, Old.Wasm.Func, b => Old.Wasm.Func{x, n, b}, Down.instrs(body))) == Some{Old.Wasm.Func{x, n, b}} : Maybe<&2, Old.Wasm.Func>}
  %Equal.sym(Maybe<&2, List<&2, Old.Wasm.Instr>>, Down.instrs(body), Some{b}, hi) :
    {Maybe.map(&2, List<&2, Old.Wasm.Instr>, Old.Wasm.Func, b2 => Old.Wasm.Func{x, n, b2}, _) == Some{Old.Wasm.Func{x, n, b}} : Maybe<&2, Old.Wasm.Func>}
  {==}

# the functions of the function section's type indices and the codes
def funcs.of(idx: List<&2, U32>, csn: List<&2, Dc.Wasm.Code>, +cs: List<&2, Old.Wasm.Code>, +fs: List<&2, Old.Wasm.Func>,
  hc: {EachC(csn) == Some{cs} : Maybe<&2, List<&2, Old.Wasm.Code>>},
  h: {Old.Wasm.funcs.of(idx, cs) == Some{fs} : Maybe<&2, List<&2, Old.Wasm.Func>>}
) -> MGotF(Dc.Wasm.funcs.of(idx, csn), fs):
  match idx csn:
    case Nil{} Nil{}:
      +h2 = Equal.trans(Maybe<&2, List<&2, Old.Wasm.Func>>, Some{Nil{}}, Old.Wasm.funcs.of([], cs), Some{fs},
        Equal.cong(List<&2, Old.Wasm.Code>, Maybe<&2, List<&2, Old.Wasm.Func>>, l => Old.Wasm.funcs.of([], l), Nil{}, cs, F.od.inj.list(Old.Wasm.Code, cs, hc)), h)
      (Nil{}, ({==}, h2))
    case Nil{} Con{+c, +csn2}:
      I.dcons.inv(Old.Wasm.Code, MGotF(Dc.Wasm.funcs.of([], Con{c, csn2}), fs), code.down(c), EachC(csn2), cs, hc, +oc => +cs2 => +e1 => +e2 => +ecs =>
        F.none.some(List<&2, Old.Wasm.Func>, MGotF(Dc.Wasm.funcs.of([], Con{c, csn2}), fs), fs,
          Equal.trans(Maybe<&2, List<&2, Old.Wasm.Func>>, None{}, Old.Wasm.funcs.of([], cs), Some{fs},
            Equal.cong(List<&2, Old.Wasm.Code>, Maybe<&2, List<&2, Old.Wasm.Func>>, l => Old.Wasm.funcs.of([], l), Con{oc, cs2}, cs, ecs), h)))
    case Con{+i, +idx2} Nil{}:
      F.none.some(List<&2, Old.Wasm.Func>, MGotF(Dc.Wasm.funcs.of(Con{i, idx2}, []), fs), fs,
        Equal.trans(Maybe<&2, List<&2, Old.Wasm.Func>>, None{}, Old.Wasm.funcs.of(Con{i, idx2}, cs), Some{fs},
          Equal.cong(List<&2, Old.Wasm.Code>, Maybe<&2, List<&2, Old.Wasm.Func>>, l => Old.Wasm.funcs.of(Con{i, idx2}, l), Nil{}, cs, F.od.inj.list(Old.Wasm.Code, cs, hc)), h))
    case Con{+i, +idx2} Con{Dc.Wasm.Code{+ls, +b}, +csn2}:
      I.dcons.inv(Old.Wasm.Code, MGotF(Dc.Wasm.funcs.of(Con{i, idx2}, Con{Dc.Wasm.Code{ls, b}, csn2}), fs), code.down(Dc.Wasm.Code{ls, b}), EachC(csn2), cs, hc,
        +oc => +cs2 => +e1 => +e2 => +ecs =>
          F.mbind.inv(Nat, Old.Wasm.Code, MGotF(Dc.Wasm.funcs.of(Con{i, idx2}, Con{Dc.Wasm.Code{ls, b}, csn2}), fs), Down.results(ls),
            n => Maybe.map(&2, List<&2, Old.Wasm.Instr>, Old.Wasm.Code, b2 => Old.Wasm.Code{n, b2}, Down.instrs(b)), oc, e1, +n => +er => +e3 =>
              F.mmap.inv(List<&2, Old.Wasm.Instr>, Old.Wasm.Code, MGotF(Dc.Wasm.funcs.of(Con{i, idx2}, Con{Dc.Wasm.Code{ls, b}, csn2}), fs),
                Down.instrs(b), b2 => Old.Wasm.Code{n, b2}, oc, e3, +b2 => +ei => +eoc =>
                  +h2 = Equal.trans(Maybe<&2, List<&2, Old.Wasm.Func>>, Old.Wasm.funcs.of(Con{i, idx2}, Con{Old.Wasm.Code{n, b2}, cs2}), Old.Wasm.funcs.of(Con{i, idx2}, cs), Some{fs},
                    Equal.cong(List<&2, Old.Wasm.Code>, Maybe<&2, List<&2, Old.Wasm.Func>>, l => Old.Wasm.funcs.of(Con{i, idx2}, l), Con{Old.Wasm.Code{n, b2}, cs2}, cs,
                      Equal.trans(List<&2, Old.Wasm.Code>, Con{Old.Wasm.Code{n, b2}, cs2}, Con{oc, cs2}, cs,
                        Equal.cong(Old.Wasm.Code, List<&2, Old.Wasm.Code>, z => Con{z, cs2}, Old.Wasm.Code{n, b2}, oc, eoc), ecs)), h)
                  ofcons.inv(MGotF(Dc.Wasm.funcs.of(Con{i, idx2}, Con{Dc.Wasm.Code{ls, b}, csn2}), fs), Old.Wasm.Func{i, n, b2}, Old.Wasm.funcs.of(idx2, cs2), fs, h2,
                    +fs2 => +eh => +efs =>
                      F.mgot.use(List<&2, Sx.Wasm.Func>, List<&2, Old.Wasm.Func>, MGotF(Dc.Wasm.funcs.of(Con{i, idx2}, Con{Dc.Wasm.Code{ls, b}, csn2}), fs),
                        l => EachF(l), Dc.Wasm.funcs.of(idx2, csn2), fs2, funcs.of(idx2, csn2, cs2, fs2, e2, eh), +fsn2 => +g1 => +g2 =>
                          %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Func>>, Dc.Wasm.funcs.of(idx2, csn2), Some{fsn2}, g1) :
                            MGotF(Dc.Wasm.funcs.cons(Sx.Wasm.Func{i, ls, b}, _), fs)
                          (Con{Sx.Wasm.Func{i, ls, b}, fsn2}, ({==},
                            Equal.trans(Maybe<&2, List<&2, Old.Wasm.Func>>, EachF(Con{Sx.Wasm.Func{i, ls, b}, fsn2}), Some{Con{Old.Wasm.Func{i, n, b2}, fs2}}, Some{fs},
                              I.dcons.eq(Old.Wasm.Func, Down.func(Sx.Wasm.Func{i, ls, b}), EachF(fsn2), Old.Wasm.Func{i, n, b2}, fs2, func.eq(i, ls, b, n, b2, er, ei), g2),
                              Equal.cong(List<&2, Old.Wasm.Func>, Maybe<&2, List<&2, Old.Wasm.Func>>, z => Some{z}, Con{Old.Wasm.Func{i, n, b2}, fs2}, fs, efs)))))))))

# Data
# ----

def seg.flat(m: Maybe<&2, Maybe<&2, Old.Wasm.Segment>>) -> Maybe<&2, Old.Wasm.Segment>:
  match m:
    case Some{Some{s}}:
      Some{s}
    case _:
      None{}

# the old data segment of a data segment: active in memory 0, at the
# offset of i32.const n
def seg.down(d: Sx.Wasm.Data) -> Maybe<&2, Old.Wasm.Segment>:
  seg.flat(Down.data([d]))

def GotS(m: Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Data>>, s: Old.Wasm.Segment, r: List<&2, Word(8n)>) -> Type:
  F.Got(Sx.Wasm.Data, Old.Wasm.Segment, seg.down, m, s, r)

def segdown.eq(+x: U32, +w: Word(32n), -k: U32, +b: List<&2, Word(8n)>, -seg: Old.Wasm.Segment,
  hx: {U32.is_zero(x) == True{} : Bool}, g2: {U32{w} == k : U32}, es: {Old.Wasm.Segment{k, b} == seg : Old.Wasm.Segment}
) -> {seg.down(Sx.Wasm.Data{b, Sx.Wasm.Mode.active{x, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{U32{w}}}]}}) == Some{seg} : Maybe<&2, Old.Wasm.Segment>}:
  %Equal.sym(Bool, U32.is_zero(x), True{}, hx) :
    {seg.flat(Down.keep(Maybe<&2, Old.Wasm.Segment>, _, Some{Old.Wasm.Segment{U32{w}, b}})) == Some{seg} : Maybe<&2, Old.Wasm.Segment>}
  Equal.cong(Old.Wasm.Segment, Maybe<&2, Old.Wasm.Segment>, z => Some{z}, Old.Wasm.Segment{U32{w}, b}, seg,
    Equal.trans(Old.Wasm.Segment, Old.Wasm.Segment{U32{w}, b}, Old.Wasm.Segment{k, b}, seg,
      Equal.cong(U32, Old.Wasm.Segment, v => Old.Wasm.Segment{v, b}, U32{w}, k, g2), es))

# an active data segment's offset, i32.const n end, then its bytes, which the
# decoder reads as an expression, with the fuel f of more than its bytes
def act(+x: U32, +f: Nat, +bs: List<&2, Word(8n)>, +seg: Old.Wasm.Segment, +r: List<&2, Word(8n)>,
  +hx: {U32.is_zero(x) == True{} : Bool}, +hf: {Nat.is_lt(F.len(bs), f) == True{} : Bool},
  h: {Old.Wasm.decode.data.active(bs) == Some{Old.Wasm.Decoded{seg, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Segment>>}
) -> GotS(Dc.Wasm.decode.data.active(x, f, bs), seg, r):
  F.obind.inv(U32, Old.Wasm.Segment, GotS(Dc.Wasm.decode.data.active(x, f, bs), seg, r), Old.Wasm.decode.byte(65, bs),
    c => r => Old.Wasm.decode.bind(U32, Old.Wasm.Segment, Old.Wasm.decode.sleb(32n, r), k => r2 =>
      Old.Wasm.decode.bind(U32, Old.Wasm.Segment, Old.Wasm.decode.byte(11, r2), e => r3 =>
        Old.Wasm.decode.bind(List<&2, Word(8n)>, Old.Wasm.Segment, Old.Wasm.decode.bytes(r3), b => r4 =>
          Some{Old.Wasm.Decoded{Old.Wasm.Segment{k, b}, r4}}))), Old.Wasm.Decoded{seg, r}, h, +c1 => +r1 => +e1 => +e2 =>
      F.obyte.inv(GotS(Dc.Wasm.decode.data.active(x, f, bs), seg, r), 65, bs, c1, r1, e1, +rest => +eb => +er =>
        +hf2 = Equal.trans(Bool, Nat.is_lt(F.len(Con{Sd.Byte.from_u32(65), rest}), f), Nat.is_lt(F.len(bs), f), True{},
          Equal.cong(List<&2, Word(8n)>, Bool, l => Nat.is_lt(F.len(l), f), Con{Sd.Byte.from_u32(65), rest}, bs, eb), hf)
        +g = Nat.sub(f, 2n)
        %eb : GotS(Dc.Wasm.decode.data.active(x, f, _), seg, r)
        %Equal.sym(Nat, f, 2n+g, F.split2(f, F.len(rest), hf2)) : GotS(Dc.Wasm.decode.data.active(x, _, Con{Sd.Byte.from_u32(65), rest}), seg, r)
        %Equal.sym(List<&2, Word(8n)>, rest, r1, er) : GotS(Dc.Wasm.decode.data.active(x, 2n+g, Con{Sd.Byte.from_u32(65), _}), seg, r)
        F.obind.inv(U32, Old.Wasm.Segment, GotS(Dc.Wasm.decode.data.active(x, 2n+g, Con{Sd.Byte.from_u32(65), r1}), seg, r), Old.Wasm.decode.sleb(32n, r1),
          k => r2 => Old.Wasm.decode.bind(U32, Old.Wasm.Segment, Old.Wasm.decode.byte(11, r2), e => r3 =>
            Old.Wasm.decode.bind(List<&2, Word(8n)>, Old.Wasm.Segment, Old.Wasm.decode.bytes(r3), b => r4 =>
              Some{Old.Wasm.Decoded{Old.Wasm.Segment{k, b}, r4}})), Old.Wasm.Decoded{seg, r}, e2, +k => +r2 => +e3 => +e4 =>
            I.sv.inv(GotS(Dc.Wasm.decode.data.active(x, 2n+g, Con{Sd.Byte.from_u32(65), r1}), seg, r), Dc.Wasm.decode.sleb(32n, r1), k, r2,
              Equal.trans(Maybe<&2, Old.Wasm.Decoded<U32>>, L.sv(32n, Dc.Wasm.decode.sleb(32n, r1)), Old.Wasm.decode.sleb(32n, r1), Some{Old.Wasm.Decoded{k, r2}},
                Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, Old.Wasm.decode.sleb(32n, r1), L.sv(32n, Dc.Wasm.decode.sleb(32n, r1)), L.sleb.go(4n, r1)), e3),
              +w => +g1 => +g2 =>
                %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>, Dc.Wasm.decode.sleb(32n, r1), Some{Dc.Wasm.Decoded{w, r2}}, g1) :
                  GotS(Dc.Wasm.decode.bind(List<&2, Sx.Wasm.Instr>, Sx.Wasm.Data,
                    Dc.Wasm.decode.instrs.then(Dc.Wasm.decode.bind(Word(32n), Dc.Wasm.Token, _, w => r => Dc.Wasm.decode.as(Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{U32{w}}}, r)),
                      Nil{}, Nil{}, r => ys => st2 => Dc.Wasm.decode.instrs.go(1n+g, r, ys, st2)),
                    e => r => Dc.Wasm.decode.map(List<&2, Word(8n)>, Sx.Wasm.Data, b => Sx.Wasm.Data{b, Sx.Wasm.Mode.active{x, e}}, Dc.Wasm.decode.bytes(r))), seg, r)
                F.obind.inv(U32, Old.Wasm.Segment,
                  GotS(Dc.Wasm.decode.bind(List<&2, Sx.Wasm.Instr>, Sx.Wasm.Data,
                    Dc.Wasm.decode.instrs.go(1n+g, r2, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{U32{w}}}], []),
                    e => r => Dc.Wasm.decode.map(List<&2, Word(8n)>, Sx.Wasm.Data, b => Sx.Wasm.Data{b, Sx.Wasm.Mode.active{x, e}}, Dc.Wasm.decode.bytes(r))), seg, r),
                  Old.Wasm.decode.byte(11, r2), e => r3 => Old.Wasm.decode.bind(List<&2, Word(8n)>, Old.Wasm.Segment, Old.Wasm.decode.bytes(r3), b => r4 =>
                    Some{Old.Wasm.Decoded{Old.Wasm.Segment{k, b}, r4}}), Old.Wasm.Decoded{seg, r}, e4, +c2 => +r3 => +e5 => +e6 =>
                  F.obyte.inv(GotS(Dc.Wasm.decode.bind(List<&2, Sx.Wasm.Instr>, Sx.Wasm.Data,
                      Dc.Wasm.decode.instrs.go(1n+g, r2, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{U32{w}}}], []),
                      e => r => Dc.Wasm.decode.map(List<&2, Word(8n)>, Sx.Wasm.Data, b => Sx.Wasm.Data{b, Sx.Wasm.Mode.active{x, e}}, Dc.Wasm.decode.bytes(r))), seg, r),
                    11, r2, c2, r3, e5, +rest3 => +eb2 => +er3 =>
                      %eb2 : GotS(Dc.Wasm.decode.bind(List<&2, Sx.Wasm.Instr>, Sx.Wasm.Data,
                        Dc.Wasm.decode.instrs.go(1n+g, _, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{U32{w}}}], []),
                        e => r => Dc.Wasm.decode.map(List<&2, Word(8n)>, Sx.Wasm.Data, b => Sx.Wasm.Data{b, Sx.Wasm.Mode.active{x, e}}, Dc.Wasm.decode.bytes(r))), seg, r)
                      %Equal.sym(List<&2, Word(8n)>, rest3, r3, er3) :
                        GotS(Dc.Wasm.decode.map(List<&2, Word(8n)>, Sx.Wasm.Data, b => Sx.Wasm.Data{b, Sx.Wasm.Mode.active{x, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{U32{w}}}]}},
                          Dc.Wasm.decode.bytes(_)), seg, r)
                      F.obind.inv(List<&2, Word(8n)>, Old.Wasm.Segment,
                        GotS(Dc.Wasm.decode.map(List<&2, Word(8n)>, Sx.Wasm.Data, b => Sx.Wasm.Data{b, Sx.Wasm.Mode.active{x, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{U32{w}}}]}},
                          Dc.Wasm.decode.bytes(r3)), seg, r),
                        Old.Wasm.decode.bytes(r3), b => r4 => Some{Old.Wasm.Decoded{Old.Wasm.Segment{k, b}, r4}}, Old.Wasm.Decoded{seg, r}, e6, +b => +r4 => +e7 => +e8 =>
                          %P.bytes(r3) : GotS(Dc.Wasm.decode.map(List<&2, Word(8n)>, Sx.Wasm.Data, b => Sx.Wasm.Data{b, Sx.Wasm.Mode.active{x, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{U32{w}}}]}}, _), seg, r)
                          %Equal.sym(Maybe<&2, Old.Wasm.Decoded<List<&2, Word(8n)>>>, Old.Wasm.decode.bytes(r3), Some{Old.Wasm.Decoded{b, r4}}, e7) :
                            GotS(Dc.Wasm.decode.map(List<&2, Word(8n)>, Sx.Wasm.Data, b => Sx.Wasm.Data{b, Sx.Wasm.Mode.active{x, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{U32{w}}}]}},
                              F.conv(List<&2, Word(8n)>, _)), seg, r)
                          F.od.inj(Old.Wasm.Segment, GotS(Some{Dc.Wasm.Decoded{Sx.Wasm.Data{b, Sx.Wasm.Mode.active{x, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{U32{w}}}]}}, r4}}, seg, r),
                            Old.Wasm.Segment{k, b}, r4, seg, r, e8, +es => +er4 =>
                              (Sx.Wasm.Data{b, Sx.Wasm.Mode.active{x, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{U32{w}}}]}},
                                (Equal.cong(List<&2, Word(8n)>, Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Data>>,
                                  l => Some{Dc.Wasm.Decoded{Sx.Wasm.Data{b, Sx.Wasm.Mode.active{x, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{U32{w}}}]}}, l}}, r4, r, er4),
                                 segdown.eq(x, w, k, b, seg, hx, g2, es)))))))))))

def GotD(f: Nat, m: Maybe<&2, Dc.Wasm.Decoded<Nat>>, s: Old.Wasm.Segment, r: List<&2, Word(8n)>) -> Type:
  GotS(Dc.Wasm.decode.bind(Nat, Sx.Wasm.Data, m, flags => r => Dc.Wasm.decode.data.of(flags, f, r)), s, r)

# the memory of a data segment, by its flags: 0, or 2 and the memory 0
def data.flag(z: Bool, t: Bool, +flag: U32, +f: Nat, +r1: List<&2, Word(8n)>, +seg: Old.Wasm.Segment, +r: List<&2, Word(8n)>,
  +ez: {U32.is_zero(flag) == z : Bool}, +et: {U32.is_eq(flag, 2) == t : Bool}, +hf1: {Nat.is_lt(F.len(r1), f) == True{} : Bool},
  h: {Old.Wasm.decode.bind(U32, Old.Wasm.Segment, Old.Wasm.decode.data.memory(z, t, r1), x => r2 => Old.Wasm.decode.data.active(r2)) ==
    Some{Old.Wasm.Decoded{seg, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Segment>>}
) -> GotD(f, Dc.Wasm.decode.below.if(U32.is_lt(flag, 3), flag, r1), seg, r):
  match z t:
    case True{} _:
      %Equal.sym(U32, flag, 0, F.u32.eq(flag, 0, ez)) : GotD(f, Dc.Wasm.decode.below.if(U32.is_lt(_, 3), _, r1), seg, r)
      act(0, f, r1, seg, r, {==}, hf1, h)
    case False{} True{}:
      %Equal.sym(U32, flag, 2, F.u32.eq(flag, 2, et)) : GotD(f, Dc.Wasm.decode.below.if(U32.is_lt(_, 3), _, r1), seg, r)
      F.obind.inv(U32, Old.Wasm.Segment, GotD(f, Dc.Wasm.decode.below.if(U32.is_lt(2, 3), 2, r1), seg, r), Old.Wasm.decode.memidx(r1),
        x => r2 => Old.Wasm.decode.data.active(r2), Old.Wasm.Decoded{seg, r}, h, +y0 => +r2 => +e3 => +e4 =>
          F.obind.inv(U32, U32, GotD(f, Dc.Wasm.decode.below.if(U32.is_lt(2, 3), 2, r1), seg, r), Old.Wasm.decode.u32(r1),
            +x => r => Old.Wasm.decode.keep(U32, U32.is_zero(x), x, r), Old.Wasm.Decoded{y0, r2}, e3, +y => +r3 => +e5 => +e6 =>
              F.okeep.inv(U32, GotD(f, Dc.Wasm.decode.below.if(U32.is_lt(2, 3), 2, r1), seg, r), U32.is_zero(y), y, r3, y0, r2, e6, +ezy => +ey => +er3 =>
                %L.u32(r1) : GotS(Dc.Wasm.decode.bind(U32, Sx.Wasm.Data, _, x => r => Dc.Wasm.decode.data.active(x, f, r)), seg, r)
                %Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, Old.Wasm.decode.u32(r1), Some{Old.Wasm.Decoded{y, r3}}, e5) :
                  GotS(Dc.Wasm.decode.bind(U32, Sx.Wasm.Data, F.conv(U32, _), x => r => Dc.Wasm.decode.data.active(x, f, r)), seg, r)
                %Equal.sym(List<&2, Word(8n)>, r3, r2, er3) : GotS(Dc.Wasm.decode.data.active(y, f, _), seg, r)
                act(y, f, r2, seg, r, ezy, F.le.lt(F.len(r2), F.len(r1), f, S.memidx(r1, y0, r2, e3), hf1), e4))))
    case False{} False{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Segment>, GotD(f, Dc.Wasm.decode.below.if(U32.is_lt(flag, 3), flag, r1), seg, r), Old.Wasm.Decoded{seg, r}, h)

# a data segment (spec 5.5.14), active in memory 0
def data(+f: Nat, +bs: List<&2, Word(8n)>, +seg: Old.Wasm.Segment, +r: List<&2, Word(8n)>,
  hf: {Nat.is_lt(F.len(bs), f) == True{} : Bool},
  h: {Old.Wasm.decode.data(bs) == Some{Old.Wasm.Decoded{seg, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Segment>>}
) -> GotS(Dc.Wasm.decode.data(f, bs), seg, r):
  F.obind.inv(U32, Old.Wasm.Segment, GotS(Dc.Wasm.decode.data(f, bs), seg, r), Old.Wasm.decode.u32(bs),
    +flag => r => Old.Wasm.decode.bind(U32, Old.Wasm.Segment, Old.Wasm.decode.data.memory(U32.is_zero(flag), U32.is_eq(flag, 2), r), x => r2 => Old.Wasm.decode.data.active(r2)),
    Old.Wasm.Decoded{seg, r}, h, +flag => +r1 => +e1 => +e2 =>
      %L.u32(bs) : GotD(f, Dc.Wasm.decode.bind(U32, Nat, _, +k => r => Dc.Wasm.decode.below.if(U32.is_lt(k, 3), k, r)), seg, r)
      %Equal.sym(Maybe<&2, Old.Wasm.Decoded<U32>>, Old.Wasm.decode.u32(bs), Some{Old.Wasm.Decoded{flag, r1}}, e1) :
        GotD(f, Dc.Wasm.decode.bind(U32, Nat, F.conv(U32, _), +k => r => Dc.Wasm.decode.below.if(U32.is_lt(k, 3), k, r)), seg, r)
      data.flag(U32.is_zero(flag), U32.is_eq(flag, 2), flag, f, r1, seg, r, {==}, {==},
        F.le.lt(F.len(r1), F.len(bs), f, S.u32(bs, flag, r1, e1), hf), e2))

def dm.sh(z: Bool, t: Bool, +r1: List<&2, Word(8n)>, +y: U32, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.data.memory(z, t, r1) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
) -> {Nat.is_le(F.len(r), F.len(r1)) == True{} : Bool}:
  match z t:
    case True{} _:
      S.done(U32, 0, r1, y, r, h)
    case False{} True{}:
      S.memidx(r1, y, r, h)
    case False{} False{}:
      F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r), F.len(r1)) == True{} : Bool}, Old.Wasm.Decoded{y, r}, h)

def act.sh(+bs: List<&2, Word(8n)>, +y: Old.Wasm.Segment, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.data.active(bs) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Segment>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  F.sh.bind(U32, Old.Wasm.Segment, bs, Old.Wasm.decode.byte(65, bs),
    c => r => Old.Wasm.decode.bind(U32, Old.Wasm.Segment, Old.Wasm.decode.sleb(32n, r), k => r2 =>
      Old.Wasm.decode.bind(U32, Old.Wasm.Segment, Old.Wasm.decode.byte(11, r2), e => r3 =>
        Old.Wasm.decode.bind(List<&2, Word(8n)>, Old.Wasm.Segment, Old.Wasm.decode.bytes(r3), b => r4 =>
          Some{Old.Wasm.Decoded{Old.Wasm.Segment{k, b}, r4}}))), y, r,
    +o => +r1 => +e => S.byte(65, bs, o, r1, e),
    +o => +r1 => +e => F.sh.bind(U32, Old.Wasm.Segment, r1, Old.Wasm.decode.sleb(32n, r1),
      k => r2 => Old.Wasm.decode.bind(U32, Old.Wasm.Segment, Old.Wasm.decode.byte(11, r2), e => r3 =>
        Old.Wasm.decode.bind(List<&2, Word(8n)>, Old.Wasm.Segment, Old.Wasm.decode.bytes(r3), b => r4 =>
          Some{Old.Wasm.Decoded{Old.Wasm.Segment{k, b}, r4}})), y, r,
      +k => +r2 => +e2 => S.sleb(32n, r1, k, r2, e2),
      +k => +r2 => +e2 => F.sh.bind(U32, Old.Wasm.Segment, r2, Old.Wasm.decode.byte(11, r2), e => r3 =>
        Old.Wasm.decode.bind(List<&2, Word(8n)>, Old.Wasm.Segment, Old.Wasm.decode.bytes(r3), b => r4 =>
          Some{Old.Wasm.Decoded{Old.Wasm.Segment{k, b}, r4}}), y, r,
        +c2 => +r3 => +e3 => S.byte(11, r2, c2, r3, e3),
        +c2 => +r3 => +e3 => F.sh.bind(List<&2, Word(8n)>, Old.Wasm.Segment, r3, Old.Wasm.decode.bytes(r3), b => r4 =>
          Some{Old.Wasm.Decoded{Old.Wasm.Segment{k, b}, r4}}, y, r,
          +b => +r4 => +e4 => S.bytes(r3, b, r4, e4), +b => +r4 => +e4 => S.done(Old.Wasm.Segment, Old.Wasm.Segment{k, b}, r4, y, r, e4), e3), e2), e), h)

def data.sh(+bs: List<&2, Word(8n)>, +y: Old.Wasm.Segment, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.data(bs) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Segment>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  F.sh.bind(U32, Old.Wasm.Segment, bs, Old.Wasm.decode.u32(bs),
    +flag => r => Old.Wasm.decode.bind(U32, Old.Wasm.Segment, Old.Wasm.decode.data.memory(U32.is_zero(flag), U32.is_eq(flag, 2), r), x => r2 => Old.Wasm.decode.data.active(r2)), y, r,
    +o => +r1 => +e => S.u32(bs, o, r1, e),
    +o => +r1 => +e => F.sh.bind(U32, Old.Wasm.Segment, r1, Old.Wasm.decode.data.memory(U32.is_zero(o), U32.is_eq(o, 2), r1), x => r2 => Old.Wasm.decode.data.active(r2), y, r,
      +x => +r2 => +e2 => dm.sh(U32.is_zero(o), U32.is_eq(o, 2), r1, x, r2, e2), +x => +r2 => +e2 => act.sh(r2, y, r, e2), e), h)

def data.hd(f: Nat, bs: List<&2, Word(8n)>, seg: Old.Wasm.Segment, r: List<&2, Word(8n)>,
  hf: {Nat.is_lt(F.len(bs), f) == True{} : Bool},
  h: {Old.Wasm.decode.data(bs) == Some{Old.Wasm.Decoded{seg, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Segment>>}
) -> GotS(Dc.Wasm.decode.data(f, bs), seg, r):
  data(f, bs, seg, r, hf, h)

def data.hs(bs: List<&2, Word(8n)>, y: Old.Wasm.Segment, r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.data(bs) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Segment>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  data.sh(bs, y, r, h)

# the data section (spec 5.5.18)
def datas(c: Maybe<&2, List<&2, Word(8n)>>, +ss: List<&2, Old.Wasm.Segment>,
  h: {Old.Wasm.decode.part(~Old.Wasm.Segment, ~Old.Wasm.decode.data, c) == Some{ss} : Maybe<&2, List<&2, Old.Wasm.Segment>>}
) -> P.MGotL(~Sx.Wasm.Data, ~Old.Wasm.Segment, ~seg.down, Dc.Wasm.decode.part(~Sx.Wasm.Data, ~Dc.Wasm.decode.data, c), ss):
  P.part(~Sx.Wasm.Data, ~Old.Wasm.Segment, ~seg.down, ~Old.Wasm.decode.data, ~Dc.Wasm.decode.data,
    ~data.hd, ~data.hs, c, ss, h)

# Facts for the runtime
# ---------------------

def I32() -> Sx.Wasm.Valtype:
  Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}

# the types that Down counts are n i32: a function's locals, and the
# parameters and results of its type
def results.rep(ls: List<&2, Sx.Wasm.Valtype>, +n: Nat, h: {Down.results(ls) == Some{n} : Maybe<&2, Nat>}) ->
  {ls == List.replicate(Sx.Wasm.Valtype, n, I32()) : List<&2, Sx.Wasm.Valtype>}:
  match ls:
    case Nil{}:
      %Equal.cong(Maybe<&2, Nat>, Nat, z => Maybe.default(&2, Nat, z, 0n), Some{0n}, Some{n}, h) :
        {[] == List.replicate(Sx.Wasm.Valtype, _, I32()) : List<&2, Sx.Wasm.Valtype>}
      {==}
    case Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, +rest}:
      F.mmap.inv(Nat, Nat, {Con{I32(), rest} == List.replicate(Sx.Wasm.Valtype, n, I32()) : List<&2, Sx.Wasm.Valtype>},
        Down.results(rest), k => 1n+k, n, h, +m => +e => +en =>
          %en : {Con{I32(), rest} == List.replicate(Sx.Wasm.Valtype, _, I32()) : List<&2, Sx.Wasm.Valtype>}
          Equal.cong(List<&2, Sx.Wasm.Valtype>, List<&2, Sx.Wasm.Valtype>, l => Con{I32(), l}, rest, List.replicate(Sx.Wasm.Valtype, m, I32()), results.rep(rest, m, e)))
    case Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}, rest}:
      F.none.some(Nat, {Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}, rest} == List.replicate(Sx.Wasm.Valtype, n, I32()) : List<&2, Sx.Wasm.Valtype>}, n, h)
    case Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f32{}}, rest}:
      F.none.some(Nat, {Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f32{}}, rest} == List.replicate(Sx.Wasm.Valtype, n, I32()) : List<&2, Sx.Wasm.Valtype>}, n, h)
    case Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f64{}}, rest}:
      F.none.some(Nat, {Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f64{}}, rest} == List.replicate(Sx.Wasm.Valtype, n, I32()) : List<&2, Sx.Wasm.Valtype>}, n, h)
    case Con{Sx.Wasm.Valtype.v128{}, rest}:
      F.none.some(Nat, {Con{Sx.Wasm.Valtype.v128{}, rest} == List.replicate(Sx.Wasm.Valtype, n, I32()) : List<&2, Sx.Wasm.Valtype>}, n, h)
    case Con{Sx.Wasm.Valtype.ref{nl, ht}, rest}:
      F.none.some(Nat, {Con{Sx.Wasm.Valtype.ref{nl, ht}, rest} == List.replicate(Sx.Wasm.Valtype, n, I32()) : List<&2, Sx.Wasm.Valtype>}, n, h)
