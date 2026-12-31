import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./writes.bend as Wr
import ./board_text.bend as Bt
import ./lets.bend as L
import ./marks.bend as M
import ./rooms.bend as Ro
import ./cells.bend as C
import ./areas.bend as A

import ./areas_eval.bend as V

# The run of a code on areas is what Go computes
# ==============================================

def Xs() -> Data:
  List<&2, U32>

type State is Data:
  State{us: V.Facts(), ps: V.Cells()}

def State.us(s: State) -> V.Facts():
  match s:
    case State{us, _}:
      us

def State.ps(s: State) -> V.Cells():
  match s:
    case State{_, ps}:
      ps

# the place where the slice starts stays where it is
def May(+i: U32) -> Bool:
  L.Ok(i) && Bool.not(U32.is_eq(i, G.Base()))

def Upd.at(p: V.Spot, +ps: V.Cells(), +v: A.Val) -> V.Cells():
  match p:
    case V.Spot{+r, +q}:
      V.Upd(ps, r, q, v)

def Go(c: Sh.Code, +us: V.Facts(), +fs: V.Facts(), +ps: V.Cells(), +rs: A.Areas()) -> Maybe<&2, State>:
  match c:
    case Sh.Code.end{}:
      Some{State{us, ps}}
    case Sh.Code.set{+i, +e, +d}:
      Bool.pick(Maybe<&2, State>, May(i), Maybe.bind(&2, A.Val, State, V.Sx(e, us, fs, ps, rs), v => Go(d, Con{V.Fact{i, v}, us}, fs, ps, rs)), None{})
    case Sh.Code.put{+u, +a, +e, +d}:
      Maybe.bind(&2, A.Val, State, V.Sx(a, us, fs, ps, rs), +w => Maybe.bind(&2, V.Spot, State, V.Place(w, u, rs), +p => Maybe.bind(&2, A.Val, State, V.Got(ps, p), _ => Maybe.bind(&2, A.Val, State, V.Sx(e, us, fs, ps, rs), v => Go(d, us, fs, Upd.at(p, ps, v), rs)))))
    case Sh.Code.if{+t, +a, +b, +d}:
      Maybe.bind(&2, A.Val, State, V.Sx(t, us, fs, ps, rs), +v => Maybe.bind(&2, State, State, Bool.pick(Maybe<&2, State>, U32.is_ne(A.Real(v, rs), 0), Go(a, us, fs, ps, rs), Go(b, us, fs, ps, rs)), +z => Go(d, State.us(z), fs, State.ps(z), rs)))
    case Sh.Code.switch{_, _, _}:
      None{}
    case Sh.Code.case{_, _}:
      None{}

# What is known
# -------------

def Sure(+us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32) -> Data:
  K.P2(L.Has.all(V.Un(fs, rs), vs), K.P2(L.Yes(L.Sets.ok(V.Un(us, rs))), K.P2({L.Look(V.Un(us, rs), vs, G.Base()) == Some{s} : Maybe<&2, U32>}, V.All(ps, rs, s, bs))))

# the word j of the buffer b is none of ps
def Miss(ps: V.Cells(), +rs: A.Areas(), +s: U32, +b: U32, +j: U32) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{V.Cell{+r, +q, _}, rest}:
      K.P2({Wr.Apart(A.Buf(rs, r), A.Addr(rs, s, r, q), b, j) == True{} : Bool}, Miss(rest, rs, s, b, j))

# the run m ends as the lists us and ps say
def Ends(+m: Maybe<&2, Me.St>, z: State, +vs: Xs(), +fs: V.Facts(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32) -> Data:
  match z:
    case State{+us, +ps}:
      Sigma<&2, &2, Mm.Buffers, cs => K.P2({m == Some{Me.St{L.Puts(V.Un(us, rs), vs), cs}} : Maybe<&2, Me.St>}, K.P2(Sure(us, vs, fs, ps, cs, rs, s), K.P2(Miss(ps, rs, s, b, j), C.Kept(bs, cs, b, j))))>

# Two known words are not at one place
# ------------------------------------

def apart.nth(rs: A.Areas(), +x: A.Area, k: Nat, a: A.Areas.apart(x, rs), h: {Nat.is_lt(k, List.length(&2, A.Area, rs)) == True{} : Bool}) -> {A.Area.apart(x, A.Nth(rs, k)) == True{} : Bool}:
  match rs k a:
    case Nil{} +k _:
      K.lt.zero(({A.Area.apart(x, A.Nth(Nil{}, k)) == True{} : Bool}), k, h)
    case Con{+y, +rest} 0n Tuple{b, _}:
      b
    case Con{+y, +rest} 1n+(+p) Tuple{_, more}:
      apart.nth(rest, x, p, more, h)

def both.flip(a: Bool, b: Bool) -> {C.Both(a, b) == C.Both(b, a) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def or.flip(a: Bool, b: Bool) -> {(a || b) == (b || a) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def apart.flip(x: A.Area, y: A.Area, h: {A.Area.apart(x, y) == True{} : Bool}) -> {A.Area.apart(y, x) == True{} : Bool}:
  match x y:
    case A.Area{+c, +a, +n} A.Area{+d, +b, +m}:
      %both.flip(c, d) : {Bool.not(_) || (Nat.is_le(A.End(b, m), Nat.double(a)) || Nat.is_le(A.End(a, n), Nat.double(b))) == True{} : Bool}
      %or.flip(Nat.is_le(A.End(a, n), Nat.double(b)), Nat.is_le(A.End(b, m), Nat.double(a))) : {Bool.not(C.Both(c, d)) || _ == True{} : Bool}
      h

def pair(rs: A.Areas(), r: Nat, k: Nat, f: A.Areas.fine(rs), hr: {Nat.is_lt(r, List.length(&2, A.Area, rs)) == True{} : Bool}, hk: {Nat.is_lt(k, List.length(&2, A.Area, rs)) == True{} : Bool}, ne: {Nat.is_eq(r, k) == False{} : Bool}) -> {A.Area.apart(A.Nth(rs, r), A.Nth(rs, k)) == True{} : Bool}:
  match rs r k f:
    case Nil{} +r +k _:
      K.lt.zero(({A.Area.apart(A.Nth(Nil{}, r), A.Nth(Nil{}, k)) == True{} : Bool}), r, hr)
    case Con{+x, +rest} 0n 0n _:
      K.ft(({A.Area.apart(x, x) == True{} : Bool}), ne)
    case Con{+x, +rest} 0n 1n+(+p) Tuple{_, (a, _)}:
      apart.nth(rest, x, p, a, hk)
    case Con{+x, +rest} 1n+(+p) 0n Tuple{_, (a, _)}:
      apart.flip(x, A.Nth(rest, p), apart.nth(rest, x, p, a, hr))
    case Con{+x, +rest} 1n+(+p) 1n+(+q) Tuple{_, (_, more)}:
      pair(rest, p, q, more, hr, hk, ne)

# the words of the places are numbers of their own: with the start of the slice, or without
def strip(c: Bool, +s: U32, +x: U32, +y: U32, h: {Bool.pick(U32, c, U32.add(s, x), x) == Bool.pick(U32, c, U32.add(s, y), y) : U32}) -> {x == y : U32}:
  match c:
    case True{}:
      C.near.eq(s, x, y, h)
    case False{}:
      h

def differ(-T: Type, +i: U32, +j: U32, e: {i == j : U32}, h: {U32.is_eq(i, j) == False{} : Bool}) -> T:
  C.other.no(T, j, i, Equal.sym(U32, i, j, e), h)

def buf.no(a: Bool, b: Bool, +i: U32, +j: U32, h: {C.Both(a, b) == False{} : Bool}) -> {Wr.Apart(Bool.pick(U32, a, 0, 1), i, Bool.pick(U32, b, 0, 1), j) == True{} : Bool}:
  match a b:
    case True{} True{}:
      K.ft(({Wr.Apart(0, i, 0, j) == True{} : Bool}), h)
    case False{} False{}:
      K.ft(({Wr.Apart(1, i, 1, j) == True{} : Bool}), h)
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}

def word.no(+b: U32, +i: U32, +c: U32, +j: U32, h: {U32.is_eq(j, i) == False{} : Bool}) -> {Wr.Apart(b, i, c, j) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(j, i), False{}, h) : {Bool.or(Bool.not(U32.is_eq(c, b)), Bool.not(_)) == True{} : Bool}
  K.or.t(Bool.not(U32.is_eq(c, b)))

def never(z: Bool, h: {z == True{} : Bool} -> Empty) -> {z == False{} : Bool}:
  match z:
    case True{}:
      Empty.absurd(({True{} == False{} : Bool}), h({==}))
    case False{}:
      {==}

# two areas: r and k
def areas.two(z: Bool, +rs: A.Areas(), +s: U32, +r: Nat, +q: U32, +k: Nat, +i: U32, +fi: A.Areas.fine(rs), +hr: {A.Has(rs, r, q) == True{} : Bool}, +hk: {A.Has(rs, k, i) == True{} : Bool}, +ne: {Nat.is_eq(r, k) == False{} : Bool}, +e: {C.Both(A.Area.c(A.Nth(rs, r)), A.Area.c(A.Nth(rs, k))) == z : Bool}) ->
    {Wr.Apart(A.Buf(rs, r), A.Addr(rs, s, r, q), A.Buf(rs, k), A.Addr(rs, s, k, i)) == True{} : Bool}:
  match z:
    case False{}:
      buf.no(A.Area.c(A.Nth(rs, r)), A.Area.c(A.Nth(rs, k)), A.Addr(rs, s, r, q), A.Addr(rs, s, k, i), e)
    case True{}:
      +len = List.length(&2, A.Area, rs)
      +lr = {K.and.l(Nat.is_lt(r, len), U32.is_lt(q, A.Area.n(A.Nth(rs, r))), hr) : {Nat.is_lt(r, len) == True{} : Bool}}
      +lk = {K.and.l(Nat.is_lt(k, len), U32.is_lt(i, A.Area.n(A.Nth(rs, k))), hk) : {Nat.is_lt(k, len) == True{} : Bool}}
      word.no(A.Buf(rs, r), A.Addr(rs, s, r, q), A.Buf(rs, k), A.Addr(rs, s, k, i), never(U32.is_eq(A.Addr(rs, s, k, i), A.Addr(rs, s, r, q)), g =>
        A.two(Empty, A.Nth(rs, r), A.Nth(rs, k), q, i, A.fits.at(rs, r, fi, lr), A.fits.at(rs, k, fi, lk), K.and.r(Nat.is_lt(r, len), U32.is_lt(q, A.Area.n(A.Nth(rs, r))), hr), K.and.r(Nat.is_lt(k, len), U32.is_lt(i, A.Area.n(A.Nth(rs, k))), hk), e, pair(rs, r, k, fi, lr, lk, ne),
          strip(A.Area.c(A.Nth(rs, r)), s, U32.add(A.First(rs, r), q), U32.add(A.First(rs, k), i),
            (%Equal.sym(Bool, A.Area.c(A.Nth(rs, r)), A.Area.c(A.Nth(rs, k)), C.both.eq(A.Area.c(A.Nth(rs, r)), A.Area.c(A.Nth(rs, k)), e)) : {Bool.pick(U32, _, U32.add(s, U32.add(A.First(rs, r), q)), U32.add(A.First(rs, r), q)) == Bool.pick(U32, _, U32.add(s, U32.add(A.First(rs, k), i)), U32.add(A.First(rs, k), i)) : U32};
             (%C.both.eq(A.Area.c(A.Nth(rs, r)), A.Area.c(A.Nth(rs, k)), e) : {Bool.pick(U32, _, U32.add(s, U32.add(A.First(rs, r), q)), U32.add(A.First(rs, r), q)) == A.Addr(rs, s, k, i) : U32}; Equal.sym(U32, A.Addr(rs, s, k, i), A.Addr(rs, s, r, q), No.eq.of(A.Addr(rs, s, k, i), A.Addr(rs, s, r, q), g))))))))

def apart.if(z: Bool, +rs: A.Areas(), +s: U32, +r: Nat, +q: U32, +k: Nat, +i: U32, +fi: A.Areas.fine(rs), +hr: {A.Has(rs, r, q) == True{} : Bool}, +hk: {A.Has(rs, k, i) == True{} : Bool}, +e: {Nat.is_eq(r, k) == z : Bool}, h: {z && U32.is_eq(q, i) == False{} : Bool}) ->
    {Wr.Apart(A.Buf(rs, r), A.Addr(rs, s, r, q), A.Buf(rs, k), A.Addr(rs, s, k, i)) == True{} : Bool}:
  match z:
    case True{}:
      %K.eq.nat(r, k, e) : {Wr.Apart(A.Buf(rs, r), A.Addr(rs, s, r, q), A.Buf(rs, _), A.Addr(rs, s, _, i)) == True{} : Bool}
      word.no(A.Buf(rs, r), A.Addr(rs, s, r, q), A.Buf(rs, r), A.Addr(rs, s, r, i), never(U32.is_eq(A.Addr(rs, s, r, i), A.Addr(rs, s, r, q)), g =>
        differ(Empty, q, i, Equal.sym(U32, i, q, C.near.eq(A.First(rs, r), i, q, strip(A.Area.c(A.Nth(rs, r)), s, U32.add(A.First(rs, r), i), U32.add(A.First(rs, r), q), No.eq.of(A.Addr(rs, s, r, i), A.Addr(rs, s, r, q), g)))), h)))
    case False{}:
      areas.two(C.Both(A.Area.c(A.Nth(rs, r)), A.Area.c(A.Nth(rs, k))), rs, s, r, q, k, i, fi, hr, hk, e, {==})

# the place of r and q is not that of k and i
def apart(+rs: A.Areas(), +s: U32, +r: Nat, +q: U32, +k: Nat, +i: U32, +fi: A.Areas.fine(rs), +hr: {A.Has(rs, r, q) == True{} : Bool}, +hk: {A.Has(rs, k, i) == True{} : Bool}, +h: {V.Same(r, q, k, i) == False{} : Bool}) -> {Wr.Apart(A.Buf(rs, r), A.Addr(rs, s, r, q), A.Buf(rs, k), A.Addr(rs, s, k, i)) == True{} : Bool}:
  apart.if(Nat.is_eq(r, k), rs, s, r, q, k, i, fi, hr, hk, {==}, h)

# A write
# -------

def has.if(q: Bool, +y: U32, +x: U32, h: {Bool.pick(Maybe<&2, U32>, q, Some{y}, None{}) == Some{x} : Maybe<&2, U32>}) -> {q == True{} : Bool}:
  match q:
    case True{}:
      {==}
    case False{}:
      K.none.some(U32, ({False{} == True{} : Bool}), x, h)

def read.has(m: Maybe<&2, Mm.Buffer>, +i: U32, +x: U32, h: {Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, i)) == Some{x} : Maybe<&2, U32>}) -> Sigma<&2, &2, Mm.Buffer, d => K.P2({m == Some{d} : Maybe<&2, Mm.Buffer>}, {Me.Has(d, i) == True{} : Bool})>:
  match m:
    case None{}:
      K.none.some(U32, (Sigma<&2, &2, Mm.Buffer, d => K.P2({None{} == Some{d} : Maybe<&2, Mm.Buffer>}, {Me.Has(d, i) == True{} : Bool})>), x, h)
    case Some{+d}:
      (d, ({==}, has.if(Me.Has(d, i), U32{Mm.Buffer.word(d, i)}, x, h)))

# a word that can be read can be written
def can(+bs: Mm.Buffers, +u: U32, +i: U32, +y: U32, +x: U32, h: {Me.Read(bs, u, i) == Some{y} : Maybe<&2, U32>}) -> Wr.Can(bs, u, i, x):
  Wr.can.of(bs, u, i, x, read.has(Mm.Buffers.at(bs, u), i, y, h))

# the word at k and i is now v
def Writes(+bs: Mm.Buffers, +cs: Mm.Buffers, +rs: A.Areas(), +s: U32, +k: Nat, +i: U32, +v: A.Val) -> Data:
  {Me.Write(bs, A.Buf(rs, k), A.Addr(rs, s, k, i), A.Real(v, rs)) == Some{cs} : Maybe<&2, Mm.Buffers>}

def same.flip(+r: Nat, +q: U32, +k: Nat, +i: U32, h: {V.Same(r, q, k, i) == False{} : Bool}) -> {V.Same(k, i, r, q) == False{} : Bool}:
  %No.neq.sym(r, k) : {_ && U32.is_eq(i, q) == False{} : Bool}
  %Equal.sym(Bool, U32.is_eq(i, q), U32.is_eq(q, i), No.eq.sym(q, i, U32.is_eq(q, i), {==})) : {Nat.is_eq(r, k) && _ == False{} : Bool}
  h

def upd.one(z: Bool, +r: Nat, +q: U32, +w: A.Val, +k: Nat, +i: U32, +v: A.Val, +rs: A.Areas(), +s: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +fi: A.Areas.fine(rs), +hk: {A.Has(rs, k, i) == True{} : Bool}, +wr: Writes(bs, cs, rs, s, k, i, v),
    +e: {V.Same(r, q, k, i) == z : Bool}, a: V.Holds(r, q, A.Real(w, rs), rs, s, bs)) -> V.Holds(r, q, A.Real(Bool.pick(A.Val, z, v, w), rs), rs, s, cs):
  match z a:
    case True{} Tuple{_, l}:
      ((%Equal.sym(Nat, r, k, V.same.r(r, q, k, i, e)) : {Me.Read(cs, A.Buf(rs, _), A.Addr(rs, s, _, q)) == Some{A.Real(v, rs)} : Maybe<&2, U32>}; %Equal.sym(U32, q, i, V.same.q(r, q, k, i, e)) : {Me.Read(cs, A.Buf(rs, k), A.Addr(rs, s, k, _)) == Some{A.Real(v, rs)} : Maybe<&2, U32>};
        Wr.there(bs, A.Buf(rs, k), A.Addr(rs, s, k, i), A.Real(v, rs), cs, wr)), l)
    case False{} Tuple{x, +l}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(cs, A.Buf(rs, r), A.Addr(rs, s, r, q)), Me.Read(bs, A.Buf(rs, r), A.Addr(rs, s, r, q)), Some{A.Real(w, rs)},
        Wr.other(bs, A.Buf(rs, k), A.Addr(rs, s, k, i), A.Real(v, rs), cs, A.Buf(rs, r), A.Addr(rs, s, r, q), wr, apart(rs, s, k, i, r, q, fi, hk, l, same.flip(r, q, k, i, e))), x), l)

def upd(ps: V.Cells(), +k: Nat, +i: U32, +v: A.Val, +rs: A.Areas(), +s: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +fi: A.Areas.fine(rs), +hk: {A.Has(rs, k, i) == True{} : Bool}, +wr: Writes(bs, cs, rs, s, k, i, v), a: V.All(ps, rs, s, bs)) -> V.All(V.Upd(ps, k, i, v), rs, s, cs):
  match ps a:
    case Nil{} _:
      Unit{}
    case Con{V.Cell{+r, +q, +w}, +rest} Tuple{b, more}:
      (upd.one(V.Same(r, q, k, i), r, q, w, k, i, v, rs, s, bs, cs, fi, hk, wr, {==}, b), upd(rest, k, i, v, rs, s, bs, cs, fi, hk, wr, more))

def miss.upd(ps: V.Cells(), +k: Nat, +i: U32, +v: A.Val, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, m: Miss(ps, rs, s, b, j)) -> Miss(V.Upd(ps, k, i, v), rs, s, b, j):
  match ps m:
    case Nil{} _:
      Unit{}
    case Con{V.Cell{+r, +q, +w}, +rest} Tuple{a, more}:
      (a, miss.upd(rest, k, i, v, rs, s, b, j, more))

def miss.at(z: Bool, +r: Nat, +q: U32, +k: Nat, +i: U32, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +e: {V.Same(r, q, k, i) == z : Bool}, a: {Wr.Apart(A.Buf(rs, r), A.Addr(rs, s, r, q), b, j) == True{} : Bool}, next: {V.Same(r, q, k, i) == False{} : Bool} -> {Wr.Apart(A.Buf(rs, k), A.Addr(rs, s, k, i), b, j) == True{} : Bool}) -> {Wr.Apart(A.Buf(rs, k), A.Addr(rs, s, k, i), b, j) == True{} : Bool}:
  match z:
    case True{}:
      %V.same.r(r, q, k, i, e) : {Wr.Apart(A.Buf(rs, _), A.Addr(rs, s, _, i), b, j) == True{} : Bool}
      %V.same.q(r, q, k, i, e) : {Wr.Apart(A.Buf(rs, r), A.Addr(rs, s, r, _), b, j) == True{} : Bool}
      a
    case False{}:
      next(e)

# a word that is in the list is not the one that the list misses
def miss.found(ps: V.Cells(), +k: Nat, +i: U32, +y: A.Val, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, m: Miss(ps, rs, s, b, j), h: {V.Find(ps, k, i) == Some{y} : Maybe<&2, A.Val>}) -> {Wr.Apart(A.Buf(rs, k), A.Addr(rs, s, k, i), b, j) == True{} : Bool}:
  match ps m:
    case Nil{} _:
      K.none.some(A.Val, ({Wr.Apart(A.Buf(rs, k), A.Addr(rs, s, k, i), b, j) == True{} : Bool}), y, h)
    case Con{V.Cell{+r, +q, +w}, +rest} Tuple{a, more}:
      miss.at(V.Same(r, q, k, i), r, q, k, i, rs, s, b, j, {==}, a, e => miss.found(rest, k, i, y, rs, s, b, j, more, (%e : {Bool.pick(Maybe<&2, A.Val>, _, Some{w}, V.Find(rest, k, i)) == Some{y} : Maybe<&2, A.Val>}; h)))

# The steps
# ---------

def Run(+c: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +bs: Mm.Buffers, +rs: A.Areas()) -> Maybe<&2, Me.St>:
  Me.Code.run(G.Group.slice(c), n, 0, 0, L.Puts(V.Un(us, rs), vs), bs)

def Num(+e: Sh.Exp, +n: U32, +us: V.Facts(), +vs: Xs(), +bs: Mm.Buffers, +rs: A.Areas()) -> Maybe<&2, U32>:
  V.Num(e, n, L.Puts(V.Un(us, rs), vs), bs)

def ends.from(+m: Maybe<&2, Me.St>, +q: Maybe<&2, Me.St>, z: State, +vs: Xs(), +fs: V.Facts(), +bs: Mm.Buffers, +ds: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +e: {m == q : Maybe<&2, Me.St>}, kp: C.Kept(bs, ds, b, j), x: Ends(q, z, vs, fs, ds, rs, s, b, j)) -> Ends(m, z, vs, fs, bs, rs, s, b, j):
  match z kp x:
    case State{+us, +ps} Tuple{a1, a2} Tuple{+cs, (run, (su, (mi, (b1, b2))))}:
      (cs, (Equal.trans(Maybe<&2, Me.St>, m, q, Some{Me.St{L.Puts(V.Un(us, rs), vs), cs}}, e, run), (su, (mi, (Equal.trans(Maybe<&2, U32>, Me.Read(cs, b, j), Me.Read(ds, b, j), Me.Read(bs, b, j), b1, a1), Equal.trans(Maybe<&2, U32>, Wr.Size(cs, b), Wr.Size(ds, b), Wr.Size(bs, b), b2, a2))))))

def not.true(b: Bool, e: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff(({True{} == False{} : Bool}), e)
    case False{}:
      {==}

def sure.set(+i: U32, +v: A.Val, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +m: {May(i) == True{} : Bool}, su: Sure(us, vs, fs, ps, bs, rs, s)) -> Sure(Con{V.Fact{i, v}, us}, vs, fs, ps, bs, rs, s):
  match su:
    case (ha, (g, (ba, al))):
      +q = Bool.not(U32.is_eq(i, G.Base()))
      (ha, (K.and.i(L.Ok(i), L.Sets.ok(V.Un(us, rs)), K.and.l(L.Ok(i), q, m), g), ((%Equal.sym(Bool, U32.is_eq(i, G.Base()), False{}, not.true(U32.is_eq(i, G.Base()), K.and.r(L.Ok(i), q, m))) : {Bool.pick(Maybe<&2, U32>, _, Some{A.Real(v, rs)}, L.Look(V.Un(us, rs), vs, G.Base())) == Some{s} : Maybe<&2, U32>}; ba), al)))

def base(+us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +r: L.Room(vs), su: Sure(us, vs, fs, ps, bs, rs, s)) -> Bt.Vars.has(L.Puts(V.Un(us, rs), vs), G.Base(), s):
  match su:
    case (_, (g, (ba, _))):
      Equal.trans(Maybe<&2, U32>, Me.At(U32, L.Puts(V.Un(us, rs), vs), G.Base(), 0), L.Look(V.Un(us, rs), vs, G.Base()), Some{s}, L.look(V.Un(us, rs), vs, G.Base(), r, g), ba)

def all.of(+us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, su: Sure(us, vs, fs, ps, bs, rs, s)) -> V.All(ps, rs, s, bs):
  match su:
    case (_, (_, (_, al))):
      al

def value(+e: Sh.Exp, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +v: A.Val, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: Sure(us, vs, fs, ps, bs, rs, s), +h: {V.Sx(e, us, fs, ps, rs) == Some{v} : Maybe<&2, A.Val>}) -> A.Gives(Num(e, n, us, vs, bs, rs), v, rs):
  (+ha, u1) = su
  (+g, u2) = u1
  (_, +al) = u2
  V.ex(e, n, us, vs, fs, ps, bs, rs, s, v, r, g, fi, ha, base(us, vs, fs, ps, bs, rs, s, r, su), al, h)

# the next piece of code, from the state after this one
def Next(+c: Sh.Code, +n: U32, +vs: Xs(), +fs: V.Facts(), +z: State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32) -> Type:
  @+us: V.Facts() -> @+ps: V.Cells() -> @+bs: Mm.Buffers -> Sure(us, vs, fs, ps, bs, rs, s) -> Miss(ps, rs, s, b, j) -> {Go(c, us, fs, ps, rs) == Some{z} : Maybe<&2, State>} -> Ends(Run(c, n, us, vs, bs, rs), z, vs, fs, bs, rs, s, b, j)

def step.set(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +z: State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: Sure(us, vs, fs, ps, bs, rs, s), +mi: Miss(ps, rs, s, b, j), +m: {May(i) == True{} : Bool},
    t: Sigma<A.Val, v => {V.Sx(e, us, fs, ps, rs) == Some{v} : Maybe<&2, A.Val>} & {Go(d, Con{V.Fact{i, v}, us}, fs, ps, rs) == Some{z} : Maybe<&2, State>}>, next: Next(d, n, vs, fs, z, rs, s, b, j)) -> Ends(Run(Sh.Code.set{i, e, d}, n, us, vs, bs, rs), z, vs, fs, bs, rs, s, b, j):
  match t:
    case (+v, (+a, h)):
      ends.from(Run(Sh.Code.set{i, e, d}, n, us, vs, bs, rs), Run(d, n, Con{V.Fact{i, v}, us}, vs, bs, rs), z, vs, fs, bs, bs, rs, s, b, j,
        (%Equal.sym(Maybe<&2, U32>, Num(e, n, us, vs, bs, rs), Some{A.Real(v, rs)}, value(e, n, us, vs, fs, ps, bs, rs, s, v, r, fi, su, a)) :
          {Maybe.bind(&2, U32, Me.St, _, y => Me.Code.run(G.Group.slice(d), n, 0, 0, Me.With(U32, L.Puts(V.Un(us, rs), vs), i, 0, y), bs)) == Run(d, n, Con{V.Fact{i, v}, us}, vs, bs, rs) : Maybe<&2, Me.St>}; {==}),
        ({==}, {==}), next(Con{V.Fact{i, v}, us})(ps)(bs)(sure.set(i, v, us, vs, fs, ps, bs, rs, s, m, su))(mi)(h))

def set.if(q: Bool, +i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +z: State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: Sure(us, vs, fs, ps, bs, rs, s), +mi: Miss(ps, rs, s, b, j), +m: {May(i) == q : Bool},
    h: {Bool.pick(Maybe<&2, State>, q, Maybe.bind(&2, A.Val, State, V.Sx(e, us, fs, ps, rs), v => Go(d, Con{V.Fact{i, v}, us}, fs, ps, rs)), None{}) == Some{z} : Maybe<&2, State>}, next: Next(d, n, vs, fs, z, rs, s, b, j)) -> Ends(Run(Sh.Code.set{i, e, d}, n, us, vs, bs, rs), z, vs, fs, bs, rs, s, b, j):
  match q:
    case True{}:
      step.set(i, e, d, n, us, vs, fs, ps, bs, z, rs, s, b, j, r, fi, su, mi, m, Ro.bind.split(A.Val, State, V.Sx(e, us, fs, ps, rs), v => Go(d, Con{V.Fact{i, v}, us}, fs, ps, rs), z, h), next)
    case False{}:
      K.none.some(State, Ends(Run(Sh.Code.set{i, e, d}, n, us, vs, bs, rs), z, vs, fs, bs, rs, s, b, j), z, h)

def Wrote(+bs: Mm.Buffers, +ds: Mm.Buffers, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +rs: A.Areas(), +s: U32, +b: U32, +j: U32) -> Data:
  K.P2(Sure(us, vs, fs, ps, ds, rs, s), K.P2(Miss(ps, rs, s, b, j), C.Kept(bs, ds, b, j)))

def step.then(+m: Maybe<&2, Me.St>, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +ds: Mm.Buffers, +z: State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +e: {m == Run(d, n, us, vs, ds, rs) : Maybe<&2, Me.St>}, w: Wrote(bs, ds, us, vs, fs, ps, rs, s, b, j), h: {Go(d, us, fs, ps, rs) == Some{z} : Maybe<&2, State>}, next: Next(d, n, vs, fs, z, rs, s, b, j)) -> Ends(m, z, vs, fs, bs, rs, s, b, j):
  match w:
    case (su, (mi, kp)):
      ends.from(m, Run(d, n, us, vs, ds, rs), z, vs, fs, bs, ds, rs, s, b, j, e, kp, next(us)(ps)(ds)(su)(mi)(h))

def wrote(+k: Nat, +i: U32, +y: A.Val, +v: A.Val, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +ds: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +fi: A.Areas.fine(rs), +hk: {A.Has(rs, k, i) == True{} : Bool}, su: Sure(us, vs, fs, ps, bs, rs, s), +mi: Miss(ps, rs, s, b, j), +f: {V.Find(ps, k, i) == Some{y} : Maybe<&2, A.Val>}, +w: Writes(bs, ds, rs, s, k, i, v)) -> Wrote(bs, ds, us, vs, fs, V.Upd(ps, k, i, v), rs, s, b, j):
  match su:
    case (ha, (g, (ba, +al))):
      ((ha, (g, (ba, upd(ps, k, i, v, rs, s, bs, ds, fi, hk, w, al)))), (miss.upd(ps, k, i, v, rs, s, b, j, mi), (Wr.other(bs, A.Buf(rs, k), A.Addr(rs, s, k, i), A.Real(v, rs), ds, b, j, w, miss.found(ps, k, i, y, rs, s, b, j, mi, f)), Wr.size(bs, A.Buf(rs, k), A.Addr(rs, s, k, i), A.Real(v, rs), ds, b, w))))

def Aim(+u: U32, +at: Maybe<&2, U32>, +e: Maybe<&2, U32>, +bs: Mm.Buffers, f: Mm.Buffers -> Maybe<&2, Me.St>) -> Maybe<&2, Me.St>:
  Maybe.bind(&2, U32, Me.St, at, +i => Maybe.bind(&2, U32, Me.St, e, y => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, u, i, y), f)))

def aim(+u: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +rs: A.Areas(), +s: U32, +k: Nat, +i: U32, +v: A.Val, +be: {u == A.Buf(rs, k) : U32}, +ha: {V.At(u, a, n, L.Puts(V.Un(us, rs), vs), bs) == Some{A.Addr(rs, s, k, i)} : Maybe<&2, U32>}, +he: A.Gives(Num(e, n, us, vs, bs, rs), v, rs), +w: Writes(bs, ds, rs, s, k, i, v)) ->
    {Run(Sh.Code.put{u, a, e, d}, n, us, vs, bs, rs) == Run(d, n, us, vs, ds, rs) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, V.At(u, a, n, L.Puts(V.Un(us, rs), vs), bs), Some{A.Addr(rs, s, k, i)}, ha) : {Aim(u, _, Num(e, n, us, vs, bs, rs), bs, cs => Run(d, n, us, vs, cs, rs)) == Run(d, n, us, vs, ds, rs) : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, U32>, Num(e, n, us, vs, bs, rs), Some{A.Real(v, rs)}, he) : {Aim(u, Some{A.Addr(rs, s, k, i)}, _, bs, cs => Run(d, n, us, vs, cs, rs)) == Run(d, n, us, vs, ds, rs) : Maybe<&2, Me.St>}
  %Equal.sym(U32, u, A.Buf(rs, k), be) : {Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, _, A.Addr(rs, s, k, i), A.Real(v, rs)), cs => Run(d, n, us, vs, cs, rs)) == Run(d, n, us, vs, ds, rs) : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(bs, A.Buf(rs, k), A.Addr(rs, s, k, i), A.Real(v, rs)), Some{ds}, w) : {Maybe.bind(&2, Mm.Buffers, Me.St, _, cs => Run(d, n, us, vs, cs, rs)) == Run(d, n, us, vs, ds, rs) : Maybe<&2, Me.St>}
  {==}

def put.can(+u: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +z: State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: Sure(us, vs, fs, ps, bs, rs, s), +mi: Miss(ps, rs, s, b, j), +k: Nat, +i: U32, +y: A.Val, +v: A.Val, +be: {u == A.Buf(rs, k) : U32}, +hk: {A.Has(rs, k, i) == True{} : Bool}, +ha: {V.At(u, a, n, L.Puts(V.Un(us, rs), vs), bs) == Some{A.Addr(rs, s, k, i)} : Maybe<&2, U32>}, +hf: {V.Find(ps, k, i) == Some{y} : Maybe<&2, A.Val>}, +he: A.Gives(Num(e, n, us, vs, bs, rs), v, rs),
    h: {Go(d, us, fs, V.Upd(ps, k, i, v), rs) == Some{z} : Maybe<&2, State>}, ca: Wr.Can(bs, A.Buf(rs, k), A.Addr(rs, s, k, i), A.Real(v, rs)), next: Next(d, n, vs, fs, z, rs, s, b, j)) -> Ends(Run(Sh.Code.put{u, a, e, d}, n, us, vs, bs, rs), z, vs, fs, bs, rs, s, b, j):
  match ca:
    case (+ds, +w):
      step.then(Run(Sh.Code.put{u, a, e, d}, n, us, vs, bs, rs), d, n, us, vs, fs, V.Upd(ps, k, i, v), bs, ds, z, rs, s, b, j, aim(u, a, e, d, n, us, vs, bs, ds, rs, s, k, i, v, be, ha, he, w), wrote(k, i, y, v, us, vs, fs, ps, bs, ds, rs, s, b, j, fi, hk, su, mi, hf, w), h, next)

def put.spot(p: V.Spot, +u: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +z: State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: Sure(us, vs, fs, ps, bs, rs, s), +mi: Miss(ps, rs, s, b, j), +y: A.Val, +v: A.Val, ai: V.Aimed(u, V.At(u, a, n, L.Puts(V.Un(us, rs), vs), bs), rs, s, p), +hf: {V.Got(ps, p) == Some{y} : Maybe<&2, A.Val>}, +he: A.Gives(Num(e, n, us, vs, bs, rs), v, rs),
    h: {Go(d, us, fs, Upd.at(p, ps, v), rs) == Some{z} : Maybe<&2, State>}, next: Next(d, n, vs, fs, z, rs, s, b, j)) -> Ends(Run(Sh.Code.put{u, a, e, d}, n, us, vs, bs, rs), z, vs, fs, bs, rs, s, b, j):
  match p ai:
    case V.Spot{+k, +i} Tuple{+be, (+hk, +ha)}:
      put.can(u, a, e, d, n, us, vs, fs, ps, bs, z, rs, s, b, j, r, fi, su, mi, k, i, y, v, be, hk, ha, hf, he, h, can(bs, A.Buf(rs, k), A.Addr(rs, s, k, i), A.Real(y, rs), A.Real(v, rs), K.p2.fst({Me.Read(bs, A.Buf(rs, k), A.Addr(rs, s, k, i)) == Some{A.Real(y, rs)} : Maybe<&2, U32>}, {A.Has(rs, k, i) == True{} : Bool}, V.find(ps, k, i, y, rs, s, bs, all.of(us, vs, fs, ps, bs, rs, s, su), hf))), next)

def put.value(+u: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +z: State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: Sure(us, vs, fs, ps, bs, rs, s), +mi: Miss(ps, rs, s, b, j), +w: A.Val, +p: V.Spot, +y: A.Val, +hw: {V.Sx(a, us, fs, ps, rs) == Some{w} : Maybe<&2, A.Val>}, +hp: {V.Place(w, u, rs) == Some{p} : Maybe<&2, V.Spot>}, +hf: {V.Got(ps, p) == Some{y} : Maybe<&2, A.Val>},
    t: Sigma<A.Val, v => {V.Sx(e, us, fs, ps, rs) == Some{v} : Maybe<&2, A.Val>} & {Go(d, us, fs, Upd.at(p, ps, v), rs) == Some{z} : Maybe<&2, State>}>, next: Next(d, n, vs, fs, z, rs, s, b, j)) -> Ends(Run(Sh.Code.put{u, a, e, d}, n, us, vs, bs, rs), z, vs, fs, bs, rs, s, b, j):
  match t:
    case (+v, (+he, h)):
      put.spot(p, u, a, e, d, n, us, vs, fs, ps, bs, z, rs, s, b, j, r, fi, su, mi, y, v, V.at.place(p, u, a, n, L.Puts(V.Un(us, rs), vs), bs, rs, s, w, base(us, vs, fs, ps, bs, rs, s, r, su), value(a, n, us, vs, fs, ps, bs, rs, s, w, r, fi, su, hw), V.place(w, u, rs, s, p, hp)), hf, value(e, n, us, vs, fs, ps, bs, rs, s, v, r, fi, su, he), h, next)

def Put3(+e: Sh.Exp, +d: Sh.Code, +us: V.Facts(), +fs: V.Facts(), +ps: V.Cells(), +rs: A.Areas(), +p: V.Spot) -> Maybe<&2, State>:
  Maybe.bind(&2, A.Val, State, V.Sx(e, us, fs, ps, rs), v => Go(d, us, fs, Upd.at(p, ps, v), rs))

def Put2(+e: Sh.Exp, +d: Sh.Code, +us: V.Facts(), +fs: V.Facts(), +ps: V.Cells(), +rs: A.Areas(), +p: V.Spot) -> Maybe<&2, State>:
  Maybe.bind(&2, A.Val, State, V.Got(ps, p), _ => Put3(e, d, us, fs, ps, rs, p))

def Put1(+u: U32, +e: Sh.Exp, +d: Sh.Code, +us: V.Facts(), +fs: V.Facts(), +ps: V.Cells(), +rs: A.Areas(), +w: A.Val) -> Maybe<&2, State>:
  Maybe.bind(&2, V.Spot, State, V.Place(w, u, rs), +p => Put2(e, d, us, fs, ps, rs, p))

def put.old(+u: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +z: State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: Sure(us, vs, fs, ps, bs, rs, s), +mi: Miss(ps, rs, s, b, j), +w: A.Val, +p: V.Spot, +hw: {V.Sx(a, us, fs, ps, rs) == Some{w} : Maybe<&2, A.Val>}, +hp: {V.Place(w, u, rs) == Some{p} : Maybe<&2, V.Spot>},
    t: Sigma<A.Val, y => {V.Got(ps, p) == Some{y} : Maybe<&2, A.Val>} & {Put3(e, d, us, fs, ps, rs, p) == Some{z} : Maybe<&2, State>}>, next: Next(d, n, vs, fs, z, rs, s, b, j)) -> Ends(Run(Sh.Code.put{u, a, e, d}, n, us, vs, bs, rs), z, vs, fs, bs, rs, s, b, j):
  match t:
    case (+y, (+hf, h)):
      put.value(u, a, e, d, n, us, vs, fs, ps, bs, z, rs, s, b, j, r, fi, su, mi, w, p, y, hw, hp, hf, Ro.bind.split(A.Val, State, V.Sx(e, us, fs, ps, rs), v => Go(d, us, fs, Upd.at(p, ps, v), rs), z, h), next)

def put.place(+u: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +z: State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: Sure(us, vs, fs, ps, bs, rs, s), +mi: Miss(ps, rs, s, b, j), +w: A.Val, +hw: {V.Sx(a, us, fs, ps, rs) == Some{w} : Maybe<&2, A.Val>},
    t: Sigma<V.Spot, p => {V.Place(w, u, rs) == Some{p} : Maybe<&2, V.Spot>} & {Put2(e, d, us, fs, ps, rs, p) == Some{z} : Maybe<&2, State>}>, next: Next(d, n, vs, fs, z, rs, s, b, j)) -> Ends(Run(Sh.Code.put{u, a, e, d}, n, us, vs, bs, rs), z, vs, fs, bs, rs, s, b, j):
  match t:
    case (+p, (+hp, h)):
      put.old(u, a, e, d, n, us, vs, fs, ps, bs, z, rs, s, b, j, r, fi, su, mi, w, p, hw, hp, Ro.bind.split(A.Val, State, V.Got(ps, p), _ => Put3(e, d, us, fs, ps, rs, p), z, h), next)

def put.aim(+u: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +z: State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: Sure(us, vs, fs, ps, bs, rs, s), +mi: Miss(ps, rs, s, b, j),
    t: Sigma<A.Val, w => {V.Sx(a, us, fs, ps, rs) == Some{w} : Maybe<&2, A.Val>} & {Put1(u, e, d, us, fs, ps, rs, w) == Some{z} : Maybe<&2, State>}>, next: Next(d, n, vs, fs, z, rs, s, b, j)) -> Ends(Run(Sh.Code.put{u, a, e, d}, n, us, vs, bs, rs), z, vs, fs, bs, rs, s, b, j):
  match t:
    case (+w, (+hw, h)):
      put.place(u, a, e, d, n, us, vs, fs, ps, bs, z, rs, s, b, j, r, fi, su, mi, w, hw, Ro.bind.split(V.Spot, State, V.Place(w, u, rs), +p => Put2(e, d, us, fs, ps, rs, p), z, h), next)

# Two ways
# --------

def If.run(+x: U32, +a: Sh.Code, +e: Sh.Code, +d: Sh.Code, +n: U32, +ws: Xs(), +bs: Mm.Buffers) -> Maybe<&2, Me.St>:
  Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(G.Group.slice(a), n, 0, 0, ws, bs), Me.Code.run(G.Group.slice(e), n, 0, 0, ws, bs)), us => ds => Me.Code.run(G.Group.slice(d), n, 0, 0, us, ds))

def if.rest(+m: Maybe<&2, Me.St>, z1: State, +d: Sh.Code, +n: U32, +vs: Xs(), +fs: V.Facts(), +bs: Mm.Buffers, +z: State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, x: Ends(m, z1, vs, fs, bs, rs, s, b, j), h: {Go(d, State.us(z1), fs, State.ps(z1), rs) == Some{z} : Maybe<&2, State>}, next: Next(d, n, vs, fs, z, rs, s, b, j)) ->
    Ends(Me.St.then(m, us => ds => Me.Code.run(G.Group.slice(d), n, 0, 0, us, ds)), z, vs, fs, bs, rs, s, b, j):
  match z1 x:
    case State{+us, +ps} Tuple{+ds, (+run, (su, (mi, kp)))}:
      ends.from(Me.St.then(m, ws => cs => Me.Code.run(G.Group.slice(d), n, 0, 0, ws, cs)), Run(d, n, us, vs, ds, rs), z, vs, fs, bs, ds, rs, s, b, j,
        (%Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{L.Puts(V.Un(us, rs), vs), ds}}, run) : {Me.St.then(_, ws => cs => Me.Code.run(G.Group.slice(d), n, 0, 0, ws, cs)) == Run(d, n, us, vs, ds, rs) : Maybe<&2, Me.St>}; {==}), kp, next(us)(ps)(ds)(su)(mi)(h))

def pick.ends(q: Bool, +ma: Maybe<&2, Me.St>, +mb: Maybe<&2, Me.St>, +ga: Maybe<&2, State>, +gb: Maybe<&2, State>, +z: State, +vs: Xs(), +fs: V.Facts(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, h: {Bool.pick(Maybe<&2, State>, q, ga, gb) == Some{z} : Maybe<&2, State>},
    na: {ga == Some{z} : Maybe<&2, State>} -> Ends(ma, z, vs, fs, bs, rs, s, b, j), nb: {gb == Some{z} : Maybe<&2, State>} -> Ends(mb, z, vs, fs, bs, rs, s, b, j)) -> Ends(Bool.pick(Maybe<&2, Me.St>, q, ma, mb), z, vs, fs, bs, rs, s, b, j):
  match q:
    case True{}:
      na(h)
    case False{}:
      nb(h)

def Turns(+c: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32) -> Type:
  @+z: State -> {Go(c, us, fs, ps, rs) == Some{z} : Maybe<&2, State>} -> Ends(Run(c, n, us, vs, bs, rs), z, vs, fs, bs, rs, s, b, j)

def if.state(+x: U32, +a: Sh.Code, +e: Sh.Code, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +z: State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32,
    t: Sigma<State, y => {Bool.pick(Maybe<&2, State>, U32.is_ne(x, 0), Go(a, us, fs, ps, rs), Go(e, us, fs, ps, rs)) == Some{y} : Maybe<&2, State>} & {Go(d, State.us(y), fs, State.ps(y), rs) == Some{z} : Maybe<&2, State>}>,
    na: Turns(a, n, us, vs, fs, ps, bs, rs, s, b, j), ne: Turns(e, n, us, vs, fs, ps, bs, rs, s, b, j), nd: Next(d, n, vs, fs, z, rs, s, b, j)) -> Ends(If.run(x, a, e, d, n, L.Puts(V.Un(us, rs), vs), bs), z, vs, fs, bs, rs, s, b, j):
  match t:
    case (+y, (h1, h2)):
      if.rest(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Run(a, n, us, vs, bs, rs), Run(e, n, us, vs, bs, rs)), y, d, n, vs, fs, bs, z, rs, s, b, j,
        pick.ends(U32.is_ne(x, 0), Run(a, n, us, vs, bs, rs), Run(e, n, us, vs, bs, rs), Go(a, us, fs, ps, rs), Go(e, us, fs, ps, rs), y, vs, fs, bs, rs, s, b, j, h1, na(y), ne(y)), h2, nd)

def if.all(+t: Sh.Exp, +a: Sh.Code, +e: Sh.Code, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +z: State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: Sure(us, vs, fs, ps, bs, rs, s), +mi: Miss(ps, rs, s, b, j),
    sp: Sigma<A.Val, v => {V.Sx(t, us, fs, ps, rs) == Some{v} : Maybe<&2, A.Val>} & {Maybe.bind(&2, State, State, Bool.pick(Maybe<&2, State>, U32.is_ne(A.Real(v, rs), 0), Go(a, us, fs, ps, rs), Go(e, us, fs, ps, rs)), +y => Go(d, State.us(y), fs, State.ps(y), rs)) == Some{z} : Maybe<&2, State>}>,
    na: Turns(a, n, us, vs, fs, ps, bs, rs, s, b, j), ne: Turns(e, n, us, vs, fs, ps, bs, rs, s, b, j), nd: Next(d, n, vs, fs, z, rs, s, b, j)) -> Ends(Run(Sh.Code.if{t, a, e, d}, n, us, vs, bs, rs), z, vs, fs, bs, rs, s, b, j):
  match sp:
    case (+v, (+ht, h)):
      %Equal.sym(Maybe<&2, U32>, Num(t, n, us, vs, bs, rs), Some{A.Real(v, rs)}, value(t, n, us, vs, fs, ps, bs, rs, s, v, r, fi, su, ht)) : Ends(Maybe.bind(&2, U32, Me.St, _, y => If.run(y, a, e, d, n, L.Puts(V.Un(us, rs), vs), bs)), z, vs, fs, bs, rs, s, b, j)
      if.state(A.Real(v, rs), a, e, d, n, us, vs, fs, ps, bs, z, rs, s, b, j, Ro.bind.split(State, State, Bool.pick(Maybe<&2, State>, U32.is_ne(A.Real(v, rs), 0), Go(a, us, fs, ps, rs), Go(e, us, fs, ps, rs)), +y => Go(d, State.us(y), fs, State.ps(y), rs), z, h), na, ne, nd)

# THE THEOREM. b and j: any word that is not in the list ps
def go(c: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +z: State, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: Sure(us, vs, fs, ps, bs, rs, s), +mi: Miss(ps, rs, s, b, j), h: {Go(c, us, fs, ps, rs) == Some{z} : Maybe<&2, State>}) -> Ends(Run(c, n, us, vs, bs, rs), z, vs, fs, bs, rs, s, b, j):
  match c:
    case Sh.Code.end{}:
      %K.some.inj(State, State{us, ps}, z, h) : Ends(Run(Sh.Code.end{}, n, us, vs, bs, rs), _, vs, fs, bs, rs, s, b, j)
      (bs, ({==}, (su, (mi, ({==}, {==})))))
    case Sh.Code.set{+i, +e, +d}:
      set.if(May(i), i, e, d, n, us, vs, fs, ps, bs, z, rs, s, b, j, r, fi, su, mi, {==}, h, +u1 => +p1 => +b1 => +s1 => +m1 => g => go(d, n, u1, vs, fs, p1, b1, z, rs, s, b, j, r, fi, s1, m1, g))
    case Sh.Code.put{+u, +a, +e, +d}:
      put.aim(u, a, e, d, n, us, vs, fs, ps, bs, z, rs, s, b, j, r, fi, su, mi, Ro.bind.split(A.Val, State, V.Sx(a, us, fs, ps, rs), +w => Put1(u, e, d, us, fs, ps, rs, w), z, h), +u1 => +p1 => +b1 => +s1 => +m1 => g => go(d, n, u1, vs, fs, p1, b1, z, rs, s, b, j, r, fi, s1, m1, g))
    case Sh.Code.if{+t, +a, +e, +d}:
      if.all(t, a, e, d, n, us, vs, fs, ps, bs, z, rs, s, b, j, r, fi, su, mi,
        Ro.bind.split(A.Val, State, V.Sx(t, us, fs, ps, rs), +v => Maybe.bind(&2, State, State, Bool.pick(Maybe<&2, State>, U32.is_ne(A.Real(v, rs), 0), Go(a, us, fs, ps, rs), Go(e, us, fs, ps, rs)), +y => Go(d, State.us(y), fs, State.ps(y), rs)), z, h),
        +y => g => go(a, n, us, vs, fs, ps, bs, y, rs, s, b, j, r, fi, su, mi, g), +y => g => go(e, n, us, vs, fs, ps, bs, y, rs, s, b, j, r, fi, su, mi, g), +u1 => +p1 => +b1 => +s1 => +m1 => g => go(d, n, u1, vs, fs, p1, b1, z, rs, s, b, j, r, fi, s1, m1, g))
    case Sh.Code.switch{+e, +cs, +d}:
      K.none.some(State, Ends(Run(Sh.Code.switch{e, cs, d}, n, us, vs, bs, rs), z, vs, fs, bs, rs, s, b, j), z, h)
    case Sh.Code.case{+a, +d}:
      K.none.some(State, Ends(Run(Sh.Code.case{a, d}, n, us, vs, bs, rs), z, vs, fs, bs, rs, s, b, j), z, h)
