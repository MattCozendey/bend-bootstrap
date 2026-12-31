import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./board_text.bend as Bt
import ./lets.bend as L
import ./writes.bend as Wr
import ./cells.bend as C
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ../../Shader/impl.bend as Sh
import ../../../../Shared/proofs/kit.bend as K
import ./rooms.bend as Ro
import ./areas_then.bend as T

# A code that writes nothing to a buffer leaves it as it was
# ==========================================================
#
# So what comes after a code can read the code of the program, or another buffer, as before it.

def Spares(c: Sh.Code, +k: U32) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, d}:
      Spares(d, k)
    case Sh.Code.put{b, _, _, d}:
      Bool.not(U32.is_eq(k, b)) && Spares(d, k)
    case Sh.Code.if{_, a, b, d}:
      Spares(a, k) && (Spares(b, k) && Spares(d, k))
    case Sh.Code.switch{_, _, _}:
      False{}
    case Sh.Code.case{_, _}:
      False{}

def St.buffers(x: Me.St) -> Mm.Buffers:
  match x:
    case Me.St{_, bs}:
      bs

def Same(+c: Sh.Code, +k: U32) -> Type:
  @+n: U32 -> @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+ws: List<&2, U32> -> @+cs: Mm.Buffers -> {T.Code(c, n, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>} -> {Mm.Buffers.at(cs, k) == Mm.Buffers.at(bs, k) : Maybe<&2, Mm.Buffer>}

def written(q: Bool, +bs: Mm.Buffers, +b: U32, +d: Mm.Buffer, +cs: Mm.Buffers, +k: U32, +ne: {U32.is_eq(k, b) == False{} : Bool}, h: {Bool.pick(Maybe<&2, Mm.Buffers>, q, Some{Mm.Buffers.with(bs, b, d)}, None{}) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> {Mm.Buffers.at(cs, k) == Mm.Buffers.at(bs, k) : Maybe<&2, Mm.Buffer>}:
  match q:
    case True{}:
      %K.some.inj(Mm.Buffers, Mm.Buffers.with(bs, b, d), cs, h) : {Mm.Buffers.at(_, k) == Mm.Buffers.at(bs, k) : Maybe<&2, Mm.Buffer>}
      Wr.with.other(bs, b, d, k, ne)
    case False{}:
      K.none.some(Mm.Buffers, ({Mm.Buffers.at(cs, k) == Mm.Buffers.at(bs, k) : Maybe<&2, Mm.Buffer>}), cs, h)

def write.at(m: Maybe<&2, Mm.Buffer>, +bs: Mm.Buffers, +b: U32, +i: U32, +x: U32, +cs: Mm.Buffers, +k: U32, +ne: {U32.is_eq(k, b) == False{} : Bool}, h: {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, m, c => Me.Write.of(bs, b, i, x, c)) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> {Mm.Buffers.at(cs, k) == Mm.Buffers.at(bs, k) : Maybe<&2, Mm.Buffer>}:
  match m:
    case None{}:
      K.none.some(Mm.Buffers, ({Mm.Buffers.at(cs, k) == Mm.Buffers.at(bs, k) : Maybe<&2, Mm.Buffer>}), cs, h)
    case Some{+c}:
      written(Me.Has(c, i), bs, b, Mm.Buffer.with_word(c, i, Me.Word.of(x)), cs, k, ne, h)

def after.end(+vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, +k: U32, h: {Some{Me.St{vs, bs}} == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> {Mm.Buffers.at(cs, k) == Mm.Buffers.at(bs, k) : Maybe<&2, Mm.Buffer>}:
  %Equal.cong(Me.St, Mm.Buffers, x => St.buffers(x), Me.St{vs, bs}, Me.St{ws, cs}, K.some.inj(Me.St, Me.St{vs, bs}, Me.St{ws, cs}, h)) : {Mm.Buffers.at(_, k) == Mm.Buffers.at(bs, k) : Maybe<&2, Mm.Buffer>}
  {==}

def after.set(+i: U32, +e: Sh.Exp, +d: Sh.Code, +k: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, more: Same(d, k), s: Sigma<U32, x => {V.Num(e, n, vs, bs) == Some{x} : Maybe<&2, U32>} & {T.Code(d, n, Me.With(U32, vs, i, 0, x), bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> {Mm.Buffers.at(cs, k) == Mm.Buffers.at(bs, k) : Maybe<&2, Mm.Buffer>}:
  match s:
    case (+x, (_, h)):
      more(n)(Me.With(U32, vs, i, 0, x))(bs)(ws)(cs)(h)

def after.write(+b: U32, +i: U32, +x: U32, +d: Sh.Code, +k: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, +ne: {U32.is_eq(k, b) == False{} : Bool}, more: Same(d, k), s: Sigma<Mm.Buffers, ds => {Me.Write(bs, b, i, x) == Some{ds} : Maybe<&2, Mm.Buffers>} & {T.Code(d, n, vs, ds) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> {Mm.Buffers.at(cs, k) == Mm.Buffers.at(bs, k) : Maybe<&2, Mm.Buffer>}:
  match s:
    case (+ds, (w, h)):
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(cs, k), Mm.Buffers.at(ds, k), Mm.Buffers.at(bs, k), more(n)(vs)(ds)(ws)(cs)(h), write.at(Mm.Buffers.at(bs, b), bs, b, i, x, ds, k, ne, w))

def after.value(+b: U32, +i: U32, +e: Sh.Exp, +d: Sh.Code, +k: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, +ne: {U32.is_eq(k, b) == False{} : Bool}, more: Same(d, k), s: Sigma<U32, x => {V.Num(e, n, vs, bs) == Some{x} : Maybe<&2, U32>} & {Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => T.Code(d, n, vs, ds)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> {Mm.Buffers.at(cs, k) == Mm.Buffers.at(bs, k) : Maybe<&2, Mm.Buffer>}:
  match s:
    case (+x, (_, h)):
      after.write(b, i, x, d, k, n, vs, bs, ws, cs, ne, more, Ro.bind.split(Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => T.Code(d, n, vs, ds), Me.St{ws, cs}, h))

def after.place(+b: U32, +e: Sh.Exp, +d: Sh.Code, +k: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, +ne: {U32.is_eq(k, b) == False{} : Bool}, +m: Maybe<&2, U32>, more: Same(d, k),
    s: Sigma<U32, i => {m == Some{i} : Maybe<&2, U32>} & {Maybe.bind(&2, U32, Me.St, V.Num(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => T.Code(d, n, vs, ds))) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> {Mm.Buffers.at(cs, k) == Mm.Buffers.at(bs, k) : Maybe<&2, Mm.Buffer>}:
  match s:
    case (+i, (_, h)):
      after.value(b, i, e, d, k, n, vs, bs, ws, cs, ne, more, Ro.bind.split(U32, Me.St, V.Num(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => T.Code(d, n, vs, ds)), Me.St{ws, cs}, h))

def either(q: Bool, +a: Sh.Code, +b: Sh.Code, +k: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +us: List<&2, U32>, +ds: Mm.Buffers, fa: Same(a, k), fb: Same(b, k), h: {Bool.pick(Maybe<&2, Me.St>, q, T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}) -> {Mm.Buffers.at(ds, k) == Mm.Buffers.at(bs, k) : Maybe<&2, Mm.Buffer>}:
  match q:
    case True{}:
      fa(n)(vs)(bs)(us)(ds)(h)
    case False{}:
      fb(n)(vs)(bs)(us)(ds)(h)

def after.either(+x: U32, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, fa: Same(a, k), fb: Same(b, k), more: Same(d, k),
    s: Sigma<List<&2, U32>, us => Sigma<Mm.Buffers, ds => {Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>} & {T.Code(d, n, us, ds) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>>) -> {Mm.Buffers.at(cs, k) == Mm.Buffers.at(bs, k) : Maybe<&2, Mm.Buffer>}:
  match s:
    case (+us, (+ds, (h1, h2))):
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(cs, k), Mm.Buffers.at(ds, k), Mm.Buffers.at(bs, k), more(n)(us)(ds)(ws)(cs)(h2), either(U32.is_ne(x, 0), a, b, k, n, vs, bs, us, ds, fa, fb, h1))

def after.if(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, fa: Same(a, k), fb: Same(b, k), more: Same(d, k),
    s: Sigma<U32, x => {V.Num(t, n, vs, bs) == Some{x} : Maybe<&2, U32>} & {Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)), us => ds => T.Code(d, n, us, ds)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> {Mm.Buffers.at(cs, k) == Mm.Buffers.at(bs, k) : Maybe<&2, Mm.Buffer>}:
  match s:
    case (+x, (_, h)):
      after.either(x, a, b, d, k, n, vs, bs, ws, cs, fa, fb, more, Ro.then.split(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)), us => ds => T.Code(d, n, us, ds), Me.St{ws, cs}, h))

# THE BUFFER k STAYS
def spares(c: Sh.Code, +k: U32, +w: {Spares(c, k) == True{} : Bool}) -> Same(c, k):
  match c:
    case Sh.Code.end{}:
      +n => +vs => +bs => +ws => +cs => h => after.end(vs, bs, ws, cs, k, h)
    case Sh.Code.set{+i, +e, +d}:
      +n => +vs => +bs => +ws => +cs => h => after.set(i, e, d, k, n, vs, bs, ws, cs, spares(d, k, w), Ro.bind.split(U32, Me.St, V.Num(e, n, vs, bs), x => T.Code(d, n, Me.With(U32, vs, i, 0, x), bs), Me.St{ws, cs}, h))
    case Sh.Code.put{+b, +a, +e, +d}:
      +ne = R.not.true(U32.is_eq(k, b), K.and.l(Bool.not(U32.is_eq(k, b)), Spares(d, k), w))
      +n => +vs => +bs => +ws => +cs => h => after.place(b, e, d, k, n, vs, bs, ws, cs, ne, V.At(b, a, n, vs, bs), spares(d, k, K.and.r(Bool.not(U32.is_eq(k, b)), Spares(d, k), w)),
        Ro.bind.split(U32, Me.St, V.At(b, a, n, vs, bs), i => Maybe.bind(&2, U32, Me.St, V.Num(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => T.Code(d, n, vs, ds))), Me.St{ws, cs}, h))
    case Sh.Code.if{+t, +a, +b, +d}:
      +r = K.and.r(Spares(a, k), Spares(b, k) && Spares(d, k), w)
      +n => +vs => +bs => +ws => +cs => h => after.if(t, a, b, d, k, n, vs, bs, ws, cs, spares(a, k, K.and.l(Spares(a, k), Spares(b, k) && Spares(d, k), w)), spares(b, k, K.and.l(Spares(b, k), Spares(d, k), r)), spares(d, k, K.and.r(Spares(b, k), Spares(d, k), r)),
        Ro.bind.split(U32, Me.St, V.Num(t, n, vs, bs), x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)), us => ds => T.Code(d, n, us, ds)), Me.St{ws, cs}, h))
    case Sh.Code.switch{+e, +a, +d}:
      K.ff(Same(Sh.Code.switch{e, a, d}, k), w)
    case Sh.Code.case{+a, +d}:
      K.ff(Same(Sh.Code.case{a, d}, k), w)

# also a word of it
def reads(+cs: Mm.Buffers, +bs: Mm.Buffers, +k: U32, +i: U32, h: {Mm.Buffers.at(cs, k) == Mm.Buffers.at(bs, k) : Maybe<&2, Mm.Buffer>}) -> {Me.Read(cs, k, i) == Me.Read(bs, k, i) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, i)), Mm.Buffers.at(cs, k), Mm.Buffers.at(bs, k), h)

# A code that writes nothing
# --------------------------

def Quiet(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, d}:
      Quiet(d)
    case Sh.Code.put{_, _, _, _}:
      False{}
    case Sh.Code.if{_, a, b, d}:
      Quiet(a) && (Quiet(b) && Quiet(d))
    case Sh.Code.switch{_, _, _}:
      False{}
    case Sh.Code.case{_, _}:
      False{}

def Still(+c: Sh.Code) -> Type:
  @+n: U32 -> @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+ws: List<&2, U32> -> @+cs: Mm.Buffers -> {T.Code(c, n, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>} -> {cs == bs : Mm.Buffers}

def quiet.end(+vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, h: {Some{Me.St{vs, bs}} == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> {cs == bs : Mm.Buffers}:
  %Equal.cong(Me.St, Mm.Buffers, x => St.buffers(x), Me.St{vs, bs}, Me.St{ws, cs}, K.some.inj(Me.St, Me.St{vs, bs}, Me.St{ws, cs}, h)) : {_ == bs : Mm.Buffers}
  {==}

def quiet.set(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, more: Still(d), s: Sigma<U32, x => {V.Num(e, n, vs, bs) == Some{x} : Maybe<&2, U32>} & {T.Code(d, n, Me.With(U32, vs, i, 0, x), bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> {cs == bs : Mm.Buffers}:
  match s:
    case (+x, (_, h)):
      more(n)(Me.With(U32, vs, i, 0, x))(bs)(ws)(cs)(h)

def quiet.pick(q: Bool, +a: Sh.Code, +b: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +us: List<&2, U32>, +ds: Mm.Buffers, fa: Still(a), fb: Still(b), h: {Bool.pick(Maybe<&2, Me.St>, q, T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}) -> {ds == bs : Mm.Buffers}:
  match q:
    case True{}:
      fa(n)(vs)(bs)(us)(ds)(h)
    case False{}:
      fb(n)(vs)(bs)(us)(ds)(h)

def quiet.either(+x: U32, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, fa: Still(a), fb: Still(b), more: Still(d),
    s: Sigma<List<&2, U32>, us => Sigma<Mm.Buffers, ds => {Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>} & {T.Code(d, n, us, ds) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>>) -> {cs == bs : Mm.Buffers}:
  match s:
    case (+us, (+ds, (h1, h2))):
      Equal.trans(Mm.Buffers, cs, ds, bs, more(n)(us)(ds)(ws)(cs)(h2), quiet.pick(U32.is_ne(x, 0), a, b, n, vs, bs, us, ds, fa, fb, h1))

def quiet.if(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, fa: Still(a), fb: Still(b), more: Still(d),
    s: Sigma<U32, x => {V.Num(t, n, vs, bs) == Some{x} : Maybe<&2, U32>} & {Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)), us => ds => T.Code(d, n, us, ds)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> {cs == bs : Mm.Buffers}:
  match s:
    case (+x, (_, h)):
      quiet.either(x, a, b, d, n, vs, bs, ws, cs, fa, fb, more, Ro.then.split(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)), us => ds => T.Code(d, n, us, ds), Me.St{ws, cs}, h))

# ALL BUFFERS STAY
def quiet(c: Sh.Code, +w: {Quiet(c) == True{} : Bool}) -> Still(c):
  match c:
    case Sh.Code.end{}:
      +n => +vs => +bs => +ws => +cs => h => quiet.end(vs, bs, ws, cs, h)
    case Sh.Code.set{+i, +e, +d}:
      +n => +vs => +bs => +ws => +cs => h => quiet.set(i, e, d, n, vs, bs, ws, cs, quiet(d, w), Ro.bind.split(U32, Me.St, V.Num(e, n, vs, bs), x => T.Code(d, n, Me.With(U32, vs, i, 0, x), bs), Me.St{ws, cs}, h))
    case Sh.Code.put{+b, +a, +e, +d}:
      K.ff(Still(Sh.Code.put{b, a, e, d}), w)
    case Sh.Code.if{+t, +a, +b, +d}:
      +r = K.and.r(Quiet(a), Quiet(b) && Quiet(d), w)
      +n => +vs => +bs => +ws => +cs => h => quiet.if(t, a, b, d, n, vs, bs, ws, cs, quiet(a, K.and.l(Quiet(a), Quiet(b) && Quiet(d), w)), quiet(b, K.and.l(Quiet(b), Quiet(d), r)), quiet(d, K.and.r(Quiet(b), Quiet(d), r)),
        Ro.bind.split(U32, Me.St, V.Num(t, n, vs, bs), x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)), us => ds => T.Code(d, n, us, ds)), Me.St{ws, cs}, h))
    case Sh.Code.switch{+e, +a, +d}:
      K.ff(Still(Sh.Code.switch{e, a, d}), w)
    case Sh.Code.case{+a, +d}:
      K.ff(Still(Sh.Code.case{a, d}), w)

# A part that only sets variables, and that a computation runs
# ------------------------------------------------------------

def far(c: Bool, +i: U32) -> {Wr.Apart(Bool.pick(U32, c, 0, 1), i, 2, 0) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def misses(ps: V.Cells(), +rs: A.Areas(), +s: U32) -> R.Miss(ps, rs, s, 2, 0):
  match ps:
    case Nil{}:
      Unit{}
    case Con{V.Cell{+r, +q, _}, +rest}:
      (far(A.Area.c(A.Nth(rs, r)), A.Addr(rs, s, r, q)), misses(rest, rs, s))

def Moves(+c: Sh.Code, +d: Sh.Code, +n: U32, +us: V.Facts(), +u1: V.Facts(), +vs: List<&2, U32>, +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32) -> Data:
  K.P2({R.Run(T.Then(c, d), n, us, vs, bs, rs) == R.Run(d, n, u1, vs, bs, rs) : Maybe<&2, Me.St>}, R.Sure(u1, vs, fs, ps, bs, rs, s))

def moves.of(+c: Sh.Code, +d: Sh.Code, +n: U32, +us: V.Facts(), +u1: V.Facts(), +vs: List<&2, U32>, +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +w: {T.Is.whole(c) == True{} : Bool}, +q: {Quiet(c) == True{} : Bool}, x: R.Ends(R.Run(c, n, us, vs, bs, rs), R.State{u1, ps}, vs, fs, bs, rs, s, 2, 0)) -> Moves(c, d, n, us, u1, vs, fs, ps, bs, rs, s):
  match x:
    case (+cs, (+run, (+su, _))):
      +ws = L.Puts(V.Un(us, rs), vs)
      +w1 = L.Puts(V.Un(u1, rs), vs)
      +e = {quiet(c, q)(n)(ws)(bs)(w1)(cs)(run) : {cs == bs : Mm.Buffers}}
      (Equal.trans(Maybe<&2, Me.St>, T.Code(T.Then(c, d), n, ws, bs), T.Goes(T.Code(c, n, ws, bs), d, n), T.Code(d, n, w1, bs), T.then(c, d, n, ws, bs, w),
        (%Equal.sym(Maybe<&2, Me.St>, T.Code(c, n, ws, bs), Some{Me.St{w1, cs}}, run) : {T.Goes(_, d, n) == T.Code(d, n, w1, bs) : Maybe<&2, Me.St>}; %Equal.sym(Mm.Buffers, cs, bs, e) : {T.Code(d, n, w1, _) == T.Code(d, n, w1, bs) : Maybe<&2, Me.St>}; {==})),
        (%e : R.Sure(u1, vs, fs, ps, _, rs, s); su))

def moves(+c: Sh.Code, +d: Sh.Code, +n: U32, +us: V.Facts(), +u1: V.Facts(), +vs: List<&2, U32>, +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +w: {T.Is.whole(c) == True{} : Bool}, +q: {Quiet(c) == True{} : Bool}, h: {R.Go(c, us, fs, ps, rs) == Some{R.State{u1, ps}} : Maybe<&2, R.State>}) ->
    Moves(c, d, n, us, u1, vs, fs, ps, bs, rs, s):
  moves.of(c, d, n, us, u1, vs, fs, ps, bs, rs, s, w, q, R.go(c, n, us, vs, fs, ps, bs, R.State{u1, ps}, rs, s, 2, 0, r, fi, su, misses(ps, rs, s), h))
