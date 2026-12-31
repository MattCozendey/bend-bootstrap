import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./areas_eval.bend as V
import ../../Shader/impl.bend as Sh
import ../../../../Shared/proofs/kit.bend as K
import ./rooms.bend as Ro
import ./areas_then.bend as T

import ./sizes.bend as Sz
import ./lets.bend as L
import ../group.bend as G
import ./board_text.bend as Bt
import ./bulk_slide.bend as Bs

# A code does not change how many variables there are
# ==================================================

def Same(+c: Sh.Code) -> Type:
  @+n: U32 -> @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+ws: List<&2, U32> -> @+cs: Mm.Buffers -> {T.Code(c, n, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>} -> {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}

def St.vars(s: Me.St) -> List<&2, U32>:
  match s:
    case Me.St{vs, _}:
      vs

def len.if(b: Bool, +y: U32, +rest: List<&2, U32>, +x: U32, +n: List<&2, U32>, e: {List.length(&2, U32, n) == List.length(&2, U32, rest) : Nat}) -> {List.length(&2, U32, Bool.pick(List<&2, U32>, b, Con{x, rest}, Con{y, n})) == 1n+List.length(&2, U32, rest) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Nat, Nat, a => 1n+a, List.length(&2, U32, n), List.length(&2, U32, rest), e)

def with(vs: List<&2, U32>, +i: U32, +j: U32, +x: U32) -> {List.length(&2, U32, Me.With(U32, vs, i, j, x)) == List.length(&2, U32, vs) : Nat}:
  match vs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      len.if(U32.is_eq(j, i), y, rest, x, Me.With(U32, rest, i, U32.inc(j), x), with(rest, i, U32.inc(j), x))

def after.end(+vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, h: {Some{Me.St{vs, bs}} == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}:
  %Equal.cong(Me.St, List<&2, U32>, x => St.vars(x), Me.St{vs, bs}, Me.St{ws, cs}, K.some.inj(Me.St, Me.St{vs, bs}, Me.St{ws, cs}, h)) : {List.length(&2, U32, _) == List.length(&2, U32, vs) : Nat}
  {==}

def after.set(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, more: Same(d), s: Sigma<U32, x => {V.Num(e, n, vs, bs) == Some{x} : Maybe<&2, U32>} & {T.Code(d, n, Me.With(U32, vs, i, 0, x), bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}:
  match s:
    case (+x, (_, h)):
      Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, Me.With(U32, vs, i, 0, x)), List.length(&2, U32, vs), more(n)(Me.With(U32, vs, i, 0, x))(bs)(ws)(cs)(h), with(vs, i, 0, x))

def after.write(+b: U32, +i: U32, +x: U32, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, more: Same(d), s: Sigma<Mm.Buffers, ds => {Me.Write(bs, b, i, x) == Some{ds} : Maybe<&2, Mm.Buffers>} & {T.Code(d, n, vs, ds) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}:
  match s:
    case (+ds, (_, h)):
      more(n)(vs)(ds)(ws)(cs)(h)

def after.value(+b: U32, +i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, more: Same(d), s: Sigma<U32, x => {V.Num(e, n, vs, bs) == Some{x} : Maybe<&2, U32>} & {Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => T.Code(d, n, vs, ds)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}:
  match s:
    case (+x, (_, h)):
      after.write(b, i, x, d, n, vs, bs, ws, cs, more, Ro.bind.split(Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => T.Code(d, n, vs, ds), Me.St{ws, cs}, h))

def after.place(+b: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, +m: Maybe<&2, U32>, more: Same(d),
    s: Sigma<U32, i => {m == Some{i} : Maybe<&2, U32>} & {Maybe.bind(&2, U32, Me.St, V.Num(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => T.Code(d, n, vs, ds))) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}:
  match s:
    case (+i, (_, h)):
      after.value(b, i, e, d, n, vs, bs, ws, cs, more, Ro.bind.split(U32, Me.St, V.Num(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => T.Code(d, n, vs, ds)), Me.St{ws, cs}, h))

def either(q: Bool, +a: Sh.Code, +b: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +us: List<&2, U32>, +ds: Mm.Buffers, fa: Same(a), fb: Same(b), h: {Bool.pick(Maybe<&2, Me.St>, q, T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}) -> {List.length(&2, U32, us) == List.length(&2, U32, vs) : Nat}:
  match q:
    case True{}:
      fa(n)(vs)(bs)(us)(ds)(h)
    case False{}:
      fb(n)(vs)(bs)(us)(ds)(h)

def after.either(+x: U32, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, fa: Same(a), fb: Same(b), more: Same(d),
    s: Sigma<List<&2, U32>, us => Sigma<Mm.Buffers, ds => {Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>} & {T.Code(d, n, us, ds) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>>) -> {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}:
  match s:
    case (+us, (+ds, (h1, h2))):
      Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, us), List.length(&2, U32, vs), more(n)(us)(ds)(ws)(cs)(h2), either(U32.is_ne(x, 0), a, b, n, vs, bs, us, ds, fa, fb, h1))

def after.if(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, fa: Same(a), fb: Same(b), more: Same(d),
    s: Sigma<U32, x => {V.Num(t, n, vs, bs) == Some{x} : Maybe<&2, U32>} & {Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)), us => ds => T.Code(d, n, us, ds)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}:
  match s:
    case (+x, (_, h)):
      after.either(x, a, b, d, n, vs, bs, ws, cs, fa, fb, more, Ro.then.split(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)), us => ds => T.Code(d, n, us, ds), Me.St{ws, cs}, h))

# AS MANY VARIABLES AS BEFORE
def lens(c: Sh.Code, +w: {Sz.Plain(c) == True{} : Bool}) -> Same(c):
  match c:
    case Sh.Code.end{}:
      +n => +vs => +bs => +ws => +cs => h => after.end(vs, bs, ws, cs, h)
    case Sh.Code.set{+i, +e, +d}:
      +n => +vs => +bs => +ws => +cs => h => after.set(i, e, d, n, vs, bs, ws, cs, lens(d, w), Ro.bind.split(U32, Me.St, V.Num(e, n, vs, bs), x => T.Code(d, n, Me.With(U32, vs, i, 0, x), bs), Me.St{ws, cs}, h))
    case Sh.Code.put{+b, +a, +e, +d}:
      +n => +vs => +bs => +ws => +cs => h => after.place(b, e, d, n, vs, bs, ws, cs, V.At(b, a, n, vs, bs), lens(d, w),
        Ro.bind.split(U32, Me.St, V.At(b, a, n, vs, bs), i => Maybe.bind(&2, U32, Me.St, V.Num(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => T.Code(d, n, vs, ds))), Me.St{ws, cs}, h))
    case Sh.Code.if{+t, +a, +b, +d}:
      +r = K.and.r(Sz.Plain(a), Sz.Plain(b) && Sz.Plain(d), w)
      +n => +vs => +bs => +ws => +cs => h => after.if(t, a, b, d, n, vs, bs, ws, cs, lens(a, K.and.l(Sz.Plain(a), Sz.Plain(b) && Sz.Plain(d), w)), lens(b, K.and.l(Sz.Plain(b), Sz.Plain(d), r)), lens(d, K.and.r(Sz.Plain(b), Sz.Plain(d), r)),
        Ro.bind.split(U32, Me.St, V.Num(t, n, vs, bs), x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)), us => ds => T.Code(d, n, us, ds)), Me.St{ws, cs}, h))
    case Sh.Code.switch{+e, +a, +d}:
      K.ff(Same(Sh.Code.switch{e, a, d}), w)
    case Sh.Code.case{+a, +d}:
      K.ff(Same(Sh.Code.case{a, d}), w)

# As many variables as the shader has are enough for it
# -----------------------------------------------------

def next(k: Nat, +j: U32) -> {Bs.inc(k, U32.inc(j)) == U32.inc(Bs.inc(k, j)) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      next(p, U32.inc(j))

def some(m: Maybe<&2, U32>, h: Sigma<&2, &2, U32, a => {m == Some{a} : Maybe<&2, U32>}>) -> L.Yes(Maybe.is_some(&2, U32, m)):
  match h:
    case (+a, e):
      %Equal.sym(Maybe<&2, U32>, m, Some{a}, e) : L.Yes(Maybe.is_some(&2, U32, _))
      {==}

# the n variables from the number k on
def there(n: Nat, +k: Nat, +vs: List<&2, U32>, +h: {Nat.is_le(Nat.add(n, k), List.length(&2, U32, vs)) == True{} : Bool}) -> L.Yes(Bt.Vars.there(n, Bs.inc(k, 0), vs)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +m = List.length(&2, U32, vs)
      +lt = K.le.lt(k, m, K.le.trans(1n+k, 1n+Nat.add(p, k), m, K.le.right(p, k), h))
      K.and.i(Maybe.is_some(&2, U32, Me.At(U32, vs, Bs.inc(k, 0), 0)), Bt.Vars.there(p, U32.inc(Bs.inc(k, 0)), vs), some(Me.At(U32, vs, Bs.inc(k, 0), 0), Bs.there(k, vs, 0, lt)),
        (%next(k, 0) : L.Yes(Bt.Vars.there(p, _, vs)); there(p, 1n+k, vs, (%Equal.sym(Nat, Nat.add(p, 1n+k), 1n+Nat.add(p, k), K.add.succ(p, k)) : {Nat.is_le(_, m) == True{} : Bool}; h))))

def Enough(+vs: List<&2, U32>) -> Data:
  {Nat.is_le(U32.to_nat(G.Vars()), List.length(&2, U32, vs)) == True{} : Bool}

def room(+vs: List<&2, U32>, +h: Enough(vs)) -> L.Room(vs):
  there(U32.to_nat(G.Vars()), 0n, vs, h)
