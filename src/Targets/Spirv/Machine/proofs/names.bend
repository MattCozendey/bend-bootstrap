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

import ./spares.bend as Sp

# A code does not change a variable that it does not set
# ======================================================

# no part of c sets the variable k, and c has no switch
def Never(c: Sh.Code, +k: U32) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{i, _, d}:
      Bool.not(U32.is_eq(i, k)) && Never(d, k)
    case Sh.Code.put{_, _, _, d}:
      Never(d, k)
    case Sh.Code.if{_, a, b, d}:
      Never(a, k) && (Never(b, k) && Never(d, k))
    case Sh.Code.switch{_, _, _}:
      False{}
    case Sh.Code.case{_, _}:
      False{}

def Same(+c: Sh.Code, +k: U32) -> Type:
  @+n: U32 -> @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+ws: List<&2, U32> -> @+cs: Mm.Buffers -> {T.Code(c, n, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>} -> {Me.At(U32, ws, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}

def Vars.of(x: Me.St) -> List<&2, U32>:
  match x:
    case Me.St{vs, _}:
      vs

def after.end(+vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, +k: U32, h: {Some{Me.St{vs, bs}} == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> {Me.At(U32, ws, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}:
  %Equal.cong(Me.St, List<&2, U32>, x => Vars.of(x), Me.St{vs, bs}, Me.St{ws, cs}, K.some.inj(Me.St, Me.St{vs, bs}, Me.St{ws, cs}, h)) : {Me.At(U32, _, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}
  {==}

def after.set(+i: U32, +e: Sh.Exp, +d: Sh.Code, +k: U32, +ne: {U32.is_eq(i, k) == False{} : Bool}, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, more: Same(d, k), s: Sigma<U32, x => {V.Num(e, n, vs, bs) == Some{x} : Maybe<&2, U32>} & {T.Code(d, n, Me.With(U32, vs, i, 0, x), bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> {Me.At(U32, ws, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}:
  match s:
    case (+x, (_, h)):
      Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, k, 0), Me.At(U32, Me.With(U32, vs, i, 0, x), k, 0), Me.At(U32, vs, k, 0), more(n)(Me.With(U32, vs, i, 0, x))(bs)(ws)(cs)(h), L.with.other(vs, i, k, 0, x, ne))

def after.write(+b: U32, +i: U32, +x: U32, +d: Sh.Code, +k: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, more: Same(d, k), s: Sigma<Mm.Buffers, ds => {Me.Write(bs, b, i, x) == Some{ds} : Maybe<&2, Mm.Buffers>} & {T.Code(d, n, vs, ds) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> {Me.At(U32, ws, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}:
  match s:
    case (+ds, (_, h)):
      more(n)(vs)(ds)(ws)(cs)(h)

def after.value(+b: U32, +i: U32, +e: Sh.Exp, +d: Sh.Code, +k: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, more: Same(d, k), s: Sigma<U32, x => {V.Num(e, n, vs, bs) == Some{x} : Maybe<&2, U32>} & {Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => T.Code(d, n, vs, ds)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> {Me.At(U32, ws, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}:
  match s:
    case (+x, (_, h)):
      after.write(b, i, x, d, k, n, vs, bs, ws, cs, more, Ro.bind.split(Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => T.Code(d, n, vs, ds), Me.St{ws, cs}, h))

def after.place(+b: U32, +e: Sh.Exp, +d: Sh.Code, +k: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, +m: Maybe<&2, U32>, more: Same(d, k),
    s: Sigma<U32, i => {m == Some{i} : Maybe<&2, U32>} & {Maybe.bind(&2, U32, Me.St, V.Num(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => T.Code(d, n, vs, ds))) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> {Me.At(U32, ws, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}:
  match s:
    case (+i, (_, h)):
      after.value(b, i, e, d, k, n, vs, bs, ws, cs, more, Ro.bind.split(U32, Me.St, V.Num(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => T.Code(d, n, vs, ds)), Me.St{ws, cs}, h))

def either(q: Bool, +a: Sh.Code, +b: Sh.Code, +k: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +us: List<&2, U32>, +ds: Mm.Buffers, fa: Same(a, k), fb: Same(b, k), h: {Bool.pick(Maybe<&2, Me.St>, q, T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}) -> {Me.At(U32, us, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}:
  match q:
    case True{}:
      fa(n)(vs)(bs)(us)(ds)(h)
    case False{}:
      fb(n)(vs)(bs)(us)(ds)(h)

def after.either(+x: U32, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, fa: Same(a, k), fb: Same(b, k), more: Same(d, k),
    s: Sigma<List<&2, U32>, us => Sigma<Mm.Buffers, ds => {Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>} & {T.Code(d, n, us, ds) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>>) -> {Me.At(U32, ws, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}:
  match s:
    case (+us, (+ds, (h1, h2))):
      Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, k, 0), Me.At(U32, us, k, 0), Me.At(U32, vs, k, 0), more(n)(us)(ds)(ws)(cs)(h2), either(U32.is_ne(x, 0), a, b, k, n, vs, bs, us, ds, fa, fb, h1))

def after.if(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, fa: Same(a, k), fb: Same(b, k), more: Same(d, k),
    s: Sigma<U32, x => {V.Num(t, n, vs, bs) == Some{x} : Maybe<&2, U32>} & {Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)), us => ds => T.Code(d, n, us, ds)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) -> {Me.At(U32, ws, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}:
  match s:
    case (+x, (_, h)):
      after.either(x, a, b, d, k, n, vs, bs, ws, cs, fa, fb, more, Ro.then.split(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)), us => ds => T.Code(d, n, us, ds), Me.St{ws, cs}, h))

# THE VARIABLE k STAYS
def names(c: Sh.Code, +k: U32, +w: {Never(c, k) == True{} : Bool}) -> Same(c, k):
  match c:
    case Sh.Code.end{}:
      +n => +vs => +bs => +ws => +cs => h => after.end(vs, bs, ws, cs, k, h)
    case Sh.Code.set{+i, +e, +d}:
      +n => +vs => +bs => +ws => +cs => h => after.set(i, e, d, k, K.not.t(U32.is_eq(i, k), K.and.l(Bool.not(U32.is_eq(i, k)), Never(d, k), w)), n, vs, bs, ws, cs, names(d, k, K.and.r(Bool.not(U32.is_eq(i, k)), Never(d, k), w)), Ro.bind.split(U32, Me.St, V.Num(e, n, vs, bs), x => T.Code(d, n, Me.With(U32, vs, i, 0, x), bs), Me.St{ws, cs}, h))
    case Sh.Code.put{+b, +a, +e, +d}:
      +n => +vs => +bs => +ws => +cs => h => after.place(b, e, d, k, n, vs, bs, ws, cs, V.At(b, a, n, vs, bs), names(d, k, w),
        Ro.bind.split(U32, Me.St, V.At(b, a, n, vs, bs), i => Maybe.bind(&2, U32, Me.St, V.Num(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => T.Code(d, n, vs, ds))), Me.St{ws, cs}, h))
    case Sh.Code.if{+t, +a, +b, +d}:
      +r = K.and.r(Never(a, k), Never(b, k) && Never(d, k), w)
      +n => +vs => +bs => +ws => +cs => h => after.if(t, a, b, d, k, n, vs, bs, ws, cs, names(a, k, K.and.l(Never(a, k), Never(b, k) && Never(d, k), w)), names(b, k, K.and.l(Never(b, k), Never(d, k), r)), names(d, k, K.and.r(Never(b, k), Never(d, k), r)),
        Ro.bind.split(U32, Me.St, V.Num(t, n, vs, bs), x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), T.Code(a, n, vs, bs), T.Code(b, n, vs, bs)), us => ds => T.Code(d, n, us, ds)), Me.St{ws, cs}, h))
    case Sh.Code.switch{+e, +a, +d}:
      K.ff(Same(Sh.Code.switch{e, a, d}, k), w)
    case Sh.Code.case{+a, +d}:
      K.ff(Same(Sh.Code.case{a, d}, k), w)

# Code of assignments, run once more
# ----------------------------------

# only assignments. As the shader has it, with its slice in it
def Row(c: Sh.Code, +k: U32) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{i, _, d}:
      Bool.not(U32.is_eq(i, k)) && Row(d, k)
    case Sh.Code.put{_, _, _, _}:
      False{}
    case Sh.Code.if{_, _, _, _}:
      False{}
    case Sh.Code.switch{_, _, _}:
      False{}
    case Sh.Code.case{_, _}:
      False{}

def row.next(+i: U32, +d: Sh.Code, +k: U32, +ne: {U32.is_eq(i, k) == False{} : Bool}, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, +m: Maybe<&2, U32>, s: Sigma<U32, x => {m == Some{x} : Maybe<&2, U32>} & {Me.Code.run(d, n, 0, 0, Me.With(U32, vs, i, 0, x), bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>,
    more: @+us: List<&2, U32> -> {Me.Code.run(d, n, 0, 0, us, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>} -> {Me.At(U32, ws, k, 0) == Me.At(U32, us, k, 0) : Maybe<&2, U32>}) -> {Me.At(U32, ws, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}:
  match s:
    case (+x, (_, h)):
      Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, k, 0), Me.At(U32, Me.With(U32, vs, i, 0, x), k, 0), Me.At(U32, vs, k, 0), more(Me.With(U32, vs, i, 0, x))(h), L.with.other(vs, i, k, 0, x, ne))

def row(c: Sh.Code, +k: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, +w: {Row(c, k) == True{} : Bool}, h: {Me.Code.run(c, n, 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> {Me.At(U32, ws, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}:
  match c:
    case Sh.Code.end{}:
      after.end(vs, bs, ws, cs, k, h)
    case Sh.Code.set{+i, +e, +d}:
      row.next(i, d, k, K.not.t(U32.is_eq(i, k), K.and.l(Bool.not(U32.is_eq(i, k)), Row(d, k), w)), n, vs, bs, ws, cs, Me.Exp.eval(e, n, vs, bs), Ro.bind.split(U32, Me.St, Me.Exp.eval(e, n, vs, bs), x => Me.Code.run(d, n, 0, 0, Me.With(U32, vs, i, 0, x), bs), Me.St{ws, cs}, h),
        +us => g => row(d, k, n, us, bs, ws, cs, K.and.r(Bool.not(U32.is_eq(i, k)), Row(d, k), w), g))
    case Sh.Code.put{+b, +a, +e, +d}:
      K.ff({Me.At(U32, ws, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}, w)
    case Sh.Code.if{+t, +a, +b, +d}:
      K.ff({Me.At(U32, ws, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}, w)
    case Sh.Code.switch{+e, +a, +d}:
      K.ff({Me.At(U32, ws, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}, w)
    case Sh.Code.case{+a, +d}:
      K.ff({Me.At(U32, ws, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}, w)

# c changes nothing
def Again(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers) -> Data:
  {Me.Code.run(c, n, 0, 0, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}

# the variable i has the value of e already, and the rest of the code changes nothing either
def First(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers) -> Data:
  Sigma<&2, &2, U32, x => K.P2({Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}, K.P2(Bt.Vars.has(vs, i, x), Again(d, n, vs, bs)))>

def first.of(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +w: {Row(d, i) == True{} : Bool}, +t: L.There(vs, i), s: Sigma<U32, x => {Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>} & {Me.Code.run(d, n, 0, 0, Me.With(U32, vs, i, 0, x), bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}>) -> First(i, e, d, n, vs, bs):
  match s:
    case (+x, (a, +h)):
      +us = Me.With(U32, vs, i, 0, x)
      +hv = {Equal.trans(Maybe<&2, U32>, Me.At(U32, vs, i, 0), Me.At(U32, us, i, 0), Some{x}, row(d, i, n, us, bs, vs, bs, w, h), L.with.same(vs, i, 0, x, t)) : Bt.Vars.has(vs, i, x)}
      (x, (a, (hv, (%L.with.self(vs, i, 0, x, hv) : {Me.Code.run(d, n, 0, 0, _, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}; h))))

# THE FIRST ASSIGNMENT OF A ROW THAT CHANGES NOTHING
def first(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +w: {Row(d, i) == True{} : Bool}, +t: L.There(vs, i), h: Again(Sh.Code.set{i, e, d}, n, vs, bs)) -> First(i, e, d, n, vs, bs):
  first.of(i, e, d, n, vs, bs, w, t, Ro.bind.split(U32, Me.St, Me.Exp.eval(e, n, vs, bs), x => Me.Code.run(d, n, 0, 0, Me.With(U32, vs, i, 0, x), bs), Me.St{vs, bs}, h))
