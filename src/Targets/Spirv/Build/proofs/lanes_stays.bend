# Code that only loads what is there already
# ==========================================
#
# The state says of a lane that some code would change nothing (L.Stays, L.Holds): each variable has the value that the code gives it. LEMMA stays: so it is after other variables were set and other words were written, when the code
# reads the same words.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Ends() -> Data:
  Maybe<&2, Me.St>

# it does not set i
def Spares(c: Sh.Code, +i: U32) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{j, _, d}:
      Bool.not(U32.is_eq(j, i)) && Spares(d, i)
    case Sh.Code.put{_, _, _, _}:
      False{}
    case Sh.Code.if{_, _, _, _}:
      False{}
    case Sh.Code.switch{_, _, _}:
      False{}
    case Sh.Code.case{_, _}:
      False{}

# it sets variables, each once
def Once(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{+i, _, +d}:
      (Le.Ok(i) && Spares(d, i)) && Once(d)
    case Sh.Code.put{_, _, _, _}:
      False{}
    case Sh.Code.if{_, _, _, _}:
      False{}
    case Sh.Code.switch{_, _, _}:
      False{}
    case Sh.Code.case{_, _}:
      False{}

def Run(+c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Ends():
  Me.Code.run(c, n, 0, 0, vs, bs)

# each variable has its value
def Has(c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  match c:
    case Sh.Code.set{+i, +e, d}:
      Gc.And({Me.Exp.eval(e, n, vs, bs) == Me.At(U32, vs, i, 0) : Mu()}, Has(d, n, vs, bs))
    case _:
      Unit

def none(-A: Data, +x: Me.St, h: {None{} == Some{x} : Ends()}) -> A:
  K.none.some(Me.St, A, x, h)

def kept.of(m: Mu(), +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +j: U32, +i: U32, +ws: Vs(), +cs: Mm.Buffers, +ne: {U32.is_eq(j, i) == False{} : Bool}, h: {Maybe.bind(&2, U32, Me.St, m, x => Me.Code.run(d, n, 0, 0, Me.With(U32, vs, j, 0, x), bs)) == Some{Me.St{ws, cs}} : Ends()},
  r: @+x: U32 -> {Run(d, n, Me.With(U32, vs, j, 0, x), bs) == Some{Me.St{ws, cs}} : Ends()} -> {Me.At(U32, ws, i, 0) == Me.At(U32, Me.With(U32, vs, j, 0, x), i, 0) : Mu()}) -> {Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Mu()}:
  match m:
    case None{}:
      none({Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Mu()}, Me.St{ws, cs}, h)
    case Some{+x}:
      Equal.trans(Mu(), Me.At(U32, ws, i, 0), Me.At(U32, Me.With(U32, vs, j, 0, x), i, 0), Me.At(U32, vs, i, 0), r(x)(h), Le.with.other(vs, j, i, 0, x, ne))

# a variable that it does not set
def kept(c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +i: U32, +ws: Vs(), +cs: Mm.Buffers, +ok: Le.Yes(Spares(c, i)), h: {Run(c, n, vs, bs) == Some{Me.St{ws, cs}} : Ends()}) -> {Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Mu()}:
  match c:
    case Sh.Code.end{}:
      Equal.cong(Me.St, Mu(), x => Me.At(U32, C.St.vs(x), i, 0), Me.St{ws, cs}, Me.St{vs, bs}, Equal.sym(Me.St, Me.St{vs, bs}, Me.St{ws, cs}, K.some.inj(Me.St, Me.St{vs, bs}, Me.St{ws, cs}, h)))
    case Sh.Code.set{+j, +e, +d}:
      kept.of(Me.Exp.eval(e, n, vs, bs), d, n, vs, bs, j, i, ws, cs, K.not.t(U32.is_eq(j, i), K.and.l(Bool.not(U32.is_eq(j, i)), Spares(d, i), ok)), h, +x => g => kept(d, n, Me.With(U32, vs, j, 0, x), bs, i, ws, cs, K.and.r(Bool.not(U32.is_eq(j, i)), Spares(d, i), ok), g))
    case Sh.Code.put{_, _, _, _}:
      K.ff({Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Mu()}, ok)
    case Sh.Code.if{_, _, _, _}:
      K.ff({Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Mu()}, ok)
    case Sh.Code.switch{_, _, _}:
      K.ff({Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Mu()}, ok)
    case Sh.Code.case{_, _}:
      K.ff({Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Mu()}, ok)

# From the run to the values
# --------------------------

def split.some(+x: U32, +i: U32, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +r: Le.Room(vs), +oi: Le.Yes(Le.Ok(i)), +sp: Le.Yes(Spares(d, i)), +h: {Run(d, n, Me.With(U32, vs, i, 0, x), bs) == Some{Me.St{vs, bs}} : Ends()}, more: {Run(d, n, vs, bs) == Some{Me.St{vs, bs}} : Ends()} -> Has(d, n, vs, bs)) ->
  Gc.And({Some{x} == Me.At(U32, vs, i, 0) : Mu()}, Has(d, n, vs, bs)):
  +e = {Equal.trans(Mu(), Me.At(U32, vs, i, 0), Me.At(U32, Me.With(U32, vs, i, 0, x), i, 0), Some{x}, kept(d, n, Me.With(U32, vs, i, 0, x), bs, i, vs, bs, sp, h), Le.with.same(vs, i, 0, x, Le.there(vs, i, r, oi))) : {Me.At(U32, vs, i, 0) == Some{x} : Mu()}}
  (Equal.sym(Mu(), Me.At(U32, vs, i, 0), Some{x}, e), more((%Le.with.self(vs, i, 0, x, e) : {Run(d, n, _, bs) == Some{Me.St{vs, bs}} : Ends()}; h)))

def split.of(m: Mu(), +i: U32, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +r: Le.Room(vs), +oi: Le.Yes(Le.Ok(i)), +sp: Le.Yes(Spares(d, i)), h: {Maybe.bind(&2, U32, Me.St, m, x => Me.Code.run(d, n, 0, 0, Me.With(U32, vs, i, 0, x), bs)) == Some{Me.St{vs, bs}} : Ends()}, more: {Run(d, n, vs, bs) == Some{Me.St{vs, bs}} : Ends()} -> Has(d, n, vs, bs)) ->
  Gc.And({m == Me.At(U32, vs, i, 0) : Mu()}, Has(d, n, vs, bs)):
  match m:
    case None{}:
      none(Gc.And({None{} == Me.At(U32, vs, i, 0) : Mu()}, Has(d, n, vs, bs)), Me.St{vs, bs}, h)
    case Some{+x}:
      split.some(x, i, d, n, vs, bs, r, oi, sp, h, more)

# LEMMA
def split(c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +r: Le.Room(vs), +ok: Le.Yes(Once(c)), h: {Run(c, n, vs, bs) == Some{Me.St{vs, bs}} : Ends()}) -> Has(c, n, vs, bs):
  match c:
    case Sh.Code.end{}:
      Unit{}
    case Sh.Code.set{+i, +e, +d}:
      +a = {K.and.l(Le.Ok(i) && Spares(d, i), Once(d), ok) : Le.Yes(Le.Ok(i) && Spares(d, i))}
      split.of(Me.Exp.eval(e, n, vs, bs), i, d, n, vs, bs, r, K.and.l(Le.Ok(i), Spares(d, i), a), K.and.r(Le.Ok(i), Spares(d, i), a), h, g => split(d, n, vs, bs, r, K.and.r(Le.Ok(i) && Spares(d, i), Once(d), ok), g))
    case Sh.Code.put{+a, +b, +e, +d}:
      K.ff(Has(Sh.Code.put{a, b, e, d}, n, vs, bs), ok)
    case Sh.Code.if{+a, +b, +e, +d}:
      K.ff(Has(Sh.Code.if{a, b, e, d}, n, vs, bs), ok)
    case Sh.Code.switch{+a, +b, +d}:
      K.ff(Has(Sh.Code.switch{a, b, d}, n, vs, bs), ok)
    case Sh.Code.case{+a, +d}:
      K.ff(Has(Sh.Code.case{a, d}, n, vs, bs), ok)

# LEMMA: and back
def join(c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +r: Le.Room(vs), +ok: Le.Yes(Once(c)), h: Has(c, n, vs, bs)) -> {Run(c, n, vs, bs) == Some{Me.St{vs, bs}} : Ends()}:
  match c h:
    case Sh.Code.end{} _:
      {==}
    case Sh.Code.set{+i, +e, +d} Tuple{+a, more}:
      +x = {T.D(vs, i) : U32}
      +hi = {T.held(vs, i, r, K.and.l(Le.Ok(i), Spares(d, i), K.and.l(Le.Ok(i) && Spares(d, i), Once(d), ok))) : {Me.At(U32, vs, i, 0) == Some{x} : Mu()}}
      %Equal.sym(Mu(), Me.Exp.eval(e, n, vs, bs), Some{x}, Equal.trans(Mu(), Me.Exp.eval(e, n, vs, bs), Me.At(U32, vs, i, 0), Some{x}, a, hi)) : {Maybe.bind(&2, U32, Me.St, _, y => Me.Code.run(d, n, 0, 0, Me.With(U32, vs, i, 0, y), bs)) == Some{Me.St{vs, bs}} : Ends()}
      %Equal.sym(Vs(), Me.With(U32, vs, i, 0, x), vs, Le.with.self(vs, i, 0, x, hi)) : {Run(d, n, _, bs) == Some{Me.St{vs, bs}} : Ends()}
      join(d, n, vs, bs, r, K.and.r(Le.Ok(i) && Spares(d, i), Once(d), ok), more)
    case Sh.Code.put{+a, +b, +e, +d} _:
      K.ff({Run(Sh.Code.put{a, b, e, d}, n, vs, bs) == Some{Me.St{vs, bs}} : Ends()}, ok)
    case Sh.Code.if{+a, +b, +e, +d} _:
      K.ff({Run(Sh.Code.if{a, b, e, d}, n, vs, bs) == Some{Me.St{vs, bs}} : Ends()}, ok)
    case Sh.Code.switch{+a, +b, +d} _:
      K.ff({Run(Sh.Code.switch{a, b, d}, n, vs, bs) == Some{Me.St{vs, bs}} : Ends()}, ok)
    case Sh.Code.case{+a, +d} _:
      K.ff({Run(Sh.Code.case{a, d}, n, vs, bs) == Some{Me.St{vs, bs}} : Ends()}, ok)

# Another state
# -------------

# the words that e reads in bs are the same in cs
def Reads(e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  match e:
    case Sh.Exp.at{+b, +x}:
      Gc.And(Reads(x, n, vs, bs, cs), {Maybe.bind(&2, U32, U32, Me.Exp.eval(x, n, vs, bs), j => Me.Read(cs, b, j)) == Maybe.bind(&2, U32, U32, Me.Exp.eval(x, n, vs, bs), j => Me.Read(bs, b, j)) : Mu()})
    case Sh.Exp.op{_, x, y}:
      Gc.And(Reads(x, n, vs, bs, cs), Reads(y, n, vs, bs, cs))
    case Sh.Exp.ones{x}:
      Reads(x, n, vs, bs, cs)
    case Sh.Exp.pick{t, x, y}:
      Gc.And(Reads(t, n, vs, bs, cs), Gc.And(Reads(x, n, vs, bs, cs), Reads(y, n, vs, bs, cs)))
    case _:
      Unit

# it reads none of the variables js
def Far(e: Sh.Exp, +js: Vs()) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      True{}
    case Sh.Exp.var{+i}:
      Bool.not(Bt.Numbers.has(js, i))
    case Sh.Exp.op{_, x, y}:
      Far(x, js) && Far(y, js)
    case Sh.Exp.at{_, x}:
      Far(x, js)
    case Sh.Exp.ones{x}:
      Far(x, js)
    case Sh.Exp.pick{t, x, y}:
      Far(t, js) && (Far(x, js) && Far(y, js))
    case Sh.Exp.lane{}:
      True{}

# the variables of ws are those of vs, but for js
def Like(+vs: Vs(), +ws: Vs(), +js: Vs()) -> Type:
  @+i: U32 -> {Bt.Numbers.has(js, i) == False{} : Bool} -> {Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Mu()}

def like(+vs: Vs(), +ws: Vs(), +js: Vs(), +r: Le.Room(vs), j: J.Sets(vs, ws, js)) -> Like(vs, ws, js):
  (+us, (+e, (+a, +b))) = j
  %Equal.sym(Vs(), ws, Le.Puts(us, vs), e) : Like(vs, _, js)
  Le.but(us, js, vs, r, a, b)

def Same(+e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers) -> Data:
  {Me.Exp.eval(e, n, ws, cs) == Me.Exp.eval(e, n, vs, bs) : Mu()}

def same.op(+o: Sh.Bin, +a: Sh.Exp, +b: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, ha: Same(a, n, vs, bs, ws, cs), hb: Same(b, n, vs, bs, ws, cs)) -> Same(Sh.Exp.op{o, a, b}, n, vs, bs, ws, cs):
  %Equal.sym(Mu(), Me.Exp.eval(a, n, ws, cs), Me.Exp.eval(a, n, vs, bs), ha) : {Maybe.bind(&2, U32, U32, _, +c => Maybe.bind(&2, U32, U32, Me.Exp.eval(b, n, ws, cs), d => Me.Bin.eval(o, c, d))) == Me.Exp.eval(Sh.Exp.op{o, a, b}, n, vs, bs) : Mu()}
  %Equal.sym(Mu(), Me.Exp.eval(b, n, ws, cs), Me.Exp.eval(b, n, vs, bs), hb) : {Maybe.bind(&2, U32, U32, Me.Exp.eval(a, n, vs, bs), +c => Maybe.bind(&2, U32, U32, _, d => Me.Bin.eval(o, c, d))) == Me.Exp.eval(Sh.Exp.op{o, a, b}, n, vs, bs) : Mu()}
  {==}

# it has no ones
def Easy(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      True{}
    case Sh.Exp.var{_}:
      True{}
    case Sh.Exp.op{_, x, y}:
      Easy(x) && Easy(y)
    case Sh.Exp.at{_, x}:
      Easy(x)
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{t, x, y}:
      Easy(t) && (Easy(x) && Easy(y))
    case Sh.Exp.lane{}:
      True{}

def same.pick(+t: Sh.Exp, +a: Sh.Exp, +b: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, ht: Same(t, n, vs, bs, ws, cs), ha: Same(a, n, vs, bs, ws, cs), hb: Same(b, n, vs, bs, ws, cs)) -> Same(Sh.Exp.pick{t, a, b}, n, vs, bs, ws, cs):
  +end = {Me.Exp.eval(Sh.Exp.pick{t, a, b}, n, vs, bs) : Mu()}
  %Equal.sym(Mu(), Me.Exp.eval(t, n, ws, cs), Me.Exp.eval(t, n, vs, bs), ht) : {Maybe.bind(&2, U32, U32, _, +c => Maybe.bind(&2, U32, U32, Me.Exp.eval(a, n, ws, cs), +d => Maybe.bind(&2, U32, U32, Me.Exp.eval(b, n, ws, cs), q => Some{Me.Pick(c, d, q)}))) == end : Mu()}
  %Equal.sym(Mu(), Me.Exp.eval(a, n, ws, cs), Me.Exp.eval(a, n, vs, bs), ha) : {Maybe.bind(&2, U32, U32, Me.Exp.eval(t, n, vs, bs), +c => Maybe.bind(&2, U32, U32, _, +d => Maybe.bind(&2, U32, U32, Me.Exp.eval(b, n, ws, cs), q => Some{Me.Pick(c, d, q)}))) == end : Mu()}
  %Equal.sym(Mu(), Me.Exp.eval(b, n, ws, cs), Me.Exp.eval(b, n, vs, bs), hb) : {Maybe.bind(&2, U32, U32, Me.Exp.eval(t, n, vs, bs), +c => Maybe.bind(&2, U32, U32, Me.Exp.eval(a, n, vs, bs), +d => Maybe.bind(&2, U32, U32, _, q => Some{Me.Pick(c, d, q)}))) == end : Mu()}
  {==}

# LEMMA
def same(e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +j: J.Sets(vs, ws, js), +f: Le.Yes(Far(e, js)), +y: Le.Yes(Easy(e)), rd: Reads(e, n, vs, bs, cs)) -> Same(e, n, vs, bs, ws, cs):
  match e rd:
    case Sh.Exp.k{+x} _:
      {==}
    case Sh.Exp.var{+i} _:
      like(vs, ws, js, r, j)(i)(K.not.t(Bt.Numbers.has(js, i), f))
    case Sh.Exp.op{+o, +a, +b} Tuple{ra, rb}:
      same.op(o, a, b, n, vs, bs, ws, cs, same(a, n, vs, bs, ws, cs, js, r, j, K.and.l(Far(a, js), Far(b, js), f), K.and.l(Easy(a), Easy(b), y), ra), same(b, n, vs, bs, ws, cs, js, r, j, K.and.r(Far(a, js), Far(b, js), f), K.and.r(Easy(a), Easy(b), y), rb))
    case Sh.Exp.at{+b, +a} Tuple{ra, w}:
      %Equal.sym(Mu(), Me.Exp.eval(a, n, ws, cs), Me.Exp.eval(a, n, vs, bs), same(a, n, vs, bs, ws, cs, js, r, j, f, y, ra)) : {Maybe.bind(&2, U32, U32, _, i => Me.Read(cs, b, i)) == Me.Exp.eval(Sh.Exp.at{b, a}, n, vs, bs) : Mu()}
      w
    case Sh.Exp.ones{+a} _:
      K.ff(Same(Sh.Exp.ones{a}, n, vs, bs, ws, cs), y)
    case Sh.Exp.pick{+t, +a, +b} Tuple{rt, Tuple{ra, rb}}:
      +f2 = {K.and.r(Far(t, js), Far(a, js) && Far(b, js), f) : Le.Yes(Far(a, js) && Far(b, js))}
      +y2 = {K.and.r(Easy(t), Easy(a) && Easy(b), y) : Le.Yes(Easy(a) && Easy(b))}
      same.pick(t, a, b, n, vs, bs, ws, cs, same(t, n, vs, bs, ws, cs, js, r, j, K.and.l(Far(t, js), Far(a, js) && Far(b, js), f), K.and.l(Easy(t), Easy(a) && Easy(b), y), rt),
        same(a, n, vs, bs, ws, cs, js, r, j, K.and.l(Far(a, js), Far(b, js), f2), K.and.l(Easy(a), Easy(b), y2), ra), same(b, n, vs, bs, ws, cs, js, r, j, K.and.r(Far(a, js), Far(b, js), f2), K.and.r(Easy(a), Easy(b), y2), rb))
    case Sh.Exp.lane{} _:
      {==}

# the code reads and sets none of js, and reads the same words
def Clear(c: Sh.Code, +js: Vs()) -> Bool:
  match c:
    case Sh.Code.set{+i, +e, d}:
      (Bool.not(Bt.Numbers.has(js, i)) && (Far(e, js) && Easy(e))) && Clear(d, js)
    case _:
      True{}

def Reads.all(c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  match c:
    case Sh.Code.set{_, +e, d}:
      Gc.And(Reads(e, n, vs, bs, cs), Reads.all(d, n, vs, bs, cs))
    case _:
      Unit

def move(c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +j: J.Sets(vs, ws, js), +f: Le.Yes(Clear(c, js)), rd: Reads.all(c, n, vs, bs, cs), h: Has(c, n, vs, bs)) -> Has(c, n, ws, cs):
  match c rd h:
    case Sh.Code.set{+i, +e, +d} Tuple{+re, more} Tuple{+a, rest}:
      +a1 = {K.and.l(Bool.not(Bt.Numbers.has(js, i)) && (Far(e, js) && Easy(e)), Clear(d, js), f) : Le.Yes(Bool.not(Bt.Numbers.has(js, i)) && (Far(e, js) && Easy(e)))}
      +a2 = {K.and.r(Bool.not(Bt.Numbers.has(js, i)), Far(e, js) && Easy(e), a1) : Le.Yes(Far(e, js) && Easy(e))}
      (Equal.trans(Mu(), Me.Exp.eval(e, n, ws, cs), Me.Exp.eval(e, n, vs, bs), Me.At(U32, ws, i, 0), same(e, n, vs, bs, ws, cs, js, r, j, K.and.l(Far(e, js), Easy(e), a2), K.and.r(Far(e, js), Easy(e), a2), re),
          Equal.trans(Mu(), Me.Exp.eval(e, n, vs, bs), Me.At(U32, vs, i, 0), Me.At(U32, ws, i, 0), a, Equal.sym(Mu(), Me.At(U32, ws, i, 0), Me.At(U32, vs, i, 0), like(vs, ws, js, r, j)(i)(K.not.t(Bt.Numbers.has(js, i), K.and.l(Bool.not(Bt.Numbers.has(js, i)), Far(e, js) && Easy(e), a1)))))),
        move(d, n, vs, bs, ws, cs, js, r, j, K.and.r(Bool.not(Bt.Numbers.has(js, i)) && (Far(e, js) && Easy(e)), Clear(d, js), f), more, rest))
    case Sh.Code.end{} _ _:
      Unit{}
    case Sh.Code.put{+a, +b, +e, +d} _ _:
      Unit{}
    case Sh.Code.if{+a, +b, +e, +d} _ _:
      Unit{}
    case Sh.Code.switch{+a, +b, +d} _ _:
      Unit{}
    case Sh.Code.case{+a, +d} _ _:
      Unit{}

# LEMMA
def stays(+c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +ok: Le.Yes(Once(c)), +f: Le.Yes(Clear(c, js)), rd: Reads.all(c, n, vs, bs, cs), h: {Run(c, n, vs, bs) == Some{Me.St{vs, bs}} : Ends()}) ->
  {Run(c, n, ws, cs) == Some{Me.St{ws, cs}} : Ends()}:
  join(c, n, ws, cs, r2, ok, move(c, n, vs, bs, ws, cs, js, r, j, f, rd, split(c, n, vs, bs, r, ok, h)))
