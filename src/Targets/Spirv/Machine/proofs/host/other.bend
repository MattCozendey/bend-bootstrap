import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/u32.bend as U
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/meaning.bend as Me
import ../../../Shader/proofs/exp.bend as X
import ../../../Shader/proofs/code.bend as C
import ../../impl.bend as Ma
import ../run.bend as R
import ../slice.bend as Sc
import ../turn_same.bend as Ts
import ./quiet.bend as Qu

# After a turn that makes no cell
# ===============================
#
# A turn reads the word of its operation into Code, leaves the low 8 bits of it there, and sets Code no more. So after a turn at another operation (./quiet.bend) Code has not the number of
# the one that makes a cell.

def Mask() -> Sh.Exp:
  Ma.And(Ma.V(Ma.Code()), Ma.K(255))

# c sets Code once, on each way through it
def Once(c: Sh.Code) -> Data:
  match c:
    case Sh.Code.set{x, e, +d}:
      Bool.pick(Data, U32.is_eq(x, Ma.Code()), K.P2({e == Mask() : Sh.Exp}, Ts.Yes(Ts.Code.keeps(d, Ma.Code()))), Once(d))
    case Sh.Code.put{_, _, _, d}:
      Once(d)
    case Sh.Code.if{_, a, b, d}:
      K.P2(Ts.Yes(Ts.Code.keeps(a, Ma.Code())), K.P2(Ts.Yes(Ts.Code.keeps(b, Ma.Code())), Once(d)))
    case Sh.Code.switch{_, cs, d}:
      K.P2(Ts.Yes(Ts.Code.keeps(cs, Ma.Code())), Once(d))
    case Sh.Code.end{}:
      Empty
    case Sh.Code.case{_, _}:
      Empty

# x is not the number of the operation
def Not(x: Maybe<&2, U32>) -> Bool:
  match x:
    case Some{n}:
      Bool.not(U32.is_eq(n, Ma.Op.number(Ma.Op.new{})))
    case None{}:
      True{}

# nor are its low 8 bits
def Low(vs: List<&2, U32>) -> Data:
  {Qu.Word.other(Me.At(U32, vs, Ma.Code(), 0)) == True{} : Bool}

def After(s: Me.St) -> Data:
  {Not(Me.At(U32, Ts.St.vs(s), Ma.Code(), 0)) == True{} : Bool}

# a word of xs that was written is x, when xs has it
def with.same.if(a: Bool, +y: U32, +rest: List<&2, U32>, +i: U32, +j: U32, +x: U32, +ea: {U32.is_eq(j, i) == a : Bool}, h: {Not(Some{x}) == True{} : Bool}, r: {Not(Me.At(U32, Me.With(U32, rest, i, U32.inc(j), x), i, U32.inc(j))) == True{} : Bool}) ->
  {Not(Me.At(U32, Bool.pick(List<&2, U32>, a, Con{x, rest}, Con{y, Me.With(U32, rest, i, U32.inc(j), x)}), i, j)) == True{} : Bool}:
  match a:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(j, i), True{}, ea) : {Not(Bool.pick(Maybe<&2, U32>, _, Some{x}, Me.At(U32, rest, i, U32.inc(j)))) == True{} : Bool}
      h
    case False{}:
      %Equal.sym(Bool, U32.is_eq(j, i), False{}, ea) : {Not(Bool.pick(Maybe<&2, U32>, _, Some{y}, Me.At(U32, Me.With(U32, rest, i, U32.inc(j), x), i, U32.inc(j)))) == True{} : Bool}
      r

def with.same(xs: List<&2, U32>, +i: U32, +j: U32, +x: U32, +h: {Not(Some{x}) == True{} : Bool}) -> {Not(Me.At(U32, Me.With(U32, xs, i, j, x), i, j)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      with.same.if(U32.is_eq(j, i), y, rest, i, j, x, {==}, h, with.same(rest, i, U32.inc(j), x, h))

def masked(a: Maybe<&2, U32>, +y: U32, p: {Qu.Word.other(a) == True{} : Bool}, e: {Maybe.bind(&2, U32, U32, a, +n => Maybe.bind(&2, U32, U32, Some{255}, b => Me.Bin.eval(Sh.Bin.and{}, n, b))) == Some{y} : Maybe<&2, U32>}) -> {Not(Some{y}) == True{} : Bool}:
  match a:
    case Some{+n}:
      %K.some.inj(U32, U32.and(n, 255), y, e) : {Not(Some{_}) == True{} : Bool}
      p
    case None{}:
      K.none.some(U32, {Not(Some{y}) == True{} : Bool}, y, e)

def moved(+a: Maybe<&2, U32>, +b: Maybe<&2, U32>, e: {a == b : Maybe<&2, U32>}, p: {Qu.Word.other(b) == True{} : Bool}) -> {Qu.Word.other(a) == True{} : Bool}:
  %Equal.sym(Maybe<&2, U32>, a, b, e) : {Qu.Word.other(_) == True{} : Bool}
  p

def set.of(b: Bool, +x: U32, +e: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +y: U32, +s: Me.St, +eb: {U32.is_eq(x, Ma.Code()) == b : Bool},
  ok: Bool.pick(Data, b, K.P2({e == Mask() : Sh.Exp}, Ts.Yes(Ts.Code.keeps(d, Ma.Code()))), Once(d)), p: Low(vs), +ev: {Me.Exp.eval(e, 0, vs, v) == Some{y} : Maybe<&2, U32>}, +run: {R.Run(d, k, i, Me.With(U32, vs, x, 0, y), v) == Some{s} : R.End()},
  ih: Once(d) -> Low(Me.With(U32, vs, x, 0, y)) -> After(s)) -> After(s):
  match b ok:
    case True{} Tuple{+em, +kp}:
      +ex = U.u32.eq(x, Ma.Code(), eb)
      %Equal.sym(Maybe<&2, U32>, Me.At(U32, Ts.St.vs(s), Ma.Code(), 0), Me.At(U32, Me.With(U32, vs, x, 0, y), Ma.Code(), 0), Ts.stays(d, k, i, Ma.Code(), Me.With(U32, vs, x, 0, y), v, s, kp, run)) : {Not(_) == True{} : Bool}
      %Equal.sym(U32, x, Ma.Code(), ex) : {Not(Me.At(U32, Me.With(U32, vs, _, 0, y), Ma.Code(), 0)) == True{} : Bool}
      with.same(vs, Ma.Code(), 0, y, masked(Me.At(U32, vs, Ma.Code(), 0), y, p, (%em : {Me.Exp.eval(_, 0, vs, v) == Some{y} : Maybe<&2, U32>}; ev)))
    case False{} o:
      ih(o)(moved(Me.At(U32, Me.With(U32, vs, x, 0, y), Ma.Code(), 0), Me.At(U32, vs, Ma.Code(), 0), Sc.with.other(vs, x, 0, y, Ma.Code(), eb), p))

def once(c: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +s: Me.St, ok: Once(c), +p: Low(vs), +run: {R.Run(c, k, i, vs, v) == Some{s} : R.End()}) -> After(s):
  match c ok:
    case Sh.Code.end{} o:
      Empty.absurd(After(s), o)
    case Sh.Code.case{+a, +rest} o:
      Empty.absurd(After(s), o)
    case Sh.Code.set{+x, +e, +d} +o:
      X.given(U32, Me.St, After(s), Me.Exp.eval(e, 0, vs, v), y => R.Run(d, k, i, Me.With(U32, vs, x, 0, y), v), s, run, +y => +h => +r =>
        set.of(U32.is_eq(x, Ma.Code()), x, e, d, k, i, vs, v, y, s, {==}, o, p, h, r, o2 => +p2 => once(d, k, i, Me.With(U32, vs, x, 0, y), v, s, o2, p2, r)))
    case Sh.Code.put{+b, +a, +e, +d} +o:
      X.given(U32, Me.St, After(s), Me.Exp.eval(a, 0, vs, v), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => R.Run(d, k, i, vs, cs))), s, run, j => _ => r =>
        X.given(U32, Me.St, After(s), Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => R.Run(d, k, i, vs, cs)), s, r, x => _ => r2 =>
          X.given(Mm.Buffers, Me.St, After(s), Me.Write(v, b, j, x), cs => R.Run(d, k, i, vs, cs), s, r2, cs => _ => r3 => once(d, k, i, vs, cs, s, o, p, r3))))
    case Sh.Code.if{+t, +a, +b, +d} Tuple{+oa, Tuple{+ob, +od}}:
      X.given(U32, Me.St, After(s), Me.Exp.eval(t, 0, vs, v), z => R.Then(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), d, k, i), s, run, z => _ => r =>
        C.ran(After(s), Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => ds => R.Run(d, k, i, ws, ds), s, r, ws => u => h => r2 =>
          once(d, k, i, ws, u, s, od, moved(Me.At(U32, ws, Ma.Code(), 0), Me.At(U32, vs, Ma.Code(), 0),
            Ts.stays.fork(U32.is_ne(z, 0), Ma.Code(), vs, R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v), Me.St{ws, u}, h, ha => Ts.stays(a, k, i, Ma.Code(), vs, v, Me.St{ws, u}, oa, ha), hb => Ts.stays(b, k, i, Ma.Code(), vs, v, Me.St{ws, u}, ob, hb)), p), r2)))
    case Sh.Code.switch{+e, +cs, +d} Tuple{+oc, +od}:
      X.given(U32, Me.St, After(s), Me.Exp.eval(e, 0, vs, v), z => R.Then(R.Run(cs, z, 0, vs, v), d, k, i), s, run, z => _ => r =>
        C.ran(After(s), R.Run(cs, z, 0, vs, v), ws => ds => R.Run(d, k, i, ws, ds), s, r, ws => u => h => r2 =>
          once(d, k, i, ws, u, s, od, moved(Me.At(U32, ws, Ma.Code(), 0), Me.At(U32, vs, Ma.Code(), 0), Ts.stays(cs, z, 0, Ma.Code(), vs, v, Me.St{ws, u}, oc, h), p), r2)))

def low.if(a: Bool, +y: U32, +rest: List<&2, U32>, +i: U32, +j: U32, +x: U32, +ea: {U32.is_eq(j, i) == a : Bool}, h: {Qu.Word.other(Some{x}) == True{} : Bool}, r: {Qu.Word.other(Me.At(U32, Me.With(U32, rest, i, U32.inc(j), x), i, U32.inc(j))) == True{} : Bool}) ->
  {Qu.Word.other(Me.At(U32, Bool.pick(List<&2, U32>, a, Con{x, rest}, Con{y, Me.With(U32, rest, i, U32.inc(j), x)}), i, j)) == True{} : Bool}:
  match a:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(j, i), True{}, ea) : {Qu.Word.other(Bool.pick(Maybe<&2, U32>, _, Some{x}, Me.At(U32, rest, i, U32.inc(j)))) == True{} : Bool}
      h
    case False{}:
      %Equal.sym(Bool, U32.is_eq(j, i), False{}, ea) : {Qu.Word.other(Bool.pick(Maybe<&2, U32>, _, Some{y}, Me.At(U32, Me.With(U32, rest, i, U32.inc(j), x), i, U32.inc(j)))) == True{} : Bool}
      r

def low(xs: List<&2, U32>, +i: U32, +j: U32, +x: U32, +h: {Qu.Word.other(Some{x}) == True{} : Bool}) -> {Qu.Word.other(Me.At(U32, Me.With(U32, xs, i, j, x), i, j)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      low.if(U32.is_eq(j, i), y, rest, i, j, x, {==}, h, low(rest, i, U32.inc(j), x, h))

# LEMMA other: Code after a turn from vs on, when the word at its place is of another operation
def body.is(+d: Sh.Code, +vs: List<&2, U32>, +m: Mm.Buffers, +y: U32, +s: Me.St, +ok: Once(d), o: {Qu.Word.other(Some{y}) == True{} : Bool}, +run: {R.Run(d, 0, 0, Me.With(U32, vs, Ma.Code(), 0, y), m) == Some{s} : R.End()}) -> After(s):
  once(d, 0, 0, Me.With(U32, vs, Ma.Code(), 0, y), m, s, ok, low(vs, Ma.Code(), 0, y, o), run)

def read(p: Maybe<&2, U32>, +m: Mm.Buffers, +y: U32, o: {Qu.Word.other(Me.Read(m, 3, Maybe.default(&2, U32, p, 0))) == True{} : Bool}, e: {Maybe.bind(&2, U32, U32, p, j => Me.Read(m, 3, j)) == Some{y} : Maybe<&2, U32>}) -> {Qu.Word.other(Some{y}) == True{} : Bool}:
  match p:
    case Some{+j}:
      %e : {Qu.Word.other(_) == True{} : Bool}
      o
    case None{}:
      K.none.some(U32, {Qu.Word.other(Some{y}) == True{} : Bool}, y, e)

# c reads the word at Pc into Code
def Starts(c: Sh.Code) -> Data:
  match c:
    case Sh.Code.set{x, e, d}:
      K.P2({x == Ma.Code() : U32}, K.P2({e == Sh.Exp.at{3, Ma.V(Ma.Pc())} : Sh.Exp}, Once(d)))
    case _:
      Empty

def starts() -> Starts(Ma.Turn()):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))

def begin(c: Sh.Code, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, st: Starts(c), +o: {Qu.Turn.other(vs, m) == True{} : Bool}, +run: {R.Run(c, 0, 0, vs, m) == Some{s} : R.End()}) -> After(s):
  match c st:
    case Sh.Code.set{+x, +e, +d} Tuple{+ex, Tuple{+ee, +ok}}:
      X.given(U32, Me.St, After(s), Me.Exp.eval(e, 0, vs, m), y => R.Run(d, 0, 0, Me.With(U32, vs, x, 0, y), m), s, run, +y => +h => +r =>
        body.is(d, vs, m, y, s, ok, read(Me.At(U32, vs, Ma.Pc(), 0), m, y, o, (%ee : {Me.Exp.eval(_, 0, vs, m) == Some{y} : Maybe<&2, U32>}; h)), (%ex : {R.Run(d, 0, 0, Me.With(U32, vs, _, 0, y), m) == Some{s} : R.End()}; r)))
    case Sh.Code.end{} o1:
      Empty.absurd(After(s), o1)
    case Sh.Code.put{_, _, _, _} o1:
      Empty.absurd(After(s), o1)
    case Sh.Code.if{_, _, _, _} o1:
      Empty.absurd(After(s), o1)
    case Sh.Code.switch{_, _, _} o1:
      Empty.absurd(After(s), o1)
    case Sh.Code.case{_, _} o1:
      Empty.absurd(After(s), o1)

def other(+vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, +o: {Qu.Turn.other(vs, m) == True{} : Bool}, +run: {R.Run(Ma.Turn(), 0, 0, vs, m) == Some{s} : R.End()}) -> After(s):
  begin(Ma.Turn(), vs, m, s, starts(), o, run)
