# What one turn leaves in the words that its operation writes
# ===========================================================
#
# For ./lanes_more_words.bend. The turn is cut at its operation (LEMMA cut). Behind set, store, host, goto and the like the turn gives nothing more: so what the operation wrote is there at the end.
#
#   LEMMA set     the word of 64 bits with the number PD has XL and XHi
#   LEMMA store   the half behind the one with the number U has YHi
#   LEMMA host    the word 0 has PD
#   LEMMA goto    the word 0 has 6, or no touch of the turn writes it. Also for goto_one, when it gives nothing

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U32p
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/left.bend as Lf
import ../../Machine/proofs/touched.bend as Tc
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/touches_seq.bend as Sq
import ../../Machine/proofs/turn_ops.bend as To
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/marked_turn.bend as Mk
import ../../Machine/proofs/code_kept.bend as Ck
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/more.bend as Mo
import ./lanes_inside_turned.bend as Iv

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Var(+vs: Vs(), +i: U32) -> Mu():
  Me.At(U32, vs, i, 0)

def Ran(+c: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers) -> Data:
  {Me.Code.run(c, 0, k, i, vs, v) == Some{Me.St{ws, u}} : R.End()}

def Cases() -> Sh.Code:
  Ma.Ops.cases(Ma.Ops.all())

def Which() -> Sh.Exp:
  Ma.And(Ma.V(Ma.Code()), Ma.K(127))

def Same(+vs: Vs(), +ws: Vs(), +i: U32) -> Data:
  {Var(vs, i) == Var(ws, i) : Mu()}

# The number of the operation
# ---------------------------

def num.op(+m: Mu(), +c: U32, +o: Ma.Op, +e: {m == Some{c} : Mu()}, h: Yes(Mo.Op.same(m, o))) -> {U32.and(c, 127) == Ma.Op.number(o) : U32}:
  U32p.u32.eq(U32.and(c, 127), Ma.Op.number(o), (%e : Yes(Mo.Op.same(_, o)); h))

def num(+us: Vs(), +y: Mm.Buffers, +ws: Vs(), +k: U32, +o: Ma.Op, +e: Same(us, ws, Ma.Code()), h: R.Is(Which(), us, y, k), +p: Yes(Mo.Op.is(ws, o))) -> {k == Ma.Op.number(o) : U32}:
  X.given(U32, U32, {k == Ma.Op.number(o) : U32}, Var(us, Ma.Code()), x => Maybe.bind(&2, U32, U32, Some{127}, y => Me.Bin.eval(Sh.Bin.and{}, x, y)), k, h, +c => q => r =>
    Equal.trans(U32, k, U32.and(c, 127), Ma.Op.number(o), Equal.sym(U32, U32.and(c, 127), k, K.some.inj(U32, U32.and(c, 127), k, r)), num.op(Var(ws, Ma.Code()), c, o, Equal.trans(Mu(), Var(ws, Ma.Code()), Var(us, Ma.Code()), Some{c}, Equal.sym(Mu(), Var(us, Ma.Code()), Var(ws, Ma.Code()), e), q), p)))

# A variable that was just set
# ----------------------------

def now.at(b: Bool, +z: U32, +rest: Vs(), +i: U32, +j: U32, +x: U32, +y: U32, +e: {U32.is_eq(j, i) == b : Bool}, h: {Me.At(U32, Bool.pick(Vs(), b, Con{x, rest}, Con{z, Me.With(U32, rest, i, U32.inc(j), x)}), i, j) == Some{y} : Mu()}, f: {Me.At(U32, Me.With(U32, rest, i, U32.inc(j), x), i, U32.inc(j)) == Some{y} : Mu()} -> {x == y : U32}) -> {x == y : U32}:
  match b:
    case True{}:
      K.some.inj(U32, x, y, (%e : {Bool.pick(Mu(), _, Some{x}, Me.At(U32, rest, i, U32.inc(j))) == Some{y} : Mu()}; h))
    case False{}:
      f((%e : {Bool.pick(Mu(), _, Some{z}, Me.At(U32, Me.With(U32, rest, i, U32.inc(j), x), i, U32.inc(j))) == Some{y} : Mu()}; h))

def now(vs: Vs(), +i: U32, +j: U32, +x: U32, +y: U32, h: {Me.At(U32, Me.With(U32, vs, i, j, x), i, j) == Some{y} : Mu()}) -> {x == y : U32}:
  match vs:
    case Nil{}:
      K.none.some(U32, {x == y : U32}, y, h)
    case Con{+z, +rest}:
      now.at(U32.is_eq(j, i), z, rest, i, j, x, y, {==}, h, r => now(rest, i, U32.inc(j), x, y, r))

# The head of the turn sets Many.var to 0
# ---------------------------------------

# behind n sets comes one that puts 0 in q, and nothing behind it sets q
def Clears(n: Nat, c: Sh.Code, +q: U32) -> Bool:
  match n c:
    case 0n Sh.Code.set{u, e, d}:
      U32.is_eq(u, q) && (Iv.Nought(e) && Tc.Code.leaves(d, [q]))
    case 1n+p Sh.Code.set{_, _, d}:
      Clears(p, d, q)
    case _ _:
      False{}

def kept.one(+q: U32, +vs: Vs(), +ws: Vs(), h: Tc.Kept([q], vs, ws)) -> Same(vs, ws, q):
  (e, _) = h
  e

def zero.now(+u: U32, +q: U32, +e: Sh.Exp, +d: Sh.Code, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +x: U32, +y: U32, +eu: {u == q : U32}, +ne: Yes(Iv.Nought(e)), +le: Yes(Tc.Code.leaves(d, [q])), +p: {Me.Exp.eval(e, 0, vs, v) == Some{x} : Mu()}, +r: Ran(d, 0, 0, Me.With(U32, vs, u, 0, x), v, ws, w), +g: {Var(ws, q) == Some{y} : Mu()}) -> {y == 0 : U32}:
  +us = Me.With(U32, vs, u, 0, x)
  +s = {kept.one(q, us, ws, Tc.kept(d, 0, 0, 0, [q], us, us, v, Me.St{ws, w}, r, le, Tc.kept.all([q], us))) : Same(us, ws, q)}
  +a = {Equal.trans(Mu(), Var(us, q), Var(ws, q), Some{y}, s, g) : {Var(us, q) == Some{y} : Mu()}}
  Equal.trans(U32, y, x, 0, Equal.sym(U32, x, y, now(vs, q, 0, x, y, (%eu : {Me.At(U32, Me.With(U32, vs, _, 0, x), q, 0) == Some{y} : Mu()}; a))), Iv.nought(e, 0, vs, v, x, ne, p))

def zeroed(n: Nat, c: Sh.Code, +q: U32, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +y: U32, +ok: Yes(Clears(n, c, q)), h: Ran(c, 0, 0, vs, v, ws, w), +g: {Var(ws, q) == Some{y} : Mu()}) -> {y == 0 : U32}:
  match n c:
    case 0n Sh.Code.set{+u, +e, +d}:
      +o2 = K.and.r(U32.is_eq(u, q), Iv.Nought(e) && Tc.Code.leaves(d, [q]), ok)
      X.given(U32, Me.St, {y == 0 : U32}, Me.Exp.eval(e, 0, vs, v), x => Me.Code.run(d, 0, 0, 0, Me.With(U32, vs, u, 0, x), v), Me.St{ws, w}, h, +x => +p => +r =>
        zero.now(u, q, e, d, vs, v, ws, w, x, y, U32p.u32.eq(u, q, K.and.l(U32.is_eq(u, q), Iv.Nought(e) && Tc.Code.leaves(d, [q]), ok)), K.and.l(Iv.Nought(e), Tc.Code.leaves(d, [q]), o2), K.and.r(Iv.Nought(e), Tc.Code.leaves(d, [q]), o2), p, r, g))
    case 1n+(+p0) Sh.Code.set{+u, +e, +d}:
      X.given(U32, Me.St, {y == 0 : U32}, Me.Exp.eval(e, 0, vs, v), x => Me.Code.run(d, 0, 0, 0, Me.With(U32, vs, u, 0, x), v), Me.St{ws, w}, h, +x => p => r => zeroed(p0, d, q, Me.With(U32, vs, u, 0, x), v, ws, w, y, ok, r, g))
    case 0n Sh.Code.end{}:
      K.ff({y == 0 : U32}, ok)
    case 0n Sh.Code.put{_, _, _, _}:
      K.ff({y == 0 : U32}, ok)
    case 0n Sh.Code.if{_, _, _, _}:
      K.ff({y == 0 : U32}, ok)
    case 0n Sh.Code.switch{_, _, _}:
      K.ff({y == 0 : U32}, ok)
    case 0n Sh.Code.case{_, _}:
      K.ff({y == 0 : U32}, ok)
    case 1n+_ Sh.Code.end{}:
      K.ff({y == 0 : U32}, ok)
    case 1n+_ Sh.Code.put{_, _, _, _}:
      K.ff({y == 0 : U32}, ok)
    case 1n+_ Sh.Code.if{_, _, _, _}:
      K.ff({y == 0 : U32}, ok)
    case 1n+_ Sh.Code.switch{_, _, _}:
      K.ff({y == 0 : U32}, ok)
    case 1n+_ Sh.Code.case{_, _}:
      K.ff({y == 0 : U32}, ok)

# The end of the turn, for an operation that is no test and no float
# ------------------------------------------------------------------

def Tail() -> Sh.Code:
  Ks.Turn.tail()

def Inner() -> Sh.Code:
  Sh.Code.if{Ma.Lt(Which(), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given()}

def First() -> Sh.Code:
  Sh.Code.if{Ma.Eq(Ma.V(Ma.Ok()), Ma.Shr(Ma.V(Ma.Code()), 7)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), Ma.End()), Ma.End(), Ma.End()}

def fork(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +vs: Vs(), +v: Mm.Buffers, +x: U32, +z: Bool, +e: {Me.Exp.eval(t, 0, vs, v) == Some{x} : Mu()}, +q: {U32.is_ne(x, 0) == z : Bool}) ->
  {Me.Code.run(Sh.Code.if{t, a, b, d}, 0, 0, 0, vs, v) == Me.St.then(Bool.pick(R.End(), z, Me.Code.run(a, 0, 0, 0, vs, v), Me.Code.run(b, 0, 0, 0, vs, v)), ws => cs => Me.Code.run(d, 0, 0, 0, ws, cs)) : R.End()}:
  +Q = Me.St.then(Bool.pick(R.End(), z, Me.Code.run(a, 0, 0, 0, vs, v), Me.Code.run(b, 0, 0, 0, vs, v)), ws => cs => Me.Code.run(d, 0, 0, 0, ws, cs))
  %Equal.sym(Mu(), Me.Exp.eval(t, 0, vs, v), Some{x}, e) : {Maybe.bind(&2, U32, Me.St, _, y => Me.St.then(Bool.pick(R.End(), U32.is_ne(y, 0), Me.Code.run(a, 0, 0, 0, vs, v), Me.Code.run(b, 0, 0, 0, vs, v)), ws => cs => Me.Code.run(d, 0, 0, 0, ws, cs))) == Q : R.End()}
  %Equal.sym(Bool, U32.is_ne(x, 0), z, q) : {Me.St.then(Bool.pick(R.End(), _, Me.Code.run(a, 0, 0, 0, vs, v), Me.Code.run(b, 0, 0, 0, vs, v)), ws => cs => Me.Code.run(d, 0, 0, 0, ws, cs)) == Q : R.End()}
  {==}

# k is from 6 to 70
def Mid(+k: U32) -> Data:
  K.P2({Me.Bin.eval(Sh.Bin.lt{}, k, 6) == Some{0} : Mu()}, {Me.Bin.eval(Sh.Bin.lt{}, k, 71) == Some{1} : Mu()})

def below(+k: U32, +n: U32, +z: U32, +xs: Vs(), +v: Mm.Buffers, +h: R.Is(Which(), xs, v, k), +e: {Me.Bin.eval(Sh.Bin.lt{}, k, n) == Some{z} : Mu()}) -> R.Is(Ma.Lt(Which(), Ma.K(n)), xs, v, z):
  R.bin(Sh.Bin.lt{}, Which(), Ma.K(n), xs, v, k, n, z, h, {==}, e)

def tested(+k: U32, +xs: Vs(), +v: Mm.Buffers, +h: R.Is(Which(), xs, v, k), m: Mid(k)) -> {Me.Code.run(Ma.Tested(Tail()), 0, 0, 0, xs, v) == Me.St.then(Me.Code.run(Ma.Given(), 0, 0, 0, xs, v), ws => cs => Me.Code.run(Tail(), 0, 0, 0, ws, cs)) : R.End()}:
  (+a, +b) = m
  Equal.trans(R.End(), Me.Code.run(Ma.Tested(Tail()), 0, 0, 0, xs, v), Me.St.then(Me.Code.run(Inner(), 0, 0, 0, xs, v), ws => cs => Me.Code.run(Tail(), 0, 0, 0, ws, cs)), Me.St.then(Me.Code.run(Ma.Given(), 0, 0, 0, xs, v), ws => cs => Me.Code.run(Tail(), 0, 0, 0, ws, cs)),
    fork(Ma.Lt(Which(), Ma.K(6)), First(), Inner(), Tail(), xs, v, 0, False{}, below(k, 6, 0, xs, v, h, a), {==}),
    Equal.cong(R.End(), R.End(), r => Me.St.then(r, ws => cs => Me.Code.run(Tail(), 0, 0, 0, ws, cs)), Me.Code.run(Inner(), 0, 0, 0, xs, v), Me.Code.run(Ma.Given(), 0, 0, 0, xs, v),
      fork(Ma.Lt(Which(), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given(), xs, v, 1, True{}, below(k, 71, 1, xs, v, h, b), {==})))

def zero.var(+m: Mu(), +x: U32, +p: {m == Some{x} : Mu()}, +z: {x == 0 : U32}) -> {m == Some{0} : Mu()}:
  %z : {m == Some{_} : Mu()}
  p

def bare(+xs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +y: {Var(xs, Ma.Many.var()) == Some{0} : Mu()}, r: {Me.St.then(Me.Code.run(Ma.Given(), 0, 0, 0, xs, v), a => b => Me.Code.run(Tail(), 0, 0, 0, a, b)) == Some{Me.St{ws, u}} : R.End()}) -> Ran(Tail(), 0, 0, xs, v, ws, u):
  %Mk.given(xs, v, y) : {Me.St.then(_, a => b => Me.Code.run(Tail(), 0, 0, 0, a, b)) == Some{Me.St{ws, u}} : R.End()}
  r

def Bare(+xs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers) -> Data:
  K.P2({Var(xs, Ma.Many.var()) == Some{0} : Mu()}, Ran(Tail(), 0, 0, xs, v, ws, u))

def Gives() -> Sh.Code:
  Ma.Let(Ma.U(), Ma.Shl(Ma.Add(Ma.V(Ma.To()), Ma.V(Ma.PD())), 1), Ma.Put(0, Ma.V(Ma.U()), Ma.V(Ma.RL()), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.RH()), Sh.Code.if{Ma.Eq(Ma.V(Ma.Many.var()), Ma.K(2)), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(2)), Ma.Y(), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(3)), Ma.YH(), Ma.End())), Ma.End(), Ma.End()})))

# LEMMA. When Many.var can only be 0, the turn gives nothing behind its operation
def quiet(+k: U32, +xs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +h: R.Is(Which(), xs, v, k), +m: Mid(k), +r: Ran(Ma.Tested(Tail()), 0, 0, xs, v, ws, u), zero: @+x: U32 -> @+e: {Var(xs, Ma.Many.var()) == Some{x} : Mu()} -> {x == 0 : U32}) -> Bare(xs, v, ws, u):
  +r1 = {Equal.trans(R.End(), Me.St.then(Me.Code.run(Ma.Given(), 0, 0, 0, xs, v), a => b => Me.Code.run(Tail(), 0, 0, 0, a, b)), Me.Code.run(Ma.Tested(Tail()), 0, 0, 0, xs, v), Some{Me.St{ws, u}}, Equal.sym(R.End(), Me.Code.run(Ma.Tested(Tail()), 0, 0, 0, xs, v), Me.St.then(Me.Code.run(Ma.Given(), 0, 0, 0, xs, v), a => b => Me.Code.run(Tail(), 0, 0, 0, a, b)), tested(k, xs, v, h, m)), r) :
    {Me.St.then(Me.Code.run(Ma.Given(), 0, 0, 0, xs, v), a => b => Me.Code.run(Tail(), 0, 0, 0, a, b)) == Some{Me.St{ws, u}} : R.End()}}
  C.ran(Bare(xs, v, ws, u), Me.Code.run(Ma.Given(), 0, 0, 0, xs, v), a => b => Me.Code.run(Tail(), 0, 0, 0, a, b), Me.St{ws, u}, r1, a => b => p => _ =>
    X.given(U32, Me.St, Bare(xs, v, ws, u), Var(xs, Ma.Many.var()), +x => Me.St.then(Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(Gives(), 0, 0, 0, xs, v), Me.Code.run(Ma.End(), 0, 0, 0, xs, v)), c => d => Me.Code.run(Ma.End(), 0, 0, 0, c, d)), Me.St{a, b}, p, +x => +q => _ =>
      +y = {zero.var(Var(xs, Ma.Many.var()), x, q, zero(x)(q)) : {Var(xs, Ma.Many.var()) == Some{0} : Mu()}}
      (y, bare(xs, v, ws, u, y, r1))))

# LEMMA. Many.var is at the end what it was behind the operation
def many(+k: U32, +xs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +h: R.Is(Which(), xs, v, k), +m: Mid(k), +r: Ran(Ma.Tested(Tail()), 0, 0, xs, v, ws, u)) -> Same(xs, ws, Ma.Many.var()):
  +q = Ma.Many.var()
  C.ran(Same(xs, ws, q), Me.Code.run(Ma.Given(), 0, 0, 0, xs, v), a => b => Me.Code.run(Tail(), 0, 0, 0, a, b), Me.St{ws, u}, Equal.trans(R.End(), Me.St.then(Me.Code.run(Ma.Given(), 0, 0, 0, xs, v), a => b => Me.Code.run(Tail(), 0, 0, 0, a, b)), Me.Code.run(Ma.Tested(Tail()), 0, 0, 0, xs, v), Some{Me.St{ws, u}}, Equal.sym(R.End(), Me.Code.run(Ma.Tested(Tail()), 0, 0, 0, xs, v), Me.St.then(Me.Code.run(Ma.Given(), 0, 0, 0, xs, v), a => b => Me.Code.run(Tail(), 0, 0, 0, a, b)), tested(k, xs, v, h, m)), r),
    +a => +b => p => o => kept.one(q, xs, ws, Tc.kept(Tail(), 0, 0, 0, [q], xs, a, b, Me.St{ws, u}, o, {==}, Tc.kept(Ma.Given(), 0, 0, 0, [q], xs, xs, v, Me.St{a, b}, p, {==}, Tc.kept.all([q], xs)))))

# The turn, cut at its operation
# ------------------------------

def Head() -> Sh.Code:
  Ks.Turn.head()

def Cut(+vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +o: Ma.Op, +us: Vs(), +y: Mm.Buffers, +xs: Vs(), +z: Mm.Buffers) -> Data:
  K.P2(K.P2(Ran(Head(), 0, 0, vs, w, us, y), R.Is(Which(), us, y, Ma.Op.number(o))), K.P2(Ran(Cases(), Ma.Op.number(o), 0, us, y, xs, z), Ran(Ma.Tested(Tail()), 0, 0, xs, z, ws, u)))

def Cutting(+vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +o: Ma.Op) -> Data:
  Sigma<&2, &2, Vs(), us => Sigma<&2, &2, Mm.Buffers, y => Sigma<&2, &2, Vs(), xs => Sigma<&2, &2, Mm.Buffers, z => Cut(vs, w, ws, u, o, us, y, xs, z)>>>>

def code.same(+k: U32, +us: Vs(), +y: Mm.Buffers, +xs: Vs(), +z: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +c: Ran(Cases(), k, 0, us, y, xs, z), +t: Ran(Ma.Tested(Tail()), 0, 0, xs, z, ws, u)) -> Same(us, ws, Ma.Code()):
  +q = Ma.Code()
  kept.one(q, us, ws, Tc.kept(Ma.Tested(Tail()), 0, 0, 0, [q], us, xs, z, Me.St{ws, u}, t, {==}, Tc.kept(Cases(), 0, k, 0, [q], us, us, y, Me.St{xs, z}, c, {==}, Tc.kept.all([q], us))))

def cut.of(+vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +o: Ma.Op, +k: U32, +us: Vs(), +y: Mm.Buffers, +xs: Vs(), +z: Mm.Buffers, +p: Yes(Mo.Op.is(ws, o)), +h: Ran(Head(), 0, 0, vs, w, us, y), +a: R.Is(Which(), us, y, k), +c: Ran(Cases(), k, 0, us, y, xs, z), +t: Ran(Ma.Tested(Tail()), 0, 0, xs, z, ws, u)) -> Cutting(vs, w, ws, u, o):
  +e = {num(us, y, ws, k, o, code.same(k, us, y, xs, z, ws, u, c, t), a, p) : {k == Ma.Op.number(o) : U32}}
  (us, (y, (xs, (z, ((h, (%e : R.Is(Which(), us, y, _); a)), ((%e : Ran(Cases(), _, 0, us, y, xs, z); c), t))))))

def cut.mid(+vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +o: Ma.Op, +run: Ran(Ma.Turn(), 0, 0, vs, w, ws, u), +p: Yes(Mo.Op.is(ws, o)), m: Gt.Mid, h: Gt.Mid.is(vs, w, m)) -> Cutting(vs, w, ws, u, o):
  match m h:
    case Gt.Mid{+k, +us, +y, +xs, +z} Tuple{+h1, Tuple{+a, +c}}:
      cut.of(vs, w, ws, u, o, k, us, y, xs, z, p, h1, a, c, Equal.trans(R.End(), R.Run(Ma.Tested(Tail()), 0, 0, xs, z), R.Run(Ma.Turn(), 0, 0, vs, w), Some{Me.St{ws, u}}, Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vs, w), R.Run(Ma.Tested(Tail()), 0, 0, xs, z), Gt.turn.last(k, vs, w, us, y, xs, z, h1, a, c)), run))

def cut.sig(+vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +o: Ma.Op, +run: Ran(Ma.Turn(), 0, 0, vs, w, ws, u), +p: Yes(Mo.Op.is(ws, o)), h: Sigma<&2, &2, Gt.Mid, m => Gt.Mid.is(vs, w, m)>) -> Cutting(vs, w, ws, u, o):
  (+m, i) = h
  cut.mid(vs, w, ws, u, o, run, p, m, i)

# LEMMA
def cut(+vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +o: Ma.Op, +run: Ran(Ma.Turn(), 0, 0, vs, w, ws, u), +p: Yes(Mo.Op.is(ws, o))) -> Cutting(vs, w, ws, u, o):
  cut.sig(vs, w, ws, u, o, run, p, Gt.mid(vs, w, Me.St{ws, u}, run))

# Two halves that an operation stores
# -----------------------------------

def Halves.code(+b: U32, +e: Sh.Exp, +l: U32, +h: U32) -> Sh.Code:
  Ma.Let(Ma.U(), e, Ma.Put(b, Ma.V(Ma.U()), Ma.V(l), Ma.Put(b, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(h), Ma.End())))

# j is the half, x1 and x2 are the values
def Halves.at(+us: Vs(), +y: Mm.Buffers, +xs: Vs(), +z: Mm.Buffers, +b: U32, +e: Sh.Exp, +l: U32, +h: U32, +j: U32, +x1: U32, +x2: U32) -> Data:
  K.P2(K.P2({Me.Exp.eval(e, 0, us, y) == Some{j} : Mu()}, {Var(xs, Ma.U()) == Some{j} : Mu()}), K.P2(K.P2({Var(xs, l) == Some{x1} : Mu()}, {Var(xs, h) == Some{x2} : Mu()}), W.First(y, b, j, x1, x2, z)))

def Halves(+us: Vs(), +y: Mm.Buffers, +xs: Vs(), +z: Mm.Buffers, +b: U32, +e: Sh.Exp, +l: U32, +h: U32) -> Data:
  Sigma<&2, &2, U32, j => Sigma<&2, &2, U32, x1 => Sigma<&2, &2, U32, x2 => Halves.at(us, y, xs, z, b, e, l, h, j, x1, x2)>>>

def pair.end(+us: Vs(), +y: Mm.Buffers, +xs: Vs(), +z: Mm.Buffers, +b: U32, +e: Sh.Exp, +l: U32, +h: U32, +j: U32, +x1: U32, +x2: U32, +y1: Mm.Buffers, +z1: Mm.Buffers, +vs1: Vs(), +e0: {Me.Exp.eval(e, 0, us, y) == Some{j} : Mu()}, +e1: {Var(vs1, Ma.U()) == Some{j} : Mu()}, +e2: {Var(vs1, l) == Some{x1} : Mu()}, +e3: {Var(vs1, h) == Some{x2} : Mu()},
  +w1: {Me.Write(y, b, j, x1) == Some{y1} : Maybe<&2, Mm.Buffers>}, +w2: {Me.Write(y1, b, U32.add(j, 1), x2) == Some{z1} : Maybe<&2, Mm.Buffers>}, +q: {Me.St{vs1, z1} == Me.St{xs, z} : Me.St}) -> Halves(us, y, xs, z, b, e, l, h):
  +a = {Equal.cong(Me.St, Vs(), s => C.St.vs(s), Me.St{vs1, z1}, Me.St{xs, z}, q) : {vs1 == xs : Vs()}}
  +c = {Equal.cong(Me.St, Mm.Buffers, s => C.St.bs(s), Me.St{vs1, z1}, Me.St{xs, z}, q) : {z1 == z : Mm.Buffers}}
  (j, (x1, (x2, ((e0, (%a : {Var(_, Ma.U()) == Some{j} : Mu()}; e1)), (((%a : {Var(_, l) == Some{x1} : Mu()}; e2), (%a : {Var(_, h) == Some{x2} : Mu()}; e3)), (y1, (w1, (%c : {Me.Write(y1, b, U32.add(j, 1), x2) == Some{_} : Maybe<&2, Mm.Buffers>}; w2))))))))

def pair.two(+us: Vs(), +y: Mm.Buffers, +xs: Vs(), +z: Mm.Buffers, +b: U32, +e: Sh.Exp, +l: U32, +h: U32, +j: U32, +x1: U32, +y1: Mm.Buffers, +vs1: Vs(), +e0: {Me.Exp.eval(e, 0, us, y) == Some{j} : Mu()}, +e1: {Var(vs1, Ma.U()) == Some{j} : Mu()}, +e2: {Var(vs1, l) == Some{x1} : Mu()}, +w1: {Me.Write(y, b, j, x1) == Some{y1} : Maybe<&2, Mm.Buffers>},
  r: Ran(Ma.Put(b, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(h), Ma.End()), 0, 0, vs1, y1, xs, z)) -> Halves(us, y, xs, z, b, e, l, h):
  X.given(U32, Me.St, Halves(us, y, xs, z, b, e, l, h), Me.Exp.eval(Ma.Add(Ma.V(Ma.U()), Ma.K(1)), 0, vs1, y1), +j2 => Maybe.bind(&2, U32, Me.St, Var(vs1, h), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(y1, b, j2, x), cs => Me.Code.run(Ma.End(), 0, 0, 0, vs1, cs))), Me.St{xs, z}, r, +j2 => +p => r2 =>
    X.given(U32, Me.St, Halves(us, y, xs, z, b, e, l, h), Var(vs1, h), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(y1, b, j2, x), cs => Me.Code.run(Ma.End(), 0, 0, 0, vs1, cs)), Me.St{xs, z}, r2, +x2 => +e3 => r3 =>
      X.given(Mm.Buffers, Me.St, Halves(us, y, xs, z, b, e, l, h), Me.Write(y1, b, j2, x2), cs => Me.Code.run(Ma.End(), 0, 0, 0, vs1, cs), Me.St{xs, z}, r3, +z1 => +w2 => +r4 =>
        +ej = {K.some.inj(U32, j2, U32.add(j, 1), Equal.trans(Mu(), Some{j2}, Me.Exp.eval(Ma.Add(Ma.V(Ma.U()), Ma.K(1)), 0, vs1, y1), Some{U32.add(j, 1)}, Equal.sym(Mu(), Me.Exp.eval(Ma.Add(Ma.V(Ma.U()), Ma.K(1)), 0, vs1, y1), Some{j2}, p), R.bin(Sh.Bin.add{}, Ma.V(Ma.U()), Ma.K(1), vs1, y1, j, 1, U32.add(j, 1), e1, {==}, {==}))) : {j2 == U32.add(j, 1) : U32}}
        pair.end(us, y, xs, z, b, e, l, h, j, x1, x2, y1, z1, vs1, e0, e1, e2, e3, w1, (%ej : {Me.Write(y1, b, _, x2) == Some{z1} : Maybe<&2, Mm.Buffers>}; w2), K.some.inj(Me.St, Me.St{vs1, z1}, Me.St{xs, z}, r4)))))

def second(+b: U32, +h: U32) -> Sh.Code:
  Ma.Put(b, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(h), Ma.End())

# LEMMA
def pair(+us: Vs(), +y: Mm.Buffers, +xs: Vs(), +z: Mm.Buffers, +b: U32, +e: Sh.Exp, +l: U32, +h: U32, r: Ran(Halves.code(b, e, l, h), 0, 0, us, y, xs, z)) -> Halves(us, y, xs, z, b, e, l, h):
  X.given(U32, Me.St, Halves(us, y, xs, z, b, e, l, h), Me.Exp.eval(e, 0, us, y), x => Me.Code.run(Ma.Put(b, Ma.V(Ma.U()), Ma.V(l), second(b, h)), 0, 0, 0, Me.With(U32, us, Ma.U(), 0, x), y), Me.St{xs, z}, r, +j => +e0 => r1 =>
    +vs1 = Me.With(U32, us, Ma.U(), 0, j)
    X.given(U32, Me.St, Halves(us, y, xs, z, b, e, l, h), Var(vs1, Ma.U()), +j1 => Maybe.bind(&2, U32, Me.St, Var(vs1, l), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(y, b, j1, x), cs => Me.Code.run(second(b, h), 0, 0, 0, vs1, cs))), Me.St{xs, z}, r1, +j1 => +e1 => r2 =>
      X.given(U32, Me.St, Halves(us, y, xs, z, b, e, l, h), Var(vs1, l), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(y, b, j1, x), cs => Me.Code.run(second(b, h), 0, 0, 0, vs1, cs)), Me.St{xs, z}, r2, +x1 => +e2 => r3 =>
        X.given(Mm.Buffers, Me.St, Halves(us, y, xs, z, b, e, l, h), Me.Write(y, b, j1, x1), cs => Me.Code.run(second(b, h), 0, 0, 0, vs1, cs), Me.St{xs, z}, r3, +y1 => +w1 => r4 =>
          +q = {Equal.sym(U32, j, j1, now(us, Ma.U(), 0, j, j1, e1)) : {j1 == j : U32}}
          pair.two(us, y, xs, z, b, e, l, h, j, x1, y1, vs1, e0, (%q : {Var(vs1, Ma.U()) == Some{_} : Mu()}; e1), e2, (%q : {Me.Write(y, b, _, x1) == Some{y1} : Maybe<&2, Mm.Buffers>}; w1), r4)))))

# Behind the operation
# --------------------

def read.same(+z: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, e: {Mm.Buffers.at(u, b) == Mm.Buffers.at(z, b) : Ck.MB()}) -> {Me.Read(u, b, i) == Me.Read(z, b, i) : Mu()}:
  Equal.cong(Ck.MB(), Mu(), m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, i)), Mm.Buffers.at(u, b), Mm.Buffers.at(z, b), e)

def Names() -> Vs():
  [Ma.U(), Ma.PD(), Ma.XL(), Ma.XHi(), Ma.YHi(), Ma.Many.var()]

def Behind(+xs: Vs(), +z: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers) -> Data:
  K.P2(Tc.Kept(Names(), xs, ws), K.P2({Mm.Buffers.at(u, 0) == Mm.Buffers.at(z, 0) : Ck.MB()}, {Mm.Buffers.at(u, 1) == Mm.Buffers.at(z, 1) : Ck.MB()}))

def behind(+xs: Vs(), +z: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +r: Ran(Tail(), 0, 0, xs, z, ws, u)) -> Behind(xs, z, ws, u):
  (Tc.kept(Tail(), 0, 0, 0, Names(), xs, xs, z, Me.St{ws, u}, r, {==}, Tc.kept.all(Names(), xs)), (Ck.code(Tail(), 0, 0, 0, xs, z, 0, Me.St{ws, u}, {==}, r), Ck.code(Tail(), 0, 0, 0, xs, z, 1, Me.St{ws, u}, {==}, r)))

def head.zero(+vs: Vs(), +w: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +xs: Vs(), +h: Ran(Head(), 0, 0, vs, w, us, y), +k: Same(us, xs, Ma.Many.var()), +x: U32, +e: {Var(xs, Ma.Many.var()) == Some{x} : Mu()}) -> {x == 0 : U32}:
  zeroed(7n, Head(), Ma.Many.var(), vs, w, us, y, x, {==}, h, Equal.trans(Mu(), Var(us, Ma.Many.var()), Var(xs, Ma.Many.var()), Some{x}, k, e))

def which.behind(+us: Vs(), +y: Mm.Buffers, +xs: Vs(), +z: Mm.Buffers, +k: U32, +e: Same(us, xs, Ma.Code()), h: R.Is(Which(), us, y, k)) -> R.Is(Which(), xs, z, k):
  %e : {Maybe.bind(&2, U32, U32, _, x => Maybe.bind(&2, U32, U32, Some{127}, y => Me.Bin.eval(Sh.Bin.and{}, x, y))) == Some{k} : Mu()}
  h

def silent.end(+xs: Vs(), +z: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, h: Bare(xs, z, ws, u)) -> Behind(xs, z, ws, u):
  (_, +r) = h
  behind(xs, z, ws, u, r)

# LEMMA. The operation o sets neither Code nor Many.var
def silent(+vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +o: Ma.Op, +us: Vs(), +y: Mm.Buffers, +xs: Vs(), +z: Mm.Buffers, +m: Mid(Ma.Op.number(o)), k: Tc.Kept([Ma.Code(), Ma.Many.var()], us, xs), h: Cut(vs, w, ws, u, o, us, y, xs, z)) -> Behind(xs, z, ws, u):
  (+kc, (+ky, _)) = k
  ((+h0, +wh), (_, +t)) = h
  silent.end(xs, z, ws, u, quiet(Ma.Op.number(o), xs, z, ws, u, which.behind(us, y, xs, z, Ma.Op.number(o), kc, wh), m, t, +x => +e => head.zero(vs, w, us, y, xs, h0, ky, x, e)))

# set and store
# -------------

def Low(+u: Mm.Buffers, +b: U32, +j: U32, +x: U32) -> Data:
  Gc.Alt({U32.is_eq(j, U32.add(j, 1)) == True{} : Bool}, {Me.Read(u, b, j) == Some{x} : Mu()})

# the half j and the one behind it have what the variables l and h have
def Has(+ws: Vs(), +u: Mm.Buffers, +b: U32, +j: U32, +l: U32, +h: U32) -> Data:
  Sigma<&2, &2, U32, x1 => Sigma<&2, &2, U32, x2 => K.P2(K.P2({Var(ws, l) == Some{x1} : Mu()}, {Var(ws, h) == Some{x2} : Mu()}), K.P2(Low(u, b, j, x1), {Me.Read(u, b, U32.add(j, 1)) == Some{x2} : Mu()}))>>

def low.if(c: Bool, +y: Mm.Buffers, +b: U32, +j: U32, +x1: U32, +x2: U32, +z: Mm.Buffers, +e: {U32.is_eq(j, U32.add(j, 1)) == c : Bool}, f: W.First(y, b, j, x1, x2, z)) -> Low(z, b, j, x1):
  match c:
    case True{}:
      Inl{e}
    case False{}:
      Inr{K.p2.fst({Me.Read(z, b, j) == Some{x1} : Mu()}, {Me.Read(z, b, U32.add(j, 1)) == Some{x2} : Mu()}, W.puts.there.of(y, b, j, x1, x2, z, e, f))}

def low.on(+z: Mm.Buffers, +u: Mm.Buffers, +b: U32, +j: U32, +x: U32, +e: {Me.Read(u, b, j) == Me.Read(z, b, j) : Mu()}, h: Low(z, b, j, x)) -> Low(u, b, j, x):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{Equal.trans(Mu(), Me.Read(u, b, j), Me.Read(z, b, j), Some{x}, e, a)}

def high.of(+y: Mm.Buffers, +b: U32, +j: U32, +x1: U32, +x2: U32, +z: Mm.Buffers, f: W.First(y, b, j, x1, x2, z)) -> {Me.Read(z, b, U32.add(j, 1)) == Some{x2} : Mu()}:
  (+c, (_, g)) = f
  W.there(c, b, U32.add(j, 1), x2, z, g)

def has.of(+y: Mm.Buffers, +xs: Vs(), +z: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +b: U32, +j: U32, +l: U32, +h: U32, +x1: U32, +x2: U32, +kl: Same(xs, ws, l), +kh: Same(xs, ws, h), +e: {Mm.Buffers.at(u, b) == Mm.Buffers.at(z, b) : Ck.MB()}, +e1: {Var(xs, l) == Some{x1} : Mu()}, +e2: {Var(xs, h) == Some{x2} : Mu()}, +f: W.First(y, b, j, x1, x2, z)) -> Has(ws, u, b, j, l, h):
  (x1, (x2, (((%kl : {_ == Some{x1} : Mu()}; e1), (%kh : {_ == Some{x2} : Mu()}; e2)), (low.on(z, u, b, j, x1, read.same(z, u, b, j, e), low.if(U32.is_eq(j, U32.add(j, 1)), y, b, j, x1, x2, z, {==}, f)), Equal.trans(Mu(), Me.Read(u, b, U32.add(j, 1)), Me.Read(z, b, U32.add(j, 1)), Some{x2}, read.same(z, u, b, U32.add(j, 1), e), high.of(y, b, j, x1, x2, z, f))))))

# the half where set stores
def Word.at() -> Sh.Exp:
  Ma.Shl(Ma.V(Ma.PD()), 1)

def Set.gives(+ws: Vs(), +u: Mm.Buffers) -> Data:
  Sigma<&2, &2, U32, j => K.P2({Me.Exp.eval(Word.at(), 0, ws, u) == Some{j} : Mu()}, Has(ws, u, 0, j, Ma.XL(), Ma.XHi()))>

def where.on(+us: Vs(), +y: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +j: U32, +e: Same(us, ws, Ma.PD()), h: {Me.Exp.eval(Word.at(), 0, us, y) == Some{j} : Mu()}) -> {Me.Exp.eval(Word.at(), 0, ws, u) == Some{j} : Mu()}:
  %e : {Maybe.bind(&2, U32, U32, _, x => Maybe.bind(&2, U32, U32, Some{1}, y => Me.Bin.eval(Sh.Bin.shl{}, x, y))) == Some{j} : Mu()}
  h

def set.halves(+us: Vs(), +y: Mm.Buffers, +xs: Vs(), +z: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +pd: Same(us, xs, Ma.PD()), b: Behind(xs, z, ws, u), h: Halves(us, y, xs, z, 0, Word.at(), Ma.XL(), Ma.XHi())) -> Set.gives(ws, u):
  ((_, (+k1, (+k2, (+k3, _)))), (+e0, _)) = b
  (+j, (+x1, (+x2, ((+p, _), ((+e1, +e2), +f))))) = h
  (j, (where.on(us, y, ws, u, j, Equal.trans(Mu(), Var(us, Ma.PD()), Var(xs, Ma.PD()), Var(ws, Ma.PD()), pd, k1), p), has.of(y, xs, z, ws, u, 0, j, Ma.XL(), Ma.XHi(), x1, x2, k2, k3, e0, e1, e2, f)))

def Set.code() -> Sh.Code:
  Halves.code(0, Word.at(), Ma.XL(), Ma.XHi())

def set.cut(+vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +xs: Vs(), +z: Mm.Buffers, +h: Cut(vs, w, ws, u, Ma.Op.set{}, us, y, xs, z), +c: Ran(Set.code(), 0, 0, us, y, xs, z)) -> Set.gives(ws, u):
  set.halves(us, y, xs, z, ws, u, kept.one(Ma.PD(), us, xs, Tc.kept(Set.code(), 0, 0, 0, [Ma.PD()], us, us, y, Me.St{xs, z}, c, {==}, Tc.kept.all([Ma.PD()], us))),
    silent(vs, w, ws, u, Ma.Op.set{}, us, y, xs, z, ({==}, {==}), Tc.kept(Set.code(), 0, 0, 0, [Ma.Code(), Ma.Many.var()], us, us, y, Me.St{xs, z}, c, {==}, Tc.kept.all([Ma.Code(), Ma.Many.var()], us)), h),
    pair(us, y, xs, z, 0, Word.at(), Ma.XL(), Ma.XHi(), c))

def set.run(+vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +xs: Vs(), +z: Mm.Buffers, h: Cut(vs, w, ws, u, Ma.Op.set{}, us, y, xs, z)) -> Ran(Set.code(), 0, 0, us, y, xs, z):
  (_, (c, _)) = h
  c

def set.of(+vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, h: Cutting(vs, w, ws, u, Ma.Op.set{})) -> Set.gives(ws, u):
  (+us, (+y, (+xs, (+z, +c)))) = h
  set.cut(vs, w, ws, u, us, y, xs, z, c, set.run(vs, w, ws, u, us, y, xs, z, c))

# LEMMA
def set(+vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +run: Ran(Ma.Turn(), 0, 0, vs, w, ws, u), +p: Yes(Mo.Op.is(ws, Ma.Op.set{}))) -> Set.gives(ws, u):
  set.of(vs, w, ws, u, cut(vs, w, ws, u, Ma.Op.set{}, run, p))

def Place() -> Sh.Exp:
  Ma.Add(Ma.Shr(Ma.X(), 2), Ma.Shl(Ma.V(Ma.PD()), 1))

def Store.code() -> Sh.Code:
  Halves.code(1, Place(), Ma.YL(), Ma.YHi())

def Store.gives(+ws: Vs(), +u: Mm.Buffers) -> Data:
  Sigma<&2, &2, U32, j => Sigma<&2, &2, U32, x => K.P2({Var(ws, Ma.U()) == Some{j} : Mu()}, K.P2({Var(ws, Ma.YHi()) == Some{x} : Mu()}, {Me.Read(u, 1, U32.add(j, 1)) == Some{x} : Mu()}))>>

def store.halves(+us: Vs(), +y: Mm.Buffers, +xs: Vs(), +z: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, b: Behind(xs, z, ws, u), h: Halves(us, y, xs, z, 1, Place(), Ma.YL(), Ma.YHi())) -> Store.gives(ws, u):
  ((+k0, (_, (_, (_, (+k4, _))))), (_, +e1)) = b
  (+j, (+x1, (+x2, ((_, +p), ((_, +e2), +f))))) = h
  (j, (x2, ((%k0 : {_ == Some{j} : Mu()}; p), ((%k4 : {_ == Some{x2} : Mu()}; e2), Equal.trans(Mu(), Me.Read(u, 1, U32.add(j, 1)), Me.Read(z, 1, U32.add(j, 1)), Some{x2}, read.same(z, u, 1, U32.add(j, 1), e1), high.of(y, 1, j, x1, x2, z, f))))))

def store.run(+vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +xs: Vs(), +z: Mm.Buffers, h: Cut(vs, w, ws, u, Ma.Op.store{}, us, y, xs, z)) -> Ran(Store.code(), 0, 0, us, y, xs, z):
  (_, (c, _)) = h
  c

def store.cut(+vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +xs: Vs(), +z: Mm.Buffers, +h: Cut(vs, w, ws, u, Ma.Op.store{}, us, y, xs, z), +c: Ran(Store.code(), 0, 0, us, y, xs, z)) -> Store.gives(ws, u):
  store.halves(us, y, xs, z, ws, u,
    silent(vs, w, ws, u, Ma.Op.store{}, us, y, xs, z, ({==}, {==}), Tc.kept(Store.code(), 0, 0, 0, [Ma.Code(), Ma.Many.var()], us, us, y, Me.St{xs, z}, c, {==}, Tc.kept.all([Ma.Code(), Ma.Many.var()], us)), h),
    pair(us, y, xs, z, 1, Place(), Ma.YL(), Ma.YHi(), c))

def store.of(+vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, h: Cutting(vs, w, ws, u, Ma.Op.store{})) -> Store.gives(ws, u):
  (+us, (+y, (+xs, (+z, +c)))) = h
  store.cut(vs, w, ws, u, us, y, xs, z, c, store.run(vs, w, ws, u, us, y, xs, z, c))

# LEMMA
def store(+vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +run: Ran(Ma.Turn(), 0, 0, vs, w, ws, u), +p: Yes(Mo.Op.is(ws, Ma.Op.store{}))) -> Store.gives(ws, u):
  store.of(vs, w, ws, u, cut(vs, w, ws, u, Ma.Op.store{}, run, p))

# host: the last store of it is the status, in the word 0
# -------------------------------------------------------

def Stop.code(+e: Sh.Exp) -> Sh.Code:
  Ma.Put(0, Ma.K(0), e, Ma.Let(Ma.Run(), Ma.K(0), Ma.End()))

# what Stop leaves: the value is there
def Told(+e: Sh.Exp, +us: Vs(), +y: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Sigma<&2, &2, U32, x => K.P2({Me.Exp.eval(e, 0, us, y) == Some{x} : Mu()}, {Me.Read(z, 0, 0) == Some{x} : Mu()})>

def stop.end(+x: U32, +y1: Mm.Buffers, +z: Mm.Buffers, +xs: Vs(), +ws1: Vs(), +e: {Me.Read(y1, 0, 0) == Some{x} : Mu()}, +q: {Me.St{ws1, y1} == Me.St{xs, z} : Me.St}) -> {Me.Read(z, 0, 0) == Some{x} : Mu()}:
  %Equal.cong(Me.St, Mm.Buffers, s => C.St.bs(s), Me.St{ws1, y1}, Me.St{xs, z}, q) : {Me.Read(_, 0, 0) == Some{x} : Mu()}
  e

def stop(+e: Sh.Exp, +us: Vs(), +y: Mm.Buffers, +xs: Vs(), +z: Mm.Buffers, r: Ran(Stop.code(e), 0, 0, us, y, xs, z)) -> Told(e, us, y, z):
  X.given(U32, Me.St, Told(e, us, y, z), Me.Exp.eval(e, 0, us, y), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(y, 0, 0, x), cs => Me.Code.run(Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), 0, 0, 0, us, cs)), Me.St{xs, z}, r, +x => +p => r1 =>
    X.given(Mm.Buffers, Me.St, Told(e, us, y, z), Me.Write(y, 0, 0, x), cs => Me.Code.run(Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), 0, 0, 0, us, cs), Me.St{xs, z}, r1, +y1 => +w1 => +r2 =>
      (x, (p, stop.end(x, y1, z, xs, Me.With(U32, us, Ma.Run(), 0, 0), W.there(y, 0, 0, x, y1, w1), K.some.inj(Me.St, Me.St{Me.With(U32, us, Ma.Run(), 0, 0), y1}, Me.St{xs, z}, r2))))))

def Host.code() -> Sh.Code:
  Ma.Put(0, Ma.K(3), Ma.X(), Ma.Put(0, Ma.K(4), Ma.Y(), Stop.code(Ma.V(Ma.PD()))))

def Say(+us: Vs(), +z: Mm.Buffers) -> Data:
  {Me.Read(z, 0, 0) == Var(us, Ma.PD()) : Mu()}

def say.told(+us: Vs(), +y: Mm.Buffers, +z: Mm.Buffers, h: Told(Ma.V(Ma.PD()), us, y, z)) -> Say(us, z):
  (+x, (p, q)) = h
  Equal.trans(Mu(), Me.Read(z, 0, 0), Some{x}, Var(us, Ma.PD()), q, Equal.sym(Mu(), Var(us, Ma.PD()), Some{x}, p))

def put.skip(+i: U32, +e: Sh.Exp, +d: Sh.Code, +us: Vs(), +y: Mm.Buffers, +xs: Vs(), +z: Mm.Buffers, r: Ran(Ma.Put(0, Ma.K(i), e, d), 0, 0, us, y, xs, z), k: @+y1: Mm.Buffers -> @+r1: Ran(d, 0, 0, us, y1, xs, z) -> Say(us, z)) -> Say(us, z):
  X.given(U32, Me.St, Say(us, z), Me.Exp.eval(e, 0, us, y), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(y, 0, i, x), cs => Me.Code.run(d, 0, 0, 0, us, cs)), Me.St{xs, z}, r, x => _ => r1 =>
    X.given(Mm.Buffers, Me.St, Say(us, z), Me.Write(y, 0, i, x), cs => Me.Code.run(d, 0, 0, 0, us, cs), Me.St{xs, z}, r1, +y1 => _ => +r2 => k(y1)(r2)))

def host.say(+us: Vs(), +y: Mm.Buffers, +xs: Vs(), +z: Mm.Buffers, r: Ran(Host.code(), 0, 0, us, y, xs, z)) -> Say(us, z):
  put.skip(3, Ma.X(), Ma.Put(0, Ma.K(4), Ma.Y(), Stop.code(Ma.V(Ma.PD()))), us, y, xs, z, r, +y1 => +r1 =>
    put.skip(4, Ma.Y(), Stop.code(Ma.V(Ma.PD())), us, y1, xs, z, r1, +y2 => +r2 => say.told(us, y2, z, stop(Ma.V(Ma.PD()), us, y2, xs, z, r2))))

def host.run(+vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +xs: Vs(), +z: Mm.Buffers, h: Cut(vs, w, ws, u, Ma.Op.host{}, us, y, xs, z)) -> Ran(Host.code(), 0, 0, us, y, xs, z):
  (_, (c, _)) = h
  c

def host.end(+us: Vs(), +xs: Vs(), +z: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +pd: Same(us, xs, Ma.PD()), +s: Say(us, z), b: Behind(xs, z, ws, u)) -> Say(ws, u):
  ((_, (+k1, _)), (+e0, _)) = b
  Equal.trans(Mu(), Me.Read(u, 0, 0), Me.Read(z, 0, 0), Var(ws, Ma.PD()), read.same(z, u, 0, 0, e0), K.trans3(Mu(), Me.Read(z, 0, 0), Var(us, Ma.PD()), Var(xs, Ma.PD()), Var(ws, Ma.PD()), s, pd, k1))

def host.cut(+vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +xs: Vs(), +z: Mm.Buffers, +h: Cut(vs, w, ws, u, Ma.Op.host{}, us, y, xs, z), +c: Ran(Host.code(), 0, 0, us, y, xs, z)) -> Say(ws, u):
  host.end(us, xs, z, ws, u, kept.one(Ma.PD(), us, xs, Tc.kept(Host.code(), 0, 0, 0, [Ma.PD()], us, us, y, Me.St{xs, z}, c, {==}, Tc.kept.all([Ma.PD()], us))), host.say(us, y, xs, z, c),
    silent(vs, w, ws, u, Ma.Op.host{}, us, y, xs, z, ({==}, {==}), Tc.kept(Host.code(), 0, 0, 0, [Ma.Code(), Ma.Many.var()], us, us, y, Me.St{xs, z}, c, {==}, Tc.kept.all([Ma.Code(), Ma.Many.var()], us)), h))

def host.of(+vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, h: Cutting(vs, w, ws, u, Ma.Op.host{})) -> Say(ws, u):
  (+us, (+y, (+xs, (+z, +c)))) = h
  host.cut(vs, w, ws, u, us, y, xs, z, c, host.run(vs, w, ws, u, us, y, xs, z, c))

# LEMMA
def host(+vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +run: Ran(Ma.Turn(), 0, 0, vs, w, ws, u), +p: Yes(Mo.Op.is(ws, Ma.Op.host{}))) -> Say(ws, u):
  host.of(vs, w, ws, u, cut(vs, w, ws, u, Ma.Op.host{}, run, p))
