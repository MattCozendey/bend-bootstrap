# The pass of a turn
# ==================
#
# Did of ./lanes_inside_ahead.bend says that the turn of the lane is one of the machine, or that the lane is lent and reads 0 in the arrays. LEMMA turned: both are the pass of the loop on the slice of the lane, for the kinds plain and arrays (./lanes_inside_mute.bend).
# What it leaves: the variables of the lane are as they were, but for Flat after a write to the arrays; else the arrays stay. The machine runs on or stops.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/touched.bend as To
import ../../Machine/proofs/passes_step.bend as Ps
import ../../Machine/proofs/code_kept.bend as Ck
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/lets.bend as Le
import ./lanes_on_view.bend as V
import ./lanes_state.bend as S
import ./lanes_lane.bend as L
import ./lanes_jumps.bend as J
import ./lanes_beside.bend as Bd
import ./lanes_turn_last.bend as Tl
import ./lanes_inside_vars.bend as Iva
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_ahead.bend as Ah

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# A variable that is only ever set to 0
# -------------------------------------

def Nought(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{x}:
      U32.is_eq(x, 0)
    case Sh.Exp.var{_}:
      False{}
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{_, _, _}:
      False{}
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{_, _, _}:
      False{}
    case Sh.Exp.lane{}:
      False{}

def Falls(c: Sh.Code, +q: U32) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{u, e, d}:
      Bool.pick(Bool, U32.is_eq(u, q), Nought(e), True{}) && Falls(d, q)
    case Sh.Code.put{_, _, _, d}:
      Falls(d, q)
    case Sh.Code.if{_, a, b, d}:
      Falls(a, q) && (Falls(b, q) && Falls(d, q))
    case Sh.Code.switch{_, a, d}:
      Falls(a, q) && Falls(d, q)
    case Sh.Code.case{a, d}:
      Falls(a, q) && Falls(d, q)

# it is as it was, or 0
def Two(+q: U32, +x: U32, +vs: Vs()) -> Data:
  Gc.Alt(S.Vars.has(vs, q, x), S.Vars.has(vs, q, 0))

def nought(e: Sh.Exp, +n: U32, +vs: Vs(), +m: Mm.Buffers, +x: U32, o: Yes(Nought(e)), h: {Me.Exp.eval(e, n, vs, m) == Some{x} : Maybe<&2, U32>}) -> {x == 0 : U32}:
  match e:
    case Sh.Exp.k{+y}:
      Equal.trans(U32, x, y, 0, Equal.sym(U32, y, x, K.some.inj(U32, y, x, h)), U.u32.eq(y, 0, o))
    case Sh.Exp.var{_}:
      K.ff({x == 0 : U32}, o)
    case Sh.Exp.at{_, _}:
      K.ff({x == 0 : U32}, o)
    case Sh.Exp.op{_, _, _}:
      K.ff({x == 0 : U32}, o)
    case Sh.Exp.ones{_}:
      K.ff({x == 0 : U32}, o)
    case Sh.Exp.pick{_, _, _}:
      K.ff({x == 0 : U32}, o)
    case Sh.Exp.lane{}:
      K.ff({x == 0 : U32}, o)

def put.now(+q: U32, +x: U32, +vs: Vs(), +y: U32, +e: {y == 0 : U32}, h: Two(q, x, vs)) -> S.Vars.has(Me.With(U32, vs, q, 0, y), q, 0):
  match h:
    case Inl{a}:
      Ps.held.eq(Me.With(U32, vs, q, 0, y), q, y, 0, e, Ps.held.now(vs, q, x, y, a))
    case Inr{a}:
      Ps.held.eq(Me.With(U32, vs, q, 0, y), q, y, 0, e, Ps.held.now(vs, q, 0, y, a))

def put.other(+q: U32, +x: U32, +vs: Vs(), +u: U32, +y: U32, +ne: {U32.is_eq(u, q) == False{} : Bool}, h: Two(q, x, vs)) -> Two(q, x, Me.With(U32, vs, u, 0, y)):
  match h:
    case Inl{a}:
      Inl{Ps.held.other(vs, u, q, x, y, ne, a)}
    case Inr{a}:
      Inr{Ps.held.other(vs, u, q, 0, y, ne, a)}

def two.set(b: Bool, +q: U32, +x: U32, +vs: Vs(), +u: U32, +e: Sh.Exp, +n: U32, +m: Mm.Buffers, +y: U32, +eb: {U32.is_eq(u, q) == b : Bool}, o: Yes(Bool.pick(Bool, b, Nought(e), True{})), p: {Me.Exp.eval(e, n, vs, m) == Some{y} : Maybe<&2, U32>}, h: Two(q, x, vs)) -> Two(q, x, Me.With(U32, vs, u, 0, y)):
  match b:
    case True{}:
      %Equal.sym(U32, u, q, U.u32.eq(u, q, eb)) : Two(q, x, Me.With(U32, vs, _, 0, y))
      Inr{put.now(q, x, vs, y, nought(e, n, vs, m, y, o, p), h)}
    case False{}:
      put.other(q, x, vs, u, y, eb, h)

# LEMMA
def falls(c: Sh.Code, +n: U32, +k: U32, +i: U32, +q: U32, +v0: U32, +ws: Vs(), +m: Mm.Buffers, +s: Me.St, h: {Me.Code.run(c, n, k, i, ws, m) == Some{s} : Mst()}, +o: Yes(Falls(c, q)), +g: Two(q, v0, ws)) -> Two(q, v0, C.St.vs(s)):
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Me.St, Me.St{ws, m}, s, h) : Two(q, v0, C.St.vs(_))
      g
    case Sh.Code.set{+u, +e, +d}:
      X.given(U32, Me.St, Two(q, v0, C.St.vs(s)), Me.Exp.eval(e, n, ws, m), x => Me.Code.run(d, n, k, i, Me.With(U32, ws, u, 0, x), m), s, h,
        +x => p => r => falls(d, n, k, i, q, v0, Me.With(U32, ws, u, 0, x), m, s, r, K.and.r(Bool.pick(Bool, U32.is_eq(u, q), Nought(e), True{}), Falls(d, q), o), two.set(U32.is_eq(u, q), q, v0, ws, u, e, n, m, x, {==}, K.and.l(Bool.pick(Bool, U32.is_eq(u, q), Nought(e), True{}), Falls(d, q), o), p, g)))
    case Sh.Code.put{+b, +y, +e, +d}:
      X.given(U32, Me.St, Two(q, v0, C.St.vs(s)), Me.Exp.eval(y, n, ws, m), +v => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, ws, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, ws, z))), s, h,
        v => p => r => X.given(U32, Me.St, Two(q, v0, C.St.vs(s)), Me.Exp.eval(e, n, ws, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, ws, z)), s, r,
          x => p2 => r2 => X.given(Mm.Buffers, Me.St, Two(q, v0, C.St.vs(s)), Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, ws, z), s, r2, z => p3 => r3 => falls(d, n, k, i, q, v0, ws, z, s, r3, o, g))))
    case Sh.Code.if{+e, +a, +b, +d}:
      +o2 = K.and.r(Falls(a, q), Falls(b, q) && Falls(d, q), o)
      X.given(U32, Me.St, Two(q, v0, C.St.vs(s)), Me.Exp.eval(e, n, ws, m), x => Me.St.then(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m)), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h,
        x => p => r => C.ran(Two(q, v0, C.St.vs(s)), Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m)), us => cs => Me.Code.run(d, n, k, i, us, cs), s, r,
          us => cs => p2 => r2 => falls(d, n, k, i, q, v0, us, cs, s, r2, K.and.r(Falls(b, q), Falls(d, q), o2),
            To.pick.runs(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m), Two(q, v0, us), Me.St{us, cs}, p2,
              p3 => falls(a, n, k, i, q, v0, ws, m, Me.St{us, cs}, p3, K.and.l(Falls(a, q), Falls(b, q) && Falls(d, q), o), g),
              p3 => falls(b, n, k, i, q, v0, ws, m, Me.St{us, cs}, p3, K.and.l(Falls(b, q), Falls(d, q), o2), g)))))
    case Sh.Code.switch{+e, +c2, +d}:
      X.given(U32, Me.St, Two(q, v0, C.St.vs(s)), Me.Exp.eval(e, n, ws, m), x => Me.St.then(Me.Code.run(c2, n, x, 0, ws, m), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h,
        x => p => r => C.ran(Two(q, v0, C.St.vs(s)), Me.Code.run(c2, n, x, 0, ws, m), us => cs => Me.Code.run(d, n, k, i, us, cs), s, r,
          us => cs => p2 => r2 => falls(d, n, k, i, q, v0, us, cs, s, r2, K.and.r(Falls(c2, q), Falls(d, q), o),
            falls(c2, n, x, 0, q, v0, ws, m, Me.St{us, cs}, p2, K.and.l(Falls(c2, q), Falls(d, q), o), g))))
    case Sh.Code.case{+a, +c2}:
      To.pick.runs(U32.is_eq(i, k), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(c2, n, k, U32.inc(i), ws, m), Two(q, v0, C.St.vs(s)), s, h,
        p => falls(a, n, k, i, q, v0, ws, m, s, p, K.and.l(Falls(a, q), Falls(c2, q), o), g),
        p => falls(c2, n, k, U32.inc(i), q, v0, ws, m, s, p, K.and.r(Falls(a, q), Falls(c2, q), o), g))

def turn.falls(+vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +h1: S.Vars.has(vs, Ma.Run(), 1), run: Gt.Runs(Ma.Turn(), 0, 0, vs, v, ws, w)) -> Two(Ma.Run(), 1, ws):
  falls(Ma.Turn(), 0, 0, 0, Ma.Run(), 1, vs, v, Me.St{ws, w}, run, {==}, Inl{h1})

# The size of a half, which the machine never sets
# ------------------------------------------------

def seven.of(+vs: Vs(), +ws: Vs(), h: To.Kept([Ma.Two()], vs, ws)) -> {Iva.Seven(vs) == Iva.Seven(ws) : Iva.Mu()}:
  (a, _) = h
  a

def seven(+c: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +o: To.Yes(To.Code.leaves(c, [Ma.Two()])), run: Gt.Runs(c, k, i, vs, v, ws, w)) -> {Iva.Seven(vs) == Iva.Seven(ws) : Iva.Mu()}:
  seven.of(vs, ws, To.kept(c, 0, k, i, [Ma.Two()], vs, vs, v, Me.St{ws, w}, run, o, To.kept.all([Ma.Two()], vs)))

# The arrays and Flat
# -------------------

# the lane wrote to the arrays, and it is not lent; or it did not, and they are the same
def Flats(+more: Vs(), +own2: Vs(), +us: Vs(), +y: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Gc.Alt(Gc.And({own2 == more : Vs()}, Sc.Buffer.same(z, y, 2)), Gc.And({own2 == Me.With(U32, more, G.Flat(), Ma.Vars.count(), 1) : Vs()}, Gt.Zero(G.Lent(), us, y)))

def still(+c: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +o: Yes(Ck.Code.leaves(c, 2)), run: Gt.Runs(c, k, i, vs, v, ws, w)) -> Sc.Buffer.same(w, v, 2):
  Ck.code(c, 0, k, i, vs, v, 2, Me.St{ws, w}, o, run)

def op(o: Ma.Op, +k: U32, +i: U32, +more: Vs(), +xs: Vs(), +y: Mm.Buffers, +ys: Vs(), +z: Mm.Buffers, quiet: Gt.Op.quiet(o, Gt.Lane.vars(xs, more), y, Gt.Lane.vars(ys, more), z), run: Gt.Runs(Ma.Op.code(o), k, i, xs, y, ys, z)) -> Flats(more, Gt.Op.more(o, more), Gt.Lane.vars(xs, more), y, z):
  match o:
    case Ma.Op.eq{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.eq{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.lt{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.lt{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.kind{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.kind{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.high{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.high{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.low{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.low{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.near{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.near{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.move{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.move{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.add{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.add{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.sub{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.sub{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.mul{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.mul{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.div{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.div{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.mod{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.mod{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.and{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.and{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.or{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.or{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.xor{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.xor{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.shl{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.shl{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.shr{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.shr{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.ones{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.ones{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.zeros{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.zeros{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.log{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.log{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.nat_add{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.nat_add{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.nat_mul{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.nat_mul{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.nat_sub{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.nat_sub{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.tag{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.tag{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.half{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.half{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.with_low{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.with_low{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.slot{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.slot{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.plus{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.plus{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.minus{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.minus{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.span{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.span{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.at{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.at{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.words{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.words{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.keep{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.keep{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.own{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.own{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.cons{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.cons{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.snoc{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.snoc{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.bool{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.bool{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.label{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.label{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.build{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.build{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.odd{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.odd{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.size{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.size{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.load{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.load{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.byte{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.byte{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.flat_get{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.flat_get{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.left{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.left{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.right{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.right{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.from{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.from{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.count{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.count{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.arr{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.arr{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.new{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.new{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.move_two{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.move_two{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.arg{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.arg{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.arg_two{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.arg_two{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.call_arg{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.call_arg{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.call_arg_two{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.call_arg_two{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.store{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.store{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.put{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.put{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.flat_set{}:
      Inr{({==}, quiet)}
    case Ma.Op.set{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.set{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.cell{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.cell{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.cell_two{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.cell_two{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.go{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.go{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.jump{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.jump{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.jump_one{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.jump_one{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.jump_two{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.jump_two{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.goto{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.goto{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.goto_one{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.goto_one{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.call{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.call{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.call_one{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.call_one{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.return{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.return{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.host{}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.host{}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.no{+p}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.no{p}), k, i, xs, y, ys, z, {==}, run))}
    case Ma.Op.flo{+p}:
      Inl{({==}, still(Ma.Op.code(Ma.Op.flo{p}), k, i, xs, y, ys, z, {==}, run))}

def ops.if(b: Bool, +o: Ma.Op, +rest: List<&2, Ma.Op>, +k: U32, +i: U32, +more: Vs(), +xs: Vs(), +y: Mm.Buffers, +ys: Vs(), +z: Mm.Buffers, quiet: Bool.pick(Data, b, Gt.Op.quiet(o, Gt.Lane.vars(xs, more), y, Gt.Lane.vars(ys, more), z), Gt.Ops.quiet(rest, k, U32.inc(i), Gt.Lane.vars(xs, more), y, Gt.Lane.vars(ys, more), z)),
  run: {Bool.pick(R.End(), b, R.Run(Ma.Op.code(o), k, i, xs, y), R.Run(Ma.Ops.cases(rest), k, U32.inc(i), xs, y)) == Some{Me.St{ys, z}} : R.End()},
  next: Gt.Ops.quiet(rest, k, U32.inc(i), Gt.Lane.vars(xs, more), y, Gt.Lane.vars(ys, more), z) -> Gt.Runs(Ma.Ops.cases(rest), k, U32.inc(i), xs, y, ys, z) -> Flats(more, Gt.Ops.more(rest, k, U32.inc(i), more), Gt.Lane.vars(xs, more), y, z)) ->
  Flats(more, Bool.pick(Vs(), b, Gt.Op.more(o, more), Gt.Ops.more(rest, k, U32.inc(i), more)), Gt.Lane.vars(xs, more), y, z):
  match b:
    case True{}:
      op(o, k, i, more, xs, y, ys, z, quiet, run)
    case False{}:
      next(quiet)(run)

def ops(os: List<&2, Ma.Op>, +k: U32, +i: U32, +more: Vs(), +xs: Vs(), +y: Mm.Buffers, +ys: Vs(), +z: Mm.Buffers, quiet: Gt.Ops.quiet(os, k, i, Gt.Lane.vars(xs, more), y, Gt.Lane.vars(ys, more), z), run: Gt.Runs(Ma.Ops.cases(os), k, i, xs, y, ys, z)) ->
  Flats(more, Gt.Ops.more(os, k, i, more), Gt.Lane.vars(xs, more), y, z):
  match os:
    case Nil{}:
      Inl{({==}, still(Ma.End(), k, i, xs, y, ys, z, {==}, run))}
    case Con{+o, +rest}:
      ops.if(U32.is_eq(i, k), o, rest, k, i, more, xs, y, ys, z, quiet, run, p => r => ops(rest, k, U32.inc(i), more, xs, y, ys, z, p, r))

# The pass
# --------

# what is known of the variables of the lane before the turn. w: how many lanes there are, me: which one it is
def Mine(+more: Vs(), +w: U32, +me: U32) -> Data:
  Gc.And(Mu.Owns(more, w), Gt.Own(more, G.Me(), me))

def Rooms(+more: Vs(), +own2: Vs(), +v: Mm.Buffers, +w: Mm.Buffers, +me: U32) -> Data:
  Gc.Alt(Gc.And({own2 == more : Vs()}, Sc.Buffer.same(w, v, 2)), Gc.And({own2 == Me.With(U32, more, G.Flat(), Ma.Vars.count(), 1) : Vs()}, {me == 0 : U32}))

def Past(+vm: Vs(), +more: Vs(), +v: Mm.Buffers, +ws: Vs(), +own2: Vs(), +w: Mm.Buffers, +me: U32) -> Data:
  Gc.And(Gc.And(Gt.Runs(G.Group.pass(), 0, 0, Gt.Lane.vars(vm, more), v, Gt.Lane.vars(ws, own2), w), Gt.Full(ws)), Gc.And(Gc.And({Iva.Seven(vm) == Iva.Seven(ws) : Iva.Mu()}, Two(Ma.Run(), 1, ws)), Rooms(more, own2, v, w, me)))

def head(n: Nat, w: Word(1n+n)) -> Bool:
  match w:
    case WCon{x, _}:
      x

def rest(n: Nat, w: Word(1n+n)) -> Word(n):
  match w:
    case WCon{_, t}:
      t

def or.bit(x: Bool, y: Bool, h: {Bool.or(x, y) == False{} : Bool}) -> {x == False{} : Bool}:
  match x:
    case True{}:
      h
    case False{}:
      {==}

def or.word(n: Nat, a: Word(n), b: Word(n), +h: {Word.or(n, a, b) == Word.zero(n) : Word(n)}) -> {a == Word.zero(n) : Word(n)}:
  match n a b:
    case 0n WNil{} _:
      {==}
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      Wd.con2.eq(p, x, False{}, t, Word.zero(p), or.bit(x, y, Equal.cong(Word(1n+p), Bool, w => head(p, w), WCon{Bool.or(x, y), Word.or(p, t, u)}, WCon{False{}, Word.zero(p)}, h)),
        or.word(p, t, u, Equal.cong(Word(1n+p), Word(p), w => rest(p, w), WCon{Bool.or(x, y), Word.or(p, t, u)}, WCon{False{}, Word.zero(p)}, h)))

def bits(x: U32) -> Word(Nu.n32()):
  match x:
    case U32{w}:
      w

def or.zero(a: U32, b: U32, h: {U32.or(a, b) == 0 : U32}) -> {a == 0 : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(Nu.n32()), U32, w => U32{w}, x, Word.zero(Nu.n32()), or.word(Nu.n32(), x, y, Equal.cong(U32, Word(Nu.n32()), z => bits(z), U32{Word.or(Nu.n32(), x, y)}, 0, h)))

# a lane that is not lent is the first one
def first.of(+me: U32, +as: Maybe<&2, U32>, h: {Maybe.bind(&2, U32, U32, Some{me}, x => Maybe.bind(&2, U32, U32, as, y => Some{U32.or(x, y)})) == Some{0} : Maybe<&2, U32>}) -> {me == 0 : U32}:
  match as:
    case None{}:
      K.ff({me == 0 : U32}, Equal.cong(Maybe<&2, U32>, Bool, m => Maybe.is_some(&2, U32, m), None{}, Some{0}, h))
    case Some{+y}:
      or.zero(me, y, K.some.inj(U32, U32.or(me, y), 0, h))

def first(+xs: Vs(), +more: Vs(), +y: Mm.Buffers, +me: U32, +f: Gt.Full(xs), +o: Gt.Own(more, G.Me(), me), z: Gt.Zero(G.Lent(), Gt.Lane.vars(xs, more), y)) -> {me == 0 : U32}:
  first.of(me, Me.At(U32, Gt.Lane.vars(xs, more), G.Aside(), 0), (%Gt.own(xs, more, G.Me(), me, f, {==}, o) : {Maybe.bind(&2, U32, U32, _, x => Maybe.bind(&2, U32, U32, Me.At(U32, Gt.Lane.vars(xs, more), G.Aside(), 0), y => Some{U32.or(x, y)})) == Some{0} : Maybe<&2, U32>}; z))

def rooms(+more: Vs(), +own2: Vs(), +xs: Vs(), +y: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +me: U32, +f: Gt.Full(xs), +o: Gt.Own(more, G.Me(), me), +a: Sc.Buffer.same(y, v, 2), +b: Sc.Buffer.same(w, z, 2), h: Flats(more, own2, Gt.Lane.vars(xs, more), y, z)) -> Rooms(more, own2, v, w, me):
  match h:
    case Inl{Tuple{e, +s}}:
      Inl{(e, Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 2), Mm.Buffers.at(z, 2), Mm.Buffers.at(v, 2), b, Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(z, 2), Mm.Buffers.at(y, 2), Mm.Buffers.at(v, 2), s, a)))}
    case Inr{Tuple{e, g}}:
      Inr{(e, first(xs, more, y, me, f, o, g))}

# the turn of the machine
def whole(+vm: Vs(), +more: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +wd: U32, +me: U32, m: Gt.Mid, +full: Gt.Full(vm), +own: Mine(more, wd, me), +h1: S.Vars.has(vm, Ma.Run(), 1), mid: Gt.Mid.is(vm, v, m), +q: Gt.Mid.quiet(m, more), +run: Gt.Runs(Ma.Turn(), 0, 0, vm, v, ws, w)) -> Hp.Ex(Vs(), own2 => Past(vm, more, v, ws, own2, w, me)):
  match m own mid:
    case Gt.Mid{+k, +xs, +y, +ys, +z} Tuple{Tuple{Tuple{+g0, +a0}, Tuple{+st, _}}, +hme} Tuple{+h, Tuple{+a, +ca}}:
      +td = Ma.Tested(Ks.Turn.tail())
      +last = Equal.trans(R.End(), R.Run(td, 0, 0, ys, z), R.Run(Ma.Turn(), 0, 0, vm, v), Some{Me.St{ws, w}}, Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vm, v), R.Run(td, 0, 0, ys, z), Gt.turn.last(k, vm, v, xs, y, ys, z, h, a, ca)), run)
      (Gt.Ops.more(Ma.Ops.all(), k, 0, more), ((Gt.pass(vm, more, v, {Gt.Mid{k, xs, y, ys, z} : Gt.Mid}, ws, w, full, g0, a0, st, (h, (a, ca)), q, run), Gt.turn.full(vm, v, ws, w, full, run)), ((seven(Ma.Turn(), 0, 0, vm, v, ws, w, {==}, run), turn.falls(vm, v, ws, w, h1, run)),
        rooms(more, Gt.Ops.more(Ma.Ops.all(), k, 0, more), xs, y, z, v, w, me, Gt.wide.full(Ks.Turn.head(), 0, 0, vm, v, xs, y, {==}, full, h), hme, still(Ks.Turn.head(), 0, 0, vm, v, xs, y, {==}, h), still(td, 0, 0, ys, z, ws, w, {==}, last), ops(Ma.Ops.all(), k, 0, more, xs, y, ys, z, q, ca)))))

# a turn that reads 0
def none.seven(+us: Vs()) -> {Iva.Seven(us) == Iva.Seven(Gt.Heads.none(us)) : Iva.Mu()}:
  +a = Me.With(U32, us, Ma.RL(), 0, 0)
  +b = Me.With(U32, a, Ma.RH(), 0, 0)
  K.trans3(Iva.Mu(), Iva.Seven(us), Iva.Seven(a), Iva.Seven(b), Iva.Seven(Gt.Heads.none(us)), Equal.sym(Iva.Mu(), Iva.Seven(a), Iva.Seven(us), To.with.other(us, Ma.RL(), Ma.Two(), 0, 0, {==})), Equal.sym(Iva.Mu(), Iva.Seven(b), Iva.Seven(a), To.with.other(a, Ma.RH(), Ma.Two(), 0, 0, {==})),
    Equal.sym(Iva.Mu(), Iva.Seven(Gt.Heads.none(us)), Iva.Seven(b), To.with.other(b, Ma.Many.var(), Ma.Two(), 0, 1, {==})))

def none.run(+us: Vs(), h: Two(Ma.Run(), 1, us)) -> Two(Ma.Run(), 1, Gt.Heads.none(us)):
  +a = Me.With(U32, us, Ma.RL(), 0, 0)
  +b = Me.With(U32, a, Ma.RH(), 0, 0)
  put.other(Ma.Run(), 1, b, Ma.Many.var(), 1, {==}, put.other(Ma.Run(), 1, a, Ma.RH(), 0, {==}, put.other(Ma.Run(), 1, us, Ma.RL(), 0, {==}, h)))

def none.full(+us: Vs(), +f: Gt.Full(us)) -> Gt.Full(Gt.Heads.none(us)):
  +a = Me.With(U32, us, Ma.RL(), 0, 0)
  +b = Me.With(U32, a, Ma.RH(), 0, 0)
  Equal.trans(Vs(), Gt.Shape(Gt.Heads.none(us)), Gt.Shape(b), Gt.First(), Gt.shape.with(b, Ma.Many.var(), 0, 1), Equal.trans(Vs(), Gt.Shape(b), Gt.Shape(a), Gt.First(), Gt.shape.with(a, Ma.RH(), 0, 0), Equal.trans(Vs(), Gt.Shape(a), Gt.Shape(us), Gt.First(), Gt.shape.with(us, Ma.RL(), 0, 0), f)))

def app(+us: Vs(), +more: Vs(), +i: U32, +x: U32, +f: Gt.Full(us), h: Sc.Yes(Gt.Has(Gt.First(), i, 0))) -> {Me.With(U32, Gt.Lane.vars(us, more), i, 0, x) == Gt.Lane.vars(Me.With(U32, us, i, 0, x), more) : Vs()}:
  Gt.with.app(us, more, i, 0, x, (%Equal.sym(Vs(), Gt.Shape(us), Gt.First(), f) : Sc.Yes(Gt.Has(_, i, 0)); h))

def none.wide(+us: Vs(), +more: Vs(), +f: Gt.Full(us)) -> {Gt.Heads.none(Gt.Lane.vars(us, more)) == Gt.Lane.vars(Gt.Heads.none(us), more) : Vs()}:
  +a = Me.With(U32, us, Ma.RL(), 0, 0)
  +b = Me.With(U32, a, Ma.RH(), 0, 0)
  +fa = {Equal.trans(Vs(), Gt.Shape(a), Gt.Shape(us), Gt.First(), Gt.shape.with(us, Ma.RL(), 0, 0), f) : Gt.Full(a)}
  +fb = {Equal.trans(Vs(), Gt.Shape(b), Gt.Shape(a), Gt.First(), Gt.shape.with(a, Ma.RH(), 0, 0), fa) : Gt.Full(b)}
  K.trans3(Vs(), Gt.Heads.none(Gt.Lane.vars(us, more)), Me.With(U32, Me.With(U32, Gt.Lane.vars(a, more), Ma.RH(), 0, 0), Ma.Many.var(), 0, 1), Me.With(U32, Gt.Lane.vars(b, more), Ma.Many.var(), 0, 1), Gt.Lane.vars(Gt.Heads.none(us), more),
    Equal.cong(Vs(), Vs(), x => Me.With(U32, Me.With(U32, x, Ma.RH(), 0, 0), Ma.Many.var(), 0, 1), Me.With(U32, Gt.Lane.vars(us, more), Ma.RL(), 0, 0), Gt.Lane.vars(a, more), app(us, more, Ma.RL(), 0, f, {==})),
    Equal.cong(Vs(), Vs(), x => Me.With(U32, x, Ma.Many.var(), 0, 1), Me.With(U32, Gt.Lane.vars(a, more), Ma.RH(), 0, 0), Gt.Lane.vars(b, more), app(a, more, Ma.RH(), 0, fa, {==})), app(b, more, Ma.Many.var(), 1, fb, {==}))

def blank(+vm: Vs(), +more: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +wd: U32, +me: U32, +full: Gt.Full(vm), +own: Mine(more, wd, me), +h1: S.Vars.has(vm, Ma.Run(), 1), h: Ah.Blank(vm, more, v, ws, w)) -> Hp.Ex(Vs(), own2 => Past(vm, more, v, ws, own2, w, me)):
  match own h:
    case Tuple{Tuple{Tuple{+g0, +a0}, Tuple{+st, _}}, _} Tuple{+us, Tuple{+y, Tuple{Tuple{+hd, +a}, Tuple{Tuple{Tuple{+x, Tuple{+t, +ne}}, Tuple{+m, Tuple{+hm, +nm}}}, +last}}}}:
      +k = Ma.Op.number(Ma.Op.flat_get{})
      +td = Ma.Tested(Ks.Turn.tail())
      +ys = Gt.Heads.none(us)
      +f1 = Gt.wide.full(Ks.Turn.head(), 0, 0, vm, v, us, y, {==}, full, hd)
      +f2 = none.full(us, f1)
      +c = {(%none.wide(us, more, f1) : Gt.Runs(G.Group.op(Ma.Op.flat_get{}), k, k, Gt.Lane.vars(us, more), y, _, y); Gt.heads.none(k, k, Gt.Lane.vars(us, more), y, x, t, ne, m, hm, nm)) : Gt.Runs(G.Group.cases(Ma.Ops.all()), k, 0, Gt.Lane.vars(us, more), y, Gt.Lane.vars(ys, more), y)}
      (more, ((Gt.skip(Ma.V(G.Stage()), Gt.Group.boards(), G.Group.turn(), 0, 0, Gt.Lane.vars(vm, more), v, Gt.Lane.vars(ws, more), w, Gt.own(vm, more, G.Stage(), 0, full, {==}, st),
          Gt.turn.by(k, vm, more, v, us, y, ys, more, y, ws, w, full, f2, g0, a0, hd, a, c, last)), Gt.wide.full(td, 0, 0, ys, y, ws, w, {==}, f2, last)),
        ((K.trans3(Iva.Mu(), Iva.Seven(vm), Iva.Seven(us), Iva.Seven(ys), Iva.Seven(ws), seven(Ks.Turn.head(), 0, 0, vm, v, us, y, {==}, hd), none.seven(us), seven(td, 0, 0, ys, y, ws, w, {==}, last)),
            falls(td, 0, 0, 0, Ma.Run(), 1, ys, y, Me.St{ws, w}, last, {==}, none.run(us, falls(Ks.Turn.head(), 0, 0, 0, Ma.Run(), 1, vm, v, Me.St{us, y}, hd, {==}, Inl{h1})))),
          Inl{({==}, Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 2), Mm.Buffers.at(y, 2), Mm.Buffers.at(v, 2), still(td, 0, 0, ys, y, ws, w, {==}, last), still(Ks.Turn.head(), 0, 0, vm, v, us, y, {==}, hd)))})))

def no.zero(-G: Data, +e: Sh.Exp, +us: Vs(), +v: Mm.Buffers, +z: U32, a: R.Is(e, us, v, z), n: {U32.is_ne(z, 0) == True{} : Bool}, h: Gt.Zero(e, us, v)) -> G:
  K.ff(G, Equal.trans(Bool, False{}, U32.is_ne(z, 0), True{}, Equal.sym(Bool, U32.is_ne(z, 0), False{}, Equal.cong(U32, Bool, c => U32.is_ne(c, 0), z, 0,
    K.some.inj(U32, z, 0, Equal.trans(Maybe<&2, U32>, Some{z}, Me.Exp.eval(e, 0, us, v), Some{0}, Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, 0, us, v), Some{z}, a), h)))), n))

# no such word is read
def no.both(+us: Vs(), +v: Mm.Buffers, s: Gc.Alt(Gt.Zero(Gt.Arrays.test(), us, v), Gt.Zero(Ma.V(G.Me()), us, v)), h: Gc.And(Mu.Header(us, v), Mu.Helper(us, v))) -> Empty:
  match s h:
    case Inl{s} Tuple{Tuple{+z, Tuple{a, n}}, _}:
      no.zero(Empty, Gt.Arrays.test(), us, v, z, a, n, s)
    case Inr{s} Tuple{_, Tuple{+z, Tuple{a, n}}}:
      no.zero(Empty, Ma.V(G.Me()), us, v, z, a, n, s)

def no.heads(m: Gt.Mid, +more: Vs(), s: Ah.Seen(m, more), h: Mu.Mid.heads(m, more)) -> Empty:
  match m s h:
    case Gt.Mid{+k, +xs, +y, _, _} s Tuple{+e, h}:
      no.both(Gt.Lane.vars(xs, more), y, (%e : Gt.Only(U32.is_eq(_, Ma.Op.number(Ma.Op.flat_get{})), Gc.Alt(Gt.Zero(Gt.Arrays.test(), Gt.Lane.vars(xs, more), y), Gt.Zero(Ma.V(G.Me()), Gt.Lane.vars(xs, more), y))); s), h)

def quiet(+m: Gt.Mid, +more: Vs(), s: Ah.Seen(m, more), h: Gc.Alt(Gt.Mid.quiet(m, more), Mu.Mid.heads(m, more))) -> Gt.Mid.quiet(m, more):
  match h:
    case Inl{q}:
      q
    case Inr{b}:
      Empty.absurd(Gt.Mid.quiet(m, more), no.heads(m, more, s, b))

# LEMMA. n: the number of the lane
def turned(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +ws: Vs(), +w: Mm.Buffers, +se: V.Sees(Gt.Lane.vars(vm, more), v, bs, start, size), +l: Tl.Long(Me.St{Gt.Lane.vars(vm, more), bs}), +full: Gt.Full(vm), +own: Mine(more, wd, me), +h1: S.Vars.has(vm, Ma.Run(), 1),
  +mu: Mu.Mute(L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs})), t: Ah.Turned(vm, more, v, ws, w)) -> Hp.Ex(Vs(), own2 => Past(vm, more, v, ws, own2, w, me)):
  match own t:
    case Tuple{+ow, _} Inl{Tuple{+run, Tuple{+m, Tuple{+mid, Tuple{+fr, +s}}}}}:
      whole(vm, more, v, ws, w, wd, me, m, full, own, h1, mid, quiet(m, more, s, Mu.mute(n, vm, more, v, bs, start, size, wd, m, se, l, full, ow, mid, fr, mu)), run)
    case _ Inr{b}:
      blank(vm, more, v, ws, w, wd, me, full, own, h1, b)
