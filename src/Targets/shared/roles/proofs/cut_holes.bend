# A cut with many holes
# =====================
#
# FACT two: when the code has a cut with the holes ha and one with hb, then it has one with the holes hc under both (cover.bend). FACT many: so a code
# that has a cut with each of the levels hs alone has one with all of them. FACT table: for an entry of the table of the cuts of a program, the code
# of its frame has a cut with all holes of the offer that main sends with its mask (Block.is_cut of state.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/scan.bend as Sc
import ../../../../Compiler/Native/proofs/cover.bend as Cv
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../cut.bend as Cu
import ./cut_found.bend as F
import ./cut_offer.bend as O
import ./cut_quiet.bend as Q
import ./cut_real.bend as Cr
import ./mask_bits.bend as Mb
import ./state.bend as St

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def MC() -> Data:
  Maybe<&2, Fl.Code>

def MH() -> Data:
  Maybe<&2, Nc.Holes()>

# One instruction
# ---------------

# z: the holes after it with hc, which stay under those with ha and hb, h1a and h1b
def Res(+z: MH(), +h1a: Nc.Holes(), +h1b: Nc.Holes()) -> Data:
  A.Ex(Nc.Holes(), h => K.P2({z == Some{h} : MH()}, K.P2(T(Cv.Under(h, h1a, h1b)), Q.In(h1a, h))))

def res.eq(+z: MH(), +ha: Nc.Holes(), +hb: Nc.Holes(), +h1a: Nc.Holes(), +h1b: Nc.Holes(), +a: {Some{ha} == Some{h1a} : MH()}, +b: {Some{hb} == Some{h1b} : MH()}, r: Res(z, ha, hb)) -> Res(z, h1a, h1b):
  %K.some.inj(Nc.Holes(), ha, h1a, a) : Res(z, _, h1b)
  %K.some.inj(Nc.Holes(), hb, h1b, b) : Res(z, ha, _)
  r

# a new hole n that one of the two has
def under.a(+n: Nat, +hc: Nc.Holes(), +ha: Nc.Holes(), +hb: Nc.Holes(), +u: T(Cv.Under(hc, ha, hb))) -> T(Cv.Under(Con{n, hc}, Con{n, ha}, hb)):
  K.and.i(Bool.or(Nc.Holes.has(Con{n, ha}, n), Nc.Holes.has(hb, n)), Cv.Under(hc, Con{n, ha}, hb), Bo.or.l(Nc.Holes.has(Con{n, ha}, n), Nc.Holes.has(hb, n), Cv.has.first(n, ha)), Cv.under.wide(hc, ha, hb, n, u))

def under.b(+n: Nat, +hc: Nc.Holes(), +ha: Nc.Holes(), +hb: Nc.Holes(), +u: T(Cv.Under(hc, ha, hb))) -> T(Cv.Under(Con{n, hc}, ha, Con{n, hb})):
  K.and.i(Bool.or(Nc.Holes.has(ha, n), Nc.Holes.has(Con{n, hb}, n)), Cv.Under(hc, ha, Con{n, hb}), Bo.or.r(Nc.Holes.has(ha, n), Nc.Holes.has(Con{n, hb}, n), Cv.has.first(n, hb)), Cv.under.wide2(hc, ha, hb, n, u))

# ta, tb, tc: the operation has its values with each of the holes. z: it makes a cell
def op.res(ta: Bool, tb: Bool, tc: Bool, z: Bool, +n: Nat, +ha: Nc.Holes(), +hb: Nc.Holes(), +hc: Nc.Holes(), +u: T(Cv.Under(hc, ha, hb)), +w: Q.In(ha, hc), +h1a: Nc.Holes(), +h1b: Nc.Holes(),
  cov: T(ta) -> T(tb) -> T(tc), low: T(tc) -> T(ta), +a: {Nc.Op.holes.if(ta, z, n, ha) == Some{h1a} : MH()}, +b: {Nc.Op.holes.if(tb, z, n, hb) == Some{h1b} : MH()}) -> Res(Nc.Op.holes.if(tc, z, n, hc), h1a, h1b):
  match ta tb tc z:
    case True{} True{} True{} True{}:
      res.eq(Some{hc}, ha, hb, h1a, h1b, a, b, (hc, ({==}, (u, w))))
    case True{} True{} True{} False{}:
      res.eq(Some{hc}, ha, hb, h1a, h1b, a, b, (hc, ({==}, (u, w))))
    case True{} True{} False{} True{}:
      K.ff(Res(Nc.Op.holes.if(False{}, True{}, n, hc), h1a, h1b), cov({==})({==}))
    case True{} True{} False{} False{}:
      K.ff(Res(Nc.Op.holes.if(False{}, False{}, n, hc), h1a, h1b), cov({==})({==}))
    case True{} False{} True{} True{}:
      res.eq(Some{hc}, ha, Con{n, hb}, h1a, h1b, a, b, (hc, ({==}, (Cv.under.wide2(hc, ha, hb, n, u), w))))
    case True{} False{} True{} False{}:
      K.none.some(Nc.Holes(), Res(Nc.Op.holes.if(True{}, False{}, n, hc), h1a, h1b), h1b, b)
    case True{} False{} False{} True{}:
      res.eq(Some{Con{n, hc}}, ha, Con{n, hb}, h1a, h1b, a, b, (Con{n, hc}, ({==}, (under.b(n, hc, ha, hb, u), Q.in.wide(ha, hc, n, w)))))
    case True{} False{} False{} False{}:
      K.none.some(Nc.Holes(), Res(Nc.Op.holes.if(False{}, False{}, n, hc), h1a, h1b), h1b, b)
    case False{} True{} True{} True{}:
      K.ff(Res(Nc.Op.holes.if(True{}, True{}, n, hc), h1a, h1b), low({==}))
    case False{} True{} True{} False{}:
      K.ff(Res(Nc.Op.holes.if(True{}, False{}, n, hc), h1a, h1b), low({==}))
    case False{} True{} False{} True{}:
      res.eq(Some{Con{n, hc}}, Con{n, ha}, hb, h1a, h1b, a, b, (Con{n, hc}, ({==}, (under.a(n, hc, ha, hb, u), F.in.both(ha, hc, n, w)))))
    case False{} True{} False{} False{}:
      K.none.some(Nc.Holes(), Res(Nc.Op.holes.if(False{}, False{}, n, hc), h1a, h1b), h1a, a)
    case False{} False{} True{} True{}:
      K.ff(Res(Nc.Op.holes.if(True{}, True{}, n, hc), h1a, h1b), low({==}))
    case False{} False{} True{} False{}:
      K.ff(Res(Nc.Op.holes.if(True{}, False{}, n, hc), h1a, h1b), low({==}))
    case False{} False{} False{} True{}:
      res.eq(Some{Con{n, hc}}, Con{n, ha}, Con{n, hb}, h1a, h1b, a, b, (Con{n, hc}, ({==}, (under.a(n, hc, ha, Con{n, hb}, Cv.under.wide2(hc, ha, hb, n, u)), F.in.both(ha, hc, n, w)))))
    case False{} False{} False{} False{}:
      K.none.some(Nc.Holes(), Res(Nc.Op.holes.if(False{}, False{}, n, hc), h1a, h1b), h1a, a)

def use.res(ta: Bool, tb: Bool, tc: Bool, +ha: Nc.Holes(), +hb: Nc.Holes(), +hc: Nc.Holes(), +u: T(Cv.Under(hc, ha, hb)), +w: Q.In(ha, hc), +h1a: Nc.Holes(), +h1b: Nc.Holes(),
  cov: T(ta) -> T(tb) -> T(tc), +a: {Nc.Holes.when(ta, ha) == Some{h1a} : MH()}, +b: {Nc.Holes.when(tb, hb) == Some{h1b} : MH()}) -> Res(Nc.Holes.when(tc, hc), h1a, h1b):
  match ta tb tc:
    case True{} True{} True{}:
      res.eq(Some{hc}, ha, hb, h1a, h1b, a, b, (hc, ({==}, (u, w))))
    case True{} True{} False{}:
      K.ff(Res(Nc.Holes.when(False{}, hc), h1a, h1b), cov({==})({==}))
    case True{} False{} _:
      K.none.some(Nc.Holes(), Res(Nc.Holes.when(tc, hc), h1a, h1b), h1b, b)
    case False{} _ _:
      K.none.some(Nc.Holes(), Res(Nc.Holes.when(tc, hc), h1a, h1b), h1a, a)

def map.is(m: MC(), -i: Fl.Code -> Fl.Code, h: T(Maybe.is_some(&2, Fl.Code, m))) -> T(Maybe.is_some(&2, Fl.Code, Maybe.map(&2, Fl.Code, Fl.Code, i, m))):
  match m:
    case Some{_}:
      {==}
    case None{}:
      h

# the rest of the code has a cut, so the whole has one
def rest.is(+z: MH(), -i: Fl.Code -> Fl.Code, +d: Fl.Code, +n: Nat, +e: Cu.End, +h1a: Nc.Holes(), +h1b: Nc.Holes(), x: Res(z, h1a, h1b), ih: @+h: Nc.Holes() -> @+u: T(Cv.Under(h, h1a, h1b)) -> @+w: Q.In(h1a, h) -> T(O.is.cut(d, n, h, e))) ->
  T(Maybe.is_some(&2, Fl.Code, Cu.Code.bind(z, h => Cu.Code.cut(d, n, h, e), i))):
  (+h, (+q, (+u, +w))) = x
  %Equal.sym(MH(), z, Some{h}, q) : T(Maybe.is_some(&2, Fl.Code, Cu.Code.bind(_, h => Cu.Code.cut(d, n, h, e), i)))
  map.is(Cu.Code.cut(d, n, h, e), i, ih(h)(u)(w))

# The push
# --------

def last.beside(s: Nc.Reads, h: T(Cu.Reads.is_last(s))) -> T(Nc.Reads.is_beside(s)):
  match s:
    case Nc.Reads{True{}, True{}, _}:
      {==}
    case Nc.Reads{True{}, False{}, _}:
      h
    case Nc.Reads{False{}, _, _}:
      h

def push.is(+d: Fl.Code, +x: Fl.Code, +n: Nat, +ha: Nc.Holes(), +hb: Nc.Holes(), +hc: Nc.Holes(), +u: T(Cv.Under(hc, ha, hb)), +w: Q.In(ha, hc), +a: T(Cu.Reads.is_last(Nc.Code.scan(d, n, ha, Nil{}))), +b: T(Cu.Reads.is_last(Nc.Code.scan(d, n, hb, Nil{})))) ->
  T(Maybe.is_some(&2, Fl.Code, Cu.Code.when(Cu.Reads.is_last(Nc.Code.scan(d, n, hc, Nil{})), x))):
  +sa = Nc.Code.scan(d, n, ha, Nil{})
  +sb = Nc.Code.scan(d, n, hb, Nil{})
  +sc = Nc.Code.scan(d, n, hc, Nil{})
  Equal.trans(Bool, Maybe.is_some(&2, Fl.Code, Cu.Code.when(Cu.Reads.is_last(sc), x)), Cu.Reads.is_last(sc), True{}, O.when.some(Cu.Reads.is_last(sc), x),
    (%O.last.beside(sc, Q.quiet(d, ha, hc, w, n, F.last.quiet(sa, a))) : T(_); Cv.beside.cover(d, n, ha, hb, hc, u, last.beside(sa, a), last.beside(sb, b))))

# The code
# --------

# FACT
def two(c: Fl.Code, +n: Nat, +e: Cu.End, +ha: Nc.Holes(), +hb: Nc.Holes(), +hc: Nc.Holes(), +u: T(Cv.Under(hc, ha, hb)), +w: Q.In(ha, hc), +ra: Fl.Code, +a: {Cu.Code.cut(c, n, ha, e) == Some{ra} : MC()}, +rb: Fl.Code, +b: {Cu.Code.cut(c, n, hb, e) == Some{rb} : MC()}) -> T(O.is.cut(c, n, hc, e)):
  match c:
    case Fl.Code.push{+g, +as, +d}:
      +x = Cu.End.code(e, g, as, d)
      push.is(d, x, n, ha, hb, hc, u, w, O.when.yes(Cu.Reads.is_last(Nc.Code.scan(d, n, ha, Nil{})), x, ra, a), O.when.yes(Cu.Reads.is_last(Nc.Code.scan(d, n, hb, Nil{})), x, rb, b))
    case Fl.Code.op{+o, +d}:
      O.next.use(Nc.Op.holes(o, n, ha), d, 1n+n, e, T(O.is.cut(Fl.Code.op{o, d}, n, hc, e)), O.next.of(Nc.Op.holes(o, n, ha), x => Fl.Code.op{o, x}, d, 1n+n, e, ra, a), +h1a => +a1 => +r1 => +q1 =>
        O.next.use(Nc.Op.holes(o, n, hb), d, 1n+n, e, T(O.is.cut(Fl.Code.op{o, d}, n, hc, e)), O.next.of(Nc.Op.holes(o, n, hb), x => Fl.Code.op{o, x}, d, 1n+n, e, rb, b), +h1b => +b1 => +r2 => +q2 =>
          rest.is(Nc.Op.holes(o, n, hc), x => Fl.Code.op{o, x}, d, 1n+n, e, h1a, h1b, op.res(Nc.Op.is_there(o, ha), Nc.Op.is_there(o, hb), Nc.Op.is_there(o, hc), Nc.Op.is_cell(o), n, ha, hb, hc, u, w, h1a, h1b, +p => +q => Cv.op.cover(o, ha, hb, hc, u, p, q), +p => Cv.op.cover(o, hc, hc, ha, w, p, p), a1, b1), +h => +u1 => +w1 => two(d, 1n+n, e, h1a, h1b, h, u1, w1, r1, q1, r2, q2))))
    case Fl.Code.open{+o, +d}:
      O.next.use(Nc.Holes.when(Nc.Atom.is_there(o, ha), ha), d, 2n+n, e, T(O.is.cut(Fl.Code.open{o, d}, n, hc, e)), O.next.of(Nc.Holes.when(Nc.Atom.is_there(o, ha), ha), x => Fl.Code.open{o, x}, d, 2n+n, e, ra, a), +h1a => +a1 => +r1 => +q1 =>
        O.next.use(Nc.Holes.when(Nc.Atom.is_there(o, hb), hb), d, 2n+n, e, T(O.is.cut(Fl.Code.open{o, d}, n, hc, e)), O.next.of(Nc.Holes.when(Nc.Atom.is_there(o, hb), hb), x => Fl.Code.open{o, x}, d, 2n+n, e, rb, b), +h1b => +b1 => +r2 => +q2 =>
          rest.is(Nc.Holes.when(Nc.Atom.is_there(o, hc), hc), x => Fl.Code.open{o, x}, d, 2n+n, e, h1a, h1b, use.res(Nc.Atom.is_there(o, ha), Nc.Atom.is_there(o, hb), Nc.Atom.is_there(o, hc), ha, hb, hc, u, w, h1a, h1b, +p => +q => Cv.atom.cover(o, ha, hb, hc, u, p, q), a1, b1), +h => +u1 => +w1 => two(d, 2n+n, e, h1a, h1b, h, u1, w1, r1, q1, r2, q2))))
    case Fl.Code.split{+q0, +o, +d}:
      O.next.use(Nc.Holes.when(Nc.Atom.is_there(o, ha), ha), d, 2n+n, e, T(O.is.cut(Fl.Code.split{q0, o, d}, n, hc, e)), O.next.of(Nc.Holes.when(Nc.Atom.is_there(o, ha), ha), x => Fl.Code.split{q0, o, x}, d, 2n+n, e, ra, a), +h1a => +a1 => +r1 => +q1 =>
        O.next.use(Nc.Holes.when(Nc.Atom.is_there(o, hb), hb), d, 2n+n, e, T(O.is.cut(Fl.Code.split{q0, o, d}, n, hc, e)), O.next.of(Nc.Holes.when(Nc.Atom.is_there(o, hb), hb), x => Fl.Code.split{q0, o, x}, d, 2n+n, e, rb, b), +h1b => +b1 => +r2 => +q2 =>
          rest.is(Nc.Holes.when(Nc.Atom.is_there(o, hc), hc), x => Fl.Code.split{q0, o, x}, d, 2n+n, e, h1a, h1b, use.res(Nc.Atom.is_there(o, ha), Nc.Atom.is_there(o, hb), Nc.Atom.is_there(o, hc), ha, hb, hc, u, w, h1a, h1b, +p => +q => Cv.atom.cover(o, ha, hb, hc, u, p, q), a1, b1), +h => +u1 => +w1 => two(d, 2n+n, e, h1a, h1b, h, u1, w1, r1, q1, r2, q2))))
    case Fl.Code.unpair{+o, +d}:
      O.next.use(Nc.Holes.when(Nc.Atom.is_there(o, ha), ha), d, 3n+n, e, T(O.is.cut(Fl.Code.unpair{o, d}, n, hc, e)), O.next.of(Nc.Holes.when(Nc.Atom.is_there(o, ha), ha), x => Fl.Code.unpair{o, x}, d, 3n+n, e, ra, a), +h1a => +a1 => +r1 => +q1 =>
        O.next.use(Nc.Holes.when(Nc.Atom.is_there(o, hb), hb), d, 3n+n, e, T(O.is.cut(Fl.Code.unpair{o, d}, n, hc, e)), O.next.of(Nc.Holes.when(Nc.Atom.is_there(o, hb), hb), x => Fl.Code.unpair{o, x}, d, 3n+n, e, rb, b), +h1b => +b1 => +r2 => +q2 =>
          rest.is(Nc.Holes.when(Nc.Atom.is_there(o, hc), hc), x => Fl.Code.unpair{o, x}, d, 3n+n, e, h1a, h1b, use.res(Nc.Atom.is_there(o, ha), Nc.Atom.is_there(o, hb), Nc.Atom.is_there(o, hc), ha, hb, hc, u, w, h1a, h1b, +p => +q => Cv.atom.cover(o, ha, hb, hc, u, p, q), a1, b1), +h => +u1 => +w1 => two(d, 3n+n, e, h1a, h1b, h, u1, w1, r1, q1, r2, q2))))
    case Fl.Code.pair{+q0, +o, +d}:
      O.next.use(Nc.Holes.when(Nc.Atom.is_there(o, ha), ha), d, 2n+n, e, T(O.is.cut(Fl.Code.pair{q0, o, d}, n, hc, e)), O.next.of(Nc.Holes.when(Nc.Atom.is_there(o, ha), ha), x => Fl.Code.pair{q0, o, x}, d, 2n+n, e, ra, a), +h1a => +a1 => +r1 => +q1 =>
        O.next.use(Nc.Holes.when(Nc.Atom.is_there(o, hb), hb), d, 2n+n, e, T(O.is.cut(Fl.Code.pair{q0, o, d}, n, hc, e)), O.next.of(Nc.Holes.when(Nc.Atom.is_there(o, hb), hb), x => Fl.Code.pair{q0, o, x}, d, 2n+n, e, rb, b), +h1b => +b1 => +r2 => +q2 =>
          rest.is(Nc.Holes.when(Nc.Atom.is_there(o, hc), hc), x => Fl.Code.pair{q0, o, x}, d, 2n+n, e, h1a, h1b, use.res(Nc.Atom.is_there(o, ha), Nc.Atom.is_there(o, hb), Nc.Atom.is_there(o, hc), ha, hb, hc, u, w, h1a, h1b, +p => +q => Cv.atom.cover(o, ha, hb, hc, u, p, q), a1, b1), +h => +u1 => +w1 => two(d, 2n+n, e, h1a, h1b, h, u1, w1, r1, q1, r2, q2))))
    case Fl.Code.data{+o, +d}:
      O.next.use(Nc.Holes.when(Nc.Atom.is_there(o, ha), ha), d, n, e, T(O.is.cut(Fl.Code.data{o, d}, n, hc, e)), O.next.of(Nc.Holes.when(Nc.Atom.is_there(o, ha), ha), x => Fl.Code.data{o, x}, d, n, e, ra, a), +h1a => +a1 => +r1 => +q1 =>
        O.next.use(Nc.Holes.when(Nc.Atom.is_there(o, hb), hb), d, n, e, T(O.is.cut(Fl.Code.data{o, d}, n, hc, e)), O.next.of(Nc.Holes.when(Nc.Atom.is_there(o, hb), hb), x => Fl.Code.data{o, x}, d, n, e, rb, b), +h1b => +b1 => +r2 => +q2 =>
          rest.is(Nc.Holes.when(Nc.Atom.is_there(o, hc), hc), x => Fl.Code.data{o, x}, d, n, e, h1a, h1b, use.res(Nc.Atom.is_there(o, ha), Nc.Atom.is_there(o, hb), Nc.Atom.is_there(o, hc), ha, hb, hc, u, w, h1a, h1b, +p => +q => Cv.atom.cover(o, ha, hb, hc, u, p, q), a1, b1), +h => +u1 => +w1 => two(d, n, e, h1a, h1b, h, u1, w1, r1, q1, r2, q2))))
    case Fl.Code.rfl{+o, +d}:
      O.next.use(Nc.Holes.when(Nc.Atom.is_there(o, ha), ha), d, n, e, T(O.is.cut(Fl.Code.rfl{o, d}, n, hc, e)), O.next.of(Nc.Holes.when(Nc.Atom.is_there(o, ha), ha), x => Fl.Code.rfl{o, x}, d, n, e, ra, a), +h1a => +a1 => +r1 => +q1 =>
        O.next.use(Nc.Holes.when(Nc.Atom.is_there(o, hb), hb), d, n, e, T(O.is.cut(Fl.Code.rfl{o, d}, n, hc, e)), O.next.of(Nc.Holes.when(Nc.Atom.is_there(o, hb), hb), x => Fl.Code.rfl{o, x}, d, n, e, rb, b), +h1b => +b1 => +r2 => +q2 =>
          rest.is(Nc.Holes.when(Nc.Atom.is_there(o, hc), hc), x => Fl.Code.rfl{o, x}, d, n, e, h1a, h1b, use.res(Nc.Atom.is_there(o, ha), Nc.Atom.is_there(o, hb), Nc.Atom.is_there(o, hc), ha, hb, hc, u, w, h1a, h1b, +p => +q => Cv.atom.cover(o, ha, hb, hc, u, p, q), a1, b1), +h => +u1 => +w1 => two(d, n, e, h1a, h1b, h, u1, w1, r1, q1, r2, q2))))
    case Fl.Code.norm{+o, +d}:
      O.next.use(Nc.Holes.when(Nc.Atom.is_there(o, ha), ha), d, 1n+n, e, T(O.is.cut(Fl.Code.norm{o, d}, n, hc, e)), O.next.of(Nc.Holes.when(Nc.Atom.is_there(o, ha), ha), x => Fl.Code.norm{o, x}, d, 1n+n, e, ra, a), +h1a => +a1 => +r1 => +q1 =>
        O.next.use(Nc.Holes.when(Nc.Atom.is_there(o, hb), hb), d, 1n+n, e, T(O.is.cut(Fl.Code.norm{o, d}, n, hc, e)), O.next.of(Nc.Holes.when(Nc.Atom.is_there(o, hb), hb), x => Fl.Code.norm{o, x}, d, 1n+n, e, rb, b), +h1b => +b1 => +r2 => +q2 =>
          rest.is(Nc.Holes.when(Nc.Atom.is_there(o, hc), hc), x => Fl.Code.norm{o, x}, d, 1n+n, e, h1a, h1b, use.res(Nc.Atom.is_there(o, ha), Nc.Atom.is_there(o, hb), Nc.Atom.is_there(o, hc), ha, hb, hc, u, w, h1a, h1b, +p => +q => Cv.atom.cover(o, ha, hb, hc, u, p, q), a1, b1), +h => +u1 => +w1 => two(d, 1n+n, e, h1a, h1b, h, u1, w1, r1, q1, r2, q2))))
    case Fl.Code.mat{_, _, _, _}:
      K.none.some(Fl.Code, T(False{}), ra, a)
    case Fl.Code.arm{_, _, _, _, _, _}:
      K.none.some(Fl.Code, T(False{}), ra, a)
    case Fl.Code.more{_, _, _}:
      K.none.some(Fl.Code, T(False{}), ra, a)
    case Fl.Code.num{_, _, _, _}:
      K.none.some(Fl.Code, T(False{}), ra, a)
    case Fl.Code.test{_, _, _, _, _}:
      K.none.some(Fl.Code, T(False{}), ra, a)
    case Fl.Code.len{_, _, _}:
      K.none.some(Fl.Code, T(False{}), ra, a)
    case Fl.Code.at{_, _, _, _, _}:
      K.none.some(Fl.Code, T(False{}), ra, a)
    case Fl.Code.put{_, _, _, _, _, _}:
      K.none.some(Fl.Code, T(False{}), ra, a)
    case Fl.Code.ret{_}:
      K.none.some(Fl.Code, T(False{}), ra, a)
    case Fl.Code.eval{_}:
      K.none.some(Fl.Code, T(False{}), ra, a)
    case Fl.Code.app{_, _, _}:
      K.none.some(Fl.Code, T(False{}), ra, a)
    case Fl.Code.apply{_, _, _}:
      K.none.some(Fl.Code, T(False{}), ra, a)
    case Fl.Code.jump{_, _}:
      K.none.some(Fl.Code, T(False{}), ra, a)
    case Fl.Code.min{_, _}:
      K.none.some(Fl.Code, T(False{}), ra, a)
    case Fl.Code.stuck{}:
      K.none.some(Fl.Code, T(False{}), ra, a)

# Many levels
# -----------

def some.ex(m: MC(), h: T(Maybe.is_some(&2, Fl.Code, m))) -> A.Ex(Fl.Code, r => {m == Some{r} : MC()}):
  match m:
    case Some{+r}:
      (r, {==})
    case None{}:
      K.ff(A.Ex(Fl.Code, r => {None{} == Some{r} : MC()}), h)

def two.is(+c: Fl.Code, +n: Nat, +e: Cu.End, +ha: Nc.Holes(), +hb: Nc.Holes(), +hc: Nc.Holes(), +u: T(Cv.Under(hc, ha, hb)), +w: Q.In(ha, hc), a: A.Ex(Fl.Code, r => {Cu.Code.cut(c, n, ha, e) == Some{r} : MC()}), b: A.Ex(Fl.Code, r => {Cu.Code.cut(c, n, hb, e) == Some{r} : MC()})) -> T(O.is.cut(c, n, hc, e)):
  (+ra, +qa) = a
  (+rb, +qb) = b
  two(c, n, e, ha, hb, hc, u, w, ra, qa, rb, qb)

def self(xs: Nc.Holes(), +hb: Nc.Holes()) -> T(Cv.Under(xs, xs, hb)):
  match xs:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      under.a(j, rest, rest, hb, self(rest, hb))

# each level of hs alone can be a hole
def Each(hs: Nc.Holes(), +c: Fl.Code, +n: Nat, +e: Cu.End) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      Gc.And(T(Mb.Some.cut(c, n, e, i)), Each(rest, c, n, e))

# FACT
def many(hs: Nc.Holes(), +c: Fl.Code, +n: Nat, +e: Cu.End, +one: T(O.is.cut(c, n, [0n], e)), h: Each(hs, c, n, e)) -> T(O.is.cut(c, n, Con{0n, hs}, e)):
  match hs h:
    case Nil{} _:
      one
    case Con{+i, +rest} Tuple{+a, +b}:
      +ha = {Con{0n, rest} : Nc.Holes()}
      +hb = {Con{i, Con{0n, Nil{}}} : Nc.Holes()}
      +hc = {Con{0n, Con{i, rest}} : Nc.Holes()}
      two.is(c, n, e, ha, hb, hc, under.b(i, rest, ha, [0n], Cv.under.wide(rest, rest, [0n], 0n, self(rest, [0n]))), Q.in.wide(rest, Con{i, rest}, 0n, Q.in.wide(rest, rest, i, self(rest, rest))),
        some.ex(Cu.Code.cut(c, n, ha, e), many(rest, c, n, e, one, b)), some.ex(Cu.Code.cut(c, n, hb, e), a))

# The levels that stay
# --------------------

def add.each(g: Bool, s: Bool, +i: Nat, +rest: Nc.Holes(), +c: Fl.Code, +n: Nat, +e: Cu.End, +q: {Mb.Some.cut(c, n, e, i) == s : Bool}, +b: {g == Bool.not(s) : Bool}, h: Each(rest, c, n, e)) -> Each(Nc.Holes.add(g, i, rest), c, n, e):
  match g s:
    case True{} _:
      h
    case False{} True{}:
      (q, h)
    case False{} False{}:
      K.ft(Each(Nc.Holes.add(False{}, i, rest), c, n, e), Equal.sym(Bool, False{}, True{}, b))

# the values of the frame from the level 1 + j on. k: how many it has
def row.each(ws: Fl.Val, +c: Fl.Code, +n: Nat, +k: Nat, +l: T(Nat.is_lt(k, 32n)), +j: Nat, +e: {Nat.add(j, Fl.Val.length(ws)) == k : Nat}) -> Each(O.Row.holes(ws, Cu.Mask.of(k, c, n, Cu.End.value{}), 1n+j), c, n, Cu.End.value{}):
  match ws:
    case Fl.Val.con{_, +rest}:
      +r = Fl.Val.length(rest)
      +m = Cu.Mask.of(k, c, n, Cu.End.value{})
      +s = Mb.Some.cut(c, n, Cu.End.value{}, 1n+j)
      add.each(Mb.Goes(m, 1n+j), s, 1n+j, O.Row.holes(rest, m, 2n+j), c, n, Cu.End.value{}, {==}, Mb.bit(k, c, n, Cu.End.value{}, j, O.before(j, r, k, e), l), row.each(rest, c, n, k, l, 1n+j, O.after(j, r, k, e)))
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}

# The table
# ---------

# how many values the block takes
def Arity(b: Maybe<&2, Fl.Block>) -> Nat:
  match b:
    case Some{Fl.Block{_, _, n, _}}:
      n
    case None{}:
      0n

def Of(+bs: List<&2, Fl.Block>, +f: Nt.Fn, +vs: Fl.Val, +m: U32) -> Data:
  T(St.Block.is_cut(Fl.Block.find(bs, f), 1n+Fl.Val.length(vs), St.Offer.holes(O.Row.offer(f, vs, m))))

def site.at(+bs: List<&2, Fl.Block>, +f: Nt.Fn, +vs: Fl.Val, +c: Fl.Code, +r: Fl.Code, +h: {Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, 1n+Fl.Val.length(vs), c}} : Maybe<&2, Fl.Block>},
  +q: {Cu.Code.cut(c, 1n+Fl.Val.length(vs), [0n], Cu.End.value{}) == Some{r} : MC()}, +few: T(Nat.is_le(1n+Fl.Val.length(vs), 31n))) -> Of(bs, f, vs, Cu.Mask.of(Fl.Val.length(vs), c, 1n+Fl.Val.length(vs), Cu.End.value{})):
  +k = Fl.Val.length(vs)
  +m = Cu.Mask.of(k, c, 1n+k, Cu.End.value{})
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, f), Some{Fl.Block{f, Fl.Way.frame{}, 1n+k, c}}, h) : T(St.Block.is_cut(_, 1n+k, Con{0n, O.Row.holes(vs, m, 1n)}))
  many(O.Row.holes(vs, m, 1n), c, 1n+k, Cu.End.value{}, O.some.is(Cu.Code.cut(c, 1n+k, [0n], Cu.End.value{}), r, q), row.each(vs, c, 1n+k, k, K.lt.succ(k, 31n, K.le.lt(k, 31n, few)), 0n, {==}))

def site.of(+bs: List<&2, Fl.Block>, +f: Nt.Fn, +vs: Fl.Val, +n: Nat, +m: U32, +c: Fl.Code, +r: Fl.Code, s: Cr.Site(bs, f, n, m, c, r), +long: {Arity(Fl.Block.find(bs, f)) == 1n+Fl.Val.length(vs) : Nat}) -> Of(bs, f, vs, m):
  match s:
    case Tuple{+h, Tuple{+q, Tuple{+few, +em}}}:
      +k = Fl.Val.length(vs)
      +en = {(%h : {Arity(_) == 1n+k : Nat}; long) : {n == 1n+k : Nat}}
      %Equal.sym(U32, m, Cu.End.mask(Cu.End.value{}, c, n), em) : Of(bs, f, vs, _)
      %Equal.sym(Nat, n, 1n+k, en) : Of(bs, f, vs, Cu.End.mask(Cu.End.value{}, c, _))
      %Equal.sym(Nat, Nat.sub(1n+k, 1n), k, Cr.sub.one(k)) : Of(bs, f, vs, Cu.Mask.of(_, c, 1n+k, Cu.End.value{}))
      site.at(bs, f, vs, c, r, (%en : {Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, _, c}} : Maybe<&2, Fl.Block>}; h), (%en : {Cu.Code.cut(c, _, [0n], Cu.End.value{}) == Some{r} : MC()}; q), (%en : T(Nat.is_le(_, 31n)); few))

def from.of(+q: Fs.Prog, +f: Nt.Fn, +n: Nat, +m: U32, +vs: Fl.Val, h: A.Ex(Fl.Code, c => A.Ex(Fl.Code, r => Cr.Site(Fs.Prog.blocks(q), f, n, m, c, r))), +long: {Arity(Fl.Block.find(Fs.Prog.blocks(q), f)) == 1n+Fl.Val.length(vs) : Nat}) -> Of(Fs.Prog.blocks(q), f, vs, m):
  (+c, (+r, s)) = h
  site.of(Fs.Prog.blocks(q), f, vs, n, m, c, r, s, long)

# FACT: x is an entry of the table of a main, and vs are the values of a frame that its function has (long)
def table(+q: Fs.Prog, +ok: T(Fs.Prog.is_ok(q)), +f: Nt.Fn, +n: Nat, +m: U32, +b: Fl.Block, +vs: Fl.Val, h: Cr.Is.in(Cr.Prog.cuts(q), Cu.Cut{f, n, m, b}), +long: {Arity(Fl.Block.find(Fs.Prog.blocks(q), f)) == 1n+Fl.Val.length(vs) : Nat}) -> Of(Fs.Prog.blocks(q), f, vs, m):
  from.of(q, f, n, m, vs, Cr.from(q, ok, Cu.Cut{f, n, m, b}, h), long)
