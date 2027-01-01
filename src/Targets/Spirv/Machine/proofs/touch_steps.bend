# What a code touches, one step after the other
# =============================================
#
# A code that ran touches only what the zones give when each of its steps does, where a step knows the run before it and the run that is left. And two ways to see a step from the text of the code alone: its places are the own words of the
# machine (Regs), or the facts of ./flow.bend give them, but for the word 4 of the program (flowed).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as Cd
import ../impl.bend as Ma
import ../group.bend as G
import ./together.bend as T
import ./touched.bend as To
import ./control.bend as C
import ./control_sites.bend as Cs
import ./flow.bend as Fl
import ./flow_facts.bend as Fa
import ./flow_places.bend as Pl
import ./zones.bend as Zo
import ./dispatch_deal.bend as Dd
import ./width_touched.bend as Wi
import ./areas_then.bend as Th
import ./board_zoned.bend as Bz

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Run(c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Mst():
  Me.Code.run(c, n, 0, 0, vs, bs)

def Of(c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> T.Touches():
  T.Code.touches(c, n, 0, 0, vs, bs)

# Steps
# -----

def next.ran(+m: Maybe<&2, U32>, -f: U32 -> T.Touches(), -g: U32 -> Mst(), +x: Me.St, +zs: Zo.Zones(), r: {Maybe.bind(&2, U32, Me.St, m, g) == Some{x} : Mst()}, k: @+v: U32 -> @+p: {m == Some{v} : Maybe<&2, U32>} -> @+q: {g(v) == Some{x} : Mst()} -> Zo.Inside(f(v), zs)) -> Zo.Inside(T.Next(m, f), zs):
  X.given(U32, Me.St, Zo.Inside(T.Next(m, f), zs), m, g, x, r, +v => +p => +q => (%Equal.sym(Maybe<&2, U32>, m, Some{v}, p) : Zo.Inside(T.Next(_, f), zs); k(v)(p)(q)))

def after.ran(+m: Mst(), -f: Vs() -> Mm.Buffers -> T.Touches(), -g: Vs() -> Mm.Buffers -> Mst(), +x: Me.St, +zs: Zo.Zones(), r: {Me.St.then(m, g) == Some{x} : Mst()},
  k: @+us: Vs() -> @+cs: Mm.Buffers -> @+p: {m == Some{Me.St{us, cs}} : Mst()} -> @+q: {g(us)(cs) == Some{x} : Mst()} -> Zo.Inside(f(us)(cs), zs)) -> Zo.Inside(T.After(m, f), zs):
  Cd.ran(Zo.Inside(T.After(m, f), zs), m, g, x, r, +us => +cs => +p => +q => (%Equal.sym(Mst(), m, Some{Me.St{us, cs}}, p) : Zo.Inside(T.After(_, f), zs); k(us)(cs)(p)(q)))

def set(+u: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: Me.St, +zs: Zo.Zones(), r: {Run(Sh.Code.set{u, e, d}, n, vs, bs) == Some{x} : Mst()}, a: Zo.Inside(T.Exp.touches(e, n, vs, bs), zs),
  k: @+v: U32 -> @+p: {Me.Exp.eval(e, n, vs, bs) == Some{v} : Maybe<&2, U32>} -> @+q: {Run(d, n, Me.With(U32, vs, u, 0, v), bs) == Some{x} : Mst()} -> Zo.Inside(Of(d, n, Me.With(U32, vs, u, 0, v), bs), zs)) -> Zo.Inside(Of(Sh.Code.set{u, e, d}, n, vs, bs), zs):
  Wi.both(T.Exp.touches(e, n, vs, bs), T.Next(Me.Exp.eval(e, n, vs, bs), v => Of(d, n, Me.With(U32, vs, u, 0, v), bs)), zs, a,
    next.ran(Me.Exp.eval(e, n, vs, bs), v => Of(d, n, Me.With(U32, vs, u, 0, v), bs), v => Run(d, n, Me.With(U32, vs, u, 0, v), bs), x, zs, r, k))

def Arm(+v: U32, a: Mst(), b: Mst()) -> Mst():
  Bool.pick(Mst(), U32.is_ne(v, 0), a, b)

def ifs(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: Me.St, +zs: Zo.Zones(), r: {Run(Sh.Code.if{t, a, b, d}, n, vs, bs) == Some{x} : Mst()}, h: Zo.Inside(T.Exp.touches(t, n, vs, bs), zs),
  k: @+v: U32 -> @+p: {Me.Exp.eval(t, n, vs, bs) == Some{v} : Maybe<&2, U32>} -> @+q: {Me.St.then(Arm(v, Run(a, n, vs, bs), Run(b, n, vs, bs)), us => cs => Run(d, n, us, cs)) == Some{x} : Mst()} ->
    Zo.Inside(T.Both(Bool.pick(T.Touches(), U32.is_ne(v, 0), Of(a, n, vs, bs), Of(b, n, vs, bs)), T.After(Arm(v, Run(a, n, vs, bs), Run(b, n, vs, bs)), us => cs => Of(d, n, us, cs))), zs)) -> Zo.Inside(Of(Sh.Code.if{t, a, b, d}, n, vs, bs), zs):
  Wi.both(T.Exp.touches(t, n, vs, bs), T.Next(Me.Exp.eval(t, n, vs, bs), +v => T.Both(Bool.pick(T.Touches(), U32.is_ne(v, 0), Of(a, n, vs, bs), Of(b, n, vs, bs)), T.After(Arm(v, Run(a, n, vs, bs), Run(b, n, vs, bs)), us => cs => Of(d, n, us, cs)))), zs, h,
    next.ran(Me.Exp.eval(t, n, vs, bs), +v => T.Both(Bool.pick(T.Touches(), U32.is_ne(v, 0), Of(a, n, vs, bs), Of(b, n, vs, bs)), T.After(Arm(v, Run(a, n, vs, bs), Run(b, n, vs, bs)), us => cs => Of(d, n, us, cs))), v => Me.St.then(Arm(v, Run(a, n, vs, bs), Run(b, n, vs, bs)), us => cs => Run(d, n, us, cs)), x, zs, r, k))

# the two arms, and what comes behind them
def arms(+b: Bool, +ta: T.Touches(), +tb: T.Touches(), +ma: Mst(), +mb: Mst(), +d: Sh.Code, +n: U32, +x: Me.St, +zs: Zo.Zones(), r: {Me.St.then(Bool.pick(Mst(), b, ma, mb), us => cs => Run(d, n, us, cs)) == Some{x} : Mst()}, ha: Yes(b) -> Zo.Inside(ta, zs), hb: {b == False{} : Bool} -> Zo.Inside(tb, zs),
  k: @+us: Vs() -> @+cs: Mm.Buffers -> @+p: {Bool.pick(Mst(), b, ma, mb) == Some{Me.St{us, cs}} : Mst()} -> @+q: {Run(d, n, us, cs) == Some{x} : Mst()} -> Zo.Inside(Of(d, n, us, cs), zs)) -> Zo.Inside(T.Both(Bool.pick(T.Touches(), b, ta, tb), T.After(Bool.pick(Mst(), b, ma, mb), us => cs => Of(d, n, us, cs))), zs):
  match b:
    case True{}:
      Wi.both(ta, T.After(ma, us => cs => Of(d, n, us, cs)), zs, ha({==}), after.ran(ma, us => cs => Of(d, n, us, cs), us => cs => Run(d, n, us, cs), x, zs, r, k))
    case False{}:
      Wi.both(tb, T.After(mb, us => cs => Of(d, n, us, cs)), zs, hb({==}), after.ran(mb, us => cs => Of(d, n, us, cs), us => cs => Run(d, n, us, cs), x, zs, r, k))

def seq(+a: Sh.Code, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: Me.St, +zs: Zo.Zones(), r: {Run(G.Seq(a, d), n, vs, bs) == Some{x} : Mst()}, h: Zo.Inside(Of(a, n, vs, bs), zs),
  k: @+us: Vs() -> @+cs: Mm.Buffers -> @+p: {Run(a, n, vs, bs) == Some{Me.St{us, cs}} : Mst()} -> @+q: {Run(d, n, us, cs) == Some{x} : Mst()} -> Zo.Inside(Of(d, n, us, cs), zs)) -> Zo.Inside(Of(G.Seq(a, d), n, vs, bs), zs):
  Wi.both(Of(a, n, vs, bs), T.After(Run(a, n, vs, bs), us => cs => Of(d, n, us, cs)), zs, h, after.ran(Run(a, n, vs, bs), us => cs => Of(d, n, us, cs), us => cs => Run(d, n, us, cs), x, zs, r, k))

def nothing(m: Mst()) -> {T.After(m, us => cs => Nil{}) == Nil{} : T.Touches()}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{_, _}}:
      {==}

def ended(+m: Mst(), +zs: Zo.Zones()) -> Zo.Inside(T.After(m, us => cs => Nil{}), zs):
  %Equal.sym(T.Touches(), T.After(m, us => cs => Nil{}), Nil{}, nothing(m)) : Zo.Inside(_, zs)
  Unit{}

def when.of(+b: Bool, +ta: T.Touches(), +ma: Mst(), +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: Me.St, +zs: Zo.Zones(), r: {Me.St.then(Bool.pick(Mst(), b, ma, Some{Me.St{vs, bs}}), us => cs => Some{Me.St{us, cs}}) == Some{x} : Mst()}, k: Yes(b) -> {ma == Some{x} : Mst()} -> Zo.Inside(ta, zs)) ->
  Zo.Inside(T.Both(Bool.pick(T.Touches(), b, ta, Nil{}), T.After(Bool.pick(Mst(), b, ma, Some{Me.St{vs, bs}}), us => cs => Nil{})), zs):
  match b:
    case True{}:
      Wi.both(ta, T.After(ma, us => cs => Nil{}), zs, k({==})(Cd.ran({ma == Some{x} : Mst()}, ma, us => cs => Some{Me.St{us, cs}}, x, r, +us => +cs => p => q => (%q : {ma == _ : Mst()}; p))), ended(ma, zs))
    case False{}:
      Unit{}

def when(+t: Sh.Exp, +a: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: Me.St, +zs: Zo.Zones(), r: {Run(G.When(t, a), n, vs, bs) == Some{x} : Mst()}, h: Zo.Inside(T.Exp.touches(t, n, vs, bs), zs),
  k: @+v: U32 -> @+p: {Me.Exp.eval(t, n, vs, bs) == Some{v} : Maybe<&2, U32>} -> @+e: Yes(U32.is_ne(v, 0)) -> @+q: {Run(a, n, vs, bs) == Some{x} : Mst()} -> Zo.Inside(Of(a, n, vs, bs), zs)) -> Zo.Inside(Of(G.When(t, a), n, vs, bs), zs):
  ifs(t, a, Ma.End(), Ma.End(), n, vs, bs, x, zs, r, h, +v => +p => +q => when.of(U32.is_ne(v, 0), Of(a, n, vs, bs), Run(a, n, vs, bs), n, vs, bs, x, zs, q, e => g => k(v)(p)(e)(g)))

# The own words of the machine
# ----------------------------

def Four(i: Sh.Exp) -> Bool:
  match i:
    case Sh.Exp.k{c}:
      U32.is_eq(c, 4)
    case _:
      False{}

def four(i: Sh.Exp, +j: U32, +n: U32, +ws: Vs(), +ds: Mm.Buffers, h: Yes(Four(i)), e: {Me.Exp.eval(i, n, ws, ds) == Some{j} : Maybe<&2, U32>}) -> {j == 4 : U32}:
  match i:
    case Sh.Exp.k{+c}:
      Equal.trans(U32, j, c, 4, Equal.sym(U32, c, j, K.some.inj(U32, c, j, e)), Q.eq.of(c, 4, h))
    case Sh.Exp.var{_}:
      K.ff({j == 4 : U32}, h)
    case Sh.Exp.lane{}:
      K.ff({j == 4 : U32}, h)
    case Sh.Exp.at{_, _}:
      K.ff({j == 4 : U32}, h)
    case Sh.Exp.op{_, _, _}:
      K.ff({j == 4 : U32}, h)
    case Sh.Exp.ones{_}:
      K.ff({j == 4 : U32}, h)
    case Sh.Exp.pick{_, _, _}:
      K.ff({j == 4 : U32}, h)

def Reg.of(m: Maybe<&2, Sh.Exp>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{x}:
      Pl.At.reg(Fa.Off(x, Nil{}))

def Reg(+b: U32, +i: Sh.Exp) -> Bool:
  Bool.or(Bool.and(U32.is_eq(b, 3), Four(i)), Bool.and(U32.is_eq(b, 0), Reg.of(Cs.Strip(i, G.Base()))))

def Regs(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.at{+b, +i}:
      Bool.and(Reg(b, i), Regs(i))
    case Sh.Exp.op{_, x, y}:
      Bool.and(Regs(x), Regs(y))
    case Sh.Exp.ones{x}:
      Regs(x)
    case Sh.Exp.pick{c, x, y}:
      Bool.and(Regs(c), Bool.and(Regs(x), Regs(y)))
    case _:
      True{}

def Regs.code(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{+u, e, d}:
      Bool.and(Bool.and(Regs(e), To.Other(u, [G.Base()])), Regs.code(d))
    case _:
      False{}

def Based(+l: Nat, +two: Nat, +ws: Vs()) -> Data:
  {Me.At(U32, ws, G.Base(), 0) == Some{Gr.U(Nat.mul(l, C.Size(two)))} : Maybe<&2, U32>}

def reg.by(+x: Sh.Exp, +l: Nat, +two: Nat, +b: Bool, +w: U32, +n: U32, +ws: Vs(), +ds: Mm.Buffers, +j: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +h: Yes(Pl.At.reg(Fa.Off(x, Nil{}))), q: Sigma<&2, &2, U32, +k => K.P2({Me.Exp.eval(x, n, ws, ds) == Some{k} : Maybe<&2, U32>}, {U32.add(Gr.U(Nat.mul(l, C.Size(two))), k) == j : U32})>) ->
  Cs.Zoned(l, two, b, w, T.Touch{False{}, 0, j}):
  match q:
    case Tuple{+k, Tuple{+ex, +e1}}:
      Pl.at.reg(Fa.Off(x, Nil{}), l, two, b, w, False{}, k, j, f, o, c => p => Fa.off(x, Nil{}, c, k, n, ws, ds, Unit{}, ex, p), e1, h)

def reg.at(m: Maybe<&2, Sh.Exp>, +i: Sh.Exp, +l: Nat, +two: Nat, +b: Bool, +w: U32, +n: U32, +ws: Vs(), +ds: Mm.Buffers, +j: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +g: Based(l, two, ws), +e: {Me.Exp.eval(i, n, ws, ds) == Some{j} : Maybe<&2, U32>}, iq: {Cs.Strip(i, G.Base()) == m : Maybe<&2, Sh.Exp>}, +h: Yes(Reg.of(m))) ->
  Cs.Zoned(l, two, b, w, T.Touch{False{}, 0, j}):
  match m:
    case None{}:
      K.ff(Cs.Zoned(l, two, b, w, T.Touch{False{}, 0, j}), h)
    case Some{+x}:
      reg.by(x, l, two, b, w, n, ws, ds, j, f, o, h, Cs.plus(G.Base(), Gr.U(Nat.mul(l, C.Size(two))), x, n, ws, ds, j, g, (%Cs.strip(i, G.Base(), x, iq) : {Me.Exp.eval(_, n, ws, ds) == Some{j} : Maybe<&2, U32>}; e)))

def Here(+two: Nat, +l: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places()) -> Data:
  K.P2(Cs.Fits(two), K.P2(Yes(Nat.is_lt(l, 64n)), Wi.Has(Bz.Zs(two, l, b, w, code, arr, xs))))

def reg.or(+c: U32, +i: Sh.Exp, +two: Nat, +l: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +n: U32, +ws: Vs(), +ds: Mm.Buffers, +j: U32, a: Here(two, l, b, w, code, arr, xs), +g: Based(l, two, ws), +e: {Me.Exp.eval(i, n, ws, ds) == Some{j} : Maybe<&2, U32>}, +h: Yes(Reg(c, i))) ->
  Yes(Zo.Zones.have(Bz.Zs(two, l, b, w, code, arr, xs), T.Touch{False{}, c, j})):
  (+f, (+o, +z)) = a
  +A = Bool.and(U32.is_eq(c, 3), Four(i))
  +B = Bool.and(U32.is_eq(c, 0), Reg.of(Cs.Strip(i, G.Base())))
  Bo.or.case(A, B, Yes(Zo.Zones.have(Bz.Zs(two, l, b, w, code, arr, xs), T.Touch{False{}, c, j})), h,
    +q => Bz.size4(Bz.Zs(two, l, b, w, code, arr, xs), False{}, c, j, {==}, Q.eq.of(c, 3, K.and.l(U32.is_eq(c, 3), Four(i), q)), four(i, j, n, ws, ds, K.and.r(U32.is_eq(c, 3), Four(i), q), e), z),
    +q => Bz.zero(Bz.Zs(two, l, b, w, code, arr, xs), False{}, c, j, Q.eq.of(c, 0, K.and.l(U32.is_eq(c, 0), Reg.of(Cs.Strip(i, G.Base())), q)),
      Dd.control(l, two, b, w, code, arr, xs, T.Touch{False{}, 0, j}, reg.at(Cs.Strip(i, G.Base()), i, l, two, b, w, n, ws, ds, j, f, o, g, e, {==}, K.and.r(U32.is_eq(c, 0), Reg.of(Cs.Strip(i, G.Base())), q)))))

def next(+m: Maybe<&2, U32>, -f: U32 -> T.Touches(), +zs: Zo.Zones(), k: @+x: U32 -> @+e: {m == Some{x} : Maybe<&2, U32>} -> Zo.Inside(f(x), zs)) -> Zo.Inside(T.Next(m, f), zs):
  match m:
    case None{}:
      Unit{}
    case Some{+x}:
      k(x)({==})

def regs(e: Sh.Exp, +two: Nat, +l: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +n: U32, +ws: Vs(), +ds: Mm.Buffers, +a: Here(two, l, b, w, code, arr, xs), +g: Based(l, two, ws), +h: Yes(Regs(e))) -> Zo.Inside(T.Exp.touches(e, n, ws, ds), Bz.Zs(two, l, b, w, code, arr, xs)):
  match e:
    case Sh.Exp.k{_}:
      Unit{}
    case Sh.Exp.var{_}:
      Unit{}
    case Sh.Exp.lane{}:
      Unit{}
    case Sh.Exp.at{+c, +i}:
      +zs = Bz.Zs(two, l, b, w, code, arr, xs)
      Wi.both(T.Exp.touches(i, n, ws, ds), T.Next(Me.Exp.eval(i, n, ws, ds), j => [T.Touch{False{}, c, j}]), zs, regs(i, two, l, b, w, code, arr, xs, n, ws, ds, a, g, K.and.r(Reg(c, i), Regs(i), h)),
        next(Me.Exp.eval(i, n, ws, ds), j => [T.Touch{False{}, c, j}], zs, +j => +e => (reg.or(c, i, two, l, b, w, code, arr, xs, n, ws, ds, j, a, g, e, K.and.l(Reg(c, i), Regs(i), h)), Unit{})))
    case Sh.Exp.op{_, +x, +y}:
      Wi.both(T.Exp.touches(x, n, ws, ds), T.Exp.touches(y, n, ws, ds), Bz.Zs(two, l, b, w, code, arr, xs), regs(x, two, l, b, w, code, arr, xs, n, ws, ds, a, g, K.and.l(Regs(x), Regs(y), h)), regs(y, two, l, b, w, code, arr, xs, n, ws, ds, a, g, K.and.r(Regs(x), Regs(y), h)))
    case Sh.Exp.ones{+x}:
      regs(x, two, l, b, w, code, arr, xs, n, ws, ds, a, g, h)
    case Sh.Exp.pick{+c, +x, +y}:
      +hr = K.and.r(Regs(c), Regs(x) && Regs(y), h)
      Wi.both(T.Exp.touches(c, n, ws, ds), T.Both(T.Exp.touches(x, n, ws, ds), T.Exp.touches(y, n, ws, ds)), Bz.Zs(two, l, b, w, code, arr, xs), regs(c, two, l, b, w, code, arr, xs, n, ws, ds, a, g, K.and.l(Regs(c), Regs(x) && Regs(y), h)),
        Wi.both(T.Exp.touches(x, n, ws, ds), T.Exp.touches(y, n, ws, ds), Bz.Zs(two, l, b, w, code, arr, xs), regs(x, two, l, b, w, code, arr, xs, n, ws, ds, a, g, K.and.l(Regs(x), Regs(y), hr)), regs(y, two, l, b, w, code, arr, xs, n, ws, ds, a, g, K.and.r(Regs(x), Regs(y), hr))))

def based.of(+l: Nat, +two: Nat, +ws: Vs(), +us: Vs(), +g: Based(l, two, ws), h: To.Kept([G.Base()], ws, us)) -> Based(l, two, us):
  match h:
    case Tuple{+e, _}:
      %e : {_ == Some{Gr.U(Nat.mul(l, C.Size(two)))} : Maybe<&2, U32>}
      g

def based.set(+l: Nat, +two: Nat, +u: U32, +v: U32, +ws: Vs(), +o: Yes(To.Other(u, [G.Base()])), +g: Based(l, two, ws)) -> Based(l, two, Me.With(U32, ws, u, 0, v)):
  based.of(l, two, ws, Me.With(U32, ws, u, 0, v), g, To.kept.set([G.Base()], ws, ws, u, v, o, To.kept.all([G.Base()], ws)))

# LEMMA: such a code touches only own words
def regs.code(c: Sh.Code, +two: Nat, +l: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +n: U32, +ws: Vs(), +ds: Mm.Buffers, +a: Here(two, l, b, w, code, arr, xs), +g: Based(l, two, ws), +h: Yes(Regs.code(c))) -> Zo.Inside(Of(c, n, ws, ds), Bz.Zs(two, l, b, w, code, arr, xs)):
  match c:
    case Sh.Code.end{}:
      Unit{}
    case Sh.Code.set{+u, +e, +d}:
      +P = Regs(e) && To.Other(u, [G.Base()])
      +p = {K.and.l(P, Regs.code(d), h) : Yes(P)}
      Wi.both(T.Exp.touches(e, n, ws, ds), T.Next(Me.Exp.eval(e, n, ws, ds), v => Of(d, n, Me.With(U32, ws, u, 0, v), ds)), Bz.Zs(two, l, b, w, code, arr, xs), regs(e, two, l, b, w, code, arr, xs, n, ws, ds, a, g, K.and.l(Regs(e), To.Other(u, [G.Base()]), p)),
        next(Me.Exp.eval(e, n, ws, ds), v => Of(d, n, Me.With(U32, ws, u, 0, v), ds), Bz.Zs(two, l, b, w, code, arr, xs), +v => _ => regs.code(d, two, l, b, w, code, arr, xs, n, Me.With(U32, ws, u, 0, v), ds, a, based.set(l, two, u, v, ws, K.and.r(Regs(e), To.Other(u, [G.Base()]), p), g), K.and.r(P, Regs.code(d), h))))
    case Sh.Code.put{+p, +q, +r, +s}:
      K.ff(Zo.Inside(Of(Sh.Code.put{p, q, r, s}, n, ws, ds), Bz.Zs(two, l, b, w, code, arr, xs)), h)
    case Sh.Code.if{+p, +q, +r, +s}:
      K.ff(Zo.Inside(Of(Sh.Code.if{p, q, r, s}, n, ws, ds), Bz.Zs(two, l, b, w, code, arr, xs)), h)
    case Sh.Code.switch{+p, +q, +r}:
      K.ff(Zo.Inside(Of(Sh.Code.switch{p, q, r}, n, ws, ds), Bz.Zs(two, l, b, w, code, arr, xs)), h)
    case Sh.Code.case{+p, +q}:
      K.ff(Zo.Inside(Of(Sh.Code.case{p, q}, n, ws, ds), Bz.Zs(two, l, b, w, code, arr, xs)), h)

# By the facts of the flow
# ------------------------

def Fours(ss: To.Sites()) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{To.Site{v, b, i}, rest}:
      Bool.and(Bool.and(Bool.not(v), Bool.and(U32.is_eq(b, 3), Four(i))), Fours(rest))

def four.site(+v: Bool, +c: U32, +i: Sh.Exp, t: T.Touch, +zs: Zo.Zones(), +n: U32, +ws: Vs(), +ds: Mm.Buffers, +z: Wi.Has(zs), +h: Yes(Bool.not(v) && (U32.is_eq(c, 3) && Four(i))), e: To.Is(t, To.Site{v, c, i}, n, ws, ds)) -> Yes(Zo.Zones.have(zs, t)):
  match t e:
    case T.Touch{+u, +d, +j} Tuple{Tuple{+eu, +ec}, +ev}:
      +hr = K.and.r(Bool.not(v), U32.is_eq(c, 3) && Four(i), h)
      Bz.size4(zs, u, d, j, Equal.trans(Bool, u, v, False{}, eu, K.not.t(v, K.and.l(Bool.not(v), U32.is_eq(c, 3) && Four(i), h))), Equal.trans(U32, d, c, 3, ec, Q.eq.of(c, 3, K.and.l(U32.is_eq(c, 3), Four(i), hr))), four(i, j, n, ws, ds, K.and.r(U32.is_eq(c, 3), Four(i), hr), ev), z)

def four.sites(ss: To.Sites(), +t: T.Touch, +zs: Zo.Zones(), +n: U32, +ws: Vs(), +ds: Mm.Buffers, +z: Wi.Has(zs), +h: Yes(Fours(ss)), e: To.One.of(ss, t, n, ws, ds)) -> Yes(Zo.Zones.have(zs, t)):
  match ss e:
    case Nil{} x:
      Empty.absurd(Yes(Zo.Zones.have(zs, t)), x)
    case Con{To.Site{+v, +c, +i}, +rest} Inl{q}:
      four.site(v, c, i, t, zs, n, ws, ds, z, K.and.l(Bool.not(v) && (U32.is_eq(c, 3) && Four(i)), Fours(rest), h), q)
    case Con{To.Site{+v, +c, +i}, +rest} Inr{q}:
      four.sites(rest, t, zs, n, ws, ds, z, K.and.r(Bool.not(v) && (U32.is_eq(c, 3) && Four(i)), Fours(rest), h), q)

def flow.in(ts: T.Touches(), +ss: To.Sites(), +n: U32, +two: Nat, +l: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +z: Wi.Has(Bz.Zs(two, l, b, w, code, arr, xs)), +h: Yes(Fours(ss)), g: Fl.All.flow(ts, ss, n, Fl.At{l, two, b, w})) -> Zo.Inside(ts, Bz.Zs(two, l, b, w, code, arr, xs)):
  match ts g:
    case Nil{} _:
      Unit{}
    case Con{+t, +rest} Tuple{Inl{a}, r}:
      (Dd.control(l, two, b, w, code, arr, xs, t, a), flow.in(rest, ss, n, two, l, b, w, code, arr, xs, z, h, r))
    case Con{+t, +rest} Tuple{Inr{Tuple{+ws, Tuple{+ds, Tuple{_, o}}}}, r}:
      (four.sites(ss, t, Bz.Zs(two, l, b, w, code, arr, xs), n, ws, ds, z, h, o), flow.in(rest, ss, n, two, l, b, w, code, arr, xs, z, h, r))

# LEMMA
def flowed(+c: Sh.Code, +fs: Fa.Facts(), +two: Nat, +l: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +n: U32, +ws: Vs(), +ds: Mm.Buffers, a: Here(two, l, b, w, code, arr, xs), +g: Pl.Lane(l, two, ws), +hs: Fa.Holds(fs, ws), +lv: Yes(To.Code.leaves(c, Fl.Ends())), +h: Yes(Fours(Fl.Code.open(c, Nil{}, fs, Fl.At{l, two, b, w})))) -> Zo.Inside(Of(c, n, ws, ds), Bz.Zs(two, l, b, w, code, arr, xs)):
  (+f, (+o, +z)) = a
  flow.in(Of(c, n, ws, ds), Fl.Code.open(c, Nil{}, fs, Fl.At{l, two, b, w}), n, two, l, b, w, code, arr, xs, z, h, Fl.code(c, Nil{}, fs, n, 0, 0, Fl.At{l, two, b, w}, ws, ds, f, o, lv, g, hs))

def flowed.exp(+e: Sh.Exp, +fs: Fa.Facts(), +two: Nat, +l: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +n: U32, +ws: Vs(), +ds: Mm.Buffers, a: Here(two, l, b, w, code, arr, xs), +g: Pl.Lane(l, two, ws), +hs: Fa.Holds(fs, ws), +h: Yes(Fours(Fl.Exp.open(e, Nil{}, fs, Fl.At{l, two, b, w})))) -> Zo.Inside(T.Exp.touches(e, n, ws, ds), Bz.Zs(two, l, b, w, code, arr, xs)):
  (+f, (+o, +z)) = a
  flow.in(T.Exp.touches(e, n, ws, ds), Fl.Exp.open(e, Nil{}, fs, Fl.At{l, two, b, w}), n, two, l, b, w, code, arr, xs, z, h, Fl.exp(e, Nil{}, fs, n, Fl.At{l, two, b, w}, ws, ds, f, o, g, hs))

# A code of sets, and then another one
# ------------------------------------

def Sets(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, d}:
      Sets(d)
    case _:
      False{}

def left(xs: T.Touches(), +ys: T.Touches(), +zs: Zo.Zones(), h: Zo.Inside(T.Both(xs, ys), zs)) -> Zo.Inside(xs, zs):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+t, +rest} Tuple{a, b}:
      (a, left(rest, ys, zs, b))

def right(xs: T.Touches(), +ys: T.Touches(), +zs: Zo.Zones(), h: Zo.Inside(T.Both(xs, ys), zs)) -> Zo.Inside(ys, zs):
  match xs h:
    case Nil{} +g:
      g
    case Con{+t, +rest} Tuple{_, b}:
      right(rest, ys, zs, b)

def next.at(+m: Maybe<&2, U32>, -f: U32 -> T.Touches(), +zs: Zo.Zones(), +x: U32, +e: {m == Some{x} : Maybe<&2, U32>}, h: Zo.Inside(T.Next(m, f), zs)) -> Zo.Inside(f(x), zs):
  %e : Zo.Inside(T.Next(_, f), zs)
  h

# the touches of the sets, and then those of the other one
def thens(a: Sh.Code, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: Me.St, +zs: Zo.Zones(), +o: Yes(Sets(a)), r: {Run(Th.Then(a, d), n, vs, bs) == Some{x} : Mst()}, +h: Zo.Inside(Of(a, n, vs, bs), zs),
  k: @+us: Vs() -> @+p: {Run(a, n, vs, bs) == Some{Me.St{us, bs}} : Mst()} -> @+q: {Run(d, n, us, bs) == Some{x} : Mst()} -> Zo.Inside(Of(d, n, us, bs), zs)) -> Zo.Inside(Of(Th.Then(a, d), n, vs, bs), zs):
  match a:
    case Sh.Code.end{}:
      k(vs)({==})(r)
    case Sh.Code.set{+u, +e, +c}:
      +ts = T.Exp.touches(e, n, vs, bs)
      +m = Me.Exp.eval(e, n, vs, bs)
      set(u, e, Th.Then(c, d), n, vs, bs, x, zs, r, left(ts, T.Next(m, v => Of(c, n, Me.With(U32, vs, u, 0, v), bs)), zs, h), +v => +p => +q =>
        thens(c, d, n, Me.With(U32, vs, u, 0, v), bs, x, zs, o, q, next.at(m, v => Of(c, n, Me.With(U32, vs, u, 0, v), bs), zs, v, p, right(ts, T.Next(m, v => Of(c, n, Me.With(U32, vs, u, 0, v), bs)), zs, h)),
          +us => +p2 => +q2 => k(us)((%Equal.sym(Maybe<&2, U32>, m, Some{v}, p) : {Maybe.bind(&2, U32, Me.St, _, v => Run(c, n, Me.With(U32, vs, u, 0, v), bs)) == Some{Me.St{us, bs}} : Mst()}; p2))(q2)))
    case Sh.Code.put{+p, +q, +s, +t}:
      K.ff(Zo.Inside(Of(Th.Then(Sh.Code.put{p, q, s, t}, d), n, vs, bs), zs), o)
    case Sh.Code.if{+p, +q, +s, +t}:
      K.ff(Zo.Inside(Of(Th.Then(Sh.Code.if{p, q, s, t}, d), n, vs, bs), zs), o)
    case Sh.Code.switch{+p, +q, +s}:
      K.ff(Zo.Inside(Of(Th.Then(Sh.Code.switch{p, q, s}, d), n, vs, bs), zs), o)
    case Sh.Code.case{+p, +q}:
      K.ff(Zo.Inside(Of(Th.Then(Sh.Code.case{p, q}, d), n, vs, bs), zs), o)

# The two arms, where each knows its own run
def arms.ran(+b: Bool, +ta: T.Touches(), +tb: T.Touches(), +ma: Mst(), +mb: Mst(), +d: Sh.Code, +n: U32, +x: Me.St, +zs: Zo.Zones(), +r: {Me.St.then(Bool.pick(Mst(), b, ma, mb), us => cs => Run(d, n, us, cs)) == Some{x} : Mst()},
  ha: @+e: Yes(b) -> @+us: Vs() -> @+cs: Mm.Buffers -> @+p: {ma == Some{Me.St{us, cs}} : Mst()} -> @+q: {Run(d, n, us, cs) == Some{x} : Mst()} -> Zo.Inside(ta, zs), hb: @+e: {b == False{} : Bool} -> @+us: Vs() -> @+cs: Mm.Buffers -> @+p: {mb == Some{Me.St{us, cs}} : Mst()} -> @+q: {Run(d, n, us, cs) == Some{x} : Mst()} -> Zo.Inside(tb, zs),
  k: @+us: Vs() -> @+cs: Mm.Buffers -> @+p: {Bool.pick(Mst(), b, ma, mb) == Some{Me.St{us, cs}} : Mst()} -> @+q: {Run(d, n, us, cs) == Some{x} : Mst()} -> Zo.Inside(Of(d, n, us, cs), zs)) -> Zo.Inside(T.Both(Bool.pick(T.Touches(), b, ta, tb), T.After(Bool.pick(Mst(), b, ma, mb), us => cs => Of(d, n, us, cs))), zs):
  arms(b, ta, tb, ma, mb, d, n, x, zs, r,
    +e => Cd.ran(Zo.Inside(ta, zs), ma, us => cs => Run(d, n, us, cs), x, (%e : {Me.St.then(Bool.pick(Mst(), _, ma, mb), us => cs => Run(d, n, us, cs)) == Some{x} : Mst()}; r), ha(e)),
    +e => Cd.ran(Zo.Inside(tb, zs), mb, us => cs => Run(d, n, us, cs), x, (%e : {Me.St.then(Bool.pick(Mst(), _, ma, mb), us => cs => Run(d, n, us, cs)) == Some{x} : Mst()}; r), hb(e)), k)

# What variables have
# -------------------

def Vals(fs: Fa.Facts(), +ws: Vs()) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{Fa.Fact{+u, +x}, +rest}:
      K.P2({Me.At(U32, ws, u, 0) == Some{x} : Maybe<&2, U32>}, Vals(rest, ws))

def Names(fs: Fa.Facts()) -> Vs():
  match fs:
    case Nil{}:
      Nil{}
    case Con{Fa.Fact{+u, _}, rest}:
      Con{u, Names(rest)}

def vals.back(fs: Fa.Facts(), +vs: Vs(), +ws: Vs(), k: To.Kept(Names(fs), vs, ws), h: Vals(fs, ws)) -> Vals(fs, vs):
  match fs k h:
    case Nil{} _ _:
      Unit{}
    case Con{Fa.Fact{+u, +x}, +rest} Tuple{+e, k2} Tuple{+a, h2}:
      (Equal.trans(Maybe<&2, U32>, Me.At(U32, vs, u, 0), Me.At(U32, ws, u, 0), Some{x}, e, a), vals.back(rest, vs, ws, k2, h2))

def vals.forth(fs: Fa.Facts(), +vs: Vs(), +ws: Vs(), k: To.Kept(Names(fs), vs, ws), h: Vals(fs, vs)) -> Vals(fs, ws):
  match fs k h:
    case Nil{} _ _:
      Unit{}
    case Con{Fa.Fact{+u, +x}, +rest} Tuple{+e, k2} Tuple{+a, h2}:
      (Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, u, 0), Me.At(U32, vs, u, 0), Some{x}, Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, u, 0), Me.At(U32, ws, u, 0), e), a), vals.forth(rest, vs, ws, k2, h2))

# a run that does not set them, backwards and forwards
def ran.back(+fs: Fa.Facts(), +c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: Me.St, +r: {Run(c, n, vs, bs) == Some{x} : Mst()}, +o: Yes(To.Code.leaves(c, Names(fs))), h: Vals(fs, Cd.St.vs(x))) -> Vals(fs, vs):
  vals.back(fs, vs, Cd.St.vs(x), To.kept(c, n, 0, 0, Names(fs), vs, vs, bs, x, r, o, To.kept.all(Names(fs), vs)), h)

def ran.forth(+fs: Fa.Facts(), +c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: Me.St, +r: {Run(c, n, vs, bs) == Some{x} : Mst()}, +o: Yes(To.Code.leaves(c, Names(fs))), h: Vals(fs, vs)) -> Vals(fs, Cd.St.vs(x)):
  vals.forth(fs, vs, Cd.St.vs(x), To.kept(c, n, 0, 0, Names(fs), vs, vs, bs, x, r, o, To.kept.all(Names(fs), vs)), h)

# A question of which the answer is known
# ---------------------------------------

def taken.both(ta: T.Touches(), +m: Mst(), +d: Sh.Code, +n: U32, +us: Vs(), +cs: Mm.Buffers, +zs: Zo.Zones(), +p: {m == Some{Me.St{us, cs}} : Mst()}, h: K.P2(Zo.Inside(ta, zs), Zo.Inside(Of(d, n, us, cs), zs))) -> Zo.Inside(T.Both(ta, T.After(m, us => cs => Of(d, n, us, cs))), zs):
  match h:
    case Tuple{a, b}:
      Wi.both(ta, T.After(m, us => cs => Of(d, n, us, cs)), zs, a, (%Equal.sym(Mst(), m, Some{Me.St{us, cs}}, p) : Zo.Inside(T.After(_, us => cs => Of(d, n, us, cs)), zs); b))

def taken.of(+v: U32, +q: Bool, +hq: {U32.is_ne(v, 0) == q : Bool}, +ta: T.Touches(), +tb: T.Touches(), +ma: Mst(), +mb: Mst(), +d: Sh.Code, +n: U32, +x: Me.St, +zs: Zo.Zones(), +r: {Me.St.then(Arm(v, ma, mb), us => cs => Run(d, n, us, cs)) == Some{x} : Mst()},
  k: @+us: Vs() -> @+cs: Mm.Buffers -> @+p: {Bool.pick(Mst(), q, ma, mb) == Some{Me.St{us, cs}} : Mst()} -> @+g: {Run(d, n, us, cs) == Some{x} : Mst()} -> K.P2(Zo.Inside(Bool.pick(T.Touches(), q, ta, tb), zs), Zo.Inside(Of(d, n, us, cs), zs))) ->
  Zo.Inside(T.Both(Bool.pick(T.Touches(), U32.is_ne(v, 0), ta, tb), T.After(Arm(v, ma, mb), us => cs => Of(d, n, us, cs))), zs):
  %Equal.sym(Bool, U32.is_ne(v, 0), q, hq) : Zo.Inside(T.Both(Bool.pick(T.Touches(), _, ta, tb), T.After(Bool.pick(Mst(), _, ma, mb), us => cs => Of(d, n, us, cs))), zs)
  +m = Bool.pick(Mst(), q, ma, mb)
  Cd.ran(Zo.Inside(T.Both(Bool.pick(T.Touches(), q, ta, tb), T.After(m, us => cs => Of(d, n, us, cs))), zs), m, us => cs => Run(d, n, us, cs), x, (%hq : {Me.St.then(Bool.pick(Mst(), _, ma, mb), us => cs => Run(d, n, us, cs)) == Some{x} : Mst()}; r),
    +us => +cs => +p => +g => taken.both(Bool.pick(T.Touches(), q, ta, tb), m, d, n, us, cs, zs, p, k(us)(cs)(p)(g)))

def taken(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: Me.St, +zs: Zo.Zones(), r: {Run(Sh.Code.if{t, a, b, d}, n, vs, bs) == Some{x} : Mst()}, h: Zo.Inside(T.Exp.touches(t, n, vs, bs), zs), +y: U32, +e: {Me.Exp.eval(t, n, vs, bs) == Some{y} : Maybe<&2, U32>}, +q: Bool, +hq: {U32.is_ne(y, 0) == q : Bool},
  k: @+us: Vs() -> @+cs: Mm.Buffers -> @+p: {Bool.pick(Mst(), q, Run(a, n, vs, bs), Run(b, n, vs, bs)) == Some{Me.St{us, cs}} : Mst()} -> @+g: {Run(d, n, us, cs) == Some{x} : Mst()} -> K.P2(Zo.Inside(Bool.pick(T.Touches(), q, Of(a, n, vs, bs), Of(b, n, vs, bs)), zs), Zo.Inside(Of(d, n, us, cs), zs))) -> Zo.Inside(Of(Sh.Code.if{t, a, b, d}, n, vs, bs), zs):
  ifs(t, a, b, d, n, vs, bs, x, zs, r, h, +v => +p => +g =>
    taken.of(v, q, (%K.some.inj(U32, y, v, Equal.trans(Maybe<&2, U32>, Some{y}, Me.Exp.eval(t, n, vs, bs), Some{v}, Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, vs, bs), Some{y}, e), p)) : {U32.is_ne(_, 0) == q : Bool}; hq), Of(a, n, vs, bs), Of(b, n, vs, bs), Run(a, n, vs, bs), Run(b, n, vs, bs), d, n, x, zs, g, k))
