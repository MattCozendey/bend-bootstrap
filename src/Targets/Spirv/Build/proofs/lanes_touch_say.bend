# The word that a lane says a second time
# =======================================
#
# Echo of ../../Machine/group.bend writes in a record. LEMMA echo.in: it touches what the zones give, when they give that word of the record as the own words of the lane name it before the first code of the turn. In between, a lane that takes a new
# epoch only clears that own word (LEMMA quiet).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bs
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as Cd
import ../../Shader/proofs/exp.bend as X
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/operand.bend as Op
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/touched.bend as To
import ../../Machine/proofs/control.bend as C
import ../../Machine/proofs/control_sites.bend as Cs
import ../../Machine/proofs/control_own.bend as Co
import ../../Machine/proofs/flow.bend as Fl
import ../../Machine/proofs/flow_facts.bend as Fa
import ../../Machine/proofs/flow_places.bend as Pl
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ../../Machine/proofs/width_touched.bend as Wi
import ../../Machine/proofs/board_zoned.bend as Bz
import ../../Machine/proofs/touch_steps.bend as St
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/writes_split.bend as Wx
import ./lanes_touch_first.bend as Fi

def Vs() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# The places of the writes
# ------------------------

def Konst(m: Maybe<&2, Sh.Exp>) -> Mu():
  match m:
    case Some{Sh.Exp.k{d}}:
      Some{d}
    case _:
      None{}

def Inner(m: Maybe<&2, Sh.Exp>) -> Mu():
  match m:
    case None{}:
      None{}
    case Some{y}:
      Konst(Cs.Strip(y, G.Rel()))

def Place(at: Sh.Exp) -> Mu():
  Inner(Cs.Strip(at, G.Base()))

def Here(+d: U32) -> Sh.Exp:
  Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), G.K(d)))

def konst(m: Maybe<&2, Sh.Exp>, +d: U32, h: {Konst(m) == Some{d} : Mu()}) -> {m == Some{G.K(d)} : Maybe<&2, Sh.Exp>}:
  match m:
    case None{}:
      K.none.some(U32, {None{} == Some{G.K(d)} : Maybe<&2, Sh.Exp>}, d, h)
    case Some{Sh.Exp.k{+c}}:
      %K.some.inj(U32, c, d, h) : {Some{Sh.Exp.k{c}} == Some{Sh.Exp.k{_}} : Maybe<&2, Sh.Exp>}
      {==}
    case Some{Sh.Exp.var{+a}}:
      K.none.some(U32, {Some{Sh.Exp.var{a}} == Some{G.K(d)} : Maybe<&2, Sh.Exp>}, d, h)
    case Some{Sh.Exp.lane{}}:
      K.none.some(U32, {Some{Sh.Exp.lane{}} == Some{G.K(d)} : Maybe<&2, Sh.Exp>}, d, h)
    case Some{Sh.Exp.at{+a, +b}}:
      K.none.some(U32, {Some{Sh.Exp.at{a, b}} == Some{G.K(d)} : Maybe<&2, Sh.Exp>}, d, h)
    case Some{Sh.Exp.op{+a, +b, +c}}:
      K.none.some(U32, {Some{Sh.Exp.op{a, b, c}} == Some{G.K(d)} : Maybe<&2, Sh.Exp>}, d, h)
    case Some{Sh.Exp.ones{+a}}:
      K.none.some(U32, {Some{Sh.Exp.ones{a}} == Some{G.K(d)} : Maybe<&2, Sh.Exp>}, d, h)
    case Some{Sh.Exp.pick{+a, +b, +c}}:
      K.none.some(U32, {Some{Sh.Exp.pick{a, b, c}} == Some{G.K(d)} : Maybe<&2, Sh.Exp>}, d, h)

def place.of(m: Maybe<&2, Sh.Exp>, +at: Sh.Exp, +d: U32, e: {Cs.Strip(at, G.Base()) == m : Maybe<&2, Sh.Exp>}, h: {Inner(m) == Some{d} : Mu()}) -> {at == Here(d) : Sh.Exp}:
  match m:
    case None{}:
      K.none.some(U32, {at == Here(d) : Sh.Exp}, d, h)
    case Some{+y}:
      %Cs.strip(y, G.Rel(), G.K(d), konst(Cs.Strip(y, G.Rel()), d, h)) : {at == Ma.Add(G.V(G.Base()), _) : Sh.Exp}
      Cs.strip(at, G.Base(), y, e)

def Zero(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{c}:
      U32.is_eq(c, 0)
    case _:
      False{}

def Fine(m: Mu(), +e: Sh.Exp) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{+d}:
      Bool.not(U32.is_eq(104, d)) || (U32.is_eq(d, 104) && Zero(e))

def Ends() -> Vs():
  [G.Base(), G.Rel()]

def Quiet(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{+u, _, d}:
      Bool.and(To.Other(u, Ends()), Quiet(d))
    case Sh.Code.put{+b, +at, +e, d}:
      (U32.is_eq(b, 0) && Fine(Place(at), e)) && Quiet(d)
    case Sh.Code.if{_, a, b, d}:
      Quiet(a) && (Quiet(b) && Quiet(d))
    case Sh.Code.switch{_, _, _}:
      False{}
    case Sh.Code.case{_, _}:
      False{}

def see() -> Yes(Quiet(Fi.Sl(G.Epoch.see()))):
  {==}

# The own word
# ------------

def Spot(+s: U32, +r: U32) -> U32:
  U32.add(s, U32.add(r, 104))

def Lane(+s: U32, +r: U32) -> Fa.Facts():
  [Fa.Fact{G.Base(), s}, Fa.Fact{G.Rel(), r}]

# the word as it was, or none
def Same(+s: U32, +r: U32, +m: Mu(), +cs: Mm.Buffers) -> Data:
  Gc.Alt({Me.Read(cs, 0, Spot(s, r)) == m : Mu()}, {Me.Read(cs, 0, Spot(s, r)) == Some{0} : Mu()})

def Went(+s: U32, +r: U32, +m: Mu(), +x: Me.St) -> Data:
  K.P2(Same(s, r, m, Cd.St.bs(x)), St.Vals(Lane(s, r), Cd.St.vs(x)))

def word.move(+s: U32, +r: U32, +m: Mu(), +bs: Mm.Buffers, +cs: Mm.Buffers, +e: {Me.Read(cs, 0, Spot(s, r)) == Me.Read(bs, 0, Spot(s, r)) : Mu()}, h: Same(s, r, m, bs)) -> Same(s, r, m, cs):
  match h:
    case Inl{a}:
      Inl{Equal.trans(Mu(), Me.Read(cs, 0, Spot(s, r)), Me.Read(bs, 0, Spot(s, r)), m, e, a)}
    case Inr{a}:
      Inr{Equal.trans(Mu(), Me.Read(cs, 0, Spot(s, r)), Me.Read(bs, 0, Spot(s, r)), Some{0}, e, a)}

def at.value(+d: U32, +s: U32, +r: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, h: St.Vals(Lane(s, r), vs)) -> {Me.Exp.eval(Here(d), n, vs, bs) == Some{U32.add(s, U32.add(r, d))} : Mu()}:
  match h:
    case Tuple{+hs, Tuple{+hr, _}}:
      Fi.two(Sh.Bin.add{}, G.V(G.Base()), Ma.Add(G.V(G.Rel()), G.K(d)), n, vs, bs, s, U32.add(r, d), hs, Fi.two(Sh.Bin.add{}, G.V(G.Rel()), G.K(d), n, vs, bs, r, d, hr, {==}))

def no(b: Bool, +e: {b == True{} : Bool}, +h: Yes(Bool.not(b))) -> Empty:
  match b:
    case True{}:
      K.ff(Empty, h)
    case False{}:
      K.ff(Empty, e)

def left(+a: U32, +b: U32, +c: U32, +h: {U32.add(a, b) == U32.add(a, c) : U32}) -> {b == c : U32}:
  Gr.cancel(b, c, a, Equal.trans(U32, U32.add(b, a), U32.add(a, b), U32.add(c, a), Gr.comm(b, a), Equal.trans(U32, U32.add(a, b), U32.add(a, c), U32.add(c, a), h, Gr.comm(a, c))))

# other places are other words
def far(b: Bool, +s: U32, +r: U32, +d: U32, +e: {U32.is_eq(Spot(s, r), U32.add(s, U32.add(r, d))) == b : Bool}, +h: Yes(Bool.not(U32.is_eq(104, d)))) -> Yes(Bool.not(b)):
  match b:
    case False{}:
      {==}
    case True{}:
      +e1 = {Q.eq.of(Spot(s, r), U32.add(s, U32.add(r, d)), e) : {Spot(s, r) == U32.add(s, U32.add(r, d)) : U32}}
      +e2 = left(s, U32.add(r, 104), U32.add(r, d), e1)
      +e3 = left(r, 104, d, e2)
      Empty.absurd(Yes(Bool.not(True{})), no(U32.is_eq(104, d), (%e3 : {U32.is_eq(104, _) == True{} : Bool}; {==}), h))

def zero.is(e: Sh.Exp, +x: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +h: Yes(Zero(e)), g: {Me.Exp.eval(e, n, vs, bs) == Some{x} : Mu()}) -> {x == 0 : U32}:
  match e:
    case Sh.Exp.k{+c}:
      Equal.trans(U32, x, c, 0, Equal.sym(U32, c, x, K.some.inj(U32, c, x, g)), Q.eq.of(c, 0, h))
    case Sh.Exp.var{_}:
      K.ff({x == 0 : U32}, h)
    case Sh.Exp.lane{}:
      K.ff({x == 0 : U32}, h)
    case Sh.Exp.at{_, _}:
      K.ff({x == 0 : U32}, h)
    case Sh.Exp.op{_, _, _}:
      K.ff({x == 0 : U32}, h)
    case Sh.Exp.ones{_}:
      K.ff({x == 0 : U32}, h)
    case Sh.Exp.pick{_, _, _}:
      K.ff({x == 0 : U32}, h)

def put.at(+d: U32, +e: Sh.Exp, +s: U32, +r: U32, +m: Mu(), +n: U32, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +x: U32, +hw: Same(s, r, m, bs), +he: {Me.Exp.eval(e, n, vs, bs) == Some{x} : Mu()}, +wr: {Me.Write(bs, 0, U32.add(s, U32.add(r, d)), x) == Some{cs} : Maybe<&2, Mm.Buffers>}, +h: Yes(Fine(Some{d}, e))) -> Same(s, r, m, cs):
  +A = Bool.not(U32.is_eq(104, d))
  +B = U32.is_eq(d, 104) && Zero(e)
  Bs.or.case(A, B, Same(s, r, m, cs), h,
    +g => word.move(s, r, m, bs, cs, Wr.other(bs, 0, U32.add(s, U32.add(r, d)), x, cs, 0, Spot(s, r), wr, Bs.or.r(Bool.not(U32.is_eq(0, 0)), Bool.not(U32.is_eq(Spot(s, r), U32.add(s, U32.add(r, d)))), far(U32.is_eq(Spot(s, r), U32.add(s, U32.add(r, d))), s, r, d, {==}, g))), hw),
    +g => Inr{(%Q.eq.of(d, 104, K.and.l(U32.is_eq(d, 104), Zero(e), g)) : {Me.Read(cs, 0, U32.add(s, U32.add(r, _))) == Some{0} : Mu()};
      %zero.is(e, x, n, vs, bs, K.and.r(U32.is_eq(d, 104), Zero(e), g), he) : {Me.Read(cs, 0, U32.add(s, U32.add(r, d))) == Some{_} : Mu()};
      Wr.there(bs, 0, U32.add(s, U32.add(r, d)), x, cs, wr))})

def put.of(p: Mu(), +at: Sh.Exp, +e: Sh.Exp, +s: U32, +r: U32, +m: Mu(), +n: U32, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +x: U32, +pe: {Place(at) == p : Mu()}, +hw: Same(s, r, m, bs), +hv: St.Vals(Lane(s, r), vs), +ha: {Me.Exp.eval(at, n, vs, bs) == Some{j} : Mu()}, +he: {Me.Exp.eval(e, n, vs, bs) == Some{x} : Mu()},
  +wr: {Me.Write(bs, 0, j, x) == Some{cs} : Maybe<&2, Mm.Buffers>}, +h: Yes(Fine(p, e))) -> Same(s, r, m, cs):
  match p:
    case None{}:
      K.ff(Same(s, r, m, cs), h)
    case Some{+d}:
      +i = U32.add(s, U32.add(r, d))
      +ej = {K.some.inj(U32, j, i, Equal.trans(Mu(), Some{j}, Me.Exp.eval(Here(d), n, vs, bs), Some{i}, Equal.sym(Mu(), Me.Exp.eval(Here(d), n, vs, bs), Some{j}, (%place.of(Cs.Strip(at, G.Base()), at, d, {==}, pe) : {Me.Exp.eval(_, n, vs, bs) == Some{j} : Mu()}; ha)), at.value(d, s, r, n, vs, bs, hv))) : {j == i : U32}}
      put.at(d, e, s, r, m, n, vs, bs, cs, x, hw, he, (%ej : {Me.Write(bs, 0, _, x) == Some{cs} : Maybe<&2, Mm.Buffers>}; wr), h)

def both(+s: U32, +r: U32, +m: Mu(), +us: Vs(), +cs: Mm.Buffers, +x: Me.St, h: Went(s, r, m, Me.St{us, cs}), k: @+w: Same(s, r, m, cs) -> @+g: St.Vals(Lane(s, r), us) -> Went(s, r, m, x)) -> Went(s, r, m, x):
  match h:
    case Tuple{+w, +g}:
      k(w)(g)

# LEMMA
def quiet(c: Sh.Code, +n: U32, +s: U32, +r: U32, +m: Mu(), +vs: Vs(), +bs: Mm.Buffers, +x: Me.St, h: {St.Run(c, n, vs, bs) == Some{x} : St.Mst()}, +o: Yes(Quiet(c)), +hw: Same(s, r, m, bs), +hv: St.Vals(Lane(s, r), vs)) -> Went(s, r, m, x):
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Me.St, Me.St{vs, bs}, x, h) : Went(s, r, m, _)
      (hw, hv)
    case Sh.Code.set{+u, +e, +d}:
      X.given(U32, Me.St, Went(s, r, m, x), Me.Exp.eval(e, n, vs, bs), v => St.Run(d, n, Me.With(U32, vs, u, 0, v), bs), x, h, +v => _ => q =>
        quiet(d, n, s, r, m, Me.With(U32, vs, u, 0, v), bs, x, q, K.and.r(To.Other(u, Ends()), Quiet(d), o), hw, St.vals.forth(Lane(s, r), vs, Me.With(U32, vs, u, 0, v), To.kept.set(Ends(), vs, vs, u, v, K.and.l(To.Other(u, Ends()), Quiet(d), o), To.kept.all(Ends(), vs)), hv)))
    case Sh.Code.put{+b, +at, +e, +d}:
      +P = U32.is_eq(b, 0) && Fine(Place(at), e)
      +p = {K.and.l(P, Quiet(d), o) : Yes(P)}
      X.given(U32, Me.St, Went(s, r, m, x), Me.Exp.eval(at, n, vs, bs), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, bs), v => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, v), cs => St.Run(d, n, vs, cs))), x, h, +j => +ha => q =>
        X.given(U32, Me.St, Went(s, r, m, x), Me.Exp.eval(e, n, vs, bs), v => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, v), cs => St.Run(d, n, vs, cs)), x, q, +v => +he => q2 =>
          X.given(Mm.Buffers, Me.St, Went(s, r, m, x), Me.Write(bs, b, j, v), cs => St.Run(d, n, vs, cs), x, q2, +cs => +wr => q3 =>
            quiet(d, n, s, r, m, vs, cs, x, q3, K.and.r(P, Quiet(d), o), put.of(Place(at), at, e, s, r, m, n, vs, bs, cs, j, v, {==}, hw, hv, ha, he, (%Q.eq.of(b, 0, K.and.l(U32.is_eq(b, 0), Fine(Place(at), e), p)) : {Me.Write(bs, _, j, v) == Some{cs} : Maybe<&2, Mm.Buffers>}; wr), K.and.r(U32.is_eq(b, 0), Fine(Place(at), e), p)), hv))))
    case Sh.Code.if{+t, +a, +b, +d}:
      +o2 = K.and.r(Quiet(a), Quiet(b) && Quiet(d), o)
      X.given(U32, Me.St, Went(s, r, m, x), Me.Exp.eval(t, n, vs, bs), v => Me.St.then(St.Arm(v, St.Run(a, n, vs, bs), St.Run(b, n, vs, bs)), us => cs => St.Run(d, n, us, cs)), x, h, +v => _ => q =>
        Cd.ran(Went(s, r, m, x), St.Arm(v, St.Run(a, n, vs, bs), St.Run(b, n, vs, bs)), us => cs => St.Run(d, n, us, cs), x, q, +us => +cs => p2 => +q2 =>
          both(s, r, m, us, cs, x, To.pick.runs(U32.is_ne(v, 0), St.Run(a, n, vs, bs), St.Run(b, n, vs, bs), Went(s, r, m, Me.St{us, cs}), Me.St{us, cs}, p2,
            p3 => quiet(a, n, s, r, m, vs, bs, Me.St{us, cs}, p3, K.and.l(Quiet(a), Quiet(b) && Quiet(d), o), hw, hv), p3 => quiet(b, n, s, r, m, vs, bs, Me.St{us, cs}, p3, K.and.l(Quiet(b), Quiet(d), o2), hw, hv)),
            +w => +g => quiet(d, n, s, r, m, us, cs, x, q2, K.and.r(Quiet(b), Quiet(d), o2), w, g))))
    case Sh.Code.switch{_, _, _}:
      K.ff(Went(s, r, m, x), o)
    case Sh.Code.case{_, _}:
      K.ff(Went(s, r, m, x), o)

# What the question says
# ----------------------

def inv(-R: Data, +o: Sh.Bin, +a: Sh.Exp, +b: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +z: U32, h: {Me.Exp.eval(Sh.Exp.op{o, a, b}, n, vs, bs) == Some{z} : Mu()}, k: @+x: U32 -> @+y: U32 -> @+p: {Me.Exp.eval(a, n, vs, bs) == Some{x} : Mu()} -> @+q: {Me.Exp.eval(b, n, vs, bs) == Some{y} : Mu()} -> @+g: {Me.Bin.eval(o, x, y) == Some{z} : Mu()} -> R) -> R:
  X.given(U32, U32, R, Me.Exp.eval(a, n, vs, bs), +x => Maybe.bind(&2, U32, U32, Me.Exp.eval(b, n, vs, bs), y => Me.Bin.eval(o, x, y)), z, h, +x => +p => h2 =>
    X.given(U32, U32, R, Me.Exp.eval(b, n, vs, bs), y => Me.Bin.eval(o, x, y), z, h2, +y => +q => +g => k(x)(y)(p)(q)(g)))

# with the second number known
def inv.by(-R: Data, +o: Sh.Bin, +a: Sh.Exp, +b: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +z: U32, +y: U32, +e: {Me.Exp.eval(b, n, vs, bs) == Some{y} : Mu()}, h: {Me.Exp.eval(Sh.Exp.op{o, a, b}, n, vs, bs) == Some{z} : Mu()}, k: @+x: U32 -> @+p: {Me.Exp.eval(a, n, vs, bs) == Some{x} : Mu()} -> @+g: {Me.Bin.eval(o, x, y) == Some{z} : Mu()} -> R) -> R:
  inv(R, o, a, b, n, vs, bs, z, h, +x => +y2 => +p => +q => +g => k(x)(p)((%K.some.inj(U32, y2, y, Equal.trans(Mu(), Some{y2}, Me.Exp.eval(b, n, vs, bs), Some{y}, Equal.sym(Mu(), Me.Exp.eval(b, n, vs, bs), Some{y2}, q), e)) : {Me.Bin.eval(o, x, _) == Some{z} : Mu()}; g)))

def bits.no(+p: U32, +q: U32, +x: U32, +y: U32, +v: U32, +ex: {p == x : U32}, +ey: {q == y : U32}, +ev: {U32.and(x, y) == v : U32}, +h: Yes(U32.is_ne(v, 0)), +z: {U32.and(p, q) == 0 : U32}) -> {False{} == True{} : Bool}:
  +e = {Equal.trans(U32, v, U32.and(p, q), 0, (%Equal.sym(U32, q, y, ey) : {v == U32.and(p, _) : U32}; %Equal.sym(U32, p, x, ex) : {v == U32.and(_, y) : U32}; Equal.sym(U32, U32.and(x, y), v, ev)), z) : {v == 0 : U32}}
  %e : {U32.is_ne(_, 0) == True{} : Bool}
  h

def bits(p: Bool, q: Bool, +x: U32, +y: U32, +v: U32, +ex: {Me.Bit(p) == x : U32}, +ey: {Me.Bit(q) == y : U32}, +ev: {U32.and(x, y) == v : U32}, +h: Yes(U32.is_ne(v, 0))) -> K.P2(Yes(p), Yes(q)):
  match p q ex ey:
    case True{} True{} _ _:
      ({==}, {==})
    case False{} False{} +e1 +e2:
      K.ff(K.P2(Yes(False{}), Yes(False{})), bits.no(0, 0, x, y, v, e1, e2, ev, h, {==}))
    case False{} True{} +e1 +e2:
      K.ff(K.P2(Yes(False{}), Yes(True{})), bits.no(0, 1, x, y, v, e1, e2, ev, h, {==}))
    case True{} False{} +e1 +e2:
      K.ff(K.P2(Yes(True{}), Yes(False{})), bits.no(1, 0, x, y, v, e1, e2, ev, h, {==}))

# The places of the code
# ----------------------

def Mine(+d: U32) -> Sh.Exp:
  Sh.Exp.at{0, Here(d)}

def Test() -> Sh.Exp:
  Ma.And(Ma.Ne(Mine(104), G.K(0)), Ma.Ne(Ma.And(Ma.Shr(Mine(104), 2), G.K(1)), G.V(G.Bank())))

def Clear() -> Sh.Code:
  Ma.Put(0, Here(104), G.K(0), Ma.End())

def text() -> {Fi.Sl(G.Echo()) == G.When(Test(), Ma.Put(1, Ma.Shr(Mine(104), 2), Mine(105), Clear())) : Sh.Code}:
  {==}

def Open.exp(e: Sh.Exp, +fs: Fa.Facts(), +l: Nat, +two: Nat, +b: Bool, +w: U32) -> Bool:
  St.Fours(Fl.Exp.open(e, Nil{}, fs, Fl.At{l, two, b, w}))

def opens(l: Nat, +two: Nat, b: Bool, +w: U32) -> K.P2(Yes(Open.exp(Test(), Nil{}, l, two, b, w)), K.P2(Yes(Open.exp(Ma.Shr(Mine(104), 2), Nil{}, l, two, b, w)), K.P2(Yes(Open.exp(Mine(105), Nil{}, l, two, b, w)), Yes(Fi.Open(Clear(), Nil{}, l, two, b, w))))):
  match l b:
    case 0n False{}:
      ({==}, ({==}, ({==}, {==})))
    case 0n True{}:
      ({==}, ({==}, ({==}, {==})))
    case 1n+p False{}:
      ({==}, ({==}, ({==}, {==})))
    case 1n+p True{}:
      ({==}, ({==}, ({==}, {==})))

def Bs(+two: Nat, +l: Nat) -> U32:
  Gr.U(Nat.mul(l, C.Size(two)))

def Rl(+two: Nat) -> U32:
  Gr.U(Co.Rel(two))

# the zones give the word of the record that the lane has to say, when its own words say so
def Says(+two: Nat, +l: Nat, +b: Bool, +bs: Mm.Buffers, +zs: Zo.Zones()) -> Type:
  @+w: U32 -> @+j: U32 -> {Me.Read(bs, 0, Spot(Bs(two, l), Rl(two))) == Some{w} : Mu()} -> {Me.Bin.eval(Sh.Bin.shr{}, w, 2) == Some{j} : Mu()} -> Yes(U32.is_ne(w, 0)) -> Yes(U32.is_ne(U32.and(j, 1), Me.Bit(b))) -> @+i: Wr.In(bs, 1, j) -> Yes(Zo.Zones.have(zs, T.Touch{True{}, 1, j}))

# what is known where the lane says it
def Told(+two: Nat, +l: Nat, +b: Bool, +cs: Mm.Buffers, +j: U32) -> Data:
  Hp.Ex(U32, w => Gc.And({Me.Read(cs, 0, Spot(Bs(two, l), Rl(two))) == Some{w} : Mu()}, Gc.And({Me.Bin.eval(Sh.Bin.shr{}, w, 2) == Some{j} : Mu()}, Gc.And(Yes(U32.is_ne(w, 0)), Yes(U32.is_ne(U32.and(j, 1), Me.Bit(b)))))))

def mine(+d: U32, +s: U32, +r: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, h: St.Vals(Lane(s, r), vs)) -> {Me.Exp.eval(Mine(d), n, vs, bs) == Me.Read(bs, 0, U32.add(s, U32.add(r, d))) : Mu()}:
  %Equal.sym(Mu(), Me.Exp.eval(Here(d), n, vs, bs), Some{U32.add(s, U32.add(r, d))}, at.value(d, s, r, n, vs, bs, h)) : {Maybe.bind(&2, U32, U32, _, j => Me.Read(bs, 0, j)) == Me.Read(bs, 0, U32.add(s, U32.add(r, d))) : Mu()}
  {==}

def told.by(+two: Nat, +l: Nat, +b: Bool, +cs: Mm.Buffers, +w: U32, +j: U32, +w1: U32, +c: U32, +j1: U32, +rd: {Me.Read(cs, 0, Spot(Bs(two, l), Rl(two))) == Some{w} : Mu()}, +gj: {Me.Bin.eval(Sh.Bin.shr{}, w, 2) == Some{j} : Mu()}, +e1: {w1 == w : U32}, +e2: {j1 == j : U32}, +e3: {U32.and(j1, 1) == c : U32}, h: K.P2(Yes(U32.is_ne(w1, 0)), Yes(U32.is_ne(c, Me.Bit(b))))) -> Told(two, l, b, cs, j):
  match h:
    case Tuple{+h1, +h2}:
      (w, (rd, (gj, ((%e1 : Yes(U32.is_ne(_, 0)); h1), (%e2 : Yes(U32.is_ne(U32.and(_, 1), Me.Bit(b))); %Equal.sym(U32, U32.and(j1, 1), c, e3) : Yes(U32.is_ne(_, Me.Bit(b))); h2)))))

def same.of(+e: Sh.Exp, +n: U32, +us: Vs(), +cs: Mm.Buffers, +x: U32, +y: U32, +p: {Me.Exp.eval(e, n, us, cs) == Some{x} : Mu()}, +q: {Me.Exp.eval(e, n, us, cs) == Some{y} : Mu()}) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Mu(), Some{x}, Me.Exp.eval(e, n, us, cs), Some{y}, Equal.sym(Mu(), Me.Exp.eval(e, n, us, cs), Some{x}, p), q))

def rd.of(+two: Nat, +l: Nat, +n: U32, +us: Vs(), +cs: Mm.Buffers, +w: U32, +hl: St.Vals(Lane(Bs(two, l), Rl(two)), us), +pw: {Me.Exp.eval(Mine(104), n, us, cs) == Some{w} : Mu()}) -> {Me.Read(cs, 0, Spot(Bs(two, l), Rl(two))) == Some{w} : Mu()}:
  Equal.trans(Mu(), Me.Read(cs, 0, Spot(Bs(two, l), Rl(two))), Me.Exp.eval(Mine(104), n, us, cs), Some{w}, Equal.sym(Mu(), Me.Exp.eval(Mine(104), n, us, cs), Me.Read(cs, 0, Spot(Bs(two, l), Rl(two))), mine(104, Bs(two, l), Rl(two), n, us, cs, hl)), pw)

def told.in(+two: Nat, +l: Nat, +b: Bool, +n: U32, +us: Vs(), +cs: Mm.Buffers, +v: U32, +x: U32, +y: U32, +w: U32, +j: U32, +hb: {Me.At(U32, us, G.Bank(), 0) == Some{Me.Bit(b)} : Mu()}, +rd: {Me.Read(cs, 0, Spot(Bs(two, l), Rl(two))) == Some{w} : Mu()}, +pw: {Me.Exp.eval(Mine(104), n, us, cs) == Some{w} : Mu()}, +gj: {Me.Bin.eval(Sh.Bin.shr{}, w, 2) == Some{j} : Mu()}, +hj: {Me.Exp.eval(Ma.Shr(Mine(104), 2), n, us, cs) == Some{j} : Mu()},
  +px: {Me.Exp.eval(Ma.Ne(Mine(104), G.K(0)), n, us, cs) == Some{x} : Mu()}, +py: {Me.Exp.eval(Ma.Ne(Ma.And(Ma.Shr(Mine(104), 2), G.K(1)), G.V(G.Bank())), n, us, cs) == Some{y} : Mu()}, +gv: {U32.and(x, y) == v : U32}, +hv: Yes(U32.is_ne(v, 0))) -> Told(two, l, b, cs, j):
  inv.by(Told(two, l, b, cs, j), Sh.Bin.ne{}, Mine(104), G.K(0), n, us, cs, x, 0, {==}, px, +w1 => +pw1 => +gx =>
    inv.by(Told(two, l, b, cs, j), Sh.Bin.ne{}, Ma.And(Ma.Shr(Mine(104), 2), G.K(1)), G.V(G.Bank()), n, us, cs, y, Me.Bit(b), hb, py, +c => +pc => +gy =>
      inv.by(Told(two, l, b, cs, j), Sh.Bin.and{}, Ma.Shr(Mine(104), 2), G.K(1), n, us, cs, c, 1, {==}, pc, +j1 => +pj => +gc =>
        told.by(two, l, b, cs, w, j, w1, c, j1, rd, gj, same.of(Mine(104), n, us, cs, w1, w, pw1, pw), same.of(Ma.Shr(Mine(104), 2), n, us, cs, j1, j, pj, hj), K.some.inj(U32, U32.and(j1, 1), c, gc),
          bits(U32.is_ne(w1, 0), U32.is_ne(c, Me.Bit(b)), x, y, v, K.some.inj(U32, Me.Bit(U32.is_ne(w1, 0)), x, gx), K.some.inj(U32, Me.Bit(U32.is_ne(c, Me.Bit(b))), y, gy), gv, hv)))))

def told(+two: Nat, +l: Nat, +b: Bool, +n: U32, +us: Vs(), +cs: Mm.Buffers, +v: U32, +j: U32, +hl: St.Vals(Lane(Bs(two, l), Rl(two)), us), +hb: {Me.At(U32, us, G.Bank(), 0) == Some{Me.Bit(b)} : Mu()}, +ht: {Me.Exp.eval(Test(), n, us, cs) == Some{v} : Mu()}, +hv: Yes(U32.is_ne(v, 0)), +hj: {Me.Exp.eval(Ma.Shr(Mine(104), 2), n, us, cs) == Some{j} : Mu()}) -> Told(two, l, b, cs, j):
  inv.by(Told(two, l, b, cs, j), Sh.Bin.shr{}, Mine(104), G.K(2), n, us, cs, j, 2, {==}, hj, +w => +pw => +gj =>
    inv(Told(two, l, b, cs, j), Sh.Bin.and{}, Ma.Ne(Mine(104), G.K(0)), Ma.Ne(Ma.And(Ma.Shr(Mine(104), 2), G.K(1)), G.V(G.Bank())), n, us, cs, v, ht, +x => +y => +px => +py => +gv =>
      told.in(two, l, b, n, us, cs, v, x, y, w, j, hb, rd.of(two, l, n, us, cs, w, hl, pw), pw, gj, hj, px, py, K.some.inj(U32, U32.and(x, y), v, gv), hv)))

def when.no(q: Bool, +ta: T.Touches(), +ma: St.Mst(), +m: St.Mst(), +zs: Zo.Zones(), h: Yes(q) -> Zo.Inside(ta, zs)) -> Zo.Inside(T.Both(Bool.pick(T.Touches(), q, ta, Nil{}), T.After(Bool.pick(St.Mst(), q, ma, m), us => cs => Nil{})), zs):
  match q:
    case True{}:
      Wi.both(ta, T.After(ma, us => cs => Nil{}), zs, h({==}), St.ended(ma, zs))
    case False{}:
      St.ended(m, zs)

def cleared(m: Maybe<&2, Mm.Buffers>, +two: Nat, +l: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +n: U32, +us: Vs(), +a: St.Here(two, l, b, w, code, arr, xs), +g: Pl.Lane(l, two, us), +o: Yes(Fi.Open(Clear(), Nil{}, l, two, b, w))) -> Zo.Inside(T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{us, cs}, m), ws => cs => St.Of(Clear(), n, ws, cs)), Bz.Zs(two, l, b, w, code, arr, xs)):
  match m:
    case None{}:
      Unit{}
    case Some{+cs}:
      St.flowed(Clear(), Nil{}, two, l, b, w, code, arr, xs, n, us, cs, a, g, Unit{}, {==}, o)

# the write, and the own word behind it
def written(+two: Nat, +l: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +n: U32, +us: Vs(), +cs: Mm.Buffers, +a: St.Here(two, l, b, w, code, arr, xs), +g: Pl.Lane(l, two, us),
  o: K.P2(Yes(Open.exp(Test(), Nil{}, l, two, b, w)), K.P2(Yes(Open.exp(Ma.Shr(Mine(104), 2), Nil{}, l, two, b, w)), K.P2(Yes(Open.exp(Mine(105), Nil{}, l, two, b, w)), Yes(Fi.Open(Clear(), Nil{}, l, two, b, w))))),
  k: @+j: U32 -> @+e: {Me.Exp.eval(Ma.Shr(Mine(104), 2), n, us, cs) == Some{j} : Mu()} -> Yes(Zo.Zones.have(Bz.Zs(two, l, b, w, code, arr, xs), T.Touch{True{}, 1, j}))) -> Zo.Inside(St.Of(Ma.Put(1, Ma.Shr(Mine(104), 2), Mine(105), Clear()), n, us, cs), Bz.Zs(two, l, b, w, code, arr, xs)):
  match o:
    case Tuple{_, Tuple{+o2, Tuple{+o3, +o4}}}:
      +zs = Bz.Zs(two, l, b, w, code, arr, xs)
      +at = {Ma.Shr(Mine(104), 2) : Sh.Exp}
      +e = {Mine(105) : Sh.Exp}
      +m = Me.Exp.eval(at, n, us, cs)
      Wi.both(T.Exp.touches(at, n, us, cs), T.Both(T.Exp.touches(e, n, us, cs), T.Next(m, +j => Con{T.Touch{True{}, 1, j}, T.Next(Me.Exp.eval(e, n, us, cs), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{us, ds}, Me.Write(cs, 1, j, x)), ws => ds => St.Of(Clear(), n, ws, ds)))})), zs,
        St.flowed.exp(at, Nil{}, two, l, b, w, code, arr, xs, n, us, cs, a, g, Unit{}, o2),
        Wi.both(T.Exp.touches(e, n, us, cs), T.Next(m, +j => Con{T.Touch{True{}, 1, j}, T.Next(Me.Exp.eval(e, n, us, cs), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{us, ds}, Me.Write(cs, 1, j, x)), ws => ds => St.Of(Clear(), n, ws, ds)))}), zs, St.flowed.exp(e, Nil{}, two, l, b, w, code, arr, xs, n, us, cs, a, g, Unit{}, o3),
          St.next(m, +j => Con{T.Touch{True{}, 1, j}, T.Next(Me.Exp.eval(e, n, us, cs), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{us, ds}, Me.Write(cs, 1, j, x)), ws => ds => St.Of(Clear(), n, ws, ds)))}, zs, +j => +p =>
            (k(j)(p), St.next(Me.Exp.eval(e, n, us, cs), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{us, ds}, Me.Write(cs, 1, j, x)), ws => ds => St.Of(Clear(), n, ws, ds)), zs, +x => _ => cleared(Me.Write(cs, 1, j, x), two, l, b, w, code, arr, xs, n, us, a, g, o4))))))

def o.one(+two: Nat, +l: Nat, +b: Bool, +w: U32, o: K.P2(Yes(Open.exp(Test(), Nil{}, l, two, b, w)), K.P2(Yes(Open.exp(Ma.Shr(Mine(104), 2), Nil{}, l, two, b, w)), K.P2(Yes(Open.exp(Mine(105), Nil{}, l, two, b, w)), Yes(Fi.Open(Clear(), Nil{}, l, two, b, w)))))) -> Yes(Open.exp(Test(), Nil{}, l, two, b, w)):
  match o:
    case Tuple{r, _}:
      r

def use(+two: Nat, +l: Nat, +b: Bool, +cs: Mm.Buffers, +j: U32, +zs: Zo.Zones(), h: Told(two, l, b, cs, j), +i: Wr.In(cs, 1, j), s: Says(two, l, b, cs, zs)) -> Yes(Zo.Zones.have(zs, T.Touch{True{}, 1, j})):
  match h:
    case Tuple{+w, Tuple{+p, Tuple{+g, Tuple{+e, +f}}}}:
      s(w)(j)(p)(g)(e)(f)(i)

def lane.vals(+two: Nat, +l: Nat, +pb: U32, +b: Bool, +us: Vs(), h: St.Vals(Fi.F3(two, l, pb, b), us)) -> K.P2({Me.At(U32, us, G.Bank(), 0) == Some{Me.Bit(b)} : Mu()}, St.Vals(Lane(Bs(two, l), Rl(two)), us)):
  match h:
    case Tuple{+bk, Tuple{+a, Tuple{+c, _}}}:
      (bk, (a, (c, Unit{})))

# The own word behind the new epoch
# ---------------------------------

def in.size(+bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +e: {Wr.Size(cs, 1) == Wr.Size(bs, 1) : Mu()}, i: Wr.In(cs, 1, j)) -> Wr.In(bs, 1, j):
  match i:
    case Tuple{+n, Tuple{+a, +b}}:
      (n, (Equal.trans(Mu(), Wr.Size(bs, 1), Wr.Size(cs, 1), Some{n}, Equal.sym(Mu(), Wr.Size(cs, 1), Wr.Size(bs, 1), e), a), b))

def says.same(+two: Nat, +l: Nat, +b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +zs: Zo.Zones(), h: Same(Bs(two, l), Rl(two), Me.Read(bs, 0, Spot(Bs(two, l), Rl(two))), cs), +ez: {Wr.Size(cs, 1) == Wr.Size(bs, 1) : Mu()}, s: Says(two, l, b, bs, zs)) -> Says(two, l, b, cs, zs):
  match h:
    case Inl{+e}:
      +w => +j => +p => +g => +z => +o => +i => s(w)(j)(Equal.trans(Mu(), Me.Read(bs, 0, Spot(Bs(two, l), Rl(two))), Me.Read(cs, 0, Spot(Bs(two, l), Rl(two))), Some{w}, Equal.sym(Mu(), Me.Read(cs, 0, Spot(Bs(two, l), Rl(two))), Me.Read(bs, 0, Spot(Bs(two, l), Rl(two))), e), p))(g)(z)(o)(in.size(bs, cs, j, ez, i))
    case Inr{+e}:
      +w => +j => +p => +g => +z => +o => _ => K.ff(Yes(Zo.Zones.have(zs, T.Touch{True{}, 1, j})), (%Equal.sym(U32, 0, w, K.some.inj(U32, 0, w, Equal.trans(Mu(), Some{0}, Me.Read(cs, 0, Spot(Bs(two, l), Rl(two))), Some{w}, Equal.sym(Mu(), Me.Read(cs, 0, Spot(Bs(two, l), Rl(two))), Some{0}, e), p))) : {U32.is_ne(_, 0) == True{} : Bool}; z))

# The epoch that the lane knows
# -----------------------------

def Is.it(m: Mu()) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{d}:
      U32.is_eq(d, 104)

def Sure(t: Sh.Exp) -> Bool:
  match t:
    case Sh.Exp.k{c}:
      U32.is_ne(c, 0)
    case _:
      False{}

# the code surely leaves 0 in the own word
def Clears(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.set{+u, _, d}:
      Bool.and(To.Other(u, Ends()), Clears(d))
    case Sh.Code.put{+b, +at, +e, +d}:
      U32.is_eq(b, 0) && (Clears(d) || ((Is.it(Place(at)) && Zero(e)) && Quiet(d)))
    case Sh.Code.if{t, +a, _, d}:
      Sure(t) && ((Clears(a) && Quiet(a)) && Quiet(d))
    case _:
      False{}

def it.some(m: Mu(), h: Yes(Is.it(m))) -> {m == Some{104} : Mu()}:
  match m:
    case None{}:
      K.ff({None{} == Some{104} : Mu()}, h)
    case Some{+d}:
      %Q.eq.of(d, 104, h) : {Some{d} == Some{_} : Mu()}
      {==}

def none.same(+s: U32, +r: U32, +cs: Mm.Buffers, h: Same(s, r, Some{0}, cs)) -> {Me.Read(cs, 0, Spot(s, r)) == Some{0} : Mu()}:
  match h:
    case Inl{e}:
      e
    case Inr{e}:
      e

def put.it(+at: Sh.Exp, +e: Sh.Exp, +s: U32, +r: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +x: U32, +hv: St.Vals(Lane(s, r), vs), +ha: {Me.Exp.eval(at, n, vs, bs) == Some{j} : Mu()}, +he: {Me.Exp.eval(e, n, vs, bs) == Some{x} : Mu()}, +wr: {Me.Write(bs, 0, j, x) == Some{cs} : Maybe<&2, Mm.Buffers>}, +h: Yes(Is.it(Place(at)) && Zero(e))) -> Same(s, r, Some{0}, cs):
  +i = Spot(s, r)
  +ej = {K.some.inj(U32, j, i, Equal.trans(Mu(), Some{j}, Me.Exp.eval(Here(104), n, vs, bs), Some{i}, Equal.sym(Mu(), Me.Exp.eval(Here(104), n, vs, bs), Some{j}, (%place.of(Cs.Strip(at, G.Base()), at, 104, {==}, it.some(Place(at), K.and.l(Is.it(Place(at)), Zero(e), h))) : {Me.Exp.eval(_, n, vs, bs) == Some{j} : Mu()}; ha)), at.value(104, s, r, n, vs, bs, hv))) : {j == i : U32}}
  Inl{(%zero.is(e, x, n, vs, bs, K.and.r(Is.it(Place(at)), Zero(e), h), he) : {Me.Read(cs, 0, Spot(s, r)) == Some{_} : Mu()};
    Wr.there(bs, 0, i, x, cs, (%ej : {Me.Write(bs, 0, _, x) == Some{cs} : Maybe<&2, Mm.Buffers>}; wr)))}

def sure(t: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +v: U32, h: Yes(Sure(t)), e: {Me.Exp.eval(t, n, vs, bs) == Some{v} : Mu()}) -> {U32.is_ne(v, 0) == True{} : Bool}:
  match t:
    case Sh.Exp.k{+c}:
      %K.some.inj(U32, c, v, e) : {U32.is_ne(_, 0) == True{} : Bool}
      h
    case Sh.Exp.var{_}:
      K.ff({U32.is_ne(v, 0) == True{} : Bool}, h)
    case Sh.Exp.lane{}:
      K.ff({U32.is_ne(v, 0) == True{} : Bool}, h)
    case Sh.Exp.at{_, _}:
      K.ff({U32.is_ne(v, 0) == True{} : Bool}, h)
    case Sh.Exp.op{_, _, _}:
      K.ff({U32.is_ne(v, 0) == True{} : Bool}, h)
    case Sh.Exp.ones{_}:
      K.ff({U32.is_ne(v, 0) == True{} : Bool}, h)
    case Sh.Exp.pick{_, _, _}:
      K.ff({U32.is_ne(v, 0) == True{} : Bool}, h)

def taken(+a: St.Mst(), +b: St.Mst(), +v: U32, +x: Me.St, +e: {U32.is_ne(v, 0) == True{} : Bool}, h: {St.Arm(v, a, b) == Some{x} : St.Mst()}) -> {a == Some{x} : St.Mst()}:
  %e : {Bool.pick(St.Mst(), _, a, b) == Some{x} : St.Mst()}
  h

# what is behind the two parts
def clears.on(+s: U32, +r: U32, +m: Mu(), +us: Vs(), +cs: Mm.Buffers, +x: Me.St, h: Same(s, r, Some{0}, cs), g: Went(s, r, m, Me.St{us, cs}), k: @+w: Same(s, r, Some{0}, cs) -> @+g: St.Vals(Lane(s, r), us) -> Went(s, r, Some{0}, x)) -> Same(s, r, Some{0}, Cd.St.bs(x)):
  match g:
    case Tuple{_, +g}:
      K.p2.fst(Same(s, r, Some{0}, Cd.St.bs(x)), St.Vals(Lane(s, r), Cd.St.vs(x)), k(h)(g))

# LEMMA
def clears(c: Sh.Code, +n: U32, +s: U32, +r: U32, +vs: Vs(), +bs: Mm.Buffers, +x: Me.St, h: {St.Run(c, n, vs, bs) == Some{x} : St.Mst()}, +o: Yes(Clears(c)), +hv: St.Vals(Lane(s, r), vs)) -> Same(s, r, Some{0}, Cd.St.bs(x)):
  match c:
    case Sh.Code.end{}:
      K.ff(Same(s, r, Some{0}, Cd.St.bs(x)), o)
    case Sh.Code.set{+u, +e, +d}:
      X.given(U32, Me.St, Same(s, r, Some{0}, Cd.St.bs(x)), Me.Exp.eval(e, n, vs, bs), v => St.Run(d, n, Me.With(U32, vs, u, 0, v), bs), x, h, +v => _ => q =>
        clears(d, n, s, r, Me.With(U32, vs, u, 0, v), bs, x, q, K.and.r(To.Other(u, Ends()), Clears(d), o), St.vals.forth(Lane(s, r), vs, Me.With(U32, vs, u, 0, v), To.kept.set(Ends(), vs, vs, u, v, K.and.l(To.Other(u, Ends()), Clears(d), o), To.kept.all(Ends(), vs)), hv)))
    case Sh.Code.put{+b, +at, +e, +d}:
      +A = Is.it(Place(at)) && Zero(e)
      +P = Clears(d) || (A && Quiet(d))
      X.given(U32, Me.St, Same(s, r, Some{0}, Cd.St.bs(x)), Me.Exp.eval(at, n, vs, bs), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, bs), v => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, v), cs => St.Run(d, n, vs, cs))), x, h, +j => +ha => q =>
        X.given(U32, Me.St, Same(s, r, Some{0}, Cd.St.bs(x)), Me.Exp.eval(e, n, vs, bs), v => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, v), cs => St.Run(d, n, vs, cs)), x, q, +v => +he => q2 =>
          X.given(Mm.Buffers, Me.St, Same(s, r, Some{0}, Cd.St.bs(x)), Me.Write(bs, b, j, v), cs => St.Run(d, n, vs, cs), x, q2, +cs => +wr => +q3 =>
            Bs.or.case(Clears(d), A && Quiet(d), Same(s, r, Some{0}, Cd.St.bs(x)), K.and.r(U32.is_eq(b, 0), P, o), g => clears(d, n, s, r, vs, cs, x, q3, g, hv), +g =>
              K.p2.fst(Same(s, r, Some{0}, Cd.St.bs(x)), St.Vals(Lane(s, r), Cd.St.vs(x)), quiet(d, n, s, r, Some{0}, vs, cs, x, q3, K.and.r(A, Quiet(d), g),
                put.it(at, e, s, r, n, vs, bs, cs, j, v, hv, ha, he, (%Q.eq.of(b, 0, K.and.l(U32.is_eq(b, 0), P, o)) : {Me.Write(bs, _, j, v) == Some{cs} : Maybe<&2, Mm.Buffers>}; wr), K.and.l(A, Quiet(d), g)), hv))))))
    case Sh.Code.if{+t, +a, +b, +d}:
      +o1 = {K.and.r(Sure(t), (Clears(a) && Quiet(a)) && Quiet(d), o) : Yes((Clears(a) && Quiet(a)) && Quiet(d))}
      +o2 = {K.and.l(Clears(a) && Quiet(a), Quiet(d), o1) : Yes(Clears(a) && Quiet(a))}
      X.given(U32, Me.St, Same(s, r, Some{0}, Cd.St.bs(x)), Me.Exp.eval(t, n, vs, bs), v => Me.St.then(St.Arm(v, St.Run(a, n, vs, bs), St.Run(b, n, vs, bs)), us => cs => St.Run(d, n, us, cs)), x, h, +v => +he => q =>
        Cd.ran(Same(s, r, Some{0}, Cd.St.bs(x)), St.Arm(v, St.Run(a, n, vs, bs), St.Run(b, n, vs, bs)), us => cs => St.Run(d, n, us, cs), x, q, +us => +cs => +p2 => +q2 =>
          +p3 = taken(St.Run(a, n, vs, bs), St.Run(b, n, vs, bs), v, Me.St{us, cs}, sure(t, n, vs, bs, v, K.and.l(Sure(t), (Clears(a) && Quiet(a)) && Quiet(d), o), he), p2)
          clears.on(s, r, Me.Read(bs, 0, Spot(s, r)), us, cs, x, clears(a, n, s, r, vs, bs, Me.St{us, cs}, p3, K.and.l(Clears(a), Quiet(a), o2), hv), quiet(a, n, s, r, Me.Read(bs, 0, Spot(s, r)), vs, bs, Me.St{us, cs}, p3, K.and.r(Clears(a), Quiet(a), o2), Inl{{==}}, hv),
            +w => +g => quiet(d, n, s, r, Some{0}, us, cs, x, q2, K.and.r(Clears(a) && Quiet(a), Quiet(d), o1), w, g))))
    case Sh.Code.switch{_, _, _}:
      K.ff(Same(s, r, Some{0}, Cd.St.bs(x)), o)
    case Sh.Code.case{_, _}:
      K.ff(Same(s, r, Some{0}, Cd.St.bs(x)), o)

def New() -> Sh.Code:
  Fi.Sl(G.Hold(G.K(G.At.epoch()), G.V(G.T()), G.Hold(G.K(G.At.follow()), G.K(0), G.Hold(G.K(G.At.copy()), G.K(0), G.Hold(G.K(G.At.full()), G.K(0), Ma.Let(G.Ent(), G.K(0), G.Seq(G.Forget(), G.Hold(G.K(17), G.K(0), Ma.End()))))))))

# the epoch of the bank, in the slice of the first lane
def Told.exp() -> Sh.Exp:
  Sh.Exp.at{0, Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), Ma.Sub(Ma.Add(G.K(G.At.epochs()), G.V(G.Bank())), G.V(G.Base()))))}

def see.text() -> {Fi.Sl(G.Epoch.see()) == Ma.Let(G.T(), Told.exp(), G.When(Ma.Ne(G.V(G.T()), Mine(47)), New())) : Sh.Code}:
  {==}

def First.at(+s: U32, +r: U32, +b: Bool) -> U32:
  U32.add(s, U32.add(r, U32.sub(U32.add(50, Me.Bit(b)), s)))

# the lane knows the epoch that the bank says
def Knows(+s: U32, +r: U32, +b: Bool, +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, t => Gc.And({Me.Read(bs, 0, U32.add(s, U32.add(r, 47))) == Some{t} : Mu()}, {Me.Read(bs, 0, First.at(s, r, b)) == Some{t} : Mu()}))

def Hears(+two: Nat, +l: Nat, +b: Bool, +bs: Mm.Buffers) -> Data:
  Gc.Alt({l == 0n : Nat}, Knows(Bs(two, l), Rl(two), b, bs))

# behind the code: nothing is owed, or all is as it was and the lane knows the epoch
def Seen(+s: U32, +r: U32, +b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.Alt({Me.Read(cs, 0, Spot(s, r)) == Some{0} : Mu()}, Gc.And({cs == bs : Mm.Buffers}, Knows(s, r, b, bs)))

def told.eval(+s: U32, +r: U32, +b: Bool, +n: U32, +vs: Vs(), +bs: Mm.Buffers, h: St.Vals(Lane(s, r), vs), +hb: {Me.At(U32, vs, G.Bank(), 0) == Some{Me.Bit(b)} : Mu()}) -> {Me.Exp.eval(Told.exp(), n, vs, bs) == Me.Read(bs, 0, First.at(s, r, b)) : Mu()}:
  match h:
    case Tuple{+hs, Tuple{+hr, _}}:
      +at = {Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), Ma.Sub(Ma.Add(G.K(G.At.epochs()), G.V(G.Bank())), G.V(G.Base())))) : Sh.Exp}
      +e1 = Fi.two(Sh.Bin.add{}, G.K(G.At.epochs()), G.V(G.Bank()), n, vs, bs, 50, Me.Bit(b), {==}, hb)
      +e2 = Fi.two(Sh.Bin.sub{}, Ma.Add(G.K(G.At.epochs()), G.V(G.Bank())), G.V(G.Base()), n, vs, bs, U32.add(50, Me.Bit(b)), s, e1, hs)
      +e3 = Fi.two(Sh.Bin.add{}, G.V(G.Rel()), Ma.Sub(Ma.Add(G.K(G.At.epochs()), G.V(G.Bank())), G.V(G.Base())), n, vs, bs, r, U32.sub(U32.add(50, Me.Bit(b)), s), hr, e2)
      +e4 = {Fi.two(Sh.Bin.add{}, G.V(G.Base()), Ma.Add(G.V(G.Rel()), Ma.Sub(Ma.Add(G.K(G.At.epochs()), G.V(G.Bank())), G.V(G.Base()))), n, vs, bs, s, U32.add(r, U32.sub(U32.add(50, Me.Bit(b)), s)), hs, e3) : {Me.Exp.eval(at, n, vs, bs) == Some{First.at(s, r, b)} : Mu()}}
      %Equal.sym(Mu(), Me.Exp.eval(at, n, vs, bs), Some{First.at(s, r, b)}, e4) : {Maybe.bind(&2, U32, U32, _, j => Me.Read(bs, 0, j)) == Me.Read(bs, 0, First.at(s, r, b)) : Mu()}
      {==}

def not.off(a: Bool, h: {Bool.not(a) == False{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.ft({False{} == True{} : Bool}, h)

def ne.same(q: Bool, +x: U32, +y: U32, +v: U32, e: {U32.is_ne(x, y) == q : Bool}, g: {Me.Bit(q) == v : U32}, h: {U32.is_ne(v, 0) == False{} : Bool}) -> {U32.is_ne(x, y) == False{} : Bool}:
  match q:
    case False{}:
      e
    case True{}:
      K.ft({U32.is_ne(x, y) == False{} : Bool}, (%Equal.sym(U32, 1, v, g) : {U32.is_ne(_, 0) == False{} : Bool}; h))

def see.arm(q: Bool, +v: U32, +t: U32, +y: U32, +s: U32, +r: U32, +b: Bool, +n: U32, +us: Vs(), +bs: Mm.Buffers, +x: Me.St, +e: {U32.is_ne(v, 0) == q : Bool}, h: {Bool.pick(St.Mst(), q, St.Run(New(), n, us, bs), Some{Me.St{us, bs}}) == Some{x} : St.Mst()}, +hv: St.Vals(Lane(s, r), us), +ht: {Me.Read(bs, 0, First.at(s, r, b)) == Some{t} : Mu()}, +hy: {Me.Read(bs, 0, U32.add(s, U32.add(r, 47))) == Some{y} : Mu()}, +g: {Me.Bit(U32.is_ne(t, y)) == v : U32}) -> Seen(s, r, b, bs, Cd.St.bs(x)):
  match q:
    case True{}:
      Inl{none.same(s, r, Cd.St.bs(x), clears(New(), n, s, r, us, bs, x, h, {==}, hv))}
    case False{}:
      %K.some.inj(Me.St, Me.St{us, bs}, x, h) : Seen(s, r, b, bs, Cd.St.bs(_))
      Inr{({==}, (t, ((%Equal.sym(U32, t, y, Q.eq.of(t, y, not.off(U32.is_eq(t, y), ne.same(U32.is_ne(t, y), t, y, v, {==}, g, e)))) : {Me.Read(bs, 0, U32.add(s, U32.add(r, 47))) == Some{_} : Mu()}; hy), ht)))}

def set.it(m: Mu(), +a: U32, +t: U32, p: {m == Some{a} : Mu()}, h: Fa.Is(m, t)) -> {a == t : U32}:
  match m p:
    case None{} p:
      K.none.some(U32, {a == t : U32}, a, p)
    case Some{+c} p:
      Equal.trans(U32, a, c, t, Equal.sym(U32, c, a, K.some.inj(U32, c, a, p)), h)

def then.same(m: St.Mst(), +x: Me.St, h: {Me.St.then(m, ws => cs => Some{Me.St{ws, cs}}) == Some{x} : St.Mst()}) -> {m == Some{x} : St.Mst()}:
  match m:
    case None{}:
      h
    case Some{Me.St{+ws, +cs}}:
      h

def see.ran(+s: U32, +r: U32, +b: Bool, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: Me.St, h: {St.Run(Fi.Sl(G.Epoch.see()), n, vs, bs) == Some{x} : St.Mst()}, +hv: St.Vals(Lane(s, r), vs), +hb: {Me.At(U32, vs, G.Bank(), 0) == Some{Me.Bit(b)} : Mu()}) -> Seen(s, r, b, bs, Cd.St.bs(x)):
  +rest = {G.When(Ma.Ne(G.V(G.T()), Mine(47)), New()) : Sh.Code}
  X.given(U32, Me.St, Seen(s, r, b, bs, Cd.St.bs(x)), Me.Exp.eval(Told.exp(), n, vs, bs), t => St.Run(rest, n, Me.With(U32, vs, G.T(), 0, t), bs), x, h, +t => +ht => q =>
    +us = Me.With(U32, vs, G.T(), 0, t)
    +hu = {St.vals.forth(Lane(s, r), vs, us, To.kept.set(Ends(), vs, vs, G.T(), t, {==}, To.kept.all(Ends(), vs)), hv) : St.Vals(Lane(s, r), us)}
    X.given(U32, Me.St, Seen(s, r, b, bs, Cd.St.bs(x)), Me.Exp.eval(Ma.Ne(G.V(G.T()), Mine(47)), n, us, bs), v => Me.St.then(St.Arm(v, St.Run(New(), n, us, bs), Some{Me.St{us, bs}}), ws => cs => Some{Me.St{ws, cs}}), x, q, +v => +hh => q2 =>
      inv(Seen(s, r, b, bs, Cd.St.bs(x)), Sh.Bin.ne{}, G.V(G.T()), Mine(47), n, us, bs, v, hh, +a => +y => +pa => +py => +g =>
        see.arm(U32.is_ne(v, 0), v, t, y, s, r, b, n, us, bs, x, {==}, then.same(St.Arm(v, St.Run(New(), n, us, bs), Some{Me.St{us, bs}}), x, q2), hu,
          Equal.trans(Mu(), Me.Read(bs, 0, First.at(s, r, b)), Me.Exp.eval(Told.exp(), n, vs, bs), Some{t}, Equal.sym(Mu(), Me.Exp.eval(Told.exp(), n, vs, bs), Me.Read(bs, 0, First.at(s, r, b)), told.eval(s, r, b, n, vs, bs, hv, hb)), ht),
          Equal.trans(Mu(), Me.Read(bs, 0, U32.add(s, U32.add(r, 47))), Me.Exp.eval(Mine(47), n, us, bs), Some{y}, Equal.sym(Mu(), Me.Exp.eval(Mine(47), n, us, bs), Me.Read(bs, 0, U32.add(s, U32.add(r, 47))), mine(47, s, r, n, us, bs, hu)), py),
          (%set.it(Me.At(U32, us, G.T(), 0), a, t, pa, Fa.with.same(vs, G.T(), 0, t)) : {Me.Bit(U32.is_ne(_, y)) == v : U32}; K.some.inj(U32, Me.Bit(U32.is_ne(a, y)), v, g))))))

def seen.says(+two: Nat, +l: Nat, +b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +zs: Zo.Zones(), h: Seen(Bs(two, l), Rl(two), b, bs, cs), s: @+k: Hears(two, l, b, bs) -> Says(two, l, b, bs, zs)) -> Says(two, l, b, cs, zs):
  match h:
    case Inl{+e}:
      +w => +j => +p => +g => +z => +o => _ => K.ff(Yes(Zo.Zones.have(zs, T.Touch{True{}, 1, j})), (%Equal.sym(U32, 0, w, K.some.inj(U32, 0, w, Equal.trans(Mu(), Some{0}, Me.Read(cs, 0, Spot(Bs(two, l), Rl(two))), Some{w}, Equal.sym(Mu(), Me.Read(cs, 0, Spot(Bs(two, l), Rl(two))), Some{0}, e), p))) : {U32.is_ne(_, 0) == True{} : Bool}; z))
    case Inr{Tuple{+e, +k}}:
      %Equal.sym(Mm.Buffers, cs, bs, e) : Says(two, l, b, _, zs)
      s(Inr{k})

def went.says(+two: Nat, +l: Nat, +pb: U32, +b: Bool, +n: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +zs: Zo.Zones(), h: Fi.Went(two, l, pb, b, n, bs, cs), s: @+k: Hears(two, l, b, bs) -> Says(two, l, b, bs, zs)) -> Says(two, l, b, cs, zs):
  match h:
    case Inl{Tuple{+z, +e}}:
      %Equal.sym(Mm.Buffers, cs, bs, e) : Says(two, l, b, _, zs)
      s(Inl{z})
    case Inr{Tuple{+ws, Tuple{+us, Tuple{+hv, +r}}}}:
      +v = lane.vals(two, l, pb, b, ws, hv)
      seen.says(two, l, b, bs, cs, zs, see.ran(Bs(two, l), Rl(two), b, n, ws, bs, Me.St{us, cs}, r, K.p2.snd({Me.At(U32, ws, G.Bank(), 0) == Some{Me.Bit(b)} : Mu()}, St.Vals(Lane(Bs(two, l), Rl(two)), ws), v), K.p2.fst({Me.At(U32, ws, G.Bank(), 0) == Some{Me.Bit(b)} : Mu()}, St.Vals(Lane(Bs(two, l), Rl(two)), ws), v)), s)

# the run shows that the word is there
def there.put(+n: U32, +us: Vs(), +cs: Mm.Buffers, +j: U32, +x: Me.St, +e: {Me.Exp.eval(Ma.Shr(Mine(104), 2), n, us, cs) == Some{j} : Mu()}, h: {St.Run(Ma.Put(1, Ma.Shr(Mine(104), 2), Mine(105), Clear()), n, us, cs) == Some{x} : St.Mst()}) -> Wr.In(cs, 1, j):
  +at = {Ma.Shr(Mine(104), 2) : Sh.Exp}
  X.given(U32, Me.St, Wr.In(cs, 1, j), Me.Exp.eval(at, n, us, cs), +i => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(Mine(105), n, us, cs), y => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(cs, 1, i, y), ds => St.Run(Clear(), n, us, ds))), x, h, +i => +hi => q =>
    X.given(U32, Me.St, Wr.In(cs, 1, j), Me.Exp.eval(Mine(105), n, us, cs), y => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(cs, 1, i, y), ds => St.Run(Clear(), n, us, ds)), x, q, +y => _ => q2 =>
      X.given(Mm.Buffers, Me.St, Wr.In(cs, 1, j), Me.Write(cs, 1, i, y), ds => St.Run(Clear(), n, us, ds), x, q2, +ds => +hw => _ =>
        (%K.some.inj(U32, i, j, Equal.trans(Mu(), Some{i}, Me.Exp.eval(at, n, us, cs), Some{j}, Equal.sym(Mu(), Me.Exp.eval(at, n, us, cs), Some{i}, hi), e)) : Wr.In(cs, 1, _); Wx.in.write(cs, 1, i, y, ds, hw)))))

def there(+n: U32, +us: Vs(), +cs: Mm.Buffers, +v: U32, +j: U32, +p: {Me.Exp.eval(Test(), n, us, cs) == Some{v} : Mu()}, +hv: Yes(U32.is_ne(v, 0)), +e: {Me.Exp.eval(Ma.Shr(Mine(104), 2), n, us, cs) == Some{j} : Mu()}, r: Hp.Ex(Me.St, m => {St.Run(Fi.Sl(G.Echo()), n, us, cs) == Some{m} : St.Mst()})) -> Wr.In(cs, 1, j):
  match r:
    case Tuple{+x, +h}:
      +c = {Ma.Put(1, Ma.Shr(Mine(104), 2), Mine(105), Clear()) : Sh.Code}
      X.given(U32, Me.St, Wr.In(cs, 1, j), Me.Exp.eval(Test(), n, us, cs), v => Me.St.then(St.Arm(v, St.Run(c, n, us, cs), Some{Me.St{us, cs}}), ws => ds => Some{Me.St{ws, ds}}), x, h, +t => +ht => q =>
        there.put(n, us, cs, j, x, e, taken(St.Run(c, n, us, cs), Some{Me.St{us, cs}}, t, x, (%K.some.inj(U32, v, t, Equal.trans(Mu(), Some{v}, Me.Exp.eval(Test(), n, us, cs), Some{t}, Equal.sym(Mu(), Me.Exp.eval(Test(), n, us, cs), Some{v}, p), ht)) : Yes(U32.is_ne(_, 0)); hv), then.same(St.Arm(t, St.Run(c, n, us, cs), Some{Me.St{us, cs}}), x, q))))

def say.at(+two: Nat, +l: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +n: U32, +us: Vs(), +cs: Mm.Buffers, +a: St.Here(two, l, b, w, code, arr, xs), +g: Pl.Lane(l, two, us), h: K.P2({Me.At(U32, us, G.Bank(), 0) == Some{Me.Bit(b)} : Mu()}, St.Vals(Lane(Bs(two, l), Rl(two)), us)), +rn: Hp.Ex(Me.St, m => {St.Run(Fi.Sl(G.Echo()), n, us, cs) == Some{m} : St.Mst()}), s: Says(two, l, b, cs, Bz.Zs(two, l, b, w, code, arr, xs))) ->
  Zo.Inside(St.Of(Fi.Sl(G.Echo()), n, us, cs), Bz.Zs(two, l, b, w, code, arr, xs)):
  match h:
    case Tuple{+bk, +hl}:
      +zs = Bz.Zs(two, l, b, w, code, arr, xs)
      +t = {Test() : Sh.Exp}
      +c = {Ma.Put(1, Ma.Shr(Mine(104), 2), Mine(105), Clear()) : Sh.Code}
      +m = Me.Exp.eval(t, n, us, cs)
      Wi.both(T.Exp.touches(t, n, us, cs), T.Next(m, +v => T.Both(Bool.pick(T.Touches(), U32.is_ne(v, 0), St.Of(c, n, us, cs), Nil{}), T.After(Bool.pick(St.Mst(), U32.is_ne(v, 0), St.Run(c, n, us, cs), Some{Me.St{us, cs}}), ws => ds => Nil{}))), zs,
        St.flowed.exp(t, Nil{}, two, l, b, w, code, arr, xs, n, us, cs, a, g, Unit{}, o.one(two, l, b, w, opens(l, two, b, w))),
        St.next(m, +v => T.Both(Bool.pick(T.Touches(), U32.is_ne(v, 0), St.Of(c, n, us, cs), Nil{}), T.After(Bool.pick(St.Mst(), U32.is_ne(v, 0), St.Run(c, n, us, cs), Some{Me.St{us, cs}}), ws => ds => Nil{})), zs, +v => +p =>
          when.no(U32.is_ne(v, 0), St.Of(c, n, us, cs), St.Run(c, n, us, cs), Some{Me.St{us, cs}}, zs, +hv =>
            written(two, l, b, w, code, arr, xs, n, us, cs, a, g, opens(l, two, b, w), +j => +e => use(two, l, b, cs, j, zs, told(two, l, b, n, us, cs, v, j, hl, bk, p, hv, e), there(n, us, cs, v, j, p, hv, e, rn), s)))))

# LEMMA
def echo.in(+two: Nat, +l: Nat, +pb: U32, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places(), +n: U32, +bs: Mm.Buffers, +a: St.Here(two, l, b, w, code, arr, xs), s: @+k: Hears(two, l, b, bs) -> Says(two, l, b, bs, Bz.Zs(two, l, b, w, code, arr, xs))) -> Fi.Echoes(two, l, pb, b, n, bs, Bz.Zs(two, l, b, w, code, arr, xs)):
  +us => +cs => +hv => g => +rn => say.at(two, l, b, w, code, arr, xs, n, us, cs, a, Fi.lane.of(two, l, pb, b, us, hv), lane.vals(two, l, pb, b, us, hv), rn, went.says(two, l, pb, b, n, bs, cs, Bz.Zs(two, l, b, w, code, arr, xs), g, s))
