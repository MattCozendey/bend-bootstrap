# Where a walk of several passes begins
# =====================================
#
# At the stages 10 and 11 the place CH is 0, or it is in the frames: a turn that begins such a walk sets it to 0, and a pass that does not end the walk found more frames. What a code leaves is told by which of four kinds its states may be (Kinds):
# whether the stage is known to be another one, and whether the place is known to be 0.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/meaning.bend as Me
import ../group.bend as G
import ../impl.bend as Ma
import ./slice.bend as Sc

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

# The stages
# ----------

def Ok(+st: U32) -> Bool:
  Bool.not(Bool.or(U32.is_eq(st, 10), U32.is_eq(st, 11)))

# ff: nothing is known, ft: the place is 0, tf: the stage is another one, tt: both
type Kinds is Data:
  Kinds{ff: Bool, ft: Bool, tf: Bool, tt: Bool}

def In.at(s: Kinds, +st: U32, +ch: U32) -> Data:
  match s:
    case Kinds{+ff, +ft, +tf, +tt}:
      Either<&2, &2, Yes(ff), Either<&2, &2, K.P2(Yes(ft), {ch == 0 : U32}), Either<&2, &2, K.P2(Yes(tf), Yes(Ok(st))), K.P2(Yes(tt), K.P2(Yes(Ok(st)), {ch == 0 : U32}))>>>

def In(+s: Kinds, +vs: Us()) -> Data:
  Sigma<&2, &2, U32, st => Sigma<&2, &2, U32, ch => K.P2({Me.At(U32, vs, G.Stage(), 0) == Some{st} : Mu()}, K.P2({Me.At(U32, vs, G.CH(), 0) == Some{ch} : Mu()}, In.at(s, st, ch)))>>

# What a code makes of them
# -------------------------

def Const(e: Sh.Exp) -> Mu():
  match e:
    case Sh.Exp.k{d}:
      Some{d}
    case _:
      None{}

def Stage.as(+b: Bool, +ff: Bool, +ft: Bool, +tf: Bool, +tt: Bool) -> Kinds:
  Bool.pick(Kinds, b, Kinds{False{}, False{}, Bool.or(ff, tf), Bool.or(ft, tt)}, Kinds{Bool.or(ff, tf), Bool.or(ft, tt), False{}, False{}})

def Place.as(+b: Bool, +ff: Bool, +ft: Bool, +tf: Bool, +tt: Bool) -> Kinds:
  Bool.pick(Kinds, b, Kinds{False{}, Bool.or(ff, ft), False{}, Bool.or(tf, tt)}, Kinds{Bool.or(ff, ft), False{}, Bool.or(tf, tt), False{}})

def Is.ok(m: Mu()) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{d}:
      Ok(d)

def Is.zero(m: Mu()) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{d}:
      U32.is_eq(d, 0)

def Put.as(+w: U32, +m: Mu(), s: Kinds) -> Kinds:
  match s:
    case Kinds{+ff, +ft, +tf, +tt}:
      Bool.pick(Kinds, U32.is_eq(w, G.Stage()), Stage.as(Is.ok(m), ff, ft, tf, tt), Bool.pick(Kinds, U32.is_eq(w, G.CH()), Place.as(Is.zero(m), ff, ft, tf, tt), Kinds{ff, ft, tf, tt}))

def Any.of(s: Kinds, t: Kinds) -> Kinds:
  match s t:
    case Kinds{a, b, c, d} Kinds{e, f, g, h}:
      Kinds{Bool.or(a, e), Bool.or(b, f), Bool.or(c, g), Bool.or(d, h)}

def After(c: Sh.Code, +s: Kinds) -> Kinds:
  match c:
    case Sh.Code.end{}:
      s
    case Sh.Code.set{+w, +e, +d}:
      After(d, Put.as(w, Const(e), s))
    case Sh.Code.put{_, _, _, +d}:
      After(d, s)
    case Sh.Code.if{_, +a, +b, +d}:
      After(d, Any.of(After(a, s), After(b, s)))
    case Sh.Code.switch{_, +cs, +d}:
      After(d, After(cs, s))
    case Sh.Code.case{+a, +rest}:
      Any.of(After(a, s), After(rest, s))

# It is right
# -----------

def or.l(a: Bool, +b: Bool, h: Yes(a)) -> Yes(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(Yes(Bool.or(False{}, b)), h)

def or.r(a: Bool, +b: Bool, h: Yes(b)) -> Yes(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def in.l(s: Kinds, t: Kinds, +st: U32, +ch: U32, h: In.at(s, st, ch)) -> In.at(Any.of(s, t), st, ch):
  match s t h:
    case Kinds{+a, +b, +c, +d} Kinds{+e, +f, +g, +h} Inl{x}:
      Inl{or.l(a, e, x)}
    case Kinds{+a, +b, +c, +d} Kinds{+e, +f, +g, +h} Inr{Inl{Tuple{x, y}}}:
      Inr{Inl{(or.l(b, f, x), y)}}
    case Kinds{+a, +b, +c, +d} Kinds{+e, +f, +g, +h} Inr{Inr{Inl{Tuple{x, y}}}}:
      Inr{Inr{Inl{(or.l(c, g, x), y)}}}
    case Kinds{+a, +b, +c, +d} Kinds{+e, +f, +g, +h} Inr{Inr{Inr{Tuple{x, y}}}}:
      Inr{Inr{Inr{(or.l(d, h, x), y)}}}

def in.r(s: Kinds, t: Kinds, +st: U32, +ch: U32, h: In.at(t, st, ch)) -> In.at(Any.of(s, t), st, ch):
  match s t h:
    case Kinds{+a, +b, +c, +d} Kinds{+e, +f, +g, +h} Inl{x}:
      Inl{or.r(a, e, x)}
    case Kinds{+a, +b, +c, +d} Kinds{+e, +f, +g, +h} Inr{Inl{Tuple{x, y}}}:
      Inr{Inl{(or.r(b, f, x), y)}}
    case Kinds{+a, +b, +c, +d} Kinds{+e, +f, +g, +h} Inr{Inr{Inl{Tuple{x, y}}}}:
      Inr{Inr{Inl{(or.r(c, g, x), y)}}}
    case Kinds{+a, +b, +c, +d} Kinds{+e, +f, +g, +h} Inr{Inr{Inr{Tuple{x, y}}}}:
      Inr{Inr{Inr{(or.r(d, h, x), y)}}}

def left(+s: Kinds, +t: Kinds, +vs: Us(), h: In(s, vs)) -> In(Any.of(s, t), vs):
  match h:
    case Tuple{+st, Tuple{+ch, Tuple{+a, Tuple{+b, +c}}}}:
      (st, (ch, (a, (b, in.l(s, t, st, ch, c)))))

def right(+s: Kinds, +t: Kinds, +vs: Us(), h: In(t, vs)) -> In(Any.of(s, t), vs):
  match h:
    case Tuple{+st, Tuple{+ch, Tuple{+a, Tuple{+b, +c}}}}:
      (st, (ch, (a, (b, in.r(s, t, st, ch, c)))))

# the stage is set to x
def stage(b: Bool, +ff: Bool, +ft: Bool, +tf: Bool, +tt: Bool, +st: U32, +ch: U32, +x: U32, k: Yes(b) -> Yes(Ok(x)), h: In.at(Kinds{ff, ft, tf, tt}, st, ch)) -> In.at(Stage.as(b, ff, ft, tf, tt), x, ch):
  match b h:
    case True{} Inl{+a}:
      Inr{Inr{Inl{(or.l(ff, tf, a), k({==}))}}}
    case True{} Inr{Inl{Tuple{+a, +e}}}:
      Inr{Inr{Inr{(or.l(ft, tt, a), (k({==}), e))}}}
    case True{} Inr{Inr{Inl{Tuple{+a, _}}}}:
      Inr{Inr{Inl{(or.r(ff, tf, a), k({==}))}}}
    case True{} Inr{Inr{Inr{Tuple{+a, Tuple{_, +e}}}}}:
      Inr{Inr{Inr{(or.r(ft, tt, a), (k({==}), e))}}}
    case False{} Inl{+a}:
      Inl{or.l(ff, tf, a)}
    case False{} Inr{Inl{Tuple{+a, +e}}}:
      Inr{Inl{(or.l(ft, tt, a), e)}}
    case False{} Inr{Inr{Inl{Tuple{+a, _}}}}:
      Inl{or.r(ff, tf, a)}
    case False{} Inr{Inr{Inr{Tuple{+a, Tuple{_, +e}}}}}:
      Inr{Inl{(or.r(ft, tt, a), e)}}

# the place is set to x
def place(b: Bool, +ff: Bool, +ft: Bool, +tf: Bool, +tt: Bool, +st: U32, +ch: U32, +x: U32, k: Yes(b) -> {x == 0 : U32}, h: In.at(Kinds{ff, ft, tf, tt}, st, ch)) -> In.at(Place.as(b, ff, ft, tf, tt), st, x):
  match b h:
    case True{} Inl{+a}:
      Inr{Inl{(or.l(ff, ft, a), k({==}))}}
    case True{} Inr{Inl{Tuple{+a, _}}}:
      Inr{Inl{(or.r(ff, ft, a), k({==}))}}
    case True{} Inr{Inr{Inl{Tuple{+a, +o}}}}:
      Inr{Inr{Inr{(or.l(tf, tt, a), (o, k({==})))}}}
    case True{} Inr{Inr{Inr{Tuple{+a, Tuple{+o, _}}}}}:
      Inr{Inr{Inr{(or.r(tf, tt, a), (o, k({==})))}}}
    case False{} Inl{+a}:
      Inl{or.l(ff, ft, a)}
    case False{} Inr{Inl{Tuple{+a, _}}}:
      Inl{or.r(ff, ft, a)}
    case False{} Inr{Inr{Inl{Tuple{+a, +o}}}}:
      Inr{Inr{Inl{(or.l(tf, tt, a), o)}}}
    case False{} Inr{Inr{Inr{Tuple{+a, Tuple{+o, _}}}}}:
      Inr{Inr{Inl{(or.r(tf, tt, a), o)}}}

def const(e: Sh.Exp, +x: U32, +vs: Us(), +v: Mm.Buffers, h: {Me.Exp.eval(e, 0, vs, v) == Some{x} : Mu()}) -> Either<&2, &2, {Const(e) == None{} : Mu()}, {Const(e) == Some{x} : Mu()}>:
  match e:
    case Sh.Exp.k{_}:
      Inr{h}
    case Sh.Exp.var{_}:
      Inl{{==}}
    case Sh.Exp.at{_, _}:
      Inl{{==}}
    case Sh.Exp.op{_, _, _}:
      Inl{{==}}
    case Sh.Exp.ones{_}:
      Inl{{==}}
    case Sh.Exp.pick{_, _, _}:
      Inl{{==}}
    case Sh.Exp.lane{}:
      Inl{{==}}

def ok.of(m: Mu(), +x: U32, e: Either<&2, &2, {m == None{} : Mu()}, {m == Some{x} : Mu()}>, +h: Yes(Is.ok(m))) -> Yes(Ok(x)):
  match e:
    case Inl{+q}:
      K.ff(Yes(Ok(x)), (%q : Yes(Is.ok(_)); h))
    case Inr{+q}:
      (%q : Yes(Is.ok(_)); h)

def zero.of(m: Mu(), +x: U32, e: Either<&2, &2, {m == None{} : Mu()}, {m == Some{x} : Mu()}>, +h: Yes(Is.zero(m))) -> {x == 0 : U32}:
  match e:
    case Inl{+q}:
      K.ff({x == 0 : U32}, (%q : Yes(Is.zero(_)); h))
    case Inr{+q}:
      Q.eq.of(x, 0, (%q : Yes(Is.zero(_)); h))

def with.same.if(b: Bool, +rest: Us(), +i: U32, +n: U32, +x: U32, +y: U32, +z: U32, +e: {U32.is_eq(n, i) == b : Bool}, h: {Bool.pick(Mu(), b, Some{z}, Me.At(U32, rest, i, U32.inc(n))) == Some{y} : Mu()}, go: {Me.At(U32, rest, i, U32.inc(n)) == Some{y} : Mu()} -> {Me.At(U32, Me.With(U32, rest, i, U32.inc(n), x), i, U32.inc(n)) == Some{x} : Mu()}) ->
  {Me.At(U32, Bool.pick(Us(), b, Con{x, rest}, Con{z, Me.With(U32, rest, i, U32.inc(n), x)}), i, n) == Some{x} : Mu()}:
  match b:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(n, i), True{}, e) : {Bool.pick(Mu(), _, Some{x}, Me.At(U32, rest, i, U32.inc(n))) == Some{x} : Mu()}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_eq(n, i), False{}, e) : {Bool.pick(Mu(), _, Some{z}, Me.At(U32, Me.With(U32, rest, i, U32.inc(n), x), i, U32.inc(n))) == Some{x} : Mu()}
      go(h)

def with.same(vs: Us(), +i: U32, +n: U32, +x: U32, +y: U32, h: {Me.At(U32, vs, i, n) == Some{y} : Mu()}) -> {Me.At(U32, Me.With(U32, vs, i, n, x), i, n) == Some{x} : Mu()}:
  match vs:
    case Nil{}:
      K.none.some(U32, {Me.At(U32, Me.With(U32, Nil{}, i, n, x), i, n) == Some{x} : Mu()}, y, h)
    case Con{+z, +rest}:
      with.same.if(U32.is_eq(n, i), rest, i, n, x, y, z, {==}, h, g => with.same(rest, i, U32.inc(n), x, y, g))

# the variable w is set to x
def set.if(a: Bool, c: Bool, +w: U32, +ff: Bool, +ft: Bool, +tf: Bool, +tt: Bool, +m: Mu(), +x: U32, +vs: Us(), +ea: {U32.is_eq(w, G.Stage()) == a : Bool}, +ec: {U32.is_eq(w, G.CH()) == c : Bool}, +e: Either<&2, &2, {m == None{} : Mu()}, {m == Some{x} : Mu()}>, h: In(Kinds{ff, ft, tf, tt}, vs)) ->
  In(Bool.pick(Kinds, a, Stage.as(Is.ok(m), ff, ft, tf, tt), Bool.pick(Kinds, c, Place.as(Is.zero(m), ff, ft, tf, tt), Kinds{ff, ft, tf, tt})), Me.With(U32, vs, w, 0, x)):
  match a c h:
    case True{} _ Tuple{+st, Tuple{+ch, Tuple{+hs, Tuple{+hc, +i}}}}:
      +ew = {Q.eq.of(w, G.Stage(), ea) : {w == G.Stage() : U32}}
      (x, (ch, ((%Equal.sym(U32, w, G.Stage(), ew) : {Me.At(U32, Me.With(U32, vs, _, 0, x), G.Stage(), 0) == Some{x} : Mu()}; with.same(vs, G.Stage(), 0, x, st, hs)),
        ((%Equal.sym(U32, w, G.Stage(), ew) : {Me.At(U32, Me.With(U32, vs, _, 0, x), G.CH(), 0) == Some{ch} : Mu()}; Equal.trans(Mu(), Me.At(U32, Me.With(U32, vs, G.Stage(), 0, x), G.CH(), 0), Me.At(U32, vs, G.CH(), 0), Some{ch}, Sc.with.other(vs, G.Stage(), 0, x, G.CH(), {==}), hc)),
          stage(Is.ok(m), ff, ft, tf, tt, st, ch, x, q => ok.of(m, x, e, q), i)))))
    case False{} True{} Tuple{+st, Tuple{+ch, Tuple{+hs, Tuple{+hc, +i}}}}:
      +ew = {Q.eq.of(w, G.CH(), ec) : {w == G.CH() : U32}}
      (st, (x, ((%Equal.sym(U32, w, G.CH(), ew) : {Me.At(U32, Me.With(U32, vs, _, 0, x), G.Stage(), 0) == Some{st} : Mu()}; Equal.trans(Mu(), Me.At(U32, Me.With(U32, vs, G.CH(), 0, x), G.Stage(), 0), Me.At(U32, vs, G.Stage(), 0), Some{st}, Sc.with.other(vs, G.CH(), 0, x, G.Stage(), {==}), hs)),
        ((%Equal.sym(U32, w, G.CH(), ew) : {Me.At(U32, Me.With(U32, vs, _, 0, x), G.CH(), 0) == Some{x} : Mu()}; with.same(vs, G.CH(), 0, x, ch, hc)),
          place(Is.zero(m), ff, ft, tf, tt, st, ch, x, q => zero.of(m, x, e, q), i)))))
    case False{} False{} Tuple{+st, Tuple{+ch, Tuple{+hs, Tuple{+hc, +i}}}}:
      (st, (ch, (Equal.trans(Mu(), Me.At(U32, Me.With(U32, vs, w, 0, x), G.Stage(), 0), Me.At(U32, vs, G.Stage(), 0), Some{st}, Sc.with.other(vs, w, 0, x, G.Stage(), ea), hs),
        (Equal.trans(Mu(), Me.At(U32, Me.With(U32, vs, w, 0, x), G.CH(), 0), Me.At(U32, vs, G.CH(), 0), Some{ch}, Sc.with.other(vs, w, 0, x, G.CH(), ec), hc), i))))

def set(s: Kinds, +w: U32, +m: Mu(), +x: U32, +vs: Us(), +e: Either<&2, &2, {m == None{} : Mu()}, {m == Some{x} : Mu()}>, h: In(s, vs)) -> In(Put.as(w, m, s), Me.With(U32, vs, w, 0, x)):
  match s:
    case Kinds{+ff, +ft, +tf, +tt}:
      set.if(U32.is_eq(w, G.Stage()), U32.is_eq(w, G.CH()), w, ff, ft, tf, tt, m, x, vs, {==}, {==}, e, h)

def St.vs(s: Me.St) -> Us():
  match s:
    case Me.St{vs, _}:
      vs

def fork(b: Bool, +A: End(), +B: End(), +x: Me.St, +s: Kinds, +t: Kinds, run: {Bool.pick(End(), b, A, B) == Some{x} : End()}, f: {A == Some{x} : End()} -> In(s, St.vs(x)), g: {B == Some{x} : End()} -> In(t, St.vs(x))) -> In(Any.of(s, t), St.vs(x)):
  match b:
    case True{}:
      left(s, t, St.vs(x), f(run))
    case False{}:
      right(s, t, St.vs(x), g(run))

# LAW
def after(c: Sh.Code, +s: Kinds, +k: U32, +i: U32, +vs: Us(), +v: Mm.Buffers, +x: Me.St, +run: {Me.Code.run(c, 0, k, i, vs, v) == Some{x} : End()}, +h: In(s, vs)) -> In(After(c, s), St.vs(x)):
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Me.St, Me.St{vs, v}, x, run) : In(s, St.vs(_))
      h
    case Sh.Code.set{+w, +e, +d}:
      X.given(U32, Me.St, In(After(d, Put.as(w, Const(e), s)), St.vs(x)), Me.Exp.eval(e, 0, vs, v), y => Me.Code.run(d, 0, k, i, Me.With(U32, vs, w, 0, y), v), x, run, +y => +p => +r =>
        after(d, Put.as(w, Const(e), s), k, i, Me.With(U32, vs, w, 0, y), v, x, r, set(s, w, Const(e), y, vs, const(e, y, vs, v, p), h)))
    case Sh.Code.put{+b, +a, +e, +d}:
      X.given(U32, Me.St, In(After(d, s), St.vs(x)), Me.Exp.eval(a, 0, vs, v), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, v), y => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, y), cs => Me.Code.run(d, 0, k, i, vs, cs))), x, run, +j => +p => +r =>
        X.given(U32, Me.St, In(After(d, s), St.vs(x)), Me.Exp.eval(e, 0, vs, v), y => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, y), cs => Me.Code.run(d, 0, k, i, vs, cs)), x, r, +y => +p2 => +r2 =>
          X.given(Mm.Buffers, Me.St, In(After(d, s), St.vs(x)), Me.Write(v, b, j, y), cs => Me.Code.run(d, 0, k, i, vs, cs), x, r2, +cs => +p3 => +r3 => after(d, s, k, i, vs, cs, x, r3, h))))
    case Sh.Code.if{+t, +a, +b, +d}:
      X.given(U32, Me.St, In(After(d, Any.of(After(a, s), After(b, s))), St.vs(x)), Me.Exp.eval(t, 0, vs, v), +z => Me.St.then(Bool.pick(End(), U32.is_ne(z, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v)), ws => ds => Me.Code.run(d, 0, k, i, ws, ds)), x, run, +z => +p => +r =>
        C.ran(In(After(d, Any.of(After(a, s), After(b, s))), St.vs(x)), Bool.pick(End(), U32.is_ne(z, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v)), ws => ds => Me.Code.run(d, 0, k, i, ws, ds), x, r, +ws => +u => +h1 => +r2 =>
          after(d, Any.of(After(a, s), After(b, s)), k, i, ws, u, x, r2, fork(U32.is_ne(z, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v), Me.St{ws, u}, After(a, s), After(b, s), h1, +q => after(a, s, k, i, vs, v, Me.St{ws, u}, q, h), +q => after(b, s, k, i, vs, v, Me.St{ws, u}, q, h)))))
    case Sh.Code.switch{+e, +cs, +d}:
      X.given(U32, Me.St, In(After(d, After(cs, s)), St.vs(x)), Me.Exp.eval(e, 0, vs, v), +z => Me.St.then(Me.Code.run(cs, 0, z, 0, vs, v), ws => ds => Me.Code.run(d, 0, k, i, ws, ds)), x, run, +z => +p => +r =>
        C.ran(In(After(d, After(cs, s)), St.vs(x)), Me.Code.run(cs, 0, z, 0, vs, v), ws => ds => Me.Code.run(d, 0, k, i, ws, ds), x, r, +ws => +u => +h1 => +r2 =>
          after(d, After(cs, s), k, i, ws, u, x, r2, after(cs, s, z, 0, vs, v, Me.St{ws, u}, h1, h))))
    case Sh.Code.case{+a, +rest}:
      fork(U32.is_eq(i, k), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(rest, 0, k, U32.inc(i), vs, v), x, After(a, s), After(rest, s), run, +q => after(a, s, k, i, vs, v, x, q, h), +q => after(rest, s, k, U32.inc(i), vs, v, x, q, h))

# The passes
# ----------

# the stage is another one
def Away() -> Kinds:
  Kinds{False{}, False{}, True{}, False{}}

# the place is in the frames, of which there are n words, or it is the first one
def Begun(+n: U32, +vs: Us()) -> Data:
  Sigma<&2, &2, U32, st => Sigma<&2, &2, U32, ch => K.P2({Me.At(U32, vs, G.Stage(), 0) == Some{st} : Mu()}, K.P2({Me.At(U32, vs, G.CH(), 0) == Some{ch} : Mu()}, Either<&2, &2, Yes(Ok(st)), Either<&2, &2, {ch == 0 : U32}, Yes(U32.is_lt(ch, n))>>))>>

def Good(s: Kinds) -> Bool:
  match s:
    case Kinds{ff, _, _, _}:
      Bool.not(ff)

def good(s: Kinds, +n: U32, +vs: Us(), +g: Yes(Good(s)), h: In(s, vs)) -> Begun(n, vs):
  match s h:
    case Kinds{+ff, _, _, _} Tuple{+st, Tuple{+ch, Tuple{+hs, Tuple{+hc, Inl{+a}}}}}:
      K.ff(Begun(n, vs), (%a : Yes(Bool.not(_)); g))
    case Kinds{_, _, _, _} Tuple{+st, Tuple{+ch, Tuple{+hs, Tuple{+hc, Inr{Inl{Tuple{_, +e}}}}}}}:
      (st, (ch, (hs, (hc, Inr{Inl{e}}))))
    case Kinds{_, _, _, _} Tuple{+st, Tuple{+ch, Tuple{+hs, Tuple{+hc, Inr{Inr{Inl{Tuple{_, +o}}}}}}}}:
      (st, (ch, (hs, (hc, Inl{o}))))
    case Kinds{_, _, _, _} Tuple{+st, Tuple{+ch, Tuple{+hs, Tuple{+hc, Inr{Inr{Inr{Tuple{_, Tuple{+o, _}}}}}}}}}:
      (st, (ch, (hs, (hc, Inl{o}))))

def turn.good() -> Yes(Good(After(G.Group.turn(), Away()))):
  {==}

def learn.good() -> Yes(Good(After(G.Learn.pass(), Away()))):
  {==}
