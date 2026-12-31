# From what is known before a code to what one wants to know after it
# ===================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ./run.bend as R
import ./known.bend as Kn
import ./known_facts.bend as Kf
import ./known_law.bend as Kl

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def All.in(xs: Us(), +ys: Us()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, rest}:
      Bool.and(Kn.Among(ys, x), All.in(rest, ys))

# whether g says no more than f
def Fact.has(f: Kn.Fact, g: Kn.Fact) -> Bool:
  match f g:
    case _ Kn.Fact.none{}:
      True{}
    case Kn.Fact.one{+ks, +xs} Kn.Fact.one{+js, +ys}:
      Bool.and(Kn.Equals(ks, js), All.in(xs, ys))
    case Kn.Fact.none{} Kn.Fact.one{_, _}:
      False{}

def Vars.there(xs: List<&2, Kn.Var>, +i: U32) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{Kn.Var{j, _}, rest}:
      Bool.or(U32.is_eq(i, j), Vars.there(rest, i))

def Cells.there(xs: List<&2, Kn.Cell>, +ks: Us(), +d: U32) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{Kn.Cell{js, e, _}, rest}:
      Bool.or(Bool.and(U32.is_eq(d, e), Kn.Equals(js, ks)), Cells.there(rest, ks, d))

def Vars.lead(+xs: List<&2, Kn.Var>, goal: List<&2, Kn.Var>) -> Bool:
  match goal:
    case Nil{}:
      True{}
    case Con{Kn.Var{+i, +g}, rest}:
      Bool.and(Bool.and(Vars.there(xs, i), Fact.has(Kn.Vars.get(xs, i), g)), Vars.lead(xs, rest))

def Cells.lead(+xs: List<&2, Kn.Cell>, goal: List<&2, Kn.Cell>) -> Bool:
  match goal:
    case Nil{}:
      True{}
    case Con{Kn.Cell{+ks, +d, +g}, rest}:
      Bool.and(Bool.and(Cells.there(xs, ks, d), Fact.has(Kn.Cells.at(xs, ks, d), g)), Cells.lead(xs, rest))

def Env.lead(a: Maybe<&2, Kn.Env>, b: Kn.Env) -> Bool:
  match a b:
    case Some{Kn.Env{+v, +w}} Kn.Env{+v2, +w2}:
      Bool.and(Vars.lead(v, v2), Cells.lead(w, w2))
    case None{} _:
      False{}

# whether each run of c that starts as a says ends as b says
def Code.leads(+c: Sh.Code, +a: Kn.Env, +b: Kn.Env, +fs: List<&2, Kn.Far>, +nz: Kn.Side) -> Bool:
  Env.lead(Kn.Code.known(c, a, fs, nz), b)

# Proofs
# ------

def all.in(xs: Us(), +ys: Us(), +x: U32, +s: U32, +h: Yes(All.in(xs, ys)), g: Kn.Has(xs, x, s)) -> Kn.Has(ys, x, s):
  match xs g:
    case Nil{} n:
      Empty.absurd(Kn.Has(ys, x, s), n)
    case Con{+d, +rest} Inl{+e}:
      Kf.among(ys, d, x, s, K.and.l(Kn.Among(ys, d), All.in(rest, ys), h), e)
    case Con{+d, +rest} Inr{g1}:
      all.in(rest, ys, x, s, K.and.r(Kn.Among(ys, d), All.in(rest, ys), h), g1)

def fact(f: Kn.Fact, g: Kn.Fact, +x: U32, +ss: Us(), +h: Yes(Fact.has(f, g)), i: Kn.Is(f, x, ss)) -> Kn.Is(g, x, ss):
  match f g:
    case Kn.Fact.none{} Kn.Fact.none{}:
      Unit{}
    case Kn.Fact.one{_, _} Kn.Fact.none{}:
      Unit{}
    case Kn.Fact.none{} Kn.Fact.one{+js, +ys}:
      K.ff(Kn.Has(ys, x, Kn.Sum(js, ss)), h)
    case Kn.Fact.one{+ks, +xs} Kn.Fact.one{+js, +ys}:
      %Kf.equals(ks, js, K.and.l(Kn.Equals(ks, js), All.in(xs, ys), h)) : Kn.Has(ys, x, Kn.Sum(_, ss))
      all.in(xs, ys, x, Kn.Sum(ks, ss), K.and.r(Kn.Equals(ks, js), All.in(xs, ys), h), i)

def Here(+vs: Us(), +i: U32) -> Data:
  Sigma<&2, &2, U32, +x => {Me.At(U32, vs, i, 0) == Some{x} : Mu()}>

def var.or(+i: U32, +j: U32, +rest: List<&2, Kn.Var>, +vs: Us(), o: Either<&2, &2, Yes(U32.is_eq(i, j)), Yes(Vars.there(rest, i))>, h: Here(vs, j), go: @+g: Yes(Vars.there(rest, i)) -> Here(vs, i)) -> Here(vs, i):
  match o:
    case Inl{+e}:
      %Equal.sym(U32, i, j, Q.eq.of(i, j, e)) : Here(vs, _)
      h
    case Inr{+g}:
      go(g)

def var.there(xs: List<&2, Kn.Var>, +i: U32, +vs: Us(), +ss: Us(), +g: Yes(Vars.there(xs, i)), h: Kn.Vars.hold(xs, vs, ss)) -> Here(vs, i):
  match xs h:
    case Nil{} _:
      K.ff(Here(vs, i), g)
    case Con{Kn.Var{+j, +f}, +rest} Tuple{Tuple{+x, Tuple{+a, _}}, more}:
      var.or(i, j, rest, vs, Kf.or.of(U32.is_eq(i, j), Vars.there(rest, i), g), (x, a), +g1 => var.there(rest, i, vs, ss, g1, more))

def var.goal(+xs: List<&2, Kn.Var>, +i: U32, +g: Kn.Fact, +vs: Us(), +ss: Us(), +k: Yes(Fact.has(Kn.Vars.get(xs, i), g)), +h: Kn.Vars.hold(xs, vs, ss), w: Here(vs, i)) -> Kl.Slot(i, g, vs, ss):
  (+x, +a) = w
  (x, (a, fact(Kn.Vars.get(xs, i), g, x, ss, k, Kl.var.get(xs, i, vs, ss, x, a, h))))

def vars(goal: List<&2, Kn.Var>, +xs: List<&2, Kn.Var>, +vs: Us(), +ss: Us(), +g: Yes(Vars.lead(xs, goal)), +h: Kn.Vars.hold(xs, vs, ss)) -> Kn.Vars.hold(goal, vs, ss):
  match goal:
    case Nil{}:
      Unit{}
    case Con{Kn.Var{+i, +f}, +rest}:
      +a = K.and.l(Bool.and(Vars.there(xs, i), Fact.has(Kn.Vars.get(xs, i), f)), Vars.lead(xs, rest), g)
      (var.goal(xs, i, f, vs, ss, K.and.r(Vars.there(xs, i), Fact.has(Kn.Vars.get(xs, i), f), a), h, var.there(xs, i, vs, ss, K.and.l(Vars.there(xs, i), Fact.has(Kn.Vars.get(xs, i), f), a), h)),
        vars(rest, xs, vs, ss, K.and.r(Bool.and(Vars.there(xs, i), Fact.has(Kn.Vars.get(xs, i), f)), Vars.lead(xs, rest), g), h))

def Placed(+m: Mm.Buffers, +ks: Us(), +d: U32, +ss: Us()) -> Data:
  Sigma<&2, &2, U32, +x => {Me.Read(m, 0, U32.add(Kn.Sum(ks, ss), d)) == Some{x} : Mu()}>

def cell.or(+ks: Us(), +d: U32, +js: Us(), +e: U32, +rest: List<&2, Kn.Cell>, +m: Mm.Buffers, +ss: Us(), o: Either<&2, &2, Yes(Bool.and(U32.is_eq(d, e), Kn.Equals(js, ks))), Yes(Cells.there(rest, ks, d))>, h: Placed(m, js, e, ss), go: @+g: Yes(Cells.there(rest, ks, d)) -> Placed(m, ks, d, ss)) -> Placed(m, ks, d, ss):
  match o:
    case Inl{+q}:
      %Kf.equals(js, ks, K.and.r(U32.is_eq(d, e), Kn.Equals(js, ks), q)) : Placed(m, _, d, ss)
      %Equal.sym(U32, d, e, Q.eq.of(d, e, K.and.l(U32.is_eq(d, e), Kn.Equals(js, ks), q))) : Placed(m, js, _, ss)
      h
    case Inr{+g}:
      go(g)

def cell.there(xs: List<&2, Kn.Cell>, +ks: Us(), +d: U32, +m: Mm.Buffers, +ss: Us(), +g: Yes(Cells.there(xs, ks, d)), h: Kn.Cells.hold(xs, m, ss)) -> Placed(m, ks, d, ss):
  match xs h:
    case Nil{} _:
      K.ff(Placed(m, ks, d, ss), g)
    case Con{Kn.Cell{+js, +e, +f}, +rest} Tuple{Tuple{+x, Tuple{+a, _}}, more}:
      cell.or(ks, d, js, e, rest, m, ss, Kf.or.of(Bool.and(U32.is_eq(d, e), Kn.Equals(js, ks)), Cells.there(rest, ks, d), g), (x, a), +g1 => cell.there(rest, ks, d, m, ss, g1, more))

def cell.goal(+xs: List<&2, Kn.Cell>, +ks: Us(), +d: U32, +g: Kn.Fact, +m: Mm.Buffers, +ss: Us(), +k: Yes(Fact.has(Kn.Cells.at(xs, ks, d), g)), +h: Kn.Cells.hold(xs, m, ss), w: Placed(m, ks, d, ss)) -> Kl.Word.at(ks, d, g, m, ss):
  (+x, +a) = w
  (x, (a, fact(Kn.Cells.at(xs, ks, d), g, x, ss, k, Kl.cell.at(xs, ks, d, m, ss, x, a, h))))

def cells(goal: List<&2, Kn.Cell>, +xs: List<&2, Kn.Cell>, +m: Mm.Buffers, +ss: Us(), +g: Yes(Cells.lead(xs, goal)), +h: Kn.Cells.hold(xs, m, ss)) -> Kn.Cells.hold(goal, m, ss):
  match goal:
    case Nil{}:
      Unit{}
    case Con{Kn.Cell{+ks, +d, +f}, +rest}:
      +a = K.and.l(Bool.and(Cells.there(xs, ks, d), Fact.has(Kn.Cells.at(xs, ks, d), f)), Cells.lead(xs, rest), g)
      (cell.goal(xs, ks, d, f, m, ss, K.and.r(Cells.there(xs, ks, d), Fact.has(Kn.Cells.at(xs, ks, d), f), a), h, cell.there(xs, ks, d, m, ss, K.and.l(Cells.there(xs, ks, d), Fact.has(Kn.Cells.at(xs, ks, d), f), a), h)),
        cells(rest, xs, m, ss, K.and.r(Bool.and(Cells.there(xs, ks, d), Fact.has(Kn.Cells.at(xs, ks, d), f)), Cells.lead(xs, rest), g), h))

def ends(s: Me.St, a: Kn.Env, b: Kn.Env, +m: Mm.Buffers, +ss: Us(), +g: Yes(Env.lead(Some{a}, b)), h: Kl.Ends(a, m, s, ss)) -> Kl.Ends(b, m, s, ss):
  match s a b h:
    case Me.St{+vs, +bs} Kn.Env{+v, +w} Kn.Env{+v2, +w2} Tuple{Tuple{+x, +y}, e}:
      ((vars(v2, v, vs, ss, K.and.l(Vars.lead(v, v2), Cells.lead(w, w2), g), x), cells(w2, w, bs, ss, K.and.r(Vars.lead(v, v2), Cells.lead(w, w2), g), y)), e)

def leads.of(r: Maybe<&2, Kn.Env>, +c: Sh.Code, +v: List<&2, Kn.Var>, +w: List<&2, Kn.Cell>, +b: Kn.Env, +fs: List<&2, Kn.Far>, +nz: Kn.Side, +n: U32, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +s: Me.St, +q: {Kn.Code.known(c, Kn.Env{v, w}, fs, nz) == r : Maybe<&2, Kn.Env>}, +g: Yes(Env.lead(r, b)), +h: {Me.Code.run(c, n, 0, 0, vs, m) == Some{s} : R.End()},
  +hv: Kn.Vars.hold(v, vs, ss), +hw: Kn.Cells.hold(w, m, ss), +o: Kn.Fars.hold(fs, ss), +z: Kn.Side.holds(nz, m, ss)) -> Kl.Ends(b, m, s, ss):
  match r:
    case None{}:
      K.ff(Kl.Ends(b, m, s, ss), g)
    case Some{+a}:
      ends(s, a, b, m, ss, g, Kl.code(c, v, w, fs, nz, n, 0, 0, vs, m, ss, s, a, h, q, hv, hw, o, z))

# LAW: when Code.leads, which the solver can compute, then each run of c that starts as a says ends as b says, and the program is the same
def leads(+c: Sh.Code, a: Kn.Env, +b: Kn.Env, +fs: List<&2, Kn.Far>, +nz: Kn.Side, +n: U32, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +s: Me.St, +g: Yes(Code.leads(c, a, b, fs, nz)), +h: {Me.Code.run(c, n, 0, 0, vs, m) == Some{s} : R.End()}, i: Kn.Env.holds(a, vs, m, ss), +o: Kn.Fars.hold(fs, ss), +z: Kn.Side.holds(nz, m, ss)) -> Kl.Ends(b, m, s, ss):
  match a i:
    case Kn.Env{+v, +w} Tuple{+hv, +hw}:
      leads.of(Kn.Code.known(c, Kn.Env{v, w}, fs, nz), c, v, w, b, fs, nz, n, vs, m, ss, s, {==}, g, h, hv, hw, o, z)
