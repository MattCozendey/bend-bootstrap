# Less is known
# =============
#
# What ./known.bend says after a code, in the words that the next part asks for. Under is a test that the solver computes.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Link/proofs/turn_mem.bend as Tm
import ./known.bend as Kn
import ./known_facts.bend as Kf
import ./known_law.bend as Kl
import ./run.bend as R

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# each number of ds is one of es
def All.among(ds: Us(), +es: Us()) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{+d, rest}:
      Bool.and(Kn.Among(es, d), All.among(rest, es))

# f says all that g says
def Fact.under(f: Kn.Fact, g: Kn.Fact) -> Bool:
  match f g:
    case _ Kn.Fact.none{}:
      True{}
    case Kn.Fact.none{} Kn.Fact.one{_, _}:
      False{}
    case Kn.Fact.one{+ks, +ds} Kn.Fact.one{+js, +es}:
      Bool.and(Kn.Equals(ks, js), All.among(ds, es))

def Var.under(xs: Kl.Vars(), +i: U32, +g: Kn.Fact) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{Kn.Var{j, +f}, rest}:
      Bool.pick(Bool, U32.is_eq(j, i), Fact.under(f, g), Var.under(rest, i, g))

def Vars.under(+xs: Kl.Vars(), ys: Kl.Vars()) -> Bool:
  match ys:
    case Nil{}:
      True{}
    case Con{Kn.Var{+i, +g}, rest}:
      Bool.and(Var.under(xs, i, g), Vars.under(xs, rest))

def Cell.under(xs: Kl.Cells(), +ks: Us(), +d: U32, +g: Kn.Fact) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{Kn.Cell{js, e, +f}, rest}:
      Bool.pick(Bool, Bool.and(Kn.Equals(js, ks), U32.is_eq(e, d)), Fact.under(f, g), Cell.under(rest, ks, d, g))

def Cells.under(+xs: Kl.Cells(), ys: Kl.Cells()) -> Bool:
  match ys:
    case Nil{}:
      True{}
    case Con{Kn.Cell{+ks, +d, +g}, rest}:
      Bool.and(Cell.under(xs, ks, d, g), Cells.under(xs, rest))

def Env.under(a: Kn.Env, b: Kn.Env) -> Bool:
  match a b:
    case Kn.Env{+v, +c} Kn.Env{w, d}:
      Bool.and(Vars.under(v, w), Cells.under(c, d))

# what is known says all that b says
def Under(m: Maybe<&2, Kn.Env>, +b: Kn.Env) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{a}:
      Env.under(a, b)

# Proof
# -----

def among.if(z: Bool, +e: U32, +rest: Us(), +d: U32, +x: U32, +s: U32, +q: {U32.is_eq(d, e) == z : Bool}, h: Yes(Bool.or(z, Kn.Among(rest, d))), +p: {x == U32.add(s, d) : U32}, go: @g: Yes(Kn.Among(rest, d)) -> Kn.Has(rest, x, s)) -> Kn.Has(Con{e, rest}, x, s):
  match z:
    case True{}:
      Inl{(%Q.eq.of(d, e, q) : {x == U32.add(s, _) : U32}; p)}
    case False{}:
      Inr{go(h)}

def among(es: Us(), +d: U32, +x: U32, +s: U32, h: Yes(Kn.Among(es, d)), +p: {x == U32.add(s, d) : U32}) -> Kn.Has(es, x, s):
  match es:
    case Nil{}:
      K.ff(Kn.Has(Nil{}, x, s), h)
    case Con{+e, +rest}:
      among.if(U32.is_eq(d, e), e, rest, d, x, s, {==}, h, p, g => among(rest, d, x, s, g, p))

def all.among(ds: Us(), +es: Us(), +x: U32, +s: U32, +h: Yes(All.among(ds, es)), g: Kn.Has(ds, x, s)) -> Kn.Has(es, x, s):
  match ds g:
    case Nil{} z:
      Empty.absurd(Kn.Has(es, x, s), z)
    case Con{+d, +rest} Inl{+p}:
      among(es, d, x, s, K.and.l(Kn.Among(es, d), All.among(rest, es), h), p)
    case Con{+d, +rest} Inr{z}:
      all.among(rest, es, x, s, K.and.r(Kn.Among(es, d), All.among(rest, es), h), z)

def fact(f: Kn.Fact, g: Kn.Fact, +x: U32, +ss: Us(), +h: Yes(Fact.under(f, g)), w: Kn.Is(f, x, ss)) -> Kn.Is(g, x, ss):
  match f g w:
    case Kn.Fact.none{} Kn.Fact.none{} _:
      Unit{}
    case Kn.Fact.one{_, _} Kn.Fact.none{} _:
      Unit{}
    case Kn.Fact.none{} Kn.Fact.one{+js, +es} _:
      K.ff(Kn.Has(es, x, Kn.Sum(js, ss)), h)
    case Kn.Fact.one{+ks, +ds} Kn.Fact.one{+js, +es} w:
      (%Kf.equals(ks, js, K.and.l(Kn.Equals(ks, js), All.among(ds, es), h)) : Kn.Has(es, x, Kn.Sum(_, ss)); all.among(ds, es, x, Kn.Sum(ks, ss), K.and.r(Kn.Equals(ks, js), All.among(ds, es), h), w))

def slot(+i: U32, +f: Kn.Fact, +g: Kn.Fact, +vs: Us(), +ss: Us(), +h: Yes(Fact.under(f, g)), w: Kl.Slot(i, f, vs, ss)) -> Kl.Slot(i, g, vs, ss):
  match w:
    case Tuple{+x, Tuple{+a, +b}}:
      (x, (a, fact(f, g, x, ss, h, b)))

def var.if(z: Bool, +i: U32, +j: U32, +f: Kn.Fact, +g: Kn.Fact, +r: Bool, +vs: Us(), +ss: Us(), +q: {U32.is_eq(j, i) == z : Bool}, +h: Yes(Bool.pick(Bool, z, Fact.under(f, g), r)), w: Kl.Slot(j, f, vs, ss), go: @e: Yes(r) -> Kl.Slot(i, g, vs, ss)) -> Kl.Slot(i, g, vs, ss):
  match z:
    case True{}:
      (%Q.eq.of(j, i, q) : Kl.Slot(_, g, vs, ss); slot(j, f, g, vs, ss, h, w))
    case False{}:
      go(h)

def var(xs: Kl.Vars(), +i: U32, +g: Kn.Fact, +vs: Us(), +ss: Us(), +h: Yes(Var.under(xs, i, g)), w: Kn.Vars.hold(xs, vs, ss)) -> Kl.Slot(i, g, vs, ss):
  match xs w:
    case Nil{} _:
      K.ff(Kl.Slot(i, g, vs, ss), h)
    case Con{Kn.Var{+j, +f}, +rest} Tuple{+a, +more}:
      var.if(U32.is_eq(j, i), i, j, f, g, Var.under(rest, i, g), vs, ss, {==}, h, a, e => var(rest, i, g, vs, ss, e, more))

def vars(ys: Kl.Vars(), +xs: Kl.Vars(), +vs: Us(), +ss: Us(), +h: Yes(Vars.under(xs, ys)), +w: Kn.Vars.hold(xs, vs, ss)) -> Kn.Vars.hold(ys, vs, ss):
  match ys:
    case Nil{}:
      Unit{}
    case Con{Kn.Var{+i, +g}, +rest}:
      (var(xs, i, g, vs, ss, K.and.l(Var.under(xs, i, g), Vars.under(xs, rest), h), w), vars(rest, xs, vs, ss, K.and.r(Var.under(xs, i, g), Vars.under(xs, rest), h), w))

def word(+ks: Us(), +d: U32, +f: Kn.Fact, +g: Kn.Fact, +m: Mm.Buffers, +ss: Us(), +h: Yes(Fact.under(f, g)), w: Kl.Word.at(ks, d, f, m, ss)) -> Kl.Word.at(ks, d, g, m, ss):
  match w:
    case Tuple{+x, Tuple{+a, +b}}:
      (x, (a, fact(f, g, x, ss, h, b)))

def cell.if(z: Bool, +ks: Us(), +d: U32, +js: Us(), +e: U32, +f: Kn.Fact, +g: Kn.Fact, +r: Bool, +m: Mm.Buffers, +ss: Us(), +q: {Bool.and(Kn.Equals(js, ks), U32.is_eq(e, d)) == z : Bool}, +h: Yes(Bool.pick(Bool, z, Fact.under(f, g), r)), w: Kl.Word.at(js, e, f, m, ss), go: @e: Yes(r) -> Kl.Word.at(ks, d, g, m, ss)) -> Kl.Word.at(ks, d, g, m, ss):
  match z:
    case True{}:
      (%Kf.equals(js, ks, K.and.l(Kn.Equals(js, ks), U32.is_eq(e, d), q)) : Kl.Word.at(_, d, g, m, ss); %Q.eq.of(e, d, K.and.r(Kn.Equals(js, ks), U32.is_eq(e, d), q)) : Kl.Word.at(js, _, g, m, ss); word(js, e, f, g, m, ss, h, w))
    case False{}:
      go(h)

def cell(xs: Kl.Cells(), +ks: Us(), +d: U32, +g: Kn.Fact, +m: Mm.Buffers, +ss: Us(), +h: Yes(Cell.under(xs, ks, d, g)), w: Kn.Cells.hold(xs, m, ss)) -> Kl.Word.at(ks, d, g, m, ss):
  match xs w:
    case Nil{} _:
      K.ff(Kl.Word.at(ks, d, g, m, ss), h)
    case Con{Kn.Cell{+js, +e, +f}, +rest} Tuple{+a, +more}:
      cell.if(Bool.and(Kn.Equals(js, ks), U32.is_eq(e, d)), ks, d, js, e, f, g, Cell.under(rest, ks, d, g), m, ss, {==}, h, a, e => cell(rest, ks, d, g, m, ss, e, more))

def cells(ys: Kl.Cells(), +xs: Kl.Cells(), +m: Mm.Buffers, +ss: Us(), +h: Yes(Cells.under(xs, ys)), +w: Kn.Cells.hold(xs, m, ss)) -> Kn.Cells.hold(ys, m, ss):
  match ys:
    case Nil{}:
      Unit{}
    case Con{Kn.Cell{+ks, +d, +g}, +rest}:
      (cell(xs, ks, d, g, m, ss, K.and.l(Cell.under(xs, ks, d, g), Cells.under(xs, rest), h), w), cells(rest, xs, m, ss, K.and.r(Cell.under(xs, ks, d, g), Cells.under(xs, rest), h), w))

def env(a: Kn.Env, b: Kn.Env, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +h: Yes(Env.under(a, b)), w: Kn.Env.holds(a, vs, m, ss)) -> Kn.Env.holds(b, vs, m, ss):
  match a b w:
    case Kn.Env{+v, +c} Kn.Env{+x, +d} Tuple{+p, +q}:
      (vars(x, v, vs, ss, K.and.l(Vars.under(v, x), Cells.under(c, d), h), p), cells(d, c, m, ss, K.and.r(Vars.under(v, x), Cells.under(c, d), h), q))

def after.of(k: Maybe<&2, Kn.Env>, +b: Kn.Env, +c: Sh.Code, +v: Kl.Vars(), +w: Kl.Cells(), +fs: List<&2, Kn.Far>, +nz: Kn.Side, +n: U32, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +us: Us(), +cs: Mm.Buffers, +h: {Me.Code.run(c, n, 0, 0, vs, m) == Some{Me.St{us, cs}} : R.End()}, +g: {Kn.Code.known(c, Kn.Env{v, w}, fs, nz) == k : Maybe<&2, Kn.Env>}, +u: Yes(Under(k, b)),
  +hv: Kn.Vars.hold(v, vs, ss), +hw: Kn.Cells.hold(w, m, ss), +o: Kn.Fars.hold(fs, ss), +z: Kn.Side.holds(nz, m, ss)) -> K.P2(Kn.Env.holds(b, us, cs, ss), Tm.Same(m, cs, 3)):
  match k:
    case None{}:
      K.ff(K.P2(Kn.Env.holds(b, us, cs, ss), Tm.Same(m, cs, 3)), u)
    case Some{+a}:
      +r = Kl.code(c, v, w, fs, nz, n, 0, 0, vs, m, ss, Me.St{us, cs}, a, h, g, hv, hw, o, z)
      (env(a, b, us, cs, ss, u, K.p2.fst(Kn.Env.holds(a, us, cs, ss), Tm.Same(m, cs, 3), r)), K.p2.snd(Kn.Env.holds(a, us, cs, ss), Tm.Same(m, cs, 3), r))

# LAW: after a run of c, b holds, when what is known says so; and the program is as before
def after(+c: Sh.Code, +v: Kl.Vars(), +w: Kl.Cells(), +fs: List<&2, Kn.Far>, +nz: Kn.Side, +b: Kn.Env, +n: U32, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +us: Us(), +cs: Mm.Buffers, +h: {Me.Code.run(c, n, 0, 0, vs, m) == Some{Me.St{us, cs}} : R.End()}, +u: Yes(Under(Kn.Code.known(c, Kn.Env{v, w}, fs, nz), b)),
  +hv: Kn.Vars.hold(v, vs, ss), +hw: Kn.Cells.hold(w, m, ss), +o: Kn.Fars.hold(fs, ss), +z: Kn.Side.holds(nz, m, ss)) -> K.P2(Kn.Env.holds(b, us, cs, ss), Tm.Same(m, cs, 3)):
  after.of(Kn.Code.known(c, Kn.Env{v, w}, fs, nz), b, c, v, w, fs, nz, n, vs, m, ss, us, cs, h, {==}, u, hv, hw, o, z)
