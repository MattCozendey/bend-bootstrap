# What known.bend says of a code holds for each of its runs
# =========================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as G
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Link/proofs/turn_mem.bend as Tm
import ./bulk_slide.bend as Bs
import ./touched.bend as To
import ./wait.bend as Wt
import ./known.bend as Kn

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# Lists of numbers
# ----------------

def or.of(a: Bool, b: Bool, h: Yes(Bool.or(a, b))) -> Either<&2, &2, Yes(a), Yes(b)>:
  match a:
    case True{}:
      Inl{{==}}
    case False{}:
      Inr{h}

# x is s + d, and d is e
def at.of(+x: U32, +s: U32, +d: U32, +e: U32, +h: Yes(U32.is_eq(d, e)), g: {x == U32.add(s, d) : U32}) -> {x == U32.add(s, e) : U32}:
  %Q.eq.of(d, e, h) : {x == U32.add(s, _) : U32}
  g

def among.or(+c: U32, +d: U32, +rest: Us(), +x: U32, +s: U32, o: Either<&2, &2, Yes(U32.is_eq(d, c)), Yes(Kn.Among(rest, d))>, +e: {x == U32.add(s, d) : U32}, go: @+g: Yes(Kn.Among(rest, d)) -> Kn.Has(rest, x, s)) -> Kn.Has(Con{c, rest}, x, s):
  match o:
    case Inl{+a}:
      Inl{at.of(x, s, d, c, a, e)}
    case Inr{+g}:
      Inr{go(g)}

def among(ds: Us(), +d: U32, +x: U32, +s: U32, +h: Yes(Kn.Among(ds, d)), +e: {x == U32.add(s, d) : U32}) -> Kn.Has(ds, x, s):
  match ds:
    case Nil{}:
      K.ff(Empty, h)
    case Con{+c, +rest}:
      among.or(c, d, rest, x, s, or.of(U32.is_eq(d, c), Kn.Among(rest, d), h), e, +g => among(rest, d, x, s, g, e))

def add.if(z: Bool, +ds: Us(), +d: U32, +x: U32, +s: U32, +q: {Kn.Among(ds, d) == z : Bool}, +e: {x == U32.add(s, d) : U32}) -> Kn.Has(Bool.pick(Us(), z, ds, Con{d, ds}), x, s):
  match z:
    case True{}:
      among(ds, d, x, s, q, e)
    case False{}:
      Inl{e}

def add.new(+ds: Us(), +d: U32, +x: U32, +s: U32, +e: {x == U32.add(s, d) : U32}) -> Kn.Has(Kn.Add(ds, d), x, s):
  add.if(Kn.Among(ds, d), ds, d, x, s, {==}, e)

def add.old.if(z: Bool, +ds: Us(), +d: U32, +x: U32, +s: U32, h: Kn.Has(ds, x, s)) -> Kn.Has(Bool.pick(Us(), z, ds, Con{d, ds}), x, s):
  match z:
    case True{}:
      h
    case False{}:
      Inr{h}

def add.old(+ds: Us(), +d: U32, +x: U32, +s: U32, h: Kn.Has(ds, x, s)) -> Kn.Has(Kn.Add(ds, d), x, s):
  add.old.if(Kn.Among(ds, d), ds, d, x, s, h)

def join.r(xs: Us(), +ys: Us(), +x: U32, +s: U32, h: Kn.Has(ys, x, s)) -> Kn.Has(Kn.Join(xs, ys), x, s):
  match xs:
    case Nil{}:
      h
    case Con{+d, +rest}:
      add.old(Kn.Join(rest, ys), d, x, s, join.r(rest, ys, x, s, h))

def join.l(xs: Us(), +ys: Us(), +x: U32, +s: U32, h: Kn.Has(xs, x, s)) -> Kn.Has(Kn.Join(xs, ys), x, s):
  match xs h:
    case Nil{} n:
      Empty.absurd(Kn.Has(Kn.Join(Nil{}, ys), x, s), n)
    case Con{+d, +rest} Inl{+e}:
      add.new(Kn.Join(rest, ys), d, x, s, e)
    case Con{+d, +rest} Inr{g}:
      add.old(Kn.Join(rest, ys), d, x, s, join.l(rest, ys, x, s, g))

def equals(xs: Us(), ys: Us(), h: Yes(Kn.Equals(xs, ys))) -> {xs == ys : Us()}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Con{+x, +a} Con{+y, +b}:
      +g = {h : Yes(Bool.and(U32.is_eq(x, y), Kn.Equals(a, b)))}
      %Q.eq.of(x, y, K.and.l(U32.is_eq(x, y), Kn.Equals(a, b), g)) : {Con{x, a} == Con{_, b} : Us()}
      Equal.cong(Us(), Us(), z => Con{x, z}, a, b, equals(a, b, K.and.r(U32.is_eq(x, y), Kn.Equals(a, b), g)))
    case Nil{} Con{+y, +b}:
      K.ff({Nil{} == Con{y, b} : Us()}, h)
    case Con{+x, +a} Nil{}:
      K.ff({Con{x, a} == Nil{} : Us()}, h)

# Operations
# ----------

# what o gives for d and e is z, and r is z after s
def Gives(+o: Sh.Bin, +d: U32, +e: U32, +r: U32, +s: U32) -> Data:
  Sigma<&2, &2, U32, +z => K.P2({Me.Bin.eval(o, d, e) == Some{z} : Mu()}, {r == U32.add(s, z) : U32})>

def step.new(+o: Sh.Bin, +d: U32, +e: U32, +acc: Us(), +r: U32, +s: U32, h: Gives(o, d, e, r, s)) -> Kn.Has(Kn.Op.step(Me.Bin.eval(o, d, e), acc), r, s):
  (+z, h1) = h
  (+q, +g) = h1
  %Equal.sym(Mu(), Me.Bin.eval(o, d, e), Some{z}, q) : Kn.Has(Kn.Op.step(_, acc), r, s)
  add.new(acc, z, r, s, g)

def step.old(q: Mu(), +acc: Us(), +r: U32, +s: U32, h: Kn.Has(acc, r, s)) -> Kn.Has(Kn.Op.step(q, acc), r, s):
  match q:
    case None{}:
      h
    case Some{+z}:
      add.old(acc, z, r, s, h)

def row.old(+o: Sh.Bin, +d: U32, ys: Us(), +acc: Us(), +r: U32, +s: U32, h: Kn.Has(acc, r, s)) -> Kn.Has(Kn.Op.row(o, d, ys, acc), r, s):
  match ys:
    case Nil{}:
      h
    case Con{+e, +rest}:
      step.old(Me.Bin.eval(o, d, e), Kn.Op.row(o, d, rest, acc), r, s, row.old(o, d, rest, acc, r, s, h))

def row.new(+o: Sh.Bin, +d: U32, ys: Us(), +acc: Us(), +y: U32, +t: U32, +r: U32, +s: U32, h: Kn.Has(ys, y, t), f: @+e: U32 -> @+p: {y == U32.add(t, e) : U32} -> Gives(o, d, e, r, s)) -> Kn.Has(Kn.Op.row(o, d, ys, acc), r, s):
  match ys h:
    case Nil{} n:
      Empty.absurd(Kn.Has(Kn.Op.row(o, d, Nil{}, acc), r, s), n)
    case Con{+e, +rest} Inl{+p}:
      step.new(o, d, e, Kn.Op.row(o, d, rest, acc), r, s, f(e)(p))
    case Con{+e, +rest} Inr{g}:
      step.old(Me.Bin.eval(o, d, e), Kn.Op.row(o, d, rest, acc), r, s, row.new(o, d, rest, acc, y, t, r, s, g, f))

def all.has(+o: Sh.Bin, xs: Us(), +ys: Us(), +x: U32, +a: U32, +y: U32, +t: U32, +r: U32, +s: U32, h: Kn.Has(xs, x, a), g: Kn.Has(ys, y, t),
  f: @+d: U32 -> @+e: U32 -> @+p: {x == U32.add(a, d) : U32} -> @+q: {y == U32.add(t, e) : U32} -> Gives(o, d, e, r, s)) -> Kn.Has(Kn.Op.all(o, xs, ys), r, s):
  match xs h:
    case Nil{} n:
      Empty.absurd(Kn.Has(Kn.Op.all(o, Nil{}, ys), r, s), n)
    case Con{+d, +rest} Inl{+p}:
      row.new(o, d, ys, Kn.Op.all(o, rest, ys), y, t, r, s, g, +e => +q => f(d)(e)(p)(q))
    case Con{+d, +rest} Inr{h1}:
      row.old(o, d, ys, Kn.Op.all(o, rest, ys), r, s, all.has(o, rest, ys, x, a, y, t, r, s, h1, g, f))

def zero.at(+x: U32, +d: U32, h: {x == U32.add(0, d) : U32}) -> {x == d : U32}:
  Equal.trans(U32, x, U32.add(0, d), d, h, G.zero.l(d))

def plain.gives(+o: Sh.Bin, +x: U32, +y: U32, +r: U32, +v: {Me.Bin.eval(o, x, y) == Some{r} : Mu()}, +d: U32, +e: U32, +p: {x == U32.add(0, d) : U32}, +q: {y == U32.add(0, e) : U32}) -> Gives(o, d, e, r, 0):
  (r, ((%zero.at(x, d, p) : {Me.Bin.eval(o, _, e) == Some{r} : Mu()}; %zero.at(y, e, q) : {Me.Bin.eval(o, x, _) == Some{r} : Mu()}; v), Equal.sym(U32, U32.add(0, r), r, G.zero.l(r))))

def plain(+o: Sh.Bin, a: Kn.Fact, b: Kn.Fact, +x: U32, +y: U32, +r: U32, +ss: Us(), h: Kn.Is(a, x, ss), g: Kn.Is(b, y, ss), +v: {Me.Bin.eval(o, x, y) == Some{r} : Mu()}) -> Kn.Is(Kn.Op.plain(o, a, b), r, ss):
  match a b:
    case Kn.Fact.none{} _:
      Unit{}
    case Kn.Fact.one{Con{_, _}, _} _:
      Unit{}
    case Kn.Fact.one{Nil{}, _} Kn.Fact.none{}:
      Unit{}
    case Kn.Fact.one{Nil{}, _} Kn.Fact.one{Con{_, _}, _}:
      Unit{}
    case Kn.Fact.one{Nil{}, +xs} Kn.Fact.one{Nil{}, +ys}:
      all.has(o, xs, ys, x, 0, y, 0, r, 0, h, g, +d => +e => +p => +q => plain.gives(o, x, y, r, v, d, e, p, q))

def sum.append(ks: Us(), +js: Us(), +ss: Us()) -> {Kn.Sum(List.append(&2, U32, ks, js), ss) == U32.add(Kn.Sum(ks, ss), Kn.Sum(js, ss)) : U32}:
  match ks:
    case Nil{}:
      Equal.sym(U32, U32.add(0, Kn.Sum(js, ss)), Kn.Sum(js, ss), G.zero.l(Kn.Sum(js, ss)))
    case Con{+k, +rest}:
      +a = Maybe.default(&2, U32, Me.At(U32, ss, k, 0), 0)
      Equal.trans(U32, U32.add(a, Kn.Sum(List.append(&2, U32, rest, js), ss)), U32.add(a, U32.add(Kn.Sum(rest, ss), Kn.Sum(js, ss))), U32.add(U32.add(a, Kn.Sum(rest, ss)), Kn.Sum(js, ss)),
        Equal.cong(U32, U32, z => U32.add(a, z), Kn.Sum(List.append(&2, U32, rest, js), ss), U32.add(Kn.Sum(rest, ss), Kn.Sum(js, ss)), sum.append(rest, js, ss)),
        Equal.sym(U32, U32.add(U32.add(a, Kn.Sum(rest, ss)), Kn.Sum(js, ss)), U32.add(a, U32.add(Kn.Sum(rest, ss), Kn.Sum(js, ss))), G.assoc(a, Kn.Sum(rest, ss), Kn.Sum(js, ss))))

def add.gives(+x: U32, +y: U32, +r: U32, +s: U32, +t: U32, +v: {r == U32.add(x, y) : U32}, +d: U32, +e: U32, +p: {x == U32.add(s, d) : U32}, +q: {y == U32.add(t, e) : U32}) -> Gives(Sh.Bin.add{}, d, e, r, U32.add(s, t)):
  (U32.add(d, e), ({==}, Equal.trans(U32, r, U32.add(U32.add(s, d), U32.add(t, e)), U32.add(U32.add(s, t), U32.add(d, e)), (%p : {r == U32.add(_, U32.add(t, e)) : U32}; %q : {r == U32.add(x, _) : U32}; v), G.four(s, d, t, e))))

def add(a: Kn.Fact, b: Kn.Fact, +x: U32, +y: U32, +r: U32, +ss: Us(), h: Kn.Is(a, x, ss), g: Kn.Is(b, y, ss), +v: {r == U32.add(x, y) : U32}) -> Kn.Is(Kn.Op.add(a, b), r, ss):
  match a b:
    case Kn.Fact.none{} _:
      Unit{}
    case Kn.Fact.one{_, _} Kn.Fact.none{}:
      Unit{}
    case Kn.Fact.one{+ks, +xs} Kn.Fact.one{+js, +ys}:
      %Equal.sym(U32, Kn.Sum(List.append(&2, U32, ks, js), ss), U32.add(Kn.Sum(ks, ss), Kn.Sum(js, ss)), sum.append(ks, js, ss)) : Kn.Has(Kn.Op.all(Sh.Bin.add{}, xs, ys), r, _)
      all.has(Sh.Bin.add{}, xs, ys, x, Kn.Sum(ks, ss), y, Kn.Sum(js, ss), r, U32.add(Kn.Sum(ks, ss), Kn.Sum(js, ss)), h, g, +d => +e => +p => +q => add.gives(x, y, r, Kn.Sum(ks, ss), Kn.Sum(js, ss), v, d, e, p, q))

# (s + d) - e is s + (d - e)
def sub.move(+s: U32, +d: U32, +e: U32) -> {U32.sub(U32.add(s, d), e) == U32.add(s, U32.sub(d, e)) : U32}:
  %Equal.trans(U32, U32.add(U32.add(s, U32.sub(d, e)), e), U32.add(s, U32.add(U32.sub(d, e), e)), U32.add(s, d), G.assoc(s, U32.sub(d, e), e), Equal.cong(U32, U32, z => U32.add(s, z), U32.add(U32.sub(d, e), e), d, G.back(d, e))) :
    {U32.sub(_, e) == U32.add(s, U32.sub(d, e)) : U32}
  G.forth(U32.add(s, U32.sub(d, e)), e)

def sub.gives(+x: U32, +y: U32, +r: U32, +s: U32, +v: {r == U32.sub(x, y) : U32}, +d: U32, +e: U32, +p: {x == U32.add(s, d) : U32}, +q: {y == U32.add(0, e) : U32}) -> Gives(Sh.Bin.sub{}, d, e, r, s):
  (U32.sub(d, e), ({==}, Equal.trans(U32, r, U32.sub(U32.add(s, d), e), U32.add(s, U32.sub(d, e)), (%p : {r == U32.sub(_, e) : U32}; %zero.at(y, e, q) : {r == U32.sub(x, _) : U32}; v), sub.move(s, d, e))))

def sub(a: Kn.Fact, b: Kn.Fact, +x: U32, +y: U32, +r: U32, +ss: Us(), h: Kn.Is(a, x, ss), g: Kn.Is(b, y, ss), +v: {r == U32.sub(x, y) : U32}) -> Kn.Is(Kn.Op.sub(a, b), r, ss):
  match a b:
    case Kn.Fact.none{} _:
      Unit{}
    case Kn.Fact.one{_, _} Kn.Fact.none{}:
      Unit{}
    case Kn.Fact.one{_, _} Kn.Fact.one{Con{_, _}, _}:
      Unit{}
    case Kn.Fact.one{+ks, +xs} Kn.Fact.one{Nil{}, +ys}:
      all.has(Sh.Bin.sub{}, xs, ys, x, Kn.Sum(ks, ss), y, 0, r, Kn.Sum(ks, ss), h, g, +d => +e => +p => +q => sub.gives(x, y, r, Kn.Sum(ks, ss), v, d, e, p, q))

def is_eq.if(z: Bool, +s: U32, +d: U32, +e: U32, +q: {U32.is_eq(d, e) == z : Bool}, w: Bool, +p: {U32.is_eq(U32.add(s, d), U32.add(s, e)) == w : Bool}) -> {w == z : Bool}:
  match z w:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      Equal.trans(Bool, False{}, U32.is_eq(U32.add(s, d), U32.add(s, e)), True{}, Equal.sym(Bool, U32.is_eq(U32.add(s, d), U32.add(s, e)), False{}, p), (%Q.eq.of(d, e, q) : {U32.is_eq(U32.add(s, d), U32.add(s, _)) == True{} : Bool}; Q.eq.same(U32.add(s, d))))
    case False{} True{}:
      Equal.trans(Bool, True{}, U32.is_eq(d, e), False{}, Equal.sym(Bool, U32.is_eq(d, e), True{}, (%G.cancel(d, e, s, Equal.trans(U32, U32.add(d, s), U32.add(s, d), U32.add(e, s), G.comm(d, s), Equal.trans(U32, U32.add(s, d), U32.add(s, e), U32.add(e, s), Q.eq.of(U32.add(s, d), U32.add(s, e), p), G.comm(s, e)))) : {U32.is_eq(d, _) == True{} : Bool}; Q.eq.same(d))), q)

# the same number before both does not count
def is_eq.move(+s: U32, +d: U32, +e: U32) -> {U32.is_eq(U32.add(s, d), U32.add(s, e)) == U32.is_eq(d, e) : Bool}:
  is_eq.if(U32.is_eq(d, e), s, d, e, {==}, U32.is_eq(U32.add(s, d), U32.add(s, e)), {==})

def eq.gives(+x: U32, +y: U32, +r: U32, +s: U32, +v: {r == Me.Bit(U32.is_eq(x, y)) : U32}, +d: U32, +e: U32, +p: {x == U32.add(s, d) : U32}, +q: {y == U32.add(s, e) : U32}) -> Gives(Sh.Bin.eq{}, d, e, r, 0):
  (Me.Bit(U32.is_eq(d, e)), ({==}, Equal.trans(U32, r, Me.Bit(U32.is_eq(d, e)), U32.add(0, Me.Bit(U32.is_eq(d, e))), (%is_eq.move(s, d, e) : {r == Me.Bit(_) : U32}; %p : {r == Me.Bit(U32.is_eq(_, U32.add(s, e))) : U32}; %q : {r == Me.Bit(U32.is_eq(x, _)) : U32}; v),
    Equal.sym(U32, U32.add(0, Me.Bit(U32.is_eq(d, e))), Me.Bit(U32.is_eq(d, e)), G.zero.l(Me.Bit(U32.is_eq(d, e)))))))

def eq.if(z: Bool, +ks: Us(), +xs: Us(), +js: Us(), +ys: Us(), +x: U32, +y: U32, +r: U32, +ss: Us(), +w: {Kn.Equals(ks, js) == z : Bool}, h: Kn.Has(xs, x, Kn.Sum(ks, ss)), g: Kn.Has(ys, y, Kn.Sum(js, ss)), +v: {r == Me.Bit(U32.is_eq(x, y)) : U32}) ->
  Kn.Is(Bool.pick(Kn.Fact, z, Kn.Fact.one{Nil{}, Kn.Op.all(Sh.Bin.eq{}, xs, ys)}, Kn.Fact.none{}), r, ss):
  match z:
    case True{}:
      +e = {equals(ks, js, w) : {ks == js : Us()}}
      all.has(Sh.Bin.eq{}, xs, ys, x, Kn.Sum(ks, ss), y, Kn.Sum(ks, ss), r, 0, h, (%Equal.cong(Us(), U32, u => Kn.Sum(u, ss), js, ks, Equal.sym(Us(), ks, js, e)) : Kn.Has(ys, y, _); g), +d => +e2 => +p => +q => eq.gives(x, y, r, Kn.Sum(ks, ss), v, d, e2, p, q))
    case False{}:
      Unit{}

def eq(a: Kn.Fact, b: Kn.Fact, +x: U32, +y: U32, +r: U32, +ss: Us(), h: Kn.Is(a, x, ss), g: Kn.Is(b, y, ss), +v: {r == Me.Bit(U32.is_eq(x, y)) : U32}) -> Kn.Is(Kn.Op.same(Sh.Bin.eq{}, a, b), r, ss):
  match a b:
    case Kn.Fact.none{} _:
      Unit{}
    case Kn.Fact.one{_, _} Kn.Fact.none{}:
      Unit{}
    case Kn.Fact.one{+ks, +xs} Kn.Fact.one{+js, +ys}:
      eq.if(Kn.Equals(ks, js), ks, xs, js, ys, x, y, r, ss, {==}, h, g, v)

def ne.gives(+x: U32, +y: U32, +r: U32, +s: U32, +v: {r == Me.Bit(Bool.not(U32.is_eq(x, y))) : U32}, +d: U32, +e: U32, +p: {x == U32.add(s, d) : U32}, +q: {y == U32.add(s, e) : U32}) -> Gives(Sh.Bin.ne{}, d, e, r, 0):
  (Me.Bit(Bool.not(U32.is_eq(d, e))), ({==}, Equal.trans(U32, r, Me.Bit(Bool.not(U32.is_eq(d, e))), U32.add(0, Me.Bit(Bool.not(U32.is_eq(d, e)))), (%is_eq.move(s, d, e) : {r == Me.Bit(Bool.not(_)) : U32}; %p : {r == Me.Bit(Bool.not(U32.is_eq(_, U32.add(s, e)))) : U32}; %q : {r == Me.Bit(Bool.not(U32.is_eq(x, _))) : U32}; v),
    Equal.sym(U32, U32.add(0, Me.Bit(Bool.not(U32.is_eq(d, e)))), Me.Bit(Bool.not(U32.is_eq(d, e))), G.zero.l(Me.Bit(Bool.not(U32.is_eq(d, e))))))))

def ne.if(z: Bool, +ks: Us(), +xs: Us(), +js: Us(), +ys: Us(), +x: U32, +y: U32, +r: U32, +ss: Us(), +w: {Kn.Equals(ks, js) == z : Bool}, h: Kn.Has(xs, x, Kn.Sum(ks, ss)), g: Kn.Has(ys, y, Kn.Sum(js, ss)), +v: {r == Me.Bit(Bool.not(U32.is_eq(x, y))) : U32}) ->
  Kn.Is(Bool.pick(Kn.Fact, z, Kn.Fact.one{Nil{}, Kn.Op.all(Sh.Bin.ne{}, xs, ys)}, Kn.Fact.none{}), r, ss):
  match z:
    case True{}:
      +e = {equals(ks, js, w) : {ks == js : Us()}}
      all.has(Sh.Bin.ne{}, xs, ys, x, Kn.Sum(ks, ss), y, Kn.Sum(ks, ss), r, 0, h, (%Equal.cong(Us(), U32, u => Kn.Sum(u, ss), js, ks, Equal.sym(Us(), ks, js, e)) : Kn.Has(ys, y, _); g), +d => +e2 => +p => +q => ne.gives(x, y, r, Kn.Sum(ks, ss), v, d, e2, p, q))
    case False{}:
      Unit{}

def ne(a: Kn.Fact, b: Kn.Fact, +x: U32, +y: U32, +r: U32, +ss: Us(), h: Kn.Is(a, x, ss), g: Kn.Is(b, y, ss), +v: {r == Me.Bit(Bool.not(U32.is_eq(x, y))) : U32}) -> Kn.Is(Kn.Op.same(Sh.Bin.ne{}, a, b), r, ss):
  match a b:
    case Kn.Fact.none{} _:
      Unit{}
    case Kn.Fact.one{_, _} Kn.Fact.none{}:
      Unit{}
    case Kn.Fact.one{+ks, +xs} Kn.Fact.one{+js, +ys}:
      ne.if(Kn.Equals(ks, js), ks, xs, js, ys, x, y, r, ss, {==}, h, g, v)

def bit.has(b: Bool) -> Kn.Has([0, 1], Me.Bit(b), 0):
  match b:
    case True{}:
      Inr{Inl{{==}}}
    case False{}:
      Inl{{==}}

def or.bit(f: Kn.Fact, +b: Bool, +r: U32, +ss: Us(), +v: {r == Me.Bit(b) : U32}, h: Kn.Is(f, r, ss)) -> Kn.Is(Kn.Op.or.bit(f), r, ss):
  match f:
    case Kn.Fact.none{}:
      %Equal.sym(U32, r, Me.Bit(b), v) : Kn.Has([0, 1], _, 0)
      bit.has(b)
    case Kn.Fact.one{_, _}:
      h

def is_zero.one(+x: U32, +d: U32, +z: Yes(U32.is_eq(d, 0)), h: Kn.Has([d], x, 0)) -> {x == 0 : U32}:
  match h:
    case Inl{+e}:
      Equal.trans(U32, x, d, 0, zero.at(x, d, e), Q.eq.of(d, 0, z))
    case Inr{n}:
      Empty.absurd({x == 0 : U32}, n)

def is_zero(f: Kn.Fact, +x: U32, +ss: Us(), +z: Yes(Kn.Fact.is_zero(f)), h: Kn.Is(f, x, ss)) -> {x == 0 : U32}:
  match f:
    case Kn.Fact.none{}:
      K.ff({x == 0 : U32}, z)
    case Kn.Fact.one{Con{_, _}, _}:
      K.ff({x == 0 : U32}, z)
    case Kn.Fact.one{Nil{}, Nil{}}:
      K.ff({x == 0 : U32}, z)
    case Kn.Fact.one{Nil{}, Con{_, Con{_, _}}}:
      K.ff({x == 0 : U32}, z)
    case Kn.Fact.one{Nil{}, Con{+d, Nil{}}}:
      is_zero.one(x, d, z, h)

def and.at(+a: Kn.Fact, +b: Kn.Fact, +x: U32, +y: U32, +r: U32, +ss: Us(), +v: {r == U32.and(x, y) : U32}, +h: Kn.Is(a, x, ss), +g: Kn.Is(b, y, ss), o: Either<&2, &2, Yes(Kn.Fact.is_zero(a)), Yes(Kn.Fact.is_zero(b))>) -> {r == U32.add(0, 0) : U32}:
  match o:
    case Inl{+z}:
      Equal.trans(U32, r, U32.and(0, y), 0, (%is_zero(a, x, ss, z, h) : {r == U32.and(_, y) : U32}; v), Wt.zero.and(y))
    case Inr{+z}:
      Equal.trans(U32, r, U32.and(x, 0), 0, (%is_zero(b, y, ss, z, g) : {r == U32.and(x, _) : U32}; v), Hf.u32.and.zero(x))

def and.if(z: Bool, +a: Kn.Fact, +b: Kn.Fact, +x: U32, +y: U32, +r: U32, +ss: Us(), +w: {Bool.or(Kn.Fact.is_zero(a), Kn.Fact.is_zero(b)) == z : Bool}, +v: {Me.Bin.eval(Sh.Bin.and{}, x, y) == Some{r} : Mu()}, +h: Kn.Is(a, x, ss), +g: Kn.Is(b, y, ss)) ->
  Kn.Is(Bool.pick(Kn.Fact, z, Kn.Fact.one{Nil{}, [0]}, Kn.Op.plain(Sh.Bin.and{}, a, b)), r, ss):
  match z:
    case True{}:
      Inl{and.at(a, b, x, y, r, ss, Equal.sym(U32, U32.and(x, y), r, K.some.inj(U32, U32.and(x, y), r, v)), h, g, or.of(Kn.Fact.is_zero(a), Kn.Fact.is_zero(b), w))}
    case False{}:
      plain(Sh.Bin.and{}, a, b, x, y, r, ss, h, g, v)

def back(+a: U32, +r: U32, +v: {Some{a} == Some{r} : Mu()}) -> {r == a : U32}:
  Equal.sym(U32, a, r, K.some.inj(U32, a, r, v))

def bin(o: Sh.Bin, +a: Kn.Fact, +b: Kn.Fact, +x: U32, +y: U32, +r: U32, +ss: Us(), +h: Kn.Is(a, x, ss), +g: Kn.Is(b, y, ss), +v: {Me.Bin.eval(o, x, y) == Some{r} : Mu()}) -> Kn.Is(Kn.Op.known(o, a, b), r, ss):
  match o:
    case Sh.Bin.add{}:
      add(a, b, x, y, r, ss, h, g, back(U32.add(x, y), r, v))
    case Sh.Bin.sub{}:
      sub(a, b, x, y, r, ss, h, g, back(U32.sub(x, y), r, v))
    case Sh.Bin.and{}:
      and.if(Bool.or(Kn.Fact.is_zero(a), Kn.Fact.is_zero(b)), a, b, x, y, r, ss, {==}, v, h, g)
    case Sh.Bin.eq{}:
      or.bit(Kn.Op.same(Sh.Bin.eq{}, a, b), U32.is_eq(x, y), r, ss, back(Me.Bit(U32.is_eq(x, y)), r, v), eq(a, b, x, y, r, ss, h, g, back(Me.Bit(U32.is_eq(x, y)), r, v)))
    case Sh.Bin.ne{}:
      or.bit(Kn.Op.same(Sh.Bin.ne{}, a, b), U32.is_ne(x, y), r, ss, back(Me.Bit(U32.is_ne(x, y)), r, v), ne(a, b, x, y, r, ss, h, g, back(Me.Bit(U32.is_ne(x, y)), r, v)))
    case Sh.Bin.lt{}:
      or.bit(Kn.Op.plain(Sh.Bin.lt{}, a, b), U32.is_lt(x, y), r, ss, back(Me.Bit(U32.is_lt(x, y)), r, v), plain(Sh.Bin.lt{}, a, b, x, y, r, ss, h, g, v))
    case Sh.Bin.ge{}:
      or.bit(Kn.Op.plain(Sh.Bin.ge{}, a, b), U32.is_ge(x, y), r, ss, back(Me.Bit(U32.is_ge(x, y)), r, v), plain(Sh.Bin.ge{}, a, b, x, y, r, ss, h, g, v))
    case Sh.Bin.mul{}:
      plain(Sh.Bin.mul{}, a, b, x, y, r, ss, h, g, v)
    case Sh.Bin.div{}:
      plain(Sh.Bin.div{}, a, b, x, y, r, ss, h, g, v)
    case Sh.Bin.mod{}:
      plain(Sh.Bin.mod{}, a, b, x, y, r, ss, h, g, v)
    case Sh.Bin.or{}:
      plain(Sh.Bin.or{}, a, b, x, y, r, ss, h, g, v)
    case Sh.Bin.xor{}:
      plain(Sh.Bin.xor{}, a, b, x, y, r, ss, h, g, v)
    case Sh.Bin.shl{}:
      plain(Sh.Bin.shl{}, a, b, x, y, r, ss, h, g, v)
    case Sh.Bin.shr{}:
      plain(Sh.Bin.shr{}, a, b, x, y, r, ss, h, g, v)

def all.ones(ds: Us(), +x: U32, h: Kn.Has(ds, x, 0)) -> Kn.Has(Kn.All.ones(ds), Me.Ones(x), 0):
  match ds h:
    case Nil{} n:
      n
    case Con{+d, +rest} Inl{+e}:
      Inl{(%Equal.sym(U32, x, d, zero.at(x, d, e)) : {Me.Ones(_) == U32.add(0, Me.Ones(d)) : U32}; Equal.sym(U32, U32.add(0, Me.Ones(d)), Me.Ones(d), G.zero.l(Me.Ones(d))))}
    case Con{+d, +rest} Inr{g}:
      Inr{all.ones(rest, x, g)}

def ones(f: Kn.Fact, +x: U32, +ss: Us(), h: Kn.Is(f, x, ss)) -> Kn.Is(Kn.Fact.ones(f), Me.Ones(x), ss):
  match f:
    case Kn.Fact.none{}:
      Unit{}
    case Kn.Fact.one{Con{_, _}, _}:
      Unit{}
    case Kn.Fact.one{Nil{}, +ds}:
      all.ones(ds, x, h)

# Rules
# -----

def bin.of(o: Sh.Bin) -> {Kn.Bin.of(Kn.Bin.no(o)) == o : Sh.Bin}:
  match o:
    case Sh.Bin.add{}:
      {==}
    case Sh.Bin.sub{}:
      {==}
    case Sh.Bin.mul{}:
      {==}
    case Sh.Bin.div{}:
      {==}
    case Sh.Bin.mod{}:
      {==}
    case Sh.Bin.and{}:
      {==}
    case Sh.Bin.or{}:
      {==}
    case Sh.Bin.xor{}:
      {==}
    case Sh.Bin.shl{}:
      {==}
    case Sh.Bin.shr{}:
      {==}
    case Sh.Bin.eq{}:
      {==}
    case Sh.Bin.ne{}:
      {==}
    case Sh.Bin.lt{}:
      {==}
    case Sh.Bin.ge{}:
      {==}

def rule.if(z: Bool, +m: U32, +o: Sh.Bin, +as: Us(), +a: U32, +bs: Us(), +b: U32, +zs: Us(), +w: U32, +ks: Us(), +d: U32, +js: Us(), +e: U32, +g: Kn.Fact, +x: U32, +y: U32, +r: U32, +ss: Us(),
  +q: {Bool.and(Bool.and(U32.is_eq(m, Kn.Bin.no(o)), Bool.and(U32.is_eq(a, d), U32.is_eq(b, e))), Bool.and(Kn.Equals(as, ks), Kn.Equals(bs, js))) == z : Bool}, +p: {x == U32.add(Kn.Sum(ks, ss), d) : U32}, +p2: {y == U32.add(Kn.Sum(js, ss), e) : U32}, +v: {Me.Bin.eval(o, x, y) == Some{r} : Mu()},
  +u: {Me.Bin.eval(Kn.Bin.of(m), U32.add(Kn.Sum(as, ss), a), U32.add(Kn.Sum(bs, ss), b)) == Some{U32.add(Kn.Sum(zs, ss), w)} : Mu()}, h: Kn.Is(g, r, ss)) -> Kn.Is(Bool.pick(Kn.Fact, z, Kn.Fact.one{zs, [w]}, g), r, ss):
  match z:
    case True{}:
      +l = K.and.l(Bool.and(U32.is_eq(m, Kn.Bin.no(o)), Bool.and(U32.is_eq(a, d), U32.is_eq(b, e))), Bool.and(Kn.Equals(as, ks), Kn.Equals(bs, js)), q)
      +l2 = K.and.r(U32.is_eq(m, Kn.Bin.no(o)), Bool.and(U32.is_eq(a, d), U32.is_eq(b, e)), l)
      +k = K.and.r(Bool.and(U32.is_eq(m, Kn.Bin.no(o)), Bool.and(U32.is_eq(a, d), U32.is_eq(b, e))), Bool.and(Kn.Equals(as, ks), Kn.Equals(bs, js)), q)
      Inl{K.some.inj(U32, r, U32.add(Kn.Sum(zs, ss), w), Equal.trans(Mu(), Some{r}, Me.Bin.eval(o, x, y), Some{U32.add(Kn.Sum(zs, ss), w)}, Equal.sym(Mu(), Me.Bin.eval(o, x, y), Some{r}, v),
        (%Equal.sym(U32, x, U32.add(Kn.Sum(ks, ss), d), p) : {Me.Bin.eval(o, _, y) == Some{U32.add(Kn.Sum(zs, ss), w)} : Mu()};
          %Equal.sym(U32, y, U32.add(Kn.Sum(js, ss), e), p2) : {Me.Bin.eval(o, U32.add(Kn.Sum(ks, ss), d), _) == Some{U32.add(Kn.Sum(zs, ss), w)} : Mu()};
          %equals(as, ks, K.and.l(Kn.Equals(as, ks), Kn.Equals(bs, js), k)) : {Me.Bin.eval(o, U32.add(Kn.Sum(_, ss), d), U32.add(Kn.Sum(js, ss), e)) == Some{U32.add(Kn.Sum(zs, ss), w)} : Mu()};
          %equals(bs, js, K.and.r(Kn.Equals(as, ks), Kn.Equals(bs, js), k)) : {Me.Bin.eval(o, U32.add(Kn.Sum(as, ss), d), U32.add(Kn.Sum(_, ss), e)) == Some{U32.add(Kn.Sum(zs, ss), w)} : Mu()};
          %Q.eq.of(a, d, K.and.l(U32.is_eq(a, d), U32.is_eq(b, e), l2)) : {Me.Bin.eval(o, U32.add(Kn.Sum(as, ss), _), U32.add(Kn.Sum(bs, ss), e)) == Some{U32.add(Kn.Sum(zs, ss), w)} : Mu()};
          %Q.eq.of(b, e, K.and.r(U32.is_eq(a, d), U32.is_eq(b, e), l2)) : {Me.Bin.eval(o, U32.add(Kn.Sum(as, ss), a), U32.add(Kn.Sum(bs, ss), _)) == Some{U32.add(Kn.Sum(zs, ss), w)} : Mu()};
          %bin.of(o) : {Me.Bin.eval(_, U32.add(Kn.Sum(as, ss), a), U32.add(Kn.Sum(bs, ss), b)) == Some{U32.add(Kn.Sum(zs, ss), w)} : Mu()};
          %Q.eq.of(m, Kn.Bin.no(o), K.and.l(U32.is_eq(m, Kn.Bin.no(o)), Bool.and(U32.is_eq(a, d), U32.is_eq(b, e)), l)) : {Me.Bin.eval(Kn.Bin.of(_), U32.add(Kn.Sum(as, ss), a), U32.add(Kn.Sum(bs, ss), b)) == Some{U32.add(Kn.Sum(zs, ss), w)} : Mu()};
          u)))}
    case False{}:
      h

def rule.at(rs: List<&2, Kn.Rule>, +o: Sh.Bin, +ks: Us(), +d: U32, +js: Us(), +e: U32, +x: U32, +y: U32, +r: U32, +ss: Us(), +p: {x == U32.add(Kn.Sum(ks, ss), d) : U32}, +p2: {y == U32.add(Kn.Sum(js, ss), e) : U32}, +v: {Me.Bin.eval(o, x, y) == Some{r} : Mu()}, h: Kn.Rules.hold(rs, ss)) ->
  Kn.Is(Kn.Rules.at(rs, Kn.Bin.no(o), ks, d, js, e), r, ss):
  match rs h:
    case Nil{} _:
      Unit{}
    case Con{Kn.Rule{+m, +as, +a, +bs, +b, +zs, +w}, +rest} Tuple{+u, more}:
      rule.if(Bool.and(Bool.and(U32.is_eq(m, Kn.Bin.no(o)), Bool.and(U32.is_eq(a, d), U32.is_eq(b, e))), Bool.and(Kn.Equals(as, ks), Kn.Equals(bs, js))), m, o, as, a, bs, b, zs, w, ks, d, js, e, Kn.Rules.at(rest, Kn.Bin.no(o), ks, d, js, e), x, y, r, ss, {==}, p, p2, v, u,
        rule.at(rest, o, ks, d, js, e, x, y, r, ss, p, p2, v, more))

def one(+x: U32, +d: U32, +s: U32, h: Kn.Has([d], x, s)) -> {x == U32.add(s, d) : U32}:
  match h:
    case Inl{e}:
      e
    case Inr{n}:
      Empty.absurd({x == U32.add(s, d) : U32}, n)

def rule(a: Kn.Fact, b: Kn.Fact, +rs: List<&2, Kn.Rule>, +o: Sh.Bin, +x: U32, +y: U32, +r: U32, +ss: Us(), h: Kn.Is(a, x, ss), g: Kn.Is(b, y, ss), +v: {Me.Bin.eval(o, x, y) == Some{r} : Mu()}, w: Kn.Rules.hold(rs, ss)) -> Kn.Is(Kn.Rules.find(rs, Kn.Bin.no(o), a, b), r, ss):
  match a b:
    case Kn.Fact.none{} _:
      Unit{}
    case Kn.Fact.one{_, Nil{}} _:
      Unit{}
    case Kn.Fact.one{_, Con{_, Con{_, _}}} _:
      Unit{}
    case Kn.Fact.one{_, Con{_, Nil{}}} Kn.Fact.none{}:
      Unit{}
    case Kn.Fact.one{_, Con{_, Nil{}}} Kn.Fact.one{_, Nil{}}:
      Unit{}
    case Kn.Fact.one{_, Con{_, Nil{}}} Kn.Fact.one{_, Con{_, Con{_, _}}}:
      Unit{}
    case Kn.Fact.one{+ks, Con{+d, Nil{}}} Kn.Fact.one{+js, Con{+e, Nil{}}}:
      rule.at(rs, o, ks, d, js, e, x, y, r, ss, one(x, d, Kn.Sum(ks, ss), h), one(y, e, Kn.Sum(js, ss), g), v, w)

def first(f: Kn.Fact, +g: Kn.Fact, +r: U32, +ss: Us(), h: Kn.Is(f, r, ss), k: Kn.Is(g, r, ss)) -> Kn.Is(Kn.Fact.first(f, g), r, ss):
  match f:
    case Kn.Fact.none{}:
      k
    case Kn.Fact.one{_, _}:
      h

def side(sd: Kn.Side, +m: Mm.Buffers, +o: Sh.Bin, +a: Kn.Fact, +b: Kn.Fact, +x: U32, +y: U32, +r: U32, +ss: Us(), +h: Kn.Is(a, x, ss), +g: Kn.Is(b, y, ss), +v: {Me.Bin.eval(o, x, y) == Some{r} : Mu()}, w: Kn.Side.holds(sd, m, ss)) -> Kn.Is(Kn.Op.side(o, a, b, sd), r, ss):
  match sd w:
    case Kn.Side{+nz, +rs, _} Tuple{_, Tuple{z, _}}:
      first(Kn.Rules.find(rs, Kn.Bin.no(o), a, b), Kn.Op.known(o, a, b), r, ss, rule(a, b, rs, o, x, y, r, ss, h, g, v, z), bin(o, a, b, x, y, r, ss, h, g, v))

def side.nz(sd: Kn.Side, +m: Mm.Buffers, +ss: Us(), w: Kn.Side.holds(sd, m, ss)) -> Kn.Not.zero(Kn.Side.nz(sd), ss):
  match sd w:
    case Kn.Side{_, _, _} Tuple{z, _}:
      z

# Tests
# -----

def Says(t: Kn.Test, +x: U32) -> Data:
  match t:
    case Kn.Test.yes{}:
      Yes(U32.is_ne(x, 0))
    case Kn.Test.no{}:
      {U32.is_ne(x, 0) == False{} : Bool}
    case Kn.Test.both{}:
      Unit

def zeros(ds: Us(), +x: U32, +s: U32, +a: Yes(Kn.All.zero(ds)), h: Kn.Has(ds, x, s)) -> {x == U32.add(s, 0) : U32}:
  match ds h:
    case Nil{} n:
      Empty.absurd({x == U32.add(s, 0) : U32}, n)
    case Con{+d, +rest} Inl{+e}:
      at.of(x, s, d, 0, K.and.l(U32.is_eq(d, 0), Kn.All.zero(rest), a), e)
    case Con{+d, +rest} Inr{g}:
      zeros(rest, x, s, K.and.r(U32.is_eq(d, 0), Kn.All.zero(rest), a), g)

def nones(ds: Us(), +x: U32, +a: Yes(Kn.None.zero(ds)), h: Kn.Has(ds, x, 0)) -> Yes(U32.is_ne(x, 0)):
  match ds h:
    case Nil{} n:
      Empty.absurd(Yes(U32.is_ne(x, 0)), n)
    case Con{+d, +rest} Inl{+e}:
      %Equal.sym(U32, x, d, zero.at(x, d, e)) : Yes(U32.is_ne(_, 0))
      K.and.l(U32.is_ne(d, 0), Kn.None.zero(rest), a)
    case Con{+d, +rest} Inr{g}:
      nones(rest, x, K.and.r(U32.is_ne(d, 0), Kn.None.zero(rest), a), g)

def test.none(z: Bool, +ds: Us(), +x: U32, +q: {Kn.None.zero(ds) == z : Bool}, h: Kn.Has(ds, x, 0)) -> Says(Bool.pick(Kn.Test, z, Kn.Test.yes{}, Kn.Test.both{}), x):
  match z:
    case True{}:
      nones(ds, x, q, h)
    case False{}:
      Unit{}

def test.plain(z: Bool, +ds: Us(), +x: U32, +q: {Kn.All.zero(ds) == z : Bool}, h: Kn.Has(ds, x, 0)) -> Says(Bool.pick(Kn.Test, z, Kn.Test.no{}, Bool.pick(Kn.Test, Kn.None.zero(ds), Kn.Test.yes{}, Kn.Test.both{})), x):
  match z:
    case True{}:
      %Equal.sym(U32, x, U32.add(0, 0), zeros(ds, x, 0, q, h)) : {U32.is_ne(_, 0) == False{} : Bool}
      {==}
    case False{}:
      test.none(Kn.None.zero(ds), ds, x, {==}, h)

def not.zero.or(+k: U32, +j: U32, +rest: Us(), +ss: Us(), o: Either<&2, &2, Yes(U32.is_eq(k, j)), Yes(Kn.Among(rest, k))>, +x: Yes(U32.is_ne(U32.add(Kn.Sum([j], ss), 0), 0)), go: @+b: Yes(Kn.Among(rest, k)) -> Yes(U32.is_ne(U32.add(Kn.Sum([k], ss), 0), 0))) -> Yes(U32.is_ne(U32.add(Kn.Sum([k], ss), 0), 0)):
  match o:
    case Inl{+e}:
      %Equal.sym(U32, k, j, Q.eq.of(k, j, e)) : Yes(U32.is_ne(U32.add(Kn.Sum([_], ss), 0), 0))
      x
    case Inr{+b}:
      go(b)

def not.zero(nz: Us(), +k: U32, +ss: Us(), +a: Yes(Kn.Among(nz, k)), h: Kn.Not.zero(nz, ss)) -> Yes(U32.is_ne(U32.add(Kn.Sum([k], ss), 0), 0)):
  match nz:
    case Nil{}:
      K.ff(Yes(U32.is_ne(U32.add(Kn.Sum([k], ss), 0), 0)), a)
    case Con{+j, +rest}:
      (+x, more) = h
      not.zero.or(k, j, rest, ss, or.of(U32.is_eq(k, j), Kn.Among(rest, k), a), x, +b => not.zero(rest, k, ss, b, more))

def test.sym(z: Bool, +k: U32, +ds: Us(), +nz: Us(), +x: U32, +ss: Us(), +q: {Bool.and(Kn.Among(nz, k), Kn.All.zero(ds)) == z : Bool}, +n: Kn.Not.zero(nz, ss), h: Kn.Has(ds, x, Kn.Sum([k], ss))) -> Says(Bool.pick(Kn.Test, z, Kn.Test.yes{}, Kn.Test.both{}), x):
  match z:
    case True{}:
      %Equal.sym(U32, x, U32.add(Kn.Sum([k], ss), 0), zeros(ds, x, Kn.Sum([k], ss), K.and.r(Kn.Among(nz, k), Kn.All.zero(ds), q), h)) : Yes(U32.is_ne(_, 0))
      not.zero(nz, k, ss, K.and.l(Kn.Among(nz, k), Kn.All.zero(ds), q), n)
    case False{}:
      Unit{}

def test(f: Kn.Fact, +nz: Us(), +x: U32, +ss: Us(), +n: Kn.Not.zero(nz, ss), h: Kn.Is(f, x, ss)) -> Says(Kn.Fact.test(f, nz), x):
  match f:
    case Kn.Fact.none{}:
      Unit{}
    case Kn.Fact.one{Nil{}, +ds}:
      test.plain(Kn.All.zero(ds), ds, x, {==}, h)
    case Kn.Fact.one{Con{+k, Nil{}}, +ds}:
      test.sym(Bool.and(Kn.Among(nz, k), Kn.All.zero(ds)), k, ds, nz, x, ss, {==}, n, h)
    case Kn.Fact.one{Con{_, Con{_, _}}, _}:
      Unit{}

# Two facts
# ---------

def or.l.if(z: Bool, +ks: Us(), +xs: Us(), +ys: Us(), +x: U32, +ss: Us(), h: Kn.Has(xs, x, Kn.Sum(ks, ss))) -> Kn.Is(Bool.pick(Kn.Fact, z, Kn.Fact.one{ks, Kn.Join(xs, ys)}, Kn.Fact.none{}), x, ss):
  match z:
    case True{}:
      join.l(xs, ys, x, Kn.Sum(ks, ss), h)
    case False{}:
      Unit{}

def or.l(a: Kn.Fact, b: Kn.Fact, +x: U32, +ss: Us(), h: Kn.Is(a, x, ss)) -> Kn.Is(Kn.Fact.or(a, b), x, ss):
  match a b:
    case Kn.Fact.none{} _:
      Unit{}
    case Kn.Fact.one{_, _} Kn.Fact.none{}:
      Unit{}
    case Kn.Fact.one{+ks, +xs} Kn.Fact.one{+js, +ys}:
      or.l.if(Kn.Equals(ks, js), ks, xs, ys, x, ss, h)

def or.r.if(z: Bool, +ks: Us(), +js: Us(), +xs: Us(), +ys: Us(), +x: U32, +ss: Us(), +q: {Kn.Equals(ks, js) == z : Bool}, h: Kn.Has(ys, x, Kn.Sum(js, ss))) -> Kn.Is(Bool.pick(Kn.Fact, z, Kn.Fact.one{ks, Kn.Join(xs, ys)}, Kn.Fact.none{}), x, ss):
  match z:
    case True{}:
      join.r(xs, ys, x, Kn.Sum(ks, ss), (%Equal.cong(Us(), U32, u => Kn.Sum(u, ss), js, ks, Equal.sym(Us(), ks, js, equals(ks, js, q))) : Kn.Has(ys, x, _); h))
    case False{}:
      Unit{}

def or.r(a: Kn.Fact, b: Kn.Fact, +x: U32, +ss: Us(), h: Kn.Is(b, x, ss)) -> Kn.Is(Kn.Fact.or(a, b), x, ss):
  match a b:
    case Kn.Fact.none{} _:
      Unit{}
    case Kn.Fact.one{_, _} Kn.Fact.none{}:
      Unit{}
    case Kn.Fact.one{+ks, +xs} Kn.Fact.one{+js, +ys}:
      or.r.if(Kn.Equals(ks, js), ks, js, xs, ys, x, ss, {==}, h)

def none.if(z: Bool, +f: Kn.Fact, +x: U32, +ss: Us(), h: Kn.Is(f, x, ss)) -> Kn.Is(Bool.pick(Kn.Fact, z, f, Kn.Fact.none{}), x, ss):
  match z:
    case True{}:
      h
    case False{}:
      Unit{}

def pick.if(z: Bool, +a: Kn.Fact, +b: Kn.Fact, +x: U32, +y: U32, +ss: Us(), h: Kn.Is(a, x, ss), g: Kn.Is(b, y, ss)) -> Kn.Is(Kn.Fact.or(a, b), Bool.pick(U32, z, x, y), ss):
  match z:
    case True{}:
      or.l(a, b, x, ss, h)
    case False{}:
      or.r(a, b, y, ss, g)

def pick(t: Kn.Test, +c: U32, +a: Kn.Fact, +b: Kn.Fact, +x: U32, +y: U32, +ss: Us(), s: Says(t, c), h: Kn.Is(a, x, ss), g: Kn.Is(b, y, ss)) -> Kn.Is(Kn.Fact.pick(t, a, b), Me.Pick(c, x, y), ss):
  match t:
    case Kn.Test.yes{}:
      %Equal.sym(Bool, U32.is_ne(c, 0), True{}, s) : Kn.Is(a, Bool.pick(U32, _, x, y), ss)
      h
    case Kn.Test.no{}:
      %Equal.sym(Bool, U32.is_ne(c, 0), False{}, s) : Kn.Is(b, Bool.pick(U32, _, x, y), ss)
      g
    case Kn.Test.both{}:
      pick.if(U32.is_ne(c, 0), a, b, x, y, ss, h, g)
