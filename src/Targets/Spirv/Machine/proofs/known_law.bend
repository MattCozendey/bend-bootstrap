# LAW: each run of a code ends as known.bend says
# ===============================================

import Base
import ../../../../Shared/proofs/kit.bend as K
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
import ./run.bend as R
import ../../../../Shared/proofs/u32.bend as U
import ./known.bend as Kn
import ./known_facts.bend as Kf

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Vars() -> Data:
  List<&2, Kn.Var>

def Cells() -> Data:
  List<&2, Kn.Cell>

def same.some(+q: Mu(), +x: U32, +y: U32, +a: {q == Some{x} : Mu()}, +b: {q == Some{y} : Mu()}) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Mu(), Some{x}, q, Some{y}, Equal.sym(Mu(), q, Some{x}, a), b))

# Variables
# ---------

def Slot(+i: U32, +f: Kn.Fact, +vs: Us(), +ss: Us()) -> Data:
  Sigma<&2, &2, U32, +x => K.P2({Me.At(U32, vs, i, 0) == Some{x} : Mu()}, Kn.Is(f, x, ss))>

def var.get.if(z: Bool, +i: U32, +j: U32, +f: Kn.Fact, +r: Kn.Fact, +vs: Us(), +ss: Us(), +x: U32, +q: {U32.is_eq(i, j) == z : Bool}, +g: {Me.At(U32, vs, i, 0) == Some{x} : Mu()}, h: Slot(j, f, vs, ss), more: Kn.Is(r, x, ss)) -> Kn.Is(Bool.pick(Kn.Fact, z, f, r), x, ss):
  match z:
    case True{}:
      (+y, h1) = h
      (+a, b) = h1
      %same.some(Me.At(U32, vs, i, 0), y, x, (%Equal.sym(U32, i, j, Q.eq.of(i, j, q)) : {Me.At(U32, vs, _, 0) == Some{y} : Mu()}; a), g) : Kn.Is(f, _, ss)
      b
    case False{}:
      more

def var.get(xs: Vars(), +i: U32, +vs: Us(), +ss: Us(), +x: U32, +g: {Me.At(U32, vs, i, 0) == Some{x} : Mu()}, h: Kn.Vars.hold(xs, vs, ss)) -> Kn.Is(Kn.Vars.get(xs, i), x, ss):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Kn.Var{+j, +f}, +rest} Tuple{a, more}:
      var.get.if(U32.is_eq(i, j), i, j, f, Kn.Vars.get(rest, i), vs, ss, x, {==}, g, a, var.get(rest, i, vs, ss, x, g, more))

def var.set.if(z: Bool, +i: U32, +j: U32, +f: Kn.Fact, +g: Kn.Fact, +vs: Us(), +ss: Us(), +x: U32, +q: {U32.is_eq(i, j) == z : Bool}, +w: Kn.Is(g, x, ss), h: Slot(j, f, vs, ss)) -> Slot(j, Bool.pick(Kn.Fact, z, g, f), Bs.W(vs, i, x), ss):
  match z:
    case True{}:
      (+y, h1) = h
      (+a, _) = h1
      +e = Q.eq.of(i, j, q)
      (x, ((%e : {Me.At(U32, Bs.W(vs, i, x), _, 0) == Some{x} : Mu()}; Bs.with.same(vs, i, 0, x, y, (%Equal.sym(U32, i, j, e) : {Me.At(U32, vs, _, 0) == Some{y} : Mu()}; a))), w))
    case False{}:
      (+y, h1) = h
      (+a, b) = h1
      (y, (Bs.v.other(vs, i, j, x, y, q, a), b))

def var.set(xs: Vars(), +i: U32, +g: Kn.Fact, +vs: Us(), +ss: Us(), +x: U32, +w: Kn.Is(g, x, ss), h: Kn.Vars.hold(xs, vs, ss)) -> Kn.Vars.hold(Kn.Vars.set(xs, i, g), Bs.W(vs, i, x), ss):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Kn.Var{+j, +f}, +rest} Tuple{a, more}:
      (var.set.if(U32.is_eq(i, j), i, j, f, g, vs, ss, x, {==}, w, a), var.set(rest, i, g, vs, ss, x, w, more))

# Words of control
# ----------------

def Word.at(+ks: Us(), +d: U32, +f: Kn.Fact, +m: Mm.Buffers, +ss: Us()) -> Data:
  Sigma<&2, &2, U32, +x => K.P2({Me.Read(m, 0, U32.add(Kn.Sum(ks, ss), d)) == Some{x} : Mu()}, Kn.Is(f, x, ss))>

# the same place in two ways
def place(+ks: Us(), +js: Us(), +d: U32, +e: U32, +ss: Us(), +q: Yes(Kn.Equals(ks, js)), +p: Yes(U32.is_eq(d, e))) -> {U32.add(Kn.Sum(ks, ss), d) == U32.add(Kn.Sum(js, ss), e) : U32}:
  %Kf.equals(ks, js, q) : {U32.add(Kn.Sum(ks, ss), d) == U32.add(Kn.Sum(_, ss), e) : U32}
  %Q.eq.of(d, e, p) : {U32.add(Kn.Sum(ks, ss), d) == U32.add(Kn.Sum(ks, ss), _) : U32}
  {==}

def cell.at.if(z: Bool, +ks: Us(), +d: U32, +js: Us(), +e: U32, +f: Kn.Fact, +r: Kn.Fact, +m: Mm.Buffers, +ss: Us(), +x: U32, +q: {Bool.and(U32.is_eq(d, e), Kn.Equals(js, ks)) == z : Bool}, +g: {Me.Read(m, 0, U32.add(Kn.Sum(ks, ss), d)) == Some{x} : Mu()}, h: Word.at(js, e, f, m, ss), more: Kn.Is(r, x, ss)) ->
  Kn.Is(Bool.pick(Kn.Fact, z, f, r), x, ss):
  match z:
    case True{}:
      (+y, h1) = h
      (+a, b) = h1
      +pl = place(js, ks, e, d, ss, K.and.r(U32.is_eq(d, e), Kn.Equals(js, ks), q), (%Q.eq.of(d, e, K.and.l(U32.is_eq(d, e), Kn.Equals(js, ks), q)) : Yes(U32.is_eq(_, d)); Q.eq.same(d)))
      %same.some(Me.Read(m, 0, U32.add(Kn.Sum(ks, ss), d)), y, x, (%pl : {Me.Read(m, 0, _) == Some{y} : Mu()}; a), g) : Kn.Is(f, _, ss)
      b
    case False{}:
      more

def cell.at(xs: Cells(), +ks: Us(), +d: U32, +m: Mm.Buffers, +ss: Us(), +x: U32, +g: {Me.Read(m, 0, U32.add(Kn.Sum(ks, ss), d)) == Some{x} : Mu()}, h: Kn.Cells.hold(xs, m, ss)) -> Kn.Is(Kn.Cells.at(xs, ks, d), x, ss):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Kn.Cell{+js, +e, +f}, +rest} Tuple{a, more}:
      cell.at.if(Bool.and(U32.is_eq(d, e), Kn.Equals(js, ks)), ks, d, js, e, f, Kn.Cells.at(rest, ks, d), m, ss, x, {==}, g, a, cell.at(rest, ks, d, m, ss, x, g, more))

def cell.all(ds: Us(), +xs: Cells(), +ks: Us(), +i: U32, +m: Mm.Buffers, +ss: Us(), +x: U32, +g: {Me.Read(m, 0, i) == Some{x} : Mu()}, +h: Kn.Cells.hold(xs, m, ss), w: Kn.Has(ds, i, Kn.Sum(ks, ss))) -> Kn.Is(Kn.Cells.all(xs, ks, ds), x, ss):
  match ds w:
    case Nil{} n:
      Empty.absurd(Unit, n)
    case Con{+d, Nil{}} Inl{+e}:
      cell.at(xs, ks, d, m, ss, x, (%e : {Me.Read(m, 0, _) == Some{x} : Mu()}; g), h)
    case Con{+d, Nil{}} Inr{n}:
      Empty.absurd(Kn.Is(Kn.Cells.at(xs, ks, d), x, ss), n)
    case Con{+d, Con{+d2, +rest}} Inl{+e}:
      Kf.or.l(Kn.Cells.at(xs, ks, d), Kn.Cells.all(xs, ks, Con{d2, rest}), x, ss, cell.at(xs, ks, d, m, ss, x, (%e : {Me.Read(m, 0, _) == Some{x} : Mu()}; g), h))
    case Con{+d, Con{+d2, +rest}} Inr{b}:
      Kf.or.r(Kn.Cells.at(xs, ks, d), Kn.Cells.all(xs, ks, Con{d2, rest}), x, ss, cell.all(Con{d2, rest}, xs, ks, i, m, ss, x, g, h, b))

def cell.get(i: Kn.Fact, +xs: Cells(), +j: U32, +m: Mm.Buffers, +ss: Us(), +x: U32, +g: {Me.Read(m, 0, j) == Some{x} : Mu()}, +h: Kn.Cells.hold(xs, m, ss), w: Kn.Is(i, j, ss)) -> Kn.Is(Kn.Cells.get(xs, i), x, ss):
  match i:
    case Kn.Fact.none{}:
      Unit{}
    case Kn.Fact.one{+ks, +ds}:
      cell.all(ds, xs, ks, j, m, ss, x, g, h, w)

# A write
# -------

def not.eq(b: Bool, h: Yes(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def nat.lt.zero(p: Nat, h: Yes(Nat.is_lt(1n+p, 1n))) -> {False{} == True{} : Bool}:
  match p:
    case 0n:
      h
    case 1n+_:
      h

def nat.zero.no(e: Nat, h: Yes(Nat.is_lt(e, 0n))) -> {False{} == True{} : Bool}:
  match e:
    case 0n:
      h
    case 1n+_:
      h

def nat.up(+p: Nat, +o: Nat, h: Either<&2, &2, {p == o : Nat}, Yes(Nat.is_lt(p, o))>) -> Either<&2, &2, {1n+p == 1n+o : Nat}, Yes(Nat.is_lt(1n+p, 1n+o))>:
  match h:
    case Inl{+e}:
      Inl{Equal.cong(Nat, Nat, z => 1n+z, p, o, e)}
    case Inr{+e}:
      Inr{e}

def nat.lt.or(a: Nat, n: Nat, h: Yes(Nat.is_lt(a, 1n+n))) -> Either<&2, &2, {a == n : Nat}, Yes(Nat.is_lt(a, n))>:
  match a n:
    case 0n 0n:
      Inl{{==}}
    case 0n 1n+(_):
      Inr{{==}}
    case 1n+(+p) 0n:
      K.ff(Either<&2, &2, {1n+p == 0n : Nat}, Yes(Nat.is_lt(1n+p, 0n))>, (nat.lt.zero(p, h)))
    case 1n+(+p) 1n+(+o):
      nat.up(p, o, nat.lt.or(p, o, h))

def row.or(+a: U32, +b: U32, +d: U32, +e: Nat, +p: Nat, h: Either<&2, &2, {e == p : Nat}, Yes(Nat.is_lt(e, p))>, +n: {U32.is_eq(U32.add(b, U32.from_nat(p)), U32.add(a, d)) == False{} : Bool}, go: @+g: Yes(Nat.is_lt(e, p)) -> {U32.is_eq(U32.add(b, U32.from_nat(e)), U32.add(a, d)) == False{} : Bool}) ->
  {U32.is_eq(U32.add(b, U32.from_nat(e)), U32.add(a, d)) == False{} : Bool}:
  match h:
    case Inl{+q}:
      %Equal.sym(Nat, e, p, q) : {U32.is_eq(U32.add(b, U32.from_nat(_)), U32.add(a, d)) == False{} : Bool}
      n
    case Inr{+g}:
      go(g)

def all.or(+a: U32, +b: U32, +d: Nat, +e: Nat, +p: Nat, h: Either<&2, &2, {d == p : Nat}, Yes(Nat.is_lt(d, p))>, +n: {U32.is_eq(U32.add(b, U32.from_nat(e)), U32.add(a, U32.from_nat(p))) == False{} : Bool}, go: @+g: Yes(Nat.is_lt(d, p)) -> {U32.is_eq(U32.add(b, U32.from_nat(e)), U32.add(a, U32.from_nat(d))) == False{} : Bool}) ->
  {U32.is_eq(U32.add(b, U32.from_nat(e)), U32.add(a, U32.from_nat(d))) == False{} : Bool}:
  match h:
    case Inl{+q}:
      %Equal.sym(Nat, d, p, q) : {U32.is_eq(U32.add(b, U32.from_nat(e)), U32.add(a, U32.from_nat(_))) == False{} : Bool}
      n
    case Inr{+g}:
      go(g)

def row.not(k: Nat, +a: U32, +b: U32, +d: U32, +e: Nat, +o: Yes(Kn.Apart.row(a, b, d, k)), +l: Yes(Nat.is_lt(e, k))) -> {U32.is_eq(U32.add(b, U32.from_nat(e)), U32.add(a, d)) == False{} : Bool}:
  match k:
    case 0n:
      K.ff({U32.is_eq(U32.add(b, U32.from_nat(e)), U32.add(a, d)) == False{} : Bool}, nat.zero.no(e, l))
    case 1n+(+p):
      row.or(a, b, d, e, p, nat.lt.or(e, p, l), not.eq(U32.is_eq(U32.add(b, U32.from_nat(p)), U32.add(a, d)), K.and.l(Bool.not(U32.is_eq(U32.add(b, U32.from_nat(p)), U32.add(a, d))), Kn.Apart.row(a, b, d, p), o)),
        +g => row.not(p, a, b, d, e, K.and.r(Bool.not(U32.is_eq(U32.add(b, U32.from_nat(p)), U32.add(a, d))), Kn.Apart.row(a, b, d, p), o), g))

def all.not(n: Nat, +a: U32, +b: U32, +d: Nat, +k: Nat, +e: Nat, +o: Yes(Kn.Apart.all(a, b, n, k)), +l: Yes(Nat.is_lt(d, n)), +g: Yes(Nat.is_lt(e, k))) -> {U32.is_eq(U32.add(b, U32.from_nat(e)), U32.add(a, U32.from_nat(d))) == False{} : Bool}:
  match n:
    case 0n:
      K.ff({U32.is_eq(U32.add(b, U32.from_nat(e)), U32.add(a, U32.from_nat(d))) == False{} : Bool}, nat.zero.no(d, l))
    case 1n+(+p):
      all.or(a, b, d, e, p, nat.lt.or(d, p, l), row.not(k, a, b, U32.from_nat(p), e, K.and.l(Kn.Apart.row(a, b, U32.from_nat(p), k), Kn.Apart.all(a, b, p, k), o), g),
        +w => all.not(p, a, b, d, k, e, K.and.r(Kn.Apart.row(a, b, U32.from_nat(p), k), Kn.Apart.all(a, b, p, k), o), w, g))

# two words that are far from one another, by numbers of 32 bits
def far.words(+a: U32, +b: U32, +n: U32, +k: U32, +d: U32, +e: U32, +o: Yes(Kn.Apart.all(a, b, U32.to_nat(n), U32.to_nat(k))), +l: Yes(U32.is_lt(d, n)), +g: Yes(U32.is_lt(e, k))) -> {U32.is_eq(U32.add(b, e), U32.add(a, d)) == False{} : Bool}:
  %U.back(e) : {U32.is_eq(U32.add(b, _), U32.add(a, d)) == False{} : Bool}
  %U.back(d) : {U32.is_eq(U32.add(b, U32.from_nat(U32.to_nat(e))), U32.add(a, _)) == False{} : Bool}
  all.not(U32.to_nat(n), a, b, U32.to_nat(d), U32.to_nat(k), U32.to_nat(e), o, Q.lt.nat(d, n, l), Q.lt.nat(e, k, g))

# no word of ds after ks is the word e after js
def Never(+ks: Us(), ds: Us(), +js: Us(), +e: U32, +ss: Us()) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{+d, rest}:
      K.P2({U32.is_eq(U32.add(Kn.Sum(js, ss), e), U32.add(Kn.Sum(ks, ss), d)) == False{} : Bool}, Never(ks, rest, js, e, ss))

def never.has(ds: Us(), +ks: Us(), +js: Us(), +e: U32, +ss: Us(), +i: U32, n: Never(ks, ds, js, e, ss), h: Kn.Has(ds, i, Kn.Sum(ks, ss))) -> {U32.is_eq(U32.add(Kn.Sum(js, ss), e), i) == False{} : Bool}:
  match ds n h:
    case Nil{} _ m:
      Empty.absurd({U32.is_eq(U32.add(Kn.Sum(js, ss), e), i) == False{} : Bool}, m)
    case Con{+d, +rest} Tuple{+a, _} Inl{+q}:
      %Equal.sym(U32, i, U32.add(Kn.Sum(ks, ss), d), q) : {U32.is_eq(U32.add(Kn.Sum(js, ss), e), _) == False{} : Bool}
      a
    case Con{+d, +rest} Tuple{_, b} Inr{m}:
      never.has(rest, ks, js, e, ss, i, b, m)

def never.far(ds: Us(), +ks: Us(), +js: Us(), +n: U32, +k: U32, +e: U32, +ss: Us(), +o: Yes(Kn.Apart.all(Kn.Sum(ks, ss), Kn.Sum(js, ss), U32.to_nat(n), U32.to_nat(k))), +l: Yes(Kn.All.below(ds, n)), +g: Yes(U32.is_lt(e, k))) -> Never(ks, ds, js, e, ss):
  match ds:
    case Nil{}:
      Unit{}
    case Con{+d, +rest}:
      (far.words(Kn.Sum(ks, ss), Kn.Sum(js, ss), n, k, d, e, o, K.and.l(U32.is_lt(d, n), Kn.All.below(rest, n), l), g), never.far(rest, ks, js, n, k, e, ss, o, K.and.r(U32.is_lt(d, n), Kn.All.below(rest, n), l), g))

def never.one(+as: Us(), +n: U32, +bs: Us(), +k: U32, +ks: Us(), +ds: Us(), +js: Us(), +e: U32, +ss: Us(), +o: Yes(Kn.Apart.all(Kn.Sum(as, ss), Kn.Sum(bs, ss), U32.to_nat(n), U32.to_nat(k))), +h: Yes(Bool.and(Bool.and(Kn.Equals(as, ks), Kn.All.below(ds, n)), Bool.and(Kn.Equals(bs, js), U32.is_lt(e, k))))) -> Never(ks, ds, js, e, ss):
  +p = K.and.l(Bool.and(Kn.Equals(as, ks), Kn.All.below(ds, n)), Bool.and(Kn.Equals(bs, js), U32.is_lt(e, k)), h)
  +q = K.and.r(Bool.and(Kn.Equals(as, ks), Kn.All.below(ds, n)), Bool.and(Kn.Equals(bs, js), U32.is_lt(e, k)), h)
  %Kf.equals(as, ks, K.and.l(Kn.Equals(as, ks), Kn.All.below(ds, n), p)) : Never(_, ds, js, e, ss)
  %Kf.equals(bs, js, K.and.l(Kn.Equals(bs, js), U32.is_lt(e, k), q)) : Never(as, ds, _, e, ss)
  never.far(ds, as, bs, n, k, e, ss, o, K.and.r(Kn.Equals(as, ks), Kn.All.below(ds, n), p), K.and.r(Kn.Equals(bs, js), U32.is_lt(e, k), q))

def never.or(+as: Us(), +n: U32, +bs: Us(), +k: U32, +rest: List<&2, Kn.Far>, +ks: Us(), +ds: Us(), +js: Us(), +e: U32, +ss: Us(), +o: Yes(Kn.Apart.all(Kn.Sum(as, ss), Kn.Sum(bs, ss), U32.to_nat(n), U32.to_nat(k))),
  h: Either<&2, &2, Yes(Bool.and(Bool.and(Kn.Equals(as, ks), Kn.All.below(ds, n)), Bool.and(Kn.Equals(bs, js), U32.is_lt(e, k)))), Yes(Kn.Fars.say(rest, ks, ds, js, e))>, go: @+g: Yes(Kn.Fars.say(rest, ks, ds, js, e)) -> Never(ks, ds, js, e, ss)) -> Never(ks, ds, js, e, ss):
  match h:
    case Inl{+a}:
      never.one(as, n, bs, k, ks, ds, js, e, ss, o, a)
    case Inr{+g}:
      go(g)

def never.say(fs: List<&2, Kn.Far>, +ks: Us(), +ds: Us(), +js: Us(), +e: U32, +ss: Us(), +h: Yes(Kn.Fars.say(fs, ks, ds, js, e)), f: Kn.Fars.hold(fs, ss)) -> Never(ks, ds, js, e, ss):
  match fs f:
    case Nil{} _:
      K.ff(Never(ks, ds, js, e, ss), h)
    case Con{Kn.Far{+as, +n, +bs, +k}, +rest} Tuple{+o, more}:
      never.or(as, n, bs, k, rest, ks, ds, js, e, ss, o, Kf.or.of(Bool.and(Bool.and(Kn.Equals(as, ks), Kn.All.below(ds, n)), Bool.and(Kn.Equals(bs, js), U32.is_lt(e, k))), Kn.Fars.say(rest, ks, ds, js, e), h), +g => never.say(rest, ks, ds, js, e, ss, g, more))

def or.no(a: Bool, b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> K.P2({a == False{} : Bool}, {b == False{} : Bool}):
  match a:
    case True{}:
      K.ft(K.P2({True{} == False{} : Bool}, {b == False{} : Bool}), h)
    case False{}:
      ({==}, h)

# after the same symbols another number is another word
def never.same(ds: Us(), +ks: Us(), +js: Us(), +e: U32, +ss: Us(), +q: Yes(Kn.Equals(ks, js)), +h: {Kn.Among(ds, e) == False{} : Bool}) -> Never(ks, ds, js, e, ss):
  match ds:
    case Nil{}:
      Unit{}
    case Con{+d, +rest}:
      +o = or.no(U32.is_eq(e, d), Kn.Among(rest, e), h)
      ((%Kf.equals(ks, js, q) : {U32.is_eq(U32.add(Kn.Sum(_, ss), e), U32.add(Kn.Sum(ks, ss), d)) == False{} : Bool}; Equal.trans(Bool, U32.is_eq(U32.add(Kn.Sum(ks, ss), e), U32.add(Kn.Sum(ks, ss), d)), U32.is_eq(e, d), False{}, Kf.is_eq.move(Kn.Sum(ks, ss), e, d), K.p2.fst({U32.is_eq(e, d) == False{} : Bool}, {Kn.Among(rest, e) == False{} : Bool}, o))),
        never.same(rest, ks, js, e, ss, q, K.p2.snd({U32.is_eq(e, d) == False{} : Bool}, {Kn.Among(rest, e) == False{} : Bool}, o)))

# the word p after a write of y to i
def Wrote(+m: Mm.Buffers, +m2: Mm.Buffers, +i: U32, +y: U32) -> Data:
  Tm.Wr(m, 0, i, y, m2)

def keep(+js: Us(), +e: U32, +f: Kn.Fact, +m: Mm.Buffers, +m2: Mm.Buffers, +i: U32, +y: U32, +ss: Us(), +w: Wrote(m, m2, i, y), +n: {U32.is_eq(U32.add(Kn.Sum(js, ss), e), i) == False{} : Bool}, h: Word.at(js, e, f, m, ss)) -> Word.at(js, e, f, m2, ss):
  (+x, h1) = h
  (+a, b) = h1
  (x, (Tm.holds.other(m, m2, i, y, U32.add(Kn.Sum(js, ss), e), x, w, n, a), b))

def none.of(+js: Us(), +e: U32, +f: Kn.Fact, +m: Mm.Buffers, +ss: Us(), h: Word.at(js, e, f, m, ss)) -> Word.at(js, e, Kn.Fact.none{}, m, ss):
  (+x, h1) = h
  (+a, _) = h1
  (x, (a, Unit{}))

# whatever the write did: y or what was there
def either(z: Bool, +js: Us(), +e: U32, +f: Kn.Fact, +g: Kn.Fact, +m: Mm.Buffers, +m2: Mm.Buffers, +i: U32, +y: U32, +ss: Us(), +w: Wrote(m, m2, i, y), +q: {U32.is_eq(U32.add(Kn.Sum(js, ss), e), i) == z : Bool}, +k: Kn.Is(g, y, ss), h: Word.at(js, e, f, m, ss)) -> Word.at(js, e, Kn.Fact.or(f, g), m2, ss):
  match z:
    case True{}:
      (y, ((%Equal.sym(U32, U32.add(Kn.Sum(js, ss), e), i, Q.eq.of(U32.add(Kn.Sum(js, ss), e), i, q)) : {Me.Read(m2, 0, _) == Some{y} : Mu()}; Tm.holds.new(m, m2, i, y, w)), Kf.or.r(f, g, y, ss, k)))
    case False{}:
      (+x, h1) = h
      (+a, b) = h1
      (x, (Tm.holds.other(m, m2, i, y, U32.add(Kn.Sum(js, ss), e), x, w, q, a), Kf.or.l(f, g, x, ss, b)))

def lost(+js: Us(), +e: U32, +f: Kn.Fact, +m: Mm.Buffers, +m2: Mm.Buffers, +i: U32, +y: U32, +ss: Us(), +w: Wrote(m, m2, i, y), h: Word.at(js, e, f, m, ss)) -> Word.at(js, e, Kn.Fact.none{}, m2, ss):
  none.of(js, e, Kn.Fact.or(f, Kn.Fact.none{}), m2, ss, either(U32.is_eq(U32.add(Kn.Sum(js, ss), e), i), js, e, f, Kn.Fact.none{}, m, m2, i, y, ss, w, {==}, Unit{}, h))

def set.far(z: Bool, +fs: List<&2, Kn.Far>, +ks: Us(), +ds: Us(), +js: Us(), +e: U32, +f: Kn.Fact, +m: Mm.Buffers, +m2: Mm.Buffers, +i: U32, +y: U32, +ss: Us(), +w: Wrote(m, m2, i, y), +q: {Kn.Fars.say(fs, ks, ds, js, e) == z : Bool}, +o: Kn.Fars.hold(fs, ss), +p: Kn.Has(ds, i, Kn.Sum(ks, ss)), h: Word.at(js, e, f, m, ss)) ->
  Word.at(js, e, Bool.pick(Kn.Fact, z, f, Kn.Fact.none{}), m2, ss):
  match z:
    case True{}:
      keep(js, e, f, m, m2, i, y, ss, w, never.has(ds, ks, js, e, ss, i, never.say(fs, ks, ds, js, e, ss, q, o), p), h)
    case False{}:
      lost(js, e, f, m, m2, i, y, ss, w, h)

def set.same(z: Bool, +ks: Us(), +ds: Us(), +js: Us(), +e: U32, +f: Kn.Fact, +g: Kn.Fact, +m: Mm.Buffers, +m2: Mm.Buffers, +i: U32, +y: U32, +ss: Us(), +w: Wrote(m, m2, i, y), +r: Yes(Kn.Equals(ks, js)), +q: {Kn.Among(ds, e) == z : Bool}, +k: Kn.Is(g, y, ss), +p: Kn.Has(ds, i, Kn.Sum(ks, ss)), h: Word.at(js, e, f, m, ss)) ->
  Word.at(js, e, Bool.pick(Kn.Fact, z, Kn.Fact.or(f, g), f), m2, ss):
  match z:
    case True{}:
      either(U32.is_eq(U32.add(Kn.Sum(js, ss), e), i), js, e, f, g, m, m2, i, y, ss, w, {==}, k, h)
    case False{}:
      keep(js, e, f, m, m2, i, y, ss, w, never.has(ds, ks, js, e, ss, i, never.same(ds, ks, js, e, ss, r, q), p), h)

def set.if(z: Bool, +fs: List<&2, Kn.Far>, +ks: Us(), +ds: Us(), +js: Us(), +e: U32, +f: Kn.Fact, +g: Kn.Fact, +m: Mm.Buffers, +m2: Mm.Buffers, +i: U32, +y: U32, +ss: Us(), +w: Wrote(m, m2, i, y), +r: {Kn.Equals(ks, js) == z : Bool}, +o: Kn.Fars.hold(fs, ss), +k: Kn.Is(g, y, ss), +p: Kn.Has(ds, i, Kn.Sum(ks, ss)), h: Word.at(js, e, f, m, ss)) ->
  Word.at(js, e, Bool.pick(Kn.Fact, z, Bool.pick(Kn.Fact, Kn.Among(ds, e), Kn.Fact.or(f, g), f), Bool.pick(Kn.Fact, Kn.Fars.say(fs, ks, ds, js, e), f, Kn.Fact.none{})), m2, ss):
  match z:
    case True{}:
      set.same(Kn.Among(ds, e), ks, ds, js, e, f, g, m, m2, i, y, ss, w, r, {==}, k, p, h)
    case False{}:
      set.far(Kn.Fars.say(fs, ks, ds, js, e), fs, ks, ds, js, e, f, m, m2, i, y, ss, w, {==}, o, p, h)

def only(+i: U32, +d: U32, +s: U32, h: Kn.Has([d], i, s)) -> {i == U32.add(s, d) : U32}:
  match h:
    case Inl{e}:
      e
    case Inr{n}:
      Empty.absurd({i == U32.add(s, d) : U32}, n)

def one.if(z: Bool, +fs: List<&2, Kn.Far>, +ks: Us(), +d: U32, +js: Us(), +e: U32, +f: Kn.Fact, +g: Kn.Fact, +m: Mm.Buffers, +m2: Mm.Buffers, +i: U32, +y: U32, +ss: Us(), +w: Wrote(m, m2, i, y), +r: {Bool.and(Kn.Equals(ks, js), U32.is_eq(e, d)) == z : Bool}, +o: Kn.Fars.hold(fs, ss), +k: Kn.Is(g, y, ss), +p: Kn.Has([d], i, Kn.Sum(ks, ss)), h: Word.at(js, e, f, m, ss)) ->
  Word.at(js, e, Bool.pick(Kn.Fact, z, g, Kn.Cell.set(fs, ks, [d], g, js, e, f)), m2, ss):
  match z:
    case True{}:
      (y, ((%Equal.trans(U32, i, U32.add(Kn.Sum(ks, ss), d), U32.add(Kn.Sum(js, ss), e), only(i, d, Kn.Sum(ks, ss), p), place(ks, js, d, e, ss, K.and.l(Kn.Equals(ks, js), U32.is_eq(e, d), r), (%Q.eq.of(e, d, K.and.r(Kn.Equals(ks, js), U32.is_eq(e, d), r)) : Yes(U32.is_eq(_, e)); Q.eq.same(e)))) : {Me.Read(m2, 0, _) == Some{y} : Mu()}; Tm.holds.new(m, m2, i, y, w)), k))
    case False{}:
      set.if(Kn.Equals(ks, js), fs, ks, [d], js, e, f, g, m, m2, i, y, ss, w, {==}, o, k, p, h)

def cell.one(ds: Us(), +fs: List<&2, Kn.Far>, +ks: Us(), +js: Us(), +e: U32, +f: Kn.Fact, +g: Kn.Fact, +m: Mm.Buffers, +m2: Mm.Buffers, +i: U32, +y: U32, +ss: Us(), +w: Wrote(m, m2, i, y), +o: Kn.Fars.hold(fs, ss), +k: Kn.Is(g, y, ss), +p: Kn.Has(ds, i, Kn.Sum(ks, ss)), h: Word.at(js, e, f, m, ss)) ->
  Word.at(js, e, Kn.Cell.one(fs, ks, ds, g, js, e, f), m2, ss):
  match ds:
    case Con{+d, Nil{}}:
      one.if(Bool.and(Kn.Equals(ks, js), U32.is_eq(e, d)), fs, ks, d, js, e, f, g, m, m2, i, y, ss, w, {==}, o, k, p, h)
    case Nil{}:
      set.if(Kn.Equals(ks, js), fs, ks, Nil{}, js, e, f, g, m, m2, i, y, ss, w, {==}, o, k, p, h)
    case Con{+d, Con{+d2, +rest}}:
      set.if(Kn.Equals(ks, js), fs, ks, Con{d, Con{d2, rest}}, js, e, f, g, m, m2, i, y, ss, w, {==}, o, k, p, h)

def cells.put(xs: Cells(), a: Kn.Fact, +fs: List<&2, Kn.Far>, +g: Kn.Fact, +m: Mm.Buffers, +m2: Mm.Buffers, +i: U32, +y: U32, +ss: Us(), +w: Wrote(m, m2, i, y), +o: Kn.Fars.hold(fs, ss), +k: Kn.Is(g, y, ss), +p: Kn.Is(a, i, ss), h: Kn.Cells.hold(xs, m, ss)) -> Kn.Cells.hold(Kn.Cells.put(fs, xs, a, g), m2, ss):
  match xs a h:
    case Nil{} _ _:
      Unit{}
    case Con{Kn.Cell{+js, +e, +f}, +rest} Kn.Fact.one{+ks, +ds} Tuple{b, more}:
      (cell.one(ds, fs, ks, js, e, f, g, m, m2, i, y, ss, w, o, k, p, b), cells.put(rest, Kn.Fact.one{ks, ds}, fs, g, m, m2, i, y, ss, w, o, k, p, more))
    case Con{Kn.Cell{+js, +e, +f}, +rest} Kn.Fact.none{} Tuple{b, more}:
      (lost(js, e, f, m, m2, i, y, ss, w, b), cells.put(rest, Kn.Fact.none{}, fs, g, m, m2, i, y, ss, w, o, k, Unit{}, more))

def cells.same(xs: Cells(), +m: Mm.Buffers, +m2: Mm.Buffers, +ss: Us(), +e: Tm.Same(m, m2, 0), h: Kn.Cells.hold(xs, m, ss)) -> Kn.Cells.hold(xs, m2, ss):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Kn.Cell{+js, +d, +f}, +rest} Tuple{Tuple{+x, Tuple{+a, b}}, more}:
      ((x, (Tm.holds.same(m, m2, U32.add(Kn.Sum(js, ss), d), x, e, a), b)), cells.same(rest, m, m2, ss, e, more))

# Words of the program
# --------------------

def Prog.at(+ks: Us(), +d: U32, +f: Kn.Fact, +m: Mm.Buffers, +ss: Us()) -> Data:
  Sigma<&2, &2, U32, +x => K.P2({Me.Read(m, 3, U32.add(Kn.Sum(ks, ss), d)) == Some{x} : Mu()}, Kn.Is(f, x, ss))>

def word.at.if(z: Bool, +ks: Us(), +d: U32, +js: Us(), +e: U32, +f: Kn.Fact, +r: Kn.Fact, +m: Mm.Buffers, +ss: Us(), +x: U32, +q: {Bool.and(U32.is_eq(d, e), Kn.Equals(js, ks)) == z : Bool}, +g: {Me.Read(m, 3, U32.add(Kn.Sum(ks, ss), d)) == Some{x} : Mu()}, h: Prog.at(js, e, f, m, ss), more: Kn.Is(r, x, ss)) ->
  Kn.Is(Bool.pick(Kn.Fact, z, f, r), x, ss):
  match z:
    case True{}:
      (+y, h1) = h
      (+a, b) = h1
      +pl = place(js, ks, e, d, ss, K.and.r(U32.is_eq(d, e), Kn.Equals(js, ks), q), (%Q.eq.of(d, e, K.and.l(U32.is_eq(d, e), Kn.Equals(js, ks), q)) : Yes(U32.is_eq(_, d)); Q.eq.same(d)))
      %same.some(Me.Read(m, 3, U32.add(Kn.Sum(ks, ss), d)), y, x, (%pl : {Me.Read(m, 3, _) == Some{y} : Mu()}; a), g) : Kn.Is(f, _, ss)
      b
    case False{}:
      more

def word.at(xs: Cells(), +ks: Us(), +d: U32, +m: Mm.Buffers, +ss: Us(), +x: U32, +g: {Me.Read(m, 3, U32.add(Kn.Sum(ks, ss), d)) == Some{x} : Mu()}, h: Kn.Words.hold(xs, m, ss)) -> Kn.Is(Kn.Cells.at(xs, ks, d), x, ss):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Kn.Cell{+js, +e, +f}, +rest} Tuple{a, more}:
      word.at.if(Bool.and(U32.is_eq(d, e), Kn.Equals(js, ks)), ks, d, js, e, f, Kn.Cells.at(rest, ks, d), m, ss, x, {==}, g, a, word.at(rest, ks, d, m, ss, x, g, more))

def word.all(ds: Us(), +xs: Cells(), +ks: Us(), +i: U32, +m: Mm.Buffers, +ss: Us(), +x: U32, +g: {Me.Read(m, 3, i) == Some{x} : Mu()}, +h: Kn.Words.hold(xs, m, ss), w: Kn.Has(ds, i, Kn.Sum(ks, ss))) -> Kn.Is(Kn.Cells.all(xs, ks, ds), x, ss):
  match ds w:
    case Nil{} n:
      Empty.absurd(Unit, n)
    case Con{+d, Nil{}} Inl{+e}:
      word.at(xs, ks, d, m, ss, x, (%e : {Me.Read(m, 3, _) == Some{x} : Mu()}; g), h)
    case Con{+d, Nil{}} Inr{n}:
      Empty.absurd(Kn.Is(Kn.Cells.at(xs, ks, d), x, ss), n)
    case Con{+d, Con{+d2, +rest}} Inl{+e}:
      Kf.or.l(Kn.Cells.at(xs, ks, d), Kn.Cells.all(xs, ks, Con{d2, rest}), x, ss, word.at(xs, ks, d, m, ss, x, (%e : {Me.Read(m, 3, _) == Some{x} : Mu()}; g), h))
    case Con{+d, Con{+d2, +rest}} Inr{b}:
      Kf.or.r(Kn.Cells.at(xs, ks, d), Kn.Cells.all(xs, ks, Con{d2, rest}), x, ss, word.all(Con{d2, rest}, xs, ks, i, m, ss, x, g, h, b))

def word.get(i: Kn.Fact, +xs: Cells(), +j: U32, +m: Mm.Buffers, +ss: Us(), +x: U32, +g: {Me.Read(m, 3, j) == Some{x} : Mu()}, +h: Kn.Words.hold(xs, m, ss), w: Kn.Is(i, j, ss)) -> Kn.Is(Kn.Cells.get(xs, i), x, ss):
  match i:
    case Kn.Fact.none{}:
      Unit{}
    case Kn.Fact.one{+ks, +ds}:
      word.all(ds, xs, ks, j, m, ss, x, g, h, w)

def words.same(xs: Cells(), +m: Mm.Buffers, +m2: Mm.Buffers, +ss: Us(), +e: Tm.Same(m, m2, 3), h: Kn.Words.hold(xs, m, ss)) -> Kn.Words.hold(xs, m2, ss):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Kn.Cell{+js, +d, +f}, +rest} Tuple{Tuple{+x, Tuple{+a, b}}, more}:
      ((x, (Equal.trans(Mu(), Me.Read(m2, 3, U32.add(Kn.Sum(js, ss), d)), Me.Read(m, 3, U32.add(Kn.Sum(js, ss), d)), Some{x}, Tm.same.read(m, m2, 3, U32.add(Kn.Sum(js, ss), d), e), a), b)), words.same(rest, m, m2, ss, e, more))

def side.words(sd: Kn.Side, +m: Mm.Buffers, +ss: Us(), w: Kn.Side.holds(sd, m, ss)) -> Kn.Words.hold(Kn.Side.words(sd), m, ss):
  match sd w:
    case Kn.Side{_, _, _} Tuple{_, Tuple{_, z}}:
      z

def side.same(sd: Kn.Side, +m: Mm.Buffers, +m2: Mm.Buffers, +ss: Us(), +e: Tm.Same(m, m2, 3), w: Kn.Side.holds(sd, m, ss)) -> Kn.Side.holds(sd, m2, ss):
  match sd w:
    case Kn.Side{_, _, +ws} Tuple{a, Tuple{b, c}}:
      (a, (b, words.same(ws, m, m2, ss, e, c)))

# Expressions
# -----------

def at.prog(z: Bool, +b: U32, +ws: Cells(), +f: Kn.Fact, +j: U32, +m: Mm.Buffers, +ss: Us(), +x: U32, +q: {U32.is_eq(b, 3) == z : Bool}, +g: {Me.Read(m, b, j) == Some{x} : Mu()}, +h: Kn.Words.hold(ws, m, ss), +w: Kn.Is(f, j, ss)) -> Kn.Is(Bool.pick(Kn.Fact, z, Kn.Cells.get(ws, f), Kn.Fact.none{}), x, ss):
  match z:
    case True{}:
      word.get(f, ws, j, m, ss, x, (%Q.eq.of(b, 3, q) : {Me.Read(m, _, j) == Some{x} : Mu()}; g), h, w)
    case False{}:
      Unit{}

def at.if(z: Bool, +b: U32, +xs: Cells(), +ws: Cells(), +f: Kn.Fact, +j: U32, +m: Mm.Buffers, +ss: Us(), +x: U32, +q: {U32.is_eq(b, 0) == z : Bool}, +g: {Me.Read(m, b, j) == Some{x} : Mu()}, +h: Kn.Cells.hold(xs, m, ss), +h2: Kn.Words.hold(ws, m, ss), +w: Kn.Is(f, j, ss)) ->
  Kn.Is(Bool.pick(Kn.Fact, z, Kn.Cells.get(xs, f), Bool.pick(Kn.Fact, U32.is_eq(b, 3), Kn.Cells.get(ws, f), Kn.Fact.none{})), x, ss):
  match z:
    case True{}:
      cell.get(f, xs, j, m, ss, x, (%Q.eq.of(b, 0, q) : {Me.Read(m, _, j) == Some{x} : Mu()}; g), h, w)
    case False{}:
      at.prog(U32.is_eq(b, 3), b, ws, f, j, m, ss, x, {==}, g, h2, w)

def exp(e: Sh.Exp, +v: Vars(), +c: Cells(), +nz: Kn.Side, +n: U32, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +x: U32, +g: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, +hv: Kn.Vars.hold(v, vs, ss), +hc: Kn.Cells.hold(c, m, ss), +z: Kn.Side.holds(nz, m, ss)) -> Kn.Is(Kn.Exp.known(e, Kn.Env{v, c}, nz), x, ss):
  match e:
    case Sh.Exp.k{+k}:
      Inl{Equal.trans(U32, x, k, U32.add(0, k), Equal.sym(U32, k, x, K.some.inj(U32, k, x, g)), Equal.sym(U32, U32.add(0, k), k, G.zero.l(k)))}
    case Sh.Exp.var{+i}:
      var.get(v, i, vs, ss, x, g, hv)
    case Sh.Exp.at{+b, +i}:
      X.given(U32, U32, Kn.Is(Kn.Exp.known(Sh.Exp.at{b, i}, Kn.Env{v, c}, nz), x, ss), Me.Exp.eval(i, n, vs, m), j => Me.Read(m, b, j), x, g,
        +j => +p => +q => at.if(U32.is_eq(b, 0), b, c, Kn.Side.words(nz), Kn.Exp.known(i, Kn.Env{v, c}, nz), j, m, ss, x, {==}, q, hc, side.words(nz, m, ss, z), exp(i, v, c, nz, n, vs, m, ss, j, p, hv, hc, z)))
    case Sh.Exp.op{+o, +a, +b}:
      X.given(U32, U32, Kn.Is(Kn.Exp.known(Sh.Exp.op{o, a, b}, Kn.Env{v, c}, nz), x, ss), Me.Exp.eval(a, n, vs, m), +y => Maybe.bind(&2, U32, U32, Me.Exp.eval(b, n, vs, m), w => Me.Bin.eval(o, y, w)), x, g,
        +y => +p => +q => X.given(U32, U32, Kn.Is(Kn.Exp.known(Sh.Exp.op{o, a, b}, Kn.Env{v, c}, nz), x, ss), Me.Exp.eval(b, n, vs, m), w => Me.Bin.eval(o, y, w), x, q,
          +w => +p2 => +q2 => Kf.side(nz, m, o, Kn.Exp.known(a, Kn.Env{v, c}, nz), Kn.Exp.known(b, Kn.Env{v, c}, nz), y, w, x, ss, exp(a, v, c, nz, n, vs, m, ss, y, p, hv, hc, z), exp(b, v, c, nz, n, vs, m, ss, w, p2, hv, hc, z), q2, z)))
    case Sh.Exp.ones{+a}:
      X.given(U32, U32, Kn.Is(Kn.Exp.known(Sh.Exp.ones{a}, Kn.Env{v, c}, nz), x, ss), Me.Exp.eval(a, n, vs, m), y => Some{Me.Ones(y)}, x, g,
        +y => +p => +q => (%K.some.inj(U32, Me.Ones(y), x, q) : Kn.Is(Kn.Exp.known(Sh.Exp.ones{a}, Kn.Env{v, c}, nz), _, ss); Kf.ones(Kn.Exp.known(a, Kn.Env{v, c}, nz), y, ss, exp(a, v, c, nz, n, vs, m, ss, y, p, hv, hc, z))))
    case Sh.Exp.lane{}:
      Unit{}
    case Sh.Exp.pick{+t, +a, +b}:
      X.given(U32, U32, Kn.Is(Kn.Exp.known(Sh.Exp.pick{t, a, b}, Kn.Env{v, c}, nz), x, ss), Me.Exp.eval(t, n, vs, m), +u => Maybe.bind(&2, U32, U32, Me.Exp.eval(a, n, vs, m), +y => Maybe.bind(&2, U32, U32, Me.Exp.eval(b, n, vs, m), w => Some{Me.Pick(u, y, w)})), x, g,
        +u => +p => +q => X.given(U32, U32, Kn.Is(Kn.Exp.known(Sh.Exp.pick{t, a, b}, Kn.Env{v, c}, nz), x, ss), Me.Exp.eval(a, n, vs, m), +y => Maybe.bind(&2, U32, U32, Me.Exp.eval(b, n, vs, m), w => Some{Me.Pick(u, y, w)}), x, q,
          +y => +p2 => +q2 => X.given(U32, U32, Kn.Is(Kn.Exp.known(Sh.Exp.pick{t, a, b}, Kn.Env{v, c}, nz), x, ss), Me.Exp.eval(b, n, vs, m), w => Some{Me.Pick(u, y, w)}, x, q2,
            +w => +p3 => +q3 => (%K.some.inj(U32, Me.Pick(u, y, w), x, q3) : Kn.Is(Kn.Exp.known(Sh.Exp.pick{t, a, b}, Kn.Env{v, c}, nz), _, ss);
              Kf.pick(Kn.Fact.test(Kn.Exp.known(t, Kn.Env{v, c}, nz), Kn.Side.nz(nz)), u, Kn.Exp.known(a, Kn.Env{v, c}, nz), Kn.Exp.known(b, Kn.Env{v, c}, nz), y, w, ss, Kf.test(Kn.Exp.known(t, Kn.Env{v, c}, nz), Kn.Side.nz(nz), u, ss, Kf.side.nz(nz, m, ss, z), exp(t, v, c, nz, n, vs, m, ss, u, p, hv, hc, z)),
                exp(a, v, c, nz, n, vs, m, ss, y, p2, hv, hc, z), exp(b, v, c, nz, n, vs, m, ss, w, p3, hv, hc, z))))))

# Two ends
# --------

def vars.l.if(z: Bool, +i: U32, +f: Kn.Fact, +g: Kn.Fact, +r: Vars(), +vs: Us(), +ss: Us(), h: Slot(i, f, vs, ss), more: Kn.Vars.hold(r, vs, ss)) -> Kn.Vars.hold(Bool.pick(Vars(), z, Con{Kn.Var{i, Kn.Fact.or(f, g)}, r}, r), vs, ss):
  match z:
    case True{}:
      (+x, h1) = h
      (+a, b) = h1
      ((x, (a, Kf.or.l(f, g, x, ss, b))), more)
    case False{}:
      more

def vars.r.if(z: Bool, +i: U32, +j: U32, +f: Kn.Fact, +g: Kn.Fact, +r: Vars(), +vs: Us(), +ss: Us(), +q: {U32.is_eq(i, j) == z : Bool}, h: Slot(j, g, vs, ss), more: Kn.Vars.hold(r, vs, ss)) -> Kn.Vars.hold(Bool.pick(Vars(), z, Con{Kn.Var{i, Kn.Fact.or(f, g)}, r}, r), vs, ss):
  match z:
    case True{}:
      (+x, h1) = h
      (+a, b) = h1
      ((x, ((%Equal.sym(U32, i, j, Q.eq.of(i, j, q)) : {Me.At(U32, vs, _, 0) == Some{x} : Mu()}; a), Kf.or.r(f, g, x, ss, b))), more)
    case False{}:
      more

def vars.l(xs: Vars(), ys: Vars(), +vs: Us(), +ss: Us(), h: Kn.Vars.hold(xs, vs, ss)) -> Kn.Vars.hold(Kn.Vars.or(xs, ys), vs, ss):
  match xs ys h:
    case Nil{} _ _:
      Unit{}
    case Con{_, _} Nil{} _:
      Unit{}
    case Con{Kn.Var{+i, +f}, +a} Con{Kn.Var{+j, +g}, +b} Tuple{x, more}:
      vars.l.if(U32.is_eq(i, j), i, f, g, Kn.Vars.or(a, b), vs, ss, x, vars.l(a, b, vs, ss, more))

def vars.r(xs: Vars(), ys: Vars(), +vs: Us(), +ss: Us(), h: Kn.Vars.hold(ys, vs, ss)) -> Kn.Vars.hold(Kn.Vars.or(xs, ys), vs, ss):
  match xs ys h:
    case Nil{} _ _:
      Unit{}
    case Con{_, _} Nil{} _:
      Unit{}
    case Con{Kn.Var{+i, +f}, +a} Con{Kn.Var{+j, +g}, +b} Tuple{x, more}:
      vars.r.if(U32.is_eq(i, j), i, j, f, g, Kn.Vars.or(a, b), vs, ss, {==}, x, vars.r(a, b, vs, ss, more))

def cells.l.if(z: Bool, +ks: Us(), +d: U32, +f: Kn.Fact, +g: Kn.Fact, +r: Cells(), +m: Mm.Buffers, +ss: Us(), h: Word.at(ks, d, f, m, ss), more: Kn.Cells.hold(r, m, ss)) -> Kn.Cells.hold(Bool.pick(Cells(), z, Con{Kn.Cell{ks, d, Kn.Fact.or(f, g)}, r}, r), m, ss):
  match z:
    case True{}:
      (+x, h1) = h
      (+a, b) = h1
      ((x, (a, Kf.or.l(f, g, x, ss, b))), more)
    case False{}:
      more

def cells.r.if(z: Bool, +ks: Us(), +d: U32, +js: Us(), +e: U32, +f: Kn.Fact, +g: Kn.Fact, +r: Cells(), +m: Mm.Buffers, +ss: Us(), +q: {Bool.and(U32.is_eq(d, e), Kn.Equals(ks, js)) == z : Bool}, h: Word.at(js, e, g, m, ss), more: Kn.Cells.hold(r, m, ss)) ->
  Kn.Cells.hold(Bool.pick(Cells(), z, Con{Kn.Cell{ks, d, Kn.Fact.or(f, g)}, r}, r), m, ss):
  match z:
    case True{}:
      (+x, h1) = h
      (+a, b) = h1
      ((x, ((%Equal.sym(U32, U32.add(Kn.Sum(ks, ss), d), U32.add(Kn.Sum(js, ss), e), place(ks, js, d, e, ss, K.and.r(U32.is_eq(d, e), Kn.Equals(ks, js), q), K.and.l(U32.is_eq(d, e), Kn.Equals(ks, js), q))) : {Me.Read(m, 0, _) == Some{x} : Mu()}; a), Kf.or.r(f, g, x, ss, b))), more)
    case False{}:
      more

def cells.l(xs: Cells(), ys: Cells(), +m: Mm.Buffers, +ss: Us(), h: Kn.Cells.hold(xs, m, ss)) -> Kn.Cells.hold(Kn.Cells.or(xs, ys), m, ss):
  match xs ys h:
    case Nil{} _ _:
      Unit{}
    case Con{_, _} Nil{} _:
      Unit{}
    case Con{Kn.Cell{+ks, +d, +f}, +a} Con{Kn.Cell{+js, +e, +g}, +b} Tuple{x, more}:
      cells.l.if(Bool.and(U32.is_eq(d, e), Kn.Equals(ks, js)), ks, d, f, g, Kn.Cells.or(a, b), m, ss, x, cells.l(a, b, m, ss, more))

def cells.r(xs: Cells(), ys: Cells(), +m: Mm.Buffers, +ss: Us(), h: Kn.Cells.hold(ys, m, ss)) -> Kn.Cells.hold(Kn.Cells.or(xs, ys), m, ss):
  match xs ys h:
    case Nil{} _ _:
      Unit{}
    case Con{_, _} Nil{} _:
      Unit{}
    case Con{Kn.Cell{+ks, +d, +f}, +a} Con{Kn.Cell{+js, +e, +g}, +b} Tuple{x, more}:
      cells.r.if(Bool.and(U32.is_eq(d, e), Kn.Equals(ks, js)), ks, d, js, e, f, g, Kn.Cells.or(a, b), m, ss, {==}, x, cells.r(a, b, m, ss, more))

def env.l(a: Kn.Env, b: Kn.Env, +vs: Us(), +m: Mm.Buffers, +ss: Us(), h: Kn.Env.holds(a, vs, m, ss)) -> Kn.Env.holds(Kn.Env.or(a, b), vs, m, ss):
  match a b h:
    case Kn.Env{+v, +c} Kn.Env{+w, +d} Tuple{x, y}:
      (vars.l(v, w, vs, ss, x), cells.l(c, d, m, ss, y))

def env.r(a: Kn.Env, b: Kn.Env, +vs: Us(), +m: Mm.Buffers, +ss: Us(), h: Kn.Env.holds(b, vs, m, ss)) -> Kn.Env.holds(Kn.Env.or(a, b), vs, m, ss):
  match a b h:
    case Kn.Env{+v, +c} Kn.Env{+w, +d} Tuple{x, y}:
      (vars.r(v, w, vs, ss, x), cells.r(c, d, m, ss, y))

# Codes
# -----

# at the end s of a run from m, env holds, and the program is the same
def Ends(+env: Kn.Env, +m: Mm.Buffers, s: Me.St, +ss: Us()) -> Data:
  match s:
    case Me.St{+vs, +bs}:
      K.P2(Kn.Env.holds(env, vs, bs, ss), Tm.Same(m, bs, 3))

def ends.then(s: Me.St, +env: Kn.Env, +m: Mm.Buffers, +m1: Mm.Buffers, +ss: Us(), +e: Tm.Same(m, m1, 3), h: Ends(env, m1, s, ss)) -> Ends(env, m, s, ss):
  match s:
    case Me.St{+vs, +bs}:
      (a, +b) = h
      (a, Tm.same.then(m, m1, bs, 3, e, b))

def put.zero(z: Bool, +v: Vars(), +c: Cells(), +fs: List<&2, Kn.Far>, +b: U32, +a: Kn.Fact, +g: Kn.Fact, +vs: Us(), +m: Mm.Buffers, +m2: Mm.Buffers, +i: U32, +y: U32, +ss: Us(), +q: {U32.is_eq(b, 0) == z : Bool}, +w: Tm.Wr(m, b, i, y, m2), +o: Kn.Fars.hold(fs, ss), +k: Kn.Is(g, y, ss), +p: Kn.Is(a, i, ss), h: Kn.Cells.hold(c, m, ss)) ->
  Kn.Cells.hold(Bool.pick(Cells(), z, Kn.Cells.put(fs, c, a, g), c), m2, ss):
  match z:
    case True{}:
      cells.put(c, a, fs, g, m, m2, i, y, ss, (%Q.eq.of(b, 0, q) : Tm.Wr(m, _, i, y, m2); w), o, k, p, h)
    case False{}:
      cells.same(c, m, m2, ss, Tm.same.write(m, b, i, y, m2, 0, Bs.eq.flip(U32.is_eq(0, b), b, 0, {==}, q), w), h)

def none.no(-G: Data, +e: Kn.Env, +h: {None{} == Some{e} : Maybe<&2, Kn.Env>}) -> G:
  K.none.some(Kn.Env, G, e, h)

def put.if(z: Bool, +b: U32, +r: Maybe<&2, Kn.Env>, +env2: Kn.Env, -G: Data, +q: {U32.is_eq(b, 3) == z : Bool}, +g: {Bool.pick(Maybe<&2, Kn.Env>, z, None{}, r) == Some{env2} : Maybe<&2, Kn.Env>}, go: @+e: {U32.is_eq(b, 3) == False{} : Bool} -> @+g: {r == Some{env2} : Maybe<&2, Kn.Env>} -> G) -> G:
  match z:
    case True{}:
      none.no(G, env2, g)
    case False{}:
      go(q)(g)

def ends.l(s: Me.St, +a: Kn.Env, +b: Kn.Env, +m: Mm.Buffers, +ss: Us(), h: Ends(a, m, s, ss)) -> Ends(Kn.Env.or(a, b), m, s, ss):
  match s:
    case Me.St{+vs, +bs}:
      (x, y) = h
      (env.l(a, b, vs, bs, ss, x), y)

def ends.r(s: Me.St, +a: Kn.Env, +b: Kn.Env, +m: Mm.Buffers, +ss: Us(), h: Ends(b, m, s, ss)) -> Ends(Kn.Env.or(a, b), m, s, ss):
  match s:
    case Me.St{+vs, +bs}:
      (x, y) = h
      (env.r(a, b, vs, bs, ss, x), y)

def env.inj(+a: Kn.Env, +b: Kn.Env, +h: {Some{a} == Some{b} : Maybe<&2, Kn.Env>}) -> {a == b : Kn.Env}:
  K.some.inj(Kn.Env, a, b, h)

def both.map(kb: Maybe<&2, Kn.Env>, +y: Kn.Env, +x: Kn.Env, +m: Mm.Buffers, +s: Me.St, +ss: Us(), +q: {Maybe.map(&2, Kn.Env, Kn.Env, z => Kn.Env.or(y, z), kb) == Some{x} : Maybe<&2, Kn.Env>}, +u: U32, +ra: R.End(), +rb: R.End(), +h: {Bool.pick(R.End(), U32.is_ne(u, 0), ra, rb) == Some{s} : R.End()},
  ia: @+q: {ra == Some{s} : R.End()} -> Ends(y, m, s, ss), ib: @+e: Kn.Env -> @+p: {kb == Some{e} : Maybe<&2, Kn.Env>} -> @+q: {rb == Some{s} : R.End()} -> Ends(e, m, s, ss)) -> Ends(x, m, s, ss):
  match kb:
    case None{}:
      none.no(Ends(x, m, s, ss), x, q)
    case Some{+z}:
      %env.inj(Kn.Env.or(y, z), x, q) : Ends(_, m, s, ss)
      To.pick.runs(U32.is_ne(u, 0), ra, rb, Ends(Kn.Env.or(y, z), m, s, ss), s, h, +p => ends.l(s, y, z, m, ss, ia(p)), +p => ends.r(s, y, z, m, ss, ib(z)({==})(p)))

# one of two codes ran. ka and kb: what is known after each one
def branch(t: Kn.Test, +u: U32, +ka: Maybe<&2, Kn.Env>, +kb: Maybe<&2, Kn.Env>, +ra: R.End(), +rb: R.End(), +x: Kn.Env, +m: Mm.Buffers, +s: Me.St, +ss: Us(), +w: Kf.Says(t, u), +g: {Kn.Env.branch(t, ka, kb) == Some{x} : Maybe<&2, Kn.Env>}, +h: {Bool.pick(R.End(), U32.is_ne(u, 0), ra, rb) == Some{s} : R.End()},
  ia: @+e: Kn.Env -> @+p: {ka == Some{e} : Maybe<&2, Kn.Env>} -> @+q: {ra == Some{s} : R.End()} -> Ends(e, m, s, ss), ib: @+e: Kn.Env -> @+p: {kb == Some{e} : Maybe<&2, Kn.Env>} -> @+q: {rb == Some{s} : R.End()} -> Ends(e, m, s, ss)) -> Ends(x, m, s, ss):
  match t:
    case Kn.Test.yes{}:
      ia(x)(g)((%w : {Bool.pick(R.End(), _, ra, rb) == Some{s} : R.End()}; h))
    case Kn.Test.no{}:
      ib(x)(g)((%w : {Bool.pick(R.End(), _, ra, rb) == Some{s} : R.End()}; h))
    case Kn.Test.both{}:
      X.given(Kn.Env, Kn.Env, Ends(x, m, s, ss), ka, +y => Maybe.map(&2, Kn.Env, Kn.Env, z => Kn.Env.or(y, z), kb), x, g,
        +y => +p => +q => both.map(kb, y, x, m, s, ss, q, u, ra, rb, h, +p3 => ia(y)(p)(p3), ib))

# the code after a branch
def next(x: Kn.Env, +d: Sh.Code, +fs: List<&2, Kn.Far>, +nz: Kn.Side, +n: U32, +k: U32, +i: U32, +us: Us(), +cs: Mm.Buffers, +m: Mm.Buffers, +ss: Us(), +s: Me.St, +env2: Kn.Env, +q: {Me.Code.run(d, n, k, i, us, cs) == Some{s} : R.End()}, +g: {Kn.Code.known(d, x, fs, nz) == Some{env2} : Maybe<&2, Kn.Env>}, +o: Kn.Fars.hold(fs, ss), +z: Kn.Side.holds(nz, m, ss),
  h: Ends(x, m, Me.St{us, cs}, ss), go: @+v: Vars() -> @+w: Cells() -> @+g: {Kn.Code.known(d, Kn.Env{v, w}, fs, nz) == Some{env2} : Maybe<&2, Kn.Env>} -> @+hv: Kn.Vars.hold(v, us, ss) -> @+hw: Kn.Cells.hold(w, cs, ss) -> @+z: Kn.Side.holds(nz, cs, ss) -> Ends(env2, cs, s, ss)) -> Ends(env2, m, s, ss):
  match x h:
    case Kn.Env{+v, +w} Tuple{Tuple{+a, +b}, +e}:
      ends.then(s, env2, m, cs, ss, e, go(v)(w)(g)(a)(b)(side.same(nz, m, cs, ss, e, z)))

# LAW: when the run of c ends, it ends as Code.known says. ss: the words that the symbols stand for
def code(c: Sh.Code, +v: Vars(), +w: Cells(), +fs: List<&2, Kn.Far>, +nz: Kn.Side, +n: U32, +k: U32, +i: U32, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +s: Me.St, +env2: Kn.Env, +h: {Me.Code.run(c, n, k, i, vs, m) == Some{s} : R.End()}, +g: {Kn.Code.known(c, Kn.Env{v, w}, fs, nz) == Some{env2} : Maybe<&2, Kn.Env>},
  +hv: Kn.Vars.hold(v, vs, ss), +hw: Kn.Cells.hold(w, m, ss), +o: Kn.Fars.hold(fs, ss), +z: Kn.Side.holds(nz, m, ss)) -> Ends(env2, m, s, ss):
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Me.St, Me.St{vs, m}, s, h) : Ends(env2, m, _, ss)
      ((%env.inj(Kn.Env{v, w}, env2, g) : Kn.Env.holds(_, vs, m, ss); (hv, hw)), Tm.same.id(m, 3))
    case Sh.Code.switch{+e, +a, +d}:
      none.no(Ends(env2, m, s, ss), env2, g)
    case Sh.Code.case{+a, +b}:
      none.no(Ends(env2, m, s, ss), env2, g)
    case Sh.Code.set{+j, +e, +d}:
      X.given(U32, Me.St, Ends(env2, m, s, ss), Me.Exp.eval(e, n, vs, m), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, j, 0, x), m), s, h,
        +x => +p => +q => code(d, Kn.Vars.set(v, j, Kn.Exp.known(e, Kn.Env{v, w}, nz)), w, fs, nz, n, k, i, Me.With(U32, vs, j, 0, x), m, ss, s, env2, q, g, var.set(v, j, Kn.Exp.known(e, Kn.Env{v, w}, nz), vs, ss, x, exp(e, v, w, nz, n, vs, m, ss, x, p, hv, hw, z), hv), hw, o, z))
    case Sh.Code.put{+b, +at, +e, +d}:
      X.given(U32, Me.St, Ends(env2, m, s, ss), Me.Exp.eval(at, n, vs, m), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), y => Me.Code.run(d, n, k, i, vs, y))), s, h,
        +j => +p => +q => X.given(U32, Me.St, Ends(env2, m, s, ss), Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), y => Me.Code.run(d, n, k, i, vs, y)), s, q,
          +x => +p2 => +q2 => X.given(Mm.Buffers, Me.St, Ends(env2, m, s, ss), Me.Write(m, b, j, x), y => Me.Code.run(d, n, k, i, vs, y), s, q2,
            +y => +p3 => +q3 => put.if(U32.is_eq(b, 3), b, Kn.Code.known(d, Kn.Env.put(Kn.Env{v, w}, fs, b, Kn.Exp.known(at, Kn.Env{v, w}, nz), Kn.Exp.known(e, Kn.Env{v, w}, nz)), fs, nz), env2, Ends(env2, m, s, ss), {==}, g,
              +ne => +g2 => ends.then(s, env2, m, y, ss, Tm.same.write(m, b, j, x, y, 3, Bs.eq.flip(U32.is_eq(3, b), b, 3, {==}, ne), p3),
                code(d, v, Bool.pick(Cells(), U32.is_eq(b, 0), Kn.Cells.put(fs, w, Kn.Exp.known(at, Kn.Env{v, w}, nz), Kn.Exp.known(e, Kn.Env{v, w}, nz)), w), fs, nz, n, k, i, vs, y, ss, s, env2, q3, g2, hv,
                  put.zero(U32.is_eq(b, 0), v, w, fs, b, Kn.Exp.known(at, Kn.Env{v, w}, nz), Kn.Exp.known(e, Kn.Env{v, w}, nz), vs, m, y, j, x, ss, {==}, p3, o, exp(e, v, w, nz, n, vs, m, ss, x, p2, hv, hw, z), exp(at, v, w, nz, n, vs, m, ss, j, p, hv, hw, z), hw), o, side.same(nz, m, y, ss, Tm.same.write(m, b, j, x, y, 3, Bs.eq.flip(U32.is_eq(3, b), b, 3, {==}, ne), p3), z)))))))
    case Sh.Code.if{+t, +a, +b, +d}:
      X.given(U32, Me.St, Ends(env2, m, s, ss), Me.Exp.eval(t, n, vs, m), x => Me.St.then(Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h,
        +u => +p => +q => C.ran(Ends(env2, m, s, ss), Bool.pick(R.End(), U32.is_ne(u, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => Me.Code.run(d, n, k, i, us, cs), s, q,
          +us => +cs => +p2 => +q2 => X.given(Kn.Env, Kn.Env, Ends(env2, m, s, ss), Kn.Env.branch(Kn.Fact.test(Kn.Exp.known(t, Kn.Env{v, w}, nz), Kn.Side.nz(nz)), Kn.Code.known(a, Kn.Env{v, w}, fs, nz), Kn.Code.known(b, Kn.Env{v, w}, fs, nz)), +x => Kn.Code.known(d, x, fs, nz), env2, g,
            +x => +g2 => +g3 => next(x, d, fs, nz, n, k, i, us, cs, m, ss, s, env2, q2, g3, o, z,
              branch(Kn.Fact.test(Kn.Exp.known(t, Kn.Env{v, w}, nz), Kn.Side.nz(nz)), u, Kn.Code.known(a, Kn.Env{v, w}, fs, nz), Kn.Code.known(b, Kn.Env{v, w}, fs, nz), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), x, m, Me.St{us, cs}, ss, Kf.test(Kn.Exp.known(t, Kn.Env{v, w}, nz), Kn.Side.nz(nz), u, ss, Kf.side.nz(nz, m, ss, z), exp(t, v, w, nz, n, vs, m, ss, u, p, hv, hw, z)), g2, p2,
                +e => +p3 => +q3 => code(a, v, w, fs, nz, n, k, i, vs, m, ss, Me.St{us, cs}, e, q3, p3, hv, hw, o, z), +e => +p3 => +q3 => code(b, v, w, fs, nz, n, k, i, vs, m, ss, Me.St{us, cs}, e, q3, p3, hv, hw, o, z)),
              +v1 => +w1 => +g4 => +h1 => +h2 => +z2 => code(d, v1, w1, fs, nz, n, k, i, us, cs, ss, s, env2, q2, g4, h1, h2, o, z2)))))
