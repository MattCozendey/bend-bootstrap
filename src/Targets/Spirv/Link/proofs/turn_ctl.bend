# A turn of Scan.bulk: the words of control
# =========================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as S
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as Gr
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/words.bend as Mw
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Machine/proofs/bulk_slide.bend as Bs
import ../../Code/impl.bend as Cd
import ./slide_spec.bend as Ss
import ./slide_cells.bend as Sc
import ./scan_spec.bend as Sp
import ./scan_look.bend as Lo
import ./turn_spec.bend as Ts
import ./turn_vars.bend as Tv
import ./turn_mem.bend as Tm

def Us() -> Data:
  List<&2, U32>

# Places and what they hold
# -------------------------

def Nth(xs: Us(), j: Nat) -> Maybe<&2, U32>:
  match xs j:
    case Nil{} _:
      None{}
    case Con{x, _} 0n:
      Some{x}
    case Con{_, rest} 1n+p:
      Nth(rest, p)

def With(xs: Us(), j: Nat, y: U32) -> Us():
  match xs j:
    case Nil{} _:
      Nil{}
    case Con{_, rest} 0n:
      Con{y, rest}
    case Con{x, rest} 1n+p:
      Con{x, With(rest, p, y)}

def All(ps: Us(), xs: Us(), +m: Mm.Buffers) -> Data:
  match ps xs:
    case Nil{} Nil{}:
      Unit
    case Con{+p, ps1} Con{+x, xs1}:
      K.P2(Tm.Holds(m, p, x), All(ps1, xs1, m))
    case _ _:
      Empty

def or.no(a: Bool, b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> K.P2({a == False{} : Bool}, {b == False{} : Bool}):
  Tv.or.no(a, b, h)

def head.no(+rest: Us(), +x: U32, +y: U32, h: {Ts.Among(Con{y, rest}, x) == False{} : Bool}) -> K.P2({U32.is_eq(x, y) == False{} : Bool}, {Ts.Among(rest, x) == False{} : Bool}):
  or.no(U32.is_eq(x, y), Ts.Among(rest, x), h)

def among.no(xs: Us(), j: Nat, +x: U32, +y: U32, +h: {Ts.Among(xs, x) == False{} : Bool}, e: {Nth(xs, j) == Some{y} : Maybe<&2, U32>}) -> {U32.is_eq(x, y) == False{} : Bool}:
  match xs j:
    case Nil{} _:
      K.none.some(U32, {U32.is_eq(x, y) == False{} : Bool}, y, e)
    case Con{+z, +rest} 0n:
      %K.some.inj(U32, z, y, e) : {U32.is_eq(x, _) == False{} : Bool}
      K.p2.fst({U32.is_eq(x, z) == False{} : Bool}, {Ts.Among(rest, x) == False{} : Bool}, head.no(rest, x, z, h))
    case Con{+z, +rest} 1n+(+p):
      among.no(rest, p, x, y, K.p2.snd({U32.is_eq(x, z) == False{} : Bool}, {Ts.Among(rest, x) == False{} : Bool}, head.no(rest, x, z, h)), e)

def among.yes(xs: Us(), j: Nat, +x: U32, e: {Nth(xs, j) == Some{x} : Maybe<&2, U32>}) -> {Ts.Among(xs, x) == True{} : Bool}:
  match xs j:
    case Nil{} _:
      K.none.some(U32, {False{} == True{} : Bool}, x, e)
    case Con{+z, +rest} 0n:
      %Equal.sym(U32, z, x, K.some.inj(U32, z, x, e)) : {Bool.or(U32.is_eq(x, _), Ts.Among(rest, x)) == True{} : Bool}
      %Equal.sym(Bool, U32.is_eq(x, x), True{}, Q.eq.same(x)) : {Bool.or(_, Ts.Among(rest, x)) == True{} : Bool}
      {==}
    case Con{+z, +rest} 1n+(+p):
      %Equal.sym(Bool, Ts.Among(rest, x), True{}, among.yes(rest, p, x, e)) : {Bool.or(U32.is_eq(x, z), _) == True{} : Bool}
      K.or.t(U32.is_eq(x, z))

def not.not(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def flip(+x: U32, +y: U32, h: {U32.is_eq(x, y) == False{} : Bool}) -> {U32.is_eq(y, x) == False{} : Bool}:
  Bs.eq.flip(U32.is_eq(y, x), x, y, {==}, h)

# a write to p, which is none of the places
def all.keep(ps: Us(), xs: Us(), +m: Mm.Buffers, +m2: Mm.Buffers, +p: U32, +y: U32, +w: Tm.Wr(m, 0, p, y, m2), +n: {Ts.Among(ps, p) == False{} : Bool}, h: All(ps, xs, m)) -> All(ps, xs, m2):
  match ps xs h:
    case Nil{} Nil{} _:
      Unit{}
    case Con{+q, +ps1} Con{+x, +xs1} Tuple{a, more}:
      +o = head.no(ps1, p, q, n)
      (Tm.holds.other(m, m2, p, y, q, x, w, flip(p, q, K.p2.fst({U32.is_eq(p, q) == False{} : Bool}, {Ts.Among(ps1, p) == False{} : Bool}, o)), a), all.keep(ps1, xs1, m, m2, p, y, w, K.p2.snd({U32.is_eq(p, q) == False{} : Bool}, {Ts.Among(ps1, p) == False{} : Bool}, o), more))
    case Nil{} Con{_, _} e:
      e
    case Con{_, _} Nil{} e:
      e

# a write to the place j
def all.set(ps: Us(), xs: Us(), j: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +p: U32, +y: U32, +w: Tm.Wr(m, 0, p, y, m2), +e: {Nth(ps, j) == Some{p} : Maybe<&2, U32>}, +d: {Ts.Differ(ps) == True{} : Bool}, h: All(ps, xs, m)) -> All(ps, With(xs, j, y), m2):
  match ps xs j h:
    case Nil{} Nil{} _ _:
      Unit{}
    case Con{+q, +ps1} Con{+x, +xs1} 0n Tuple{_, more}:
      +qp = K.some.inj(U32, q, p, e)
      ((%Equal.sym(U32, q, p, qp) : Tm.Holds(m2, _, y); Tm.holds.new(m, m2, p, y, w)),
        all.keep(ps1, xs1, m, m2, p, y, w, (%qp : {Ts.Among(ps1, _) == False{} : Bool}; not.not(Ts.Among(ps1, q), K.and.l(Bool.not(Ts.Among(ps1, q)), Ts.Differ(ps1), d))), more))
    case Con{+q, +ps1} Con{+x, +xs1} 1n+(+i) Tuple{a, more}:
      (Tm.holds.other(m, m2, p, y, q, x, w, among.no(ps1, i, q, p, not.not(Ts.Among(ps1, q), K.and.l(Bool.not(Ts.Among(ps1, q)), Ts.Differ(ps1), d)), e), a),
        all.set(ps1, xs1, i, m, m2, p, y, w, e, K.and.r(Bool.not(Ts.Among(ps1, q)), Ts.Differ(ps1), d), more))
    case Nil{} Con{+x, +xs1} +i n:
      Empty.absurd(All(Nil{}, With(Con{x, xs1}, i, y), m2), n)
    case Con{+q, +ps1} Nil{} +i n:
      Empty.absurd(All(Con{q, ps1}, With(Nil{}, i, y), m2), n)

def all.get(ps: Us(), xs: Us(), j: Nat, +m: Mm.Buffers, +p: U32, +x: U32, +e: {Nth(ps, j) == Some{p} : Maybe<&2, U32>}, +f: {Nth(xs, j) == Some{x} : Maybe<&2, U32>}, h: All(ps, xs, m)) -> Tm.Holds(m, p, x):
  match ps xs j h:
    case Nil{} Nil{} _ _:
      K.none.some(U32, Tm.Holds(m, p, x), p, e)
    case Con{+q, +ps1} Con{+y, +xs1} 0n Tuple{a, _}:
      %K.some.inj(U32, q, p, e) : Tm.Holds(m, _, x)
      %K.some.inj(U32, y, x, f) : Tm.Holds(m, q, _)
      a
    case Con{+q, +ps1} Con{+y, +xs1} 1n+(+i) Tuple{_, more}:
      all.get(ps1, xs1, i, m, p, x, e, f, more)
    case Nil{} Con{_, _} _ n:
      Empty.absurd(Tm.Holds(m, p, x), n)
    case Con{_, _} Nil{} _ n:
      Empty.absurd(Tm.Holds(m, p, x), n)

def all.same(ps: Us(), xs: Us(), +m: Mm.Buffers, +m2: Mm.Buffers, +e: Tm.Same(m, m2, 0), h: All(ps, xs, m)) -> All(ps, xs, m2):
  match ps xs h:
    case Nil{} Nil{} _:
      Unit{}
    case Con{+q, +ps1} Con{+x, +xs1} Tuple{a, more}:
      (Tm.holds.same(m, m2, q, x, e, a), all.same(ps1, xs1, m, m2, e, more))
    case Nil{} Con{_, _} n:
      n
    case Con{_, _} Nil{} n:
      n

# The places of a turn
# --------------------

def Places(+fp: U32, +rel: U32) -> Us():
  Con{20, Con{22, Ts.Writes(fp, rel)}}

# control as a list: lo, hi, the local, the old space's end, whether the last word comes next, how many words are to copy, from where, and to where
def Ctl(+m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +x: Nat, +top: Nat, +l: U32, +k: U32, +y: U32, +z: U32) -> Data:
  All(Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), l, k, y, z], m)

# What changes
# ------------

def zero(a: Bool, c: Bool, i: {c == True{} : Bool}, h: {Bool.and(a, c) == False{} : Bool}) -> {Bool.or(Bool.not(a), False{}) == True{} : Bool}:
  match a c:
    case True{} True{}:
      K.ft({False{} == True{} : Bool}, h)
    case True{} False{}:
      K.ff({False{} == True{} : Bool}, i)
    case False{} _:
      {==}

def apart.if(z: Bool, +xs: Us(), +p: U32, +b: U32, +o: U32, +q: {U32.is_eq(o, p) == z : Bool}, +i: {Ts.Among(xs, p) == True{} : Bool}, h: {Bool.and(U32.is_eq(b, 0), Ts.Among(xs, o)) == False{} : Bool}) -> {Bool.or(Bool.not(U32.is_eq(b, 0)), Bool.not(z)) == True{} : Bool}:
  match z:
    case True{}:
      zero(U32.is_eq(b, 0), Ts.Among(xs, o), (%Equal.sym(U32, o, p, Q.eq.of(o, p, q)) : {Ts.Among(xs, _) == True{} : Bool}; i), h)
    case False{}:
      K.or.t(Bool.not(U32.is_eq(b, 0)))

def else.ctl(+m: Mm.Buffers, +m2: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +j: Nat, +p: U32, +y: U32, +w: Tm.Wr(m, 0, p, y, m2), +e: {Nth(Ts.Writes(fp, rel), j) == Some{p} : Maybe<&2, U32>}) -> Ts.Else(m, m2, fp, rel, lo, hi, base, end):
  +b => +o => out => ctl => W.other(m, 0, p, y, m2, b, o, w, apart.if(U32.is_eq(o, p), Ts.Writes(fp, rel), p, b, o, {==}, among.yes(Ts.Writes(fp, rel), j, p, e), ctl))

def else.cells(+m: Mm.Buffers, +m2: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, f: Sp.Else(m, m2, lo, hi, base, end)) -> Ts.Else(m, m2, fp, rel, lo, hi, base, end):
  +b => +o => out => ctl => f(b, o, out)

def else.none(+m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat) -> Ts.Else(m, m, fp, rel, lo, hi, base, end):
  +b => +o => out => ctl => {==}

def else.then(+m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, f: Ts.Else(m, m1, fp, rel, lo, hi, base, end), g: Ts.Else(m1, m2, fp, rel, lo, hi, base, end)) -> Ts.Else(m, m2, fp, rel, lo, hi, base, end):
  +b => +o => +out => +ctl => Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, o), Me.Read(m1, b, o), Me.Read(m, b, o), g(b, o, out, ctl), f(b, o, out, ctl))

# Code that reads and writes control
# ----------------------------------

# the word i of the slice
def slice(+i: U32, +vs: Tv.Vs(), +m: Mm.Buffers, +rel: U32, +x: U32, r: B.V(vs, Gr.Rel(), rel), h: Tm.Holds(m, U32.add(rel, i), x)) -> R.Is(Gr.M(Ma.K(i)), vs, m, x):
  R.at(0, Ma.Add(Ma.V(Gr.Rel()), Ma.K(i)), vs, m, U32.add(rel, i), x, R.bin(Sh.Bin.add{}, Ma.V(Gr.Rel()), Ma.K(i), vs, m, rel, i, U32.add(rel, i), r, {==}, {==}), h)

def slice.at(+i: U32, +vs: Tv.Vs(), +m: Mm.Buffers, +rel: U32, r: B.V(vs, Gr.Rel(), rel)) -> R.Is(Ma.Add(Ma.V(Gr.Rel()), Ma.K(i)), vs, m, U32.add(rel, i)):
  R.bin(Sh.Bin.add{}, Ma.V(Gr.Rel()), Ma.K(i), vs, m, rel, i, U32.add(rel, i), r, {==}, {==})

def local(+vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +x: U32, h: B.V(vs, Ma.Fp(), fp), g: Tm.Holds(m, B.Local(fp, 0), x)) -> R.Is(Sh.Exp.at{0, Gr.Bulk.local(0)}, vs, m, x):
  R.at(0, Gr.Bulk.local(0), vs, m, B.Local(fp, 0), x, Bs.local.is(0, vs, m, fp, h), g)
