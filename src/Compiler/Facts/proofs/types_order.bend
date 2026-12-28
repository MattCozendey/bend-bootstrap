# Facts: what is known, in order
# ==============================
#
# x within y: all that y says of a term, x says too (Arg.of of ../impl.bend). A Bool a within b: a may hold an array only
# where b may.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as F

# Order
# -----

def Hold.le(a: Bool, b: Bool) -> Bool:
  match b:
    case True{}:
      True{}
    case False{}:
      Bool.not(a)

# y says no more than x
def Arg.ge(y: F.Arg, x: F.Arg) -> Bool:
  match y x:
    case F.Arg.any{h} x0:
      Hold.le(F.Arg.hold(x0), h)
    case F.Arg.lab{k} F.Arg.lab{j}:
      Sd.Name.is_eq(j, k)
    case F.Arg.tup{c, d} F.Arg.tup{a, b}:
      Bool.and(Arg.ge(c, a), Arg.ge(d, b))
    case _ _:
      False{}

def Arg.le(x: F.Arg, y: F.Arg) -> Bool:
  Arg.ge(y, x)

def Args.le(xs: List<&2, F.Arg>, ys: List<&2, F.Arg>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case Con{x, xr} Con{y, yr}:
      Bool.and(Arg.le(x, y), Args.le(xr, yr))
    case _ _:
      False{}

# each variable of e within the one of d; a variable that d does not have may be any
def Env.le(e: List<&2, F.Arg>, d: List<&2, F.Arg>) -> Bool:
  match e d:
    case _ Nil{}:
      True{}
    case Nil{} Con{b, q}:
      Bool.and(Arg.le(F.Arg.top(), b), Env.le(Nil{}, q))
    case Con{a, r} Con{b, q}:
      Bool.and(Arg.le(a, b), Env.le(r, q))

# Bools
# -----

def hle.refl(a: Bool) -> {Hold.le(a, a) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def hle.top(a: Bool) -> {Hold.le(a, True{}) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def hle.bot(a: Bool) -> {Hold.le(False{}, a) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def hle.trans(a: Bool, b: Bool, c: Bool, h: {Hold.le(a, b) == True{} : Bool}, g: {Hold.le(b, c) == True{} : Bool}) -> {Hold.le(a, c) == True{} : Bool}:
  match a b c:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      K.ff({Hold.le(True{}, False{}) == True{} : Bool}, g)
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      K.ff({Hold.le(True{}, False{}) == True{} : Bool}, h)
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

# a below b, where b is True
def hle.true(+a: Bool, b: Bool, e: {b == True{} : Bool}) -> {Hold.le(a, b) == True{} : Bool}:
  %Equal.sym(Bool, b, True{}, e) : {Hold.le(a, _) == True{} : Bool}
  hle.top(a)

def hle.or(a: Bool, b: Bool, c: Bool, d: Bool, h: {Hold.le(a, c) == True{} : Bool}, g: {Hold.le(b, d) == True{} : Bool}) -> {Hold.le(Bool.or(a, b), Bool.or(c, d)) == True{} : Bool}:
  match a b c d:
    case True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{}:
      K.ff({Hold.le(Bool.or(True{}, True{}), Bool.or(False{}, False{})) == True{} : Bool}, h)
    case True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{}:
      K.ff({Hold.le(Bool.or(True{}, False{}), Bool.or(False{}, False{})) == True{} : Bool}, h)
    case False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{}:
      K.ff({Hold.le(Bool.or(False{}, True{}), Bool.or(False{}, False{})) == True{} : Bool}, g)
    case False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{}:
      {==}

def hle.and(a: Bool, b: Bool, c: Bool, d: Bool, h: {Hold.le(a, c) == True{} : Bool}, g: {Hold.le(b, d) == True{} : Bool}) -> {Hold.le(Bool.and(a, b), Bool.and(c, d)) == True{} : Bool}:
  match a b c d:
    case True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{}:
      K.ff({Hold.le(Bool.and(True{}, True{}), Bool.and(True{}, False{})) == True{} : Bool}, g)
    case True{} True{} False{} True{}:
      K.ff({Hold.le(Bool.and(True{}, True{}), Bool.and(False{}, True{})) == True{} : Bool}, h)
    case True{} True{} False{} False{}:
      K.ff({Hold.le(Bool.and(True{}, True{}), Bool.and(False{}, False{})) == True{} : Bool}, h)
    case True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{}:
      {==}

def hle.or_l(a: Bool, b: Bool) -> {Hold.le(a, Bool.or(a, b)) == True{} : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def hle.or_r(a: Bool, b: Bool) -> {Hold.le(b, Bool.or(a, b)) == True{} : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# Args
# ----

def le.refl(x: F.Arg) -> {Arg.le(x, x) == True{} : Bool}:
  match x:
    case F.Arg.any{+h}:
      hle.refl(h)
    case F.Arg.lab{+k}:
      Np.name.refl(k)
    case F.Arg.tup{+a, +b}:
      %Equal.sym(Bool, Arg.le(a, a), True{}, le.refl(a)) : {Bool.and(_, Arg.le(b, b)) == True{} : Bool}
      le.refl(b)

def le.top(-x: F.Arg) -> {Arg.le(x, F.Arg.top()) == True{} : Bool}:
  {==}

# x within y holds an array only where y does
def le.hold(x: F.Arg, y: F.Arg, h: {Arg.le(x, y) == True{} : Bool}) -> {Hold.le(F.Arg.hold(x), F.Arg.hold(y)) == True{} : Bool}:
  match x y:
    case F.Arg.any{_} F.Arg.any{_}:
      h
    case F.Arg.lab{_} F.Arg.any{_}:
      h
    case F.Arg.tup{_, _} F.Arg.any{_}:
      h
    case x0 F.Arg.lab{_}:
      hle.top(F.Arg.hold(x0))
    case x0 F.Arg.tup{_, _}:
      hle.top(F.Arg.hold(x0))

# x within a term that may hold an array where c says
def le.any(x: F.Arg, +c: Bool, h: {Hold.le(F.Arg.hold(x), c) == True{} : Bool}) -> {Arg.le(x, F.Arg.any{c}) == True{} : Bool}:
  match x:
    case F.Arg.any{_}:
      h
    case F.Arg.lab{_}:
      h
    case F.Arg.tup{_, _}:
      h

def le.lab(x: F.Arg, y: F.Arg, +k: List<&2, Word(8n)>, +h: {Arg.le(x, y) == True{} : Bool}, +g: {Arg.le(y, F.Arg.lab{k}) == True{} : Bool}) -> {Arg.le(x, F.Arg.lab{k}) == True{} : Bool}:
  match x y:
    case F.Arg.lab{+i} F.Arg.lab{+j}:
      %Equal.sym(List<&2, Word(8n)>, i, j, Np.name.eq(i, j, h)) : {Sd.Name.is_eq(_, k) == True{} : Bool}
      g
    case F.Arg.any{+a} F.Arg.lab{+j}:
      K.ff({Arg.le(F.Arg.any{a}, F.Arg.lab{k}) == True{} : Bool}, h)
    case F.Arg.tup{+a, +b} F.Arg.lab{+j}:
      K.ff({Arg.le(F.Arg.tup{a, b}, F.Arg.lab{k}) == True{} : Bool}, h)
    case +x0 F.Arg.any{+c}:
      K.ff({Arg.le(x0, F.Arg.lab{k}) == True{} : Bool}, g)
    case +x0 F.Arg.tup{+c, +d}:
      K.ff({Arg.le(x0, F.Arg.lab{k}) == True{} : Bool}, g)

def le.tup(x: F.Arg, y: F.Arg, +p: F.Arg, +q: F.Arg, +h: {Arg.le(x, y) == True{} : Bool}, +g: {Arg.le(y, F.Arg.tup{p, q}) == True{} : Bool}, rec: @+a: F.Arg -> @+b: F.Arg -> @+c: F.Arg -> @+d: F.Arg -> {Arg.le(a, c) == True{} : Bool} -> {Arg.le(c, p) == True{} : Bool} -> {Arg.le(b, d) == True{} : Bool} -> {Arg.le(d, q) == True{} : Bool} -> {Arg.le(F.Arg.tup{a, b}, F.Arg.tup{p, q}) == True{} : Bool}) -> {Arg.le(x, F.Arg.tup{p, q}) == True{} : Bool}:
  match x y:
    case F.Arg.tup{+a, +b} F.Arg.tup{+c, +d}:
      rec(a, b, c, d, K.and.l(Arg.le(a, c), Arg.le(b, d), h), K.and.l(Arg.le(c, p), Arg.le(d, q), g), K.and.r(Arg.le(a, c), Arg.le(b, d), h), K.and.r(Arg.le(c, p), Arg.le(d, q), g))
    case F.Arg.any{+a} F.Arg.tup{+c, +d}:
      K.ff({Arg.le(F.Arg.any{a}, F.Arg.tup{p, q}) == True{} : Bool}, h)
    case F.Arg.lab{+j} F.Arg.tup{+c, +d}:
      K.ff({Arg.le(F.Arg.lab{j}, F.Arg.tup{p, q}) == True{} : Bool}, h)
    case +x0 F.Arg.any{+c}:
      K.ff({Arg.le(x0, F.Arg.tup{p, q}) == True{} : Bool}, g)
    case +x0 F.Arg.lab{+j}:
      K.ff({Arg.le(x0, F.Arg.tup{p, q}) == True{} : Bool}, g)

def le.go(z: F.Arg, +x: F.Arg, +y: F.Arg, +h: {Arg.le(x, y) == True{} : Bool}, +g: {Arg.le(y, z) == True{} : Bool}) -> {Arg.le(x, z) == True{} : Bool}:
  match z:
    case F.Arg.any{+c}:
      le.any(x, c, hle.trans(F.Arg.hold(x), F.Arg.hold(y), c, le.hold(x, y, h), le.hold(y, F.Arg.any{c}, g)))
    case F.Arg.lab{+k}:
      le.lab(x, y, k, h, g)
    case F.Arg.tup{+p, +q}:
      le.tup(x, y, p, q, h, g, +a => +b => +c => +d => h1 => g1 => h2 => g2 =>
        (%Equal.sym(Bool, Arg.le(a, p), True{}, le.go(p, a, c, h1, g1)) : {Bool.and(_, Arg.le(b, q)) == True{} : Bool}; le.go(q, b, d, h2, g2)))

def le.trans(+x: F.Arg, +y: F.Arg, +z: F.Arg, h: {Arg.le(x, y) == True{} : Bool}, g: {Arg.le(y, z) == True{} : Bool}) -> {Arg.le(x, z) == True{} : Bool}:
  le.go(z, x, y, h, g)

def args.refl(xs: List<&2, F.Arg>) -> {Args.le(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      %Equal.sym(Bool, Arg.le(x, x), True{}, le.refl(x)) : {Bool.and(_, Args.le(r, r)) == True{} : Bool}
      args.refl(r)

def args.con(+x: F.Arg, +y: F.Arg, +xs: List<&2, F.Arg>, +ys: List<&2, F.Arg>, h: {Arg.le(x, y) == True{} : Bool}, g: {Args.le(xs, ys) == True{} : Bool}) -> {Args.le(Con{x, xs}, Con{y, ys}) == True{} : Bool}:
  %Equal.sym(Bool, Arg.le(x, y), True{}, h) : {Bool.and(_, Args.le(xs, ys)) == True{} : Bool}
  g

# Envs
# ----

def env.refl(e: List<&2, F.Arg>) -> {Env.le(e, e) == True{} : Bool}:
  match e:
    case Nil{}:
      {==}
    case Con{+a, +r}:
      %Equal.sym(Bool, Arg.le(a, a), True{}, le.refl(a)) : {Bool.and(_, Env.le(r, r)) == True{} : Bool}
      env.refl(r)

def env.top(e: List<&2, F.Arg>) -> {Env.le(e, Nil{}) == True{} : Bool}:
  match e:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def env.con(+a: F.Arg, +b: F.Arg, +e: List<&2, F.Arg>, +d: List<&2, F.Arg>, h: {Arg.le(a, b) == True{} : Bool}, g: {Env.le(e, d) == True{} : Bool}) -> {Env.le(Con{a, e}, Con{b, d}) == True{} : Bool}:
  %Equal.sym(Bool, Arg.le(a, b), True{}, h) : {Bool.and(_, Env.le(e, d)) == True{} : Bool}
  g

def env.get(e: List<&2, F.Arg>, d: List<&2, F.Arg>, +i: Nat, +h: {Env.le(e, d) == True{} : Bool}) -> {Arg.le(F.Env.get(e, i), F.Env.get(d, i)) == True{} : Bool}:
  match e d i:
    case +e0 Nil{} +i0:
      le.top(F.Env.get(e0, i0))
    case Nil{} Con{+b, +q} 0n:
      K.and.l(Arg.le(F.Arg.top(), b), Env.le(Nil{}, q), h)
    case Nil{} Con{+b, +q} 1n+j:
      env.get(Nil{}, q, j, K.and.r(Arg.le(F.Arg.top(), b), Env.le(Nil{}, q), h))
    case Con{+a, +r} Con{+b, +q} 0n:
      K.and.l(Arg.le(a, b), Env.le(r, q), h)
    case Con{+a, +r} Con{+b, +q} 1n+j:
      env.get(r, q, j, K.and.r(Arg.le(a, b), Env.le(r, q), h))
