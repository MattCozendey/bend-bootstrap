# Calls: the words of a list of arguments
# =======================================

import Base
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as K
import ../../../Shared/proofs/lin.bend as Li
import ../../Naive/proofs/nodes.bend as N
import ./rel.bend as R
import ./code_kit.bend as Ki
import ./call_take.bend as Ta

# the words of a value
def one(v: Cd.Val) -> Nat:
  Sp.Val.words(v, False{})

# the words of a list whose values are counted alone
def all(v: Cd.Val) -> Nat:
  Sp.Val.words(v, True{})

# the words of the list v when another value holds it
def in(+v: Cd.Val) -> Nat:
  Sp.List.words(v, 0n, one(v))

# Held words
# ----------

# K held w words but for c, so it held v words but for d
def held.by(-x: R.Cx, -n: Nat, +c: Nat, +w: Nat, +d: Nat, +v: Nat, h: R.Held(x, n, c, w), l: Ki.Le(Nat.add(v, c), Nat.add(w, d))) -> R.Held(x, n, d, v):
  match h:
    case (b, (+u, (a, le))):
      (b, (u, (a, Li.lin([w, v, c, d, u], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, {==}, (le, (l, {==}))))))

# Values
# ------

def two.up(+a: Nat, +b: Nat) -> {2n+Nat.add(a, b) == Nat.add(a, 2n+b) : Nat}:
  Equal.sym(Nat, Nat.add(a, 2n+b), 2n+Nat.add(a, b), Equal.trans(Nat, Nat.add(a, 2n+b), 1n+Nat.add(a, 1n+b), 2n+Nat.add(a, b), K.add_succ(a, 1n+b), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(a, 1n+b), 1n+Nat.add(a, b), K.add_succ(a, b))))

def one.con(+a: Cd.Val, b: Cd.Val) -> {one(Cd.Val.con{a, b}) == Nat.add(one(a), in(b)) : Nat}:
  match b:
    case Cd.Val.nil{}:
      Equal.sym(Nat, Nat.add(one(a), 0n), one(a), K.add_zero(one(a)))
    case Cd.Val.tup{+q, +x, +y}:
      two.up(one(a), one(Cd.Val.tup{q, x, y}))
    case Cd.Val.lab{+k}:
      two.up(one(a), one(Cd.Val.lab{k}))
    case Cd.Val.rfl{}:
      two.up(one(a), one(Cd.Val.rfl{}))
    case Cd.Val.opq{}:
      two.up(one(a), one(Cd.Val.opq{}))
    case Cd.Val.fun{+d, +f, +vs}:
      two.up(one(a), one(Cd.Val.fun{d, f, vs}))
    case Cd.Val.exp{+f, +vs}:
      two.up(one(a), one(Cd.Val.exp{f, vs}))
    case Cd.Val.pap{+k, +d, +vs}:
      two.up(one(a), one(Cd.Val.pap{k, d, vs}))
    case Cd.Val.con{+x, +y}:
      two.up(one(a), one(Cd.Val.con{x, y}))

# a list has as many words alone as in another value, but for its first cell
def one.in(v: Cd.Val) -> Ki.Le(one(v), in(v)):
  match v:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.tup{+q, +x, +y}:
      Ki.le.after(2n, one(Cd.Val.tup{q, x, y}))
    case Cd.Val.lab{+k}:
      Ki.le.after(2n, one(Cd.Val.lab{k}))
    case Cd.Val.rfl{}:
      Ki.le.after(2n, one(Cd.Val.rfl{}))
    case Cd.Val.opq{}:
      Ki.le.after(2n, one(Cd.Val.opq{}))
    case Cd.Val.fun{+d, +f, +vs}:
      Ki.le.after(2n, one(Cd.Val.fun{d, f, vs}))
    case Cd.Val.exp{+f, +vs}:
      Ki.le.after(2n, one(Cd.Val.exp{f, vs}))
    case Cd.Val.pap{+k, +d, +vs}:
      Ki.le.after(2n, one(Cd.Val.pap{k, d, vs}))
    case Cd.Val.con{+x, +y}:
      Ki.le.after(2n, one(Cd.Val.con{x, y}))

# One argument more
# -----------------

# the list b ends with an argument more, so it has a cell
def list.more(b: Cd.Val, -d: Bool, -y: Cd.Val, -n: Nat, -r: Nat) -> {Sp.List.words(Cd.Val.append(b, N.ar(d, y, Cd.Val.nil{})), n, r) == 2n+Nat.add(n, r) : Nat}:
  match b:
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def snoc.con(+a: Cd.Val, +b: Cd.Val, +d: Bool, +y: Cd.Val) -> {one(Cd.Val.append(Cd.Val.con{a, b}, N.ar(d, y, Cd.Val.nil{}))) == 2n+Nat.add(one(a), one(Cd.Val.append(b, N.ar(d, y, Cd.Val.nil{})))) : Nat}:
  list.more(b, d, y, one(a), one(Cd.Val.append(b, N.ar(d, y, Cd.Val.nil{}))))

# the list vs with the argument y more
def snoc.le(vs: Cd.Val, +d: Bool, +y: Cd.Val) -> Ki.Le(one(Cd.Val.append(vs, N.ar(d, y, Cd.Val.nil{}))), 2n+Nat.add(in(vs), one(y))):
  match vs:
    case Cd.Val.con{+a, +b}:
      +zs = {Cd.Val.append(b, N.ar(d, y, Cd.Val.nil{})) : Cd.Val}
      %Equal.sym(Nat, one(Cd.Val.append(Cd.Val.con{a, b}, N.ar(d, y, Cd.Val.nil{}))), 2n+Nat.add(one(a), one(zs)), snoc.con(a, b, d, y)) : Ki.Le(_, 2n+Nat.add(2n+one(Cd.Val.con{a, b}), one(y)))
      %Equal.sym(Nat, one(Cd.Val.con{a, b}), Nat.add(one(a), in(b)), one.con(a, b)) : Ki.Le(2n+Nat.add(one(a), one(zs)), 2n+Nat.add(2n+_, one(y)))
      Li.lin([one(a), one(zs), in(b), one(y)], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}],
        Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, {==}, (snoc.le(b, d, y), {==}))
    case Cd.Val.tup{+q, +a, +b}:
      Ki.le.after(in(Cd.Val.tup{q, a, b}), one(y))
    case Cd.Val.lab{+k}:
      Ki.le.after(in(Cd.Val.lab{k}), one(y))
    case Cd.Val.rfl{}:
      Ki.le.after(in(Cd.Val.rfl{}), one(y))
    case Cd.Val.opq{}:
      Ki.le.after(in(Cd.Val.opq{}), one(y))
    case Cd.Val.fun{+e, +f, +us}:
      Ki.le.after(in(Cd.Val.fun{e, f, us}), one(y))
    case Cd.Val.exp{+f, +us}:
      Ki.le.after(in(Cd.Val.exp{f, us}), one(y))
    case Cd.Val.pap{+k, +e, +us}:
      Ki.le.after(in(Cd.Val.pap{k, e, us}), one(y))
    case Cd.Val.nil{}:
      Ki.le.after(in(Cd.Val.nil{}), one(y))

def snoc.ge(vs: Cd.Val, p: R.True(Ta.proper(vs)), +d: Bool, +y: Cd.Val) -> Ki.Le(2n+Nat.add(in(vs), one(y)), one(Cd.Val.append(vs, N.ar(d, y, Cd.Val.nil{})))):
  match vs:
    case Cd.Val.nil{}:
      Ki.le.refl(one(y))
    case Cd.Val.con{+a, +b}:
      +zs = {Cd.Val.append(b, N.ar(d, y, Cd.Val.nil{})) : Cd.Val}
      %Equal.sym(Nat, one(Cd.Val.append(Cd.Val.con{a, b}, N.ar(d, y, Cd.Val.nil{}))), 2n+Nat.add(one(a), one(zs)), snoc.con(a, b, d, y)) : Ki.Le(2n+Nat.add(2n+one(Cd.Val.con{a, b}), one(y)), _)
      %Equal.sym(Nat, one(Cd.Val.con{a, b}), Nat.add(one(a), in(b)), one.con(a, b)) : Ki.Le(2n+Nat.add(2n+_, one(y)), 2n+Nat.add(one(a), one(zs)))
      Li.lin([one(a), one(zs), in(b), one(y)], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.v{1n}}],
        Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, {==}, (snoc.ge(b, p, d, y), {==}))
    case Cd.Val.tup{+q, +a, +b}:
      K.ff(Ki.Le(2n+Nat.add(in(Cd.Val.tup{q, a, b}), one(y)), one(N.ar(d, y, Cd.Val.nil{}))), p)
    case Cd.Val.lab{+k}:
      K.ff(Ki.Le(2n+Nat.add(in(Cd.Val.lab{k}), one(y)), one(N.ar(d, y, Cd.Val.nil{}))), p)
    case Cd.Val.rfl{}:
      K.ff(Ki.Le(2n+Nat.add(in(Cd.Val.rfl{}), one(y)), one(N.ar(d, y, Cd.Val.nil{}))), p)
    case Cd.Val.opq{}:
      K.ff(Ki.Le(2n+Nat.add(in(Cd.Val.opq{}), one(y)), one(N.ar(d, y, Cd.Val.nil{}))), p)
    case Cd.Val.fun{+e, +f, +us}:
      K.ff(Ki.Le(2n+Nat.add(in(Cd.Val.fun{e, f, us}), one(y)), one(N.ar(d, y, Cd.Val.nil{}))), p)
    case Cd.Val.exp{+f, +us}:
      K.ff(Ki.Le(2n+Nat.add(in(Cd.Val.exp{f, us}), one(y)), one(N.ar(d, y, Cd.Val.nil{}))), p)
    case Cd.Val.pap{+k, +e, +us}:
      K.ff(Ki.Le(2n+Nat.add(in(Cd.Val.pap{k, e, us}), one(y)), one(N.ar(d, y, Cd.Val.nil{}))), p)

# The values of a list
# --------------------

# the value a of n words, then r words
def entry.le(a: Cd.Val, +n: Nat, +r: Nat) -> Ki.Le(Sp.Entry.words(a, n, r), 1n+Nat.add(n, r)):
  match a:
    case Cd.Val.nil{}:
      Ki.le.after(1n+n, r)
    case Cd.Val.tup{_, _, _}:
      Ki.le.refl(1n+Nat.add(n, r))
    case Cd.Val.lab{_}:
      Ki.le.refl(1n+Nat.add(n, r))
    case Cd.Val.rfl{}:
      Ki.le.refl(1n+Nat.add(n, r))
    case Cd.Val.opq{}:
      Ki.le.refl(1n+Nat.add(n, r))
    case Cd.Val.fun{_, _, _}:
      Ki.le.refl(1n+Nat.add(n, r))
    case Cd.Val.exp{_, _}:
      Ki.le.refl(1n+Nat.add(n, r))
    case Cd.Val.pap{_, _, _}:
      Ki.le.refl(1n+Nat.add(n, r))
    case Cd.Val.con{_, _}:
      Ki.le.refl(1n+Nat.add(n, r))

def entry.rest(a: Cd.Val, +n: Nat, +r: Nat) -> Ki.Le(r, Sp.Entry.words(a, n, r)):
  match a:
    case Cd.Val.nil{}:
      Ki.le.refl(r)
    case Cd.Val.tup{_, _, _}:
      Ki.le.after(1n+n, r)
    case Cd.Val.lab{_}:
      Ki.le.after(1n+n, r)
    case Cd.Val.rfl{}:
      Ki.le.after(1n+n, r)
    case Cd.Val.opq{}:
      Ki.le.after(1n+n, r)
    case Cd.Val.fun{_, _, _}:
      Ki.le.after(1n+n, r)
    case Cd.Val.exp{_, _}:
      Ki.le.after(1n+n, r)
    case Cd.Val.pap{_, _, _}:
      Ki.le.after(1n+n, r)
    case Cd.Val.con{_, _}:
      Ki.le.after(1n+n, r)

def entry.one(a: Cd.Val, +r: Nat) -> Ki.Le(one(a), Sp.Entry.words(a, one(a), r)):
  match a:
    case Cd.Val.nil{}:
      Li.le.zero(r)
    case Cd.Val.tup{+q, +x, +y}:
      Ki.le.up(one(Cd.Val.tup{q, x, y}), Nat.add(one(Cd.Val.tup{q, x, y}), r), Li.le.add(one(Cd.Val.tup{q, x, y}), r))
    case Cd.Val.lab{+k}:
      Ki.le.up(one(Cd.Val.lab{k}), Nat.add(one(Cd.Val.lab{k}), r), Li.le.add(one(Cd.Val.lab{k}), r))
    case Cd.Val.rfl{}:
      Ki.le.up(one(Cd.Val.rfl{}), Nat.add(one(Cd.Val.rfl{}), r), Li.le.add(one(Cd.Val.rfl{}), r))
    case Cd.Val.opq{}:
      Ki.le.up(one(Cd.Val.opq{}), Nat.add(one(Cd.Val.opq{}), r), Li.le.add(one(Cd.Val.opq{}), r))
    case Cd.Val.fun{+e, +f, +us}:
      Ki.le.up(one(Cd.Val.fun{e, f, us}), Nat.add(one(Cd.Val.fun{e, f, us}), r), Li.le.add(one(Cd.Val.fun{e, f, us}), r))
    case Cd.Val.exp{+f, +us}:
      Ki.le.up(one(Cd.Val.exp{f, us}), Nat.add(one(Cd.Val.exp{f, us}), r), Li.le.add(one(Cd.Val.exp{f, us}), r))
    case Cd.Val.pap{+k, +e, +us}:
      Ki.le.up(one(Cd.Val.pap{k, e, us}), Nat.add(one(Cd.Val.pap{k, e, us}), r), Li.le.add(one(Cd.Val.pap{k, e, us}), r))
    case Cd.Val.con{+x, +y}:
      Ki.le.up(one(Cd.Val.con{x, y}), Nat.add(one(Cd.Val.con{x, y}), r), Li.le.add(one(Cd.Val.con{x, y}), r))

# the first value of a list, and the others
def all.first(+x: Cd.Val, +ys: Cd.Val) -> Ki.Le(one(x), all(Cd.Val.con{x, ys})):
  entry.one(x, all(ys))

def all.rest(+x: Cd.Val, +ys: Cd.Val) -> Ki.Le(all(ys), all(Cd.Val.con{x, ys})):
  entry.rest(x, one(x), all(ys))

# a list as the only value of an environment
def all.one(+xs: Cd.Val) -> Ki.Le(all(Cd.Val.con{xs, Cd.Val.nil{}}), 1n+one(xs)):
  %K.add_zero(one(xs)) : Ki.Le(all(Cd.Val.con{xs, Cd.Val.nil{}}), 1n+_)
  entry.le(xs, one(xs), 0n)

def zip.con(+d: Bool, +x: Cd.Val, +zs: Cd.Val) -> {one(N.ar(d, x, zs)) == 2n+Nat.add(one(x), in(zs)) : Nat}:
  Equal.cong(Nat, Nat, z => 2n+z, one(Cd.Val.con{x, zs}), Nat.add(one(x), in(zs)), one.con(x, zs))

# the values of a list of arguments, each one alone
def all.zip(ds: List<&2, Bool>, vs: Cd.Val, s: Ta.Same(ds, vs)) -> Ki.Le(all(vs), one(Ta.zip(ds, vs))):
  match ds vs:
    case Nil{} Cd.Val.nil{}:
      {==}
    case Con{+d, +rest} Cd.Val.con{+x, +ys}:
      +zs = Ta.zip(rest, ys)
      %Equal.sym(Nat, one(N.ar(d, x, zs)), 2n+Nat.add(one(x), in(zs)), zip.con(d, x, zs)) : Ki.Le(all(Cd.Val.con{x, ys}), _)
      Li.lin([all(Cd.Val.con{x, ys}), one(x), all(ys), one(zs), in(zs)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{4n}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}, {==}, (entry.le(x, one(x), all(ys)), (all.zip(rest, ys, s), (one.in(zs), {==}))))
    case Nil{} Cd.Val.tup{_, _, _}:
      Empty.absurd(Ki.Le(all(vs), one(Ta.zip(ds, vs))), s)
    case Nil{} Cd.Val.lab{_}:
      Empty.absurd(Ki.Le(all(vs), one(Ta.zip(ds, vs))), s)
    case Nil{} Cd.Val.rfl{}:
      Empty.absurd(Ki.Le(all(vs), one(Ta.zip(ds, vs))), s)
    case Nil{} Cd.Val.opq{}:
      Empty.absurd(Ki.Le(all(vs), one(Ta.zip(ds, vs))), s)
    case Nil{} Cd.Val.fun{_, _, _}:
      Empty.absurd(Ki.Le(all(vs), one(Ta.zip(ds, vs))), s)
    case Nil{} Cd.Val.exp{_, _}:
      Empty.absurd(Ki.Le(all(vs), one(Ta.zip(ds, vs))), s)
    case Nil{} Cd.Val.pap{_, _, _}:
      Empty.absurd(Ki.Le(all(vs), one(Ta.zip(ds, vs))), s)
    case Nil{} Cd.Val.con{_, _}:
      Empty.absurd(Ki.Le(all(vs), one(Ta.zip(ds, vs))), s)
    case Con{_, _} Cd.Val.tup{_, _, _}:
      Empty.absurd(Ki.Le(all(vs), one(Ta.zip(ds, vs))), s)
    case Con{_, _} Cd.Val.lab{_}:
      Empty.absurd(Ki.Le(all(vs), one(Ta.zip(ds, vs))), s)
    case Con{_, _} Cd.Val.rfl{}:
      Empty.absurd(Ki.Le(all(vs), one(Ta.zip(ds, vs))), s)
    case Con{_, _} Cd.Val.opq{}:
      Empty.absurd(Ki.Le(all(vs), one(Ta.zip(ds, vs))), s)
    case Con{_, _} Cd.Val.fun{_, _, _}:
      Empty.absurd(Ki.Le(all(vs), one(Ta.zip(ds, vs))), s)
    case Con{_, _} Cd.Val.exp{_, _}:
      Empty.absurd(Ki.Le(all(vs), one(Ta.zip(ds, vs))), s)
    case Con{_, _} Cd.Val.pap{_, _, _}:
      Empty.absurd(Ki.Le(all(vs), one(Ta.zip(ds, vs))), s)
    case Con{_, _} Cd.Val.nil{}:
      Empty.absurd(Ki.Le(all(vs), one(Ta.zip(ds, vs))), s)
