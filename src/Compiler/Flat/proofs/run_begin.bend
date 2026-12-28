# flat: the values that a block starts with
# =========================================
#
# Where a block of the plain code starts (Drive/proofs/run.bend: Begins), K is at the code of
# the block, and its environment is what the levels of the block say.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ../../Drive/impl.bend as Dr
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/val_spec.bend as V
import ../../Drive/proofs/val_imm.bend as Vi
import ../../Drive/proofs/val_den.bend as Vd
import ../../Drive/proofs/tab_kit.bend as B
import ../../Drive/proofs/tab_syms.bend as Sy
import ../../Drive/proofs/code_sym.bend as Cy
import ../../Drive/proofs/tab_start.bend as St
import ../../Drive/proofs/tab_right.bend as Tr
import ../../Drive/proofs/call_goes.bend as Go
import ../../Drive/proofs/run_steps.bend as Rs
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_env.bend as Re
import ./run_shapes.bend as Sh
import ./run_step_env.bend as Se

# One value
# ---------

# the value j of the block stands for the value j of K's list
def den.at(ys: Cd.Val, env: Fl.Val, j: Nat, +E: D.Env, +v: Cd.Val, d: R.Is(D.Val.den(E, env), ys), h: R.Is(D.Rho.at(D.Rho.of(ys), j), v)) -> R.Is(D.Vals.den(Fl.Val.at(env, j), E), v):
  match ys:
    case Cd.Val.con{+y, +zs}:
      match env:
        case Fl.Val.con{+a, +b}:
          match j:
            case 0n:
              %B.some.inj(Cd.Val, y, v, h) : R.Is(D.Val.den(E, a), _)
              B.fst(R.Is(D.Val.den(E, a), y), R.Is(D.Val.den(E, b), zs), Sy.cons.at(D.Val.den(E, a), D.Val.den(E, b), y, zs, d))
            case 1n+i:
              den.at(zs, b, i, E, v, B.snd(R.Is(D.Val.den(E, a), y), R.Is(D.Val.den(E, b), zs), Sy.cons.at(D.Val.den(E, a), D.Val.den(E, b), y, zs, d)), h)
        case Fl.Val.nil{}:
          Sy.nil.con(R.Is(D.Vals.den(Fl.Val.at(Fl.Val.nil{}, j), E), v), y, zs, d)
        case Fl.Val.odd{k}:
          B.no(R.Is(D.Vals.den(Fl.Val.at(Fl.Val.odd{k}, j), E), v), Cd.Val.con{y, zs}, d)
        case Fl.Val.lab{+k}:
          Tr.not.con(Fl.Val.lab{k}, E, y, zs, R.Is(D.Vals.den(Fl.Val.at(Fl.Val.lab{k}, j), E), v), d, {==})
        case Fl.Val.rfl{}:
          Tr.not.con(Fl.Val.rfl{}, E, y, zs, R.Is(D.Vals.den(Fl.Val.at(Fl.Val.rfl{}, j), E), v), d, {==})
        case Fl.Val.opq{}:
          Tr.not.con(Fl.Val.opq{}, E, y, zs, R.Is(D.Vals.den(Fl.Val.at(Fl.Val.opq{}, j), E), v), d, {==})
        case Fl.Val.tup{+q, +a, +b}:
          Tr.not.con(Fl.Val.tup{q, a, b}, E, y, zs, R.Is(D.Vals.den(Fl.Val.at(Fl.Val.tup{q, a, b}, j), E), v), d, {==})
        case Fl.Val.ctor{+k, +vs}:
          Tr.not.con(Fl.Val.ctor{k, vs}, E, y, zs, R.Is(D.Vals.den(Fl.Val.at(Fl.Val.ctor{k, vs}, j), E), v), d, {==})
        case Fl.Val.nat{+n}:
          Tr.not.con(Fl.Val.nat{n}, E, y, zs, R.Is(D.Vals.den(Fl.Val.at(Fl.Val.nat{n}, j), E), v), d, {==})
        case Fl.Val.u32{+z}:
          Tr.not.con(Fl.Val.u32{z}, E, y, zs, R.Is(D.Vals.den(Fl.Val.at(Fl.Val.u32{z}, j), E), v), d, {==})
        case Fl.Val.word{+n, +w}:
          Tr.not.con(Fl.Val.word{n, w}, E, y, zs, R.Is(D.Vals.den(Fl.Val.at(Fl.Val.word{n, w}, j), E), v), d, {==})
        case Fl.Val.fun{+f, +vs}:
          Tr.not.con(Fl.Val.fun{f, vs}, E, y, zs, R.Is(D.Vals.den(Fl.Val.at(Fl.Val.fun{f, vs}, j), E), v), d, {==})
        case Fl.Val.exp{+f, +vs}:
          Tr.not.con(Fl.Val.exp{f, vs}, E, y, zs, R.Is(D.Vals.den(Fl.Val.at(Fl.Val.exp{f, vs}, j), E), v), d, {==})
    case Cd.Val.nil{}:
      B.no(R.Is(D.Vals.den(Fl.Val.at(env, j), E), v), v, h)
    case Cd.Val.lab{_}:
      B.no(R.Is(D.Vals.den(Fl.Val.at(env, j), E), v), v, h)
    case Cd.Val.rfl{}:
      B.no(R.Is(D.Vals.den(Fl.Val.at(env, j), E), v), v, h)
    case Cd.Val.opq{}:
      B.no(R.Is(D.Vals.den(Fl.Val.at(env, j), E), v), v, h)
    case Cd.Val.tup{_, _, _}:
      B.no(R.Is(D.Vals.den(Fl.Val.at(env, j), E), v), v, h)
    case Cd.Val.fun{_, _, _}:
      B.no(R.Is(D.Vals.den(Fl.Val.at(env, j), E), v), v, h)
    case Cd.Val.exp{_, _}:
      B.no(R.Is(D.Vals.den(Fl.Val.at(env, j), E), v), v, h)
    case Cd.Val.pap{_, _, _}:
      B.no(R.Is(D.Vals.den(Fl.Val.at(env, j), E), v), v, h)

# the values of the list v after the first i ones
def drop(i: Nat, v: Cd.Val) -> Cd.Val:
  match i:
    case 0n:
      v
    case 1n+p:
      match v:
        case Cd.Val.con{_, b}:
          drop(p, b)
        case v0:
          Cd.Val.nil{}

# the first value after them
def First(-ys: Cd.Val, -i: Nat, -y: Cd.Val, -z: Cd.Val) -> Data:
  R.P2(R.Is(D.Rho.at(D.Rho.of(ys), i), y), {drop(1n+i, ys) == z : Cd.Val})

def is_con(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.con{_, _}:
      True{}
    case _:
      False{}

def no.con(-G: Type, -v: Cd.Val, -y: Cd.Val, -z: Cd.Val, h: {False{} == is_con(v) : Bool}, e: {v == Cd.Val.con{y, z} : Cd.Val}) -> G:
  B.ff(G, Equal.trans(Bool, False{}, is_con(v), True{}, h, Equal.cong(Cd.Val, Bool, w => is_con(w), v, Cd.Val.con{y, z}, e)))

def drop.first(i: Nat, ys: Cd.Val, +y: Cd.Val, +z: Cd.Val, e: {drop(i, ys) == Cd.Val.con{y, z} : Cd.Val}) -> First(ys, i, y, z):
  match i ys:
    case 0n Cd.Val.con{+a, +b}:
      +p = {Sy.cons.at(Some{a}, Some{b}, y, z, Equal.cong(Cd.Val, Maybe<&2, Cd.Val>, v => Some{v}, Cd.Val.con{a, b}, Cd.Val.con{y, z}, e)) : R.P2(R.Is(Some{a}, y), R.Is(Some{b}, z))}
      (B.fst(R.Is(Some{a}, y), R.Is(Some{b}, z), p), B.some.inj(Cd.Val, b, z, B.snd(R.Is(Some{a}, y), R.Is(Some{b}, z), p)))
    case 1n+(+p) Cd.Val.con{_, b}:
      drop.first(p, b, y, z, e)
    case 0n Cd.Val.nil{}:
      no.con(First(Cd.Val.nil{}, 0n, y, z), Cd.Val.nil{}, y, z, {==}, e)
    case 0n Cd.Val.lab{+k}:
      no.con(First(Cd.Val.lab{k}, 0n, y, z), Cd.Val.lab{k}, y, z, {==}, e)
    case 0n Cd.Val.rfl{}:
      no.con(First(Cd.Val.rfl{}, 0n, y, z), Cd.Val.rfl{}, y, z, {==}, e)
    case 0n Cd.Val.opq{}:
      no.con(First(Cd.Val.opq{}, 0n, y, z), Cd.Val.opq{}, y, z, {==}, e)
    case 0n Cd.Val.tup{+q, +a, +b}:
      no.con(First(Cd.Val.tup{q, a, b}, 0n, y, z), Cd.Val.tup{q, a, b}, y, z, {==}, e)
    case 0n Cd.Val.fun{+d, +f, +vs}:
      no.con(First(Cd.Val.fun{d, f, vs}, 0n, y, z), Cd.Val.fun{d, f, vs}, y, z, {==}, e)
    case 0n Cd.Val.exp{+f, +vs}:
      no.con(First(Cd.Val.exp{f, vs}, 0n, y, z), Cd.Val.exp{f, vs}, y, z, {==}, e)
    case 0n Cd.Val.pap{+k, +d, +vs}:
      no.con(First(Cd.Val.pap{k, d, vs}, 0n, y, z), Cd.Val.pap{k, d, vs}, y, z, {==}, e)
    case 1n+(+p) Cd.Val.nil{}:
      no.con(First(Cd.Val.nil{}, 1n+p, y, z), Cd.Val.nil{}, y, z, {==}, e)
    case 1n+(+p) Cd.Val.lab{+k}:
      no.con(First(Cd.Val.lab{k}, 1n+p, y, z), Cd.Val.nil{}, y, z, {==}, e)
    case 1n+(+p) Cd.Val.rfl{}:
      no.con(First(Cd.Val.rfl{}, 1n+p, y, z), Cd.Val.nil{}, y, z, {==}, e)
    case 1n+(+p) Cd.Val.opq{}:
      no.con(First(Cd.Val.opq{}, 1n+p, y, z), Cd.Val.nil{}, y, z, {==}, e)
    case 1n+(+p) Cd.Val.tup{+q, +a, +b}:
      no.con(First(Cd.Val.tup{q, a, b}, 1n+p, y, z), Cd.Val.nil{}, y, z, {==}, e)
    case 1n+(+p) Cd.Val.fun{+d, +f, +vs}:
      no.con(First(Cd.Val.fun{d, f, vs}, 1n+p, y, z), Cd.Val.nil{}, y, z, {==}, e)
    case 1n+(+p) Cd.Val.exp{+f, +vs}:
      no.con(First(Cd.Val.exp{f, vs}, 1n+p, y, z), Cd.Val.nil{}, y, z, {==}, e)
    case 1n+(+p) Cd.Val.pap{+k, +d, +vs}:
      no.con(First(Cd.Val.pap{k, d, vs}, 1n+p, y, z), Cd.Val.nil{}, y, z, {==}, e)

# What the values are
# -------------------

# a list of values that fits n and ns has a first one
def fit.first(v: Cd.Val, +n: Nat, +ns: List<&2, Nat>, +h: R.True(D.Vals.fit.of(Con{n, ns}, v))) -> Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, z => R.P3({v == Cd.Val.con{y, z} : Cd.Val}, R.True(D.Val.fits(n, y)), R.True(D.Vals.fit.of(ns, z)))>>:
  match v:
    case Cd.Val.con{+a, +b}:
      (a, (b, ({==}, (B.and.l(D.Val.fits(n, a), D.Vals.fit.of(ns, b), h), B.and.r(D.Val.fits(n, a), D.Vals.fit.of(ns, b), h)))))
    case Cd.Val.nil{}:
      B.ff(Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, z => R.P3({Cd.Val.nil{} == Cd.Val.con{y, z} : Cd.Val}, R.True(D.Val.fits(n, y)), R.True(D.Vals.fit.of(ns, z)))>>, h)
    case Cd.Val.lab{+k}:
      B.ff(Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, z => R.P3({Cd.Val.lab{k} == Cd.Val.con{y, z} : Cd.Val}, R.True(D.Val.fits(n, y)), R.True(D.Vals.fit.of(ns, z)))>>, h)
    case Cd.Val.rfl{}:
      B.ff(Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, z => R.P3({Cd.Val.rfl{} == Cd.Val.con{y, z} : Cd.Val}, R.True(D.Val.fits(n, y)), R.True(D.Vals.fit.of(ns, z)))>>, h)
    case Cd.Val.opq{}:
      B.ff(Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, z => R.P3({Cd.Val.opq{} == Cd.Val.con{y, z} : Cd.Val}, R.True(D.Val.fits(n, y)), R.True(D.Vals.fit.of(ns, z)))>>, h)
    case Cd.Val.tup{+q, +a, +b}:
      B.ff(Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, z => R.P3({Cd.Val.tup{q, a, b} == Cd.Val.con{y, z} : Cd.Val}, R.True(D.Val.fits(n, y)), R.True(D.Vals.fit.of(ns, z)))>>, h)
    case Cd.Val.fun{+d, +f, +vs}:
      B.ff(Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, z => R.P3({Cd.Val.fun{d, f, vs} == Cd.Val.con{y, z} : Cd.Val}, R.True(D.Val.fits(n, y)), R.True(D.Vals.fit.of(ns, z)))>>, h)
    case Cd.Val.exp{+f, +vs}:
      B.ff(Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, z => R.P3({Cd.Val.exp{f, vs} == Cd.Val.con{y, z} : Cd.Val}, R.True(D.Val.fits(n, y)), R.True(D.Vals.fit.of(ns, z)))>>, h)
    case Cd.Val.pap{+k, +d, +vs}:
      B.ff(Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, z => R.P3({Cd.Val.pap{k, d, vs} == Cd.Val.con{y, z} : Cd.Val}, R.True(D.Val.fits(n, y)), R.True(D.Vals.fit.of(ns, z)))>>, h)

# the value j is the first one after i values
def loc.step(+n: Nat, +ns: List<&2, Nat>, +i: Nat, +j: Nat, +ys: Cd.Val, +x: Cd.Val, ej: {j == i : Nat}, a: R.Is(D.Rho.at(D.Rho.of(ys), j), x),
  h: Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, z => R.P3({drop(i, ys) == Cd.Val.con{y, z} : Cd.Val}, R.True(D.Val.fits(n, y)), R.True(D.Vals.fit.of(ns, z)))>>) -> R.P2(R.True(D.Val.fits(n, x)), R.True(D.Vals.fit.of(ns, drop(1n+i, ys)))):
  (+y, (+z, (e, (f, g)))) = h
  +p = {drop.first(i, ys, y, z, e) : First(ys, i, y, z)}
  +q = {B.fst(R.Is(D.Rho.at(D.Rho.of(ys), i), y), {drop(1n+i, ys) == z : Cd.Val}, p) : R.Is(D.Rho.at(D.Rho.of(ys), i), y)}
  +s = {B.some.inj(Cd.Val, y, x, Equal.trans(Maybe<&2, Cd.Val>, Some{y}, D.Rho.at(D.Rho.of(ys), i), Some{x}, Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(D.Rho.of(ys), i), Some{y}, q), (%ej : R.Is(D.Rho.at(D.Rho.of(ys), _), x); a))) : {y == x : Cd.Val}}
  ((%s : R.True(D.Val.fits(n, _)); f), (%Equal.sym(Cd.Val, drop(1n+i, ys), z, B.snd(R.Is(D.Rho.at(D.Rho.of(ys), i), y), {drop(1n+i, ys) == z : Cd.Val}, p)) : R.True(D.Vals.fit.of(ns, _)); g))

def fits.long(n: Nat, -x: Cd.Val, h: R.True(Nat.is_lt(0n, n)), f: R.True(D.Val.fits(n, x))) -> R.True(D.Val.is_long(n, x)):
  match n:
    case 0n:
      B.ff(R.True(D.Val.is_long(0n, x)), h)
    case 1n+_:
      f

# a constant that is a term stands for one
def imm.term(+E: D.Env, +v: Fl.Val, +x: Cd.Val, h: R.Is(D.Imm.den(D.Env.defs(E), v), x), t: R.True(Fl.Val.is_term(v))) -> R.True(Ks.Val.is_term(x)):
  %V.val.term(E, v, x, V.val.imm(E, v, x, h)) : R.True(_)
  t

def nil.long(-v: Fl.Val, +n: Nat, +x: Cd.Val, -kd: List<&2, Cd.Def>, ev: {v == Fl.Val.nil{} : Fl.Val}, en: {n == 0n : Nat}, a: R.Is(D.Imm.den(kd, v), x)) -> R.True(D.Val.is_long(n, x)):
  %Equal.sym(Nat, n, 0n, en) : R.True(D.Val.is_long(_, x))
  %B.some.inj(Cd.Val, Cd.Val.nil{}, x, (%ev : R.Is(D.Imm.den(kd, _), x); a)) : R.True(D.Val.is_long(0n, _))
  {==}

def nil.plain(-v: Fl.Val, ev: {v == Fl.Val.nil{} : Fl.Val}) -> R.True(Re.Imm.is_plain(v)):
  %Equal.sym(Fl.Val, v, Fl.Val.nil{}, ev) : R.True(Re.Imm.is_plain(_))
  {==}

# Captured values
# ---------------

def loc.done(+x: Cd.Val, +Y: Cd.Val, +rest: List<&2, Ps.Lv>, +i: Nat, +j: Nat, -n: Nat, +E: D.Env, +env: Fl.Val, +ys: Cd.Val, d: R.Is(D.Val.den(E, env), ys), a: R.Is(D.Rho.at(D.Rho.of(ys), j), x),
  h: R.P2(R.True(D.Val.fits(0n, x)), R.True(D.Vals.fit.of(Ps.Held.sizes(rest), drop(1n+i, ys)))), k: R.True(D.Vals.fit.of(Ps.Held.sizes(rest), drop(1n+i, ys))) -> Re.Lvs.are(rest, E, env, Y)) ->
  Re.Lvs.are(Con{Ps.Lv.term{Fl.Atom.loc{j}}, rest}, E, env, Cd.Val.con{x, Y}):
  (f, g) = h
  ((den.at(ys, env, j, E, x, d, a), f), k(g))

def list.done(+x: Cd.Val, +Y: Cd.Val, +rest: List<&2, Ps.Lv>, +i: Nat, +j: Nat, +n: Nat, +E: D.Env, +env: Fl.Val, +ys: Cd.Val, d: R.Is(D.Val.den(E, env), ys), hn: R.True(Nat.is_lt(0n, n)), a: R.Is(D.Rho.at(D.Rho.of(ys), j), x),
  h: R.P2(R.True(D.Val.fits(n, x)), R.True(D.Vals.fit.of(Ps.Held.sizes(rest), drop(1n+i, ys)))), k: R.True(D.Vals.fit.of(Ps.Held.sizes(rest), drop(1n+i, ys))) -> Re.Lvs.are(rest, E, env, Y)) ->
  Re.Lvs.are(Con{Ps.Lv.list{Fl.Atom.loc{j}, n}, rest}, E, env, Cd.Val.con{x, Y}):
  (f, g) = h
  ((den.at(ys, env, j, E, x, d, a), fits.long(n, x, hn, f)), k(g))

# LEMMA: the values from i on stand for the levels xs, which the block captured
def caught.are(xs: List<&2, Ps.Lv>, +i: Nat, +E: D.Env, +env: Fl.Val, +ys: Cd.Val, -X: Cd.Val, +d: R.Is(D.Val.den(E, env), ys), t: R.True(D.Vals.fit.of(Ps.Held.sizes(xs), drop(i, ys))), hc: Sh.Caught(xs, i),
  e: R.Is(D.Syms.den(D.Env.defs(E), D.Rho.of(ys), Ps.Syms.of(xs)), X)) -> Re.Lvs.are(xs, E, env, X):
  match xs:
    case Nil{}:
      %B.some.inj(Cd.Val, Cd.Val.nil{}, X, e) : Re.Lvs.are(Nil{}, E, env, _)
      Unit{}
    case Con{Ps.Lv.term{Fl.Atom.loc{+j}}, +rest}:
      (+ej, +k) = hc
      +kd = D.Env.defs(E)
      +r = D.Rho.of(ys)
      +f = {fit.first(drop(i, ys), 0n, Ps.Held.sizes(rest), t) : Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, z => R.P3({drop(i, ys) == Cd.Val.con{y, z} : Cd.Val}, R.True(D.Val.fits(0n, y)), R.True(D.Vals.fit.of(Ps.Held.sizes(rest), z)))>>}
      Cy.con.use(D.Rho.at(r, j), D.Syms.den(kd, r, Ps.Syms.of(rest)), Z => Re.Lvs.are(Con{Ps.Lv.term{Fl.Atom.loc{j}}, rest}, E, env, Z), X, e,
        x => Y => a => b => loc.done(x, Y, rest, i, j, 0n, E, env, ys, d, a, loc.step(0n, Ps.Held.sizes(rest), i, j, ys, x, ej, a, f), g => caught.are(rest, 1n+i, E, env, ys, Y, d, g, k, b)))
    case Con{Ps.Lv.term{Fl.Atom.imm{+v}}, +rest}:
      ((hp, ht), +k) = hc
      Cy.con.use(D.Imm.den(D.Env.defs(E), v), D.Syms.den(D.Env.defs(E), D.Rho.of(ys), Ps.Syms.of(rest)), Z => Re.Lvs.are(Con{Ps.Lv.term{Fl.Atom.imm{v}}, rest}, E, env, Z), X, e,
        x => Y => a => b => (((a, hp), imm.term(E, v, x, a, ht)), caught.are(rest, i, E, env, ys, Y, d, t, k, b)))
    case Con{Ps.Lv.list{Fl.Atom.loc{+j}, +n}, +rest}:
      (+ej, (hn, +k)) = hc
      +kd = D.Env.defs(E)
      +r = D.Rho.of(ys)
      +f = {fit.first(drop(i, ys), n, Ps.Held.sizes(rest), t) : Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, z => R.P3({drop(i, ys) == Cd.Val.con{y, z} : Cd.Val}, R.True(D.Val.fits(n, y)), R.True(D.Vals.fit.of(Ps.Held.sizes(rest), z)))>>}
      Cy.con.use(D.Rho.at(r, j), D.Syms.den(kd, r, Ps.Syms.of(rest)), Z => Re.Lvs.are(Con{Ps.Lv.list{Fl.Atom.loc{j}, n}, rest}, E, env, Z), X, e,
        x => Y => a => b => list.done(x, Y, rest, i, j, n, E, env, ys, d, hn, a, loc.step(n, Ps.Held.sizes(rest), i, j, ys, x, ej, a, f), g => caught.are(rest, 1n+i, E, env, ys, Y, d, g, k, b)))
    case Con{Ps.Lv.list{Fl.Atom.imm{+v}, +n}, +rest}:
      (+ev, (+en, +k)) = hc
      Cy.con.use(D.Imm.den(D.Env.defs(E), v), D.Syms.den(D.Env.defs(E), D.Rho.of(ys), Ps.Syms.of(rest)), Z => Re.Lvs.are(Con{Ps.Lv.list{Fl.Atom.imm{v}, n}, rest}, E, env, Z), X, e,
        x => Y => a => b => (((a, nil.plain(v, ev)), nil.long(v, n, x, D.Env.defs(E), ev, en, a)), caught.are(rest, i, E, env, ys, Y, d, t, k, b)))
    case Con{Ps.Lv.con{+j, +a, +b}, +rest}:
      Empty.absurd(Re.Lvs.are(Con{Ps.Lv.con{j, a, b}, rest}, E, env, X), hc)

# one more value at the end
def snoc.are(xs: List<&2, Ps.Lv>, +l: Ps.Lv, +E: D.Env, +env: Fl.Val, +X: Cd.Val, +y: Cd.Val, h: Re.Lvs.are(xs, E, env, X), g: Re.Lv.is(l, E, env, y)) -> Re.Lvs.are(Ps.Lvs.append(xs, [l]), E, env, Cd.Val.snoc(X, y)):
  match xs:
    case Nil{}:
      Se.nil.use(X, E, env, Z => Re.Lvs.are([l], E, env, Cd.Val.snoc(Z, y)), h, (g, Unit{}))
    case Con{+x, +rest}:
      Se.con.use(X, x, rest, E, env, Z => Re.Lvs.are(Con{x, Ps.Lvs.append(rest, [l])}, E, env, Cd.Val.snoc(Z, y)), h, u => Y => a => b => (a, snoc.are(rest, l, E, env, Y, y, b, g)))

# Places
# ------

def when.use(ok: Bool, -v: Unit -> Maybe<&2, Cd.Step>, -s: Cd.Step, -G: Type, e: {D.Step.when(ok, v) == Some{s} : Maybe<&2, Cd.Step>}, f: @+a: R.True(ok) -> @+b: {v(Unit{}) == Some{s} : Maybe<&2, Cd.Step>} -> G) -> G:
  match ok:
    case True{}:
      f({==})(e)
    case False{}:
      B.none.some(Cd.Step, G, s, e)

# what is known where the block starts: its values fit l, it has m of them, and K is at the
# place that the body b says
def Began(-l: D.Fit, -b: Dr.Body, -m: Nat, -E: D.Env, -env: Fl.Val, -kf: List<&2, Cd.Frame>, -s: Cd.Step, -ys: Cd.Val) -> Data:
  R.P4(R.Is(D.Val.den(E, env), ys), R.True(D.Vals.fit(l, ys)), {Fl.Val.length(env) == m : Nat}, {D.Body.pos(b, D.Env.defs(E), D.Rho.of(ys), kf) == Some{s} : Maybe<&2, Cd.Step>})

def tab.length(+m: Nat, +env: Fl.Val, h: R.True(D.Tab.fits(False{}, Dr.Tab{Go.seq(m), m, m}, env))) -> {m == Fl.Val.length(env) : Nat}:
  Rs.nat.eq(m, Fl.Val.length(env), B.and.l(Nat.is_eq(m, Fl.Val.length(env)), D.Ents.fit(D.Ix.list(Go.seq(m), m), env), B.and.r(D.Ents.are_right(Go.seq(m), m, m), Bool.and(Nat.is_eq(m, Fl.Val.length(env)), D.Ents.fit(D.Ix.list(Go.seq(m), m), env)), h)))

def began.end(+ys: Cd.Val, -l: D.Fit, +b: Dr.Body, +m: Nat, +E: D.Env, +env: Fl.Val, +kf: List<&2, Cd.Frame>, -s: Cd.Step, +q: {D.Val.den(E, env) == Some{ys} : Maybe<&2, Cd.Val>}, t: R.True(D.Vals.fit(l, ys)), +n: {m == Fl.Val.length(env) : Nat},
  p: {D.Body.pos(b, D.Env.defs(E), D.Ents.eval(D.Env.defs(E), D.Ix.list(Go.seq(m), m), D.Rho.of(ys)), kf) == Some{s} : Maybe<&2, Cd.Step>}) -> Sigma<&2, &2, Cd.Val, ys => Began(l, b, m, E, env, kf, s, ys)>:
  +kd = D.Env.defs(E)
  +r = D.Rho.of(ys)
  +o = {Go.seq.all(m, kd, r, Equal.trans(Nat, D.Rho.length(r), Fl.Val.length(env), m, Equal.sym(Nat, Fl.Val.length(env), D.Rho.length(r), St.den.length(env, E, ys, q)), Equal.sym(Nat, m, Fl.Val.length(env), n))) : {D.Ents.eval(kd, D.Ix.list(Go.seq(m), m), r) == r : D.Rho()}}
  (ys, (q, (t, (Equal.sym(Nat, m, Fl.Val.length(env), n), (%o : {D.Body.pos(b, kd, _, kf) == Some{s} : Maybe<&2, Cd.Step>}; p)))))

def began.of(den: Maybe<&2, Cd.Val>, +l: D.Fit, +b: Dr.Body, +m: Nat, +E: D.Env, +env: Fl.Val, +kf: List<&2, Cd.Frame>, +s: Cd.Step, +q: {D.Val.den(E, env) == den : Maybe<&2, Cd.Val>},
  e: {D.Tpl.pos.of(den, l, b, Dr.Tab{Go.seq(m), m, m}, D.Env.defs(E), env, kf) == Some{s} : Maybe<&2, Cd.Step>}) -> Sigma<&2, &2, Cd.Val, ys => Began(l, b, m, E, env, kf, s, ys)>:
  match den:
    case None{}:
      B.none.some(Cd.Step, Sigma<&2, &2, Cd.Val, ys => Began(l, b, m, E, env, kf, s, ys)>, s, e)
    case Some{+ys}:
      +t = {Dr.Tab{Go.seq(m), m, m} : Dr.Tab}
      +kd = D.Env.defs(E)
      when.use(Bool.and(D.Vals.fit(l, ys), D.Tab.fits(False{}, t, env)), u => D.Body.pos(b, kd, D.Tab.eval(kd, t, D.Rho.of(ys)), kf), s, Sigma<&2, &2, Cd.Val, ys => Began(l, b, m, E, env, kf, s, ys)>, e,
        a => p => began.end(ys, l, b, m, E, env, kf, s, q, B.and.l(D.Vals.fit(l, ys), D.Tab.fits(False{}, t, env), a), tab.length(m, env, B.and.r(D.Vals.fit(l, ys), D.Tab.fits(False{}, t, env), a)), p))

# LEMMA: the place of a block that has m values
def began.at(+l: D.Fit, +b: Dr.Body, +m: Nat, +E: D.Env, +env: Fl.Val, +kf: List<&2, Cd.Frame>, +s: Cd.Step, e: {D.Tpl.pos.of(D.Val.den(E, env), l, b, Dr.Tab.args(m), D.Env.defs(E), env, kf) == Some{s} : Maybe<&2, Cd.Step>}) ->
  Sigma<&2, &2, Cd.Val, ys => Began(l, b, m, E, env, kf, s, ys)>:
  began.of(D.Val.den(E, env), l, b, m, E, env, kf, s, {==}, (%Go.args.tab(m) : {D.Tpl.pos.of(D.Val.den(E, env), l, b, _, D.Env.defs(E), env, kf) == Some{s} : Maybe<&2, Cd.Step>}; e))

# where K is, with the values of a frame or of a function, X, and the one that comes last, y
def Pushed(-f: Cd.Code, -vs: List<&2, Dr.Sym>, -kd: List<&2, Cd.Def>, -p: D.Rho(), -kf: List<&2, Cd.Frame>, -s: Cd.Step) -> Data:
  Sigma<&2, &2, Cd.Val, X => Sigma<&2, &2, Cd.Val, y => R.P3(R.Is(D.Syms.den(kd, p, vs), X), R.Is(D.Rho.at(p, 0n), y), {Cd.Step.next{Cd.State{f, Cd.Val.snoc(X, y), kf}} == s : Cd.Step})>>

def step.inj(-a: Cd.Step, -b: Cd.Step, e: {Some{a} == Some{b} : Maybe<&2, Cd.Step>}) -> {a == b : Cd.Step}:
  B.some.inj(Cd.Step, a, b, e)

def frame.pos(m: Maybe<&2, Cd.Val>, n: Maybe<&2, Cd.Val>, +f: Cd.Code, -vs: List<&2, Dr.Sym>, -kd: List<&2, Cd.Def>, -p: D.Rho(), +kf: List<&2, Cd.Frame>, +s: Cd.Step, em: {D.Syms.den(kd, p, vs) == m : Maybe<&2, Cd.Val>}, en: {D.Rho.at(p, 0n) == n : Maybe<&2, Cd.Val>},
  e: {D.Frames.then(D.Frame.cons(f, m, Some{kf}), gs => D.Step.map(n, x => Cd.Step.ret(x, gs))) == Some{s} : Maybe<&2, Cd.Step>}) -> Pushed(f, vs, kd, p, kf, s):
  match m n:
    case Some{+X} Some{+y}:
      (X, (y, (em, (en, step.inj(Cd.Step.next{Cd.State{f, Cd.Val.snoc(X, y), kf}}, s, e)))))
    case Some{_} None{}:
      B.none.some(Cd.Step, Pushed(f, vs, kd, p, kf, s), s, e)
    case None{} _:
      B.none.some(Cd.Step, Pushed(f, vs, kd, p, kf, s), s, e)

def fun.pos(m: Maybe<&2, Cd.Val>, n: Maybe<&2, Cd.Val>, +f: Cd.Code, -vs: List<&2, Dr.Sym>, -kd: List<&2, Cd.Def>, -p: D.Rho(), +kf: List<&2, Cd.Frame>, +s: Cd.Step, em: {D.Syms.den(kd, p, vs) == m : Maybe<&2, Cd.Val>}, en: {D.Rho.at(p, 0n) == n : Maybe<&2, Cd.Val>},
  e: {D.Step.map2(m, n, xs => x => Cd.Step.next{Cd.State{f, Cd.Val.snoc(xs, x), kf}}) == Some{s} : Maybe<&2, Cd.Step>}) -> Pushed(f, vs, kd, p, kf, s):
  match m n:
    case Some{+X} Some{+y}:
      (X, (y, (em, (en, step.inj(Cd.Step.next{Cd.State{f, Cd.Val.snoc(X, y), kf}}, s, e)))))
    case Some{_} None{}:
      B.none.some(Cd.Step, Pushed(f, vs, kd, p, kf, s), s, e)
    case None{} _:
      B.none.some(Cd.Step, Pushed(f, vs, kd, p, kf, s), s, e)

# where K is, with the values X of another block
def go.pos(m: Maybe<&2, Cd.Val>, +c: Cd.Code, -vs: List<&2, Dr.Sym>, -kd: List<&2, Cd.Def>, -p: D.Rho(), +kf: List<&2, Cd.Frame>, +s: Cd.Step, em: {D.Syms.den(kd, p, vs) == m : Maybe<&2, Cd.Val>},
  e: {D.Step.map(m, xs => Cd.Step.next{Cd.State{c, xs, kf}}) == Some{s} : Maybe<&2, Cd.Step>}) -> Sigma<&2, &2, Cd.Val, X => R.P2(R.Is(D.Syms.den(kd, p, vs), X), {Cd.Step.next{Cd.State{c, X, kf}} == s : Cd.Step})>:
  match m:
    case Some{+X}:
      (X, (em, step.inj(Cd.Step.next{Cd.State{c, X, kf}}, s, e)))
    case None{}:
      B.none.some(Cd.Step, Sigma<&2, &2, Cd.Val, X => R.P2(R.Is(D.Syms.den(kd, p, vs), X), {Cd.Step.next{Cd.State{c, X, kf}} == s : Cd.Step})>, s, e)
