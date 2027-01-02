# Programs: the runtime's own blocks (the law rt.ok)
# ==================================================
#
# The frames of a pair, those that wait for a function or an argument, and the thunk that is
# stuck. Each frame has a block of one or two instructions, and K's frame has a code that
# does the same.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./run.bend as N
import ./run_kit.bend as Rk
import ./run_spec.bend as S
import ./val_kit.bend as K
import ./val_spec.bend as V
import ./val_den.bend as Vd
import ./tab_nat.bend as W
import ./tab_less.bend as L
import ./tab_begin.bend as Tb
import ./code_run.bend as Rn
import ./step_place.bend as Pl
import ./step_wait.bend as Wa
import ./step_eval.bend as Ev
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/arith.bend as A1
import ../../../Shared/proofs/lin.bend as L1
import ../../Select/proofs/terms.bend as Te
import ./terms.bend as Te2

# The values of a frame
# ---------------------

# what follows the first two values
def Tail(ys: Cd.Val) -> Cd.Val:
  match ys:
    case Cd.Val.con{_, Cd.Val.con{_, zs}}:
      zs
    case _:
      Cd.Val.nil{}

# a value of Flow that is a term stands for no list
def not.term(-G: Type, +E: D.Env, +r: Fl.Val, +z: Cd.Val, d: R.Is(D.Val.den(E, r), z), e: K1.No(Ks.Val.is_term(z)), t: K1.Yes(Fl.Val.is_term(r))) -> G:
  K1.ft(G, (%t : {_ == False{} : Bool}; %e : {Fl.Val.is_term(r) == _ : Bool}; V.val.term(E, r, z, d)))

# nothing but the empty list stands for a list and has no value
def nil.only(r: Fl.Val, +E: D.Env, +z: Cd.Val, +d: R.Is(D.Val.den(E, r), z), +e: K1.No(Ks.Val.is_term(z)), n: {Fl.Val.length(r) == 0n : Nat}) -> {r == Fl.Val.nil{} : Fl.Val}:
  match r:
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a, +b}:
      K1.ff({r == Fl.Val.nil{} : Fl.Val}, Equal.cong(Nat, Bool, m => Nat.is_eq(m, 0n), 1n+Fl.Val.length(b), 0n, n))
    case Fl.Val.odd{+j}:
      K.no.use({r == Fl.Val.nil{} : Fl.Val}, z, d)
    case Fl.Val.lab{+k}:
      not.term({r == Fl.Val.nil{} : Fl.Val}, E, r, z, d, e, {==})
    case Fl.Val.rfl{}:
      not.term({r == Fl.Val.nil{} : Fl.Val}, E, r, z, d, e, {==})
    case Fl.Val.opq{}:
      not.term({r == Fl.Val.nil{} : Fl.Val}, E, r, z, d, e, {==})
    case Fl.Val.tup{+q, +a, +b}:
      not.term({r == Fl.Val.nil{} : Fl.Val}, E, r, z, d, e, {==})
    case Fl.Val.ctor{+k, +vs}:
      not.term({r == Fl.Val.nil{} : Fl.Val}, E, r, z, d, e, {==})
    case Fl.Val.nat{+i}:
      not.term({r == Fl.Val.nil{} : Fl.Val}, E, r, z, d, e, {==})
    case Fl.Val.u32{+w}:
      not.term({r == Fl.Val.nil{} : Fl.Val}, E, r, z, d, e, {==})
    case Fl.Val.word{+i, +w}:
      not.term({r == Fl.Val.nil{} : Fl.Val}, E, r, z, d, e, {==})
    case Fl.Val.fun{+f, +vs}:
      not.term({r == Fl.Val.nil{} : Fl.Val}, E, r, z, d, e, {==})
    case Fl.Val.exp{+f, +vs}:
      not.term({r == Fl.Val.nil{} : Fl.Val}, E, r, z, d, e, {==})

# a frame's block starts with two values: a, which it waited for, and b, which it held. y
# and z: what they are in K
def Two(-E: D.Env, -env: Fl.Val, -ys: Cd.Val) -> Data:
  Sigma<&2, &2, Fl.Val, a => Sigma<&2, &2, Fl.Val, b => Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, z =>
    K1.P4({env == Te.con.con(a, b) : Fl.Val}, R.Is(D.Val.den(E, a), y), R.Is(D.Val.den(E, b), z), {ys == Te2.con.con(y, z) : Cd.Val})>>>>

def two.rest(rest: Fl.Val, +E: D.Env, +a: Fl.Val, +y: Cd.Val, +zs: Cd.Val, +da: R.Is(D.Val.den(E, a), y), dr: R.Is(D.Val.den(E, rest), zs), +n: {Fl.Val.length(rest) == 1n : Nat}) -> K1.No(Ks.Val.is_term(Tail(Cd.Val.con{y, zs}))) -> Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}):
  match rest:
    case Fl.Val.con{+b, +r}:
      K.con.use(D.Val.den(E, b), D.Val.den(E, r), xs => K1.No(Ks.Val.is_term(Tail(Cd.Val.con{y, xs}))) -> Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, xs}), zs, dr,
        +z => +zt => db => +dt => +e => (a, (b, (y, (z, ((%Equal.sym(Fl.Val, r, Fl.Val.nil{}, nil.only(r, E, zt, dt, e, (%n : {K1.pred(1n+Fl.Val.length(r)) == K1.pred(_) : Nat}; {==}))) : {Fl.Val.con{a, Fl.Val.con{b, _}} == Te.con.con(a, b) : Fl.Val}; {==}), (da, (db, (%K1.some.inj(Cd.Val, Cd.Val.nil{}, zt, (%nil.only(r, E, zt, dt, e, (%n : {K1.pred(1n+Fl.Val.length(r)) == K1.pred(_) : Nat}; {==})) : R.Is(D.Val.den(E, _), zt); dt)) : {Cd.Val.con{y, Cd.Val.con{z, _}} == Te2.con.con(y, z) : Cd.Val}; {==})))))))))
    case Fl.Val.lab{_}:
      e => K1.ff(Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 1n), 0n, 1n, n))
    case Fl.Val.rfl{}:
      e => K1.ff(Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 1n), 0n, 1n, n))
    case Fl.Val.opq{}:
      e => K1.ff(Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 1n), 0n, 1n, n))
    case Fl.Val.tup{_, _, _}:
      e => K1.ff(Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 1n), 0n, 1n, n))
    case Fl.Val.ctor{_, _}:
      e => K1.ff(Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 1n), 0n, 1n, n))
    case Fl.Val.nat{_}:
      e => K1.ff(Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 1n), 0n, 1n, n))
    case Fl.Val.u32{_}:
      e => K1.ff(Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 1n), 0n, 1n, n))
    case Fl.Val.word{_, _}:
      e => K1.ff(Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 1n), 0n, 1n, n))
    case Fl.Val.odd{_}:
      e => K1.ff(Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 1n), 0n, 1n, n))
    case Fl.Val.fun{_, _}:
      e => K1.ff(Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 1n), 0n, 1n, n))
    case Fl.Val.exp{_, _}:
      e => K1.ff(Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 1n), 0n, 1n, n))
    case Fl.Val.nil{}:
      e => K1.ff(Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 1n), 0n, 1n, n))

def two.of(env: Fl.Val, +E: D.Env, +ys: Cd.Val, d: R.Is(D.Val.den(E, env), ys), +n: {Fl.Val.length(env) == 2n : Nat}) -> K1.No(Ks.Val.is_term(Tail(ys))) -> Two(E, env, ys):
  match env:
    case Fl.Val.con{+a, +rest}:
      K.con.use(D.Val.den(E, a), D.Val.den(E, rest), xs => K1.No(Ks.Val.is_term(Tail(xs))) -> Two(E, env, xs), ys, d,
        y => zs => da => dr => two.rest(rest, E, a, y, zs, da, dr, (%n : {K1.pred(1n+Fl.Val.length(rest)) == K1.pred(_) : Nat}; {==})))
    case Fl.Val.lab{_}:
      e => K1.ff(Two(E, env, ys), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 2n), 0n, 2n, n))
    case Fl.Val.rfl{}:
      e => K1.ff(Two(E, env, ys), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 2n), 0n, 2n, n))
    case Fl.Val.opq{}:
      e => K1.ff(Two(E, env, ys), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 2n), 0n, 2n, n))
    case Fl.Val.tup{_, _, _}:
      e => K1.ff(Two(E, env, ys), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 2n), 0n, 2n, n))
    case Fl.Val.ctor{_, _}:
      e => K1.ff(Two(E, env, ys), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 2n), 0n, 2n, n))
    case Fl.Val.nat{_}:
      e => K1.ff(Two(E, env, ys), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 2n), 0n, 2n, n))
    case Fl.Val.u32{_}:
      e => K1.ff(Two(E, env, ys), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 2n), 0n, 2n, n))
    case Fl.Val.word{_, _}:
      e => K1.ff(Two(E, env, ys), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 2n), 0n, 2n, n))
    case Fl.Val.odd{_}:
      e => K1.ff(Two(E, env, ys), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 2n), 0n, 2n, n))
    case Fl.Val.fun{_, _}:
      e => K1.ff(Two(E, env, ys), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 2n), 0n, 2n, n))
    case Fl.Val.exp{_, _}:
      e => K1.ff(Two(E, env, ys), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 2n), 0n, 2n, n))
    case Fl.Val.nil{}:
      e => K1.ff(Two(E, env, ys), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 2n), 0n, 2n, n))

# the list ys has no more than two values, whatever the block gets (l)
def terms.tail(ys: Cd.Val, h: K1.Yes(Ks.Val.are_terms(ys))) -> K1.No(Ks.Val.is_term(Tail(ys))):
  match ys:
    case Cd.Val.con{+a, Cd.Val.con{+b, +zs}}:
      K.terms.list(zs, K1.and.r(Ks.Val.is_term(b), Ks.Val.are_terms(zs), K1.and.r(Ks.Val.is_term(a), Bool.and(Ks.Val.is_term(b), Ks.Val.are_terms(zs)), h)))
    case Cd.Val.con{_, Cd.Val.lab{_}}:
      {==}
    case Cd.Val.con{_, Cd.Val.rfl{}}:
      {==}
    case Cd.Val.con{_, Cd.Val.opq{}}:
      {==}
    case Cd.Val.con{_, Cd.Val.tup{_, _, _}}:
      {==}
    case Cd.Val.con{_, Cd.Val.fun{_, _, _}}:
      {==}
    case Cd.Val.con{_, Cd.Val.exp{_, _}}:
      {==}
    case Cd.Val.con{_, Cd.Val.pap{_, _, _}}:
      {==}
    case Cd.Val.con{_, Cd.Val.nil{}}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}

def held.tail(ys: Cd.Val, h: K1.Yes(D.Vals.fit.of([0n, 1n], ys))) -> K1.No(Ks.Val.is_term(Tail(ys))):
  match ys:
    case Cd.Val.con{_, Cd.Val.con{_, Cd.Val.nil{}}}:
      {==}
    case Cd.Val.con{_, Cd.Val.con{_, Cd.Val.con{_, _}}}:
      {==}
    case Cd.Val.con{+a, Cd.Val.con{+b, Cd.Val.lab{_}}}:
      K1.ff(K1.No(True{}), K1.and.r(D.Val.fits(1n, b), False{}, K1.and.r(D.Val.fits(0n, a), Bool.and(D.Val.fits(1n, b), False{}), h)))
    case Cd.Val.con{+a, Cd.Val.con{+b, Cd.Val.rfl{}}}:
      K1.ff(K1.No(True{}), K1.and.r(D.Val.fits(1n, b), False{}, K1.and.r(D.Val.fits(0n, a), Bool.and(D.Val.fits(1n, b), False{}), h)))
    case Cd.Val.con{+a, Cd.Val.con{+b, Cd.Val.opq{}}}:
      K1.ff(K1.No(True{}), K1.and.r(D.Val.fits(1n, b), False{}, K1.and.r(D.Val.fits(0n, a), Bool.and(D.Val.fits(1n, b), False{}), h)))
    case Cd.Val.con{+a, Cd.Val.con{+b, Cd.Val.tup{_, _, _}}}:
      K1.ff(K1.No(True{}), K1.and.r(D.Val.fits(1n, b), False{}, K1.and.r(D.Val.fits(0n, a), Bool.and(D.Val.fits(1n, b), False{}), h)))
    case Cd.Val.con{+a, Cd.Val.con{+b, Cd.Val.fun{_, _, _}}}:
      K1.ff(K1.No(True{}), K1.and.r(D.Val.fits(1n, b), False{}, K1.and.r(D.Val.fits(0n, a), Bool.and(D.Val.fits(1n, b), False{}), h)))
    case Cd.Val.con{+a, Cd.Val.con{+b, Cd.Val.exp{_, _}}}:
      K1.ff(K1.No(True{}), K1.and.r(D.Val.fits(1n, b), False{}, K1.and.r(D.Val.fits(0n, a), Bool.and(D.Val.fits(1n, b), False{}), h)))
    case Cd.Val.con{+a, Cd.Val.con{+b, Cd.Val.pap{_, _, _}}}:
      K1.ff(K1.No(True{}), K1.and.r(D.Val.fits(1n, b), False{}, K1.and.r(D.Val.fits(0n, a), Bool.and(D.Val.fits(1n, b), False{}), h)))
    case Cd.Val.con{_, Cd.Val.lab{_}}:
      {==}
    case Cd.Val.con{_, Cd.Val.rfl{}}:
      {==}
    case Cd.Val.con{_, Cd.Val.opq{}}:
      {==}
    case Cd.Val.con{_, Cd.Val.tup{_, _, _}}:
      {==}
    case Cd.Val.con{_, Cd.Val.fun{_, _, _}}:
      {==}
    case Cd.Val.con{_, Cd.Val.exp{_, _}}:
      {==}
    case Cd.Val.con{_, Cd.Val.pap{_, _, _}}:
      {==}
    case Cd.Val.con{_, Cd.Val.nil{}}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}

# Starts
# ------

# the template of a frame with the code c
def Frame.tpl(c: Cd.Code) -> Dr.Tpl:
  Dr.Tpl{Fl.Way.frame{}, Dr.Body.frs{[Dr.Fr{c, [Dr.Sym.nam{1n}], Dr.Mark.one{}}]}, Dr.Tab.args(2n), False{}}

# K takes the frame of the code c off, with the value y that it waited for and z that it held
def Runs.at(c: Cd.Code, y: Cd.Val, z: Cd.Val, kf: List<&2, Cd.Frame>) -> Cd.State:
  Cd.State{c, Te2.con.con(z, y), kf}

# what a block for the frame c has at its start. l: what it gets
def Starts(-l: D.Fit, -c: Cd.Code, -x: R.Cx, -n: Nat, -env: Fl.Val, -kf: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, Fl.Val, a => Sigma<&2, &2, Fl.Val, b => Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, z =>
    R.P5({env == Te.con.con(a, b) : Fl.Val}, R.is.den(x, a, y), R.is.den(x, b, z), K1.Yes(D.Vals.fit(D.Fit.start(l, Fl.Way.frame{}), Te2.con.con(y, z))),
      {R.Cx.at(x, n) == Cd.Step.next{Runs.at(c, y, z, kf)} : Cd.Step})>>>>

def step.some(-a: Cd.Step, -b: Cd.Step, e: {Some{a} == Some{b} : Maybe<&2, Cd.Step>}) -> {b == a : Cd.Step}:
  Equal.sym(Cd.Step, a, b, K1.some.inj(Cd.Step, a, b, e))

# K is at the place of the template: so it is at the code c
def pos.body(l: D.Fit, +c: Cd.Code, +E: D.Env, +env: Fl.Val, +ys: Maybe<&2, Cd.Val>, +kf: List<&2, Cd.Frame>) -> Maybe<&2, Cd.Step>:
  D.Tpl.pos.of(ys, D.Fit.start(l, Fl.Way.frame{}), Dr.Body.frs{[Dr.Fr{c, [Dr.Sym.nam{1n}], Dr.Mark.one{}}]}, Dr.Tab.args(2n), D.Env.defs(E), env, kf)

# The run of K goes on
# --------------------

# K was at a step more than n when it came to the end s of a block; there it hands on p
def end.gets(+x: R.Cx, +n: Nat, +m: Nat, +s: Cd.State, +w: Nat, +c: Nat, l: K1.Yes(Nat.is_lt(n, 1n+m)), +e: {R.Cx.at(x, m) == Cd.Step.next{s} : Cd.Step}, h: {Sp.State.words(R.Cx.defs(x), s) == Some{w} : Maybe<&2, Nat>}) -> N.Gets(x, n, R.step.defs(x, s), c, w):
  (1n+m, (l, (Rn.at.next(x, m, s, e), (False{}, (w, ((m, (s, (A1.lt.next(m), (e, h)))), L1.le.up(c, w)))))))

# The frames of a pair
# --------------------

def both.terms(+y: Cd.Val, +z: Cd.Val, +f: K1.Yes(D.Vals.fit(D.Fit.terms{}, Te2.con.con(y, z)))) -> K1.P2(K1.Yes(Ks.Val.is_term(y)), K1.Yes(Ks.Val.is_term(z))):
  (K1.and.l(Ks.Val.is_term(y), Bool.and(Ks.Val.is_term(z), True{}), f), K1.and.l(Ks.Val.is_term(z), True{}, K1.and.r(Ks.Val.is_term(y), Bool.and(Ks.Val.is_term(z), True{}), f)))

# the first block of a pair: it holds the first component, and evaluates the second one
def first.code(q: Bk.Quan) -> Fl.Code:
  Fl.Code.push{Fl.Rt.pair_b(q), [Fl.Atom.loc{0n}], Fl.Code.eval{Fl.Atom.loc{1n}}}

# the second one: it holds the first component, and makes the pair
def second.code(q: Bk.Quan) -> Fl.Code:
  Fl.Code.op{Fl.Op.tup{q, Fl.Atom.loc{1n}, Fl.Atom.loc{0n}}, Fl.Code.ret{Fl.Atom.loc{2n}}}

def term.back(+E: D.Env, +a: Fl.Val, +y: Cd.Val, d: R.Is(D.Val.den(E, a), y), t: K1.Yes(Ks.Val.is_term(y))) -> K1.Yes(Fl.Val.is_term(a)):
  %t : {Fl.Val.is_term(a) == _ : Bool}
  V.val.term(E, a, y, d)

# Calls
# -----

# K hands on u and v at the end of a block
def two.gets(+x: R.Cx, +n: Nat, +s: Cd.State, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, +at: {R.Cx.at(x, n) == Cd.Step.next{s} : Cd.Step}, h: {Sp.State.words(R.Cx.defs(x), s) == Some{Nat.add(Nat.add(Sp.Val.words(u, False{}), Sp.Val.words(v, False{})), Sp.Frames.words(kf))} : Maybe<&2, Nat>}) ->
  N.Gets(x, n, R.step.defs(x, s), 0n, R.add.Hands(u, v, kf)):
  %K1.add.assoc(Sp.Val.words(u, False{}), Sp.Val.words(v, False{}), Sp.Frames.words(kf)) : N.Gets(x, n, R.step.defs(x, s), 0n, _)
  end.gets(x, n, n, s, Nat.add(Nat.add(Sp.Val.words(u, False{}), Sp.Val.words(v, False{})), Sp.Frames.words(kf)), 0n, A1.lt.next(n), at, h)

def long.terms(z: Cd.Val, h: K1.Yes(D.Val.fits(1n, z))) -> K1.Yes(Ks.Val.are_terms(z)):
  match z:
    case Cd.Val.con{_, _}:
      h
    case Cd.Val.lab{_}:
      K1.ff(K1.Yes(Ks.Val.are_terms(z)), h)
    case Cd.Val.rfl{}:
      K1.ff(K1.Yes(Ks.Val.are_terms(z)), h)
    case Cd.Val.opq{}:
      K1.ff(K1.Yes(Ks.Val.are_terms(z)), h)
    case Cd.Val.tup{_, _, _}:
      K1.ff(K1.Yes(Ks.Val.are_terms(z)), h)
    case Cd.Val.fun{_, _, _}:
      K1.ff(K1.Yes(Ks.Val.are_terms(z)), h)
    case Cd.Val.exp{_, _}:
      K1.ff(K1.Yes(Ks.Val.are_terms(z)), h)
    case Cd.Val.pap{_, _, _}:
      K1.ff(K1.Yes(Ks.Val.are_terms(z)), h)
    case Cd.Val.nil{}:
      K1.ff(K1.Yes(Ks.Val.are_terms(z)), h)

# Blocks
# ------

# a block that is right for each two values that its frame can have
def from.starts(-l: D.Fit, -c: Cd.Code, -p: Fs.Prog, -x: R.Cx, -n: Nat, -r: Nat, -env: Fl.Val, -fs: List<&2, Fl.Frame>, -kf: List<&2, Cd.Frame>, -k: Fl.Code, h: Starts(l, c, x, n, env, kf),
  f: @+a: Fl.Val -> @+b: Fl.Val -> @+y: Cd.Val -> @+z: Cd.Val -> @+da: R.is.den(x, a, y) -> @+db: R.is.den(x, b, z) -> @+f: K1.Yes(D.Vals.fit(D.Fit.start(l, Fl.Way.frame{}), Te2.con.con(y, z))) ->
    @+at: {R.Cx.at(x, n) == Cd.Step.next{Runs.at(c, y, z, kf)} : Cd.Step} -> N.Runs(p, x, n, r, Fl.State{k, Te.con.con(a, b), fs})) -> N.Runs(p, x, n, r, Fl.State{k, env, fs}):
  match h:
    case (+a, (+b, (+y, (+z, (e, (+da, (+db, (+g, at)))))))):
      %Equal.sym(Fl.Val, env, Te.con.con(a, b), e) : N.Runs(p, x, n, r, Fl.State{k, _, fs})
      f(a, b, y, z, da, db, g, at)

# what a start says, when the block f gives a term and gets l
def begins.of(-f: Nt.Fn, +c: Cd.Code, +l: D.Fit, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, w: K1.No(N.Fn.gives(R.Cx.env(x), f)), g: {D.Fn.gets(R.Cx.env(x), f) == l : D.Fit},
  tl: @+ys: Cd.Val -> K1.Yes(D.Vals.fit(D.Fit.start(l, Fl.Way.frame{}), ys)) -> K1.No(Ks.Val.is_term(Tail(ys))), b: N.Begins(f, Frame.tpl(c), x, n, env, fs, kf)) -> K1.P2(N.Below.env(x, fs, kf), Starts(l, c, x, n, env, kf)):
  match b:
    case (_, (below, (place, _))):
      -t5 = Starts(l, c, x, n, env, kf)
      ((%w : N.Below(R.Cx.env(x), _, fs, kf); below), {\{Tuple: +at => \{Tuple: _ => \{Tuple: +ys2 => \{Tuple: +d => _ => {\{Tuple: f4 => e => {\{Tuple: +a => \{Tuple: +b2 => (+t3 = D.Tab.fits(False{}, Dr.Tab.args(2n), Te.con.con(a, b2)); \{Tuple: +y => \{Tuple: +z => (-t4: Cd.Step = Cd.Step.next{Runs.at(c, y, z, kf)}; (+t1 = D.Vals.fit(D.Fit.start(l, Fl.Way.frame{}), Te2.con.con(y, z)); -t6 = K1.P2(K1.Yes(t1), {R.Cx.at(x, n) == t4 : Cd.Step}); \{Tuple: +e3 => \{Tuple: +da => \{Tuple: +db => _ => {\{Tuple: f2 => at2 => (a, (b2, (y, (z, (e3, (da, (db, (f2, at2)))))))); \{}} : @p2: t6 -> t5}({\{Tuple: f3 => e2 => (K1.and.l(t1, t3, f3), step.some(t4, R.Cx.at(x, n), e2)); \{}} : @h2: K1.P2(K1.Yes(Bool.and(t1, t3)), {Some{t4} == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>}) -> t6}(Tb.when.use(Bool.and(t1, t3), u => D.Body.pos(Dr.Body.frs{[Dr.Fr{c, [Dr.Sym.nam{1n}], Dr.Mark.one{}}]}, D.Env.defs(R.Cx.env(x)), D.Tab.eval(D.Env.defs(R.Cx.env(x)), Dr.Tab.args(2n), D.Rho.of(Te2.con.con(y, z))), kf), R.Cx.at(x, n), (%da : L.StepIs(pos.body(l, c, R.Cx.env(x), Te.con.con(a, b2), Cd.Atom.vals.con(_, Cd.Atom.vals.con(Some{z}, Some{Cd.Val.nil{}})), kf), R.Cx.at(x, n)); (%db : L.StepIs(pos.body(l, c, R.Cx.env(x), Te.con.con(a, b2), Cd.Atom.vals.con(D.Val.den(R.Cx.env(x), a), Cd.Atom.vals.con(_, Some{Cd.Val.nil{}})), kf), R.Cx.at(x, n)); (%e3 : L.StepIs(D.Tpl.pos.if(l, Frame.tpl(c), R.Cx.env(x), _, kf), R.Cx.at(x, n)); at)))))); \{}}; \{}}; \{}})); \{}}; \{}}); \{}}; \{}} : @t2: Two(R.Cx.env(x), env, ys2) -> t5}({two.of(env, R.Cx.env(x), ys2, d, e) : K1.No(Ks.Val.is_term(Tail(ys2))) -> Two(R.Cx.env(x), env, ys2)}(tl(ys2)(f4))); \{}} : @p3: K1.P2(K1.Yes(D.Vals.fit(D.Fit.start(l, Fl.Way.frame{}), ys2)), {Fl.Val.length(env) == 2n : Nat}) -> t5}(Pl.fits(Frame.tpl(c), l, R.Cx.env(x), env, kf, ys2, R.Cx.at(x, n), d, at)); \{}}; \{}}; \{}}; \{}} : @h3: N.Place(l, Frame.tpl(c), x, n, env, kf) -> t5}((%g : N.Place(_, Frame.tpl(c), x, n, env, kf); place)))

def third(-A: Data, -B: Data, -C: Data, h: K1.P3(A, B, C)) -> C:
  (_, k) = h
  (_, c) = k
  c

def first.runs(+q: Bk.Quan, live: K1.No(Cd.Quan.is_dead(q)), +p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, -r: Nat, b: N.Begins(Fl.Rt.pair_a(q), Frame.tpl(Cd.Code.pair_a(q)), x, n, env, fs, kf)) -> N.Runs(p, x, n, r, Fl.State{first.code(q), env, fs}):
  -t4 = Fl.Rt.pair_a(q)
  +t1 = Cd.Code.pair_a(q)
  K1.both(N.Below.env(x, fs, kf), Starts(D.Fit.terms{}, t1, x, n, env, kf), N.Runs(p, x, n, r, Fl.State{first.code(q), env, fs}), begins.of(t4, t1, D.Fit.terms{}, x, n, env, fs, kf, third({D.Spec.at(R.Cx.env(x), t4) == D.Rt.frame(t1) : Maybe<&2, Dr.Tpl>}, K1.No(N.Fn.waits(R.Cx.env(x), t4)), K1.No(N.Fn.gives(R.Cx.env(x), t4)), Wa.first.waits(R.Cx.env(x), q, live)),
      Ev.first.gets(R.Cx.env(x), q), ys => f => terms.tail(ys, f), b), below => st => from.starts(D.Fit.terms{}, t1, p, x, n, r, env, fs, kf, first.code(q), st,
      +a => c => +y => +z => da => dc => +f => at => (-t3 = K1.Yes(Ks.Val.is_term(z)); (-t2 = K1.Yes(Ks.Val.is_term(y)); (+env2 = {Te.con.con(a, c) : Fl.Val}; +gs = {Con{Cd.Frame{Cd.Code.pair_b(q), Cd.Val.con{y, Cd.Val.nil{}}}, kf} : List<&2, Cd.Frame>}; +s = {Cd.State{Cd.Code.eval{Cd.Atom.loc{0n}}, Te2.con.con(z, y), gs} : Cd.State}; +e = {Fl.State{Fl.Code.eval{Fl.Atom.loc{1n}}, env2, Con{Fl.Frame{Fl.Rt.pair_b(q), Fl.Val.con{a, Fl.Val.nil{}}}, fs}} : Fl.State}; Rk.step(p, x, n, r, Fl.State{first.code(q), env2, fs}, e, {==}, Rk.ever.zero(x), Rk.end(p, x, n, r, e, (z, (gs, ((dc, K1.p2.snd(t2, t3, both.terms(y, z, f))), (Wa.frame.below(Fl.Rt.pair_b(q), Cd.Code.pair_b(q), R.Cx.env(x), a, y, fs, kf, Wa.second.waits(R.Cx.env(x), q), da, (%Equal.sym(D.Fit, D.Fn.gets(R.Cx.env(x), Fl.Rt.pair_b(q)), D.Fit.terms{}, Ev.second.gets(R.Cx.env(x), q)) : K1.Yes(D.Vals.fit(_, Cd.Val.con{y, Cd.Val.nil{}})); Ev.one.fits(y, K1.p2.fst(t2, t3, both.terms(y, z, f)))), W.one.term(y, K1.p2.fst(t2, t3, both.terms(y, z, f))), below), end.gets(x, n, 1n+n, s, R.Hands(z, gs), 0n, K1.lt.two(n), Rn.at.next(x, n, Runs.at(t1, y, z, kf), at), {==}))))))))))))

def second.runs(+q: Bk.Quan, +p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, -r: Nat, b: N.Begins(Fl.Rt.pair_b(q), Frame.tpl(Cd.Code.pair_b(q)), x, n, env, fs, kf)) -> N.Runs(p, x, n, r, Fl.State{second.code(q), env, fs}):
  -t6 = Fl.Rt.pair_b(q)
  +t4 = Cd.Code.pair_b(q)
  K1.both(N.Below.env(x, fs, kf), Starts(D.Fit.terms{}, t4, x, n, env, kf), N.Runs(p, x, n, r, Fl.State{second.code(q), env, fs}), begins.of(t6, t4, D.Fit.terms{}, x, n, env, fs, kf, third({D.Spec.at(R.Cx.env(x), t6) == D.Rt.frame(t4) : Maybe<&2, Dr.Tpl>}, K1.No(N.Fn.waits(R.Cx.env(x), t6)), K1.No(N.Fn.gives(R.Cx.env(x), t6)), Wa.second.waits(R.Cx.env(x), q)),
      Ev.second.gets(R.Cx.env(x), q), ys => f => terms.tail(ys, f), b), below => st => from.starts(D.Fit.terms{}, t4, p, x, n, r, env, fs, kf, second.code(q), st,
      +a => +c => +y => +z => +da => +dc => +f => at => (+t5 = both.terms(y, z, f); (-t3 = K1.Yes(Ks.Val.is_term(z)); (-t2 = K1.Yes(Ks.Val.is_term(y)); (+t1: Fl.State = Fl.State{Fl.Code.ret{Fl.Atom.loc{2n}}, Fl.Val.con{a, Fl.Val.con{c, Fl.Val.con{Fl.Val.tup{q, c, a}, Fl.Val.nil{}}}}, fs}; (+v = {Cd.Val.tup{q, z, y} : Cd.Val}; +s = {Cd.State{Cd.Code.ret{Cd.Atom.loc{2n}}, Cd.Val.con{z, Te2.con.con(y, v)}, kf} : Cd.State}; +e = {t1 : Fl.State}; Rk.step(p, x, n, r, Fl.State{second.code(q), Te.con.con(a, c), fs}, e, (%Equal.sym(Bool, Bool.and(Fl.Val.is_term(c), Fl.Val.is_term(a)), True{}, K1.and.i(Fl.Val.is_term(c), Fl.Val.is_term(a), term.back(R.Cx.env(x), c, z, dc, K1.p2.snd(t2, t3, t5)), term.back(R.Cx.env(x), a, y, da, K1.p2.fst(t2, t3, t5)))) : {Fl.State.step.if(_, Fs.Prog.blocks(p), Fl.State{second.code(q), Te.con.con(a, c), fs}) == Fl.Step.next{t1} : Fl.Step}; {==}), Rk.ever.zero(x), Rk.end(p, x, n, r, e, (Fl.Val.tup{q, c, a}, ({==}, (True{}, (v, (kf, (False{}, (K.pair.mk(q, D.Val.den(R.Cx.env(x), c), D.Val.den(R.Cx.env(x), a), z, y, dc, da, K1.and.i(Ks.Val.is_term(z), Ks.Val.is_term(y), K1.p2.snd(t2, t3, t5), K1.p2.fst(t2, t3, t5))), ({==}, (below, end.gets(x, n, 1n+n, s, R.Hands(v, kf), 4n, K1.lt.two(n), Rn.at.next(x, n, Runs.at(t4, y, z, kf), at), {==})))))))))))))))))))

def Apply.code(t: Bool) -> Cd.Code:
  Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}

def apply.runs(+t: Bool, +p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, -r: Nat, b: N.Begins(Fl.Rt.apply(t), Frame.tpl(Apply.code(t)), x, n, env, fs, kf)) -> N.Runs(p, x, n, r, Fl.State{Fl.Code.apply{t, Fl.Atom.loc{0n}, Fl.Atom.loc{1n}}, env, fs}):
  +t3: D.Fit = D.Fit.of{False{}, [1n]}
  +t1: Fl.Code = Fl.Code.apply{t, Fl.Atom.loc{0n}, Fl.Atom.loc{1n}}
  K1.both(N.Below.env(x, fs, kf), Starts(t3, Apply.code(t), x, n, env, kf), N.Runs(p, x, n, r, Fl.State{t1, env, fs}), begins.of(Fl.Rt.apply(t), Apply.code(t), t3, x, n, env, fs, kf, third({D.Spec.at(R.Cx.env(x), Fl.Rt.apply(t)) == D.Rt.frame(Apply.code(t)) : Maybe<&2, Dr.Tpl>}, K1.No(N.Fn.waits(R.Cx.env(x), Fl.Rt.apply(t))), K1.No(N.Fn.gives(R.Cx.env(x), Fl.Rt.apply(t))), Wa.apply.waits(R.Cx.env(x), t)),
      {\{D.Env: _ => _ => \{True: {==}; \{False: {==}; \{}}}; \{}} : @E2: D.Env -> @t2: Bool -> {D.Fn.gets(E2, Fl.Rt.apply(t2)) == t3 : D.Fit}}(R.Cx.env(x), t), ys => f => held.tail(ys, f), b), below => st => from.starts(t3, Apply.code(t), p, x, n, r, env, fs, kf, t1, st,
      a => c => +y => +z => da => dc => +f => at => Rk.end(p, x, n, r, Fl.State{t1, Te.con.con(a, c), fs}, (y, (z, (kf, ((da, K1.and.l(Ks.Val.is_term(y), Bool.and(D.Val.fits(1n, z), True{}), f)), (dc, (long.terms(z, K1.and.l(D.Val.fits(1n, z), True{}, K1.and.r(Ks.Val.is_term(y), Bool.and(D.Val.fits(1n, z), True{}), f))), (below, two.gets(x, n, Runs.at(Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, y, z, kf), y, z, kf, at, {==})))))))))))

def App.code() -> Cd.Code:
  Cd.Code.app{False{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}

# The thunk that is stuck
# -----------------------

def Stuck.tpl() -> Dr.Tpl:
  Dr.Tpl{Fl.Way.exp{}, Dr.Body.go{Cd.Code.stuck{}, Nil{}, Nil{}, 0n}, Dr.Tab.args(0n), False{}}

# The law
# -------

# the program p has the block rt{u} of the template t, and it is right
def Right(-p: Fs.Prog, -E: D.Env, -u: Nat, -t: Dr.Tpl) -> Type:
  &c: Fl.Code -> {Fl.Block.find(Fs.Prog.blocks(p), Nt.Fn.rt{u}) == Some{Dr.Tpl.block(t, Nt.Fn.rt{u}, c)} : Maybe<&2, Fl.Block>} & N.Block.right(p, E, Nt.Fn.rt{u}, t, c)

def right.of(-p: Fs.Prog, -E: D.Env, -u: Nat, -t: Dr.Tpl, -t2: Dr.Tpl, e: {Some{t} == Some{t2} : Maybe<&2, Dr.Tpl>}, h: Right(p, E, u, t)) -> Right(p, E, u, t2):
  %K1.some.inj(Dr.Tpl, t, t2, e) : Right(p, E, u, _)
  h

def rt.of(u: Nat, +p: Fs.Prog, +E: D.Env, +t: Dr.Tpl, e: {D.Rt.tpl(u) == Some{t} : Maybe<&2, Dr.Tpl>}) -> Right(p, E, u, t):
  match u p:
    case 0n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 0n, t), t, e)
    case 1n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 1n, t), t, e)
    case 2n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 2n, t), t, e)
    case 3n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 3n, t), t, e)
    case 4n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 4n, t), t, e)
    case 5n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 5n, t), t, e)
    case 6n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 6n, t), t, e)
    case 7n Fs.Prog{+st, +ps}:
      right.of(p, E, 7n, Stuck.tpl(), t, e, (Fl.Code.stuck{}, ({==}, +x => +n => +env => +fs => +kf => i => b => r => (+t3 = D.Tab.fits(False{}, Dr.Tab.args(0n), env); (-t2 = D.Env.defs(R.Cx.env(x)); (+t1: Cd.State = Cd.State{Cd.Code.stuck{}, Cd.Val.nil{}, kf}; {\{Tuple: _ => \{Tuple: _ => \{Tuple: \{Tuple: at2 => \{Tuple: _ => \{Tuple: +ys2 => \{Tuple: d => _ => _ => Rk.end(p, x, n, N.Rank.of(Nt.Fn.rt{7n}, Stuck.tpl()), Fl.State{Fl.Code.stuck{}, env, fs}, ({==}, (1n+n, Rn.at.next(x, n, t1, (+k = {D.Fit.start(D.Fn.gets(R.Cx.env(x), Fl.Rt.stuck()), Fl.Way.exp{}) : D.Fit}; step.some(Cd.Step.next{t1}, R.Cx.at(x, n), K1.p2.snd(K1.Yes(Bool.and(D.Vals.fit(k, ys2), t3)), L.StepIs(Some{Cd.Step.next{t1}}, R.Cx.at(x, n)), Tb.when.use(Bool.and(D.Vals.fit(k, ys2), t3), u2 => D.Body.pos(Dr.Body.go{Cd.Code.stuck{}, Nil{}, Nil{}, 0n}, t2, D.Tab.eval(t2, Dr.Tab.args(0n), D.Rho.of(ys2)), kf), R.Cx.at(x, n), (%d : L.StepIs(D.Tpl.pos.of(_, k, Dr.Body.go{Cd.Code.stuck{}, Nil{}, Nil{}, 0n}, Dr.Tab.args(0n), t2, env, kf), R.Cx.at(x, n)); at2))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @b2: N.Begins(Fl.Rt.stuck(), Stuck.tpl(), x, n, env, fs, kf) -> N.Runs(p, x, n, N.Rank.of(Nt.Fn.rt{7n}, Stuck.tpl()), Fl.State{Fl.Code.stuck{}, env, fs})}(b)))))))
    case 8n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 8n, t), t, e)
    case 9n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 9n, t), t, e)
    case 10n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 10n, t), t, e)
    case 11n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 11n, t), t, e)
    case 12n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 12n, t), t, e)
    case 13n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 13n, t), t, e)
    case 14n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 14n, t), t, e)
    case 15n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 15n, t), t, e)
    case 16n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 16n, t), t, e)
    case 17n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 17n, t), t, e)
    case 18n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 18n, t), t, e)
    case 19n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 19n, t), t, e)
    case 20n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 20n, t), t, e)
    case 21n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 21n, t), t, e)
    case 22n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 22n, t), t, e)
    case 23n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 23n, t), t, e)
    case 24n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 24n, t), t, e)
    case 25n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 25n, t), t, e)
    case 26n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 26n, t), t, e)
    case 27n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 27n, t), t, e)
    case 28n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 28n, t), t, e)
    case 29n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 29n, t), t, e)
    case 30n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 30n, t), t, e)
    case 31n Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 31n, t), t, e)
    case 32n Fs.Prog{+st, +ps}:
      right.of(p, E, 32n, Frame.tpl(Cd.Code.pair_a(Bk.Quan.Q1{})), t, e, (first.code(Bk.Quan.Q1{}), ({==}, x => n => env => fs => kf => i => b => r => first.runs(Bk.Quan.Q1{}, {==}, p, x, n, env, fs, kf, N.Rank.of(Nt.Fn.rt{32n}, Frame.tpl(Cd.Code.pair_a(Bk.Quan.Q1{}))), b))))
    case 33n Fs.Prog{+st, +ps}:
      right.of(p, E, 33n, Frame.tpl(Cd.Code.pair_b(Bk.Quan.Q1{})), t, e, (second.code(Bk.Quan.Q1{}), ({==}, x => n => env => fs => kf => i => b => r => second.runs(Bk.Quan.Q1{}, p, x, n, env, fs, kf, N.Rank.of(Nt.Fn.rt{33n}, Frame.tpl(Cd.Code.pair_b(Bk.Quan.Q1{}))), b))))
    case 34n Fs.Prog{+st, +ps}:
      right.of(p, E, 34n, Frame.tpl(Cd.Code.pair_a(Bk.Quan.Q2{})), t, e, (first.code(Bk.Quan.Q2{}), ({==}, x => n => env => fs => kf => i => b => r => first.runs(Bk.Quan.Q2{}, {==}, p, x, n, env, fs, kf, N.Rank.of(Nt.Fn.rt{34n}, Frame.tpl(Cd.Code.pair_a(Bk.Quan.Q2{}))), b))))
    case 35n Fs.Prog{+st, +ps}:
      right.of(p, E, 35n, Frame.tpl(Cd.Code.pair_b(Bk.Quan.Q2{})), t, e, (second.code(Bk.Quan.Q2{}), ({==}, x => n => env => fs => kf => i => b => r => second.runs(Bk.Quan.Q2{}, p, x, n, env, fs, kf, N.Rank.of(Nt.Fn.rt{35n}, Frame.tpl(Cd.Code.pair_b(Bk.Quan.Q2{}))), b))))
    case 36n Fs.Prog{+st, +ps}:
      right.of(p, E, 36n, Frame.tpl(Cd.Code.pair_b(Bk.Quan.Q0{})), t, e, (second.code(Bk.Quan.Q0{}), ({==}, x => n => env => fs => kf => i => b => r => second.runs(Bk.Quan.Q0{}, p, x, n, env, fs, kf, N.Rank.of(Nt.Fn.rt{36n}, Frame.tpl(Cd.Code.pair_b(Bk.Quan.Q0{}))), b))))
    case 37n Fs.Prog{+st, +ps}:
      right.of(p, E, 37n, Frame.tpl(Apply.code(False{})), t, e, (Fl.Code.apply{False{}, Fl.Atom.loc{0n}, Fl.Atom.loc{1n}}, ({==}, x => n => env => fs => kf => i => b => r => apply.runs(False{}, p, x, n, env, fs, kf, N.Rank.of(Nt.Fn.rt{37n}, Frame.tpl(Apply.code(False{}))), b))))
    case 38n Fs.Prog{+st, +ps}:
      right.of(p, E, 38n, Frame.tpl(Apply.code(True{})), t, e, (Fl.Code.apply{True{}, Fl.Atom.loc{0n}, Fl.Atom.loc{1n}}, ({==}, x => n => env => fs => kf => i => b => r => apply.runs(True{}, p, x, n, env, fs, kf, N.Rank.of(Nt.Fn.rt{38n}, Frame.tpl(Apply.code(True{}))), b))))
    case 39n Fs.Prog{+st, +ps}:
      -t5 = Frame.tpl(App.code())
      +t4: Fl.Code = Fl.Code.app{False{}, Fl.Atom.loc{1n}, Fl.Atom.loc{0n}}
      right.of(p, E, 39n, t5, t, e, (t4, ({==}, +x => +n => +env => +fs => +kf => i => b => r => K1.both(N.Below.env(x, fs, kf), Starts(D.Fit.terms{}, App.code(), x, n, env, kf), N.Runs(p, x, n, N.Rank.of(Nt.Fn.rt{39n}, t5), Fl.State{t4, env, fs}), begins.of(Fl.Rt.app(), App.code(), D.Fit.terms{}, x, n, env, fs, kf, third({D.Spec.at(R.Cx.env(x), Fl.Rt.app()) == D.Rt.frame(App.code()) : Maybe<&2, Dr.Tpl>}, K1.No(N.Fn.waits(R.Cx.env(x), Fl.Rt.app())), K1.No(N.Fn.gives(R.Cx.env(x), Fl.Rt.app())), Wa.app.waits(R.Cx.env(x))), {\{D.Env: _ => _ => {==}; \{}} : @E2: D.Env -> {D.Fn.gets(E2, Fl.Rt.app()) == D.Fit.terms{} : D.Fit}}(R.Cx.env(x)), ys => f => terms.tail(ys, f), b), below => st2 => from.starts(D.Fit.terms{}, App.code(), p, x, n, N.Rank.of(Nt.Fn.rt{39n}, t5), env, fs, kf, t4, st2, a => c => +y => +z => da => dc => f => at => Rk.end(p, x, n, N.Rank.of(Nt.Fn.rt{39n}, t5), Fl.State{t4, Te.con.con(a, c), fs}, (z, (y, (kf, ((dc, K1.p2.snd(K1.Yes(Ks.Val.is_term(y)), K1.Yes(Ks.Val.is_term(z)), both.terms(y, z, f))), ((da, K1.p2.fst(K1.Yes(Ks.Val.is_term(y)), K1.Yes(Ks.Val.is_term(z)), both.terms(y, z, f))), (below, two.gets(x, n, Runs.at(Cd.Code.app{False{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, y, z, kf), z, y, kf, at, {==})))))))))))))
    case 40n+(+v) Fs.Prog{+st, +ps}:
      K1.none.some(Dr.Tpl, Right(p, E, 40n+v, t), t, e)

def S.rt.ok(p, E, u, t, e):
  rt.of(u, p, E, t, e)
