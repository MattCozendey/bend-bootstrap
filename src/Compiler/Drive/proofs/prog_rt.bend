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
import ./code_kit.bend as Ki
import ./code_run.bend as Rn
import ./step_place.bend as Pl
import ./step_wait.bend as Wa
import ./step_eval.bend as Ev

# The values of a frame
# ---------------------

# what follows the first two values
def Tail(ys: Cd.Val) -> Cd.Val:
  match ys:
    case Cd.Val.con{_, Cd.Val.con{_, zs}}:
      zs
    case _:
      Cd.Val.nil{}

def some.zero(-G: Type, -n: Nat, e: {1n+n == 0n : Nat}) -> G:
  K.ff(G, Equal.cong(Nat, Bool, m => Nat.is_eq(m, 0n), 1n+n, 0n, e))

# a value of Flow that is a term stands for no list
def not.term(-G: Type, +E: D.Env, +r: Fl.Val, +z: Cd.Val, d: R.Is(D.Val.den(E, r), z), e: {Ks.Val.is_term(z) == False{} : Bool}, t: {Fl.Val.is_term(r) == True{} : Bool}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Fl.Val.is_term(r), False{}, Equal.sym(Bool, Fl.Val.is_term(r), True{}, t), Equal.trans(Bool, Fl.Val.is_term(r), Ks.Val.is_term(z), False{}, V.val.term(E, r, z, d), e)))

# nothing but the empty list stands for a list and has no value
def nil.only(r: Fl.Val, +E: D.Env, +z: Cd.Val, +d: R.Is(D.Val.den(E, r), z), +e: {Ks.Val.is_term(z) == False{} : Bool}, n: {Fl.Val.length(r) == 0n : Nat}) -> {r == Fl.Val.nil{} : Fl.Val}:
  match r:
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a, +b}:
      some.zero({Fl.Val.con{a, b} == Fl.Val.nil{} : Fl.Val}, Fl.Val.length(b), n)
    case Fl.Val.odd{+j}:
      K.no.use({Fl.Val.odd{j} == Fl.Val.nil{} : Fl.Val}, z, d)
    case Fl.Val.lab{+k}:
      not.term({Fl.Val.lab{k} == Fl.Val.nil{} : Fl.Val}, E, Fl.Val.lab{k}, z, d, e, {==})
    case Fl.Val.rfl{}:
      not.term({Fl.Val.rfl{} == Fl.Val.nil{} : Fl.Val}, E, Fl.Val.rfl{}, z, d, e, {==})
    case Fl.Val.opq{}:
      not.term({Fl.Val.opq{} == Fl.Val.nil{} : Fl.Val}, E, Fl.Val.opq{}, z, d, e, {==})
    case Fl.Val.tup{+q, +a, +b}:
      not.term({Fl.Val.tup{q, a, b} == Fl.Val.nil{} : Fl.Val}, E, Fl.Val.tup{q, a, b}, z, d, e, {==})
    case Fl.Val.ctor{+k, +vs}:
      not.term({Fl.Val.ctor{k, vs} == Fl.Val.nil{} : Fl.Val}, E, Fl.Val.ctor{k, vs}, z, d, e, {==})
    case Fl.Val.nat{+i}:
      not.term({Fl.Val.nat{i} == Fl.Val.nil{} : Fl.Val}, E, Fl.Val.nat{i}, z, d, e, {==})
    case Fl.Val.u32{+w}:
      not.term({Fl.Val.u32{w} == Fl.Val.nil{} : Fl.Val}, E, Fl.Val.u32{w}, z, d, e, {==})
    case Fl.Val.word{+i, +w}:
      not.term({Fl.Val.word{i, w} == Fl.Val.nil{} : Fl.Val}, E, Fl.Val.word{i, w}, z, d, e, {==})
    case Fl.Val.fun{+f, +vs}:
      not.term({Fl.Val.fun{f, vs} == Fl.Val.nil{} : Fl.Val}, E, Fl.Val.fun{f, vs}, z, d, e, {==})
    case Fl.Val.exp{+f, +vs}:
      not.term({Fl.Val.exp{f, vs} == Fl.Val.nil{} : Fl.Val}, E, Fl.Val.exp{f, vs}, z, d, e, {==})

# a frame's block starts with two values: a, which it waited for, and b, which it held. y
# and z: what they are in K
def Two(-E: D.Env, -env: Fl.Val, -ys: Cd.Val) -> Data:
  Sigma<&2, &2, Fl.Val, a => Sigma<&2, &2, Fl.Val, b => Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, z =>
    R.P4({env == Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}} : Fl.Val}, R.Is(D.Val.den(E, a), y), R.Is(D.Val.den(E, b), z), {ys == Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}} : Cd.Val})>>>>

def less(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def tail.nil(+E: D.Env, +a: Fl.Val, +b: Fl.Val, -r: Fl.Val, +y: Cd.Val, +z: Cd.Val, -zt: Cd.Val, da: R.Is(D.Val.den(E, a), y), db: R.Is(D.Val.den(E, b), z), dt: R.Is(D.Val.den(E, r), zt), +e: {r == Fl.Val.nil{} : Fl.Val}) -> Two(E, Fl.Val.con{a, Fl.Val.con{b, r}}, Cd.Val.con{y, Cd.Val.con{z, zt}}):
  (a, (b, (y, (z, ((%Equal.sym(Fl.Val, r, Fl.Val.nil{}, e) : {Fl.Val.con{a, Fl.Val.con{b, _}} == Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}} : Fl.Val}; {==}), (da, (db,
    (%K.some.inj(Cd.Val, Cd.Val.nil{}, zt, (%e : R.Is(D.Val.den(E, _), zt); dt)) : {Cd.Val.con{y, Cd.Val.con{z, _}} == Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}} : Cd.Val}; {==}))))))))

def two.end(+E: D.Env, +a: Fl.Val, +b: Fl.Val, +r: Fl.Val, +y: Cd.Val, +z: Cd.Val, +zt: Cd.Val, da: R.Is(D.Val.den(E, a), y), db: R.Is(D.Val.den(E, b), z), +dt: R.Is(D.Val.den(E, r), zt), n: {Fl.Val.length(r) == 0n : Nat}, e: {Ks.Val.is_term(zt) == False{} : Bool}) ->
  Two(E, Fl.Val.con{a, Fl.Val.con{b, r}}, Cd.Val.con{y, Cd.Val.con{z, zt}}):
  tail.nil(E, a, b, r, y, z, zt, da, db, dt, nil.only(r, E, zt, dt, e, n))

def two.rest(rest: Fl.Val, +E: D.Env, +a: Fl.Val, +y: Cd.Val, +zs: Cd.Val, +da: R.Is(D.Val.den(E, a), y), dr: R.Is(D.Val.den(E, rest), zs), +n: {Fl.Val.length(rest) == 1n : Nat}) -> {Ks.Val.is_term(Tail(Cd.Val.con{y, zs})) == False{} : Bool} -> Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}):
  match rest:
    case Fl.Val.con{+b, +r}:
      K.con.use(D.Val.den(E, b), D.Val.den(E, r), xs => {Ks.Val.is_term(Tail(Cd.Val.con{y, xs})) == False{} : Bool} -> Two(E, Fl.Val.con{a, Fl.Val.con{b, r}}, Cd.Val.con{y, xs}), zs, dr,
        z => zt => db => dt => e => two.end(E, a, b, r, y, z, zt, da, db, dt, Equal.cong(Nat, Nat, m => less(m), 1n+Fl.Val.length(r), 1n, n), e))
    case Fl.Val.lab{_}:
      e => K.ff(Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 1n), 0n, 1n, n))
    case Fl.Val.rfl{}:
      e => K.ff(Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 1n), 0n, 1n, n))
    case Fl.Val.opq{}:
      e => K.ff(Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 1n), 0n, 1n, n))
    case Fl.Val.tup{_, _, _}:
      e => K.ff(Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 1n), 0n, 1n, n))
    case Fl.Val.ctor{_, _}:
      e => K.ff(Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 1n), 0n, 1n, n))
    case Fl.Val.nat{_}:
      e => K.ff(Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 1n), 0n, 1n, n))
    case Fl.Val.u32{_}:
      e => K.ff(Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 1n), 0n, 1n, n))
    case Fl.Val.word{_, _}:
      e => K.ff(Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 1n), 0n, 1n, n))
    case Fl.Val.odd{_}:
      e => K.ff(Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 1n), 0n, 1n, n))
    case Fl.Val.fun{_, _}:
      e => K.ff(Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 1n), 0n, 1n, n))
    case Fl.Val.exp{_, _}:
      e => K.ff(Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 1n), 0n, 1n, n))
    case Fl.Val.nil{}:
      e => K.ff(Two(E, Fl.Val.con{a, rest}, Cd.Val.con{y, zs}), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 1n), 0n, 1n, n))

def two.of(env: Fl.Val, +E: D.Env, +ys: Cd.Val, d: R.Is(D.Val.den(E, env), ys), +n: {Fl.Val.length(env) == 2n : Nat}) -> {Ks.Val.is_term(Tail(ys)) == False{} : Bool} -> Two(E, env, ys):
  match env:
    case Fl.Val.con{+a, +rest}:
      K.con.use(D.Val.den(E, a), D.Val.den(E, rest), xs => {Ks.Val.is_term(Tail(xs)) == False{} : Bool} -> Two(E, Fl.Val.con{a, rest}, xs), ys, d,
        y => zs => da => dr => two.rest(rest, E, a, y, zs, da, dr, Equal.cong(Nat, Nat, m => less(m), 1n+Fl.Val.length(rest), 2n, n)))
    case Fl.Val.lab{_}:
      e => K.ff(Two(E, env, ys), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 2n), 0n, 2n, n))
    case Fl.Val.rfl{}:
      e => K.ff(Two(E, env, ys), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 2n), 0n, 2n, n))
    case Fl.Val.opq{}:
      e => K.ff(Two(E, env, ys), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 2n), 0n, 2n, n))
    case Fl.Val.tup{_, _, _}:
      e => K.ff(Two(E, env, ys), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 2n), 0n, 2n, n))
    case Fl.Val.ctor{_, _}:
      e => K.ff(Two(E, env, ys), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 2n), 0n, 2n, n))
    case Fl.Val.nat{_}:
      e => K.ff(Two(E, env, ys), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 2n), 0n, 2n, n))
    case Fl.Val.u32{_}:
      e => K.ff(Two(E, env, ys), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 2n), 0n, 2n, n))
    case Fl.Val.word{_, _}:
      e => K.ff(Two(E, env, ys), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 2n), 0n, 2n, n))
    case Fl.Val.odd{_}:
      e => K.ff(Two(E, env, ys), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 2n), 0n, 2n, n))
    case Fl.Val.fun{_, _}:
      e => K.ff(Two(E, env, ys), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 2n), 0n, 2n, n))
    case Fl.Val.exp{_, _}:
      e => K.ff(Two(E, env, ys), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 2n), 0n, 2n, n))
    case Fl.Val.nil{}:
      e => K.ff(Two(E, env, ys), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 2n), 0n, 2n, n))

# the list ys has no more than two values, whatever the block gets (l)
def terms.tail(ys: Cd.Val, h: R.True(Ks.Val.are_terms(ys))) -> {Ks.Val.is_term(Tail(ys)) == False{} : Bool}:
  match ys:
    case Cd.Val.con{+a, Cd.Val.con{+b, +zs}}:
      K.terms.list(zs, K.and.r(Ks.Val.is_term(b), Ks.Val.are_terms(zs), K.and.r(Ks.Val.is_term(a), Bool.and(Ks.Val.is_term(b), Ks.Val.are_terms(zs)), h)))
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

def held.tail(ys: Cd.Val, h: R.True(D.Vals.fit.of([0n, 1n], ys))) -> {Ks.Val.is_term(Tail(ys)) == False{} : Bool}:
  match ys:
    case Cd.Val.con{+a, Cd.Val.con{+b, Cd.Val.nil{}}}:
      {==}
    case Cd.Val.con{+a, Cd.Val.con{+b, Cd.Val.con{+c, +zs}}}:
      {==}
    case Cd.Val.con{+a, Cd.Val.con{+b, Cd.Val.lab{_}}}:
      K.ff({True{} == False{} : Bool}, K.and.r(D.Val.fits(1n, b), False{}, K.and.r(D.Val.fits(0n, a), Bool.and(D.Val.fits(1n, b), False{}), h)))
    case Cd.Val.con{+a, Cd.Val.con{+b, Cd.Val.rfl{}}}:
      K.ff({True{} == False{} : Bool}, K.and.r(D.Val.fits(1n, b), False{}, K.and.r(D.Val.fits(0n, a), Bool.and(D.Val.fits(1n, b), False{}), h)))
    case Cd.Val.con{+a, Cd.Val.con{+b, Cd.Val.opq{}}}:
      K.ff({True{} == False{} : Bool}, K.and.r(D.Val.fits(1n, b), False{}, K.and.r(D.Val.fits(0n, a), Bool.and(D.Val.fits(1n, b), False{}), h)))
    case Cd.Val.con{+a, Cd.Val.con{+b, Cd.Val.tup{_, _, _}}}:
      K.ff({True{} == False{} : Bool}, K.and.r(D.Val.fits(1n, b), False{}, K.and.r(D.Val.fits(0n, a), Bool.and(D.Val.fits(1n, b), False{}), h)))
    case Cd.Val.con{+a, Cd.Val.con{+b, Cd.Val.fun{_, _, _}}}:
      K.ff({True{} == False{} : Bool}, K.and.r(D.Val.fits(1n, b), False{}, K.and.r(D.Val.fits(0n, a), Bool.and(D.Val.fits(1n, b), False{}), h)))
    case Cd.Val.con{+a, Cd.Val.con{+b, Cd.Val.exp{_, _}}}:
      K.ff({True{} == False{} : Bool}, K.and.r(D.Val.fits(1n, b), False{}, K.and.r(D.Val.fits(0n, a), Bool.and(D.Val.fits(1n, b), False{}), h)))
    case Cd.Val.con{+a, Cd.Val.con{+b, Cd.Val.pap{_, _, _}}}:
      K.ff({True{} == False{} : Bool}, K.and.r(D.Val.fits(1n, b), False{}, K.and.r(D.Val.fits(0n, a), Bool.and(D.Val.fits(1n, b), False{}), h)))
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
  Cd.State{c, Cd.Val.con{z, Cd.Val.con{y, Cd.Val.nil{}}}, kf}

# what a block for the frame c has at its start. l: what it gets
def Starts(-l: D.Fit, -c: Cd.Code, -x: R.Cx, -n: Nat, -env: Fl.Val, -kf: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, Fl.Val, a => Sigma<&2, &2, Fl.Val, b => Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, z =>
    R.P5({env == Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}} : Fl.Val}, R.Is(D.Val.den(R.Cx.env(x), a), y), R.Is(D.Val.den(R.Cx.env(x), b), z), R.True(D.Vals.fit(D.Fit.start(l, Fl.Way.frame{}), Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}})),
      {R.Cx.at(x, n) == Cd.Step.next{Runs.at(c, y, z, kf)} : Cd.Step})>>>>

def step.some(-a: Cd.Step, -b: Cd.Step, e: {Some{a} == Some{b} : Maybe<&2, Cd.Step>}) -> {b == a : Cd.Step}:
  Equal.sym(Cd.Step, a, b, K.some.inj(Cd.Step, a, b, e))

# K is at the place of the template: so it is at the code c
def pos.body(l: D.Fit, +c: Cd.Code, +E: D.Env, +env: Fl.Val, +ys: Maybe<&2, Cd.Val>, +kf: List<&2, Cd.Frame>) -> Maybe<&2, Cd.Step>:
  D.Tpl.pos.of(ys, D.Fit.start(l, Fl.Way.frame{}), Dr.Body.frs{[Dr.Fr{c, [Dr.Sym.nam{1n}], Dr.Mark.one{}}]}, Dr.Tab.args(2n), D.Env.defs(E), env, kf)

def pos.fit(+l: D.Fit, +c: Cd.Code, -E: D.Env, +a: Fl.Val, +b: Fl.Val, +y: Cd.Val, +z: Cd.Val, +kf: List<&2, Cd.Frame>, +s: Cd.Step,
  h: R.P2(R.True(Bool.and(D.Vals.fit(D.Fit.start(l, Fl.Way.frame{}), Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}}), D.Tab.fits(False{}, Dr.Tab.args(2n), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}))), {Some{Cd.Step.next{Runs.at(c, y, z, kf)}} == Some{s} : Maybe<&2, Cd.Step>})) ->
  R.P2(R.True(D.Vals.fit(D.Fit.start(l, Fl.Way.frame{}), Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}})), {s == Cd.Step.next{Runs.at(c, y, z, kf)} : Cd.Step}):
  (f, e) = h
  (K.and.l(D.Vals.fit(D.Fit.start(l, Fl.Way.frame{}), Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}}), D.Tab.fits(False{}, Dr.Tab.args(2n), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}), f), step.some(Cd.Step.next{Runs.at(c, y, z, kf)}, s, e))

def pos.at(+l: D.Fit, +c: Cd.Code, +E: D.Env, +a: Fl.Val, +b: Fl.Val, +y: Cd.Val, +z: Cd.Val, +kf: List<&2, Cd.Frame>, +s: Cd.Step, da: R.Is(D.Val.den(E, a), y), db: R.Is(D.Val.den(E, b), z), h: L.StepIs(D.Tpl.pos.if(l, Frame.tpl(c), E, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}, kf), s)) ->
  R.P2(R.True(D.Vals.fit(D.Fit.start(l, Fl.Way.frame{}), Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}})), {s == Cd.Step.next{Runs.at(c, y, z, kf)} : Cd.Step}):
  pos.fit(l, c, E, a, b, y, z, kf, s, Tb.when.use(Bool.and(D.Vals.fit(D.Fit.start(l, Fl.Way.frame{}), Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}}), D.Tab.fits(False{}, Dr.Tab.args(2n), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}})),
    u => D.Body.pos(Dr.Body.frs{[Dr.Fr{c, [Dr.Sym.nam{1n}], Dr.Mark.one{}}]}, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), Dr.Tab.args(2n), D.Rho.of(Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}})), kf), s,
    (%da : L.StepIs(pos.body(l, c, E, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}, Cd.Atom.vals.con(_, Cd.Atom.vals.con(Some{z}, Some{Cd.Val.nil{}})), kf), s);
      (%db : L.StepIs(pos.body(l, c, E, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}, Cd.Atom.vals.con(D.Val.den(E, a), Cd.Atom.vals.con(_, Some{Cd.Val.nil{}})), kf), s); h))))

def starts.end(+l: D.Fit, +c: Cd.Code, +x: R.Cx, +n: Nat, +a: Fl.Val, +b: Fl.Val, +y: Cd.Val, +z: Cd.Val, +kf: List<&2, Cd.Frame>, -env: Fl.Val, e: {env == Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}} : Fl.Val}, da: R.Is(D.Val.den(R.Cx.env(x), a), y), db: R.Is(D.Val.den(R.Cx.env(x), b), z),
  p: R.P2(R.True(D.Vals.fit(D.Fit.start(l, Fl.Way.frame{}), Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}})), {R.Cx.at(x, n) == Cd.Step.next{Runs.at(c, y, z, kf)} : Cd.Step})) -> Starts(l, c, x, n, env, kf):
  (f, at) = p
  (a, (b, (y, (z, (e, (da, (db, (f, at))))))))

def starts.two(+l: D.Fit, +c: Cd.Code, +x: R.Cx, +n: Nat, +env: Fl.Val, +kf: List<&2, Cd.Frame>, -ys: Cd.Val, h: R.At(x, n, D.Tpl.pos.if(l, Frame.tpl(c), R.Cx.env(x), env, kf)), t: Two(R.Cx.env(x), env, ys)) -> Starts(l, c, x, n, env, kf):
  match t:
    case (+a, (+b, (+y, (+z, (+e, (+da, (+db, _))))))):
      starts.end(l, c, x, n, a, b, y, z, kf, env, e, da, db, pos.at(l, c, R.Cx.env(x), a, b, y, z, kf, R.Cx.at(x, n), da, db, (%e : L.StepIs(D.Tpl.pos.if(l, Frame.tpl(c), R.Cx.env(x), _, kf), R.Cx.at(x, n)); h)))

def starts.fit(+l: D.Fit, +c: Cd.Code, +x: R.Cx, +n: Nat, +env: Fl.Val, +kf: List<&2, Cd.Frame>, +ys: Cd.Val, tl: R.True(D.Vals.fit(D.Fit.start(l, Fl.Way.frame{}), ys)) -> {Ks.Val.is_term(Tail(ys)) == False{} : Bool}, h: R.At(x, n, D.Tpl.pos.if(l, Frame.tpl(c), R.Cx.env(x), env, kf)),
  d: R.Is(D.Val.den(R.Cx.env(x), env), ys), p: R.P2(R.True(D.Vals.fit(D.Fit.start(l, Fl.Way.frame{}), ys)), {Fl.Val.length(env) == 2n : Nat})) -> Starts(l, c, x, n, env, kf):
  (f, e) = p
  starts.two(l, c, x, n, env, kf, ys, h, {two.of(env, R.Cx.env(x), ys, d, e) : {Ks.Val.is_term(Tail(ys)) == False{} : Bool} -> Two(R.Cx.env(x), env, ys)}(tl(f)))

# what the place of a frame's block says
def starts.of(+l: D.Fit, +c: Cd.Code, +x: R.Cx, +n: Nat, +env: Fl.Val, +kf: List<&2, Cd.Frame>, tl: @+ys: Cd.Val -> R.True(D.Vals.fit(D.Fit.start(l, Fl.Way.frame{}), ys)) -> {Ks.Val.is_term(Tail(ys)) == False{} : Bool}, h: N.Place(l, Frame.tpl(c), x, n, env, kf)) -> Starts(l, c, x, n, env, kf):
  match h:
    case (+at, (_, (+ys, (+d, _)))):
      starts.fit(l, c, x, n, env, kf, ys, tl(ys), at, d, Pl.fits(Frame.tpl(c), l, R.Cx.env(x), env, kf, ys, R.Cx.at(x, n), d, at))

# The run of K goes on
# --------------------

def next(+x: R.Cx, +n: Nat, +s: Cd.State, e: {R.Cx.at(x, n) == Cd.Step.next{s} : Cd.Step}) -> {R.Cx.at(x, 1n+n) == Cd.State.step(R.Cx.defs(x), s) : Cd.Step}:
  Rn.at.next(x, n, s, e)

def lt.one(n: Nat) -> R.True(Nat.is_lt(n, 1n+n)):
  match n:
    case 0n:
      {==}
    case 1n+p:
      lt.one(p)

def lt.two(n: Nat) -> R.True(Nat.is_lt(n, 2n+n)):
  match n:
    case 0n:
      {==}
    case 1n+p:
      lt.two(p)

# the state s ends a block after m steps, and K held its words
def end.held(+x: R.Cx, +m: Nat, +s: Cd.State, +w: Nat, +c: Nat, e: {R.Cx.at(x, m) == Cd.Step.next{s} : Cd.Step}, h: {Sp.State.words(R.Cx.defs(x), s) == Some{w} : Maybe<&2, Nat>}) -> R.Held(x, 1n+m, c, w):
  (False{}, (w, ((m, (s, (lt.one(m), (e, h)))), W.le.more(c, w))))

# K was at a step more than n when it came to the end s of a block; there it hands on p
def end.gets(+x: R.Cx, +n: Nat, +m: Nat, +s: Cd.State, +w: Nat, +c: Nat, l: R.True(Nat.is_lt(n, 1n+m)), +e: {R.Cx.at(x, m) == Cd.Step.next{s} : Cd.Step}, h: {Sp.State.words(R.Cx.defs(x), s) == Some{w} : Maybe<&2, Nat>}) -> N.Gets(x, n, Cd.State.step(R.Cx.defs(x), s), c, w):
  (1n+m, (l, (next(x, m, s, e), end.held(x, m, s, w, c, e, h))))

# The frames of a pair
# --------------------

def both.terms(+y: Cd.Val, +z: Cd.Val, +f: R.True(D.Vals.fit(D.Fit.terms{}, Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}}))) -> R.P2(R.True(Ks.Val.is_term(y)), R.True(Ks.Val.is_term(z))):
  (K.and.l(Ks.Val.is_term(y), Bool.and(Ks.Val.is_term(z), True{}), f), K.and.l(Ks.Val.is_term(z), True{}, K.and.r(Ks.Val.is_term(y), Bool.and(Ks.Val.is_term(z), True{}), f)))

# the first block of a pair: it holds the first component, and evaluates the second one
def first.code(q: Bk.Quan) -> Fl.Code:
  Fl.Code.push{Fl.Rt.pair_b(q), [Fl.Atom.loc{0n}], Fl.Code.eval{Fl.Atom.loc{1n}}}

def first.end(+q: Bk.Quan, +p: Fs.Prog, +x: R.Cx, +n: Nat, -r: Nat, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +a: Fl.Val, +b: Fl.Val, +y: Cd.Val, +z: Cd.Val, da: R.Is(D.Val.den(R.Cx.env(x), a), y), db: R.Is(D.Val.den(R.Cx.env(x), b), z), +ty: R.True(Ks.Val.is_term(y)), +tz: R.True(Ks.Val.is_term(z)),
  at: {R.Cx.at(x, n) == Cd.Step.next{Runs.at(Cd.Code.pair_a(q), y, z, kf)} : Cd.Step}, below: N.Below(R.Cx.env(x), False{}, fs, kf)) -> N.Runs(p, x, n, r, Fl.State{first.code(q), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}, fs}):
  +env = {Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}} : Fl.Val}
  +gs = {Con{Cd.Frame{Cd.Code.pair_b(q), Cd.Val.con{y, Cd.Val.nil{}}}, kf} : List<&2, Cd.Frame>}
  +s = {Cd.State{Cd.Code.eval{Cd.Atom.loc{0n}}, Cd.Val.con{z, Cd.Val.con{y, Cd.Val.nil{}}}, gs} : Cd.State}
  +e = {Fl.State{Fl.Code.eval{Fl.Atom.loc{1n}}, env, Con{Fl.Frame{Fl.Rt.pair_b(q), Fl.Val.con{a, Fl.Val.nil{}}}, fs}} : Fl.State}
  Rk.step(p, x, n, r, Fl.State{first.code(q), env, fs}, e, {==}, Rk.ever.zero(x), Rk.end(p, x, n, r, e, (z, (gs, ((db, tz),
    (Wa.frame.below(Fl.Rt.pair_b(q), Cd.Code.pair_b(q), R.Cx.env(x), a, y, fs, kf, Wa.second.waits(R.Cx.env(x), q), da, (%Equal.sym(D.Fit, D.Fn.gets(R.Cx.env(x), Fl.Rt.pair_b(q)), D.Fit.terms{}, Ev.second.gets(R.Cx.env(x), q)) : R.True(D.Vals.fit(_, Cd.Val.con{y, Cd.Val.nil{}})); Ev.one.fits(y, ty)), W.one.term(y, ty), below),
      end.gets(x, n, 1n+n, s, R.Hands(z, gs), 0n, lt.two(n), next(x, n, Runs.at(Cd.Code.pair_a(q), y, z, kf), at), {==})))))))

# the second one: it holds the first component, and makes the pair
def second.code(q: Bk.Quan) -> Fl.Code:
  Fl.Code.op{Fl.Op.tup{q, Fl.Atom.loc{1n}, Fl.Atom.loc{0n}}, Fl.Code.ret{Fl.Atom.loc{2n}}}

def term.back(+E: D.Env, +a: Fl.Val, +y: Cd.Val, d: R.Is(D.Val.den(E, a), y), t: R.True(Ks.Val.is_term(y))) -> R.True(Fl.Val.is_term(a)):
  Equal.trans(Bool, Fl.Val.is_term(a), Ks.Val.is_term(y), True{}, V.val.term(E, a, y, d), t)

def second.step(+q: Bk.Quan, +bs: List<&2, Fl.Block>, +fs: List<&2, Fl.Frame>, +a: Fl.Val, +b: Fl.Val, ta: R.True(Fl.Val.is_term(a)), tb: R.True(Fl.Val.is_term(b))) ->
  {Fl.State.step(bs, Fl.State{second.code(q), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}, fs}) == Fl.Step.next{Fl.State{Fl.Code.ret{Fl.Atom.loc{2n}}, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.con{Fl.Val.tup{q, b, a}, Fl.Val.nil{}}}}, fs}} : Fl.Step}:
  %Equal.sym(Bool, Bool.and(Fl.Val.is_term(b), Fl.Val.is_term(a)), True{}, K.and.i(Fl.Val.is_term(b), Fl.Val.is_term(a), tb, ta)) :
    {Fl.State.step.if(_, bs, Fl.State{second.code(q), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}, fs}) == Fl.Step.next{Fl.State{Fl.Code.ret{Fl.Atom.loc{2n}}, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.con{Fl.Val.tup{q, b, a}, Fl.Val.nil{}}}}, fs}} : Fl.Step}
  {==}

def second.end(+q: Bk.Quan, +p: Fs.Prog, +x: R.Cx, +n: Nat, -r: Nat, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +a: Fl.Val, +b: Fl.Val, +y: Cd.Val, +z: Cd.Val, +da: R.Is(D.Val.den(R.Cx.env(x), a), y), +db: R.Is(D.Val.den(R.Cx.env(x), b), z), +ty: R.True(Ks.Val.is_term(y)), +tz: R.True(Ks.Val.is_term(z)),
  at: {R.Cx.at(x, n) == Cd.Step.next{Runs.at(Cd.Code.pair_b(q), y, z, kf)} : Cd.Step}, below: N.Below(R.Cx.env(x), False{}, fs, kf)) -> N.Runs(p, x, n, r, Fl.State{second.code(q), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}, fs}):
  +v = {Cd.Val.tup{q, z, y} : Cd.Val}
  +s = {Cd.State{Cd.Code.ret{Cd.Atom.loc{2n}}, Cd.Val.con{z, Cd.Val.con{y, Cd.Val.con{v, Cd.Val.nil{}}}}, kf} : Cd.State}
  +e = {Fl.State{Fl.Code.ret{Fl.Atom.loc{2n}}, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.con{Fl.Val.tup{q, b, a}, Fl.Val.nil{}}}}, fs} : Fl.State}
  Rk.step(p, x, n, r, Fl.State{second.code(q), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}, fs}, e, second.step(q, Fs.Prog.blocks(p), fs, a, b, term.back(R.Cx.env(x), a, y, da, ty), term.back(R.Cx.env(x), b, z, db, tz)), Rk.ever.zero(x),
    Rk.end(p, x, n, r, e, (Fl.Val.tup{q, b, a}, ({==}, (True{}, (v, (kf, (False{}, (K.pair.mk(q, D.Val.den(R.Cx.env(x), b), D.Val.den(R.Cx.env(x), a), z, y, db, da, K.and.i(Ks.Val.is_term(z), Ks.Val.is_term(y), tz, ty)), ({==}, (below,
      end.gets(x, n, 1n+n, s, R.Hands(v, kf), 4n, lt.two(n), next(x, n, Runs.at(Cd.Code.pair_b(q), y, z, kf), at), {==}))))))))))))

# Calls
# -----

def add.sides(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+i):
      Equal.cong(Nat, Nat, m => 1n+m, Nat.add(Nat.add(i, b), c), Nat.add(i, Nat.add(b, c)), add.sides(i, b, c))

# K hands on u and v at the end of a block
def two.gets(+x: R.Cx, +n: Nat, +s: Cd.State, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, +at: {R.Cx.at(x, n) == Cd.Step.next{s} : Cd.Step}, h: {Sp.State.words(R.Cx.defs(x), s) == Some{Nat.add(Nat.add(Sp.Val.words(u, False{}), Sp.Val.words(v, False{})), Sp.Frames.words(kf))} : Maybe<&2, Nat>}) ->
  N.Gets(x, n, Cd.State.step(R.Cx.defs(x), s), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf))):
  %add.sides(Sp.Val.words(u, False{}), Sp.Val.words(v, False{}), Sp.Frames.words(kf)) : N.Gets(x, n, Cd.State.step(R.Cx.defs(x), s), 0n, _)
  end.gets(x, n, n, s, Nat.add(Nat.add(Sp.Val.words(u, False{}), Sp.Val.words(v, False{})), Sp.Frames.words(kf)), 0n, lt.one(n), at, h)

def long.terms(z: Cd.Val, h: R.True(D.Val.fits(1n, z))) -> R.True(Ks.Val.are_terms(z)):
  match z:
    case Cd.Val.con{_, _}:
      h
    case Cd.Val.lab{_}:
      K.ff(R.True(Ks.Val.are_terms(z)), h)
    case Cd.Val.rfl{}:
      K.ff(R.True(Ks.Val.are_terms(z)), h)
    case Cd.Val.opq{}:
      K.ff(R.True(Ks.Val.are_terms(z)), h)
    case Cd.Val.tup{_, _, _}:
      K.ff(R.True(Ks.Val.are_terms(z)), h)
    case Cd.Val.fun{_, _, _}:
      K.ff(R.True(Ks.Val.are_terms(z)), h)
    case Cd.Val.exp{_, _}:
      K.ff(R.True(Ks.Val.are_terms(z)), h)
    case Cd.Val.pap{_, _, _}:
      K.ff(R.True(Ks.Val.are_terms(z)), h)
    case Cd.Val.nil{}:
      K.ff(R.True(Ks.Val.are_terms(z)), h)

# the frame that holds a list of arguments, and waits for the function
def apply.end(+t: Bool, -p: Fs.Prog, +x: R.Cx, +n: Nat, -r: Nat, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +a: Fl.Val, +b: Fl.Val, +y: Cd.Val, +z: Cd.Val, da: R.Is(D.Val.den(R.Cx.env(x), a), y), db: R.Is(D.Val.den(R.Cx.env(x), b), z), +f: R.True(D.Vals.fit.of([0n, 1n], Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}})),
  at: {R.Cx.at(x, n) == Cd.Step.next{Runs.at(Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, y, z, kf)} : Cd.Step}, below: N.Below(R.Cx.env(x), False{}, fs, kf)) ->
  N.Runs(p, x, n, r, Fl.State{Fl.Code.apply{t, Fl.Atom.loc{0n}, Fl.Atom.loc{1n}}, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}, fs}):
  Rk.end(p, x, n, r, Fl.State{Fl.Code.apply{t, Fl.Atom.loc{0n}, Fl.Atom.loc{1n}}, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}, fs}, (y, (z, (kf, ((da, K.and.l(Ks.Val.is_term(y), Bool.and(D.Val.fits(1n, z), True{}), f)), (db,
    (long.terms(z, K.and.l(D.Val.fits(1n, z), True{}, K.and.r(Ks.Val.is_term(y), Bool.and(D.Val.fits(1n, z), True{}), f))), (below, two.gets(x, n, Runs.at(Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, y, z, kf), y, z, kf, at, {==})))))))))

# the frame that holds a function, and waits for its argument
def app.end(-p: Fs.Prog, +x: R.Cx, +n: Nat, -r: Nat, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +a: Fl.Val, +b: Fl.Val, +y: Cd.Val, +z: Cd.Val, da: R.Is(D.Val.den(R.Cx.env(x), a), y), db: R.Is(D.Val.den(R.Cx.env(x), b), z), ty: R.True(Ks.Val.is_term(y)), tz: R.True(Ks.Val.is_term(z)),
  at: {R.Cx.at(x, n) == Cd.Step.next{Runs.at(Cd.Code.app{False{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, y, z, kf)} : Cd.Step}, below: N.Below(R.Cx.env(x), False{}, fs, kf)) ->
  N.Runs(p, x, n, r, Fl.State{Fl.Code.app{False{}, Fl.Atom.loc{1n}, Fl.Atom.loc{0n}}, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}, fs}):
  Rk.end(p, x, n, r, Fl.State{Fl.Code.app{False{}, Fl.Atom.loc{1n}, Fl.Atom.loc{0n}}, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}, fs}, (z, (y, (kf, ((db, tz), ((da, ty), (below,
    two.gets(x, n, Runs.at(Cd.Code.app{False{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, y, z, kf), z, y, kf, at, {==}))))))))

# Blocks
# ------

# a block that is right for each two values that its frame can have
def from.starts(-l: D.Fit, -c: Cd.Code, -p: Fs.Prog, -x: R.Cx, -n: Nat, -r: Nat, -env: Fl.Val, -fs: List<&2, Fl.Frame>, -kf: List<&2, Cd.Frame>, -k: Fl.Code, h: Starts(l, c, x, n, env, kf),
  f: @+a: Fl.Val -> @+b: Fl.Val -> @+y: Cd.Val -> @+z: Cd.Val -> @+da: R.Is(D.Val.den(R.Cx.env(x), a), y) -> @+db: R.Is(D.Val.den(R.Cx.env(x), b), z) -> @+f: R.True(D.Vals.fit(D.Fit.start(l, Fl.Way.frame{}), Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}})) ->
    @+at: {R.Cx.at(x, n) == Cd.Step.next{Runs.at(c, y, z, kf)} : Cd.Step} -> N.Runs(p, x, n, r, Fl.State{k, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}, fs})) -> N.Runs(p, x, n, r, Fl.State{k, env, fs}):
  match h:
    case (+a, (+b, (+y, (+z, (e, (+da, (+db, (+g, at)))))))):
      %Equal.sym(Fl.Val, env, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}, e) : N.Runs(p, x, n, r, Fl.State{k, _, fs})
      f(a, b, y, z, da, db, g, at)

# what a start says, when the block f gives a term and gets l
def begins.of(-f: Nt.Fn, +c: Cd.Code, +l: D.Fit, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, w: {N.Fn.gives(R.Cx.env(x), f) == False{} : Bool}, g: {D.Fn.gets(R.Cx.env(x), f) == l : D.Fit},
  tl: @+ys: Cd.Val -> R.True(D.Vals.fit(D.Fit.start(l, Fl.Way.frame{}), ys)) -> {Ks.Val.is_term(Tail(ys)) == False{} : Bool}, b: N.Begins(f, Frame.tpl(c), x, n, env, fs, kf)) -> R.P2(N.Below(R.Cx.env(x), False{}, fs, kf), Starts(l, c, x, n, env, kf)):
  match b:
    case (_, (below, (place, _))):
      ((%w : N.Below(R.Cx.env(x), _, fs, kf); below), starts.of(l, c, x, n, env, kf, tl, (%g : N.Place(_, Frame.tpl(c), x, n, env, kf); place)))

def third(-A: Data, -B: Data, -C: Data, h: R.P3(A, B, C)) -> C:
  (_, k) = h
  (_, c) = k
  c

def first.runs(+q: Bk.Quan, live: {Cd.Quan.is_dead(q) == False{} : Bool}, +p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, -r: Nat, b: N.Begins(Fl.Rt.pair_a(q), Frame.tpl(Cd.Code.pair_a(q)), x, n, env, fs, kf)) -> N.Runs(p, x, n, r, Fl.State{first.code(q), env, fs}):
  Ki.p2.use(N.Below(R.Cx.env(x), False{}, fs, kf), Starts(D.Fit.terms{}, Cd.Code.pair_a(q), x, n, env, kf), N.Runs(p, x, n, r, Fl.State{first.code(q), env, fs}),
    begins.of(Fl.Rt.pair_a(q), Cd.Code.pair_a(q), D.Fit.terms{}, x, n, env, fs, kf, third({D.Spec.at(R.Cx.env(x), Fl.Rt.pair_a(q)) == D.Rt.frame(Cd.Code.pair_a(q)) : Maybe<&2, Dr.Tpl>}, {N.Fn.waits(R.Cx.env(x), Fl.Rt.pair_a(q)) == False{} : Bool}, {N.Fn.gives(R.Cx.env(x), Fl.Rt.pair_a(q)) == False{} : Bool}, Wa.first.waits(R.Cx.env(x), q, live)),
      Ev.first.gets(R.Cx.env(x), q), ys => f => terms.tail(ys, f), b),
    below => st => from.starts(D.Fit.terms{}, Cd.Code.pair_a(q), p, x, n, r, env, fs, kf, first.code(q), st,
      a => c => y => z => da => dc => f => at => first.end(q, p, x, n, r, fs, kf, a, c, y, z, da, dc, Ki.fst(R.True(Ks.Val.is_term(y)), R.True(Ks.Val.is_term(z)), both.terms(y, z, f)), Ki.snd(R.True(Ks.Val.is_term(y)), R.True(Ks.Val.is_term(z)), both.terms(y, z, f)), at, below)))

def second.runs(+q: Bk.Quan, +p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, -r: Nat, b: N.Begins(Fl.Rt.pair_b(q), Frame.tpl(Cd.Code.pair_b(q)), x, n, env, fs, kf)) -> N.Runs(p, x, n, r, Fl.State{second.code(q), env, fs}):
  Ki.p2.use(N.Below(R.Cx.env(x), False{}, fs, kf), Starts(D.Fit.terms{}, Cd.Code.pair_b(q), x, n, env, kf), N.Runs(p, x, n, r, Fl.State{second.code(q), env, fs}),
    begins.of(Fl.Rt.pair_b(q), Cd.Code.pair_b(q), D.Fit.terms{}, x, n, env, fs, kf, third({D.Spec.at(R.Cx.env(x), Fl.Rt.pair_b(q)) == D.Rt.frame(Cd.Code.pair_b(q)) : Maybe<&2, Dr.Tpl>}, {N.Fn.waits(R.Cx.env(x), Fl.Rt.pair_b(q)) == False{} : Bool}, {N.Fn.gives(R.Cx.env(x), Fl.Rt.pair_b(q)) == False{} : Bool}, Wa.second.waits(R.Cx.env(x), q)),
      Ev.second.gets(R.Cx.env(x), q), ys => f => terms.tail(ys, f), b),
    below => st => from.starts(D.Fit.terms{}, Cd.Code.pair_b(q), p, x, n, r, env, fs, kf, second.code(q), st,
      a => c => y => z => da => dc => f => at => second.end(q, p, x, n, r, fs, kf, a, c, y, z, da, dc, Ki.fst(R.True(Ks.Val.is_term(y)), R.True(Ks.Val.is_term(z)), both.terms(y, z, f)), Ki.snd(R.True(Ks.Val.is_term(y)), R.True(Ks.Val.is_term(z)), both.terms(y, z, f)), at, below)))

def Apply.code(t: Bool) -> Cd.Code:
  Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}

def apply.gets(E: D.Env, t: Bool) -> {D.Fn.gets(E, Fl.Rt.apply(t)) == D.Fit.of{False{}, [1n]} : D.Fit}:
  match E t:
    case D.Env{_, _} True{}:
      {==}
    case D.Env{_, _} False{}:
      {==}

def apply.runs(+t: Bool, +p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, -r: Nat, b: N.Begins(Fl.Rt.apply(t), Frame.tpl(Apply.code(t)), x, n, env, fs, kf)) -> N.Runs(p, x, n, r, Fl.State{Fl.Code.apply{t, Fl.Atom.loc{0n}, Fl.Atom.loc{1n}}, env, fs}):
  Ki.p2.use(N.Below(R.Cx.env(x), False{}, fs, kf), Starts(D.Fit.of{False{}, [1n]}, Apply.code(t), x, n, env, kf), N.Runs(p, x, n, r, Fl.State{Fl.Code.apply{t, Fl.Atom.loc{0n}, Fl.Atom.loc{1n}}, env, fs}),
    begins.of(Fl.Rt.apply(t), Apply.code(t), D.Fit.of{False{}, [1n]}, x, n, env, fs, kf, third({D.Spec.at(R.Cx.env(x), Fl.Rt.apply(t)) == D.Rt.frame(Apply.code(t)) : Maybe<&2, Dr.Tpl>}, {N.Fn.waits(R.Cx.env(x), Fl.Rt.apply(t)) == False{} : Bool}, {N.Fn.gives(R.Cx.env(x), Fl.Rt.apply(t)) == False{} : Bool}, Wa.apply.waits(R.Cx.env(x), t)),
      apply.gets(R.Cx.env(x), t), ys => f => held.tail(ys, f), b),
    below => st => from.starts(D.Fit.of{False{}, [1n]}, Apply.code(t), p, x, n, r, env, fs, kf, Fl.Code.apply{t, Fl.Atom.loc{0n}, Fl.Atom.loc{1n}}, st,
      a => c => y => z => da => dc => f => at => apply.end(t, p, x, n, r, fs, kf, a, c, y, z, da, dc, f, at, below)))

def App.code() -> Cd.Code:
  Cd.Code.app{False{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}

def app.gets(E: D.Env) -> {D.Fn.gets(E, Fl.Rt.app()) == D.Fit.terms{} : D.Fit}:
  match E:
    case D.Env{_, _}:
      {==}

def app.runs(+p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, -r: Nat, b: N.Begins(Fl.Rt.app(), Frame.tpl(App.code()), x, n, env, fs, kf)) -> N.Runs(p, x, n, r, Fl.State{Fl.Code.app{False{}, Fl.Atom.loc{1n}, Fl.Atom.loc{0n}}, env, fs}):
  Ki.p2.use(N.Below(R.Cx.env(x), False{}, fs, kf), Starts(D.Fit.terms{}, App.code(), x, n, env, kf), N.Runs(p, x, n, r, Fl.State{Fl.Code.app{False{}, Fl.Atom.loc{1n}, Fl.Atom.loc{0n}}, env, fs}),
    begins.of(Fl.Rt.app(), App.code(), D.Fit.terms{}, x, n, env, fs, kf, third({D.Spec.at(R.Cx.env(x), Fl.Rt.app()) == D.Rt.frame(App.code()) : Maybe<&2, Dr.Tpl>}, {N.Fn.waits(R.Cx.env(x), Fl.Rt.app()) == False{} : Bool}, {N.Fn.gives(R.Cx.env(x), Fl.Rt.app()) == False{} : Bool}, Wa.app.waits(R.Cx.env(x))),
      app.gets(R.Cx.env(x)), ys => f => terms.tail(ys, f), b),
    below => st => from.starts(D.Fit.terms{}, App.code(), p, x, n, r, env, fs, kf, Fl.Code.app{False{}, Fl.Atom.loc{1n}, Fl.Atom.loc{0n}}, st,
      a => c => y => z => da => dc => f => at => app.end(p, x, n, r, fs, kf, a, c, y, z, da, dc, Ki.fst(R.True(Ks.Val.is_term(y)), R.True(Ks.Val.is_term(z)), both.terms(y, z, f)), Ki.snd(R.True(Ks.Val.is_term(y)), R.True(Ks.Val.is_term(z)), both.terms(y, z, f)), at, below)))

# The thunk that is stuck
# -----------------------

def Stuck.tpl() -> Dr.Tpl:
  Dr.Tpl{Fl.Way.exp{}, Dr.Body.go{Cd.Code.stuck{}, Nil{}, Nil{}, 0n}, Dr.Tab.args(0n), False{}}

# K is at the place of the thunk: so its next step is stuck
def stuck.pos(+l: D.Fit, +E: D.Env, +env: Fl.Val, +kf: List<&2, Cd.Frame>, +ys: Cd.Val, +s: Cd.Step, d: R.Is(D.Val.den(E, env), ys), h: L.StepIs(D.Tpl.pos.if(l, Stuck.tpl(), E, env, kf), s)) -> {s == Cd.Step.next{Cd.State{Cd.Code.stuck{}, Cd.Val.nil{}, kf}} : Cd.Step}:
  +k = {D.Fit.start(l, Fl.Way.exp{}) : D.Fit}
  step.some(Cd.Step.next{Cd.State{Cd.Code.stuck{}, Cd.Val.nil{}, kf}}, s, Ki.snd(R.True(Bool.and(D.Vals.fit(k, ys), D.Tab.fits(False{}, Dr.Tab.args(0n), env))), L.StepIs(Some{Cd.Step.next{Cd.State{Cd.Code.stuck{}, Cd.Val.nil{}, kf}}}, s),
    Tb.when.use(Bool.and(D.Vals.fit(k, ys), D.Tab.fits(False{}, Dr.Tab.args(0n), env)), u => D.Body.pos(Dr.Body.go{Cd.Code.stuck{}, Nil{}, Nil{}, 0n}, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), Dr.Tab.args(0n), D.Rho.of(ys)), kf), s,
      (%d : L.StepIs(D.Tpl.pos.of(_, k, Dr.Body.go{Cd.Code.stuck{}, Nil{}, Nil{}, 0n}, Dr.Tab.args(0n), D.Env.defs(E), env, kf), s); h))))

def stuck.runs(+p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, -r: Nat, b: N.Begins(Fl.Rt.stuck(), Stuck.tpl(), x, n, env, fs, kf)) -> N.Runs(p, x, n, r, Fl.State{Fl.Code.stuck{}, env, fs}):
  match b:
    case (_, (_, ((at, (_, (+ys, (d, _)))), _))):
      Rk.end(p, x, n, r, Fl.State{Fl.Code.stuck{}, env, fs}, ({==}, (1n+n, next(x, n, Cd.State{Cd.Code.stuck{}, Cd.Val.nil{}, kf}, stuck.pos(D.Fn.gets(R.Cx.env(x), Fl.Rt.stuck()), R.Cx.env(x), env, kf, ys, R.Cx.at(x, n), d, at)))))

# The law
# -------

# the program p has the block rt{u} of the template t, and it is right
def Right(-p: Fs.Prog, -E: D.Env, -u: Nat, -t: Dr.Tpl) -> Type:
  &c: Fl.Code -> {Fl.Block.find(Fs.Prog.blocks(p), Nt.Fn.rt{u}) == Some{Dr.Tpl.block(t, Nt.Fn.rt{u}, c)} : Maybe<&2, Fl.Block>} & N.Block.right(p, E, Nt.Fn.rt{u}, t, c)

def right.of(-p: Fs.Prog, -E: D.Env, -u: Nat, -t: Dr.Tpl, -t2: Dr.Tpl, e: {Some{t} == Some{t2} : Maybe<&2, Dr.Tpl>}, h: Right(p, E, u, t)) -> Right(p, E, u, t2):
  %K.some.inj(Dr.Tpl, t, t2, e) : Right(p, E, u, _)
  h

def rt.of(u: Nat, p: Fs.Prog, +E: D.Env, +t: Dr.Tpl, e: {D.Rt.tpl(u) == Some{t} : Maybe<&2, Dr.Tpl>}) -> Right(p, E, u, t):
  match u p:
    case 0n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 0n, t), t, e)
    case 1n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 1n, t), t, e)
    case 2n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 2n, t), t, e)
    case 3n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 3n, t), t, e)
    case 4n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 4n, t), t, e)
    case 5n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 5n, t), t, e)
    case 6n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 6n, t), t, e)
    case 7n Fs.Prog{+st, +ps}:
      right.of(Fs.Prog{st, ps}, E, 7n, Stuck.tpl(), t, e, (Fl.Code.stuck{}, ({==}, +x => +n => +env => +fs => +kf => i => b => r => stuck.runs(Fs.Prog{st, ps}, x, n, env, fs, kf, N.Rank.of(Nt.Fn.rt{7n}, Stuck.tpl()), b))))
    case 8n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 8n, t), t, e)
    case 9n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 9n, t), t, e)
    case 10n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 10n, t), t, e)
    case 11n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 11n, t), t, e)
    case 12n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 12n, t), t, e)
    case 13n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 13n, t), t, e)
    case 14n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 14n, t), t, e)
    case 15n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 15n, t), t, e)
    case 16n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 16n, t), t, e)
    case 17n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 17n, t), t, e)
    case 18n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 18n, t), t, e)
    case 19n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 19n, t), t, e)
    case 20n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 20n, t), t, e)
    case 21n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 21n, t), t, e)
    case 22n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 22n, t), t, e)
    case 23n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 23n, t), t, e)
    case 24n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 24n, t), t, e)
    case 25n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 25n, t), t, e)
    case 26n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 26n, t), t, e)
    case 27n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 27n, t), t, e)
    case 28n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 28n, t), t, e)
    case 29n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 29n, t), t, e)
    case 30n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 30n, t), t, e)
    case 31n Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 31n, t), t, e)
    case 32n Fs.Prog{+st, +ps}:
      right.of(Fs.Prog{st, ps}, E, 32n, Frame.tpl(Cd.Code.pair_a(Bk.Quan.Q1{})), t, e, (first.code(Bk.Quan.Q1{}), ({==}, +x => +n => +env => +fs => +kf => i => b => r => first.runs(Bk.Quan.Q1{}, {==}, Fs.Prog{st, ps}, x, n, env, fs, kf, N.Rank.of(Nt.Fn.rt{32n}, Frame.tpl(Cd.Code.pair_a(Bk.Quan.Q1{}))), b))))
    case 33n Fs.Prog{+st, +ps}:
      right.of(Fs.Prog{st, ps}, E, 33n, Frame.tpl(Cd.Code.pair_b(Bk.Quan.Q1{})), t, e, (second.code(Bk.Quan.Q1{}), ({==}, +x => +n => +env => +fs => +kf => i => b => r => second.runs(Bk.Quan.Q1{}, Fs.Prog{st, ps}, x, n, env, fs, kf, N.Rank.of(Nt.Fn.rt{33n}, Frame.tpl(Cd.Code.pair_b(Bk.Quan.Q1{}))), b))))
    case 34n Fs.Prog{+st, +ps}:
      right.of(Fs.Prog{st, ps}, E, 34n, Frame.tpl(Cd.Code.pair_a(Bk.Quan.Q2{})), t, e, (first.code(Bk.Quan.Q2{}), ({==}, +x => +n => +env => +fs => +kf => i => b => r => first.runs(Bk.Quan.Q2{}, {==}, Fs.Prog{st, ps}, x, n, env, fs, kf, N.Rank.of(Nt.Fn.rt{34n}, Frame.tpl(Cd.Code.pair_a(Bk.Quan.Q2{}))), b))))
    case 35n Fs.Prog{+st, +ps}:
      right.of(Fs.Prog{st, ps}, E, 35n, Frame.tpl(Cd.Code.pair_b(Bk.Quan.Q2{})), t, e, (second.code(Bk.Quan.Q2{}), ({==}, +x => +n => +env => +fs => +kf => i => b => r => second.runs(Bk.Quan.Q2{}, Fs.Prog{st, ps}, x, n, env, fs, kf, N.Rank.of(Nt.Fn.rt{35n}, Frame.tpl(Cd.Code.pair_b(Bk.Quan.Q2{}))), b))))
    case 36n Fs.Prog{+st, +ps}:
      right.of(Fs.Prog{st, ps}, E, 36n, Frame.tpl(Cd.Code.pair_b(Bk.Quan.Q0{})), t, e, (second.code(Bk.Quan.Q0{}), ({==}, +x => +n => +env => +fs => +kf => i => b => r => second.runs(Bk.Quan.Q0{}, Fs.Prog{st, ps}, x, n, env, fs, kf, N.Rank.of(Nt.Fn.rt{36n}, Frame.tpl(Cd.Code.pair_b(Bk.Quan.Q0{}))), b))))
    case 37n Fs.Prog{+st, +ps}:
      right.of(Fs.Prog{st, ps}, E, 37n, Frame.tpl(Apply.code(False{})), t, e, (Fl.Code.apply{False{}, Fl.Atom.loc{0n}, Fl.Atom.loc{1n}}, ({==}, +x => +n => +env => +fs => +kf => i => b => r => apply.runs(False{}, Fs.Prog{st, ps}, x, n, env, fs, kf, N.Rank.of(Nt.Fn.rt{37n}, Frame.tpl(Apply.code(False{}))), b))))
    case 38n Fs.Prog{+st, +ps}:
      right.of(Fs.Prog{st, ps}, E, 38n, Frame.tpl(Apply.code(True{})), t, e, (Fl.Code.apply{True{}, Fl.Atom.loc{0n}, Fl.Atom.loc{1n}}, ({==}, +x => +n => +env => +fs => +kf => i => b => r => apply.runs(True{}, Fs.Prog{st, ps}, x, n, env, fs, kf, N.Rank.of(Nt.Fn.rt{38n}, Frame.tpl(Apply.code(True{}))), b))))
    case 39n Fs.Prog{+st, +ps}:
      right.of(Fs.Prog{st, ps}, E, 39n, Frame.tpl(App.code()), t, e, (Fl.Code.app{False{}, Fl.Atom.loc{1n}, Fl.Atom.loc{0n}}, ({==}, +x => +n => +env => +fs => +kf => i => b => r => app.runs(Fs.Prog{st, ps}, x, n, env, fs, kf, N.Rank.of(Nt.Fn.rt{39n}, Frame.tpl(App.code())), b))))
    case 40n+(+v) Fs.Prog{+st, +ps}:
      K.none.some(Dr.Tpl, Right(Fs.Prog{st, ps}, E, 40n+v, t), t, e)

def S.rt.ok(p, E, u, t, e):
  rt.of(u, p, E, t, e)
