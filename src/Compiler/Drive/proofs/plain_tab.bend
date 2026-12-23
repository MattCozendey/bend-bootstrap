# Drive: what the plain version of a block knows of its values
# ==============================================================
#
# It does not know which of them are numbers (Dr.Tab.plain). Its names stand for the same.

import Base
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K
import ./tab_less.bend as L
import ./tab_first.bend as Tf
import ./tab_tpl.bend as Tt
import ./tab_begin.bend as Tb
import ./world_fits.bend as F

# Names
# -----

def right.same(es: List<&2, Dr.Ent>, +m: Nat, +n: Nat, h: R.True(D.Ents.are_right(es, m, n))) -> R.True(D.Ents.are_right(Dr.Ents.plain(es, m, n), m, n)):
  match es:
    case Nil{}:
      h
    case Con{+e, +rest}:
      Tf.right.use(e, m, rest, n, e1 => m1 => n1 => R.True(D.Ents.are_right(Dr.Ents.plain(Con{e1, rest}, m1, n1), m1, n1)), h,
        j => so => p => k => K.and.i(Nat.is_eq(1n+j, 1n+j), D.Ents.are_right(Dr.Ents.plain(rest, p, j), p, j), F.nat.same(1n+j), right.same(rest, p, j, k)),
        nd => so => p => a => k => K.and.i(Dr.Sort.is_eq(Dr.Node.sort(nd, so, Dr.Tab{Dr.Ents.plain(rest, p, n), p, n}), Dr.Node.sort(nd, Dr.Node.sort(nd, so, Dr.Tab{Dr.Ents.plain(rest, p, n), p, n}), Dr.Tab{Dr.Ents.plain(rest, p, n), p, n})),
          D.Ents.are_right(Dr.Ents.plain(rest, p, n), p, n), Tt.sort.again(nd, so, Dr.Tab{Dr.Ents.plain(rest, p, n), p, n}), right.same(rest, p, n, k)))

def eval.same(es: List<&2, Dr.Ent>, +m: Nat, +n: Nat, +kd: List<&2, Cd.Def>, +gs: D.Rho(), h: R.True(D.Ents.are_right(es, m, n))) -> {D.Ents.eval(kd, Dr.Ents.plain(es, m, n), gs) == D.Ents.eval(kd, es, gs) : D.Rho()}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      Tf.right.use(e, m, rest, n, e1 => m1 => n1 => {D.Ents.eval(kd, Dr.Ents.plain(Con{e1, rest}, m1, n1), gs) == D.Ents.eval(kd, Con{e1, rest}, gs) : D.Rho()}, h,
        j => so => p => k => Equal.cong(D.Rho(), D.Rho(), z => D.Rho.snoc(z, D.Rho.at(gs, j)), D.Ents.eval(kd, Dr.Ents.plain(rest, p, j), gs), D.Ents.eval(kd, rest, gs), eval.same(rest, p, j, kd, gs, k)),
        nd => so => p => a => k => Equal.cong(D.Rho(), D.Rho(), +z => D.Rho.snoc(z, D.Node.den(kd, z, nd)), D.Ents.eval(kd, Dr.Ents.plain(rest, p, n), gs), D.Ents.eval(kd, rest, gs), eval.same(rest, p, n, kd, gs, k)))

def has.plain(so: Dr.Sort, v: Maybe<&2, Fl.Val>, h: R.True(D.Sort.has(so, v))) -> R.True(D.Sort.has(Dr.Sort.plain(so), v)):
  match so:
    case Dr.Sort.num{_}:
      {==}
    case Dr.Sort.any{}:
      h
    case Dr.Sort.free{}:
      h
    case Dr.Sort.data{}:
      h

def fit.same(es: List<&2, Dr.Ent>, +m: Nat, +n: Nat, +env: Fl.Val, h: R.True(D.Ents.are_right(es, m, n)), g: R.True(D.Ents.fit(es, env))) -> R.True(D.Ents.fit(Dr.Ents.plain(es, m, n), env)):
  match es:
    case Nil{}:
      g
    case Con{+e, +rest}:
      Tf.right.use(e, m, rest, n, e1 => m1 => n1 => R.True(D.Ents.fit(Con{e1, rest}, env)) -> R.True(D.Ents.fit(Dr.Ents.plain(Con{e1, rest}, m1, n1), env)), h,
        j => so => p => k => +g => K.and.i(D.Sort.has(Dr.Sort.plain(so), Fl.Val.at(env, j)), D.Ents.fit(Dr.Ents.plain(rest, p, j), env), has.plain(so, Fl.Val.at(env, j), K.and.l(D.Sort.has(so, Fl.Val.at(env, j)), D.Ents.fit(rest, env), g)),
          fit.same(rest, p, j, env, k, K.and.r(D.Sort.has(so, Fl.Val.at(env, j)), D.Ents.fit(rest, env), g))),
        nd => so => p => a => k => g => fit.same(rest, p, n, env, k, g))(g)

def first.same(es: List<&2, Dr.Ent>, +m: Nat, +n: Nat, +lo: Nat, +hi: Nat, h: R.True(D.Ents.are_right(es, m, n))) -> {Dr.Ents.first(Dr.Ents.plain(es, m, n), m, lo, hi) == Dr.Ents.first(es, m, lo, hi) : List<&2, Dr.Sym>}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      Tf.right.use(e, m, rest, n, e1 => m1 => n1 => {Dr.Ents.first(Dr.Ents.plain(Con{e1, rest}, m1, n1), m1, lo, hi) == Dr.Ents.first(Con{e1, rest}, m1, lo, hi) : List<&2, Dr.Sym>}, h,
        j => so => p => k => Equal.cong(List<&2, Dr.Sym>, List<&2, Dr.Sym>, z => Dr.First.con(Some{Fl.Atom.loc{j}}, p, lo, hi, z), Dr.Ents.first(Dr.Ents.plain(rest, p, j), p, lo, hi), Dr.Ents.first(rest, p, lo, hi), first.same(rest, p, j, lo, hi, k)),
        nd => so => p => a => k => first.same(rest, p, n, lo, hi, k))

# Tables
# ------

# what a table that fits says
def Fits(-es: List<&2, Dr.Ent>, -m: Nat, -n: Nat, -env: Fl.Val) -> Data:
  R.P3(R.True(D.Ents.are_right(es, m, n)), R.True(Nat.is_eq(n, Fl.Val.length(env))), R.True(D.Ents.fit(es, env)))

def fits.of(+es: List<&2, Dr.Ent>, +m: Nat, +n: Nat, +env: Fl.Val, +h: R.True(D.Tab.fits(False{}, Dr.Tab{es, m, n}, env))) -> Fits(es, m, n, env):
  +a = D.Ents.are_right(es, m, n)
  +b = Nat.is_eq(n, Fl.Val.length(env))
  +c = D.Ents.fit(es, env)
  +k = {h : R.True(Bool.and(a, Bool.and(b, c)))}
  +k2 = K.and.r(a, Bool.and(b, c), k)
  (K.and.l(a, Bool.and(b, c), k), (K.and.l(b, c, k2), K.and.r(b, c, k2)))

def fits.parts(+es: List<&2, Dr.Ent>, +m: Nat, +n: Nat, +env: Fl.Val, +a: R.True(D.Ents.are_right(es, m, n)), b: R.True(Nat.is_eq(n, Fl.Val.length(env))), c: R.True(D.Ents.fit(es, env))) -> R.True(D.Tab.fits(False{}, Dr.Tab.plain(Dr.Tab{es, m, n}), env)):
  +fs = Dr.Ents.plain(es, m, n)
  K.and.i(D.Ents.are_right(fs, m, n), Bool.and(Nat.is_eq(n, Fl.Val.length(env)), D.Ents.fit(fs, env)), right.same(es, m, n, a), K.and.i(Nat.is_eq(n, Fl.Val.length(env)), D.Ents.fit(fs, env), b, fit.same(es, m, n, env, a, c)))

def fits.same(+es: List<&2, Dr.Ent>, +m: Nat, +n: Nat, +env: Fl.Val, h: Fits(es, m, n, env)) -> R.True(D.Tab.fits(False{}, Dr.Tab.plain(Dr.Tab{es, m, n}), env)):
  (a, q) = h
  (b, c) = q
  fits.parts(es, m, n, env, a, b, c)

# Blocks
# ------

def pos.tab(+xs: Cd.Val, +l: D.Fit, +b: Dr.Body, +es: List<&2, Dr.Ent>, +m: Nat, +n: Nat, +kd: List<&2, Cd.Def>, +env: Fl.Val, +kf: List<&2, Cd.Frame>, -s: Cd.Step, v: R.True(D.Vals.fit(l, xs)), +ft: Fits(es, m, n, env),
  p: L.StepIs(D.Body.pos(b, kd, D.Ents.eval(kd, es, D.Rho.of(xs)), kf), s)) -> L.StepIs(D.Tpl.pos.of(Some{xs}, l, b, Dr.Tab.plain(Dr.Tab{es, m, n}), kd, env, kf), s):
  (r, _) = ft
  %Equal.sym(Bool, Bool.and(D.Vals.fit(l, xs), D.Tab.fits(False{}, Dr.Tab.plain(Dr.Tab{es, m, n}), env)), True{}, K.and.i(D.Vals.fit(l, xs), D.Tab.fits(False{}, Dr.Tab.plain(Dr.Tab{es, m, n}), env), v, fits.same(es, m, n, env, ft))) :
    L.StepIs(D.Step.when(_, u => D.Body.pos(b, kd, D.Tab.eval(kd, Dr.Tab.plain(Dr.Tab{es, m, n}), D.Rho.of(xs)), kf)), s)
  %Equal.sym(D.Rho(), D.Ents.eval(kd, Dr.Ents.plain(es, m, n), D.Rho.of(xs)), D.Ents.eval(kd, es, D.Rho.of(xs)), eval.same(es, m, n, kd, D.Rho.of(xs), r)) : L.StepIs(D.Body.pos(b, kd, _, kf), s)
  p

def pos.when(+xs: Cd.Val, +l: D.Fit, +b: Dr.Body, +es: List<&2, Dr.Ent>, +m: Nat, +n: Nat, +kd: List<&2, Cd.Def>, +env: Fl.Val, +kf: List<&2, Cd.Frame>, -s: Cd.Step,
  h: R.P2(R.True(Bool.and(D.Vals.fit(l, xs), D.Tab.fits(False{}, Dr.Tab{es, m, n}, env))), L.StepIs(D.Body.pos(b, kd, D.Ents.eval(kd, es, D.Rho.of(xs)), kf), s))) -> L.StepIs(D.Tpl.pos.of(Some{xs}, l, b, Dr.Tab.plain(Dr.Tab{es, m, n}), kd, env, kf), s):
  (+a, p) = h
  pos.tab(xs, l, b, es, m, n, kd, env, kf, s, K.and.l(D.Vals.fit(l, xs), D.Tab.fits(False{}, Dr.Tab{es, m, n}, env), a), fits.of(es, m, n, env, K.and.r(D.Vals.fit(l, xs), D.Tab.fits(False{}, Dr.Tab{es, m, n}, env), a)), p)

# LEMMA: the block starts at the same place
def pos.plain(ys: Maybe<&2, Cd.Val>, +l: D.Fit, +b: Dr.Body, t: Dr.Tab, +kd: List<&2, Cd.Def>, +env: Fl.Val, +kf: List<&2, Cd.Frame>, -s: Cd.Step, h: L.StepIs(D.Tpl.pos.of(ys, l, b, t, kd, env, kf), s)) -> L.StepIs(D.Tpl.pos.of(ys, l, b, Dr.Tab.plain(t), kd, env, kf), s):
  match ys t:
    case Some{+xs} Dr.Tab{+es, +m, +n}:
      pos.when(xs, l, b, es, m, n, kd, env, kf, s, Tb.when.use(Bool.and(D.Vals.fit(l, xs), D.Tab.fits(False{}, Dr.Tab{es, m, n}, env)), u => D.Body.pos(b, kd, D.Ents.eval(kd, es, D.Rho.of(xs)), kf), s, h))
    case None{} _:
      h

def right.when(+xs: Cd.Val, +l: D.Fit, +es: List<&2, Dr.Ent>, +m: Nat, +n: Nat, +env: Fl.Val, -B: Data, h: R.P2(R.True(Bool.and(D.Vals.fit(l, xs), D.Tab.fits(False{}, Dr.Tab{es, m, n}, env))), B)) -> R.True(D.Ents.are_right(es, m, n)):
  (a, _) = h
  K.fst(R.True(D.Ents.are_right(es, m, n)), R.P2(R.True(Nat.is_eq(n, Fl.Val.length(env))), R.True(D.Ents.fit(es, env))), fits.of(es, m, n, env, K.and.r(D.Vals.fit(l, xs), D.Tab.fits(False{}, Dr.Tab{es, m, n}, env), a)))

# a block that starts somewhere has a table that is right
def pos.right(ys: Maybe<&2, Cd.Val>, +l: D.Fit, +b: Dr.Body, +es: List<&2, Dr.Ent>, +m: Nat, +n: Nat, +kd: List<&2, Cd.Def>, +env: Fl.Val, +kf: List<&2, Cd.Frame>, -s: Cd.Step, h: L.StepIs(D.Tpl.pos.of(ys, l, b, Dr.Tab{es, m, n}, kd, env, kf), s)) ->
  R.True(D.Ents.are_right(es, m, n)):
  match ys:
    case Some{+xs}:
      right.when(xs, l, es, m, n, env, L.StepIs(D.Body.pos(b, kd, D.Ents.eval(kd, es, D.Rho.of(xs)), kf), s),
        Tb.when.use(Bool.and(D.Vals.fit(l, xs), D.Tab.fits(False{}, Dr.Tab{es, m, n}, env)), u => D.Body.pos(b, kd, D.Ents.eval(kd, es, D.Rho.of(xs)), kf), s, h))
    case None{}:
      L.no.step(R.True(D.Ents.are_right(es, m, n)), s, h)

def first.tab(w: Fl.Way, +es: List<&2, Dr.Ent>, +m: Nat, +n: Nat, +k: Nat, h: R.True(D.Ents.are_right(es, m, n))) -> {Dr.Tab.first(Dr.Tab.plain(Dr.Tab{es, m, n}), w, k) == Dr.Tab.first(Dr.Tab{es, m, n}, w, k) : List<&2, Dr.Sym>}:
  match w:
    case Fl.Way.frame{}:
      first.same(es, m, n, 1n, 1n+k, h)
    case Fl.Way.run{}:
      first.same(es, m, n, 0n, k, h)
    case Fl.Way.exp{}:
      first.same(es, m, n, 0n, k, h)
    case Fl.Way.fun{_}:
      first.same(es, m, n, 0n, k, h)

def words.body(b: Dr.Body, +w: Fl.Way, +es: List<&2, Dr.Ent>, +m: Nat, +n: Nat, +kd: List<&2, Cd.Def>, +p: D.Rho(), +kf: List<&2, Cd.Frame>, h: R.True(D.Ents.are_right(es, m, n))) ->
  {D.Body.words(b, w, Dr.Tab.plain(Dr.Tab{es, m, n}), kd, p, kf) == D.Body.words(b, w, Dr.Tab{es, m, n}, kd, p, kf) : Nat}:
  match b:
    case Dr.Body.fun{_, _}:
      {==}
    case Dr.Body.pap{_, _, _}:
      {==}
    case Dr.Body.args{_, _}:
      {==}
    case Dr.Body.frs{_}:
      {==}
    case Dr.Body.go{_, _, +fs, +k}:
      Equal.cong(List<&2, Dr.Sym>, Nat, z => Nat.add(D.Maybe.words(D.Syms.den(kd, p, z), True{}), D.Frames.words(D.Frs.den(kd, p, fs, kf))), Dr.Tab.first(Dr.Tab.plain(Dr.Tab{es, m, n}), w, k), Dr.Tab.first(Dr.Tab{es, m, n}, w, k), first.tab(w, es, m, n, k, h))

# LEMMA: it needs the same words
def words.plain(ys: Maybe<&2, Cd.Val>, +w: Fl.Way, +b: Dr.Body, +es: List<&2, Dr.Ent>, +m: Nat, +n: Nat, +kd: List<&2, Cd.Def>, +kf: List<&2, Cd.Frame>, +h: R.True(D.Ents.are_right(es, m, n))) ->
  {D.Tpl.words.of(ys, w, b, Dr.Tab.plain(Dr.Tab{es, m, n}), kd, kf) == D.Tpl.words.of(ys, w, b, Dr.Tab{es, m, n}, kd, kf) : Nat}:
  match ys:
    case Some{+xs}:
      %Equal.sym(D.Rho(), D.Ents.eval(kd, Dr.Ents.plain(es, m, n), D.Rho.of(xs)), D.Ents.eval(kd, es, D.Rho.of(xs)), eval.same(es, m, n, kd, D.Rho.of(xs), h)) :
        {D.Body.words(b, w, Dr.Tab.plain(Dr.Tab{es, m, n}), kd, _, kf) == D.Tpl.words.of(Some{xs}, w, b, Dr.Tab{es, m, n}, kd, kf) : Nat}
      words.body(b, w, es, m, n, kd, D.Ents.eval(kd, es, D.Rho.of(xs)), kf, h)
    case None{}:
      {==}
