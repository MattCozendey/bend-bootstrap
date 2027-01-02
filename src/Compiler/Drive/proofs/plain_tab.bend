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
import ../../../Shared/proofs/kit.bend as Wk
import ./tab_ix.bend as Ix
import ./tab_view.bend as Tv
import ./tab_less.bend as L
import ./tab_first.bend as Tf
import ./tab_tpl.bend as Tt
import ./tab_begin.bend as Tb
import ./world_fits.bend as F
import ../../Select/proofs/terms.bend as Te
import ./terms.bend as Te2

# Names
# -----

# the plain entries of the m names, from the entry g of the name p = m - 1 on
def Plain(+es: Dr.Ix, +p: Nat, +n: Nat, g: Maybe<&2, Dr.Ent>) -> Dr.Ix:
  Dr.Ents.plain.go(1n+p, Dr.PK.of(g), es, n)

# the last entry, which Ents.plain reads first
def last(+es: Dr.Ix, +p: Nat) -> {Dr.Ix.get(es, Nat.sub(p, 0n)) == Dr.Ix.get(es, p) : Maybe<&2, Dr.Ent>}:
  Equal.cong(Nat, Maybe<&2, Dr.Ent>, z => Dr.Ix.get(es, z), Nat.sub(p, 0n), p, Wk.sub.zero(p))

def IhR(+es: Dr.Ix, +p: Nat) -> Type:
  @+j: Nat -> @+k: D.Yes.are_right(es, p, j) -> Wk.Yes(D.Ents.are_right(Dr.Ents.plain(es, p, j), p, j))

def right.same(+es: Dr.Ix, m: Nat, +n: Nat, +h: D.Yes.are_right(es, m, n)) -> Wk.Yes(D.Ents.are_right(Dr.Ents.plain(es, m, n), m, n)):
  match m:
    case 0n:
      h
    case 1n+(+p):
      %Equal.sym(Maybe<&2, Dr.Ent>, Dr.Ix.get(es, Nat.sub(p, 0n)), Dr.Ix.get(es, p), last(es, p)) : Wk.Yes(D.Ents.are_right(Plain(es, p, n, _), 1n+p, n))
      Tf.right.use(Dr.Ix.get(es, p), es, p, n, g1 => n1 => IhR(es, p) -> Wk.Yes(D.Ents.are_right(Plain(es, p, n1, g1), 1n+p, n1)), h,
        +j => so => k => ih => (+q = Dr.Ents.plain(es, p, j); +e = {Dr.Ent{Some{Fl.Atom.loc{j}}, Dr.Node.any{}, Dr.Sort.plain(so), None{}} : Dr.Ent}; +t2 = Dr.Ix.set(q, p, e); %Equal.sym(Maybe<&2, Dr.Ent>, Dr.Ix.get(t2, p), Some{e}, Ix.set.at(q, p, e)) : Wk.Yes(D.Ent.right(_, t2, p, 1n+j, j1 => D.Ents.are_right(t2, p, j1))); Wk.and.i(Nat.is_eq(1n+j, 1n+j), D.Ents.are_right(t2, p, j), Wk.eq.refl(1n+j), (%Equal.sym(Bool, D.Ents.are_right(t2, p, j), D.Ents.are_right(q, p, j), Tv.right.agree(t2, q, p, j, Tv.agree.set(q, p, e, p, Wk.le.refl(p)))) : Wk.Yes(_); ih(j, k)))), +nd => +so => a => k => ih => (+q2 = Dr.Ents.plain(es, p, n); +s0 = Dr.Node.sort(nd, so, Dr.Tab{q2, p, n}); +e2 = {Dr.Ent{None{}, nd, s0, None{}} : Dr.Ent}; +t4 = Tv.agree.set(q2, p, e2, p, Wk.le.refl(p)); +t1 = Dr.Ix.set(q2, p, e2); -t3 = D.Ents.are_right(t1, p, n); %Equal.sym(Maybe<&2, Dr.Ent>, Dr.Ix.get(t1, p), Some{e2}, Ix.set.at(q2, p, e2)) : Wk.Yes(D.Ent.right(_, t1, p, n, j12 => D.Ents.are_right(t1, p, j12))); %Equal.sym(Dr.Sort, Dr.Node.sort(nd, s0, Dr.Tab{t1, p, n}), Dr.Node.sort(nd, s0, Dr.Tab{q2, p, n}), Tv.sort.same(nd, s0, t1, q2, p, n, n, Tv.list.agree(t1, q2, p, t4))) : Wk.Yes(Bool.and(Dr.Sort.is_eq(s0, _), t3)); Wk.and.i(Dr.Sort.is_eq(s0, Dr.Node.sort(nd, s0, Dr.Tab{q2, p, n})), t3, Tt.sort.again(nd, so, Dr.Tab{q2, p, n}), (%Equal.sym(Bool, t3, D.Ents.are_right(q2, p, n), Tv.right.agree(t1, q2, p, n, t4)) : Wk.Yes(_); ih(n, k)))))(j => k => right.same(es, p, j, k))

def IhE(+es: Dr.Ix, +p: Nat, +kd: List<&2, Cd.Def>, +gs: D.Rho()) -> Type:
  @+j: Nat -> @+k: D.Yes.are_right(es, p, j) -> {D.Ents.eval(kd, D.Ix.list(Dr.Ents.plain(es, p, j), p), gs) == D.Ents.eval(kd, D.Ix.list(es, p), gs) : D.Rho()}

def EvalIs(+es: Dr.Ix, +p: Nat, +n: Nat, +kd: List<&2, Cd.Def>, +gs: D.Rho(), g: Maybe<&2, Dr.Ent>) -> Type:
  {D.Ents.eval(kd, D.Ix.list(Plain(es, p, n, g), 1n+p), gs) == D.Ents.eval(kd, Con{Tv.Entry(g), D.Ix.list(es, p)}, gs) : D.Rho()}

def eval.same(+es: Dr.Ix, m: Nat, +n: Nat, +kd: List<&2, Cd.Def>, +gs: D.Rho(), +h: D.Yes.are_right(es, m, n)) -> {D.Ents.eval(kd, D.Ix.list(Dr.Ents.plain(es, m, n), m), gs) == D.Ents.eval(kd, D.Ix.list(es, m), gs) : D.Rho()}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Maybe<&2, Dr.Ent>, Dr.Ix.get(es, Nat.sub(p, 0n)), Dr.Ix.get(es, p), last(es, p)) : {D.Ents.eval(kd, D.Ix.list(Plain(es, p, n, _), 1n+p), gs) == D.Ents.eval(kd, D.Ix.list(es, 1n+p), gs) : D.Rho()}
      Tf.right.use(Dr.Ix.get(es, p), es, p, n, g1 => n1 => IhE(es, p, kd, gs) -> EvalIs(es, p, n1, kd, gs, g1), h,
        +j => +so => k => ih => (+q = Dr.Ents.plain(es, p, j); +e = {Dr.Ent{Some{Fl.Atom.loc{j}}, Dr.Node.any{}, Dr.Sort.plain(so), None{}} : Dr.Ent}; %Equal.sym(List<&2, Dr.Ent>, D.Ix.list(Dr.Ix.set(q, p, e), 1n+p), Con{e, D.Ix.list(q, p)}, Tv.list.push(q, p, e)) : {D.Ents.eval(kd, _, gs) == D.Ents.eval(kd, Con{Te2.Ent.loc(j, so), D.Ix.list(es, p)}, gs) : D.Rho()}; (%ih(j, k) : {D.Rho.snoc(D.Ents.eval(kd, D.Ix.list(q, p), gs), D.Rho.at(gs, j)) == D.Rho.snoc(_, D.Rho.at(gs, j)) : D.Rho()}; {==})), +nd => +so => a => k => ih => (+q2 = Dr.Ents.plain(es, p, n); +e2 = {Dr.Ent{None{}, nd, Dr.Node.sort(nd, so, Dr.Tab{Dr.Ents.plain(es, p, n), p, n}), None{}} : Dr.Ent}; %Equal.sym(List<&2, Dr.Ent>, D.Ix.list(Dr.Ix.set(q2, p, e2), 1n+p), Con{e2, D.Ix.list(q2, p)}, Tv.list.push(q2, p, e2)) : {D.Ents.eval(kd, _, gs) == D.Ents.eval(kd, Con{Dr.Ent{None{}, nd, so, None{}}, D.Ix.list(es, p)}, gs) : D.Rho()}; Equal.cong(D.Rho(), D.Rho(), +z2 => D.Rho.snoc(z2, D.Node.den(kd, z2, nd)), D.Ents.eval(kd, D.Ix.list(q2, p), gs), D.Ents.eval(kd, D.Ix.list(es, p), gs), ih(n, k))))(j => k => eval.same(es, p, j, kd, gs, k))

def IhF(+es: Dr.Ix, +p: Nat, +env: Fl.Val) -> Type:
  @+j: Nat -> @+k: D.Yes.are_right(es, p, j) -> @+f: Wk.Yes(D.Ents.fit(D.Ix.list(es, p), env)) -> Wk.Yes(D.Ents.fit(D.Ix.list(Dr.Ents.plain(es, p, j), p), env))

def fit.same(+es: Dr.Ix, m: Nat, +n: Nat, +env: Fl.Val, +h: D.Yes.are_right(es, m, n), g: Wk.Yes(D.Ents.fit(D.Ix.list(es, m), env))) -> Wk.Yes(D.Ents.fit(D.Ix.list(Dr.Ents.plain(es, m, n), m), env)):
  match m:
    case 0n:
      g
    case 1n+(+p):
      %Equal.sym(Maybe<&2, Dr.Ent>, Dr.Ix.get(es, Nat.sub(p, 0n)), Dr.Ix.get(es, p), last(es, p)) : Wk.Yes(D.Ents.fit(D.Ix.list(Plain(es, p, n, _), 1n+p), env))
      Tf.right.use(Dr.Ix.get(es, p), es, p, n, g1 => n1 => IhF(es, p, env) -> Wk.Yes(D.Ents.fit(Con{Tv.Entry(g1), D.Ix.list(es, p)}, env)) -> Wk.Yes(D.Ents.fit(D.Ix.list(Plain(es, p, n1, g1), 1n+p), env)), h,
        +j => +so => k => ih => +f => (+t1 = Fl.Val.at(env, j); (+q = Dr.Ents.plain(es, p, j); +e = {Dr.Ent{Some{Fl.Atom.loc{j}}, Dr.Node.any{}, Dr.Sort.plain(so), None{}} : Dr.Ent}; %Equal.sym(List<&2, Dr.Ent>, D.Ix.list(Dr.Ix.set(q, p, e), 1n+p), Con{e, D.Ix.list(q, p)}, Tv.list.push(q, p, e)) : Wk.Yes(D.Ents.fit(_, env)); Wk.and.i(D.Sort.has(Dr.Sort.plain(so), t1), D.Ents.fit(D.Ix.list(q, p), env), {\{Dr.Sort.num: _ => h2 => {==}; \{Dr.Sort.any: h2 => h2; \{Dr.Sort.free: h2 => h2; \{Dr.Sort.data: h2 => h2; \{}}}}} : @so2: Dr.Sort -> @h2: Wk.Yes(D.Sort.has(so2, t1)) -> Wk.Yes(D.Sort.has(Dr.Sort.plain(so2), t1))}(so, Wk.and.l(D.Sort.has(so, t1), D.Ents.fit(D.Ix.list(es, p), env), f)), ih(j, k, Wk.and.r(D.Sort.has(so, t1), D.Ents.fit(D.Ix.list(es, p), env), f))))), +nd => so => a => k => ih => f => (+q2 = Dr.Ents.plain(es, p, n); +e2 = {Dr.Ent{None{}, nd, Dr.Node.sort(nd, so, Dr.Tab{Dr.Ents.plain(es, p, n), p, n}), None{}} : Dr.Ent}; %Equal.sym(List<&2, Dr.Ent>, D.Ix.list(Dr.Ix.set(q2, p, e2), 1n+p), Con{e2, D.Ix.list(q2, p)}, Tv.list.push(q2, p, e2)) : Wk.Yes(D.Ents.fit(_, env)); ih(n, k, f)))(j => k => f => fit.same(es, p, j, env, k, f), g)

def IhN(+es: Dr.Ix, +p: Nat, +lo: Nat, +hi: Nat) -> Type:
  @+j: Nat -> @+k: D.Yes.are_right(es, p, j) -> {Dr.Ents.first(Dr.Ents.plain(es, p, j), p, lo, hi) == Dr.Ents.first(es, p, lo, hi) : List<&2, Dr.Sym>}

def FirstIs(+es: Dr.Ix, +p: Nat, +n: Nat, +lo: Nat, +hi: Nat, g: Maybe<&2, Dr.Ent>) -> Type:
  {Dr.Ents.first(Plain(es, p, n, g), 1n+p, lo, hi) == Dr.First.con(Dr.Ent.place.of(g), p, lo, hi, Dr.Ents.first(es, p, lo, hi)) : List<&2, Dr.Sym>}

def first.same(+es: Dr.Ix, m: Nat, +n: Nat, +lo: Nat, +hi: Nat, +h: D.Yes.are_right(es, m, n)) -> {Dr.Ents.first(Dr.Ents.plain(es, m, n), m, lo, hi) == Dr.Ents.first(es, m, lo, hi) : List<&2, Dr.Sym>}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      -t1 = Dr.Ents.first(es, p, lo, hi)
      %Equal.sym(Maybe<&2, Dr.Ent>, Dr.Ix.get(es, Nat.sub(p, 0n)), Dr.Ix.get(es, p), last(es, p)) : {Dr.Ents.first(Plain(es, p, n, _), 1n+p, lo, hi) == Dr.Ents.first(es, 1n+p, lo, hi) : List<&2, Dr.Sym>}
      Tf.right.use(Dr.Ix.get(es, p), es, p, n, g1 => n1 => IhN(es, p, lo, hi) -> FirstIs(es, p, n1, lo, hi, g1), h,
        +j => so => k => ih => (+t3: Fl.Atom = Fl.Atom.loc{j}; (+q = Dr.Ents.plain(es, p, j); +e = {Dr.Ent{Some{t3}, Dr.Node.any{}, Dr.Sort.plain(so), None{}} : Dr.Ent}; -t4 = Dr.Ix.set(q, p, e); %Equal.sym(Maybe<&2, Dr.Ent>, Dr.Ix.get(t4, p), Some{e}, Ix.set.at(q, p, e)) : {Dr.First.con(Dr.Ent.place.of(_), p, lo, hi, Dr.Ents.first.go(p, t4, lo, hi)) == Dr.First.con(Some{t3}, p, lo, hi, t1) : List<&2, Dr.Sym>}; %Equal.sym(List<&2, Dr.Sym>, Dr.Ents.first.go(p, t4, lo, hi), Dr.Ents.first.go(p, q, lo, hi), Tv.first.agree(t4, q, p, lo, hi, Tv.agree.set(q, p, e, p, Wk.le.refl(p)))) : {Dr.First.con(Some{t3}, p, lo, hi, _) == Dr.First.con(Some{t3}, p, lo, hi, t1) : List<&2, Dr.Sym>}; (%ih(j, k) : {Dr.First.con(Some{t3}, p, lo, hi, Dr.Ents.first(q, p, lo, hi)) == Dr.First.con(Some{t3}, p, lo, hi, _) : List<&2, Dr.Sym>}; {==}))), +nd => so => a => k => ih => (+q2 = Dr.Ents.plain(es, p, n); +e2 = {Dr.Ent{None{}, nd, Dr.Node.sort(nd, so, Dr.Tab{Dr.Ents.plain(es, p, n), p, n}), None{}} : Dr.Ent}; -t2 = Dr.Ix.set(q2, p, e2); %Equal.sym(Maybe<&2, Dr.Ent>, Dr.Ix.get(t2, p), Some{e2}, Ix.set.at(q2, p, e2)) : {Dr.First.con(Dr.Ent.place.of(_), p, lo, hi, Dr.Ents.first.go(p, t2, lo, hi)) == t1 : List<&2, Dr.Sym>}; %Equal.sym(List<&2, Dr.Sym>, Dr.Ents.first.go(p, t2, lo, hi), Dr.Ents.first.go(p, q2, lo, hi), Tv.first.agree(t2, q2, p, lo, hi, Tv.agree.set(q2, p, e2, p, Wk.le.refl(p)))) : {_ == t1 : List<&2, Dr.Sym>}; ih(n, k)))(j => k => first.same(es, p, j, lo, hi, k))

# Tables
# ------

# what a table that fits says
def Fits(-es: Dr.Ix, -m: Nat, -n: Nat, -env: Fl.Val) -> Data:
  Wk.P3(D.Yes.are_right(es, m, n), Wk.Yes(Te.is_eq.of2(n, env)), Wk.Yes(D.Ents.fit(D.Ix.list(es, m), env)))

def fits.of(+es: Dr.Ix, +m: Nat, +n: Nat, +env: Fl.Val, +h: Wk.Yes(D.Tab.fits(False{}, Dr.Tab{es, m, n}, env))) -> Fits(es, m, n, env):
  +a = D.Ents.are_right(es, m, n)
  +b = Te.is_eq.of2(n, env)
  +c = D.Ents.fit(D.Ix.list(es, m), env)
  +k = {h : Wk.Yes(Bool.and(a, Bool.and(b, c)))}
  +k2 = Wk.and.r(a, Bool.and(b, c), k)
  (Wk.and.l(a, Bool.and(b, c), k), (Wk.and.l(b, c, k2), Wk.and.r(b, c, k2)))

# LEMMA: the block starts at the same place
def pos.plain(ys: Maybe<&2, Cd.Val>, +l: D.Fit, +b: Dr.Body, t: Dr.Tab, +kd: List<&2, Cd.Def>, +env: Fl.Val, +kf: List<&2, Cd.Frame>, -s: Cd.Step, h: L.StepIs(D.Tpl.pos.of(ys, l, b, t, kd, env, kf), s)) -> L.StepIs(D.Tpl.pos.of(ys, l, b, Dr.Tab.plain(t), kd, env, kf), s):
  match ys t:
    case Some{+xs} Dr.Tab{+es, +m, +n}:
      -t6 = D.eval.list(kd, es, m, xs)
      +t3 = D.Vals.fit(l, xs)
      -t2 = D.Tab.fits(False{}, Dr.Tab{es, m, n}, env)
      -t1 = Dr.Tab.plain(Dr.Tab{es, m, n})
      -t5 = D.Tab.fits(False{}, t1, env)
      -t4 = L.StepIs(D.Tpl.pos.of(Some{xs}, l, b, t1, kd, env, kf), s)
      {\{Tuple: +a => p => {\{Tuple: +r => w1345 => (%Equal.sym(Bool, Bool.and(t3, t5), True{}, Wk.and.i(t3, t5, Wk.and.l(t3, t2, a), {\{Tuple: +a2 => \{Tuple: b2 => c => (+fs = Dr.Ents.plain(es, m, n); Wk.and.i(D.Ents.are_right(fs, m, n), Bool.and(Te.is_eq.of2(n, env), D.Ents.fit(D.Ix.list(fs, m), env)), right.same(es, m, n, a2), Wk.and.i(Te.is_eq.of2(n, env), D.Ents.fit(D.Ix.list(fs, m), env), b2, fit.same(es, m, n, env, a2, c)))); \{}}; \{}} : @h2: Fits(es, m, n, env) -> Wk.Yes(t5)}((r, w1345)))) : L.StepIs(D.Step.when(_, u2 => D.Body.pos(b, kd, D.Tab.eval(kd, t1, D.Rho.of(xs)), kf)), s); %Equal.sym(D.Rho(), D.Ents.eval(kd, D.Ix.list(Dr.Ents.plain(es, m, n), m), D.Rho.of(xs)), t6, eval.same(es, m, n, kd, D.Rho.of(xs), r)) : L.StepIs(D.Body.pos(b, kd, _, kf), s); p); \{}} : @+ft2: Fits(es, m, n, env) -> t4}(fits.of(es, m, n, env, Wk.and.r(t3, t2, a))); \{}} : @h3: Wk.P2(Wk.Yes(Bool.and(t3, t2)), L.StepIs(D.Body.pos(b, kd, t6, kf), s)) -> t4}(Tb.when.use(Bool.and(t3, D.Tab.fits(False{}, t, env)), u => D.Body.pos(b, kd, t6, kf), s, h))
    case None{} _:
      h

# a block that starts somewhere has a table that is right
def pos.right(ys: Maybe<&2, Cd.Val>, +l: D.Fit, +b: Dr.Body, +es: Dr.Ix, +m: Nat, +n: Nat, +kd: List<&2, Cd.Def>, +env: Fl.Val, +kf: List<&2, Cd.Frame>, -s: Cd.Step, h: L.StepIs(D.Tpl.pos.of(ys, l, b, Dr.Tab{es, m, n}, kd, env, kf), s)) ->
  D.Yes.are_right(es, m, n):
  match ys:
    case Some{+xs}:
      -t2 = D.Body.pos(b, kd, D.eval.list(kd, es, m, xs), kf)
      +t1 = D.Tab.fits(False{}, Dr.Tab{es, m, n}, env)
      {\{Tuple: a => _ => Wk.p2.fst(D.Yes.are_right(es, m, n), Wk.P2(Wk.Yes(Te.is_eq.of2(n, env)), Wk.Yes(D.Ents.fit(D.Ix.list(es, m), env))), fits.of(es, m, n, env, Wk.and.r(D.Vals.fit(l, xs), t1, a))); \{}} : @h2: Wk.P2(Wk.Yes(Bool.and(D.Vals.fit(l, xs), t1)), L.StepIs(t2, s)) -> D.Yes.are_right(es, m, n)}(Tb.when.use(Bool.and(D.Vals.fit(l, xs), t1), u => t2, s, h))
    case None{}:
      L.no.step(D.Yes.are_right(es, m, n), s, h)

# LEMMA: it needs the same words
def words.plain(ys: Maybe<&2, Cd.Val>, +w: Fl.Way, +b: Dr.Body, +es: Dr.Ix, +m: Nat, +n: Nat, +kd: List<&2, Cd.Def>, +kf: List<&2, Cd.Frame>, +h: D.Yes.are_right(es, m, n)) ->
  {D.Tpl.words.of(ys, w, b, Dr.Tab.plain(Dr.Tab{es, m, n}), kd, kf) == D.Tpl.words.of(ys, w, b, Dr.Tab{es, m, n}, kd, kf) : Nat}:
  match ys:
    case Some{+xs}:
      -t2: Dr.Tab = Dr.Tab{es, m, n}
      -t4 = Dr.Tab.plain(t2)
      -t1 = D.eval.list(kd, es, m, xs)
      %Equal.sym(D.Rho(), D.Ents.eval(kd, D.Ix.list(Dr.Ents.plain(es, m, n), m), D.Rho.of(xs)), t1, eval.same(es, m, n, kd, D.Rho.of(xs), h)) :
        {D.Body.words(b, w, t4, kd, _, kf) == D.Tpl.words.of(ys, w, b, t2, kd, kf) : Nat}
      {\{Dr.Body.fun: _ => _ => {==}; \{Dr.Body.pap: _ => _ => _ => {==}; \{Dr.Body.args: _ => _ => {==}; \{Dr.Body.frs: _ => {==}; \{Dr.Body.go: _ => _ => fs => +k => (+t3 = first.same(es, m, n, 0n, k, h); Equal.cong(List<&2, Dr.Sym>, Nat, z => Nat.add(D.Maybe.words(D.Syms.den(kd, t1, z), True{}), D.Frames.words(D.Frs.den(kd, t1, fs, kf))), Dr.Tab.first(t4, w, k), Dr.Tab.first(t2, w, k), {\{Fl.Way.frame: first.same(es, m, n, 1n, 1n+k, h); \{Fl.Way.run: t3; \{Fl.Way.exp: t3; \{Fl.Way.fun: _ => t3; \{}}}}} : @w2: Fl.Way -> {Dr.Tab.first(t4, w2, k) == Dr.Tab.first(t2, w2, k) : List<&2, Dr.Sym>}}(w))); \{}}}}}} : @b2: Dr.Body -> {D.Body.words(b2, w, t4, kd, t1, kf) == D.Body.words(b2, w, t2, kd, t1, kf) : Nat}}(b)
    case None{}:
      {==}
