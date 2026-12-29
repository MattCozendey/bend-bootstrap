# Drive: a block starts, and the value that it gets becomes known
# ===============================================================
#
# The meaning of a template (D.Fun.den, D.Frame.den) does not know the first value of its
# block. Here the block gets it: the names stand for the same, and the first one for it.

import Base
import ../../../Shared/tree.bend as Tr
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_kit.bend as K
import ./tab_less.bend as L
import ./tab_names.bend as N
import ./tab_nat.bend as W
import ./tab_tpl.bend as P

# The first name
# --------------

def hole.tail(e: Dr.Ent, -e2: Dr.Ent, -rest: List<&2, Dr.Ent>, h: R.True(D.Ents.hole(Con{e, Con{e2, rest}}))) -> R.True(D.Ents.hole(Con{e2, rest})):
  match e:
    case Dr.Ent{None{}, _, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.imm{_}}, _, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{1n+_}}, _, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.tup{_, _, _}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.row{_}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.ctor{_, _}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.norm{_}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.view{_, _}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.two{_, _, _}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.fun{_, _, _}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.pap{_, _, _}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.exp{_, _}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.part{_, _, _}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.rest{_, _}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.tail{_, _, _}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.open{_}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.prim{_, _, _}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.pick{_, _, _, _, _}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.any{}, Dr.Sort.free{}, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.any{}, Dr.Sort.data{}, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.any{}, Dr.Sort.num{_}, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.any{}, Dr.Sort.any{}, _}:
      h

def hole.one(e: Dr.Ent, -kd: List<&2, Cd.Def>, +gs: D.Rho(), h: R.True(D.Ents.hole([e]))) -> {D.Rho.at(D.Ents.eval(kd, [e], gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}:
  match e:
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.any{}, Dr.Sort.any{}, _}:
      {==}
    case Dr.Ent{None{}, _, _, _}:
      K.ff({D.Rho.at(D.Ents.eval(kd, [e], gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.imm{_}}, _, _, _}:
      K.ff({D.Rho.at(D.Ents.eval(kd, [e], gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{1n+_}}, _, _, _}:
      K.ff({D.Rho.at(D.Ents.eval(kd, [e], gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.tup{_, _, _}, _, _}:
      K.ff({D.Rho.at(D.Ents.eval(kd, [e], gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.row{_}, _, _}:
      K.ff({D.Rho.at(D.Ents.eval(kd, [e], gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.ctor{_, _}, _, _}:
      K.ff({D.Rho.at(D.Ents.eval(kd, [e], gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.norm{_}, _, _}:
      K.ff({D.Rho.at(D.Ents.eval(kd, [e], gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.view{_, _}, _, _}:
      K.ff({D.Rho.at(D.Ents.eval(kd, [e], gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.two{_, _, _}, _, _}:
      K.ff({D.Rho.at(D.Ents.eval(kd, [e], gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.fun{_, _, _}, _, _}:
      K.ff({D.Rho.at(D.Ents.eval(kd, [e], gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.pap{_, _, _}, _, _}:
      K.ff({D.Rho.at(D.Ents.eval(kd, [e], gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.exp{_, _}, _, _}:
      K.ff({D.Rho.at(D.Ents.eval(kd, [e], gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.part{_, _, _}, _, _}:
      K.ff({D.Rho.at(D.Ents.eval(kd, [e], gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.rest{_, _}, _, _}:
      K.ff({D.Rho.at(D.Ents.eval(kd, [e], gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.tail{_, _, _}, _, _}:
      K.ff({D.Rho.at(D.Ents.eval(kd, [e], gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.open{_}, _, _}:
      K.ff({D.Rho.at(D.Ents.eval(kd, [e], gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.prim{_, _, _}, _, _}:
      K.ff({D.Rho.at(D.Ents.eval(kd, [e], gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.pick{_, _, _, _, _}, _, _}:
      K.ff({D.Rho.at(D.Ents.eval(kd, [e], gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.any{}, Dr.Sort.free{}, _}:
      K.ff({D.Rho.at(D.Ents.eval(kd, [e], gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.any{}, Dr.Sort.data{}, _}:
      K.ff({D.Rho.at(D.Ents.eval(kd, [e], gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.any{}, Dr.Sort.num{_}, _}:
      K.ff({D.Rho.at(D.Ents.eval(kd, [e], gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)

# it stands for the first value of the block
def hole.at(es: List<&2, Dr.Ent>, +kd: List<&2, Cd.Def>, +gs: D.Rho(), h: R.True(D.Ents.hole(es))) -> {D.Rho.at(D.Ents.eval(kd, es, gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}:
  match es:
    case Nil{}:
      K.ff({None{} == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Con{e, Nil{}}:
      hole.one(e, kd, gs, h)
    case Con{+e, Con{+e2, +rest}}:
      Equal.trans(Maybe<&2, Cd.Val>, D.Rho.at(D.Ents.eval(kd, Con{e, Con{e2, rest}}, gs), 0n), D.Rho.at(D.Ents.eval(kd, Con{e2, rest}, gs), 0n), D.Rho.at(gs, 0n),
        N.rho.old(D.Ents.eval(kd, Con{e2, rest}, gs), D.Ent.eval(kd, e, gs, D.Ents.eval(kd, Con{e2, rest}, gs)), 0n,
          (%Equal.sym(Nat, D.Rho.length(D.Ents.eval(kd, Con{e2, rest}, gs)), 1n+List.length(&2, Dr.Ent, rest), P.eval.length(Con{e2, rest}, kd, gs)) : R.True(Nat.is_lt(0n, _)); {==})),
        hole.at(Con{e2, rest}, kd, gs, hole.tail(e, e2, rest, h)))

# no sort is known of a value that the template does not know
def has.fill(so: Dr.Sort, -u: Fl.Val, h: R.True(D.Sort.has(so, Some{Fl.Val.nil{}}))) -> R.True(D.Sort.has(so, Some{u})):
  match so:
    case Dr.Sort.any{}:
      {==}
    case Dr.Sort.free{}:
      {==}
    case Dr.Sort.data{}:
      K.ff(R.True(D.Sort.has(Dr.Sort.data{}, Some{u})), h)
    case Dr.Sort.num{t}:
      K.ff(R.True(D.Sort.has(Dr.Sort.num{t}, Some{u})), h)

def ent.fill(e: Dr.Ent, -u: Fl.Val, -us: Fl.Val, h: R.True(D.Ent.fits(e, Fl.Val.con{Fl.Val.nil{}, us}))) -> R.True(D.Ent.fits(e, Fl.Val.con{u, us})):
  match e:
    case Dr.Ent{None{}, _, _, _}:
      {==}
    case Dr.Ent{Some{Fl.Atom.imm{_}}, _, _, _}:
      {==}
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, _, so, _}:
      has.fill(so, u, h)
    case Dr.Ent{Some{Fl.Atom.loc{1n+_}}, _, _, _}:
      h

def fit.fill(es: List<&2, Dr.Ent>, +u: Fl.Val, +us: Fl.Val, +h: R.True(D.Ents.fit(es, Fl.Val.con{Fl.Val.nil{}, us}))) -> R.True(D.Ents.fit(es, Fl.Val.con{u, us})):
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      K.and.i(D.Ent.fits(e, Fl.Val.con{u, us}), D.Ents.fit(rest, Fl.Val.con{u, us}), ent.fill(e, u, us, K.and.l(D.Ent.fits(e, Fl.Val.con{Fl.Val.nil{}, us}), D.Ents.fit(rest, Fl.Val.con{Fl.Val.nil{}, us}), h)),
        fit.fill(rest, u, us, K.and.r(D.Ent.fits(e, Fl.Val.con{Fl.Val.nil{}, us}), D.Ents.fit(rest, Fl.Val.con{Fl.Val.nil{}, us}), h)))

# the parts of D.Tab.fits
def Fit(-hole: Bool, -es: Tr.Tree<Maybe<&2, Dr.Ent>>, -m: Nat, -n: Nat, -env: Fl.Val) -> Data:
  R.P4(R.True(Bool.or(Bool.not(hole), D.Ents.hole(D.Ix.list(es, m)))), R.True(D.Ents.are_right(es, m, n)), {n == Fl.Val.length(env) : Nat}, R.True(D.Ents.fit(D.Ix.list(es, m), env)))

def fit.parts(+hole: Bool, +es: Tr.Tree<Maybe<&2, Dr.Ent>>, +m: Nat, +n: Nat, +env: Fl.Val, +h: R.True(D.Tab.fits(hole, Dr.Tab{es, m, n}, env))) -> Fit(hole, es, m, n, env):
  +h1 = Bool.or(Bool.not(hole), D.Ents.hole(D.Ix.list(es, m)))
  +h2 = D.Ents.are_right(es, m, n)
  +h3 = Nat.is_eq(n, Fl.Val.length(env))
  +h4 = D.Ents.fit(D.Ix.list(es, m), env)
  +g = {K.and.r(h1, Bool.and(h2, Bool.and(h3, h4)), h) : R.True(Bool.and(D.Ents.are_right(es, m, n), Bool.and(Nat.is_eq(n, Fl.Val.length(env)), D.Ents.fit(D.Ix.list(es, m), env))))}
  +k = {K.and.r(h2, Bool.and(h3, h4), g) : R.True(Bool.and(Nat.is_eq(n, Fl.Val.length(env)), D.Ents.fit(D.Ix.list(es, m), env)))}
  (K.and.l(h1, Bool.and(h2, Bool.and(h3, h4)), h), (K.and.l(h2, Bool.and(h3, h4), g), (P.nat.eq(n, Fl.Val.length(env), K.and.l(h3, h4, k)), K.and.r(h3, h4, k))))

def fit.of(+hole: Bool, +es: Tr.Tree<Maybe<&2, Dr.Ent>>, +m: Nat, +n: Nat, +env: Fl.Val, h: Fit(hole, es, m, n, env)) -> R.True(D.Tab.fits(hole, Dr.Tab{es, m, n}, env)):
  (a, (b, (c, d))) = h
  K.and.i(Bool.or(Bool.not(hole), D.Ents.hole(D.Ix.list(es, m))), Bool.and(D.Ents.are_right(es, m, n), Bool.and(Nat.is_eq(n, Fl.Val.length(env)), D.Ents.fit(D.Ix.list(es, m), env))), a,
    K.and.i(D.Ents.are_right(es, m, n), Bool.and(Nat.is_eq(n, Fl.Val.length(env)), D.Ents.fit(D.Ix.list(es, m), env)), b,
      K.and.i(Nat.is_eq(n, Fl.Val.length(env)), D.Ents.fit(D.Ix.list(es, m), env), (%c : R.True(Nat.is_eq(n, _)); P.nat.same(n)), d)))

def fits.fill2(+es: Tr.Tree<Maybe<&2, Dr.Ent>>, +m: Nat, +n: Nat, +u: Fl.Val, +us: Fl.Val, h: Fit(True{}, es, m, n, Fl.Val.con{Fl.Val.nil{}, us})) -> R.True(D.Tab.fits(False{}, Dr.Tab{es, m, n}, Fl.Val.con{u, us})):
  (_, (b, (c, d))) = h
  fit.of(False{}, es, m, n, Fl.Val.con{u, us}, ({==}, (b, (c, fit.fill(D.Ix.list(es, m), u, us, d)))))

# a block of a table that does not know the first value can get any one
def fits.fill(t: Dr.Tab, +u: Fl.Val, +us: Fl.Val, h: R.True(D.Tab.fits(True{}, t, Fl.Val.con{Fl.Val.nil{}, us}))) -> R.True(D.Tab.fits(False{}, t, Fl.Val.con{u, us})):
  match t:
    case Dr.Tab{+es, +m, +n}:
      fits.fill2(es, m, n, u, us, fit.parts(True{}, es, m, n, Fl.Val.con{Fl.Val.nil{}, us}, h))

# the first name stands for the first value
def first.at(t: Dr.Tab, +kd: List<&2, Cd.Def>, +gs: D.Rho(), +env: Fl.Val, h: R.True(D.Tab.fits(True{}, t, env))) -> {D.Rho.at(D.Tab.eval(kd, t, gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}:
  match t:
    case Dr.Tab{+es, +m, +n}:
      hole.at(D.Ix.list(es, m), kd, gs, K.fst(R.True(D.Ents.hole(D.Ix.list(es, m))), R.P3(R.True(D.Ents.are_right(es, m, n)), {n == Fl.Val.length(env) : Nat}, R.True(D.Ents.fit(D.Ix.list(es, m), env))), fit.parts(True{}, es, m, n, env, h)))

# the other names stand for what they stood for
def known.less(t: Dr.Tab, +kd: List<&2, Cd.Def>, +v: Cd.Val, +ys: Cd.Val) -> L.Less(D.Tab.eval(kd, t, Con{None{}, D.Rho.of(ys)}), D.Tab.eval(kd, t, Con{Some{v}, D.Rho.of(ys)})):
  match t:
    case Dr.Tab{+es, +m, _}:
      P.eval.less(D.Ix.list(es, m), kd, Con{None{}, D.Rho.of(ys)}, Con{Some{v}, D.Rho.of(ys)}, L.less.refl(D.Rho.of(ys)))

# Words
# -----

# a list of captured values has at most as many words as their cell
def cost.size(ys: Cd.Val) -> W.Le(W.cost(ys), D.Held.size(ys)):
  match ys:
    case Cd.Val.con{+a, +b}:
      W.le.trans(W.cost(Cd.Val.con{a, b}), 1n+Nat.add(W.own(a), W.cost(b)), 1n+Nat.add(W.own(a), D.Held.size(b)), W.entry.le(a, W.own(a), W.cost(b)), W.le.add(W.own(a), W.own(a), W.cost(b), D.Held.size(b), W.le.refl(W.own(a)), cost.size(b)))
    case Cd.Val.nil{}:
      W.le.refl(W.cost(Cd.Val.nil{}))
    case Cd.Val.lab{+k}:
      W.le.refl(W.cost(Cd.Val.lab{k}))
    case Cd.Val.rfl{}:
      W.le.refl(W.cost(Cd.Val.rfl{}))
    case Cd.Val.opq{}:
      W.le.refl(W.cost(Cd.Val.opq{}))
    case Cd.Val.tup{+q, +a, +b}:
      W.le.refl(W.cost(Cd.Val.tup{q, a, b}))
    case Cd.Val.fun{+d, +f, +vs}:
      W.le.refl(W.cost(Cd.Val.fun{d, f, vs}))
    case Cd.Val.exp{+f, +vs}:
      W.le.refl(W.cost(Cd.Val.exp{f, vs}))
    case Cd.Val.pap{+k, +d, +vs}:
      W.le.refl(W.cost(Cd.Val.pap{k, d, vs}))

# Places
# ------

def when.step(-ok: Bool, -v: Unit -> Maybe<&2, Cd.Step>, -s: Cd.Step, h: R.True(ok), g: L.StepIs(v(Unit{}), s)) -> L.StepIs(D.Step.when(ok, v), s):
  %Equal.sym(Bool, ok, True{}, h) : L.StepIs(D.Step.when(_, v), s)
  g

# the place s where a block starts with the values env, which are ys in K
def pos.mk(+l: D.Fit, +w: Fl.Way, -b: Dr.Body, +t: Dr.Tab, -sl: Bool, -E: D.Env, +env: Fl.Val, +ys: Cd.Val, -kf: List<&2, Cd.Frame>, -s: Cd.Step, d: R.Is(D.Val.den(E, env), ys), c: R.True(D.Vals.fit(D.Fit.start(l, w), ys)), f: R.True(D.Tab.fits(False{}, t, env)),
  g: L.StepIs(D.Body.pos(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(ys)), kf), s)) -> L.StepIs(D.Tpl.pos.if(l, Dr.Tpl{w, b, t, sl}, E, env, kf), s):
  %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, env), Some{ys}, d) : L.StepIs(D.Tpl.pos.of(_, D.Fit.start(l, w), b, t, D.Env.defs(E), env, kf), s)
  when.step(Bool.and(D.Vals.fit(D.Fit.start(l, w), ys), D.Tab.fits(False{}, t, env)), u => D.Body.pos(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(ys)), kf), s, K.and.i(D.Vals.fit(D.Fit.start(l, w), ys), D.Tab.fits(False{}, t, env), c, f), g)

# what is known of its words
def fits.mk(-w: Fl.Way, -b: Dr.Body, -t: Dr.Tab, -sl: Bool, -E: D.Env, -env: Fl.Val, +ys: Cd.Val, -kf: List<&2, Cd.Frame>, -n: Nat, +d: R.Is(D.Val.den(E, env), ys), g: W.Le(D.Body.words(b, w, t, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(ys)), kf), n),
  k: W.Le(R.Gives(ys, kf), 1n+n)) -> T.Fits(Dr.Tpl{w, b, t, sl}, E, env, kf, n):
  ((%Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, env), Some{ys}, d) : W.Le(D.Tpl.words.of(_, w, b, t, D.Env.defs(E), kf), n); g), (ys, (d, k)))
