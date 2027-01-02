# Drive: a block starts, and the value that it gets becomes known
# ===============================================================
#
# The meaning of a template (D.Fun.den, D.Frame.den) does not know the first value of its
# block. Here the block gets it: the names stand for the same, and the first one for it.

import Base
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_less.bend as L
import ./tab_names.bend as N
import ./tab_nat.bend as W
import ./tab_tpl.bend as P
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/lin.bend as L1
import ../../Select/proofs/terms.bend as Te

# The first name
# --------------

def at.eval(kd: List<&2, Cd.Def>, e: Dr.Ent, gs: D.Rho()) -> Maybe<&2, Cd.Val>:
  D.Rho.at(D.Ents.eval(kd, [e], gs), 0n)

def hole.one(e: Dr.Ent, -kd: List<&2, Cd.Def>, +gs: D.Rho(), h: K1.Yes(D.Ents.hole([e]))) -> {at.eval(kd, e, gs) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}:
  match e:
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.any{}, Dr.Sort.any{}, _}:
      {==}
    case Dr.Ent{None{}, _, _, _}:
      K1.ff({at.eval(kd, e, gs) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.imm{_}}, _, _, _}:
      K1.ff({at.eval(kd, e, gs) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{1n+_}}, _, _, _}:
      K1.ff({at.eval(kd, e, gs) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.tup{_, _, _}, _, _}:
      K1.ff({at.eval(kd, e, gs) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.row{_}, _, _}:
      K1.ff({at.eval(kd, e, gs) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.ctor{_, _}, _, _}:
      K1.ff({at.eval(kd, e, gs) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.norm{_}, _, _}:
      K1.ff({at.eval(kd, e, gs) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.view{_, _}, _, _}:
      K1.ff({at.eval(kd, e, gs) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.two{_, _, _}, _, _}:
      K1.ff({at.eval(kd, e, gs) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.fun{_, _, _}, _, _}:
      K1.ff({at.eval(kd, e, gs) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.pap{_, _, _}, _, _}:
      K1.ff({at.eval(kd, e, gs) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.exp{_, _}, _, _}:
      K1.ff({at.eval(kd, e, gs) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.part{_, _, _}, _, _}:
      K1.ff({at.eval(kd, e, gs) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.rest{_, _}, _, _}:
      K1.ff({at.eval(kd, e, gs) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.tail{_, _, _}, _, _}:
      K1.ff({at.eval(kd, e, gs) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.open{_}, _, _}:
      K1.ff({at.eval(kd, e, gs) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.prim{_, _, _}, _, _}:
      K1.ff({at.eval(kd, e, gs) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.pick{_, _, _, _, _}, _, _}:
      K1.ff({at.eval(kd, e, gs) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.any{}, Dr.Sort.free{}, _}:
      K1.ff({at.eval(kd, e, gs) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.any{}, Dr.Sort.data{}, _}:
      K1.ff({at.eval(kd, e, gs) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.any{}, Dr.Sort.num{_}, _}:
      K1.ff({at.eval(kd, e, gs) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)

# it stands for the first value of the block
def hole.at(es: List<&2, Dr.Ent>, +kd: List<&2, Cd.Def>, +gs: D.Rho(), h: K1.Yes(D.Ents.hole(es))) -> {D.Rho.at(D.Ents.eval(kd, es, gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}:
  match es:
    case Nil{}:
      K1.ff({None{} == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}, h)
    case Con{e, Nil{}}:
      hole.one(e, kd, gs, h)
    case Con{+e, Con{+e2, +rest}}:
      +t1 = D.Ents.eval(kd, Con{e2, rest}, gs)
      %hole.at(Con{e2, rest}, kd, gs, {\{Dr.Ent: \{None: _ => _ => _ => h2 => h2; \{Some: \{Fl.Atom.imm: _ => _ => _ => _ => h2 => h2; \{Fl.Atom.loc: \{Succ: _ => _ => _ => _ => h2 => h2; \{Zero: \{Dr.Node.tup: _ => _ => _ => _ => _ => h2 => h2; \{Dr.Node.row: _ => _ => _ => h2 => h2; \{Dr.Node.ctor: _ => _ => _ => _ => h2 => h2; \{Dr.Node.norm: _ => _ => _ => h2 => h2; \{Dr.Node.view: _ => _ => _ => _ => h2 => h2; \{Dr.Node.two: _ => _ => _ => _ => _ => h2 => h2; \{Dr.Node.fun: _ => _ => _ => _ => _ => h2 => h2; \{Dr.Node.pap: _ => _ => _ => _ => _ => h2 => h2; \{Dr.Node.exp: _ => _ => _ => _ => h2 => h2; \{Dr.Node.part: _ => _ => _ => _ => _ => h2 => h2; \{Dr.Node.rest: _ => _ => _ => _ => h2 => h2; \{Dr.Node.tail: _ => _ => _ => _ => _ => h2 => h2; \{Dr.Node.open: _ => _ => _ => h2 => h2; \{Dr.Node.prim: _ => _ => _ => _ => _ => h2 => h2; \{Dr.Node.pick: _ => _ => _ => _ => _ => _ => _ => h2 => h2; \{Dr.Node.any: \{Dr.Sort.free: _ => h2 => h2; \{Dr.Sort.data: _ => h2 => h2; \{Dr.Sort.num: _ => _ => h2 => h2; \{Dr.Sort.any: _ => h2 => h2; \{}}}}}; \{}}}}}}}}}}}}}}}}}; \{}}}; \{}}}; \{}}}; \{}} : @e3: Dr.Ent -> @h2: K1.Yes(D.Ents.hole(Con{e3, Con{e2, rest}})) -> K1.Yes(D.Ents.hole(Con{e2, rest}))}(e, h)) : {D.Rho.at(D.Ents.eval(kd, es, gs), 0n) == _ : Maybe<&2, Cd.Val>}
      N.rho.old(t1, D.Ent.eval(kd, e, gs, t1), 0n,
          (%Equal.sym(Nat, D.Rho.length(t1), 1n+List.length(&2, Dr.Ent, rest), P.eval.length(Con{e2, rest}, kd, gs)) : K1.Yes(Nat.is_lt(0n, _)); {==}))

def ent.fill(e: Dr.Ent, -u: Fl.Val, -us: Fl.Val, h: K1.Yes(D.Ent.fits(e, Fl.Val.con{Fl.Val.nil{}, us}))) -> K1.Yes(D.Ent.fits(e, Fl.Val.con{u, us})):
  match e:
    case Dr.Ent{None{}, _, _, _}:
      {==}
    case Dr.Ent{Some{Fl.Atom.imm{_}}, _, _, _}:
      {==}
    case Dr.Ent{Some{Fl.Atom.loc{0n}}, _, so, _}:
      match so:
        case Dr.Sort.any{}:
          {==}
        case Dr.Sort.free{}:
          {==}
        case Dr.Sort.data{}:
          K1.ff(K1.Yes(D.Sort.has(so, Some{u})), h)
        case Dr.Sort.num{_}:
          K1.ff(K1.Yes(D.Sort.has(so, Some{u})), h)
    case Dr.Ent{Some{Fl.Atom.loc{1n+_}}, _, _, _}:
      h

def fit.fill(es: List<&2, Dr.Ent>, +u: Fl.Val, +us: Fl.Val, +h: K1.Yes(D.Ents.fit(es, Fl.Val.con{Fl.Val.nil{}, us}))) -> K1.Yes(D.Ents.fit(es, Fl.Val.con{u, us})):
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      +t1: Fl.Val = Fl.Val.con{Fl.Val.nil{}, us}
      K1.and.i(D.Ent.fits(e, Fl.Val.con{u, us}), D.Ents.fit(rest, Fl.Val.con{u, us}), ent.fill(e, u, us, K1.and.l(D.Ent.fits(e, t1), D.Ents.fit(rest, t1), h)), fit.fill(rest, u, us, K1.and.r(D.Ent.fits(e, t1), D.Ents.fit(rest, t1), h)))

# the parts of D.Tab.fits
def Fit(-hole: Bool, -es: Dr.Ix, -m: Nat, -n: Nat, -env: Fl.Val) -> Data:
  K1.P4(K1.Yes(Bool.or(Bool.not(hole), D.Ents.hole(D.Ix.list(es, m)))), D.Yes.are_right(es, m, n), {n == Fl.Val.length(env) : Nat}, K1.Yes(D.Ents.fit(D.Ix.list(es, m), env)))

def fit.parts(+hole: Bool, +es: Dr.Ix, +m: Nat, +n: Nat, +env: Fl.Val, +h: K1.Yes(D.Tab.fits(hole, Dr.Tab{es, m, n}, env))) -> Fit(hole, es, m, n, env):
  -t1 = Bool.and(Te.is_eq.of2(n, env), D.Ents.fit(D.Ix.list(es, m), env))
  +h1 = Bool.or(Bool.not(hole), D.Ents.hole(D.Ix.list(es, m)))
  +h2 = D.Ents.are_right(es, m, n)
  +h3 = Te.is_eq.of2(n, env)
  +h4 = D.Ents.fit(D.Ix.list(es, m), env)
  -t2 = Bool.and(h3, h4)
  +g = {K1.and.r(h1, Bool.and(h2, t2), h) : K1.Yes(Bool.and(D.Ents.are_right(es, m, n), t1))}
  +k = {K1.and.r(h2, t2, g) : K1.Yes(t1)}
  (K1.and.l(h1, Bool.and(h2, t2), h), (K1.and.l(h2, t2, g), (K1.eq.nat(n, Fl.Val.length(env), K1.and.l(h3, h4, k)), K1.and.r(h3, h4, k))))

def fit.of(+hole: Bool, +es: Dr.Ix, +m: Nat, +n: Nat, +env: Fl.Val, h: Fit(hole, es, m, n, env)) -> K1.Yes(D.Tab.fits(hole, Dr.Tab{es, m, n}, env)):
  (a, (b, (c, d))) = h
  -t1 = Bool.and(Te.is_eq.of2(n, env), D.Ents.fit(D.Ix.list(es, m), env))
  K1.and.i(Bool.or(Bool.not(hole), D.Ents.hole(D.Ix.list(es, m))), Bool.and(D.Ents.are_right(es, m, n), t1), a, K1.and.i(D.Ents.are_right(es, m, n), t1, b, K1.and.i(Te.is_eq.of2(n, env), D.Ents.fit(D.Ix.list(es, m), env), (%c : K1.Yes(Nat.is_eq(n, _)); K1.eq.refl(n)), d)))

# a block of a table that does not know the first value can get any one
def fits.fill(t: Dr.Tab, +u: Fl.Val, +us: Fl.Val, h: K1.Yes(D.fits.con(t, us))) -> K1.Yes(D.Tab.fits(False{}, t, Fl.Val.con{u, us})):
  match t:
    case Dr.Tab{+es, +m, +n}:
      {\{Tuple: _ => \{Tuple: b => \{Tuple: c => d => fit.of(False{}, es, m, n, Fl.Val.con{u, us}, ({==}, (b, (c, fit.fill(D.Ix.list(es, m), u, us, d))))); \{}}; \{}}; \{}} : @h2: Fit(True{}, es, m, n, Fl.Val.con{Fl.Val.nil{}, us}) -> K1.Yes(D.Tab.fits(False{}, Dr.Tab{es, m, n}, Fl.Val.con{u, us}))}(fit.parts(True{}, es, m, n, Fl.Val.con{Fl.Val.nil{}, us}, h))

# the first name stands for the first value
def first.at(t: Dr.Tab, +kd: List<&2, Cd.Def>, +gs: D.Rho(), +env: Fl.Val, h: K1.Yes(D.Tab.fits(True{}, t, env))) -> {D.Rho.at(D.Tab.eval(kd, t, gs), 0n) == D.Rho.at(gs, 0n) : Maybe<&2, Cd.Val>}:
  match t:
    case Dr.Tab{+es, +m, +n}:
      hole.at(D.Ix.list(es, m), kd, gs, K1.p2.fst(K1.Yes(D.Ents.hole(D.Ix.list(es, m))), K1.P3(D.Yes.are_right(es, m, n), {n == Fl.Val.length(env) : Nat}, K1.Yes(D.Ents.fit(D.Ix.list(es, m), env))), fit.parts(True{}, es, m, n, env, h)))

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
      K1.le.trans(W.cost(ys), 1n+Nat.add(W.own(a), W.cost(b)), 1n+Nat.add(W.own(a), D.Held.size(b)), W.entry.le(a, W.own(a), W.cost(b)), L1.le.sum(W.own(a), W.own(a), W.cost(b), D.Held.size(b), K1.le.refl(W.own(a)), cost.size(b)))
    case Cd.Val.nil{}:
      K1.le.refl(W.cost(ys))
    case Cd.Val.lab{+k}:
      K1.le.refl(W.cost(ys))
    case Cd.Val.rfl{}:
      K1.le.refl(W.cost(ys))
    case Cd.Val.opq{}:
      K1.le.refl(W.cost(ys))
    case Cd.Val.tup{+q, +a, +b}:
      K1.le.refl(W.cost(ys))
    case Cd.Val.fun{+d, +f, +vs}:
      K1.le.refl(W.cost(ys))
    case Cd.Val.exp{+f, +vs}:
      K1.le.refl(W.cost(ys))
    case Cd.Val.pap{+k, +d, +vs}:
      K1.le.refl(W.cost(ys))

# the place s where a block starts with the values env, which are ys in K
def pos.mk(+l: D.Fit, +w: Fl.Way, -b: Dr.Body, +t: Dr.Tab, -sl: Bool, -E: D.Env, +env: Fl.Val, +ys: Cd.Val, -kf: List<&2, Cd.Frame>, -s: Cd.Step, d: R.Is(D.Val.den(E, env), ys), c: K1.Yes(D.Vals.fit(D.Fit.start(l, w), ys)), f: K1.Yes(D.Tab.fits(False{}, t, env)),
  g: L.StepIs(D.Body.pos(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(ys)), kf), s)) -> L.StepIs(D.Tpl.pos.if(l, Dr.Tpl{w, b, t, sl}, E, env, kf), s):
  %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, env), Some{ys}, d) : L.StepIs(D.Tpl.pos.of(_, D.Fit.start(l, w), b, t, D.Env.defs(E), env, kf), s)
  %Equal.sym(Bool, Bool.and(D.Vals.fit(D.Fit.start(l, w), ys), D.Tab.fits(False{}, t, env)), True{}, K1.and.i(D.Vals.fit(D.Fit.start(l, w), ys), D.Tab.fits(False{}, t, env), c, f)) : L.StepIs(D.Step.when(_, u => D.Body.pos(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(ys)), kf)), s)
  g

# what is known of its words
def fits.mk(-w: Fl.Way, -b: Dr.Body, -t: Dr.Tab, -sl: Bool, -E: D.Env, -env: Fl.Val, +ys: Cd.Val, -kf: List<&2, Cd.Frame>, -n: Nat, +d: R.Is(D.Val.den(E, env), ys), g: W.Le(D.Body.words(b, w, t, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t, D.Rho.of(ys)), kf), n),
  k: W.Le(R.Gives(ys, kf), 1n+n)) -> T.Fits(Dr.Tpl{w, b, t, sl}, E, env, kf, n):
  ((%Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, env), Some{ys}, d) : W.Le(D.Tpl.words.of(_, w, b, t, D.Env.defs(E), kf), n); g), (ys, (d, k)))
