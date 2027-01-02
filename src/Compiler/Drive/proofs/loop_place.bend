# Drive: where the blocks of a loop start
# =======================================
#
# A def that calls itself with numbers has a block that knows this (Dr.Loop.tpl), and one that
# does not (Dr.Loop.plain). Both start where K calls the def, with the arguments as values.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../../Shared/proofs/lin.bend as L
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ../../../Shared/proofs/kit.bend as Wk
import ./den.bend as D
import ./tab_ix.bend as Ix
import ./tab_view.bend as Tv
import ./rel.bend as R
import ./code_kit.bend as Ki
import ./code_sym.bend as Sy
import ./call_few.bend as F
import ./call_take.bend as Ta
import ./call_words.bend as Wo
import ./call_goes.bend as Go
import ./terms.bend as Te

# Any table
# ---------

# the table t gives the names of the values us, which are vs in K, in their order
def Names(-t: Dr.Tab, -kd: List<&2, Cd.Def>, -us: Fl.Val, -vs: Cd.Val) -> Data:
  Wk.P2(Wk.Yes(D.Tab.fits(False{}, t, us)), {D.Tab.eval(kd, t, D.Rho.of(vs)) == D.Rho.of(vs) : D.Rho()})

# LEMMA: where K calls the def k with the arguments vs, a block of it starts with them. The
# call held the list of the arguments
def body.place(+k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +t: Dr.Tab, +sl: Bool, +x: R.Cx, +n: Nat, +us: Fl.Val, +vs: Cd.Val, +gs: List<&2, Cd.Frame>, +du: R.is.den(x, us, vs), +s: Ta.Same(ds, vs), w: Wk.Yes(Ks.Val.are_terms(vs)),
  +h: Names(t, R.Cx.defs(x), us, vs), k0: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, vs), gs) : Cd.Step}, +m: R.Held(x, n, 4n, R.Gives(Sy.one(Ta.zip(ds, vs)), gs))) -> R.Place(Dr.Loop.body(k, ds, t, sl), x, n, us, gs):
  +t3 = Dr.Args.zip(ds, Dr.Sym.nams(F.len(ds), 0n))
  -t2 = Dr.Loop.body(k, ds, t, sl)
  +t1 = Ta.zip(ds, vs)
  +E = R.Cx.env(x)
  +c = {Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), t1, gs) : Cd.Step}
  +one = R.Gives(Sy.one(t1), gs)
  (Equal.trans(Maybe<&2, Cd.Step>, D.Tpl.pos(t2, E, us, gs), Some{c}, Some{R.Cx.at(x, n)}, {\{Tuple: ft => ev => (+kd = D.Env.defs(E); +l = t3; +z2 = {Some{Cd.Step.call(Cd.Def.find(kd, k), t1, gs)} : Maybe<&2, Cd.Step>}; %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, us), Some{vs}, du) : {D.Tpl.pos.of(_, D.Fit.terms{}, Dr.Body.args{k, l}, t, kd, us, gs) == z2 : Maybe<&2, Cd.Step>}; %Equal.sym(Bool, Bool.and(D.Vals.fit(D.Fit.terms{}, vs), D.Tab.fits(False{}, t, us)), True{}, Wk.and.i(D.Vals.fit(D.Fit.terms{}, vs), D.Tab.fits(False{}, t, us), w, ft)) : {D.Step.when(_, u => D.Body.pos(Dr.Body.args{k, l}, kd, D.Tab.eval(kd, t, D.Rho.of(vs)), gs)) == z2 : Maybe<&2, Cd.Step>}; %Equal.sym(D.Rho(), D.Tab.eval(kd, t, D.Rho.of(vs)), D.Rho.of(vs), ev) : {D.Body.pos(Dr.Body.args{k, l}, kd, _, gs) == z2 : Maybe<&2, Cd.Step>}; %Equal.sym(Maybe<&2, Cd.Val>, D.Sym.den(kd, D.Rho.of(vs), l), Some{t1}, Go.list.den(ds, vs, s, kd, D.Rho.of(vs), 0n, Go.past.zero(D.Rho.of(vs)))) : {D.Step.map(_, xs => Cd.Step.call(Cd.Def.find(kd, k), xs, gs)) == z2 : Maybe<&2, Cd.Step>}; {==}); \{}} : @h2: Names(t, D.Env.defs(E), us, vs) -> {D.Tpl.pos(t2, E, us, gs) == Some{Cd.Step.call(Cd.Def.find(D.Env.defs(E), k), t1, gs)} : Maybe<&2, Cd.Step>}}(h), (%Equal.sym(Cd.Step, R.Cx.at(x, n), c, k0) : {Some{c} == Some{_} : Maybe<&2, Cd.Step>}; {==})),
    ((%Equal.sym(Nat, D.Tpl.words(t2, E, us, gs), one, {\{Tuple: _ => ev2 => (+kd2 = D.Env.defs(E); +l2 = t3; +z3 = R.Gives(Sy.one(t1), gs); %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, us), Some{vs}, du) : {D.Tpl.words.of(_, Fl.Way.run{}, Dr.Body.args{k, l2}, t, kd2, gs) == z3 : Nat}; %Equal.sym(D.Rho(), D.Tab.eval(kd2, t, D.Rho.of(vs)), D.Rho.of(vs), ev2) : {D.Body.words(Dr.Body.args{k, l2}, Fl.Way.run{}, t, kd2, _, gs) == z3 : Nat}; %Equal.sym(Maybe<&2, Cd.Val>, D.Syms.den(kd2, D.Rho.of(vs), [l2]), Some{Sy.one(t1)}, Sy.syms.one(l2, kd2, D.Rho.of(vs), t1, Go.list.den(ds, vs, s, kd2, D.Rho.of(vs), 0n, Go.past.zero(D.Rho.of(vs))))) : {Nat.add(D.Maybe.words(_, True{}), Sp.Frames.words(gs)) == z3 : Nat}; {==}); \{}} : @h3: Names(t, D.Env.defs(E), us, vs) -> {D.Tpl.words(t2, E, us, gs) == R.Gives(Sy.one(t1), gs) : Nat}}(h)) : R.Held(x, n, 4n, _); m),
      (vs, (du, Wo.held.by(x, n, 4n, one, 5n, R.Gives(vs, gs), m,
        L.le([Wo.all(vs), Wo.one(t1), Wo.all(Sy.one(t1)), Sp.Frames.words(gs)], [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{1n}, L.V{2n}}], L.P{L.P{L.V{0n}, L.V{3n}}, L.C{4n}}, L.P{L.P{L.V{2n}, L.V{3n}}, L.C{5n}}, (Wo.all.zip(ds, vs, s), (Wo.all.first(t1, Cd.Val.nil{}), {==}))))))))

# The table that knows the kinds
# ------------------------------

# the values from the level i on are of the kinds ks
def Kinds.from(ks: Dr.Kinds(), -us: Fl.Val, i: Nat) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{k, rest}:
      +j = i
      Wk.P2(Wk.Yes(D.Sort.has(Dr.Kind.sort(k), Fl.Val.at(us, j))), Kinds.from(rest, us, 1n+j))

# the names of the first n values, whose sorts fit
def Firsts(t: Dr.Tab, -n: Nat, -kd: List<&2, Cd.Def>, -us: Fl.Val, -gs: D.Rho()) -> Data:
  match t:
    case Dr.Tab{es, m, l}:
      R.P5({m == n : Nat}, {l == n : Nat}, Wk.Yes(D.Ents.are_right(es, n, n)), Wk.Yes(D.Ents.fit(D.Ix.list(es, n), us)), {D.Ents.eval(kd, D.Ix.list(es, n), gs) == Go.cut(gs, n) : D.Rho()})

def kinds.ok(ks: Dr.Kinds(), +es: Dr.Ix, +n: Nat, +kd: List<&2, Cd.Def>, +us: Fl.Val, +gs: D.Rho(), h: Firsts(Dr.Tab{es, n, n}, n, kd, us, gs), g: Kinds.from(ks, us, n), +l: Ki.Le(Nat.add(Te.length.of2(ks), n), D.Rho.length(gs))) ->
  Firsts(Dr.Tab.kinds(ks, Dr.Tab{es, n, n}), Nat.add(Te.length.of2(ks), n), kd, us, gs):
  match ks:
    case Nil{}:
      h
    case Con{+k, +rest}:
      (g1, g2) = g
      +t2: Dr.Ent = Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, Dr.Kind.sort(k), None{}}
      -t1 = Dr.Tab.new(Dr.Tab{es, n, n}, Dr.Node.any{}, Dr.Kind.sort(k), None{})
      +m = Te.length.of2(rest)
      %Wk.add.succ(m, n) : Firsts(Dr.Tab.kinds(rest, t1), _, kd, us, gs)
      kinds.ok(rest, Dr.Ix.set(es, n, t2), 1n+n, kd, us, gs,
        {\{Tuple: _ => \{Tuple: _ => \{Tuple: r => \{Tuple: f => e => (+E = {t2 : Dr.Ent}; +t = Dr.Ix.set(es, n, E); +ls = D.Ix.list(es, n); %Equal.sym(List<&2, Dr.Ent>, D.Ix.list(t, 1n+n), Con{E, ls}, Tv.list.push(es, n, E)) : R.P5({1n+n == 1n+n : Nat}, {1n+n == 1n+n : Nat}, Wk.Yes(D.Ents.are_right(t, 1n+n, 1n+n)), Wk.Yes(D.Ents.fit(_, us)), {D.Ents.eval(kd, _, gs) == Go.cut(gs, 1n+n) : D.Rho()}); ({==}, ({==}, ((%Equal.sym(Maybe<&2, Dr.Ent>, Dr.Ix.get(t, n), Some{E}, Ix.set.at(es, n, E)) : Wk.Yes(D.Ent.right(_, t, n, 1n+n, j => D.Ents.are_right(t, n, j))); Wk.and.i(Nat.is_eq(1n+n, 1n+n), D.Ents.are_right(t, n, n), Wk.eq.refl(1n+n), (%Equal.sym(Bool, D.Ents.are_right(t, n, n), D.Ents.are_right(es, n, n), Tv.right.agree(t, es, n, n, Tv.agree.set(es, n, E, n, Wk.le.refl(n)))) : Wk.Yes(_); r))), (Wk.and.i(D.Sort.has(Dr.Kind.sort(k), Fl.Val.at(us, n)), D.Ents.fit(ls, us), g1, f), (%Go.cut.next(gs, n, Wk.le.lt(n, D.Rho.length(gs), Wk.le.trans(1n+n, 1n+Nat.add(m, n), D.Rho.length(gs), L.le.up(m, n), l))) : {D.Rho.snoc(D.Ents.eval(kd, ls, gs), D.Rho.at(gs, n)) == _ : D.Rho()}; Equal.cong(D.Rho(), D.Rho(), z => D.Rho.snoc(z, D.Rho.at(gs, n)), D.Ents.eval(kd, ls, gs), Go.cut(gs, n), e))))))); \{}}; \{}}; \{}}; \{}} : @h4: Firsts(Dr.Tab{es, n, n}, n, kd, us, gs) -> Firsts(t1, 1n+n, kd, us, gs)}(h), g2, (%Equal.sym(Nat, Nat.add(m, 1n+n), 1n+Nat.add(m, n), Wk.add.succ(m, n)) : Ki.Le(_, D.Rho.length(gs)); l))

# LEMMA: the table of the block that knows the kinds ks, one for each value
def kinds.names(+ks: Dr.Kinds(), +ds: List<&2, Bool>, +E: D.Env, +us: Fl.Val, +vs: Cd.Val, +du: R.Is(D.Val.den(E, us), vs), +s: Ta.Same(ds, vs), g: Kinds.from(ks, us, 0n), +l: {Te.length.of2(ks) == F.len(ds) : Nat}) ->
  Names(Te.kinds.Tab(ks), D.Env.defs(E), us, vs):
  {\{Dr.Tab: +es => m => +l2 => (-t1 = D.Ix.list(es, F.len(ds)); \{Tuple: em => \{Tuple: el => \{Tuple: r => \{Tuple: f => e => (%Equal.sym(Nat, m, F.len(ds), em) : Names(Dr.Tab{es, _, l2}, D.Env.defs(E), us, vs); %Equal.sym(Nat, l2, F.len(ds), el) : Names(Dr.Tab{es, F.len(ds), _}, D.Env.defs(E), us, vs); (Wk.and.i(D.Ents.are_right(es, F.len(ds), F.len(ds)), Bool.and(Nat.is_eq(F.len(ds), Fl.Val.length(us)), D.Ents.fit(t1, us)), r, Wk.and.i(Nat.is_eq(F.len(ds), Fl.Val.length(us)), D.Ents.fit(t1, us), (%Equal.sym(Nat, Fl.Val.length(us), F.len(ds), Go.flow.length(ds, us, E, vs, du, s)) : Wk.Yes(Nat.is_eq(F.len(ds), _)); Wk.eq.refl(F.len(ds))), f)), Equal.trans(D.Rho(), D.Ents.eval(D.Env.defs(E), t1, D.Rho.of(vs)), Go.cut(D.Rho.of(vs), F.len(ds)), D.Rho.of(vs), e, (%Go.same.length(ds, vs, s) : {Go.cut(D.Rho.of(vs), _) == D.Rho.of(vs) : D.Rho()}; Go.cut.all(D.Rho.of(vs)))))); \{}}; \{}}; \{}}; \{}}); \{}} : @t2: Dr.Tab -> @h4: Firsts(t2, F.len(ds), D.Env.defs(E), us, D.Rho.of(vs)) -> Names(t2, D.Env.defs(E), us, vs)}(Te.kinds.Tab(ks), (%l : Firsts(Te.kinds.Tab(ks), _, D.Env.defs(E), us, D.Rho.of(vs)); (%Wk.add.zero(Te.length.of2(ks)) : Firsts(Te.kinds.Tab(ks), _, D.Env.defs(E), us, D.Rho.of(vs)); kinds.ok(ks, Dr.Ix.tip{}, 0n, D.Env.defs(E), us, D.Rho.of(vs), ({==}, ({==}, ({==}, ({==}, Go.cut.zero(D.Rho.of(vs)))))), g, (%Equal.sym(Nat, Nat.add(Te.length.of2(ks), 0n), Te.length.of2(ks), Wk.add.zero(Te.length.of2(ks))) : Ki.Le(_, D.Rho.length(D.Rho.of(vs))); %Equal.sym(Nat, Te.length.of2(ks), F.len(ds), l) : Ki.Le(_, D.Rho.length(D.Rho.of(vs))); %Go.same.length(ds, vs, s) : Ki.Le(_, D.Rho.length(D.Rho.of(vs))); Wk.le.refl(D.Rho.length(D.Rho.of(vs))))))))
