# Drive: where the blocks of a loop start
# =======================================
#
# A def that calls itself with numbers has a block that knows this (Dr.Loop.tpl), and one that
# does not (Dr.Loop.plain). Both start where K calls the def, with the arguments as values.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as K
import ../../../Shared/proofs/lin.bend as Li
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ../../../Shared/proofs/kit.bend as Wk
import ./den.bend as D
import ../../../Shared/proofs/tree_nat.bend as Ix
import ./tab_view.bend as Tv
import ./rel.bend as R
import ./code_kit.bend as Ki
import ./code_sym.bend as Sy
import ./val_num.bend as Vn
import ./call_few.bend as F
import ./call_take.bend as Ta
import ./call_words.bend as Wo
import ./call_goes.bend as Go

# Any table
# ---------

# the table t gives the names of the values us, which are vs in K, in their order
def Names(-t: Dr.Tab, -kd: List<&2, Cd.Def>, -us: Fl.Val, -vs: Cd.Val) -> Data:
  R.P2(R.True(D.Tab.fits(False{}, t, us)), {D.Tab.eval(kd, t, D.Rho.of(vs)) == D.Rho.of(vs) : D.Rho()})

# the block starts where K calls the def
def body.pos(+k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +t: Dr.Tab, -sl: Bool, +E: D.Env, +us: Fl.Val, +vs: Cd.Val, +gs: List<&2, Cd.Frame>, du: R.Is(D.Val.den(E, us), vs), +s: Ta.Same(ds, vs), w: R.True(Ks.Val.are_terms(vs)), h: Names(t, D.Env.defs(E), us, vs)) ->
  {D.Tpl.pos(Dr.Loop.body(k, ds, t, sl), E, us, gs) == Some{Cd.Step.call(Cd.Def.find(D.Env.defs(E), k), Ta.zip(ds, vs), gs)} : Maybe<&2, Cd.Step>}:
  (ft, ev) = h
  +kd = D.Env.defs(E)
  +l = Dr.Args.zip(ds, Dr.Sym.nams(F.len(ds), 0n))
  +z = {Some{Cd.Step.call(Cd.Def.find(kd, k), Ta.zip(ds, vs), gs)} : Maybe<&2, Cd.Step>}
  %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, us), Some{vs}, du) : {D.Tpl.pos.of(_, D.Fit.terms{}, Dr.Body.args{k, l}, t, kd, us, gs) == z : Maybe<&2, Cd.Step>}
  %Equal.sym(Bool, Bool.and(D.Vals.fit(D.Fit.terms{}, vs), D.Tab.fits(False{}, t, us)), True{}, K.and.i(D.Vals.fit(D.Fit.terms{}, vs), D.Tab.fits(False{}, t, us), w, ft)) :
    {D.Step.when(_, u => D.Body.pos(Dr.Body.args{k, l}, kd, D.Tab.eval(kd, t, D.Rho.of(vs)), gs)) == z : Maybe<&2, Cd.Step>}
  %Equal.sym(D.Rho(), D.Tab.eval(kd, t, D.Rho.of(vs)), D.Rho.of(vs), ev) : {D.Body.pos(Dr.Body.args{k, l}, kd, _, gs) == z : Maybe<&2, Cd.Step>}
  %Equal.sym(Maybe<&2, Cd.Val>, D.Sym.den(kd, D.Rho.of(vs), l), Some{Ta.zip(ds, vs)}, Go.list.den(ds, vs, s, kd, D.Rho.of(vs), 0n, Go.past.zero(D.Rho.of(vs)))) : {D.Step.map(_, xs => Cd.Step.call(Cd.Def.find(kd, k), xs, gs)) == z : Maybe<&2, Cd.Step>}
  {==}

# and it needs the words of the list of the arguments
def body.words(+k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +t: Dr.Tab, -sl: Bool, +E: D.Env, +us: Fl.Val, +vs: Cd.Val, +gs: List<&2, Cd.Frame>, du: R.Is(D.Val.den(E, us), vs), +s: Ta.Same(ds, vs), h: Names(t, D.Env.defs(E), us, vs)) ->
  {D.Tpl.words(Dr.Loop.body(k, ds, t, sl), E, us, gs) == R.Gives(Sy.one(Ta.zip(ds, vs)), gs) : Nat}:
  (_, ev) = h
  +kd = D.Env.defs(E)
  +l = Dr.Args.zip(ds, Dr.Sym.nams(F.len(ds), 0n))
  +z = R.Gives(Sy.one(Ta.zip(ds, vs)), gs)
  %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, us), Some{vs}, du) : {D.Tpl.words.of(_, Fl.Way.run{}, Dr.Body.args{k, l}, t, kd, gs) == z : Nat}
  %Equal.sym(D.Rho(), D.Tab.eval(kd, t, D.Rho.of(vs)), D.Rho.of(vs), ev) : {D.Body.words(Dr.Body.args{k, l}, Fl.Way.run{}, t, kd, _, gs) == z : Nat}
  %Equal.sym(Maybe<&2, Cd.Val>, D.Syms.den(kd, D.Rho.of(vs), [l]), Some{Sy.one(Ta.zip(ds, vs))}, Sy.syms.one(l, kd, D.Rho.of(vs), Ta.zip(ds, vs), Go.list.den(ds, vs, s, kd, D.Rho.of(vs), 0n, Go.past.zero(D.Rho.of(vs))))) :
    {Nat.add(D.Maybe.words(_, True{}), Sp.Frames.words(gs)) == z : Nat}
  {==}

# LEMMA: where K calls the def k with the arguments vs, a block of it starts with them. The
# call held the list of the arguments
def body.place(+k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +t: Dr.Tab, +sl: Bool, +x: R.Cx, +n: Nat, +us: Fl.Val, +vs: Cd.Val, +gs: List<&2, Cd.Frame>, +du: R.Is(D.Val.den(R.Cx.env(x), us), vs), +s: Ta.Same(ds, vs), w: R.True(Ks.Val.are_terms(vs)),
  +h: Names(t, R.Cx.defs(x), us, vs), k0: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, vs), gs) : Cd.Step}, +m: R.Held(x, n, 4n, R.Gives(Sy.one(Ta.zip(ds, vs)), gs))) -> R.Place(Dr.Loop.body(k, ds, t, sl), x, n, us, gs):
  +E = R.Cx.env(x)
  +c = {Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, vs), gs) : Cd.Step}
  +one = R.Gives(Sy.one(Ta.zip(ds, vs)), gs)
  (Equal.trans(Maybe<&2, Cd.Step>, D.Tpl.pos(Dr.Loop.body(k, ds, t, sl), E, us, gs), Some{c}, Some{R.Cx.at(x, n)}, body.pos(k, ds, t, sl, E, us, vs, gs, du, s, w, h), Equal.cong(Cd.Step, Maybe<&2, Cd.Step>, z => Some{z}, c, R.Cx.at(x, n), Equal.sym(Cd.Step, R.Cx.at(x, n), c, k0))),
    ((%Equal.sym(Nat, D.Tpl.words(Dr.Loop.body(k, ds, t, sl), E, us, gs), one, body.words(k, ds, t, sl, E, us, vs, gs, du, s, h)) : R.Held(x, n, 4n, _); m),
      (vs, (du, Wo.held.by(x, n, 4n, one, 5n, R.Gives(vs, gs), m,
        Li.lin([Wo.all(vs), Wo.one(Ta.zip(ds, vs)), Wo.all(Sy.one(Ta.zip(ds, vs))), Sp.Frames.words(gs)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.k{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.k{5n}}, {==},
          (Wo.all.zip(ds, vs, s), (Wo.all.first(Ta.zip(ds, vs), Cd.Val.nil{}), {==}))))))))

# The table that knows the kinds
# ------------------------------

# the values from the level i on are of the kinds ks
def Kinds.from(ks: Dr.Kinds(), -us: Fl.Val, i: Nat) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{k, rest}:
      +j = i
      R.P2(R.True(D.Sort.has(Dr.Kind.sort(k), Fl.Val.at(us, j))), Kinds.from(rest, us, 1n+j))

# the names of the first n values, whose sorts fit
def Firsts(t: Dr.Tab, -n: Nat, -kd: List<&2, Cd.Def>, -us: Fl.Val, -gs: D.Rho()) -> Data:
  match t:
    case Dr.Tab{es, m, l}:
      R.P5({m == n : Nat}, {l == n : Nat}, R.True(D.Ents.are_right(es, n, n)), R.True(D.Ents.fit(D.Ix.list(es, n), us)), {D.Ents.eval(kd, D.Ix.list(es, n), gs) == Go.cut(gs, n) : D.Rho()})

def kinds.next(+k: Maybe<&2, Nt.Num>, +es: Tr.Tree<Maybe<&2, Dr.Ent>>, +n: Nat, +kd: List<&2, Cd.Def>, +us: Fl.Val, +gs: D.Rho(), h: Firsts(Dr.Tab{es, n, n}, n, kd, us, gs), g: R.True(D.Sort.has(Dr.Kind.sort(k), Fl.Val.at(us, n))), l: R.True(Nat.is_lt(n, D.Rho.length(gs)))) ->
  Firsts(Dr.Tab.new(Dr.Tab{es, n, n}, Dr.Node.any{}, Dr.Kind.sort(k), None{}), 1n+n, kd, us, gs):
  (_, h1) = h
  (_, h2) = h1
  (r, h3) = h2
  (f, e) = h3
  +E = {Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, Dr.Kind.sort(k), None{}} : Dr.Ent}
  +t = Tn.Tree.nat.add(~Dr.Ent, es, n, E)
  +ls = D.Ix.list(es, n)
  %Equal.sym(List<&2, Dr.Ent>, D.Ix.list(t, 1n+n), Con{E, ls}, Tv.list.push(es, n, E)) :
    R.P5({1n+n == 1n+n : Nat}, {1n+n == 1n+n : Nat}, R.True(D.Ents.are_right(t, 1n+n, 1n+n)), R.True(D.Ents.fit(_, us)), {D.Ents.eval(kd, _, gs) == Go.cut(gs, 1n+n) : D.Rho()})
  ({==}, ({==}, ((%Equal.sym(Maybe<&2, Dr.Ent>, Tn.Tree.nat.get(~Dr.Ent, t, n), Some{E}, Ix.get.same(~Dr.Ent, es, n, E)) : R.True(D.Ent.right(_, t, n, 1n+n, j => D.Ents.are_right(t, n, j)));
    K.and.i(Nat.is_eq(1n+n, 1n+n), D.Ents.are_right(t, n, n), Vn.nat.same(1n+n), (%Equal.sym(Bool, D.Ents.are_right(t, n, n), D.Ents.are_right(es, n, n), Tv.right.agree(t, es, n, n, Tv.agree.set(es, n, E, n, Wk.le.refl(n)))) : R.True(_); r))),
    (K.and.i(D.Sort.has(Dr.Kind.sort(k), Fl.Val.at(us, n)), D.Ents.fit(ls, us), g, f),
      Equal.trans(D.Rho(), D.Rho.snoc(D.Ents.eval(kd, ls, gs), D.Rho.at(gs, n)), D.Rho.snoc(Go.cut(gs, n), D.Rho.at(gs, n)), Go.cut(gs, 1n+n), Equal.cong(D.Rho(), D.Rho(), z => D.Rho.snoc(z, D.Rho.at(gs, n)), D.Ents.eval(kd, ls, gs), Go.cut(gs, n), e), Go.cut.next(gs, n, l))))))

def kinds.ok(ks: Dr.Kinds(), +es: Tr.Tree<Maybe<&2, Dr.Ent>>, +n: Nat, +kd: List<&2, Cd.Def>, +us: Fl.Val, +gs: D.Rho(), h: Firsts(Dr.Tab{es, n, n}, n, kd, us, gs), g: Kinds.from(ks, us, n), +l: Ki.Le(Nat.add(List.length(&2, Maybe<&2, Nt.Num>, ks), n), D.Rho.length(gs))) ->
  Firsts(Dr.Tab.kinds(ks, Dr.Tab{es, n, n}), Nat.add(List.length(&2, Maybe<&2, Nt.Num>, ks), n), kd, us, gs):
  match ks:
    case Nil{}:
      h
    case Con{+k, +rest}:
      (g1, g2) = g
      +m = List.length(&2, Maybe<&2, Nt.Num>, rest)
      %K.add_succ(m, n) : Firsts(Dr.Tab.kinds(rest, Dr.Tab.new(Dr.Tab{es, n, n}, Dr.Node.any{}, Dr.Kind.sort(k), None{})), _, kd, us, gs)
      kinds.ok(rest, Tn.Tree.nat.add(~Dr.Ent, es, n, Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, Dr.Kind.sort(k), None{}}), 1n+n, kd, us, gs,
        kinds.next(k, es, n, kd, us, gs, h, g1, Ki.lt.of(n, D.Rho.length(gs), Ki.le.trans(1n+n, 1n+Nat.add(m, n), D.Rho.length(gs), Ki.le.after(m, n), l))), g2, (%Equal.sym(Nat, Nat.add(m, 1n+n), 1n+Nat.add(m, n), K.add_succ(m, n)) : Ki.Le(_, D.Rho.length(gs)); l))

def names.of(t: Dr.Tab, +n: Nat, +kd: List<&2, Cd.Def>, +us: Fl.Val, +vs: Cd.Val, +a: {D.Rho.length(D.Rho.of(vs)) == n : Nat}, +b: {Fl.Val.length(us) == n : Nat}, h: Firsts(t, n, kd, us, D.Rho.of(vs))) -> Names(t, kd, us, vs):
  match t:
    case Dr.Tab{+es, +m, +l}:
      (em, h1) = h
      (el, h2) = h1
      (r, h3) = h2
      (f, e) = h3
      %Equal.sym(Nat, m, n, em) : Names(Dr.Tab{es, _, l}, kd, us, vs)
      %Equal.sym(Nat, l, n, el) : Names(Dr.Tab{es, n, _}, kd, us, vs)
      (K.and.i(D.Ents.are_right(es, n, n), Bool.and(Nat.is_eq(n, Fl.Val.length(us)), D.Ents.fit(D.Ix.list(es, n), us)), r, K.and.i(Nat.is_eq(n, Fl.Val.length(us)), D.Ents.fit(D.Ix.list(es, n), us), (%Equal.sym(Nat, Fl.Val.length(us), n, b) : R.True(Nat.is_eq(n, _)); Vn.nat.same(n)), f)),
        Equal.trans(D.Rho(), D.Ents.eval(kd, D.Ix.list(es, n), D.Rho.of(vs)), Go.cut(D.Rho.of(vs), n), D.Rho.of(vs), e, (%a : {Go.cut(D.Rho.of(vs), _) == D.Rho.of(vs) : D.Rho()}; Go.cut.all(D.Rho.of(vs)))))

# LEMMA: the table of the block that knows the kinds ks, one for each value
def kinds.names(+ks: Dr.Kinds(), +ds: List<&2, Bool>, +E: D.Env, +us: Fl.Val, +vs: Cd.Val, +du: R.Is(D.Val.den(E, us), vs), +s: Ta.Same(ds, vs), g: Kinds.from(ks, us, 0n), +l: {List.length(&2, Maybe<&2, Nt.Num>, ks) == F.len(ds) : Nat}) ->
  Names(Dr.Tab.kinds(ks, Dr.Tab{Tr.Tree.none{}, 0n, 0n}), D.Env.defs(E), us, vs):
  names.of(Dr.Tab.kinds(ks, Dr.Tab{Tr.Tree.none{}, 0n, 0n}), F.len(ds), D.Env.defs(E), us, vs, Go.same.length(ds, vs, s), Go.flow.length(ds, us, E, vs, du, s),
    (%l : Firsts(Dr.Tab.kinds(ks, Dr.Tab{Tr.Tree.none{}, 0n, 0n}), _, D.Env.defs(E), us, D.Rho.of(vs)); (%K.add_zero(List.length(&2, Maybe<&2, Nt.Num>, ks)) : Firsts(Dr.Tab.kinds(ks, Dr.Tab{Tr.Tree.none{}, 0n, 0n}), _, D.Env.defs(E), us, D.Rho.of(vs));
      kinds.ok(ks, Tr.Tree.none{}, 0n, D.Env.defs(E), us, D.Rho.of(vs), ({==}, ({==}, ({==}, ({==}, Go.cut.zero(D.Rho.of(vs)))))), g,
        (%Equal.sym(Nat, Nat.add(List.length(&2, Maybe<&2, Nt.Num>, ks), 0n), List.length(&2, Maybe<&2, Nt.Num>, ks), K.add_zero(List.length(&2, Maybe<&2, Nt.Num>, ks))) : Ki.Le(_, D.Rho.length(D.Rho.of(vs)));
          %Equal.sym(Nat, List.length(&2, Maybe<&2, Nt.Num>, ks), F.len(ds), l) : Ki.Le(_, D.Rho.length(D.Rho.of(vs))); %Go.same.length(ds, vs, s) : Ki.Le(_, D.Rho.length(D.Rho.of(vs))); Ki.le.refl(D.Rho.length(D.Rho.of(vs))))))))

# LEMMA: that of the plain version
def plain.names(+ds: List<&2, Bool>, +E: D.Env, +us: Fl.Val, +vs: Cd.Val, +du: R.Is(D.Val.den(E, us), vs), +s: Ta.Same(ds, vs)) -> Names(Dr.Tab.args(F.len(ds)), D.Env.defs(E), us, vs):
  %Equal.sym(Dr.Tab, Dr.Tab.args(F.len(ds)), Go.table(ds), Go.args.tab(F.len(ds))) : Names(_, D.Env.defs(E), us, vs)
  (Go.seq.fits(F.len(ds), us, Go.flow.length(ds, us, E, vs, du, s)), Go.table.eval(ds, vs, s, D.Env.defs(E)))
