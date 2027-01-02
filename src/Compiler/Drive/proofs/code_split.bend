# Drive, codes: the instructions split and unpair
# ===============================================

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./val_spec.bend as V
import ./tab_kit.bend as Tk
import ./name_pair.bend as Np
import ./test_ent.bend as En
import ./code_kit.bend as Ki
import ./code_run.bend as Ru
import ./code_sym.bend as Sy
import ./code_st.bend as St
import ./code_step.bend as Se
import ./code_name.bend as Na
import ./code_act.bend as Ac
import ./code_look.bend as Lo
import ./code_two.bend as Tw
import ./code_pair.bend as Pa
import ./code_mat.bend as Ma
# the laws of other packages that the proofs use are filled in these files
import ./name_parts.bend as Nr

# split
# -----

# asks: the code looks for a constructor

def code.split(+x: R.Cx, +cx: Dr.Ctx, +d: Bool, +a: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Se.at(Cd.Code.split{d, a, c2}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n), +hm: A.Sane(x, 1n+n), +hk: A.Sane(x, 2n+n)) -> A.Code.right(Cd.Code.split{d, a, c2}, e, fs, t, o, cx, x, env):
  Se.one.use(Cd.Code.split{d, a, c2}, a, xs => gs => v => Cd.Step.split(d, v, c2, xs, gs), e, fs, t, o, x, env, r, n, A.Code.right(Cd.Code.split{d, a, c2}, e, fs, t, o, cx, x, env), h, Se.fine.next(x, n, hn), xs => gs => {==},
    +xs => +gs => +v => +p => +b => k0 => d0 => s => +k => {\{Dr.Parts.ok: +sl => +sy => +sz => +t2 => \{Tuple: +p2 => \{Tuple: +q0 => \{Tuple: +y => \{Tuple: +z => \{Tuple: +g => \{Tuple: +tb => \{Tuple: +ev => \{Tuple: +lb => \{Tuple: i => j => Pa.split.label(Dr.Look.label(Dr.Tab.look(t2, sl)), d, a, c2, e, fs, t, o, x, env, r, n, h, xs, gs, p, b, t2, p2, g, tb, q0, y, z, sy, sz, i, j, (%ev : {R.Cx.at(x, 1n+n) == Cd.Step.split(d, _, c2, xs, gs) : Cd.Step}; k), u => w => Pa.label.of(Dr.Tab.look(t2, sl), sl, x, env, p2, Cd.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q0))}, T.look.ok(t2, x, env, p2, tb, sl, Cd.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q0))}, lb), u, w)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{Dr.Parts.no: l9 => Ac.stuck.act(x, env, 1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.split(d, v, c2, xs, gs), Cd.Step.stuck{}, k, Pa.split.off(v, d, c2, xs, gs, l9))); \{Dr.Parts.ask: +i => +e0 => \{Tuple: _ => \{Tuple: +m => +en => {\{False: \{True: +h2 => +k2 => w2 => Ma.norm.if(R.Node.is_closure(Dr.Ent.node(e0)), e0, i, Dr.Run.code{Cd.Code.split{False{}, a, c2}, e}, fs, t, o, x, env, r, n, h2, v, m, en, {==}, nv => Ma.split.stuck(c2, e, x, r, 1n+n, v, xs, gs, b, w2, nv, k2, Se.fine.next(x, 1n+n, hm), Se.fine.next(x, 2n+n, hk))); \{False: +h2 => +k2 => w2 => Pa.split.new(False{}, a, c2, e, fs, t, o, x, env, r, n, h2, xs, gs, p, b, i, e0, v, m, en, k2); \{}}}; \{True: \{True: +h2 => +k2 => w2 => Pa.split.new(True{}, a, c2, e, fs, t, o, x, env, r, n, h2, xs, gs, p, b, i, e0, v, m, en, k2); \{False: +h2 => +k2 => w2 => Pa.split.new(True{}, a, c2, e, fs, t, o, x, env, r, n, h2, xs, gs, p, b, i, e0, v, m, en, k2); \{}}}; \{}}} : @d2: Bool -> @asks2: Bool -> @+h2: R.StOk(Se.at(Cd.Code.split{d2, a, c2}, e, fs, t, o), x, env, r, n) -> @+k2: {R.Cx.at(x, 1n+n) == Cd.Step.split(d2, v, c2, xs, gs) : Cd.Step} -> @w2: {Dr.Code.is_mat(c2, List.length(&2, Dr.Sym, e)) == asks2 : Bool} -> R.Act.is(Dr.St.split.ask(d2, asks2, Se.at(Cd.Code.split{d2, a, c2}, e, fs, t, o), c2, e, i, e0), x, env)}(d, Dr.Code.is_mat(c2, List.length(&2, Dr.Sym, e)), h, k, {==}); \{}}; \{}}; \{}}}} : @q2: Dr.Parts -> @l9: A.Parts.is(q2, Dr.Atom.sym(e, a), x, env, r, v) -> R.Act.is(Dr.St.split(q2, Se.at(Cd.Code.split{d, a, c2}, e, fs, t, o), d, c2, e), x, env)}(Dr.Look.parts(Dr.Tab.look(t, Dr.Atom.sym(e, a)), t), A.parts.ok(t, x, env, r, St.tab.of(Dr.Run.code{Cd.Code.split{d, a, c2}, e}, fs, t, o, x, env, r, n, h), Dr.Atom.sym(e, a), v, s)))

# unpair
# ------

# the name of the quantity, and its value in both languages
def quan(q: Bk.Quan) -> List<&2, Word(8n)>:
  Cd.Name.quan(Cd.Quan.is_dead(q))

# the table with a name for the quantity
def quan.tab(+t: Dr.Tab) -> Dr.Tab:
  Dr.Tab.new(t, Dr.Node.any{}, Dr.Sort.data{}, None{})

# the state at hand after the program has bound the three values
def unpair.next(+a0: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +i: Nat, +e0: Dr.Ent) -> Dr.St:
  Dr.St.go(Se.at(Cd.Code.unpair{a0, c2}, e, fs, t, o), c2, Dr.Syms.append(e, [Dr.Sym.nam{Dr.Tab.names(t)}, Dr.Sym.nam{1n+Dr.Tab.names(t)}, Dr.Sym.nam{2n+Dr.Tab.names(t)}]),
    Dr.Tab.two(quan.tab(t), i, e0, Dr.Sym.nam{Dr.Tab.names(t)}, False{}))

def code.unpair(+x: R.Cx, +cx: Dr.Ctx, +a: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Se.at(Cd.Code.unpair{a, c2}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n)) -> A.Code.right(Cd.Code.unpair{a, c2}, e, fs, t, o, cx, x, env):
  Se.one.use(Cd.Code.unpair{a, c2}, a, xs => gs => v => Cd.Step.unpair(v, c2, xs, gs), e, fs, t, o, x, env, r, n, A.Code.right(Cd.Code.unpair{a, c2}, e, fs, t, o, cx, x, env), h, Se.fine.next(x, n, hn), xs => gs => {==},
    +xs => +gs => +v => +p => +b => k0 => d0 => s => +k => {\{Dr.Parts.ok: +sl => +sy => +sz => +t2 => \{Tuple: +p2 => \{Tuple: +q0 => \{Tuple: +y => \{Tuple: +z => \{Tuple: +g => \{Tuple: +tb => \{Tuple: ev => \{Tuple: +lb => \{Tuple: i => j => St.go.next(Cd.Code.unpair{a, c2}, e, fs, t, o, x, env, r, n, h, c2, Dr.Syms.append(e, [sl, sy, sz]), t2, env, p2, g, tb, gs, p, Cd.Val.snoc(Cd.Val.snoc(Cd.Val.snoc(xs, Cd.Val.lab{quan(q0)}), y), z), Sy.syms.more3(e, sl, sy, sz, R.Cx.defs(x), p2, xs, Cd.Val.lab{quan(q0)}, y, z, T.syms.grow(R.Cx.defs(x), r, p2, g, e, xs, b), lb, i, j), (%ev : {R.Cx.at(x, 1n+n) == Cd.Step.unpair(_, c2, xs, gs) : Cd.Step}; k)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{Dr.Parts.no: l9 => Ac.stuck.act(x, env, 1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.unpair(v, c2, xs, gs), Cd.Step.stuck{}, k, Pa.unpair.off(v, c2, xs, gs, l9))); \{Dr.Parts.ask: +i => +e0 => \{Tuple: _ => \{Tuple: +m => +en => Ac.use.ok(e0, Se.at(Cd.Code.unpair{a, c2}, e, fs, t, o), i, a2 => Dr.Act.bind{Dr.Bind.unpair{a2}, unpair.next(a, c2, e, fs, t, o, i, e0)}, x, env, r, n, h, (v, m), a2 => q3 => Lo.place.use(e0, a2, x, i, env, r, v, R.Act.is(Dr.Act.bind{Dr.Bind.unpair{a2}, unpair.next(a, c2, e, fs, t, o, i, e0)}, x, env), en, q3, u => p1 => d02 => tt => ((%Lo.ran.unpair(a2, env, u, p1, tt) : R.Ran.is(_, x, unpair.next(a, c2, e, fs, t, o, i, e0)); {\{Some: \{Fl.Two: +q2 => +u2 => +w0 => \{Tuple: +y2 => \{Tuple: +z2 => \{Tuple: +d1 => l42 => Ki.p2.use(V.Is(R.Cx.env(x), w0, z2), {v == Cd.Val.tup{q2, y2, z2} : Cd.Val}, R.Right(unpair.next(a, c2, e, fs, t, o, i, e0), x, Tw.binds(Fl.Val.snoc(env, Fl.Val.lab{quan(q2)}), u2, w0)), l42, d2 => +ev2 => (+tb2 = St.tab.of(Dr.Run.code{Cd.Code.unpair{a, c2}, e}, fs, t, o, x, env, r, n, h); +l52 = {Cd.Val.lab{quan(q2)} : Cd.Val}; +fl = {Fl.Val.lab{quan(q2)} : Fl.Val}; +r1 = D.Rho.snoc(r, Some{l52}); +g1 = Na.grown.snoc(r, Some{l52}); +t1 = quan.tab(t); +tb1 = Tw.new.ok(t, x, env, r, tb2, Dr.Sort.data{}, fl, l52, {==}, {==}, {==}); +r2 = Tw.more(r1, y2, z2); +g2 = Tw.more.grown(r1, y2, z2); +nm = Tw.new.names(t, Dr.Node.any{}, Dr.Sort.data{}, None{}); +sl2 = T.sym.grow(R.Cx.defs(x), r1, r2, g2, Dr.Sym.nam{Dr.Tab.names(t)}, l52, Tw.new.den(t, x, env, r, tb2, l52)); St.go.next(Cd.Code.unpair{a, c2}, e, fs, t, o, x, env, r, n, h, c2, Dr.Syms.append(e, [Dr.Sym.nam{Dr.Tab.names(t)}, Dr.Sym.nam{1n+Dr.Tab.names(t)}, Dr.Sym.nam{2n+Dr.Tab.names(t)}]), Dr.Tab.two(t1, i, e0, Dr.Sym.nam{Dr.Tab.names(t)}, False{}), Tw.binds(Fl.Val.snoc(env, fl), u2, w0), r2, Np.grown.trans(r, r1, r2, g1, g2), Tw.two.ok(t1, x, Fl.Val.snoc(env, fl), r1, tb1, i, e0, q2, y2, z2, T.sym.grow(R.Cx.defs(x), r, r1, g1, Dr.Sym.nam{i}, Cd.Val.tup{q2, y2, z2}, (%ev2 : R.Is(D.Rho.at(r, i), _); m : R.Is(D.Rho.at(r, i), Cd.Val.tup{q2, y2, z2}))), T.ent.grow(e0, x, i, env, Fl.Val.snoc(env, fl), (Fl.Val.con{fl, Fl.Val.nil{}}, Equal.sym(Fl.Val, Fl.Val.append(env, Fl.Val.con{fl, Fl.Val.nil{}}), Fl.Val.snoc(env, fl), Tk.snoc.append(env, fl))), r, r1, g1, Cd.Val.tup{q2, y2, z2}, (%ev2 : R.EntOk(e0, x, i, env, r, _); en : R.EntOk(e0, x, i, env, r, Cd.Val.tup{q2, y2, z2}))), Pa.pair.open(Dr.Ent.node(e0), x, env, r, q2, y2, z2, En.ent.known(e0, x, i, env, r, Cd.Val.tup{q2, y2, z2}, (%ev2 : R.EntOk(e0, x, i, env, r, _); en : R.EntOk(e0, x, i, env, r, Cd.Val.tup{q2, y2, z2})))), Dr.Sym.nam{Dr.Tab.names(t)}, False{}, {==}, u2, w0, d1, d2, sl2), gs, p, Cd.Val.snoc(Cd.Val.snoc(Cd.Val.snoc(xs, l52), y2), z2), Sy.syms.more3(e, Dr.Sym.nam{Dr.Tab.names(t)}, Dr.Sym.nam{1n+Dr.Tab.names(t)}, Dr.Sym.nam{2n+Dr.Tab.names(t)}, R.Cx.defs(x), r2, xs, l52, y2, z2, T.syms.grow(R.Cx.defs(x), r, r2, Np.grown.trans(r, r1, r2, g1, g2), e, xs, b), sl2, (%nm : R.Is(D.Rho.at(r2, _), y2); Tw.first.den(t1, x, Fl.Val.snoc(env, fl), r1, tb1, y2, z2)), (%nm : R.Is(D.Rho.at(r2, 1n+_), z2); Tw.second.den(t1, x, Fl.Val.snoc(env, fl), r1, tb1, y2, z2))), (%ev2 : {R.Cx.at(x, 1n+n) == Cd.Step.unpair(_, c2, xs, gs) : Cd.Step}; k : {R.Cx.at(x, 1n+n) == Cd.Step.unpair(Cd.Val.tup{q2, y2, z2}, c2, xs, gs) : Cd.Step})))); \{}}; \{}}; \{}}; \{}}; \{None: l62 => (1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.unpair(v, c2, xs, gs), Cd.Step.stuck{}, k, Pa.unpair.off(v, c2, xs, gs, l62))); \{}}} : @w2: Maybe<&2, Fl.Two> -> @l62: V.Two.is(w2, R.Cx.env(x), v) -> R.Ran.is(R.Ran.step(Fl.Step.unpair(w2, Fl.Code.stuck{}, env, Nil{})), x, unpair.next(a, c2, e, fs, t, o, i, e0))}(Fl.Val.two(u), V.val.two(R.Cx.env(x), u, v, d02))), Ru.ever.none(x)))); \{}}; \{}}; \{}}}} : @q4: Dr.Parts -> @l9: A.Parts.is(q4, Dr.Atom.sym(e, a), x, env, r, v) -> R.Act.is(Dr.St.unpair(q4, Se.at(Cd.Code.unpair{a, c2}, e, fs, t, o), c2, e), x, env)}(Dr.Look.parts(Dr.Tab.look(t, Dr.Atom.sym(e, a)), t), A.parts.ok(t, x, env, r, St.tab.of(Dr.Run.code{Cd.Code.unpair{a, c2}, e}, fs, t, o, x, env, r, n, h), Dr.Atom.sym(e, a), v, s)))
