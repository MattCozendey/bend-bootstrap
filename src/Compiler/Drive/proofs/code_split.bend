# Drive, codes: the instructions split and unpair
# ===============================================

import Base
import ../../shared.bend as Cfg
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
def split.ask(~limits: Cfg.Limits, d: Bool, asks: Bool, +a0: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.split{d, a0, c2}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +i: Nat, +e0: Dr.Ent, +v: Cd.Val, +m: R.Is(D.Rho.at(r, i), v), +en: R.EntOk(e0, x, i, env, r, v),
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.split(d, v, c2, xs, gs) : Cd.Step}, w: {Dr.Code.is_mat(c2, List.length(&2, Dr.Sym, e)) == asks : Bool}, f1: R.Fine(x, 2n+n), f2: R.Fine(x, 3n+n)) ->
  R.Act.is(Dr.St.split.ask(~limits, d, asks, Se.at(Cd.Code.split{d, a0, c2}, e, fs, t, o), c2, e, i, e0), x, env):
  match d asks:
    case False{} True{}:
      Ma.norm.if(~limits, R.Node.is_closure(Dr.Ent.node(e0)), e0, i, Dr.Run.code{Cd.Code.split{False{}, a0, c2}, e}, fs, t, o, x, env, r, n, h, v, m, en, {==},
        nv => Ma.split.stuck(c2, e, x, r, 1n+n, v, xs, gs, b, w, nv, k, f1, f2))
    case False{} False{}:
      Pa.split.new(~limits, False{}, a0, c2, e, fs, t, o, x, env, r, n, h, xs, gs, p, b, i, e0, v, m, en, k)
    case True{} True{}:
      Pa.split.new(~limits, True{}, a0, c2, e, fs, t, o, x, env, r, n, h, xs, gs, p, b, i, e0, v, m, en, k)
    case True{} False{}:
      Pa.split.new(~limits, True{}, a0, c2, e, fs, t, o, x, env, r, n, h, xs, gs, p, b, i, e0, v, m, en, k)

# what the optimizer knows of the components
def split.of(~limits: Cfg.Limits, q: Dr.Parts, +d: Bool, +a0: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.split{d, a0, c2}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +v: Cd.Val, +k: {R.Cx.at(x, 1n+n) == Cd.Step.split(d, v, c2, xs, gs) : Cd.Step}, +s0: Dr.Sym, l: A.Parts.is(q, s0, x, env, r, v),
  f1: R.Fine(x, 2n+n), f2: R.Fine(x, 3n+n)) -> R.Act.is(Dr.St.split(~limits, q, Se.at(Cd.Code.split{d, a0, c2}, e, fs, t, o), d, c2, e), x, env):
  match q:
    case Dr.Parts.ok{+sl, +sy, +sz, +t2}:
      (+p2, l1) = l
      (+q0, l2) = l1
      (+y, l3) = l2
      (+z, l4) = l3
      (+g, l5) = l4
      (+tb, l6) = l5
      (+ev, l7) = l6
      (+lb, l8) = l7
      (i, j) = l8
      Pa.split.label(Dr.Look.label(Dr.Tab.look(t2, sl)), d, a0, c2, e, fs, t, o, x, env, r, n, h, xs, gs, p, b, t2, p2, g, tb, q0, y, z, sy, sz, i, j,
        (%ev : {R.Cx.at(x, 1n+n) == Cd.Step.split(d, _, c2, xs, gs) : Cd.Step}; k),
        u => w => Pa.label.of(Dr.Tab.look(t2, sl), sl, x, env, p2, Cd.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q0))}, T.look.ok(t2, x, env, p2, tb, sl, Cd.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q0))}, lb), u, w))
    case Dr.Parts.no{}:
      Ac.stuck.act(x, env, 1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.split(d, v, c2, xs, gs), Cd.Step.stuck{}, k, Pa.split.off(v, d, c2, xs, gs, l)))
    case Dr.Parts.ask{+i, +e0}:
      (_, l1) = l
      (m, en) = l1
      split.ask(~limits, d, Dr.Code.is_mat(c2, List.length(&2, Dr.Sym, e)), a0, c2, e, fs, t, o, x, env, r, n, h, xs, gs, p, b, i, e0, v, m, en, k, {==}, f1, f2)

def code.split(~limits: Cfg.Limits, +x: R.Cx, +cx: Dr.Ctx, +d: Bool, +a: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Se.at(Cd.Code.split{d, a, c2}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n), +hm: A.Sane(x, 1n+n), +hk: A.Sane(x, 2n+n)) -> A.Code.right(~limits, Cd.Code.split{d, a, c2}, e, fs, t, o, cx, x, env):
  Se.one.use(Cd.Code.split{d, a, c2}, a, xs => gs => v => Cd.Step.split(d, v, c2, xs, gs), e, fs, t, o, x, env, r, n, A.Code.right(~limits, Cd.Code.split{d, a, c2}, e, fs, t, o, cx, x, env), h, Se.fine.next(x, n, hn), xs => gs => {==},
    xs => gs => v => p => b => k0 => d0 => s => k => split.of(~limits, Dr.Look.parts(Dr.Tab.look(t, Dr.Atom.sym(e, a)), t), d, a, c2, e, fs, t, o, x, env, r, n, h, xs, gs, p, b, v, k, Dr.Atom.sym(e, a),
      A.parts.ok(t, x, env, r, St.tab.of(Dr.Run.code{Cd.Code.split{d, a, c2}, e}, fs, t, o, x, env, r, n, h), Dr.Atom.sym(e, a), v, s), Se.fine.next(x, 1n+n, hm), Se.fine.next(x, 2n+n, hk)))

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

def longer.one(+env: Fl.Val, +u: Fl.Val) -> T.Longer(env, Fl.Val.snoc(env, u)):
  (Fl.Val.con{u, Fl.Val.nil{}}, Equal.sym(Fl.Val, Fl.Val.append(env, Fl.Val.con{u, Fl.Val.nil{}}), Fl.Val.snoc(env, u), Tk.snoc.append(env, u)))

def unpair.hit(+q: Bk.Quan, +a0: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.unpair{a0, c2}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +i: Nat, +e0: Dr.Ent, +y: Cd.Val, +z: Cd.Val, +m: R.Is(D.Rho.at(r, i), Cd.Val.tup{q, y, z}),
  +en: R.EntOk(e0, x, i, env, r, Cd.Val.tup{q, y, z}), +u: Fl.Val, +w: Fl.Val, +d1: V.Is(R.Cx.env(x), u, y), +d2: V.Is(R.Cx.env(x), w, z), +k: {R.Cx.at(x, 1n+n) == Cd.Step.unpair(Cd.Val.tup{q, y, z}, c2, xs, gs) : Cd.Step}) ->
  R.Right(unpair.next(a0, c2, e, fs, t, o, i, e0), x, Tw.binds(Fl.Val.snoc(env, Fl.Val.lab{quan(q)}), u, w)):
  +tb = St.tab.of(Dr.Run.code{Cd.Code.unpair{a0, c2}, e}, fs, t, o, x, env, r, n, h)
  +l = {Cd.Val.lab{quan(q)} : Cd.Val}
  +fl = {Fl.Val.lab{quan(q)} : Fl.Val}
  +r1 = D.Rho.snoc(r, Some{l})
  +g1 = Na.grown.snoc(r, Some{l})
  +t1 = quan.tab(t)
  +tb1 = Tw.new.ok(t, x, env, r, tb, Dr.Sort.data{}, fl, l, {==}, {==}, {==})
  +r2 = Tw.more(r1, y, z)
  +g2 = Tw.more.grown(r1, y, z)
  +nm = Tw.new.names(t, Dr.Node.any{}, Dr.Sort.data{}, None{})
  +sl = T.sym.grow(R.Cx.defs(x), r1, r2, g2, Dr.Sym.nam{Dr.Tab.names(t)}, l, Tw.new.den(t, x, env, r, tb, l))
  St.go.next(Cd.Code.unpair{a0, c2}, e, fs, t, o, x, env, r, n, h, c2, Dr.Syms.append(e, [Dr.Sym.nam{Dr.Tab.names(t)}, Dr.Sym.nam{1n+Dr.Tab.names(t)}, Dr.Sym.nam{2n+Dr.Tab.names(t)}]),
    Dr.Tab.two(t1, i, e0, Dr.Sym.nam{Dr.Tab.names(t)}, False{}), Tw.binds(Fl.Val.snoc(env, fl), u, w), r2, Np.grown.trans(r, r1, r2, g1, g2),
    Tw.two.ok(t1, x, Fl.Val.snoc(env, fl), r1, tb1, i, e0, q, y, z, T.sym.grow(R.Cx.defs(x), r, r1, g1, Dr.Sym.nam{i}, Cd.Val.tup{q, y, z}, m),
      T.ent.grow(e0, x, i, env, Fl.Val.snoc(env, fl), longer.one(env, fl), r, r1, g1, Cd.Val.tup{q, y, z}, en),
      Pa.pair.open(Dr.Ent.node(e0), x, env, r, q, y, z, En.ent.known(e0, x, i, env, r, Cd.Val.tup{q, y, z}, en)), Dr.Sym.nam{Dr.Tab.names(t)}, False{}, {==}, u, w, d1, d2, sl),
    gs, p, Cd.Val.snoc(Cd.Val.snoc(Cd.Val.snoc(xs, l), y), z),
    Sy.syms.more3(e, Dr.Sym.nam{Dr.Tab.names(t)}, Dr.Sym.nam{1n+Dr.Tab.names(t)}, Dr.Sym.nam{2n+Dr.Tab.names(t)}, R.Cx.defs(x), r2, xs, l, y, z, T.syms.grow(R.Cx.defs(x), r, r2, Np.grown.trans(r, r1, r2, g1, g2), e, xs, b), sl,
      (%nm : R.Is(D.Rho.at(r2, _), y); Tw.first.den(t1, x, Fl.Val.snoc(env, fl), r1, tb1, y, z)), (%nm : R.Is(D.Rho.at(r2, 1n+_), z); Tw.second.den(t1, x, Fl.Val.snoc(env, fl), r1, tb1, y, z))), k)

def unpair.two(w: Maybe<&2, Fl.Two>, +a0: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.unpair{a0, c2}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +i: Nat, +e0: Dr.Ent, +v: Cd.Val, +m: R.Is(D.Rho.at(r, i), v), +en: R.EntOk(e0, x, i, env, r, v),
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.unpair(v, c2, xs, gs) : Cd.Step}, l: V.Two.is(w, R.Cx.env(x), v)) -> R.Ran.is(R.Ran.step(Fl.Step.unpair(w, Fl.Code.stuck{}, env, Nil{})), x, unpair.next(a0, c2, e, fs, t, o, i, e0)):
  match w:
    case Some{Fl.Two{+q, +u, +w0}}:
      (+y, l2) = l
      (+z, l3) = l2
      (+d1, l4) = l3
      Ki.p2.use(V.Is(R.Cx.env(x), w0, z), {v == Cd.Val.tup{q, y, z} : Cd.Val}, R.Right(unpair.next(a0, c2, e, fs, t, o, i, e0), x, Tw.binds(Fl.Val.snoc(env, Fl.Val.lab{quan(q)}), u, w0)), l4,
        d2 => ev => unpair.hit(q, a0, c2, e, fs, t, o, x, env, r, n, h, xs, gs, p, b, i, e0, y, z, (%ev : R.Is(D.Rho.at(r, i), _); m : R.Is(D.Rho.at(r, i), Cd.Val.tup{q, y, z})),
          (%ev : R.EntOk(e0, x, i, env, r, _); en : R.EntOk(e0, x, i, env, r, Cd.Val.tup{q, y, z})), u, w0, d1, d2,
          (%ev : {R.Cx.at(x, 1n+n) == Cd.Step.unpair(_, c2, xs, gs) : Cd.Step}; k : {R.Cx.at(x, 1n+n) == Cd.Step.unpair(Cd.Val.tup{q, y, z}, c2, xs, gs) : Cd.Step})))
    case None{}:
      (1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.unpair(v, c2, xs, gs), Cd.Step.stuck{}, k, Pa.unpair.off(v, c2, xs, gs, l)))

def unpair.new(~limits: Cfg.Limits, +a0: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.unpair{a0, c2}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +i: Nat, +e0: Dr.Ent, +v: Cd.Val, +m: R.Is(D.Rho.at(r, i), v), +en: R.EntOk(e0, x, i, env, r, v),
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.unpair(v, c2, xs, gs) : Cd.Step}) -> R.Act.is(Dr.St.unpair.new(~limits, Se.at(Cd.Code.unpair{a0, c2}, e, fs, t, o), c2, e, i, e0, t), x, env):
  Ac.use.ok(~limits, e0, Se.at(Cd.Code.unpair{a0, c2}, e, fs, t, o), i, a => Dr.Act.bind{Dr.Bind.unpair{a}, unpair.next(a0, c2, e, fs, t, o, i, e0)}, x, env, r, n, h, (v, m),
    a => q => Lo.place.use(e0, a, x, i, env, r, v, R.Act.is(Dr.Act.bind{Dr.Bind.unpair{a}, unpair.next(a0, c2, e, fs, t, o, i, e0)}, x, env), en, q,
      u => p1 => d0 => tt => ((%Lo.ran.unpair(a, env, u, p1, tt) : R.Ran.is(_, x, unpair.next(a0, c2, e, fs, t, o, i, e0));
        unpair.two(Fl.Val.two(u), a0, c2, e, fs, t, o, x, env, r, n, h, xs, gs, p, b, i, e0, v, m, en, k, V.val.two(R.Cx.env(x), u, v, d0))), Ru.ever.none(x))))

def unpair.of(~limits: Cfg.Limits, q: Dr.Parts, +a0: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.unpair{a0, c2}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +v: Cd.Val, +k: {R.Cx.at(x, 1n+n) == Cd.Step.unpair(v, c2, xs, gs) : Cd.Step}, +s0: Dr.Sym, l: A.Parts.is(q, s0, x, env, r, v)) ->
  R.Act.is(Dr.St.unpair(~limits, q, Se.at(Cd.Code.unpair{a0, c2}, e, fs, t, o), c2, e), x, env):
  match q:
    case Dr.Parts.ok{+sl, +sy, +sz, +t2}:
      (+p2, l1) = l
      (+q0, l2) = l1
      (+y, l3) = l2
      (+z, l4) = l3
      (+g, l5) = l4
      (+tb, l6) = l5
      (ev, l7) = l6
      (+lb, l8) = l7
      (i, j) = l8
      St.go.next(Cd.Code.unpair{a0, c2}, e, fs, t, o, x, env, r, n, h, c2, Dr.Syms.append(e, [sl, sy, sz]), t2, env, p2, g, tb, gs, p, Cd.Val.snoc(Cd.Val.snoc(Cd.Val.snoc(xs, Cd.Val.lab{quan(q0)}), y), z),
        Sy.syms.more3(e, sl, sy, sz, R.Cx.defs(x), p2, xs, Cd.Val.lab{quan(q0)}, y, z, T.syms.grow(R.Cx.defs(x), r, p2, g, e, xs, b), lb, i, j), (%ev : {R.Cx.at(x, 1n+n) == Cd.Step.unpair(_, c2, xs, gs) : Cd.Step}; k))
    case Dr.Parts.no{}:
      Ac.stuck.act(x, env, 1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.unpair(v, c2, xs, gs), Cd.Step.stuck{}, k, Pa.unpair.off(v, c2, xs, gs, l)))
    case Dr.Parts.ask{+i, +e0}:
      (_, l1) = l
      (m, en) = l1
      unpair.new(~limits, a0, c2, e, fs, t, o, x, env, r, n, h, xs, gs, p, b, i, e0, v, m, en, k)

def code.unpair(~limits: Cfg.Limits, +x: R.Cx, +cx: Dr.Ctx, +a: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Se.at(Cd.Code.unpair{a, c2}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n)) -> A.Code.right(~limits, Cd.Code.unpair{a, c2}, e, fs, t, o, cx, x, env):
  Se.one.use(Cd.Code.unpair{a, c2}, a, xs => gs => v => Cd.Step.unpair(v, c2, xs, gs), e, fs, t, o, x, env, r, n, A.Code.right(~limits, Cd.Code.unpair{a, c2}, e, fs, t, o, cx, x, env), h, Se.fine.next(x, n, hn), xs => gs => {==},
    xs => gs => v => p => b => k0 => d0 => s => k => unpair.of(~limits, Dr.Look.parts(Dr.Tab.look(t, Dr.Atom.sym(e, a)), t), a, c2, e, fs, t, o, x, env, r, n, h, xs, gs, p, b, v, k, Dr.Atom.sym(e, a),
      A.parts.ok(t, x, env, r, St.tab.of(Dr.Run.code{Cd.Code.unpair{a, c2}, e}, fs, t, o, x, env, r, n, h), Dr.Atom.sym(e, a), v, s)))
