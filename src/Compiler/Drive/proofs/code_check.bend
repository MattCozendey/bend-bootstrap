# Drive, codes: data and rfl
# ==========================
#
# The instructions that only check a value.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/kit.bend as Kt
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./val_spec.bend as V
import ./code_kit.bend as Ki
import ./code_run.bend as Ru
import ./code_sym.bend as Sy
import ./code_st.bend as St
import ./code_step.bend as Se
import ./code_act.bend as Ac
import ./code_look.bend as Lo
import ./code_data.bend as Da

# The act that asks the program whether a value is Data
# -----------------------------------------------------

def sure.sorted(so: Dr.Sort, -at: Maybe<&2, Fl.Atom>, -x: R.Cx, -i: Nat, -env: Fl.Val, -v: Cd.Val, h: R.Sorted(so, at, x, i, env, v), d: R.True(Cd.Val.is_data(v))) -> R.Sorted(Dr.Sort.sure(so), at, x, i, env, v):
  match so:
    case Dr.Sort.any{}:
      d
    case Dr.Sort.free{}:
      Unit{}
    case Dr.Sort.data{}:
      d
    case Dr.Sort.num{_}:
      h

def data.ent(e: Dr.Ent, -x: R.Cx, -i: Nat, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, h: R.EntOk(e, x, i, env, r, v), d: R.True(Cd.Val.is_data(v))) -> R.EntOk(Dr.Ent.data(e), x, i, env, r, v):
  match e:
    case Dr.Ent{at, nd, so, up}:
      (a, (b, (k, (s, w)))) = h
      (a, (b, (k, (sure.sorted(so, at, x, i, env, v, s, d), w))))

# the program looks at the name i, whose value is w. s: the state at hand
def data.if(b: Bool, +u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{u, fs, t, o}, x, env, r, n), +i: Nat, +e: Dr.Ent, +w: Cd.Val, +k: R.Is(D.Rho.at(r, i), w), +m: R.EntOk(e, x, i, env, r, w),
  +c: {b == Cd.Val.is_data(w) : Bool}, sk: @q: {Cd.Val.is_data(w) == False{} : Bool} -> R.Stuck(x)) ->
  R.Ran.is(R.Ran.step(Fl.Step.if(b, Fl.State{Fl.Code.stuck{}, env, Nil{}})), x, Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.set(t, i, Dr.Ent.data(e)))):
  match b:
    case True{}:
      (r, (n, T.st.names(Dr.St{u, fs, t, o}, x, env, r, n, h, Dr.Tab.set(t, i, Dr.Ent.data(e)), env, r, St.grown.refl(r),
        T.tab.set(t, x, env, r, St.tab.of(u, fs, t, o, x, env, r, n, h), i, Dr.Ent.data(e), w, k, data.ent(e, x, i, env, r, w, m, Equal.sym(Bool, True{}, Cd.Val.is_data(w), c))))))
    case False{}:
      sk(Equal.sym(Bool, False{}, Cd.Val.is_data(w), c))

def all.ok(~limits: Cfg.Limits, +u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{u, fs, t, o}, x, env, r, n), +i: Nat, +e: Dr.Ent, +w: Cd.Val, +k: R.Is(D.Rho.at(r, i), w), +m: R.EntOk(e, x, i, env, r, w),
  sk: @q: {Cd.Val.is_data(w) == False{} : Bool} -> R.Stuck(x)) -> R.Act.is(Dr.Look.all(~limits, Dr.Look.nam{i, e}, Dr.St{u, fs, t, o}), x, env):
  Ac.use.ok(~limits, e, Dr.St{u, fs, t, o}, i, a => Dr.Act.bind{Dr.Bind.data{a}, Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.set(t, i, Dr.Ent.data(e)))}, x, env, r, n, h, (w, k),
    a => q => Lo.place.use(e, a, x, i, env, r, w, R.Act.is(Dr.Act.bind{Dr.Bind.data{a}, Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.set(t, i, Dr.Ent.data(e)))}, x, env), m, q,
      y => p => d => tt => ((%Lo.ran.data(a, env, y, p, tt) : R.Ran.is(_, x, Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.set(t, i, Dr.Ent.data(e))));
        data.if(Fl.Val.is_data(y), u, fs, t, o, x, env, r, n, h, i, e, w, k, m, V.val.data(R.Cx.env(x), y, w, d), sk)), Ru.ever.none(x))))

# The instruction data
# --------------------

def not.false(b: Bool, -c: Bool, e: {Bool.and(b, Bool.not(c)) == False{} : Bool}, h: {c == False{} : Bool}) -> {b == False{} : Bool}:
  Equal.trans(Bool, b, Bool.and(b, True{}), False{}, Equal.sym(Bool, Bool.and(b, True{}), b, Kt.and.t(b)),
    (%h : {Bool.and(b, Bool.not(_)) == False{} : Bool}; e : {Bool.and(b, Bool.not(False{})) == False{} : Bool}))

# K goes on when the value is Data (b), or is stuck
def step.stuck(+x: R.Cx, +m: Nat, -b: Bool, -s: Cd.State, k: {R.Cx.at(x, m) == Cd.Step.if(b, s) : Cd.Step}, h: {b == False{} : Bool}) -> R.Stuck(x):
  (m, (%h : {R.Cx.at(x, m) == Cd.Step.if(_, s) : Cd.Step}; k : {R.Cx.at(x, m) == Cd.Step.if(False{}, s) : Cd.Step}))

def step.goes(-x: R.Cx, -m: Nat, -b: Bool, -s: Cd.State, k: {R.Cx.at(x, m) == Cd.Step.if(b, s) : Cd.Step}, h: {b == True{} : Bool}) -> {R.Cx.at(x, m) == Cd.Step.next{s} : Cd.Step}:
  (%h : {R.Cx.at(x, m) == Cd.Step.if(_, s) : Cd.Step}; k : {R.Cx.at(x, m) == Cd.Step.if(True{}, s) : Cd.Step})

# the value itself is the one that the program looks at
def far.of(~limits: Cfg.Limits, l: Dr.Look, +y: Dr.Sym, +u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{u, fs, t, o}, x, env, r, n), +v: Cd.Val, i: T.Look.is(l, y, x, env, r, v),
  sk: @q: {Cd.Val.is_data(v) == False{} : Bool} -> R.Stuck(x)) -> R.Act.is(Dr.Look.all(~limits, l, Dr.St{u, fs, t, o}), x, env):
  match l:
    case Dr.Look.nam{+j, +e}:
      (_, q) = i
      (k, m) = q
      all.ok(~limits, u, fs, t, o, x, env, r, n, h, j, e, v, k, m, sk)
    case Dr.Look.imm{_}:
      Unit{}
    case Dr.Look.con{_, _}:
      Unit{}

def data.of(~limits: Cfg.Limits, d: Dr.Dat, +a: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.data{a, c2}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +v: Cd.Val, +s: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, a)), v),
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.if(Cd.Val.is_data(v), Cd.State{c2, xs, gs}) : Cd.Step}, i: Da.Dat.is(d, r, Da.all_data(Sy.one(v)))) ->
  R.Act.is(Dr.St.data(~limits, d, Se.at(Cd.Code.data{a, c2}, e, fs, t, o), Dr.Atom.sym(e, a), c2, e), x, env):
  match d:
    case Dr.Dat.yes{}:
      St.go.same(Cd.Code.data{a, c2}, e, fs, t, o, x, env, r, n, h, c2, e, gs, p, xs, b, step.goes(x, 1n+n, Cd.Val.is_data(v), Cd.State{c2, xs, gs}, k,
        Equal.trans(Bool, Cd.Val.is_data(v), Da.all_data(Sy.one(v)), True{}, Equal.sym(Bool, Da.all_data(Sy.one(v)), Cd.Val.is_data(v), Da.one.data(v)), i)))
    case Dr.Dat.no{}:
      (R.Cx.frames(x), ({==}, ({==}, (Unit{}, step.stuck(x, 1n+n, Cd.Val.is_data(v), Cd.State{c2, xs, gs}, k,
        Equal.trans(Bool, Cd.Val.is_data(v), Da.all_data(Sy.one(v)), False{}, Equal.sym(Bool, Da.all_data(Sy.one(v)), Cd.Val.is_data(v), Da.one.data(v)), i))))))
    case Dr.Dat.ask{+j}:
      Ki.sig.use(Cd.Val, w => R.P2(R.Is(D.Rho.at(r, j), w), {Bool.and(Da.all_data(Sy.one(v)), Bool.not(Cd.Val.is_data(w))) == False{} : Bool}),
        R.Act.is(Dr.Look.all(~limits, Dr.Look.nam{j, Dr.Tab.at(t, j)}, Se.at(Cd.Code.data{a, c2}, e, fs, t, o)), x, env), i,
        w => q => Ki.p2.use(R.Is(D.Rho.at(r, j), w), {Bool.and(Da.all_data(Sy.one(v)), Bool.not(Cd.Val.is_data(w))) == False{} : Bool}, R.Act.is(Dr.Look.all(~limits, Dr.Look.nam{j, Dr.Tab.at(t, j)}, Se.at(Cd.Code.data{a, c2}, e, fs, t, o)), x, env), q,
          l => c => all.ok(~limits, Dr.Run.code{Cd.Code.data{a, c2}, e}, fs, t, o, x, env, r, n, h, j, Dr.Tab.at(t, j), w, l, T.tab.at(t, x, env, r, St.tab.of(Dr.Run.code{Cd.Code.data{a, c2}, e}, fs, t, o, x, env, r, n, h), j, w, l),
            z => step.stuck(x, 1n+n, Cd.Val.is_data(v), Cd.State{c2, xs, gs}, k, Equal.trans(Bool, Cd.Val.is_data(v), Da.all_data(Sy.one(v)), False{}, Equal.sym(Bool, Da.all_data(Sy.one(v)), Cd.Val.is_data(v), Da.one.data(v)),
              not.false(Da.all_data(Sy.one(v)), Cd.Val.is_data(w), c, z))))))
    case Dr.Dat.far{}:
      far.of(~limits, Dr.Tab.look(t, Dr.Atom.sym(e, a)), Dr.Atom.sym(e, a), Dr.Run.code{Cd.Code.data{a, c2}, e}, fs, t, o, x, env, r, n, h, v,
        T.look.ok(t, x, env, r, St.tab.of(Dr.Run.code{Cd.Code.data{a, c2}, e}, fs, t, o, x, env, r, n, h), Dr.Atom.sym(e, a), v, s), z => step.stuck(x, 1n+n, Cd.Val.is_data(v), Cd.State{c2, xs, gs}, k, z))

def code.data(~limits: Cfg.Limits, +x: R.Cx, +cx: Dr.Ctx, +a: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Se.at(Cd.Code.data{a, c2}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n)) -> A.Code.right(~limits, Cd.Code.data{a, c2}, e, fs, t, o, cx, x, env):
  Se.one.use(Cd.Code.data{a, c2}, a, xs => gs => v => Cd.Step.if(Cd.Val.is_data(v), Cd.State{c2, xs, gs}), e, fs, t, o, x, env, r, n, A.Code.right(~limits, Cd.Code.data{a, c2}, e, fs, t, o, cx, x, env), h, Se.fine.next(x, n, hn), xs => gs => {==},
    xs => gs => v => p => b => k0 => d => s => k => data.of(~limits, Dr.Tab.data(Cfg.limit(~Dr.Data.limit(limits)), t, [Dr.Atom.sym(e, a)]), a, c2, e, fs, t, o, x, env, r, n, h, xs, gs, p, b, v, s, k,
      Da.dat.all(Cfg.limit(~Dr.Data.limit(limits)), [Dr.Atom.sym(e, a)], t, x, env, r, St.tab.of(Dr.Run.code{Cd.Code.data{a, c2}, e}, fs, t, o, x, env, r, n, h), Sy.one(v), Sy.syms.one(Dr.Atom.sym(e, a), R.Cx.defs(x), r, v, s))))
