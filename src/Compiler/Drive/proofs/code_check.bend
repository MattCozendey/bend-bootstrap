# Drive, codes: data and rfl
# ==========================
#
# The instructions that only check a value.

import Base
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
import ../../../Shared/proofs/split.bend as By

# The act that asks the program whether a value is Data
# -----------------------------------------------------

def all.ok(+u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{u, fs, t, o}, x, env, r, n), +i: Nat, +e: Dr.Ent, +w: Cd.Val, +k: R.Is(D.Rho.at(r, i), w), +m: R.EntOk(e, x, i, env, r, w),
  sk: @q: {Cd.Val.is_data(w) == False{} : Bool} -> R.Stuck(x)) -> R.Act.is(Dr.Look.all(Dr.Look.nam{i, e}, Dr.St{u, fs, t, o}), x, env):
  Ac.use.ok(e, Dr.St{u, fs, t, o}, i, a => Dr.Act.bind{Dr.Bind.data{a}, Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.set(t, i, Dr.Ent.data(e)))}, x, env, r, n, h, (w, k),
    a => q => Lo.place.use(e, a, x, i, env, r, w, R.Act.is(Dr.Act.bind{Dr.Bind.data{a}, Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.set(t, i, Dr.Ent.data(e)))}, x, env), m, q,
      y => p => d => tt => ((%Lo.ran.data(a, env, y, p, tt) : R.Ran.is(_, x, Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.set(t, i, Dr.Ent.data(e))));
        By.bool(Fl.Val.is_data(y), b => @+c: {b == Cd.Val.is_data(w) : Bool} -> R.Ran.is(R.Ran.step(Fl.Step.if(b, Fl.State{Fl.Code.stuck{}, env, Nil{}})), x, Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.set(t, i, Dr.Ent.data(e)))), +c => (r, (n, T.st.names(Dr.St{u, fs, t, o}, x, env, r, n, h, Dr.Tab.set(t, i, Dr.Ent.data(e)), env, r, St.grown.refl(r), T.tab.set(t, x, env, r, St.tab.of(u, fs, t, o, x, env, r, n, h), i, Dr.Ent.data(e), w, k, {\{Dr.Ent: at => _ => so => _ => \{Tuple: a2 => \{Tuple: b2 => \{Tuple: k2 => \{Tuple: s => w2 => (a2, (b2, (k2, ({\{Dr.Sort.any: h2 => Equal.sym(Bool, True{}, Cd.Val.is_data(w), c); \{Dr.Sort.free: h2 => Unit{}; \{Dr.Sort.data: h2 => Equal.sym(Bool, True{}, Cd.Val.is_data(w), c); \{Dr.Sort.num: _ => h2 => h2; \{}}}}} : @so2: Dr.Sort -> @h2: R.Sorted(so2, at, x, i, env, w) -> R.Sorted(Dr.Sort.sure(so2), at, x, i, env, w)}(so, s), w2)))); \{}}; \{}}; \{}}; \{}}; \{}} : @e2: Dr.Ent -> @h3: R.EntOk(e2, x, i, env, r, w) -> R.EntOk(Dr.Ent.data(e2), x, i, env, r, w)}(e, m))))), +c => sk(Equal.sym(Bool, False{}, Cd.Val.is_data(w), c)))(V.val.data(R.Cx.env(x), y, w, d))), Ru.ever.none(x))))

# K goes on when the value is Data (b), or is stuck
def step.stuck(+x: R.Cx, +m: Nat, -b: Bool, -s: Cd.State, k: {R.Cx.at(x, m) == Cd.Step.if(b, s) : Cd.Step}, h: {b == False{} : Bool}) -> R.Stuck(x):
  (m, (%h : {R.Cx.at(x, m) == Cd.Step.if(_, s) : Cd.Step}; k : {R.Cx.at(x, m) == Cd.Step.if(False{}, s) : Cd.Step}))

def code.data(+x: R.Cx, +cx: Dr.Ctx, +a: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Se.at(Cd.Code.data{a, c2}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n)) -> A.Code.right(Cd.Code.data{a, c2}, e, fs, t, o, cx, x, env):
  Se.one.use(Cd.Code.data{a, c2}, a, xs => gs => v => Cd.Step.if(Cd.Val.is_data(v), Cd.State{c2, xs, gs}), e, fs, t, o, x, env, r, n, A.Code.right(Cd.Code.data{a, c2}, e, fs, t, o, cx, x, env), h, Se.fine.next(x, n, hn), xs => gs => {==},
    +xs => +gs => +v => p => b => k0 => d => s => +k => {\{Dr.Dat.yes: i3 => St.go.same(Cd.Code.data{a, c2}, e, fs, t, o, x, env, r, n, h, c2, e, gs, p, xs, b, (%Equal.trans(Bool, Cd.Val.is_data(v), Da.all_data(Sy.one(v)), True{}, Equal.sym(Bool, Da.all_data(Sy.one(v)), Cd.Val.is_data(v), Da.one.data(v)), i3) : {R.Cx.at(x, 1n+n) == Cd.Step.if(_, Cd.State{c2, xs, gs}) : Cd.Step}; k : {R.Cx.at(x, 1n+n) == Cd.Step.if(True{}, Cd.State{c2, xs, gs}) : Cd.Step})); \{Dr.Dat.no: i3 => (R.Cx.frames(x), ({==}, step.stuck(x, 1n+n, Cd.Val.is_data(v), Cd.State{c2, xs, gs}, k, Equal.trans(Bool, Cd.Val.is_data(v), Da.all_data(Sy.one(v)), False{}, Equal.sym(Bool, Da.all_data(Sy.one(v)), Cd.Val.is_data(v), Da.one.data(v)), i3)))); \{Dr.Dat.ask: +j => i3 => Ki.sig.use(Cd.Val, w => R.P2(R.Is(D.Rho.at(r, j), w), {Bool.and(Da.all_data(Sy.one(v)), Bool.not(Cd.Val.is_data(w))) == False{} : Bool}), R.Act.is(Dr.Look.all(Dr.Look.nam{j, Dr.Tab.at(t, j)}, Se.at(Cd.Code.data{a, c2}, e, fs, t, o)), x, env), i3, w => q => Ki.p2.use(R.Is(D.Rho.at(r, j), w), {Bool.and(Da.all_data(Sy.one(v)), Bool.not(Cd.Val.is_data(w))) == False{} : Bool}, R.Act.is(Dr.Look.all(Dr.Look.nam{j, Dr.Tab.at(t, j)}, Se.at(Cd.Code.data{a, c2}, e, fs, t, o)), x, env), q, l => c => all.ok(Dr.Run.code{Cd.Code.data{a, c2}, e}, fs, t, o, x, env, r, n, h, j, Dr.Tab.at(t, j), w, l, T.tab.at(t, x, env, r, St.tab.of(Dr.Run.code{Cd.Code.data{a, c2}, e}, fs, t, o, x, env, r, n, h), j, w, l), z => step.stuck(x, 1n+n, Cd.Val.is_data(v), Cd.State{c2, xs, gs}, k, Equal.trans(Bool, Cd.Val.is_data(v), Da.all_data(Sy.one(v)), False{}, Equal.sym(Bool, Da.all_data(Sy.one(v)), Cd.Val.is_data(v), Da.one.data(v)), Equal.trans(Bool, Da.all_data(Sy.one(v)), Bool.and(Da.all_data(Sy.one(v)), True{}), False{}, Equal.sym(Bool, Bool.and(Da.all_data(Sy.one(v)), True{}), Da.all_data(Sy.one(v)), Da.and.true(Da.all_data(Sy.one(v)))), (%z : {Bool.and(Da.all_data(Sy.one(v)), Bool.not(_)) == False{} : Bool}; c : {Bool.and(Da.all_data(Sy.one(v)), Bool.not(False{})) == False{} : Bool}))))))); \{Dr.Dat.far: i3 => {\{Dr.Look.nam: +j2 => +e2 => \{Tuple: _ => \{Tuple: k2 => m => all.ok(Dr.Run.code{Cd.Code.data{a, c2}, e}, fs, t, o, x, env, r, n, h, j2, e2, v, k2, m, z => step.stuck(x, 1n+n, Cd.Val.is_data(v), Cd.State{c2, xs, gs}, k, z)); \{}}; \{}}; \{Dr.Look.imm: _ => i2 => Unit{}; \{Dr.Look.con: _ => _ => i2 => Unit{}; \{}}}} : @l2: Dr.Look -> @i2: T.Look.is(l2, Dr.Atom.sym(e, a), x, env, r, v) -> R.Act.is(Dr.Look.all(l2, Dr.St{Dr.Run.code{Cd.Code.data{a, c2}, e}, fs, t, o}), x, env)}(Dr.Tab.look(t, Dr.Atom.sym(e, a)), T.look.ok(t, x, env, r, St.tab.of(Dr.Run.code{Cd.Code.data{a, c2}, e}, fs, t, o, x, env, r, n, h), Dr.Atom.sym(e, a), v, s)); \{}}}}} : @d2: Dr.Dat -> @i3: Da.Dat.is(d2, r, Da.all_data(Sy.one(v))) -> R.Act.is(Dr.St.data(d2, Se.at(Cd.Code.data{a, c2}, e, fs, t, o), Dr.Atom.sym(e, a), c2, e), x, env)}(Dr.Tab.data(Dr.Data.limit(), t, [Dr.Atom.sym(e, a)]), Da.dat.all(Dr.Data.limit(), [Dr.Atom.sym(e, a)], t, x, env, r, St.tab.of(Dr.Run.code{Cd.Code.data{a, c2}, e}, fs, t, o, x, env, r, n, h), Sy.one(v), Sy.syms.one(Dr.Atom.sym(e, a), R.Cx.defs(x), r, v, s))))
