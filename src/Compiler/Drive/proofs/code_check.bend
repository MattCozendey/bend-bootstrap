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
import ../../../Shared/proofs/kit.bend as K1
import ./run_kit.bend as Srun_ki
import ./name_pair.bend as Sname_p
import ./terms.bend as Te

# The act that asks the program whether a value is Data
# -----------------------------------------------------

def all.ok(+u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{u, fs, t, o}, x, env, r, n), +i: Nat, +e: Dr.Ent, +w: Cd.Val, +k: R.Is(D.Rho.at(r, i), w), +m: R.EntOk(e, x, i, env, r, w),
  sk: @q: K1.No(Cd.Val.is_data(w)) -> R.Stuck(x)) -> R.Act.is(Dr.Look.all(Dr.Look.nam{i, e}, Dr.St{u, fs, t, o}), x, env):
  -t3 = Cd.Val.is_data(w)
  -t1 = Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.set(t, i, Dr.Ent.data(e)))
  Ac.use.ok(e, Dr.St{u, fs, t, o}, i, a => Dr.Act.bind{Dr.Bind.data{a}, t1}, x, env, r, n, h, (w, k),
    a => q => Lo.place.use(e, a, x, i, env, r, w, R.Act.is(Dr.Act.bind{Dr.Bind.data{a}, t1}, x, env), m, q,
      y => p => d => tt => (-t2 = R.Ran.step(Fl.Step.if(Fl.Val.is_data(y), Te.State.stuck(env))); ((%{(%Equal.sym(Bool, Fl.Atom.is_term(env, a), True{}, Lo.atom.fine(env, a, y, p, tt)) : {t2 == R.Ran.step(Fl.State.step.if(_, Nil{}, Fl.State{Fl.Code.data{a, Fl.Code.stuck{}}, env, Nil{}})) : R.Ran}; %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{y}, p) : {t2 == R.Ran.step(Fl.Step.with(_, v => Fl.Step.if(Fl.Val.is_data(v), Te.State.stuck(env)))) : R.Ran}; {==}) : {t2 == R.Bind.ran(Dr.Bind.data{a}, env) : R.Ran}} : R.Ran.is(_, x, t1);
        By.bool(Fl.Val.is_data(y), b => @+c: {b == t3 : Bool} -> R.Ran.is(R.Ran.step(Fl.Step.if(b, Te.State.stuck(env))), x, t1), +c => (r, (n, T.st.names(Dr.St{u, fs, t, o}, x, env, r, n, h, Dr.Tab.set(t, i, Dr.Ent.data(e)), env, r, Sname_p.grown.refl(r), T.tab.set(t, x, env, r, St.tab.of(u, fs, t, o, x, env, r, n, h), i, Dr.Ent.data(e), w, k, {\{Dr.Ent: at => _ => so => _ => \{Tuple: a2 => \{Tuple: b2 => \{Tuple: k2 => \{Tuple: s => w2 => (a2, (b2, (k2, ({\{Dr.Sort.any: h2 => Equal.sym(Bool, True{}, t3, c); \{Dr.Sort.free: h2 => Unit{}; \{Dr.Sort.data: h2 => Equal.sym(Bool, True{}, t3, c); \{Dr.Sort.num: _ => h2 => h2; \{}}}}} : @so2: Dr.Sort -> @h2: R.Sorted(so2, at, x, i, env, w) -> R.Sorted(Dr.Sort.sure(so2), at, x, i, env, w)}(so, s), w2)))); \{}}; \{}}; \{}}; \{}}; \{}} : @e2: Dr.Ent -> @h3: R.EntOk(e2, x, i, env, r, w) -> R.EntOk(Dr.Ent.data(e2), x, i, env, r, w)}(e, m))))), c => sk(Equal.sym(Bool, False{}, t3, c)))(V.val.data(R.Cx.env(x), y, w, d))), Srun_ki.ever.zero(x)))))

# K goes on when the value is Data (b), or is stuck
def step.stuck(+x: R.Cx, +m: Nat, -b: Bool, -s: Cd.State, k: {R.Cx.at(x, m) == Cd.Step.if(b, s) : Cd.Step}, h: K1.No(b)) -> R.Stuck(x):
  (m, (%h : {R.Cx.at(x, m) == Cd.Step.if(_, s) : Cd.Step}; k : {R.Cx.at(x, m) == Cd.Step.if(False{}, s) : Cd.Step}))

def code.data(+x: R.Cx, +cx: Dr.Ctx, +a: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Se.at(Cd.Code.data{a, c2}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n)) -> A.Code.right(Cd.Code.data{a, c2}, e, fs, t, o, cx, x, env):
  +t4 = Dr.Atom.sym(e, a)
  +t1: Cd.Code = Cd.Code.data{a, c2}
  +t3 = St.tab.of(Dr.Run.code{t1, e}, fs, t, o, x, env, r, n, h)
  Se.one.use(t1, a, xs => gs => v => Cd.Step.if(Cd.Val.is_data(v), Cd.State{c2, xs, gs}), e, fs, t, o, x, env, r, n, A.Code.right(t1, e, fs, t, o, cx, x, env), h, Se.fine.next(x, n, hn), xs => gs => {==},
    +xs => +gs => +v => p => b => k0 => d => s => +k => (-t7: Cd.State = Cd.State{c2, xs, gs}; (-t6 = Cd.Val.is_data(v); (+t2 = Da.all_data(Sy.one(v)); {\{Dr.Dat.yes: i3 => St.go.same(t1, e, fs, t, o, x, env, r, n, h, c2, e, gs, p, xs, b, (%Equal.trans(Bool, t6, t2, True{}, Equal.sym(Bool, t2, t6, Da.one.data(v)), i3) : {R.Cx.at(x, 1n+n) == Cd.Step.if(_, t7) : Cd.Step}; k : {R.Cx.at(x, 1n+n) == Cd.Step.if(True{}, t7) : Cd.Step})); \{Dr.Dat.no: i3 => (R.Cx.frames(x), ({==}, step.stuck(x, 1n+n, t6, t7, k, (%Da.one.data(v) : {_ == False{} : Bool}; i3)))); \{Dr.Dat.ask: +j => i3 => (-t5 = R.Act.is(Dr.Look.all(Dr.Look.nam{j, Dr.Tab.at(t, j)}, Se.at(t1, e, fs, t, o)), x, env); Ki.sig.use(Cd.Val, w => K1.P2(R.Is(D.Rho.at(r, j), w), K1.No(Bool.and(t2, Bool.not(Cd.Val.is_data(w))))), t5, i3, w => q => K1.both(R.Is(D.Rho.at(r, j), w), K1.No(Bool.and(t2, Bool.not(Cd.Val.is_data(w)))), t5, q, l => c => all.ok(Dr.Run.code{t1, e}, fs, t, o, x, env, r, n, h, j, Dr.Tab.at(t, j), w, l, T.tab.at(t, x, env, r, t3, j, w, l), z => step.stuck(x, 1n+n, t6, t7, k, (%Da.one.data(v) : {_ == False{} : Bool}; %K1.and.t(t2) : {_ == False{} : Bool}; (%z : K1.No(Bool.and(t2, Bool.not(_))); c : K1.No(Bool.and(t2, Bool.not(False{})))))))))); \{Dr.Dat.far: i3 => {\{Dr.Look.nam: j2 => e2 => \{Tuple: _ => \{Tuple: k2 => m => all.ok(Dr.Run.code{t1, e}, fs, t, o, x, env, r, n, h, j2, e2, v, k2, m, z => step.stuck(x, 1n+n, t6, t7, k, z)); \{}}; \{}}; \{Dr.Look.imm: _ => i2 => Unit{}; \{Dr.Look.con: _ => _ => i2 => Unit{}; \{}}}} : @l2: Dr.Look -> @i2: T.Look.is(l2, t4, x, env, r, v) -> R.Act.is(Dr.Look.all(l2, Dr.St{Dr.Run.code{t1, e}, fs, t, o}), x, env)}(Dr.Tab.look(t, t4), T.look.ok(t, x, env, r, t3, t4, v, s)); \{}}}}} : @d2: Dr.Dat -> @i3: Da.Dat.is(d2, r, t2) -> R.Act.is(Dr.St.data(d2, Se.at(t1, e, fs, t, o), t4, c2, e), x, env)}(Dr.Tab.data(Dr.Data.limit(), t, [t4]), Da.dat.all(Dr.Data.limit(), [t4], t, x, env, r, t3, Sy.one(v), Sy.syms.one(t4, R.Cx.defs(x), r, v, s)))))))
