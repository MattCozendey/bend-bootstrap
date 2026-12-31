# Drive, codes: a split that looks for a constructor
# ==================================================
#
# When the first component must be a label, the program looks for a constructor at once
# (Dr.St.norm). Where the value is none, K is stuck some steps later.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/kit.bend as Sk
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Naive/proofs/kit.bend as K
import ../../Naive/proofs/vals.bend as Vl
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./val_spec.bend as V
import ./val_kit.bend as Vk
import ./test_ent.bend as En
import ./test_norm.bend as No
import ./code_kit.bend as Ki
import ./code_run.bend as Ru
import ./code_sym.bend as Sy
import ./code_st.bend as St
import ./code_step.bend as Se
import ./code_act.bend as Ac
import ./code_look.bend as Lo
import ./code_rfl.bend as Rf
import ../../Code/proofs/view.bend as Vc
import ./view_dr.bend as Vd
import ../../../Shared/proofs/nums.bend as Nu

# The code after the split
# ------------------------

# the code that makes two environments and then looks for the label j of the level i
def looks(a1: Cd.Atom, b1: Cd.Atom, a2: Cd.Atom, b2: Cd.Atom, i: Nat, j: List<&2, Word(8n)>, h: Cd.Code, m: Cd.Code) -> Cd.Code:
  Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.mat{Cd.Atom.loc{i}, j, h, m}}}

def Finds(-l: Nat, -G: Cd.Code -> Type) -> Type:
  @+a1: Cd.Atom -> @+b1: Cd.Atom -> @+a2: Cd.Atom -> @+b2: Cd.Atom -> @+i: Nat -> @+j: List<&2, Word(8n)> -> @+h: Cd.Code -> @+m: Cd.Code -> @+e: R.True(Nat.is_eq(i, l)) -> G(looks(a1, b1, a2, b2, i, j, h, m))

def looks.use(c: Cd.Code, -l: Nat, -G: Cd.Code -> Type, e: R.True(Dr.Code.is_mat(c, l)), f: Finds(l, G)) -> G(c):
  Vc.code.at(9n, c, c0 => Dr.Code.is_mat(c0, l), G, e, {==},
    a1 => b1 => d1 => e1 => Vc.code.at(9n, d1, d0 => Dr.Code.is_mat(Cd.Code.con{a1, b1, d0}, l), d0 => G(Cd.Code.con{a1, b1, d0}), e1, {==},
      a2 => b2 => d2 => e2 => Vc.code.at(Nu.n17(), d2, d0 => Dr.Code.is_mat(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, d0}}, l), d0 => G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, d0}}), e2, {==},
        a => j => h => m => e3 => Vc.atom.at(0n, a, a0 => Dr.Code.is_mat(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.mat{a0, j, h, m}}}, l),
          a0 => G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.mat{a0, j, h, m}}}), e3, {==},
          i => e4 => f(a1, b1, a2, b2, i, j, h, m, e4)))))

# Values
# ------

def is_lab(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.lab{_}: True{}
    case _: False{}

def mat.off(v: Cd.Val, -j: List<&2, Word(8n)>, -h: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, n: {is_lab(v) == False{} : Bool}) -> {Cd.Step.mat(v, j, h, m, e, fs) == Cd.Step.stuck{} : Cd.Step}:
  Vc.val.at.f(0n, Cd.Step, v, w => Cd.Step.mat(w, j, h, m, e, fs), _ => Cd.Step.stuck{}, w => r => {is_lab(w) == False{} : Bool} -> {r == Cd.Step.stuck{} : Cd.Step},
    _ => _ => {==}, {==}, k => n0 => K.ft({Cd.Step.mat(Cd.Val.lab{k}, j, h, m, e, fs) == Cd.Step.stuck{} : Cd.Step}, n0))(n)

def view.q1(y: Cd.Val, -z: Cd.Val, h: {R.K.view(Cd.Val.tup{Bk.Quan.Q1{}, y, z}) == None{} : Maybe<&2, R.Ctor>}) -> {is_lab(y) == False{} : Bool}:
  Vc.val.at.f(0n, Bool, y, w => is_lab(w), _ => False{}, w => r => {R.K.view(Cd.Val.tup{Bk.Quan.Q1{}, w, z}) == None{} : Maybe<&2, R.Ctor>} -> {r == False{} : Bool},
    _ => _ => {==}, {==}, k => h0 => Ki.some.none(R.Ctor, {True{} == False{} : Bool}, R.Ctor{k, z}, h0))(h)

def view.q2(y: Cd.Val, -z: Cd.Val, h: {R.K.view(Cd.Val.tup{Bk.Quan.Q2{}, y, z}) == None{} : Maybe<&2, R.Ctor>}) -> {is_lab(y) == False{} : Bool}:
  Vc.val.at.f(0n, Bool, y, w => is_lab(w), _ => False{}, w => r => {R.K.view(Cd.Val.tup{Bk.Quan.Q2{}, w, z}) == None{} : Maybe<&2, R.Ctor>} -> {r == False{} : Bool},
    _ => _ => {==}, {==}, k => h0 => Ki.some.none(R.Ctor, {True{} == False{} : Bool}, R.Ctor{k, z}, h0))(h)

def nat.eq(a: Nat, b: Nat, h: R.True(Nat.is_eq(a, b))) -> {a == b : Nat}:
  Sk.eq.nat(a, b, h)

# an environment has as many values as symbols
def syms.len(e: List<&2, Dr.Sym>, +kd: List<&2, Cd.Def>, +r: D.Rho(), -xs: Cd.Val, h: R.Is(D.Syms.den(kd, r, e), xs)) -> {Vl.len(xs) == List.length(&2, Dr.Sym, e) : Nat}:
  match e:
    case Nil{}:
      Sy.is.use(Cd.Val.nil{}, z => {Vl.len(z) == 0n : Nat}, xs, h, {==})
    case Con{+s, +rest}:
      Sy.con.use(D.Sym.den(kd, r, s), D.Syms.den(kd, r, rest), z => {Vl.len(z) == 1n+List.length(&2, Dr.Sym, rest) : Nat}, xs, h,
        y => ys => a => b => Equal.cong(Nat, Nat, n => 1n+n, Vl.len(ys), List.length(&2, Dr.Sym, rest), syms.len(rest, kd, r, ys, b)))

# The run of K
# ------------

# K looks for a label at y, which is none
def mat.run(+x: R.Cx, +n: Nat, +a1: Cd.Atom, +b1: Cd.Atom, +a2: Cd.Atom, +b2: Cd.Atom, +i: Nat, +j: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +y: Cd.Val, +z: Cd.Val, +l: {Vl.len(xs) == i : Nat},
  +nl: {is_lab(y) == False{} : Bool}, +k: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{looks(a1, b1, a2, b2, i, j, h, m), Cd.Val.snoc(Cd.Val.snoc(xs, y), z), gs}} : Cd.Step}, f1: R.Fine(x, 1n+n), +f2: R.Fine(x, 2n+n)) -> R.Stuck(x):
  +X = Cd.Val.snoc(Cd.Val.snoc(xs, y), z)
  Se.with2.use(Cd.Atom.val(R.Cx.defs(x), X, a1), Cd.Atom.val(R.Cx.defs(x), X, b1), u => w => Cd.Step.next{Cd.State{Cd.Code.con{a2, b2, Cd.Code.mat{Cd.Atom.loc{i}, j, h, m}}, Cd.Val.snoc(X, Cd.Val.con{u, w}), gs}}, R.Cx.at(x, 1n+n), R.Stuck(x),
    Ru.at.next(x, n, Cd.State{looks(a1, b1, a2, b2, i, j, h, m), X, gs}, k), f1,
    u => w => _ => _ => k1 => Se.with2.use(Cd.Atom.val(R.Cx.defs(x), Cd.Val.snoc(X, Cd.Val.con{u, w}), a2), Cd.Atom.val(R.Cx.defs(x), Cd.Val.snoc(X, Cd.Val.con{u, w}), b2),
      u2 => w2 => Cd.Step.next{Cd.State{Cd.Code.mat{Cd.Atom.loc{i}, j, h, m}, Cd.Val.snoc(Cd.Val.snoc(X, Cd.Val.con{u, w}), Cd.Val.con{u2, w2}), gs}}, R.Cx.at(x, 2n+n), R.Stuck(x),
      Ru.at.next(x, 1n+n, Cd.State{Cd.Code.con{a2, b2, Cd.Code.mat{Cd.Atom.loc{i}, j, h, m}}, Cd.Val.snoc(X, Cd.Val.con{u, w}), gs}, k1), f2,
      u2 => w2 => _ => _ => k2 => (3n+n, Equal.trans(Cd.Step, R.Cx.at(x, 3n+n),
        Cd.Step.with(Cd.Val.at(Cd.Val.snoc(Cd.Val.snoc(X, Cd.Val.con{u, w}), Cd.Val.con{u2, w2}), i), v => Cd.Step.mat(v, j, h, m, Cd.Val.snoc(Cd.Val.snoc(X, Cd.Val.con{u, w}), Cd.Val.con{u2, w2}), gs)), Cd.Step.stuck{},
        Ru.at.next(x, 2n+n, Cd.State{Cd.Code.mat{Cd.Atom.loc{i}, j, h, m}, Cd.Val.snoc(Cd.Val.snoc(X, Cd.Val.con{u, w}), Cd.Val.con{u2, w2}), gs}, k2),
        (%Equal.sym(Maybe<&2, Cd.Val>, Cd.Val.at(Cd.Val.snoc(Cd.Val.snoc(X, Cd.Val.con{u, w}), Cd.Val.con{u2, w2}), i), Some{y},
            Vl.at.old(Cd.Val.snoc(X, Cd.Val.con{u, w}), i, Cd.Val.con{u2, w2}, y, Vl.at.old(X, i, Cd.Val.con{u, w}, y, Vl.at.old(Cd.Val.snoc(xs, y), i, z, y, Vl.at.new2(xs, y, i, l))))) :
          {Cd.Step.with(_, v => Cd.Step.mat(v, j, h, m, Cd.Val.snoc(Cd.Val.snoc(X, Cd.Val.con{u, w}), Cd.Val.con{u2, w2}), gs)) == Cd.Step.stuck{} : Cd.Step};
          mat.off(y, j, h, m, Cd.Val.snoc(Cd.Val.snoc(X, Cd.Val.con{u, w}), Cd.Val.con{u2, w2}), gs, nl))))))

def find.stuck.tup(q: Bk.Quan, +y: Cd.Val, +z: Cd.Val, +x: R.Cx, +n: Nat, +a1: Cd.Atom, +b1: Cd.Atom, +a2: Cd.Atom, +b2: Cd.Atom, +i: Nat, +j: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +l: {Vl.len(xs) == i : Nat},
  nv: {R.K.view(Cd.Val.tup{q, y, z}) == None{} : Maybe<&2, R.Ctor>}, k: {R.Cx.at(x, n) == Cd.Step.split(False{}, Cd.Val.tup{q, y, z}, looks(a1, b1, a2, b2, i, j, h, m), xs, gs) : Cd.Step}, f1: R.Fine(x, 1n+n), +f2: R.Fine(x, 2n+n)) -> R.Stuck(x):
  match q:
    case Bk.Quan.Q0{}: (n, k)
    case Bk.Quan.Q1{}: mat.run(x, n, a1, b1, a2, b2, i, j, h, m, xs, gs, y, z, l, view.q1(y, z, nv), k, f1, f2)
    case Bk.Quan.Q2{}: mat.run(x, n, a1, b1, a2, b2, i, j, h, m, xs, gs, y, z, l, view.q2(y, z, nv), k, f1, f2)

# the value v, which is no constructor, does not get through a split that looks for one
def find.stuck(v: Cd.Val, +x: R.Cx, +n: Nat, +a1: Cd.Atom, +b1: Cd.Atom, +a2: Cd.Atom, +b2: Cd.Atom, +i: Nat, +j: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +l: {Vl.len(xs) == i : Nat},
  nv: {R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, k: {R.Cx.at(x, n) == Cd.Step.split(False{}, v, looks(a1, b1, a2, b2, i, j, h, m), xs, gs) : Cd.Step}, f1: R.Fine(x, 1n+n), +f2: R.Fine(x, 2n+n)) -> R.Stuck(x):
  Vc.val.at.f(3n, Cd.Step, v, w => Cd.Step.split(False{}, w, looks(a1, b1, a2, b2, i, j, h, m), xs, gs), _ => Cd.Step.stuck{},
    w => r => {R.K.view(w) == None{} : Maybe<&2, R.Ctor>} -> {R.Cx.at(x, n) == r : Cd.Step} -> R.Fine(x, 1n+n) -> R.Stuck(x),
    _ => _ => k0 => _ => (n, k0), {==},
    q => y => z => nv0 => k0 => f10 => find.stuck.tup(q, y, z, x, n, a1, b1, a2, b2, i, j, h, m, xs, gs, l, nv0, k0, f10, f2))(nv, k, f1)

def split.stuck(+c2: Cd.Code, +e: List<&2, Dr.Sym>, +x: R.Cx, +r: D.Rho(), +n: Nat, +v: Cd.Val, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), w: R.True(Dr.Code.is_mat(c2, List.length(&2, Dr.Sym, e))),
  nv: {R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, k: {R.Cx.at(x, n) == Cd.Step.split(False{}, v, c2, xs, gs) : Cd.Step}, f1: R.Fine(x, 1n+n), f2: R.Fine(x, 2n+n)) -> R.Stuck(x):
  looks.use(c2, List.length(&2, Dr.Sym, e), c => @k: {R.Cx.at(x, n) == Cd.Step.split(False{}, v, c, xs, gs) : Cd.Step} -> R.Stuck(x), w,
    a1 => b1 => a2 => b2 => i => j => h => m => q => k => find.stuck(v, x, n, a1, b1, a2, b2, i, j, h, m, xs, gs,
      Equal.trans(Nat, Vl.len(xs), List.length(&2, Dr.Sym, e), i, syms.len(e, R.Cx.defs(x), r, xs, b), Equal.sym(Nat, i, List.length(&2, Dr.Sym, e), nat.eq(i, List.length(&2, Dr.Sym, e), q))), nv, k, f1, f2))(k)

# Functions and thunks
# --------------------

# a function is no constructor
def closure.view(nd: Dr.Node, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), -v: Cd.Val, h: R.Known(nd, R.Cx.env(x), env, r, v), c: {R.Node.is_closure(nd) == True{} : Bool}) -> {R.K.view(v) == None{} : Maybe<&2, R.Ctor>}:
  Vd.node.closure_or(nd, Bool, n0 => R.Node.is_closure(n0), _ => False{},
    n0 => b0 => R.Known(n0, R.Cx.env(x), env, r, v) -> {b0 == True{} : Bool} -> {R.K.view(v) == None{} : Maybe<&2, R.Ctor>},
    _ => _ => c0 => K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c0), {==},
    d => f => vs => h0 => _ => Vk.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.fun{d, f, z}, w => {R.K.view(w) == None{} : Maybe<&2, R.Ctor>}, v, h0, ys => p => {==}),
    j => d => a => h0 => _ => Vk.map.use(D.Sym.den(R.Cx.defs(x), r, a), z => Cd.Val.pap{j, d, z}, w => {R.K.view(w) == None{} : Maybe<&2, R.Ctor>}, v, h0, ys => p => {==}),
    f => vs => h0 => _ => Vk.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.exp{f, z}, w => {R.K.view(w) == None{} : Maybe<&2, R.Ctor>}, v, h0, ys => p => {==}))(h, c)

# Dr.St.norm of a name whose value is no constructor
def norm.none(~limits: Cfg.Limits, +e0: Dr.Ent, +i: Nat, +u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{u, fs, t, o}, x, env, r, n), +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v),
  +ke: R.EntOk(e0, x, i, env, r, v), +nv: {R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, sk: R.Stuck(x)) -> R.Act.is(Dr.St.norm(~limits, e0, Dr.St{u, fs, t, o}, i), x, env):
  Ac.use.ok(~limits, e0, Dr.St{u, fs, t, o}, i, a => Dr.Act.bind{Dr.Bind.norm{a}, Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent.with(e0, Dr.Node.norm{Fl.Atom.loc{Dr.Tab.vals(t)}}))))}, x, env, r, n, h, (v, g),
    a => q => Lo.place.use(e0, a, x, i, env, r, v, R.Act.is(Dr.Act.bind{Dr.Bind.norm{a}, Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent.with(e0, Dr.Node.norm{Fl.Atom.loc{Dr.Tab.vals(t)}}))))}, x, env), ke, q,
      w => p => d => tt => ((%Lo.ran.norm(a, env, w, p, tt) : R.Ran.is(_, x, Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent.with(e0, Dr.Node.norm{Fl.Atom.loc{Dr.Tab.vals(t)}})))));
          No.norm.ran(Fl.Val.norm(w), env, x, Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent.with(e0, Dr.Node.norm{Fl.Atom.loc{Dr.Tab.vals(t)}})))), v, V.val.norm(R.Cx.env(x), w, v, d), _ => sk,
            y => ny => Ki.sig.use(R.Ctor, c => {R.K.view(v) == Some{c} : Maybe<&2, R.Ctor>}, R.Right(Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent.with(e0, Dr.Node.norm{Fl.Atom.loc{Dr.Tab.vals(t)}})))), x, Fl.Val.snoc(env, y)),
              Rf.norm.view(y, R.Cx.env(x), v, ny), c => e => Ki.none.some(R.Ctor, R.Right(Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent.with(e0, Dr.Node.norm{Fl.Atom.loc{Dr.Tab.vals(t)}})))), x, Fl.Val.snoc(env, y)), c,
                Equal.trans(Maybe<&2, R.Ctor>, None{}, R.K.view(v), Some{c}, Equal.sym(Maybe<&2, R.Ctor>, R.K.view(v), None{}, nv), e))))),
        Ru.ever.none(x))))

# clo: whether the entry has a function or a thunk
def norm.if(~limits: Cfg.Limits, clo: Bool, +e0: Dr.Ent, +i: Nat, +u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{u, fs, t, o}, x, env, r, n), +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v),
  +ke: R.EntOk(e0, x, i, env, r, v), +c: {R.Node.is_closure(Dr.Ent.node(e0)) == clo : Bool}, f: {R.K.view(v) == None{} : Maybe<&2, R.Ctor>} -> R.Stuck(x)) -> R.Act.is(Dr.St.norm(~limits, e0, Dr.St{u, fs, t, o}, i), x, env):
  match clo:
    case False{}:
      No.norm.ok(~limits, e0, i, u, fs, t, o, x, env, r, n, h, St.tab.of(u, fs, t, o, x, env, r, n, h), v, g, ke, c, f)
    case True{}:
      norm.none(~limits, e0, i, u, fs, t, o, x, env, r, n, h, v, g, ke, closure.view(Dr.Ent.node(e0), x, env, r, v, En.ent.known(e0, x, i, env, r, v, ke), c),
        f(closure.view(Dr.Ent.node(e0), x, env, r, v, En.ent.known(e0, x, i, env, r, v, ke), c)))
