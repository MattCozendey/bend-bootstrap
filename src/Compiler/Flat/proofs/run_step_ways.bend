# flat: the matches on a label
# ============================
#
# K goes one of two ways. A match on a constant is decided when the code is written.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/run_kit.bend as Kt
import ../../Drive/proofs/val_spec.bend as V
import ../../Drive/proofs/step_kind.bend as Fo
import ../../Drive/proofs/tab_kit.bend as Tk
import ../impl.bend as Fa
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_env.bend as Re
import ./run_code.bend as C
import ./run_step_env.bend as Se
import ./run_step_kit.bend as Sk
import ./run_step_ends.bend as En
import ./run_step_op.bend as Op
import ./run_step_bind.bend as Bi
import ./run_step_tests.bend as Te
import ../../Flow/proofs/view.bend as Fv
import ../../Code/proofs/view.bend as Cv

# Labels
# ------

def is_lab(f: Fo.Form) -> Bool:
  match f:
    case Fo.Form.lab{}:
      True{}
    case _:
      False{}

# the value u of the block and y of K are one label, or none of them is one
def Labs(-u: Fl.Val, -y: Cd.Val) -> Data:
  N.Alt(Sigma<&2, &2, List<&2, Word(8n)>, j => R.P2({u == Fl.Val.lab{j} : Fl.Val}, {y == Cd.Val.lab{j} : Cd.Val})>, R.P2({is_lab(Fo.flow.form(u)) == False{} : Bool}, {is_lab(Fo.form(y)) == False{} : Bool}))

def labs(u: Fl.Val, +E: D.Env, +y: Cd.Val, +d: R.Is(D.Val.den(E, u), y)) -> Labs(u, y):
  match u:
    case Fl.Val.lab{+j}:
      (True{}, (j, ({==}, Equal.sym(Cd.Val, Cd.Val.lab{j}, y, Tk.some.inj(Cd.Val, Cd.Val.lab{j}, y, d)))))
    case Fl.Val.rfl{}:
      (False{}, ({==}, Equal.cong(Fo.Form, Bool, f => is_lab(f), Fo.form(y), Fo.flow.form(Fl.Val.rfl{}), Fo.kind(Fl.Val.rfl{}, E, y, d))))
    case Fl.Val.opq{}:
      (False{}, ({==}, Equal.cong(Fo.Form, Bool, f => is_lab(f), Fo.form(y), Fo.flow.form(Fl.Val.opq{}), Fo.kind(Fl.Val.opq{}, E, y, d))))
    case Fl.Val.tup{+q, +a, +b}:
      (False{}, ({==}, Equal.cong(Fo.Form, Bool, f => is_lab(f), Fo.form(y), Fo.flow.form(Fl.Val.tup{q, a, b}), Fo.kind(Fl.Val.tup{q, a, b}, E, y, d))))
    case Fl.Val.ctor{+k, +ws}:
      (False{}, ({==}, Equal.cong(Fo.Form, Bool, f => is_lab(f), Fo.form(y), Fo.flow.form(Fl.Val.ctor{k, ws}), Fo.kind(Fl.Val.ctor{k, ws}, E, y, d))))
    case Fl.Val.nat{+n}:
      (False{}, ({==}, Equal.cong(Fo.Form, Bool, f => is_lab(f), Fo.form(y), Fo.flow.form(Fl.Val.nat{n}), Fo.kind(Fl.Val.nat{n}, E, y, d))))
    case Fl.Val.u32{+w}:
      (False{}, ({==}, Equal.cong(Fo.Form, Bool, f => is_lab(f), Fo.form(y), Fo.flow.form(Fl.Val.u32{w}), Fo.kind(Fl.Val.u32{w}, E, y, d))))
    case Fl.Val.word{+n, +w}:
      (False{}, ({==}, Equal.cong(Fo.Form, Bool, f => is_lab(f), Fo.form(y), Fo.flow.form(Fl.Val.word{n, w}), Fo.kind(Fl.Val.word{n, w}, E, y, d))))
    case Fl.Val.odd{+k}:
      (False{}, ({==}, Equal.cong(Fo.Form, Bool, f => is_lab(f), Fo.form(y), Fo.flow.form(Fl.Val.odd{k}), Fo.kind(Fl.Val.odd{k}, E, y, d))))
    case Fl.Val.fun{+f, +ws}:
      (False{}, ({==}, Equal.cong(Fo.Form, Bool, f => is_lab(f), Fo.form(y), Fo.flow.form(Fl.Val.fun{f, ws}), Fo.kind(Fl.Val.fun{f, ws}, E, y, d))))
    case Fl.Val.exp{+f, +ws}:
      (False{}, ({==}, Equal.cong(Fo.Form, Bool, f => is_lab(f), Fo.form(y), Fo.flow.form(Fl.Val.exp{f, ws}), Fo.kind(Fl.Val.exp{f, ws}, E, y, d))))
    case Fl.Val.nil{}:
      (False{}, ({==}, Equal.cong(Fo.Form, Bool, f => is_lab(f), Fo.form(y), Fo.flow.form(Fl.Val.nil{}), Fo.kind(Fl.Val.nil{}, E, y, d))))
    case Fl.Val.con{+a, +b}:
      (False{}, ({==}, Equal.cong(Fo.Form, Bool, f => is_lab(f), Fo.form(y), Fo.flow.form(Fl.Val.con{a, b}), Fo.kind(Fl.Val.con{a, b}, E, y, d))))

def flow.none(u: Fl.Val, -k: List<&2, Word(8n)>, -hc: Fl.Code, -mc: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>, h: {is_lab(Fo.flow.form(u)) == False{} : Bool}) -> {Fl.Step.mat(u, k, hc, mc, env, fs) == Fl.Step.stuck{} : Fl.Step}:
  Fv.val.at.f(0n, Data, u,
    it => {Fl.Step.mat(it, k, hc, mc, env, fs) == Fl.Step.stuck{} : Fl.Step},
    _ => {Fl.Step.stuck{} == Fl.Step.stuck{} : Fl.Step},
    it => result => @h: {is_lab(Fo.flow.form(it)) == False{} : Bool} -> result,
    _ => h => {==}, {==},
    +j => h => Tk.ft({Fl.Step.mat(Fl.Val.lab{j}, k, hc, mc, env, fs) == Fl.Step.stuck{} : Fl.Step}, h))(h)

def k.none(y: Cd.Val, -k: List<&2, Word(8n)>, -h1: Cd.Code, -m1: Cd.Code, -xs: Cd.Val, -kf: List<&2, Cd.Frame>, h: {is_lab(Fo.form(y)) == False{} : Bool}) -> {Cd.Step.mat(y, k, h1, m1, xs, kf) == Cd.Step.stuck{} : Cd.Step}:
  Cv.val.at.f(0n, Data, y,
    it => {Cd.Step.mat(it, k, h1, m1, xs, kf) == Cd.Step.stuck{} : Cd.Step},
    _ => {Cd.Step.stuck{} == Cd.Step.stuck{} : Cd.Step},
    it => result => @h: {is_lab(Fo.form(it)) == False{} : Bool} -> result,
    _ => h => {==}, {==},
    +j => h => Tk.ft({Cd.Step.mat(Cd.Val.lab{j}, k, h1, m1, xs, kf) == Cd.Step.stuck{} : Cd.Step}, h))(h)

def mat.step(+a: Fl.Atom, +k: List<&2, Word(8n)>, -hc: Fl.Code, -mc: Fl.Code, +env: Fl.Val, -fs: List<&2, Fl.Frame>, -bs: List<&2, Fl.Block>, +u: Fl.Val, +e: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, t: R.True(Fl.Val.is_term(u))) ->
  {Fl.State.step(bs, Fl.State{Fl.Code.mat{a, k, hc, mc}, env, fs}) == Fl.Step.mat(u, k, hc, mc, env, fs) : Fl.Step}:
  %Equal.sym(Bool, Fl.Atom.is_term(env, a), True{}, Op.atom.fine(a, env, u, e, t)) :
    {Fl.State.step.if(_, bs, Fl.State{Fl.Code.mat{a, k, hc, mc}, env, fs}) == Fl.Step.mat(u, k, hc, mc, env, fs) : Fl.Step}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, e) :
    {Fl.Step.with(_, v => Fl.Step.mat(v, k, hc, mc, env, fs)) == Fl.Step.mat(u, k, hc, mc, env, fs) : Fl.Step}
  {==}

# The instruction mat
# -------------------

# there is code for the way b of a match on k: the atom is no constant, or it is a label
# that goes this way
def Way(a: Fl.Atom, -k: List<&2, Word(8n)>, -b: Bool) -> Data:
  match a:
    case Fl.Atom.loc{_}:
      Unit
    case Fl.Atom.imm{Fl.Val.lab{j}}:
      {Sd.Name.is_eq(j, k) == b : Bool}
    case Fl.Atom.imm{_}:
      Empty

# where K goes from the label j
def next.of(b: Bool, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, +x: R.Cx, +n0: Nat, -env: Fl.Val, -fs: List<&2, Fl.Frame>, +m: Nat, +sk: Cd.State, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)),
  e: {R.Cx.at(x, m) == Cd.Step.next{sk} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), s: {Fl.Val.length(env) == n : Nat}, +b0: N.Below(R.Cx.env(x), g, fs, kf), eb: {Sd.Name.is_eq(j, k) == b : Bool},
  st: {Cd.State.step(R.Cx.defs(x), sk) == Cd.Step.mat(Cd.Val.lab{j}, k, h1, m1, xs, kf) : Cd.Step}) -> R.Data.if(b, C.Here(h1, ls, n, g, x, n0, env, fs), C.Here(m1, ls, n, g, x, n0, env, fs)):
  match b:
    case True{}:
      Bi.here.next(h1, ls, n, g, x, n0, env, fs, m, sk, xs, kf, l, e, (%eb : {Cd.State.step(R.Cx.defs(x), sk) == Cd.Step.pick(_, h1, m1, xs, kf) : Cd.Step}; st), i, s, b0)
    case False{}:
      Bi.here.next(m1, ls, n, g, x, n0, env, fs, m, sk, xs, kf, l, e, (%eb : {Cd.State.step(R.Cx.defs(x), sk) == Cd.Step.pick(_, h1, m1, xs, kf) : Cd.Step}; st), i, s, b0)

# the block has the label j at run time
def mat.lab(b: Bool, -F: Type, facts: F, +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +t: Nat, +j: List<&2, Word(8n)>, +p: Fs.Prog, +x: R.Cx, -ls: List<&2, Ps.Lv>, -n: Nat, +g: Bool, -n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +eb: {Sd.Name.is_eq(j, k) == b : Bool},
  fl: @+bs: List<&2, Fl.Block> -> {Fl.State.step(bs, Fl.State{Fl.Code.mat{Fl.Atom.loc{t}, k, hc, mc}, env, fs}) == Fl.Step.mat(Fl.Val.lab{j}, k, hc, mc, env, fs) : Fl.Step},
  hr: R.Data.if(b, C.Here(h1, ls, n, g, x, n0, env, fs), C.Here(m1, ls, n, g, x, n0, env, fs)),
  kh: @facts: F -> @here: C.Here(h1, ls, n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{hc, env, fs}),
  km: @facts: F -> @here: C.Here(m1, ls, n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env, fs})) -> N.Runs(p, x, n0, q, Fl.State{Fa.Code.or(hc, mc, ch => cm => Fl.Code.mat{Fl.Atom.loc{t}, k, ch, cm}), env, fs}):
  match b:
    case True{}:
      +h = {kh(facts)(hr) : N.Runs(p, x, n0, q, Fl.State{hc, env, fs})}
      Sk.or.first(hc, mc, ch => cm => Fl.Code.mat{Fl.Atom.loc{t}, k, ch, cm}, p, x, n0, q, env, fs, env, fs, h, Sk.quiet(p, x, n0, q, Fl.State{Fl.Code.mat{Fl.Atom.loc{t}, k, hc, mc}, env, fs}, Fl.State{hc, env, fs},
        (%eb : {Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.mat{Fl.Atom.loc{t}, k, hc, mc}, env, fs}) == Fl.Step.pick(_, hc, mc, env, fs) : Fl.Step}; fl(Fs.Prog.blocks(p))), {==}, {==}, h), z => z)
    case False{}:
      +h = {km(facts)(hr) : N.Runs(p, x, n0, q, Fl.State{mc, env, fs})}
      Sk.or.second(hc, mc, ch => cm => Fl.Code.mat{Fl.Atom.loc{t}, k, ch, cm}, p, x, n0, q, env, fs, env, fs, h, Sk.quiet(p, x, n0, q, Fl.State{Fl.Code.mat{Fl.Atom.loc{t}, k, hc, mc}, env, fs}, Fl.State{mc, env, fs},
        (%eb : {Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.mat{Fl.Atom.loc{t}, k, hc, mc}, env, fs}) == Fl.Step.pick(_, hc, mc, env, fs) : Fl.Step}; fl(Fs.Prog.blocks(p))), {==}, {==}, h), z => z)

# the block has the value u at run time
def mat.val(-F: Type, facts: F, +a: Cd.Atom, +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +t: Nat, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)),
  +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.mat{a, k, h1, m1}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, +b0: N.Below(R.Cx.env(x), g, fs, kf), +y: Cd.Val, +u: Fl.Val, +e2: {Fl.Atom.val(env, Fl.Atom.loc{t}) == Some{u} : Maybe<&2, Fl.Val>}, +tu: R.True(Fl.Val.is_term(u)), +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.mat{a, k, h1, m1}, xs, kf}) == Cd.Step.mat(y, k, h1, m1, xs, kf) : Cd.Step}, h: Labs(u, y),
  kh: @facts: F -> @here: C.Here(h1, ls, n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{hc, env, fs}),
  km: @facts: F -> @here: C.Here(m1, ls, n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env, fs})) -> N.Runs(p, x, n0, q, Fl.State{Fa.Code.or(hc, mc, ch => cm => Fl.Code.mat{Fl.Atom.loc{t}, k, ch, cm}), env, fs}):
  match h:
    case Tuple{True{}, Tuple{+j, Tuple{+eu, +ey}}}:
      mat.lab(Sd.Name.is_eq(j, k), F, facts, k, h1, m1, hc, mc, t, j, p, x, ls, n, g, n0, q, env, fs, {==}, bs => (%eu : {Fl.State.step(bs, Fl.State{Fl.Code.mat{Fl.Atom.loc{t}, k, hc, mc}, env, fs}) == Fl.Step.mat(_, k, hc, mc, env, fs) : Fl.Step}; mat.step(Fl.Atom.loc{t}, k, hc, mc, env, fs, bs, u, e2, tu)),
        next.of(Sd.Name.is_eq(j, k), j, k, h1, m1, ls, n, g, x, n0, env, fs, m, Cd.State{Cd.Code.mat{a, k, h1, m1}, xs, kf}, xs, kf, l, e, i, s, b0, {==}, (%ey : {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.mat{a, k, h1, m1}, xs, kf}) == Cd.Step.mat(_, k, h1, m1, xs, kf) : Cd.Step}; st)), kh, km)
    case Tuple{False{}, Tuple{eu, ey}}:
      +stk = {(Sk.stuck.now(x, m, Cd.State{Cd.Code.mat{a, k, h1, m1}, xs, kf}, e, Equal.trans(Cd.Step, Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.mat{a, k, h1, m1}, xs, kf}), Cd.Step.mat(y, k, h1, m1, xs, kf), Cd.Step.stuck{}, st, k.none(y, k, h1, m1, xs, kf, ey))), Kt.stands.of(x, g, fs, kf, b0, Kt.made.now(x, m, Cd.Code.mat{a, k, h1, m1}, xs, kf, e))) : N.Halts(x, fs)}
      Sk.or.stuck(hc, mc, ch => cm => Fl.Code.mat{Fl.Atom.loc{t}, k, ch, cm}, p, x, n0, q, env, fs, stk, Kt.end(p, x, n0, q, Fl.State{Fl.Code.mat{Fl.Atom.loc{t}, k, hc, mc}, env, fs},
        (Equal.trans(Fl.Step, Fl.State.step(Nil{}, Fl.State{Fl.Code.mat{Fl.Atom.loc{t}, k, hc, mc}, env, fs}), Fl.Step.mat(u, k, hc, mc, env, fs), Fl.Step.stuck{}, mat.step(Fl.Atom.loc{t}, k, hc, mc, env, fs, Nil{}, u, e2, tu), flow.none(u, k, hc, mc, env, fs, eu)), stk)))

def mat.loc(-F: Type, facts: F, +a: Cd.Atom, +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +t: Nat, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)),
  +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.mat{a, k, h1, m1}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, +b0: N.Below(R.Cx.env(x), g, fs, kf), +y: Cd.Val, +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.mat{a, k, h1, m1}, xs, kf}) == Cd.Step.mat(y, k, h1, m1, xs, kf) : Cd.Step}, h: Sigma<&2, &2, Fl.Val, u => R.P3({Fl.Atom.val(env, Fl.Atom.loc{t}) == Some{u} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), u), y), R.True(Fl.Val.is_term(u)))>,
  kh: @facts: F -> @here: C.Here(h1, ls, n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{hc, env, fs}),
  km: @facts: F -> @here: C.Here(m1, ls, n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env, fs})) -> N.Runs(p, x, n0, q, Fl.State{Fa.Code.or(hc, mc, ch => cm => Fl.Code.mat{Fl.Atom.loc{t}, k, ch, cm}), env, fs}):
  match h:
    case Tuple{+u, Tuple{e2, Tuple{d1, tu}}}:
      mat.val(F, facts, a, k, h1, m1, hc, mc, t, p, x, ls, n, g, n0, q, env, fs, m, xs, kf, l, e, i, s, b0, y, u, e2, tu, st, labs(u, R.Cx.env(x), y, d1), kh, km)

# the constant is the label j
def imm.lab(b: Bool, -F: Type, facts: F, -h1: Cd.Code, -m1: Cd.Code, -hc: Fl.Code, -mc: Fl.Code, -p: Fs.Prog, -x: R.Cx, -ls: List<&2, Ps.Lv>, -n: Nat, +g: Bool, -n0: Nat, -q: Nat, -env: Fl.Val, -fs: List<&2, Fl.Frame>, -v: Bool, eb: {v == b : Bool},
  hr: R.Data.if(b, C.Here(h1, ls, n, g, x, n0, env, fs), C.Here(m1, ls, n, g, x, n0, env, fs)), kh: @facts: F -> @lo: {v == True{} : Bool} -> @here: C.Here(h1, ls, n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{hc, env, fs}),
  km: @facts: F -> @lo: {v == False{} : Bool} -> @here: C.Here(m1, ls, n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env, fs})) -> N.Runs(p, x, n0, q, Fl.State{C.Code.if(b, z => hc, z => mc), env, fs}):
  match b:
    case True{}:
      kh(facts)(eb)(hr)
    case False{}:
      km(facts)(eb)(hr)

# the constant is no label
def imm.none(+v: Fl.Val, +a: Cd.Atom, +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, -p: Fs.Prog, +x: R.Cx, -n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.mat{a, k, h1, m1}, xs, kf}} : Cd.Step}, +g: Bool, +b0: N.Below(R.Cx.env(x), g, fs, kf), +y: Cd.Val,
  st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.mat{a, k, h1, m1}, xs, kf}) == Cd.Step.mat(y, k, h1, m1, xs, kf) : Cd.Step}, d: R.Is(D.Val.den(R.Cx.env(x), v), y), nl: {is_lab(Fo.flow.form(v)) == False{} : Bool}) -> N.Runs(p, x, n0, q, Fl.State{Fl.Code.stuck{}, env, fs}):
  Sk.stuck.runs(p, x, n0, q, env, fs, (Sk.stuck.now(x, m, Cd.State{Cd.Code.mat{a, k, h1, m1}, xs, kf}, e, Equal.trans(Cd.Step, Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.mat{a, k, h1, m1}, xs, kf}), Cd.Step.mat(y, k, h1, m1, xs, kf), Cd.Step.stuck{}, st,
    k.none(y, k, h1, m1, xs, kf, Equal.trans(Bool, is_lab(Fo.form(y)), is_lab(Fo.flow.form(v)), False{}, Equal.cong(Fo.Form, Bool, f => is_lab(f), Fo.form(y), Fo.flow.form(v), Fo.kind(v, R.Cx.env(x), y, d)), nl)))), Kt.stands.of(x, g, fs, kf, b0, Kt.made.now(x, m, Cd.Code.mat{a, k, h1, m1}, xs, kf, e))))

def mat.at(at: Fl.Atom, -F: Type, facts: F, +a: Cd.Atom, +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)),
  +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.mat{a, k, h1, m1}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, +b0: N.Below(R.Cx.env(x), g, fs, kf), +y: Cd.Val, +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.mat{a, k, h1, m1}, xs, kf}) == Cd.Step.mat(y, k, h1, m1, xs, kf) : Cd.Step}, +i1: Re.At.is(at, R.Cx.env(x), env, y), t1: Bi.IsTerm(y),
  kh: @facts: F -> @lo: Way(at, k, True{}) -> @here: C.Here(h1, ls, n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{hc, env, fs}),
  km: @facts: F -> @lo: Way(at, k, False{}) -> @here: C.Here(m1, ls, n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env, fs})) -> N.Runs(p, x, n0, q, Fl.State{C.Mat.code(at, k, z => hc, z => mc), env, fs}):
  match at:
    case Fl.Atom.loc{+t}:
      mat.loc(F, facts, a, k, h1, m1, hc, mc, t, p, x, ls, n, g, n0, q, env, fs, m, xs, kf, l, e, i, s, b0, y, st, Op.term.val(Fl.Atom.loc{t}, R.Cx.env(x), env, y, i1, t1), f => kh(f)(Unit{}), f => km(f)(Unit{}))
    case Fl.Atom.imm{Fl.Val.lab{+j}}:
      imm.lab(Sd.Name.is_eq(j, k), F, facts, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, Sd.Name.is_eq(j, k), {==},
        next.of(Sd.Name.is_eq(j, k), j, k, h1, m1, ls, n, g, x, n0, env, fs, m, Cd.State{Cd.Code.mat{a, k, h1, m1}, xs, kf}, xs, kf, l, e, i, s, b0, {==}, (%Equal.sym(Cd.Val, Cd.Val.lab{j}, y, Tk.some.inj(Cd.Val, Cd.Val.lab{j}, y, Te.imm.den(R.Cx.env(x), Fl.Val.lab{j}, y, env, i1))) : {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.mat{a, k, h1, m1}, xs, kf}) == Cd.Step.mat(_, k, h1, m1, xs, kf) : Cd.Step}; st)), kh, km)
    case Fl.Atom.imm{Fl.Val.rfl{}}:
      imm.none(Fl.Val.rfl{}, a, k, h1, m1, p, x, n0, q, env, fs, m, xs, kf, e, g, b0, y, st, Te.imm.den(R.Cx.env(x), Fl.Val.rfl{}, y, env, i1), {==})
    case Fl.Atom.imm{Fl.Val.opq{}}:
      imm.none(Fl.Val.opq{}, a, k, h1, m1, p, x, n0, q, env, fs, m, xs, kf, e, g, b0, y, st, Te.imm.den(R.Cx.env(x), Fl.Val.opq{}, y, env, i1), {==})
    case Fl.Atom.imm{Fl.Val.tup{+q0, +a0, +b}}:
      imm.none(Fl.Val.tup{q0, a0, b}, a, k, h1, m1, p, x, n0, q, env, fs, m, xs, kf, e, g, b0, y, st, Te.imm.den(R.Cx.env(x), Fl.Val.tup{q0, a0, b}, y, env, i1), {==})
    case Fl.Atom.imm{Fl.Val.ctor{+k0, +ws}}:
      imm.none(Fl.Val.ctor{k0, ws}, a, k, h1, m1, p, x, n0, q, env, fs, m, xs, kf, e, g, b0, y, st, Te.imm.den(R.Cx.env(x), Fl.Val.ctor{k0, ws}, y, env, i1), {==})
    case Fl.Atom.imm{Fl.Val.nat{+n1}}:
      imm.none(Fl.Val.nat{n1}, a, k, h1, m1, p, x, n0, q, env, fs, m, xs, kf, e, g, b0, y, st, Te.imm.den(R.Cx.env(x), Fl.Val.nat{n1}, y, env, i1), {==})
    case Fl.Atom.imm{Fl.Val.u32{+w}}:
      imm.none(Fl.Val.u32{w}, a, k, h1, m1, p, x, n0, q, env, fs, m, xs, kf, e, g, b0, y, st, Te.imm.den(R.Cx.env(x), Fl.Val.u32{w}, y, env, i1), {==})
    case Fl.Atom.imm{Fl.Val.word{+n1, +w}}:
      imm.none(Fl.Val.word{n1, w}, a, k, h1, m1, p, x, n0, q, env, fs, m, xs, kf, e, g, b0, y, st, Te.imm.den(R.Cx.env(x), Fl.Val.word{n1, w}, y, env, i1), {==})
    case Fl.Atom.imm{Fl.Val.odd{+k0}}:
      imm.none(Fl.Val.odd{k0}, a, k, h1, m1, p, x, n0, q, env, fs, m, xs, kf, e, g, b0, y, st, Te.imm.den(R.Cx.env(x), Fl.Val.odd{k0}, y, env, i1), {==})
    case Fl.Atom.imm{Fl.Val.fun{+f0, +ws}}:
      imm.none(Fl.Val.fun{f0, ws}, a, k, h1, m1, p, x, n0, q, env, fs, m, xs, kf, e, g, b0, y, st, Te.imm.den(R.Cx.env(x), Fl.Val.fun{f0, ws}, y, env, i1), {==})
    case Fl.Atom.imm{Fl.Val.exp{+f0, +ws}}:
      imm.none(Fl.Val.exp{f0, ws}, a, k, h1, m1, p, x, n0, q, env, fs, m, xs, kf, e, g, b0, y, st, Te.imm.den(R.Cx.env(x), Fl.Val.exp{f0, ws}, y, env, i1), {==})
    case Fl.Atom.imm{Fl.Val.nil{}}:
      imm.none(Fl.Val.nil{}, a, k, h1, m1, p, x, n0, q, env, fs, m, xs, kf, e, g, b0, y, st, Te.imm.den(R.Cx.env(x), Fl.Val.nil{}, y, env, i1), {==})
    case Fl.Atom.imm{Fl.Val.con{+a0, +b}}:
      imm.none(Fl.Val.con{a0, b}, a, k, h1, m1, p, x, n0, q, env, fs, m, xs, kf, e, g, b0, y, st, Te.imm.den(R.Cx.env(x), Fl.Val.con{a0, b}, y, env, i1), {==})

# LEMMA
def mat.right(-F: Type, facts: F, +a: Cd.Atom, +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, +ka: R.True(K.Sh.is_term(K.Atom.sh(a, R.Cx.defs(x), Re.Lvs.shs(ls)))), +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, hr: C.Here(Cd.Code.mat{a, k, h1, m1}, ls, n, g, x, n0, env, fs),
  kh: @facts: F -> @lo: Way(C.Atom.at(ls, a), k, True{}) -> @here: C.Here(h1, ls, n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{hc, env, fs}),
  km: @facts: F -> @lo: Way(C.Atom.at(ls, a), k, False{}) -> @here: C.Here(m1, ls, n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env, fs})) -> N.Runs(p, x, n0, q, Fl.State{C.Mat.code(C.Atom.at(ls, a), k, z => hc, z => mc), env, fs}):
  En.here.use(Cd.Code.mat{a, k, h1, m1}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{C.Mat.code(C.Atom.at(ls, a), k, z => hc, z => mc), env, fs}), hr, m => xs => kf => l => e => i => s => b0 =>
    Bi.term.use(Cd.Atom.val(R.Cx.defs(x), xs, a), C.Atom.at(ls, a), R.Cx.env(x), env, N.Runs(p, x, n0, q, Fl.State{C.Mat.code(C.Atom.at(ls, a), k, z => hc, z => mc), env, fs}), Se.atom.term(a, ls, xs, R.Cx.env(x), env, i, ka), y => e1 => i1 => t1 =>
      mat.at(C.Atom.at(ls, a), F, facts, a, k, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, xs, kf, l, e, i, s, b0, y, Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z => Cd.Step.with(z, w => Cd.Step.mat(w, k, h1, m1, xs, kf)), Cd.Atom.val(R.Cx.defs(x), xs, a), Some{y}, e1), i1, t1, kh, km)))
