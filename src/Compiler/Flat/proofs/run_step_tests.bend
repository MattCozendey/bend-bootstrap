# flat: the tests
# ===============
#
# K goes on with the same values, or it is stuck. A test of a constant is decided when the
# code is written.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/run_kit.bend as Kt
import ../../Drive/proofs/val_spec.bend as V
import ../../Drive/proofs/code_rfl.bend as Cr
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
import ./run_step_apart.bend as Ap
import ../../../Shared/proofs/kit.bend as K1

# The code f(c2) of a test
# ------------------------

# there is code after the test: the atom is no constant, or the test ok passes it
def Passes(a: Fl.Atom, -ok: Fl.Val -> Bool) -> Data:
  match a:
    case Fl.Atom.loc{_}:
      Unit
    case Fl.Atom.imm{v}:
      K1.Yes(ok(v))

# the block tests its value at run time. b: whether the test passes
def test.loc(b: Bool, f: Fl.Code -> Fl.Code, +d: Cd.Code, +c2: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +sk: Cd.State, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: K1.Yes(Nat.is_le(n0, m)),
  e: {R.Cx.at(x, m) == Cd.Step.next{sk} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), s: {Fl.Val.length(env) == n : Nat}, b0: N.Below(R.Cx.env(x), g, fs, kf), st: {R.step.defs(x, sk) == Cd.Step.if(b, Cd.State{d, xs, kf}) : Cd.Step},
  w: {0n == Fs.State.words(Fl.State{f(c2), env, fs}) : Nat}, fl: @+bs: List<&2, Fl.Block> -> {Fl.State.step(bs, Fl.State{f(c2), env, fs}) == Fl.Step.if(b, Fl.State{c2, env, fs}) : Fl.Step},
  en: @h: K1.P2({Fl.State.step(Nil{}, Fl.State{f(c2), env, fs}) == Fl.Step.stuck{} : Fl.Step}, R.Stuck(x)) -> N.End.right(Fl.State{f(c2), env, fs}, x, n0, q),
  k: @here: C.Here(d, ls, n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env, fs})) -> N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, f), env, fs}):
  match b:
    case True{}:
      +h = {k(Bi.here.next(d, ls, n, g, x, n0, env, fs, m, sk, xs, kf, l, e, st, i, s, b0)) : N.Runs(p, x, n0, q, Fl.State{c2, env, fs})}
      Sk.with.runs(c2, f, p, x, n0, q, env, fs, env, fs, h, Sk.quiet(p, x, n0, q, Fl.State{f(c2), env, fs}, Fl.State{c2, env, fs}, fl(Fs.Prog.blocks(p)), w, h))
    case False{}:
      +stk = {Sk.stuck.now(x, m, sk, e, st) : R.Stuck(x)}
      Sk.with.stuck(c2, f, p, x, n0, q, env, fs, stk, Kt.end(p, x, n0, q, Fl.State{f(c2), env, fs}, en((fl(Nil{}), stk))))

# the test of a constant
def test.imm(b: Bool, +d: Cd.Code, -c2: Fl.Code, -p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +sk: Cd.State, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: K1.Yes(Nat.is_le(n0, m)),
  e: {R.Cx.at(x, m) == Cd.Step.next{sk} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), s: {Fl.Val.length(env) == n : Nat}, b0: N.Below(R.Cx.env(x), g, fs, kf), st: {R.step.defs(x, sk) == Cd.Step.if(b, Cd.State{d, xs, kf}) : Cd.Step},
  k: @lo: K1.Yes(b) -> @here: C.Here(d, ls, n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env, fs})) -> N.Runs(p, x, n0, q, Fl.State{C.Code.if(b, z => c2, z => Fl.Code.stuck{}), env, fs}):
  match b:
    case True{}:
      k({==})(Bi.here.next(d, ls, n, g, x, n0, env, fs, m, sk, xs, kf, l, e, st, i, s, b0))
    case False{}:
      Sk.stuck.runs(p, x, n0, q, env, fs, Sk.stuck.now(x, m, sk, e, st))

# a constant and its value
def imm.den(+E: D.Env, +v: Fl.Val, +y: Cd.Val, -env: Fl.Val, i: Re.At.is(Fl.Atom.imm{v}, E, env, y)) -> R.Is(D.Val.den(E, v), y):
  match i:
    case Tuple{d, _}:
      V.val.imm(E, v, y, d)

# The instructions
# ----------------

# what K does, by the value u of the block
def data.k(+a: Cd.Atom, +d: Cd.Code, +x: R.Cx, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, +y: Cd.Val, +u: Fl.Val, e1: {R.val.defs(x, xs, a) == Some{y} : Maybe<&2, Cd.Val>}, +d1: R.is.den(x, u, y)) ->
  {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.data{a, d}, xs, kf}) == Cd.Step.if(Fl.Val.is_data(u), Cd.State{d, xs, kf}) : Cd.Step}:
  +q = {Equal.sym(Bool, Fl.Val.is_data(u), Cd.Val.is_data(y), V.val.data(R.Cx.env(x), u, y, d1)) : {Cd.Val.is_data(y) == Fl.Val.is_data(u) : Bool}}
  %q : {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.data{a, d}, xs, kf}) == Cd.Step.if(_, Cd.State{d, xs, kf}) : Cd.Step}
  Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z => Cd.Step.with(z, w => Cd.Step.if(Cd.Val.is_data(w), Cd.State{d, xs, kf})), R.val.defs(x, xs, a), Some{y}, e1)

# what K does, by the value u of the block
def rfl.k(+a: Cd.Atom, +d: Cd.Code, +x: R.Cx, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, +y: Cd.Val, +u: Fl.Val, e1: {R.val.defs(x, xs, a) == Some{y} : Maybe<&2, Cd.Val>}, +d1: R.is.den(x, u, y)) ->
  {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.rfl{a, d}, xs, kf}) == Cd.Step.if(Fa.Val.is_rfl(u), Cd.State{d, xs, kf}) : Cd.Step}:
  -t2 = Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.rfl{a, d}, xs, kf})
  -t1: Cd.State = Cd.State{d, xs, kf}
  +q = {Equal.trans(Bool, Cr.is_rfl(y), Cr.Val.is_rfl(u), Fa.Val.is_rfl(u), Cr.den.rfl(u, R.Cx.env(x), y, d1), {\{Fl.Val.lab: _ => {==}; \{Fl.Val.rfl: {==}; \{Fl.Val.opq: {==}; \{Fl.Val.tup: _ => _ => _ => {==}; \{Fl.Val.ctor: _ => _ => {==}; \{Fl.Val.nat: _ => {==}; \{Fl.Val.u32: _ => {==}; \{Fl.Val.word: _ => _ => {==}; \{Fl.Val.odd: _ => {==}; \{Fl.Val.fun: _ => _ => {==}; \{Fl.Val.exp: _ => _ => {==}; \{Fl.Val.nil: {==}; \{Fl.Val.con: _ => _ => {==}; \{}}}}}}}}}}}}}} : @u2: Fl.Val -> {Cr.Val.is_rfl(u2) == Fa.Val.is_rfl(u2) : Bool}}(u)) : {Cr.is_rfl(y) == Fa.Val.is_rfl(u) : Bool}}
  %q : {t2 == Cd.Step.if(_, t1) : Cd.Step}
  Equal.trans(Cd.Step, t2, Cd.Step.rfl(y, t1), Cd.Step.if(Cr.is_rfl(y), t1), Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z => Cd.Step.with(z, w => Cd.Step.rfl(w, t1)), R.val.defs(x, xs, a), Some{y}, e1), {\{Cd.Val.lab: _ => {==}; \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.tup: _ => _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{Cd.Val.nil: {==}; \{Cd.Val.con: _ => _ => {==}; \{}}}}}}}}}} : @y2: Cd.Val -> {Cd.Step.rfl(y2, t1) == Cd.Step.if(Cr.is_rfl(y2), t1) : Cd.Step}}(y))

# LEMMA
def rfl.right(+a: Cd.Atom, +d: Cd.Code, +c2: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +ka: K1.Yes(K.Sh.is_term(K.Atom.sh(a, R.Cx.defs(x), Re.Lvs.shs(ls)))), +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>,
  hr: C.Here(Cd.Code.rfl{a, d}, ls, n, g, x, n0, env, fs), k: @lo: Passes(C.Atom.at(ls, a), v => Fa.Val.is_rfl(v)) -> @here: C.Here(d, ls, n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{C.Test.code(C.Atom.at(ls, a), v => Fa.Val.is_rfl(v), z => c2, c => Fl.Code.rfl{C.Atom.at(ls, a), c}), env, fs}):
  En.here.use(Cd.Code.rfl{a, d}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{C.Test.code(C.Atom.at(ls, a), v => Fa.Val.is_rfl(v), z => c2, c => Fl.Code.rfl{C.Atom.at(ls, a), c}), env, fs}), hr, +m => +xs => +kf => l => +e => i => +s => b0 =>
    Bi.term.use(Cd.Atom.val(R.Cx.defs(x), xs, a), C.Atom.at(ls, a), R.Cx.env(x), env, N.Runs(p, x, n0, q, Fl.State{C.Test.code(C.Atom.at(ls, a), v => Fa.Val.is_rfl(v), z => c2, c => Fl.Code.rfl{C.Atom.at(ls, a), c}), env, fs}), Se.atom.term(a, ls, xs, R.Cx.env(x), env, i, ka), +y => +e1 => i1 => t1 =>
      {\{Fl.Atom.loc: +j => i12 => k2 => {\{Tuple: +u => \{Tuple: +e2 => \{Tuple: +d1 => tu => test.loc(Fa.Val.is_rfl(u), c3 => Fl.Code.rfl{Fl.Atom.loc{j}, c3}, d, c2, p, x, ls, n, g, n0, q, env, fs, m, Cd.State{Cd.Code.rfl{a, d}, xs, kf}, xs, kf, l, e, i, s, b0, rfl.k(a, d, x, xs, kf, y, u, e1, d1), {==}, bs => Equal.trans(Fl.Step, Fl.State.step(bs, Fl.State{Fl.Code.rfl{Fl.Atom.loc{j}, c2}, env, fs}), Fl.Step.rfl(u, Fl.State{c2, env, fs}), Fl.Step.if(Fa.Val.is_rfl(u), Fl.State{c2, env, fs}), (%Equal.sym(Bool, Fl.Atom.is_term(env, Fl.Atom.loc{j}), True{}, Op.atom.fine(Fl.Atom.loc{j}, env, u, e2, tu)) : {Fl.State.step.if(_, bs, Fl.State{Fl.Code.rfl{Fl.Atom.loc{j}, c2}, env, fs}) == Fl.Step.rfl(u, Fl.State{c2, env, fs}) : Fl.Step}; %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, Fl.Atom.loc{j}), Some{u}, e2) : {Fl.Step.with(_, v => Fl.Step.rfl(v, Fl.State{c2, env, fs})) == Fl.Step.rfl(u, Fl.State{c2, env, fs}) : Fl.Step}; {==}), {\{Fl.Val.lab: _ => {==}; \{Fl.Val.rfl: {==}; \{Fl.Val.opq: {==}; \{Fl.Val.tup: _ => _ => _ => {==}; \{Fl.Val.ctor: _ => _ => {==}; \{Fl.Val.nat: _ => {==}; \{Fl.Val.u32: _ => {==}; \{Fl.Val.word: _ => _ => {==}; \{Fl.Val.odd: _ => {==}; \{Fl.Val.fun: _ => _ => {==}; \{Fl.Val.exp: _ => _ => {==}; \{Fl.Val.nil: {==}; \{Fl.Val.con: _ => _ => {==}; \{}}}}}}}}}}}}}} : @u2: Fl.Val -> {Fl.Step.rfl(u2, Fl.State{c2, env, fs}) == Fl.Step.if(Fa.Val.is_rfl(u2), Fl.State{c2, env, fs}) : Fl.Step}}(u)), h2 => h2, k2(Unit{})); \{}}; \{}}; \{}} : @h3: Sigma<&2, &2, Fl.Val, u3 => K1.P3({Fl.Atom.val(env, Fl.Atom.loc{j}) == Some{u3} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), u3), y), K1.Yes(Fl.Val.is_term(u3)))> -> N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c5 => Fl.Code.rfl{Fl.Atom.loc{j}, c5}), env, fs})}(Op.term.val(Fl.Atom.loc{j}, R.Cx.env(x), env, y, i12, t1)); \{Fl.Atom.imm: +v2 => i12 => k2 => test.imm(Fa.Val.is_rfl(v2), d, c2, p, x, ls, n, g, n0, q, env, fs, m, Cd.State{Cd.Code.rfl{a, d}, xs, kf}, xs, kf, l, e, i, s, b0, rfl.k(a, d, x, xs, kf, y, v2, e1, imm.den(R.Cx.env(x), v2, y, env, i12)), k2); \{}}} : @at2: Fl.Atom -> @i12: Re.At.is(at2, R.Cx.env(x), env, y) -> @k2: (@lo2: Passes(at2, v3 => Fa.Val.is_rfl(v3)) -> @here2: C.Here(d, ls, n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env, fs})) -> N.Runs(p, x, n0, q, Fl.State{C.Test.code(at2, v3 => Fa.Val.is_rfl(v3), z3 => c2, c6 => Fl.Code.rfl{at2, c6}), env, fs})}(C.Atom.at(ls, a), i1, k)))

# LEMMA
def data.right(+a: Cd.Atom, +d: Cd.Code, +c2: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +ka: K1.Yes(K.Sh.is_term(K.Atom.sh(a, R.Cx.defs(x), Re.Lvs.shs(ls)))), +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>,
  hr: C.Here(Cd.Code.data{a, d}, ls, n, g, x, n0, env, fs), k: @lo: Passes(C.Atom.at(ls, a), v => Fl.Val.is_data(v)) -> @here: C.Here(d, ls, n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{C.Test.code(C.Atom.at(ls, a), v => Fl.Val.is_data(v), z => c2, c => Fl.Code.data{C.Atom.at(ls, a), c}), env, fs}):
  En.here.use(Cd.Code.data{a, d}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{C.Test.code(C.Atom.at(ls, a), v => Fl.Val.is_data(v), z => c2, c => Fl.Code.data{C.Atom.at(ls, a), c}), env, fs}), hr, +m => +xs => +kf => l => +e => i => +s => b0 =>
    Bi.term.use(Cd.Atom.val(R.Cx.defs(x), xs, a), C.Atom.at(ls, a), R.Cx.env(x), env, N.Runs(p, x, n0, q, Fl.State{C.Test.code(C.Atom.at(ls, a), v => Fl.Val.is_data(v), z => c2, c => Fl.Code.data{C.Atom.at(ls, a), c}), env, fs}), Se.atom.term(a, ls, xs, R.Cx.env(x), env, i, ka), +y => +e1 => i1 => t1 =>
      {\{Fl.Atom.loc: +j => i12 => k2 => {\{Tuple: +u => \{Tuple: +e2 => \{Tuple: +d1 => tu => test.loc(Fl.Val.is_data(u), c3 => Fl.Code.data{Fl.Atom.loc{j}, c3}, d, c2, p, x, ls, n, g, n0, q, env, fs, m, Cd.State{Cd.Code.data{a, d}, xs, kf}, xs, kf, l, e, i, s, b0, data.k(a, d, x, xs, kf, y, u, e1, d1), {==}, bs => (%Equal.sym(Bool, Fl.Atom.is_term(env, Fl.Atom.loc{j}), True{}, Op.atom.fine(Fl.Atom.loc{j}, env, u, e2, tu)) : {Fl.State.step.if(_, bs, Fl.State{Fl.Code.data{Fl.Atom.loc{j}, c2}, env, fs}) == Fl.Step.if(Fl.Val.is_data(u), Fl.State{c2, env, fs}) : Fl.Step}; %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, Fl.Atom.loc{j}), Some{u}, e2) : {Fl.Step.with(_, v => Fl.Step.if(Fl.Val.is_data(v), Fl.State{c2, env, fs})) == Fl.Step.if(Fl.Val.is_data(u), Fl.State{c2, env, fs}) : Fl.Step}; {==}), h2 => h2, k2(Unit{})); \{}}; \{}}; \{}} : @h3: Sigma<&2, &2, Fl.Val, u2 => K1.P3({Fl.Atom.val(env, Fl.Atom.loc{j}) == Some{u2} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), u2), y), K1.Yes(Fl.Val.is_term(u2)))> -> N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c5 => Fl.Code.data{Fl.Atom.loc{j}, c5}), env, fs})}(Op.term.val(Fl.Atom.loc{j}, R.Cx.env(x), env, y, i12, t1)); \{Fl.Atom.imm: +v2 => i12 => k2 => test.imm(Fl.Val.is_data(v2), d, c2, p, x, ls, n, g, n0, q, env, fs, m, Cd.State{Cd.Code.data{a, d}, xs, kf}, xs, kf, l, e, i, s, b0, data.k(a, d, x, xs, kf, y, v2, e1, imm.den(R.Cx.env(x), v2, y, env, i12)), k2); \{}}} : @at2: Fl.Atom -> @i12: Re.At.is(at2, R.Cx.env(x), env, y) -> @k2: (@lo2: Passes(at2, v3 => Fl.Val.is_data(v3)) -> @here2: C.Here(d, ls, n, g, x, n0, env, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env, fs})) -> N.Runs(p, x, n0, q, Fl.State{C.Test.code(at2, v3 => Fl.Val.is_data(v3), z3 => c2, c6 => Fl.Code.data{at2, c6}), env, fs})}(C.Atom.at(ls, a), i1, k)))
