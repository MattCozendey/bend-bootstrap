# flat: the case of a constructor
# ===============================
#
# The block puts the value into its normal form, and asks for the label and for the number of
# fields. K goes on with the fields, or without them, or it is stuck.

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
import ../../Drive/proofs/val_num.bend as Nu
import ../../Drive/proofs/code_kit.bend as Ki
import ../../Drive/proofs/tab_kit.bend as Tk
import ../../Drive/proofs/tab_nat.bend as W
import ../../Drive/proofs/tab_syms.bend as Sy
import ../../Drive/proofs/tab_right.bend as Tr
import ../../Drive/proofs/tab_start.bend as St
import ../../Drive/proofs/test_hit.bend as Hi
import ../../Drive/proofs/test_step.bend as Ts
import ../../Drive/proofs/test_arm.bend as Ta
# the laws val.norm and val.clean are filled in these files
import ../../Drive/proofs/val_norm.bend as Vn
import ../../Drive/proofs/val_den.bend as Vd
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
import ../../../Shared/proofs/split.bend as By

# New values
# ----------

def no.nil(m: Maybe<&2, Cd.Val>) -> Maybe<&2, Cd.Val>:
  match m:
    case Some{Cd.Val.nil{}}:
      None{}
    case m0:
      m0

# the block has the values vs after the first i ones: they are new levels
def news.are(zs: Cd.Val, vs: Fl.Val, +env: Fl.Val, +i: Nat, +E: D.Env, +s: {Fl.Val.length(env) == i : Nat}, +d: R.Is(D.Val.den(E, vs), zs), +t: R.True(Ks.Val.are_terms(zs))) ->
  Re.Lvs.are(Ps.Lvs.terms(Fl.Val.length(vs), i), E, Fl.Val.append(env, vs), zs):
  match zs:
    case Cd.Val.con{+z, +ys}:
      match vs:
        case Fl.Val.con{+a, +b}:
          +ab = {Sy.cons.at(D.Val.den(E, a), D.Val.den(E, b), z, ys, d) : R.P2(R.Is(D.Val.den(E, a), z), R.Is(D.Val.den(E, b), ys))}
          (((%s : R.Is(D.Vals.den(Fl.Val.at(Fl.Val.append(env, vs), _), E), z); Hi.vals.den(Fl.Val.at(Fl.Val.append(env, vs), Fl.Val.length(env)), a, E, z, Hi.vals.at(env, a, b), Tk.fst(R.Is(D.Val.den(E, a), z), R.Is(D.Val.den(E, b), ys), ab))),
            Tk.and.l(Ks.Val.is_term(z), Ks.Val.are_terms(ys), t)),
            (%Equal.sym(Fl.Val, Fl.Val.append(env, vs), Fl.Val.append(Fl.Val.snoc(env, a), b), Hi.vals.snoc(env, a, b)) : Re.Lvs.are(Ps.Lvs.terms(Fl.Val.length(b), 1n+i), E, _, ys);
              news.are(ys, b, Fl.Val.snoc(env, a), 1n+i, E, Op.last.length(env, a, i, s), Tk.snd(R.Is(D.Val.den(E, a), z), R.Is(D.Val.den(E, b), ys), ab), Tk.and.r(Ks.Val.is_term(z), Ks.Val.are_terms(ys), t))))
        case Fl.Val.lab{+c0}:
          Tr.not.con(vs, E, z, ys, Re.Lvs.are(Ps.Lvs.terms(0n, i), E, Fl.Val.append(env, vs), zs), d, {==})
        case Fl.Val.rfl{}:
          Tr.not.con(vs, E, z, ys, Re.Lvs.are(Ps.Lvs.terms(0n, i), E, Fl.Val.append(env, vs), zs), d, {==})
        case Fl.Val.opq{}:
          Tr.not.con(vs, E, z, ys, Re.Lvs.are(Ps.Lvs.terms(0n, i), E, Fl.Val.append(env, vs), zs), d, {==})
        case Fl.Val.tup{+c0, +c1, +c2}:
          Tr.not.con(vs, E, z, ys, Re.Lvs.are(Ps.Lvs.terms(0n, i), E, Fl.Val.append(env, vs), zs), d, {==})
        case Fl.Val.ctor{+c0, +c1}:
          Tr.not.con(vs, E, z, ys, Re.Lvs.are(Ps.Lvs.terms(0n, i), E, Fl.Val.append(env, vs), zs), d, {==})
        case Fl.Val.nat{+c0}:
          Tr.not.con(vs, E, z, ys, Re.Lvs.are(Ps.Lvs.terms(0n, i), E, Fl.Val.append(env, vs), zs), d, {==})
        case Fl.Val.u32{+c0}:
          Tr.not.con(vs, E, z, ys, Re.Lvs.are(Ps.Lvs.terms(0n, i), E, Fl.Val.append(env, vs), zs), d, {==})
        case Fl.Val.word{+c0, +c1}:
          Tr.not.con(vs, E, z, ys, Re.Lvs.are(Ps.Lvs.terms(0n, i), E, Fl.Val.append(env, vs), zs), d, {==})
        case Fl.Val.fun{+c0, +c1}:
          Tr.not.con(vs, E, z, ys, Re.Lvs.are(Ps.Lvs.terms(0n, i), E, Fl.Val.append(env, vs), zs), d, {==})
        case Fl.Val.exp{+c0, +c1}:
          Tr.not.con(vs, E, z, ys, Re.Lvs.are(Ps.Lvs.terms(0n, i), E, Fl.Val.append(env, vs), zs), d, {==})
        case Fl.Val.nil{}:
          Ki.none.some(Cd.Val, Re.Lvs.are(Ps.Lvs.terms(0n, i), E, Fl.Val.append(env, vs), zs), zs, Equal.cong(Maybe<&2, Cd.Val>, Maybe<&2, Cd.Val>, m => no.nil(m), Some{Cd.Val.nil{}}, Some{Cd.Val.con{z, ys}}, d))
        case Fl.Val.odd{+c0}:
          Ki.none.some(Cd.Val, Re.Lvs.are(Ps.Lvs.terms(0n, i), E, Fl.Val.append(env, vs), zs), zs, d)
    case Cd.Val.nil{}:
      %Equal.sym(Nat, Fl.Val.length(vs), 0n, St.den.length(vs, E, zs, d)) : Re.Lvs.are(Ps.Lvs.terms(_, i), E, Fl.Val.append(env, vs), zs)
      Unit{}
    case Cd.Val.lab{_}:
      Tk.ff(Re.Lvs.are(Ps.Lvs.terms(Fl.Val.length(vs), i), E, Fl.Val.append(env, vs), zs), t)
    case Cd.Val.rfl{}:
      Tk.ff(Re.Lvs.are(Ps.Lvs.terms(Fl.Val.length(vs), i), E, Fl.Val.append(env, vs), zs), t)
    case Cd.Val.opq{}:
      Tk.ff(Re.Lvs.are(Ps.Lvs.terms(Fl.Val.length(vs), i), E, Fl.Val.append(env, vs), zs), t)
    case Cd.Val.tup{_, _, _}:
      Tk.ff(Re.Lvs.are(Ps.Lvs.terms(Fl.Val.length(vs), i), E, Fl.Val.append(env, vs), zs), t)
    case Cd.Val.fun{_, _, _}:
      Tk.ff(Re.Lvs.are(Ps.Lvs.terms(Fl.Val.length(vs), i), E, Fl.Val.append(env, vs), zs), t)
    case Cd.Val.exp{_, _}:
      Tk.ff(Re.Lvs.are(Ps.Lvs.terms(Fl.Val.length(vs), i), E, Fl.Val.append(env, vs), zs), t)
    case Cd.Val.pap{_, _, _}:
      Tk.ff(Re.Lvs.are(Ps.Lvs.terms(Fl.Val.length(vs), i), E, Fl.Val.append(env, vs), zs), t)

# the arm finds the constructor j with the fields vs
def arm.view(w: Fl.Val, -k: List<&2, Word(8n)>, -r0: Nat, -hc: Fl.Code, -mc: Fl.Code, -env1: Fl.Val, -fs: List<&2, Fl.Frame>, -j: List<&2, Word(8n)>, -vs: Fl.Val, e: {Fl.Val.view(w) == Some{Fl.View{j, vs}} : Maybe<&2, Fl.View>}) ->
  {Fl.Step.arm(w, k, r0, hc, Fl.Code.stuck{}, mc, env1, fs) == Fl.Step.arm.if(Sd.Name.is_eq(j, k), r0, vs, hc, Fl.Code.stuck{}, mc, env1, fs) : Fl.Step}:
  match w:
    case Fl.Val.odd{+c0}:
      Ki.none.some(Fl.View, {Fl.Step.arm(w, k, r0, hc, Fl.Code.stuck{}, mc, env1, fs) == Fl.Step.arm.if(Sd.Name.is_eq(j, k), r0, vs, hc, Fl.Code.stuck{}, mc, env1, fs) : Fl.Step}, Fl.View{j, vs}, e)
    case Fl.Val.lab{_}:
      Equal.cong(Maybe<&2, Fl.View>, Fl.Step, z => Fl.Step.arm.of(z, k, r0, hc, Fl.Code.stuck{}, mc, env1, fs), Fl.Val.view(w), Some{Fl.View{j, vs}}, e)
    case Fl.Val.rfl{}:
      Equal.cong(Maybe<&2, Fl.View>, Fl.Step, z => Fl.Step.arm.of(z, k, r0, hc, Fl.Code.stuck{}, mc, env1, fs), Fl.Val.view(w), Some{Fl.View{j, vs}}, e)
    case Fl.Val.opq{}:
      Equal.cong(Maybe<&2, Fl.View>, Fl.Step, z => Fl.Step.arm.of(z, k, r0, hc, Fl.Code.stuck{}, mc, env1, fs), Fl.Val.view(w), Some{Fl.View{j, vs}}, e)
    case Fl.Val.tup{_, _, _}:
      Equal.cong(Maybe<&2, Fl.View>, Fl.Step, z => Fl.Step.arm.of(z, k, r0, hc, Fl.Code.stuck{}, mc, env1, fs), Fl.Val.view(w), Some{Fl.View{j, vs}}, e)
    case Fl.Val.ctor{_, _}:
      Equal.cong(Maybe<&2, Fl.View>, Fl.Step, z => Fl.Step.arm.of(z, k, r0, hc, Fl.Code.stuck{}, mc, env1, fs), Fl.Val.view(w), Some{Fl.View{j, vs}}, e)
    case Fl.Val.nat{_}:
      Equal.cong(Maybe<&2, Fl.View>, Fl.Step, z => Fl.Step.arm.of(z, k, r0, hc, Fl.Code.stuck{}, mc, env1, fs), Fl.Val.view(w), Some{Fl.View{j, vs}}, e)
    case Fl.Val.u32{_}:
      Equal.cong(Maybe<&2, Fl.View>, Fl.Step, z => Fl.Step.arm.of(z, k, r0, hc, Fl.Code.stuck{}, mc, env1, fs), Fl.Val.view(w), Some{Fl.View{j, vs}}, e)
    case Fl.Val.word{_, _}:
      Equal.cong(Maybe<&2, Fl.View>, Fl.Step, z => Fl.Step.arm.of(z, k, r0, hc, Fl.Code.stuck{}, mc, env1, fs), Fl.Val.view(w), Some{Fl.View{j, vs}}, e)
    case Fl.Val.fun{_, _}:
      Equal.cong(Maybe<&2, Fl.View>, Fl.Step, z => Fl.Step.arm.of(z, k, r0, hc, Fl.Code.stuck{}, mc, env1, fs), Fl.Val.view(w), Some{Fl.View{j, vs}}, e)
    case Fl.Val.exp{_, _}:
      Equal.cong(Maybe<&2, Fl.View>, Fl.Step, z => Fl.Step.arm.of(z, k, r0, hc, Fl.Code.stuck{}, mc, env1, fs), Fl.Val.view(w), Some{Fl.View{j, vs}}, e)
    case Fl.Val.nil{}:
      Equal.cong(Maybe<&2, Fl.View>, Fl.Step, z => Fl.Step.arm.of(z, k, r0, hc, Fl.Code.stuck{}, mc, env1, fs), Fl.Val.view(w), Some{Fl.View{j, vs}}, e)
    case Fl.Val.con{_, _}:
      Equal.cong(Maybe<&2, Fl.View>, Fl.Step, z => Fl.Step.arm.of(z, k, r0, hc, Fl.Code.stuck{}, mc, env1, fs), Fl.Val.view(w), Some{Fl.View{j, vs}}, e)

# the two steps of the block: the normal form w of u, and then the arm, which goes on at s2
def two.steps(+hc: Fl.Code, +mc: Fl.Code, +k: List<&2, Word(8n)>, +r0: Nat, +j0: Nat, +n: Nat, +w: Fl.Val, +s2: Fl.State, +p: Fs.Prog, +x: R.Cx, -n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +s: {Fl.Val.length(env) == n : Nat}, +u: Fl.Val, +e2: {Fl.Atom.val(env, Fl.Atom.loc{j0}) == Some{u} : Maybe<&2, Fl.Val>},
  +tu: R.True(Fl.Val.is_term(u)), +ew: {Fl.Val.norm(u) == Some{w} : Maybe<&2, Fl.Val>}, +ea: {Fl.Step.arm(w, k, r0, hc, Fl.Code.stuck{}, mc, Fl.Val.snoc(env, w), fs) == Fl.Step.next{s2} : Fl.Step}, h: N.Runs(p, x, n0, q, s2)) ->
  N.Runs(p, x, n0, q, Fl.State{Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, hc, Fl.Code.stuck{}, mc}}, env, fs}):
  +c = {Fl.Code.arm{Fl.Atom.loc{n}, k, r0, hc, Fl.Code.stuck{}, mc} : Fl.Code}
  +env1 = {Fl.Val.snoc(env, w) : Fl.Val}
  +bs = Fs.Prog.blocks(p)
  Sk.quiet(p, x, n0, q, Fl.State{Fl.Code.norm{Fl.Atom.loc{j0}, c}, env, fs}, Fl.State{c, env1, fs},
    Equal.trans(Fl.Step, Fl.State.step(bs, Fl.State{Fl.Code.norm{Fl.Atom.loc{j0}, c}, env, fs}), Fl.Step.bind(Fl.Val.norm(u), c, env, fs), Fl.Step.next{Fl.State{c, env1, fs}}, Ap.norm.step(Fl.Atom.loc{j0}, c, env, fs, bs, u, e2, tu),
      Equal.cong(Maybe<&2, Fl.Val>, Fl.Step, z => Fl.Step.bind(z, c, env, fs), Fl.Val.norm(u), Some{w}, ew)), {==},
    Sk.quiet(p, x, n0, q, Fl.State{c, env1, fs}, s2, Equal.trans(Fl.Step, Fl.State.step(bs, Fl.State{c, env1, fs}), Fl.Step.arm(w, k, r0, hc, Fl.Code.stuck{}, mc, env1, fs), Fl.Step.next{s2}, Equal.cong(Maybe<&2, Fl.Val>, Fl.Step, z2 => Fl.Step.with(z2, v => Fl.Step.arm(v, k, r0, hc, Fl.Code.stuck{}, mc, env1, fs)), Fl.Val.at(env1, n), Some{w}, Ap.last.at(env, w, n, s)), ea), {==}, h))

# it has another label
def way.miss(-F: Type, facts: F, +k: List<&2, Word(8n)>, +r0: Nat, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +a: Cd.Atom, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)), +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, b0: N.Below(R.Cx.env(x), g, fs, kf),
  +j0: Nat, +y: Cd.Val, +u: Fl.Val, +e2: {Fl.Atom.val(env, Fl.Atom.loc{j0}) == Some{u} : Maybe<&2, Fl.Val>}, +tu: R.True(Fl.Val.is_term(u)), +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}) == Cd.Step.case(y, k, r0, h1, m1, xs, kf) : Cd.Step},
  +w: Fl.Val, +ew: {Fl.Val.norm(u) == Some{w} : Maybe<&2, Fl.Val>}, +ea: {Fl.Step.arm(w, k, r0, hc, Fl.Code.stuck{}, mc, Fl.Val.snoc(env, w), fs) == Fl.Step.next{Fl.State{mc, Fl.Val.snoc(env, w), fs}} : Fl.Step}, +ek: {Cd.Step.case(y, k, r0, h1, m1, xs, kf) == Cd.Step.next{Cd.State{m1, xs, kf}} : Cd.Step}, km: @facts: F -> @+env2: Fl.Val -> @here: C.Here(m1, ls, 1n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Code.or(hc, mc, ch => cm => Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}}), env, fs}):
  +env1 = {Fl.Val.snoc(env, w) : Fl.Val}
  +h = {km(facts)(env1)(Bi.here.next(m1, ls, 1n+n, g, x, n0, env1, fs, m, Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}, xs, kf, l, e,
    Equal.trans(Cd.Step, Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}), Cd.Step.case(y, k, r0, h1, m1, xs, kf), Cd.Step.next{Cd.State{m1, xs, kf}}, st, ek),
    Se.levels.more(ls, R.Cx.env(x), env, env1, xs, Tk.snoc.more(env, w), i), Op.last.length(env, w, n, s), b0)) : N.Runs(p, x, n0, q, Fl.State{mc, env1, fs})}
  Sk.or.second(hc, mc, ch => cm => Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}}, p, x, n0, q, env, fs, env1, fs, h, two.steps(hc, mc, k, r0, j0, n, w, Fl.State{mc, env1, fs}, p, x, n0, q, env, fs, s, u, e2, tu, ew, ea, h))

# it has the label and another number of fields
def way.stop(+k: List<&2, Word(8n)>, +r0: Nat, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +a: Cd.Atom, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)), +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, b0: N.Below(R.Cx.env(x), g, fs, kf),
  +j0: Nat, +y: Cd.Val, +u: Fl.Val, +e2: {Fl.Atom.val(env, Fl.Atom.loc{j0}) == Some{u} : Maybe<&2, Fl.Val>}, +tu: R.True(Fl.Val.is_term(u)), +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}) == Cd.Step.case(y, k, r0, h1, m1, xs, kf) : Cd.Step},
  +w: Fl.Val, +ew: {Fl.Val.norm(u) == Some{w} : Maybe<&2, Fl.Val>}, +ea: {Fl.Step.arm(w, k, r0, hc, Fl.Code.stuck{}, mc, Fl.Val.snoc(env, w), fs) == Fl.Step.next{Fl.State{Fl.Code.stuck{}, Fl.Val.snoc(env, w), fs}} : Fl.Step}, +ek: {Cd.Step.case(y, k, r0, h1, m1, xs, kf) == Cd.Step.stuck{} : Cd.Step}) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Code.or(hc, mc, ch => cm => Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}}), env, fs}):
  +stk = {Sk.stuck.now(x, m, Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}, e, Equal.trans(Cd.Step, Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}), Cd.Step.case(y, k, r0, h1, m1, xs, kf), Cd.Step.stuck{}, st, ek)) : R.Stuck(x)}
  Sk.or.stuck(hc, mc, ch => cm => Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}}, p, x, n0, q, env, fs, stk, two.steps(hc, mc, k, r0, j0, n, w, Fl.State{Fl.Code.stuck{}, Fl.Val.snoc(env, w), fs}, p, x, n0, q, env, fs, s, u, e2, tu, ew, ea, Sk.stuck.runs(p, x, n0, q, Fl.Val.snoc(env, w), fs, stk)))

def Viewed(-w: Fl.Val, -E: D.Env, -y: Cd.Val) -> Data:
  Sigma<&2, &2, List<&2, Word(8n)>, j => Sigma<&2, &2, Fl.Val, vs => Sigma<&2, &2, Cd.Val, zs => R.P3({Fl.Val.view(w) == Some{Fl.View{j, vs}} : Maybe<&2, Fl.View>}, R.Is(D.Val.den(E, vs), zs), R.View(y, j, Fl.Val.length(vs), zs))>>>

def view.ok(-F: Type, facts: F, +k: List<&2, Word(8n)>, +r0: Nat, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +a: Cd.Atom, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)), +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, b0: N.Below(R.Cx.env(x), g, fs, kf),
  +j0: Nat, +y: Cd.Val, +u: Fl.Val, +e2: {Fl.Atom.val(env, Fl.Atom.loc{j0}) == Some{u} : Maybe<&2, Fl.Val>}, +tu: R.True(Fl.Val.is_term(u)), +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}) == Cd.Step.case(y, k, r0, h1, m1, xs, kf) : Cd.Step},
  +w: Fl.Val, +ew: {Fl.Val.norm(u) == Some{w} : Maybe<&2, Fl.Val>}, +cy: R.True(Ks.Val.is_clean(y)), h: Viewed(w, R.Cx.env(x), y), kh: @facts: F -> @+env2: Fl.Val -> @here: C.Here(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{hc, env2, fs}),
  km: @facts: F -> @+env2: Fl.Val -> @here: C.Here(m1, ls, 1n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Code.or(hc, mc, ch => cm => Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}}), env, fs}):
  (+j, (+vs, (+zs, (+e1, (d, v0))))) = h
  +v = {v0 : R.View(y, j, Fl.Val.length(vs), zs)}
  {\{True: \{True: +eb2 => +ef2 => (+env1 = {Fl.Val.snoc(env, w) : Fl.Val}; +env22 = {Fl.Val.append(env1, vs) : Fl.Val}; +er = {Equal.sym(Nat, r0, Fl.Val.length(vs), Nu.eq.nat(r0, Fl.Val.length(vs), ef2)) : {Fl.Val.length(vs) == r0 : Nat}}; +s1 = {Op.last.length(env, w, n, s) : {Fl.Val.length(env1) == 1n+n : Nat}}; +h2 = {kh(facts)(env22)(Bi.here.next(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), g, x, n0, env22, fs, m, Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}, Cd.Val.append(xs, zs), kf, l, e, Equal.trans(Cd.Step, Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}), Cd.Step.case(y, k, r0, h1, m1, xs, kf), Cd.Step.next{Cd.State{h1, Cd.Val.append(xs, zs), kf}}, st, (%er : {Cd.Step.case(y, k, _, h1, m1, xs, kf) == Cd.Step.next{Cd.State{h1, Cd.Val.append(xs, zs), kf}} : Cd.Step}; Ts.step.hit(y, j, Fl.Val.length(vs), zs, k, h1, m1, xs, kf, v, eb2))), Se.append.are(ls, Ps.Lvs.terms(r0, 1n+n), xs, zs, R.Cx.env(x), env22, Se.levels.more(ls, R.Cx.env(x), env, env22, xs, Op.more.trans(env, env1, env22, Tk.snoc.more(env, w), Tk.more.append(env1, vs)), i), (%er : Re.Lvs.are(Ps.Lvs.terms(_, 1n+n), R.Cx.env(x), env22, zs); news.are(zs, vs, env1, 1n+n, R.Cx.env(x), s1, d, Ta.view.terms(y, j, Fl.Val.length(vs), zs, v, cy)))), Equal.trans(Nat, Fl.Val.length(env22), Nat.add(Fl.Val.length(env1), Fl.Val.length(vs)), Nat.add(r0, 1n+n), Hi.vals.length(env1, vs), (%er : {Nat.add(Fl.Val.length(env1), Fl.Val.length(vs)) == Nat.add(_, 1n+n) : Nat}; %s1 : {Nat.add(Fl.Val.length(env1), Fl.Val.length(vs)) == Nat.add(Fl.Val.length(vs), _) : Nat}; W.add.comm(Fl.Val.length(env1), Fl.Val.length(vs)))), b0)) : N.Runs(p, x, n0, q, Fl.State{hc, env22, fs})}; Sk.or.first(hc, mc, ch2 => cm2 => Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch2, Fl.Code.stuck{}, cm2}}, p, x, n0, q, env, fs, env22, fs, h2, two.steps(hc, mc, k, r0, j0, n, w, Fl.State{hc, env22, fs}, p, x, n0, q, env, fs, s, u, e2, tu, ew, Equal.trans(Fl.Step, Fl.Step.arm(w, k, r0, hc, Fl.Code.stuck{}, mc, Fl.Val.snoc(env, w), fs), Fl.Step.arm.if(Sd.Name.is_eq(j, k), r0, vs, hc, Fl.Code.stuck{}, mc, Fl.Val.snoc(env, w), fs), Fl.Step.next{Fl.State{hc, env22, fs}}, arm.view(w, k, r0, hc, mc, env1, fs, j, vs, e1), (%Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb2) : {Fl.Step.arm.if(_, r0, vs, hc, Fl.Code.stuck{}, mc, env1, fs) == Fl.Step.next{Fl.State{hc, env22, fs}} : Fl.Step}; %Equal.sym(Bool, Nat.is_eq(r0, Fl.Val.length(vs)), True{}, ef2) : {Fl.Step.arm.hit(_, vs, hc, Fl.Code.stuck{}, env1, fs) == Fl.Step.next{Fl.State{hc, env22, fs}} : Fl.Step}; {==})), h2))); \{False: +eb2 => +ef2 => way.stop(k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, w, ew, Equal.trans(Fl.Step, Fl.Step.arm(w, k, r0, hc, Fl.Code.stuck{}, mc, Fl.Val.snoc(env, w), fs), Fl.Step.arm.if(Sd.Name.is_eq(j, k), r0, vs, hc, Fl.Code.stuck{}, mc, Fl.Val.snoc(env, w), fs), Fl.Step.next{Fl.State{Fl.Code.stuck{}, Fl.Val.snoc(env, w), fs}}, arm.view(w, k, r0, hc, mc, Fl.Val.snoc(env, w), fs, j, vs, e1), (%Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb2) : {Fl.Step.arm.if(_, r0, vs, hc, Fl.Code.stuck{}, mc, Fl.Val.snoc(env, w), fs) == Fl.Step.next{Fl.State{Fl.Code.stuck{}, Fl.Val.snoc(env, w), fs}} : Fl.Step}; %Equal.sym(Bool, Nat.is_eq(r0, Fl.Val.length(vs)), False{}, ef2) : {Fl.Step.arm.hit(_, vs, hc, Fl.Code.stuck{}, Fl.Val.snoc(env, w), fs) == Fl.Step.next{Fl.State{Fl.Code.stuck{}, Fl.Val.snoc(env, w), fs}} : Fl.Step}; {==})), Ts.step.other(y, j, Fl.Val.length(vs), zs, k, r0, h1, m1, xs, kf, v, eb2, Ta.not.eq(r0, Fl.Val.length(vs), ef2))); \{}}}; \{False: _ => +eb2 => +ef2 => way.miss(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, w, ew, Equal.trans(Fl.Step, Fl.Step.arm(w, k, r0, hc, Fl.Code.stuck{}, mc, Fl.Val.snoc(env, w), fs), Fl.Step.arm.if(Sd.Name.is_eq(j, k), r0, vs, hc, Fl.Code.stuck{}, mc, Fl.Val.snoc(env, w), fs), Fl.Step.next{Fl.State{mc, Fl.Val.snoc(env, w), fs}}, arm.view(w, k, r0, hc, mc, Fl.Val.snoc(env, w), fs, j, vs, e1), (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, eb2) : {Fl.Step.arm.if(_, r0, vs, hc, Fl.Code.stuck{}, mc, Fl.Val.snoc(env, w), fs) == Fl.Step.next{Fl.State{mc, Fl.Val.snoc(env, w), fs}} : Fl.Step}; {==})), Ts.step.miss(y, j, Fl.Val.length(vs), zs, k, r0, h1, m1, xs, kf, v, eb2), km); \{}}} : @same2: Bool -> @full2: Bool -> @+eb2: {Sd.Name.is_eq(j, k) == same2 : Bool} -> @+ef2: {Nat.is_eq(r0, Fl.Val.length(vs)) == full2 : Bool} -> N.Runs(p, x, n0, q, Fl.State{Fa.Code.or(hc, mc, ch4 => cm4 => Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch4, Fl.Code.stuck{}, cm4}}), env, fs})}(Sd.Name.is_eq(j, k), Nat.is_eq(r0, Fl.Val.length(vs)), {==}, {==})

def case.at(at: Fl.Atom, -F: Type, facts: F, +k: List<&2, Word(8n)>, +r0: Nat, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +a: Cd.Atom, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, +l: R.True(Nat.is_le(n0, m)), +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}} : Cd.Step}, +i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, +b0: N.Below(R.Cx.env(x), g, fs, kf),
  +y: Cd.Val, +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}) == Cd.Step.case(y, k, r0, h1, m1, xs, kf) : Cd.Step}, +few: R.True(Nat.is_lt(r0, 16n)), i1: Re.At.is(at, R.Cx.env(x), env, y), +ty: R.True(Ks.Val.is_term(y)),
  kh: @facts: F -> @lo: Ap.Loc(at) -> @+env2: Fl.Val -> @here: C.Here(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{hc, env2, fs}),
  km: @facts: F -> @lo: Ap.Loc(at) -> @+env2: Fl.Val -> @here: C.Here(m1, ls, 1n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{C.Apart.code(at, z => Fa.Code.or(hc, mc, ch => cm => Fl.Code.norm{at, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}})), env, fs}):
  match at:
    case Fl.Atom.loc{+j0}:
      {\{Tuple: +u => \{Tuple: +e2 => \{Tuple: +d1 => +tu => By.maybe.of(Fl.Val, Fl.Val.norm(u), w => @h2: V.Norm.is(w, R.Cx.env(x), y) -> N.Runs(p, x, n0, q, Fl.State{Fa.Code.or(hc, mc, ch2 => cm2 => Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch2, Fl.Code.stuck{}, cm2}}), env, fs}), +ew => h2 => (+c = {Fl.Code.arm{Fl.Atom.loc{n}, k, r0, hc, Fl.Code.stuck{}, mc} : Fl.Code}; +stk = {Sk.stuck.now(x, m, Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}, e, Equal.trans(Cd.Step, Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}), Cd.Step.case(y, k, r0, h1, m1, xs, kf), Cd.Step.stuck{}, st, Ts.case.none(y, k, r0, h1, m1, xs, kf, h2))) : R.Stuck(x)}; Sk.or.stuck(hc, mc, ch2 => cm2 => Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch2, Fl.Code.stuck{}, cm2}}, p, x, n0, q, env, fs, stk, Kt.end(p, x, n0, q, Fl.State{Fl.Code.norm{Fl.Atom.loc{j0}, c}, env, fs}, (Equal.trans(Fl.Step, Fl.State.step(Nil{}, Fl.State{Fl.Code.norm{Fl.Atom.loc{j0}, c}, env, fs}), Fl.Step.bind(Fl.Val.norm(u), c, env, fs), Fl.Step.stuck{}, Ap.norm.step(Fl.Atom.loc{j0}, c, env, fs, Nil{}, u, e2, tu), Equal.cong(Maybe<&2, Fl.Val>, Fl.Step, z2 => Fl.Step.bind(z2, c, env, fs), Fl.Val.norm(u), None{}, ew)), stk)))), +w1 => +ew => h2 => {\{Fl.Val.odd: +j => +ew2 => \{Tuple: +t0 => \{Tuple: +c1 => +c2 => By.bool.of(Sd.Name.is_eq(j, k), same => N.Runs(p, x, n0, q, Fl.State{Fa.Code.or(hc, mc, ch22 => cm22 => Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch22, Fl.Code.stuck{}, cm22}}), env, fs}), +eb => way.stop(k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.odd{j}, ew2, (%Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb) : {Fl.Step.pick(_, Fl.Code.stuck{}, mc, Fl.Val.snoc(env, Fl.Val.odd{j}), fs) == Fl.Step.next{Fl.State{Fl.Code.stuck{}, Fl.Val.snoc(env, Fl.Val.odd{j}), fs}} : Fl.Step}; {==}), Equal.trans(Cd.Step, Cd.Step.case(y, k, r0, h1, m1, xs, kf), Cd.Step.case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(r0, t0), h1, m1, xs, kf), Cd.Step.stuck{}, Ts.case.view(y, j, t0, k, r0, h1, m1, xs, kf, c1), Ts.case.other(Sd.Name.is_eq(j, k), Cd.Val.fields(r0, t0), h1, m1, xs, kf, eb, Ta.fields.far(Cd.Val.fields(r0, t0), r0, t0, few, c2, {==})))), +eb => way.miss(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.odd{j}, ew2, (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, eb) : {Fl.Step.pick(_, Fl.Code.stuck{}, mc, Fl.Val.snoc(env, Fl.Val.odd{j}), fs) == Fl.Step.next{Fl.State{mc, Fl.Val.snoc(env, Fl.Val.odd{j}), fs}} : Fl.Step}; {==}), Equal.trans(Cd.Step, Cd.Step.case(y, k, r0, h1, m1, xs, kf), Cd.Step.case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(r0, t0), h1, m1, xs, kf), Cd.Step.next{Cd.State{m1, xs, kf}}, Ts.case.view(y, j, t0, k, r0, h1, m1, xs, kf, c1), Ts.case.miss(Sd.Name.is_eq(j, k), Cd.Val.fields(r0, t0), h1, m1, xs, kf, eb)), f => km(f)(Unit{}))); \{}}; \{}}; \{Fl.Val.lab: +c0 => +ew2 => h3 => view.ok(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.lab{c0}, ew2, V.val.clean(R.Cx.env(x), u, y, d1, ty), h3, f => kh(f)(Unit{}), f => km(f)(Unit{})); \{Fl.Val.rfl: +ew2 => h3 => view.ok(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.rfl{}, ew2, V.val.clean(R.Cx.env(x), u, y, d1, ty), h3, f => kh(f)(Unit{}), f => km(f)(Unit{})); \{Fl.Val.opq: +ew2 => h3 => view.ok(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.opq{}, ew2, V.val.clean(R.Cx.env(x), u, y, d1, ty), h3, f => kh(f)(Unit{}), f => km(f)(Unit{})); \{Fl.Val.tup: +c0 => +c1 => +c2 => +ew2 => h3 => view.ok(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.tup{c0, c1, c2}, ew2, V.val.clean(R.Cx.env(x), u, y, d1, ty), h3, f => kh(f)(Unit{}), f => km(f)(Unit{})); \{Fl.Val.ctor: +c0 => +c1 => +ew2 => h3 => view.ok(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.ctor{c0, c1}, ew2, V.val.clean(R.Cx.env(x), u, y, d1, ty), h3, f => kh(f)(Unit{}), f => km(f)(Unit{})); \{Fl.Val.nat: +c0 => +ew2 => h3 => view.ok(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.nat{c0}, ew2, V.val.clean(R.Cx.env(x), u, y, d1, ty), h3, f => kh(f)(Unit{}), f => km(f)(Unit{})); \{Fl.Val.u32: +c0 => +ew2 => h3 => view.ok(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.u32{c0}, ew2, V.val.clean(R.Cx.env(x), u, y, d1, ty), h3, f => kh(f)(Unit{}), f => km(f)(Unit{})); \{Fl.Val.word: +c0 => +c1 => +ew2 => h3 => view.ok(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.word{c0, c1}, ew2, V.val.clean(R.Cx.env(x), u, y, d1, ty), h3, f => kh(f)(Unit{}), f => km(f)(Unit{})); \{Fl.Val.fun: +c0 => +c1 => +ew2 => h3 => view.ok(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.fun{c0, c1}, ew2, V.val.clean(R.Cx.env(x), u, y, d1, ty), h3, f => kh(f)(Unit{}), f => km(f)(Unit{})); \{Fl.Val.exp: +c0 => +c1 => +ew2 => h3 => view.ok(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.exp{c0, c1}, ew2, V.val.clean(R.Cx.env(x), u, y, d1, ty), h3, f => kh(f)(Unit{}), f => km(f)(Unit{})); \{Fl.Val.nil: +ew2 => h3 => view.ok(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.nil{}, ew2, V.val.clean(R.Cx.env(x), u, y, d1, ty), h3, f => kh(f)(Unit{}), f => km(f)(Unit{})); \{Fl.Val.con: +c0 => +c1 => +ew2 => h3 => view.ok(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.con{c0, c1}, ew2, V.val.clean(R.Cx.env(x), u, y, d1, ty), h3, f => kh(f)(Unit{}), f => km(f)(Unit{})); \{}}}}}}}}}}}}}} : @w2: Fl.Val -> @+ew2: {Fl.Val.norm(u) == Some{w2} : Maybe<&2, Fl.Val>} -> @h3: R.Norm(w2, R.Cx.env(x), y) -> N.Runs(p, x, n0, q, Fl.State{Fa.Code.or(hc, mc, ch4 => cm4 => Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch4, Fl.Code.stuck{}, cm4}}), env, fs})}(w1, ew, h2))(V.val.norm(R.Cx.env(x), u, y, d1)); \{}}; \{}}; \{}} : @h4: Sigma<&2, &2, Fl.Val, u2 => R.P3({Fl.Atom.val(env, Fl.Atom.loc{j0}) == Some{u2} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), u2), y), R.True(Fl.Val.is_term(u2)))> -> N.Runs(p, x, n0, q, Fl.State{Fa.Code.or(hc, mc, ch5 => cm5 => Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch5, Fl.Code.stuck{}, cm5}}), env, fs})}(Op.term.val(at, R.Cx.env(x), env, y, i1, ty))
    case Fl.Atom.imm{+v}:
      Sk.stuck.runs(p, x, n0, q, env, fs, Sk.stuck.now(x, m, Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}, e, Equal.trans(Cd.Step, Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}), Cd.Step.case(y, k, r0, h1, m1, xs, kf), Cd.Step.stuck{}, st, {\{Cd.Val.tup: +w229 => +w230 => +w231 => h5 => Tk.ft({Cd.Step.case(Cd.Val.tup{w229, w230, w231}, k, r0, h1, m1, xs, kf) == Cd.Step.stuck{} : Cd.Step}, h5); \{Cd.Val.lab: _ => h5 => {==}; \{Cd.Val.rfl: h5 => {==}; \{Cd.Val.opq: h5 => {==}; \{Cd.Val.fun: _ => _ => _ => h5 => {==}; \{Cd.Val.exp: _ => _ => h5 => {==}; \{Cd.Val.pap: _ => _ => _ => h5 => {==}; \{Cd.Val.nil: h5 => {==}; \{Cd.Val.con: _ => _ => h5 => {==}; \{}}}}}}}}}} : @y2: Cd.Val -> @h5: {R.K.is_pair(y2) == False{} : Bool} -> {Cd.Step.case(y2, k, r0, h1, m1, xs, kf) == Cd.Step.stuck{} : Cd.Step}}(y, Ap.imm.none(R.Cx.env(x), v, y, i1)))))

# LEMMA. hc, mc: the codes of the block for the two ways; facts: what only one of them uses
def case.right(-F: Type, facts: F, +a: Cd.Atom, +k: List<&2, Word(8n)>, +r0: Nat, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +ka: R.True(K.Sh.is_term(K.Atom.sh(a, R.Cx.defs(x), Re.Lvs.shs(ls)))), +few: R.True(Nat.is_lt(r0, 16n)), +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>,
  hr: C.Here(Cd.Code.case{a, k, r0, h1, m1}, ls, n, g, x, n0, env, fs),
  kh: @facts: F -> @lo: Ap.Loc(C.Atom.at(ls, a)) -> @+env2: Fl.Val -> @here: C.Here(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{hc, env2, fs}),
  km: @facts: F -> @lo: Ap.Loc(C.Atom.at(ls, a)) -> @+env2: Fl.Val -> @here: C.Here(m1, ls, 1n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{C.Apart.code(C.Atom.at(ls, a), z => Fa.Code.or(hc, mc, ch => cm => Fl.Code.norm{C.Atom.at(ls, a), Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}})), env, fs}):
  En.here.use(Cd.Code.case{a, k, r0, h1, m1}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{C.Apart.code(C.Atom.at(ls, a), z => Fa.Code.or(hc, mc, ch => cm => Fl.Code.norm{C.Atom.at(ls, a), Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}})), env, fs}), hr, m => xs => kf => l => e => i => s => b0 =>
    Bi.term.use(Cd.Atom.val(R.Cx.defs(x), xs, a), C.Atom.at(ls, a), R.Cx.env(x), env, N.Runs(p, x, n0, q, Fl.State{C.Apart.code(C.Atom.at(ls, a), z => Fa.Code.or(hc, mc, ch => cm => Fl.Code.norm{C.Atom.at(ls, a), Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}})), env, fs}), Se.atom.term(a, ls, xs, R.Cx.env(x), env, i, ka), y => e1 => i1 => t1 =>
      case.at(C.Atom.at(ls, a), F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, y, Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z => Cd.Step.with(z, v => Cd.Step.case(v, k, r0, h1, m1, xs, kf)), Cd.Atom.val(R.Cx.defs(x), xs, a), Some{y}, e1), few, i1, t1, kh, km)))
