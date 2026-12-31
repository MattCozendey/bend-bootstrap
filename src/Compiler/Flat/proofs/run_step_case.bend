# flat: the case of a constructor
# ===============================
#
# The block puts the value into its normal form, and asks for the label and for the number of
# fields. K goes on with the fields, or without them, or it is stuck.

import Base
import ../../../Shared/proofs/kit.bend as Ktp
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
import ../../Drive/proofs/tab_syms.bend as Sy
import ../../Drive/proofs/tab_right.bend as Tr
import ../../Drive/proofs/tab_start.bend as St
import ../../Drive/proofs/test_hit.bend as Hi
import ../../Drive/proofs/test_step.bend as Ts
import ../../Drive/proofs/test_arm.bend as Ta
# the laws val.norm and val.clean are filled in these files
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
import ../../Code/proofs/view.bend as Cv
import ../../../Shared/proofs/nums.bend as Nms

# New values
# ----------

def no.nil(m: Maybe<&2, Cd.Val>) -> Maybe<&2, Cd.Val>:
  match m:
    case Some{Cd.Val.nil{}}:
      None{}
    case m0:
      m0

def nil.con(-z: Cd.Val, -ys: Cd.Val, d: {Some{Cd.Val.nil{}} == Some{Cd.Val.con{z, ys}} : Maybe<&2, Cd.Val>}) -> {None{} == Some{Cd.Val.con{z, ys}} : Maybe<&2, Cd.Val>}:
  Equal.cong(Maybe<&2, Cd.Val>, Maybe<&2, Cd.Val>, m => no.nil(m), Some{Cd.Val.nil{}}, Some{Cd.Val.con{z, ys}}, d)

# the block has the values vs after the first i ones: they are new levels
def news.are(zs: Cd.Val, vs: Fl.Val, +env: Fl.Val, +i: Nat, +E: D.Env, +s: {Fl.Val.length(env) == i : Nat}, +d: R.Is(D.Val.den(E, vs), zs), +t: R.True(Ks.Val.are_terms(zs))) ->
  Re.Lvs.are(Ps.Lvs.terms(Fl.Val.length(vs), i), E, Fl.Val.append(env, vs), zs):
  match zs:
    case Cd.Val.con{+z, +ys}:
      match vs:
        case Fl.Val.con{+a, +b}:
          +ab = {Sy.cons.at(D.Val.den(E, a), D.Val.den(E, b), z, ys, d) : R.P2(R.Is(D.Val.den(E, a), z), R.Is(D.Val.den(E, b), ys))}
          (((%s : R.Is(D.Vals.den(Fl.Val.at(Fl.Val.append(env, Fl.Val.con{a, b}), _), E), z); Hi.vals.den(Fl.Val.at(Fl.Val.append(env, Fl.Val.con{a, b}), Fl.Val.length(env)), a, E, z, Hi.vals.at(env, a, b), Tk.fst(R.Is(D.Val.den(E, a), z), R.Is(D.Val.den(E, b), ys), ab))),
            Tk.and.l(Ks.Val.is_term(z), Ks.Val.are_terms(ys), t)),
            (%Equal.sym(Fl.Val, Fl.Val.append(env, Fl.Val.con{a, b}), Fl.Val.append(Fl.Val.snoc(env, a), b), Hi.vals.snoc(env, a, b)) : Re.Lvs.are(Ps.Lvs.terms(Fl.Val.length(b), 1n+i), E, _, ys);
              news.are(ys, b, Fl.Val.snoc(env, a), 1n+i, E, Op.last.length(env, a, i, s), Tk.snd(R.Is(D.Val.den(E, a), z), R.Is(D.Val.den(E, b), ys), ab), Tk.and.r(Ks.Val.is_term(z), Ks.Val.are_terms(ys), t))))
        case Fl.Val.lab{+c0}:
          Tr.not.con(Fl.Val.lab{c0}, E, z, ys, Re.Lvs.are(Ps.Lvs.terms(0n, i), E, Fl.Val.append(env, Fl.Val.lab{c0}), Cd.Val.con{z, ys}), d, {==})
        case Fl.Val.rfl{}:
          Tr.not.con(Fl.Val.rfl{}, E, z, ys, Re.Lvs.are(Ps.Lvs.terms(0n, i), E, Fl.Val.append(env, Fl.Val.rfl{}), Cd.Val.con{z, ys}), d, {==})
        case Fl.Val.opq{}:
          Tr.not.con(Fl.Val.opq{}, E, z, ys, Re.Lvs.are(Ps.Lvs.terms(0n, i), E, Fl.Val.append(env, Fl.Val.opq{}), Cd.Val.con{z, ys}), d, {==})
        case Fl.Val.tup{+c0, +c1, +c2}:
          Tr.not.con(Fl.Val.tup{c0, c1, c2}, E, z, ys, Re.Lvs.are(Ps.Lvs.terms(0n, i), E, Fl.Val.append(env, Fl.Val.tup{c0, c1, c2}), Cd.Val.con{z, ys}), d, {==})
        case Fl.Val.ctor{+c0, +c1}:
          Tr.not.con(Fl.Val.ctor{c0, c1}, E, z, ys, Re.Lvs.are(Ps.Lvs.terms(0n, i), E, Fl.Val.append(env, Fl.Val.ctor{c0, c1}), Cd.Val.con{z, ys}), d, {==})
        case Fl.Val.nat{+c0}:
          Tr.not.con(Fl.Val.nat{c0}, E, z, ys, Re.Lvs.are(Ps.Lvs.terms(0n, i), E, Fl.Val.append(env, Fl.Val.nat{c0}), Cd.Val.con{z, ys}), d, {==})
        case Fl.Val.u32{+c0}:
          Tr.not.con(Fl.Val.u32{c0}, E, z, ys, Re.Lvs.are(Ps.Lvs.terms(0n, i), E, Fl.Val.append(env, Fl.Val.u32{c0}), Cd.Val.con{z, ys}), d, {==})
        case Fl.Val.word{+c0, +c1}:
          Tr.not.con(Fl.Val.word{c0, c1}, E, z, ys, Re.Lvs.are(Ps.Lvs.terms(0n, i), E, Fl.Val.append(env, Fl.Val.word{c0, c1}), Cd.Val.con{z, ys}), d, {==})
        case Fl.Val.fun{+c0, +c1}:
          Tr.not.con(Fl.Val.fun{c0, c1}, E, z, ys, Re.Lvs.are(Ps.Lvs.terms(0n, i), E, Fl.Val.append(env, Fl.Val.fun{c0, c1}), Cd.Val.con{z, ys}), d, {==})
        case Fl.Val.exp{+c0, +c1}:
          Tr.not.con(Fl.Val.exp{c0, c1}, E, z, ys, Re.Lvs.are(Ps.Lvs.terms(0n, i), E, Fl.Val.append(env, Fl.Val.exp{c0, c1}), Cd.Val.con{z, ys}), d, {==})
        case Fl.Val.nil{}:
          Ki.none.some(Cd.Val, Re.Lvs.are(Ps.Lvs.terms(0n, i), E, Fl.Val.append(env, Fl.Val.nil{}), Cd.Val.con{z, ys}), Cd.Val.con{z, ys}, nil.con(z, ys, d))
        case Fl.Val.odd{+c0}:
          Ki.none.some(Cd.Val, Re.Lvs.are(Ps.Lvs.terms(0n, i), E, Fl.Val.append(env, Fl.Val.odd{c0}), Cd.Val.con{z, ys}), Cd.Val.con{z, ys}, d)
    case Cd.Val.nil{}:
      %Equal.sym(Nat, Fl.Val.length(vs), 0n, St.den.length(vs, E, Cd.Val.nil{}, d)) : Re.Lvs.are(Ps.Lvs.terms(_, i), E, Fl.Val.append(env, vs), Cd.Val.nil{})
      Unit{}
    case Cd.Val.lab{+c0}:
      Tk.ff(Re.Lvs.are(Ps.Lvs.terms(Fl.Val.length(vs), i), E, Fl.Val.append(env, vs), Cd.Val.lab{c0}), t)
    case Cd.Val.rfl{}:
      Tk.ff(Re.Lvs.are(Ps.Lvs.terms(Fl.Val.length(vs), i), E, Fl.Val.append(env, vs), Cd.Val.rfl{}), t)
    case Cd.Val.opq{}:
      Tk.ff(Re.Lvs.are(Ps.Lvs.terms(Fl.Val.length(vs), i), E, Fl.Val.append(env, vs), Cd.Val.opq{}), t)
    case Cd.Val.tup{+c0, +c1, +c2}:
      Tk.ff(Re.Lvs.are(Ps.Lvs.terms(Fl.Val.length(vs), i), E, Fl.Val.append(env, vs), Cd.Val.tup{c0, c1, c2}), t)
    case Cd.Val.fun{+c0, +c1, +c2}:
      Tk.ff(Re.Lvs.are(Ps.Lvs.terms(Fl.Val.length(vs), i), E, Fl.Val.append(env, vs), Cd.Val.fun{c0, c1, c2}), t)
    case Cd.Val.exp{+c0, +c1}:
      Tk.ff(Re.Lvs.are(Ps.Lvs.terms(Fl.Val.length(vs), i), E, Fl.Val.append(env, vs), Cd.Val.exp{c0, c1}), t)
    case Cd.Val.pap{+c0, +c1, +c2}:
      Tk.ff(Re.Lvs.are(Ps.Lvs.terms(Fl.Val.length(vs), i), E, Fl.Val.append(env, vs), Cd.Val.pap{c0, c1, c2}), t)

# Steps of Flow
# -------------

def arm.step(-w: Fl.Val, -k: List<&2, Word(8n)>, -r0: Nat, -hc: Fl.Code, -mc: Fl.Code, -env1: Fl.Val, -n: Nat, -fs: List<&2, Fl.Frame>, -bs: List<&2, Fl.Block>, e: {Fl.Val.at(env1, n) == Some{w} : Maybe<&2, Fl.Val>}) ->
  {Fl.State.step(bs, Fl.State{Fl.Code.arm{Fl.Atom.loc{n}, k, r0, hc, Fl.Code.stuck{}, mc}, env1, fs}) == Fl.Step.arm(w, k, r0, hc, Fl.Code.stuck{}, mc, env1, fs) : Fl.Step}:
  Equal.cong(Maybe<&2, Fl.Val>, Fl.Step, z => Fl.Step.with(z, v => Fl.Step.arm(v, k, r0, hc, Fl.Code.stuck{}, mc, env1, fs)), Fl.Val.at(env1, n), Some{w}, e)

# the arm finds the constructor j with the fields vs
def arm.view(w: Fl.Val, -k: List<&2, Word(8n)>, -r0: Nat, -hc: Fl.Code, -mc: Fl.Code, -env1: Fl.Val, -fs: List<&2, Fl.Frame>, -j: List<&2, Word(8n)>, -vs: Fl.Val, e: {Fl.Val.view(w) == Some{Fl.View{j, vs}} : Maybe<&2, Fl.View>}) ->
  {Fl.Step.arm(w, k, r0, hc, Fl.Code.stuck{}, mc, env1, fs) == Fl.Step.arm.if(Sd.Name.is_eq(j, k), r0, vs, hc, Fl.Code.stuck{}, mc, env1, fs) : Fl.Step}:
  match w:
    case Fl.Val.odd{+c0}:
      Ki.none.some(Fl.View, {Fl.Step.arm(Fl.Val.odd{c0}, k, r0, hc, Fl.Code.stuck{}, mc, env1, fs) == Fl.Step.arm.if(Sd.Name.is_eq(j, k), r0, vs, hc, Fl.Code.stuck{}, mc, env1, fs) : Fl.Step}, Fl.View{j, vs}, e)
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
      Equal.cong(Maybe<&2, Fl.Val>, Fl.Step, z => Fl.Step.bind(z, c, env, fs), Fl.Val.norm(u), Some{w}, ew)), {==}, {==},
    Sk.quiet(p, x, n0, q, Fl.State{c, env1, fs}, s2, Equal.trans(Fl.Step, Fl.State.step(bs, Fl.State{c, env1, fs}), Fl.Step.arm(w, k, r0, hc, Fl.Code.stuck{}, mc, env1, fs), Fl.Step.next{s2}, arm.step(w, k, r0, hc, mc, env1, n, fs, bs, Ap.last.at(env, w, n, s)), ea), {==}, {==}, h))

# The three ways
# --------------

# the constructor has the label and the fields: they are new values. w: the normal form
def way.hit(-F: Type, facts: F, +k: List<&2, Word(8n)>, +r0: Nat, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +a: Cd.Atom, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)), +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, +b0: N.Below(R.Cx.env(x), g, fs, kf),
  +j0: Nat, +y: Cd.Val, +u: Fl.Val, +e2: {Fl.Atom.val(env, Fl.Atom.loc{j0}) == Some{u} : Maybe<&2, Fl.Val>}, +tu: R.True(Fl.Val.is_term(u)), +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}) == Cd.Step.case(y, k, r0, h1, m1, xs, kf) : Cd.Step},
  +w: Fl.Val, +ew: {Fl.Val.norm(u) == Some{w} : Maybe<&2, Fl.Val>}, +j: List<&2, Word(8n)>, +vs: Fl.Val, +zs: Cd.Val, +e1: {Fl.Val.view(w) == Some{Fl.View{j, vs}} : Maybe<&2, Fl.View>}, +d: R.Is(D.Val.den(R.Cx.env(x), vs), zs), +v: R.View(y, j, Fl.Val.length(vs), zs),
  +t: R.True(Ks.Val.are_terms(zs)), +eb: {Sd.Name.is_eq(j, k) == True{} : Bool}, +ef: {Nat.is_eq(r0, Fl.Val.length(vs)) == True{} : Bool}, kh: @facts: F -> @+env2: Fl.Val -> @here: C.Here(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{hc, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Code.or(hc, mc, ch => cm => Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}}), env, fs}):
  +env1 = {Fl.Val.snoc(env, w) : Fl.Val}
  +env2 = {Fl.Val.append(env1, vs) : Fl.Val}
  +er = {Equal.sym(Nat, r0, Fl.Val.length(vs), Nu.eq.nat(r0, Fl.Val.length(vs), ef)) : {Fl.Val.length(vs) == r0 : Nat}}
  +s1 = {Op.last.length(env, w, n, s) : {Fl.Val.length(env1) == 1n+n : Nat}}
  +h = {kh(facts)(env2)(Bi.here.next(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), g, x, n0, env2, fs, m, Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}, Cd.Val.append(xs, zs), kf, l, e,
    Equal.trans(Cd.Step, Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}), Cd.Step.case(y, k, r0, h1, m1, xs, kf), Cd.Step.next{Cd.State{h1, Cd.Val.append(xs, zs), kf}}, st,
      (%er : {Cd.Step.case(y, k, _, h1, m1, xs, kf) == Cd.Step.next{Cd.State{h1, Cd.Val.append(xs, zs), kf}} : Cd.Step}; Ts.step.hit(y, j, Fl.Val.length(vs), zs, k, h1, m1, xs, kf, v, eb))),
    Se.append.are(ls, Ps.Lvs.terms(r0, 1n+n), xs, zs, R.Cx.env(x), env2, Se.levels.more(ls, R.Cx.env(x), env, env2, xs, Op.more.trans(env, env1, env2, Tk.snoc.more(env, w), Tk.more.append(env1, vs)), i),
      (%er : Re.Lvs.are(Ps.Lvs.terms(_, 1n+n), R.Cx.env(x), env2, zs); news.are(zs, vs, env1, 1n+n, R.Cx.env(x), s1, d, t))),
    Equal.trans(Nat, Fl.Val.length(env2), Nat.add(Fl.Val.length(env1), Fl.Val.length(vs)), Nat.add(r0, 1n+n), Hi.vals.length(env1, vs),
      (%er : {Nat.add(Fl.Val.length(env1), Fl.Val.length(vs)) == Nat.add(_, 1n+n) : Nat}; %s1 : {Nat.add(Fl.Val.length(env1), Fl.Val.length(vs)) == Nat.add(Fl.Val.length(vs), _) : Nat}; Ktp.add.comm(Fl.Val.length(env1), Fl.Val.length(vs)))), b0)) : N.Runs(p, x, n0, q, Fl.State{hc, env2, fs})}
  Sk.or.first(hc, mc, ch => cm => Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}}, p, x, n0, q, env, fs, env2, fs, h, two.steps(hc, mc, k, r0, j0, n, w, Fl.State{hc, env2, fs}, p, x, n0, q, env, fs, s, u, e2, tu, ew,
    Equal.trans(Fl.Step, Fl.Step.arm(w, k, r0, hc, Fl.Code.stuck{}, mc, Fl.Val.snoc(env, w), fs), Fl.Step.arm.if(Sd.Name.is_eq(j, k), r0, vs, hc, Fl.Code.stuck{}, mc, Fl.Val.snoc(env, w), fs), Fl.Step.next{Fl.State{hc, env2, fs}}, arm.view(w, k, r0, hc, mc, env1, fs, j, vs, e1),
      (%Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb) : {Fl.Step.arm.if(_, r0, vs, hc, Fl.Code.stuck{}, mc, env1, fs) == Fl.Step.next{Fl.State{hc, env2, fs}} : Fl.Step};
        %Equal.sym(Bool, Nat.is_eq(r0, Fl.Val.length(vs)), True{}, ef) : {Fl.Step.arm.hit(_, vs, hc, Fl.Code.stuck{}, env1, fs) == Fl.Step.next{Fl.State{hc, env2, fs}} : Fl.Step}; {==})), h), z => z)

# it has another label
def way.miss(-F: Type, facts: F, +k: List<&2, Word(8n)>, +r0: Nat, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +a: Cd.Atom, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)), +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, +b0: N.Below(R.Cx.env(x), g, fs, kf),
  +j0: Nat, +y: Cd.Val, +u: Fl.Val, +e2: {Fl.Atom.val(env, Fl.Atom.loc{j0}) == Some{u} : Maybe<&2, Fl.Val>}, +tu: R.True(Fl.Val.is_term(u)), +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}) == Cd.Step.case(y, k, r0, h1, m1, xs, kf) : Cd.Step},
  +w: Fl.Val, +ew: {Fl.Val.norm(u) == Some{w} : Maybe<&2, Fl.Val>}, +ea: {Fl.Step.arm(w, k, r0, hc, Fl.Code.stuck{}, mc, Fl.Val.snoc(env, w), fs) == Fl.Step.next{Fl.State{mc, Fl.Val.snoc(env, w), fs}} : Fl.Step}, +ek: {Cd.Step.case(y, k, r0, h1, m1, xs, kf) == Cd.Step.next{Cd.State{m1, xs, kf}} : Cd.Step}, km: @facts: F -> @+env2: Fl.Val -> @here: C.Here(m1, ls, 1n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Code.or(hc, mc, ch => cm => Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}}), env, fs}):
  +env1 = {Fl.Val.snoc(env, w) : Fl.Val}
  +h = {km(facts)(env1)(Bi.here.next(m1, ls, 1n+n, g, x, n0, env1, fs, m, Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}, xs, kf, l, e,
    Equal.trans(Cd.Step, Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}), Cd.Step.case(y, k, r0, h1, m1, xs, kf), Cd.Step.next{Cd.State{m1, xs, kf}}, st, ek),
    Se.levels.more(ls, R.Cx.env(x), env, env1, xs, Tk.snoc.more(env, w), i), Op.last.length(env, w, n, s), b0)) : N.Runs(p, x, n0, q, Fl.State{mc, env1, fs})}
  Sk.or.second(hc, mc, ch => cm => Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}}, p, x, n0, q, env, fs, env1, fs, h, two.steps(hc, mc, k, r0, j0, n, w, Fl.State{mc, env1, fs}, p, x, n0, q, env, fs, s, u, e2, tu, ew, ea, h), z => z)

# it has the label and another number of fields
def way.stop(+k: List<&2, Word(8n)>, +r0: Nat, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +p: Fs.Prog, +x: R.Cx, +n: Nat, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +a: Cd.Atom, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}} : Cd.Step}, +s: {Fl.Val.length(env) == n : Nat},
  +g: Bool, +b0: N.Below(R.Cx.env(x), g, fs, kf), +j0: Nat, +y: Cd.Val, +u: Fl.Val, +e2: {Fl.Atom.val(env, Fl.Atom.loc{j0}) == Some{u} : Maybe<&2, Fl.Val>}, +tu: R.True(Fl.Val.is_term(u)), +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}) == Cd.Step.case(y, k, r0, h1, m1, xs, kf) : Cd.Step},
  +w: Fl.Val, +ew: {Fl.Val.norm(u) == Some{w} : Maybe<&2, Fl.Val>}, +ea: {Fl.Step.arm(w, k, r0, hc, Fl.Code.stuck{}, mc, Fl.Val.snoc(env, w), fs) == Fl.Step.next{Fl.State{Fl.Code.stuck{}, Fl.Val.snoc(env, w), fs}} : Fl.Step}, +ek: {Cd.Step.case(y, k, r0, h1, m1, xs, kf) == Cd.Step.stuck{} : Cd.Step}) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Code.or(hc, mc, ch => cm => Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}}), env, fs}):
  +stk = {(Sk.stuck.now(x, m, Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}, e, Equal.trans(Cd.Step, Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}), Cd.Step.case(y, k, r0, h1, m1, xs, kf), Cd.Step.stuck{}, st, ek)), Kt.stands.of(x, g, fs, kf, b0, Kt.made.now(x, m, Cd.Code.case{a, k, r0, h1, m1}, xs, kf, e))) : N.Halts(x, fs)}
  Sk.or.stuck(hc, mc, ch => cm => Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}}, p, x, n0, q, env, fs, stk, two.steps(hc, mc, k, r0, j0, n, w, Fl.State{Fl.Code.stuck{}, Fl.Val.snoc(env, w), fs}, p, x, n0, q, env, fs, s, u, e2, tu, ew, ea, Sk.stuck.runs(p, x, n0, q, Fl.Val.snoc(env, w), fs, stk)))

# The normal form
# ---------------

# it is the constructor j with the fields vs
def view.if(same: Bool, full: Bool, -F: Type, facts: F, +k: List<&2, Word(8n)>, +r0: Nat, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +a: Cd.Atom, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)), +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, +b0: N.Below(R.Cx.env(x), g, fs, kf),
  +j0: Nat, +y: Cd.Val, +u: Fl.Val, +e2: {Fl.Atom.val(env, Fl.Atom.loc{j0}) == Some{u} : Maybe<&2, Fl.Val>}, +tu: R.True(Fl.Val.is_term(u)), +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}) == Cd.Step.case(y, k, r0, h1, m1, xs, kf) : Cd.Step},
  +w: Fl.Val, +ew: {Fl.Val.norm(u) == Some{w} : Maybe<&2, Fl.Val>}, +j: List<&2, Word(8n)>, +vs: Fl.Val, +zs: Cd.Val, +e1: {Fl.Val.view(w) == Some{Fl.View{j, vs}} : Maybe<&2, Fl.View>}, +d: R.Is(D.Val.den(R.Cx.env(x), vs), zs), +v: R.View(y, j, Fl.Val.length(vs), zs),
  +t: R.True(Ks.Val.are_terms(zs)), +eb: {Sd.Name.is_eq(j, k) == same : Bool}, +ef: {Nat.is_eq(r0, Fl.Val.length(vs)) == full : Bool}, kh: @facts: F -> @+env2: Fl.Val -> @here: C.Here(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{hc, env2, fs}),
  km: @facts: F -> @+env2: Fl.Val -> @here: C.Here(m1, ls, 1n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Code.or(hc, mc, ch => cm => Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}}), env, fs}):
  match same full:
    case True{} True{}:
      way.hit(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, w, ew, j, vs, zs, e1, d, v, t, eb, ef, kh)
    case True{} False{}:
      way.stop(k, r0, h1, m1, hc, mc, p, x, n, n0, q, env, fs, m, a, xs, kf, e, s, g, b0, j0, y, u, e2, tu, st, w, ew,
        Equal.trans(Fl.Step, Fl.Step.arm(w, k, r0, hc, Fl.Code.stuck{}, mc, Fl.Val.snoc(env, w), fs), Fl.Step.arm.if(Sd.Name.is_eq(j, k), r0, vs, hc, Fl.Code.stuck{}, mc, Fl.Val.snoc(env, w), fs), Fl.Step.next{Fl.State{Fl.Code.stuck{}, Fl.Val.snoc(env, w), fs}}, arm.view(w, k, r0, hc, mc, Fl.Val.snoc(env, w), fs, j, vs, e1),
          (%Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb) : {Fl.Step.arm.if(_, r0, vs, hc, Fl.Code.stuck{}, mc, Fl.Val.snoc(env, w), fs) == Fl.Step.next{Fl.State{Fl.Code.stuck{}, Fl.Val.snoc(env, w), fs}} : Fl.Step};
            %Equal.sym(Bool, Nat.is_eq(r0, Fl.Val.length(vs)), False{}, ef) : {Fl.Step.arm.hit(_, vs, hc, Fl.Code.stuck{}, Fl.Val.snoc(env, w), fs) == Fl.Step.next{Fl.State{Fl.Code.stuck{}, Fl.Val.snoc(env, w), fs}} : Fl.Step}; {==})),
        Ts.step.other(y, j, Fl.Val.length(vs), zs, k, r0, h1, m1, xs, kf, v, eb, Ta.not.eq(r0, Fl.Val.length(vs), ef)))
    case False{} _:
      way.miss(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, w, ew,
        Equal.trans(Fl.Step, Fl.Step.arm(w, k, r0, hc, Fl.Code.stuck{}, mc, Fl.Val.snoc(env, w), fs), Fl.Step.arm.if(Sd.Name.is_eq(j, k), r0, vs, hc, Fl.Code.stuck{}, mc, Fl.Val.snoc(env, w), fs), Fl.Step.next{Fl.State{mc, Fl.Val.snoc(env, w), fs}}, arm.view(w, k, r0, hc, mc, Fl.Val.snoc(env, w), fs, j, vs, e1),
          (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, eb) : {Fl.Step.arm.if(_, r0, vs, hc, Fl.Code.stuck{}, mc, Fl.Val.snoc(env, w), fs) == Fl.Step.next{Fl.State{mc, Fl.Val.snoc(env, w), fs}} : Fl.Step}; {==})),
        Ts.step.miss(y, j, Fl.Val.length(vs), zs, k, r0, h1, m1, xs, kf, v, eb), km)

def Viewed(-w: Fl.Val, -E: D.Env, -y: Cd.Val) -> Data:
  Sigma<&2, &2, List<&2, Word(8n)>, j => Sigma<&2, &2, Fl.Val, vs => Sigma<&2, &2, Cd.Val, zs => R.P3({Fl.Val.view(w) == Some{Fl.View{j, vs}} : Maybe<&2, Fl.View>}, R.Is(D.Val.den(E, vs), zs), R.View(y, j, Fl.Val.length(vs), zs))>>>

def view.ok(-F: Type, facts: F, +k: List<&2, Word(8n)>, +r0: Nat, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +a: Cd.Atom, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)), +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, +b0: N.Below(R.Cx.env(x), g, fs, kf),
  +j0: Nat, +y: Cd.Val, +u: Fl.Val, +e2: {Fl.Atom.val(env, Fl.Atom.loc{j0}) == Some{u} : Maybe<&2, Fl.Val>}, +tu: R.True(Fl.Val.is_term(u)), +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}) == Cd.Step.case(y, k, r0, h1, m1, xs, kf) : Cd.Step},
  +w: Fl.Val, +ew: {Fl.Val.norm(u) == Some{w} : Maybe<&2, Fl.Val>}, +cy: R.True(Ks.Val.is_clean(y)), h: Viewed(w, R.Cx.env(x), y), kh: @facts: F -> @+env2: Fl.Val -> @here: C.Here(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{hc, env2, fs}),
  km: @facts: F -> @+env2: Fl.Val -> @here: C.Here(m1, ls, 1n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Code.or(hc, mc, ch => cm => Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}}), env, fs}):
  (+j, (+vs, (+zs, (e1, (d, v0))))) = h
  +v = {v0 : R.View(y, j, Fl.Val.length(vs), zs)}
  view.if(Sd.Name.is_eq(j, k), Nat.is_eq(r0, Fl.Val.length(vs)), F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, w, ew, j, vs, zs, e1, d, v, Ta.view.terms(y, j, Fl.Val.length(vs), zs, v, cy), {==}, {==}, kh, km)

# it is no constructor of 15 fields or fewer
def odd.if(same: Bool, -F: Type, facts: F, +k: List<&2, Word(8n)>, +r0: Nat, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +a: Cd.Atom, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)), +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, +b0: N.Below(R.Cx.env(x), g, fs, kf),
  +j0: Nat, +y: Cd.Val, +u: Fl.Val, +e2: {Fl.Atom.val(env, Fl.Atom.loc{j0}) == Some{u} : Maybe<&2, Fl.Val>}, +tu: R.True(Fl.Val.is_term(u)), +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}) == Cd.Step.case(y, k, r0, h1, m1, xs, kf) : Cd.Step},
  +j: List<&2, Word(8n)>, +ew: {Fl.Val.norm(u) == Some{Fl.Val.odd{j}} : Maybe<&2, Fl.Val>}, +t0: Cd.Val, +few: R.True(Nat.is_lt(r0, Nms.n16())), +c1: {R.K.view(y) == Some{R.Ctor{j, t0}} : Maybe<&2, R.Ctor>}, +c2: {R.K.count(15n, t0) == None{} : Maybe<&2, Nat>}, +eb: {Sd.Name.is_eq(j, k) == same : Bool},
  km: @facts: F -> @+env2: Fl.Val -> @here: C.Here(m1, ls, 1n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Code.or(hc, mc, ch => cm => Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}}), env, fs}):
  match same:
    case True{}:
      way.stop(k, r0, h1, m1, hc, mc, p, x, n, n0, q, env, fs, m, a, xs, kf, e, s, g, b0, j0, y, u, e2, tu, st, Fl.Val.odd{j}, ew,
        (%Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb) : {Fl.Step.pick(_, Fl.Code.stuck{}, mc, Fl.Val.snoc(env, Fl.Val.odd{j}), fs) == Fl.Step.next{Fl.State{Fl.Code.stuck{}, Fl.Val.snoc(env, Fl.Val.odd{j}), fs}} : Fl.Step}; {==}),
        Equal.trans(Cd.Step, Cd.Step.case(y, k, r0, h1, m1, xs, kf), Cd.Step.case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(r0, t0), h1, m1, xs, kf), Cd.Step.stuck{}, Ts.case.view(y, j, t0, k, r0, h1, m1, xs, kf, c1),
          Ts.case.other(Sd.Name.is_eq(j, k), Cd.Val.fields(r0, t0), h1, m1, xs, kf, eb, Ta.fields.far(Cd.Val.fields(r0, t0), r0, t0, few, c2, {==}))))
    case False{}:
      way.miss(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.odd{j}, ew,
        (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, eb) : {Fl.Step.pick(_, Fl.Code.stuck{}, mc, Fl.Val.snoc(env, Fl.Val.odd{j}), fs) == Fl.Step.next{Fl.State{mc, Fl.Val.snoc(env, Fl.Val.odd{j}), fs}} : Fl.Step}; {==}),
        Equal.trans(Cd.Step, Cd.Step.case(y, k, r0, h1, m1, xs, kf), Cd.Step.case.if(Sd.Name.is_eq(j, k), Cd.Val.fields(r0, t0), h1, m1, xs, kf), Cd.Step.next{Cd.State{m1, xs, kf}}, Ts.case.view(y, j, t0, k, r0, h1, m1, xs, kf, c1),
          Ts.case.miss(Sd.Name.is_eq(j, k), Cd.Val.fields(r0, t0), h1, m1, xs, kf, eb)), km)

def norm.ok(w: Fl.Val, -F: Type, facts: F, +k: List<&2, Word(8n)>, +r0: Nat, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +a: Cd.Atom, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)), +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, +b0: N.Below(R.Cx.env(x), g, fs, kf),
  +j0: Nat, +y: Cd.Val, +u: Fl.Val, +e2: {Fl.Atom.val(env, Fl.Atom.loc{j0}) == Some{u} : Maybe<&2, Fl.Val>}, +tu: R.True(Fl.Val.is_term(u)), +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}) == Cd.Step.case(y, k, r0, h1, m1, xs, kf) : Cd.Step},
  +ew: {Fl.Val.norm(u) == Some{w} : Maybe<&2, Fl.Val>}, +few: R.True(Nat.is_lt(r0, Nms.n16())), +cy: R.True(Ks.Val.is_clean(y)), h: R.Norm(w, R.Cx.env(x), y), kh: @facts: F -> @+env2: Fl.Val -> @here: C.Here(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{hc, env2, fs}),
  km: @facts: F -> @+env2: Fl.Val -> @here: C.Here(m1, ls, 1n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Code.or(hc, mc, ch => cm => Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}}), env, fs}):
  match w:
    case Fl.Val.odd{+j}:
      (+t0, (+c1, +c2)) = h
      odd.if(Sd.Name.is_eq(j, k), F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, j, ew, t0, few, c1, c2, {==}, km)
    case Fl.Val.lab{+c0}:
      view.ok(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.lab{c0}, ew, cy, h, kh, km)
    case Fl.Val.rfl{}:
      view.ok(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.rfl{}, ew, cy, h, kh, km)
    case Fl.Val.opq{}:
      view.ok(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.opq{}, ew, cy, h, kh, km)
    case Fl.Val.tup{+c0, +c1, +c2}:
      view.ok(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.tup{c0, c1, c2}, ew, cy, h, kh, km)
    case Fl.Val.ctor{+c0, +c1}:
      view.ok(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.ctor{c0, c1}, ew, cy, h, kh, km)
    case Fl.Val.nat{+c0}:
      view.ok(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.nat{c0}, ew, cy, h, kh, km)
    case Fl.Val.u32{+c0}:
      view.ok(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.u32{c0}, ew, cy, h, kh, km)
    case Fl.Val.word{+c0, +c1}:
      view.ok(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.word{c0, c1}, ew, cy, h, kh, km)
    case Fl.Val.fun{+c0, +c1}:
      view.ok(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.fun{c0, c1}, ew, cy, h, kh, km)
    case Fl.Val.exp{+c0, +c1}:
      view.ok(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.exp{c0, c1}, ew, cy, h, kh, km)
    case Fl.Val.nil{}:
      view.ok(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.nil{}, ew, cy, h, kh, km)
    case Fl.Val.con{+c0, +c1}:
      view.ok(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, Fl.Val.con{c0, c1}, ew, cy, h, kh, km)

def norm.some(w: Maybe<&2, Fl.Val>, -F: Type, facts: F, +k: List<&2, Word(8n)>, +r0: Nat, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +a: Cd.Atom, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)), +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, +b0: N.Below(R.Cx.env(x), g, fs, kf),
  +j0: Nat, +y: Cd.Val, +u: Fl.Val, +e2: {Fl.Atom.val(env, Fl.Atom.loc{j0}) == Some{u} : Maybe<&2, Fl.Val>}, +tu: R.True(Fl.Val.is_term(u)), +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}) == Cd.Step.case(y, k, r0, h1, m1, xs, kf) : Cd.Step},
  +ew: {Fl.Val.norm(u) == w : Maybe<&2, Fl.Val>}, +few: R.True(Nat.is_lt(r0, Nms.n16())), +cy: R.True(Ks.Val.is_clean(y)), h: V.Norm.is(w, R.Cx.env(x), y), kh: @facts: F -> @+env2: Fl.Val -> @here: C.Here(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{hc, env2, fs}),
  km: @facts: F -> @+env2: Fl.Val -> @here: C.Here(m1, ls, 1n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Code.or(hc, mc, ch => cm => Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}}), env, fs}):
  match w:
    case Some{+w1}:
      norm.ok(w1, F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, ew, few, cy, h, kh, km)
    case None{}:
      +c = {Fl.Code.arm{Fl.Atom.loc{n}, k, r0, hc, Fl.Code.stuck{}, mc} : Fl.Code}
      +stk = {(Sk.stuck.now(x, m, Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}, e, Equal.trans(Cd.Step, Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}), Cd.Step.case(y, k, r0, h1, m1, xs, kf), Cd.Step.stuck{}, st, Ts.case.none(y, k, r0, h1, m1, xs, kf, h))), Kt.stands.of(x, g, fs, kf, b0, Kt.made.now(x, m, Cd.Code.case{a, k, r0, h1, m1}, xs, kf, e))) : N.Halts(x, fs)}
      Sk.or.stuck(hc, mc, ch => cm => Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}}, p, x, n0, q, env, fs, stk, Kt.end(p, x, n0, q, Fl.State{Fl.Code.norm{Fl.Atom.loc{j0}, c}, env, fs},
        (Equal.trans(Fl.Step, Fl.State.step(Nil{}, Fl.State{Fl.Code.norm{Fl.Atom.loc{j0}, c}, env, fs}), Fl.Step.bind(Fl.Val.norm(u), c, env, fs), Fl.Step.stuck{}, Ap.norm.step(Fl.Atom.loc{j0}, c, env, fs, Nil{}, u, e2, tu),
          Equal.cong(Maybe<&2, Fl.Val>, Fl.Step, z => Fl.Step.bind(z, c, env, fs), Fl.Val.norm(u), None{}, ew)), stk)))

def case.val(-F: Type, facts: F, +k: List<&2, Word(8n)>, +r0: Nat, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +a: Cd.Atom, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)), +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, +b0: N.Below(R.Cx.env(x), g, fs, kf),
  +j0: Nat, +y: Cd.Val, +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}) == Cd.Step.case(y, k, r0, h1, m1, xs, kf) : Cd.Step}, +few: R.True(Nat.is_lt(r0, Nms.n16())), +ty: R.True(Ks.Val.is_term(y)),
  h: Sigma<&2, &2, Fl.Val, u => R.P3({Fl.Atom.val(env, Fl.Atom.loc{j0}) == Some{u} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), u), y), R.True(Fl.Val.is_term(u)))>, kh: @facts: F -> @+env2: Fl.Val -> @here: C.Here(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{hc, env2, fs}),
  km: @facts: F -> @+env2: Fl.Val -> @here: C.Here(m1, ls, 1n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Code.or(hc, mc, ch => cm => Fl.Code.norm{Fl.Atom.loc{j0}, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}}), env, fs}):
  (+u, (+e2, (+d1, tu))) = h
  norm.some(Fl.Val.norm(u), F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, u, e2, tu, st, {==}, few, V.val.clean(R.Cx.env(x), u, y, d1, ty), V.val.norm(R.Cx.env(x), u, y, d1), kh, km)

# The instruction
# ---------------

# K is stuck at a value that is no pair
def pair.none(y: Cd.Val, -k: List<&2, Word(8n)>, -r0: Nat, -h1: Cd.Code, -m1: Cd.Code, -xs: Cd.Val, -kf: List<&2, Cd.Frame>, h: {R.K.is_pair(y) == False{} : Bool}) -> {Cd.Step.case(y, k, r0, h1, m1, xs, kf) == Cd.Step.stuck{} : Cd.Step}:
  Cv.val.at.f(3n, Data, y,
    it => {Cd.Step.case(it, k, r0, h1, m1, xs, kf) == Cd.Step.stuck{} : Cd.Step},
    _ => {Cd.Step.stuck{} == Cd.Step.stuck{} : Cd.Step},
    it => result => @h: {R.K.is_pair(it) == False{} : Bool} -> result,
    _ => h => {==}, {==},
    +c0 => +c1 => +c2 => h => Tk.ft({Cd.Step.case(Cd.Val.tup{c0, c1, c2}, k, r0, h1, m1, xs, kf) == Cd.Step.stuck{} : Cd.Step}, h))(h)

def case.at(at: Fl.Atom, -F: Type, facts: F, +k: List<&2, Word(8n)>, +r0: Nat, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +a: Cd.Atom, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)), +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, +b0: N.Below(R.Cx.env(x), g, fs, kf),
  +y: Cd.Val, +st: {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}) == Cd.Step.case(y, k, r0, h1, m1, xs, kf) : Cd.Step}, +few: R.True(Nat.is_lt(r0, Nms.n16())), i1: Re.At.is(at, R.Cx.env(x), env, y), +ty: R.True(Ks.Val.is_term(y)),
  kh: @facts: F -> @lo: Ap.Loc(at) -> @+env2: Fl.Val -> @here: C.Here(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{hc, env2, fs}),
  km: @facts: F -> @lo: Ap.Loc(at) -> @+env2: Fl.Val -> @here: C.Here(m1, ls, 1n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{C.Apart.code(at, z => Fa.Code.or(hc, mc, ch => cm => Fl.Code.norm{at, Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}})), env, fs}):
  match at:
    case Fl.Atom.loc{+j0}:
      case.val(F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, j0, y, st, few, ty, Op.term.val(Fl.Atom.loc{j0}, R.Cx.env(x), env, y, i1, ty), f => kh(f)(Unit{}), f => km(f)(Unit{}))
    case Fl.Atom.imm{+v}:
      Sk.stuck.runs(p, x, n0, q, env, fs, (Sk.stuck.now(x, m, Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}, e, Equal.trans(Cd.Step, Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.case{a, k, r0, h1, m1}, xs, kf}), Cd.Step.case(y, k, r0, h1, m1, xs, kf), Cd.Step.stuck{}, st, pair.none(y, k, r0, h1, m1, xs, kf, Ap.imm.none(R.Cx.env(x), v, y, i1)))), Kt.stands.of(x, g, fs, kf, b0, Kt.made.now(x, m, Cd.Code.case{a, k, r0, h1, m1}, xs, kf, e))))

# LEMMA. hc, mc: the codes of the block for the two ways; facts: what only one of them uses
def case.right(-F: Type, facts: F, +a: Cd.Atom, +k: List<&2, Word(8n)>, +r0: Nat, +h1: Cd.Code, +m1: Cd.Code, +hc: Fl.Code, +mc: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, +ka: R.True(K.Sh.is_term(K.Atom.sh(a, R.Cx.defs(x), Re.Lvs.shs(ls)))), +few: R.True(Nat.is_lt(r0, Nms.n16())), +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>,
  hr: C.Here(Cd.Code.case{a, k, r0, h1, m1}, ls, n, g, x, n0, env, fs),
  kh: @facts: F -> @lo: Ap.Loc(C.Atom.at(ls, a)) -> @+env2: Fl.Val -> @here: C.Here(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{hc, env2, fs}),
  km: @facts: F -> @lo: Ap.Loc(C.Atom.at(ls, a)) -> @+env2: Fl.Val -> @here: C.Here(m1, ls, 1n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{mc, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{C.Apart.code(C.Atom.at(ls, a), z => Fa.Code.or(hc, mc, ch => cm => Fl.Code.norm{C.Atom.at(ls, a), Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}})), env, fs}):
  En.here.use(Cd.Code.case{a, k, r0, h1, m1}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{C.Apart.code(C.Atom.at(ls, a), z => Fa.Code.or(hc, mc, ch => cm => Fl.Code.norm{C.Atom.at(ls, a), Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}})), env, fs}), hr, m => xs => kf => l => e => i => s => b0 =>
    Bi.term.use(Cd.Atom.val(R.Cx.defs(x), xs, a), C.Atom.at(ls, a), R.Cx.env(x), env, N.Runs(p, x, n0, q, Fl.State{C.Apart.code(C.Atom.at(ls, a), z => Fa.Code.or(hc, mc, ch => cm => Fl.Code.norm{C.Atom.at(ls, a), Fl.Code.arm{Fl.Atom.loc{n}, k, r0, ch, Fl.Code.stuck{}, cm}})), env, fs}), Se.atom.term(a, ls, xs, R.Cx.env(x), env, i, ka), y => e1 => i1 => t1 =>
      case.at(C.Atom.at(ls, a), F, facts, k, r0, h1, m1, hc, mc, p, x, ls, n, g, n0, q, env, fs, m, a, xs, kf, l, e, i, s, b0, y, Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z => Cd.Step.with(z, v => Cd.Step.case(v, k, r0, h1, m1, xs, kf)), Cd.Atom.val(R.Cx.defs(x), xs, a), Some{y}, e1), few, i1, t1, kh, km)))
