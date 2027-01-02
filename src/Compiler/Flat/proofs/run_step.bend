# flat: the plain code does what K does
# =====================================
#
# LAW code.right (run_code.bend), by induction on the code of K: one lemma for each
# instruction (run_step_*.bend) gets the run of the code after it.

import Base
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/run_spec.bend as S
import ../../Drive/proofs/prog_homes.bend as H
import ../../Drive/proofs/val_spec.bend as V
import ../impl.bend as Fa
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_env.bend as Re
import ./run_code.bend as C
import ./run_spec.bend as Pr
import ./run_shapes.bend as F
import ./run_flat.bend as Ff
import ./special_pap.bend as Pa
import ./run_step_env.bend as Se
import ./run_step_ends.bend as En
import ./run_step_call.bend as Ca
import ./run_step_bind.bend as Bi
import ./run_step_apart.bend as Ap
import ./run_step_tests.bend as Te
import ./run_step_ways.bend as Wy
import ./run_step_lists.bend as Ls
import ./run_step_lit.bend as Lt
import ./run_step_sites.bend as Si
import ./run_step_case.bend as Cs
import ./run_step_parts.bend as Sp
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../Drive/proofs/val_kit.bend as Val
import ../../Drive/proofs/tab_kit.bend as Tab
import ../../../Shared/proofs/divide.bend as Div
import ../../../Shared/shared.bend as Sha
import ./run_step_op.bend as Run
import ./run_step_kit.bend as Run2
import ../../Drive/proofs/run_kit.bend as Run3
import ./run_step_needs.bend as Run4
import ../../Drive/proofs/call_defs.bend as Cal
import ../../Drive/proofs/code_run.bend as Cod
import ./run_places.bend as Run5
import ./run_step_held.bend as Run6
import ../../Drive/impl.bend as Imp
import ../../Drive/proofs/call_goes.bend as Cal2
import ./terms.bend as Te2

# The levels
# ----------

# what the levels say of their values, as run_shapes.bend wants it


def lv.good(l: Ps.Lv, +E: D.Env, +env: Fl.Val, +y: Cd.Val, i: Re.Lv.is(l, E, env, y)) -> F.Good(l):
  match l i:
    case Ps.Lv.term{Fl.Atom.loc{_}} _:
      Unit{}
    case Ps.Lv.term{Fl.Atom.imm{+v}} Tuple{Tuple{d, pv}, t}:
      (pv, Bi.fine.val(E, v, y, V.val.imm(E, v, y, d), t))
    case Ps.Lv.list{Fl.Atom.loc{_}, _} _:
      Unit{}
    case Ps.Lv.list{Fl.Atom.imm{+v}, +n} Tuple{Tuple{d, pv}, +lg}:
      {\{Tuple: \{False: \{Tuple: ev => ey => (ev, By.nat(n, n2 => @h2: K1.Yes(D.Val.is_long(n2, Cd.Val.nil{})) -> {n2 == 0n : Nat}, h2 => {==}, m => h2 => K1.ff({1n+m == 0n : Nat}, h2))((%ey : K1.Yes(D.Val.is_long(n, _)); lg))); \{}}; \{True: \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: eu => _ => K1.ff(F.Good(Ps.Lv.list{Fl.Atom.imm{v}, n}), (%eu : K1.Yes(Re.Imm.is_plain(_)); pv)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}}; \{}} : @c2: Ls.Lst(v, E, y) -> F.Good(Ps.Lv.list{Fl.Atom.imm{v}, n})}(Ls.lists(v, E, y, V.val.imm(E, v, y, d), Se.long.terms(n, y, lg)))
    case Ps.Lv.con{_, +a, +b} Tuple{_, Tuple{_, Tuple{+z, Tuple{+zs, Tuple{_, Tuple{ia, ib}}}}}}:
      (lv.good(a, E, env, z, ia), lv.good(b, E, env, zs, ib))

def lvs.sized(ls: List<&2, Ps.Lv>, +xs: Cd.Val, +E: D.Env, +env: Fl.Val, i: Re.Lvs.are(ls, E, env, xs)) -> F.Sized(ls):
  match ls:
    case Nil{}:
      Unit{}
    case Con{+l, +rest}:
      Se.con.use(xs, l, rest, E, env, z => F.Sized(ls), i, y => ys => a => r => (lv.good(l, E, env, y, a), lvs.sized(rest, ys, E, env, r)))

# The shapes of the atoms
# -----------------------

def apart.term(m: Maybe<&2, K.Sh>, -A: Data, h: K.Apart(m, A)) -> K1.Yes(K.Sh.is_term(m)):
  match m:
    case None{}:
      Empty.absurd(K1.Yes(K.Sh.is_term(m)), h)
    case Some{value}:
      match value:
        case K.Sh.term{}:
          {==}
        case K.Sh.lab{_}:
          {==}
        case K.Sh.bad{}:
          {==}
        case K.Sh.nil{}:
          Empty.absurd(K1.Yes(K.Sh.is_term(m)), h)
        case K.Sh.list{_}:
          Empty.absurd(K1.Yes(K.Sh.is_term(m)), h)
        case K.Sh.con{_, _}:
          Empty.absurd(K1.Yes(K.Sh.is_term(m)), h)

# a list that is known
def Known(-m: Maybe<&2, K.Sh>) -> Data:
  Sigma<&2, &2, K.Sh, s => K1.P2({m == Some{s} : Maybe<&2, K.Sh>}, K1.Yes(K.Sh.is_list(Some{s})))>

def Parts(-m: Maybe<&2, K.Sh>, -n: Maybe<&2, K.Sh>) -> Data:
  Sigma<&2, &2, K.Sh, s => Sigma<&2, &2, K.Sh, t => K1.P4({m == Some{s} : Maybe<&2, K.Sh>}, {n == Some{t} : Maybe<&2, K.Sh>}, K1.Yes(K.Sh.is_term(Some{s})), K1.Yes(K.Sh.is_list(Some{t})))>>

def made.known(m: Maybe<&2, K.Sh>, n: Maybe<&2, K.Sh>, -F: K.Sh -> Data, h: K.Made(m, n, F)) -> Parts(m, n):
  match m n:
    case Some{+s} Some{+t}:
      match h:
        case Tuple{a, Tuple{b, _}}:
          (s, (t, ({==}, ({==}, (a, b)))))
    case Some{_} None{}:
      Empty.absurd(Parts(m, n), h)
    case None{} +n0:
      Empty.absurd(Parts(m, n0), h)

# a def that K calls with some arguments
def Found(-m: Maybe<&2, Cd.Def>) -> Data:
  Sigma<&2, &2, List<&2, Word(8n)>, j => Sigma<&2, &2, Bool, dead => Sigma<&2, &2, Cd.Code, c => {m == Some{Cd.Def.fun{j, dead, c}} : Maybe<&2, Cd.Def>}>>>

def fun.found(m: Maybe<&2, Cd.Def>, h: K1.Yes(K.Def.is_fun(m))) -> Found(m):
  match m:
    case Some{Cd.Def.fun{+j, +dead, +c}}:
      (j, (dead, (c, {==})))
    case Some{Cd.Def.run{_, _}}:
      K1.ff(Found(m), h)
    case None{}:
      K1.ff(Found(m), h)

# The parts of what is known
# --------------------------

def three.use(-A: Data, -B: Data, -C: Data, -G: Type, h: K1.P3(A, B, C), f: @+a: A -> @+b: B -> @+c: C -> G) -> G:
  match h:
    case Tuple{a, Tuple{b, c}}:
      f(a)(b)(c)

def known.use(-m: Maybe<&2, K.Sh>, -G: Type, h: Known(m), f: @+s: K.Sh -> @+e: {m == Some{s} : Maybe<&2, K.Sh>} -> @+t: K1.Yes(K.Sh.is_list(Some{s})) -> G) -> G:
  match h:
    case Tuple{+s, Tuple{e, t}}:
      f(s)(e)(t)

# What a run can use once
# -----------------------

# what is known of the calls. Only the last instruction of a run needs it
def Facts(-p: Fs.Prog, -x: R.Cx, -ns: Nm.Trie<Fc.Info>) -> Type:
  Sigma<&1, &1, Pr.Infos.are_true(ns, R.Cx.env(x)), _ => Sigma<&1, &1, S.Entries(R.Cx.env(x)), _ => Pr.Trees(p, R.Cx.env(x))>>

def facts.infos(-p: Fs.Prog, -x: R.Cx, -ns: Nm.Trie<Fc.Info>, -G: Type, f: Facts(p, x, ns), k: @a: Pr.Infos.are_true(ns, R.Cx.env(x)) -> @b: S.Entries(R.Cx.env(x)) -> @c: Pr.Trees(p, R.Cx.env(x)) -> G) -> G:
  match f:
    case Tuple{a, Tuple{b, c}}:
      k(a)(b)(c)

# The induction
# -------------

# a: what is known of the code c before it runs
def code.go(c: Cd.Code, +p: Fs.Prog, +x: R.Cx, +real: N.Real(x), +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, facts: Facts(p, x, ns), +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, +a: Sp.Part(c, p, R.Cx.env(x), h, ns, ls, n, u, g), +n0: Nat, +q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +hr: C.Here(c, ls, n, g, x, n0, env, fs)) -> N.Runs(p, x, n0, q, Fl.State{C.Code.plain(c, Fa.Place{h, ns}, ls, n, u), env, fs}):
  match c:
    case Cd.Code.ret{+a1}:
      En.ret.right(a1, p, x, ls, n, g, Sp.part.kd(c, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env, fs, hr)
    case Cd.Code.lit{+v}:
      Lt.lit.right(v, p, x, ls, n, g, Sp.part.kd(c, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env, fs, hr)
    case Cd.Code.eval{+a1}:
      En.eval.right(a1, p, x, ls, n, g, Sp.part.kd(c, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env, fs, hr)
    case Cd.Code.app{+q0, +a1, +a2}:
      En.app.right(q0, a1, a2, p, x, ls, n, g, Sp.part.kd(c, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env, fs, hr)
    case Cd.Code.apply{+q0, +a1, +a2}:
      En.apply.right(q0, a1, a2, p, x, ls, n, g, Sp.part.kd(c, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env, fs, hr)
    case Cd.Code.min{+a1, +a2}:
      En.min.right(a1, a2, p, x, ls, n, g, Sp.part.kd(c, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env, fs, hr)
    case Cd.Code.stuck{}:
      En.stuck.right(p, x, ls, n, g, n0, q, env, fs, hr)
    case Cd.Code.call{+k, Nil{}}:
      Empty.absurd(N.Runs(p, x, n0, q, Fl.State{C.Code.plain(c, Fa.Place{h, ns}, ls, n, u), env, fs}), Sp.part.kd(c, p, R.Cx.env(x), h, ns, ls, n, u, g, a))
    case Cd.Code.call{+k, Con{+a1, +as}}:
      facts.infos(p, x, ns, N.Runs(p, x, n0, q, Fl.State{C.Code.plain(c, Fa.Place{h, ns}, ls, n, u), env, fs}), facts, infos => calls => trees => Ca.call.right(k, a1, as, p, x, real, h, ns, infos(k), calls, trees, ls, n, u, g, Sp.part.kd(c, p, R.Cx.env(x), h, ns, ls, n, u, g, a), Sp.part.in(c, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env, fs, hr))
    case Cd.Code.jump{+k}:
      facts.infos(p, x, ns, N.Runs(p, x, n0, q, Fl.State{C.Code.plain(c, Fa.Place{h, ns}, ls, n, u), env, fs}), facts, _ => calls => _ => Ca.jump.right(k, p, x, real, calls, ls, n, g, Sp.part.kd(c, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env, fs, hr))
    case Cd.Code.push{+f, +as, +c2}:
      {\{Tuple: \{Tuple: +vs4 => ea2 => \{Tuple: eg2 => \{Tuple: o2 => b5 => Si.push.right(f, as, c2, C.Code.plain(c2, Fa.Place{h, ns}, ls, n, 1n+Nat.add(C.Sites.count(f, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(Ps.Code.gives(c2))]), 1n+Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n))), u)), Nt.Home.fn(h, Nat.add(C.Sites.count(f, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(Ps.Code.gives(c2))]), 1n+Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n))), u)), p, x, ls, n, g, vs4, ea2, eg2, o2, n0, q, env, fs, hr, fs2 => h2 => code.go(c2, p, x, real, h, ns, facts, ls, n, 1n+Nat.add(C.Sites.count(f, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(Ps.Code.gives(c2))]), 1n+Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n))), u), Ps.Code.gives(c2), b5, n0, q, env, fs2, h2)); \{}}; \{}}; \{}}; \{}} : @a7: Sp.Push(f, as, c2, Nt.Home.fn(h, Nat.add(C.Sites.count(f, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(Ps.Code.gives(c2))]), 1n+Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n))), u)), Nat.add(C.Sites.count(f, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(Ps.Code.gives(c2))]), 1n+Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n))), u), p, R.Cx.env(x), h, ns, ls, n, u, g) -> N.Runs(p, x, n0, q, Fl.State{C.Code.plain(Cd.Code.push{f, as, c2}, Fa.Place{h, ns}, ls, n, u), env, fs})}(Sp.push.part(f, as, c2, p, R.Cx.env(x), h, ns, ls, n, u, g, a))
    case Cd.Code.clo{+q0, +f, +as, +c2}:
      Si.clo.right(q0, f, as, c2, Nt.Home.fn(h, Nat.add(C.Sites.count(f, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(False{})]), 1n+Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n))), u)), p, x, ls, n, g, False{}, Sp.part.kd(Cd.Code.clo{q0, f, as, c2}, p, R.Cx.env(x), h, ns, ls, n, u, g, a), Sp.clo.site(q0, f, as, c2, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env, fs, hr)
    case Cd.Code.exp{+f, +as, +c2}:
      Si.exp.right(f, as, c2, Nt.Home.fn(h, Nat.add(C.Sites.count(f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n), Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n))), u)), p, x, ls, n, g, False{}, Sp.part.kd(Cd.Code.exp{f, as, c2}, p, R.Cx.env(x), h, ns, ls, n, u, g, a), Sp.exp.site(f, as, c2, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env, fs, hr)
    case Cd.Code.tup{+q0, +a1, +a2, +d}:
      three.use(K1.Yes(K.Sh.is_term(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)))), K1.Yes(K.Sh.is_term(K.Atom.sh(a2, R.Cx.defs(x), Re.Lvs.shs(ls)))), K.Kd(d, R.Cx.defs(x), K.Shs.append(Re.Lvs.shs(ls), [K.Sh.term{}]), g), N.Runs(p, x, n0, q, Fl.State{C.Code.plain(c, Fa.Place{h, ns}, ls, n, u), env, fs}), Sp.part.kd(c, p, R.Cx.env(x), h, ns, ls, n, u, g, a), ka => kb => _ =>
        Bi.tup.right(q0, a1, a2, d, C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, u), p, x, ls, n, g, ka, kb, n0, q, env, fs, hr, env2 => h2 => code.go(d, p, x, real, h, ns, facts, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, u, g, Sp.tup.part(q0, a1, a2, d, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env2, fs, h2)))
    case Cd.Code.con{+a1, +a2, +d}:
      {\{Tuple: +s => \{Tuple: +t => \{Tuple: e => \{Tuple: e2 => \{Tuple: a6 => b4 => Bi.con.right(a1, a2, d, C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, [Ps.Lv.con{n, Ps.Atom.lv(ls, a1), Ps.Atom.lv(ls, a2)}]), 1n+n, u), p, x, ls, n, g, s, t, e, e2, a6, b4, n0, q, env, fs, hr, env2 => h2 => code.go(d, p, x, real, h, ns, facts, Ps.Lvs.append(ls, [Ps.Lv.con{n, Ps.Atom.lv(ls, a1), Ps.Atom.lv(ls, a2)}]), 1n+n, u, g, Sp.con.part(a1, a2, d, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env2, fs, h2)); \{}}; \{}}; \{}}; \{}}; \{}} : @h6: Parts(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), K.Atom.sh(a2, R.Cx.defs(x), Re.Lvs.shs(ls))) -> N.Runs(p, x, n0, q, Fl.State{C.Code.plain(c, Fa.Place{h, ns}, ls, n, u), env, fs})}(made.known(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), K.Atom.sh(a2, R.Cx.defs(x), Re.Lvs.shs(ls)), z => K.Kd(d, R.Cx.defs(x), K.Shs.append(Re.Lvs.shs(ls), [z]), g), Sp.part.kd(c, p, R.Cx.env(x), h, ns, ls, n, u, g, a)))
    case Cd.Code.pap{+k, +q0, +a1, +c2}:
      K1.both(K.Last(c2, K.Shs.length(Re.Lvs.shs(ls))), K1.P3(K1.Yes(K.Def.is_fun(Cd.Def.find(R.Cx.defs(x), k))), K1.Yes(K.Sh.is_full(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)))), K.Kd(c2, R.Cx.defs(x), K.Shs.append(Re.Lvs.shs(ls), [K.Sh.term{}]), g)), N.Runs(p, x, n0, q, Fl.State{C.Code.plain(c, Fa.Place{h, ns}, ls, n, u), env, fs}), Sp.part.kd(c, p, R.Cx.env(x), h, ns, ls, n, u, g, a), +la => r =>
        three.use(K1.Yes(K.Def.is_fun(Cd.Def.find(R.Cx.defs(x), k))), K1.Yes(K.Sh.is_full(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)))), K.Kd(c2, R.Cx.defs(x), K.Shs.append(Re.Lvs.shs(ls), [K.Sh.term{}]), g), N.Runs(p, x, n0, q, Fl.State{C.Code.plain(c, Fa.Place{h, ns}, ls, n, u), env, fs}), r, isf => ka => _ =>
          facts.infos(p, x, ns, N.Runs(p, x, n0, q, Fl.State{C.Code.plain(c, Fa.Place{h, ns}, ls, n, u), env, fs}), facts, _ => _ => trees => (%Equal.sym(Cd.Code, c2, Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}}, F.last.is(c2, ls, la)) : N.Runs(p, x, n0, q, Fl.State{C.Code.plain(Cd.Code.pap{k, q0, a1, _}, Fa.Place{h, ns}, ls, n, u), env, fs}); {\{Tuple: +j => \{Tuple: +dead => \{Tuple: +c3 => fd => (+w = {Sp.part.in(Cd.Code.pap{k, q0, a1, Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}}}, p, R.Cx.env(x), h, ns, ls, n, u, g, (%F.last.is(c2, ls, la) : Sp.Part(Cd.Code.pap{k, q0, a1, _}, p, R.Cx.env(x), h, ns, ls, n, u, g); a)) : K1.Yes(Bool.and(H.Op.in(Fl.Op.fun{Fa.Fn.pap(k, q0), [C.Atom.at(ls, a1)]}, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), H.Code.in(C.Code.plain(Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}}, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, u), S.Env.names(R.Cx.env(x)), S.Prog.parts(p))))}; +fn = {By.bool(q0, q02 => @h32: K1.Yes(H.Fn.in(Fa.Fn.pap(k, q02), S.Env.names(R.Cx.env(x)), S.Prog.parts(p))) -> K1.Yes(H.Fn.in(Nt.Fn.tree(k), S.Env.names(R.Cx.env(x)), S.Prog.parts(p))), h32 => h32, h32 => h32)(K1.and.l(H.Fn.in(Fa.Fn.pap(k, q0), S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), H.Atoms.in([C.Atom.at(ls, a1)], S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), K1.and.l(H.Op.in(Fl.Op.fun{Fa.Fn.pap(k, q0), [C.Atom.at(ls, a1)]}, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), H.Code.in(C.Code.plain(Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}}, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, u), S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), w))) : K1.Yes(H.Fn.in(Nt.Fn.tree(k), S.Env.names(R.Cx.env(x)), S.Prog.parts(p)))}; Bi.pap.right(k, q0, a1, Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}}, C.Code.plain(Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}}, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, u), p, x, ls, n, g, Pa.pap.of(R.Cx.env(x), k, dead, c3, Ca.fun.side(p, R.Cx.env(x), trees, k, j, dead, c3, fd, fn), q0), ka, n0, q, env, fs, (%F.last.is(c2, ls, la) : C.Here(Cd.Code.pap{k, q0, a1, _}, ls, n, g, x, n0, env, fs); hr), env22 => h22 => En.ret.right(Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}, p, x, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, g, K1.p2.snd(F.Sized(Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n))), K.Kd(Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}}, R.Cx.defs(x), Re.Lvs.shs(Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n))), g), F.pap.fit(k, q0, a1, Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}}, R.Cx.defs(x), ls, n, g, Sp.part.fit(Cd.Code.pap{k, q0, a1, Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}}}, p, R.Cx.env(x), h, ns, ls, n, u, g, (%F.last.is(c2, ls, la) : Sp.Part(Cd.Code.pap{k, q0, a1, _}, p, R.Cx.env(x), h, ns, ls, n, u, g); a)))), n0, q, env22, fs, h22))); \{}}; \{}}; \{}} : @hf2: Found(Cd.Def.find(R.Cx.defs(x), k)) -> N.Runs(p, x, n0, q, Fl.State{C.Code.plain(Cd.Code.pap{k, q0, a1, Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}}}, Fa.Place{h, ns}, ls, n, u), env, fs})}(fun.found(Cd.Def.find(R.Cx.defs(x), k), isf))))))
    case Cd.Code.open{+a1, +d}:
      known.use(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), N.Runs(p, x, n0, q, Fl.State{C.Code.plain(c, Fa.Place{h, ns}, ls, n, u), env, fs}), {\{Some: \{K.Sh.nil: h4 => (K.Sh.nil{}, ({==}, {==})); \{K.Sh.list: +n2 => h4 => (K.Sh.list{n2}, ({==}, {==})); \{K.Sh.con: +a4 => +b2 => h4 => (K.Sh.con{a4, b2}, ({==}, {==})); \{K.Sh.term: h4 => Empty.absurd(Known(Some{K.Sh.term{}}), h4); \{K.Sh.lab: +w192 => h4 => Empty.absurd(Known(Some{K.Sh.lab{w192}}), h4); \{K.Sh.bad: h4 => Empty.absurd(Known(Some{K.Sh.bad{}}), h4); \{}}}}}}}; \{None: h4 => Empty.absurd(Known(None{}), h4); \{}}} : @m3: Maybe<&2, K.Sh> -> @h4: K.Open(m3, vs => K.Kd(d, R.Cx.defs(x), K.Shs.append(Re.Lvs.shs(ls), vs), g)) -> Known(m3)}(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), Sp.part.kd(c, p, R.Cx.env(x), h, ns, ls, n, u, g, a)), sa => ea => ka =>
        Ls.open.right(es => m => C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, es), m, u), a1, d, p, x, real, ls, n, g, sa, ea, ka, n0, q, env, fs, hr, lo => env2 => h2 => code.go(d, p, x, real, h, ns, facts, Ps.Lvs.append(ls, F.Open.levels(Ps.Atom.lv(ls, a1), n)), Ff.Open.count(Ps.Atom.lv(ls, a1), n), u, g, Sp.open.part(a1, d, p, R.Cx.env(x), h, ns, ls, n, u, g, lo, a), n0, q, env2, fs, h2)))
    case Cd.Code.split{+q0, +a1, +d}:
      Ap.split.right(q0, a1, d, C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n, u), p, x, ls, n, g, apart.term(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), K.Kd(d, R.Cx.defs(x), K.Shs.append(Re.Lvs.shs(ls), K.Shs.terms(2n)), g), Sp.part.kd(c, p, R.Cx.env(x), h, ns, ls, n, u, g, a)), n0, q, env, fs, hr, lo => env2 => h2 =>
        code.go(d, p, x, real, h, ns, facts, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n, u, g, Sp.split.part(q0, a1, d, p, R.Cx.env(x), h, ns, ls, n, u, g, lo, a), n0, q, env2, fs, h2))
    case Cd.Code.unpair{+a1, +d}:
      Ap.unpair.right(a1, d, C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, u), p, x, ls, n, g, apart.term(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), K.Kd(d, R.Cx.defs(x), K.Shs.append(Re.Lvs.shs(ls), K.Shs.terms(3n)), g), Sp.part.kd(c, p, R.Cx.env(x), h, ns, ls, n, u, g, a)), n0, q, env, fs, hr, lo => env2 => h2 =>
        code.go(d, p, x, real, h, ns, facts, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, u, g, Sp.unpair.part(a1, d, p, R.Cx.env(x), h, ns, ls, n, u, g, lo, a), n0, q, env2, fs, h2))
    case Cd.Code.data{+a1, +d}:
      Te.data.right(a1, d, C.Code.plain(d, Fa.Place{h, ns}, ls, n, u), p, x, ls, n, g, apart.term(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), K.Kd(d, R.Cx.defs(x), Re.Lvs.shs(ls), g), Sp.part.kd(c, p, R.Cx.env(x), h, ns, ls, n, u, g, a)), n0, q, env, fs, hr, lo => h2 =>
        code.go(d, p, x, real, h, ns, facts, ls, n, u, g, Sp.data.part(a1, d, p, R.Cx.env(x), h, ns, ls, n, u, g, lo, a), n0, q, env, fs, h2))
    case Cd.Code.rfl{+a1, +d}:
      Te.rfl.right(a1, d, C.Code.plain(d, Fa.Place{h, ns}, ls, n, u), p, x, ls, n, g, apart.term(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), K.Kd(d, R.Cx.defs(x), Re.Lvs.shs(ls), g), Sp.part.kd(c, p, R.Cx.env(x), h, ns, ls, n, u, g, a)), n0, q, env, fs, hr, lo => h2 =>
        code.go(d, p, x, real, h, ns, facts, ls, n, u, g, Sp.rfl.part(a1, d, p, R.Cx.env(x), h, ns, ls, n, u, g, lo, a), n0, q, env, fs, h2))
    case Cd.Code.mat{+a1, +k, +h1, +m1}:
      Wy.mat.right(Facts(p, x, ns), facts, a1, k, h1, m1, C.Code.plain(h1, Fa.Place{h, ns}, ls, n, u), C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.Mat.next(C.Atom.at(ls, a1), C.Sites.count(h1, ls, n), u)), p, x, ls, n, g, {\{None: h3 => Empty.absurd(K1.Yes(K.Sh.is_term(None{})), h3); \{Some: \{K.Sh.term: h3 => {==}; \{K.Sh.lab: _ => h3 => {==}; \{K.Sh.bad: h3 => {==}; \{K.Sh.nil: h3 => Empty.absurd(K1.Yes(K.Sh.is_term(Some{K.Sh.nil{}})), h3); \{K.Sh.list: +w190 => h3 => Empty.absurd(K1.Yes(K.Sh.is_term(Some{K.Sh.list{w190}})), h3); \{K.Sh.con: +a3 => +w191 => h3 => Empty.absurd(K1.Yes(K.Sh.is_term(Some{K.Sh.con{a3, w191}})), h3); \{}}}}}}}; \{}}} : @m2: Maybe<&2, K.Sh> -> @h3: K.Mat(m2, k, K.Kd(h1, R.Cx.defs(x), Re.Lvs.shs(ls), g), K.Kd(m1, R.Cx.defs(x), Re.Lvs.shs(ls), g)) -> K1.Yes(K.Sh.is_term(m2))}(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), Sp.part.kd(c, p, R.Cx.env(x), h, ns, ls, n, u, g, a)), n0, q, env, fs, hr,
        f => lo => h2 => code.go(h1, p, x, real, h, ns, f, ls, n, u, g, Sp.mat.first(a1, k, h1, m1, p, R.Cx.env(x), h, ns, ls, n, u, g, lo, a), n0, q, env, fs, h2),
        f => lo => h2 => code.go(m1, p, x, real, h, ns, f, ls, n, C.Mat.next(C.Atom.at(ls, a1), C.Sites.count(h1, ls, n), u), g, Sp.mat.second(a1, k, h1, m1, p, R.Cx.env(x), h, ns, ls, n, u, g, lo, a), n0, q, env, fs, h2))
    case Cd.Code.more{+a1, +h1, +m1}:
      known.use(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), N.Runs(p, x, n0, q, Fl.State{C.Code.plain(c, Fa.Place{h, ns}, ls, n, u), env, fs}), {\{Some: \{K.Sh.nil: h5 => (K.Sh.nil{}, ({==}, {==})); \{K.Sh.list: +n3 => h5 => (K.Sh.list{n3}, ({==}, {==})); \{K.Sh.con: +a5 => +b3 => h5 => (K.Sh.con{a5, b3}, ({==}, {==})); \{K.Sh.term: h5 => Empty.absurd(Known(Some{K.Sh.term{}}), h5); \{K.Sh.lab: +w193 => h5 => Empty.absurd(Known(Some{K.Sh.lab{w193}}), h5); \{K.Sh.bad: h5 => Empty.absurd(Known(Some{K.Sh.bad{}}), h5); \{}}}}}}}; \{None: h5 => Empty.absurd(Known(None{}), h5); \{}}} : @m4: Maybe<&2, K.Sh> -> @h5: K.More(m4, K.Kd(h1, R.Cx.defs(x), K.Atom.fill(Re.Lvs.shs(ls), a1), g), K.Kd(m1, R.Cx.defs(x), Re.Lvs.shs(ls), g)) -> Known(m4)}(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), Sp.part.kd(c, p, R.Cx.env(x), h, ns, ls, n, u, g, a)), sa => ea => ka =>
        Ls.more.right(Facts(p, x, ns), facts, a1, h1, m1, C.Code.plain(h1, Fa.Place{h, ns}, Ps.Atom.fill(ls, a1), n, u), C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.More.next(Ps.Atom.lv(ls, a1), C.Sites.count(h1, Ps.Atom.fill(ls, a1), n), u)), p, x, ls, n, g, sa, ea, ka, n0, q, env, fs, hr,
          f => lo => h2 => code.go(h1, p, x, real, h, ns, f, Ps.Atom.fill(ls, a1), n, u, g, Sp.more.first(a1, h1, m1, p, R.Cx.env(x), h, ns, ls, n, u, g, lo, a), n0, q, env, fs, h2),
          f => lo => h2 => code.go(m1, p, x, real, h, ns, f, ls, n, C.More.next(Ps.Atom.lv(ls, a1), C.Sites.count(h1, Ps.Atom.fill(ls, a1), n), u), g, Sp.more.second(a1, h1, m1, p, R.Cx.env(x), h, ns, ls, n, u, g, lo, a), n0, q, env, fs, h2)))
    case Cd.Code.cut{+as, +d}:
      {\{Tuple: +vs2 => e3 => Ls.cut.right(as, d, C.Code.plain(d, Fa.Place{h, ns}, Ps.Atoms.lvs(ls, as), n, u), p, x, ls, n, g, vs2, e3, n0, q, env, fs, hr, h2 => code.go(d, p, x, real, h, ns, facts, Ps.Atoms.lvs(ls, as), n, u, g, Sp.cut.part(as, d, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env, fs, h2)); \{}} : @h7: Sigma<&2, &2, List<&2, K.Sh>, vs3 => {K.Atoms.shs(as, R.Cx.defs(x), Re.Lvs.shs(ls)) == Some{vs3} : Maybe<&2, List<&2, K.Sh>>}> -> N.Runs(p, x, n0, q, Fl.State{C.Code.plain(c, Fa.Place{h, ns}, ls, n, u), env, fs})}(Sp.held.of(K.Atoms.shs(as, R.Cx.defs(x), Re.Lvs.shs(ls)), vs => K.Kd(d, R.Cx.defs(x), vs, g), Sp.part.kd(c, p, R.Cx.env(x), h, ns, ls, n, u, g, a)))
    case Cd.Code.case{+a1, +k, +r0, +h1, +m1}:
      K1.both(K1.Yes(Nat.is_lt(r0, 16n)), K.Apart(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), K1.P2(K.Kd(h1, R.Cx.defs(x), K.Shs.append(Re.Lvs.shs(ls), K.Shs.terms(r0)), g), K.Kd(m1, R.Cx.defs(x), Re.Lvs.shs(ls), g))), N.Runs(p, x, n0, q, Fl.State{C.Code.plain(c, Fa.Place{h, ns}, ls, n, u), env, fs}), Sp.part.kd(c, p, R.Cx.env(x), h, ns, ls, n, u, g, a), few => ap =>
        Cs.case.right(Facts(p, x, ns), facts, a1, k, r0, h1, m1, C.Code.plain(h1, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u), C.Code.plain(m1, Fa.Place{h, ns}, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u)), p, x, ls, n, g, apart.term(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), K1.P2(K.Kd(h1, R.Cx.defs(x), K.Shs.append(Re.Lvs.shs(ls), K.Shs.terms(r0)), g), K.Kd(m1, R.Cx.defs(x), Re.Lvs.shs(ls), g)), ap), few, n0, q, env, fs, hr,
          f => lo => env2 => h2 => code.go(h1, p, x, real, h, ns, f, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u, g, Sp.case.first(a1, k, r0, h1, m1, p, R.Cx.env(x), h, ns, ls, n, u, g, lo, a), n0, q, env2, fs, h2),
          f => lo => env2 => h2 => code.go(m1, p, x, real, h, ns, f, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u), g, Sp.case.second(a1, k, r0, h1, m1, p, R.Cx.env(x), h, ns, ls, n, u, g, lo, a), n0, q, env2, fs, h2)))

# the levels fit, since they are those of a run
def start(+c: Cd.Code, +p: Fs.Prog, +x: R.Cx, +real: N.Real(x), +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, facts: Facts(p, x, ns), +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, kd: K.Kd(c, R.Cx.defs(x), Re.Lvs.shs(ls), g), own: Pr.Has(Ps.Sites.specs(Ps.Code.sites(c, ls, n), h, u), R.Cx.env(x)), within: Sp.In(C.plain.Place(c, h, ns, ls, n, u), p, R.Cx.env(x)), +n0: Nat, +q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +hr: C.Here(c, ls, n, g, x, n0, env, fs)) -> N.Runs(p, x, n0, q, Fl.State{C.plain.Place(c, h, ns, ls, n, u), env, fs}):
  code.go(c, p, x, real, h, ns, facts, ls, n, u, g, ((En.here.use(c, ls, n, g, x, n0, env, fs, F.Sized(ls), hr, m => xs => kf => l => e => i => s => b => lvs.sized(ls, xs, R.Cx.env(x), env, i)), kd), (own, within)), n0, q, env, fs, hr)

# LAW
def C.code.right(c, p, x, real, h, ns, infos, calls, trees, ls, n, u, g, kd, own, within, n0, q, env, fs, here):
  start(c, p, x, real, h, ns, (infos, (calls, trees)), ls, n, u, g, kd, own, within, n0, q, env, fs, here)
