# flat: the plain code does what K does
# =====================================
#
# LAW code.right (run_code.bend), by induction on the code of K: one lemma for each
# instruction (run_step_*.bend) gets the run of the code after it.

import Base
import ../../shared.bend as Cfg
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
import ../../Drive/proofs/tab_kit.bend as Tk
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
import ../../../Shared/proofs/nums.bend as Nu

# The levels
# ----------

# what the levels say of their values, as run_shapes.bend wants it
def nil.size(n: Nat, h: R.True(D.Val.is_long(n, Cd.Val.nil{}))) -> {n == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      Tk.ff({1n+m == 0n : Nat}, h)

def list.good(+v: Fl.Val, +n: Nat, +y: Cd.Val, -E: D.Env, h: R.True(Re.Imm.is_plain(v)), lg: R.True(D.Val.is_long(n, y)), c: Ls.Lst(v, E, y)) -> F.Good(Ps.Lv.list{Fl.Atom.imm{v}, n}):
  match c:
    case Tuple{False{}, Tuple{ev, ey}}:
      (ev, nil.size(n, (%ey : R.True(D.Val.is_long(n, _)); lg)))
    case Tuple{True{}, Tuple{+a1, Tuple{+b1, Tuple{_, Tuple{_, Tuple{+eu, _}}}}}}:
      Tk.ff(F.Good(Ps.Lv.list{Fl.Atom.imm{v}, n}), (%eu : R.True(Re.Imm.is_plain(_)); h))

def list.pick(+v: Fl.Val, +n: Nat, +y: Cd.Val, +E: D.Env, d: R.Is(D.Imm.den(D.Env.defs(E), v), y), h: R.True(Re.Imm.is_plain(v)), +lg: R.True(D.Val.is_long(n, y))) -> F.Good(Ps.Lv.list{Fl.Atom.imm{v}, n}):
  list.good(v, n, y, E, h, lg, Ls.lists(v, E, y, V.val.imm(E, v, y, d), Se.long.terms(n, y, lg)))

def lv.good(l: Ps.Lv, +E: D.Env, +env: Fl.Val, +y: Cd.Val, i: Re.Lv.is(l, E, env, y)) -> F.Good(l):
  match l i:
    case Ps.Lv.term{Fl.Atom.loc{_}} _:
      Unit{}
    case Ps.Lv.term{Fl.Atom.imm{+v}} Tuple{Tuple{d, pv}, t}:
      (pv, Bi.fine.val(E, v, y, V.val.imm(E, v, y, d), t))
    case Ps.Lv.list{Fl.Atom.loc{_}, _} _:
      Unit{}
    case Ps.Lv.list{Fl.Atom.imm{+v}, +n} Tuple{Tuple{d, pv}, lg}:
      list.pick(v, n, y, E, d, pv, lg)
    case Ps.Lv.con{_, +a, +b} Tuple{_, Tuple{_, Tuple{+z, Tuple{+zs, Tuple{_, Tuple{ia, ib}}}}}}:
      (lv.good(a, E, env, z, ia), lv.good(b, E, env, zs, ib))

def lvs.sized(ls: List<&2, Ps.Lv>, +xs: Cd.Val, +E: D.Env, +env: Fl.Val, i: Re.Lvs.are(ls, E, env, xs)) -> F.Sized(ls):
  match ls:
    case Nil{}:
      Unit{}
    case Con{+l, +rest}:
      Se.con.use(xs, l, rest, E, env, z => F.Sized(Con{l, rest}), i, y => ys => a => r => (lv.good(l, E, env, y, a), lvs.sized(rest, ys, E, env, r)))

def here.sized(-c: Cd.Code, +ls: List<&2, Ps.Lv>, -n: Nat, +g: Bool, +x: R.Cx, -n0: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, h: C.Here(c, ls, n, g, x, n0, env, fs)) -> F.Sized(ls):
  En.here.use(c, ls, n, g, x, n0, env, fs, F.Sized(ls), h, m => xs => kf => l => e => i => s => b => lvs.sized(ls, xs, R.Cx.env(x), env, i))

# The shapes of the atoms
# -----------------------

def apart.term(m: Maybe<&2, K.Sh>, -A: Data, h: K.Apart(m, A)) -> R.True(K.Sh.is_term(m)):
  match m:
    case None{}:
      Empty.absurd(R.True(K.Sh.is_term(None{})), h)
    case Some{value}:
      match value:
        case K.Sh.term{}:
          {==}
        case K.Sh.lab{k}:
          {==}
        case K.Sh.bad{}:
          {==}
        case K.Sh.nil{}:
          Empty.absurd(R.True(K.Sh.is_term(Some{K.Sh.nil{}})), h)
        case K.Sh.list{n}:
          Empty.absurd(R.True(K.Sh.is_term(Some{K.Sh.list{n}})), h)
        case K.Sh.con{a, b}:
          Empty.absurd(R.True(K.Sh.is_term(Some{K.Sh.con{a, b}})), h)

def mat.term(m: Maybe<&2, K.Sh>, -k: List<&2, Word(8n)>, -A: Data, -B: Data, h: K.Mat(m, k, A, B)) -> R.True(K.Sh.is_term(m)):
  match m:
    case None{}:
      Empty.absurd(R.True(K.Sh.is_term(None{})), h)
    case Some{value}:
      match value:
        case K.Sh.term{}:
          {==}
        case K.Sh.lab{k1}:
          {==}
        case K.Sh.bad{}:
          {==}
        case K.Sh.nil{}:
          Empty.absurd(R.True(K.Sh.is_term(Some{K.Sh.nil{}})), h)
        case K.Sh.list{n}:
          Empty.absurd(R.True(K.Sh.is_term(Some{K.Sh.list{n}})), h)
        case K.Sh.con{a, b}:
          Empty.absurd(R.True(K.Sh.is_term(Some{K.Sh.con{a, b}})), h)

# a list that is known
def Known(-m: Maybe<&2, K.Sh>) -> Data:
  Sigma<&2, &2, K.Sh, s => R.P2({m == Some{s} : Maybe<&2, K.Sh>}, R.True(K.Sh.is_list(Some{s})))>

def open.known(m: Maybe<&2, K.Sh>, -F: List<&2, K.Sh> -> Data, h: K.Open(m, F)) -> Known(m):
  match m:
    case Some{K.Sh.nil{}}:
      (K.Sh.nil{}, ({==}, {==}))
    case Some{K.Sh.list{+n}}:
      (K.Sh.list{n}, ({==}, {==}))
    case Some{K.Sh.con{+a, +b}}:
      (K.Sh.con{a, b}, ({==}, {==}))
    case Some{K.Sh.term{}}:
      Empty.absurd(Known(Some{K.Sh.term{}}), h)
    case Some{K.Sh.lab{+k}}:
      Empty.absurd(Known(Some{K.Sh.lab{k}}), h)
    case Some{K.Sh.bad{}}:
      Empty.absurd(Known(Some{K.Sh.bad{}}), h)
    case None{}:
      Empty.absurd(Known(None{}), h)

def more.known(m: Maybe<&2, K.Sh>, -A: Data, -B: Data, h: K.More(m, A, B)) -> Known(m):
  match m:
    case Some{K.Sh.nil{}}:
      (K.Sh.nil{}, ({==}, {==}))
    case Some{K.Sh.list{+n}}:
      (K.Sh.list{n}, ({==}, {==}))
    case Some{K.Sh.con{+a, +b}}:
      (K.Sh.con{a, b}, ({==}, {==}))
    case Some{K.Sh.term{}}:
      Empty.absurd(Known(Some{K.Sh.term{}}), h)
    case Some{K.Sh.lab{+k}}:
      Empty.absurd(Known(Some{K.Sh.lab{k}}), h)
    case Some{K.Sh.bad{}}:
      Empty.absurd(Known(Some{K.Sh.bad{}}), h)
    case None{}:
      Empty.absurd(Known(None{}), h)

def Parts(-m: Maybe<&2, K.Sh>, -n: Maybe<&2, K.Sh>) -> Data:
  Sigma<&2, &2, K.Sh, s => Sigma<&2, &2, K.Sh, t => R.P4({m == Some{s} : Maybe<&2, K.Sh>}, {n == Some{t} : Maybe<&2, K.Sh>}, R.True(K.Sh.is_term(Some{s})), R.True(K.Sh.is_list(Some{t})))>>

def made.some(+s: K.Sh, +t: K.Sh, -F: K.Sh -> Data, h: K.Made(Some{s}, Some{t}, F)) -> Parts(Some{s}, Some{t}):
  match h:
    case Tuple{a, Tuple{b, _}}:
      (s, (t, ({==}, ({==}, (a, b)))))

def made.known(m: Maybe<&2, K.Sh>, n: Maybe<&2, K.Sh>, -F: K.Sh -> Data, h: K.Made(m, n, F)) -> Parts(m, n):
  match m n:
    case Some{+s} Some{+t}:
      made.some(s, t, F, h)
    case Some{+s} None{}:
      Empty.absurd(Parts(Some{s}, None{}), h)
    case None{} +n0:
      Empty.absurd(Parts(None{}, n0), h)

# a def that K calls with some arguments
def Found(-m: Maybe<&2, Cd.Def>) -> Data:
  Sigma<&2, &2, List<&2, Word(8n)>, j => Sigma<&2, &2, Bool, dead => Sigma<&2, &2, Cd.Code, c => {m == Some{Cd.Def.fun{j, dead, c}} : Maybe<&2, Cd.Def>}>>>

def fun.found(m: Maybe<&2, Cd.Def>, h: R.True(K.Def.is_fun(m))) -> Found(m):
  match m:
    case Some{Cd.Def.fun{+j, +dead, +c}}:
      (j, (dead, (c, {==})))
    case Some{Cd.Def.run{+j, +c}}:
      Tk.ff(Found(Some{Cd.Def.run{j, c}}), h)
    case None{}:
      Tk.ff(Found(None{}), h)

# The parts of what is known
# --------------------------

def two.use(-A: Data, -B: Data, -G: Type, h: K.P2(A, B), f: @+a: A -> @+b: B -> G) -> G:
  match h:
    case Tuple{a, b}:
      f(a)(b)

def three.use(-A: Data, -B: Data, -C: Data, -G: Type, h: K.P3(A, B, C), f: @+a: A -> @+b: B -> @+c: C -> G) -> G:
  match h:
    case Tuple{a, Tuple{b, c}}:
      f(a)(b)(c)

def known.use(-m: Maybe<&2, K.Sh>, -G: Type, h: Known(m), f: @+s: K.Sh -> @+e: {m == Some{s} : Maybe<&2, K.Sh>} -> @+t: R.True(K.Sh.is_list(Some{s})) -> G) -> G:
  match h:
    case Tuple{+s, Tuple{e, t}}:
      f(s)(e)(t)

def parts.use(-m: Maybe<&2, K.Sh>, -n: Maybe<&2, K.Sh>, -G: Type, h: Parts(m, n), f: @+s: K.Sh -> @+t: K.Sh -> @+e: {m == Some{s} : Maybe<&2, K.Sh>} -> @+e2: {n == Some{t} : Maybe<&2, K.Sh>} -> @+a: R.True(K.Sh.is_term(Some{s})) -> @+b: R.True(K.Sh.is_list(Some{t})) -> G) -> G:
  match h:
    case Tuple{+s, Tuple{+t, Tuple{e, Tuple{e2, Tuple{a, b}}}}}:
      f(s)(t)(e)(e2)(a)(b)

def shs.use(-m: Maybe<&2, List<&2, K.Sh>>, -G: Type, h: Sigma<&2, &2, List<&2, K.Sh>, vs => {m == Some{vs} : Maybe<&2, List<&2, K.Sh>>}>, f: @+vs: List<&2, K.Sh> -> @+e: {m == Some{vs} : Maybe<&2, List<&2, K.Sh>>} -> G) -> G:
  match h:
    case Tuple{+vs, e}:
      f(vs)(e)

# What a run can use once
# -----------------------

# what is known of the calls. Only the last instruction of a run needs it
def Facts(~limits: Cfg.Limits, -p: Fs.Prog, -x: R.Cx, -ns: Nm.Trie<Fc.Info>) -> Type:
  Sigma<&1, &1, Pr.Infos.are_true(~limits, ns, R.Cx.env(x)), _ => Sigma<&1, &1, S.Entries(R.Cx.env(x)), _ => Pr.Trees(p, R.Cx.env(x))>>

def facts.infos(~limits: Cfg.Limits, -p: Fs.Prog, -x: R.Cx, -ns: Nm.Trie<Fc.Info>, -G: Type, f: Facts(~limits, p, x, ns), k: @a: Pr.Infos.are_true(~limits, ns, R.Cx.env(x)) -> @b: S.Entries(R.Cx.env(x)) -> @c: Pr.Trees(p, R.Cx.env(x)) -> G) -> G:
  match f:
    case Tuple{a, Tuple{b, c}}:
      k(a)(b)(c)

# A def with some arguments
# -------------------------
#
# Only the new level comes after Code.pap.

def pap.home(q0: Bool, +k: List<&2, Word(8n)>, +E: D.Env, +p: Fs.Prog, h: R.True(H.Fn.in(Fa.Fn.pap(k, q0), S.Env.names(E), S.Prog.parts(p)))) -> R.True(H.Fn.in(Nt.Fn.tree(k), S.Env.names(E), S.Prog.parts(p))):
  match q0:
    case True{}:
      h
    case False{}:
      h

def pap.end(+k: List<&2, Word(8n)>, +q0: Bool, +a1: Cd.Atom, +i: Nat, +p: Fs.Prog, +x: R.Cx, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, trees: Pr.Trees(p, R.Cx.env(x)), +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, +a: Sp.Part(Cd.Code.pap{k, q0, a1, Cd.Code.ret{Cd.Atom.loc{i}}}, p, R.Cx.env(x), h, ns, ls, n, u, g), hf: Found(Cd.Def.find(R.Cx.defs(x), k)), +ka: R.True(K.Sh.is_full(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)))), +n0: Nat, +q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, hr: C.Here(Cd.Code.pap{k, q0, a1, Cd.Code.ret{Cd.Atom.loc{i}}}, ls, n, g, x, n0, env, fs)) -> N.Runs(p, x, n0, q, Fl.State{C.Code.plain(Cd.Code.pap{k, q0, a1, Cd.Code.ret{Cd.Atom.loc{i}}}, Fa.Place{h, ns}, ls, n, u), env, fs}):
  match hf:
    case Tuple{+j, Tuple{+dead, Tuple{+c, fd}}}:
      +w = {Sp.part.in(Cd.Code.pap{k, q0, a1, Cd.Code.ret{Cd.Atom.loc{i}}}, p, R.Cx.env(x), h, ns, ls, n, u, g, a) : R.True(Bool.and(H.Op.in(Fl.Op.fun{Fa.Fn.pap(k, q0), [C.Atom.at(ls, a1)]}, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), H.Code.in(C.Code.plain(Cd.Code.ret{Cd.Atom.loc{i}}, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, u), S.Env.names(R.Cx.env(x)), S.Prog.parts(p))))}
      +fn = {pap.home(q0, k, R.Cx.env(x), p, Tk.and.l(H.Fn.in(Fa.Fn.pap(k, q0), S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), H.Atoms.in([C.Atom.at(ls, a1)], S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), Tk.and.l(H.Op.in(Fl.Op.fun{Fa.Fn.pap(k, q0), [C.Atom.at(ls, a1)]}, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), H.Code.in(C.Code.plain(Cd.Code.ret{Cd.Atom.loc{i}}, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, u), S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), w))) : R.True(H.Fn.in(Nt.Fn.tree(k), S.Env.names(R.Cx.env(x)), S.Prog.parts(p)))}
      Bi.pap.right(k, q0, a1, Cd.Code.ret{Cd.Atom.loc{i}}, C.Code.plain(Cd.Code.ret{Cd.Atom.loc{i}}, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, u), p, x, ls, n, g, Pa.pap.of(R.Cx.env(x), k, dead, c, Ca.fun.side(p, R.Cx.env(x), trees, k, j, dead, c, fd, fn), q0), ka, n0, q, env, fs, hr, env2 => h2 =>
        En.ret.right(Cd.Atom.loc{i}, p, x, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, g, Sp.snd(F.Sized(Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n))), K.Kd(Cd.Code.ret{Cd.Atom.loc{i}}, R.Cx.defs(x), Re.Lvs.shs(Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n))), g), F.pap.fit(k, q0, a1, Cd.Code.ret{Cd.Atom.loc{i}}, R.Cx.defs(x), ls, n, g, Sp.part.fit(Cd.Code.pap{k, q0, a1, Cd.Code.ret{Cd.Atom.loc{i}}}, p, R.Cx.env(x), h, ns, ls, n, u, g, a))), n0, q, env2, fs, h2))

def pap.join(+k: List<&2, Word(8n)>, +q0: Bool, +a1: Cd.Atom, +c2: Cd.Code, +p: Fs.Prog, +x: R.Cx, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, trees: Pr.Trees(p, R.Cx.env(x)), +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, +a: Sp.Part(Cd.Code.pap{k, q0, a1, c2}, p, R.Cx.env(x), h, ns, ls, n, u, g), +e: {c2 == Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}} : Cd.Code}, hf: Found(Cd.Def.find(R.Cx.defs(x), k)), +ka: R.True(K.Sh.is_full(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)))), +n0: Nat, +q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, hr: C.Here(Cd.Code.pap{k, q0, a1, c2}, ls, n, g, x, n0, env, fs)) -> N.Runs(p, x, n0, q, Fl.State{C.Code.plain(Cd.Code.pap{k, q0, a1, c2}, Fa.Place{h, ns}, ls, n, u), env, fs}):
  %Equal.sym(Cd.Code, c2, Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}}, e) : N.Runs(p, x, n0, q, Fl.State{C.Code.plain(Cd.Code.pap{k, q0, a1, _}, Fa.Place{h, ns}, ls, n, u), env, fs})
  pap.end(k, q0, a1, List.length(&2, Ps.Lv, ls), p, x, h, ns, trees, ls, n, u, g, (%e : Sp.Part(Cd.Code.pap{k, q0, a1, _}, p, R.Cx.env(x), h, ns, ls, n, u, g); a), hf, ka, n0, q, env, fs, (%e : C.Here(Cd.Code.pap{k, q0, a1, _}, ls, n, g, x, n0, env, fs); hr))

def push.use(-f: Cd.Code, -as: List<&2, Cd.Atom>, -c2: Cd.Code, -site: Nt.Fn, -v: Nat, -p: Fs.Prog, -E: D.Env, -h: Nt.Home, -ns: Nm.Trie<Fc.Info>, -ls: List<&2, Ps.Lv>, -n: Nat, -u: Nat, +g: Bool, -G: Type, a: Sp.Push(f, as, c2, site, v, p, E, h, ns, ls, n, u, g),
  k: @+vs: List<&2, K.Sh> -> @+ea: {K.Atoms.held(as, D.Env.defs(E), Re.Lvs.shs(ls)) == Some{vs} : Maybe<&2, List<&2, K.Sh>>} -> @+eg: {Ps.Code.gives(f) == g : Bool} -> @+o: Si.Owned(E, site, Fl.Way.frame{}, f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), Ps.Code.gives(c2), Ps.Code.gives(f)) ->
    @+b: Sp.Part(c2, p, E, h, ns, ls, n, 1n+v, Ps.Code.gives(c2)) -> G) -> G:
  match a:
    case Tuple{Tuple{+vs, ea}, Tuple{eg, Tuple{o, b}}}:
      k(vs)(ea)(eg)(o)(b)

# The induction
# -------------

# a: what is known of the code c before it runs
def code.go(~limits: Cfg.Limits, c: Cd.Code, +p: Fs.Prog, +x: R.Cx, +real: N.Real(x), +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, facts: Facts(~limits, p, x, ns), +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, +a: Sp.Part(c, p, R.Cx.env(x), h, ns, ls, n, u, g), +n0: Nat, +q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +hr: C.Here(c, ls, n, g, x, n0, env, fs)) -> N.Runs(p, x, n0, q, Fl.State{C.Code.plain(c, Fa.Place{h, ns}, ls, n, u), env, fs}):
  match c:
    case Cd.Code.ret{+a1}:
      En.ret.right(a1, p, x, ls, n, g, Sp.part.kd(Cd.Code.ret{a1}, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env, fs, hr)
    case Cd.Code.lit{+v}:
      Lt.lit.right(v, p, x, ls, n, g, Sp.part.kd(Cd.Code.lit{v}, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env, fs, hr)
    case Cd.Code.eval{+a1}:
      En.eval.right(a1, p, x, ls, n, g, Sp.part.kd(Cd.Code.eval{a1}, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env, fs, hr)
    case Cd.Code.app{+q0, +a1, +a2}:
      En.app.right(q0, a1, a2, p, x, ls, n, g, Sp.part.kd(Cd.Code.app{q0, a1, a2}, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env, fs, hr)
    case Cd.Code.apply{+q0, +a1, +a2}:
      En.apply.right(q0, a1, a2, p, x, ls, n, g, Sp.part.kd(Cd.Code.apply{q0, a1, a2}, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env, fs, hr)
    case Cd.Code.min{+a1, +a2}:
      En.min.right(a1, a2, p, x, ls, n, g, Sp.part.kd(Cd.Code.min{a1, a2}, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env, fs, hr)
    case Cd.Code.stuck{}:
      En.stuck.right(p, x, ls, n, g, n0, q, env, fs, hr)
    case Cd.Code.call{+k, Nil{}}:
      Empty.absurd(N.Runs(p, x, n0, q, Fl.State{C.Code.plain(Cd.Code.call{k, Nil{}}, Fa.Place{h, ns}, ls, n, u), env, fs}), Sp.part.kd(Cd.Code.call{k, Nil{}}, p, R.Cx.env(x), h, ns, ls, n, u, g, a))
    case Cd.Code.call{+k, Con{+a1, +as}}:
      facts.infos(~limits, p, x, ns, N.Runs(p, x, n0, q, Fl.State{C.Code.plain(Cd.Code.call{k, Con{a1, as}}, Fa.Place{h, ns}, ls, n, u), env, fs}), facts, infos => calls => trees => Ca.call.right(~limits, k, a1, as, p, x, real, h, ns, infos(k), calls, trees, ls, n, u, g, Sp.part.kd(Cd.Code.call{k, Con{a1, as}}, p, R.Cx.env(x), h, ns, ls, n, u, g, a), Sp.part.in(Cd.Code.call{k, Con{a1, as}}, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env, fs, hr))
    case Cd.Code.jump{+k}:
      facts.infos(~limits, p, x, ns, N.Runs(p, x, n0, q, Fl.State{C.Code.plain(Cd.Code.jump{k}, Fa.Place{h, ns}, ls, n, u), env, fs}), facts, _ => calls => _ => Ca.jump.right(k, p, x, real, calls, ls, n, g, Sp.part.kd(Cd.Code.jump{k}, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env, fs, hr))
    case Cd.Code.push{+f, +as, +c2}:
      push.use(f, as, c2, Nt.Home.fn(h, Nat.add(C.Sites.count(f, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(Ps.Code.gives(c2))]), 1n+Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n))), u)), Nat.add(C.Sites.count(f, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(Ps.Code.gives(c2))]), 1n+Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n))), u), p, R.Cx.env(x), h, ns, ls, n, u, g, N.Runs(p, x, n0, q, Fl.State{C.Code.plain(Cd.Code.push{f, as, c2}, Fa.Place{h, ns}, ls, n, u), env, fs}), Sp.push.part(f, as, c2, p, R.Cx.env(x), h, ns, ls, n, u, g, a), vs => ea => eg => o => b =>
        Si.push.right(f, as, c2, C.Code.plain(c2, Fa.Place{h, ns}, ls, n, 1n+Nat.add(C.Sites.count(f, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(Ps.Code.gives(c2))]), 1n+Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n))), u)), Nt.Home.fn(h, Nat.add(C.Sites.count(f, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(Ps.Code.gives(c2))]), 1n+Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n))), u)), p, x, ls, n, g, vs, ea, eg, o, F.push.waits(f, as, c2, R.Cx.defs(x), ls, g, Sp.part.fit(Cd.Code.push{f, as, c2}, p, R.Cx.env(x), h, ns, ls, n, u, g, a)), n0, q, env, fs, hr, fs2 => h2 => code.go(~limits, c2, p, x, real, h, ns, facts, ls, n, 1n+Nat.add(C.Sites.count(f, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(Ps.Code.gives(c2))]), 1n+Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n))), u), Ps.Code.gives(c2), b, n0, q, env, fs2, h2)))
    case Cd.Code.clo{+q0, +f, +as, +c2}:
      Si.clo.right(q0, f, as, c2, Nt.Home.fn(h, Nat.add(C.Sites.count(f, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(False{})]), 1n+Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n))), u)), p, x, ls, n, g, False{}, Sp.part.kd(Cd.Code.clo{q0, f, as, c2}, p, R.Cx.env(x), h, ns, ls, n, u, g, a), Sp.clo.site(q0, f, as, c2, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env, fs, hr)
    case Cd.Code.exp{+f, +as, +c2}:
      Si.exp.right(f, as, c2, Nt.Home.fn(h, Nat.add(C.Sites.count(f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n), Ps.Held.count(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n))), u)), p, x, ls, n, g, False{}, Sp.part.kd(Cd.Code.exp{f, as, c2}, p, R.Cx.env(x), h, ns, ls, n, u, g, a), Sp.exp.site(f, as, c2, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env, fs, hr)
    case Cd.Code.tup{+q0, +a1, +a2, +d}:
      three.use(K.True(K.Sh.is_term(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)))), K.True(K.Sh.is_term(K.Atom.sh(a2, R.Cx.defs(x), Re.Lvs.shs(ls)))), K.Kd(d, R.Cx.defs(x), K.Shs.append(Re.Lvs.shs(ls), [K.Sh.term{}]), g), N.Runs(p, x, n0, q, Fl.State{C.Code.plain(Cd.Code.tup{q0, a1, a2, d}, Fa.Place{h, ns}, ls, n, u), env, fs}), Sp.part.kd(Cd.Code.tup{q0, a1, a2, d}, p, R.Cx.env(x), h, ns, ls, n, u, g, a), ka => kb => _ =>
        Bi.tup.right(q0, a1, a2, d, C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, u), p, x, ls, n, g, ka, kb, n0, q, env, fs, hr, env2 => h2 => code.go(~limits, d, p, x, real, h, ns, facts, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, u, g, Sp.tup.part(q0, a1, a2, d, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env2, fs, h2)))
    case Cd.Code.con{+a1, +a2, +d}:
      parts.use(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), K.Atom.sh(a2, R.Cx.defs(x), Re.Lvs.shs(ls)), N.Runs(p, x, n0, q, Fl.State{C.Code.plain(Cd.Code.con{a1, a2, d}, Fa.Place{h, ns}, ls, n, u), env, fs}), made.known(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), K.Atom.sh(a2, R.Cx.defs(x), Re.Lvs.shs(ls)), z => K.Kd(d, R.Cx.defs(x), K.Shs.append(Re.Lvs.shs(ls), [z]), g), Sp.part.kd(Cd.Code.con{a1, a2, d}, p, R.Cx.env(x), h, ns, ls, n, u, g, a)), sa => sb => ea => eb => ka => kb =>
        Bi.con.right(a1, a2, d, C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, [Ps.Lv.con{n, Ps.Atom.lv(ls, a1), Ps.Atom.lv(ls, a2)}]), 1n+n, u), p, x, ls, n, g, sa, sb, ea, eb, ka, kb, n0, q, env, fs, hr, env2 => h2 => code.go(~limits, d, p, x, real, h, ns, facts, Ps.Lvs.append(ls, [Ps.Lv.con{n, Ps.Atom.lv(ls, a1), Ps.Atom.lv(ls, a2)}]), 1n+n, u, g, Sp.con.part(a1, a2, d, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env2, fs, h2)))
    case Cd.Code.pap{+k, +q0, +a1, +c2}:
      two.use(K.Last(c2, K.Shs.length(Re.Lvs.shs(ls))), K.P3(K.True(K.Def.is_fun(Cd.Def.find(R.Cx.defs(x), k))), K.True(K.Sh.is_full(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)))), K.Kd(c2, R.Cx.defs(x), K.Shs.append(Re.Lvs.shs(ls), [K.Sh.term{}]), g)), N.Runs(p, x, n0, q, Fl.State{C.Code.plain(Cd.Code.pap{k, q0, a1, c2}, Fa.Place{h, ns}, ls, n, u), env, fs}), Sp.part.kd(Cd.Code.pap{k, q0, a1, c2}, p, R.Cx.env(x), h, ns, ls, n, u, g, a), la => r =>
        three.use(K.True(K.Def.is_fun(Cd.Def.find(R.Cx.defs(x), k))), K.True(K.Sh.is_full(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)))), K.Kd(c2, R.Cx.defs(x), K.Shs.append(Re.Lvs.shs(ls), [K.Sh.term{}]), g), N.Runs(p, x, n0, q, Fl.State{C.Code.plain(Cd.Code.pap{k, q0, a1, c2}, Fa.Place{h, ns}, ls, n, u), env, fs}), r, isf => ka => _ =>
          facts.infos(~limits, p, x, ns, N.Runs(p, x, n0, q, Fl.State{C.Code.plain(Cd.Code.pap{k, q0, a1, c2}, Fa.Place{h, ns}, ls, n, u), env, fs}), facts, _ => _ => trees => pap.join(k, q0, a1, c2, p, x, h, ns, trees, ls, n, u, g, a, F.last.is(c2, ls, la), fun.found(Cd.Def.find(R.Cx.defs(x), k), isf), ka, n0, q, env, fs, hr))))
    case Cd.Code.open{+a1, +d}:
      known.use(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), N.Runs(p, x, n0, q, Fl.State{C.Code.plain(Cd.Code.open{a1, d}, Fa.Place{h, ns}, ls, n, u), env, fs}), open.known(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), vs => K.Kd(d, R.Cx.defs(x), K.Shs.append(Re.Lvs.shs(ls), vs), g), Sp.part.kd(Cd.Code.open{a1, d}, p, R.Cx.env(x), h, ns, ls, n, u, g, a)), sa => ea => ka =>
        Ls.open.right(es => m => C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, es), m, u), a1, d, p, x, real, ls, n, g, sa, ea, ka, n0, q, env, fs, hr, lo => env2 => h2 => code.go(~limits, d, p, x, real, h, ns, facts, Ps.Lvs.append(ls, F.Open.levels(Ps.Atom.lv(ls, a1), n)), Ff.Open.count(Ps.Atom.lv(ls, a1), n), u, g, Sp.open.part(a1, d, p, R.Cx.env(x), h, ns, ls, n, u, g, lo, a), n0, q, env2, fs, h2)))
    case Cd.Code.split{+q0, +a1, +d}:
      Ap.split.right(q0, a1, d, C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n, u), p, x, ls, n, g, apart.term(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), K.Kd(d, R.Cx.defs(x), K.Shs.append(Re.Lvs.shs(ls), K.Shs.terms(2n)), g), Sp.part.kd(Cd.Code.split{q0, a1, d}, p, R.Cx.env(x), h, ns, ls, n, u, g, a)), n0, q, env, fs, hr, lo => env2 => h2 =>
        code.go(~limits, d, p, x, real, h, ns, facts, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n, u, g, Sp.split.part(q0, a1, d, p, R.Cx.env(x), h, ns, ls, n, u, g, lo, a), n0, q, env2, fs, h2))
    case Cd.Code.unpair{+a1, +d}:
      Ap.unpair.right(a1, d, C.Code.plain(d, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, u), p, x, ls, n, g, apart.term(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), K.Kd(d, R.Cx.defs(x), K.Shs.append(Re.Lvs.shs(ls), K.Shs.terms(3n)), g), Sp.part.kd(Cd.Code.unpair{a1, d}, p, R.Cx.env(x), h, ns, ls, n, u, g, a)), n0, q, env, fs, hr, lo => env2 => h2 =>
        code.go(~limits, d, p, x, real, h, ns, facts, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, u, g, Sp.unpair.part(a1, d, p, R.Cx.env(x), h, ns, ls, n, u, g, lo, a), n0, q, env2, fs, h2))
    case Cd.Code.data{+a1, +d}:
      Te.data.right(a1, d, C.Code.plain(d, Fa.Place{h, ns}, ls, n, u), p, x, ls, n, g, apart.term(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), K.Kd(d, R.Cx.defs(x), Re.Lvs.shs(ls), g), Sp.part.kd(Cd.Code.data{a1, d}, p, R.Cx.env(x), h, ns, ls, n, u, g, a)), n0, q, env, fs, hr, lo => h2 =>
        code.go(~limits, d, p, x, real, h, ns, facts, ls, n, u, g, Sp.data.part(a1, d, p, R.Cx.env(x), h, ns, ls, n, u, g, lo, a), n0, q, env, fs, h2))
    case Cd.Code.rfl{+a1, +d}:
      Te.rfl.right(a1, d, C.Code.plain(d, Fa.Place{h, ns}, ls, n, u), p, x, ls, n, g, apart.term(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), K.Kd(d, R.Cx.defs(x), Re.Lvs.shs(ls), g), Sp.part.kd(Cd.Code.rfl{a1, d}, p, R.Cx.env(x), h, ns, ls, n, u, g, a)), n0, q, env, fs, hr, lo => h2 =>
        code.go(~limits, d, p, x, real, h, ns, facts, ls, n, u, g, Sp.rfl.part(a1, d, p, R.Cx.env(x), h, ns, ls, n, u, g, lo, a), n0, q, env, fs, h2))
    case Cd.Code.mat{+a1, +k, +h1, +m1}:
      Wy.mat.right(Facts(~limits, p, x, ns), facts, a1, k, h1, m1, C.Code.plain(h1, Fa.Place{h, ns}, ls, n, u), C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.Mat.next(C.Atom.at(ls, a1), C.Sites.count(h1, ls, n), u)), p, x, ls, n, g, mat.term(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), k, K.Kd(h1, R.Cx.defs(x), Re.Lvs.shs(ls), g), K.Kd(m1, R.Cx.defs(x), Re.Lvs.shs(ls), g), Sp.part.kd(Cd.Code.mat{a1, k, h1, m1}, p, R.Cx.env(x), h, ns, ls, n, u, g, a)), n0, q, env, fs, hr,
        f => lo => h2 => code.go(~limits, h1, p, x, real, h, ns, f, ls, n, u, g, Sp.mat.first(a1, k, h1, m1, p, R.Cx.env(x), h, ns, ls, n, u, g, lo, a), n0, q, env, fs, h2),
        f => lo => h2 => code.go(~limits, m1, p, x, real, h, ns, f, ls, n, C.Mat.next(C.Atom.at(ls, a1), C.Sites.count(h1, ls, n), u), g, Sp.mat.second(a1, k, h1, m1, p, R.Cx.env(x), h, ns, ls, n, u, g, lo, a), n0, q, env, fs, h2))
    case Cd.Code.more{+a1, +h1, +m1}:
      known.use(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), N.Runs(p, x, n0, q, Fl.State{C.Code.plain(Cd.Code.more{a1, h1, m1}, Fa.Place{h, ns}, ls, n, u), env, fs}), more.known(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), K.Kd(h1, R.Cx.defs(x), K.Atom.fill(Re.Lvs.shs(ls), a1), g), K.Kd(m1, R.Cx.defs(x), Re.Lvs.shs(ls), g), Sp.part.kd(Cd.Code.more{a1, h1, m1}, p, R.Cx.env(x), h, ns, ls, n, u, g, a)), sa => ea => ka =>
        Ls.more.right(Facts(~limits, p, x, ns), facts, a1, h1, m1, C.Code.plain(h1, Fa.Place{h, ns}, Ps.Atom.fill(ls, a1), n, u), C.Code.plain(m1, Fa.Place{h, ns}, ls, n, C.More.next(Ps.Atom.lv(ls, a1), C.Sites.count(h1, Ps.Atom.fill(ls, a1), n), u)), p, x, ls, n, g, sa, ea, ka, n0, q, env, fs, hr,
          f => lo => h2 => code.go(~limits, h1, p, x, real, h, ns, f, Ps.Atom.fill(ls, a1), n, u, g, Sp.more.first(a1, h1, m1, p, R.Cx.env(x), h, ns, ls, n, u, g, lo, a), n0, q, env, fs, h2),
          f => lo => h2 => code.go(~limits, m1, p, x, real, h, ns, f, ls, n, C.More.next(Ps.Atom.lv(ls, a1), C.Sites.count(h1, Ps.Atom.fill(ls, a1), n), u), g, Sp.more.second(a1, h1, m1, p, R.Cx.env(x), h, ns, ls, n, u, g, lo, a), n0, q, env, fs, h2)))
    case Cd.Code.cut{+as, +d}:
      shs.use(K.Atoms.shs(as, R.Cx.defs(x), Re.Lvs.shs(ls)), N.Runs(p, x, n0, q, Fl.State{C.Code.plain(Cd.Code.cut{as, d}, Fa.Place{h, ns}, ls, n, u), env, fs}), Sp.held.of(K.Atoms.shs(as, R.Cx.defs(x), Re.Lvs.shs(ls)), vs => K.Kd(d, R.Cx.defs(x), vs, g), Sp.part.kd(Cd.Code.cut{as, d}, p, R.Cx.env(x), h, ns, ls, n, u, g, a)), ss => ea =>
        Ls.cut.right(as, d, C.Code.plain(d, Fa.Place{h, ns}, Ps.Atoms.lvs(ls, as), n, u), p, x, ls, n, g, ss, ea, n0, q, env, fs, hr, h2 => code.go(~limits, d, p, x, real, h, ns, facts, Ps.Atoms.lvs(ls, as), n, u, g, Sp.cut.part(as, d, p, R.Cx.env(x), h, ns, ls, n, u, g, a), n0, q, env, fs, h2)))
    case Cd.Code.case{+a1, +k, +r0, +h1, +m1}:
      two.use(K.True(Nat.is_lt(r0, Nu.n16())), K.Apart(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), K.P2(K.Kd(h1, R.Cx.defs(x), K.Shs.append(Re.Lvs.shs(ls), K.Shs.terms(r0)), g), K.Kd(m1, R.Cx.defs(x), Re.Lvs.shs(ls), g))), N.Runs(p, x, n0, q, Fl.State{C.Code.plain(Cd.Code.case{a1, k, r0, h1, m1}, Fa.Place{h, ns}, ls, n, u), env, fs}), Sp.part.kd(Cd.Code.case{a1, k, r0, h1, m1}, p, R.Cx.env(x), h, ns, ls, n, u, g, a), few => ap =>
        Cs.case.right(Facts(~limits, p, x, ns), facts, a1, k, r0, h1, m1, C.Code.plain(h1, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u), C.Code.plain(m1, Fa.Place{h, ns}, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u)), p, x, ls, n, g, apart.term(K.Atom.sh(a1, R.Cx.defs(x), Re.Lvs.shs(ls)), K.P2(K.Kd(h1, R.Cx.defs(x), K.Shs.append(Re.Lvs.shs(ls), K.Shs.terms(r0)), g), K.Kd(m1, R.Cx.defs(x), Re.Lvs.shs(ls), g)), ap), few, n0, q, env, fs, hr,
          f => lo => env2 => h2 => code.go(~limits, h1, p, x, real, h, ns, f, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n), u, g, Sp.case.first(a1, k, r0, h1, m1, p, R.Cx.env(x), h, ns, ls, n, u, g, lo, a), n0, q, env2, fs, h2),
          f => lo => env2 => h2 => code.go(~limits, m1, p, x, real, h, ns, f, ls, 1n+n, Nat.add(C.Sites.count(h1, Ps.Lvs.append(ls, Ps.Lvs.terms(r0, 1n+n)), Nat.add(r0, 1n+n)), u), g, Sp.case.second(a1, k, r0, h1, m1, p, R.Cx.env(x), h, ns, ls, n, u, g, lo, a), n0, q, env2, fs, h2)))

# the levels fit, since they are those of a run
def start(~limits: Cfg.Limits, +c: Cd.Code, +p: Fs.Prog, +x: R.Cx, +real: N.Real(x), +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, facts: Facts(~limits, p, x, ns), +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, kd: K.Kd(c, R.Cx.defs(x), Re.Lvs.shs(ls), g), own: Pr.Has(Ps.Sites.specs(Ps.Code.sites(c, ls, n), h, u), R.Cx.env(x)), within: Sp.In(C.Code.plain(c, Fa.Place{h, ns}, ls, n, u), p, R.Cx.env(x)), +n0: Nat, +q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +hr: C.Here(c, ls, n, g, x, n0, env, fs)) -> N.Runs(p, x, n0, q, Fl.State{C.Code.plain(c, Fa.Place{h, ns}, ls, n, u), env, fs}):
  code.go(~limits, c, p, x, real, h, ns, facts, ls, n, u, g, ((here.sized(c, ls, n, g, x, n0, env, fs, hr), kd), (own, within)), n0, q, env, fs, hr)

# LAW
def C.code.right(limits, c, p, x, real, h, ns, infos, calls, trees, ls, n, u, g, kd, own, within, n0, q, env, fs, here):
  start(~limits, c, p, x, real, h, ns, (infos, (calls, trees)), ls, n, u, g, kd, own, within, n0, q, env, fs, here)
