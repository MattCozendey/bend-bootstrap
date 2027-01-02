# Drive, codes: the instructions that build values
# ================================================
#
# push, tup, con, clo, exp, pap, lit: the program does nothing for them, as the
# optimizer keeps the new value as a symbol or a name.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./code_kit.bend as Ki
import ./code_run.bend as Ru
import ./code_sym.bend as Sy
import ./code_st.bend as St
import ./code_step.bend as Sp
import ./code_name.bend as Na
import ./code_whole.bend as Wh
# the laws of other packages that the proofs use are filled in these files
import ./name_lit.bend as Nl
import ../../../Shared/proofs/kit.bend as K1
import ./name_pair.bend as Sname_p
import ./tab_call.bend as Stab_ca
import ./tab_syms.bend as Stab_sy
import ./terms.bend as Te

# Terms
# -----

# an atom with the value v is the value of a term
def holds.use(-m: Maybe<&2, Cd.Val>, -f: Cd.Val -> Bool, -v: Cd.Val, e: R.Is(m, v), h: K1.Yes(Ks.Maybe.holds(m, f))) -> K1.Yes(f(v)):
  (%e : K1.Yes(Ks.Maybe.holds(_, f)); h : K1.Yes(Ks.Maybe.holds(Some{v}, f)))

# Instructions
# ------------

def code.push(+x: R.Cx, +cx: Dr.Ctx, +f: Cd.Code, +as: List<&2, Cd.Atom>, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.push{f, as, c2}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n)) -> A.Code.right(Cd.Code.push{f, as, c2}, e, fs, t, o, cx, x, env):
  +t1: Cd.Code = Cd.Code.push{f, as, c2}
  Sp.many.use(t1, as, xs => gs => vs => Cd.Step.next{Cd.State{c2, xs, Con{Cd.Frame{f, vs}, gs}}}, e, fs, t, o, x, env, r, n, A.Code.right(t1, e, fs, t, o, cx, x, env),
    h, Sp.fine.next(x, n, hn), xs => gs => {==},
    xs => gs => vs => p => b => k0 => d => s => k => St.go.frame(t1, e, fs, t, o, x, env, r, n, h, f, Dr.Atom.syms(e, as), Dr.Mark.one{}, c2, e, t, r, Sname_p.grown.refl(r),
      St.tab.of(Dr.Run.code{t1, e}, fs, t, o, x, env, r, n, h), gs, p, vs, s, xs, b, k))

def code.con(+x: R.Cx, +cx: Dr.Ctx, +a: Cd.Atom, +b: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.con{a, b, c2}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n)) -> A.Code.right(Cd.Code.con{a, b, c2}, e, fs, t, o, cx, x, env):
  Sp.two.use(Cd.Code.con{a, b, c2}, a, b, xs => gs => u => v => Cd.Step.next{Cd.State{c2, Te.snoc.con(xs, u, v), gs}}, e, fs, t, o, x, env, r, n, A.Code.right(Cd.Code.con{a, b, c2}, e, fs, t, o, cx, x, env),
    h, Sp.fine.next(x, n, hn), xs => gs => {==},
    xs => gs => u => v => p => l => k0 => d1 => d2 => s1 => s2 => k => St.go.same(Cd.Code.con{a, b, c2}, e, fs, t, o, x, env, r, n, h, c2, Dr.Syms.snoc(e, Dr.Sym.con{Dr.Atom.sym(e, a), Dr.Atom.sym(e, b)}), gs, p,
      Te.snoc.con(xs, u, v), Stab_ca.syms.snoc(e, Dr.Sym.con{Dr.Atom.sym(e, a), Dr.Atom.sym(e, b)}, R.Cx.defs(x), r, xs, Cd.Val.con{u, v}, l, Sy.con.mk(D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, a)), D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, b)), u, v, s1, s2)), k))

def code.tup(+x: R.Cx, +cx: Dr.Ctx, +q: Bk.Quan, +a: Cd.Atom, +b: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.tup{q, a, b, c2}, e, fs, t, o), x, env, r, n), +hn: A.Sane(x, n)) -> A.Code.right(Cd.Code.tup{q, a, b, c2}, e, fs, t, o, cx, x, env):
  +t1: Cd.Code = Cd.Code.tup{q, a, b, c2}
  -t4 = A.Code.right(t1, e, fs, t, o, cx, x, env)
  Sp.two.use(t1, a, b, xs => gs => u => v => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(xs, Cd.Val.tup{q, u, v}), gs}}, e, fs, t, o, x, env, r, n, t4,
    h, Sp.fine.next(x, n, hn), xs => gs => {==},
    +xs => +gs => +u => +v => +p => +l => k0 => d1 => d2 => +s1 => +s2 => +k => (-t3 = Ks.Atom.is_term(R.Cx.defs(x), xs, b); (+t2 = Ks.Atom.is_term(R.Cx.defs(x), xs, a); Ki.let(K1.Yes(Bool.and(t2, t3)), t4,
      Sp.takes.at(x, n, Cd.State{t1, xs, gs}, k0, hn),
      w => Wh.tup.act(q, x, cx, a, b, c2, e, fs, t, o, env, r, n, h, xs, gs, p, l, u, v, k, s1, s2, Na.named.next(Dr.Pair.named(q, t, Dr.Atom.sym(e, a), Dr.Atom.sym(e, b)), t1, e, fs, t, o, x, env, r, n, h, Cd.Val.tup{q, u, v},
        A.pair.named(t, x, env, r, St.tab.of(Dr.Run.code{t1, e}, fs, t, o, x, env, r, n, h), q, Dr.Atom.sym(e, a), Dr.Atom.sym(e, b), u, v, s1, s2,
          holds.use(R.val.defs(x, xs, a), z => Ks.Val.is_term(z), u, d1, K1.and.l(t2, t3, w)),
          holds.use(R.val.defs(x, xs, b), z => Ks.Val.is_term(z), v, d2, K1.and.r(t2, t3, w))),
        c2, e, gs, p, xs, l, k))))))

def code.clo(+x: R.Cx, +cx: Dr.Ctx, +d: Bool, +f: Cd.Code, +as: List<&2, Cd.Atom>, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.clo{d, f, as, c2}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n)) -> A.Code.right(Cd.Code.clo{d, f, as, c2}, e, fs, t, o, cx, x, env):
  +t2 = Dr.Atom.syms(e, as)
  +t1: Cd.Code = Cd.Code.clo{d, f, as, c2}
  Sp.many.use(t1, as, xs => gs => vs => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(xs, Cd.Val.fun{d, f, vs}), gs}}, e, fs, t, o, x, env, r, n, A.Code.right(t1, e, fs, t, o, cx, x, env),
    h, Sp.fine.next(x, n, hn), xs => gs => {==},
    xs => gs => vs => p => b => k0 => l => s => k => Na.named.next(Dr.Tab.node(t, Dr.Node.fun{d, f, t2}, Dr.Sort.any{}), t1, e, fs, t, o, x, env, r, n, h, Cd.Val.fun{d, f, vs},
      Na.makes.node(t, x, env, r, St.tab.of(Dr.Run.code{t1, e}, fs, t, o, x, env, r, n, h), Dr.Node.fun{d, f, t2}, Cd.Val.fun{d, f, vs}, {==}, Unit{},
        Stab_sy.map.mk(D.Syms.den(R.Cx.defs(x), D.Rho.snoc(r, Some{Cd.Val.fun{d, f, vs}}), t2), z => Cd.Val.fun{d, f, z}, vs, T.syms.grow(R.Cx.defs(x), r, D.Rho.snoc(r, Some{Cd.Val.fun{d, f, vs}}), Na.grown.snoc(r, Some{Cd.Val.fun{d, f, vs}}), t2, vs, s))),
      c2, e, gs, p, xs, b, k))

def code.exp(+x: R.Cx, +cx: Dr.Ctx, +f: Cd.Code, +as: List<&2, Cd.Atom>, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.exp{f, as, c2}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n)) -> A.Code.right(Cd.Code.exp{f, as, c2}, e, fs, t, o, cx, x, env):
  +t2: Cd.Code = Cd.Code.exp{f, as, c2}
  +t1 = Dr.Atom.syms(e, as)
  Sp.many.use(t2, as, xs => gs => vs => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(xs, Cd.Val.exp{f, vs}), gs}}, e, fs, t, o, x, env, r, n, A.Code.right(t2, e, fs, t, o, cx, x, env),
    h, Sp.fine.next(x, n, hn), xs => gs => {==},
    xs => gs => vs => p => b => k0 => l => s => k => Na.named.next(Dr.Tab.node(t, Dr.Node.exp{f, t1}, Dr.Sort.any{}), t2, e, fs, t, o, x, env, r, n, h, Cd.Val.exp{f, vs},
      Na.makes.node(t, x, env, r, St.tab.of(Dr.Run.code{t2, e}, fs, t, o, x, env, r, n, h), Dr.Node.exp{f, t1}, Cd.Val.exp{f, vs}, {==}, Unit{},
        Stab_sy.map.mk(D.Syms.den(R.Cx.defs(x), D.Rho.snoc(r, Some{Cd.Val.exp{f, vs}}), t1), z => Cd.Val.exp{f, z}, vs, T.syms.grow(R.Cx.defs(x), r, D.Rho.snoc(r, Some{Cd.Val.exp{f, vs}}), Na.grown.snoc(r, Some{Cd.Val.exp{f, vs}}), t1, vs, s))),
      c2, e, gs, p, xs, b, k))

def code.pap(+x: R.Cx, +cx: Dr.Ctx, +j: List<&2, Word(8n)>, +d: Bool, +a: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.pap{j, d, a, c2}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n)) -> A.Code.right(Cd.Code.pap{j, d, a, c2}, e, fs, t, o, cx, x, env):
  +t2 = Dr.Atom.sym(e, a)
  +t1: Cd.Code = Cd.Code.pap{j, d, a, c2}
  Sp.one.use(t1, a, xs => gs => v => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(xs, Cd.Val.pap{j, d, v}), gs}}, e, fs, t, o, x, env, r, n, A.Code.right(t1, e, fs, t, o, cx, x, env),
    h, Sp.fine.next(x, n, hn), xs => gs => {==},
    xs => gs => v => p => b => k0 => l => s => k => Na.named.next(Dr.Tab.node(t, Dr.Node.pap{j, d, t2}, Dr.Sort.any{}), t1, e, fs, t, o, x, env, r, n, h, Cd.Val.pap{j, d, v},
      Na.makes.node(t, x, env, r, St.tab.of(Dr.Run.code{t1, e}, fs, t, o, x, env, r, n, h), Dr.Node.pap{j, d, t2}, Cd.Val.pap{j, d, v}, {==}, Unit{},
        Stab_sy.map.mk(D.Sym.den(R.Cx.defs(x), D.Rho.snoc(r, Some{Cd.Val.pap{j, d, v}}), t2), z => Cd.Val.pap{j, d, z}, v, T.sym.grow(R.Cx.defs(x), r, D.Rho.snoc(r, Some{Cd.Val.pap{j, d, v}}), Na.grown.snoc(r, Some{Cd.Val.pap{j, d, v}}), t2, v, s))),
      c2, e, gs, p, xs, b, k))

# Constants
# ---------

# the frames get the constant v at once
def lit.small(+v: Cd.Val, +x: R.Cx, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Sp.at(Cd.Code.lit{v}, e, fs, t, o), x, env, r, n),
  +c: K1.Yes(Ks.Val.is_const(v)), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Cd.Code.lit{v}, xs, gs}} : Cd.Step}) ->
  R.Right(Dr.St.named.ret(Sp.at(Cd.Code.lit{v}, e, fs, t, o), Dr.Lit.named(v, t)), x, env):
  -t1 = R.Right(Dr.St.named.ret(Sp.at(Cd.Code.lit{v}, e, fs, t, o), Dr.Lit.named(v, t)), x, env)
  Ki.sig.use(Nat, j => K1.P2({R.Cx.at(x, 1n+Nat.add(n, j)) == Cd.Step.ret(v, gs) : Cd.Step}, R.Held(x, 1n+Nat.add(n, j), 4n, R.Hands(v, gs))), t1,
    Ru.at.ends(x, n, Cd.State{Cd.Code.lit{v}, xs, gs}, v, gs, k0, Ru.lit.run(v, R.Cx.defs(x), xs, gs)),
    j => q => K1.both({R.Cx.at(x, 1n+Nat.add(n, j)) == Cd.Step.ret(v, gs) : Cd.Step}, R.Held(x, 1n+Nat.add(n, j), 4n, R.Hands(v, gs)), t1, q, k => m => Na.named.ret(Dr.Lit.named(v, t), Cd.Code.lit{v}, e, fs, t, o, x, env, r, n, h, v,
        A.lit.named(t, x, env, r, St.tab.of(Dr.Run.code{Cd.Code.lit{v}, e}, fs, t, o, x, env, r, n, h), v, c), gs, p, j, k, m)))

def lit.if(small: Bool, v: Cd.Val, +x: R.Cx, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Sp.at(Cd.Code.lit{v}, e, fs, t, o), x, env, r, n),
  +c: K1.Yes(Ks.Val.is_const(v)), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Cd.Code.lit{v}, xs, gs}} : Cd.Step}, +k: {R.Cx.at(x, 1n+n) == Cd.Step.lit(v, gs) : Cd.Step}) ->
  R.Right(Dr.St.lit(small, v, Sp.at(Cd.Code.lit{v}, e, fs, t, o)), x, env):
  match small v:
    case True{} +v0:
      lit.small(v0, x, e, fs, t, o, env, r, n, h, c, xs, gs, p, k0)
    case False{} Cd.Val.tup{+q, +a, +b}:
      +v0 = {v : Cd.Val}
      St.go.frame(Cd.Code.lit{v0}, e, fs, t, o, x, env, r, n, h, Cd.Code.push{Cd.Code.pair_b(q), [Cd.Atom.loc{0n}], Cd.Code.lit{b}}, Nil{}, Dr.Mark.one{}, Cd.Code.lit{a}, Nil{}, t, r, Sname_p.grown.refl(r),
        St.tab.of(Dr.Run.code{Cd.Code.lit{v0}, e}, fs, t, o, x, env, r, n, h), gs, p, Cd.Val.nil{}, {==}, Cd.Val.nil{}, {==}, k)
    case False{} Cd.Val.lab{+k1}:
      lit.small(v, x, e, fs, t, o, env, r, n, h, c, xs, gs, p, k0)
    case False{} Cd.Val.rfl{}:
      lit.small(v, x, e, fs, t, o, env, r, n, h, c, xs, gs, p, k0)
    case False{} Cd.Val.opq{}:
      lit.small(v, x, e, fs, t, o, env, r, n, h, c, xs, gs, p, k0)
    case False{} Cd.Val.fun{+d, +f, +vs}:
      lit.small(v, x, e, fs, t, o, env, r, n, h, c, xs, gs, p, k0)
    case False{} Cd.Val.exp{+f, +vs}:
      lit.small(v, x, e, fs, t, o, env, r, n, h, c, xs, gs, p, k0)
    case False{} Cd.Val.pap{+j, +d, +vs}:
      lit.small(v, x, e, fs, t, o, env, r, n, h, c, xs, gs, p, k0)
    case False{} Cd.Val.nil{}:
      lit.small(v, x, e, fs, t, o, env, r, n, h, c, xs, gs, p, k0)
    case False{} Cd.Val.con{+a, +b}:
      lit.small(v, x, e, fs, t, o, env, r, n, h, c, xs, gs, p, k0)

def code.lit(+x: R.Cx, +cx: Dr.Ctx, +v: Cd.Val, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.lit{v}, e, fs, t, o), x, env, r, n), +hn: A.Sane(x, n)) -> A.Code.right(Cd.Code.lit{v}, e, fs, t, o, cx, x, env):
  Sp.step.use(Cd.Code.lit{v}, e, fs, t, o, x, env, r, n, A.Code.right(Cd.Code.lit{v}, e, fs, t, o, cx, x, env), h,
    xs => gs => p => b => k0 => k => lit.if(Dr.Lit.is_small(v), v, x, e, fs, t, o, env, r, n, h, Sp.takes.at(x, n, Cd.State{Cd.Code.lit{v}, xs, gs}, k0, hn), xs, gs, p, k0, k))
