# selection: the label that two labels meet at
# ============================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_test.bend as St
import ./sim_two.bend as Sw
import ./sim_call.bend as Sc
import ./sim_atoms.bend as Sa
import ./sim_tail.bend as Tl
import ./sim_meet.bend as Mt
import ./sim_heap.bend as Sh
import ./rt_help.bend as Rh
import ./rt_kit.bend as Srt_kit
import ../../Wasm/Flat/proofs/terms.bend as Te

# The code
# --------


def new.get(+x: Ss.Fix, -a: Nat, p0: Sp.Pt, at: Sp.At(x, p0, a), +w: Nt.Wd) -> {Nt.Wds.get(Nt.Wds.snoc(Sp.Pt.ls(p0), w), Sp.Pt.n(p0)) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p0 at:
    case Sp.Pt{_, _, _, +ls, _, _, _} Tuple{_, Tuple{_, Tuple{len, _}}}:
      %len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}
      Se.get.last(ls, w)

def sim.min(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +b: Fl.Atom, +room: Nat, p0: Sp.Pt, +at: Sp.At(x, p0, room), +fits: K.Yes(Fl.Atom.fits(a) && Fl.Atom.fits(b))) -> Sn.Sim(x, n, Fl.Code.min{a, b}, p0):
  match p0:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +t22 = Nt.Status.none()
      +t20 = Sa.at.live(x, room, env, k, m, ls, h, e, fs, at)
      +t17 = Sl.Atom.exp(env, b)
      +t14 = Sl.Ins.give(Nt.Exp.loc{m}, k)
      -t12 = {Nt.Ins.call{Sl.Rt.min(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Te.if.none(m, k)} : Nt.Ins}
      +t11 = Ss.Here.state(h)
      +t7 = Nt.Wds.snoc(ls, Nt.Wd.none{})
      +t5: Sp.Pt = Sp.Pt{env, k, m, ls, h, e, fs}
      +t2: Fl.State = Fl.State{Fl.Code.min{a, b}, e, fs}
      -t19: Fl.Step = Fl.Step.next{t2}
      +s = {t2 : Fl.State}
      Tl.tail.two(x, fine, Sn.Code.steps(x), 1n, n, p0, room, at, a, b, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), s, v => w => Fl.Val.is_term(v) && Fl.Val.is_term(w), v => w => Fl.Step.min(v, w, Ss.Fix.bs(x), fs), Nt.Ins.run(n, t12, ls, t11, Ss.Fix.fs(x)),
        Sw.two.step(Fl.Atom.val(e, a), Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => w => Fl.Val.is_term(v) && Fl.Val.is_term(w), v => w => Fl.Step.min(v, w, Ss.Fix.bs(x), fs), {==}, {==}),
        +u => +v => +i => +j => eu => ev => +terms => p1 => p2 => +step => (+t16 = K.and.r(Fl.Val.is_term(u), Fl.Val.is_term(v), terms); (+t15 = K.and.l(Fl.Val.is_term(u), Fl.Val.is_term(v), terms); (+t10 = Sv.Val.word(u, i); (+t8 = Sv.Val.word(v, j); {\{Zero: _ => _ => Sn.ends.more(x, Sn.Code.steps(x), 1n, 0n, t19, Nt.Ins.run(0n, t12, ls, t11, Ss.Fix.fs(x)), {==}, {==}); \{Succ: +p => (-t3 = Ss.Helper.run(x, p, Sl.Rt.min(), [t10, t8], h); (-t1 = Nt.Ins.run(1n+p, t12, ls, t11, Ss.Fix.fs(x)); -t6 = Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, t19, t1); \{Tuple: _ => \{Tuple: +g1 => h1 => \{Tuple: _ => \{Tuple: +g2 => h2 => (+t4 = Srt_kit.exps.con(h, Sl.Atom.exp(env, a), [t17], ls, t10, [t8], g1, Sc.exps.one(h, t17, ls, t8, g2)); {\{Inl: \{Tuple: +c => (-t13 = Ss.Give.call(Fl.Val.lab{c}, fs); \{Tuple: +q0 => q1 => {\{Tuple: +w2 => \{Tuple: +l => \{Tuple: g3 => \{Tuple: live => \{Tuple: after => holds_c => (+holds = {holds_c : Ss.Here.holds(l, Gc.Tree.leaf{Nt.Wd.lab{c}}, w2)}; +t21 = Sv.leaf.word(l, Nt.Wd.lab{c}, w2, holds); (+y = {Nt.Wd.lab{c} : Nt.Wd}; +l2 = Nt.Wds.snoc(ls, w2); -t18 = Nt.State.exp(Ss.Here.state(l), Nt.Exp.loc{m}, l2); -t9 = Nt.Ins.run(1n+p, t14, l2, Ss.Here.state(l), Ss.Fix.fs(x)); +p12 = Sp.Pt.local(t5, w2, l); +a1 = Sp.at.local(x, 0n, room, t5, at, w2, l, live, after); +gw = {(%t21 : {t18 == Some{_} : Maybe<&2, Nt.Wd>}; Sa.at.new(x, room, t5, at, w2, l)) : {t18 == Some{y} : Maybe<&2, Nt.Wd>}}; St.ends.same(x, Sn.Code.steps(x), 1n, 1n+p, t19, t1, t9, (%St.run.one(1n+p, False{}, Nt.Test.none{}, Nt.Exp.loc{m}, Sl.Ins.stuck(), t14, l2, l, Ss.Fix.fs(x), y, gw, {==}) : {t1 == _ : Nt.Res}; Sr.run.call(p, Sl.Rt.min(), [Sl.Atom.exp(env, a), t17], Te.if.none(m, k), ls, t11, Ss.Fix.fs(x), [t10, t8], Ss.ret.state(w2, l), t4, g3)), {\{Tuple: wk => \{Tuple: gk => hk => Tl.give.end(fs, x, fine, 1n+p, t2, Fl.Val.lab{c}, Nt.Exp.loc{m}, k, l2, l, Sa.at.tight(x, room, env, k, 1n+m, l2, l, e, fs, a1), Sv.Ad.cell(0n), gw, (%t21 : Ss.Here.holds(l, Gc.Tree.leaf{y}, _); holds), {==}, Sa.at.top(x, room, env, k, 1n+m, l2, l, e, fs, a1), Tl.give.term(Fl.Val.lab{c}, fs, {==}), wk, gk, hk, (%q1 : {Fl.State.step(Ss.Fix.bs(x), t2) == _ : Fl.Step}; step), (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(e, a), Some{u}, eu) : {Maybe.bind(&2, Fl.Val, Ss.Call, _, x2 => Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, b), z => Ss.Min.call(Fl.Step.min(x2, z, Nil{}, Nil{}), fs))) == Some{t13} : Maybe<&2, Ss.Call>}; %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(e, b), Some{v}, ev) : {Maybe.bind(&2, Fl.Val, Ss.Call, _, z => Ss.Min.call(Fl.Step.min(u, z, Nil{}, Nil{}), fs)) == Some{t13} : Maybe<&2, Ss.Call>}; %Equal.sym(Fl.Step, Fl.Step.min(u, v, Nil{}, Nil{}), Fl.Step.done{Fl.Val.lab{c}}, q0) : {Ss.Min.call(_, fs) == Some{t13} : Maybe<&2, Ss.Call>}; {==})); \{}}; \{}} : @kw2: Se.Evals(k, Re.Frames.tree(fs), l2, l) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, t19, t9)}(Sn.frame.word(p12, x, fine, room, a1))))); \{}}; \{}}; \{}}; \{}}; \{}} : @r3: Ss.Gives(x, 0n, h, Gc.Tree.leaf{Nt.Wd.lab{c}}, t3) -> t6}((%q0 : Ss.Gives.maybe(x, 0n, h, Ss.Min.val(_), t3); Ss.min(x, fine, h, t20, u, v, t15, t16, t10, t8, h1, h2, p))); \{}}); \{}}; \{Inr: \{Tuple: q0 => q1 => {\{Tuple: +s2 => g => Sn.ends.stuck(x, Sn.Code.steps(x), 1n, 1n+p, t2, t1, s2, (%q1 : {Fl.State.step(Ss.Fix.bs(x), t2) == _ : Fl.Step}; step), (%Sr.run.ret(1n+p, Nt.Exp.imm{t22}, t7, s2, Ss.Fix.fs(x), t22, {\{Nt.State: _ => _ => _ => _ => _ => {==}; \{}} : @s4: Nt.State -> {Nt.State.exp(s4, Nt.Exp.imm{t22}, t7) == Some{t22} : Maybe<&2, Nt.Wd>}}(s2)) : {t1 == _ : Nt.Res}; %Sr.run.if(1n+p, True{}, Nt.Test.none{}, Nt.Exp.loc{m}, Sl.Exp.any(), Sl.Ins.stuck(), t14, t7, s2, Ss.Fix.fs(x), {\{Nt.State: _ => _ => _ => _ => _ => (%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(t7, m), Some{Nt.Wd.none{}}, new.get(x, room, t5, at, Nt.Wd.none{})) : {Nt.Exp.test.run(Nt.Test.none{}, _, Some{Nt.Wd.none{}}) == Some{True{}} : Maybe<&2, Bool>}; {==}); \{}} : @s3: Nt.State -> {Nt.State.test(s3, Nt.Test.none{}, Nt.Exp.loc{m}, Sl.Exp.any(), t7) == Some{True{}} : Maybe<&2, Bool>}}(s2)) : {t1 == _ : Nt.Res}; Sr.run.call(p, Sl.Rt.min(), [Sl.Atom.exp(env, a), t17], Te.if.none(m, k), ls, t11, Ss.Fix.fs(x), [t10, t8], Nt.Res.ret{Nt.Wd.none{}, s2}, t4, g))); \{}} : @r2: Ss.Fails(t3) -> t6}((%q0 : Ss.Gives.maybe(x, 0n, h, Ss.Min.val(_), t3); Ss.min(x, fine, h, t20, u, v, t15, t16, t10, t8, h1, h2, p))); \{}}; \{}}} : @mt2: Mt.Meet(Fl.Step.min(u, v, Nil{}, Nil{}), Fl.Step.min(u, v, Ss.Fix.bs(x), fs), Ss.Fix.bs(x), fs) -> t6}(Mt.meet(u, v, Ss.Fix.bs(x), fs))); \{}}; \{}}; \{}}; \{}})); \{}}} : @n2: Nat -> @p13: St.Given(t5, a, u, i) -> @p22: St.Given(t5, b, v, j) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n2, t19, Nt.Ins.run(n2, t12, ls, t11, Ss.Fix.fs(x)))}(n, p1, p2))))))
