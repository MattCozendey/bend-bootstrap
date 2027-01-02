# selection: Rt.eval makes a constructor a pair, and all of Rt.eval
# =================================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_test.bend as St
import ./sim_tail.bend as Tl
import ./sim_round.bend as Rd
import ./sim_words.bend as Wo
import ./sim_makes.bend as Mk
import ./sim_rkit.bend as Rk
import ./sim_take.bend as Tk
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/lin.bend as L
import ./sim_good.bend as Sg
import ./sim_atoms.bend as Sa
import ./sim_call.bend as Sc
import ./sim_chain.bend as Ch
import ./sim_reval.bend as Ev
import ./rt_help.bend as Rh
import ../../../Shared/proofs/split.bend as By
import ./rt_kit.bend as Srt_kit
import ../../Flow/spec.bend as Spe
import ./good_list.bend as Goo
import ./terms.bend as Te

# A constructor
# -------------

# Flow does the same with the constructor as with its pair


def more(+x: Ss.Fix, +n: Nat, +c: Ss.Call, +r: Nt.Res, g: {r == Nt.Res.more{} : Nt.Res}, few: Gc.Lt(n, Sn.Code.steps(x))) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, c, r):
  Inr{Inr{Inl{(g, few)}}}

# Rt.eval
# -------

# the word of a function is no pair
def fun.pair(n: Nat, +q: Bk.Quan, +f: Nt.Fn, +xs: Gc.Tree, +a: Sv.Ad) -> {Nt.Test.run(Nt.Test.pair{q}, Sv.Tree.word(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def not(v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Nat.add(3n, Fl.Split.room())), +i: Sv.Ad, +wk: Nt.Wd, +h1: Sv.holds.of(h, v, i), +hk: Ss.holds.tree(h, fs, wk), +term: K.Yes(Fl.Val.is_term(v)), +o1: K.Yes(Re.is_good.value(v)), +gf: K.Yes(Re.Frames.are_good(fs)), +no: K.No(Fl.Val.is_data(v))) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Sv.run.word(n, v, i, wk, h, x)):
  match v:
    case Fl.Val.lab{_}:
      K.ft(Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Sv.run.word(n, v, i, wk, h, x)), no)
    case Fl.Val.rfl{}:
      K.ft(Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Sv.run.word(n, v, i, wk, h, x)), no)
    case Fl.Val.opq{}:
      Ev.other(v, x, fine, n, fs, h, live, Sh.room.less(h, 3n, Fl.Split.room(), room), i, wk, h1, hk, term, o1, gf, no, {==}, {==}, {==}, {==}, {==}, {==})
    case Fl.Val.tup{+q1, +a1, +b1}:
      Ev.pair(q1, a1, b1, x, fine, n, fs, h, live, Sh.room.less(h, 3n, Fl.Split.room(), room), i, wk, h1, hk, term, o1, gf, no)
    case Fl.Val.ctor{+k1, +vs1}:
      +t15 = Te.call.split()
      -t11 = Fl.Val.chain(vs1)
      +t10 = K.and.r(Te.is_lt.of2(vs1), Re.is_good.fields(vs1), o1)
      -t8 = Fl.Step.eval.pair(False{}, Bk.Quan.Q1{}, Fl.Val.lab{k1}, t11, fs)
      +t6 = Rt.Go(Sl.Rt.eval(), [Rt.L(2n), Rt.L(1n)])
      +t4 = Ss.Here.state(h)
      +t3 = Te.tup.lab(k1, vs1)
      +t2: Fl.Val = Fl.Val.ctor{k1, vs1}
      +t7: Ss.Call = Ss.Call.eval{t2, fs}
      +t1 = Sv.Val.word(Fl.Val.ctor{k1, vs1}, i)
      -t14 = Nt.Ins.run(n, Te.If1.exp(), [t1, wk], t4, Ss.Fix.fs(x))
      -t13 = Nt.Ins.run(n, Te.If1.is_ctor(), [t1, wk], t4, Ss.Fix.fs(x))
      +t5 = Srt_kit.exp.loc(h, 0n, [t1, wk], t1, {==})
      +t17 = Sc.exps.one(h, Rt.L(0n), [t1, wk], t1, t5)
      Rk.same(x, n, t7, Nt.Ins.run(n, Te.If1.data(), [t1, wk], t4, Ss.Fix.fs(x)), t14, St.run.one(n, False{}, Nt.Test.data{}, Rt.L(0n), Te.give.L(), Te.If1.exp(), [t1, wk], h, Ss.Fix.fs(x), t1, t5, (%no : {Nt.Test.run(Nt.Test.data{}, t1, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(t2, i, term, o1))), Rk.same(x, n, t7, t14, t13, St.run.one(n, False{}, Nt.Test.exp{}, Rt.L(0n), Te.goto.code(), Te.If1.is_ctor(), [t1, wk], h, Ss.Fix.fs(x), t1, t5, Sv.test.exp(t2, i, Nt.Wd.none{}, term)), Rk.same(x, n, t7, t13, Nt.Ins.run(n, t15, [t1, wk], t4, Ss.Fix.fs(x)), St.run.one(n, True{}, Nt.Test.is_ctor{}, Rt.L(0n), t15, Te.If1.pair(), [t1, wk], h, Ss.Fix.fs(x), t1, t5, Sv.test.is_ctor(t2, i, Nt.Wd.none{}, term)), By.nat(n, n2 => Rd.Round(x, Sn.Code.steps(x), 1n, n2, t7, Nt.Ins.run(n2, t15, [t1, wk], t4, Ss.Fix.fs(x))), more(x, 0n, t7, Nt.Ins.run(0n, t15, [t1, wk], t4, Ss.Fix.fs(x)), {==}, {==}), +p => (-t16 = Ss.Helper.run(x, p, Sl.Rt.split(), [t1], h); (+t9 = Nt.Ins.run(1n+p, t15, [t1, wk], t4, Ss.Fix.fs(x)); {\{Inl: \{Tuple: e => few => more(x, 1n+p, t7, t9, Sr.run.call(p, Sl.Rt.split(), [Rt.L(0n)], t6, [t1, wk], t4, Ss.Fix.fs(x), [t1], Nt.Res.more{}, t17, e), Sc.short.lt(x, p, few)); \{}}; \{Inr: \{Tuple: +w => \{Tuple: +j => \{Tuple: e2 => \{Tuple: live2 => \{Tuple: +after => hw => Rk.same(x, 1n+p, t7, t9, Nt.Ins.run(1n+p, t6, [t1, wk, w], Ss.Here.state(j), Ss.Fix.fs(x)), Sr.run.call(p, Sl.Rt.split(), [Rt.L(0n)], t6, [t1, wk], t4, Ss.Fix.fs(x), [t1], Ss.ret.state(w, j), t17, e2), Tk.word(j, t3, w2 => Rd.Round(x, Sn.Code.steps(x), 1n, 1n+p, t7, Nt.Ins.run(1n+p, t6, [t1, wk, w2], Ss.Here.state(j), Ss.Fix.fs(x))), w, hw, +a => ha => (+t12 = Sv.Val.word(t3, a); Rk.pass(x, 1n+p, t7, Ss.Call.eval{t3, fs}, Nt.Ins.run(1n+p, t6, [t1, wk, t12], Ss.Here.state(j), Ss.Fix.fs(x)), Equal.trans(Fl.Step, Fl.Step.eval(Ss.Fix.bs(x), t2, fs), t8, Fl.Step.eval(Ss.Fix.bs(x), t3, fs), (%Equal.sym(Bool, Fl.Val.is_data(t2), False{}, no) : {Fl.Step.eval.if(_, Ss.Fix.bs(x), t2, fs) == t8 : Fl.Step}; {==}), (%Equal.sym(Bool, Fl.Val.is_data.go(t11, False{}), False{}, (%no : {Fl.Val.is_data.go(t11, False{}) == _ : Bool}; Ch.data(vs1, t10))) : {t8 == Fl.Step.eval.if(_, Ss.Fix.bs(x), t3, fs) : Fl.Step}; {==})), {==}, _ => (+few = K.and.l(Te.is_lt.of2(vs1), Re.is_good.fields(vs1), o1); +flds = t10; L.le([Re.words.of(vs1), Fl.Val.length(vs1), Re.words.tree(vs1), Gc.Tree.words(Re.Tree.of(t2)), Re.words.tree2(fs), Spe.Val.words(vs1, True{})], [L.F{L.V{0n}, L.P{L.V{1n}, L.P{L.V{1n}, L.V{2n}}}}, L.F{L.P{L.V{1n}, L.V{5n}}, L.V{3n}}, L.F{L.V{2n}, L.V{5n}}, L.F{L.V{1n}, L.C{15n}}], L.P{L.P{L.C{2n}, L.p.C3()}, L.P{L.V{4n}, L.C{0n}}}, L.P{L.C{17n}, L.P{L.V{3n}, L.P{L.V{4n}, L.C{0n}}}}, (L.eq.le(Re.words.of(vs1), Re.add.length(vs1), Ch.words(vs1, flds)), (L.le.rev(Nat.add(Fl.Val.length(vs1), Spe.Val.words(vs1, True{})), Gc.Tree.words(Re.Tree.of(t2)), Wo.value(t2, o1)), (L.eq.le(Re.words.tree(vs1), Spe.Val.words(vs1, True{}), Wo.held(vs1, Goo.held.of(vs1, flds))), (K.lt.le(Fl.Val.length(vs1), 16n, few), {==})))))), Mk.eval.rt(x, fine, 1n+p, fs, t3, Rt.L(2n), Rt.L(1n), [t1, wk, t12], j, (live2, Sh.room.after(Fl.Split.room(), h, j, after, 0n, Sh.room.less(h, Fl.Split.room(), 3n, room))), a, Srt_kit.exp.loc(j, 2n, [t1, wk, t12], t12, {==}), ha, K.and.i(Fl.Val.is_term(t11) && True{}, Re.Val.is_good(t11, Re.Place.value{}), K.and.i(Fl.Val.is_term(t11), True{}, Sg.chain.term(vs1), {==}), Sg.chain.good(vs1, t10)), gf, {==}, wk, Srt_kit.exp.loc(j, 1n, [t1, wk, t12], wk, {==}), Sh.keep(Fl.Split.room(), h, j, after, Re.Frames.tree(fs), wk, hk)))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @r2: Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), p, t16), Ss.Gives(x, Fl.Split.room(), h, Re.Tree.of(t3), t16)) -> Rd.Round(x, Sn.Code.steps(x), 1n, 1n+p, t7, t9)}(Ss.split(x, fine, h, live, Sh.room.less(h, Fl.Split.room(), 3n, room), t2, {==}, o1, {==}, t1, h1, p))))))))
    case Fl.Val.nat{_}:
      K.ft(Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Sv.run.word(n, v, i, wk, h, x)), no)
    case Fl.Val.u32{_}:
      K.ft(Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Sv.run.word(n, v, i, wk, h, x)), no)
    case Fl.Val.word{_, _}:
      K.ft(Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Sv.run.word(n, v, i, wk, h, x)), no)
    case Fl.Val.odd{_}:
      K.ff(Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Sv.run.word(n, v, i, wk, h, x)), term)
    case Fl.Val.fun{+f1, +vs1}:
      +t18 = Re.Val.tree(vs1, True{})
      Ev.other(v, x, fine, n, fs, h, live, Sh.room.less(h, 3n, Fl.Split.room(), room), i, wk, h1, hk, term, o1, gf, no, {==}, {==}, fun.pair(Fl.Val.length(vs1), Bk.Quan.Q0{}, f1, t18, i), fun.pair(Fl.Val.length(vs1), Bk.Quan.Q1{}, f1, t18, i), fun.pair(Fl.Val.length(vs1), Bk.Quan.Q2{}, f1, t18, i), {==})
    case Fl.Val.exp{+f1, +vs1}:
      +t20: Fl.Val = Fl.Val.exp{f1, vs1}
      +t19 = Sv.Val.word(t20, i)
      -t23 = Nt.Ins.run(n, Te.If1.exp(), [t19, wk], Ss.Here.state(h), Ss.Fix.fs(x))
      +t22 = Nt.Ins.run(n, Te.goto.code(), [t19, wk], Ss.Here.state(h), Ss.Fix.fs(x))
      +t21 = Srt_kit.exp.loc(h, 0n, [t19, wk], t19, {==})
      Rk.same(x, n, Ss.Call.eval{t20, fs}, Nt.Ins.run(n, Te.If1.data(), [t19, wk], Ss.Here.state(h), Ss.Fix.fs(x)), t23, St.run.one(n, False{}, Nt.Test.data{}, Rt.L(0n), Te.give.L(), Te.If1.exp(), [t19, wk], h, Ss.Fix.fs(x), t19, t21, (%no : {Nt.Test.run(Nt.Test.data{}, t19, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(t20, i, term, o1))), Rk.same(x, n, Ss.Call.eval{t20, fs}, t23, t22, St.run.one(n, True{}, Nt.Test.exp{}, Rt.L(0n), Te.goto.code(), Te.If1.is_ctor(), [t19, wk], h, Ss.Fix.fs(x), t19, t21, Sv.test.exp(t20, i, Nt.Wd.none{}, term)), Rk.pass(x, n, Ss.Call.eval{t20, fs}, Ss.Call.block{f1, Fl.Way.exp{}, vs1, fs}, t22, {==}, {==}, _ => L.le.up(17n, Gc.Tree.words(Re.Pair.trees(Re.Tree.of(t20), Re.Frames.tree(fs)))), Mk.thunk(x, fine, n, f1, vs1, fs, Rt.L(0n), Rt.L(1n), [t19, wk], h, (live, Sh.room.less(h, 0n, 3n, Sh.room.less(h, 3n, Fl.Split.room(), room))), i, t21, h1, o1, gf, term, wk, Srt_kit.exp.loc(h, 1n, [t19, wk], wk, {==}), hk))))
    case Fl.Val.nil{}:
      K.ff(Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Sv.run.word(n, v, i, wk, h, x)), term)
    case Fl.Val.con{_, _}:
      K.ff(Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Sv.run.word(n, v, i, wk, h, x)), term)

# LAW: the code of Rt.eval on the words of the call
def body(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +good: K.Yes(Ss.Call.is_good(Ss.Call.eval{v, fs})), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Nat.add(3n, Fl.Split.room())), +ws: List<&2, Nt.Wd>, +all: Ss.Here.all(h, Ss.Call.trees(Ss.Call.eval{v, fs}), ws)) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Nt.Ins.run(n, Rt.If1(Nt.Test.data{}, Rt.L(0n), Sl.Ins.give(Rt.L(0n), Rt.L(1n)), Rt.If1(Nt.Test.exp{}, Rt.L(0n), Nt.Ins.goto{Sl.Exp.code(Rt.L(0n)), [Rt.L(0n), Rt.L(1n)]}, Rt.If1(Nt.Test.is_ctor{}, Rt.L(0n), Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Rt.Go(Sl.Rt.eval(), [Rt.L(2n), Rt.L(1n)])}, Rt.If1(Nt.Test.pair{Bk.Quan.Q0{}}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_b(Bk.Quan.Q0{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 0n}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 1n}, Rt.L(2n)])), Rt.If1(Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_a(Bk.Quan.Q1{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 1n}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(2n)])), Rt.If1(Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_a(Bk.Quan.Q2{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 1n}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(2n)])), Sl.Ins.give(Rt.L(0n), Rt.L(1n)))))))), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  +g2 = K.and.l(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Re.Frames.are_good(fs), good)
  Tk.two(h, Re.Tree.of(v), Re.Frames.tree(fs), ws, l => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Nt.Ins.run(n, Rt.If1(Nt.Test.data{}, Rt.L(0n), Sl.Ins.give(Rt.L(0n), Rt.L(1n)), Rt.If1(Nt.Test.exp{}, Rt.L(0n), Nt.Ins.goto{Sl.Exp.code(Rt.L(0n)), [Rt.L(0n), Rt.L(1n)]}, Rt.If1(Nt.Test.is_ctor{}, Rt.L(0n), Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Rt.Go(Sl.Rt.eval(), [Rt.L(2n), Rt.L(1n)])}, Rt.If1(Nt.Test.pair{Bk.Quan.Q0{}}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_b(Bk.Quan.Q0{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 0n}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 1n}, Rt.L(2n)])), Rt.If1(Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_a(Bk.Quan.Q1{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 1n}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(2n)])), Rt.If1(Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_a(Bk.Quan.Q2{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 1n}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(2n)])), Sl.Ins.give(Rt.L(0n), Rt.L(1n)))))))), l, Ss.Here.state(h), Ss.Fix.fs(x))), all, +w1 => +wk => +a1 => +hk =>
    Tk.word(h, v, w => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Nt.Ins.run(n, Rt.If1(Nt.Test.data{}, Rt.L(0n), Sl.Ins.give(Rt.L(0n), Rt.L(1n)), Rt.If1(Nt.Test.exp{}, Rt.L(0n), Nt.Ins.goto{Sl.Exp.code(Rt.L(0n)), [Rt.L(0n), Rt.L(1n)]}, Rt.If1(Nt.Test.is_ctor{}, Rt.L(0n), Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Rt.Go(Sl.Rt.eval(), [Rt.L(2n), Rt.L(1n)])}, Rt.If1(Nt.Test.pair{Bk.Quan.Q0{}}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_b(Bk.Quan.Q0{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 0n}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 1n}, Rt.L(2n)])), Rt.If1(Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_a(Bk.Quan.Q1{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 1n}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(2n)])), Rt.If1(Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_a(Bk.Quan.Q2{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 1n}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(2n)])), Sl.Ins.give(Rt.L(0n), Rt.L(1n)))))))), [w, wk], Ss.Here.state(h), Ss.Fix.fs(x))), w1, a1, +i => +h1 =>
      By.bool.of(Fl.Val.is_data(v), b => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Nt.Ins.run(n, Rt.If1(Nt.Test.data{}, Rt.L(0n), Sl.Ins.give(Rt.L(0n), Rt.L(1n)), Rt.If1(Nt.Test.exp{}, Rt.L(0n), Nt.Ins.goto{Sl.Exp.code(Rt.L(0n)), [Rt.L(0n), Rt.L(1n)]}, Rt.If1(Nt.Test.is_ctor{}, Rt.L(0n), Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Rt.Go(Sl.Rt.eval(), [Rt.L(2n), Rt.L(1n)])}, Rt.If1(Nt.Test.pair{Bk.Quan.Q0{}}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_b(Bk.Quan.Q0{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 0n}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 1n}, Rt.L(2n)])), Rt.If1(Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_a(Bk.Quan.Q1{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 1n}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(2n)])), Rt.If1(Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_a(Bk.Quan.Q2{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 1n}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(2n)])), Sl.Ins.give(Rt.L(0n), Rt.L(1n)))))))), [Sv.Val.word(v, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))), +kind => Rk.same(x, n, Ss.Call.eval{v, fs}, Nt.Ins.run(n, Rt.If1(Nt.Test.data{}, Rt.L(0n), Sl.Ins.give(Rt.L(0n), Rt.L(1n)), Rt.If1(Nt.Test.exp{}, Rt.L(0n), Nt.Ins.goto{Sl.Exp.code(Rt.L(0n)), [Rt.L(0n), Rt.L(1n)]}, Rt.If1(Nt.Test.is_ctor{}, Rt.L(0n), Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Rt.Go(Sl.Rt.eval(), [Rt.L(2n), Rt.L(1n)])}, Rt.If1(Nt.Test.pair{Bk.Quan.Q0{}}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_b(Bk.Quan.Q0{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 0n}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 1n}, Rt.L(2n)])), Rt.If1(Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_a(Bk.Quan.Q1{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 1n}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(2n)])), Rt.If1(Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_a(Bk.Quan.Q2{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 1n}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(2n)])), Sl.Ins.give(Rt.L(0n), Rt.L(1n)))))))), [Sv.Val.word(v, i), wk], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sl.Ins.give(Rt.L(0n), Rt.L(1n)), [Sv.Val.word(v, i), wk], Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, True{}, Nt.Test.data{}, Rt.L(0n), Sl.Ins.give(Rt.L(0n), Rt.L(1n)), Rt.If1(Nt.Test.exp{}, Rt.L(0n), Nt.Ins.goto{Sl.Exp.code(Rt.L(0n)), [Rt.L(0n), Rt.L(1n)]}, Rt.If1(Nt.Test.is_ctor{}, Rt.L(0n), Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Rt.Go(Sl.Rt.eval(), [Rt.L(2n), Rt.L(1n)])}, Rt.If1(Nt.Test.pair{Bk.Quan.Q0{}}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_b(Bk.Quan.Q0{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 0n}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 1n}, Rt.L(2n)])), Rt.If1(Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_a(Bk.Quan.Q1{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 1n}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(2n)])), Rt.If1(Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_a(Bk.Quan.Q2{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 1n}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(2n)])), Sl.Ins.give(Rt.L(0n), Rt.L(1n))))))), [Sv.Val.word(v, i), wk], h, Ss.Fix.fs(x), Sv.Val.word(v, i), Srt_kit.exp.loc(h, 0n, [Sv.Val.word(v, i), wk], Sv.Val.word(v, i), {==}), (%kind : {Nt.Test.run(Nt.Test.data{}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(v, i, K.and.l(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), g2), K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), g2)))), Ev.gives(v, x, fine, n, fs, h, live, Sh.room.less(h, 3n, Fl.Split.room(), room), i, wk, h1, hk, K.and.l(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), g2), K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), g2), K.and.r(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Re.Frames.are_good(fs), good), (%Equal.sym(Bool, Fl.Val.is_data(v), True{}, kind) : {Fl.Step.eval.if(_, Ss.Fix.bs(x), v, fs) == Fl.Step.ret(Ss.Fix.bs(x), v, fs) : Fl.Step}; {==}))), +kind => not(v, x, fine, n, fs, h, live, room, i, wk, h1, hk, K.and.l(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), g2), K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), g2), K.and.r(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Re.Frames.are_good(fs), good), kind))))
