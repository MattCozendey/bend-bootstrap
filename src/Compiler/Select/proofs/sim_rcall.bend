# selection: Rt.call does what Flow does
# ======================================
#
# Its words are the label q of an argument x, the function f, x, and the frame k. It calls f
# with x; with t, a live x is evaluated first, and the frame Rt.app keeps f.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_env.bend as Se
import ./sim_end.bend as Sn
import ./sim_test.bend as St
import ./sim_round.bend as Rd
import ./sim_words.bend as Wo
import ./sim_makes.bend as Mk
import ./sim_rkit.bend as Rk
import ./sim_take.bend as Tk
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/lin.bend as L
import ./rt_kit.bend as Srt_kit
import ./sim_tail.bend as Sim
import ./terms.bend as Te

# the words of the call of f with x are among those of Rt.call

# LAW: the call c goes over into the call of the value v with u, or both are stuck
def Frame.app(v: Fl.Val) -> Fl.Frame:
  Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}

def If1.lab(t: Bool) -> Nt.Ins:
  Rt.If1(Nt.Test.lab{Cd.Name.quan(True{})}, Rt.L(0n), Te.app.L(), Rt.Call.live(t))

def applied(v: Fl.Val, +x: Ss.Fix, +n: Nat, +c: Ss.Call, +d0: Bool, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +r: Nt.Res, +s: Nt.State, +step: {Ss.Call.step(Ss.Fix.bs(x), c) == Fl.Step.app(Ss.Fix.bs(x), d0, v, u, fs) : Fl.Step}, +one: {Rd.Call.rank(c) == 1n : Nat},
  +less: Gc.Le(Gc.Tree.words(Gc.Tree.con{Re.Tree.of(v), Gc.Tree.con{Re.Tree.of(u), Re.Flag.trees(d0, Re.Frames.tree(fs))}}), Nat.add(17n, Rd.Call.words(c))), a: Mk.Applied(v, x, n, d0, u, fs, r, s)) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, c, r):
  match v:
    case Fl.Val.lab{_}:
      Rk.halt(x, n, c, r, s, step, a)
    case Fl.Val.rfl{}:
      Rk.halt(x, n, c, r, s, step, a)
    case Fl.Val.opq{}:
      Rk.halt(x, n, c, r, s, step, a)
    case Fl.Val.tup{_, _, _}:
      Rk.halt(x, n, c, r, s, step, a)
    case Fl.Val.ctor{_, _}:
      Rk.halt(x, n, c, r, s, step, a)
    case Fl.Val.nat{_}:
      Rk.halt(x, n, c, r, s, step, a)
    case Fl.Val.u32{_}:
      Rk.halt(x, n, c, r, s, step, a)
    case Fl.Val.word{_, _}:
      Rk.halt(x, n, c, r, s, step, a)
    case Fl.Val.odd{_}:
      Rk.halt(x, n, c, r, s, step, a)
    case Fl.Val.fun{+f1, +vs1}:
      Rk.pass(x, n, c, Ss.block.fun(f1, d0, u, vs1, fs), r, step, (%Equal.sym(Nat, Rd.Call.rank(c), 1n, one) : Gc.Lt(0n, _); {==}), _ => less, a)
    case Fl.Val.exp{_, _}:
      Rk.halt(x, n, c, r, s, step, a)
    case Fl.Val.nil{}:
      Rk.halt(x, n, c, r, s, step, a)
    case Fl.Val.con{_, _}:
      Rk.halt(x, n, c, r, s, step, a)

# What Flow does
# --------------

def dead.step(+t: Bool, +bs: List<&2, Fl.Block>, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>, e: K.Yes(Te.is_eq.quan(lb))) -> {Ss.Call.step(bs, Ss.Call.call{t, lb, v, u, fs}) == Fl.Step.app(bs, True{}, v, u, fs) : Fl.Step}:
  %Equal.sym(Bool, Te.is_eq.quan(lb), True{}, e) : {Fl.Step.apply.if(_, t, bs, v, u, fs) == Fl.Step.app(bs, True{}, v, u, fs) : Fl.Step}
  {==}

# The code
# --------

# the code calls v with u
def app(+t: Bool, +d0: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +j: Sv.Ad, +wk: Nt.Wd, +h1: Sv.holds.of(h, v, i), +h2: Sv.holds.of(h, u, j), +hk: Ss.holds.tree(h, fs, wk), +term: K.Yes(Fl.Val.is_term(v)), +o1: K.Yes(Re.is_good.value(v)), +o2: K.Yes(Re.is_good.value(u)), +gf: K.Yes(Re.Frames.are_good(fs)), +step: {Ss.Call.step(Ss.Fix.bs(x), Ss.Call.call{t, lb, v, u, fs}) == Fl.Step.app(Ss.Fix.bs(x), d0, v, u, fs) : Fl.Step}) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.call{t, lb, v, u, fs}, Nt.Ins.run(n, Sl.Ins.app(d0, Rt.L(1n), Rt.L(2n), Rt.L(3n)), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  +t3 = Sv.Val.word(u, j)
  +t2 = Sv.Val.word(v, i)
  +t1: Gc.Tree = Gc.Tree.con{Re.Tree.of(v), Re.Pair.trees(Re.Tree.of(u), Re.Frames.tree(fs))}
  applied(v, x, n, Ss.Call.call{t, lb, v, u, fs}, d0, u, fs, Nt.Ins.run(n, Sl.Ins.app(d0, Rt.L(1n), Rt.L(2n), Rt.L(3n)), [Nt.Wd.lab{lb}, t2, t3, wk], Ss.Here.state(h), Ss.Fix.fs(x)), Ss.Here.state(h), step, {==}, By.bool(d0, d02 => Gc.Le(Gc.Tree.words(Gc.Tree.con{Re.Tree.of(v), Gc.Tree.con{Re.Tree.of(u), Re.Flag.trees(d02, Re.Frames.tree(fs))}}), Nat.add(17n, Gc.Tree.words(Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.lab{lb}}, t1}))), L.le.up(17n, Gc.Tree.words(t1)), L.le.up(17n, Gc.Tree.words(t1))),
    Mk.app(v, x, fine, n, d0, fs, Rt.L(1n), Rt.L(2n), Rt.L(3n), [Nt.Wd.lab{lb}, t2, t3, wk], h, (live, Sh.room.less(h, 0n, 3n, room)), i, j, u, Srt_kit.exp.loc(h, 1n, [Nt.Wd.lab{lb}, t2, t3, wk], t2, {==}), h1, o1, Srt_kit.exp.loc(h, 2n, [Nt.Wd.lab{lb}, t2, t3, wk], t3, {==}), h2, o2, gf, wk, Srt_kit.exp.loc(h, 3n, [Nt.Wd.lab{lb}, t2, t3, wk], wk, {==}), hk, term))

# LAW: the code of Rt.call on the words of the call
def body(+t: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +good: K.Yes(Ss.Call.is_good(Ss.Call.call{t, lb, v, u, fs})), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +ws: List<&2, Nt.Wd>, +all: Ss.Here.all(h, Ss.Call.trees(Ss.Call.call{t, lb, v, u, fs}), ws)) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.call{t, lb, v, u, fs}, Nt.Ins.run(n, If1.lab(t), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  -t5 = Ss.Here.state(h)
  +t4 = Re.is_good.value(u)
  -t3: Ss.Call = Ss.Call.call{t, lb, v, u, fs}
  +t2 = Fl.Val.is_term(v)
  +t1 = Re.is_good.value(v)
  +g3 = K.and.l(t2 && t1 && t4, Re.Frames.are_good(fs), good)
  +g2 = K.and.l(t2 && t1, t4, g3)
  Tk.four(h, Gc.Tree.leaf{Nt.Wd.lab{lb}}, Re.Tree.of(v), Re.Tree.of(u), Re.Frames.tree(fs), ws, l => Rd.Round(x, Sn.Code.steps(x), 1n, n, t3, Nt.Ins.run(n, If1.lab(t), l, t5, Ss.Fix.fs(x))), all, w0 => +w1 => +w2 => +wk => a0 => a1 => a2 => +hk =>
    Tk.leaf(h, Nt.Wd.lab{lb}, w => Rd.Round(x, Sn.Code.steps(x), 1n, n, t3, Nt.Ins.run(n, If1.lab(t), [w, w1, w2, wk], t5, Ss.Fix.fs(x))), w0, a0,
      Tk.word(h, v, w => Rd.Round(x, Sn.Code.steps(x), 1n, n, t3, Nt.Ins.run(n, If1.lab(t), [Nt.Wd.lab{lb}, w, w2, wk], t5, Ss.Fix.fs(x))), w1, a1, +i => +h1 =>
        Tk.word(h, u, w => Rd.Round(x, Sn.Code.steps(x), 1n, n, t3, Nt.Ins.run(n, If1.lab(t), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), w, wk], t5, Ss.Fix.fs(x))), w2, a2, j => +h2 =>
          (+t7 = Te.is_eq.quan(lb); -t6 = Ss.Here.state(h); +t5: Ss.Call = Ss.Call.call{True{}, lb, v, u, fs}; +t42 = Rk.Eval.state(u, Con{Frame.app(v), fs}); +t3 = Sv.Val.word(v, i); +t12 = Sv.Val.word(u, j); Rk.same(x, n, Ss.Call.call{t, lb, v, u, fs}, Nt.Ins.run(n, If1.lab(t), [Nt.Wd.lab{lb}, t3, t12, wk], t6, Ss.Fix.fs(x)), Nt.Ins.run(n, Sr.Pick(t7, Te.app.L(), Rt.Call.live(t)), [Nt.Wd.lab{lb}, t3, t12, wk], t6, Ss.Fix.fs(x)), St.run.one(n, t7, Nt.Test.lab{Cd.Name.quan(True{})}, Rt.L(0n), Te.app.L(), Rt.Call.live(t), [Nt.Wd.lab{lb}, t3, t12, wk], h, Ss.Fix.fs(x), Nt.Wd.lab{lb}, Srt_kit.exp.loc(h, 0n, [Nt.Wd.lab{lb}, t3, t12, wk], Nt.Wd.lab{lb}, {==}), {==}), By.bool.of(t7, b => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.call{t, lb, v, u, fs}, Nt.Ins.run(n, Sr.Pick(b, Te.app.L(), Rt.Call.live(t)), [Nt.Wd.lab{lb}, t3, t12, wk], t6, Ss.Fix.fs(x))), +e => By.bool(t, t22 => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.call{t22, lb, v, u, fs}, Nt.Ins.run(n, Sr.Pick(True{}, Te.app.L(), Rt.Call.live(t22)), [Nt.Wd.lab{lb}, t3, t12, wk], t6, Ss.Fix.fs(x))), app(True{}, True{}, x, fine, n, lb, v, u, fs, h, live, room, i, j, wk, h1, h2, hk, K.and.l(t2, t1, g2), K.and.r(t2, t1, g2), K.and.r(t2 && t1, t4, g3), K.and.r(t2 && t1 && t4, Re.Frames.are_good(fs), good), dead.step(True{}, Ss.Fix.bs(x), lb, v, u, fs, e)), app(False{}, True{}, x, fine, n, lb, v, u, fs, h, live, room, i, j, wk, h1, h2, hk, K.and.l(t2, t1, g2), K.and.r(t2, t1, g2), K.and.r(t2 && t1, t4, g3), K.and.r(t2 && t1 && t4, Re.Frames.are_good(fs), good), dead.step(False{}, Ss.Fix.bs(x), lb, v, u, fs, e))), +e => (+t8 = {(%Equal.sym(Bool, Te.is_eq.quan(lb), False{}, e) : {Fl.Step.apply.if(_, True{}, Ss.Fix.bs(x), v, u, fs) == Fl.Step.next{Rk.Eval.state(u, Con{Frame.app(v), fs})} : Fl.Step}; {==}) : {Ss.Call.step(Ss.Fix.bs(x), Ss.Call.call{True{}, lb, v, u, fs}) == Fl.Step.next{Rk.Eval.state(u, Con{Frame.app(v), fs})} : Fl.Step}}; By.bool(t, t22 => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.call{t22, lb, v, u, fs}, Nt.Ins.run(n, Sr.Pick(False{}, Te.app.L(), Rt.Call.live(t22)), [Nt.Wd.lab{lb}, t3, t12, wk], t6, Ss.Fix.fs(x))), By.bool.of(Fl.Val.is_term(u), m => Rd.Round(x, Sn.Code.steps(x), 1n, n, t5, Nt.Ins.run(n, Rt.Call.live(True{}), [Nt.Wd.lab{lb}, t3, t12, wk], t6, Ss.Fix.fs(x))), +em => Tk.frame(x, fine, n, h, live, room, Fl.Rt.app(), Rt.L(3n), Sl.Ins.eval(Rt.L(2n), Rt.L(4n)), [Nt.Wd.lab{lb}, t3, t12, wk], wk, Srt_kit.exp.loc(h, 3n, [Nt.Wd.lab{lb}, t3, t12, wk], wk, {==}), fs, hk, v, Rt.L(1n), i, Srt_kit.exp.loc(h, 1n, [Nt.Wd.lab{lb}, t3, t12, wk], t3, {==}), h1, r => Rd.Round(x, Sn.Code.steps(x), 1n, n, t5, r), +w => +h3 => live3 => +after => hw => Rk.next(x, n, t5, t42, Ss.Eval.call(Fl.Val.is_data(u), u, Con{Frame.app(v), fs}), Nt.Ins.run(n, Sl.Ins.eval(Rt.L(2n), Rt.L(4n)), [Nt.Wd.lab{lb}, t3, t12, wk, w], Ss.Here.state(h3), Ss.Fix.fs(x)), t8, (%Rk.eval.step(Ss.Fix.bs(x), u, Con{Frame.app(v), fs}) : {Fl.State.step(Ss.Fix.bs(x), t42) == _ : Fl.Step}; Rk.state.step(Ss.Fix.bs(x), u, Con{Frame.app(v), fs}, em)), good2 => Wo.eval.call(Fl.Val.is_data(u), u, Con{Frame.app(v), fs}, good2), Mk.eval(x, fine, n, Con{Frame.app(v), fs}, u, Rt.L(2n), Rt.L(4n), [Nt.Wd.lab{lb}, t3, t12, wk, w], h3, (live3, Sh.room.after(3n, h, h3, after, 0n, room)), j, Srt_kit.exp.loc(h3, 2n, [Nt.Wd.lab{lb}, t3, t12, wk, w], t12, {==}), Sh.keep(3n, h, h3, after, Re.Tree.of(u), t12, h2), K.and.r(t2 && t1, t4, g3), K.and.i(Re.Val.is_good(Fl.Val.con{v, Fl.Val.nil{}}, Re.Place.held{}), Re.Frames.are_good(fs), K.and.i(Re.is_good.value(v), True{}, K.and.r(t2, t1, g2), {==}), K.and.r(t2 && t1 && t4, Re.Frames.are_good(fs), good)), em, w, Srt_kit.exp.loc(h3, 4n, [Nt.Wd.lab{lb}, t3, t12, wk, w], w, {==}), hw))), em => Inl{(1n, (%Equal.sym(Fl.Step, Ss.Call.step(Ss.Fix.bs(x), t5), Fl.Step.next{t42}, t8) : {Fl.State.run(1n, Ss.Fix.bs(x), _) == Fl.Step.wrong{} : Fl.Step}; %Equal.sym(Fl.Step, Fl.State.step(Ss.Fix.bs(x), t42), Fl.Step.wrong{}, Sn.step.unfine(Ss.Fix.bs(x), t42, em)) : {Fl.State.run(0n, Ss.Fix.bs(x), _) == Fl.Step.wrong{} : Fl.Step}; {==}))}), app(False{}, False{}, x, fine, n, lb, v, u, fs, h, live, room, i, j, wk, h1, h2, hk, K.and.l(t2, t1, g2), K.and.r(t2, t1, g2), K.and.r(t2 && t1, t4, g3), K.and.r(t2 && t1 && t4, Re.Frames.are_good(fs), good), (%Equal.sym(Bool, t7, False{}, e) : {Fl.Step.apply.if(_, False{}, Ss.Fix.bs(x), v, u, fs) == Fl.Step.app(Ss.Fix.bs(x), False{}, v, u, fs) : Fl.Step}; {==})))))))))))
