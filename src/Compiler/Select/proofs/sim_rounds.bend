# selection: every call runs until the next one, as Flow does
# ============================================================
#
# Law round (sim_round.bend), from law block and the codes of Rt.eval, Rt.apply and Rt.call.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/arr_hold.bend as Ah
import ../../Runtime/proofs/arr_kept.bend as Ak
import ./rel_pure.bend as Rp
import ./find.bend as F
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_end.bend as Sn
import ./sim_begin.bend as B
import ./sim_block.bend as Bl
import ./sim_round.bend as Rd
import ./sim_rstart.bend as Rs
import ./sim_take.bend as Tk
import ./sim_rcall.bend as Rc
import ./sim_rapply2.bend as Ra
import ./sim_rsplit.bend as Re2

# The start
# ---------

# the words are as many as the trees
def len.two(+h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +ws: List<&2, Nt.Wd>, +all: Ss.Here.all(h, Re.Pair.trees(z1, z2), ws)) -> {List.length(&2, Nt.Wd, ws) == 2n : Nat}:
  Tk.two(h, z1, z2, ws, l => {List.length(&2, Nt.Wd, l) == 2n : Nat}, all, +w1 => +w2 => _ => _ => {==})

def len.three(+h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +z3: Gc.Tree, +ws: List<&2, Nt.Wd>, +all: Ss.Here.all(h, Gc.Tree.con{z1, Re.Pair.trees(z2, z3)}, ws)) -> {List.length(&2, Nt.Wd, ws) == 3n : Nat}:
  Tk.three(h, z1, z2, z3, ws, l => {List.length(&2, Nt.Wd, l) == 3n : Nat}, all, +w1 => +w2 => +w3 => _ => _ => _ => {==})

def len.four(+h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +z3: Gc.Tree, +z4: Gc.Tree, +ws: List<&2, Nt.Wd>, +all: Ss.Here.all(h, Gc.Tree.con{z1, Gc.Tree.con{z2, Re.Pair.trees(z3, z4)}}, ws)) -> {List.length(&2, Nt.Wd, ws) == 4n : Nat}:
  Tk.four(h, z1, z2, z3, z4, ws, l => {List.length(&2, Nt.Wd, l) == 4n : Nat}, all, +w1 => +w2 => +w3 => +w4 => _ => _ => _ => _ => {==})

# a function of the runtime that is called by its name or by a word
def starts(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ss.Here.tight(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}), +n: Nat, +o: Ss.Go, +ws: List<&2, Nt.Wd>, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +m0: Nat, +n0: Nat, +few: Gc.Le(n0, Gc.Roots.most()), +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins, +found: {Nt.Fun.find(Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), f) == Some{Sl.Fun.of(m0, f, n0, c0)} : Maybe<&2, Nt.Fun>}, +len: {List.length(&2, Nt.Wd, ws) == n0 : Nat},
  +xs: Gc.Tree, +pure: Ak.Pure(xs), +holds: Ah.Holds.all(xs, m, new, old, ws), +asks: Gc.Lim.asks(q, xs, m0), +t: Ss.Call, body: @+p: Nat -> @+h2: Ss.Here -> @+ws2: List<&2, Nt.Wd> -> Ss.Here.live(Ss.Fix{y, q, max, st, ps}, h2) -> Ss.Here.room(h2, m0) -> Ss.Here.all(h2, xs, ws2) -> {List.length(&2, Nt.Wd, ws2) == n0 : Nat} ->
    Rd.Round(Ss.Fix{y, q, max, st, ps}, Sn.Code.steps(Ss.Fix{y, q, max, st, ps}), 1n, p, t, Nt.Ins.run(p, c0, ws2, Ss.Here.state(h2), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})))) -> Rd.Round(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(Ss.Fix.max(Ss.Fix{y, q, max, st, ps}))), 3n, n, t, Ss.Go.run(n, o, ws, Ss.Here.state(Ss.Here{m, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))):
  %Equal.sym(Nt.Res, Ss.Go.run(n, o, ws, Ss.Here.state(Ss.Here{m, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), Gc.Fn.run(n, f, ws, Ss.Here.state(Ss.Here{m, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), B.go.run(m0, o, n, f, names, n0, c0, ws, Ss.Here.state(Ss.Here{m, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), found, len)) : Rd.Round(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(Ss.Fix.max(Ss.Fix{y, q, max, st, ps}))), 3n, n, t, _)
  %Equal.sym(Nt.State, Ss.Here.state(Ss.Here{m, r, g, new, old}), Hp.State.of(m, r, g), Rs.state.eq(m, r, g, new, old)) : Rd.Round(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(Ss.Fix.max(Ss.Fix{y, q, max, st, ps}))), 3n, n, t, Gc.Fn.run(n, f, ws, _, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})))
  Rs.begin(m0, n, y, q, max, st, ps, Bl.fine.layout(y, q, max, st, ps, fine), m, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, Sh.tight.live(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, live)), Sh.live.flats(y, q, max, st, ps, m, r, g, new, old, Sh.tight.live(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, live)), f, n0, few, small, c0, found, ws, len, xs, pure, holds, asks, t, Sh.tight.room(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, live), body)

# The functions of the runtime
# ----------------------------

def eval(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ss.Here.tight(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}), +n: Nat, +o: Ss.Go, +ws: List<&2, Nt.Wd>, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +good: Ss.T(Ss.Call.is_good(Ss.Call.eval{v, fs})), +holds: Ss.Here.all(Ss.Here{m, r, g, new, old}, Ss.Call.trees(Ss.Call.eval{v, fs}), ws), +asks: Ss.Call.asks(Ss.Fix{y, q, max, st, ps}, Ss.Call.eval{v, fs}), +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(Ss.Call.eval{v, fs})} : Maybe<&2, Nt.Fn>}) -> Rd.Round(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(Ss.Fix.max(Ss.Fix{y, q, max, st, ps}))), 3n, n, Ss.Call.eval{v, fs}, Ss.Go.run(n, o, ws, Ss.Here.state(Ss.Here{m, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))):
  starts(y, q, max, st, ps, fine, m, r, g, new, old, live, n, o, ws, Nt.Fn.rt{Sl.Rt.eval()}, names, Nat.add(3n, Fl.Split.room()), 2n, {==}, {==}, Rt.If1(Nt.Test.data{}, Rt.L(0n), Sl.Ins.give(Rt.L(0n), Rt.L(1n)), Rt.If1(Nt.Test.exp{}, Rt.L(0n), Nt.Ins.goto{Sl.Exp.code(Rt.L(0n)), [Rt.L(0n), Rt.L(1n)]}, Rt.If1(Nt.Test.is_ctor{}, Rt.L(0n), Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Rt.Go(Sl.Rt.eval(), [Rt.L(2n), Rt.L(1n)])}, Rt.If1(Nt.Test.pair{Bk.Quan.Q0{}}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_b(Bk.Quan.Q0{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 0n}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 1n}, Rt.L(2n)])), Rt.If1(Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_a(Bk.Quan.Q1{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 1n}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(2n)])), Rt.If1(Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_a(Bk.Quan.Q2{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 1n}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(2n)])), Sl.Ins.give(Rt.L(0n), Rt.L(1n)))))))), {==}, len.two(Ss.Here{m, r, g, new, old}, Re.Tree.of(v), Re.Frames.tree(fs), ws, holds), Ss.Call.trees(Ss.Call.eval{v, fs}), Rp.call(Ss.Call.eval{v, fs}), holds, asks, Ss.Call.eval{v, fs}, +p => +h2 => +ws2 => live2 => space2 => all2 => _ => Re2.body(Ss.Fix{y, q, max, st, ps}, fine, p, v, fs, good, h2, live2, space2, ws2, all2))

def apply(t: Bool, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ss.Here.tight(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}), +n: Nat, +o: Ss.Go, +ws: List<&2, Nt.Wd>, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +good: Ss.T(Ss.Call.is_good(Ss.Call.apply{t, v, u, fs})), +holds: Ss.Here.all(Ss.Here{m, r, g, new, old}, Ss.Call.trees(Ss.Call.apply{t, v, u, fs}), ws), +asks: Ss.Call.asks(Ss.Fix{y, q, max, st, ps}, Ss.Call.apply{t, v, u, fs}), +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(Ss.Call.apply{t, v, u, fs})} : Maybe<&2, Nt.Fn>}) -> Rd.Round(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(Ss.Fix.max(Ss.Fix{y, q, max, st, ps}))), 3n, n, Ss.Call.apply{t, v, u, fs}, Ss.Go.run(n, o, ws, Ss.Here.state(Ss.Here{m, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))):
  match t:
    case True{}:
      starts(y, q, max, st, ps, fine, m, r, g, new, old, live, n, o, ws, Nt.Fn.rt{Sl.Rt.apply(True{})}, names, 3n, 3n, {==}, {==}, Rt.If1(Nt.Test.nil{}, Rt.L(1n), Sl.Ins.give(Rt.L(0n), Rt.L(2n)), Nt.Ins.let{Rt.Head(Rt.L(1n)), Nt.Ins.let{Rt.Tail(Rt.L(1n)), Nt.Ins.let{Rt.Head(Rt.L(4n)), Nt.Ins.let{Rt.Tail(Rt.L(4n)), Rt.If1(Nt.Test.nil{}, Rt.L(6n), Rt.Go(Rt.Rt.call(True{}), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(2n)]), Rt.Frame(Fl.Rt.apply(True{}), Rt.L(2n), Rt.L(6n), Rt.Go(Rt.Rt.call(True{}), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(7n)])))}}}}), {==}, len.three(Ss.Here{m, r, g, new, old}, Re.Tree.of(v), Re.Tree.of(u), Re.Frames.tree(fs), ws, holds), Ss.Call.trees(Ss.Call.apply{True{}, v, u, fs}), Rp.call(Ss.Call.apply{True{}, v, u, fs}), holds, asks, Ss.Call.apply{True{}, v, u, fs}, +p => +h2 => +ws2 => live2 => space2 => all2 => _ => Ra.body(True{}, Ss.Fix{y, q, max, st, ps}, fine, p, v, u, fs, good, h2, live2, space2, ws2, all2))
    case False{}:
      starts(y, q, max, st, ps, fine, m, r, g, new, old, live, n, o, ws, Nt.Fn.rt{Sl.Rt.apply(False{})}, names, 3n, 3n, {==}, {==}, Rt.If1(Nt.Test.nil{}, Rt.L(1n), Sl.Ins.give(Rt.L(0n), Rt.L(2n)), Nt.Ins.let{Rt.Head(Rt.L(1n)), Nt.Ins.let{Rt.Tail(Rt.L(1n)), Nt.Ins.let{Rt.Head(Rt.L(4n)), Nt.Ins.let{Rt.Tail(Rt.L(4n)), Rt.If1(Nt.Test.nil{}, Rt.L(6n), Rt.Go(Rt.Rt.call(False{}), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(2n)]), Rt.Frame(Fl.Rt.apply(False{}), Rt.L(2n), Rt.L(6n), Rt.Go(Rt.Rt.call(False{}), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(7n)])))}}}}), {==}, len.three(Ss.Here{m, r, g, new, old}, Re.Tree.of(v), Re.Tree.of(u), Re.Frames.tree(fs), ws, holds), Ss.Call.trees(Ss.Call.apply{False{}, v, u, fs}), Rp.call(Ss.Call.apply{False{}, v, u, fs}), holds, asks, Ss.Call.apply{False{}, v, u, fs}, +p => +h2 => +ws2 => live2 => space2 => all2 => _ => Ra.body(False{}, Ss.Fix{y, q, max, st, ps}, fine, p, v, u, fs, good, h2, live2, space2, ws2, all2))

def call(t: Bool, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ss.Here.tight(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}), +n: Nat, +o: Ss.Go, +ws: List<&2, Nt.Wd>, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +good: Ss.T(Ss.Call.is_good(Ss.Call.call{t, lb, v, u, fs})), +holds: Ss.Here.all(Ss.Here{m, r, g, new, old}, Ss.Call.trees(Ss.Call.call{t, lb, v, u, fs}), ws), +asks: Ss.Call.asks(Ss.Fix{y, q, max, st, ps}, Ss.Call.call{t, lb, v, u, fs}), +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(Ss.Call.call{t, lb, v, u, fs})} : Maybe<&2, Nt.Fn>}) -> Rd.Round(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(Ss.Fix.max(Ss.Fix{y, q, max, st, ps}))), 3n, n, Ss.Call.call{t, lb, v, u, fs}, Ss.Go.run(n, o, ws, Ss.Here.state(Ss.Here{m, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))):
  match t:
    case True{}:
      starts(y, q, max, st, ps, fine, m, r, g, new, old, live, n, o, ws, Nt.Fn.rt{Rt.Rt.call(True{})}, names, 3n, 4n, {==}, {==}, Rt.If1(Nt.Test.lab{Cd.Name.quan(True{})}, Rt.L(0n), Sl.Ins.app(True{}, Rt.L(1n), Rt.L(2n), Rt.L(3n)), Rt.Call.live(True{})), {==}, len.four(Ss.Here{m, r, g, new, old}, Gc.Tree.leaf{Nt.Wd.lab{lb}}, Re.Tree.of(v), Re.Tree.of(u), Re.Frames.tree(fs), ws, holds), Ss.Call.trees(Ss.Call.call{True{}, lb, v, u, fs}), Rp.call(Ss.Call.call{True{}, lb, v, u, fs}), holds, asks, Ss.Call.call{True{}, lb, v, u, fs}, +p => +h2 => +ws2 => live2 => space2 => all2 => _ => Rc.body(True{}, Ss.Fix{y, q, max, st, ps}, fine, p, lb, v, u, fs, good, h2, live2, space2, ws2, all2))
    case False{}:
      starts(y, q, max, st, ps, fine, m, r, g, new, old, live, n, o, ws, Nt.Fn.rt{Rt.Rt.call(False{})}, names, 3n, 4n, {==}, {==}, Rt.If1(Nt.Test.lab{Cd.Name.quan(True{})}, Rt.L(0n), Sl.Ins.app(True{}, Rt.L(1n), Rt.L(2n), Rt.L(3n)), Rt.Call.live(False{})), {==}, len.four(Ss.Here{m, r, g, new, old}, Gc.Tree.leaf{Nt.Wd.lab{lb}}, Re.Tree.of(v), Re.Tree.of(u), Re.Frames.tree(fs), ws, holds), Ss.Call.trees(Ss.Call.call{False{}, lb, v, u, fs}), Rp.call(Ss.Call.call{False{}, lb, v, u, fs}), holds, asks, Ss.Call.call{False{}, lb, v, u, fs}, +p => +h2 => +ws2 => live2 => space2 => all2 => _ => Rc.body(False{}, Ss.Fix{y, q, max, st, ps}, fine, p, lb, v, u, fs, good, h2, live2, space2, ws2, all2))

# The law
# -------

def round.of(c: Ss.Call, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ss.Here.tight(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}), +n: Nat, +o: Ss.Go, +ws: List<&2, Nt.Wd>, +goes: Ss.T(Rd.Call.goes(c)), +good: Ss.T(Ss.Call.is_good(c)), +holds: Ss.Here.all(Ss.Here{m, r, g, new, old}, Ss.Call.trees(c), ws), +asks: Ss.Call.asks(Ss.Fix{y, q, max, st, ps}, c), +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o, c))) -> Rd.Round(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(Ss.Fix.max(Ss.Fix{y, q, max, st, ps}))), 3n, n, c, Ss.Go.run(n, o, ws, Ss.Here.state(Ss.Here{m, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))):
  match c:
    case Ss.Call.done{+v}:
      K.ff(Rd.Round(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(Ss.Fix.max(Ss.Fix{y, q, max, st, ps}))), 3n, n, Ss.Call.done{v}, Ss.Go.run(n, o, ws, Ss.Here.state(Ss.Here{m, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))), goes)
    case Ss.Call.block{+f, +w, +vs, +fs}:
      Rs.ends.round(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(Ss.Fix.max(Ss.Fix{y, q, max, st, ps}))), 3n, n, Ss.Call.block{f, w, vs, fs}, Ss.Go.run(n, o, ws, Ss.Here.state(Ss.Here{m, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), Ss.block(Ss.Fix{y, q, max, st, ps}, fine, f, w, vs, fs, good, Ss.Here{m, r, g, new, old}, live, ws, holds, asks, o, names, suits, n))
    case Ss.Call.eval{+v, +fs}:
      eval(y, q, max, st, ps, fine, m, r, g, new, old, live, n, o, ws, v, fs, good, holds, asks, names)
    case Ss.Call.apply{+t, +v, +u, +fs}:
      apply(t, y, q, max, st, ps, fine, m, r, g, new, old, live, n, o, ws, v, u, fs, good, holds, asks, names)
    case Ss.Call.call{+t, +lb, +v, +u, +fs}:
      call(t, y, q, max, st, ps, fine, m, r, g, new, old, live, n, o, ws, lb, v, u, fs, good, holds, asks, names)

def round.all(x: Ss.Fix, h: Ss.Here, +fine: Ss.Fix.fine(x), +c: Ss.Call, +goes: Ss.T(Rd.Call.goes(c)), +good: Ss.T(Ss.Call.is_good(c)), +live: Ss.Here.tight(x, h), +ws: List<&2, Nt.Wd>, +holds: Ss.Here.all(h, Ss.Call.trees(c), ws), +asks: Ss.Call.asks(x, c), +o: Ss.Go, +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o, c)), +n: Nat) ->
  Rd.Round(x, Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), 3n, n, c, Ss.Go.run(n, o, ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match x h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old}:
      round.of(c, y, q, max, st, ps, fine, m, r, g, new, old, live, n, o, ws, goes, good, holds, asks, names, suits)

def Rd.round(x, fine, c, goes, good, h, live, ws, holds, asks, o, names, suits, n):
  round.all(x, h, fine, c, goes, good, live, ws, holds, asks, o, names, suits, n)
