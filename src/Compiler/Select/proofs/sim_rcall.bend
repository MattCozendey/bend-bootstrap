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

# the words of the call of f with x are among those of Rt.call
def words(d0: Bool, +a: Gc.Tree, +b: Gc.Tree, +k: Gc.Tree, +w: Nt.Wd) -> Gc.Le(Gc.Tree.words(Gc.Tree.con{a, Gc.Tree.con{b, Re.Flag.trees(d0, k)}}), Nat.add(17n, Gc.Tree.words(Gc.Tree.con{Gc.Tree.leaf{w}, Gc.Tree.con{a, Re.Pair.trees(b, k)}}))):
  match d0:
    case False{}:
      Sh.le.up(17n, Gc.Tree.words(Gc.Tree.con{a, Re.Pair.trees(b, k)}))
    case True{}:
      Sh.le.up(17n, Gc.Tree.words(Gc.Tree.con{a, Re.Pair.trees(b, k)}))

# LAW: the call c goes over into the call of the value v with u, or both are stuck
def applied(v: Fl.Val, +x: Ss.Fix, +n: Nat, +c: Ss.Call, +d0: Bool, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +r: Nt.Res, +s: Nt.State, +step: {Ss.Call.step(Ss.Fix.bs(x), c) == Fl.Step.app(Ss.Fix.bs(x), d0, v, u, fs) : Fl.Step}, +one: {Rd.Call.rank(c) == 1n : Nat},
  +less: Gc.Le(Gc.Tree.words(Gc.Tree.con{Re.Tree.of(v), Gc.Tree.con{Re.Tree.of(u), Re.Flag.trees(d0, Re.Frames.tree(fs))}}), Nat.add(17n, Rd.Call.words(c))), a: Mk.Applied(v, x, n, d0, u, fs, r, s)) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, c, r):
  match v:
    case Fl.Val.lab{+k1}:
      Rk.halt(x, n, c, r, s, step, a)
    case Fl.Val.rfl{}:
      Rk.halt(x, n, c, r, s, step, a)
    case Fl.Val.opq{}:
      Rk.halt(x, n, c, r, s, step, a)
    case Fl.Val.tup{+q1, +a1, +b1}:
      Rk.halt(x, n, c, r, s, step, a)
    case Fl.Val.ctor{+k1, +vs1}:
      Rk.halt(x, n, c, r, s, step, a)
    case Fl.Val.nat{+n1}:
      Rk.halt(x, n, c, r, s, step, a)
    case Fl.Val.u32{+u1}:
      Rk.halt(x, n, c, r, s, step, a)
    case Fl.Val.word{+n1, +w1}:
      Rk.halt(x, n, c, r, s, step, a)
    case Fl.Val.odd{+k1}:
      Rk.halt(x, n, c, r, s, step, a)
    case Fl.Val.fun{+f1, +vs1}:
      Rk.pass(x, n, c, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, r, step, (%Equal.sym(Nat, Rd.Call.rank(c), 1n, one) : Gc.Lt(0n, _); {==}), _ => less, a)
    case Fl.Val.exp{+f1, +vs1}:
      Rk.halt(x, n, c, r, s, step, a)
    case Fl.Val.nil{}:
      Rk.halt(x, n, c, r, s, step, a)
    case Fl.Val.con{+a1, +b1}:
      Rk.halt(x, n, c, r, s, step, a)

# What Flow does
# --------------

def dead.step(+t: Bool, +bs: List<&2, Fl.Block>, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>, e: {Sd.Name.is_eq(lb, Cd.Name.quan(True{})) == True{} : Bool}) -> {Ss.Call.step(bs, Ss.Call.call{t, lb, v, u, fs}) == Fl.Step.app(bs, True{}, v, u, fs) : Fl.Step}:
  %Equal.sym(Bool, Sd.Name.is_eq(lb, Cd.Name.quan(True{})), True{}, e) : {Fl.Step.apply.if(_, t, bs, v, u, fs) == Fl.Step.app(bs, True{}, v, u, fs) : Fl.Step}
  {==}

def live.step(+bs: List<&2, Fl.Block>, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>, e: {Sd.Name.is_eq(lb, Cd.Name.quan(True{})) == False{} : Bool}) -> {Ss.Call.step(bs, Ss.Call.call{False{}, lb, v, u, fs}) == Fl.Step.app(bs, False{}, v, u, fs) : Fl.Step}:
  %Equal.sym(Bool, Sd.Name.is_eq(lb, Cd.Name.quan(True{})), False{}, e) : {Fl.Step.apply.if(_, False{}, bs, v, u, fs) == Fl.Step.app(bs, False{}, v, u, fs) : Fl.Step}
  {==}

def eval.step(+bs: List<&2, Fl.Block>, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>, e: {Sd.Name.is_eq(lb, Cd.Name.quan(True{})) == False{} : Bool}) -> {Ss.Call.step(bs, Ss.Call.call{True{}, lb, v, u, fs}) == Fl.Step.next{Rk.Eval.state(u, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs})} : Fl.Step}:
  %Equal.sym(Bool, Sd.Name.is_eq(lb, Cd.Name.quan(True{})), False{}, e) : {Fl.Step.apply.if(_, True{}, bs, v, u, fs) == Fl.Step.next{Rk.Eval.state(u, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs})} : Fl.Step}
  {==}

# The code
# --------

# the code calls v with u
def app(+t: Bool, +d0: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +j: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +h2: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, j)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +step: {Ss.Call.step(Ss.Fix.bs(x), Ss.Call.call{t, lb, v, u, fs}) == Fl.Step.app(Ss.Fix.bs(x), d0, v, u, fs) : Fl.Step}) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.call{t, lb, v, u, fs}, Nt.Ins.run(n, Sl.Ins.app(d0, Rt.L(1n), Rt.L(2n), Rt.L(3n)), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  applied(v, x, n, Ss.Call.call{t, lb, v, u, fs}, d0, u, fs, Nt.Ins.run(n, Sl.Ins.app(d0, Rt.L(1n), Rt.L(2n), Rt.L(3n)), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], Ss.Here.state(h), Ss.Fix.fs(x)), Ss.Here.state(h), step, {==}, words(d0, Re.Tree.of(v), Re.Tree.of(u), Re.Frames.tree(fs), Nt.Wd.lab{lb}),
    Mk.app(v, x, fine, n, d0, fs, Rt.L(1n), Rt.L(2n), Rt.L(3n), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], h, (live, Sh.room.less(h, 0n, 3n, room)), i, j, u, Se.exp.loc(h, 1n, [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], Sv.Val.word(v, i), {==}), h1, o1, Se.exp.loc(h, 2n, [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], Sv.Val.word(u, j), {==}), h2, o2, gf, wk, Se.exp.loc(h, 3n, [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], wk, {==}), hk, term))

# the frame w is made, and u is evaluated for it
def eval.on(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +j: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +h2: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, j)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +e: {Sd.Name.is_eq(lb, Cd.Name.quan(True{})) == False{} : Bool}, +tu: Ss.T(Fl.Val.is_term(u)), +w: Nt.Wd, +h3: Ss.Here, +live3: Ss.Here.live(x, h3), +after: Ss.Here.after(3n, h, h3), +hw: Ss.Here.holds(h3, Re.Frames.tree(Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs}), w)) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.call{True{}, lb, v, u, fs}, Nt.Ins.run(n, Sl.Ins.eval(Rt.L(2n), Rt.L(4n)), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk, w], Ss.Here.state(h3), Ss.Fix.fs(x))):
  Rk.next(x, n, Ss.Call.call{True{}, lb, v, u, fs}, Rk.Eval.state(u, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs}), Ss.Eval.call(Fl.Val.is_data(u), u, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs}), Nt.Ins.run(n, Sl.Ins.eval(Rt.L(2n), Rt.L(4n)), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk, w], Ss.Here.state(h3), Ss.Fix.fs(x)), eval.step(Ss.Fix.bs(x), lb, v, u, fs, e),
    Equal.trans(Fl.Step, Fl.State.step(Ss.Fix.bs(x), Rk.Eval.state(u, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs})), Fl.Step.eval(Ss.Fix.bs(x), u, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs}), Ss.Call.step(Ss.Fix.bs(x), Ss.Eval.call(Fl.Val.is_data(u), u, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs})), Rk.state.step(Ss.Fix.bs(x), u, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs}, tu), Rk.eval.step(Ss.Fix.bs(x), u, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs})), good => Wo.eval.call(Fl.Val.is_data(u), u, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs}, good),
    Mk.eval(x, fine, n, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs}, u, Rt.L(2n), Rt.L(4n), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk, w], h3, (live3, Sh.room.after(3n, h, h3, after, 0n, room)), j, Se.exp.loc(h3, 2n, [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk, w], Sv.Val.word(u, j), {==}), Sh.keep(3n, h, h3, after, Re.Tree.of(u), Sv.Val.word(u, j), h2), o2,
      K.and.i(Re.Val.is_good(Fl.Val.con{v, Fl.Val.nil{}}, Re.Place.held{}), Re.Frames.are_good(fs), K.and.i(Re.Val.is_good(v, Re.Place.value{}), True{}, o1, {==}), gf), tu, w, Se.exp.loc(h3, 4n, [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk, w], w, {==}), hw))

def eval(m: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +j: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +h2: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, j)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +e: {Sd.Name.is_eq(lb, Cd.Name.quan(True{})) == False{} : Bool}, +em: {Fl.Val.is_term(u) == m : Bool}) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.call{True{}, lb, v, u, fs}, Nt.Ins.run(n, Rt.Call.live(True{}), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  match m:
    case True{}:
      Tk.frame(x, fine, n, h, live, room, Fl.Rt.app(), Rt.L(3n), Sl.Ins.eval(Rt.L(2n), Rt.L(4n)), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], wk, Se.exp.loc(h, 3n, [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], wk, {==}), fs, hk, v, Rt.L(1n), i, Se.exp.loc(h, 1n, [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], Sv.Val.word(v, i), {==}), h1, r => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.call{True{}, lb, v, u, fs}, r),
        +w => +h3 => +live3 => +after => +hw => eval.on(x, fine, n, lb, v, u, fs, h, live, room, i, j, wk, h1, h2, hk, term, o1, o2, gf, e, em, w, h3, live3, after, hw))
    case False{}:
      Rk.wrong.next(x, n, Ss.Call.call{True{}, lb, v, u, fs}, Rk.Eval.state(u, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs}), Nt.Ins.run(n, Rt.Call.live(True{}), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], Ss.Here.state(h), Ss.Fix.fs(x)), eval.step(Ss.Fix.bs(x), lb, v, u, fs, e), Rk.state.wrong(Ss.Fix.bs(x), u, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs}, em))

def first(b: Bool, t: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +j: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +h2: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, j)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +e: {Sd.Name.is_eq(lb, Cd.Name.quan(True{})) == b : Bool}) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.call{t, lb, v, u, fs}, Nt.Ins.run(n, Sr.Pick(b, Sl.Ins.app(True{}, Rt.L(1n), Rt.L(2n), Rt.L(3n)), Rt.Call.live(t)), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  match b t:
    case True{} True{}:
      app(True{}, True{}, x, fine, n, lb, v, u, fs, h, live, room, i, j, wk, h1, h2, hk, term, o1, o2, gf, dead.step(True{}, Ss.Fix.bs(x), lb, v, u, fs, e))
    case True{} False{}:
      app(False{}, True{}, x, fine, n, lb, v, u, fs, h, live, room, i, j, wk, h1, h2, hk, term, o1, o2, gf, dead.step(False{}, Ss.Fix.bs(x), lb, v, u, fs, e))
    case False{} True{}:
      eval(Fl.Val.is_term(u), x, fine, n, lb, v, u, fs, h, live, room, i, j, wk, h1, h2, hk, term, o1, o2, gf, e, {==})
    case False{} False{}:
      app(False{}, False{}, x, fine, n, lb, v, u, fs, h, live, room, i, j, wk, h1, h2, hk, term, o1, o2, gf, live.step(Ss.Fix.bs(x), lb, v, u, fs, e))

def code(+t: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +j: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +h2: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, j)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs))) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.call{t, lb, v, u, fs}, Nt.Ins.run(n, Rt.If1(Nt.Test.lab{Cd.Name.quan(True{})}, Rt.L(0n), Sl.Ins.app(True{}, Rt.L(1n), Rt.L(2n), Rt.L(3n)), Rt.Call.live(t)), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  Rk.same(x, n, Ss.Call.call{t, lb, v, u, fs}, Nt.Ins.run(n, Rt.If1(Nt.Test.lab{Cd.Name.quan(True{})}, Rt.L(0n), Sl.Ins.app(True{}, Rt.L(1n), Rt.L(2n), Rt.L(3n)), Rt.Call.live(t)), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sr.Pick(Sd.Name.is_eq(lb, Cd.Name.quan(True{})), Sl.Ins.app(True{}, Rt.L(1n), Rt.L(2n), Rt.L(3n)), Rt.Call.live(t)), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], Ss.Here.state(h), Ss.Fix.fs(x)),
    St.run.one(n, Sd.Name.is_eq(lb, Cd.Name.quan(True{})), Nt.Test.lab{Cd.Name.quan(True{})}, Rt.L(0n), Sl.Ins.app(True{}, Rt.L(1n), Rt.L(2n), Rt.L(3n)), Rt.Call.live(t), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], h, Ss.Fix.fs(x), Nt.Wd.lab{lb}, Se.exp.loc(h, 0n, [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], Nt.Wd.lab{lb}, {==}), {==}), first(Sd.Name.is_eq(lb, Cd.Name.quan(True{})), t, x, fine, n, lb, v, u, fs, h, live, room, i, j, wk, h1, h2, hk, term, o1, o2, gf, {==}))

# LAW: the code of Rt.call on the words of the call
def body(+t: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +good: Ss.T(Ss.Call.is_good(Ss.Call.call{t, lb, v, u, fs})), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +ws: List<&2, Nt.Wd>, +all: Ss.Here.all(h, Ss.Call.trees(Ss.Call.call{t, lb, v, u, fs}), ws)) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.call{t, lb, v, u, fs}, Nt.Ins.run(n, Rt.If1(Nt.Test.lab{Cd.Name.quan(True{})}, Rt.L(0n), Sl.Ins.app(True{}, Rt.L(1n), Rt.L(2n), Rt.L(3n)), Rt.Call.live(t)), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  +g3 = K.and.l(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}) && Re.Val.is_good(u, Re.Place.value{}), Re.Frames.are_good(fs), good)
  +g2 = K.and.l(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Re.Val.is_good(u, Re.Place.value{}), g3)
  Tk.four(h, Gc.Tree.leaf{Nt.Wd.lab{lb}}, Re.Tree.of(v), Re.Tree.of(u), Re.Frames.tree(fs), ws, l => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.call{t, lb, v, u, fs}, Nt.Ins.run(n, Rt.If1(Nt.Test.lab{Cd.Name.quan(True{})}, Rt.L(0n), Sl.Ins.app(True{}, Rt.L(1n), Rt.L(2n), Rt.L(3n)), Rt.Call.live(t)), l, Ss.Here.state(h), Ss.Fix.fs(x))), all, +w0 => +w1 => +w2 => +wk => a0 => +a1 => +a2 => +hk =>
    Tk.leaf(h, Nt.Wd.lab{lb}, w => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.call{t, lb, v, u, fs}, Nt.Ins.run(n, Rt.If1(Nt.Test.lab{Cd.Name.quan(True{})}, Rt.L(0n), Sl.Ins.app(True{}, Rt.L(1n), Rt.L(2n), Rt.L(3n)), Rt.Call.live(t)), [w, w1, w2, wk], Ss.Here.state(h), Ss.Fix.fs(x))), w0, a0,
      Tk.word(h, v, w => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.call{t, lb, v, u, fs}, Nt.Ins.run(n, Rt.If1(Nt.Test.lab{Cd.Name.quan(True{})}, Rt.L(0n), Sl.Ins.app(True{}, Rt.L(1n), Rt.L(2n), Rt.L(3n)), Rt.Call.live(t)), [Nt.Wd.lab{lb}, w, w2, wk], Ss.Here.state(h), Ss.Fix.fs(x))), w1, a1, +i => +h1 =>
        Tk.word(h, u, w => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.call{t, lb, v, u, fs}, Nt.Ins.run(n, Rt.If1(Nt.Test.lab{Cd.Name.quan(True{})}, Rt.L(0n), Sl.Ins.app(True{}, Rt.L(1n), Rt.L(2n), Rt.L(3n)), Rt.Call.live(t)), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), w, wk], Ss.Here.state(h), Ss.Fix.fs(x))), w2, a2, +j => +h2 =>
          code(t, x, fine, n, lb, v, u, fs, h, live, room, i, j, wk, h1, h2, hk, K.and.l(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), g2), K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), g2), K.and.r(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Re.Val.is_good(u, Re.Place.value{}), g3), K.and.r(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}) && Re.Val.is_good(u, Re.Place.value{}), Re.Frames.are_good(fs), good))))))
