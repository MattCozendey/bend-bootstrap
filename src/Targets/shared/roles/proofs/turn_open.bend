# The law on the start of a turn of a main (main_end_spec.bend)
# =============================================================
#
# Rt.turn of a main sets the mark, and then it does what Rt.turn of an ordinary program does (run_open.bend of Compiler/Select/proofs).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/valid_code.bend as Vc
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../Compiler/Select/proofs/sim_env.bend as Se
import ../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../Compiler/Select/proofs/sim_test.bend as St
import ../../../../Compiler/Select/proofs/sim_call.bend as Sc
import ../../../../Compiler/Select/proofs/sim_atoms.bend as Sj
import ../../../../Compiler/Select/proofs/sim_op.bend as So
import ../../../../Compiler/Select/proofs/sim_tail.bend as Tl
import ../../target.bend as T
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../Compiler/Select/proofs/sim_take.bend as Tk
import ../../../../Compiler/Select/proofs/run_open.bend as Ro9
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../../../../Compiler/Select/proofs/done_ends.bend as De
import ../../../Pair/role.bend as Ro
import ../pays.bend as Py
import ../main.bend as Ma
import ./closed.bend as Cl
import ./state.bend as Sa
import ./mark.bend as Mk
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ./main_end_spec.bend as Es
import ./end_loop.bend as El
import ./end_keeps.bend as Ek
import ./turn_mark.bend as Tm

# The call at the end
# -------------------
#
# The same as in sim_makes.bend, in the list gs and with the heap h.

def Makes(+gs: List<&2, Nt.Fun>, +h: Ss.Here, +x: Ss.Fix, +p: Nat, +c: Ss.Call, +r: Nt.Res) -> Data:
  Hp.Ex(Ss.Go, o => Hp.Ex(List<&2, Nt.Wd>, ws => Gc.And({r == Ss.Go.run(p, o, ws, Ss.Here.state(h), gs) : Nt.Res}, Sa.Call.at(x, c, o, ws, h))))
def same(+gs: List<&2, Nt.Fun>, +h: Ss.Here, -x: Ss.Fix, -p: Nat, -c: Ss.Call, -r: Nt.Res, -q: Nt.Res, g: {r == q : Nt.Res}, z: Makes(gs, h, x, p, c, q)) -> Makes(gs, h, x, p, c, r):
  %Equal.sym(Nt.Res, r, q, g) : Makes(gs, h, x, p, c, _)
  z

def goto(+gs: List<&2, Nt.Fun>, +p: Nat, +x: Ss.Fix, +c: Ss.Call, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, +i: Nt.Exp, +w: Nt.Wd, exp: {Nt.State.exp(Ss.Here.state(h), i, ls) == Some{w} : Maybe<&2, Nt.Wd>}, fn: {Nt.Wd.fn(w) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, live: Ss.Here.tight(x, h), all: Ss.Here.all(h, Ss.Call.trees(c), ws), good: Ss.T(Ss.Call.is_good(c))) -> Makes(gs, h, x, p, c, Nt.Ins.run(1n+p, Nt.Ins.goto{i, es}, ls, Ss.Here.state(h), gs)):
  (Ss.Go.goto{w}, (ws, (Sr.run.goto(p, i, es, ls, Ss.Here.state(h), gs, ws, w, exps, exp), ((fn, {==}), (live, (all, good))))))

def jump(+gs: List<&2, Nt.Fun>, +p: Nat, +x: Ss.Fix, +c: Ss.Call, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, suits: Ss.T(Ss.Go.suits(Ss.Go.jump{Ss.Call.fn(c)}, c)), live: Ss.Here.tight(x, h), all: Ss.Here.all(h, Ss.Call.trees(c), ws), good: Ss.T(Ss.Call.is_good(c))) -> Makes(gs, h, x, p, c, Nt.Ins.run(1n+p, Nt.Ins.jump{Ss.Call.fn(c), es}, ls, Ss.Here.state(h), gs)):
  (Ss.Go.jump{Ss.Call.fn(c)}, (ws, (Sr.run.jump(p, Ss.Call.fn(c), es, ls, Ss.Here.state(h), gs, ws, exps), (({==}, suits), (live, (all, good))))))

def app.goto(+gs: List<&2, Nt.Fun>, +x: Ss.Fix, +p: Nat, +f1: Nt.Fn, +vs1: Fl.Val, +d0: Bool, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Sv.Val.word(Fl.Val.fun{f1, vs1}, i)), +o1: Ss.T(Re.Val.is_good(Fl.Val.fun{f1, vs1}, Re.Place.value{})), +g2: {Nt.State.exp(Ss.Here.state(h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +i0: Nt.Exp, +w0: Nt.Wd, e0: {Nt.State.exp(Ss.Here.state(h), i0, ls) == Some{w0} : Maybe<&2, Nt.Wd>}, fn: {Nt.Wd.fn(w0) == Some{f1} : Maybe<&2, Nt.Fn>}) ->
  Makes(gs, h, x, p, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Nt.Ins.run(1n+p, Nt.Ins.goto{i0, Sl.Call.words(d0, ea, eb, k)}, ls, Ss.Here.state(h), gs)):
  goto(gs, p, x, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Sl.Call.words(d0, ea, eb, k), ls, h, Tl.Call.ws(d0, Sv.Val.word(Fl.Val.fun{f1, vs1}, i), Sv.Val.word(u, j), wk), Tl.call.exps(d0, h, ls, ea, eb, k, Sv.Val.word(Fl.Val.fun{f1, vs1}, i), Sv.Val.word(u, j), wk, g1, g2, gk), i0, w0, e0, fn, live,
    Tl.call.all(d0, h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Re.Tree.of(u), Re.Frames.tree(fs), Sv.Val.word(Fl.Val.fun{f1, vs1}, i), Sv.Val.word(u, j), wk, h1, h2, hk),
    K.and.i(Re.Val.is_good(u, Re.Place.value{}) && Re.Val.is_good(vs1, Re.Place.held{}), Re.Frames.are_good(fs), K.and.i(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(vs1, Re.Place.held{}), o2, o1), gf))

def app.imm.of(+gs: List<&2, Nt.Fun>, +x: Ss.Fix, +p: Nat, +f1: Nt.Fn, +vs1: Fl.Val, +d0: Bool, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Sv.Val.word(Fl.Val.fun{f1, vs1}, i)), +o1: Ss.T(Re.Val.is_good(Fl.Val.fun{f1, vs1}, Re.Place.value{})), +g2: {Nt.State.exp(Ss.Here.state(h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +g0: Nt.Fn, we: {Nt.Wd.fun{g0} == Sv.Val.word(Fl.Val.fun{f1, vs1}, i) : Nt.Wd}) -> Makes(gs, h, x, p, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Nt.Ins.run(1n+p, Nt.Ins.goto{Nt.Exp.imm{Nt.Wd.fun{g0}}, Sl.Call.words(d0, ea, eb, k)}, ls, Ss.Here.state(h), gs)):
  app.goto(gs, x, p, f1, vs1, d0, fs, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, Nt.Exp.imm{Nt.Wd.fun{g0}}, Nt.Wd.fun{g0}, Se.exp.imm(h, Nt.Wd.fun{g0}, ls), Tl.fun.named(Fl.Val.length(vs1), f1, Re.Val.tree(vs1, True{}), i, g0, we))

def app.imm(+gs: List<&2, Nt.Fun>, +x: Ss.Fix, +p: Nat, +f1: Nt.Fn, +vs1: Fl.Val, +d0: Bool, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Sv.Val.word(Fl.Val.fun{f1, vs1}, i)), +o1: Ss.T(Re.Val.is_good(Fl.Val.fun{f1, vs1}, Re.Place.value{})), +g2: {Nt.State.exp(Ss.Here.state(h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +g0: Nt.Fn, +eq: {ea == Nt.Exp.imm{Nt.Wd.fun{g0}} : Nt.Exp}) -> Makes(gs, h, x, p, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Nt.Ins.run(1n+p, Sl.Ins.app(d0, ea, eb, k), ls, Ss.Here.state(h), gs)):
  %Equal.sym(Nt.Exp, ea, Nt.Exp.imm{Nt.Wd.fun{g0}}, eq) : Makes(gs, h, x, p, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Nt.Ins.run(1n+p, Sl.Ins.app(d0, _, eb, k), ls, Ss.Here.state(h), gs))
  app.imm.of(gs, x, p, f1, vs1, d0, fs, Nt.Exp.imm{Nt.Wd.fun{g0}}, eb, k, ls, h, live, i, j, u, (%eq : {Nt.State.exp(Ss.Here.state(h), _, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}; g1), h1, o1, g2, h2, o2, gf, wk, gk, hk, g0, Tl.imm.word(h, ls, Nt.Wd.fun{g0}, Sv.Val.word(Fl.Val.fun{f1, vs1}, i), (%eq : {Nt.State.exp(Ss.Here.state(h), _, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}; g1)))

def app.fun(+gs: List<&2, Nt.Fun>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +p: Nat, +f1: Nt.Fn, +vs1: Fl.Val, +d0: Bool, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Sv.Val.word(Fl.Val.fun{f1, vs1}, i)), +o1: Ss.T(Re.Val.is_good(Fl.Val.fun{f1, vs1}, Re.Place.value{})), +g2: {Nt.State.exp(Ss.Here.state(h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), view: Vc.App.view(ea, d0, eb, k)) -> Makes(gs, h, x, p, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Nt.Ins.run(1n+p, Sl.Ins.app(d0, ea, eb, k), ls, Ss.Here.state(h), gs)):
  match view:
    case Inl{Tuple{+g0, eq}}:
      app.imm(gs, x, p, f1, vs1, d0, fs, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, g0, eq)
    case Inr{eq}:
      %Equal.sym(Nt.Ins, Sl.Ins.app(d0, ea, eb, k), Vc.App.any(d0, ea, eb, k), eq) : Makes(gs, h, x, p, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Nt.Ins.run(1n+p, _, ls, Ss.Here.state(h), gs))
      same(gs, h, x, p, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Nt.Ins.run(1n+p, Vc.App.any(d0, ea, eb, k), ls, Ss.Here.state(h), gs), Nt.Ins.run(1n+p, Nt.Ins.goto{Sl.Exp.code(ea), Sl.Call.words(d0, ea, eb, k)}, ls, Ss.Here.state(h), gs), St.run.one(1n+p, True{}, Nt.Test.fun{}, ea, Nt.Ins.goto{Sl.Exp.code(ea), Sl.Call.words(d0, ea, eb, k)}, Sl.Ins.stuck(), ls, h, gs, Sv.Val.word(Fl.Val.fun{f1, vs1}, i), g1, Sv.test.fun(Fl.Val.fun{f1, vs1}, i, Nt.Wd.none{}, {==})),
        app.goto(gs, x, p, f1, vs1, d0, fs, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, Sl.Exp.code(ea), Tl.Held.head(Fl.Val.length(vs1), Nt.Wd.fun{f1}, f1), Tl.fun.code(Fl.Val.length(vs1), f1, Re.Val.tree(vs1, True{}), x, fine, h, live, ea, ls, i, g1, h1), Tl.fun.fn(Fl.Val.length(vs1), f1)))

def app.not(+gs: List<&2, Nt.Fun>, +x: Ss.Fix, +p: Nat, +v: Fl.Val, +d0: Bool, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +i: Sv.Ad, +g1: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +term: Ss.T(Fl.Val.is_term(v)), +no: {Sv.Is.fun(v) == False{} : Bool}, view: Vc.App.view(ea, d0, eb, k)) -> {Nt.Ins.run(1n+p, Sl.Ins.app(d0, ea, eb, k), ls, Ss.Here.state(h), gs) == Nt.Res.ret{Nt.Status.none(), Ss.Here.state(h)} : Nt.Res}:
  match view:
    case Inl{Tuple{+g0, +eq}}:
      K.ff({Nt.Ins.run(1n+p, Sl.Ins.app(d0, ea, eb, k), ls, Ss.Here.state(h), gs) == Nt.Res.ret{Nt.Status.none(), Ss.Here.state(h)} : Nt.Res}, (%no : {_ == True{} : Bool}; K.some.inj(Bool, Sv.Is.fun(v), True{}, (%Sv.test.fun(v, i, Nt.Wd.none{}, term) : {_ == Some{True{}} : Maybe<&2, Bool>};
        %Tl.imm.word(h, ls, Nt.Wd.fun{g0}, Sv.Val.word(v, i), (%eq : {Nt.State.exp(Ss.Here.state(h), _, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}; g1)) : {Nt.Test.run(Nt.Test.fun{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}))))
    case Inr{eq}:
      %Equal.sym(Nt.Ins, Sl.Ins.app(d0, ea, eb, k), Vc.App.any(d0, ea, eb, k), eq) : {Nt.Ins.run(1n+p, _, ls, Ss.Here.state(h), gs) == Nt.Res.ret{Nt.Status.none(), Ss.Here.state(h)} : Nt.Res}
      Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Vc.App.any(d0, ea, eb, k), ls, Ss.Here.state(h), gs), Nt.Ins.run(1n+p, Sl.Ins.stuck(), ls, Ss.Here.state(h), gs), Nt.Res.ret{Nt.Status.none(), Ss.Here.state(h)},
        St.run.one(1n+p, False{}, Nt.Test.fun{}, ea, Nt.Ins.goto{Sl.Exp.code(ea), Sl.Call.words(d0, ea, eb, k)}, Sl.Ins.stuck(), ls, h, gs, Sv.Val.word(v, i), g1, (%no : {Nt.Test.run(Nt.Test.fun{}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.fun(v, i, Nt.Wd.none{}, term))), St.stuck.run(1n+p, ls, h, gs))

def Applied(+gs: List<&2, Nt.Fun>, +h: Ss.Here, v: Fl.Val, +x: Ss.Fix, +p: Nat, +d0: Bool, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +r: Nt.Res, +s: Nt.State) -> Data:
  match v:
    case Fl.Val.fun{+g, +vs}:
      Makes(gs, h, x, p, Ss.Call.block{g, Fl.Way.fun{d0}, Fl.Val.con{u, vs}, fs}, r)
    case _:
      {r == Nt.Res.ret{Nt.Status.none(), s} : Nt.Res}

def app(+gs: List<&2, Nt.Fun>, v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +p: Nat, +d0: Bool, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g2: {Nt.State.exp(Ss.Here.state(h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v))) -> Applied(gs, h, v, x, p, d0, u, fs, Nt.Ins.run(1n+p, Sl.Ins.app(d0, ea, eb, k), ls, Ss.Here.state(h), gs), Ss.Here.state(h)):
  match v:
    case Fl.Val.lab{+k1}:
      app.not(gs, x, p, Fl.Val.lab{k1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.rfl{}:
      app.not(gs, x, p, Fl.Val.rfl{}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.opq{}:
      app.not(gs, x, p, Fl.Val.opq{}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.tup{+q1, +a1, +b1}:
      app.not(gs, x, p, Fl.Val.tup{q1, a1, b1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.ctor{+k1, +vs1}:
      app.not(gs, x, p, Fl.Val.ctor{k1, vs1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.nat{+n1}:
      app.not(gs, x, p, Fl.Val.nat{n1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.u32{+u1}:
      app.not(gs, x, p, Fl.Val.u32{u1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.word{+n1, +w1}:
      app.not(gs, x, p, Fl.Val.word{n1, w1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.odd{+k1}:
      app.not(gs, x, p, Fl.Val.odd{k1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.fun{+f1, +vs1}:
      app.fun(gs, x, fine, p, f1, vs1, d0, fs, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.exp{+f1, +vs1}:
      app.not(gs, x, p, Fl.Val.exp{f1, vs1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.nil{}:
      app.not(gs, x, p, Fl.Val.nil{}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.con{+a1, +b1}:
      app.not(gs, x, p, Fl.Val.con{a1, b1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))

# The first call
# --------------

# the run r: the function that waits is none, or it makes the call of the first step of the source program
def Opens(+gs: List<&2, Nt.Fun>, +x: Ss.Fix, +bs: List<&2, Fl.Block>, +f: Maybe<&2, Fl.Val>, +j: T.Bytes(), +h: Ss.Here, +p: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Hp.Ex(Nt.State, s => {r == Nt.Res.ret{Nt.Status.none(), s} : Nt.Res}),
    Hp.Ex(Ss.Call, c => Gc.And({Fl.State.step(bs, Fs.Turn.start(f, j)) == Ss.Call.step(bs, Sa.Call.on(c, Nil{})) : Fl.Step}, Makes(gs, h, x, p, Sa.Call.on(c, Nil{}), r))))

def start.call(+j: T.Bytes()) -> Ss.Call:
  Ss.Call.block{Nt.Fn.rt{Fs.Prog.start()}, Fl.Way.run{}, Fl.Val.con{Fs.Bytes.val(j), Fl.Val.nil{}}, Nil{}}

def Rest.code() -> Nt.Ins:
  Rt.If1(Nt.Test.nil{}, Rt.L(1n), Ts.Turn.first(), Sl.Ins.app(False{}, Rt.L(1n), Rt.L(0n), Rt.W(Ts.Turn.frame())))

def first(+gs: List<&2, Nt.Fun>, +x: Ss.Fix, +bs: List<&2, Fl.Block>, +p: Nat, +j: T.Bytes(), +h: Ss.Here, +tight: Ss.Here.tight(x, h), +w: Nt.Wd, +all: Ss.Here.all(h, Re.Pair.trees(Re.Tree.of(Fs.Bytes.val(j)), Re.Frames.tree(Nil{})), [w, Ts.Turn.frame()])) ->
  Opens(gs, x, bs, None{}, j, h, p, Nt.Ins.run(1n+p, Rest.code(), [w, Nt.Wd.nil{}], Ss.Here.state(h), gs)):
  +c = start.call(j)
  +ls = {[w, Nt.Wd.nil{}] : List<&2, Nt.Wd>}
  +fr = Ts.Turn.frame()
  +good = {K.and.i(Re.Val.is_good(Fl.Val.con{Fs.Bytes.val(j), Fl.Val.nil{}}, Re.Place.held{}), True{}, K.and.i(Re.Val.is_good(Fs.Bytes.val(j), Re.Place.value{}), True{}, Ro9.bytes.good(j), {==}), {==}) : Ss.T(Ss.Call.is_good(c))}
  Inr{(c, ({==}, same(gs, h, x, p, c, Nt.Ins.run(1n+p, Rest.code(), ls, Ss.Here.state(h), gs), Nt.Ins.run(1n+p, Ts.Turn.first(), ls, Ss.Here.state(h), gs),
    St.run.one(1n+p, True{}, Nt.Test.nil{}, Rt.L(1n), Ts.Turn.first(), Sl.Ins.app(False{}, Rt.L(1n), Rt.L(0n), Rt.W(fr)), ls, h, gs, Nt.Wd.nil{}, Se.exp.loc(h, 1n, ls, Nt.Wd.nil{}, {==}), {==}),
    jump(gs, p, x, c, [Rt.L(0n), Rt.W(fr)], ls, h, [w, fr], Sc.exps.con(h, Rt.L(0n), [Rt.W(fr)], ls, w, [fr], Se.exp.loc(h, 0n, ls, w, {==}), Sc.exps.one(h, Rt.W(fr), ls, fr, Se.exp.imm(h, fr, ls))), {==}, tight, all, good))))}

def called(k: Fl.Val, +gs: List<&2, Nt.Fun>, +x: Ss.Fix, +bs: List<&2, Fl.Block>, +p: Nat, +j: T.Bytes(), +h: Ss.Here, +term: Ss.T(Fl.Val.is_term(k)), +r: Nt.Res, +s: Nt.State, a: Applied(gs, h, k, x, p, False{}, Fs.Bytes.val(j), Nil{}, r, s)) -> Opens(gs, x, bs, Some{k}, j, h, p, r):
  match k:
    case Fl.Val.fun{+f1, +vs1}:
      Inr{(Ss.Call.block{f1, Fl.Way.fun{False{}}, Fl.Val.con{Fs.Bytes.val(j), vs1}, Nil{}}, ({==}, a))}
    case Fl.Val.lab{+k1}:
      Inl{(s, a)}
    case Fl.Val.rfl{}:
      Inl{(s, a)}
    case Fl.Val.opq{}:
      Inl{(s, a)}
    case Fl.Val.tup{+q1, +a1, +b1}:
      Inl{(s, a)}
    case Fl.Val.ctor{+k1, +vs1}:
      Inl{(s, a)}
    case Fl.Val.nat{+n1}:
      Inl{(s, a)}
    case Fl.Val.u32{+u1}:
      Inl{(s, a)}
    case Fl.Val.word{+n1, +w1}:
      Inl{(s, a)}
    case Fl.Val.exp{+f1, +vs1}:
      Inl{(s, a)}
    case Fl.Val.odd{+k1}:
      K.ff(Opens(gs, x, bs, Some{Fl.Val.odd{k1}}, j, h, p, r), term)
    case Fl.Val.nil{}:
      K.ff(Opens(gs, x, bs, Some{Fl.Val.nil{}}, j, h, p, r), term)
    case Fl.Val.con{+a1, +b1}:
      K.ff(Opens(gs, x, bs, Some{Fl.Val.con{a1, b1}}, j, h, p, r), term)

def both.of(h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +w: Nt.Wd, +y: Nt.Wd, all: Ss.Here.all(h, Re.Pair.trees(z1, z2), [w, y])) -> Gc.And(Ss.Here.holds(h, z1, w), Ss.Here.holds(h, z2, y)):
  match h all:
    case Ss.Here{_, _, _, _, _} Tuple{a, Tuple{b, _}}:
      (a, b)

# the function k, whose word is in the local 1
def later.word(+gs: List<&2, Nt.Fun>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +bs: List<&2, Fl.Block>, +p: Nat, +j: T.Bytes(), +h: Ss.Here, +tight: Ss.Here.tight(x, h), +k: Fl.Val, +term: Ss.T(Fl.Val.is_term(k)), +good: Ss.T(Re.Val.is_good(k, Re.Place.value{})), +i: Sv.Ad, +hn: Ss.Here.holds(h, Re.Tree.of(k), Sv.Val.word(k, i)), +l: Sv.Ad, +holds: Ss.Here.holds(h, Re.Tree.of(Fs.Bytes.val(j)), Sv.Val.word(Fs.Bytes.val(j), l)), +hk: Ss.Here.holds(h, Re.Frames.tree(Nil{}), Ts.Turn.frame())) ->
  Opens(gs, x, bs, Some{k}, j, h, p, Nt.Ins.run(1n+p, Rest.code(), [Sv.Val.word(Fs.Bytes.val(j), l), Sv.Val.word(k, i)], Ss.Here.state(h), gs)):
  +w = Sv.Val.word(Fs.Bytes.val(j), l)
  +wk = Sv.Val.word(k, i)
  +ls = {[w, wk] : List<&2, Nt.Wd>}
  +fr = Ts.Turn.frame()
  +nx = Sl.Ins.app(False{}, Rt.L(1n), Rt.L(0n), Rt.W(fr))
  %Equal.sym(Nt.Res, Nt.Ins.run(1n+p, Rest.code(), ls, Ss.Here.state(h), gs), Nt.Ins.run(1n+p, nx, ls, Ss.Here.state(h), gs), St.run.one(1n+p, False{}, Nt.Test.nil{}, Rt.L(1n), Ts.Turn.first(), nx, ls, h, gs, wk, Se.exp.loc(h, 1n, ls, wk, {==}), Sv.test.nil(k, i, Nt.Wd.none{}, term))) : Opens(gs, x, bs, Some{k}, j, h, p, _)
  called(k, gs, x, bs, p, j, h, term, Nt.Ins.run(1n+p, nx, ls, Ss.Here.state(h), gs), Ss.Here.state(h), app(gs, k, x, fine, p, False{}, Nil{}, Rt.L(1n), Rt.L(0n), Rt.W(fr), ls, h, tight, i, l, Fs.Bytes.val(j), Se.exp.loc(h, 1n, ls, wk, {==}), hn, good,
    Se.exp.loc(h, 0n, ls, w, {==}), holds, Ro9.bytes.good(j), {==}, fr, Se.exp.imm(h, fr, ls), hk, term))

def later.at(+gs: List<&2, Nt.Fun>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +bs: List<&2, Fl.Block>, +p: Nat, +j: T.Bytes(), +h: Ss.Here, +tight: Ss.Here.tight(x, h), +k: Fl.Val, +term: Ss.T(Fl.Val.is_term(k)), +good: Ss.T(Re.Val.is_good(k, Re.Place.value{})), +w1: Nt.Wd, +hn: Ss.Here.holds(h, Re.Tree.of(k), w1), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(Fs.Bytes.val(j)), w), +hk: Ss.Here.holds(h, Re.Frames.tree(Nil{}), Ts.Turn.frame())) ->
  Opens(gs, x, bs, Some{k}, j, h, p, Nt.Ins.run(1n+p, Rest.code(), [w, w1], Ss.Here.state(h), gs)):
  Tk.word(h, Fs.Bytes.val(j), u => Opens(gs, x, bs, Some{k}, j, h, p, Nt.Ins.run(1n+p, Rest.code(), [u, w1], Ss.Here.state(h), gs)), w, holds, +l => +hl =>
    Tk.word(h, k, u => Opens(gs, x, bs, Some{k}, j, h, p, Nt.Ins.run(1n+p, Rest.code(), [Sv.Val.word(Fs.Bytes.val(j), l), u], Ss.Here.state(h), gs)), w1, hn, +i => +hi =>
      later.word(gs, x, fine, bs, p, j, h, tight, k, term, good, i, hi, l, hl, hk)))

def later(+gs: List<&2, Nt.Fun>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +bs: List<&2, Fl.Block>, +p: Nat, +j: T.Bytes(), +h: Ss.Here, +tight: Ss.Here.tight(x, h), +k: Fl.Val, +term: Ss.T(Fl.Val.is_term(k)), +good: Ss.T(Re.Val.is_good(k, Re.Place.value{})), +w1: Nt.Wd, +hn: Ss.Here.holds(h, Re.Tree.of(k), w1), +w: Nt.Wd, +all: Ss.Here.all(h, Re.Pair.trees(Re.Tree.of(Fs.Bytes.val(j)), Re.Frames.tree(Nil{})), [w, Ts.Turn.frame()])) ->
  Opens(gs, x, bs, Some{k}, j, h, p, Nt.Ins.run(1n+p, Rest.code(), [w, w1], Ss.Here.state(h), gs)):
  +zb = Re.Tree.of(Fs.Bytes.val(j))
  +zf = Re.Frames.tree(Nil{})
  +fr = Ts.Turn.frame()
  +both = both.of(h, zb, zf, w, fr, all)
  later.at(gs, x, fine, bs, p, j, h, tight, k, term, good, w1, hn, w, L.fst(Ss.Here.holds(h, zb, w), Ss.Here.holds(h, zf, fr), both), L.snd(Ss.Here.holds(h, zb, w), Ss.Here.holds(h, zf, fr), both))

# with what waits for the input
def any(f: Maybe<&2, Fl.Val>, +gs: List<&2, Nt.Fun>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +bs: List<&2, Fl.Block>, +p: Nat, +j: T.Bytes(), +h: Ss.Here, +tight: Ss.Here.tight(x, h), +good: Ss.T(Ro9.Next.is_good(f)), +w1: Nt.Wd, +hn: Ss.Here.holds(h, Ro9.Next.tree(f), w1), +w: Nt.Wd, +all: Ss.Here.all(h, Re.Pair.trees(Re.Tree.of(Fs.Bytes.val(j)), Re.Frames.tree(Nil{})), [w, Ts.Turn.frame()])) ->
  Opens(gs, x, bs, f, j, h, p, Nt.Ins.run(1n+p, Rest.code(), [w, w1], Ss.Here.state(h), gs)):
  match f:
    case None{}:
      %Equal.sym(Nt.Wd, w1, Nt.Wd.nil{}, Sv.leaf.word(h, Nt.Wd.nil{}, w1, hn)) : Opens(gs, x, bs, None{}, j, h, p, Nt.Ins.run(1n+p, Rest.code(), [w, _], Ss.Here.state(h), gs))
      first(gs, x, bs, p, j, h, tight, w, all)
    case Some{+k}:
      later(gs, x, fine, bs, p, j, h, tight, k, K.and.l(Fl.Val.is_term(k), Re.Val.is_good(k, Re.Place.value{}), good), K.and.r(Fl.Val.is_term(k), Re.Val.is_good(k, Re.Place.value{}), good), w1, hn, w, all)

# The run of Rt.turn
# ------------------

def Turn.body(+n: Nat) -> Nt.Ins:
  Nt.Ins.let{Rt.Reg(Nt.Reg.next()), Ma.Mark.set(Rt.N(n), Rest.code())}

def turn.run(+p: Nat, +gs: List<&2, Nt.Fun>, +pays: Py.Pays, +found: Es.Is.fun(gs, Rt.Rt.turn(), Ma.Fun.turn(pays)), x: Ss.Fix, fine: Ss.Fix.fine(x), h: Ss.Here, tight: Ss.Here.tight(x, h), +far: Gc.Le(39n, Rt.Layout.start(De.Layout.of(x))), +hn: Sa.Small(Py.Pays.first(pays)), +w: Nt.Wd) ->
  {Gc.Fn.run(p, Nt.Fn.rt{Rt.Rt.turn()}, [w], Ss.Here.state(h), gs) == Nt.Ins.run(p, Rest.code(), [w, Ro9.Here.next(h)], Ss.Here.state(Tm.Mark.here(h, Py.Pays.first(pays))), gs) : Nt.Res}:
  match x fine h tight:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Tuple{+live, +room}:
      +n = Py.Pays.first(pays)
      +h1 = {Ss.Here{m, r, g, new, old} : Ss.Here}
      +s = Hp.State.of(m, r, g)
      +ls = {[w, Ro9.Here.next(h1)] : List<&2, Nt.Wd>}
      +z = Nt.Ins.run(p, Rest.code(), ls, Ss.Here.state(Tm.Mark.here(h1, n)), gs)
      Equal.trans(Nt.Res, Gc.Fn.run(p, Nt.Fn.rt{Rt.Rt.turn()}, [w], s, gs), Nt.Ins.run(p, Turn.body(n), [w], s, gs), z, Rk.fn.run(p, Nt.Fn.rt{Rt.Rt.turn()}, 1n, Turn.body(n), [w], s, gs, found, {==}),
        Equal.trans(Nt.Res, Nt.Ins.run(p, Turn.body(n), [w], s, gs), Nt.Ins.run(p, Ma.Mark.set(Rt.N(n), Rest.code()), ls, s, gs), z,
          Sr.run.let(p, Rt.Reg(Nt.Reg.next()), Ma.Mark.set(Rt.N(n), Rest.code()), [w], s, gs, Ro9.Here.next(h1), Ro9.reg.next(h1, [w])),
          Tm.mark.run(p, gs, y, layout, q, max, m, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live), room, far, n, hn, Rest.code(), ls)))

# The source program
# ------------------

# one more turn at the end
def turns.snoc(t: Nat, +n: Nat, +bs: List<&2, Fl.Block>, +k0: Maybe<&2, Fl.Val>, +i0: T.Bytes(), rs: List<&2, T.Bytes()>, +us: List<&2, T.Bytes()>, asked: List<&2, T.Bytes()>, +k: Maybe<&2, Fl.Val>, +i: T.Bytes(), +j: T.Bytes(), +a: T.Bytes(), +f: Fl.Val, h: Sa.Turns.at(t, n, bs, k0, i0, rs, Con{j, us}, asked, k, i), +e: {Fs.Flow.turn(n, bs, k, i) == Fs.Turn.ask{a, f} : Fs.Turn}) ->
  Sa.Turns.at(1n+t, n, bs, k0, i0, rs, us, List.append(&2, T.Bytes(), asked, [a]), Some{f}, j):
  match t rs asked h:
    case 0n +rs Nil{} Tuple{+ek, Tuple{+ei, +er}}:
      %Equal.sym(List<&2, T.Bytes()>, rs, Con{j, us}, er) : Sa.Turns.at(1n, n, bs, k0, i0, _, us, [a], Some{f}, j)
      %Equal.sym(Maybe<&2, Fl.Val>, k0, k, ek) : Sa.Turns.at(1n, n, bs, _, i0, Con{j, us}, us, [a], Some{f}, j)
      %Equal.sym(T.Bytes(), i0, i, ei) : Sa.Turns.at(1n, n, bs, k, _, Con{j, us}, us, [a], Some{f}, j)
      (f, (e, ({==}, ({==}, {==}))))
    case 0n +rs Con{+b, +more} h:
      Empty.absurd(Sa.Turns.at(1n, n, bs, k0, i0, rs, us, List.append(&2, T.Bytes(), Con{b, more}, [a]), Some{f}, j), h)
    case 1n+(+m) Con{+r, +rest} Con{+b, +more} Tuple{+g, Tuple{eg, h}}:
      (g, (eg, turns.snoc(m, n, bs, Some{g}, r, rest, us, more, k, i, j, a, f, h, e)))
    case 1n+(+m) Nil{} +asked h:
      Empty.absurd(Sa.Turns.at(2n+m, n, bs, k0, i0, Nil{}, us, List.append(&2, T.Bytes(), asked, [a]), Some{f}, j), h)
    case 1n+(+m) Con{+r, +rest} Nil{} h:
      Empty.absurd(Sa.Turns.at(2n+m, n, bs, k0, i0, Con{r, rest}, us, List.append(&2, T.Bytes(), Nil{}, [a]), Some{f}, j), h)

# the first step of the turn is the call c
def new.at(+q: Fs.Prog, +y: T.Bytes(), +i0: T.Bytes(), +rs: List<&2, T.Bytes()>, +j: T.Bytes(), +us: List<&2, T.Bytes()>, +ei: {i0 == j : T.Bytes()}, +er: {rs == us : List<&2, T.Bytes()>}, +u: Fl.Step, e: {Fl.State.step(Fs.Prog.blocks(q), Fs.Turn.start(None{}, j)) == u : Fl.Step}) -> Sa.Run.at(Ro.Run{q, y, i0, rs}, Sa.Place{0n, 1n, None{}, j, us, Nil{}}, u):
  (0n, (({==}, (ei, er)), (e, {==})))

def asked.at(+q: Fs.Prog, +y: T.Bytes(), +i0: T.Bytes(), +rs: List<&2, T.Bytes()>, +t: Nat, +m: Nat, +k: Maybe<&2, Fl.Val>, +i: T.Bytes(), +asked: List<&2, T.Bytes()>, +f: Fl.Val, +j: T.Bytes(), +us: List<&2, T.Bytes()>, h: Sa.Rest.is_at(Sa.Rest.asked{f}, Ro.Run{q, y, i0, rs}, Sa.Place{t, m, k, i, Con{j, us}, asked}, Nil{}), +u: Fl.Step, e: {Fl.State.step(Fs.Prog.blocks(q), Fs.Turn.start(Some{f}, j)) == u : Fl.Step}) ->
  Sa.Run.at(Ro.Run{q, y, i0, rs}, Sa.Place{1n+t, 1n, Some{f}, j, us, asked}, u):
  match h:
    case Tuple{_, Tuple{+n, Tuple{+a, Tuple{+bs, Tuple{+ea, Tuple{ts, et}}}}}}:
      (n, ((%Equal.sym(List<&2, T.Bytes()>, asked, List.append(&2, T.Bytes(), bs, [a]), ea) : Sa.Turns.at(1n+t, n, Fs.Prog.blocks(q), None{}, i0, rs, us, _, Some{f}, j); turns.snoc(t, n, Fs.Prog.blocks(q), None{}, i0, rs, us, bs, k, i, j, a, f, ts, et)), (e, {==})))

# The law
# -------

def Role.x(r: Sa.Role) -> Ss.Fix:
  match r:
    case Sa.Role{x, _, _, _, _, _}:
      x

def Role.q(r: Sa.Role) -> Fs.Prog:
  match r:
    case Sa.Role{_, _, _, _, _, q}:
      q

def Run.q(run: Ro.Run) -> Fs.Prog:
  match run:
    case Ro.Run{q, _, _, _}:
      q

def next.here(h: Ss.Here, +z: Gc.Tree, e: Sa.Next.holds(h, z)) -> Ss.Here.holds(h, z, Ro9.Here.next(h)):
  match h:
    case Ss.Here{_, Gc.Regs{_, _, _, _, _, _, _, _}, _, _, _}:
      e

def opens.eq(+gs: List<&2, Nt.Fun>, +x: Ss.Fix, +bs: List<&2, Fl.Block>, +f: Maybe<&2, Fl.Val>, +j: T.Bytes(), +h: Ss.Here, +p: Nat, +r0: Nt.Res, +r1: Nt.Res, e: {r0 == r1 : Nt.Res}, o: Opens(gs, x, bs, f, j, h, p, r1)) -> Opens(gs, x, bs, f, j, h, p, r0):
  %Equal.sym(Nt.Res, r0, r1, e) : Opens(gs, x, bs, f, j, h, p, _)
  o

def q.eq(r: Sa.Role, run: Ro.Run, +pays: Py.Pays, fits: Es.Main.fits(r, run, pays)) -> {Role.q(r) == Run.q(run) : Fs.Prog}:
  match r run fits:
    case Sa.Role{_, _, _, _, _, _} Ro.Run{_, _, _, _} Tuple{_, Tuple{_, Tuple{_, e}}}:
      e

def Place.j(p: Sa.Place) -> T.Bytes():
  match p:
    case Sa.Place{_, _, _, j, _, _}:
      j

def Place.us(p: Sa.Place) -> List<&2, T.Bytes()>:
  match p:
    case Sa.Place{_, _, _, _, us, _}:
      us

def opens.goes(+r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +p1: Sa.Place, +bs: List<&2, Fl.Block>, +f: Maybe<&2, Fl.Val>, +j: T.Bytes(), +k: Ss.Here, +n: Nat, +e: Nt.Res, +keeps: Sa.Main.keeps(r, Nil{}, t, k), +rest: Sa.Low.at(k, Ma.Rest.at(), 0n), +marked: Mk.Here.marked(k), +talks: Sa.Main.talks(t, p1), +eb: {bs == Fs.Prog.blocks(Role.q(r)) : List<&2, Fl.Block>},
  there: (@+u: Fl.Step -> {Fl.State.step(bs, Fs.Turn.start(f, j)) == u : Fl.Step} -> Sa.Run.at(run, p1, u)), o: Opens(Es.Role.funs(r), Role.x(r), bs, f, j, k, n, e)) -> Es.Turn.goes(r, run, t, p1, n, e):
  match r o:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q} Inl{o}:
      Inl{o}
    case Sa.Role{+x, +gs, +b, +s, +cs, +q} Inr{Tuple{+c, Tuple{+es, Tuple{+g, Tuple{+ws, Tuple{er, call}}}}}}:
      Inr{(c, (g, (ws, (k, (er, ((there(Ss.Call.step(Fs.Prog.blocks(q), Sa.Call.on(c, Nil{})))((%eb : {Fl.State.step(bs, Fs.Turn.start(f, j)) == Ss.Call.step(_, Sa.Call.on(c, Nil{})) : Fl.Step}; es)), (Unit{}, (keeps, ((marked, rest), (call, talks)))))))))))}

# the frame below the input
def args.bottom(+j: T.Bytes(), +w: Nt.Wd, +h: Ss.Here, all: Ss.Here.all(h, Re.Pair.trees(Re.Tree.of(Fs.Bytes.val(j)), Re.Frames.tree(Nil{})), [w, Ts.Turn.frame()])) -> Sa.Bottom.at(h):
  Tk.two(h, Re.Tree.of(Fs.Bytes.val(j)), Re.Frames.tree(Nil{}), [w, Ts.Turn.frame()], us => Ss.Here.holds(h, Re.Frames.tree(Nil{}), Nt.Mem.get(us, 1n)), all, _ => _ => _ => hv => hv)

# with the function f and the input j
def fun.goes(r: Sa.Role, +run: Ro.Run, +pays: Py.Pays, fits: Es.Main.fits(r, run, pays), +t: Ro.Talk, +p1: Sa.Place, +f: Maybe<&2, Fl.Val>, +j: T.Bytes(), +w: Nt.Wd, +h: Ss.Here, +good: Ss.T(Ro9.Next.is_good(f)), +hn: Sa.Next.holds(h, Ro9.Next.tree(f)), +tight: Ss.Here.tight(Role.x(r), h),
  +all: Ss.Here.all(h, Re.Pair.trees(Re.Tree.of(Fs.Bytes.val(j)), Re.Frames.tree(Nil{})), [w, Ts.Turn.frame()]), +steers: Es.Main.steers(r, t, h), +rest: Sa.Low.at(h, Ma.Rest.at(), 0n), +spans: Sa.Spans.at(h), +talks: Sa.Main.talks(t, p1), +n: Nat, there: (@+u: Fl.Step -> {Fl.State.step(Fs.Prog.blocks(Role.q(r)), Fs.Turn.start(f, j)) == u : Fl.Step} -> Sa.Run.at(run, p1, u))) ->
  Es.Turn.goes(r, run, t, p1, n, Gc.Fn.run(1n+n, Nt.Fn.rt{Rt.Rt.turn()}, [w], Ss.Here.state(h), Es.Role.funs(r))):
  match r run fits:
    case Sa.Role{Ss.Fix{+y, +q, +max, +st, +ps}, +gs, +b, +s, +cs, +qr} Ro.Run{+q2, +yp, +i, +rs} Tuple{Tuple{+fine, _}, Tuple{Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+found, _}}}}, +below}, Tuple{+small, _}}}:
      +x = {Ss.Fix{y, q, max, st, ps} : Ss.Fix}
      +r1 = {Sa.Role{x, gs, b, s, cs, qr} : Sa.Role}
      +bs = Fs.Prog.blocks(qr)
      +m = Py.Pays.first(pays)
      +k = Tm.Mark.here(h, m)
      +far = Ek.far.of(s, y, below)
      +still = Tm.here.still(x, h, tight, far, m)
      +tk = Tm.here.tight(x, h, tight, m)
      +w1 = Ro9.Here.next(h)
      +e1 = Nt.Ins.run(1n+n, Rest.code(), [w, w1], Ss.Here.state(k), gs)
      +e0 = Gc.Fn.run(1n+n, Nt.Fn.rt{Rt.Rt.turn()}, [w], Ss.Here.state(h), gs)
      +room = L.snd(Ss.Here.live(x, h), Ss.Here.room(h, 0n), tight)
      opens.goes(r1, Ro.Run{q2, yp, i, rs}, t, p1, bs, f, j, k, n, e0, Tm.keeps.mark(r1, y, t, h, room, below, m, small, still, args.bottom(j, w, h, all), spans, steers), Tm.low.other(h, m, 30n, 0n, {==}, rest), Tm.here.marked(h, m), talks, {==}, there,
        opens.eq(gs, x, bs, f, j, k, n, e0, e1, turn.run(1n+n, gs, pays, found, x, fine, h, tight, far, small, w),
          any(f, gs, x, fine, bs, n, j, k, tk, good, w1, Tm.here.holds(h, k, Ro9.Next.tree(f), w1, still, next.here(h, Ro9.Next.tree(f), hn)), w, Tm.here.all(h, k, Re.Pair.trees(Re.Tree.of(Fs.Bytes.val(j)), Re.Frames.tree(Nil{})), [w, Ts.Turn.frame()], still, all))))

def new.goes(r: Sa.Role, run: Ro.Run, +pays: Py.Pays, +fits: Es.Main.fits(r, run, pays), +t: Ro.Talk, p: Sa.Place, +p1: Sa.Place, +j: T.Bytes(), o: Es.Rest.opens(Sa.Rest.new{}, run, p, j, p1), +talks: Sa.Main.talks(t, p1), +w: Nt.Wd, +h: Ss.Here, m: Es.Main.opens(r, t, Sa.Rest.new{}, j, w, h), +n: Nat) -> Es.Turn.goes(r, run, t, p1, n, Gc.Fn.run(1n+n, Nt.Fn.rt{Rt.Rt.turn()}, [w], Ss.Here.state(h), Es.Role.funs(r))):
  match r run p o m:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q} Ro.Run{+q2, +y, +i0, +rs} Sa.Place{+tt, +mm, +k0, +i, +us, +asked} Tuple{Tuple{_, +ep}, Tuple{+ej, +e1}} Tuple{_, Tuple{+hn, Tuple{Tuple{+tight, +all}, Tuple{+steers, Tuple{+rest, +spans}}}}}:
      +r1 = {Sa.Role{x, gs, b, s, cs, q} : Sa.Role}
      +run1 = {Ro.Run{q2, y, i0, rs} : Ro.Run}
      +pl = {Sa.Place{tt, mm, k0, i, us, asked} : Sa.Place}
      +p0 = {Sa.Place{0n, 0n, None{}, i0, rs, Nil{}} : Sa.Place}
      +ei = {Equal.trans(T.Bytes(), i0, i, j, Equal.sym(T.Bytes(), i, i0, Equal.cong(Sa.Place, T.Bytes(), z => Place.j(z), pl, p0, ep)), ej) : {i0 == j : T.Bytes()}}
      +er = {Equal.sym(List<&2, T.Bytes()>, us, rs, Equal.cong(Sa.Place, List<&2, T.Bytes()>, z => Place.us(z), pl, p0, ep)) : {rs == us : List<&2, T.Bytes()>}}
      +pn = {Sa.Place{0n, 1n, None{}, j, us, Nil{}} : Sa.Place}
      %Equal.sym(Sa.Place, p1, pn, e1) : Es.Turn.goes(r1, run1, t, _, n, Gc.Fn.run(1n+n, Nt.Fn.rt{Rt.Rt.turn()}, [w], Ss.Here.state(h), gs))
      fun.goes(r1, run1, pays, fits, t, pn, None{}, j, w, h, {==}, hn, tight, all, steers, rest, spans, (%e1 : Sa.Main.talks(t, _); talks), n, +u => e => new.at(q2, y, i0, rs, j, us, ei, er, u, (%q.eq(r1, run1, pays, fits) : {Fl.State.step(Fs.Prog.blocks(_), Fs.Turn.start(None{}, j)) == u : Fl.Step}; e)))

def asked.goes(r: Sa.Role, run: Ro.Run, +pays: Py.Pays, +fits: Es.Main.fits(r, run, pays), +t: Ro.Talk, p: Sa.Place, +p1: Sa.Place, +j: T.Bytes(), +f: Fl.Val, o: Es.Rest.opens(Sa.Rest.asked{f}, run, p, j, p1), +talks: Sa.Main.talks(t, p1), +w: Nt.Wd, +h: Ss.Here, m: Es.Main.opens(r, t, Sa.Rest.asked{f}, j, w, h), +n: Nat) -> Es.Turn.goes(r, run, t, p1, n, Gc.Fn.run(1n+n, Nt.Fn.rt{Rt.Rt.turn()}, [w], Ss.Here.state(h), Es.Role.funs(r))):
  match r run p o m:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q} Ro.Run{+q2, +y, +i0, +rs} Sa.Place{+tt, +mm, +k0, +i, +vs, +asked} Tuple{+one, Tuple{+us, Tuple{+ev, +e1}}} Tuple{Tuple{+term, +good}, Tuple{+hn, Tuple{Tuple{+tight, +all}, Tuple{+steers, Tuple{+rest, +spans}}}}}:
      +r1 = {Sa.Role{x, gs, b, s, cs, q} : Sa.Role}
      +run1 = {Ro.Run{q2, y, i0, rs} : Ro.Run}
      +pn = {Sa.Place{1n+tt, 1n, Some{f}, j, us, asked} : Sa.Place}
      +is2 = {(%ev : Sa.Rest.is_at(Sa.Rest.asked{f}, run1, Sa.Place{tt, mm, k0, i, _, asked}, Nil{}); one) : Sa.Rest.is_at(Sa.Rest.asked{f}, run1, Sa.Place{tt, mm, k0, i, Con{j, us}, asked}, Nil{})}
      %Equal.sym(Sa.Place, p1, pn, e1) : Es.Turn.goes(r1, run1, t, _, n, Gc.Fn.run(1n+n, Nt.Fn.rt{Rt.Rt.turn()}, [w], Ss.Here.state(h), gs))
      fun.goes(r1, run1, pays, fits, t, pn, Some{f}, j, w, h, K.and.i(Fl.Val.is_term(f), Re.Val.is_good(f, Re.Place.value{}), term, good), hn, tight, all, steers, rest, spans, (%e1 : Sa.Main.talks(t, _); talks), n,
        +u => e => asked.at(q2, y, i0, rs, tt, mm, k0, i, asked, f, j, us, is2, u, (%q.eq(r1, run1, pays, fits) : {Fl.State.step(Fs.Prog.blocks(_), Fs.Turn.start(Some{f}, j)) == u : Fl.Step}; e)))

def turn.goes(s: Sa.Rest, +r: Sa.Role, +run: Ro.Run, +pays: Py.Pays, +fits: Es.Main.fits(r, run, pays), +t: Ro.Talk, +p: Sa.Place, +p1: Sa.Place, +j: T.Bytes(), o: Es.Rest.opens(s, run, p, j, p1), +talks: Sa.Main.talks(t, p1), +w: Nt.Wd, +h: Ss.Here, m: Es.Main.opens(r, t, s, j, w, h), +n: Nat) -> Es.Turn.goes(r, run, t, p1, n, Gc.Fn.run(1n+n, Nt.Fn.rt{Rt.Rt.turn()}, [w], Ss.Here.state(h), Es.Role.funs(r))):
  match s:
    case Sa.Rest.new{}:
      new.goes(r, run, pays, fits, t, p, p1, j, o, talks, w, h, m, n)
    case Sa.Rest.asked{+f}:
      asked.goes(r, run, pays, fits, t, p, p1, j, f, o, talks, w, h, m, n)
    case Sa.Rest.offered{+c}:
      Empty.absurd(Es.Turn.goes(r, run, t, p1, n, Gc.Fn.run(1n+n, Nt.Fn.rt{Rt.Rt.turn()}, [w], Ss.Here.state(h), Es.Role.funs(r))), o)
    case Sa.Rest.waits{+v}:
      Empty.absurd(Es.Turn.goes(r, run, t, p1, n, Gc.Fn.run(1n+n, Nt.Fn.rt{Rt.Rt.turn()}, [w], Ss.Here.state(h), Es.Role.funs(r))), o)

# THE LAW Turn.is_right
def turn.right() -> Es.Turn.is_right():
  +r => +run => +pays => fits => +t => +s => +p => +p1 => +j => o => +talks => +w => +h => m => +n => turn.goes(s, r, run, pays, fits, t, p, p1, j, o, talks, w, h, m, n)
