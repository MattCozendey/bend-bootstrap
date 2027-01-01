# sim_makes.bend, for the run that notes the frames that it makes (Compiler/Native/proofs/logged.bend). Made by handover/inside/noted.py

import Base
import ../lane_tops.bend as Tp
import ../lane_new.bend as Nw
import ./sim_spec.bend as Ss9Q0
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ./proofs_leg_run.bend as Lr0
import ../lane/since.bend as NwQ
import ../../../../../Compiler/Select/proofs/own/frames_good.bend as SgQ
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/sim_call.bend as ScQ
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/own/sim_op.bend as SoQ
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Select/proofs/sim_tail.bend as Tl
import ../../../../../Compiler/Select/proofs/own/sim_tail.bend as TlQ
import ./leg_test.bend as LtQ0
import ../../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ
import ../../../../../Compiler/Select/proofs/valid_code.bend as Vc
import ../../../../../Compiler/Native/proofs/leg.bend as Leg
import ../lanes_now.bend as N
import ../lanes_state.bend as S
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../lane/sim_spec.bend as Ln9

def Makes(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +n: Nat, +c: Ss.Call, +r: Nt.Res) -> Data:
  Gc.Alt(Gc.And({n == 0n : Nat}, {r == Nt.Res.more{} : Nt.Res}), Hp.Ex(Nat, p => Gc.And({n == 1n+p : Nat}, Ss9Q0.Is.plain(own9, gs, h0, x, c, p, r))))

# the same, and the turn may have made a frame on the frames l
def Turns(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +n: Nat, +l: List<&2, Fl.Frame>, +c: Ss.Call, +r: Nt.Res) -> Data:
  Gc.Alt(Gc.And({n == 0n : Nat}, {r == Nt.Res.more{} : Nt.Res}), Hp.Ex(Nat, p => Gc.And({n == 1n+p : Nat}, Ss9Q0.Is.call(own9, gs, h0, x, l, c, p, r))))

def turns(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +n: Nat, +l: List<&2, Fl.Frame>, +c: Ss.Call, +r: Nt.Res, le: Gc.Le(Tp.Len(S.Call.frames(c)), Tp.Len(l)), m: Makes(own9, gs, h0, x, n, c, r)) -> Turns(own9, gs, h0, x, n, l, c, r):
  match m:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{+p, Tuple{np, Tuple{+o, Tuple{+ws, Tuple{+j, Tuple{e, z}}}}}}}:
      Inr{(p, (np, (o, (ws, (j, (Inl{(e, le)}, z))))))}

# the call that takes the value v has no more frames than wait
def give.le(+v: Fl.Val, fs: List<&2, Fl.Frame>) -> Gc.Le(Tp.Len(S.Call.frames(Ss.Give.call(v, fs))), Tp.Len(fs)):
  match fs:
    case Nil{}:
      {==}
    case Con{Fl.Frame{_, _}, +rest}:
      K.le.refl(1n+Tp.Len(rest))

def same(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, -x: Ss.Fix, -n: Nat, -c: Ss.Call, -r: Nt.Res, -q: Nt.Res, g: {r == q : Nt.Res}, h: Makes(own9, gs, h0, x, n, c, q)) -> Makes(own9, gs, h0, x, n, c, r):
  %Equal.sym(Nt.Res, r, q, g) : Makes(own9, gs, h0, x, n, c, _)
  h

def goto(+own9: Ow.Own, +gs: Cl.Funs(), n: Nat, +x: Ss.Fix, +c: Ss.Call, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, exps: {Nt.State.exps(SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, +i: Nt.Exp, +w: Nt.Wd, exp: {Nt.State.exp(SsQ.Here.state(own9, h), i, ls) == Some{w} : Maybe<&2, Nt.Wd>}, fn: {Nt.Wd.fn(w) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, live: SsQ.Here.tight(own9, x, h), all: SsQ.Here.all(own9, h, Ss.Call.trees(c), ws), good: Ss.T(SgQ.Call.good(own9, c))) -> Makes(own9, gs, h, x, n, c, Lg.run(n, Nt.Ins.goto{i, es}, ls, SsQ.Here.state(own9, h), gs)):
  match n:
    case 0n:
      Inl{({==}, {==})}
    case 1n+(+p):
      Inr{(p, ({==}, (Ss.Go.goto{w}, (ws, (h, (Lr0.run.goto(p, i, es, ls, SsQ.Here.state(own9, h), gs, ws, w, exps, exp), ((fn, {==}), (live, (all, (good, NwQ.refl(own9, x, h)))))))))))}

def jump(+own9: Ow.Own, +gs: Cl.Funs(), n: Nat, +x: Ss.Fix, +c: Ss.Call, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, exps: {Nt.State.exps(SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, suits: Ss.T(Ss.Go.suits(Ss.Go.jump{Ss.Call.fn(c)}, c)), live: SsQ.Here.tight(own9, x, h), all: SsQ.Here.all(own9, h, Ss.Call.trees(c), ws), good: Ss.T(SgQ.Call.good(own9, c))) -> Makes(own9, gs, h, x, n, c, Lg.run(n, Nt.Ins.jump{Ss.Call.fn(c), es}, ls, SsQ.Here.state(own9, h), gs)):
  match n:
    case 0n:
      Inl{({==}, {==})}
    case 1n+(+p):
      Inr{(p, ({==}, (Ss.Go.jump{Ss.Call.fn(c)}, (ws, (h, (Lr0.run.jump(p, Ss.Call.fn(c), es, ls, SsQ.Here.state(own9, h), gs, ws, exps), (({==}, suits), (live, (all, (good, NwQ.refl(own9, x, h)))))))))))}

def give(+own9: Ow.Own, +gs: Cl.Funs(), fs: List<&2, Fl.Frame>, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), term: Ss.T(Tl.Give.term(v, fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk)) -> Makes(own9, gs, h, x, n, Ss.Give.call(v, fs), Lg.run(n, Sl.Ins.give(ea, k), ls, SsQ.Here.state(own9, h), gs)):
  match fs:
    case Nil{}:
      goto(own9, gs, n, x, Ss.Call.done{v}, [ea, k], ls, h, [Sv.Val.word(v, i), wk], ScQ.exps.con(own9, h, ea, [k], ls, Sv.Val.word(v, i), [wk], g, ScQ.exps.one(own9, h, k, ls, wk, gk)), Nt.Exp.load{k, 0n}, Tl.Frames.head(Nil{}),
        TlQ.frames.head(own9, Nil{}, x, fine, h, live, k, ls, wk, gk, hk), {==}, live, SoQ.all.two(own9, h, Re.Tree.of(v), Re.Frames.tree(Nil{}), Sv.Val.word(v, i), wk, holds, hk), K.and.i(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), SgQ.Frames.good(own9, Nil{}), K.and.i(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), term, good), gf))
    case Con{Fl.Frame{+f, +vs}, +rest}:
      goto(own9, gs, n, x, Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{v, vs}, rest}, [ea, k], ls, h, [Sv.Val.word(v, i), wk], ScQ.exps.con(own9, h, ea, [k], ls, Sv.Val.word(v, i), [wk], g, ScQ.exps.one(own9, h, k, ls, wk, gk)), Nt.Exp.load{k, 0n}, Tl.Frames.head(Con{Fl.Frame{f, vs}, rest}),
        TlQ.frames.head(own9, Con{Fl.Frame{f, vs}, rest}, x, fine, h, live, k, ls, wk, gk, hk), {==}, live, SoQ.all.two(own9, h, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, vs}, rest}), Sv.Val.word(v, i), wk, holds, hk),
        K.and.i(Re.Val.is_good(v, Re.Place.value{}) && Re.Val.is_good(vs, Re.Place.held{}), SgQ.Way.good(own9, Fl.Way.frame{}, rest), K.and.i(Re.Val.is_good(v, Re.Place.value{}), Re.Val.is_good(vs, Re.Place.held{}), good, SgQ.vals(own9, vs, rest, gf)),
          SgQ.give(own9, vs, rest, gf)))

def thunk(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(Fl.Val.exp{f, vs}, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.exp{f, vs}), Sv.Val.word(Fl.Val.exp{f, vs}, i)), +good: Ss.T(Re.Val.is_good(Fl.Val.exp{f, vs}, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +term: Ss.T(Fl.Val.is_term(Fl.Val.exp{f, vs})), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk)) -> Makes(own9, gs, h, x, n, Ss.Call.block{f, Fl.Way.exp{}, vs, fs}, Lg.run(n, Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, ls, SsQ.Here.state(own9, h), gs)):
  +w = Sv.Val.word(Fl.Val.exp{f, vs}, i)
  goto(own9, gs, n, x, Ss.Call.block{f, Fl.Way.exp{}, vs, fs}, [ea, k], ls, h, [w, wk], ScQ.exps.con(own9, h, ea, [k], ls, w, [wk], g, ScQ.exps.one(own9, h, k, ls, wk, gk)), Sl.Exp.code(ea), Tl.Held.head(Fl.Val.length(vs), Nt.Wd.exp{f}, f),
    TlQ.exp.code(own9, Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), x, fine, h, live, ea, ls, i, g, holds), Tl.exp.fn(Fl.Val.length(vs), f), live, SoQ.all.two(own9, h, Re.Tree.of(Fl.Val.exp{f, vs}), Re.Frames.tree(fs), w, wk, holds, hk),
    K.and.i(Re.Val.is_good(vs, Re.Place.held{}), SgQ.Frames.good(own9, fs), good, gf))

def eval.exp(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(Fl.Val.exp{f, vs}, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.exp{f, vs}), Sv.Val.word(Fl.Val.exp{f, vs}, i)), +good: Ss.T(Re.Val.is_good(Fl.Val.exp{f, vs}, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +term: Ss.T(Fl.Val.is_term(Fl.Val.exp{f, vs})), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk)) -> Makes(own9, gs, h, x, n, Ss.Eval.call(False{}, Fl.Val.exp{f, vs}, fs), Lg.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, SsQ.Here.state(own9, h), gs)):
  same(own9, gs, h, x, n, Ss.Call.block{f, Fl.Way.exp{}, vs, fs}, Lg.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, SsQ.Here.state(own9, h), gs), Lg.run(n, Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, ls, SsQ.Here.state(own9, h), gs), LtQ0.run.one(own9, n, True{}, Nt.Test.exp{}, ea, Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}, ls, h, gs, Sv.Val.word(Fl.Val.exp{f, vs}, i), g, Sv.test.exp(Fl.Val.exp{f, vs}, i, Nt.Wd.none{}, term)),
    thunk(own9, gs, x, fine, n, f, vs, fs, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk))

def eval.rt(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +term: Ss.T(Fl.Val.is_term(v)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk)) -> Makes(own9, gs, h, x, n, Ss.Call.eval{v, fs}, Lg.run(n, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}, ls, SsQ.Here.state(own9, h), gs)):
  jump(own9, gs, n, x, Ss.Call.eval{v, fs}, [ea, k], ls, h, [Sv.Val.word(v, i), wk], ScQ.exps.con(own9, h, ea, [k], ls, Sv.Val.word(v, i), [wk], g, ScQ.exps.one(own9, h, k, ls, wk, gk)), {==}, live, SoQ.all.two(own9, h, Re.Tree.of(v), Re.Frames.tree(fs), Sv.Val.word(v, i), wk, holds, hk),
    K.and.i(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), SgQ.Frames.good(own9, fs), K.and.i(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), term, good), gf))

def eval.other(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +term: Ss.T(Fl.Val.is_term(v)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), no: {Sv.Is.exp(v) == False{} : Bool}) -> Makes(own9, gs, h, x, n, Ss.Call.eval{v, fs}, Lg.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, SsQ.Here.state(own9, h), gs)):
  same(own9, gs, h, x, n, Ss.Call.eval{v, fs}, Lg.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, SsQ.Here.state(own9, h), gs), Lg.run(n, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}, ls, SsQ.Here.state(own9, h), gs), LtQ0.run.one(own9, n, False{}, Nt.Test.exp{}, ea, Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}, ls, h, gs, Sv.Val.word(v, i), g, (%no : {Nt.Test.run(Nt.Test.exp{}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.exp(v, i, Nt.Wd.none{}, term))),
    eval.rt(own9, gs, x, fine, n, fs, v, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk))

def eval.not(+own9: Ow.Own, +gs: Cl.Funs(), v: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +term: Ss.T(Fl.Val.is_term(v)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk)) -> Makes(own9, gs, h, x, n, Ss.Eval.call(False{}, v, fs), Lg.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, SsQ.Here.state(own9, h), gs)):
  match v:
    case Fl.Val.lab{+k1}:
      eval.other(own9, gs, x, fine, n, fs, Fl.Val.lab{k1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.rfl{}:
      eval.other(own9, gs, x, fine, n, fs, Fl.Val.rfl{}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.opq{}:
      eval.other(own9, gs, x, fine, n, fs, Fl.Val.opq{}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.tup{+q1, +a1, +b1}:
      eval.other(own9, gs, x, fine, n, fs, Fl.Val.tup{q1, a1, b1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.ctor{+k1, +vs1}:
      eval.other(own9, gs, x, fine, n, fs, Fl.Val.ctor{k1, vs1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.nat{+n1}:
      eval.other(own9, gs, x, fine, n, fs, Fl.Val.nat{n1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.u32{+u1}:
      eval.other(own9, gs, x, fine, n, fs, Fl.Val.u32{u1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.word{+n1, +w1}:
      eval.other(own9, gs, x, fine, n, fs, Fl.Val.word{n1, w1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.odd{+k1}:
      eval.other(own9, gs, x, fine, n, fs, Fl.Val.odd{k1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.fun{+f1, +vs1}:
      eval.other(own9, gs, x, fine, n, fs, Fl.Val.fun{f1, vs1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.exp{+f1, +vs1}:
      eval.exp(own9, gs, x, fine, n, f1, vs1, fs, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk)
    case Fl.Val.nil{}:
      eval.other(own9, gs, x, fine, n, fs, Fl.Val.nil{}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.con{+a1, +b1}:
      eval.other(own9, gs, x, fine, n, fs, Fl.Val.con{a1, b1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})

def eval.if(+own9: Ow.Own, +gs: Cl.Funs(), b: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +term: Ss.T(Fl.Val.is_term(v)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +eb: {Fl.Val.is_data(v) == b : Bool}) -> Makes(own9, gs, h, x, n, Ss.Eval.call(b, v, fs), Lg.run(n, Sl.Ins.eval(ea, k), ls, SsQ.Here.state(own9, h), gs)):
  match b:
    case True{}:
      same(own9, gs, h, x, n, Ss.Give.call(v, fs), Lg.run(n, Sl.Ins.eval(ea, k), ls, SsQ.Here.state(own9, h), gs), Lg.run(n, Sl.Ins.give(ea, k), ls, SsQ.Here.state(own9, h), gs), LtQ0.run.one(own9, n, True{}, Nt.Test.data{}, ea, Sl.Ins.give(ea, k), Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, h, gs, Sv.Val.word(v, i), g, (%eb : {Nt.Test.run(Nt.Test.data{}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(v, i, term, good))),
        give(own9, gs, fs, x, fine, n, v, ea, k, ls, h, live, i, g, holds, good, gf, Tl.give.term(v, fs, term), wk, gk, hk))
    case False{}:
      same(own9, gs, h, x, n, Ss.Eval.call(False{}, v, fs), Lg.run(n, Sl.Ins.eval(ea, k), ls, SsQ.Here.state(own9, h), gs), Lg.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, SsQ.Here.state(own9, h), gs), LtQ0.run.one(own9, n, False{}, Nt.Test.data{}, ea, Sl.Ins.give(ea, k), Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, h, gs, Sv.Val.word(v, i), g, (%eb : {Nt.Test.run(Nt.Test.data{}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(v, i, term, good))),
        eval.not(own9, gs, v, x, fine, n, fs, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk))

def eval(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +term: Ss.T(Fl.Val.is_term(v)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk)) -> Makes(own9, gs, h, x, n, Ss.Eval.call(Fl.Val.is_data(v), v, fs), Lg.run(n, Sl.Ins.eval(ea, k), ls, SsQ.Here.state(own9, h), gs)):
  eval.if(own9, gs, Fl.Val.is_data(v), x, fine, n, fs, v, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})

# Once more, with the word of the frames of the call
def Makes.at(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +n: Nat, +v: Nt.Wd, +c: Ss.Call, +r: Nt.Res) -> Data:
  Gc.Alt(Gc.And({n == 0n : Nat}, {r == Nt.Res.more{} : Nt.Res}), Hp.Ex(Nat, p => Gc.And({n == 1n+p : Nat}, Ss9Q0.Is.at(own9, gs, h0, x, c, p, v, r))))

def same.at(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, -x: Ss.Fix, -n: Nat, -v: Nt.Wd, -c: Ss.Call, -r: Nt.Res, -q: Nt.Res, g: {r == q : Nt.Res}, h: Makes.at(own9, gs, h0, x, n, v, c, q)) -> Makes.at(own9, gs, h0, x, n, v, c, r):
  %Equal.sym(Nt.Res, r, q, g) : Makes.at(own9, gs, h0, x, n, v, c, _)
  h

# A FRAME BEFORE THE CALL
def note.makes(+own9: Ow.Own, +gs: Cl.Funs(), +h: Ss.Here, +i: Ss.Here, +x: Ss.Fix, +n: Nat, +w: Nt.Wd, +c: Ss.Call, +r: Nt.Res, +f: Fl.Frame, +fs: List<&2, Fl.Frame>, ef: {S.Call.frames(c) == Con{f, fs} : List<&2, Fl.Frame>}, s0: NwQ.Since(own9, x, h, i), fr: Nw.Fresh(own9, h, w), m: Makes.at(own9, gs, i, x, n, w, c, r)) -> Turns(own9, gs, h, x, n, fs, c, Lg.Log(Nt.Cell.frame{}, w, r)):
  match m:
    case Inl{Tuple{z, q}}:
      Inl{(z, (%Equal.sym(Nt.Res, r, Nt.Res.more{}, q) : {Lg.Log(Nt.Cell.frame{}, w, _) == Nt.Res.more{} : Nt.Res}; {==}))}
    case Inr{Tuple{+p, Tuple{np, Tuple{+o, Tuple{+ws, Tuple{+j, Tuple{Tuple{e, ew}, Tuple{nm, Tuple{q, Tuple{a, Tuple{good, s}}}}}}}}}}}:
      Inr{(p, (np, (o, (ws, (j, (Inr{(w, (Equal.cong(Nt.Res, Nt.Res, z => Lg.Note(z, Ck.Adr(w, 0n)), r, Ln9.Go.leg(p, o, ws, SsQ.Here.state(own9, j)), e), (fr, (ew, (f, ef)))))}, (nm, (q, (a, (good, NwQ.join(own9, x, h, i, j, s0, s)))))))))))}

def goto.at(+own9: Ow.Own, +gs: Cl.Funs(), n: Nat, +x: Ss.Fix, +c: Ss.Call, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, exps: {Nt.State.exps(SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, +i: Nt.Exp, +w: Nt.Wd, exp: {Nt.State.exp(SsQ.Here.state(own9, h), i, ls) == Some{w} : Maybe<&2, Nt.Wd>}, fn: {Nt.Wd.fn(w) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, live: SsQ.Here.tight(own9, x, h), all: SsQ.Here.all(own9, h, Ss.Call.trees(c), ws), good: Ss.T(SgQ.Call.good(own9, c))) -> Makes.at(own9, gs, h, x, n, N.Call.word(c, ws), c, Lg.run(n, Nt.Ins.goto{i, es}, ls, SsQ.Here.state(own9, h), gs)):
  match n:
    case 0n:
      Inl{({==}, {==})}
    case 1n+(+p):
      Inr{(p, ({==}, (Ss.Go.goto{w}, (ws, (h, ((Lr0.run.goto(p, i, es, ls, SsQ.Here.state(own9, h), gs, ws, w, exps, exp), {==}), ((fn, {==}), (live, (all, (good, NwQ.refl(own9, x, h)))))))))))}

def jump.at(+own9: Ow.Own, +gs: Cl.Funs(), n: Nat, +x: Ss.Fix, +c: Ss.Call, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, exps: {Nt.State.exps(SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, suits: Ss.T(Ss.Go.suits(Ss.Go.jump{Ss.Call.fn(c)}, c)), live: SsQ.Here.tight(own9, x, h), all: SsQ.Here.all(own9, h, Ss.Call.trees(c), ws), good: Ss.T(SgQ.Call.good(own9, c))) -> Makes.at(own9, gs, h, x, n, N.Call.word(c, ws), c, Lg.run(n, Nt.Ins.jump{Ss.Call.fn(c), es}, ls, SsQ.Here.state(own9, h), gs)):
  match n:
    case 0n:
      Inl{({==}, {==})}
    case 1n+(+p):
      Inr{(p, ({==}, (Ss.Go.jump{Ss.Call.fn(c)}, (ws, (h, ((Lr0.run.jump(p, Ss.Call.fn(c), es, ls, SsQ.Here.state(own9, h), gs, ws, exps), {==}), (({==}, suits), (live, (all, (good, NwQ.refl(own9, x, h)))))))))))}

def give.at(+own9: Ow.Own, +gs: Cl.Funs(), fs: List<&2, Fl.Frame>, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), term: Ss.T(Tl.Give.term(v, fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk)) -> Makes.at(own9, gs, h, x, n, wk, Ss.Give.call(v, fs), Lg.run(n, Sl.Ins.give(ea, k), ls, SsQ.Here.state(own9, h), gs)):
  match fs:
    case Nil{}:
      goto.at(own9, gs, n, x, Ss.Call.done{v}, [ea, k], ls, h, [Sv.Val.word(v, i), wk], ScQ.exps.con(own9, h, ea, [k], ls, Sv.Val.word(v, i), [wk], g, ScQ.exps.one(own9, h, k, ls, wk, gk)), Nt.Exp.load{k, 0n}, Tl.Frames.head(Nil{}),
        TlQ.frames.head(own9, Nil{}, x, fine, h, live, k, ls, wk, gk, hk), {==}, live, SoQ.all.two(own9, h, Re.Tree.of(v), Re.Frames.tree(Nil{}), Sv.Val.word(v, i), wk, holds, hk), K.and.i(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), SgQ.Frames.good(own9, Nil{}), K.and.i(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), term, good), gf))
    case Con{Fl.Frame{+f, +vs}, +rest}:
      goto.at(own9, gs, n, x, Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{v, vs}, rest}, [ea, k], ls, h, [Sv.Val.word(v, i), wk], ScQ.exps.con(own9, h, ea, [k], ls, Sv.Val.word(v, i), [wk], g, ScQ.exps.one(own9, h, k, ls, wk, gk)), Nt.Exp.load{k, 0n}, Tl.Frames.head(Con{Fl.Frame{f, vs}, rest}),
        TlQ.frames.head(own9, Con{Fl.Frame{f, vs}, rest}, x, fine, h, live, k, ls, wk, gk, hk), {==}, live, SoQ.all.two(own9, h, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, vs}, rest}), Sv.Val.word(v, i), wk, holds, hk),
        K.and.i(Re.Val.is_good(v, Re.Place.value{}) && Re.Val.is_good(vs, Re.Place.held{}), SgQ.Way.good(own9, Fl.Way.frame{}, rest), K.and.i(Re.Val.is_good(v, Re.Place.value{}), Re.Val.is_good(vs, Re.Place.held{}), good, SgQ.vals(own9, vs, rest, gf)),
          SgQ.give(own9, vs, rest, gf)))

def thunk.at(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(Fl.Val.exp{f, vs}, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.exp{f, vs}), Sv.Val.word(Fl.Val.exp{f, vs}, i)), +good: Ss.T(Re.Val.is_good(Fl.Val.exp{f, vs}, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +term: Ss.T(Fl.Val.is_term(Fl.Val.exp{f, vs})), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk)) -> Makes.at(own9, gs, h, x, n, wk, Ss.Call.block{f, Fl.Way.exp{}, vs, fs}, Lg.run(n, Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, ls, SsQ.Here.state(own9, h), gs)):
  +w = Sv.Val.word(Fl.Val.exp{f, vs}, i)
  goto.at(own9, gs, n, x, Ss.Call.block{f, Fl.Way.exp{}, vs, fs}, [ea, k], ls, h, [w, wk], ScQ.exps.con(own9, h, ea, [k], ls, w, [wk], g, ScQ.exps.one(own9, h, k, ls, wk, gk)), Sl.Exp.code(ea), Tl.Held.head(Fl.Val.length(vs), Nt.Wd.exp{f}, f),
    TlQ.exp.code(own9, Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), x, fine, h, live, ea, ls, i, g, holds), Tl.exp.fn(Fl.Val.length(vs), f), live, SoQ.all.two(own9, h, Re.Tree.of(Fl.Val.exp{f, vs}), Re.Frames.tree(fs), w, wk, holds, hk),
    K.and.i(Re.Val.is_good(vs, Re.Place.held{}), SgQ.Frames.good(own9, fs), good, gf))

def eval.exp.at(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(Fl.Val.exp{f, vs}, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.exp{f, vs}), Sv.Val.word(Fl.Val.exp{f, vs}, i)), +good: Ss.T(Re.Val.is_good(Fl.Val.exp{f, vs}, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +term: Ss.T(Fl.Val.is_term(Fl.Val.exp{f, vs})), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk)) -> Makes.at(own9, gs, h, x, n, wk, Ss.Eval.call(False{}, Fl.Val.exp{f, vs}, fs), Lg.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, SsQ.Here.state(own9, h), gs)):
  same.at(own9, gs, h, x, n, wk, Ss.Call.block{f, Fl.Way.exp{}, vs, fs}, Lg.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, SsQ.Here.state(own9, h), gs), Lg.run(n, Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, ls, SsQ.Here.state(own9, h), gs), LtQ0.run.one(own9, n, True{}, Nt.Test.exp{}, ea, Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}, ls, h, gs, Sv.Val.word(Fl.Val.exp{f, vs}, i), g, Sv.test.exp(Fl.Val.exp{f, vs}, i, Nt.Wd.none{}, term)),
    thunk.at(own9, gs, x, fine, n, f, vs, fs, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk))

def eval.rt.at(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +term: Ss.T(Fl.Val.is_term(v)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk)) -> Makes.at(own9, gs, h, x, n, wk, Ss.Call.eval{v, fs}, Lg.run(n, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}, ls, SsQ.Here.state(own9, h), gs)):
  jump.at(own9, gs, n, x, Ss.Call.eval{v, fs}, [ea, k], ls, h, [Sv.Val.word(v, i), wk], ScQ.exps.con(own9, h, ea, [k], ls, Sv.Val.word(v, i), [wk], g, ScQ.exps.one(own9, h, k, ls, wk, gk)), {==}, live, SoQ.all.two(own9, h, Re.Tree.of(v), Re.Frames.tree(fs), Sv.Val.word(v, i), wk, holds, hk),
    K.and.i(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), SgQ.Frames.good(own9, fs), K.and.i(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), term, good), gf))

def eval.other.at(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +term: Ss.T(Fl.Val.is_term(v)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), no: {Sv.Is.exp(v) == False{} : Bool}) -> Makes.at(own9, gs, h, x, n, wk, Ss.Call.eval{v, fs}, Lg.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, SsQ.Here.state(own9, h), gs)):
  same.at(own9, gs, h, x, n, wk, Ss.Call.eval{v, fs}, Lg.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, SsQ.Here.state(own9, h), gs), Lg.run(n, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}, ls, SsQ.Here.state(own9, h), gs), LtQ0.run.one(own9, n, False{}, Nt.Test.exp{}, ea, Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}, ls, h, gs, Sv.Val.word(v, i), g, (%no : {Nt.Test.run(Nt.Test.exp{}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.exp(v, i, Nt.Wd.none{}, term))),
    eval.rt.at(own9, gs, x, fine, n, fs, v, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk))

def eval.not.at(+own9: Ow.Own, +gs: Cl.Funs(), v: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +term: Ss.T(Fl.Val.is_term(v)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk)) -> Makes.at(own9, gs, h, x, n, wk, Ss.Eval.call(False{}, v, fs), Lg.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, SsQ.Here.state(own9, h), gs)):
  match v:
    case Fl.Val.lab{+k1}:
      eval.other.at(own9, gs, x, fine, n, fs, Fl.Val.lab{k1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.rfl{}:
      eval.other.at(own9, gs, x, fine, n, fs, Fl.Val.rfl{}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.opq{}:
      eval.other.at(own9, gs, x, fine, n, fs, Fl.Val.opq{}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.tup{+q1, +a1, +b1}:
      eval.other.at(own9, gs, x, fine, n, fs, Fl.Val.tup{q1, a1, b1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.ctor{+k1, +vs1}:
      eval.other.at(own9, gs, x, fine, n, fs, Fl.Val.ctor{k1, vs1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.nat{+n1}:
      eval.other.at(own9, gs, x, fine, n, fs, Fl.Val.nat{n1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.u32{+u1}:
      eval.other.at(own9, gs, x, fine, n, fs, Fl.Val.u32{u1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.word{+n1, +w1}:
      eval.other.at(own9, gs, x, fine, n, fs, Fl.Val.word{n1, w1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.odd{+k1}:
      eval.other.at(own9, gs, x, fine, n, fs, Fl.Val.odd{k1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.fun{+f1, +vs1}:
      eval.other.at(own9, gs, x, fine, n, fs, Fl.Val.fun{f1, vs1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.exp{+f1, +vs1}:
      eval.exp.at(own9, gs, x, fine, n, f1, vs1, fs, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk)
    case Fl.Val.nil{}:
      eval.other.at(own9, gs, x, fine, n, fs, Fl.Val.nil{}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.con{+a1, +b1}:
      eval.other.at(own9, gs, x, fine, n, fs, Fl.Val.con{a1, b1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})

def eval.if.at(+own9: Ow.Own, +gs: Cl.Funs(), b: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +term: Ss.T(Fl.Val.is_term(v)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +eb: {Fl.Val.is_data(v) == b : Bool}) -> Makes.at(own9, gs, h, x, n, wk, Ss.Eval.call(b, v, fs), Lg.run(n, Sl.Ins.eval(ea, k), ls, SsQ.Here.state(own9, h), gs)):
  match b:
    case True{}:
      same.at(own9, gs, h, x, n, wk, Ss.Give.call(v, fs), Lg.run(n, Sl.Ins.eval(ea, k), ls, SsQ.Here.state(own9, h), gs), Lg.run(n, Sl.Ins.give(ea, k), ls, SsQ.Here.state(own9, h), gs), LtQ0.run.one(own9, n, True{}, Nt.Test.data{}, ea, Sl.Ins.give(ea, k), Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, h, gs, Sv.Val.word(v, i), g, (%eb : {Nt.Test.run(Nt.Test.data{}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(v, i, term, good))),
        give.at(own9, gs, fs, x, fine, n, v, ea, k, ls, h, live, i, g, holds, good, gf, Tl.give.term(v, fs, term), wk, gk, hk))
    case False{}:
      same.at(own9, gs, h, x, n, wk, Ss.Eval.call(False{}, v, fs), Lg.run(n, Sl.Ins.eval(ea, k), ls, SsQ.Here.state(own9, h), gs), Lg.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, SsQ.Here.state(own9, h), gs), LtQ0.run.one(own9, n, False{}, Nt.Test.data{}, ea, Sl.Ins.give(ea, k), Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, h, gs, Sv.Val.word(v, i), g, (%eb : {Nt.Test.run(Nt.Test.data{}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(v, i, term, good))),
        eval.not.at(own9, gs, v, x, fine, n, fs, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk))

def eval.at(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +term: Ss.T(Fl.Val.is_term(v)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk)) -> Makes.at(own9, gs, h, x, n, wk, Ss.Eval.call(Fl.Val.is_data(v), v, fs), Lg.run(n, Sl.Ins.eval(ea, k), ls, SsQ.Here.state(own9, h), gs)):
  eval.if.at(own9, gs, Fl.Val.is_data(v), x, fine, n, fs, v, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})

def app.goto(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +f1: Nt.Fn, +vs1: Fl.Val, +d0: Bool, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Sv.Val.word(Fl.Val.fun{f1, vs1}, i)), +o1: Ss.T(Re.Val.is_good(Fl.Val.fun{f1, vs1}, Re.Place.value{})), +g2: {Nt.State.exp(SsQ.Here.state(own9, h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: SsQ.Here.holds(own9, h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +i0: Nt.Exp, +w0: Nt.Wd, e0: {Nt.State.exp(SsQ.Here.state(own9, h), i0, ls) == Some{w0} : Maybe<&2, Nt.Wd>}, fn: {Nt.Wd.fn(w0) == Some{f1} : Maybe<&2, Nt.Fn>}) ->
  Makes(own9, gs, h, x, n, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Lg.run(n, Nt.Ins.goto{i0, Sl.Call.words(d0, ea, eb, k)}, ls, SsQ.Here.state(own9, h), gs)):
  goto(own9, gs, n, x, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Sl.Call.words(d0, ea, eb, k), ls, h, Tl.Call.ws(d0, Sv.Val.word(Fl.Val.fun{f1, vs1}, i), Sv.Val.word(u, j), wk), TlQ.call.exps(own9, d0, h, ls, ea, eb, k, Sv.Val.word(Fl.Val.fun{f1, vs1}, i), Sv.Val.word(u, j), wk, g1, g2, gk), i0, w0, e0, fn, live,
    TlQ.call.all(own9, d0, h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Re.Tree.of(u), Re.Frames.tree(fs), Sv.Val.word(Fl.Val.fun{f1, vs1}, i), Sv.Val.word(u, j), wk, h1, h2, hk),
    K.and.i(Re.Val.is_good(u, Re.Place.value{}) && Re.Val.is_good(vs1, Re.Place.held{}), SgQ.Frames.good(own9, fs), K.and.i(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(vs1, Re.Place.held{}), o2, o1), gf))

def app.imm.of(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +f1: Nt.Fn, +vs1: Fl.Val, +d0: Bool, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Sv.Val.word(Fl.Val.fun{f1, vs1}, i)), +o1: Ss.T(Re.Val.is_good(Fl.Val.fun{f1, vs1}, Re.Place.value{})), +g2: {Nt.State.exp(SsQ.Here.state(own9, h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: SsQ.Here.holds(own9, h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +g0: Nt.Fn, we: {Nt.Wd.fun{g0} == Sv.Val.word(Fl.Val.fun{f1, vs1}, i) : Nt.Wd}) -> Makes(own9, gs, h, x, n, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Lg.run(n, Nt.Ins.goto{Nt.Exp.imm{Nt.Wd.fun{g0}}, Sl.Call.words(d0, ea, eb, k)}, ls, SsQ.Here.state(own9, h), gs)):
  app.goto(own9, gs, x, n, f1, vs1, d0, fs, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, Nt.Exp.imm{Nt.Wd.fun{g0}}, Nt.Wd.fun{g0}, SeQ.exp.imm(own9, h, Nt.Wd.fun{g0}, ls), Tl.fun.named(Fl.Val.length(vs1), f1, Re.Val.tree(vs1, True{}), i, g0, we))

def app.imm(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +f1: Nt.Fn, +vs1: Fl.Val, +d0: Bool, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Sv.Val.word(Fl.Val.fun{f1, vs1}, i)), +o1: Ss.T(Re.Val.is_good(Fl.Val.fun{f1, vs1}, Re.Place.value{})), +g2: {Nt.State.exp(SsQ.Here.state(own9, h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: SsQ.Here.holds(own9, h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +g0: Nt.Fn, +eq: {ea == Nt.Exp.imm{Nt.Wd.fun{g0}} : Nt.Exp}) -> Makes(own9, gs, h, x, n, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Lg.run(n, Sl.Ins.app(d0, ea, eb, k), ls, SsQ.Here.state(own9, h), gs)):
  %Equal.sym(Nt.Exp, ea, Nt.Exp.imm{Nt.Wd.fun{g0}}, eq) : Makes(own9, gs, h, x, n, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Lg.run(n, Sl.Ins.app(d0, _, eb, k), ls, SsQ.Here.state(own9, h), gs))
  app.imm.of(own9, gs, x, n, f1, vs1, d0, fs, Nt.Exp.imm{Nt.Wd.fun{g0}}, eb, k, ls, h, live, i, j, u, (%eq : {Nt.State.exp(SsQ.Here.state(own9, h), _, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}; g1), h1, o1, g2, h2, o2, gf, wk, gk, hk, g0, TlQ.imm.word(own9, h, ls, Nt.Wd.fun{g0}, Sv.Val.word(Fl.Val.fun{f1, vs1}, i), (%eq : {Nt.State.exp(SsQ.Here.state(own9, h), _, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}; g1)))

def app.fun(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +f1: Nt.Fn, +vs1: Fl.Val, +d0: Bool, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Sv.Val.word(Fl.Val.fun{f1, vs1}, i)), +o1: Ss.T(Re.Val.is_good(Fl.Val.fun{f1, vs1}, Re.Place.value{})), +g2: {Nt.State.exp(SsQ.Here.state(own9, h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: SsQ.Here.holds(own9, h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), view: Vc.App.view(ea, d0, eb, k)) -> Makes(own9, gs, h, x, n, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Lg.run(n, Sl.Ins.app(d0, ea, eb, k), ls, SsQ.Here.state(own9, h), gs)):
  match view:
    case Inl{Tuple{+g0, eq}}:
      app.imm(own9, gs, x, n, f1, vs1, d0, fs, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, g0, eq)
    case Inr{eq}:
      %Equal.sym(Nt.Ins, Sl.Ins.app(d0, ea, eb, k), Vc.App.any(d0, ea, eb, k), eq) : Makes(own9, gs, h, x, n, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Lg.run(n, _, ls, SsQ.Here.state(own9, h), gs))
      same(own9, gs, h, x, n, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Lg.run(n, Vc.App.any(d0, ea, eb, k), ls, SsQ.Here.state(own9, h), gs), Lg.run(n, Nt.Ins.goto{Sl.Exp.code(ea), Sl.Call.words(d0, ea, eb, k)}, ls, SsQ.Here.state(own9, h), gs), LtQ0.run.one(own9, n, True{}, Nt.Test.fun{}, ea, Nt.Ins.goto{Sl.Exp.code(ea), Sl.Call.words(d0, ea, eb, k)}, Sl.Ins.stuck(), ls, h, gs, Sv.Val.word(Fl.Val.fun{f1, vs1}, i), g1, Sv.test.fun(Fl.Val.fun{f1, vs1}, i, Nt.Wd.none{}, {==})),
        app.goto(own9, gs, x, n, f1, vs1, d0, fs, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, Sl.Exp.code(ea), Tl.Held.head(Fl.Val.length(vs1), Nt.Wd.fun{f1}, f1), TlQ.fun.code(own9, Fl.Val.length(vs1), f1, Re.Val.tree(vs1, True{}), x, fine, h, live, ea, ls, i, g1, h1), Tl.fun.fn(Fl.Val.length(vs1), f1)))

def app.not(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +v: Fl.Val, +d0: Bool, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +i: Sv.Ad, +g1: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +term: Ss.T(Fl.Val.is_term(v)), +no: {Sv.Is.fun(v) == False{} : Bool}, view: Vc.App.view(ea, d0, eb, k)) -> {Lg.run(n, Sl.Ins.app(d0, ea, eb, k), ls, SsQ.Here.state(own9, h), gs) == Leg.done(Nt.Status.none(), SsQ.Here.state(own9, h)) : Nt.Res}:
  match view:
    case Inl{Tuple{+g0, +eq}}:
      K.ff({Lg.run(n, Sl.Ins.app(d0, ea, eb, k), ls, SsQ.Here.state(own9, h), gs) == Leg.done(Nt.Status.none(), SsQ.Here.state(own9, h)) : Nt.Res}, (%no : {_ == True{} : Bool}; K.some.inj(Bool, Sv.Is.fun(v), True{}, (%Sv.test.fun(v, i, Nt.Wd.none{}, term) : {_ == Some{True{}} : Maybe<&2, Bool>};
        %TlQ.imm.word(own9, h, ls, Nt.Wd.fun{g0}, Sv.Val.word(v, i), (%eq : {Nt.State.exp(SsQ.Here.state(own9, h), _, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}; g1)) : {Nt.Test.run(Nt.Test.fun{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}))))
    case Inr{eq}:
      %Equal.sym(Nt.Ins, Sl.Ins.app(d0, ea, eb, k), Vc.App.any(d0, ea, eb, k), eq) : {Lg.run(n, _, ls, SsQ.Here.state(own9, h), gs) == Leg.done(Nt.Status.none(), SsQ.Here.state(own9, h)) : Nt.Res}
      Equal.trans(Nt.Res, Lg.run(n, Vc.App.any(d0, ea, eb, k), ls, SsQ.Here.state(own9, h), gs), Lg.run(n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), gs), Leg.done(Nt.Status.none(), SsQ.Here.state(own9, h)),
        LtQ0.run.one(own9, n, False{}, Nt.Test.fun{}, ea, Nt.Ins.goto{Sl.Exp.code(ea), Sl.Call.words(d0, ea, eb, k)}, Sl.Ins.stuck(), ls, h, gs, Sv.Val.word(v, i), g1, (%no : {Nt.Test.run(Nt.Test.fun{}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.fun(v, i, Nt.Wd.none{}, term))), LtQ0.stuck.run(own9, n, ls, h, gs))

def Applied(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, v: Fl.Val, +x: Ss.Fix, +n: Nat, +d0: Bool, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +r: Nt.Res, +s: Nt.State) -> Data:
  match v:
    case Fl.Val.fun{+g, +vs}:
      Makes(own9, gs, h0, x, n, Ss.Call.block{g, Fl.Way.fun{d0}, Fl.Val.con{u, vs}, fs}, r)
    case _:
      {r == Leg.done(Nt.Status.none(), s) : Nt.Res}

def app(+own9: Ow.Own, +gs: Cl.Funs(), v: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +d0: Bool, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g2: {Nt.State.exp(SsQ.Here.state(own9, h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: SsQ.Here.holds(own9, h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v))) -> Applied(own9, gs, h, v, x, n, d0, u, fs, Lg.run(n, Sl.Ins.app(d0, ea, eb, k), ls, SsQ.Here.state(own9, h), gs), SsQ.Here.state(own9, h)):
  match v:
    case Fl.Val.lab{+k1}:
      app.not(own9, gs, x, n, Fl.Val.lab{k1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.rfl{}:
      app.not(own9, gs, x, n, Fl.Val.rfl{}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.opq{}:
      app.not(own9, gs, x, n, Fl.Val.opq{}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.tup{+q1, +a1, +b1}:
      app.not(own9, gs, x, n, Fl.Val.tup{q1, a1, b1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.ctor{+k1, +vs1}:
      app.not(own9, gs, x, n, Fl.Val.ctor{k1, vs1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.nat{+n1}:
      app.not(own9, gs, x, n, Fl.Val.nat{n1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.u32{+u1}:
      app.not(own9, gs, x, n, Fl.Val.u32{u1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.word{+n1, +w1}:
      app.not(own9, gs, x, n, Fl.Val.word{n1, w1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.odd{+k1}:
      app.not(own9, gs, x, n, Fl.Val.odd{k1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.fun{+f1, +vs1}:
      app.fun(own9, gs, x, fine, n, f1, vs1, d0, fs, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.exp{+f1, +vs1}:
      app.not(own9, gs, x, n, Fl.Val.exp{f1, vs1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.nil{}:
      app.not(own9, gs, x, n, Fl.Val.nil{}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.con{+a1, +b1}:
      app.not(own9, gs, x, n, Fl.Val.con{a1, b1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
