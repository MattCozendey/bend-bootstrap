# sim_makes.bend of Compiler/Select/proofs, for each list gs of functions that has those of fine.bend. Made by a script

import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/valid_code.bend as Vc
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Select/proofs/sim_env.bend as Se
import ../../../../../Compiler/Select/proofs/sim_test.bend as St
import ../../../../../Compiler/Select/proofs/sim_call.bend as Sc
import ../../../../../Compiler/Select/proofs/sim_op.bend as So
import ../../../../../Compiler/Select/proofs/sim_tail.bend as Tl
import ./sim_spec.bend as Ss9
import ./since.bend as Nw
import ../closed.bend as Cl

def Makes(+gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +n: Nat, +c: Ss.Call, +r: Nt.Res) -> Data:
  Gc.Alt(Gc.And({n == 0n : Nat}, {r == Nt.Res.more{} : Nt.Res}), Hp.Ex(Nat, p => Gc.And({n == 1n+p : Nat}, Ss9.Is.call(gs, h0, x, c, p, r))))

def same(+gs: Cl.Funs(), +h0: Ss.Here, -x: Ss.Fix, -n: Nat, -c: Ss.Call, -r: Nt.Res, -q: Nt.Res, g: {r == q : Nt.Res}, h: Makes(gs, h0, x, n, c, q)) -> Makes(gs, h0, x, n, c, r):
  %Equal.sym(Nt.Res, r, q, g) : Makes(gs, h0, x, n, c, _)
  h

def goto(+gs: Cl.Funs(), n: Nat, +x: Ss.Fix, +c: Ss.Call, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, +i: Nt.Exp, +w: Nt.Wd, exp: {Nt.State.exp(Ss.Here.state(h), i, ls) == Some{w} : Maybe<&2, Nt.Wd>}, fn: {Nt.Wd.fn(w) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, live: Ss.Here.tight(x, h), all: Ss.Here.all(h, Ss.Call.trees(c), ws), good: Ss.T(Ss.Call.is_good(c))) -> Makes(gs, h, x, n, c, Nt.Ins.run(n, Nt.Ins.goto{i, es}, ls, Ss.Here.state(h), gs)):
  match n:
    case 0n:
      Inl{({==}, {==})}
    case 1n+(+p):
      Inr{(p, ({==}, (Ss.Go.goto{w}, (ws, (h, (Sr.run.goto(p, i, es, ls, Ss.Here.state(h), gs, ws, w, exps, exp), ((fn, {==}), (live, (all, (good, Nw.refl(x, h)))))))))))}

def jump(+gs: Cl.Funs(), n: Nat, +x: Ss.Fix, +c: Ss.Call, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, suits: Ss.T(Ss.Go.suits(Ss.Go.jump{Ss.Call.fn(c)}, c)), live: Ss.Here.tight(x, h), all: Ss.Here.all(h, Ss.Call.trees(c), ws), good: Ss.T(Ss.Call.is_good(c))) -> Makes(gs, h, x, n, c, Nt.Ins.run(n, Nt.Ins.jump{Ss.Call.fn(c), es}, ls, Ss.Here.state(h), gs)):
  match n:
    case 0n:
      Inl{({==}, {==})}
    case 1n+(+p):
      Inr{(p, ({==}, (Ss.Go.jump{Ss.Call.fn(c)}, (ws, (h, (Sr.run.jump(p, Ss.Call.fn(c), es, ls, Ss.Here.state(h), gs, ws, exps), (({==}, suits), (live, (all, (good, Nw.refl(x, h)))))))))))}

def give(+gs: Cl.Funs(), fs: List<&2, Fl.Frame>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), term: Ss.T(Tl.Give.term(v, fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk)) -> Makes(gs, h, x, n, Ss.Give.call(v, fs), Nt.Ins.run(n, Sl.Ins.give(ea, k), ls, Ss.Here.state(h), gs)):
  match fs:
    case Nil{}:
      goto(gs, n, x, Ss.Call.done{v}, [ea, k], ls, h, [Sv.Val.word(v, i), wk], Sc.exps.con(h, ea, [k], ls, Sv.Val.word(v, i), [wk], g, Sc.exps.one(h, k, ls, wk, gk)), Nt.Exp.load{k, 0n}, Tl.Frames.head(Nil{}),
        Tl.frames.head(Nil{}, x, fine, h, live, k, ls, wk, gk, hk), {==}, live, So.all.two(h, Re.Tree.of(v), Re.Frames.tree(Nil{}), Sv.Val.word(v, i), wk, holds, hk), K.and.i(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), term, good))
    case Con{Fl.Frame{+f, +vs}, +rest}:
      goto(gs, n, x, Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{v, vs}, rest}, [ea, k], ls, h, [Sv.Val.word(v, i), wk], Sc.exps.con(h, ea, [k], ls, Sv.Val.word(v, i), [wk], g, Sc.exps.one(h, k, ls, wk, gk)), Nt.Exp.load{k, 0n}, Tl.Frames.head(Con{Fl.Frame{f, vs}, rest}),
        Tl.frames.head(Con{Fl.Frame{f, vs}, rest}, x, fine, h, live, k, ls, wk, gk, hk), {==}, live, So.all.two(h, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, vs}, rest}), Sv.Val.word(v, i), wk, holds, hk),
        K.and.i(Re.Val.is_good(v, Re.Place.value{}) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(rest), K.and.i(Re.Val.is_good(v, Re.Place.value{}), Re.Val.is_good(vs, Re.Place.held{}), good, K.and.l(Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(rest), gf)),
          K.and.r(Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(rest), gf)))

def thunk(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(Fl.Val.exp{f, vs}, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.exp{f, vs}), Sv.Val.word(Fl.Val.exp{f, vs}, i)), +good: Ss.T(Re.Val.is_good(Fl.Val.exp{f, vs}, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +term: Ss.T(Fl.Val.is_term(Fl.Val.exp{f, vs})), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk)) -> Makes(gs, h, x, n, Ss.Call.block{f, Fl.Way.exp{}, vs, fs}, Nt.Ins.run(n, Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, ls, Ss.Here.state(h), gs)):
  +w = Sv.Val.word(Fl.Val.exp{f, vs}, i)
  goto(gs, n, x, Ss.Call.block{f, Fl.Way.exp{}, vs, fs}, [ea, k], ls, h, [w, wk], Sc.exps.con(h, ea, [k], ls, w, [wk], g, Sc.exps.one(h, k, ls, wk, gk)), Sl.Exp.code(ea), Tl.Held.head(Fl.Val.length(vs), Nt.Wd.exp{f}, f),
    Tl.exp.code(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), x, fine, h, live, ea, ls, i, g, holds), Tl.exp.fn(Fl.Val.length(vs), f), live, So.all.two(h, Re.Tree.of(Fl.Val.exp{f, vs}), Re.Frames.tree(fs), w, wk, holds, hk),
    K.and.i(Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good, gf))

def eval.exp(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(Fl.Val.exp{f, vs}, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.exp{f, vs}), Sv.Val.word(Fl.Val.exp{f, vs}, i)), +good: Ss.T(Re.Val.is_good(Fl.Val.exp{f, vs}, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +term: Ss.T(Fl.Val.is_term(Fl.Val.exp{f, vs})), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk)) -> Makes(gs, h, x, n, Ss.Eval.call(False{}, Fl.Val.exp{f, vs}, fs), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, Ss.Here.state(h), gs)):
  same(gs, h, x, n, Ss.Call.block{f, Fl.Way.exp{}, vs, fs}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, Ss.Here.state(h), gs), Nt.Ins.run(n, Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, ls, Ss.Here.state(h), gs), St.run.one(n, True{}, Nt.Test.exp{}, ea, Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}, ls, h, gs, Sv.Val.word(Fl.Val.exp{f, vs}, i), g, Sv.test.exp(Fl.Val.exp{f, vs}, i, Nt.Wd.none{}, term)),
    thunk(gs, x, fine, n, f, vs, fs, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk))

def eval.rt(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +term: Ss.T(Fl.Val.is_term(v)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk)) -> Makes(gs, h, x, n, Ss.Call.eval{v, fs}, Nt.Ins.run(n, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}, ls, Ss.Here.state(h), gs)):
  jump(gs, n, x, Ss.Call.eval{v, fs}, [ea, k], ls, h, [Sv.Val.word(v, i), wk], Sc.exps.con(h, ea, [k], ls, Sv.Val.word(v, i), [wk], g, Sc.exps.one(h, k, ls, wk, gk)), {==}, live, So.all.two(h, Re.Tree.of(v), Re.Frames.tree(fs), Sv.Val.word(v, i), wk, holds, hk),
    K.and.i(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Re.Frames.are_good(fs), K.and.i(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), term, good), gf))

def eval.other(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +term: Ss.T(Fl.Val.is_term(v)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), no: {Sv.Is.exp(v) == False{} : Bool}) -> Makes(gs, h, x, n, Ss.Call.eval{v, fs}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, Ss.Here.state(h), gs)):
  same(gs, h, x, n, Ss.Call.eval{v, fs}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, Ss.Here.state(h), gs), Nt.Ins.run(n, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}, ls, Ss.Here.state(h), gs), St.run.one(n, False{}, Nt.Test.exp{}, ea, Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}, ls, h, gs, Sv.Val.word(v, i), g, (%no : {Nt.Test.run(Nt.Test.exp{}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.exp(v, i, Nt.Wd.none{}, term))),
    eval.rt(gs, x, fine, n, fs, v, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk))

def eval.not(+gs: Cl.Funs(), v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +term: Ss.T(Fl.Val.is_term(v)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk)) -> Makes(gs, h, x, n, Ss.Eval.call(False{}, v, fs), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, Ss.Here.state(h), gs)):
  match v:
    case Fl.Val.lab{+k1}:
      eval.other(gs, x, fine, n, fs, Fl.Val.lab{k1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.rfl{}:
      eval.other(gs, x, fine, n, fs, Fl.Val.rfl{}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.opq{}:
      eval.other(gs, x, fine, n, fs, Fl.Val.opq{}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.tup{+q1, +a1, +b1}:
      eval.other(gs, x, fine, n, fs, Fl.Val.tup{q1, a1, b1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.ctor{+k1, +vs1}:
      eval.other(gs, x, fine, n, fs, Fl.Val.ctor{k1, vs1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.nat{+n1}:
      eval.other(gs, x, fine, n, fs, Fl.Val.nat{n1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.u32{+u1}:
      eval.other(gs, x, fine, n, fs, Fl.Val.u32{u1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.word{+n1, +w1}:
      eval.other(gs, x, fine, n, fs, Fl.Val.word{n1, w1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.odd{+k1}:
      eval.other(gs, x, fine, n, fs, Fl.Val.odd{k1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.fun{+f1, +vs1}:
      eval.other(gs, x, fine, n, fs, Fl.Val.fun{f1, vs1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.exp{+f1, +vs1}:
      eval.exp(gs, x, fine, n, f1, vs1, fs, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk)
    case Fl.Val.nil{}:
      eval.other(gs, x, fine, n, fs, Fl.Val.nil{}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})
    case Fl.Val.con{+a1, +b1}:
      eval.other(gs, x, fine, n, fs, Fl.Val.con{a1, b1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})

def eval.if(+gs: Cl.Funs(), b: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +term: Ss.T(Fl.Val.is_term(v)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +eb: {Fl.Val.is_data(v) == b : Bool}) -> Makes(gs, h, x, n, Ss.Eval.call(b, v, fs), Nt.Ins.run(n, Sl.Ins.eval(ea, k), ls, Ss.Here.state(h), gs)):
  match b:
    case True{}:
      same(gs, h, x, n, Ss.Give.call(v, fs), Nt.Ins.run(n, Sl.Ins.eval(ea, k), ls, Ss.Here.state(h), gs), Nt.Ins.run(n, Sl.Ins.give(ea, k), ls, Ss.Here.state(h), gs), St.run.one(n, True{}, Nt.Test.data{}, ea, Sl.Ins.give(ea, k), Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, h, gs, Sv.Val.word(v, i), g, (%eb : {Nt.Test.run(Nt.Test.data{}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(v, i, term, good))),
        give(gs, fs, x, fine, n, v, ea, k, ls, h, live, i, g, holds, good, gf, Tl.give.term(v, fs, term), wk, gk, hk))
    case False{}:
      same(gs, h, x, n, Ss.Eval.call(False{}, v, fs), Nt.Ins.run(n, Sl.Ins.eval(ea, k), ls, Ss.Here.state(h), gs), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, Ss.Here.state(h), gs), St.run.one(n, False{}, Nt.Test.data{}, ea, Sl.Ins.give(ea, k), Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, h, gs, Sv.Val.word(v, i), g, (%eb : {Nt.Test.run(Nt.Test.data{}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(v, i, term, good))),
        eval.not(gs, v, x, fine, n, fs, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk))

def eval(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +term: Ss.T(Fl.Val.is_term(v)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk)) -> Makes(gs, h, x, n, Ss.Eval.call(Fl.Val.is_data(v), v, fs), Nt.Ins.run(n, Sl.Ins.eval(ea, k), ls, Ss.Here.state(h), gs)):
  eval.if(gs, Fl.Val.is_data(v), x, fine, n, fs, v, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==})

def app.goto(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +f1: Nt.Fn, +vs1: Fl.Val, +d0: Bool, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Sv.Val.word(Fl.Val.fun{f1, vs1}, i)), +o1: Ss.T(Re.Val.is_good(Fl.Val.fun{f1, vs1}, Re.Place.value{})), +g2: {Nt.State.exp(Ss.Here.state(h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +i0: Nt.Exp, +w0: Nt.Wd, e0: {Nt.State.exp(Ss.Here.state(h), i0, ls) == Some{w0} : Maybe<&2, Nt.Wd>}, fn: {Nt.Wd.fn(w0) == Some{f1} : Maybe<&2, Nt.Fn>}) ->
  Makes(gs, h, x, n, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Nt.Ins.run(n, Nt.Ins.goto{i0, Sl.Call.words(d0, ea, eb, k)}, ls, Ss.Here.state(h), gs)):
  goto(gs, n, x, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Sl.Call.words(d0, ea, eb, k), ls, h, Tl.Call.ws(d0, Sv.Val.word(Fl.Val.fun{f1, vs1}, i), Sv.Val.word(u, j), wk), Tl.call.exps(d0, h, ls, ea, eb, k, Sv.Val.word(Fl.Val.fun{f1, vs1}, i), Sv.Val.word(u, j), wk, g1, g2, gk), i0, w0, e0, fn, live,
    Tl.call.all(d0, h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Re.Tree.of(u), Re.Frames.tree(fs), Sv.Val.word(Fl.Val.fun{f1, vs1}, i), Sv.Val.word(u, j), wk, h1, h2, hk),
    K.and.i(Re.Val.is_good(u, Re.Place.value{}) && Re.Val.is_good(vs1, Re.Place.held{}), Re.Frames.are_good(fs), K.and.i(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(vs1, Re.Place.held{}), o2, o1), gf))

def app.imm.of(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +f1: Nt.Fn, +vs1: Fl.Val, +d0: Bool, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Sv.Val.word(Fl.Val.fun{f1, vs1}, i)), +o1: Ss.T(Re.Val.is_good(Fl.Val.fun{f1, vs1}, Re.Place.value{})), +g2: {Nt.State.exp(Ss.Here.state(h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +g0: Nt.Fn, we: {Nt.Wd.fun{g0} == Sv.Val.word(Fl.Val.fun{f1, vs1}, i) : Nt.Wd}) -> Makes(gs, h, x, n, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Nt.Ins.run(n, Nt.Ins.goto{Nt.Exp.imm{Nt.Wd.fun{g0}}, Sl.Call.words(d0, ea, eb, k)}, ls, Ss.Here.state(h), gs)):
  app.goto(gs, x, n, f1, vs1, d0, fs, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, Nt.Exp.imm{Nt.Wd.fun{g0}}, Nt.Wd.fun{g0}, Se.exp.imm(h, Nt.Wd.fun{g0}, ls), Tl.fun.named(Fl.Val.length(vs1), f1, Re.Val.tree(vs1, True{}), i, g0, we))

def app.imm(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +f1: Nt.Fn, +vs1: Fl.Val, +d0: Bool, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Sv.Val.word(Fl.Val.fun{f1, vs1}, i)), +o1: Ss.T(Re.Val.is_good(Fl.Val.fun{f1, vs1}, Re.Place.value{})), +g2: {Nt.State.exp(Ss.Here.state(h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +g0: Nt.Fn, +eq: {ea == Nt.Exp.imm{Nt.Wd.fun{g0}} : Nt.Exp}) -> Makes(gs, h, x, n, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Nt.Ins.run(n, Sl.Ins.app(d0, ea, eb, k), ls, Ss.Here.state(h), gs)):
  %Equal.sym(Nt.Exp, ea, Nt.Exp.imm{Nt.Wd.fun{g0}}, eq) : Makes(gs, h, x, n, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Nt.Ins.run(n, Sl.Ins.app(d0, _, eb, k), ls, Ss.Here.state(h), gs))
  app.imm.of(gs, x, n, f1, vs1, d0, fs, Nt.Exp.imm{Nt.Wd.fun{g0}}, eb, k, ls, h, live, i, j, u, (%eq : {Nt.State.exp(Ss.Here.state(h), _, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}; g1), h1, o1, g2, h2, o2, gf, wk, gk, hk, g0, Tl.imm.word(h, ls, Nt.Wd.fun{g0}, Sv.Val.word(Fl.Val.fun{f1, vs1}, i), (%eq : {Nt.State.exp(Ss.Here.state(h), _, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}; g1)))

def app.fun(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f1: Nt.Fn, +vs1: Fl.Val, +d0: Bool, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Sv.Val.word(Fl.Val.fun{f1, vs1}, i)), +o1: Ss.T(Re.Val.is_good(Fl.Val.fun{f1, vs1}, Re.Place.value{})), +g2: {Nt.State.exp(Ss.Here.state(h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), view: Vc.App.view(ea, d0, eb, k)) -> Makes(gs, h, x, n, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Nt.Ins.run(n, Sl.Ins.app(d0, ea, eb, k), ls, Ss.Here.state(h), gs)):
  match view:
    case Inl{Tuple{+g0, eq}}:
      app.imm(gs, x, n, f1, vs1, d0, fs, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, g0, eq)
    case Inr{eq}:
      %Equal.sym(Nt.Ins, Sl.Ins.app(d0, ea, eb, k), Vc.App.any(d0, ea, eb, k), eq) : Makes(gs, h, x, n, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Nt.Ins.run(n, _, ls, Ss.Here.state(h), gs))
      same(gs, h, x, n, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Nt.Ins.run(n, Vc.App.any(d0, ea, eb, k), ls, Ss.Here.state(h), gs), Nt.Ins.run(n, Nt.Ins.goto{Sl.Exp.code(ea), Sl.Call.words(d0, ea, eb, k)}, ls, Ss.Here.state(h), gs), St.run.one(n, True{}, Nt.Test.fun{}, ea, Nt.Ins.goto{Sl.Exp.code(ea), Sl.Call.words(d0, ea, eb, k)}, Sl.Ins.stuck(), ls, h, gs, Sv.Val.word(Fl.Val.fun{f1, vs1}, i), g1, Sv.test.fun(Fl.Val.fun{f1, vs1}, i, Nt.Wd.none{}, {==})),
        app.goto(gs, x, n, f1, vs1, d0, fs, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, Sl.Exp.code(ea), Tl.Held.head(Fl.Val.length(vs1), Nt.Wd.fun{f1}, f1), Tl.fun.code(Fl.Val.length(vs1), f1, Re.Val.tree(vs1, True{}), x, fine, h, live, ea, ls, i, g1, h1), Tl.fun.fn(Fl.Val.length(vs1), f1)))

def app.not(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +v: Fl.Val, +d0: Bool, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +i: Sv.Ad, +g1: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +term: Ss.T(Fl.Val.is_term(v)), +no: {Sv.Is.fun(v) == False{} : Bool}, view: Vc.App.view(ea, d0, eb, k)) -> {Nt.Ins.run(n, Sl.Ins.app(d0, ea, eb, k), ls, Ss.Here.state(h), gs) == Nt.Res.ret{Nt.Status.none(), Ss.Here.state(h)} : Nt.Res}:
  match view:
    case Inl{Tuple{+g0, +eq}}:
      K.ff({Nt.Ins.run(n, Sl.Ins.app(d0, ea, eb, k), ls, Ss.Here.state(h), gs) == Nt.Res.ret{Nt.Status.none(), Ss.Here.state(h)} : Nt.Res}, (%no : {_ == True{} : Bool}; K.some.inj(Bool, Sv.Is.fun(v), True{}, (%Sv.test.fun(v, i, Nt.Wd.none{}, term) : {_ == Some{True{}} : Maybe<&2, Bool>};
        %Tl.imm.word(h, ls, Nt.Wd.fun{g0}, Sv.Val.word(v, i), (%eq : {Nt.State.exp(Ss.Here.state(h), _, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}; g1)) : {Nt.Test.run(Nt.Test.fun{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}))))
    case Inr{eq}:
      %Equal.sym(Nt.Ins, Sl.Ins.app(d0, ea, eb, k), Vc.App.any(d0, ea, eb, k), eq) : {Nt.Ins.run(n, _, ls, Ss.Here.state(h), gs) == Nt.Res.ret{Nt.Status.none(), Ss.Here.state(h)} : Nt.Res}
      Equal.trans(Nt.Res, Nt.Ins.run(n, Vc.App.any(d0, ea, eb, k), ls, Ss.Here.state(h), gs), Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), gs), Nt.Res.ret{Nt.Status.none(), Ss.Here.state(h)},
        St.run.one(n, False{}, Nt.Test.fun{}, ea, Nt.Ins.goto{Sl.Exp.code(ea), Sl.Call.words(d0, ea, eb, k)}, Sl.Ins.stuck(), ls, h, gs, Sv.Val.word(v, i), g1, (%no : {Nt.Test.run(Nt.Test.fun{}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.fun(v, i, Nt.Wd.none{}, term))), St.stuck.run(n, ls, h, gs))

def Applied(+gs: Cl.Funs(), +h0: Ss.Here, v: Fl.Val, +x: Ss.Fix, +n: Nat, +d0: Bool, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +r: Nt.Res, +s: Nt.State) -> Data:
  match v:
    case Fl.Val.fun{+g, +vs}:
      Makes(gs, h0, x, n, Ss.Call.block{g, Fl.Way.fun{d0}, Fl.Val.con{u, vs}, fs}, r)
    case _:
      {r == Nt.Res.ret{Nt.Status.none(), s} : Nt.Res}

def app(+gs: Cl.Funs(), v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +d0: Bool, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g2: {Nt.State.exp(Ss.Here.state(h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v))) -> Applied(gs, h, v, x, n, d0, u, fs, Nt.Ins.run(n, Sl.Ins.app(d0, ea, eb, k), ls, Ss.Here.state(h), gs), Ss.Here.state(h)):
  match v:
    case Fl.Val.lab{+k1}:
      app.not(gs, x, n, Fl.Val.lab{k1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.rfl{}:
      app.not(gs, x, n, Fl.Val.rfl{}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.opq{}:
      app.not(gs, x, n, Fl.Val.opq{}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.tup{+q1, +a1, +b1}:
      app.not(gs, x, n, Fl.Val.tup{q1, a1, b1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.ctor{+k1, +vs1}:
      app.not(gs, x, n, Fl.Val.ctor{k1, vs1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.nat{+n1}:
      app.not(gs, x, n, Fl.Val.nat{n1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.u32{+u1}:
      app.not(gs, x, n, Fl.Val.u32{u1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.word{+n1, +w1}:
      app.not(gs, x, n, Fl.Val.word{n1, w1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.odd{+k1}:
      app.not(gs, x, n, Fl.Val.odd{k1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.fun{+f1, +vs1}:
      app.fun(gs, x, fine, n, f1, vs1, d0, fs, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.exp{+f1, +vs1}:
      app.not(gs, x, n, Fl.Val.exp{f1, vs1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.nil{}:
      app.not(gs, x, n, Fl.Val.nil{}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.con{+a1, +b1}:
      app.not(gs, x, n, Fl.Val.con{a1, b1}, d0, ea, eb, k, ls, h, i, g1, term, {==}, Vc.app.view(ea, d0, eb, k))
