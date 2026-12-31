# roles: a code with a hole, and any short code in it
# ===================================================
#
# walk of code_hole.bend has the code that gives a local in the hole. When the run gives v, it can not say if the hole was reached. Here the
# short code d is free, and what it does at the hole comes back with its state. So d can be a code that only an address goes through.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../Compiler/Runtime/proofs/gc_steps.bend as Sg
import ../../../../Compiler/Runtime/proofs/gc_locals.bend as Lo
import ./collect_mid.bend as Cm
import ./code_hole.bend as Ho

def Ws() -> Data:
  List<&2, Nt.Wd>

# The run r of 1 + q steps comes short, where big steps are enough. Or it gave v. Or the code c in the hole goes on in a state t, where the short
# code d ends with res: its locals are ls and k more
def Way(+q: Nat, +big: Nat, +v: Nt.Wd, +c: Nt.Ins, +d: Nt.Ins, +res: Nt.Res, +fs: Ho.Fs(), +ls: Ws(), +k: Nat, +r: Nt.Res) -> Data:
  Sp.Alt(Sp.And({r == Nt.Res.more{} : Nt.Res}, Sp.Lt(q, big)), Sp.Alt(Hp.Ex(Nt.State, t => Sp.And({res == Nt.Res.ret{v, t} : Nt.Res}, {r == res : Nt.Res})),
    Hp.Ex(Ws(), ls2 => Hp.Ex(Nt.State, t => Sp.And({r == Nt.Ins.run(1n+q, c, ls2, t, fs) : Nt.Res}, Sp.And(D.Does(d, big, ls2, t, fs, res),
      Sp.And({Nv.Wds.length(ls2) == Nat.add(k, Nv.Wds.length(ls)) : Nat}, Hp.Ex(Ws(), xs => {ls2 == Lo.app(ls, xs) : Ws()}))))))))

def way.back(+q: Nat, +big: Nat, +v: Nt.Wd, +c: Nt.Ins, +d: Nt.Ins, +res: Nt.Res, +fs: Ho.Fs(), +ls: Ws(), +k: Nat, +r: Nt.Res, +r0: Nt.Res, e: {r0 == r : Nt.Res}, h: Way(q, big, v, c, d, res, fs, ls, k, r)) -> Way(q, big, v, c, d, res, fs, ls, k, r0):
  %Equal.sym(Nt.Res, r0, r, e) : Way(q, big, v, c, d, res, fs, ls, k, _)
  h

# with one local less at the start
def way.snoc(+q: Nat, +big: Nat, +v: Nt.Wd, +c: Nt.Ins, +d: Nt.Ins, +res: Nt.Res, +fs: Ho.Fs(), +ls: Ws(), +u: Nt.Wd, +k: Nat, +r: Nt.Res, h: Way(q, big, v, c, d, res, fs, Nt.Wds.snoc(ls, u), k, r)) -> Way(q, big, v, c, d, res, fs, ls, 1n+k, r):
  match h:
    case Inl{short}:
      Inl{short}
    case Inr{Inl{gave}}:
      Inr{Inl{gave}}
    case Inr{Inr{Tuple{+ls2, Tuple{+t, Tuple{run, Tuple{does, Tuple{len, Tuple{+xs, e}}}}}}}}:
      Inr{Inr{(ls2, (t, (run, (does, (Equal.trans(Nat, Nv.Wds.length(ls2), Nat.add(k, Nv.Wds.length(Nt.Wds.snoc(ls, u))), 1n+Nat.add(k, Nv.Wds.length(ls)), len,
        (%Equal.sym(Nat, Nv.Wds.length(Nt.Wds.snoc(ls, u)), 1n+Nv.Wds.length(ls), Cm.len.snoc(ls, u)) : {Nat.add(k, _) == 1n+Nat.add(k, Nv.Wds.length(ls)) : Nat}; K.add.succ(k, Nv.Wds.length(ls)))),
          (Con{u, xs}, Equal.trans(Ws(), ls2, Lo.app(Nt.Wds.snoc(ls, u), xs), Lo.app(ls, Con{u, xs}), e, Ho.app.snoc(ls, u, xs))))))))}}

# it gave v
def walk.gave(+big: Nat, +q: Nat, +v: Nt.Wd, +c: Nt.Ins, +d: Nt.Ins, +res: Nt.Res, +fs: Ho.Fs(), +ls: Ws(), +k: Nat, +s: Nt.State, +u: Nt.Wd, +at: {Nt.State.exp(s, Nt.Exp.imm{v}, ls) == Some{u} : Maybe<&2, Nt.Wd>}, +e: {Nt.Res.ret{u, s} == res : Nt.Res}) ->
  Way(q, big, v, c, d, res, fs, ls, k, Nt.Ins.run(1n+q, Rt.Ret(v), ls, s, fs)):
  +uv = {Ho.some.inj(v, u, Equal.trans(Maybe<&2, Nt.Wd>, Some{v}, Nt.State.exp(s, Nt.Exp.imm{v}, ls), Some{u}, Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(s, Nt.Exp.imm{v}, ls), Some{v}, Ho.imm.at(s, v, ls)), at)) : {v == u : Nt.Wd}}
  Inr{Inl{(s, ((%Equal.sym(Nt.Wd, v, u, uv) : {res == Nt.Res.ret{_, s} : Nt.Res}; Equal.sym(Nt.Res, Nt.Res.ret{u, s}, res, e)),
    D.word.to(Nt.State.exp(s, Nt.Exp.imm{v}, ls), u, w => Nt.Res.ret{w, s}, res, at, e)))}}

# a call with fewer steps
def walk.call(+big: Nat, +q: Nat, +v: Nt.Wd, +c: Nt.Ins, +d: Nt.Ins, +res: Nt.Res, +fs: Ho.Fs(), +ls: Ws(), +k: Nat, +s: Nt.State, +u: Nat, +es: List<&2, Nt.Exp>, +i: Nt.Ins, +ws: Ws(), +w1: Nt.Wd, +t1: Nt.State,
  +e: {Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, l: Sg.Later(q, big, Sp.Fn.run(q, Nt.Fn.rt{u}, ws, s, fs), Nt.Res.ret{w1, t1}), h: Way(q, big, v, c, d, res, fs, Nt.Wds.snoc(ls, w1), k, Nt.Ins.run(1n+q, i, Nt.Wds.snoc(ls, w1), t1, fs))) ->
  Way(q, big, v, c, d, res, fs, ls, 1n+k, Nt.Ins.run(1n+q, Nt.Ins.call{u, es, i}, ls, s, fs)):
  match l:
    case Inl{+g}:
      way.back(q, big, v, c, d, res, fs, ls, 1n+k, Nt.Ins.run(1n+q, i, Nt.Wds.snoc(ls, w1), t1, fs), Nt.Ins.run(1n+q, Nt.Ins.call{u, es, i}, ls, s, fs), Sg.call.step(q, u, es, i, ls, s, fs, ws, w1, t1, e, g),
        way.snoc(q, big, v, c, d, res, fs, ls, w1, k, Nt.Ins.run(1n+q, i, Nt.Wds.snoc(ls, w1), t1, fs), h))
    case Inr{Tuple{+g, +lt}}:
      Inl{(Sg.call.more(q, u, es, i, ls, s, fs, ws, e, g), lt)}

# LEMMA: with big steps the code with d in its hole ends with res. So with q steps the code with c there goes this way
def walk(x: Ho.Cx, +big: Nat, +q: Nat, +v: Nt.Wd, +c: Nt.Ins, +d: Nt.Ins, +res: Nt.Res, +fs: Ho.Fs(), +ls: Ws(), +s: Nt.State, h: D.Does(Ho.fill(x, v, d), big, ls, s, fs, res)) -> Way(q, big, v, c, d, res, fs, ls, Ho.depth(x), Nt.Ins.run(1n+q, Ho.fill(x, v, c), ls, s, fs)):
  match x h:
    case Ho.Cx.hole{} h:
      Inr{Inr{(ls, (s, ({==}, (h, ({==}, (Nil{}, Equal.sym(Ws(), Lo.app(ls, Nil{}), ls, Ho.app.nil(ls))))))))}}
    case Ho.Cx.none{+i, +y} Inl{Tuple{+g, Tuple{+u, Tuple{+at, +e}}}}:
      way.back(q, big, v, c, d, res, fs, ls, Ho.depth(y), Nt.Ins.run(1n+q, Rt.Ret(v), ls, s, fs), Nt.Ins.run(1n+q, Ho.fill(Ho.Cx.none{i, y}, v, c), ls, s, fs), Sg.if.yes(q, Nt.Test.none{}, Rt.L(i), Sl.Exp.any(), Rt.Ret(v), Ho.fill(y, v, c), ls, s, fs, g),
        walk.gave(big, q, v, c, d, res, fs, ls, Ho.depth(y), s, u, at, e))
    case Ho.Cx.none{+i, +y} Inr{Tuple{+g, k}}:
      way.back(q, big, v, c, d, res, fs, ls, Ho.depth(y), Nt.Ins.run(1n+q, Ho.fill(y, v, c), ls, s, fs), Nt.Ins.run(1n+q, Ho.fill(Ho.Cx.none{i, y}, v, c), ls, s, fs), Sg.if.no(q, Nt.Test.none{}, Rt.L(i), Sl.Exp.any(), Rt.Ret(v), Ho.fill(y, v, c), ls, s, fs, g),
        walk(y, big, q, v, c, d, res, fs, ls, s, k))
    case Ho.Cx.store{+a, +i, +e, +y} Tuple{+b, Tuple{+u, Tuple{+t1, Tuple{+g1, Tuple{+g2, Tuple{+g3, k}}}}}}:
      way.back(q, big, v, c, d, res, fs, ls, Ho.depth(y), Nt.Ins.run(1n+q, Ho.fill(y, v, c), ls, t1, fs), Nt.Ins.run(1n+q, Ho.fill(Ho.Cx.store{a, i, e, y}, v, c), ls, s, fs), Ho.store.step(1n+q, a, i, e, Ho.fill(y, v, c), ls, s, fs, b, u, t1, g1, g2, g3),
        walk(y, big, q, v, c, d, res, fs, ls, t1, k))
    case Ho.Cx.set{+i, +e, +y} Tuple{+u, Tuple{+g, k}}:
      way.back(q, big, v, c, d, res, fs, ls, Ho.depth(y), Nt.Ins.run(1n+q, Ho.fill(y, v, c), ls, Nt.State.set(s, i, u), fs), Nt.Ins.run(1n+q, Ho.fill(Ho.Cx.set{i, e, y}, v, c), ls, s, fs), Ho.set.step(1n+q, i, e, Ho.fill(y, v, c), ls, s, fs, u, g),
        walk(y, big, q, v, c, d, res, fs, ls, Nt.State.set(s, i, u), k))
    case Ho.Cx.call{+u, +es, +y} Tuple{+ws, Tuple{+w1, Tuple{+t1, Tuple{+e, Tuple{+g, k}}}}}:
      walk.call(big, q, v, c, d, res, fs, ls, Ho.depth(y), s, u, es, Ho.fill(y, v, c), ws, w1, t1, e, Sg.later(q, big, Nt.Fn.rt{u}, ws, s, fs, w1, t1, g), walk(y, big, q, v, c, d, res, fs, Nt.Wds.snoc(ls, w1), t1, k))
