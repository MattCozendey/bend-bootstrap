# The first call of a turn, for a lane
# ====================================
#
# From the code of Rt.turn the run is at the first call of the turn, or both the run and Flow are stuck (FACT opens). This is run_open.bend of ../../../../Compiler/Select/proofs, for the heap of a lane and any program gs.
# Made by handover/inside/lane_open.py

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/sim_words.bend as Wo
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../../../../Compiler/Select/proofs/run_open.bend as Op
import ../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../Compiler/Select/proofs/own/frames_good.bend as SgQ
import ../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ
import ../../../../Compiler/Select/proofs/own/sim_call.bend as ScQ
import ../../../../Compiler/Select/proofs/own/sim_op.bend as SoQ
import ../../../../Compiler/Select/proofs/own/sim_take.bend as TkQ
import ../../../../Compiler/Select/proofs/own/sim_val.bend as SvQ
import ../../../shared/roles/proofs/closed.bend as Cl
import ./lane/sim_makes.bend as MkQ
import ./lane/leg_test.bend as LtQ

def reg.next(+o: Ow.Own, h: Ss.Here, +ls: List<&2, Nt.Wd>) -> {Nt.State.exp(SsQ.Here.state(o, h), Rt.Reg(Nt.Reg.next()), ls) == Some{Op.Here.next(h)} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, Gc.Regs{_, _, _, _, _, _, _, _}, _, _, _}:
      {==}

def Opens(+o: Ow.Own, +gs: Cl.Funs(), +h: Ss.Here, +x: Ss.Fix, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Gc.And({Fl.State.step(Ss.Fix.bs(x), Fs.Turn.start(f, i)) == Fl.Step.stuck{} : Fl.Step}, Hp.Ex(Nt.State, s => {r == Leg.done(Nt.Status.none(), s) : Nt.Res})),
    Hp.Ex(Ss.Call, c => Gc.And({Fl.State.step(Ss.Fix.bs(x), Fs.Turn.start(f, i)) == Ss.Call.step(Ss.Fix.bs(x), c) : Fl.Step}, Gc.And(Gc.Le(Rd.Call.words(c), 2n+Fs.State.words(Fs.Turn.start(f, i))), MkQ.Makes(o, gs, h, x, n, c, r)))))

def opens.same(+o: Ow.Own, +ls: Ss.T(SgQ.Least(o, 1n)), +gs: Cl.Funs(), +h: Ss.Here, -x: Ss.Fix, -f: Maybe<&2, Fl.Val>, -i: List<&2, Word(8n)>, -n: Nat, -r: Nt.Res, -q: Nt.Res, e: {r == q : Nt.Res}, a: Opens(o, gs, h, x, f, i, n, q)) -> Opens(o, gs, h, x, f, i, n, r):
  %Equal.sym(Nt.Res, r, q, e) : Opens(o, gs, h, x, f, i, n, _)
  a

def first(+o: Ow.Own, +ls: Ss.T(SgQ.Least(o, 1n)), +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +i: List<&2, Word(8n)>, +h: Ss.Here, +live: SsQ.Here.tight(o, x, h), +w: Nt.Wd, +holds: SsQ.Here.holds(o, h, Re.Tree.of(Fs.Bytes.val(i)), w), +hk: SsQ.Here.holds(o, h, Re.Frames.tree(Nil{}), Ts.Turn.frame())) -> Opens(o, gs, h, x, None{}, i, n, Leg.run(n, Ts.Turn.first(), [w], SsQ.Here.state(o, h), gs)):
  +good = {K.and.i(Re.Val.is_good(Fl.Val.con{Fs.Bytes.val(i), Fl.Val.nil{}}, Re.Place.held{}), True{}, K.and.i(Re.Val.is_good(Fs.Bytes.val(i), Re.Place.value{}), True{}, Op.bytes.good(i), {==}), {==}) : Ss.T(Ss.Call.is_good(Ss.Call.block{Nt.Fn.rt{Fs.Prog.start()}, Fl.Way.run{}, Fl.Val.con{Fs.Bytes.val(i), Fl.Val.nil{}}, Nil{}}))}
  +gq = {K.and.i(Re.Val.is_good(Fl.Val.con{Fs.Bytes.val(i), Fl.Val.nil{}}, Re.Place.held{}), SgQ.Least(o, 1n), K.and.i(Re.Val.is_good(Fs.Bytes.val(i), Re.Place.value{}), True{}, Op.bytes.good(i), {==}), ls) : Ss.T(SgQ.Call.good(o, Ss.Call.block{Nt.Fn.rt{Fs.Prog.start()}, Fl.Way.run{}, Fl.Val.con{Fs.Bytes.val(i), Fl.Val.nil{}}, Nil{}}))}
  Inr{(Ss.Call.block{Nt.Fn.rt{Fs.Prog.start()}, Fl.Way.run{}, Fl.Val.con{Fs.Bytes.val(i), Fl.Val.nil{}}, Nil{}}, ({==}, (Wo.run(Nt.Fn.rt{Fs.Prog.start()}, Fl.Val.con{Fs.Bytes.val(i), Fl.Val.nil{}}, Nil{}, good),
    MkQ.jump(o, gs, n, x, Ss.Call.block{Nt.Fn.rt{Fs.Prog.start()}, Fl.Way.run{}, Fl.Val.con{Fs.Bytes.val(i), Fl.Val.nil{}}, Nil{}}, [Rt.L(0n), Rt.W(Ts.Turn.frame())], [w], h, [w, Ts.Turn.frame()], ScQ.exps.con(o, h, Rt.L(0n), [Rt.W(Ts.Turn.frame())], [w], w, [Ts.Turn.frame()], SeQ.exp.loc(o, h, 0n, [w], w, {==}), ScQ.exps.one(o, h, Rt.W(Ts.Turn.frame()), [w], Ts.Turn.frame(), SeQ.exp.imm(o, h, Ts.Turn.frame(), [w]))), {==}, live,
      SoQ.all.two(o, h, Re.Tree.of(Fs.Bytes.val(i)), Re.Frames.tree(Nil{}), w, Ts.Turn.frame(), holds, hk), gq))))}

def called(+o: Ow.Own, +ls: Ss.T(SgQ.Least(o, 1n)), +gs: Cl.Funs(), +h: Ss.Here, k: Fl.Val, +x: Ss.Fix, +n: Nat, +i: List<&2, Word(8n)>, +term: Ss.T(Fl.Val.is_term(k)), +good: Ss.T(Re.Val.is_good(k, Re.Place.value{})), +r: Nt.Res, +s: Nt.State, a: MkQ.Applied(o, gs, h, k, x, n, False{}, Fs.Bytes.val(i), Nil{}, r, s)) -> Opens(o, gs, h, x, Some{k}, i, n, r):
  match k:
    case Fl.Val.lab{+k1}:
      Inl{({==}, (s, a))}
    case Fl.Val.rfl{}:
      Inl{({==}, (s, a))}
    case Fl.Val.opq{}:
      Inl{({==}, (s, a))}
    case Fl.Val.tup{+q1, +a1, +b1}:
      Inl{({==}, (s, a))}
    case Fl.Val.ctor{+k1, +vs1}:
      Inl{({==}, (s, a))}
    case Fl.Val.nat{+n1}:
      Inl{({==}, (s, a))}
    case Fl.Val.u32{+u1}:
      Inl{({==}, (s, a))}
    case Fl.Val.word{+n1, +w1}:
      Inl{({==}, (s, a))}
    case Fl.Val.odd{+k1}:
      K.ff(Opens(o, gs, h, x, Some{Fl.Val.odd{k1}}, i, n, r), term)
    case Fl.Val.fun{+f1, +vs1}:
      Inr{(Ss.Call.block{f1, Fl.Way.fun{False{}}, Fl.Val.con{Fs.Bytes.val(i), vs1}, Nil{}}, ({==}, (Wo.fun(False{}, f1, vs1, Fs.Bytes.val(i), Nil{}, K.and.i(Re.Val.is_good(Fl.Val.con{Fs.Bytes.val(i), vs1}, Re.Place.held{}), True{}, K.and.i(Re.Val.is_good(Fs.Bytes.val(i), Re.Place.value{}), Re.Val.is_good(vs1, Re.Place.held{}), Op.bytes.good(i), good), {==})), a)))}
    case Fl.Val.exp{+f1, +vs1}:
      Inl{({==}, (s, a))}
    case Fl.Val.nil{}:
      K.ff(Opens(o, gs, h, x, Some{Fl.Val.nil{}}, i, n, r), term)
    case Fl.Val.con{+a1, +b1}:
      K.ff(Opens(o, gs, h, x, Some{Fl.Val.con{a1, b1}}, i, n, r), term)

def later.word(+o: Ow.Own, +ls: Ss.T(SgQ.Least(o, 1n)), +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(o, x), +n: Nat, +i: List<&2, Word(8n)>, +h: Ss.Here, +live: SsQ.Here.tight(o, x, h), +k: Fl.Val, +term: Ss.T(Fl.Val.is_term(k)), +good: Ss.T(Re.Val.is_good(k, Re.Place.value{})), +j: Sv.Ad, +hn: SsQ.Here.holds(o, h, Re.Tree.of(k), Sv.Val.word(k, j)), +en: {Op.Here.next(h) == Sv.Val.word(k, j) : Nt.Wd}, +l: Sv.Ad, +holds: SsQ.Here.holds(o, h, Re.Tree.of(Fs.Bytes.val(i)), Sv.Val.word(Fs.Bytes.val(i), l)), +hk: SsQ.Here.holds(o, h, Re.Frames.tree(Nil{}), Ts.Turn.frame())) -> Opens(o, gs, h, x, Some{k}, i, n, Leg.run(n, Ts.Turn.next(), [Sv.Val.word(Fs.Bytes.val(i), l)], SsQ.Here.state(o, h), gs)):
  called(o, ls, gs, h, k, x, n, i, term, good, Leg.run(n, Ts.Turn.next(), [Sv.Val.word(Fs.Bytes.val(i), l)], SsQ.Here.state(o, h), gs), SsQ.Here.state(o, h), MkQ.app(o, gs, k, x, fine, n, False{}, Nil{}, Rt.Reg(Nt.Reg.next()), Rt.L(0n), Rt.W(Ts.Turn.frame()), [Sv.Val.word(Fs.Bytes.val(i), l)], h, live, j, l, Fs.Bytes.val(i), (%en : {Nt.State.exp(SsQ.Here.state(o, h), Rt.Reg(Nt.Reg.next()), [Sv.Val.word(Fs.Bytes.val(i), l)]) == Some{_} : Maybe<&2, Nt.Wd>}; reg.next(o, h, [Sv.Val.word(Fs.Bytes.val(i), l)])), hn, good,
    SeQ.exp.loc(o, h, 0n, [Sv.Val.word(Fs.Bytes.val(i), l)], Sv.Val.word(Fs.Bytes.val(i), l), {==}), holds, Op.bytes.good(i), ls, Ts.Turn.frame(), SeQ.exp.imm(o, h, Ts.Turn.frame(), [Sv.Val.word(Fs.Bytes.val(i), l)]), hk, term))

def later.code(+o: Ow.Own, +ls: Ss.T(SgQ.Least(o, 1n)), +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(o, x), +n: Nat, +i: List<&2, Word(8n)>, +h: Ss.Here, +live: SsQ.Here.tight(o, x, h), +k: Fl.Val, +term: Ss.T(Fl.Val.is_term(k)), +good: Ss.T(Re.Val.is_good(k, Re.Place.value{})), +hn: SsQ.Here.holds(o, h, Re.Tree.of(k), Op.Here.next(h)), +j: Sv.Ad, +en: {Op.Here.next(h) == Sv.Val.word(k, j) : Nt.Wd}, +l: Sv.Ad, +holds: SsQ.Here.holds(o, h, Re.Tree.of(Fs.Bytes.val(i)), Sv.Val.word(Fs.Bytes.val(i), l)), +hk: SsQ.Here.holds(o, h, Re.Frames.tree(Nil{}), Ts.Turn.frame())) -> Opens(o, gs, h, x, Some{k}, i, n, Leg.run(n, Ts.Turn.code(), [Sv.Val.word(Fs.Bytes.val(i), l)], SsQ.Here.state(o, h), gs)):
  opens.same(o, ls, gs, h, x, Some{k}, i, n, Leg.run(n, Ts.Turn.code(), [Sv.Val.word(Fs.Bytes.val(i), l)], SsQ.Here.state(o, h), gs), Leg.run(n, Ts.Turn.next(), [Sv.Val.word(Fs.Bytes.val(i), l)], SsQ.Here.state(o, h), gs), LtQ.run.one(o, n, False{}, Nt.Test.nil{}, Rt.Reg(Nt.Reg.next()), Ts.Turn.first(), Ts.Turn.next(), [Sv.Val.word(Fs.Bytes.val(i), l)], h, gs, Sv.Val.word(k, j), (%en : {Nt.State.exp(SsQ.Here.state(o, h), Rt.Reg(Nt.Reg.next()), [Sv.Val.word(Fs.Bytes.val(i), l)]) == Some{_} : Maybe<&2, Nt.Wd>}; reg.next(o, h, [Sv.Val.word(Fs.Bytes.val(i), l)])), Sv.test.nil(k, j, Nt.Wd.none{}, term)),
    later.word(o, ls, gs, x, fine, n, i, h, live, k, term, good, j, (%en : SsQ.Here.holds(o, h, Re.Tree.of(k), _); hn), en, l, holds, hk))

def later.at(+o: Ow.Own, +ls: Ss.T(SgQ.Least(o, 1n)), +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(o, x), +n: Nat, +i: List<&2, Word(8n)>, +h: Ss.Here, +live: SsQ.Here.tight(o, x, h), +k: Fl.Val, +term: Ss.T(Fl.Val.is_term(k)), +good: Ss.T(Re.Val.is_good(k, Re.Place.value{})), +hn: SsQ.Here.holds(o, h, Re.Tree.of(k), Op.Here.next(h)), +l: Sv.Ad, +holds: SsQ.Here.holds(o, h, Re.Tree.of(Fs.Bytes.val(i)), Sv.Val.word(Fs.Bytes.val(i), l)), +hk: SsQ.Here.holds(o, h, Re.Frames.tree(Nil{}), Ts.Turn.frame()), e: Hp.Ex(Sv.Ad, j => {Op.Here.next(h) == Sv.Val.word(k, j) : Nt.Wd})) -> Opens(o, gs, h, x, Some{k}, i, n, Leg.run(n, Ts.Turn.code(), [Sv.Val.word(Fs.Bytes.val(i), l)], SsQ.Here.state(o, h), gs)):
  match e:
    case Tuple{+j, en}:
      later.code(o, ls, gs, x, fine, n, i, h, live, k, term, good, hn, j, en, l, holds, hk)

def later(+o: Ow.Own, +ls: Ss.T(SgQ.Least(o, 1n)), +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(o, x), +n: Nat, +i: List<&2, Word(8n)>, +h: Ss.Here, +live: SsQ.Here.tight(o, x, h), +k: Fl.Val, +term: Ss.T(Fl.Val.is_term(k)), +good: Ss.T(Re.Val.is_good(k, Re.Place.value{})), +hn: SsQ.Here.holds(o, h, Re.Tree.of(k), Op.Here.next(h)), +w: Nt.Wd, +holds: SsQ.Here.holds(o, h, Re.Tree.of(Fs.Bytes.val(i)), w), +hk: SsQ.Here.holds(o, h, Re.Frames.tree(Nil{}), Ts.Turn.frame())) -> Opens(o, gs, h, x, Some{k}, i, n, Leg.run(n, Ts.Turn.code(), [w], SsQ.Here.state(o, h), gs)):
  TkQ.word(o, h, Fs.Bytes.val(i), w => Opens(o, gs, h, x, Some{k}, i, n, Leg.run(n, Ts.Turn.code(), [w], SsQ.Here.state(o, h), gs)), w, holds, +l => +hl => later.at(o, ls, gs, x, fine, n, i, h, live, k, term, good, hn, l, hl, hk, SvQ.tree.word(o, Re.Tree.of(k), h, Op.Here.next(h), Sp.tree.value(k), hn)))

def none(+o: Ow.Own, +ls: Ss.T(SgQ.Least(o, 1n)), +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +i: List<&2, Word(8n)>, +h: Ss.Here, +live: SsQ.Here.tight(o, x, h), +hn: SsQ.Here.holds(o, h, Gc.Tree.leaf{Nt.Wd.nil{}}, Op.Here.next(h)), +w: Nt.Wd, +holds: SsQ.Here.holds(o, h, Re.Tree.of(Fs.Bytes.val(i)), w), +hk: SsQ.Here.holds(o, h, Re.Frames.tree(Nil{}), Ts.Turn.frame())) -> Opens(o, gs, h, x, None{}, i, n, Leg.run(n, Ts.Turn.code(), [w], SsQ.Here.state(o, h), gs)):
  opens.same(o, ls, gs, h, x, None{}, i, n, Leg.run(n, Ts.Turn.code(), [w], SsQ.Here.state(o, h), gs), Leg.run(n, Ts.Turn.first(), [w], SsQ.Here.state(o, h), gs), LtQ.run.one(o, n, True{}, Nt.Test.nil{}, Rt.Reg(Nt.Reg.next()), Ts.Turn.first(), Ts.Turn.next(), [w], h, gs, Nt.Wd.nil{}, (%SvQ.leaf.word(o, h, Nt.Wd.nil{}, Op.Here.next(h), hn) : {Nt.State.exp(SsQ.Here.state(o, h), Rt.Reg(Nt.Reg.next()), [w]) == Some{_} : Maybe<&2, Nt.Wd>}; reg.next(o, h, [w])), {==}),
    first(o, ls, gs, x, n, i, h, live, w, holds, hk))

def opens(+o: Ow.Own, +ls: Ss.T(SgQ.Least(o, 1n)), +gs: Cl.Funs(), f: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: SsQ.Fix.fine(o, x), +n: Nat, +i: List<&2, Word(8n)>, +h: Ss.Here, +live: SsQ.Here.tight(o, x, h), +good: Ss.T(Op.Next.is_good(f)), +hn: SsQ.Here.holds(o, h, Op.Next.tree(f), Op.Here.next(h)), +w: Nt.Wd, +holds: SsQ.Here.holds(o, h, Re.Tree.of(Fs.Bytes.val(i)), w), +hk: SsQ.Here.holds(o, h, Re.Frames.tree(Nil{}), Ts.Turn.frame())) -> Opens(o, gs, h, x, f, i, n, Leg.run(n, Ts.Turn.code(), [w], SsQ.Here.state(o, h), gs)):
  match f:
    case None{}:
      none(o, ls, gs, x, n, i, h, live, hn, w, holds, hk)
    case Some{+k}:
      later(o, ls, gs, x, fine, n, i, h, live, k, K.and.l(Fl.Val.is_term(k), Re.Val.is_good(k, Re.Place.value{}), good), K.and.r(Fl.Val.is_term(k), Re.Val.is_good(k, Re.Place.value{}), good), hn, w, holds, hk)
