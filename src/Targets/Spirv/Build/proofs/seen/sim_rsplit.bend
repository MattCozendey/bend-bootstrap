# sim_rsplit.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./sim_spec.bend as Ss9Q0
import ./sim_round.bend as Rd9Q0
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./sim_rkit.bend as Rk9Q0
import ./plain_leg_run.bend as Lr0
import ./own_sim_call.bend as ScQ0
import ./own_sim_env.bend as SeQ0
import ./since.bend as NwQ0
import ./sim_makes.bend as Mk9Q0
import ../../../../../Book/impl.bend as Bk
import ../../../../../Compiler/Select/proofs/sim_chain.bend as Ch
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Select/proofs/sim_dispatch.bend as Dp
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Shared/proofs/nums.bend as Nu
import ../lane/since.bend as NwQ
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_rsplit.bend as Own9
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/own/frames_good.bend as SgQ
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Select/proofs/own/sim_take.bend as TkQ
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/sim_call.bend as Sc
import ./sim_dispatch.bend as Dp9Q0
import ./sim_reval.bend as Ev9Q0

def got.on(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +p: Nat, +k1: List<&2, Word(8n)>, +vs: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +fs: List<&2, Fl.Frame>, +h: Ss.Here, +here: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Fl.Split.room()), +i: Sv.Ad, +wk: Nt.Wd, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +o1: Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, vs}, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +no: {Fl.Val.is_data(Fl.Val.ctor{k1, vs}) == False{} : Bool}, +w: Nt.Wd, +j: Ss.Here, +e: {Ss9Q0.Helper.run(own9, gs, x, p, Sl.Rt.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i)], h) == Nt.Res.ret{w, SsQ.Here.state(own9, j)} : Nt.Res}, +live2: SsQ.Here.live(own9, x, j), +after: SsQ.Here.after(own9, Fl.Split.room(), h, j), +hw: SsQ.Here.holds(own9, j, Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}), w)) -> Rd9Q0.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, 1n+p, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Gv9.Leg.run(own9, 1n+p, Dp.Eval.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], SsQ.Here.state(own9, h), gs)):
  Rk9Q0.same(own9, gs, h, x, 1n+p, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Gv9.Leg.run(own9, 1n+p, Dp.Eval.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], SsQ.Here.state(own9, h), gs), Gv9.Leg.run(own9, 1n+p, Rt.Go(Sl.Rt.eval(), [Rt.L(2n), Rt.L(1n)]), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk, w], SsQ.Here.state(own9, j), gs), Lr0.run.call(own9, p, Sl.Rt.split(), [Rt.L(0n)], Rt.Go(Sl.Rt.eval(), [Rt.L(2n), Rt.L(1n)]), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], SsQ.Here.state(own9, h), gs, [Sv.Val.word(Fl.Val.ctor{k1, vs}, i)], Nt.Res.ret{w, SsQ.Here.state(own9, j)}, ScQ0.exps.one(own9, h, Rt.L(0n), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Sv.Val.word(Fl.Val.ctor{k1, vs}, i), SeQ0.exp.loc(own9, h, 0n, [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Sv.Val.word(Fl.Val.ctor{k1, vs}, i), {==})), e),
    Rd9Q0.since(own9, gs, h, j, x, Sn.Code.steps(x), 1n, 1n+p, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Gv9.Leg.run(own9, 1n+p, Rt.Go(Sl.Rt.eval(), [Rt.L(2n), Rt.L(1n)]), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk, w], SsQ.Here.state(own9, j), gs), NwQ.one(own9, x, Fl.Split.room(), h, j, after, NwQ0.helper(own9, gs, ag, x, fine, h, here, p, Sl.Rt.split(), {==}, [Sv.Val.word(Fl.Val.ctor{k1, vs}, i)], w, j, e)),
        TkQ.word(own9, j, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, w => Rd9Q0.Round(own9, gs, j, x, Sn.Code.steps(x), 1n, 1n+p, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Gv9.Leg.run(own9, 1n+p, Rt.Go(Sl.Rt.eval(), [Rt.L(2n), Rt.L(1n)]), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk, w], SsQ.Here.state(own9, j), gs)), w, hw, +a => +ha =>
      Rk9Q0.pass(own9, gs, j, x, 1n+p, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Ss.Call.eval{Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, fs}, Gv9.Leg.run(own9, 1n+p, Rt.Go(Sl.Rt.eval(), [Rt.L(2n), Rt.L(1n)]), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, a)], SsQ.Here.state(own9, j), gs), Own9.step(Ss.Fix.bs(x), k1, vs, fs, K.and.r(Nat.is_lt(Fl.Val.length(vs), Nu.n16()), Re.Val.is_good(vs, Re.Place.fields{}), o1), no), Own9.pair.then(k1, vs, fs, K.and.r(Nat.is_lt(Fl.Val.length(vs), Nu.n16()), Re.Val.is_good(vs, Re.Place.fields{}), o1), no), {==}, _ => Ch.less(k1, vs, fs, o1),
        Mk9Q0.eval.rt(own9, gs, x, fine, 1n+p, fs, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, Rt.L(2n), Rt.L(1n), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, a)], j, (live2, ShQ.room.after(own9, Fl.Split.room(), h, j, after, 0n, room)), a, SeQ0.exp.loc(own9, j, 2n, [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, a)], Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, a), {==}), ha, Own9.pair.good(k1, vs, o1), gf, {==}, wk, SeQ0.exp.loc(own9, j, 1n, [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, a)], wk, {==}), ShQ.keep(own9, Fl.Split.room(), h, j, after, Re.Frames.tree(fs), wk, hk))))))

def got(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +p: Nat, +k1: List<&2, Word(8n)>, +vs: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +fs: List<&2, Fl.Frame>, +h: Ss.Here, +here: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Fl.Split.room()), +i: Sv.Ad, +wk: Nt.Wd, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +o1: Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, vs}, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +no: {Fl.Val.is_data(Fl.Val.ctor{k1, vs}) == False{} : Bool}, r: SsQ.Gives(own9, x, Fl.Split.room(), h, Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}), Ss9Q0.Helper.run(own9, gs, x, p, Sl.Rt.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i)], h))) -> Rd9Q0.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, 1n+p, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Gv9.Leg.run(own9, 1n+p, Dp.Eval.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], SsQ.Here.state(own9, h), gs)):
  match r:
    case Tuple{+w, Tuple{+j, Tuple{e, Tuple{live2, Tuple{after, hw}}}}}:
      got.on(own9, gs, ag, p, k1, vs, x, fine, fs, h, here, room, i, wk, hk, o1, gf, no, w, j, e, live2, after, hw)

def more(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +n: Nat, +c: Ss.Call, +r: Nt.Res, g: {r == Nt.Res.more{} : Nt.Res}, few: Gc.Lt(n, Sn.Code.steps(x))) -> Rd9Q0.Round(own9, gs, h0, x, Sn.Code.steps(x), 1n, n, c, r):
  Inr{Inr{Inl{(g, few)}}}

def split.of(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +p: Nat, +k1: List<&2, Word(8n)>, +vs: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +fs: List<&2, Fl.Frame>, +h: Ss.Here, +here: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Fl.Split.room()), +i: Sv.Ad, +wk: Nt.Wd, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +o1: Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, vs}, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +no: {Fl.Val.is_data(Fl.Val.ctor{k1, vs}) == False{} : Bool}, r: Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), p, Ss9Q0.Helper.run(own9, gs, x, p, Sl.Rt.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i)], h)), SsQ.Gives(own9, x, Fl.Split.room(), h, Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}), Ss9Q0.Helper.run(own9, gs, x, p, Sl.Rt.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i)], h)))) -> Rd9Q0.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, 1n+p, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Gv9.Leg.run(own9, 1n+p, Dp.Eval.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], SsQ.Here.state(own9, h), gs)):
  match r:
    case Inl{Tuple{e, few}}:
      more(own9, gs, h, x, 1n+p, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Gv9.Leg.run(own9, 1n+p, Dp.Eval.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], SsQ.Here.state(own9, h), gs), Lr0.run.call(own9, p, Sl.Rt.split(), [Rt.L(0n)], Rt.Go(Sl.Rt.eval(), [Rt.L(2n), Rt.L(1n)]), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], SsQ.Here.state(own9, h), gs, [Sv.Val.word(Fl.Val.ctor{k1, vs}, i)], Nt.Res.more{}, ScQ0.exps.one(own9, h, Rt.L(0n), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Sv.Val.word(Fl.Val.ctor{k1, vs}, i), SeQ0.exp.loc(own9, h, 0n, [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Sv.Val.word(Fl.Val.ctor{k1, vs}, i), {==})), e), Sc.short.lt(x, p, few))
    case Inr{g}:
      got(own9, gs, ag, p, k1, vs, x, fine, fs, h, here, room, i, wk, hk, o1, gf, no, g)

def split(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), n: Nat, +k1: List<&2, Word(8n)>, +vs: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Fl.Split.room()), +i: Sv.Ad, +wk: Nt.Wd, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.ctor{k1, vs}), Sv.Val.word(Fl.Val.ctor{k1, vs}, i)), +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +o1: Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, vs}, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +no: {Fl.Val.is_data(Fl.Val.ctor{k1, vs}) == False{} : Bool}) -> Rd9Q0.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Gv9.Leg.run(own9, n, Dp.Eval.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], SsQ.Here.state(own9, h), gs)):
  match n:
    case 0n:
      more(own9, gs, h, x, 0n, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Gv9.Leg.run(own9, 0n, Dp.Eval.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], SsQ.Here.state(own9, h), gs), {==}, {==})
    case 1n+(+p):
      split.of(own9, gs, ag, p, k1, vs, x, fine, fs, h, live, room, i, wk, hk, o1, gf, no, Ss9Q0.split(own9, gs, ag, x, fine, h, live, room, Fl.Val.ctor{k1, vs}, {==}, o1, {==}, Sv.Val.word(Fl.Val.ctor{k1, vs}, i), h1, p))

def ctor(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +k1: List<&2, Word(8n)>, +vs: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Fl.Split.room()), +i: Sv.Ad, +wk: Nt.Wd, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.ctor{k1, vs}), Sv.Val.word(Fl.Val.ctor{k1, vs}, i)), +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(Fl.Val.ctor{k1, vs})), +o1: Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, vs}, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +no: {Fl.Val.is_data(Fl.Val.ctor{k1, vs}) == False{} : Bool}) -> Rd9Q0.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Gv9.Leg.run(own9, n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], SsQ.Here.state(own9, h), gs)):
  +word = Sv.Val.word(Fl.Val.ctor{k1, vs}, i)
  +run: Dp.Run = Dp.Run{x, n, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, [word, wk], h}
  Dp9Q0.choose(own9, gs, run, 0n, word, False{}, Nt.Test.data{}, Sl.Ins.give(Rt.L(0n), Rt.L(1n)), Dp.Eval.exp(), {==},
    (%no : {Nt.Test.run(Nt.Test.data{}, word, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(Fl.Val.ctor{k1, vs}, i, term, o1)),
    Dp9Q0.choose(own9, gs, run, 0n, word, False{}, Nt.Test.exp{}, Dp.Eval.thunk(), Dp.Eval.ctor(), {==},
      Sv.test.exp(Fl.Val.ctor{k1, vs}, i, Nt.Wd.none{}, term),
    Dp9Q0.choose(own9, gs, run, 0n, word, True{}, Nt.Test.is_ctor{}, Dp.Eval.split(), Dp.Eval.q0(), {==},
      Sv.test.is_ctor(Fl.Val.ctor{k1, vs}, i, Nt.Wd.none{}, term),
    split(own9, gs, ag, n, k1, vs, x, fine, fs, h, live, room, i, wk, h1, hk, o1, gf, no))))

def not(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), v: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Nat.add(3n, Fl.Split.room())), +i: Sv.Ad, +wk: Nt.Wd, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +no: {Fl.Val.is_data(v) == False{} : Bool}) -> Rd9Q0.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Gv9.Leg.run(own9, n, Dp.Eval.code(), [Sv.Val.word(v, i), wk], SsQ.Here.state(own9, h), gs)):
  match v:
    case Fl.Val.lab{+k1}:
      K.ft(Rd9Q0.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.lab{k1}, fs}, Gv9.Leg.run(own9, n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.lab{k1}, i), wk], SsQ.Here.state(own9, h), gs)), no)
    case Fl.Val.rfl{}:
      K.ft(Rd9Q0.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.rfl{}, fs}, Gv9.Leg.run(own9, n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.rfl{}, i), wk], SsQ.Here.state(own9, h), gs)), no)
    case Fl.Val.opq{}:
      Ev9Q0.other(own9, gs, Fl.Val.opq{}, x, fine, n, fs, h, live, Own9.room.part(h, 3n, Fl.Split.room(), room), i, wk, h1, hk, term, o1, gf, no, {==}, {==}, {==}, {==}, {==}, {==}, {==})
    case Fl.Val.tup{+q1, +a1, +b1}:
      Ev9Q0.pair(own9, gs, q1, a1, b1, x, fine, n, fs, h, live, Own9.room.part(h, 3n, Fl.Split.room(), room), i, wk, h1, hk, term, o1, gf, no)
    case Fl.Val.ctor{+k1, +vs1}:
      ctor(own9, gs, ag, k1, vs1, x, fine, n, fs, h, live, Own9.room.part(h, Fl.Split.room(), 3n, room), i, wk, h1, hk, term, o1, gf, no)
    case Fl.Val.nat{+n1}:
      K.ft(Rd9Q0.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.nat{n1}, fs}, Gv9.Leg.run(own9, n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.nat{n1}, i), wk], SsQ.Here.state(own9, h), gs)), no)
    case Fl.Val.u32{+u1}:
      K.ft(Rd9Q0.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.u32{u1}, fs}, Gv9.Leg.run(own9, n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.u32{u1}, i), wk], SsQ.Here.state(own9, h), gs)), no)
    case Fl.Val.word{+n1, +w1}:
      K.ft(Rd9Q0.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.word{n1, w1}, fs}, Gv9.Leg.run(own9, n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.word{n1, w1}, i), wk], SsQ.Here.state(own9, h), gs)), no)
    case Fl.Val.odd{+k1}:
      K.ff(Rd9Q0.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.odd{k1}, fs}, Gv9.Leg.run(own9, n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.odd{k1}, i), wk], SsQ.Here.state(own9, h), gs)), term)
    case Fl.Val.fun{+f1, +vs1}:
      Ev9Q0.other(own9, gs, Fl.Val.fun{f1, vs1}, x, fine, n, fs, h, live, Own9.room.part(h, 3n, Fl.Split.room(), room), i, wk, h1, hk, term, o1, gf, no, {==}, {==}, Own9.fun.pair(Fl.Val.length(vs1), Bk.Quan.Q0{}, f1, Re.Val.tree(vs1, True{}), i), Own9.fun.pair(Fl.Val.length(vs1), Bk.Quan.Q1{}, f1, Re.Val.tree(vs1, True{}), i), Own9.fun.pair(Fl.Val.length(vs1), Bk.Quan.Q2{}, f1, Re.Val.tree(vs1, True{}), i), {==}, {==})
    case Fl.Val.exp{+f1, +vs1}:
      Ev9Q0.thunk(own9, gs, f1, vs1, x, fine, n, fs, h, live, Own9.room.part(h, 3n, Fl.Split.room(), room), i, wk, h1, hk, term, o1, gf, no)
    case Fl.Val.nil{}:
      K.ff(Rd9Q0.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.nil{}, fs}, Gv9.Leg.run(own9, n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.nil{}, i), wk], SsQ.Here.state(own9, h), gs)), term)
    case Fl.Val.con{+a1, +b1}:
      K.ff(Rd9Q0.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.con{a1, b1}, fs}, Gv9.Leg.run(own9, n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.con{a1, b1}, i), wk], SsQ.Here.state(own9, h), gs)), term)

def code(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), b: Bool, +v: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Nat.add(3n, Fl.Split.room())), +i: Sv.Ad, +wk: Nt.Wd, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +kind: {Fl.Val.is_data(v) == b : Bool}) -> Rd9Q0.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Gv9.Leg.run(own9, n, Dp.Eval.code(), [Sv.Val.word(v, i), wk], SsQ.Here.state(own9, h), gs)):
  match b:
    case True{}:
      Ev9Q0.data(own9, gs, v, x, fine, n, fs, h, live, Own9.room.part(h, 3n, Fl.Split.room(), room), i, wk, h1, hk, term, o1, gf, kind)
    case False{}:
      not(own9, gs, ag, v, x, fine, n, fs, h, live, room, i, wk, h1, hk, term, o1, gf, kind)

def body(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +good: Ss.T(SgQ.Call.good(own9, Ss.Call.eval{v, fs})), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Nat.add(3n, Fl.Split.room())), +ws: List<&2, Nt.Wd>, +all: SsQ.Here.all(own9, h, Ss.Call.trees(Ss.Call.eval{v, fs}), ws)) -> Rd9Q0.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Gv9.Leg.run(own9, n, Dp.Eval.code(), ws, SsQ.Here.state(own9, h), gs)):
  +g2 = K.and.l(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), SgQ.Frames.good(own9, fs), good)
  TkQ.two(own9, h, Re.Tree.of(v), Re.Frames.tree(fs), ws, l => Rd9Q0.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Gv9.Leg.run(own9, n, Dp.Eval.code(), l, SsQ.Here.state(own9, h), gs)), all, +w1 => +wk => +a1 => +hk =>
    TkQ.word(own9, h, v, w => Rd9Q0.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Gv9.Leg.run(own9, n, Dp.Eval.code(), [w, wk], SsQ.Here.state(own9, h), gs)), w1, a1, +i => +h1 =>
      code(own9, gs, ag, Fl.Val.is_data(v), v, x, fine, n, fs, h, live, room, i, wk, h1, hk, K.and.l(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), g2), K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), g2), K.and.r(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), SgQ.Frames.good(own9, fs), good), {==})))
