# sim_rsplit.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ../../../../../Compiler/Select/proofs/alive/sim_spec.bend as SsQ
import ./sim_round.bend as Rd9Q
import ./sim_rkit.bend as Rk9Q
import ./sim_makes.bend as Mk9Q
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../shared/roles/proofs/any/sim_spec.bend as Ss9
import ../../../../../Compiler/Select/proofs/sim_rsplit.bend as Own9
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Select/proofs/sim_call.bend as Sc
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_dispatch.bend as Dp
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/sim_env.bend as Se
import ../../../../../Compiler/Select/proofs/sim_chain.bend as Ch
import ../../../../../Compiler/Select/proofs/sim_take.bend as Tk
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Book/impl.bend as Bk
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./sim_spec.bend as Ss9Q
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ./sim_dispatch.bend as Dp9Q
import ./sim_reval.bend as Ev9Q
import ../../../../../Compiler/Select/proofs/alive/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/proofs/alive/sim_env.bend as SeQ
import ../../../../../Compiler/Select/proofs/alive/sim_end.bend as SnQ

def got.on(+gs: Cl.Funs(), +p: Nat, +k1: List<&2, Word(8n)>, +vs: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +fs: List<&2, Fl.Frame>, +h: Ss.Here, +room: Ss.Here.room(h, Fl.Split.room()), +i: Sv.Ad, +wk: Nt.Wd, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +o1: Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, vs}, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +no: {Fl.Val.is_data(Fl.Val.ctor{k1, vs}) == False{} : Bool}, +w: Nt.Wd, +j: Ss.Here, +e: {Ss9.Helper.run(gs, x, p, Sl.Rt.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i)], h) == Nt.Res.ret{w, Ss.Here.state(j)} : Nt.Res}, +live2: SsQ.Here.live(x, j), +after: Ss.Here.after(Fl.Split.room(), h, j), +hw: Ss.Here.holds(j, Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}), w)) -> Rd9Q.Round(gs, x, Sn.Code.steps(x), 1n, 1n+p, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Nt.Ins.run(1n+p, Dp.Eval.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Ss.Here.state(h), gs)):
  Rk9Q.same(gs, x, 1n+p, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Nt.Ins.run(1n+p, Dp.Eval.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Ss.Here.state(h), gs), Nt.Ins.run(1n+p, Rt.Go(Sl.Rt.eval(), [Rt.L(2n), Rt.L(1n)]), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk, w], Ss.Here.state(j), gs), Sr.run.call(p, Sl.Rt.split(), [Rt.L(0n)], Rt.Go(Sl.Rt.eval(), [Rt.L(2n), Rt.L(1n)]), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Ss.Here.state(h), gs, [Sv.Val.word(Fl.Val.ctor{k1, vs}, i)], Nt.Res.ret{w, Ss.Here.state(j)}, Sc.exps.one(h, Rt.L(0n), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Sv.Val.word(Fl.Val.ctor{k1, vs}, i), Se.exp.loc(h, 0n, [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Sv.Val.word(Fl.Val.ctor{k1, vs}, i), {==})), e),
    Tk.word(j, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, w => Rd9Q.Round(gs, x, Sn.Code.steps(x), 1n, 1n+p, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Nt.Ins.run(1n+p, Rt.Go(Sl.Rt.eval(), [Rt.L(2n), Rt.L(1n)]), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk, w], Ss.Here.state(j), gs)), w, hw, +a => +ha =>
      Rk9Q.pass(gs, x, 1n+p, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Ss.Call.eval{Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, fs}, Nt.Ins.run(1n+p, Rt.Go(Sl.Rt.eval(), [Rt.L(2n), Rt.L(1n)]), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, a)], Ss.Here.state(j), gs), Own9.step(Ss.Fix.bs(x), k1, vs, fs, K.and.r(Nat.is_lt(Fl.Val.length(vs), Nu.n16()), Re.Val.is_good(vs, Re.Place.fields{}), o1), no), Own9.pair.then(k1, vs, fs, K.and.r(Nat.is_lt(Fl.Val.length(vs), Nu.n16()), Re.Val.is_good(vs, Re.Place.fields{}), o1), no), {==}, _ => Ch.less(k1, vs, fs, o1),
        Mk9Q.eval.rt(gs, x, fine, 1n+p, fs, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, Rt.L(2n), Rt.L(1n), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, a)], j, (live2, Sh.room.after(Fl.Split.room(), h, j, after, 0n, room)), a, Se.exp.loc(j, 2n, [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, a)], Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, a), {==}), ha, Own9.pair.good(k1, vs, o1), gf, {==}, wk, Se.exp.loc(j, 1n, [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, a)], wk, {==}), Sh.keep(Fl.Split.room(), h, j, after, Re.Frames.tree(fs), wk, hk)))))

def got(+gs: Cl.Funs(), +p: Nat, +k1: List<&2, Word(8n)>, +vs: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +fs: List<&2, Fl.Frame>, +h: Ss.Here, +room: Ss.Here.room(h, Fl.Split.room()), +i: Sv.Ad, +wk: Nt.Wd, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +o1: Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, vs}, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +no: {Fl.Val.is_data(Fl.Val.ctor{k1, vs}) == False{} : Bool}, r: SsQ.Gives(x, Fl.Split.room(), h, Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}), Ss9.Helper.run(gs, x, p, Sl.Rt.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i)], h))) -> Rd9Q.Round(gs, x, Sn.Code.steps(x), 1n, 1n+p, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Nt.Ins.run(1n+p, Dp.Eval.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Ss.Here.state(h), gs)):
  match r:
    case Tuple{+w, Tuple{+j, Tuple{e, Tuple{live2, Tuple{after, hw}}}}}:
      got.on(gs, p, k1, vs, x, fine, fs, h, room, i, wk, hk, o1, gf, no, w, j, e, live2, after, hw)

def more(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +c: Ss.Call, +r: Nt.Res, g: {r == Nt.Res.more{} : Nt.Res}, few: Gc.Lt(n, Sn.Code.steps(x))) -> Rd9Q.Round(gs, x, Sn.Code.steps(x), 1n, n, c, r):
  Inr{Inr{Inl{(g, few)}}}

def split.of(+gs: Cl.Funs(), +p: Nat, +k1: List<&2, Word(8n)>, +vs: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +fs: List<&2, Fl.Frame>, +h: Ss.Here, +room: Ss.Here.room(h, Fl.Split.room()), +i: Sv.Ad, +wk: Nt.Wd, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +o1: Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, vs}, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +no: {Fl.Val.is_data(Fl.Val.ctor{k1, vs}) == False{} : Bool}, r: Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), p, Ss9.Helper.run(gs, x, p, Sl.Rt.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i)], h)), SsQ.Gives(x, Fl.Split.room(), h, Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}), Ss9.Helper.run(gs, x, p, Sl.Rt.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i)], h)))) -> Rd9Q.Round(gs, x, Sn.Code.steps(x), 1n, 1n+p, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Nt.Ins.run(1n+p, Dp.Eval.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Ss.Here.state(h), gs)):
  match r:
    case Inl{Tuple{e, few}}:
      more(gs, x, 1n+p, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Nt.Ins.run(1n+p, Dp.Eval.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Ss.Here.state(h), gs), Sr.run.call(p, Sl.Rt.split(), [Rt.L(0n)], Rt.Go(Sl.Rt.eval(), [Rt.L(2n), Rt.L(1n)]), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Ss.Here.state(h), gs, [Sv.Val.word(Fl.Val.ctor{k1, vs}, i)], Nt.Res.more{}, Sc.exps.one(h, Rt.L(0n), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Sv.Val.word(Fl.Val.ctor{k1, vs}, i), Se.exp.loc(h, 0n, [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Sv.Val.word(Fl.Val.ctor{k1, vs}, i), {==})), e), Sc.short.lt(x, p, few))
    case Inr{g}:
      got(gs, p, k1, vs, x, fine, fs, h, room, i, wk, hk, o1, gf, no, g)

def split(+gs: Cl.Funs(), +ag: Hv.Fine(gs), n: Nat, +k1: List<&2, Word(8n)>, +vs: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Fl.Split.room()), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{k1, vs}), Sv.Val.word(Fl.Val.ctor{k1, vs}, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +o1: Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, vs}, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +no: {Fl.Val.is_data(Fl.Val.ctor{k1, vs}) == False{} : Bool}) -> Rd9Q.Round(gs, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Nt.Ins.run(n, Dp.Eval.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Ss.Here.state(h), gs)):
  match n:
    case 0n:
      more(gs, x, 0n, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Nt.Ins.run(0n, Dp.Eval.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Ss.Here.state(h), gs), {==}, {==})
    case 1n+(+p):
      split.of(gs, p, k1, vs, x, fine, fs, h, room, i, wk, hk, o1, gf, no, Ss9Q.split(gs, ag, x, fine, h, live, room, Fl.Val.ctor{k1, vs}, {==}, o1, {==}, Sv.Val.word(Fl.Val.ctor{k1, vs}, i), h1, p))

def ctor(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +k1: List<&2, Word(8n)>, +vs: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Fl.Split.room()), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{k1, vs}), Sv.Val.word(Fl.Val.ctor{k1, vs}, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(Fl.Val.ctor{k1, vs})), +o1: Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, vs}, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +no: {Fl.Val.is_data(Fl.Val.ctor{k1, vs}) == False{} : Bool}) -> Rd9Q.Round(gs, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Ss.Here.state(h), gs)):
  +word = Sv.Val.word(Fl.Val.ctor{k1, vs}, i)
  +run: Dp.Run = Dp.Run{x, n, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, [word, wk], h}
  Dp9Q.choose(gs, run, 0n, word, False{}, Nt.Test.data{}, Sl.Ins.give(Rt.L(0n), Rt.L(1n)), Dp.Eval.exp(), {==},
    (%no : {Nt.Test.run(Nt.Test.data{}, word, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(Fl.Val.ctor{k1, vs}, i, term, o1)),
    Dp9Q.choose(gs, run, 0n, word, False{}, Nt.Test.exp{}, Dp.Eval.thunk(), Dp.Eval.ctor(), {==},
      Sv.test.exp(Fl.Val.ctor{k1, vs}, i, Nt.Wd.none{}, term),
    Dp9Q.choose(gs, run, 0n, word, True{}, Nt.Test.is_ctor{}, Dp.Eval.split(), Dp.Eval.q0(), {==},
      Sv.test.is_ctor(Fl.Val.ctor{k1, vs}, i, Nt.Wd.none{}, term),
    split(gs, ag, n, k1, vs, x, fine, fs, h, live, room, i, wk, h1, hk, o1, gf, no))))

def not(+gs: Cl.Funs(), +ag: Hv.Fine(gs), v: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nat.add(3n, Fl.Split.room())), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +no: {Fl.Val.is_data(v) == False{} : Bool}) -> Rd9Q.Round(gs, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(v, i), wk], Ss.Here.state(h), gs)):
  match v:
    case Fl.Val.lab{+k1}:
      K.ft(Rd9Q.Round(gs, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.lab{k1}, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.lab{k1}, i), wk], Ss.Here.state(h), gs)), no)
    case Fl.Val.rfl{}:
      K.ft(Rd9Q.Round(gs, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.rfl{}, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.rfl{}, i), wk], Ss.Here.state(h), gs)), no)
    case Fl.Val.opq{}:
      Ev9Q.other(gs, Fl.Val.opq{}, x, fine, n, fs, h, live, Own9.room.part(h, 3n, Fl.Split.room(), room), i, wk, h1, hk, term, o1, gf, no, {==}, {==}, {==}, {==}, {==}, {==}, {==})
    case Fl.Val.tup{+q1, +a1, +b1}:
      Ev9Q.pair(gs, q1, a1, b1, x, fine, n, fs, h, live, Own9.room.part(h, 3n, Fl.Split.room(), room), i, wk, h1, hk, term, o1, gf, no)
    case Fl.Val.ctor{+k1, +vs1}:
      ctor(gs, ag, k1, vs1, x, fine, n, fs, h, live, Own9.room.part(h, Fl.Split.room(), 3n, room), i, wk, h1, hk, term, o1, gf, no)
    case Fl.Val.nat{+n1}:
      K.ft(Rd9Q.Round(gs, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.nat{n1}, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.nat{n1}, i), wk], Ss.Here.state(h), gs)), no)
    case Fl.Val.u32{+u1}:
      K.ft(Rd9Q.Round(gs, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.u32{u1}, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.u32{u1}, i), wk], Ss.Here.state(h), gs)), no)
    case Fl.Val.word{+n1, +w1}:
      K.ft(Rd9Q.Round(gs, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.word{n1, w1}, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.word{n1, w1}, i), wk], Ss.Here.state(h), gs)), no)
    case Fl.Val.odd{+k1}:
      K.ff(Rd9Q.Round(gs, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.odd{k1}, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.odd{k1}, i), wk], Ss.Here.state(h), gs)), term)
    case Fl.Val.fun{+f1, +vs1}:
      Ev9Q.other(gs, Fl.Val.fun{f1, vs1}, x, fine, n, fs, h, live, Own9.room.part(h, 3n, Fl.Split.room(), room), i, wk, h1, hk, term, o1, gf, no, {==}, {==}, Own9.fun.pair(Fl.Val.length(vs1), Bk.Quan.Q0{}, f1, Re.Val.tree(vs1, True{}), i), Own9.fun.pair(Fl.Val.length(vs1), Bk.Quan.Q1{}, f1, Re.Val.tree(vs1, True{}), i), Own9.fun.pair(Fl.Val.length(vs1), Bk.Quan.Q2{}, f1, Re.Val.tree(vs1, True{}), i), {==}, {==})
    case Fl.Val.exp{+f1, +vs1}:
      Ev9Q.thunk(gs, f1, vs1, x, fine, n, fs, h, live, Own9.room.part(h, 3n, Fl.Split.room(), room), i, wk, h1, hk, term, o1, gf, no)
    case Fl.Val.nil{}:
      K.ff(Rd9Q.Round(gs, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.nil{}, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.nil{}, i), wk], Ss.Here.state(h), gs)), term)
    case Fl.Val.con{+a1, +b1}:
      K.ff(Rd9Q.Round(gs, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.con{a1, b1}, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.con{a1, b1}, i), wk], Ss.Here.state(h), gs)), term)

def code(+gs: Cl.Funs(), +ag: Hv.Fine(gs), b: Bool, +v: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nat.add(3n, Fl.Split.room())), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +kind: {Fl.Val.is_data(v) == b : Bool}) -> Rd9Q.Round(gs, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(v, i), wk], Ss.Here.state(h), gs)):
  match b:
    case True{}:
      Ev9Q.data(gs, v, x, fine, n, fs, h, live, Own9.room.part(h, 3n, Fl.Split.room(), room), i, wk, h1, hk, term, o1, gf, kind)
    case False{}:
      not(gs, ag, v, x, fine, n, fs, h, live, room, i, wk, h1, hk, term, o1, gf, kind)

def body(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +n: Nat, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +good: Ss.T(Ss.Call.is_good(Ss.Call.eval{v, fs})), +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nat.add(3n, Fl.Split.room())), +ws: List<&2, Nt.Wd>, +all: Ss.Here.all(h, Ss.Call.trees(Ss.Call.eval{v, fs}), ws)) -> Rd9Q.Round(gs, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Nt.Ins.run(n, Dp.Eval.code(), ws, Ss.Here.state(h), gs)):
  +g2 = K.and.l(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Re.Frames.are_good(fs), good)
  Tk.two(h, Re.Tree.of(v), Re.Frames.tree(fs), ws, l => Rd9Q.Round(gs, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Nt.Ins.run(n, Dp.Eval.code(), l, Ss.Here.state(h), gs)), all, +w1 => +wk => +a1 => +hk =>
    Tk.word(h, v, w => Rd9Q.Round(gs, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Nt.Ins.run(n, Dp.Eval.code(), [w, wk], Ss.Here.state(h), gs)), w1, a1, +i => +h1 =>
      code(gs, ag, Fl.Val.is_data(v), v, x, fine, n, fs, h, live, room, i, wk, h1, hk, K.and.l(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), g2), K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), g2), K.and.r(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Re.Frames.are_good(fs), good), {==})))
