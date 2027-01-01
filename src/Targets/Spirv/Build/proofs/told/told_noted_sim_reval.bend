# sim_reval.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_sim_spec.bend as SsQTz
import ./told_noted_sim_round.bend as Rd9Q0Tz
import ./told_noted_sim_rkit.bend as Rk9Q0Tz
import ./told_noted_sim_makes.bend as Mk9Q0Tz
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ../noted/sim_makes.bend as Mk9Q0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_reval.bend as Own9
import ../../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_rkit.bend as Rk
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ
import ../../../../../Compiler/Select/proofs/own/frames_good.bend as SgQ
import ../../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../../../../Compiler/Select/proofs/sim_tail.bend as Tl
import ./told_noted_sim_dispatch.bend as Dp9Q0Tz
import ../../../../../Compiler/Select/proofs/sim_dispatch.bend as Dp
import ../../../../../Book/impl.bend as Bk
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/nums.bend as Nu
import ../lane_tops.bend as Tp
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../lane_new.bend as Nw
import ../lane/since.bend as NwQ
import ../../../../../Compiler/Select/proofs/own/sim_test.bend as StQ
import ../../../../../Compiler/Select/proofs/sim_words.bend as Wo
import ./told_noted_sim_take.bend as Tk9Q0Tz
import ./told_own_sim_reval.bend as Own9QTz
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ

def gives(+own9: Ow.Own, +gs: Cl.Funs(), +v: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +ret: {Fl.Step.eval(Ss.Fix.bs(x), v, fs) == Fl.Step.ret(Ss.Fix.bs(x), v, fs) : Fl.Step}, +to: {Th.Call.then(Ss.Call.eval{v, fs}) == Th.Then.pass{Ss.Give.call(v, fs)} : Th.Then}) -> Rd9Q0Tz.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Lg.run(n, Sl.Ins.give(Rt.L(0n), Rt.L(1n)), [Sv.Val.word(v, i), wk], SsQ.Here.state(own9, h), gs)):
  Rk9Q0Tz.pass(own9, gs, h, x, n, Ss.Call.eval{v, fs}, Ss.Give.call(v, fs), Lg.run(n, Sl.Ins.give(Rt.L(0n), Rt.L(1n)), [Sv.Val.word(v, i), wk], SsQ.Here.state(own9, h), gs), Equal.trans(Fl.Step, Fl.Step.eval(Ss.Fix.bs(x), v, fs), Fl.Step.ret(Ss.Fix.bs(x), v, fs), Ss.Call.step(Ss.Fix.bs(x), Ss.Give.call(v, fs)), ret, Rk.give.step(Ss.Fix.bs(x), v, fs)), Inl{to},
    (%Equal.sym(Nat, Rd.Call.rank(Ss.Give.call(v, fs)), 0n, Own9.give.zero(v, fs)) : Gc.Lt(_, Rd.Eval.rank(v)); Own9.rank.some(v)), _ => Own9.give.words(v, fs), Mk9Q0Tz.turns(own9, gs, h, x, n, fs, Ss.Give.call(v, fs), Lg.run(n, Sl.Ins.give(Rt.L(0n), Rt.L(1n)), [Sv.Val.word(v, i), wk], SsQ.Here.state(own9, h), gs), Mk9Q0.give.le(v, fs), Mk9Q0Tz.give(own9, gs, fs, x, fine, n, v, Rt.L(0n), Rt.L(1n), [Sv.Val.word(v, i), wk], h, (live, Sh.room.less(h, 0n, 3n, room)), i, SeQ.exp.loc(own9, h, 0n, [Sv.Val.word(v, i), wk], Sv.Val.word(v, i), {==}), h1, o1, gf, Tl.give.term(v, fs, term), wk, SeQ.exp.loc(own9, h, 1n, [Sv.Val.word(v, i), wk], wk, {==}), hk)))

def data(+own9: Ow.Own, +gs: Cl.Funs(), +v: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +yes: {Fl.Val.is_data(v) == True{} : Bool}) -> Rd9Q0Tz.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Lg.run(n, Dp.Eval.code(), [Sv.Val.word(v, i), wk], SsQ.Here.state(own9, h), gs)):
  +word = Sv.Val.word(v, i)
  +run: Dp.Run = Dp.Run{x, n, Ss.Call.eval{v, fs}, [word, wk], h}
  Dp9Q0Tz.choose(own9, gs, run, 0n, word, True{}, Nt.Test.data{}, Sl.Ins.give(Rt.L(0n), Rt.L(1n)), Dp.Eval.exp(), {==},
    (%yes : {Nt.Test.run(Nt.Test.data{}, word, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(v, i, term, o1)),
    gives(own9, gs, v, x, fine, n, fs, h, live, room, i, wk, h1, hk, term, o1, gf, (%Equal.sym(Bool, Fl.Val.is_data(v), True{}, yes) : {Fl.Step.eval.if(_, Ss.Fix.bs(x), v, fs) == Fl.Step.ret(Ss.Fix.bs(x), v, fs) : Fl.Step}; {==}),
      (%Equal.sym(Bool, Fl.Val.is_data(v), True{}, yes) : {Th.Eval.then(_, v, fs) == Th.Then.pass{Ss.Give.call(v, fs)} : Th.Then}; {==})))

def other(+own9: Ow.Own, +gs: Cl.Funs(), +v: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +no: {Fl.Val.is_data(v) == False{} : Bool}, +no2: {Sv.Is.exp(v) == False{} : Bool}, +no3: {Sv.Is.ctor(v) == False{} : Bool}, +no4: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +no5: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +no6: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  +ret: {Fl.Step.eval(Ss.Fix.bs(x), v, fs) == Fl.Step.ret(Ss.Fix.bs(x), v, fs) : Fl.Step}, +to: {Th.Call.then(Ss.Call.eval{v, fs}) == Th.Then.pass{Ss.Give.call(v, fs)} : Th.Then}) -> Rd9Q0Tz.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Lg.run(n, Dp.Eval.code(), [Sv.Val.word(v, i), wk], SsQ.Here.state(own9, h), gs)):
  +word = Sv.Val.word(v, i)
  +run: Dp.Run = Dp.Run{x, n, Ss.Call.eval{v, fs}, [word, wk], h}
  Dp9Q0Tz.choose(own9, gs, run, 0n, word, False{}, Nt.Test.data{}, Sl.Ins.give(Rt.L(0n), Rt.L(1n)), Dp.Eval.exp(), {==},
    (%no : {Nt.Test.run(Nt.Test.data{}, word, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(v, i, term, o1)),
    Dp9Q0Tz.choose(own9, gs, run, 0n, word, False{}, Nt.Test.exp{}, Dp.Eval.thunk(), Dp.Eval.ctor(), {==},
      (%no2 : {Nt.Test.run(Nt.Test.exp{}, word, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.exp(v, i, Nt.Wd.none{}, term)),
    Dp9Q0Tz.choose(own9, gs, run, 0n, word, False{}, Nt.Test.is_ctor{}, Dp.Eval.split(), Dp.Eval.q0(), {==},
      (%no3 : {Nt.Test.run(Nt.Test.is_ctor{}, word, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.is_ctor(v, i, Nt.Wd.none{}, term)),
    Dp9Q0Tz.choose(own9, gs, run, 0n, word, False{}, Nt.Test.pair{Bk.Quan.Q0{}}, Dp.Eval.second(), Dp.Eval.q1(), {==}, no4,
    Dp9Q0Tz.choose(own9, gs, run, 0n, word, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Dp.Eval.first(Bk.Quan.Q1{}), Dp.Eval.q2(), {==}, no5,
    Dp9Q0Tz.choose(own9, gs, run, 0n, word, False{}, Nt.Test.pair{Bk.Quan.Q2{}}, Dp.Eval.first(Bk.Quan.Q2{}), Sl.Ins.give(Rt.L(0n), Rt.L(1n)), {==}, no6,
    gives(own9, gs, v, x, fine, n, fs, h, live, room, i, wk, h1, hk, term, o1, gf, ret, to)))))))

def thunk(+own9: Ow.Own, +gs: Cl.Funs(), +f: Nt.Fn, +vs: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.exp{f, vs}), Sv.Val.word(Fl.Val.exp{f, vs}, i)), +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(Fl.Val.exp{f, vs})), +o1: Ss.T(Re.Val.is_good(Fl.Val.exp{f, vs}, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +no: {Fl.Val.is_data(Fl.Val.exp{f, vs}) == False{} : Bool}) -> Rd9Q0Tz.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.exp{f, vs}, fs}, Lg.run(n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.exp{f, vs}, i), wk], SsQ.Here.state(own9, h), gs)):
  +word = Sv.Val.word(Fl.Val.exp{f, vs}, i)
  +run: Dp.Run = Dp.Run{x, n, Ss.Call.eval{Fl.Val.exp{f, vs}, fs}, [word, wk], h}
  Dp9Q0Tz.choose(own9, gs, run, 0n, word, False{}, Nt.Test.data{}, Sl.Ins.give(Rt.L(0n), Rt.L(1n)), Dp.Eval.exp(), {==},
    (%no : {Nt.Test.run(Nt.Test.data{}, word, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(Fl.Val.exp{f, vs}, i, term, o1)),
    Dp9Q0Tz.choose(own9, gs, run, 0n, word, True{}, Nt.Test.exp{}, Dp.Eval.thunk(), Dp.Eval.ctor(), {==},
      Sv.test.exp(Fl.Val.exp{f, vs}, i, Nt.Wd.none{}, term),
    Rk9Q0Tz.pass(own9, gs, h, x, n, Ss.Call.eval{Fl.Val.exp{f, vs}, fs}, Ss.Call.block{f, Fl.Way.exp{}, vs, fs}, Lg.run(n, Dp.Eval.thunk(), [Sv.Val.word(Fl.Val.exp{f, vs}, i), wk], SsQ.Here.state(own9, h), gs), {==}, Inl{{==}}, {==}, _ => Sh.le.up(Nu.n17(), Gc.Tree.words(Re.Pair.trees(Re.Tree.of(Fl.Val.exp{f, vs}), Re.Frames.tree(fs)))), Mk9Q0Tz.turns(own9, gs, h, x, n, fs, Ss.Call.block{f, Fl.Way.exp{}, vs, fs}, Lg.run(n, Dp.Eval.thunk(), [Sv.Val.word(Fl.Val.exp{f, vs}, i), wk], SsQ.Here.state(own9, h), gs), K.le.refl(Tp.Len(fs)), Mk9Q0Tz.thunk(own9, gs, x, fine, n, f, vs, fs, Rt.L(0n), Rt.L(1n), [Sv.Val.word(Fl.Val.exp{f, vs}, i), wk], h, (live, Sh.room.less(h, 0n, 3n, room)), i, SeQ.exp.loc(own9, h, 0n, [Sv.Val.word(Fl.Val.exp{f, vs}, i), wk], Sv.Val.word(Fl.Val.exp{f, vs}, i), {==}), h1, o1, gf, term, wk, SeQ.exp.loc(own9, h, 1n, [Sv.Val.word(Fl.Val.exp{f, vs}, i), wk], wk, {==}), hk)))))

def pair.last(+own9: Ow.Own, +gs: Cl.Funs(), +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +i: Sv.Ad, +wk: Nt.Wd, +gf: Ss.T(SgQ.Frames.good(own9, fs)), +f: Nt.Fn, +c: Fl.Val, +oc: Ss.T(Re.Val.is_good(c, Re.Place.value{})), +i1: Nat, +d: Fl.Val, +td: Ss.T(Fl.Val.is_term(d)), +od: Ss.T(Re.Val.is_good(d, Re.Place.value{})), +step: {Ss.Call.step(Ss.Fix.bs(x), Ss.Call.eval{Fl.Val.tup{q, a, b}, fs}) == Fl.Step.next{Rk.Eval.state(d, Con{Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}, fs})} : Fl.Step}, +w: Nt.Wd, +h3: Ss.Here, +live3: SsQTz.Here.tight(own9, x, h3), +hw: SsQ.Here.holds(own9, h3, Re.Frames.tree(Con{Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}, fs}), w), s3: NwQ.Since(own9, x, h, h3), fr: Nw.Fresh(own9, h, w), has: Hp.Ex(Sv.Ad, j => StQ.Has(own9, h3, [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk, w], Nt.Exp.load{Rt.L(0n), i1}, d, j))) ->
  Rd9Q0Tz.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.tup{q, a, b}, fs}, Lg.Log(Nt.Cell.frame{}, w, Lg.run(n, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), i1}, Rt.L(2n)]), [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk, w], SsQ.Here.state(own9, h3), gs))):
  match has:
    case Tuple{+j, Tuple{+g, +hd}}:
      Rk9Q0Tz.next(own9, gs, h, x, n, Ss.Call.eval{Fl.Val.tup{q, a, b}, fs}, Rk.Eval.state(d, Con{Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}, fs}), Ss.Call.eval{d, Con{Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}, fs}}, Lg.Log(Nt.Cell.frame{}, w, Lg.run(n, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), i1}, Rt.L(2n)]), [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk, w], SsQ.Here.state(own9, h3), gs)), step, Rk.state.step(Ss.Fix.bs(x), d, Con{Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}, fs}, td), Inr{(d, (Con{Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}, fs}, ({==}, {==})))}, Con{Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}, Nil{}}, {==}, good => Wo.eval(d, Con{Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}, fs}, good),
        Mk9Q0Tz.note.makes(own9, gs, h, h3, x, n, w, Ss.Call.eval{d, Con{Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}, fs}}, Lg.run(n, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), i1}, Rt.L(2n)]), [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk, w], SsQ.Here.state(own9, h3), gs), Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}, fs, {==}, s3, fr, Mk9Q0Tz.eval.rt.at(own9, gs, x, fine, n, Con{Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}, fs}, d, Nt.Exp.load{Rt.L(0n), i1}, Rt.L(2n), [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk, w], h3, live3, j, g, hd, od, SgQ.push(own9, Fl.Val.con{c, Fl.Val.nil{}}, fs, K.and.i(Re.Val.is_good(c, Re.Place.value{}), True{}, oc, {==}), gf), td, w, SeQ.exp.loc(own9, h3, 2n, [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk, w], w, {==}), hw)))

def pair.go(+own9: Ow.Own, +gs: Cl.Funs(), +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.tup{q, a, b}), Sv.Val.word(Fl.Val.tup{q, a, b}, i)), +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +f: Nt.Fn, +i0: Nat, +c: Fl.Val, +oc: Ss.T(Re.Val.is_good(c, Re.Place.value{})), +i1: Nat, +d: Fl.Val, +td: Ss.T(Fl.Val.is_term(d)), +od: Ss.T(Re.Val.is_good(d, Re.Place.value{})), +at1: {Hp.Tree.at(Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), i1) == Some{Re.Tree.of(d)} : Maybe<&2, Gc.Tree>}, +step: {Ss.Call.step(Ss.Fix.bs(x), Ss.Call.eval{Fl.Val.tup{q, a, b}, fs}) == Fl.Step.next{Rk.Eval.state(d, Con{Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}, fs})} : Fl.Step}, has: Hp.Ex(Sv.Ad, j => StQ.Has(own9, h, [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk], Nt.Exp.load{Rt.L(0n), i0}, c, j))) -> Rd9Q0Tz.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.tup{q, a, b}, fs}, Lg.run(n, Rt.Frame(f, Rt.L(1n), Nt.Exp.load{Rt.L(0n), i0}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), i1}, Rt.L(2n)])), [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk], SsQ.Here.state(own9, h), gs)):
  match has:
    case Tuple{+j, Tuple{+g, +hc}}:
      Tk9Q0Tz.frame(own9, gs, x, fine, n, h, live, room, f, Rt.L(1n), Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), i1}, Rt.L(2n)]), [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk], wk, SeQ.exp.loc(own9, h, 1n, [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk], wk, {==}), fs, hk, gf, c, Nt.Exp.load{Rt.L(0n), i0}, j, g, hc, r => Rd9Q0Tz.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.tup{q, a, b}, fs}, r),
        +w => +h3 => +live3 => +after => since => fr => +hw => pair.last(own9, gs, q, a, b, x, fine, n, fs, h, i, wk, gf, f, c, oc, i1, d, td, od, step, w, h3, (live3, ShQ.room.after(own9, 3n, h, h3, after, 0n, room)), hw, since, fr, Own9QTz.part(own9, x, fine, h3, live3, q, a, b, i, ShQ.keep(own9, 3n, h, h3, after, Re.Tree.of(Fl.Val.tup{q, a, b}), Sv.Val.word(Fl.Val.tup{q, a, b}, i), h1), i1, d, at1, [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk, w], SeQ.exp.loc(own9, h3, 0n, [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk, w], Sv.Val.word(Fl.Val.tup{q, a, b}, i), {==}))))

def pair.of(+own9: Ow.Own, +gs: Cl.Funs(), +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.tup{q, a, b}), Sv.Val.word(Fl.Val.tup{q, a, b}, i)), +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +f: Nt.Fn, +i0: Nat, +c: Fl.Val, +oc: Ss.T(Re.Val.is_good(c, Re.Place.value{})), +i1: Nat, +d: Fl.Val, +td: Ss.T(Fl.Val.is_term(d)), +od: Ss.T(Re.Val.is_good(d, Re.Place.value{})), +at1: {Hp.Tree.at(Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), i1) == Some{Re.Tree.of(d)} : Maybe<&2, Gc.Tree>}, +step: {Ss.Call.step(Ss.Fix.bs(x), Ss.Call.eval{Fl.Val.tup{q, a, b}, fs}) == Fl.Step.next{Rk.Eval.state(d, Con{Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}, fs})} : Fl.Step}, +at0: {Hp.Tree.at(Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), i0) == Some{Re.Tree.of(c)} : Maybe<&2, Gc.Tree>}) -> Rd9Q0Tz.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.tup{q, a, b}, fs}, Lg.run(n, Rt.Frame(f, Rt.L(1n), Nt.Exp.load{Rt.L(0n), i0}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), i1}, Rt.L(2n)])), [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk], SsQ.Here.state(own9, h), gs)):
  pair.go(own9, gs, q, a, b, x, fine, n, fs, h, live, room, i, wk, h1, hk, gf, f, i0, c, oc, i1, d, td, od, at1, step, Own9QTz.part(own9, x, fine, h, live, q, a, b, i, h1, i0, c, at0, [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk], SeQ.exp.loc(own9, h, 0n, [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk], Sv.Val.word(Fl.Val.tup{q, a, b}, i), {==})))

def pair(+own9: Ow.Own, +gs: Cl.Funs(), q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.tup{q, a, b}), Sv.Val.word(Fl.Val.tup{q, a, b}, i)), +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(Fl.Val.tup{q, a, b})), +o1: Ss.T(Re.Val.is_good(Fl.Val.tup{q, a, b}, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +no: {Fl.Val.is_data(Fl.Val.tup{q, a, b}) == False{} : Bool}) -> Rd9Q0Tz.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.tup{q, a, b}, fs}, Lg.run(n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk], SsQ.Here.state(own9, h), gs)):
  match q:
    case Bk.Quan.Q0{}:
      +g3 = K.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), o1)
      +g2 = K.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), g3)
      +word = Sv.Val.word(Fl.Val.tup{Bk.Quan.Q0{}, a, b}, i)
      +run: Dp.Run = Dp.Run{x, n, Ss.Call.eval{Fl.Val.tup{Bk.Quan.Q0{}, a, b}, fs}, [word, wk], h}
      Dp9Q0Tz.choose(own9, gs, run, 0n, word, False{}, Nt.Test.data{}, Sl.Ins.give(Rt.L(0n), Rt.L(1n)), Dp.Eval.exp(), {==},
        (%no : {Nt.Test.run(Nt.Test.data{}, word, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(Fl.Val.tup{Bk.Quan.Q0{}, a, b}, i, term, o1)),
        Dp9Q0Tz.choose(own9, gs, run, 0n, word, False{}, Nt.Test.exp{}, Dp.Eval.thunk(), Dp.Eval.ctor(), {==}, {==},
        Dp9Q0Tz.choose(own9, gs, run, 0n, word, False{}, Nt.Test.is_ctor{}, Dp.Eval.split(), Dp.Eval.q0(), {==}, {==},
        Dp9Q0Tz.choose(own9, gs, run, 0n, word, True{}, Nt.Test.pair{Bk.Quan.Q0{}}, Dp.Eval.second(), Dp.Eval.q1(), {==}, {==},
        pair.of(own9, gs, Bk.Quan.Q0{}, a, b, x, fine, n, fs, h, live, room, i, wk, h1, hk, gf, Fl.Rt.pair_b(Bk.Quan.Q0{}), 0n, a, K.and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), g3), 1n, b, K.and.r(Fl.Val.is_term(a), Fl.Val.is_term(b), g2), K.and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), o1), {==}, (%Equal.sym(Bool, Fl.Val.is_data(Fl.Val.tup{Bk.Quan.Q0{}, a, b}), False{}, no) : {Fl.Step.eval.if(_, Ss.Fix.bs(x), Fl.Val.tup{Bk.Quan.Q0{}, a, b}, fs) == Fl.Step.next{Rk.Eval.state(b, Con{Fl.Frame{Fl.Rt.pair_b(Bk.Quan.Q0{}), Fl.Val.con{a, Fl.Val.nil{}}}, fs})} : Fl.Step}; {==}), {==})))))
    case Bk.Quan.Q1{}:
      +g3 = K.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), o1)
      +g2 = K.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), g3)
      +word = Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a, b}, i)
      +run: Dp.Run = Dp.Run{x, n, Ss.Call.eval{Fl.Val.tup{Bk.Quan.Q1{}, a, b}, fs}, [word, wk], h}
      Dp9Q0Tz.choose(own9, gs, run, 0n, word, False{}, Nt.Test.data{}, Sl.Ins.give(Rt.L(0n), Rt.L(1n)), Dp.Eval.exp(), {==},
        (%no : {Nt.Test.run(Nt.Test.data{}, word, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(Fl.Val.tup{Bk.Quan.Q1{}, a, b}, i, term, o1)),
        Dp9Q0Tz.choose(own9, gs, run, 0n, word, False{}, Nt.Test.exp{}, Dp.Eval.thunk(), Dp.Eval.ctor(), {==}, {==},
        Dp9Q0Tz.choose(own9, gs, run, 0n, word, False{}, Nt.Test.is_ctor{}, Dp.Eval.split(), Dp.Eval.q0(), {==}, {==},
        Dp9Q0Tz.choose(own9, gs, run, 0n, word, False{}, Nt.Test.pair{Bk.Quan.Q0{}}, Dp.Eval.second(), Dp.Eval.q1(), {==}, {==},
        Dp9Q0Tz.choose(own9, gs, run, 0n, word, True{}, Nt.Test.pair{Bk.Quan.Q1{}}, Dp.Eval.first(Bk.Quan.Q1{}), Dp.Eval.q2(), {==}, {==},
        pair.of(own9, gs, Bk.Quan.Q1{}, a, b, x, fine, n, fs, h, live, room, i, wk, h1, hk, gf, Fl.Rt.pair_a(Bk.Quan.Q1{}), 1n, b, K.and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), o1), 0n, a, K.and.l(Fl.Val.is_term(a), Fl.Val.is_term(b), g2), K.and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), g3), {==}, (%Equal.sym(Bool, Fl.Val.is_data(Fl.Val.tup{Bk.Quan.Q1{}, a, b}), False{}, no) : {Fl.Step.eval.if(_, Ss.Fix.bs(x), Fl.Val.tup{Bk.Quan.Q1{}, a, b}, fs) == Fl.Step.next{Rk.Eval.state(a, Con{Fl.Frame{Fl.Rt.pair_a(Bk.Quan.Q1{}), Fl.Val.con{b, Fl.Val.nil{}}}, fs})} : Fl.Step}; {==}), {==}))))))
    case Bk.Quan.Q2{}:
      +g3 = K.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), o1)
      +g2 = K.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), g3)
      +word = Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, a, b}, i)
      +run: Dp.Run = Dp.Run{x, n, Ss.Call.eval{Fl.Val.tup{Bk.Quan.Q2{}, a, b}, fs}, [word, wk], h}
      Dp9Q0Tz.choose(own9, gs, run, 0n, word, False{}, Nt.Test.data{}, Sl.Ins.give(Rt.L(0n), Rt.L(1n)), Dp.Eval.exp(), {==},
        (%no : {Nt.Test.run(Nt.Test.data{}, word, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(Fl.Val.tup{Bk.Quan.Q2{}, a, b}, i, term, o1)),
        Dp9Q0Tz.choose(own9, gs, run, 0n, word, False{}, Nt.Test.exp{}, Dp.Eval.thunk(), Dp.Eval.ctor(), {==}, {==},
        Dp9Q0Tz.choose(own9, gs, run, 0n, word, False{}, Nt.Test.is_ctor{}, Dp.Eval.split(), Dp.Eval.q0(), {==}, {==},
        Dp9Q0Tz.choose(own9, gs, run, 0n, word, False{}, Nt.Test.pair{Bk.Quan.Q0{}}, Dp.Eval.second(), Dp.Eval.q1(), {==}, {==},
        Dp9Q0Tz.choose(own9, gs, run, 0n, word, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Dp.Eval.first(Bk.Quan.Q1{}), Dp.Eval.q2(), {==}, {==},
        Dp9Q0Tz.choose(own9, gs, run, 0n, word, True{}, Nt.Test.pair{Bk.Quan.Q2{}}, Dp.Eval.first(Bk.Quan.Q2{}), Sl.Ins.give(Rt.L(0n), Rt.L(1n)), {==}, {==},
        pair.of(own9, gs, Bk.Quan.Q2{}, a, b, x, fine, n, fs, h, live, room, i, wk, h1, hk, gf, Fl.Rt.pair_a(Bk.Quan.Q2{}), 1n, b, K.and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), o1), 0n, a, K.and.l(Fl.Val.is_term(a), Fl.Val.is_term(b), g2), K.and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), g3), {==}, (%Equal.sym(Bool, Fl.Val.is_data(Fl.Val.tup{Bk.Quan.Q2{}, a, b}), False{}, no) : {Fl.Step.eval.if(_, Ss.Fix.bs(x), Fl.Val.tup{Bk.Quan.Q2{}, a, b}, fs) == Fl.Step.next{Rk.Eval.state(a, Con{Fl.Frame{Fl.Rt.pair_a(Bk.Quan.Q2{}), Fl.Val.con{b, Fl.Val.nil{}}}, fs})} : Fl.Step}; {==}), {==})))))))
