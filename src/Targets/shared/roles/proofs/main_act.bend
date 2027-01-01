# roles: Fun.act at the end of a row
# ==================================
#
# With no call that waits it goes on with a turn, and with a value that waits it settles the offer. The third way, a call that
# goes on after its offer, is in main_goes.bend and main_rests.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_enter.bend as En
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../Compiler/Select/proofs/sim_call.bend as Sc
import ../../../Pair/role.bend as Ro
import ../../../Pair/partner.bend as Pa
import ../cut.bend as Cu
import ../slots.bend as Sl2
import ../main.bend as Ma
import ../pays.bend as Py
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./talk_held.bend as Th
import ./mark.bend as Mk
import ./state.bend as St
import ./main_kept.bend as Ke
import ./main_mark.bend as Mm
import ./main_goes.bend as Mg
import ./main_rests.bend as Mr
import ./main_settle.bend as Se
import ./main_offerless.bend as Mt
import ../../../../Compiler/Runtime/proofs/gc_zero.bend as Dz
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ./main_settled.bend as Sd

# FACT a: nothing waits, so the input or the response goes to a turn, in the same state
def act.turn(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +b: Nat, +gs: R.Funs(), +found: Mg.Name(gs, Ma.Fun.act(b)), +e30: {Nt.Mem.get(m, 30n) == Nt.Wd.num{0n} : Nt.Wd}, +u: Nat) ->
  Gc.And({Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs) == Gc.Fn.run(u, Nt.Fn.rt{Rt.Rt.turn()}, [Nt.Mem.get(m, 27n)], R.St(m, r, g), gs) : Nt.Res}, {Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}):
  +ls = {[Mk.Regs.next(r)] : T.Mem()}
  +w = Nt.Mem.get(m, 27n)
  +h = {Ke.low.load(y, q, max, a, c, m, r, g, new, old, in, live, 30n, Nt.Wd.num{0n}, Mg.low.rest(), e30, ls) : R.Num(m, r, g, ls, Ma.Low.get(30n), 0n)}
  +l27 = {({==}, ({==}, {==})) : Ke.Is.low(27n)}
  +does = {(Mk.Regs.next(r), (Mg.next.exp(m, r, g, Nil{}),
    Inr{(R.test.of(m, r, g, ls, Nt.Test.eq{}, Ma.Low.get(30n), Rt.N(1n), 0n, 1n, False{}, h, {==}, {==}), Inr{(R.test.of(m, r, g, ls, Nt.Test.eq{}, Ma.Low.get(30n), Rt.N(2n), 0n, 2n, False{}, h, {==}, {==}),
      ([w], (Sc.exps.one(Ss.Here{m, r, g, new, old}, Ma.Low.get(27n), ls, w, Ke.low.load(y, q, max, a, c, m, r, g, new, old, in, live, 27n, w, l27, {==}, ls)), {==})))}) })) : Do.Does(Do.Fun.body(Ma.Fun.act(b)), u, Nil{}, R.St(m, r, g), gs, Gc.Fn.run(u, Nt.Fn.rt{Rt.Rt.turn()}, [w], R.St(m, r, g), gs))}
  (Do.fun.run(Ma.Fun.act(b), u, Nil{}, R.St(m, r, g), gs, Gc.Fn.run(u, Nt.Fn.rt{Rt.Rt.turn()}, [w], R.St(m, r, g), gs), found, {==}, does), Dz.fun(Ma.Fun.act(b), u, Nil{}, R.St(m, r, g), gs, Gc.Fn.run(u, Nt.Fn.rt{Rt.Rt.turn()}, [w], R.St(m, r, g), gs), found, {==}, {==}, does))

# With a value that waits
# -----------------------

# the heap when settle starts
def Rest.mem(+m: T.Mem()) -> T.Mem():
  Nt.Wds.set(m, 30n, Nt.Wd.num{0n})

def Rest.regs(+r: Gc.Regs) -> Gc.Regs:
  Hp.Regs.keep(r, Nt.Wd.nil{})

# the code: the words v and j of the cell go to settle
def act.settle(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +b: Nat, +gs: R.Funs(), +found: Mg.Name(gs, Ma.Fun.act(b)), +e30: {Nt.Mem.get(m, 30n) == Nt.Wd.num{2n} : Nt.Wd}, +u: Nat, +v: Nt.Wd, +j: Nt.Wd,
  +ev: {Nt.State.exp(R.St(Rest.mem(m), Rest.regs(r), g), Nt.Exp.load{Rt.L(0n), 2n}, [Mk.Regs.next(r)]) == Some{v} : Maybe<&2, Nt.Wd>}, +ej: {Nt.State.exp(R.St(Rest.mem(m), Rest.regs(r), g), Nt.Exp.load{Rt.L(0n), 1n}, [Mk.Regs.next(r)]) == Some{j} : Maybe<&2, Nt.Wd>}) ->
  Gc.And({Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs) == Gc.Fn.run(u, Nt.Fn.rt{Ma.Code.settle(b)}, [v, j], R.St(Rest.mem(m), Rest.regs(r), g), gs) : Nt.Res}, {Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}):
  +w = Mk.Regs.next(r)
  +ls = {[w] : T.Mem()}
  +h = {Ke.low.load(y, q, max, a, c, m, r, g, new, old, in, live, 30n, Nt.Wd.num{2n}, Mg.low.rest(), e30, ls) : R.Num(m, r, g, ls, Ma.Low.get(30n), 2n)}
  +z = {Gc.Fn.run(u, Nt.Fn.rt{Ma.Code.settle(b)}, [v, j], R.St(Rest.mem(m), Rest.regs(r), g), gs) : Nt.Res}
  +go = {Rt.Go(Ma.Code.settle(b), [Nt.Exp.load{Rt.L(0n), 2n}, Nt.Exp.load{Rt.L(0n), 1n}]) : Nt.Ins}
  +does = {(w, (Mg.next.exp(m, r, g, Nil{}),
    Inr{(R.test.of(m, r, g, ls, Nt.Test.eq{}, Ma.Low.get(30n), Rt.N(1n), 2n, 1n, False{}, h, {==}, {==}), Inl{(R.test.of(m, r, g, ls, Nt.Test.eq{}, Ma.Low.get(30n), Rt.N(2n), 2n, 2n, True{}, h, {==}, {==}),
      (30n, (Nt.Wd.num{0n}, (R.St(Rest.mem(m), r, g), ({==}, ({==}, (Ke.low.store(y, q, max, a, c, m, r, g, new, old, in, live, 30n, Nt.Wd.num{0n}, Mg.low.rest()),
        (Nt.Wd.nil{}, ({==}, (%Equal.sym(Nt.State, Nt.State.set(R.St(Rest.mem(m), r, g), Nt.Reg.next(), Nt.Wd.nil{}), R.St(Rest.mem(m), Rest.regs(r), g), Hp.set.next(Rest.mem(m), r, g, Nt.Wd.nil{})) : Do.Does(go, u, ls, _, gs, z);
          ([v, j], (Se.two.exps(Ss.Here{Rest.mem(m), Rest.regs(r), g, new, old}, Nt.Exp.load{Rt.L(0n), 2n}, Nt.Exp.load{Rt.L(0n), 1n}, ls, v, j, ev, ej), {==}))))))))))))}) })) : Do.Does(Do.Fun.body(Ma.Fun.act(b)), u, Nil{}, R.St(m, r, g), gs, z)}
  (Do.fun.run(Ma.Fun.act(b), u, Nil{}, R.St(m, r, g), gs, z, found, {==}, does), Dz.fun(Ma.Fun.act(b), u, Nil{}, R.St(m, r, g), gs, z, found, {==}, {==}, does))

def loose.rest(+m: T.Mem(), l: Mm.Loose(m)) -> Mm.Loose(Rest.mem(m)):
  match l:
    case Tuple{+d, Tuple{+c, Tuple{+k, Tuple{Tuple{e1, h1}, Tuple{Tuple{e2, h2}, Tuple{e3, h3}}}}}}:
      +w = {Nt.Wd.num{0n} : Nt.Wd}
      (d, (c, (k, ((Equal.trans(Nt.Wd, Nt.Mem.get(Rest.mem(m), 25n), Nt.Mem.get(m, 25n), Nt.Wd.num{d}, Me.get.other(m, 30n, 25n, w, {==}), e1), h1),
        ((Equal.trans(Nt.Wd, Nt.Mem.get(Rest.mem(m), 28n), Nt.Mem.get(m, 28n), Nt.Wd.num{c}, Me.get.other(m, 30n, 28n, w, {==}), e2), h2), (Equal.trans(Nt.Wd, Nt.Mem.get(Rest.mem(m), 38n), Nt.Mem.get(m, 38n), Nt.Wd.num{k}, Me.get.other(m, 30n, 38n, w, {==}), e3), h3))))))

def keep.room(r: Gc.Regs, +w: Nt.Wd, h: Gc.Regs.room(r, 0n)) -> Gc.Le(Gc.Regs.hp(Hp.Regs.keep(r, w)), Hp.Regs.lim(Hp.Regs.keep(r, w))):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h: h

# the parts are known: the words v and j of the cell
def waits.with(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, ds, ps}), +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +hp: Mm.Pays.fine(pays), +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(),
  +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +run: Ro.Run, +p: St.Place, +rest: List<&2, St.Row>, +t: Ro.Talk, +u: Nat, +v: Fl.Val, +fr: Fl.Frame, +cut: Nt.Fn, +o: Pa.Offer, +now: Th.Now, +done: {Mt.Now.is_done(now) == True{} : Bool}, +has: Th.Main.has(t, Con{Th.Mine{o, now}, St.Rows.mines(rest)}, ss, m),
  +at: St.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(pg), Ss.Give.call(v, Con{fr, St.Rows.real(rest)}))), +rf: St.Rows.fine(cs, run, rest), +good: Ss.T(Ss.Call.is_good(Ss.Give.call(v, Con{fr, St.Rows.role(b, rest)}))), +room: Gc.Regs.room(r, 0n), +fa: Mg.Name(gs, Ma.Fun.act(b)), +linked: Sd.Linked(b, pays, a, c, gs), +loose: Mm.Loose(m), +tk: St.Main.talks(t, p), +e30: {Nt.Mem.get(m, 30n) == Nt.Wd.num{2n} : Nt.Wd},
  pv: Hp.Ex(Nt.Wd, w => Gc.And({Nt.State.exp(R.St(Rest.mem(m), Rest.regs(r), g), Nt.Exp.load{Rt.L(0n), 2n}, [Mk.Regs.next(r)]) == Some{w} : Maybe<&2, Nt.Wd>}, Ah.Holds(Re.Tree.of(v), Rest.mem(m), new, old, w))),
  pj: Hp.Ex(Nt.Wd, w => Gc.And({Nt.State.exp(R.St(Rest.mem(m), Rest.regs(r), g), Nt.Exp.load{Rt.L(0n), 1n}, [Mk.Regs.next(r)]) == Some{w} : Maybe<&2, Nt.Wd>}, Ah.Holds(Se.Join.tree(b, cut, Re.Frames.tree(Con{fr, St.Rows.role(b, rest)})), Rest.mem(m), new, old, w)))) ->
  Gc.And(Gc.And({Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}, {Gc.Fn.run(1n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}), Sd.Over(now, St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, v, fr, cut, rest, t, u, Gc.Fn.run(2n+u, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs))):
  match pv pj:
    case Tuple{+vw, Tuple{+ev, +hv}} Tuple{+jw, Tuple{+ej, +hj}}:
      +m1 = {Rest.mem(m) : T.Mem()}
      +r1 = {Rest.regs(r) : Gc.Regs}
      +ro = {St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg} : St.Role}
      +live = {Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Hp.Live(y, q, max, r, g, new, old)}
      +e2 = {act.settle(y, q, max, a, c, m, r, g, new, old, in, live, b, gs, fa, e30, 1n+u, vw, jw, ev, ej) : Gc.And({Gc.Fn.run(2n+u, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs) == Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m1, r1, g), gs) : Nt.Res}, {Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res})}
      +e1 = {act.settle(y, q, max, a, c, m, r, g, new, old, in, live, b, gs, fa, e30, 0n, vw, jw, ev, ej) : Gc.And({Gc.Fn.run(1n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs) == Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m1, r1, g), gs) : Nt.Res}, {Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res})}
      +se = {Sd.settled(now, fr, y, q, max, ds, ps, fine, gs, b, pays, hp, a, c, in, cs, pg, ss, xs, m1, r1, g, new, old,
        Ke.next.stand(y, q, max, a, c, ss, xs, m1, r, g, new, old, Ke.low.stand(y, q, max, a, c, ss, xs, m, r, g, new, old, in, h, 30n, Nt.Wd.num{0n}, Mg.low.rest()), Nt.Wd.nil{}),
        run, p, rest, t, u, v, cut, vw, jw, o, done, Mr.has.same(t, Con{Th.Mine{o, now}, St.Rows.mines(rest)}, ss, m, m1, Me.get.other(m, 30n, 26n, Nt.Wd.num{0n}, {==}), has), at, rf, good, hv, hj, keep.room(r, Nt.Wd.nil{}, room), linked, loose.rest(m, loose), Me.get.same(m, 30n, Nt.Wd.num{0n}), tk) : Gc.And({Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m1, r1, g), gs) == Nt.Res.more{} : Nt.Res}, Sd.Over(now, ro, run, p, v, fr, cut, rest, t, u, Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m1, r1, g), gs)))}
      ((L.snd({Gc.Fn.run(1n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs) == Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m1, r1, g), gs) : Nt.Res}, {Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}, e1), Equal.trans(Nt.Res, Gc.Fn.run(1n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs), Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m1, r1, g), gs), Nt.Res.more{}, L.fst({Gc.Fn.run(1n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs) == Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m1, r1, g), gs) : Nt.Res}, {Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}, e1), L.fst({Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m1, r1, g), gs) == Nt.Res.more{} : Nt.Res}, Sd.Over(now, ro, run, p, v, fr, cut, rest, t, u, Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m1, r1, g), gs)), se))),
        (%Equal.sym(Nt.Res, Gc.Fn.run(2n+u, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs), Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m1, r1, g), gs), L.fst({Gc.Fn.run(2n+u, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs) == Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m1, r1, g), gs) : Nt.Res}, {Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}, e2)) : Sd.Over(now, ro, run, p, v, fr, cut, rest, t, u, _); L.snd({Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m1, r1, g), gs) == Nt.Res.more{} : Nt.Res}, Sd.Over(now, ro, run, p, v, fr, cut, rest, t, u, Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m1, r1, g), gs)), se)))

# FACT c: after the commands of a row that had the answer, the frame that waited goes on. u: the steps left
def waits.run(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, ds, ps}), +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +hp: Mm.Pays.fine(pays), +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(),
  +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +run: Ro.Run, +p: St.Place, +rest: List<&2, St.Row>, +t: Ro.Talk, +u: Nat, +v: Fl.Val, +fr: Fl.Frame, +cut: Nt.Fn, +o: Pa.Offer, +now: Th.Now, +done: {Mt.Now.is_done(now) == True{} : Bool}, +has: Th.Main.has(t, Con{Th.Mine{o, now}, St.Rows.mines(rest)}, ss, m),
  +at: St.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(pg), Ss.Give.call(v, Con{fr, St.Rows.real(rest)}))), +rf: St.Rows.fine(cs, run, rest), +good: Ss.T(Ss.Call.is_good(Ss.Give.call(v, Con{St.Join.frame(b, cut), Con{fr, St.Rows.role(b, rest)}}))), +room: Gc.Regs.room(r, 0n), +fa: Mg.Name(gs, Ma.Fun.act(b)), +linked: Sd.Linked(b, pays, a, c, gs), +loose: Mm.Loose(m), +tk: St.Main.talks(t, p), +e30: {Nt.Mem.get(m, 30n) == Nt.Wd.num{2n} : Nt.Wd},
  +next: Ah.Holds(St.Kept.tree(Nt.Wd.hdr{3n, Nt.Fn.rt{Ma.Code.join(b)}}, Re.Pair.trees(Re.Frames.tree(Con{St.Join.frame(b, cut), Con{fr, St.Rows.role(b, rest)}}), Re.Tree.of(v))), m, new, old, Mk.Regs.next(r))) ->
  Gc.And(Gc.And({Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}, {Gc.Fn.run(1n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}), Sd.Over(now, St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, v, fr, cut, rest, t, u, Gc.Fn.run(2n+u, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs))):
  +m1 = {Rest.mem(m) : T.Mem()}
  +r1 = {Rest.regs(r) : Gc.Regs}
  +w = Mk.Regs.next(r)
  +jt = {Re.Frames.tree(Con{St.Join.frame(b, cut), Con{fr, St.Rows.role(b, rest)}}) : Gc.Tree}
  +zs = {Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{3n, Nt.Fn.rt{Ma.Code.join(b)}}}, Re.Pair.trees(jt, Re.Tree.of(v))} : Gc.Tree}
  +h1 = {Ss.Here{m1, r1, g, new, old} : Ss.Here}
  +x = {Ss.Fix{y, q, max, ds, ps} : Ss.Fix}
  +s1 = {Ke.next.stand(y, q, max, a, c, ss, xs, m1, r, g, new, old, Ke.low.stand(y, q, max, a, c, ss, xs, m, r, g, new, old, in, h, 30n, Nt.Wd.num{0n}, Mg.low.rest()), Nt.Wd.nil{}) : Ke.Stand(y, q, max, a, c, ss, xs, m1, r1, g, new, old)}
  +l1 = {Mg.here.live(y, q, max, ds, ps, a, c, ss, xs, m1, r1, g, new, old, s1) : Ss.Here.live(x, h1)}
  +n1 = {Ah.keep(Gc.Tree.cell{Nt.Cell.frame{}, False{}, zs}, m, new, old, m1, new, old, Ke.low.keeps(y, q, max, a, c, m, r, g, new, old, in, Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h), 30n, Nt.Wd.num{0n}, Mg.low.rest()), w, next) : Ah.Holds(Gc.Tree.cell{Nt.Cell.frame{}, False{}, zs}, m1, new, old, w)}
  waits.with(y, q, max, ds, ps, fine, gs, b, pays, hp, a, c, in, cs, pg, ss, xs, m, r, g, new, old, h, run, p, rest, t, u, v, fr, cut, o, now, done, has, at, rf, Sd.give.good(b, v, fr, cut, St.Rows.role(b, rest), good), room, fa, linked, loose, tk, e30,
    Sh.load(x, fine, h1, l1, Nt.Cell.frame{}, {==}, False{}, zs, w, n1, 2n, Re.Tree.of(v), {==}, Sp.tree.value(v), Rt.L(0n), [w], Mg.loc.zero(h1, w, Nil{})),
    Sh.load(x, fine, h1, l1, Nt.Cell.frame{}, {==}, False{}, zs, w, n1, 1n, jt, {==}, Sp.frames.value(Con{St.Join.frame(b, cut), Con{fr, St.Rows.role(b, rest)}}), Rt.L(0n), [w], Mg.loc.zero(h1, w, Nil{})))

def Slots.both(+b: Nat, +pays: Py.Pays, sl: Sl2.Slots, +gs: R.Funs()) -> Data:
  match sl:
    case Sl2.Slots{+a, +c}: Gc.And(Mg.Name(gs, Ma.Fun.act(b)), Sd.Linked(b, pays, a, c, gs))

# FACT c, for the relation: the value v of the call waited in Reg.next for the offer of the frame on top
def waits(x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +hp: Mm.Pays.fine(pays), sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, run: Ro.Run, +t: Ro.Talk, +p: St.Place, +v: Fl.Val, +fr: Fl.Frame, +cut: Nt.Fn, +path: Pa.Path, +k: Nat, +real: Pa.Offer, +o: Pa.Offer, +now: Th.Now, +rest: List<&2, St.Row>, h: Ss.Here,
  linked: Slots.both(b, pays, sl, gs), fine: Ss.Fix.fine(x), in: Mr.Slots.fine(x, sl), same: Mr.Same(run, pg), still: Mr.Main.still(St.Role{x, gs, b, sl, cs, pg}, run, t, p, St.Rest.waits{v}, Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}, h), +tk: St.Main.talks(t, p),
  +done: {Mt.Now.is_done(now) == True{} : Bool}, room: Ss.Here.room(h, 0n), loose: Mm.Loose(Mr.Here.mem(h)), +u: Nat) ->
  Gc.And(Gc.And({Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(h), gs) == Nt.Res.more{} : Nt.Res}, {Gc.Fn.run(1n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(h), gs) == Nt.Res.more{} : Nt.Res}), Sd.Over(now, St.Role{x, gs, b, sl, cs, pg}, run, p, v, fr, cut, rest, t, u, Gc.Fn.run(2n+u, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(h), gs))):
  match x sl run h linked fine in same still room loose:
    case Ss.Fix{+y, +q, +max, +ds, +ps} Sl2.Slots{+a, +c} Ro.Run{+qq, +pp, +i, +us} Ss.Here{+m, +r, +g, +new, +old} Tuple{+fa, +fl} +fine +in e Tuple{+at, Tuple{Tuple{Tuple{_, +good}, Tuple{_, +rf}}, Tuple{Tuple{_, Tuple{+ss, Tuple{Tuple{+xs, +tb}, Tuple{+has, +fo}}}}, Tuple{+e30, Tuple{+live, +next}}}}} +room +loose:
      waits.run(y, q, max, ds, ps, fine, gs, b, pays, hp, a, c, in, cs, pg, ss, xs, m, r, g, new, old, Mr.stand.of(y, q, max, ds, ps, a, c, ss, xs, m, r, g, new, old, live, tb, fo), Ro.Run{qq, pp, i, us}, p, rest, t, u, v, fr, cut, o, now, done, has,
        (%e : St.Run.at(Ro.Run{qq, pp, i, us}, p, Ss.Call.step(Fs.Prog.blocks(_), Ss.Give.call(v, Con{fr, St.Rows.real(rest)}))); at), rf, good, room, fa, fl, loose, tk, e30, next)

# FACT a, for the relation: nothing waits, so Rt.turn gets the bytes that the row brought. s: nothing ran yet, or a request was asked
def turns(x: Ss.Fix, +gs: R.Funs(), +b: Nat, sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +run: Ro.Run, +t: Ro.Talk, +p: St.Place, +s: St.Rest, +rs: List<&2, St.Row>, h: Ss.Here, +fa: Mg.Name(gs, Ma.Fun.act(b)), in: Mr.Slots.fine(x, sl), still: Mr.Main.still(St.Role{x, gs, b, sl, cs, pg}, run, t, p, s, rs, h), +e: {St.Rest.number(s) == 0n : Nat}, +u: Nat) ->
  Gc.And({Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(h), gs) == Gc.Fn.run(u, Nt.Fn.rt{Rt.Rt.turn()}, [Nt.Mem.get(Mr.Here.mem(h), 27n)], Ss.Here.state(h), gs) : Nt.Res}, {Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(h), gs) == Nt.Res.more{} : Nt.Res}):
  match x sl h in still:
    case Ss.Fix{+y, +q, +max, +ds, +ps} Sl2.Slots{+a, +c} Ss.Here{+m, +r, +g, +new, +old} +in Tuple{_, Tuple{_, Tuple{_, Tuple{+e30, Tuple{+live, _}}}}}:
      act.turn(y, q, max, a, c, m, r, g, new, old, in, Sh.live.out(y, q, max, ds, ps, m, r, g, new, old, live), b, gs, fa, (%e : {Nt.Mem.get(m, 30n) == Nt.Wd.num{_} : Nt.Wd}; e30), u)
