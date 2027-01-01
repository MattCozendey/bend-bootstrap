# A call that goes to the collector starts again
# ==============================================
#
# A function that asks for more words than there are goes to Rt.collect, and this one starts it again. FACT open.law: then the lane stands at the same call again, with the words of it where they went, and with the first i of its watched frames (Landed); or the
# run ends before, with no steps or with no memory. There the function has its room, so it goes to no collector again, and ./behind_law.bend speaks of the rest.

import Base
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ./marks.bend as Mk
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../lane_law.bend as Me0
import ./lanes_block.bend as Bl0
import ../kept_here.bend as Hk
import ../lanes_block.bend as Bl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../lane_funs.bend as Lf
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../lane_here.bend as He
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Native/proofs/passes.bend as P
import ./sim_spec.bend as Ss0
import ../lane_far.bend as Fa
import ../../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../../Compiler/Runtime/proofs/lane_own.bend as Lo
import ../lane_tight.bend as Ti
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../lane_named.bend as Nm
import ../lane_next.bend as Nx
import ../seen_far/plain_lane_enter.bend as En0
import ../../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../../shared/roles/proofs/block_entry.bend as Be
import ../../../../../Compiler/Select/proofs/sim_entry.bend as E
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_block.bend as Bk
import ../../../../../Compiler/Select/proofs/sim_found.bend as Fd
import ../../../../../Compiler/Select/proofs/sim_dispatch.bend as Dp
import ./asks.bend as As9
import ./lane_law.bend as Wl
import ../seen_far/plain_lane_again.bend as An
import ../../../../../Shared/proofs/numop.bend as Np

def Landed(+own9: Gv9.Wide, x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Me0.Words(), +o: Ss.Go, +n: Nat, +j: Nat, +us: Me0.Words(), +k: Ss.Here, +i: Nat) -> Data:
  Gc.And(Gc.And(Bl.Kept(p, c, zs, i), {n == 2n+j : Nat}), Gc.And(Bl0.Goes.on(own9, x, p, h, n, o, ws, j, o, us, k), Gc.And(Gc.And(Bl.Lane.tight(x, p, k, Lc.take(i, zs)), Bl.Lane.all(p, k, Ss.Call.trees(c), us)),
    Gc.And(Bl.Lane.stays(p, h, k), {As9.Asks(As9.Call.room(Ss.Fix.bs(x), c), As9.Here.regs(k)) == False{} : Bool}))))

def Goal(+own9: Gv9.Wide, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Me0.Words(), +o: Ss.Go, +n: Nat, +z: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), n, z), Gc.Alt(Hp.Ex(Nt.State, s => {z == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}), Hp.Ex(Nat, j => Hp.Ex(Me0.Words(), us => Hp.Ex(Ss.Here, k => Hp.Ex(Nat, i => Landed(own9, x, p, h, zs, c, ws, o, n, j, us, k, i)))))))

def room.has(m0: Nat, r: Gc.Regs, h: Gc.Regs.room(r, m0)) -> {As9.Asks(m0, r) == False{} : Bool}:
  match m0 r h:
    case 0n _ _:
      {==}
    case 1n+(+a) Gc.Regs{+hp, +lim, _, _, _, _, _, _} h:
      Np.nle(Nat.add(1n+a, hp), lim, h)

def started.at(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Me0.Words(), +ks: Me0.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +zs: Gc.Tree, +st: Me0.Bls(), +ps: Me0.Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Me0.Words(), +f: Nt.Fn, +C: Nt.Ins, +i: Nat, +m2: Me0.Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Me0.Spots(), +old2: Me0.Spots(), +p: Nat, +ws2: Me0.Words(), e: An.Starts(True{}, Hk.Wd(y, q, w, ks, max, n9), us, far, m, r, g, new, old, Lf.Funs(y, st, ps), f, ws, n, C, p, Ss.Here{m2, r2, g2, new2, old2}, ws2)) -> Gc.And({n == 2n+p : Nat}, Gv9.Passes(Hk.Wd(y, q, w, ks, max, n9), n, C, ws, Bl.Lane.state(Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}), Lf.Funs(y, st, ps), P.Stop{p, f, ws2, Bl.Lane.state(Bl.Where{q, us, ks, w, x, far}, Ss.Here{m2, r2, g2, new2, old2})})):
  match e:
    case Tuple{+e, pass}:
      (e, (%Equal.sym(Hp.Eng, Bl.Far.eng(far, g), Fa.Eng(far, g), Ti.far.eng(far, g)) : Gv9.Passes(Hk.Wd(y, q, w, ks, max, n9), n, C, ws, Lm.St(m, r, _, us), Lf.Funs(y, st, ps), P.Stop{p, f, ws2, Bl.Lane.state(Bl.Where{q, us, ks, w, x, far}, Ss.Here{m2, r2, g2, new2, old2})});
        (%Equal.sym(Hp.Eng, Bl.Far.eng(far, g2), Fa.Eng(far, g2), Ti.far.eng(far, g2)) : Gv9.Passes(Hk.Wd(y, q, w, ks, max, n9), n, C, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps), P.Stop{p, f, ws2, Lm.St(m2, r2, _, us)}); pass)))

def land.at(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Me0.Words(), +ks: Me0.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +zs: Gc.Tree, +st: Me0.Bls(), +ps: Me0.Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Me0.Words(), +f: Nt.Fn, +C: Nt.Ins, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +code: {Nt.Fun.code(Nt.Fun.find(Lf.Funs(y, st, ps), f), List.length(&2, Nt.Wd, ws)) == Some{C} : Maybe<&2, Nt.Ins>}, +i: Nat, +m2: Me0.Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Me0.Spots(), +old2: Me0.Spots(), +p: Nat, +ws2: Me0.Words(), +er: {As9.Asks(As9.Call.room(Lf.Blocks(st, ps), c), r2) == False{} : Bool},
  md: Me0.Mid(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p, ws2), e: Gc.And({n == 2n+p : Nat}, Gv9.Passes(Hk.Wd(y, q, w, ks, max, n9), n, C, ws, Bl.Lane.state(Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}), Lf.Funs(y, st, ps), P.Stop{p, f, ws2, Bl.Lane.state(Bl.Where{q, us, ks, w, x, far}, Ss.Here{m2, r2, g2, new2, old2})}))) -> Landed(Hk.Wd(y, q, w, ks, max, n9), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs, c, ws, o, n, p, ws2, Ss.Here{m2, r2, g2, new2, old2}, i):
  match md e:
    case Tuple{+kept, Tuple{+side, Tuple{+stays, Tuple{_, Tuple{+h2, _}}}}} Tuple{+e, pass}:
      ((kept, e), ((f, (C, (f, (names, (code, (names, pass)))))), ((Ti.tight(y, max, q, us, ks, w, x, far, m2, r2, g2, new2, old2, Lc.take(i, zs), st, ps, side), Ti.all.to(Ss.Call.trees(c), m2, new2, old2, ks, ws2, h2)), (stays, er))))

def land(+n9: Nat, l: Ss.Here, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Me0.Words(), +ks: Me0.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +zs: Gc.Tree, +st: Me0.Bls(), +ps: Me0.Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Me0.Words(), +f: Nt.Fn, +m0: Nat, +C: Nt.Ins, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +code: {Nt.Fun.code(Nt.Fun.find(Lf.Funs(y, st, ps), f), List.length(&2, Nt.Wd, ws)) == Some{C} : Maybe<&2, Nt.Ins>}, +gc: Ss.T(Ss.Call.is_good(c)), +wf: Bl.Where.fine(Bl.Where{q, us, ks, w, x, far}, zs), +holds: Lo.Holds.all(Ss.Call.trees(c), m, new, old, ks, ws), +er: {As9.Call.room(Lf.Blocks(st, ps), c) == m0 : Nat},
  +p: Nat, +i: Nat, +ws2: Me0.Words(), +rd: En0.Ready(Hk.Wd(y, q, w, ks, max, n9), y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, Ss.Call.trees(c), m0, n, p, i, l, ws2, ws), e: An.Starts(True{}, Hk.Wd(y, q, w, ks, max, n9), us, far, m, r, g, new, old, Lf.Funs(y, st, ps), f, ws, n, C, p, l, ws2)) -> Landed(Hk.Wd(y, q, w, ks, max, n9), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs, c, ws, o, n, p, ws2, l, i):
  match l:
    case Ss.Here{+m2, +r2, +g2, +new2, +old2}:
      land.at(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, f, C, names, code, i, m2, r2, g2, new2, old2, p, ws2, (%Equal.sym(Nat, As9.Call.room(Lf.Blocks(st, ps), c), m0, er) : {As9.Asks(_, r2) == False{} : Bool}; room.has(m0, r2, Wl.ready.room(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p, ws2, m0, rd))),
        Wl.mid.of(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p, ws2, m0, gc, wf, holds, rd), started.at(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, f, C, i, m2, r2, g2, new2, old2, p, ws2, e))

def start(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Me0.Words(), +ks: Me0.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +zs: Gc.Tree, +st: Me0.Bls(), +ps: Me0.Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Me0.Words(), +fine: Nm.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +lanes: Bl.Fix.lanes(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +wf: Bl.Where.fine(Bl.Where{q, us, ks, w, x, far}, zs), +holds: Lo.Holds.all(Ss.Call.trees(c), m, new, old, ks, ws), +gc: Ss.T(Ss.Call.is_good(c)), +z: Nt.Res, +ez: {z == Ss0.Go.run(Hk.Wd(y, q, w, ks, max, n9), n, o, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)) : Nt.Res}, +f: Nt.Fn, +m0: Nat, +n0: Nat, +c0: Nt.Ins, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +en: {Gc.Tree.count(Ss.Call.trees(c)) == n0 : Nat}, +few: Gc.Le(n0, Nu.n40()),
  +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(Lf.Funs(y, st, ps), f) == Some{Sl.Fun.of(m0, f, n0, c0)} : Maybe<&2, Nt.Fun>}, +nb: {Ck.Is.bulk(f) == False{} : Bool}, +er: {As9.Call.room(Lf.Blocks(st, ps), c) == m0 : Nat}, +yes: {As9.Asks(As9.Call.room(Lf.Blocks(st, ps), c), r) == True{} : Bool}) -> Goal(Hk.Wd(y, q, w, ks, max, n9), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs, c, ws, o, n, z):
  +len = {Equal.trans(Nat, List.length(&2, Nt.Wd, ws), Gc.Tree.count(Ss.Call.trees(c)), n0, Ti.all.count(Ss.Call.trees(c), m, new, old, ks, ws, holds), en) : {List.length(&2, Nt.Wd, ws) == n0 : Nat}}
  +begin = {Wl.begins(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, f, m0, n0, c0, names, found, len, nb) : {Ss0.Go.run(Hk.Wd(y, q, w, ks, max, n9), n, o, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)) == Gv9.Ins.run(Hk.Wd(y, q, w, ks, max, n9), n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)) : Nt.Res}}
  +ez2 = {Equal.trans(Nt.Res, z, Ss0.Go.run(Hk.Wd(y, q, w, ks, max, n9), n, o, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)), Gv9.Ins.run(Hk.Wd(y, q, w, ks, max, n9), n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)), ez, begin) : {z == Gv9.Ins.run(Hk.Wd(y, q, w, ks, max, n9), n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)) : Nt.Res}}
  +y2 = {(%er : {As9.Asks(_, r) == True{} : Bool}; yes) : {As9.Asks(m0, r) == True{} : Bool}}
  An.enter(Hk.Wd(y, q, w, ks, max, n9), m0, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, Ss.Call.trees(c), Lf.Funs(y, st, ps), f, n0, c0, ws, Hk.side.to(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, side), Me0.given.of(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, fine, lanes, wf, (%Equal.sym(Nat, Gc.Tree.count(Ss.Call.trees(c)), n0, en) : Gc.Le(_, Nu.n40()); few)), holds, en, len, small, found, Goal(Hk.Wd(y, q, w, ks, max, n9), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs, c, ws, o, n, z), n,
    e => lt => Inl{(Equal.trans(Nt.Res, z, Gv9.Ins.run(Hk.Wd(y, q, w, ks, max, n9), n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)), Nt.Res.more{}, ez2, e), lt)},
    +s => e => Inr{Inl{(s, Equal.trans(Nt.Res, z, Gv9.Ins.run(Hk.Wd(y, q, w, ks, max, n9), n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)), Nt.Res.ret{Nt.Status.memory(), s}, ez2, e))}},
    +p => +i => +l => +ws2 => rd => e => eq => pass => Inr{Inr{(p, (ws2, (l, (i, land(n9, l, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, f, m0, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), names, Nx.code.of(m0, f, n0, c0, ws, Lf.Funs(y, st, ps), found, len), gc, wf, holds, er, p, i, ws2, rd,
      (%y2 : An.Starts(_, Hk.Wd(y, q, w, ks, max, n9), us, far, m, r, g, new, old, Lf.Funs(y, st, ps), f, ws, n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), p, l, ws2); e))))))}}, Hk.side.rule(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, side))

def eval.law(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Me0.Words(), +ks: Me0.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +zs: Gc.Tree, +st: Me0.Bls(), +ps: Me0.Pts(), +n: Nat, +o: Ss.Go, +ws: Me0.Words(), +fine: Nm.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +lanes: Bl.Fix.lanes(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +wf: Bl.Where.fine(Bl.Where{q, us, ks, w, x, far}, zs), +z: Nt.Res, +ez: {z == Ss0.Go.run(Hk.Wd(y, q, w, ks, max, n9), n, o, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)) : Nt.Res}, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +holds: Lo.Holds.all(Ss.Call.trees(Ss.Call.eval{v, fs}), m, new, old, ks, ws), +gc: Ss.T(Ss.Call.is_good(Ss.Call.eval{v, fs})), +names: {Ss.Go.fn(o) == Some{Nt.Fn.rt{Sl.Rt.eval()}} : Maybe<&2, Nt.Fn>}, +yes: {As9.Asks(As9.Call.room(Lf.Blocks(st, ps), Ss.Call.eval{v, fs}), r) == True{} : Bool}) -> Goal(Hk.Wd(y, q, w, ks, max, n9), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs, Ss.Call.eval{v, fs}, ws, o, n, z):
  start(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, Ss.Call.eval{v, fs}, n, o, ws, fine, lanes, side, wf, holds, gc, z, ez, Nt.Fn.rt{Sl.Rt.eval()}, Nat.add(3n, Fl.Split.room()), 2n, Dp.Eval.code(), names, {==}, {==}, {==}, {==}, {==}, {==}, yes)

def apply.law(+n9: Nat, t: Bool, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Me0.Words(), +ks: Me0.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +zs: Gc.Tree, +st: Me0.Bls(), +ps: Me0.Pts(), +n: Nat, +o: Ss.Go, +ws: Me0.Words(), +fine: Nm.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +lanes: Bl.Fix.lanes(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +wf: Bl.Where.fine(Bl.Where{q, us, ks, w, x, far}, zs), +z: Nt.Res, +ez: {z == Ss0.Go.run(Hk.Wd(y, q, w, ks, max, n9), n, o, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)) : Nt.Res}, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +holds: Lo.Holds.all(Ss.Call.trees(Ss.Call.apply{t, v, u, fs}), m, new, old, ks, ws), +gc: Ss.T(Ss.Call.is_good(Ss.Call.apply{t, v, u, fs})), +names: {Ss.Go.fn(o) == Some{Nt.Fn.rt{Sl.Rt.apply(t)}} : Maybe<&2, Nt.Fn>}, +yes: {As9.Asks(As9.Call.room(Lf.Blocks(st, ps), Ss.Call.apply{t, v, u, fs}), r) == True{} : Bool}) -> Goal(Hk.Wd(y, q, w, ks, max, n9), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs, Ss.Call.apply{t, v, u, fs}, ws, o, n, z):
  match t:
    case True{}:
      start(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, Ss.Call.apply{True{}, v, u, fs}, n, o, ws, fine, lanes, side, wf, holds, gc, z, ez, Nt.Fn.rt{Sl.Rt.apply(True{})}, 3n, 3n, Dp.Apply.code(True{}), names, {==}, {==}, {==}, {==}, {==}, {==}, yes)
    case False{}:
      start(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, Ss.Call.apply{False{}, v, u, fs}, n, o, ws, fine, lanes, side, wf, holds, gc, z, ez, Nt.Fn.rt{Sl.Rt.apply(False{})}, 3n, 3n, Dp.Apply.code(False{}), names, {==}, {==}, {==}, {==}, {==}, {==}, yes)

def call.law(+n9: Nat, t: Bool, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Me0.Words(), +ks: Me0.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +zs: Gc.Tree, +st: Me0.Bls(), +ps: Me0.Pts(), +n: Nat, +o: Ss.Go, +ws: Me0.Words(), +fine: Nm.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +lanes: Bl.Fix.lanes(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +wf: Bl.Where.fine(Bl.Where{q, us, ks, w, x, far}, zs), +z: Nt.Res, +ez: {z == Ss0.Go.run(Hk.Wd(y, q, w, ks, max, n9), n, o, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)) : Nt.Res}, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +holds: Lo.Holds.all(Ss.Call.trees(Ss.Call.call{t, lb, v, u, fs}), m, new, old, ks, ws), +gc: Ss.T(Ss.Call.is_good(Ss.Call.call{t, lb, v, u, fs})), +names: {Ss.Go.fn(o) == Some{Nt.Fn.rt{Rt.Rt.call(t)}} : Maybe<&2, Nt.Fn>}, +yes: {As9.Asks(As9.Call.room(Lf.Blocks(st, ps), Ss.Call.call{t, lb, v, u, fs}), r) == True{} : Bool}) -> Goal(Hk.Wd(y, q, w, ks, max, n9), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs, Ss.Call.call{t, lb, v, u, fs}, ws, o, n, z):
  match t:
    case True{}:
      start(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, Ss.Call.call{True{}, lb, v, u, fs}, n, o, ws, fine, lanes, side, wf, holds, gc, z, ez, Nt.Fn.rt{Rt.Rt.call(True{})}, 3n, 4n, Dp.Call.code(True{}), names, {==}, {==}, {==}, {==}, {==}, {==}, yes)
    case False{}:
      start(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, Ss.Call.call{False{}, lb, v, u, fs}, n, o, ws, fine, lanes, side, wf, holds, gc, z, ez, Nt.Fn.rt{Rt.Rt.call(False{})}, 3n, 4n, Dp.Call.code(False{}), names, {==}, {==}, {==}, {==}, {==}, {==}, yes)

def block.there(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Me0.Words(), +ks: Me0.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +zs: Gc.Tree, +st: Me0.Bls(), +ps: Me0.Pts(), +n: Nat, +o: Ss.Go, +ws: Me0.Words(), +fine: Nm.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +lanes: Bl.Fix.lanes(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +wf: Bl.Where.fine(Bl.Where{q, us, ks, w, x, far}, zs), +z: Nt.Res, +ez: {z == Ss0.Go.run(Hk.Wd(y, q, w, ks, max, n9), n, o, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)) : Nt.Res}, +f: Nt.Fn, +w0: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +holds: Lo.Holds.all(Ss.Call.trees(Ss.Call.block{f, w0, vs, fs}), m, new, old, ks, ws), +gc: Ss.T(Ss.Call.is_good(Ss.Call.block{f, w0, vs, fs})), +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +wsu: Ss.T(Ss.Way.suits(w0, vs)), +gv: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +nb: {Ck.Is.bulk(f) == False{} : Bool}, +yes: {As9.Asks(As9.Call.room(Lf.Blocks(st, ps), Ss.Call.block{f, w0, vs, fs}), r) == True{} : Bool}, e: Be.Enter(Lf.Blocks(st, ps), Lf.Funs(y, st, ps), f, w0, vs, fs)) -> Goal(Hk.Wd(y, q, w, ks, max, n9), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs, Ss.Call.block{f, w0, vs, fs}, ws, o, n, z):
  match e:
    case Tuple{+c1, Tuple{+c0, Tuple{+find, Tuple{+step, Tuple{+fits, Tuple{+found, +bo}}}}}}:
      start(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, Ss.Call.block{f, w0, vs, fs}, n, o, ws, fine, lanes, side, wf, holds, gc, z, ez, f, Fl.Code.room(c1), E.Way.words(w0, Fl.Val.length(vs)), c0, names, Nx.block.count(w0, vs, fs, f, gv, wsu), E.few(w0, Fl.Val.length(vs), K.and.l(Fl.Way.fits(w0, Fl.Val.length(vs)), Fl.Code.fits(c1, U32.to_nat(Fs.Room.most())), fits)),
        Bk.small(c1, K.and.r(Fl.Way.fits(w0, Fl.Val.length(vs)), Fl.Code.fits(c1, U32.to_nat(Fs.Room.most())), fits)), found, nb, Equal.cong(Fl.Step, Nat, t => As9.Step.room(t), Ss.Call.step(Lf.Blocks(st, ps), Ss.Call.block{f, w0, vs, fs}), Fl.Step.next{Fl.State{c1, vs, fs}}, step), yes)

# a step that goes nowhere asks for nothing
def stuck(-X: Type, +r: Gc.Regs, +t: Fl.Step, +u: Fl.Step, +nz: {As9.Asks(As9.Step.room(u), r) == False{} : Bool}, +e: {t == u : Fl.Step}, +yes: {As9.Asks(As9.Step.room(t), r) == True{} : Bool}) -> X:
  K.ff(X, Equal.trans(Bool, False{}, As9.Asks(As9.Step.room(u), r), True{}, Equal.sym(Bool, As9.Asks(As9.Step.room(u), r), False{}, nz), (%e : {As9.Asks(As9.Step.room(_), r) == True{} : Bool}; yes)))

def block.law(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Me0.Words(), +ks: Me0.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +zs: Gc.Tree, +st: Me0.Bls(), +ps: Me0.Pts(), +n: Nat, +o: Ss.Go, +ws: Me0.Words(), +fine: Nm.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +lanes: Bl.Fix.lanes(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +wf: Bl.Where.fine(Bl.Where{q, us, ks, w, x, far}, zs), +z: Nt.Res, +ez: {z == Ss0.Go.run(Hk.Wd(y, q, w, ks, max, n9), n, o, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)) : Nt.Res}, +f: Nt.Fn, +w0: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +holds: Lo.Holds.all(Ss.Call.trees(Ss.Call.block{f, w0, vs, fs}), m, new, old, ks, ws), +gc: Ss.T(Ss.Call.is_good(Ss.Call.block{f, w0, vs, fs})), +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +wsu: Ss.T(Ss.Way.suits(w0, vs)), +gv: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +yes: {As9.Asks(As9.Call.room(Lf.Blocks(st, ps), Ss.Call.block{f, w0, vs, fs}), r) == True{} : Bool}, i: Fd.View(w0, Fl.Block.find(Lf.Blocks(st, ps), f), vs, fs)) -> Goal(Hk.Wd(y, q, w, ks, max, n9), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs, Ss.Call.block{f, w0, vs, fs}, ws, o, n, z):
  match i:
    case Inl{+e}:
      stuck(Goal(Hk.Wd(y, q, w, ks, max, n9), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs, Ss.Call.block{f, w0, vs, fs}, ws, o, n, z), r, Ss.Call.step(Lf.Blocks(st, ps), Ss.Call.block{f, w0, vs, fs}), Fl.Step.wrong{}, {==}, e, yes)
    case Inr{Inl{Tuple{+d, Tuple{+d2, Tuple{+f0, Tuple{+n1, Tuple{+c1, Tuple{+ew, Tuple{+eb, Tuple{+no, +step}}}}}}}}}}:
      stuck(Goal(Hk.Wd(y, q, w, ks, max, n9), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs, Ss.Call.block{f, w0, vs, fs}, ws, o, n, z), r, Ss.Call.step(Lf.Blocks(st, ps), Ss.Call.block{f, w0, vs, fs}), Fl.Step.stuck{}, {==}, step, yes)
    case Inr{Inr{Tuple{+f0, Tuple{+c1, Tuple{+eb, +step}}}}}:
      block.there(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, n, o, ws, fine, lanes, side, wf, z, ez, f, w0, vs, fs, holds, gc, names, wsu, gv, Mk.block.no(st, ps, Me0.fine.named(y, max, st, ps, fine), Me0.few.of(y, max, st, ps, lanes), f, Fl.Block{f0, w0, Fl.Val.length(vs), c1}, eb), yes,
        Be.enter.named(Lf.Blocks(st, ps), Lf.Funs(y, st, ps), f, +b => +e => Me0.got.of(y, max, st, ps, fine, lanes, f, b, e), w0, vs, fs, f0, c1, eb, step, Fd.found(Lf.Blocks(st, ps), f, Fl.Block{f0, w0, Fl.Val.length(vs), c1}, Fs.Room.most(), Me0.fine.fit(y, max, st, ps, fine), eb)))

def kind.law(+n9: Nat, c: Ss.Call, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Me0.Words(), +ks: Me0.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +zs: Gc.Tree, +st: Me0.Bls(), +ps: Me0.Pts(), +n: Nat, +o: Ss.Go, +ws: Me0.Words(), +fine: Nm.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +lanes: Bl.Fix.lanes(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +wf: Bl.Where.fine(Bl.Where{q, us, ks, w, x, far}, zs), +z: Nt.Res, +ez: {z == Ss0.Go.run(Hk.Wd(y, q, w, ks, max, n9), n, o, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)) : Nt.Res}, +holds: Lo.Holds.all(Ss.Call.trees(c), m, new, old, ks, ws), +gc: Ss.T(Ss.Call.is_good(c)), +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +yes: {As9.Asks(As9.Call.room(Lf.Blocks(st, ps), c), r) == True{} : Bool}) -> Goal(Hk.Wd(y, q, w, ks, max, n9), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs, c, ws, o, n, z):
  match c:
    case Ss.Call.done{+v}:
      K.ff(Goal(Hk.Wd(y, q, w, ks, max, n9), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs, Ss.Call.done{v}, ws, o, n, z), yes)
    case Ss.Call.block{+f, +w0, +vs, +fs}:
      +g1 = {K.and.l(Ss.Way.suits(w0, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), gc) : Ss.T(Ss.Way.suits(w0, vs) && Re.Val.is_good(vs, Re.Place.held{}))}
      block.law(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, n, o, ws, fine, lanes, side, wf, z, ez, f, w0, vs, fs, holds, gc, names, K.and.l(Ss.Way.suits(w0, vs), Re.Val.is_good(vs, Re.Place.held{}), g1), K.and.r(Ss.Way.suits(w0, vs), Re.Val.is_good(vs, Re.Place.held{}), g1), yes, Fd.view(w0, Fl.Block.find(Lf.Blocks(st, ps), f), vs, fs))
    case Ss.Call.eval{+v, +fs}:
      eval.law(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, n, o, ws, fine, lanes, side, wf, z, ez, v, fs, holds, gc, names, yes)
    case Ss.Call.apply{+t, +v, +u, +fs}:
      apply.law(n9, t, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, n, o, ws, fine, lanes, side, wf, z, ez, v, u, fs, holds, gc, names, yes)
    case Ss.Call.call{+t, +lb, +v, +u, +fs}:
      call.law(n9, t, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, n, o, ws, fine, lanes, side, wf, z, ez, lb, v, u, fs, holds, gc, names, yes)

def none.law(+n9: Nat, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Me0.Words(), +ks: Me0.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +zs: Gc.Tree, +st: Me0.Bls(), +ps: Me0.Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Me0.Words(), +fine: Nm.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +lanes: Bl.Fix.lanes(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +wf: Bl.Where.fine(Bl.Where{q, us, ks, w, x, far}, zs), +good: Ss.T(Ss.Call.is_good(c)), +tight: Bl.Lane.tight(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs), +all: Bl.Lane.all(Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, Ss.Call.trees(c), ws), +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +yes: {As9.Asks(As9.Call.room(Lf.Blocks(st, ps), c), r) == True{} : Bool}) ->
  Goal(Hk.Wd(y, q, w, ks, max, n9), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs, c, ws, o, n, Ss0.Go.run(Hk.Wd(y, q, w, ks, max, n9), n, o, ws, Bl.Lane.state(Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}), Lf.Funs(y, st, ps))):
  kind.law(n9, c, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, n, o, ws, fine, lanes, Me0.where.side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, wf, tight), wf, Ss0.Go.run(Hk.Wd(y, q, w, ks, max, n9), n, o, ws, Bl.Lane.state(Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}), Lf.Funs(y, st, ps)),
    Equal.cong(Hp.Eng, Nt.Res, e => Ss0.Go.run(Hk.Wd(y, q, w, ks, max, n9), n, o, ws, Lm.St(m, r, e, us), Lf.Funs(y, st, ps)), Bl.Far.eng(far, g), Fa.Eng(far, g), Ti.far.eng(far, g)), Ti.all.of(Ss.Call.trees(c), m, new, old, ks, ws, all), good, names, yes)

# FACT
def open.law(+n9: Nat, x: Ss.Fix, p: Bl.Where, h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Me0.Words(), +o: Ss.Go, +n: Nat, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +good: Ss.T(Ss.Call.is_good(c)), +tight: Bl.Lane.tight(x, p, h, zs), +all: Bl.Lane.all(p, h, Ss.Call.trees(c), ws), +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +yes: {As9.Asks(As9.Call.room(Ss.Fix.bs(x), c), As9.Here.regs(h)) == True{} : Bool}) ->
  Goal(Wl.Of(n9, x, p), x, p, h, zs, c, ws, o, n, Ss0.Go.run(Wl.Of(n9, x, p), n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x))):
  match x p h:
    case Ss.Fix{+y, +lq, +max, +st, +ps} Bl.Where{+q, +us, +ks, +w, +x0, +far} Ss.Here{+m, +r, +g, +new, +old}:
      +e = {Me0.lanes.none(y, lq, max, st, ps, lanes) : {lq == Gc.Lim.none{} : Gc.Lim}}
      %Equal.sym(Gc.Lim, lq, Gc.Lim.none{}, e) : Goal(Hk.Wd(y, q, w, ks, max, n9), Ss.Fix{y, _, max, st, ps}, Bl.Where{q, us, ks, w, x0, far}, Ss.Here{m, r, g, new, old}, zs, c, ws, o, n, Ss0.Go.run(Hk.Wd(y, q, w, ks, max, n9), n, o, ws, Bl.Lane.state(Bl.Where{q, us, ks, w, x0, far}, Ss.Here{m, r, g, new, old}), Lf.Funs(y, st, ps)))
      none.law(n9, y, max, q, us, ks, w, x0, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, (%e : Nm.Fix.fine(Ss.Fix{y, _, max, st, ps}); fine), (%e : Bl.Fix.lanes(Ss.Fix{y, _, max, st, ps}); lanes), wf, good,
        (%e : Bl.Lane.tight(Ss.Fix{y, _, max, st, ps}, Bl.Where{q, us, ks, w, x0, far}, Ss.Here{m, r, g, new, old}, zs); tight), all, names, yes)
