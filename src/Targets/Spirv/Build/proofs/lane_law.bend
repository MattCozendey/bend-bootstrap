# LEMMA: a call of a lane goes on by Flow
# =======================================
#
# Block.law of lanes_block.bend. A function of a lane comes to its own code (lane_enter.bend), this code runs up to its jump as Flow does (the folder lane/), the heap there is a lane again (lane_here.bend), and the function of the jump
# is there (lane_next.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Runtime/proofs/lane_low.bend as Lw
import ../../../../Compiler/Runtime/proofs/lane_whole.bend as Wa
import ../../../../Compiler/Runtime/proofs/lane_real.bend as Lr
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ../../../../Compiler/Runtime/proofs/lane_gather.bend as Lg
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_own.bend as Lo
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/find.bend as F
import ../../../../Compiler/Select/proofs/found.bend as Fo
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/rel_pure.bend as Rp
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/sim_begin.bend as Sb
import ../../../../Compiler/Select/proofs/sim_block.bend as Bk
import ../../../../Compiler/Select/proofs/sim_dispatch.bend as Dp
import ../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../Compiler/Select/proofs/sim_entry.bend as E
import ../../../../Compiler/Select/proofs/sim_found.bend as Fd
import ../../../../Compiler/Select/proofs/sim_linked.bend as Ln
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_steps.bend as Su
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../../../Compiler/Select/proofs/walks.bend as Ws
import ../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../shared/roles/proofs/any/fine.bend as Hv
import ../../../shared/roles/proofs/block_entry.bend as Be
import ./lane/since.bend as NwQ
import ./lane/sim_spec.bend as Ss9Q
import ./lane/sim_round.bend as Rd9Q
import ./lane/sim_block.bend as Bl9Q
import ./lane/sim_rsplit.bend as Re9Q
import ./lane/sim_rapply2.bend as Ra9Q
import ./lane/sim_rcall.bend as Rc9Q
import ./lanes_block.bend as Bl
import ./lane_enter.bend as En
import ./lane_far.bend as Fa
import ./lane_funs.bend as Lf
import ./lane_here.bend as He
import ./lane_next.bend as Nx
import ./lane_room_test.bend as Rx
import ./lane_tight.bend as Ti

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

# as Block.law: z is the run
def Law(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +z: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.wrong(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Call.step(Lf.Blocks(st, ps), c)), Gc.Alt(Ss.Ends.stuck(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Call.step(Lf.Blocks(st, ps), c), z), Gc.Alt(Ss.Ends.more(Nat.add(3n, Gc.Steps(max)), n, z), Gc.Alt(Ss.Ends.memory(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Call.step(Lf.Blocks(st, ps), c), z),
    Gc.Alt(Bl.Ends.call(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs, c, n, o, ws), Bl.Ends.pass(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs, c, n, o, ws))))))

# The code of a function starts in a lane with the memory m2, with p steps left of n and with i of the watched frames
def Mid(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +i: Nat, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +p: Nat) -> Data:
  Gc.And(En.Kept(x, Ss.Call.trees(c), zs, i), Gc.And(He.Side(y, max, q, us, ks, w, x, far, m2, r2, g2, new2, old2, Lc.take(i, zs)), Gc.And(Sh.Stays(ks, m, m2), Gc.And(Gc.Le(p, n), Gc.Le(n, 2n+p)))))

# The next call
# -------------

def state.of(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +o2: Ow.Own, +ou: {Ow.us(o2) == us : Words()}, +g2: Hp.Eng, +m3: Words(), +r3: Gc.Regs, +e3: Hp.Eng, +new3: Spots(), +old3: Spots(), +pg: {Hp.Eng.pages(e3) == He.Pages(far, g2) : Nat}) -> {SsQ.Here.state(o2, Ss.Here{m3, r3, e3, new3, old3}) == Bl.Lane.state(Bl.Where{q, us, ks, w, x, far}, Ss.Here{m3, r3, He.Piece(far, g2, e3), new3, old3}) : Nt.State}:
  Equal.trans(Nt.State, SsQ.Here.state(o2, Ss.Here{m3, r3, e3, new3, old3}), Lm.St(m3, r3, e3, us), Bl.Lane.state(Bl.Where{q, us, ks, w, x, far}, Ss.Here{m3, r3, He.Piece(far, g2, e3), new3, old3}), (%ou : {SsQ.Here.state(o2, Ss.Here{m3, r3, e3, new3, old3}) == Lm.St(m3, r3, e3, _) : Nt.State}; Rx.state.eq(o2, m3, r3, e3)),
    Equal.cong(Hp.Eng, Nt.State, e => Lm.St(m3, r3, e, us), e3, Bl.Far.eng(far, He.Piece(far, g2, e3)),
      Equal.sym(Hp.Eng, Bl.Far.eng(far, He.Piece(far, g2, e3)), e3, Equal.trans(Hp.Eng, Bl.Far.eng(far, He.Piece(far, g2, e3)), Fa.Eng(far, He.Piece(far, g2, e3)), e3, Ti.far.eng(far, He.Piece(far, g2, e3)), He.piece.eq(far, g2, e3, pg)))))

def live.pages(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +g2: Hp.Eng, +m2: Words(), +r2: Gc.Regs, +m3: Words(), +r3: Gc.Regs, +e3: Hp.Eng, +new3: Spots(), +old3: Spots(), live: SsQ.Here.live(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m3, r3, e3, new3, old3})) -> {Hp.Eng.pages(e3) == He.Pages(far, g2) : Nat}:
  ((_, (_, (_, pg))), _) = live
  pg

# the jump makes the call: the run comes to it
def leg.hits(o: Ss.Go, +j: Nat, +f: Nt.Fn, +us: Words(), +s: Nt.State, +gs: List<&2, Nt.Fun>, +b: Nt.Ins, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +code: {Nt.Fun.code(Nt.Fun.find(gs, f), List.length(&2, Nt.Wd, us)) == Some{b} : Maybe<&2, Nt.Ins>}) ->
  Leg.Hits(Ss9Q.Go.leg(j, o, us, s), gs, P.Stop{j, f, us, s}):
  match o:
    case Ss.Go.jump{+f1}:
      %Equal.sym(Nt.Fn, f1, f, K.some.inj(Nt.Fn, f1, f, names)) : Leg.Hits(Ss9Q.Go.leg(j, Ss.Go.jump{_}, us, s), gs, P.Stop{j, f, us, s})
      (b, (code, (True{}, {==})))
    case Ss.Go.goto{+w}:
      (f, (names, (b, (code, (True{}, {==})))))

def leg.last(o: Ss.Go, +j: Nat, +us: Words(), +s: Nt.State, +gs: List<&2, Nt.Fun>) -> {Leg.Last(Ss9Q.Go.leg(j, o, us, s), gs) == Ss.Go.run(j, o, us, s, gs) : Nt.Res}:
  match o:
    case Ss.Go.jump{+f1}:
      {==}
    case Ss.Go.goto{+w}:
      {==}

def next.back(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +i: Nat, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +p: Nat, +m3: Words(), +r3: Gc.Regs, +e3: Hp.Eng, +new3: Spots(), +old3: Spots(), +mid: Mid(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p), +live: SsQ.Here.live(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m3, r3, e3, new3, old3}), +room: Gc.Regs.room(r3, 0n), +since: NwQ.Since(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}, Ss.Here{m3, r3, e3, new3, old3})) ->
  Gc.And(He.Side(y, max, q, us, ks, w, x, far, m3, r3, He.Piece(far, g2, e3), new3, old3, Lc.take(i, zs)), Sh.Stays(ks, m2, m3)):
  (_, (side, _)) = mid
  He.back(y, max, q, us, ks, w, x, far, m2, r2, g2, new2, old2, Lc.take(i, zs), st, ps, side, m3, r3, e3, new3, old3, live, room, since)

def next.parts(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +i: Nat, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +p: Nat, +m3: Words(), +r3: Gc.Regs, +e3: Hp.Eng, +new3: Spots(), +old3: Spots(), mid: Mid(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p), b: Gc.And(He.Side(y, max, q, us, ks, w, x, far, m3, r3, He.Piece(far, g2, e3), new3, old3, Lc.take(i, zs)), Sh.Stays(ks, m2, m3))) ->
  Gc.And(En.Kept(x, Ss.Call.trees(c), zs, i), Gc.And(Bl.Lane.tight(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m3, r3, He.Piece(far, g2, e3), new3, old3}, Lc.take(i, zs)), Bl.Lane.stays(Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, Ss.Here{m3, r3, He.Piece(far, g2, e3), new3, old3}))):
  (kept, (_, (s1, _))) = mid
  (+side, s2) = b
  (kept, (Ti.tight(y, max, q, us, ks, w, x, far, m3, r3, He.Piece(far, g2, e3), new3, old3, Lc.take(i, zs), st, ps, side), Lm.stays.trans(ks, m, m2, m3, s1, s2)))

def next.made(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +f: Nt.Fn, +C: Nt.Ins, +names0: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +code0: {Nt.Fun.code(Nt.Fun.find(Lf.Funs(y, st, ps), f), List.length(&2, Nt.Wd, ws)) == Some{C} : Maybe<&2, Nt.Ins>}, +i: Nat, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +p: Nat, +m3: Words(), +r3: Gc.Regs, +e3: Hp.Eng, +new3: Spots(), +old3: Spots(), +d: Ss.Call, +j: Nat, +o2: Ss.Go, +ws3: Words(), +b: Nt.Ins, +names: {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o2, d)), +good: Ss.T(Ss.Call.is_good(d)), +all: SsQ.Here.all(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m3, r3, e3, new3, old3}, Ss.Call.trees(d), ws3),
  +pg: {Hp.Eng.pages(e3) == He.Pages(far, g2) : Nat}, parts: Gc.And(En.Kept(x, Ss.Call.trees(c), zs, i), Gc.And(Bl.Lane.tight(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m3, r3, He.Piece(far, g2, e3), new3, old3}, Lc.take(i, zs)), Bl.Lane.stays(Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, Ss.Here{m3, r3, He.Piece(far, g2, e3), new3, old3}))), pass: P.Passes(n, C, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps), P.Stop{j, Ss.Call.fn(d), ws3, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m3, r3, e3, new3, old3})})) ->
  Bl.Is.next(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs, c, d, j, n, o, ws):
  (kept, (tight, stays)) = parts
  +pass2 = {(%state.of(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), {==}, g2, m3, r3, e3, new3, old3, pg) : P.Passes(n, C, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps), P.Stop{j, Ss.Call.fn(d), ws3, _}); pass) : P.Passes(n, C, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps), P.Stop{j, Ss.Call.fn(d), ws3, Bl.Lane.state(Bl.Where{q, us, ks, w, x, far}, Ss.Here{m3, r3, He.Piece(far, g2, e3), new3, old3})})}
  +pass3 = {(%Equal.sym(Hp.Eng, Bl.Far.eng(far, g), Fa.Eng(far, g), Ti.far.eng(far, g)) : P.Passes(n, C, ws, Lm.St(m, r, _, us), Lf.Funs(y, st, ps), P.Stop{j, Ss.Call.fn(d), ws3, Bl.Lane.state(Bl.Where{q, us, ks, w, x, far}, Ss.Here{m3, r3, He.Piece(far, g2, e3), new3, old3})}); pass2) : P.Passes(n, C, ws, Bl.Lane.state(Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}), Lf.Funs(y, st, ps), P.Stop{j, Ss.Call.fn(d), ws3, Bl.Lane.state(Bl.Where{q, us, ks, w, x, far}, Ss.Here{m3, r3, He.Piece(far, g2, e3), new3, old3})})}
  (o2, (ws3, (Ss.Here{m3, r3, He.Piece(far, g2, e3), new3, old3}, (i, (kept, ((f, (C, (Ss.Call.fn(d), (names0, (code0, (names, pass3)))))), ((names, suits), (tight, (Ti.all.to(Ss.Call.trees(d), m3, new3, old3, ks, ws3, Ow.all.lane(Ss.Call.trees(d), q, ks, Lg.Most(g2), r2, m2, us, [Gc.Spot{w, 960n}], He.Pages(far, g2), m3, new3, old3, ws3, all)), (stays, good))))))))))

# Flow is wrong at the next call; or both stop there; or the lane makes it
def Came(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +d: Ss.Call, +j: Nat, +z: Nt.Res) -> Data:
  Gc.Alt({Ss.Call.step(Lf.Blocks(st, ps), d) == Fl.Step.wrong{} : Fl.Step}, Gc.Alt(Gc.And({Ss.Call.step(Lf.Blocks(st, ps), d) == Fl.Step.stuck{} : Fl.Step}, {z == Nt.Res.trap{} : Nt.Res}), Bl.Is.next(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs, c, d, j, n, o, ws)))

def came.of(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +f: Nt.Fn, +C: Nt.Ins, +names0: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +code0: {Nt.Fun.code(Nt.Fun.find(Lf.Funs(y, st, ps), f), List.length(&2, Nt.Wd, ws)) == Some{C} : Maybe<&2, Nt.Ins>}, +i: Nat, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +p: Nat, +m3: Words(), +r3: Gc.Regs, +e3: Hp.Eng, +new3: Spots(), +old3: Spots(), +d: Ss.Call, +j: Nat, +o2: Ss.Go, +ws3: Words(), +z: Nt.Res, +rr: Nt.Res, +ez: {z == Leg.Last(rr, Lf.Funs(y, st, ps)) : Nt.Res}, hits: (@+h: P.Stop -> Leg.Hits(rr, Lf.Funs(y, st, ps), h) -> P.Passes(n, C, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps), h)), +mid: Mid(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p), +er: {rr == Ss9Q.Go.leg(j, o2, ws3, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m3, r3, e3, new3, old3})) : Nt.Res},
  +names: {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o2, d)), +good: Ss.T(Ss.Call.is_good(d)), +all: SsQ.Here.all(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m3, r3, e3, new3, old3}, Ss.Call.trees(d), ws3), +live: SsQ.Here.live(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m3, r3, e3, new3, old3}), +room: Gc.Regs.room(r3, 0n), +since: NwQ.Since(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}, Ss.Here{m3, r3, e3, new3, old3}),
  co: Nx.Coming(Lf.Blocks(st, ps), Lf.Funs(y, st, ps), d, o2, ws3, j, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m3, r3, e3, new3, old3}))) -> Came(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, d, j, z):
  match co:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{Tuple{e, t}}}:
      Inr{Inl{(e, Equal.trans(Nt.Res, z, Leg.Last(rr, Lf.Funs(y, st, ps)), Nt.Res.trap{}, ez, (%Equal.sym(Nt.Res, rr, Ss9Q.Go.leg(j, o2, ws3, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m3, r3, e3, new3, old3})), er) : {Leg.Last(_, Lf.Funs(y, st, ps)) == Nt.Res.trap{} : Nt.Res};
        Equal.trans(Nt.Res, Leg.Last(Ss9Q.Go.leg(j, o2, ws3, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m3, r3, e3, new3, old3})), Lf.Funs(y, st, ps)), Ss.Go.run(j, o2, ws3, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m3, r3, e3, new3, old3}), Lf.Funs(y, st, ps)), Nt.Res.trap{}, leg.last(o2, j, ws3, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m3, r3, e3, new3, old3}), Lf.Funs(y, st, ps)), t))))}}
    case Inr{Inr{Tuple{+b, +code}}}:
      Inr{Inr{next.made(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, f, C, names0, code0, i, m2, r2, g2, new2, old2, p, m3, r3, e3, new3, old3, d, j, o2, ws3, b, names, suits, good, all, live.pages(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, g2, m2, r2, m3, r3, e3, new3, old3, live), next.parts(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p, m3, r3, e3, new3, old3, mid, next.back(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p, m3, r3, e3, new3, old3, mid, live, room, since)),
        hits(P.Stop{j, Ss.Call.fn(d), ws3, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m3, r3, e3, new3, old3})})((%Equal.sym(Nt.Res, rr, Ss9Q.Go.leg(j, o2, ws3, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m3, r3, e3, new3, old3})), er) : Leg.Hits(_, Lf.Funs(y, st, ps), P.Stop{j, Ss.Call.fn(d), ws3, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m3, r3, e3, new3, old3})}); leg.hits(o2, j, Ss.Call.fn(d), ws3, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m3, r3, e3, new3, old3}), Lf.Funs(y, st, ps), b, names, code))))}}

def few.of(+y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), lanes: Bl.Fix.lanes(Ss.Fix{y, Gc.Lim.none{}, max, st, ps})) -> Lf.Few(st):
  (_, (_, (_, f))) = lanes
  f

def came(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +f: Nt.Fn, +C: Nt.Ins, +names0: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +code0: {Nt.Fun.code(Nt.Fun.find(Lf.Funs(y, st, ps), f), List.length(&2, Nt.Wd, ws)) == Some{C} : Maybe<&2, Nt.Ins>}, +i: Nat, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +p: Nat, +fine: Ss.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +lanes: Bl.Fix.lanes(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +d: Ss.Call, +j: Nat, +z: Nt.Res, +rr: Nt.Res, call: Ss9Q.Is.call(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Lf.Funs(y, st, ps), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, d, j, rr), +ez: {z == Leg.Last(rr, Lf.Funs(y, st, ps)) : Nt.Res}, hits: (@+h: P.Stop -> Leg.Hits(rr, Lf.Funs(y, st, ps), h) -> P.Passes(n, C, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps), h)), +mid: Mid(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p)) -> Came(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, d, j, z):
  match call:
    case Tuple{+o2, Tuple{+ws3, Tuple{Ss.Here{+m3, +r3, +e3, +new3, +old3}, Tuple{+er, Tuple{Tuple{+names, +suits}, Tuple{Tuple{+live, +room}, Tuple{+all, Tuple{+good, +since}}}}}}}}:
      +len = {Equal.trans(Nat, List.length(&2, Nt.Wd, ws3), Gc.Tree.count(Ss.Call.trees(d)), Nx.Call.count(d), Ti.all.count(Ss.Call.trees(d), m3, new3, old3, ks, ws3, Ow.all.lane(Ss.Call.trees(d), q, ks, Lg.Most(g2), r2, m2, us, [Gc.Spot{w, 960n}], He.Pages(far, g2), m3, new3, old3, ws3, all)), Nx.count(d, good)) : {List.length(&2, Nt.Wd, ws3) == Nx.Call.count(d) : Nat}}
      came.of(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, f, C, names0, code0, i, m2, r2, g2, new2, old2, p, m3, r3, e3, new3, old3, d, j, o2, ws3, z, rr, ez, hits, mid, er, names, suits, good, all, live, room, since,
        Nx.coming(d, y, st, ps, Bk.fine.fit(y, Gc.Lim.none{}, max, st, ps, fine), Bk.fine.named(y, Gc.Lim.none{}, max, st, ps, fine), few.of(y, max, st, ps, lanes), o2, ws3, j, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m3, r3, e3, new3, old3}), names, suits, len))

# The ends
# --------

def fuel.of(+n: Nat, +p: Nat, +j: Nat, +a: Gc.Le(p, n), +b: Gc.Le(n, 2n+p), h: Rd.Fuel(p, 1n, j)) -> Rd.Fuel(n, 3n, j):
  (+lt, +le) = h
  (K.le.lt(j, n, K.le.trans(1n+j, p, n, K.lt.le(j, p, lt), a)), K.le.trans(n, 2n+p, 3n+j, b, le))

def mid.fuel(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +i: Nat, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +p: Nat, +j: Nat, mid: Mid(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p), h: Rd.Fuel(p, 1n, j)) -> Rd.Fuel(n, 3n, j):
  (_, (_, (_, (+a, +b)))) = mid
  fuel.of(n, p, j, a, b, h)

def path.run(+bs: Bls(), +i: Nat, +t: Fl.Step, +s: Fl.State, p: Ss.Path(i, bs, t, s)) -> {Fl.State.run(i, bs, t) == Fl.Step.next{s} : Fl.Step}:
  (e, _) = p
  e

def next.law(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +z: Nt.Res, +i1: Nat, +s: Fl.State, +d: Ss.Call, +j: Nat, +path: Ss.Path(i1, Lf.Blocks(st, ps), Ss.Call.step(Lf.Blocks(st, ps), c), s), +step: {Fl.State.step(Lf.Blocks(st, ps), s) == Ss.Call.step(Lf.Blocks(st, ps), d) : Fl.Step}, +to: Th.Ends.in(s, d), +fuel: Rd.Fuel(n, 3n, j), ca: Came(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, d, j, z)) -> Law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, z):
  match ca:
    case Inl{+e}:
      Inl{(Nat.add(i1, 1n), Rf.run.on(i1, 0n, Lf.Blocks(st, ps), Ss.Call.step(Lf.Blocks(st, ps), c), s, Fl.Step.wrong{}, path.run(Lf.Blocks(st, ps), i1, Ss.Call.step(Lf.Blocks(st, ps), c), s, path), Equal.trans(Fl.Step, Fl.State.step(Lf.Blocks(st, ps), s), Ss.Call.step(Lf.Blocks(st, ps), d), Fl.Step.wrong{}, step, e)))}
    case Inr{Inl{Tuple{+e, t}}}:
      Inr{Inl{((Nat.add(i1, 1n), Rf.run.on(i1, 0n, Lf.Blocks(st, ps), Ss.Call.step(Lf.Blocks(st, ps), c), s, Fl.Step.stuck{}, path.run(Lf.Blocks(st, ps), i1, Ss.Call.step(Lf.Blocks(st, ps), c), s, path), Equal.trans(Fl.Step, Fl.State.step(Lf.Blocks(st, ps), s), Ss.Call.step(Lf.Blocks(st, ps), d), Fl.Step.stuck{}, step, e))), Inr{t})}}
    case Inr{Inr{k}}:
      Inr{Inr{Inr{Inr{Inl{(i1, (s, (d, (j, (path, (step, (to, (fuel, k))))))))}}}}}

def zero.run(+bs: Bls(), +t: Fl.Step, +u: Fl.Step, e: {t == u : Fl.Step}, h: {Fl.State.run(0n, bs, u) == u : Fl.Step}) -> {Fl.State.run(0n, bs, t) == u : Fl.Step}:
  %Equal.sym(Fl.Step, t, u, e) : {Fl.State.run(0n, bs, _) == u : Fl.Step}
  h

def pass.law(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +z: Nt.Res, +d: Ss.Call, +j: Nat, +step: {Ss.Call.step(Lf.Blocks(st, ps), c) == Ss.Call.step(Lf.Blocks(st, ps), d) : Fl.Step}, +to: Th.Goes.over(c, d), +rank: Gc.Lt(Rd.Call.rank(d), Rd.Call.rank(c)), +fuel: Rd.Fuel(n, 3n, j), ca: Came(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, d, j, z)) -> Law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, z):
  match ca:
    case Inl{e}:
      Inl{(0n, zero.run(Lf.Blocks(st, ps), Ss.Call.step(Lf.Blocks(st, ps), c), Fl.Step.wrong{}, Equal.trans(Fl.Step, Ss.Call.step(Lf.Blocks(st, ps), c), Ss.Call.step(Lf.Blocks(st, ps), d), Fl.Step.wrong{}, step, e), {==}))}
    case Inr{Inl{Tuple{e, t}}}:
      Inr{Inl{((0n, zero.run(Lf.Blocks(st, ps), Ss.Call.step(Lf.Blocks(st, ps), c), Fl.Step.stuck{}, Equal.trans(Fl.Step, Ss.Call.step(Lf.Blocks(st, ps), c), Ss.Call.step(Lf.Blocks(st, ps), d), Fl.Step.stuck{}, step, e), {==})), Inr{t})}}
    case Inr{Inr{k}}:
      Inr{Inr{Inr{Inr{Inr{(d, (j, (step, (to, (rank, (fuel, k))))))}}}}}

def stuck.law(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +z: Nt.Res, +rr: Nt.Res, +ez: {z == Leg.Last(rr, Lf.Funs(y, st, ps)) : Nt.Res}, h: Ss9Q.Ends.stuck(Lf.Funs(y, st, ps), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Call.step(Lf.Blocks(st, ps), c), rr)) -> Law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, z):
  match h:
    case Tuple{f, Inl{Tuple{+s, +e}}}:
      Inr{Inl{(f, Inl{(s, Equal.trans(Nt.Res, z, Leg.Last(rr, Lf.Funs(y, st, ps)), Nt.Res.ret{Nt.Status.none(), s}, ez, (%Equal.sym(Nt.Res, rr, Leg.done(Nt.Status.none(), s), e) : {Leg.Last(_, Lf.Funs(y, st, ps)) == Nt.Res.ret{Nt.Status.none(), s} : Nt.Res}; {==})))})}}
    case Tuple{f, Inr{+e}}:
      Inr{Inl{(f, Inr{Equal.trans(Nt.Res, z, Leg.Last(rr, Lf.Funs(y, st, ps)), Nt.Res.trap{}, ez, (%Equal.sym(Nt.Res, rr, Nt.Res.trap{}, e) : {Leg.Last(_, Lf.Funs(y, st, ps)) == Nt.Res.trap{} : Nt.Res}; {==}))})}}

def steps.of(+n: Nat, +p: Nat, +max: Nat, +b: Gc.Le(n, 2n+p), +lt: Gc.Lt(p, 1n+Gc.Steps(max))) -> Gc.Lt(n, Nat.add(3n, Gc.Steps(max))):
  K.le.lt(n, Nat.add(3n, Gc.Steps(max)), K.le.trans(1n+n, 3n+p, Nat.add(3n, Gc.Steps(max)), b, K.lt.le(p, 1n+Gc.Steps(max), lt)))

def more.law(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +i: Nat, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +p: Nat, +z: Nt.Res, +rr: Nt.Res, +ez: {z == Leg.Last(rr, Lf.Funs(y, st, ps)) : Nt.Res}, mid: Mid(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p), h: Ss.Ends.more(Sn.Code.steps(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), p, rr)) -> Law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, z):
  (_, (_, (_, (_, +b)))) = mid
  (+e, +lt) = h
  Inr{Inr{Inl{(Equal.trans(Nt.Res, z, Leg.Last(rr, Lf.Funs(y, st, ps)), Nt.Res.more{}, ez, (%Equal.sym(Nt.Res, rr, Nt.Res.more{}, e) : {Leg.Last(_, Lf.Funs(y, st, ps)) == Nt.Res.more{} : Nt.Res}; {==})), steps.of(n, p, max, b, lt))}}}

def memory.law(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +z: Nt.Res, +s: Nt.State, e: {z == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}) -> Law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, z):
  Inr{Inr{Inr{Inl{((s, e), Inl{{==}})}}}}

def memory.at(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +z: Nt.Res, +rr: Nt.Res, +ez: {z == Leg.Last(rr, Lf.Funs(y, st, ps)) : Nt.Res}, h: Ss9Q.Ends.memory(Lf.Funs(y, st, ps), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Call.step(Lf.Blocks(st, ps), c), rr)) -> Law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, z):
  match h:
    case Tuple{Tuple{+s, +e}, _}:
      memory.law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, z, s, Equal.trans(Nt.Res, z, Leg.Last(rr, Lf.Funs(y, st, ps)), Nt.Res.ret{Nt.Status.memory(), s}, ez, e))

# a function of the runtime ends
def round.law(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +f: Nt.Fn, +C: Nt.Ins, +names0: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +code0: {Nt.Fun.code(Nt.Fun.find(Lf.Funs(y, st, ps), f), List.length(&2, Nt.Wd, ws)) == Some{C} : Maybe<&2, Nt.Ins>}, +i: Nat, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +p: Nat, +fine: Ss.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +lanes: Bl.Fix.lanes(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +z: Nt.Res, +rr: Nt.Res, e: Rd9Q.Round(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Lf.Funs(y, st, ps), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Sn.Code.steps(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), 1n, p, c, rr), +ez: {z == Leg.Last(rr, Lf.Funs(y, st, ps)) : Nt.Res}, hits: (@+h: P.Stop -> Leg.Hits(rr, Lf.Funs(y, st, ps), h) -> P.Passes(n, C, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps), h)), +mid: Mid(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p)) -> Law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, z):
  match e:
    case Inl{h}:
      Inl{h}
    case Inr{Inl{h}}:
      stuck.law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, z, rr, ez, h)
    case Inr{Inr{Inl{h}}}:
      more.law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p, z, rr, ez, mid, h)
    case Inr{Inr{Inr{Inl{h}}}}:
      memory.at(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, z, rr, ez, h)
    case Inr{Inr{Inr{Inr{Inl{Tuple{+i1, Tuple{+s, Tuple{+d, Tuple{+j, Tuple{+path, Tuple{+step, Tuple{+to, Tuple{_, Tuple{+fuel, call}}}}}}}}}}}}}}:
      next.law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, z, i1, s, d, j, path, step, to, mid.fuel(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p, j, mid, fuel), came(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, f, C, names0, code0, i, m2, r2, g2, new2, old2, p, fine, lanes, d, j, z, rr, call, ez, hits, mid))
    case Inr{Inr{Inr{Inr{Inr{Tuple{+d, Tuple{+j, Tuple{+step, Tuple{+to, Tuple{+rank, Tuple{_, Tuple{+fuel, call}}}}}}}}}}}}:
      pass.law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, z, d, j, step, to, rank, mid.fuel(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p, j, mid, fuel), came(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, f, C, names0, code0, i, m2, r2, g2, new2, old2, p, fine, lanes, d, j, z, rr, call, ez, hits, mid))

# a block ends
def ends.law(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +f: Nt.Fn, +C: Nt.Ins, +names0: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +code0: {Nt.Fun.code(Nt.Fun.find(Lf.Funs(y, st, ps), f), List.length(&2, Nt.Wd, ws)) == Some{C} : Maybe<&2, Nt.Ins>}, +i: Nat, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +p: Nat, +fine: Ss.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +lanes: Bl.Fix.lanes(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +z: Nt.Res, +rr: Nt.Res, e: Ss9Q.Ends(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Lf.Funs(y, st, ps), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Sn.Code.steps(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), 1n, p, Ss.Call.step(Lf.Blocks(st, ps), c), rr), +ez: {z == Leg.Last(rr, Lf.Funs(y, st, ps)) : Nt.Res}, hits: (@+h: P.Stop -> Leg.Hits(rr, Lf.Funs(y, st, ps), h) -> P.Passes(n, C, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps), h)), +mid: Mid(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p)) -> Law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, z):
  match e:
    case Inl{h}:
      Inl{h}
    case Inr{Inl{h}}:
      stuck.law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, z, rr, ez, h)
    case Inr{Inr{Inl{h}}}:
      more.law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p, z, rr, ez, mid, h)
    case Inr{Inr{Inr{Inl{h}}}}:
      memory.at(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, z, rr, ez, h)
    case Inr{Inr{Inr{Inr{Tuple{+i1, Tuple{+s, Tuple{+d, Tuple{+j, Tuple{+path, Tuple{+step, Tuple{+to, Tuple{+fuel, call}}}}}}}}}}}}:
      next.law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, z, i1, s, d, j, path, step, Inl{to}, mid.fuel(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p, j, mid, fuel), came(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, f, C, names0, code0, i, m2, r2, g2, new2, old2, p, fine, lanes, d, j, z, rr, call, ez, hits, mid))

# The start
# ---------

def mid.of(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +i: Nat, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +p: Nat, +m0: Nat, +ws2: Words(), rd: En.Ready(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, Ss.Call.trees(c), m0, n, p, i, Ss.Here{m2, r2, g2, new2, old2}, ws2)) -> Mid(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p):
  (a, (side, (_, (_, (_, (stays, kept)))))) = rd
  (kept, (side, (stays, a)))

def ready.live(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +i: Nat, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +p: Nat, +m0: Nat, +ws2: Words(), rd: En.Ready(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, Ss.Call.trees(c), m0, n, p, i, Ss.Here{m2, r2, g2, new2, old2}, ws2)) -> SsQ.Here.live(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}):
  (_, (side, _)) = rd
  He.into(y, max, q, us, ks, w, x, far, m2, r2, g2, new2, old2, Lc.take(i, zs), st, ps, side)

def ready.room(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +i: Nat, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +p: Nat, +m0: Nat, +ws2: Words(), rd: En.Ready(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, Ss.Call.trees(c), m0, n, p, i, Ss.Here{m2, r2, g2, new2, old2}, ws2)) -> Ss.Here.room(Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}, m0):
  (_, (_, (room, _))) = rd
  room

def ready.all(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +i: Nat, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +p: Nat, +m0: Nat, +ws2: Words(), rd: En.Ready(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, Ss.Call.trees(c), m0, n, p, i, Ss.Here{m2, r2, g2, new2, old2}, ws2)) -> SsQ.Here.all(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}, Ss.Call.trees(c), ws2):
  (_, (_, (_, (holds, _)))) = rd
  Ow.lane.back(Ss.Call.trees(c), q, ks, Lg.Most(g2), r2, m2, us, [Gc.Spot{w, 960n}], He.Pages(far, g2), m2, new2, old2, ws2, holds)

# the state of the lane, and that of the heap of its lemmas
def leg.state(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +i: Nat, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +p: Nat) -> {SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}) == Lm.St(m2, r2, Fa.Eng(far, g2), us) : Nt.State}:
  Rx.state.eq(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), m2, r2, Fa.Eng(far, g2))

def landed(l: Ss.Here, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +z: Nt.Res, +ez: {z == Ss.Go.run(n, o, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)) : Nt.Res}, +f: Nt.Fn, +m0: Nat, +n0: Nat, +c0: Nt.Ins, +begin: {Ss.Go.run(n, o, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)) == Nt.Ins.run(n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)) : Nt.Res}, +p: Nat, +i: Nat, +ws2: Words(),
  +rd: En.Ready(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, Ss.Call.trees(c), m0, n, p, i, l, ws2), +eq: {Nt.Ins.run(n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)) == Nt.Ins.run(p, c0, ws2, En.State(us, far, l), Lf.Funs(y, st, ps)) : Nt.Res},
  pass: (@+h: P.Stop -> P.Passes(p, c0, ws2, En.State(us, far, l), Lf.Funs(y, st, ps), h) -> P.Passes(n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps), h)), meet: @+p: Nat -> @+i: Nat -> @+m2: Words() -> @+r2: Gc.Regs -> @+g2: Hp.Eng -> @+new2: Spots() -> @+old2: Spots() -> @+ws2: Words() -> En.Ready(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, Ss.Call.trees(c), m0, n, p, i, Ss.Here{m2, r2, g2, new2, old2}, ws2) -> {z == Leg.Last(Leg.run(p, c0, ws2, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)), Lf.Funs(y, st, ps)) : Nt.Res} -> (@+h: P.Stop -> Leg.Hits(Leg.run(p, c0, ws2, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)), Lf.Funs(y, st, ps), h) -> P.Passes(n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps), h)) -> Law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, z)) -> Law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, z):
  match l:
    case Ss.Here{+m2, +r2, +g2, +new2, +old2}:
      +es = {leg.state(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, i, m2, r2, g2, new2, old2, p) : {SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}) == Lm.St(m2, r2, Fa.Eng(far, g2), us) : Nt.State}}
      meet(p)(i)(m2)(r2)(g2)(new2)(old2)(ws2)(rd)(Equal.trans(Nt.Res, z, Ss.Go.run(n, o, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)), Leg.Last(Leg.run(p, c0, ws2, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)), Lf.Funs(y, st, ps)), ez, Equal.trans(Nt.Res, Ss.Go.run(n, o, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)), Nt.Ins.run(n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)), Leg.Last(Leg.run(p, c0, ws2, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)), Lf.Funs(y, st, ps)), begin,
        Equal.trans(Nt.Res, Nt.Ins.run(n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)), Nt.Ins.run(p, c0, ws2, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)), Leg.Last(Leg.run(p, c0, ws2, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)), Lf.Funs(y, st, ps)), (%Equal.sym(Nt.State, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lm.St(m2, r2, Fa.Eng(far, g2), us), es) : {Nt.Ins.run(n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)) == Nt.Ins.run(p, c0, ws2, _, Lf.Funs(y, st, ps)) : Nt.Res}; eq), Leg.last(p, c0, ws2, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps))))))(
        +h => hit => pass(h)((%es : P.Passes(p, c0, ws2, _, Lf.Funs(y, st, ps), h); Leg.passes(p, c0, ws2, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps), h, hit))))

def begins(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +f: Nt.Fn, +m0: Nat, +n0: Nat, +c0: Nt.Ins, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +found: {Nt.Fun.find(Lf.Funs(y, st, ps), f) == Some{Sl.Fun.of(m0, f, n0, c0)} : Maybe<&2, Nt.Fun>}, +len: {List.length(&2, Nt.Wd, ws) == n0 : Nat}) ->
  {Ss.Go.run(n, o, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)) == Nt.Ins.run(n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)) : Nt.Res}:
  Equal.trans(Nt.Res, Ss.Go.run(n, o, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)), Gc.Fn.run(n, f, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)), Nt.Ins.run(n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)), Sb.go.run(m0, o, n, f, names, n0, c0, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps), found, len),
    (%Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code(Nt.Fun.find(Lf.Funs(y, st, ps), f), List.length(&2, Nt.Wd, ws)), Some{D.Fun.body(Sl.Fun.of(m0, f, n0, c0))}, Nx.code.of(m0, f, n0, c0, ws, Lf.Funs(y, st, ps), found, len)) : {Nt.Res.code(_, b => Nt.Ins.run(n, b, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps))) == Nt.Ins.run(n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)) : Nt.Res}; {==}))

# what the program gives
def high.of(+y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), fine: Ss.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), lanes: Bl.Fix.lanes(Ss.Fix{y, Gc.Lim.none{}, max, st, ps})) -> Lw.High(y, 8n):
  ((+a, _), _) = fine
  (_, (+wide, (old, _))) = lanes
  +s = {K.le.trans(8n, Nat.add(Fl.Norm.room(), Rt.Strict.fields()), Rt.Layout.start(y), {==}, a) : Gc.Le(8n, Rt.Layout.start(y))}
  (s, (K.le.trans(8n, 1n+Rt.Layout.start(y), Rt.Layout.lim(y), K.le.trans(8n, Rt.Layout.start(y), 1n+Rt.Layout.start(y), s, L.le.up(1n, Rt.Layout.start(y))), wide), old))

def layout.grows(+y: Rt.Layout, h: Gc.Layout.fine(y)) -> Gc.Le(1n, Rt.Layout.grow(y)):
  (_, (_, (_, (_, (g, _))))) = h
  K.lt.le(0n, Rt.Layout.grow(y), g)

def wide.of(+y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), lanes: Bl.Fix.lanes(Ss.Fix{y, Gc.Lim.none{}, max, st, ps})) -> Rv.Wide(y):
  (_, (w, _)) = lanes
  w

def given.of(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +fine: Ss.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +lanes: Bl.Fix.lanes(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), wf: Bl.Where.fine(Bl.Where{q, us, ks, w, x, far}, zs), +few: Gc.Le(Gc.Tree.count(Ss.Call.trees(c)), Nu.n40())) -> En.Given(y, Lf.Funs(y, st, ps), x, Ss.Call.trees(c), zs):
  (hx, (_, (_, pz))) = wf
  +la = {Bk.fine.layout(y, Gc.Lim.none{}, max, st, ps, fine) : Gc.Layout.fine(y)}
  ((la, (wide.of(y, max, st, ps, lanes), ((%Equal.sym(List<&2, Nt.Fun>, Wa.Funs(y), Rl.Runtime.funs(y), Lr.runtime(y)) : Gc.Funs.in(_, Lf.Funs(y, st, ps)); Ln.whole(Rl.Runtime.funs(y), st, ps, {==})), Lf.collector(y, st, ps, layout.grows(y, la))))), ((few, hx), (Rp.call(c), pz)))

# FACT: a function that is there comes to its own code, or there are too few steps, or no memory
def start(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +fine: Ss.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +lanes: Bl.Fix.lanes(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +wf: Bl.Where.fine(Bl.Where{q, us, ks, w, x, far}, zs), +holds: Lo.Holds.all(Ss.Call.trees(c), m, new, old, ks, ws), +z: Nt.Res, +ez: {z == Ss.Go.run(n, o, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)) : Nt.Res}, +f: Nt.Fn, +m0: Nat, +n0: Nat, +c0: Nt.Ins, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +en: {Gc.Tree.count(Ss.Call.trees(c)) == n0 : Nat}, +few: Gc.Le(n0, Nu.n40()),
  +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(Lf.Funs(y, st, ps), f) == Some{Sl.Fun.of(m0, f, n0, c0)} : Maybe<&2, Nt.Fun>}, meet: @+p: Nat -> @+i: Nat -> @+m2: Words() -> @+r2: Gc.Regs -> @+g2: Hp.Eng -> @+new2: Spots() -> @+old2: Spots() -> @+ws2: Words() -> En.Ready(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, Ss.Call.trees(c), m0, n, p, i, Ss.Here{m2, r2, g2, new2, old2}, ws2) -> {z == Leg.Last(Leg.run(p, c0, ws2, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)), Lf.Funs(y, st, ps)) : Nt.Res} -> (@+h: P.Stop -> Leg.Hits(Leg.run(p, c0, ws2, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)), Lf.Funs(y, st, ps), h) -> P.Passes(n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps), h)) -> Law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, z)) -> Law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, z):
  +len = {Equal.trans(Nat, List.length(&2, Nt.Wd, ws), Gc.Tree.count(Ss.Call.trees(c)), n0, Ti.all.count(Ss.Call.trees(c), m, new, old, ks, ws, holds), en) : {List.length(&2, Nt.Wd, ws) == n0 : Nat}}
  +begin = {begins(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, f, m0, n0, c0, names, found, len) : {Ss.Go.run(n, o, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)) == Nt.Ins.run(n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)) : Nt.Res}}
  +ez2 = {Equal.trans(Nt.Res, z, Ss.Go.run(n, o, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)), Nt.Ins.run(n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)), ez, begin) : {z == Nt.Ins.run(n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)) : Nt.Res}}
  En.enter(m0, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, Ss.Call.trees(c), Lf.Funs(y, st, ps), f, n0, c0, ws, side, given.of(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, fine, lanes, wf, (%Equal.sym(Nat, Gc.Tree.count(Ss.Call.trees(c)), n0, en) : Gc.Le(_, Nu.n40()); few)), holds, en, len, small, found, Law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, z), n,
    e => lt => Inr{Inr{Inl{(Equal.trans(Nt.Res, z, Nt.Ins.run(n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)), Nt.Res.more{}, ez2, e), lt)}}},
    +s => e => memory.law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, z, s, Equal.trans(Nt.Res, z, Nt.Ins.run(n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)), Nt.Res.ret{Nt.Status.memory(), s}, ez2, e)),
    +p => +i => +l => +ws2 => rd => eq => pass => landed(l, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, z, ez, f, m0, n0, c0, begin, p, i, ws2, rd, eq, pass, meet))

# a function whose code does what a call does
def rt.law(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +fine: Ss.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +lanes: Bl.Fix.lanes(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +wf: Bl.Where.fine(Bl.Where{q, us, ks, w, x, far}, zs), +holds: Lo.Holds.all(Ss.Call.trees(c), m, new, old, ks, ws), +z: Nt.Res, +ez: {z == Ss.Go.run(n, o, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)) : Nt.Res}, +f: Nt.Fn, +m0: Nat, +n0: Nat, +c0: Nt.Ins, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +en: {Gc.Tree.count(Ss.Call.trees(c)) == n0 : Nat}, +few: Gc.Le(n0, Nu.n40()),
  +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(Lf.Funs(y, st, ps), f) == Some{Sl.Fun.of(m0, f, n0, c0)} : Maybe<&2, Nt.Fun>},
  body: @+p: Nat -> @+m2: Words() -> @+r2: Gc.Regs -> @+g2: Hp.Eng -> @+new2: Spots() -> @+old2: Spots() -> @+ws2: Words() -> SsQ.Here.live(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}) -> Ss.Here.room(Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}, m0) -> SsQ.Here.all(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}, Ss.Call.trees(c), ws2) ->
    Rd9Q.Round(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Lf.Funs(y, st, ps), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Sn.Code.steps(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), 1n, p, c, Leg.run(p, c0, ws2, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)))) -> Law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, z):
  +len = {Equal.trans(Nat, List.length(&2, Nt.Wd, ws), Gc.Tree.count(Ss.Call.trees(c)), n0, Ti.all.count(Ss.Call.trees(c), m, new, old, ks, ws, holds), en) : {List.length(&2, Nt.Wd, ws) == n0 : Nat}}
  start(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, fine, lanes, side, wf, holds, z, ez, f, m0, n0, c0, names, en, few, small, found,
    +p => +i => +m2 => +r2 => +g2 => +new2 => +old2 => +ws2 => +rd => +e2 => hits => round.law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, f, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), names, Nx.code.of(m0, f, n0, c0, ws, Lf.Funs(y, st, ps), found, len), i, m2, r2, g2, new2, old2, p, fine, lanes, z, Leg.run(p, c0, ws2, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)),
      body(p)(m2)(r2)(g2)(new2)(old2)(ws2)(ready.live(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p, m0, ws2, rd))(ready.room(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p, m0, ws2, rd))(ready.all(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p, m0, ws2, rd)), e2, hits, mid.of(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p, m0, ws2, rd)))

# the same for a block
def bl.law(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: Bls(), +ps: Pts(), +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +fine: Ss.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +lanes: Bl.Fix.lanes(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +wf: Bl.Where.fine(Bl.Where{q, us, ks, w, x, far}, zs), +holds: Lo.Holds.all(Ss.Call.trees(c), m, new, old, ks, ws), +z: Nt.Res, +ez: {z == Ss.Go.run(n, o, ws, Lm.St(m, r, Fa.Eng(far, g), us), Lf.Funs(y, st, ps)) : Nt.Res}, +f: Nt.Fn, +m0: Nat, +n0: Nat, +c0: Nt.Ins, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +en: {Gc.Tree.count(Ss.Call.trees(c)) == n0 : Nat}, +few: Gc.Le(n0, Nu.n40()),
  +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(Lf.Funs(y, st, ps), f) == Some{Sl.Fun.of(m0, f, n0, c0)} : Maybe<&2, Nt.Fun>},
  body: @+p: Nat -> @+m2: Words() -> @+r2: Gc.Regs -> @+g2: Hp.Eng -> @+new2: Spots() -> @+old2: Spots() -> @+ws2: Words() -> SsQ.Here.live(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}) -> Ss.Here.room(Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}, m0) -> SsQ.Here.all(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}, Ss.Call.trees(c), ws2) ->
    Ss9Q.Ends(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Lf.Funs(y, st, ps), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Sn.Code.steps(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), 1n, p, Ss.Call.step(Lf.Blocks(st, ps), c), Leg.run(p, c0, ws2, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)))) -> Law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, z):
  +len = {Equal.trans(Nat, List.length(&2, Nt.Wd, ws), Gc.Tree.count(Ss.Call.trees(c)), n0, Ti.all.count(Ss.Call.trees(c), m, new, old, ks, ws, holds), en) : {List.length(&2, Nt.Wd, ws) == n0 : Nat}}
  start(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, fine, lanes, side, wf, holds, z, ez, f, m0, n0, c0, names, en, few, small, found,
    +p => +i => +m2 => +r2 => +g2 => +new2 => +old2 => +ws2 => +rd => +e2 => hits => ends.law(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, f, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), names, Nx.code.of(m0, f, n0, c0, ws, Lf.Funs(y, st, ps), found, len), i, m2, r2, g2, new2, old2, p, fine, lanes, z, Leg.run(p, c0, ws2, SsQ.Here.state(He.Own(q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2)), Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}), Lf.Funs(y, st, ps)),
      body(p)(m2)(r2)(g2)(new2)(old2)(ws2)(ready.live(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p, m0, ws2, rd))(ready.room(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p, m0, ws2, rd))(ready.all(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p, m0, ws2, rd)), e2, hits, mid.of(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, n, o, ws, i, m2, r2, g2, new2, old2, p, m0, ws2, rd)))
