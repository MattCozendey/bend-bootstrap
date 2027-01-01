# The way of a lane, from the run of Native
# =========================================
#
# LEMMA road: Road.law of ./lanes_road.bend, from three laws. Kept.next.law of ./lanes_kept_next.bend: the run of the call c comes to the next call, or ends with no value. It is asked for the shown cells alone (./lanes_road_shown.bend). Turns.law of ./lanes_turns.bend: the machine goes there too.
# Done.law: from the last call of a turn the machine comes to an end, and to no call. Block.law says nothing of that one.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_more.bend as Cm
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Lq
import ../../../../Compiler/Runtime/proofs/lane_hold.bend as H
import ../../../../Compiler/Runtime/proofs/lane_collected.bend as Cd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../../../Compiler/Select/proofs/walk_row.bend as Wr
import ../../Model/shared/memory.bend as Mm
import ./lanes_ways.bend as Wy
import ./lane_named.bend as Nm
import ./lane_roots.bend as Ro
import ./lane_law.bend as La
import ./lane_next.bend as Nx
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_kept_next.bend as Kn
import ./lanes_says_rule.bend as Up
import ./lanes_road_shown.bend as Rs
import ./lanes_road_sides.bend as Sd
import ./lanes_turns.bend as Tu
import ./lanes_there.bend as Te
import ./lanes_says.bend as Sy
import ./lanes_track.bend as Tr
import ./lanes_quits.bend as Qt
import ./lanes_call_enters.bend as Ce
import ./lanes_meets.bend as Mt
import ./lanes_road.bend as Rl

# PREMISE: Road.law for the last call of a turn. Its code puts the output in the memory and ends the turn
def Done.law() -> Type:
  @+n9: Nat -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+b: Fl.Val -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go ->
    @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() -> Nm.Fix.fine(x) -> Bl.Fix.lanes(x) -> Bl.Where.fine(p, zs) -> {Ss.Call.is_good(Ss.Call.done{b}) == True{} : Bool} -> {Sy.Shut(ps, Kr.Rule(n9, x, p)) == True{} : Bool} ->
      Tu.Given(g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh) -> Rl.End(Kr.Rule(n9, x, p), ps, g, x, l, Mt.Pose{Ss.Call.done{b}, N.Call.word(Ss.Call.done{b}, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as)

# The run
# -------

# the memory of the lane, with the answers that Turns.law found
def Now(+s: S.Space, +cs: S.Cells, +e: Hp.Eng, +oks: List<&2, Bool>) -> Ss.Here:
  Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks))

def Run.of(+x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words()) -> Nt.Res:
  Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x))

def Steps(+x: Ss.Fix) -> Nat:
  Nat.add(3n, Gc.Steps(Ss.Fix.max(x)))

def tight.with(x: Ss.Fix, p: Bl.Where, s: S.Space, +m: Bl.Words(), e: Hp.Eng, +oks: List<&2, Bool>, +zs: Gc.Tree, +la: Bl.Fix.lanes(x), h: Bl.Lane.tight(x, p, Bl.Space.here(s, m, e), zs)) -> Bl.Lane.tight(x, p, Bl.Space.here(s, m, Tu.Eng.with(e, oks)), zs):
  match x p s e la h:
    case Ss.Fix{+y, +lq, +max, +st, +ps} Bl.Where{+q, +us, +ks, +w, +k, None{}} S.Space{_, _, _, _, +r, S.Lay{+new, +old}} Hp.Eng{+pg, +mx, +ok} +la +h:
      +q0 = {La.lanes.none(y, lq, max, st, ps, la) : {lq == Gc.Lim.none{} : Gc.Lim}}
      +h1 = {(%q0 : Bl.Lane.tight(Ss.Fix{y, _, max, st, ps}, Bl.Where{q, us, ks, w, k, None{}}, Ss.Here{m, r, Hp.Eng{pg, mx, ok}, new, old}, zs); h) : Bl.Lane.tight(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, k, None{}}, Ss.Here{m, r, Hp.Eng{pg, mx, ok}, new, old}, zs)}
      %Equal.sym(Gc.Lim, lq, Gc.Lim.none{}, q0) : Bl.Lane.tight(Ss.Fix{y, _, max, st, ps}, Bl.Where{q, us, ks, w, k, None{}}, Ss.Here{m, r, Hp.Eng{pg, mx, oks}, new, old}, zs)
      h1
    case Ss.Fix{+y, +lq, +max, +st, +ps} Bl.Where{+q, +us, +ks, +w, +k, Some{+n}} S.Space{_, _, _, _, +r, S.Lay{+new, +old}} Hp.Eng{+pg, +mx, +ok} +la +h:
      +q0 = {La.lanes.none(y, lq, max, st, ps, la) : {lq == Gc.Lim.none{} : Gc.Lim}}
      +h1 = {(%q0 : Bl.Lane.tight(Ss.Fix{y, _, max, st, ps}, Bl.Where{q, us, ks, w, k, Some{n}}, Ss.Here{m, r, Hp.Eng{pg, mx, ok}, new, old}, zs); h) : Bl.Lane.tight(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, k, Some{n}}, Ss.Here{m, r, Hp.Eng{pg, mx, ok}, new, old}, zs)}
      %Equal.sym(Gc.Lim, lq, Gc.Lim.none{}, q0) : Bl.Lane.tight(Ss.Fix{y, _, max, st, ps}, Bl.Where{q, us, ks, w, k, Some{n}}, Ss.Here{m, r, Hp.Eng{pg, mx, oks}, new, old}, zs)
      h1

def all.with(p: Bl.Where, s: S.Space, +m: Bl.Words(), +e: Hp.Eng, +oks: List<&2, Bool>, +ts: Gc.Tree, +ws: Bl.Words(), h: Bl.Lane.all(p, Bl.Space.here(s, m, e), ts, ws)) -> Bl.Lane.all(p, Bl.Space.here(s, m, Tu.Eng.with(e, oks)), ts, ws):
  match p s h:
    case Bl.Where{_, _, _, _, _, _} S.Space{_, _, _, _, _, S.Lay{_, _}} h:
      h

# The places
# ----------

def lists.of(zs: Gc.Tree, h: Bl.Watches(zs)) -> H.Lists(zs):
  match zs h:
    case Gc.Tree.nil{} _:
      Unit{}
    case Gc.Tree.con{Gc.Tree.cell{_, _, _}, +rest} Tuple{_, h}:
      lists.of(rest, h)
    case Gc.Tree.con{Gc.Tree.leaf{_}, +rest} h:
      Empty.absurd(H.Lists(rest), h)
    case Gc.Tree.con{Gc.Tree.nil{}, +rest} h:
      Empty.absurd(H.Lists(rest), h)
    case Gc.Tree.con{Gc.Tree.con{_, _}, +rest} h:
      Empty.absurd(H.Lists(rest), h)
    case Gc.Tree.leaf{_} h:
      h
    case Gc.Tree.cell{_, _, _} h:
      h

def watches.of(p: Bl.Where, +zs: Gc.Tree, h: Bl.Where.fine(p, zs)) -> Bl.Watches(zs):
  match p h:
    case Bl.Where{_, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{h, _}}}}:
      h

def Where.w(p: Bl.Where) -> Nat:
  match p:
    case Bl.Where{_, _, _, w, _, _}:
      w

def list.of(+l: Nat, +y: Rt.Layout, +cs: S.Cells, s: S.Space, p: Bl.Where, h: Bl.Where.is(l, y, cs, s, p)) -> {Mt.Space.list(s) == Where.w(p) : Nat}:
  match s p h:
    case S.Space{_, _, +base, _, _, _} Bl.Where{_, _, _, +w, _, _} Tuple{_, Tuple{_, Tuple{+e, _}}}:
      %e : {Nat.sub(_, S.Watch.words()) == w : Nat}
      %K.add.comm(S.Watch.words(), w) : {Nat.sub(_, S.Watch.words()) == w : Nat}
      K.sub.add(S.Watch.words(), w)

# the lane has the same places at the next call
def places.like(+l: Nat, +y: Rt.Layout, cs: S.Cells, +m: Bl.Words(), s: S.Space, s2: S.Space, p: Bl.Where, li: Tu.Space.like(s, s2), h: Bl.Where.is(l, y, cs, s, p)) -> Bl.Where.is(l, y, S.Cells.with(cs, m), s2, p):
  match cs s s2 p li h:
    case S.Cells{_, +shown, +notes, +ss} S.Space{+start, +lim, +base, +old, _, _} S.Space{+start2, +lim2, +base2, +old2, +r2, +la2} Bl.Where{+q, +us, +ks, +w, +k, +far} Tuple{+a, Tuple{+b, Tuple{+d, Tuple{+f, _}}}} +h:
      %Equal.sym(Nat, start2, start, a) : Bl.Where.is(l, y, S.Cells{m, shown, notes, ss}, S.Space{_, lim2, base2, old2, r2, la2}, Bl.Where{q, us, ks, w, k, far})
      %Equal.sym(Nat, lim2, lim, b) : Bl.Where.is(l, y, S.Cells{m, shown, notes, ss}, S.Space{start, _, base2, old2, r2, la2}, Bl.Where{q, us, ks, w, k, far})
      %Equal.sym(Nat, base2, base, d) : Bl.Where.is(l, y, S.Cells{m, shown, notes, ss}, S.Space{start, lim, _, old2, r2, la2}, Bl.Where{q, us, ks, w, k, far})
      %Equal.sym(Nat, old2, old, f) : Bl.Where.is(l, y, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, _, r2, la2}, Bl.Where{q, us, ks, w, k, far})
      h

# a lane with no collection on the way has all its watched frames
def kept.all(p: Bl.Where, +c: Ss.Call, +zs: Gc.Tree, +i: Nat, +le: Gc.Le(Gc.Tree.count(zs), i), h: Bl.Kept(p, c, zs, i)) -> {i == Gc.Tree.count(zs) : Nat}:
  match p h:
    case Bl.Where{_, _, _, _, _, _} Inl{h}:
      h
    case Bl.Where{_, _, _, _, +k, _} Inr{+h}:
      L.le.anti(i, Gc.Tree.count(zs), (%Equal.sym(Nat, i, Lq.Keep(k, Gc.Tree.count(Ss.Call.trees(c)), Gc.Tree.count(zs)), h) : {Nat.is_le(_, Gc.Tree.count(zs)) == True{} : Bool}; Cd.keep.all(Nat.is_lt(Lq.Most(k, Gc.Tree.count(Ss.Call.trees(c))), Gc.Tree.count(zs)), Lq.Most(k, Gc.Tree.count(Ss.Call.trees(c))), Gc.Tree.count(zs), {==})), le)

def take.of(+zs: Gc.Tree, +i: Nat, +e: {i == Gc.Tree.count(zs) : Nat}, +li: H.Lists(zs)) -> {Lc.take(i, zs) == zs : Gc.Tree}:
  %Equal.sym(Nat, i, Gc.Tree.count(zs), e) : {Lc.take(_, zs) == zs : Gc.Tree}
  Ro.take.all(zs, li)

# The next call
# -------------

# the cells of the watched frames and of the frames below, with the word of the frames at d
def moved(p: Bl.Where, s: S.Space, s2: S.Space, +m0: Bl.Words(), +e0: Hp.Eng, +m: Bl.Words(), +e2: Hp.Eng, +i: Nat, +c: Ss.Call, +ws: Bl.Words(), +d: Ss.Call, +vs: Bl.Words(), +w2: Nt.Wd, +n: Nat, +ei: {i == n : Nat}, +ew: {w2 == N.Call.word(d, vs) : Nt.Wd}, +el: {Mt.Space.list(s) == Where.w(p) : Nat},
  h: Bl.Cells.same(p, Bl.Space.here(s, m0, e0), i, c, ws, d, vs, Bl.Space.here(s2, m, e2))) -> Mt.Cells.moved(Mt.Space.list(s), n, c, N.Call.word(c, ws), m0, d, w2, m):
  match p s s2 el h:
    case Bl.Where{_, _, _, +w, _, _} S.Space{_, _, +base, _, _, S.Lay{_, _}} S.Space{_, _, _, _, _, S.Lay{_, _}} +el +h:
      %ei : Mt.Cells.moved(Nat.sub(base, S.Watch.words()), _, c, N.Call.word(c, ws), m0, d, w2, m)
      %Equal.sym(Nat, Nat.sub(base, S.Watch.words()), w, el) : Mt.Cells.moved(_, i, c, N.Call.word(c, ws), m0, d, w2, m)
      %Equal.sym(Nt.Wd, w2, N.Call.word(d, vs), ew) : Mt.Cells.moved(w, i, c, N.Call.word(c, ws), m0, d, _, m)
      h

# Here of ./lanes_meets.bend at the next call
def here.at(+g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Bl.Words(), +s2: S.Space, +d: Ss.Call, +w2: Nt.Wd, +vs: Bl.Words(), +zs: Gc.Tree, +p: Bl.Where, +e2: Hp.Eng, +o2: Ss.Go, +z2: S.Cpu, +u: Mm.Buffers, +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +gd: {Ss.Call.is_good(d) == True{} : Bool}, +fr: Tu.Fresh(g, d, u), +ew: {w2 == N.Call.word(d, vs) : Nt.Wd},
  +ca: N.Prog.calls(g, l, d, w2, z2, u, S.Cells.with(cs, m), s2), +wh: Sy.Watch.holds(zs, m, S.Space.lay(s2), Sy.Cells.shown(cs), S.Space.watch(s2, 0n)), sd: Tu.Stands(g, x, l, d, z2, u, S.Cells.with(cs, m), s2, p, e2, zs, vs, o2)) -> Mt.Here(g, x, l, Mt.Pose{d, w2, m, s2, zs}, z2, u, S.Cells.with(cs, m)):
  match cs ca wh sd:
    case S.Cells{_, +shown, +notes, +ss} +ca +wh sd:
      ({==}, (wh, (((fi, la), (fr, gd)), (p, (e2, (vs, (o2, ((ca, (ew, wf)), sd))))))))

def tight.at(+x: Ss.Fix, +p: Bl.Where, +k: Ss.Here, +h: Ss.Here, +zs: Gc.Tree, +ys: Gc.Tree, +ek: {k == h : Ss.Here}, +ez: {ys == zs : Gc.Tree}, t: Bl.Lane.tight(x, p, k, ys)) -> Bl.Lane.tight(x, p, h, zs):
  %ek : Bl.Lane.tight(x, p, _, zs)
  %ez : Bl.Lane.tight(x, p, k, _)
  t

# the lane stands there with the shown cells too
def known.at(+x: Ss.Fix, p: Bl.Where, cs: S.Cells, +m: Bl.Words(), +h: Ss.Here, +d: Ss.Call, +vs: Bl.Words(), +zs: Gc.Tree, +ys: Gc.Tree, +k: Ss.Here, +ez: {ys == zs : Gc.Tree}, +ek: {k == h : Ss.Here}, ti: Bl.Lane.tight(x, Tu.Shown(p, cs), k, ys), al: Bl.Lane.all(Tu.Shown(p, cs), k, Ss.Call.trees(d), vs)) -> Tu.Known(x, p, S.Cells.with(cs, m), h, d, zs, vs):
  match p cs ti al:
    case Bl.Where{+q, +us, _, +w, +xk, +fa} S.Cells{_, +shown, _, _} ti al:
      (tight.at(x, Bl.Where{q, us, Bl.Some.words(shown), w, xk, fa}, k, h, zs, ys, ek, ez, ti), (%ek : Bl.Lane.all(Bl.Where{q, us, Bl.Some.words(shown), w, xk, fa}, _, Ss.Call.trees(d), vs); al))

# the memory of the lane only grows
def end.on(s: S.Space, s2: S.Space, +m0: Bl.Words(), e0: Hp.Eng, +m: Bl.Words(), e2: Hp.Eng, li: Tu.Space.like(s, s2)) -> Gc.Le(Rs.Here.end(Bl.Space.here(s, m0, e0)), Rs.Here.end(Bl.Space.here(s2, m, e2))):
  match s s2 li:
    case S.Space{_, _, _, _, _, S.Lay{_, _}} S.Space{_, _, _, _, _, S.Lay{_, _}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, h}}}}:
      h

def stands.at(+g: N.Prog, +x: Ss.Fix, +l: Nat, cs: S.Cells, +m: Bl.Words(), +s2: S.Space, +d: Ss.Call, +w2: Nt.Wd, +vs: Bl.Words(), +zs: Gc.Tree, +ys: Gc.Tree, +p: Bl.Where, +k: Ss.Here, +o2: Ss.Go, +z2: S.Cpu, +u: Mm.Buffers, +ez: {ys == zs : Gc.Tree}, +ek: {k == Bl.Space.here(s2, m, Bl.Here.eng(k)) : Ss.Here}, +bl: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, ca: N.Prog.calls(g, l, d, w2, z2, u, S.Cells.with(cs, m), s2), wa: Tu.Words.at(g, z2, u, vs),
  wi: Bl.Where.is(l, N.Prog.layout(g), S.Cells.with(cs, m), s2, p), ti: Bl.Lane.tight(x, p, k, ys), al: Bl.Lane.all(p, k, Ss.Call.trees(d), vs), ns: Gc.And({Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>}, {Ss.Go.suits(o2, d) == True{} : Bool}), ph: Tu.Prog.has(g, x, u), en: Tu.Engine.is(l, p, u, Bl.Here.eng(k)), fi: Tu.Fits(l, g, p, u, m), kn: Tu.Known(x, p, S.Cells.with(cs, m), Bl.Space.here(s2, m, Bl.Here.eng(k)), d, zs, vs)) ->
  Tu.Stands(g, x, l, d, z2, u, S.Cells.with(cs, m), s2, p, Bl.Here.eng(k), zs, vs, o2):
  match cs ca wi kn:
    case S.Cells{_, _, _, _} ca wi kn:
      (w2, (bl, ((ca, wa), (wi, (tight.at(x, p, k, Bl.Space.here(s2, m, Bl.Here.eng(k)), zs, ys, ek, ez, ti), ((%ek : Bl.Lane.all(p, _, Ss.Call.trees(d), vs); al), (ns, (ph, (en, (fi, kn))))))))))

def next.of(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +a: Mt.Pose, +cs: S.Cells, +d: Mt.Pose, +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +k: Nat, +ec: {c == Mt.Pose.call(a) : Ss.Call}, +ek: {k == Bl.Len(Bl.Call.below(c)) : Nat}, ho: Mt.Hop(N.Prog.blocks(g), Mt.Pose.call(a), Mt.Pose.call(d)), st: Mt.Stays(a, d), +gd: {Ss.Call.is_good(Mt.Pose.call(d)) == True{} : Bool}, at: Mt.At(g, x, l, cs, d, z2, u, hs, k)) -> Mt.Next(1n, g, x, l, a, cs, d, z2, u, hs):
  ((d, ((ho, (st, Inl{{==}})), (gd, {==}))), (k, ((a, ({==}, (Inl{{==}}, (%ec : {k == Bl.Len(Bl.Call.below(_)) : Nat}; ek)))), at)))

# no collection was on the way
def next.all(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +oks: List<&2, Bool>, +d: Ss.Call, +j: Nat, +o2: Ss.Go, +vs: Bl.Words(), +k: Ss.Here, +i: Nat, +z2: S.Cpu, +u: Mm.Buffers, +m: Bl.Words(), +s2: S.Space, +w2: Nt.Wd, +hs: N.Halfs(),
  +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +bl: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +wi: Bl.Where.is(l, N.Prog.layout(g), cs, s, p), ho: Mt.Hop(N.Prog.blocks(g), c, d), +ei: {i == Gc.Tree.count(zs) : Nat}, cm: Bl.Cells.same(p, Now(s, cs, e, oks), i, c, ws, d, vs, k), +t0: Bl.Lane.tight(x, p, Now(s, cs, e, oks), zs), at: Bl.Calls.at(x, Tu.Shown(p, cs), Now(s, cs, e, oks), zs, d, j, o2, vs, k, i, n, o, ws),
  +fr: Tu.Fresh(g, d, u), +ca: N.Prog.calls(g, l, d, w2, z2, u, S.Cells.with(cs, m), s2), wa: Tu.Words.at(g, z2, u, vs), +ew: {w2 == N.Call.word(d, vs) : Nt.Wd}, +li: Tu.Space.like(s, s2), +ek: {k == Bl.Space.here(s2, m, Bl.Here.eng(k)) : Ss.Here}, wh: Sy.Watch.holds(Lc.take(i, zs), m, S.Space.lay(s2), Sy.Cells.shown(cs), S.Space.watch(s2, 0n)),
  ph: Tu.Prog.has(g, x, u), en: Tu.Engine.is(l, p, u, Bl.Here.eng(k)), ft: Tu.Fits(l, g, p, u, m), fo: Bl.Forks.at(hs, N.Prog.nums(g), d, m, w2, Bl.Len(Bl.Call.below(c))), st: N.Stay(N.Lane.others(l, N.Prog.layout(g), cs), m, S.Cells.mem(cs))) -> Mt.Next(1n, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, cs, Mt.Pose{d, w2, m, s2, zs}, z2, u, hs):
  match at:
    case Tuple{_, Tuple{+ns, Tuple{+ti, Tuple{+al, Tuple{_, +gd}}}}}:
      +ez = {take.of(zs, i, ei, lists.of(zs, watches.of(p, zs, wf))) : {Lc.take(i, zs) == zs : Gc.Tree}}
      +y0 = N.Prog.layout(g)
      +up = {(%Equal.sym(Ss.Here, k, Bl.Space.here(s2, m, Bl.Here.eng(k)), ek) : Gc.Le(Rs.Here.end(Now(s, cs, e, oks)), Rs.Here.end(_)); end.on(s, s2, S.Cells.mem(cs), Tu.Eng.with(e, oks), m, Bl.Here.eng(k), li)) : Gc.Le(Rs.Here.end(Now(s, cs, e, oks)), Rs.Here.end(k))}
      next.of(g, x, l, c, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, cs, Mt.Pose{d, w2, m, s2, zs}, z2, u, hs, Bl.Len(Bl.Call.below(c)), {==}, {==}, ho,
        (li, ({==}, moved(p, s, s2, S.Cells.mem(cs), Tu.Eng.with(e, oks), m, Bl.Here.eng(k), i, c, ws, d, vs, w2, Gc.Tree.count(zs), ei, ew, list.of(l, N.Prog.layout(g), cs, s, p, wi), (%ek : Bl.Cells.same(p, Now(s, cs, e, oks), i, c, ws, d, vs, _); cm)))), gd,
        (fo, (st, here.at(g, x, l, cs, m, s2, d, w2, vs, zs, p, Bl.Here.eng(k), o2, z2, u, fi, la, wf, gd, fr, ew, ca, (%ez : Sy.Watch.holds(_, m, S.Space.lay(s2), Sy.Cells.shown(cs), S.Space.watch(s2, 0n)); wh),
          stands.at(g, x, l, cs, m, s2, d, w2, vs, zs, Lc.take(i, zs), p, k, o2, z2, u, ez, ek, bl, ca, wa, places.like(l, y0, cs, m, s, s2, p, li, wi),
            Rs.tight(l, y0, cs, s, x, p, Now(s, cs, e, oks), k, zs, Lc.take(i, zs), up, wi, t0, ti), Rs.all(l, y0, cs, s, p, k, Ss.Call.trees(d), vs, wi, al), ns, ph, en, ft, known.at(x, p, cs, m, Bl.Space.here(s2, m, Bl.Here.eng(k)), d, vs, zs, Lc.take(i, zs), k, ez, ek, ti, al))))))

# A collection on the way
# -----------------------

def backs.of(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Tu.Turn.back(two, d, v, d1, u, 1)) -> Tr.Backs(True{}, two, d, v):
  (+vs, (+ws, (a, (b, (_, e))))) = h
  (vs, (ws, (u, (1, (a, (b, (e, {==})))))))

def returned.in(b1: Tr.Acts(), +b2: Tr.Acts(), +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +d0: S.Cpu, +v0: Mm.Buffers, +hs: N.Halfs(), +z1: S.Cpu, +v1: Mm.Buffers, t: Tr.Track(b1, N.Prog.two(g), z, v, d0, v0, hs), +st: Tr.Step(Tr.Act.turn{}, N.Prog.two(g), d0, v0, z1, v1, Nil{}), +en: {N.Enters(g, z1) == True{} : Bool}, +k: Tr.Backs(True{}, N.Prog.two(g), d0, v0)) -> Mt.Returned(List.append(&2, Tr.Act, b1, Con{Tr.Act.turn{}, b2}), g, z, v):
  match b1 t:
    case Nil{} Tuple{+a, Tuple{+b, _}}:
      Inl{(z1, (v1, (Nil{}, ((%a : Tr.Step(Tr.Act.turn{}, N.Prog.two(g), _, v, z1, v1, Nil{}); (%b : Tr.Step(Tr.Act.turn{}, N.Prog.two(g), d0, _, z1, v1, Nil{}); st)), (en, (%a : Tr.Backs(True{}, N.Prog.two(g), _, v); (%b : Tr.Backs(True{}, N.Prog.two(g), d0, _); k)))))))}
    case Con{+a, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{+ks, Tuple{s, Tuple{_, t}}}}}}:
      Inr{(d1, (y, (gs, (s, returned.in(rest, b2, g, d1, y, d0, v0, ks, z1, v1, t, st, en, k)))))}

def calls.of(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, h: Tu.Stands(g, x, l, c, z, v, cs, s, p, e, zs, ws, o)) -> Gc.Alt({N.Enters(g, z) == True{} : Bool}, {Ss.Call.step(N.Prog.blocks(g), c) == Fl.Step.wrong{} : Fl.Step}):
  (+w, (_, ((a, _), _))) = h
  Ce.enters(g, l, c, w, z, v, cs, s, a)

def again.if(+g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +c: Ss.Call, +b1: Tr.Acts(), +b2: Tr.Acts(), +d0: S.Cpu, +v0: Mm.Buffers, +z1: S.Cpu, +v1: Mm.Buffers, t: Tr.Track(b1, N.Prog.two(g), z, v, d0, v0, Nil{}), st: Tr.Step(Tr.Act.turn{}, N.Prog.two(g), d0, v0, z1, v1, Nil{}), k: Tr.Backs(True{}, N.Prog.two(g), d0, v0), h: Gc.Alt({N.Enters(g, z1) == True{} : Bool}, {Ss.Call.step(N.Prog.blocks(g), c) == Fl.Step.wrong{} : Fl.Step})) ->
  Gc.Alt({Ss.Call.step(N.Prog.blocks(g), c) == Fl.Step.wrong{} : Fl.Step}, Mt.Returned(List.append(&2, Tr.Act, b1, Con{Tr.Act.turn{}, b2}), g, z, v)):
  match h:
    case Inl{+en}:
      Inr{returned.in(b1, b2, g, z, v, d0, v0, Nil{}, z1, v1, t, st, en, k)}
    case Inr{w}:
      Inl{w}

def again(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +zs: Gc.Tree, +o: Ss.Go, +bs: Tr.Acts(), h: Tu.Again(g, x, l, c, z, v, cs, s, p, zs, o, bs)) -> Gc.Alt({Ss.Call.step(N.Prog.blocks(g), c) == Fl.Step.wrong{} : Fl.Step}, Mt.Returned(bs, g, z, v)):
  (+b1, (+b2, (+d0, (+v0, (+z1, (+v1, (+m, (+s1, (+e, (+us, (+q, ((t, (st, k)), ((sd, _), _))))))))))))) = h
  %Equal.sym(Tr.Acts(), bs, List.append(&2, Tr.Act, b1, Con{Tr.Act.turn{}, b2}), q) : Gc.Alt({Ss.Call.step(N.Prog.blocks(g), c) == Fl.Step.wrong{} : Fl.Step}, Mt.Returned(_, g, z, v))
  again.if(g, z, v, c, b1, b2, d0, v0, z1, v1, t, st, backs.of(N.Prog.two(g), d0, v0, z1, v1, k), calls.of(g, x, l, c, z1, v1, S.Cells.with(cs, m), s1, p, e, zs, us, o, sd))

# The road
# --------

def wrong.road(+ru: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +bl: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, w: {Ss.Call.step(N.Prog.blocks(g), c) == Fl.Step.wrong{} : Fl.Step}) -> Rl.Road(ru, ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  Inl{Rl.wrong.at(x, N.Prog.blocks(g), Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, bl, w)}

def whole.road(+ru: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +bl: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +wi: Bl.Where.is(l, N.Prog.layout(g), cs, s, p), +bs: Tr.Acts(), +d: Mt.Pose, +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), a: Gc.And(Sy.Along(as, bs), {Tr.Ends.turn(bs) == True{} : Bool}), t: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs), cl: Tu.Clear(bs, Some{Mt.Pose.call(d)}, g, z, v), wy: Rl.Ways(g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, bs), sy: Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, ru, ps, N.Prog.two(g), z, v),
  h: Gc.Alt({Ss.Call.step(N.Prog.blocks(g), c) == Fl.Step.wrong{} : Fl.Step}, Gc.Alt(Mt.Next(1n, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, cs, d, z2, u, hs), Mt.Returned(bs, g, z, v)))) -> Rl.Road(ru, ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Inl{w}:
      wrong.road(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, bl, w)
    case Inr{h}:
      Inr{Inl{(bs, (d, (z2, (u, (hs, (a, (t, (cl, ((h, wy), sy)))))))))}}

def back.or(-A: Data, -B: Data, -C: Data, h: Gc.Alt(A, C)) -> Gc.Alt(A, Gc.Alt(B, C)):
  match h:
    case Inl{h}:
      Inl{h}
    case Inr{h}:
      Inr{Inr{h}}

def next.road(+ru: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +bl: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +wi: Bl.Where.is(l, N.Prog.layout(g), cs, s, p), +t0: Bl.Lane.tight(x, p, Now(s, cs, e, oks), zs), +d: Ss.Call, +j: Nat, +o2: Ss.Go, +vs: Bl.Words(), +k: Ss.Here, +i: Nat, ho: Mt.Hop(N.Prog.blocks(g), c, d), ke: Bl.Kept(p, c, zs, i), cm: Bl.Cells.same(p, Now(s, cs, e, oks), i, c, ws, d, vs, k), ca: Bl.Calls.at(x, Tu.Shown(p, cs), Now(s, cs, e, oks), zs, d, j, o2, vs, k, i, n, o, ws), +bs: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +m: Bl.Words(), +s2: S.Space, +w2: Nt.Wd, +hs: N.Halfs(),
  +fr: Tu.Fresh(g, d, u), +cl: N.Prog.calls(g, l, d, w2, z2, u, S.Cells.with(cs, m), s2), wa: Tu.Words.at(g, z2, u, vs), +ew: {w2 == N.Call.word(d, vs) : Nt.Wd}, +li: Tu.Space.like(s, s2), +ek: {k == Bl.Space.here(s2, m, Bl.Here.eng(k)) : Ss.Here}, wh: Sy.Watch.holds(Lc.take(i, zs), m, S.Space.lay(s2), Sy.Cells.shown(cs), S.Space.watch(s2, 0n)),
  ph: Tu.Prog.has(g, x, u), en: Tu.Engine.is(l, p, u, Bl.Here.eng(k)), ft: Tu.Fits(l, g, p, u, m), fo: Bl.Forks.at(hs, N.Prog.nums(g), d, m, w2, Bl.Len(Bl.Call.below(c))), st: N.Stay(N.Lane.others(l, N.Prog.layout(g), cs), m, S.Cells.mem(cs)), h: Tu.Whole(g, x, l, c, z, v, cs, s, p, zs, i, o, bs)) ->
  Gc.Alt({Ss.Call.step(N.Prog.blocks(g), c) == Fl.Step.wrong{} : Fl.Step}, Gc.Alt(Mt.Next(1n, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, cs, Mt.Pose{d, w2, m, s2, zs}, z2, u, hs), Mt.Returned(bs, g, z, v))):
  match h:
    case Inl{Tuple{+le, _}}:
      Inr{Inl{next.all(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, oks, d, j, o2, vs, k, i, z2, u, m, s2, w2, hs, fi, la, wf, bl, wi, ho, kept.all(p, c, zs, i, le, ke), cm, t0, ca, fr, cl, wa, ew, li, ek, wh, ph, en, ft, fo, st)}}
    case Inr{h}:
      back.or({Ss.Call.step(N.Prog.blocks(g), c) == Fl.Step.wrong{} : Fl.Step}, Mt.Next(1n, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, cs, Mt.Pose{d, w2, m, s2, zs}, z2, u, hs), Mt.Returned(bs, g, z, v), again(g, x, l, c, z, v, cs, s, p, Lc.take(i, zs), o, bs, h))

def arrives.road(+ru: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +bl: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +wi: Bl.Where.is(l, N.Prog.layout(g), cs, s, p), +t0: Bl.Lane.tight(x, p, Now(s, cs, e, oks), zs), +d: Ss.Call, +j: Nat, +o2: Ss.Go, +vs: Bl.Words(), +k: Ss.Here, +i: Nat, ho: Mt.Hop(N.Prog.blocks(g), c, d), ke: Bl.Kept(p, c, zs, i), cm: Bl.Cells.same(p, Now(s, cs, e, oks), i, c, ws, d, vs, k), ca: Bl.Calls.at(x, Tu.Shown(p, cs), Now(s, cs, e, oks), zs, d, j, o2, vs, k, i, n, o, ws), h: Tu.Arrives(ru, ps, g, x, l, z, v, cs, s, p, zs, i, c, o, n, as, d, vs, k)) -> Rl.Road(ru, ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Tuple{+bs, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{+s2, Tuple{Tuple{al, Tuple{_, lt}}, Tuple{t, Tuple{Tuple{fr, Tuple{Tuple{Tuple{cl, Tuple{Tuple{wa, ew}, li}}, Tuple{Tuple{ek, wh}, Tuple{ph, Tuple{en, ft}}}}, st}}, Tuple{Tuple{fo, +wo}, Tuple{cr, sy}}}}}}}}}}:
      +m = Bl.Here.mem(k)
      +w2 = N.Call.word(d, vs)
      whole.road(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, fi, la, wf, bl, wi, bs, Mt.Pose{d, w2, m, s2, zs}, z2, u, hs, (al, lt), t, cr, (p, (i, (o, wo))), sy, next.road(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, fi, la, wf, bl, wi, t0, d, j, o2, vs, k, i, ho, ke, cm, ca, bs, z2, u, m, s2, w2, hs, fr, cl, wa, ew, li, ek, wh, ph, en, ft, fo, st, wo))

def ends.road(+ru: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +en: {n == Steps(x) : Nat}, +as: Tr.Acts(), +oks: List<&2, Bool>, +r: Maybe<&2, Nt.Res>, wy: Rl.Why(l, x, c, r), h: Tu.Ends(ru, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, r)) -> Rl.Road(ru, ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Tuple{+bs, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{Tuple{al, Tuple{le, bh}}, Tuple{t, Tuple{Tuple{q, _}, Tuple{Tuple{cr, Tuple{+i, wh}}, sy}}}}}}}}:
      Inr{Inr{(bs, (z2, (u, (hs, (r, ((al, ((%en : Gc.Le(Wy.Turns(bs), Wy.Bound(x, _)); le), bh)), (t, (q, ((cr, ((p, (i, (o, wh))), wy)), sy)))))))))}}

def why.of(+l: Nat, +x: Ss.Fix, c: Ss.Call, +r: Nt.Res, h: Gc.Alt(Ss.Ends.stuck(x, Ss.Call.step(Ss.Fix.bs(x), c), r), Ss.Ends.memory(x, Ss.Call.step(Ss.Fix.bs(x), c), r))) -> Rl.Why(l, x, c, Some{r}):
  match c h:
    case Ss.Call.done{_} _:
      Unit{}
    case Ss.Call.block{_, _, _, _} h:
      h
    case Ss.Call.eval{_, _} h:
      h
    case Ss.Call.apply{_, _, _, _} h:
      h
    case Ss.Call.call{_, _, _, _, _} h:
      h

def both.ends(+ru: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +en: {n == Steps(x) : Nat}, +as: Tr.Acts(), +oks: List<&2, Bool>, +r: Nt.Res, wy: Rl.Why(l, x, c, Some{r}), h: Gc.Alt(Tu.Ends(ru, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, Some{r}), Gc.And(Gc.Lt(0n, l), Tu.Ends(ru, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, None{})))) -> Rl.Road(ru, ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Inl{h}:
      ends.road(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, en, as, oks, Some{r}, wy, h)
    case Inr{Tuple{+l1, h}}:
      ends.road(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, en, as, oks, None{}, l1, h)

def both.calls(+ru: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +en: {n == Steps(x) : Nat}, +as: Tr.Acts(), +oks: List<&2, Bool>, +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +bl: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +wi: Bl.Where.is(l, N.Prog.layout(g), cs, s, p), +t0: Bl.Lane.tight(x, p, Now(s, cs, e, oks), zs), +d: Ss.Call, +j: Nat, +o2: Ss.Go, +vs: Bl.Words(), +k: Ss.Here, +i: Nat, ho: Mt.Hop(N.Prog.blocks(g), c, d), ke: Bl.Kept(p, c, zs, i), cm: Bl.Cells.same(p, Now(s, cs, e, oks), i, c, ws, d, vs, k), ca: Bl.Calls.at(x, Tu.Shown(p, cs), Now(s, cs, e, oks), zs, d, j, o2, vs, k, i, n, o, ws), h: Gc.Alt(Tu.Arrives(ru, ps, g, x, l, z, v, cs, s, p, zs, i, c, o, n, as, d, vs, k), Gc.And(Gc.Lt(0n, l), Tu.Ends(ru, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, None{})))) -> Rl.Road(ru, ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Inl{h}:
      arrives.road(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, fi, la, wf, bl, wi, t0, d, j, o2, vs, k, i, ho, ke, cm, ca, h)
    case Inr{Tuple{+l1, h}}:
      ends.road(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, en, as, oks, None{}, l1, h)

# The next call and the end, of the first lane and of a helper
# ------------------------------------------------------------

def calls.any(+ru: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +en: {n == Steps(x) : Nat}, +as: Tr.Acts(), +oks: List<&2, Bool>, +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +bl: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +wi: Bl.Where.is(l, N.Prog.layout(g), cs, s, p), +sh: {Sy.Shut(ps, ru) == True{} : Bool}, ask: @+t: Tu.Ask -> Tu.Asks(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, t) -> Tu.Answers(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, t), +t0: Bl.Lane.tight(x, p, Now(s, cs, e, oks), zs), +d: Ss.Call, +j: Nat, +lt: Gc.Lt(j, n), ho: Mt.Hop(N.Prog.blocks(g), c, d), +o2: Ss.Go, +vs: Bl.Words(), +k: Ss.Here, +i: Nat, ke: Bl.Kept(p, c, zs, i), cm: Bl.Cells.same(p, Now(s, cs, e, oks), i, c, ws, d, vs, k),
  nc: Bl.Next.call(x, p, Now(s, cs, e, oks), n, o, ws, c, d, j, o2, vs, k), +ca: Bl.Calls.at(x, Tu.Shown(p, cs), Now(s, cs, e, oks), zs, d, j, o2, vs, k, i, n, o, ws), gk: Kr.Goes.kept(ru, x, p, Now(s, cs, e, oks), n, o, ws, j, o2, vs, k), nr: Tu.Near.call(x, p, Now(s, cs, e, oks), n, o, ws, j, o2, vs, k)) -> Rl.Road(ru, ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  both.calls(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, en, as, oks, fi, la, wf, bl, wi, t0, d, j, o2, vs, k, i, ho, ke, cm, ca, ask(Tu.Ask.call{d, j, o2, vs, k, i})((lt, (ca, (nc, (nr, gk))))))

def quits.any(+ru: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +en: {n == Steps(x) : Nat}, +as: Tr.Acts(), +oks: List<&2, Bool>, +sh: {Sy.Shut(ps, ru) == True{} : Bool}, ask: @+t: Tu.Ask -> Tu.Asks(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, t) -> Tu.Answers(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, t), +r: Nt.Res, +er: {r == Run.of(x, p, Now(s, cs, e, oks), n, o, ws) : Nt.Res}, +ie: Qt.Is.end(r, 0n), wy: Rl.Why(l, x, c, Some{r}), ne: Bl.Next.end(x, p, Now(s, cs, e, oks), n, o, ws, r), ke: Kr.Ends.kept(ru, x, p, Now(s, cs, e, oks), n, o, ws, r), nr: Tu.Near.end(x, p, Now(s, cs, e, oks), n, o, ws, r)) -> Rl.Road(ru, ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  both.ends(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, en, as, oks, r, wy, ask(Tu.Ask.end{r})((er, (ne, (nr, (ke, ie))))))

def named.same(+f: Nt.Fn, +f2: Nt.Fn, +o: Ss.Go, a: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, b: {Ss.Go.fn(o) == Some{f2} : Maybe<&2, Nt.Fn>}) -> {f == f2 : Nt.Fn}:
  K.some.inj(Nt.Fn, f, f2, Equal.trans(Maybe<&2, Nt.Fn>, Some{f}, Ss.Go.fn(o), Some{f2}, Equal.sym(Maybe<&2, Nt.Fn>, Ss.Go.fn(o), Some{f}, a), b))

# the function of c takes the words ws, for c is there
def has.not(+ru: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +bl: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +f: Nt.Fn, +ef: {f == Ss.Call.fn(c) : Nt.Fn}, +no: {Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), f), List.length(&2, Nt.Wd, ws)) == None{} : Maybe<&2, Nt.Ins>}, h: Gc.Alt({Ss.Call.step(Ss.Fix.bs(x), c) == Fl.Step.wrong{} : Fl.Step}, Nx.Has(Bl.Lane.fs(x), Ss.Call.fn(c), ws))) -> Rl.Road(ru, ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Inl{w}:
      Inl{(0n, (Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, ({==}, (Inl{{==}}, Inl{w}))))}
    case Inr{Tuple{+b, +y}}:
      K.none.some(Nt.Ins, Rl.Road(ru, ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as), b, {Equal.trans(Maybe<&2, Nt.Ins>, None{}, Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), f), List.length(&2, Nt.Wd, ws)), Some{b}, Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), f), List.length(&2, Nt.Wd, ws)), None{}, no),
        (%Equal.sym(Nt.Fn, f, Ss.Call.fn(c), ef) : {Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), _), List.length(&2, Nt.Wd, ws)) == Some{b} : Maybe<&2, Nt.Ins>}; y)) : {None{} == Some{b} : Maybe<&2, Nt.Ins>}})

def last.any(+ru: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +en: {n == Steps(x) : Nat}, +as: Tr.Acts(), +oks: List<&2, Bool>, +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +bl: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +wi: Bl.Where.is(l, N.Prog.layout(g), cs, s, p), +sh: {Sy.Shut(ps, ru) == True{} : Bool}, +gd: {Ss.Call.is_good(c) == True{} : Bool}, +th: S.There(N.Prog.blocks(g), c), +al: Bl.Lane.all(p, Now(s, cs, e, oks), Ss.Call.trees(c), ws), +nm: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, ask: @+t: Tu.Ask -> Tu.Asks(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, t) -> Tu.Answers(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, t), +r: Nt.Res, +er: {r == Run.of(x, p, Now(s, cs, e, oks), n, o, ws) : Nt.Res}, +ie: Qt.Is.end(r, 0n), wy: Rl.Why(l, x, c, Some{r}), h: Kn.Ends.last(ru, x, p, Now(s, cs, e, oks), n, o, ws, r)) -> Rl.Road(ru, ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Inl{Tuple{ne, Tuple{ke, nr}}}:
      quits.any(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, en, as, oks, sh, ask, r, er, ie, wy, ne, ke, nr)
    case Inr{Tuple{+f, Tuple{+nf, +no}}}:
      has.not(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, bl, f, named.same(f, Ss.Call.fn(c), o, nf, nm), no, Te.code(x, p, Now(s, cs, e, oks), c, ws, fi, la, gd, al, (%bl : S.There(_, c); th)))

def next.any(+ru: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +en: {n == Steps(x) : Nat}, +as: Tr.Acts(), +oks: List<&2, Bool>, +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +bl: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +wi: Bl.Where.is(l, N.Prog.layout(g), cs, s, p), +sh: {Sy.Shut(ps, ru) == True{} : Bool}, ask: @+t: Tu.Ask -> Tu.Asks(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, t) -> Tu.Answers(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, t), +t0: Bl.Lane.tight(x, p, Now(s, cs, e, oks), zs), +d: Ss.Call, +j: Nat, fu: Rd.Fuel(n, 3n, j), ho: Mt.Hop(N.Prog.blocks(g), c, d), h: Rs.Is.next(ru, x, p, cs, Now(s, cs, e, oks), zs, c, d, j, n, o, ws)) -> Rl.Road(ru, ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match fu h:
    case Tuple{+lt, _} Tuple{+o2, Tuple{+vs, Tuple{+k, Tuple{+i, Tuple{Tuple{ke, Tuple{cm, nc}}, Tuple{+ca, Tuple{gk, nr}}}}}}}:
      calls.any(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, en, as, oks, fi, la, wf, bl, wi, sh, ask, t0, d, j, lt, ho, o2, vs, k, i, ke, cm, nc, ca, gk, nr)

def split(+ru: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +en: {n == Steps(x) : Nat}, +as: Tr.Acts(), +oks: List<&2, Bool>, +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +bl: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +wi: Bl.Where.is(l, N.Prog.layout(g), cs, s, p), +sh: {Sy.Shut(ps, ru) == True{} : Bool}, +gd: {Ss.Call.is_good(c) == True{} : Bool}, +th: S.There(N.Prog.blocks(g), c), +al: Bl.Lane.all(p, Now(s, cs, e, oks), Ss.Call.trees(c), ws), +nm: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, ask: @+t: Tu.Ask -> Tu.Asks(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, t) -> Tu.Answers(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, t), +t0: Bl.Lane.tight(x, p, Now(s, cs, e, oks), zs),
  h: Rs.Goal(ru, x, p, cs, Now(s, cs, e, oks), zs, c, ws, o, n, Run.of(x, p, Now(s, cs, e, oks), n, o, ws))) -> Rl.Road(ru, ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Inl{w}:
      Inl{(0n, (Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, ({==}, (Inl{{==}}, w))))}
    case Inr{Inl{Tuple{Tuple{Tuple{+st, +r}, +ie}, e9}}}:
      last.any(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, en, as, oks, fi, la, wf, bl, wi, sh, gd, th, al, nm, ask, Run.of(x, p, Now(s, cs, e, oks), n, o, ws), {==}, ie, why.of(l, x, c, Run.of(x, p, Now(s, cs, e, oks), n, o, ws), Inl{(st, r)}), e9)
    case Inr{Inr{Inl{Tuple{Tuple{Tuple{+r, +li}, +ie}, e9}}}}:
      last.any(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, en, as, oks, fi, la, wf, bl, wi, sh, gd, th, al, nm, ask, Run.of(x, p, Now(s, cs, e, oks), n, o, ws), {==}, ie, why.of(l, x, c, Run.of(x, p, Now(s, cs, e, oks), n, o, ws), Inr{(r, li)}), e9)
    case Inr{Inr{Inr{Inl{Tuple{+i, Tuple{+u, Tuple{+d, Tuple{+j, Tuple{pa, Tuple{st, Tuple{Tuple{ei, ke}, Tuple{fu, nx}}}}}}}}}}}}:
      next.any(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, en, as, oks, fi, la, wf, bl, wi, sh, ask, t0, d, j, fu, (%Equal.sym(S.Blocks(), N.Prog.blocks(g), Ss.Fix.bs(x), bl) : Mt.Hop(_, c, d); Inl{(i, (u, ((pa, (st, ei)), ke)))}), nx)
    case Inr{Inr{Inr{Inr{Tuple{+d, Tuple{+j, Tuple{st, Tuple{ov, Tuple{_, Tuple{fu, nx}}}}}}}}}}:
      next.any(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, en, as, oks, fi, la, wf, bl, wi, sh, ask, t0, d, j, fu, (%Equal.sym(S.Blocks(), N.Prog.blocks(g), Ss.Fix.bs(x), bl) : Mt.Hop(_, c, d); Inr{(st, ov)}), nx)

def turned(+ru: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +as: Tr.Acts(), +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +bl: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +wi: Bl.Where.is(l, N.Prog.layout(g), cs, s, p), +sh: {Sy.Shut(ps, ru) == True{} : Bool}, +gd: {Ss.Call.is_good(c) == True{} : Bool}, +th: S.There(N.Prog.blocks(g), c), +ti: Bl.Lane.tight(x, p, Bl.Space.here(s, S.Cells.mem(cs), e), zs), +al: Bl.Lane.all(p, Bl.Space.here(s, S.Cells.mem(cs), e), Ss.Call.trees(c), ws),
  +nm: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, h: Tu.Turned(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, Steps(x), as), goal: @+oks: List<&2, Bool> -> Rs.Goal(ru, x, p, cs, Now(s, cs, e, oks), zs, c, ws, o, Steps(x), Run.of(x, p, Now(s, cs, e, oks), Steps(x), o, ws))) -> Rl.Road(ru, ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Tuple{+oks, ask}:
      split(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, Steps(x), {==}, as, oks, fi, la, wf, bl, wi, sh, gd, th, all.with(p, s, S.Cells.mem(cs), e, oks, Ss.Call.trees(c), ws, al), nm, ask, tight.with(x, p, s, S.Cells.mem(cs), e, oks, zs, la, ti), goal(oks))

# The run with the shown cells
# ----------------------------

def state.same(p: Bl.Where, cs: S.Cells, h: Ss.Here) -> {Bl.Lane.state(Tu.Shown(p, cs), h) == Bl.Lane.state(p, h) : Nt.State}:
  match p cs h:
    case Bl.Where{_, _, _, _, _, _} S.Cells{_, _, _, _} Ss.Here{_, _, _, _, _}:
      {==}

def run.same(+x: Ss.Fix, +p: Bl.Where, +cs: S.Cells, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words()) -> {Run.of(x, Tu.Shown(p, cs), h, n, o, ws) == Run.of(x, p, h, n, o, ws) : Nt.Res}:
  Equal.cong(Nt.State, Nt.Res, t => Ss.Go.run(n, o, ws, t, Bl.Lane.fs(x)), Bl.Lane.state(Tu.Shown(p, cs), h), Bl.Lane.state(p, h), state.same(p, cs, h))

def fine.shown(p: Bl.Where, cs: S.Cells, +zs: Gc.Tree, h: Bl.Where.fine(p, zs)) -> Bl.Where.fine(Tu.Shown(p, cs), zs):
  match p cs h:
    case Bl.Where{_, _, _, _, _, _} S.Cells{_, _, _, _} h:
      h

# k: the run with the shown cells, for the rule o9. So it is that of the lane, for the rule q
def goal.of(+o9: Ck.Rule, +q: Ck.Rule, +mo: Cm.More(o9, q), +x: Ss.Fix, +p: Bl.Where, +cs: S.Cells, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, k: Kn.Goal(o9, x, Tu.Shown(p, cs), h, zs, c, ws, o, n, Run.of(x, Tu.Shown(p, cs), h, n, o, ws))) -> Rs.Goal(q, x, p, cs, h, zs, c, ws, o, n, Run.of(x, p, h, n, o, ws)):
  Rs.goal(o9, q, mo, x, p, cs, h, zs, c, ws, o, n, Run.of(x, p, h, n, o, ws), (%run.same(x, p, cs, h, n, o, ws) : Kn.Goal(o9, x, Tu.Shown(p, cs), h, zs, c, ws, o, n, _); k))

def layout.two(g: N.Prog, x: Ss.Fix, +v: Mm.Buffers, h: Tu.Prog.has(g, x, v), fi: Nm.Fix.fine(x)) -> Gc.Le(2n, Rt.Layout.start(N.Prog.layout(g))):
  match g x h fi:
    case N.Prog{_, _, +y, _, _, _} Ss.Fix{+y1, _, _, _, _} Tuple{Tuple{+e, _}, _} Tuple{+f, _}:
      %e : Gc.Le(2n, Rt.Layout.start(_))
      Wr.start.two(y1, f, Rt.Layout.start(y1), K.le.refl(Rt.Layout.start(y1)))

# the same way with a rule that allows more
def down(+o: Ck.Rule, +q: Ck.Rule, +mo: Cm.More(o, q), +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), h: Rl.Road(o, ps, g, x, l, c, z, v, cs, as)) -> Rl.Road(q, ps, g, x, l, c, z, v, cs, as):
  match h:
    case Inl{h}:
      Inl{h}
    case Inr{Inl{Tuple{+bs, Tuple{+d, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{a, Tuple{t, Tuple{cl, Tuple{w, sy}}}}}}}}}}}:
      Inr{Inl{(bs, (d, (z2, (u, (hs, (a, (t, (cl, (w, Up.says(o, q, mo, bs, List.length(&2, Tr.Act, as), False{}, ps, N.Prog.two(g), z, v, sy))))))))))}}
    case Inr{Inr{Tuple{+bs, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{+r, Tuple{a, Tuple{t, Tuple{st, Tuple{w, sy}}}}}}}}}}}:
      Inr{Inr{(bs, (z2, (u, (hs, (r, (a, (t, (st, (w, Up.says(o, q, mo, bs, List.length(&2, Tr.Act, as), False{}, ps, N.Prog.two(g), z, v, sy))))))))))}}

# the rule of a lane has marks
def marked(+n9: Nat, x: Ss.Fix, p: Bl.Where) -> Tu.Marked(Kr.Rule(n9, x, p)):
  match x p:
    case Ss.Fix{_, _, _, _, _} Bl.Where{_, _, _, _, _, _}:
      {==}

def given.at(turns: Tu.Turns.law(), next: Kn.Kept.next.law(), +n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +sh: {Sy.Shut(ps, Kr.Rule(n9, x, p)) == True{} : Bool}, +go: Ss.T(Rd.Call.goes(c)), +gd: {Ss.Call.is_good(c) == True{} : Bool}, +gi: Tu.Given(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh)) -> Rl.Road(Kr.Rule(n9, x, p), ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  (((w, (+bl, (_, (+wi, (+ti, (+al, ((+nm, +su), (+ph, (_, (_, (+kt, +ka))))))))))), (((_, +th), _), _)), _) = gi
  +m = S.Cells.mem(cs)
  +sum = Sd.Sum(p)
  +n2 = Nat.add(n9, sum)
  +ru = Kr.Rule(n2, x, p)
  +le = {K.le.right(n9, sum) : Gc.Le(sum, n2)}
  +ls = {Sd.less.near(n9, n2, K.le.add(n9, sum), x, p, s, m, e, zs, le, ti) : Cm.More(ru, Kr.Rule(n9, x, p))}
  +mo = {Sd.more.near(l, N.Prog.layout(g), n2, n2, K.le.refl(n2), x, p, cs, s, m, e, zs, le, wi, ti) : Cm.More(Kr.Rule(n2, x, Tu.Shown(p, cs)), ru)}
  +s2 = {Up.shut(ru, Kr.Rule(n9, x, p), ls, ps, sh) : {Sy.Shut(ps, ru) == True{} : Bool}}
  +ot = {Sd.others.near(l, N.Prog.layout(g), layout.two(g, x, v, ph, fi), n2, x, p, cs, s, m, e, zs, le, wi, ti) : {Sy.Shut(N.Lane.others(l, N.Prog.layout(g), cs), ru) == True{} : Bool}}
  down(ru, Kr.Rule(n9, x, p), ls, ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), m, s, zs}, z, v, cs, as,
    turned(ru, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, fi, la, wf, bl, wi, s2, gd, th, ti, al, nm,
      turns(ru)(ps)(g)(x)(l)(c)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(Steps(x))(as)(zh)(vh)(hh)(((fi, la), ((marked(n2, x, p), s2), ((wf, go), (gd, ot)))))(gi),
      +oks => goal.of(Kr.Rule(n2, x, Tu.Shown(p, cs)), ru, mo, x, p, cs, Now(s, cs, e, oks), zs, c, ws, o, Steps(x), next(n2)(x)(Tu.Shown(p, cs))(Now(s, cs, e, oks))(zs)(c)(ws)(o)(Steps(x))(Steps(x))(fi)(la)(fine.shown(p, cs, zs, wf))(go)(gd)(tight.with(x, Tu.Shown(p, cs), s, m, e, oks, zs, la, kt))(all.with(Tu.Shown(p, cs), s, m, e, oks, Ss.Call.trees(c), ws, ka))(nm)(su)({==})(K.le.refl(Steps(x))))))

def by.call(turns: Tu.Turns.law(), next: Kn.Kept.next.law(), done: Done.law(), +n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +sh: {Sy.Shut(ps, Kr.Rule(n9, x, p)) == True{} : Bool}, +gd: {Ss.Call.is_good(c) == True{} : Bool}, +gi: Tu.Given(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh)) -> Rl.Road(Kr.Rule(n9, x, p), ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match c gd gi:
    case Ss.Call.done{+b} +gd +gi:
      Inr{Inr{done(n9)(ps)(g)(x)(l)(b)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(as)(zh)(vh)(hh)(fi)(la)(wf)(gd)(sh)(gi)}}
    case Ss.Call.block{+f, +w0, +b, +fs} +gd +gi:
      given.at(turns, next, n9, ps, g, x, l, Ss.Call.block{f, w0, b, fs}, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, fi, la, wf, sh, {==}, gd, gi)
    case Ss.Call.eval{+b, +fs} +gd +gi:
      given.at(turns, next, n9, ps, g, x, l, Ss.Call.eval{b, fs}, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, fi, la, wf, sh, {==}, gd, gi)
    case Ss.Call.apply{+t, +a, +b, +fs} +gd +gi:
      given.at(turns, next, n9, ps, g, x, l, Ss.Call.apply{t, a, b, fs}, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, fi, la, wf, sh, {==}, gd, gi)
    case Ss.Call.call{+t, +q, +a, +b, +fs} +gd +gi:
      given.at(turns, next, n9, ps, g, x, l, Ss.Call.call{t, q, a, b, fs}, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, fi, la, wf, sh, {==}, gd, gi)

# LEMMA
def road(turns: Tu.Turns.law(), next: Kn.Kept.next.law(), done: Done.law()) -> Rl.Road.law():
  +n9 => +ps => +g => +x => +l => +c => +z => +v => +cs => +s => +p => +e => +zs => +ws => +o => +as => +zh => +vh => +hh => +fi => +la => +wf => +gd => +sh => +gi =>
    by.call(turns, next, done, n9, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, fi, la, wf, sh, gd, gi)
