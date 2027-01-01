# The turn of the first lane, from the turn of the walk
# =====================================================
#
# The walk makes a turn from vs and w. Then the lane, whose pass does not fail, makes the same turn on its slice v (./lanes_inside_blank.bend). Here for the first lane: it is a turn of the machine, and it touches the same words (../../Machine/proofs/stores_both_touch.bend), so it may touch them when the walk may. LEMMA goes, Goes of ./lanes_near_mute.bend.

import Base
import ../../Machine/proofs/turn_must.bend as Tu
import ./lanes_near_mute.bend as Mt
import ./lanes_inside_blank.bend as Ib
import ./lanes_inside_ended.bend as En
import ./lanes_done_touches.bend as Dt
import ../../Machine/proofs/stores_both_touch.bend as Bt
import ./lanes_walk_turn.bend as Wt
import ../../Shader/impl.bend as Sh
import ./lanes_inside_turned.bend as Td
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_law.bend as Tl
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_own_notes.bend as On
import ./lanes_own_rule.bend as Os
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_behind_sees.bend as Be
import ./lanes_inside_owned.bend as Ow
import ./lanes_inside_touch.bend as To
import ./lanes_inside_part.bend as Pt
import ./lanes_inside_more.bend as Mr
import ./lanes_inside_quit.bend as Qu
import ./lanes_inside_headed.bend as Hx
import ./lanes_inside_ahead.bend as Ah
import ./lanes_holds.bend as H
import ../../Machine/proofs/touched_there.bend as Th
import ../../Machine/proofs/together_marks.bend as Tm
import ./lanes_track.bend as Tr
import ./lanes_lane.bend as L
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/together_alike.bend as Ta
import ../../Machine/proofs/like_code.bend as Lc
import ../../Machine/proofs/stores_both.bend as Bo
import ../../Machine/proofs/writes.bend as W
import ./lanes_own_view.bend as O
import ./lanes_walk_more.bend as Wm

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Ms() -> Data:
  Maybe<&2, Mm.Buffers>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# What the code touches on the view
# ---------------------------------

def Alike(+c: Sh.Code, +vs: Vs(), +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  {Wt.Touches(c, vs, v) == Wt.Touches(c, vs, w) : T.Touches()}

# as `noted` of ./lanes_walk_turn.bend
def noted(+c: Sh.Code, +l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +vs: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +w2: Mm.Buffers, +ps: O.Ps(), +e: {O.Puts(ps, w) == Some{t} : Ms()}, +run: {Me.Code.run(c, 0, 0, 0, vs, w) == Some{Me.St{ws, w2}} : Mst()}, +z0: {W.Size(v, 0) == W.Size(w, 0) : Mu()},
  +u: N.Unread(last, w, v), +a: Wt.View(l, y, ks, s, t, v, two), +o: Wt.All.own(Wt.Touches(c, vs, w), l, y, ks, s, two, last, w), +f: O.Frees(ps, Wt.Touches(c, vs, w)),
  h: Lc.Res(~O.Ps(), ~Wt.NRel, ps, Wt.Touches(c, vs, w), Me.Code.run(c, 0, 0, 0, vs, t), Me.St{ws, w2})) -> Alike(c, vs, v, w):
  (+t2, (+rt, _)) = h
  +ts = {Wt.Touches(c, vs, w) : T.Touches()}
  +et = {Ta.code(c, 0, 0, 0, vs, ts, w, t, Me.St{ws, w2}, run, Tl.subs.all(ts), Wt.agree(ts, ps, ts, w, t, f, e, Tl.subs.all(ts))) : {Wt.Touches(c, vs, t) == Wt.Touches(c, vs, w) : T.Touches()}}
  +m0 = {Wt.meets(ts, ps, ts, l, y, ks, s, two, last, w, t, v, o, Tl.subs.all(ts), f, e, Equal.trans(Mu(), W.Size(v, 0), W.Size(w, 0), W.Size(t, 0), z0, Equal.sym(Mu(), W.Size(t, 0), W.Size(w, 0), Wt.puts.size(ps, 0, w, t, e))), Wt.puts.size(ps, 1, w, t, e), u, a) : Bo.All(Wt.Touches(c, vs, w), t, v)}
  +m = {(%Equal.sym(T.Touches(), Wt.Touches(c, vs, t), Wt.Touches(c, vs, w), et) : Bo.All(_, t, v); m0) : Bo.All(Wt.Touches(c, vs, t), t, v)}
  Equal.trans(T.Touches(), Wt.Touches(c, vs, v), Wt.Touches(c, vs, t), Wt.Touches(c, vs, w), Bt.same(c, vs, t, v, Me.St{ws, t2}, rt, m), et)

def alike.of(+c: Sh.Code, +l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +vs: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +w2: Mm.Buffers, +run: {Me.Code.run(c, 0, 0, 0, vs, w) == Some{Me.St{ws, w2}} : Mst()}, +z0: {W.Size(v, 0) == W.Size(w, 0) : Mu()}, +u: N.Unread(last, w, v), +a: Wt.View(l, y, ks, s, t, v, two), +o: Wt.All.own(Wt.Touches(c, vs, w), l, y, ks, s, two, last, w), +f0: O.Frees(On.Notes(ys, n, s), Wt.Touches(c, vs, w)), h: Hp.Ex(O.Ps(), ps => Gc.And(Wt.Kept(ys, n, s, ps), {O.Puts(ps, w) == Some{t} : Ms()}))) -> Alike(c, vs, v, w):
  (+ps, (+kp, +e)) = h
  +ts = {Wt.Touches(c, vs, w) : T.Touches()}
  +f = {Wt.frees.of(ys, n, s, ps, ts, kp, f0) : O.Frees(ps, ts)}
  noted(c, l, y, ks, ys, n, s, two, last, vs, t, v, ws, w, w2, ps, e, run, z0, u, a, o, f, Lc.code(~O.Ps(), ~Wt.NRel, ~Wt.nreads, ~Wt.nwrites, ps, c, 0, 0, 0, vs, ts, w, t, Me.St{ws, w2}, run, Tl.subs.all(ts), (f, e)))

# LEMMA
def alike(+c: Sh.Code, +l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +vs: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +w2: Mm.Buffers, +run: {Me.Code.run(c, 0, 0, 0, vs, w) == Some{Me.St{ws, w2}} : Mst()}, +z0: {W.Size(v, 0) == W.Size(w, 0) : Mu()}, h: Wt.Sees(l, y, ks, ys, n, s, two, last, w, t, v), o: Wt.Touches.own(Wt.Touches(c, vs, w), l, y, ks, ys, n, s, two, last, w)) -> Alike(c, vs, v, w):
  match h o:
    case Tuple{Tuple{+u, _}, Tuple{+kp, +a}} Tuple{+o, +f}:
      alike.of(c, l, y, ks, ys, n, s, two, last, vs, t, v, ws, w, w2, run, z0, u, a, o, f, Wt.kept.to(ys, n, s, w, t, kp))

# From the variables of the lane
# ------------------------------

def turn.at(+two: Nat, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +v: Mm.Buffers, +w: Mm.Buffers, +r: Me.St, +e: {Me.Code.run(Ma.Turn(), 0, 0, 0, vs, v) == Some{r} : Mst()}, f: Tr.From(two, vs, zh), g: Tr.From(two, vm, zh), +al: Alike(Ma.Turn(), vs, v, w)) -> {Wt.Touches(Ma.Turn(), vm, v) == Be.Touched(vs, w) : T.Touches()}:
  match f g:
    case Tuple{+f1, Tuple{+c1, +t1}} Tuple{+f2, Tuple{+c2, +t2}}:
      Equal.trans(T.Touches(), Wt.Touches(Ma.Turn(), vm, v), Wt.Touches(Ma.Turn(), vs, v), Be.Touched(vs, w), Equal.sym(T.Touches(), Wt.Touches(Ma.Turn(), vs, v), Wt.Touches(Ma.Turn(), vm, v), Dt.turn(vs, vm, v, r, Wm.agree(vs, vm, zh, Gr.U(two), f1, f2, c1, c2, t1, t2), f1, f2, e)), al)

def turn(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +vs: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +w2: Mm.Buffers, +zh: S.Cpu, +vm: Vs(), +f: Tr.From(two, vs, zh), +g: Tr.From(two, vm, zh), +al: Alike(Ma.Turn(), vs, v, w), h: Wt.After(Ma.Turn(), l, y, ks, ys, n, s, two, vs, t, v, ws, w, w2)) -> {Wt.Touches(Ma.Turn(), vm, v) == Be.Touched(vs, w) : T.Touches()}:
  match h:
    case Tuple{+v2, Tuple{_, Tuple{+e, _}}}:
      turn.at(two, zh, vs, vm, v, w, Me.St{ws, v2}, e, f, g, al)

def calm(+vs: Vs(), +w: Mm.Buffers) -> Yes(To.All.calm(Ow.Helps(0n), Be.Touched(vs, w))):
  To.code(False{}, Ma.Turn(), 0, 0, 0, vs, w, {==})

def touched(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +u1: Mm.Buffers, +run: Gt.Runs(Ma.Turn(), 0, 0, vs, w, ws, u1), f: Hx.Facts(n9, g, x, 0n, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v)) -> {Wt.Touches(Ma.Turn(), vm, v) == Be.Touched(vs, w) : T.Touches()}:
  match f:
    case Tuple{Tuple{+z0, +st}, Tuple{Tuple{+go, +se}, Tuple{+f1, +fm}}}:
      +ow = {Pt.owns(n9, g, x, 0n, cs, m, ks, s, p, ys, n, last, w, Be.Touched(vs, w), st, go, calm(vs, w), Th.code(Ma.Turn(), 0, 0, 0, vs, w, Tm.Sizes(w), Me.St{ws, u1}, run, {==})) : Wt.Touches.own(Be.Touched(vs, w), 0n, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), last, w)}
      turn(0n, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), last, vs, t, v, ws, w, u1, zh, vm, f1, fm, alike(Ma.Turn(), 0n, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), last, vs, t, v, ws, w, u1, run, z0, se, ow),
        Wt.code(Ma.Turn(), 0n, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), last, vs, t, v, ws, w, u1, run, z0, se, ow))

# The first lane
# --------------

# it reads the arrays, so its turn is one of the machine
def blank.no(+vm: Vs(), +more: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +full: Gt.Full(vm), +own: Gt.Own(more, G.Me(), 0), h: Ah.Blank(vm, more, v, ws, u)) -> Empty:
  match h:
    case Tuple{+us, Tuple{+y, Tuple{Tuple{+hd, _}, Tuple{Tuple{_, Tuple{+z, Tuple{+a, +n}}}, _}}}}:
      Td.no.zero(Empty, Ma.V(G.Me()), Gt.Lane.vars(us, more), y, z, a, n, Gt.own(us, more, G.Me(), 0, Gt.wide.full(Ks.Turn.head(), 0, 0, vm, v, us, y, {==}, full, hd), {==}, own))

def goes.at(+two: Nat, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +us: Vs(), +v3: Mm.Buffers, +full: Gt.Full(vm), +own: Gt.Own(more, G.Me(), 0), +lo: Tu.May(Gr.U(two), T.Code.touches(Ma.Turn(), 0, 0, 0, vm, v)), h: Ah.Turned(vm, more, v, us, v3)) -> Mt.Goes(two, vm, more, v):
  match h:
    case Inl{Tuple{+r, +k}}:
      (us, (v3, ((r, k), lo)))
    case Inr{b}:
      Empty.absurd(Mt.Goes(two, vm, more, v), blank.no(vm, more, v, us, v3, full, own, b))

def goes.of(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +more: Vs(), +ws: Vs(), +u1: Mm.Buffers, +full: Gt.Full(vm), +own: Gt.Own(more, G.Me(), 0), +lo: Tu.May(Gr.U(N.Prog.two(g)), T.Code.touches(Ma.Turn(), 0, 0, 0, vm, v)), h: En.Comes(0n, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1)) -> Mt.Goes(N.Prog.two(g), vm, more, v):
  match h:
    case Tuple{+us, Tuple{+v3, Tuple{_, Tuple{_, Tuple{Tuple{+tu, _}, _}}}}}:
      goes.at(N.Prog.two(g), vm, more, v, us, v3, full, own, lo, tu)

# LEMMA
def goes(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +n1: U32, +more: Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +ws: Vs(), +u1: Mm.Buffers, +run: Gt.Runs(Ma.Turn(), 0, 0, vs, w, ws, u1), +f: Hx.Facts(n9, g, x, 0n, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), +la: Qu.Lane(vm, more, v, bs, start, size, wd, 0), +go: Qu.Goes(L.Deed.of(n1, Me.St{Gt.Lane.vars(vm, more), bs})), +full: Gt.Full(vm), +own: Gt.Own(more, G.Me(), 0),
  +lo: Tu.May(Gr.U(N.Prog.two(g)), Be.Touched(vs, w)), +h: Mr.More(0n, N.Prog.two(g), Kr.Rule(n9, x, p), On.Notes(ys, n, s), vs, w, ws, u1)) -> Mt.Goes(N.Prog.two(g), vm, more, v):
  goes.of(n9, g, x, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, more, ws, u1, full, own, (%Equal.sym(T.Touches(), Wt.Touches(Ma.Turn(), vm, v), Be.Touched(vs, w), touched(n9, g, x, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, ws, u1, run, f)) : Tu.May(Gr.U(N.Prog.two(g)), _); lo),
    Ib.ended(n9, g, x, 0n, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, n1, more, bs, start, size, wd, 0, ws, u1, run, f, la, go, {==}, h))
