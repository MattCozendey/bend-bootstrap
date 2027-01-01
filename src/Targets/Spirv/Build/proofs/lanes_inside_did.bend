# What the lane did in its turn
# =============================
#
# ./lanes_inside_blank.bend gives the turn of the lane (Done of ./lanes_inside_ended.bend). Here it has the words of ./lanes_inside_ahead.bend: LEMMA did, Did, and LEMMA rises, Rises. What a lent first lane leaves is asked of the walk (Lent).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_exp.bend as Xt
import ../../Machine/proofs/may_memory.bend as Mo
import ../../Machine/proofs/may_loose.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_own_view.bend as O
import ./lanes_own_notes.bend as On
import ./lanes_own_rule.bend as Os
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_walk_turn.bend as Wt
import ./lanes_behind_sees.bend as Be
import ./lanes_inside_owned.bend as Ow
import ./lanes_inside_touch.bend as To
import ./lanes_inside_part.bend as Pt
import ./lanes_inside_store.bend as Sr
import ./lanes_inside_more.bend as Mr
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_quit.bend as Qu
import ./lanes_inside_headed.bend as Hx
import ./lanes_inside_ended.bend as En
import ./lanes_inside_ahead.bend as Ah
import ./lanes_lane.bend as L
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_holds.bend as H
import ./lanes_inside_slice.bend as Is
import ./lanes_inside_links.bend as Il2
import ./lanes_done_asks.bend as Da
import ./lanes_rest.bend as Re
import ../../Link/proofs/state.bend as Lst
import ./lanes_inside_stays.bend as Sy
import ./lanes_inside_counts.bend as Ct
import ./lanes_inside_lent.bend as Ln2

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# What holds of a part of the touches
# -----------------------------------

def highs(xs: T.Touches(), +ts: T.Touches(), s: Xt.Subs(xs, ts), +h: Mr.High.all(ts)) -> Mr.High.all(xs):
  match xs s:
    case Nil{} _:
      Unit{}
    case Con{+x, rest} Tuple{a, r}:
      (Sr.high.at(ts, x, h, a), highs(rest, ts, r, h))

def lows(xs: T.Touches(), +ts: T.Touches(), +two: U32, s: Xt.Subs(xs, ts), +h: Yes(Ls.Touches.may(two, ts))) -> Yes(Ls.Touches.may(two, xs)):
  match xs s:
    case Nil{} _:
      {==}
    case Con{+x, +rest} Tuple{a, r}:
      K.and.i(Ls.Touch.may(two, x), Ls.Touches.may(two, rest), Da.may.at(ts, two, x, a, h), lows(rest, ts, two, r, h))

# the turn leaves no status
def calm.high(+u: Mm.Buffers, +ts: T.Touches(), +z: S.Control.is(u, 0, 0), h: Mr.High(u, ts)) -> Mr.High.all(ts):
  match h:
    case Inl{Tuple{+n, Tuple{+e, +ne}}}:
      K.ft(Mr.High.all(ts), (%Equal.sym(U32, 0, n, K.some.inj(U32, 0, n, Equal.trans(Mu(), Some{0}, Me.Read(u, 0, 0), Some{n}, Equal.sym(Mu(), Me.Read(u, 0, 0), Some{0}, z), e))) : {U32.is_eq(_, 0) == False{} : Bool}; ne))
    case Inr{a}:
      a

# The turn of the lane
# --------------------

# of a lent first lane. a: where the program is parked
def Lent(l: Nat, own: Maybe<&2, S.Own>, +s: S.Space, +p: Bl.Where, +more: Vs(), +w: Mm.Buffers, +u1: Mm.Buffers) -> Data:
  match l own:
    case 0n Some{_}:
      Gc.And(Gc.And(Ct.Near(s, p), Is.Kept.zero(w, u1, U32.add(Lst.At(Nat.sub(S.Space.watch(s, 0n), 1n)), 1))), Hp.Ex(U32, a => Ln2.Away(more, a)))
    case _ _:
      Unit

def lent(l: Nat, own: Maybe<&2, S.Own>, +s: S.Space, +p: Bl.Where, +more: Vs(), +w: Mm.Buffers, +u1: Mm.Buffers, +v: Mm.Buffers, +v2: Mm.Buffers, h: Lent(l, own, s, p, more, w, u1),
  count: Ct.Near(s, p) -> Is.Kept.zero(w, u1, U32.add(Lst.At(Nat.sub(S.Space.watch(s, 0n), 1n)), 1)) -> Is.Counts(s, v, v2), arrays: @+a: U32 -> Ln2.Away(more, a) -> Sc.Buffer.same(v2, v, 2)) -> Ah.Aside(l, own, s, v, v2):
  match l own h:
    case 0n Some{_} Tuple{Tuple{ne, z}, Tuple{+a, aw}}:
      (count(ne)(z), arrays(a)(aw))
    case 0n None{} _:
      Unit{}
    case 1n+_ _ _:
      Unit{}

# what is asked besides the facts of the turn: the lane and the walk have no status, and the turn stores where a turn may (./lanes_stays.bend)
def Asks(+l: Nat, +own: Maybe<&2, S.Own>, +two: Nat, +s: S.Space, +p: Bl.Where, +more: Vs(), +vs: Vs(), +w: Mm.Buffers, +u1: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Control.is(v, 0, 0), S.Control.is(u1, 0, 0)), Gc.And(Yes(Ls.Touches.may(Gr.U(two), Be.Touched(vs, w))), Lent(l, own, s, p, more, w, u1)))

def Parts(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +ts: T.Touches(), +u1: Mm.Buffers, +t3: Mm.Buffers, +v3: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Sr.Stand(n9, g, x, l, cs, m, ks, s, p), Sr.Fine(n9, g, x, l, p, ts)), Gc.And(Wt.Same(t, v, ts, t3, v3), Gc.And(Sy.Two(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), last, w, t, v, u1, t3, v3), O.Frees(On.Notes(ys, n, s), ts))))

def parts.of(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +u1: Mm.Buffers, +v3: Mm.Buffers, +t3: Mm.Buffers, +ts: T.Touches(), +st: Sr.Stand(n9, g, x, l, cs, m, ks, s, p), +sm: Wt.Same(t, v, ts, t3, v3), +tw: Sy.Two(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), last, w, t, v, u1, t3, v3), +ca: Yes(To.All.calm(Ow.Helps(l), ts)), +lo: Yes(Ls.Touches.may(Gr.U(N.Prog.two(g)), ts)), +hi: Mr.High.all(ts), go: Pt.Good(Kr.Rule(n9, x, p), On.Notes(ys, n, s), l, N.Prog.two(g), last, ts)) -> Parts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, ts, u1, t3, v3):
  ((+a, _), (+fr, +fi)) = go
  ((st, ((a, lo), (ca, (fi, hi)))), (sm, (tw, fr)))

def parts(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +u1: Mm.Buffers, +us: Vs(), +v3: Mm.Buffers, +t3: Mm.Buffers, +ts: T.Touches(), +more: Vs(), f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), h: Mr.More(l, N.Prog.two(g), Kr.Rule(n9, x, p), On.Notes(ys, n, s), vs, w, ws, u1), dn: En.Done(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1, us, v3, t3, ts), +z1: S.Control.is(u1, 0, 0), +lo: Yes(Ls.Touches.may(Gr.U(N.Prog.two(g)), Be.Touched(vs, w)))) -> Parts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, ts, u1, t3, v3):
  ((_, +st), ((+go, +se), _)) = f
  (_, (_, (_, +hi))) = h
  (_, (+se2, (+sm, (+su, +ca)))) = dn
  parts.of(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, u1, v3, t3, ts, st, sm, (se, se2), ca, lows(ts, Be.Touched(vs, w), Gr.U(N.Prog.two(g)), su, lo), highs(ts, Be.Touched(vs, w), su, calm.high(u1, Be.Touched(vs, w), z1, hi)), Pt.good(ts, Be.Touched(vs, w), Kr.Rule(n9, x, p), On.Notes(ys, n, s), l, N.Prog.two(g), last, su, go))

def room.of(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, h: Sr.Stand(n9, g, x, l, cs, m, ks, s, p)) -> Re.Room(N.Prog.two(g)):
  (_, (_, (_, ro))) = h
  ro

def may.of(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +p: Bl.Where, +ts: T.Touches(), h: Sr.Fine(n9, g, x, l, p, ts)) -> Yes(Mo.Touches.may(Kr.Rule(n9, x, p), ts)):
  ((a, _), _) = h
  a

def low.of(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +p: Bl.Where, +ts: T.Touches(), h: Sr.Fine(n9, g, x, l, p, ts)) -> Yes(Ls.Touches.may(Gr.U(N.Prog.two(g)), ts)):
  ((_, a), _) = h
  a

def high.of(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +p: Bl.Where, +ts: T.Touches(), h: Sr.Fine(n9, g, x, l, p, ts)) -> Mr.High.all(ts):
  (_, (_, (_, a))) = h
  a

def did.of(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +own: Maybe<&2, S.Own>, +n1: U32, +more: Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +u1: Mm.Buffers, +us: Vs(), +v3: Mm.Buffers, +t3: Mm.Buffers, +ts: T.Touches(), +tu: Ah.Turned(vm, more, v, us, v3), +la: Qu.Lane(vm, more, v, bs, start, size, wd, me), +mu: Mu.Mute(L.Deed.of(n1, Me.St{Gt.Lane.vars(vm, more), bs})), +sy: Mr.Stays(l, N.Prog.two(g), w, u1), +z0: S.Control.is(v, 0, 0), +le: Lent(l, own, s, p, more, w, u1), +d: Parts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, ts, u1, t3, v3)) -> Ah.Did(g, l, own, cs, s, vm, more, v, us, v3):
  ((+st, +fi), (+sm, (+tw, +fr))) = d
  +ro = {room.of(n9, g, x, l, cs, m, ks, s, p, st) : Re.Room(N.Prog.two(g))}
  +may = {may.of(n9, g, x, l, p, ts, fi) : Yes(Mo.Touches.may(Kr.Rule(n9, x, p), ts))}
  +lo = {low.of(n9, g, x, l, p, ts, fi) : Yes(Ls.Touches.may(Gr.U(N.Prog.two(g)), ts))}
  +hi = {high.of(n9, g, x, l, p, ts, fi) : Mr.High.all(ts)}
  +li = {Sy.links(N.Prog.two(g), t, v, ts, t3, v3, ro, lo, sm) : Il2.Links(N.Prog.two(g), v, v3)}
  ((tu, Equal.trans(Mu(), Me.Read(v3, 0, 0), Me.Read(v, 0, 0), Some{0}, Sy.lows(t, v, ts, t3, v3, 0, {==}, hi, sm), z0)), ((Sr.writes(n9, g, x, l, cs, m, ks, s, p, ts, t, v, t3, v3, st, fi, sm), li), (Sy.calm(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), last, w, t, v, u1, t3, v3, tw, li, sy),
    lent(l, own, s, p, more, w, u1, v, v3, le, ne => z => Ct.counts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, u1, t3, v3, ts, st, ne, may, sm, (tw, fr), z), +a => aw => Ln2.arrays(n1, vm, more, v, bs, start, size, wd, me, a, us, v3, la, aw, mu, tu)))))

def turn.of(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +vs: Vs(), +vm: Vs(), +more: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +u1: Mm.Buffers, +us: Vs(), +v3: Mm.Buffers, +t3: Mm.Buffers, +ts: T.Touches(), h: En.Done(l, y, ks, ys, n, s, two, vs, vm, more, w, t, v, ws, u1, us, v3, t3, ts)) -> Ah.Turned(vm, more, v, us, v3):
  ((a, _), _) = h
  a

def stays.of(+l: Nat, +two: Nat, +q: Ck.Rule, +ns: O.Ps(), +vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, h: Mr.More(l, two, q, ns, vs, w, ws, u)) -> Mr.Stays(l, two, w, u):
  (_, (_, (a, _))) = h
  a

# LEMMA. The turn is one of the lane, and stores only what is the lane's
def did(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +own: Maybe<&2, S.Own>, +n1: U32, +more: Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +ws: Vs(), +u1: Mm.Buffers, +us: Vs(), +v3: Mm.Buffers, +t3: Mm.Buffers, +ts: T.Touches(), +f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), +la: Qu.Lane(vm, more, v, bs, start, size, wd, me),
  +mu: Mu.Mute(L.Deed.of(n1, Me.St{Gt.Lane.vars(vm, more), bs})), +h: Mr.More(l, N.Prog.two(g), Kr.Rule(n9, x, p), On.Notes(ys, n, s), vs, w, ws, u1), +as: Asks(l, own, N.Prog.two(g), s, p, more, vs, w, u1, v), +dn: En.Done(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1, us, v3, t3, ts)) -> Ah.Did(g, l, own, cs, s, vm, more, v, us, v3):
  ((+z0, +z1), (+lo, +le)) = as
  did.of(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, own, n1, more, bs, start, size, wd, me, u1, us, v3, t3, ts, turn.of(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1, us, v3, t3, ts, dn), la, mu, stays.of(l, N.Prog.two(g), Kr.Rule(n9, x, p), On.Notes(ys, n, s), vs, w, ws, u1, h), z0, le, parts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, ws, u1, us, v3, t3, ts, more, f, h, dn, z1, lo))

# LEMMA. The memory of the first lane does not end before where it ended
def rises(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +more: Vs(), +ws: Vs(), +u1: Mm.Buffers, +us: Vs(), +v3: Mm.Buffers, +t3: Mm.Buffers, +ts: T.Touches(), +f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), +dn: En.Done(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1, us, v3, t3, ts), e: Sy.Ends(l, w, u1)) -> Ah.Rises(l, v, v3):
  (_, ((_, +se), _)) = f
  (_, (+se2, _)) = dn
  Sy.rises(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), last, w, t, v, u1, t3, v3, (se, se2), e)
