# The lane knows the walk with one turn more
# ==========================================
#
# The turn stays in the call (Rests of ./lanes_now.bend). Then the walk since the call is one turn longer (./lanes_since.bend), and the lane knows of it what it knew before: LEMMA onward, for Goes.on of ./lanes_inside_ahead.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/may_loose.bend as Ls
import ./lanes_state.bend as S
import ./lanes_keeps.bend as Kp
import ./lanes_keeps_on.bend as Kpo
import ./lanes_now.bend as N
import ./lanes_own_notes.bend as On
import ./lanes_own_rule.bend as Os
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_track.bend as Tr
import ./lanes_walk_more.bend as Wm
import ./lanes_behind_sees.bend as Be
import ./lanes_inside_more.bend as Mr
import ./lanes_inside_headed.bend as Hx
import ./lanes_inside_ended.bend as En
import ./lanes_inside_ahead.bend as Ah
import ./lanes_sees.bend as Lse
import ./lanes_inside_counts.bend as Ct
import ./lanes_since.bend as Snc
import ./lanes_inside_did.bend as Did
import ./lanes_inside_halves.bend as Hv
import ./lanes_inside_caps.bend as Cps

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Es() -> Data:
  List<&2, S.Entry>

def Mst() -> Data:
  Maybe<&2, Me.St>

# One turn more, from any variables of the same machine
# -----------------------------------------------------

def poor.to(l: Nat, +ws: Vs(), +us: Vs(), +u: Mm.Buffers, +q: {Ts.Only(ws, Tr.More()) == Ts.Only(us, Tr.More()) : Vs()}, h: N.Poor(l, ws, u)) -> N.Poor(l, us, u):
  match l h:
    case 0n _:
      Unit{}
    case 1n+_ h:
      Ts.value(N.Gives.out(), Tr.More(), ws, us, u, 0, {==}, q, h)

def some.of(+l: Nat, +ws: Vs(), +u: Mm.Buffers, +d: S.Cpu, +gs: N.Halfs(), +us: Vs(), +w: Mm.Buffers, +c: S.Vars.cpu(ws, d), +e: {N.Turn.half(ws, u) == gs : N.Halfs()}, po: N.Poor(l, ws, u), h: Ts.Same(Tr.More(), R.Run(Ma.Turn(), 0, 0, us, w), Me.St{ws, u})) ->
  Hp.Ex(Vs(), xs => Gc.And(Wm.Turns.to(us, w, xs, u), Gc.And(S.Vars.cpu(xs, d), Gc.And({N.Turn.half(xs, u) == gs : N.Halfs()}, N.Poor(l, xs, u))))):
  (+xs, h1) = h
  (r, h2) = h1
  (+q, _) = h2
  (xs, (r, (Tr.cpu.move(ws, xs, d, u, q, c), (Equal.trans(N.Halfs(), N.Turn.half(xs, u), N.Turn.half(ws, u), gs, Equal.sym(N.Halfs(), N.Turn.half(ws, u), N.Turn.half(xs, u), Tr.half.same(ws, xs, u, q)), e), poor.to(l, ws, xs, u, q, po)))))

def some(+l: Nat, +two: Nat, +vs: Vs(), +z: S.Cpu, +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +d: S.Cpu, +gs: N.Halfs(), +fv: Gt.Full(vs), +cv: S.Vars.cpu(vs, z), +tv: Wm.Two.is(vs, Gr.U(two)), +run: Gt.Runs(Ma.Turn(), 0, 0, vs, w, ws, u), +c: S.Vars.cpu(ws, d), +e: {N.Turn.half(ws, u) == gs : N.Halfs()}, +po: N.Poor(l, ws, u)) -> Snc.More.some(l, Gr.U(two), z, w, d, u, gs):
  +us => +fu => b => +tu => some.of(l, ws, u, d, gs, us, w, c, e, po, Tr.turn.all(vs, us, w, Me.St{ws, u}, Wm.agree(vs, us, z, Gr.U(two), fv, fu, cv, b, tv, tu), fv, fu, run))

def two.vars(c: S.Cpu, +two: U32) -> Wm.Two.is(S.Cpu.vars(c, two), two):
  match c:
    case S.Cpu{_, _, _, _, _}:
      {==}

def full.vars(c: S.Cpu, +two: U32) -> Gt.Full(S.Cpu.vars(c, two)):
  match c:
    case S.Cpu{_, _, _, _, _}:
      {==}

def may.back(+two: Nat, +vs: Vs(), z: S.Cpu, +w: Mm.Buffers, c: S.Vars.cpu(vs, z), h: N.Turn.may(two, vs, w)) -> Wm.May(two, z, w):
  match z c h:
    case S.Cpu{+pc, _, _, _, _} Tuple{+a, _} Inl{Tuple{+q, Tuple{+k, Tuple{+b, Tuple{+r, +m}}}}}:
      +e = {K.some.inj(U32, q, pc, Equal.trans(Mu(), Some{q}, Me.At(U32, vs, Ma.Pc(), 0), Some{pc}, Equal.sym(Mu(), Me.At(U32, vs, Ma.Pc(), 0), Some{q}, b), a)) : {q == pc : U32}}
      Inl{(k, ((%e : {Me.Read(w, 3, _) == Some{k} : Mu()}; r), m))}
    case S.Cpu{_, _, _, _, _} _ Inr{s}:
      Inr{s}

# the walk since the call is one turn longer
def since.of(+j: Nat, +last: Bool, +l: Nat, +g: N.Prog, +x0: S.Cpu, +u0: Mm.Buffers, +hs: N.Halfs(), +z: S.Cpu, +w: Mm.Buffers, +vs: Vs(), +ws: Vs(), +u: Mm.Buffers, +d: S.Cpu, +gs: N.Halfs(), +f: Tr.From(N.Prog.two(g), vs, z), t: N.Turned(N.Prog.two(g), vs, w, ws, u), +c: S.Vars.cpu(ws, d), +e: {N.Turn.half(ws, u) == gs : N.Halfs()}, +po: N.Poor(l, ws, u), +r: N.Rests(g, d, u), h: N.Since(j, l, g, x0, u0, z, w, last, hs)) -> N.Since(1n+j, l, g, x0, u0, d, u, False{}, List.append(&2, N.Half, hs, gs)):
  (+fv, (+cv, +tv)) = f
  ((+q, ma), +run) = t
  +tw = {Gr.U(N.Prog.two(g)) : U32}
  Snc.more.within(j, False{}, last, l, g, tw, S.Cpu.vars(x0, tw), u0, z, w, hs, d, u, gs, full.vars(x0, tw), two.vars(x0, tw), r, q, h, may.back(N.Prog.two(g), vs, z, w, cv, ma), some(l, N.Prog.two(g), vs, z, w, ws, u, d, gs, fv, cv, tv, run, c, e, po))

# What the lane knows of the walk
# -------------------------------

def Told(+g: N.Prog, +l: Nat, +cs: S.Cells, +s: S.Space, +x0: S.Cpu, +u0: Mm.Buffers, +m: Os.Words(), +ks: Os.Spots(), +hs: N.Halfs(), +ys: N.Halfs(), +n: Nat, +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +vs: Vs(), +v: Mm.Buffers) -> Data:
  Gc.And(N.Since(j, l, g, x0, u0, z, w, last, hs), Gc.And(Gc.And(Ah.Machine(z, vs), Gc.And(Gc.And(N.Status.now(l, N.Prog.two(g), w, v), N.Unread(last, w, v)), Gc.And(N.Arrays.none(l, w), Kp.Kept(l, u0, w)))),
    Gc.And(N.Notes.kept(ys, n, s, w, t), Gc.And(Lse.Lane.held(l, N.Prog.layout(g), ks, cs, s, m, t, v, N.Prog.two(g)), N.Scan.same(t, v, N.Prog.two(g))))))

def Opened(+g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +cs: S.Cells, +s: S.Space, at: Ah.At, now: Ah.Now, +vs: Vs(), +v: Mm.Buffers) -> Data:
  match at now:
    case Ah.At{+x0, +u0, +m, +ks, +hs, +xs, +ys} Ah.Now{+j, +z, +w, +t, +last}:
      Told(g, l, cs, s, x0, u0, m, ks, hs, ys, N.Task.count(own, es, xs), j, z, w, t, last, vs, v)

def open(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +cs: S.Cells, +s: S.Space, at: Ah.At, now: Ah.Now, +vs: Vs(), +v: Mm.Buffers, h: Ah.Goes.on(g, l, own, es, cs, s, at, now, vs, v)) -> Opened(g, l, own, es, cs, s, at, now, vs, v):
  match g at now h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Ah.At{+x, +u, +m, +ks, +hs, +xs, +ys} Ah.Now{+j, +z, +w, +t, +last} h:
      h

def close(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +cs: S.Cells, +s: S.Space, at: Ah.At, now: Ah.Now, +vs: Vs(), +v: Mm.Buffers, h: Opened(g, l, own, es, cs, s, at, now, vs, v)) -> Ah.Goes.on(g, l, own, es, cs, s, at, now, vs, v):
  match g at now h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Ah.At{+x, +u, +m, +ks, +hs, +xs, +ys} Ah.Now{+j, +z, +w, +t, +last} h:
      h

def status(l: Nat, +two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +a: S.Control.is(w, 0, 0), +b: S.Control.is(v, 0, 0)) -> N.Status.now(l, two, w, v):
  match l:
    case 0n:
      Inl{(a, Inl{b})}
    case 1n+_:
      Inl{a}

def cap(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +t3: Mm.Buffers, +v3: Mm.Buffers, +u1: Mm.Buffers, +ts: T.Touches(), +ne: Ct.Near(s, p), +h: Lse.Cap.now(l, s, v, N.Prog.two(g)), d: Did.Parts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, ts, u1, t3, v3)) -> Lse.Cap.now(l, s, v3, N.Prog.two(g)):
  ((+st, +fi), (+sm, _)) = d
  Cps.cap(n9, g, x, l, cs, m, ks, s, p, t, v, t3, v3, ts, st, ne, Did.may.of(n9, g, x, l, p, ts, fi), Did.low.of(n9, g, x, l, p, ts, fi), sm, h)

# what the turn is, and where the machine is then
def Turn(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +u1: Mm.Buffers, +z1: S.Cpu) -> Data:
  Gc.And(Gc.And(N.Turned(N.Prog.two(g), vs, w, ws, u1), S.Vars.cpu(ws, z1)), Gc.And(Gc.And(N.Poor(l, ws, u1), N.Rests(g, z1, u1)), Gc.And(Gc.And(S.Control.is(u1, 0, 0), S.Placed(z1)), Gc.And(Gc.And(Ct.Near(s, p), Kp.Keeps(l, w, u1)), Yes(Ls.Touches.may(Gr.U(N.Prog.two(g)), Be.Touched(vs, w)))))))

def run.of(+g: N.Prog, +vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u1: Mm.Buffers, h: N.Turned(N.Prog.two(g), vs, w, ws, u1)) -> Gt.Runs(Ma.Turn(), 0, 0, vs, w, ws, u1):
  (_, a) = h
  a

def full.of(+g: N.Prog, +vs: Vs(), +z: S.Cpu, h: Tr.From(N.Prog.two(g), vs, z)) -> Gt.Full(vs):
  (a, _) = h
  a

def halves.at(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +more: Vs(), +ws: Vs(), +u1: Mm.Buffers, +us: Vs(), +v3: Mm.Buffers, +t3: Mm.Buffers, +ts: T.Touches(), +full: Gt.Full(ws), +f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), +h: Mr.More(l, N.Prog.two(g), Kr.Rule(n9, x, p), On.Notes(ys, n, s), vs, w, ws, u1), +dn: En.Done(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1, us, v3, t3, ts)) -> {N.Turn.half(ws, u1) == N.Turn.half(us, v3) : N.Halfs()}:
  Equal.sym(N.Halfs(), N.Turn.half(us, v3), N.Turn.half(ws, u1), Hv.halves(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, more, ws, u1, us, v3, t3, ts, full, f, h, dn))

def told.to(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +m0: Os.Words(), +x0: S.Cpu, +u0: Mm.Buffers, +hs: N.Halfs(), +j: Nat, +more: Vs(), +ws: Vs(), +u1: Mm.Buffers, +z1: S.Cpu, +us: Vs(), +v3: Mm.Buffers, +t3: Mm.Buffers, +ts: T.Touches(), +f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), +hm: Mr.More(l, N.Prog.two(g), Kr.Rule(n9, x, p), On.Notes(ys, n, s), vs, w, ws, u1), +dn: En.Done(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1, us, v3, t3, ts), tn: Turn(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, ws, u1, z1), +q3: S.Control.is(v3, 0, 0), h: Told(g, l, cs, s, x0, u0, m0, ks, hs, ys, n, j, zh, w, t, last, vm, v)) ->
  Told(g, l, cs, s, x0, u0, m0, ks, List.append(&2, N.Half, hs, N.Turn.half(us, v3)), ys, n, 1n+j, z1, u1, t3, False{}, us, v3):
  (_, (_, (+fr, _))) = f
  ((_, +al), (((_, +ar), (+kp, (+vw, +sc))), _)) = dn
  ((+tu, +cz), ((+po, +re), ((+q1, +pl), ((+ne, +kk), +lo)))) = tn
  (si, ((_, (_, (_, +ko))), (_, (((+me, +ca), _), _)))) = h
  +fu = {Gt.turn.full(vs, w, ws, u1, full.of(g, vs, zh, fr), run.of(g, vs, w, ws, u1, tu)) : Gt.Full(ws)}
  +eh = {halves.at(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, more, ws, u1, us, v3, t3, ts, fu, f, hm, dn) : {N.Turn.half(ws, u1) == N.Turn.half(us, v3) : N.Halfs()}}
  (since.of(j, last, l, g, x0, u0, hs, zh, w, vs, ws, u1, z1, N.Turn.half(us, v3), fr, tu, cz, eh, po, re, si),
    (((Tr.cpu.move(ws, us, z1, u1, al, cz), pl), ((status(l, N.Prog.two(g), u1, v3, q1, q3), Inl{{==}}), (ar, Kpo.on(l, u0, w, u1, ko, kk)))), (kp, (((me, cap(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, t3, v3, u1, ts, ne, ca, Did.parts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, ws, u1, us, v3, t3, ts, more, f, hm, dn, q1, lo))), vw), sc))))

# LEMMA. After one turn in its call the lane knows the walk that is one turn longer
def onward(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +m0: Os.Words(), +own: Maybe<&2, S.Own>, +es: Es(), +xs: List<&2, S.Noted>, +x0: S.Cpu, +u0: Mm.Buffers, +hs: N.Halfs(), +j: Nat, +more: Vs(), +ws: Vs(), +u1: Mm.Buffers, +z1: S.Cpu, +us: Vs(), +v3: Mm.Buffers, +t3: Mm.Buffers, +ts: T.Touches(), +en: {n == N.Task.count(own, es, xs) : Nat}, +f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), +hm: Mr.More(l, N.Prog.two(g), Kr.Rule(n9, x, p), On.Notes(ys, n, s), vs, w, ws, u1), +dn: En.Done(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1, us, v3, t3, ts), tn: Turn(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, ws, u1, z1), +q3: S.Control.is(v3, 0, 0),
  h: Ah.Goes.on(g, l, own, es, cs, s, Ah.At{x0, u0, m0, ks, hs, xs, ys}, Ah.Now{j, zh, w, t, last}, vm, v)) -> Ah.Goes.on(g, l, own, es, cs, s, Ah.Forks(Ah.At{x0, u0, m0, ks, hs, xs, ys}, N.Turn.half(us, v3)), Ah.Now{1n+j, z1, u1, t3, False{}}, us, v3):
  close(g, l, own, es, cs, s, Ah.At{x0, u0, m0, ks, List.append(&2, N.Half, hs, N.Turn.half(us, v3)), xs, ys}, Ah.Now{1n+j, z1, u1, t3, False{}}, us, v3,
    (%en : Told(g, l, cs, s, x0, u0, m0, ks, List.append(&2, N.Half, hs, N.Turn.half(us, v3)), ys, _, 1n+j, z1, u1, t3, False{}, us, v3); told.to(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, m0, x0, u0, hs, j, more, ws, u1, z1, us, v3, t3, ts, f, hm, dn, tn, q3,
      (%Equal.sym(Nat, n, N.Task.count(own, es, xs), en) : Told(g, l, cs, s, x0, u0, m0, ks, hs, ys, _, j, zh, w, t, last, vm, v); open(g, l, own, es, cs, s, Ah.At{x0, u0, m0, ks, hs, xs, ys}, Ah.Now{j, zh, w, t, last}, vm, v, h)))))
