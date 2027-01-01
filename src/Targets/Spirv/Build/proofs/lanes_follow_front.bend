# LAW, found: the jump at the front of a block beside the step of the model
# ========================================================================
#
# Front.law of ./lanes_follow_way.bend. The lane has a mark there with the number 3, and its turn writes nothing (./lanes_follow_jump.bend). The model makes a plain turn, and the lane could make the same one (./lanes_follow_any.bend):
# that one writes nothing too, and it goes to the same place.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/rule.bend as Qr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_inside_phase.bend as Ip
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_like.bend as L
import ./lanes_like_rest.bend as Lr
import ./lanes_follow_way.bend as Fw
import ./lanes_follow_same.bend as Fs
import ./lanes_follow_end.bend as Fe
import ./lanes_follow_far.bend as Ff
import ./lanes_follow_near.bend as Fn
import ./lanes_follow_hat.bend as Fh
import ./lanes_follow_blind.bend as Fb
import ./lanes_follow_host.bend as Fo
import ./lanes_follow_plain.bend as Fp
import ./lanes_follow_turn.bend as Ft

import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Machine/group.bend as G
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/lane_same.bend as La
import ./lanes_bulk.bend as Lb
import ./lanes_follow_jump.bend as Ju
import ./lanes_follow_any.bend as Fa

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Good(c: Md.Cfg) -> Data:
  Fw.Good(c)

# The registers
# -------------

def Regs(d: S.Cpu) -> Ju.Four:
  match d:
    case S.Cpu{_, fp, alt, sp, acc}:
      Ju.Four{fp, alt, sp, acc}

def regs.has(+ws: Tr.Vs(), d: S.Cpu, c: S.Vars.cpu(ws, d)) -> Ju.Has(ws, Regs(d)):
  match d c:
    case S.Cpu{_, _, _, _, _} Tuple{_, r}:
      r

def regs.pc(+ws: Tr.Vs(), d: S.Cpu, c: S.Vars.cpu(ws, d)) -> S.Vars.has(ws, Ma.Pc(), F.Cpu.pc(d)):
  match d c:
    case S.Cpu{_, _, _, _, _} Tuple{a, _}:
      a

def cpu.of(+ws: Tr.Vs(), d: S.Cpu, a: S.Vars.has(ws, Ma.Pc(), F.Cpu.pc(d)), r: Ju.Has(ws, Regs(d))) -> S.Vars.cpu(ws, d):
  match d a r:
    case S.Cpu{_, _, _, _, _} a r:
      (a, r)

def one(+ws: Tr.Vs(), +i: U32, +x: U32, +y: U32, a: La.V(ws, i, x), b: La.V(ws, i, y)) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Mu(), Some{x}, Me.At(U32, ws, i, 0), Some{y}, Equal.sym(Mu(), Me.At(U32, ws, i, 0), Some{x}, a), b))

def same(+ws: Tr.Vs(), a: Ju.Four, b: Ju.Four, h: Ju.Has(ws, a), g: Ju.Has(ws, b)) -> {a == b : Ju.Four}:
  match a b h g:
    case Ju.Four{+a1, +a2, +a3, +a4} Ju.Four{+b1, +b2, +b3, +b4} Tuple{p1, Tuple{p2, Tuple{p3, p4}}} Tuple{q1, Tuple{q2, Tuple{q3, q4}}}:
      %one(ws, Ma.Fp(), a1, b1, p1, q1) : {Ju.Four{a1, a2, a3, a4} == Ju.Four{_, b2, b3, b4} : Ju.Four}
      %one(ws, Ma.Alt(), a2, b2, p2, q2) : {Ju.Four{a1, a2, a3, a4} == Ju.Four{a1, _, b3, b4} : Ju.Four}
      %one(ws, Ma.Sp(), a3, b3, p3, q3) : {Ju.Four{a1, a2, a3, a4} == Ju.Four{a1, a2, _, b4} : Ju.Four}
      %one(ws, Ma.Acc(), a4, b4, p4, q4) : {Ju.Four{a1, a2, a3, a4} == Ju.Four{a1, a2, a3, _} : Ju.Four}
      {==}

def wide(+ws: Tr.Vs(), +ys: Tr.Vs(), r: Ju.Four, h: Ju.Has(ws, r)) -> Ju.Has(Gt.Lane.vars(ws, ys), r):
  match r h:
    case Ju.Four{+fp, +alt, +sp, +acc} Tuple{a, Tuple{b, Tuple{e, f}}}:
      (Gt.at.app(ws, ys, Ma.Fp(), 0, fp, a), (Gt.at.app(ws, ys, Ma.Alt(), 0, alt, b), (Gt.at.app(ws, ys, Ma.Sp(), 0, sp, e), Gt.at.app(ws, ys, Ma.Acc(), 0, acc, f))))

# The turn of the lane
# --------------------

def Jumped(+d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  K.P2({v == u : Mm.Buffers}, {Regs(d) == Regs(d1) : Ju.Four})

def fits(+vs: Tr.Vs(), +xs: Tr.Vs(), +f: Gt.Full(vs)) -> La.Fits(Gt.Lane.vars(vs, xs)):
  (Gt.Shape(xs), (%f : {Gt.Shape(Gt.Lane.vars(vs, xs)) == List.append(&2, U32, _, Gt.Shape(xs)) : Gt.Vars()}; Lb.shape.app(vs, xs)))

def jumped.of(+d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +zs: Tr.Vs(), +ys: Tr.Vs(), +c: S.Vars.cpu(zs, d1), o: Ju.Out(v, u, Gt.Lane.vars(zs, ys), Regs(d))) -> Jumped(d, v, d1, u):
  (e, h) = o
  (e, same(Gt.Lane.vars(zs, ys), Regs(d), Regs(d1), h, wide(zs, ys, Regs(d1), regs.has(zs, d1, c))))

def jumped.at(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +vs: Tr.Vs(), +zs: Tr.Vs(), f: Tr.From(two, vs, d), b: N.Bulk(two, vs, v, zs, u), +cz: S.Vars.cpu(zs, d1), +c0: {Me.Read(v, 3, F.Cpu.pc(d)) == Some{189} : Mu()}, +c1: {Me.Read(v, 3, U32.add(F.Cpu.pc(d), 1)) == Some{3} : Mu()}) -> Jumped(d, v, d1, u):
  (+fu, f1) = f
  (+cv, _) = f1
  (+xs, b1) = b
  (+ys, b2) = b1
  (_, b3) = b2
  (b4, b5) = b3
  (_, b6) = b4
  (_, b7) = b6
  (+go, +ag) = b7
  (_, +run) = b5
  jumped.of(d, v, d1, u, zs, ys, cz, Ju.lane(Regs(d), Gt.Lane.vars(vs, xs), v, Gt.Lane.vars(zs, ys), u, F.Cpu.pc(d), fits(vs, xs, fu), Gt.at.app(vs, xs, Ma.Pc(), 0, F.Cpu.pc(d), regs.pc(vs, d, cv)), c0, c1, Gt.own(vs, xs, G.Goes(), 0, fu, {==}, go), Gt.own(vs, xs, G.Again(), 0, fu, {==}, ag), run, wide(vs, xs, Regs(d), regs.has(vs, d, cv))))

# Beside the model
# ----------------

def no.mark(+us: Tr.Vs(), +m: Mm.Buffers, +v: Mm.Buffers, +b: Nat, +r: Md.Rest, +pc: U32, +hp: S.Vars.has(us, Ma.Pc(), pc), +e3: {Mm.Buffers.at(m, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}, +c0: {Me.Read(v, 3, pc) == Some{189} : Mu()}, +c1: {Me.Read(v, 3, U32.add(pc, 1)) == Some{3} : Mu()}) -> Off(Mk.Cfg.mark(Md.Cfg.on{us, m, b, r})):
  %Equal.sym(Mu(), Me.At(U32, us, Ma.Pc(), 0), Some{pc}, hp) : Off(Mk.Run.mark(Me.At(U32, us, 0, 0), Mk.At.of(m, _) && Mk.Chosen(us, m, r)))
  %Equal.sym(Mu(), Me.Read(m, 3, pc), Some{189}, Equal.trans(Mu(), Me.Read(m, 3, pc), Me.Read(v, 3, pc), Some{189}, Fp.code.same(m, v, pc, e3), c0)) : Off(Mk.Run.mark(Me.At(U32, us, 0, 0), Mk.Is.mark(_, Me.Read(m, 3, U32.add(pc, 1))) && Mk.Chosen(us, m, r)))
  %Equal.sym(Mu(), Me.Read(m, 3, U32.add(pc, 1)), Some{3}, Equal.trans(Mu(), Me.Read(m, 3, U32.add(pc, 1)), Me.Read(v, 3, U32.add(pc, 1)), Some{3}, Fp.code.same(m, v, U32.add(pc, 1), e3), c1)) : Off(Mk.Run.mark(Me.At(U32, us, 0, 0), Mk.Is.mark(Some{189}, _) && Mk.Chosen(us, m, r)))
  Fp.run.no(Me.At(U32, us, 0, 0))

def end.cpu(+ws: Tr.Vs(), +d: S.Cpu, +d1: S.Cpu, +n: U32, +ep: {F.Cpu.pc(d1) == U32.add(F.Cpu.pc(d), n) : U32}, +er: {Regs(d) == Regs(d1) : Ju.Four}, a: La.V(ws, Ma.Pc(), U32.add(F.Cpu.pc(d), n)), r: Ju.Has(ws, Regs(d))) -> S.Vars.cpu(ws, d1):
  cpu.of(ws, d1, (%Equal.sym(U32, F.Cpu.pc(d1), U32.add(F.Cpu.pc(d), n), ep) : S.Vars.has(ws, Ma.Pc(), _); a), (%er : Ju.Has(ws, _); r))

def last(+vs: Tr.Vs(), +two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +d1: S.Cpu, +u: Mm.Buffers, +y: Mm.Buffers, +tr: Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{}), +pe: {Mk.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most) == Su.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most) : Md.Cfg}, +eu: {v == u : Mm.Buffers}, +ey: {v == y : Mm.Buffers}, a: K.P2(Fw.Same(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), K.P2(F.Turn.both(two, most, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, d, v, d1, y), Fw.To.stopped(two, most, n, hs, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, Con{Fw.Rd(Fh.Half(Fb.Goal(vs, v)), False{}), ts}, gs, xs, Con{x, qs}, d1, y)))) -> K.P2(Fw.Same(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), K.P2(F.Front.both(two, most, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, d, v, d1, u), Fw.To.stopped(two, most, n, hs, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, Con{Fw.Rd(Fh.Half(Fb.Goal(vs, v)), False{}), ts}, gs, xs, Con{x, qs}, d1, u))):
  (sa, a1) = a
  (_, st) = a1
  (sa, ((pe, (tr, Equal.sym(Mm.Buffers, v, u, eu))), (%Equal.trans(Mm.Buffers, y, v, u, Equal.sym(Mm.Buffers, v, y, ey), eu) : Fw.To.stopped(two, most, n, hs, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, Con{Fw.Rd(Fh.Half(Fb.Goal(vs, v)), False{}), ts}, gs, xs, Con{x, qs}, d1, _); st)))

def ran(+vs: Tr.Vs(), +two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +d1: S.Cpu, +u: Mm.Buffers, +w: U32, +tr: Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{}), +pe: {Mk.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most) == Su.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most) : Md.Cfg}, +f1: Tr.From(two, F.Full(us, most), d), +ep: {F.Cpu.pc(d1) == U32.add(F.Cpu.pc(d), w) : U32}, +c0: {Me.Read(v, 3, F.Cpu.pc(d)) == Some{189} : Mu()}, +c3: {Me.Read(v, 3, U32.add(F.Cpu.pc(d), 3)) == Some{w} : Mu()}, +j: Jumped(d, v, d1, u), a: Fa.Any(vs, two, most, n, waits, hs, d, v, q, us, m, ts, gs, xs, x, qs)) -> K.P2(Fw.Same(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), K.P2(F.Front.both(two, most, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, d, v, d1, u), Fw.To.stopped(two, most, n, hs, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, Con{Fw.Rd(Fh.Half(Fb.Goal(vs, v)), False{}), ts}, gs, xs, Con{x, qs}, d1, u))):
  (+eu, +er) = j
  (+ws, a1) = a
  (+y, a2) = a1
  (+ry, k) = a2
  +c = {K.p2.fst(S.Vars.cpu(F.Full(us, most), d), S.Vars.has(F.Full(us, most), Ma.Two(), Gr.U(two)), K.p2.snd(Gt.Full(F.Full(us, most)), K.P2(S.Vars.cpu(F.Full(us, most), d), S.Vars.has(F.Full(us, most), Ma.Two(), Gr.U(two))), f1)) : S.Vars.cpu(F.Full(us, most), d)}
  +p = {Ju.plain(Regs(d), F.Full(us, most), v, ws, y, F.Cpu.pc(d), w, Fb.full.of(two, F.Full(us, most), d, f1), regs.pc(F.Full(us, most), d, c), c0, c3, ry, regs.has(F.Full(us, most), d, c)) : Ju.Plain(v, y, ws, U32.add(F.Cpu.pc(d), w), Regs(d))}
  +o = {K.p2.fst(Ju.Out(v, y, ws, Regs(d)), La.V(ws, Ma.Pc(), U32.add(F.Cpu.pc(d), w)), p) : Ju.Out(v, y, ws, Regs(d))}
  last(vs, two, most, n, waits, hs, d, v, q, us, m, ts, gs, xs, x, qs, d1, u, y, tr, pe, eu, K.p2.fst({v == y : Mm.Buffers}, Ju.Has(ws, Regs(d)), o), k(d1, end.cpu(ws, d, d1, w, ep, er, K.p2.snd(Ju.Out(v, y, ws, Regs(d)), La.V(ws, Ma.Pc(), U32.add(F.Cpu.pc(d), w)), p), K.p2.snd({v == y : Mm.Buffers}, Ju.Has(ws, Regs(d)), o))))

def ready(+vs: Tr.Vs(), +two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +d1: S.Cpu, +u: Mm.Buffers, +w: U32, +e: Fw.Env(two, most, n), +tr: Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{}), +f0: Tr.From(two, vs, d), +ep: {F.Cpu.pc(d1) == U32.add(F.Cpu.pc(d), w) : U32}, +c0: {Me.Read(v, 3, F.Cpu.pc(d)) == Some{189} : Mu()}, +c1: {Me.Read(v, 3, U32.add(F.Cpu.pc(d), 1)) == Some{3} : Mu()}, +c3: {Me.Read(v, 3, U32.add(F.Cpu.pc(d), 3)) == Some{w} : Mu()}, +j: Jumped(d, v, d1, u),
  +rd: Fw.Ready(two, most, n, waits, hs, us, m, d, v), +f: Tr.From(two, us, d), s: L.Sim(Md.Has.host(most), two, n, waits, hs, m, v), +h: Good(Qr.Step(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most))) -> K.P2(Fw.Same(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), K.P2(F.Front.both(two, most, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, d, v, d1, u), Fw.To.stopped(two, most, n, hs, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, Con{Fw.Rd(Fh.Half(Fb.Goal(vs, v)), False{}), ts}, gs, xs, Con{x, qs}, d1, u))):
  +cu = {K.p2.fst(S.Vars.cpu(us, d), S.Vars.has(us, Ma.Two(), Gr.U(two)), K.p2.snd(Gt.Full(us), K.P2(S.Vars.cpu(us, d), S.Vars.has(us, Ma.Two(), Gr.U(two))), f)) : S.Vars.cpu(us, d)}
  +mk = {no.mark(us, m, v, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs), F.Cpu.pc(d), regs.pc(us, d, cu), Ft.code.of(two, n, m, v, Fe.fixed.of(Md.Has.host(most), two, n, waits, hs, m, v, s)), c0, c1) : Off(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}))}
  ran(vs, two, most, n, waits, hs, d, v, q, us, m, ts, gs, xs, x, qs, d1, u, w, tr, Fs.plain(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most, mk), Ft.full.from(Su.Short(us, most), two, us, d, f), ep, c0, c3, j, Fa.any(vs, two, most, n, waits, hs, d, v, q, us, m, ts, gs, xs, x, qs, e, f0, rd, mk, h))

def front.at(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +e: Fw.Env(two, most, n), +tr: Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{}), s: Hp.Ex(Tr.Vs(), vs => Hp.Ex(Tr.Vs(), zs => Gc.And(Tr.From(two, vs, d), Gc.And(N.Bulk(two, vs, v, zs, u), S.Vars.cpu(zs, d1))))), jp: Fw.Jumps(v, d, d1)) -> Fw.Front.at(two, most, n, waits, d, v, d1, u):
  (+vs, s1) = s
  (+zs, s2) = s1
  (+f0, s3) = s2
  (+b, +cz) = s3
  (+w, j1) = jp
  (j2, +ep) = j1
  (j3, +c3) = j2
  (+c0, +c1) = j3
  +j = {jumped.at(two, d, v, d1, u, vs, zs, f0, b, cz, c0, c1) : Jumped(d, v, d1, u)}
  (Fh.Half(Fb.Goal(vs, v)), +q => +hs => +us => +m => +ts => +gs => +xs => +x => +qs => +rd => +h =>
    ready(vs, two, most, n, waits, hs, d, v, q, us, m, ts, gs, xs, x, qs, d1, u, w, e, tr, f0, ep, c0, c1, c3, j, rd, K.p2.fst(Tr.From(two, us, d), K.P2(L.Sim(Md.Has.host(most), two, n, waits, hs, m, v), K.P2(K.P2(S.Control.is(v, 0, 0), S.Vars.has(us, Ma.Run(), 1)), K.P2(S.Vars.has(us, Ma.Left(), 0), S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1))))), rd),
      K.p2.fst(L.Sim(Md.Has.host(most), two, n, waits, hs, m, v), K.P2(K.P2(S.Control.is(v, 0, 0), S.Vars.has(us, Ma.Run(), 1)), K.P2(S.Vars.has(us, Ma.Left(), 0), S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)))), K.p2.snd(Tr.From(two, us, d), K.P2(L.Sim(Md.Has.host(most), two, n, waits, hs, m, v), K.P2(K.P2(S.Control.is(v, 0, 0), S.Vars.has(us, Ma.Run(), 1)), K.P2(S.Vars.has(us, Ma.Left(), 0), S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1))))), rd)), h))

# LAW
def front() -> Fw.Front.law():
  +two => +most => +n => +waits => +d => +v => +d1 => +u => +e => +tr => _ => jp => front.at(two, most, n, waits, d, v, d1, u, e, tr, K.p2.snd(Gc.And({d1 == d1 : S.Cpu}, Gc.And({u == u : Mm.Buffers}, {Nil{} == Nil{} : N.Halfs()})), Hp.Ex(Tr.Vs(), vs => Hp.Ex(Tr.Vs(), zs => Gc.And(Tr.From(two, vs, d), Gc.And(N.Bulk(two, vs, v, zs, u), S.Vars.cpu(zs, d1))))), tr), jp)
