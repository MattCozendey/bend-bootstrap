import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../shared/proofs/numerals.bend as Nu
import ../../../shared/proofs/num.bend as Nm
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/rule.bend as Qr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_like.bend as L
import ./lanes_like_rest.bend as Lr
import ./lanes_follow_way.bend as Fw
import ./lanes_follow_same.bend as Fs
import ./lanes_follow_end.bend as Fe
import ./lanes_follow_ask.bend as Fk
import ./lanes_follow_answer.bend as An
import ./lanes_follow_near.bend as Fn
import ./lanes_follow_blind.bend as Fb
import ./lanes_follow_host.bend as Fo
import ./lanes_follow_turn.bend as Fu
import ./lanes_follow_keeps.bend as Kp
import ./lanes_follow_late.bend as Lt
import ./lanes_follow_paged.bend as Pd
import ./lanes_follow_serves.bend as Se
import ./lanes_follow_status.bend as Ws
import ./lanes_follow_tail_cells.bend as Tc
import ./lanes_follow_tail_turn.bend as Td
import ./lanes_follow_tail_moves.bend as Mo
import ./lanes_follow_tail_first.bend as Tf
import ./lanes_follow_tail_push.bend as Pu

# The model and the lane go on together
# =====================================
#
# Tail.law of ./lanes_follow_way.bend. One step is a step with cells (mark), a turn, an end of a dispatch, or an answer; each of them gives the state of the next place to k, the rest of the steps. Behind the first ones the rounds are over (go). The inputs of the host (Lt.Inputs) say how many pages the model gets, and their first one is longer than any may be, so the run ends when the program wants it.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def R(+ts: Fw.Rs(), +h0: List<&2, Word(8n)>, +q0: U32, +x: U32, +c: List<&2, Word(8n)>, +qs: Md.Bytes()) -> Md.Rest:
  Md.Rest{ts, Nil{}, Lt.Inputs(h0, q0, x), Con{c, qs}}

def On(+us: Fw.Vs(), +m: Mm.Buffers, +b: Nat, +ts: Fw.Rs(), +h0: List<&2, Word(8n)>, +q0: U32, +x: U32, +c: List<&2, Word(8n)>, +qs: Md.Bytes()) -> Md.Cfg:
  Md.Cfg.on{us, m, b, R(ts, h0, q0, x, c, qs)}

def sim(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, h: Fw.Ready(two, most, n, waits, Nil{}, us, m, d, v)) -> L.Sim(Md.Has.host(most), two, n, waits, Nil{}, m, v):
  (_, h1) = h
  (s, _) = h1
  s

def zero(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, h: Fw.Ready(two, most, n, waits, Nil{}, us, m, d, v)) -> S.Control.is(v, 0, 0):
  (_, h1) = h
  (_, h2) = h1
  (h3, _) = h2
  (v0, _) = h3
  v0

def big(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +s: L.Sim(Md.Has.host(most), two, n, waits, Nil{}, m, v)) -> Lo.Big(m):
  Lr.fixed.big(two, n, m, v, Fe.fixed.of(Md.Has.host(most), two, n, waits, Nil{}, m, v, s))

# A step with cells
# -----------------
def mark.of(+two: Nat, +most: U32, +n: Nat, +q: Qr.Rule, +h0: List<&2, Word(8n)>, +q0: U32, +x: U32, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +gr: Bool, +p: Nat, +ts: Fw.Rs(), +waits: Bool, +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +rd: Fw.Ready(two, most, n, waits, Nil{}, us, m, d, v), +pg: F.Paged(Md.Has.host(most), two, v), +h: Fs.Good(Qr.Steps(q, 1n+p, On(us, m, 1n, ts, h0, q0, x, c, qs), most)), +fg: {Mk.Flag(R(ts, h0, q0, x, c, qs)) == gr : Bool},
  iv: @+m2: Mm.Buffers -> @+u: Mm.Buffers -> Tc.Stay(m, v, m2, u) -> @+s: L.Sim(Md.Has.host(most), two, n, False{}, Nil{}, m2, u) -> Lt.Inv(Md.Has.host(most), q0, x, False{}, m2, u),
  k: @+us2: Fw.Vs() -> @+m2: Mm.Buffers -> @+d1: S.Cpu -> @+u: Mm.Buffers -> Fw.Ready(two, most, n, False{}, Nil{}, us2, m2, d1, u) -> Lt.Inv(Md.Has.host(most), q0, x, False{}, m2, u) -> F.Paged(Md.Has.host(most), two, u) -> Fs.Good(Qr.Steps(q, p, On(us2, m2, 1n, Fe.After(ts), h0, q0, x, c, qs), most)) -> Fw.Tail(False{}, two, most, p, False{}, On(us2, m2, 1n, Fe.After(ts), h0, q0, x, c, qs), d1, u),
  a: Tc.Cells(two, most, n, Nil{}, d, v, q, On(us, m, 1n, ts, h0, q0, x, c, qs), m, R(ts, h0, q0, x, c, qs))) -> Fw.Tail(gr, two, most, 1n+p, waits, On(us, m, 1n, ts, h0, q0, x, c, qs), d, v):
  (+d1, a1) = a
  (+u, a2) = a1
  (+same, a3) = a2
  (a4, a5) = a3
  (+bb, +tr) = a4
  (a6, a7) = a5
  (+at, +fl) = a6
  (+us2, a8) = a7
  (+m2, a9) = a8
  (+eq, a10) = a9
  (+r2, st) = a10
  +g2 = {Fw.good.next(q, p, On(us, m, 1n, ts, h0, q0, x, c, qs), On(us2, m2, 1n, Fe.After(ts), h0, q0, x, c, qs), most, same, eq, h) : Fs.Good(Qr.Steps(q, p, On(us2, m2, 1n, Fe.After(ts), h0, q0, x, c, qs), most))}
  Pu.bulk(gr, False{}, two, most, p, waits, On(us, m, 1n, ts, h0, q0, x, c, qs), d, v, d1, u, Fw.ready.meets(two, most, n, waits, Nil{}, us, m, d, v, 1n, R(ts, h0, q0, x, c, qs), rd), bb, Inl{at}, (%fg : Yes(_ || Bool.not(Mk.Whole(v, two))); fl),
    (%Equal.sym(Md.Cfg, Mk.Step(On(us, m, 1n, ts, h0, q0, x, c, qs), most), On(us2, m2, 1n, Fe.After(ts), h0, q0, x, c, qs), eq) : Fw.Tail(False{}, two, most, p, False{}, _, d1, u);
      k(us2)(m2)(d1)(u)(r2)(iv(m2)(u)(st)(sim(two, most, n, False{}, us2, m2, d1, u, r2)))(Pd.bulk(Md.Has.host(most), two, d, v, d1, u, pg, tr))(g2)))

# A turn
# ------
def turn.of(+two: Nat, +most: U32, +n: Nat, +q: Qr.Rule, +h0: List<&2, Word(8n)>, +q0: U32, +x: U32, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +gr: Bool, +p: Nat, +ts: Fw.Rs(), +waits: Bool, +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +rd: Fw.Ready(two, most, n, waits, Nil{}, us, m, d, v), +pg: F.Paged(Md.Has.host(most), two, v), +h: Fs.Good(Qr.Steps(q, 1n+p, On(us, m, 1n, ts, h0, q0, x, c, qs), most)), +fi: Off(gr && Mk.At(v, F.Cpu.pc(d))),
  k: @+us2: Fw.Vs() -> @+m2: Mm.Buffers -> @+d1: S.Cpu -> @+u: Mm.Buffers -> Fw.Stopped(two, most, n, Nil{}, us2, m2, d1, u) -> Lt.Inv(Md.Has.host(most), q0, x, False{}, m2, u) -> F.Paged(Md.Has.host(most), two, u) -> Fs.Good(Qr.Steps(q, p, On(us2, m2, 0n, ts, h0, q0, x, c, qs), most)) -> Fw.Tail(False{}, two, most, p, False{}, On(us2, m2, 0n, ts, h0, q0, x, c, qs), d1, u),
  a: Td.Any(two, most, n, Nil{}, d, v, q, On(us, m, 1n, ts, h0, q0, x, c, qs), R(ts, h0, q0, x, c, qs), q0, x)) -> Fw.Tail(gr, two, most, 1n+p, waits, On(us, m, 1n, ts, h0, q0, x, c, qs), d, v):
  (+d1, a1) = a
  (+u, a2) = a1
  (+gs, a3) = a2
  (+same, a4) = a3
  (a5, a6) = a4
  (+tb, +tr) = a5
  (+us2, a7) = a6
  (+m2, a8) = a7
  (+eq, a9) = a8
  (+s2, i2) = a9
  +g2 = {Fw.good.next(q, p, On(us, m, 1n, ts, h0, q0, x, c, qs), On(us2, m2, 0n, ts, h0, q0, x, c, qs), most, same, eq, h) : Fs.Good(Qr.Steps(q, p, On(us2, m2, 0n, ts, h0, q0, x, c, qs), most))}
  Pu.turn(gr, False{}, two, most, p, waits, On(us, m, 1n, ts, h0, q0, x, c, qs), d, v, d1, u, gs, Fw.ready.meets(two, most, n, waits, Nil{}, us, m, d, v, 1n, R(ts, h0, q0, x, c, qs), rd), tb, tr, fi,
    (%Equal.sym(Md.Cfg, Mk.Step(On(us, m, 1n, ts, h0, q0, x, c, qs), most), On(us2, m2, 0n, ts, h0, q0, x, c, qs), eq) : Fw.Tail(False{}, two, most, p, False{}, _, d1, u);
      k(us2)(m2)(d1)(u)(s2)(i2)(Pd.turn(Md.Has.host(most), two, d, v, d1, u, gs, pg, tr))(g2)))

# The next dispatch
# -----------------
def end.of(+two: Nat, +most: U32, +n: Nat, +q: Qr.Rule, +h0: List<&2, Word(8n)>, +q0: U32, +x: U32, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +gr: Bool, +p: Nat, +ts: Fw.Rs(), +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +st: Fw.Stopped(two, most, n, Nil{}, us, m, d, v), +h: Fs.Good(Qr.Steps(q, 1n+p, On(us, m, 0n, ts, h0, q0, x, c, qs), most)),
  k: @+us2: Fw.Vs() -> @+m2: Mm.Buffers -> Fw.Ready(two, most, n, False{}, Nil{}, us2, m2, d, v) -> Fe.Calm34(m, m2) -> Fs.Good(Qr.Steps(q, p, On(us2, m2, 1n, Fe.After(ts), h0, q0, x, c, qs), most)) -> Fw.Tail(gr, two, most, p, False{}, On(us2, m2, 1n, Fe.After(ts), h0, q0, x, c, qs), d, v),
  a: K.P2(Fw.Same(q, On(us, m, 0n, ts, h0, q0, x, c, qs), most), K.P2(F.Over(On(us, m, 0n, ts, h0, q0, x, c, qs), 0), Fe.To.kept(two, most, n, Nil{}, m, On(us, m, 0n, ts, h0, q0, x, c, qs), Fe.After(ts), Nil{}, Lt.Inputs(h0, q0, x), Con{c, qs}, d, v)))) -> Fw.Tail(gr, two, most, 1n+p, False{}, On(us, m, 0n, ts, h0, q0, x, c, qs), d, v):
  (+same, a1) = a
  (+ov, a2) = a1
  (+us2, a3) = a2
  (+m2, a4) = a3
  (+eq, a5) = a4
  (+r2, ca) = a5
  +g2 = {Fw.good.next(q, p, On(us, m, 0n, ts, h0, q0, x, c, qs), On(us2, m2, 1n, Fe.After(ts), h0, q0, x, c, qs), most, same, eq, h) : Fs.Good(Qr.Steps(q, p, On(us2, m2, 1n, Fe.After(ts), h0, q0, x, c, qs), most))}
  Pu.end(gr, two, most, p, False{}, On(us, m, 0n, ts, h0, q0, x, c, qs), d, v, Fw.stopped.meets(two, most, n, Nil{}, us, m, d, v, 0n, R(ts, h0, q0, x, c, qs), st), ov,
    (%Equal.sym(Md.Cfg, Mk.Step(On(us, m, 0n, ts, h0, q0, x, c, qs), most), On(us2, m2, 1n, Fe.After(ts), h0, q0, x, c, qs), eq) : Fw.Tail(gr, two, most, p, False{}, _, d, v);
      k(us2)(m2)(r2)(ca)(g2)))

# An answer
# ---------
def host.of(+most: U32, +h: Bool, +two: Nat, +n: Nat, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +v0: S.Control.is(v, 0, 4), +bp: N.Break.puts(v, w, two), hh: {Md.Has.host(most) == h : Bool}, gv: {Md.Gives(most) == h : Bool}, an: F.Answers(h, most, v, w), nu: Gc.Alt({Md.Has.host(most) == False{} : Bool}, An.Nums(most, v, w))) -> Fk.Ask.by(Some{0n}, two, most, n, d, v, w):
  match h hh gv an nu:
    case False{} +hh +gv Tuple{Inl{z}, _} _:
      Lr.not.four(Fk.Ask.by(Some{0n}, two, most, n, d, v, w), v, z, v0)
    case False{} +hh +gv Tuple{Inr{Tuple{w4, w5}}, t} _:
      Fk.ask.none(two, most, n, d, v, w, Some{0n}, gv, hh, v0, bp, w4, w5, t)
    case True{} +hh +gv _ Inl{e}:
      K.ft(Fk.Ask.by(Some{0n}, two, most, n, d, v, w), Equal.trans(Bool, True{}, Md.Has.host(most), False{}, Equal.sym(Bool, Md.Has.host(most), True{}, hh), e))
    case True{} +hh +gv Tuple{_, t} Inr{Tuple{+b, Tuple{+y, Tuple{+r, Tuple{+k, Tuple{Tuple{f, Tuple{v3, v4}}, Tuple{Tuple{pv, pw}, Tuple{Tuple{w4, w5}, Tuple{gg, _}}}}}}}}}:
      Fk.ask.which(two, most, n, d, v, w, gv, hh, v0, bp, b, y, r, k, f, v3, v4, pv, pw, w4, w5, Some{0n}, gg, t)

def ask.to(+two: Nat, +most: U32, +n: Nat, +q: Qr.Rule, +h0: List<&2, Word(8n)>, +q0: U32, +x: U32, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +gr: Bool, +g2: Bool, +p: Nat, +ts: Fw.Rs(), +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +st: Fw.Stopped(two, most, n, Nil{}, us, m, d, v), +v0: S.Control.is(v, 0, 4), +bp: N.Break.puts(v, w, two), +an: F.Answers(Md.Has.host(most), most, v, w), +lo: F.Lots(True{}, most, v, w), +h: Fs.Good(Qr.Steps(q, 1n+p, On(us, m, 0n, ts, h0, q0, x, c, qs), most)),
  k: @+us2: Fw.Vs() -> @+m2: Mm.Buffers -> Fw.Ready(two, most, n, True{}, Nil{}, us2, m2, d, w) -> Fk.Paid(most, m, v, w, m2) -> Fs.Good(Qr.Steps(q, p, On(us2, m2, 1n, Fe.After(ts), h0, q0, x, c, qs), most)) -> Fw.Tail(g2, two, most, p, True{}, On(us2, m2, 1n, Fe.After(ts), h0, q0, x, c, qs), d, w),
  a: K.P2(Fw.Same(q, On(us, m, 0n, ts, h0, q0, x, c, qs), most), K.P2(F.Over(On(us, m, 0n, ts, h0, q0, x, c, qs), 4), Fk.To.paid(two, most, n, Nil{}, m, v, On(us, m, 0n, ts, h0, q0, x, c, qs), Fe.After(ts), Nil{}, Lt.Inputs(h0, q0, x), Con{c, qs}, d, w)))) -> Fw.Tail(gr, two, most, 1n+p, False{}, On(us, m, 0n, ts, h0, q0, x, c, qs), d, v):
  (+same, a1) = a
  (+ov, a2) = a1
  (+us2, a3) = a2
  (+m2, a4) = a3
  (+eq, a5) = a4
  (+r2, pd) = a5
  +g3 = {Fw.good.next(q, p, On(us, m, 0n, ts, h0, q0, x, c, qs), On(us2, m2, 1n, Fe.After(ts), h0, q0, x, c, qs), most, same, eq, h) : Fs.Good(Qr.Steps(q, p, On(us2, m2, 1n, Fe.After(ts), h0, q0, x, c, qs), most))}
  Pu.ask(gr, g2, two, most, p, False{}, On(us, m, 0n, ts, h0, q0, x, c, qs), d, v, w, Fw.stopped.meets(two, most, n, Nil{}, us, m, d, v, 0n, R(ts, h0, q0, x, c, qs), st), ov, v0, bp, an, lo,
    (%Equal.sym(Md.Cfg, Mk.Step(On(us, m, 0n, ts, h0, q0, x, c, qs), most), On(us2, m2, 1n, Fe.After(ts), h0, q0, x, c, qs), eq) : Fw.Tail(g2, two, most, p, True{}, _, d, w);
      k(us2)(m2)(r2)(pd)(g3)))

def with(+two: Nat, +most: U32, +n: Nat, +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, st: Fw.Stopped(two, most, n, Nil{}, us, m, d, v), s: L.Sim(Md.Has.host(most), two, n, False{}, Con{w, Nil{}}, m, v)) -> Fw.Stopped(two, most, n, Con{w, Nil{}}, us, m, d, v):
  (f, a) = st
  (_, r) = a
  (f, (s, r))

# LEMMA: the host gives w
def ask.of(+two: Nat, +most: U32, +n: Nat, +q: Qr.Rule, +h0: List<&2, Word(8n)>, +q0: U32, +x: U32, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +gr: Bool, +g2: Bool, +p: Nat, +ts: Fw.Rs(), +tz: {Sv.Spirv.turn(ts) == 0n : Nat}, +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +e: Fw.Env(two, most, n), +st: Fw.Stopped(two, most, n, Nil{}, us, m, d, v), +v0: S.Control.is(v, 0, 4), g: An.Good(two, most, v, w), s: L.Sim(Md.Has.host(most), two, n, False{}, Con{w, Nil{}}, m, v), +h: Fs.Good(Qr.Steps(q, 1n+p, On(us, m, 0n, ts, h0, q0, x, c, qs), most)),
  k: @+us2: Fw.Vs() -> @+m2: Mm.Buffers -> Fw.Ready(two, most, n, True{}, Nil{}, us2, m2, d, w) -> Fk.Paid(most, m, v, w, m2) -> Fs.Good(Qr.Steps(q, p, On(us2, m2, 1n, Fe.After(ts), h0, q0, x, c, qs), most)) -> Fw.Tail(g2, two, most, p, True{}, On(us2, m2, 1n, Fe.After(ts), h0, q0, x, c, qs), d, w)) -> Fw.Tail(gr, two, most, 1n+p, False{}, On(us, m, 0n, ts, h0, q0, x, c, qs), d, v):
  (_, e1) = e
  (+pl, _) = e1
  (g1, g3) = g
  (+bp, +an) = g1
  (+lo, nu) = g3
  ask.to(two, most, n, q, h0, q0, x, c, qs, gr, g2, p, ts, us, m, d, v, w, st, v0, bp, an, lo, h, k,
    host.of(most, Md.Has.host(most), two, n, d, v, w, v0, bp, {==}, Equal.sym(Bool, Md.Has.host(most), Md.Gives(most), Fk.gives(most, pl)), an, nu)(q)(Nil{})(us)(m)(ts)(tz)(Nil{})({==})(Lt.Inputs(h0, q0, x))(c)(qs)(with(two, most, n, us, m, d, v, w, st, s))(Fw.good.head(q, p, On(us, m, 0n, ts, h0, q0, x, c, qs), most, h)))

# No step more
# ------------
def last(+two: Nat, +most: U32, +gr: Bool, +p: Nat, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +me: F.Meets(two, most, False{}, c, d, v), h: Gc.Alt(Yes(F.Is.end(Mk.Step(c, most))), F.Over(c, 3))) -> Fw.Tail(gr, two, most, 1n+p, False{}, c, d, v):
  Pu.stay(gr, two, most, 1n+p, False{}, c, d, v, me, Inr{({==}, h)})
