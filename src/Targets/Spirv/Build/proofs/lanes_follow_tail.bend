import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/num.bend as Nm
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
  Pu.turn(gr, False{}, two, most, p, waits, On(us, m, 1n, ts, h0, q0, x, c, qs), d, v, d1, u, gs, Fw.ready.meets(two, most, n, waits, Nil{}, us, m, d, v, 1n, R(ts, h0, q0, x, c, qs), rd), tb, Fw.ready.heeds(two, most, n, waits, Nil{}, us, m, d, v, 1n, R(ts, h0, q0, x, c, qs), rd, {==}), tr, fi,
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
  Pu.end(gr, two, most, p, False{}, On(us, m, 0n, ts, h0, q0, x, c, qs), d, v, Fw.stopped.meets(two, most, n, Nil{}, us, m, d, v, 0n, R(ts, h0, q0, x, c, qs), st), ov, {==},
    (%Equal.sym(Md.Cfg, Mk.Step(On(us, m, 0n, ts, h0, q0, x, c, qs), most), On(us2, m2, 1n, Fe.After(ts), h0, q0, x, c, qs), eq) : Fw.Tail(gr, two, most, p, False{}, _, d, v);
      k(us2)(m2)(r2)(ca)(g2)))

# An answer
# ---------
def host.of(+most: U32, +h: Bool, +two: Nat, +n: Nat, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +v0: S.Control.is(v, 0, 4), +bp: N.Break.puts(v, w, two), hh: {Md.Has.host(most) == h : Bool}, gv: {Md.Gives(most) == h : Bool}, an: F.Answers(h, most, v, w), nu: Gc.Alt({Md.Has.host(most) == False{} : Bool}, An.Nums(most, v, w))) -> Fk.Ask.by(Some{0n}, two, most, n, d, v, w):
  match h hh gv an nu:
    case False{} +hh +gv Tuple{Inl{z}, _} _:
      Lr.not.four(Fk.Ask.by(Some{0n}, two, most, n, d, v, w), v, z, v0)
    case False{} +hh +gv Tuple{Inr{Tuple{w4, w5}}, Tuple{t, Tuple{x, _}}} _:
      Fk.ask.none(two, most, n, d, v, w, Some{0n}, gv, hh, v0, bp, w4, w5, (t, x))
    case True{} +hh +gv _ Inl{e}:
      K.ft(Fk.Ask.by(Some{0n}, two, most, n, d, v, w), Equal.trans(Bool, True{}, Md.Has.host(most), False{}, Equal.sym(Bool, Md.Has.host(most), True{}, hh), e))
    case True{} +hh +gv Tuple{_, t} Inr{Tuple{+b, Tuple{+y, Tuple{+r, Tuple{+k, Tuple{Tuple{f, Tuple{v3, v4}}, Tuple{Tuple{pv, pw}, Tuple{Tuple{w4, w5}, Tuple{gg, _}}}}}}}}}:
      Fk.ask.which(two, most, n, d, v, w, gv, hh, v0, bp, b, y, r, k, f, v3, v4, pv, pw, w4, w5, Some{0n}, gg, t)

def ask.to(+two: Nat, +most: U32, +n: Nat, +q: Qr.Rule, +h0: List<&2, Word(8n)>, +q0: U32, +x: U32, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +gr: Bool, +g2: Bool, +p: Nat, +ts: Fw.Rs(), +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +st: Fw.Stopped(two, most, n, Nil{}, us, m, d, v), +v0: S.Control.is(v, 0, 4), +bp: N.Break.puts(v, w, two), +an: F.Puts(Md.Has.host(most), most, v, w), +lo: F.Lots(True{}, most, v, w), +h: Fs.Good(Qr.Steps(q, 1n+p, On(us, m, 0n, ts, h0, q0, x, c, qs), most)),
  k: @+us2: Fw.Vs() -> @+m2: Mm.Buffers -> Fw.Ready(two, most, n, True{}, Nil{}, us2, m2, d, w) -> Fk.Paid(most, m, v, w, m2) -> Fs.Good(Qr.Steps(q, p, On(us2, m2, 1n, Fe.After(ts), h0, q0, x, c, qs), most)) -> Fw.Tail(g2, two, most, p, True{}, On(us2, m2, 1n, Fe.After(ts), h0, q0, x, c, qs), d, w),
  a: K.P2(Fw.Same(q, On(us, m, 0n, ts, h0, q0, x, c, qs), most), K.P2(F.Over(On(us, m, 0n, ts, h0, q0, x, c, qs), 4), Fk.To.paid(two, most, n, Nil{}, m, v, On(us, m, 0n, ts, h0, q0, x, c, qs), Fe.After(ts), Nil{}, Lt.Inputs(h0, q0, x), Con{c, qs}, d, w)))) -> Fw.Tail(gr, two, most, 1n+p, False{}, On(us, m, 0n, ts, h0, q0, x, c, qs), d, v):
  (+same, a1) = a
  (+ov, a2) = a1
  (+us2, a3) = a2
  (+m2, a4) = a3
  (+eq, a5) = a4
  (+r2, +pd) = a5
  +g3 = {Fw.good.next(q, p, On(us, m, 0n, ts, h0, q0, x, c, qs), On(us2, m2, 1n, Fe.After(ts), h0, q0, x, c, qs), most, same, eq, h) : Fs.Good(Qr.Steps(q, p, On(us2, m2, 1n, Fe.After(ts), h0, q0, x, c, qs), most))}
  Pu.ask(gr, g2, two, most, p, False{}, On(us, m, 0n, ts, h0, q0, x, c, qs), d, v, w, Fw.stopped.meets(two, most, n, Nil{}, us, m, d, v, 0n, R(ts, h0, q0, x, c, qs), st), ov, v0, bp, an, lo, (%Equal.sym(Md.Cfg, Mk.Step(On(us, m, 0n, ts, h0, q0, x, c, qs), most), On(us2, m2, 1n, Fe.After(ts), h0, q0, x, c, qs), eq) : F.Fed(most, _, v, w); Fk.fed.of(most, m, v, w, m2, us2, 1n, R(Fe.After(ts), h0, q0, x, c, qs), pd)),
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
    host.of(most, Md.Has.host(most), two, n, d, v, w, v0, bp, {==}, Equal.sym(Bool, Md.Has.host(most), Md.Gives(most), Fk.gives(most, pl)), F.puts.of(Md.Has.host(most), most, v, w, an), nu)(q)(Nil{})(us)(m)(ts)(tz)(Nil{})({==})(Lt.Inputs(h0, q0, x))(c)(qs)(with(two, most, n, us, m, d, v, w, st, s))(Fw.good.head(q, p, On(us, m, 0n, ts, h0, q0, x, c, qs), most, h)))

# No step more
# ------------
def last(+two: Nat, +most: U32, +gr: Bool, +p: Nat, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +me: F.Meets(two, most, False{}, c, d, v), h: Gc.Alt(Yes(F.Is.end(Mk.Step(c, most))), F.Over(c, 3))) -> Fw.Tail(gr, two, most, 1n+p, False{}, c, d, v):
  Pu.stay(gr, two, most, 1n+p, False{}, c, d, v, me, Inr{({==}, h)})

# The steps behind the rounds
# ---------------------------
# any number of turns. lx: Lt.Inputs gives no more pages than the lane has
def any.late(+two: Nat, +most: U32, +n: Nat, +q: Qr.Rule, +h0: List<&2, Word(8n)>, +q0: U32, +x: U32, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +lx: Yes(U32.is_le(x, q0)), +waits: Bool, +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +e: Fw.Env(two, most, n), +rd: Fw.Ready(two, most, n, waits, Nil{}, us, m, d, v), +i: Lt.Inv(Md.Has.host(most), q0, x, waits, m, v), +mk: Off(Mk.Cfg.mark(On(us, m, 1n, Nil{}, h0, q0, x, c, qs))), +h: Fs.Good(Qr.Step(q, On(us, m, 1n, Nil{}, h0, q0, x, c, qs), most)), +pl: Off(Md.Plain(most)), np: K.P2(Fn.Near(two, n, waits, Nil{}, m, v), F.Pages.like(Md.Has.host(most), m, v))) ->
  Td.Any(two, most, n, Nil{}, d, v, q, On(us, m, 1n, Nil{}, h0, q0, x, c, qs), R(Nil{}, h0, q0, x, c, qs), q0, x):
  (+bn, +pk) = np
  Td.any(two, most, n, waits, Nil{}, d, v, q, us, m, R(Nil{}, h0, q0, x, c, qs), q0, x, {==}, e, rd, mk, h, +ws => +m2 => +ru => +fit => +my => Lt.late(two, most, n, waits, Nil{}, F.Full(us, most), m, F.Sees(us, m, R(Nil{}, h0, q0, x, c, qs), most), v, ws, m2, q0, x, h0, c, qs, lx, pl, {==}, bn, zero(two, most, n, waits, us, m, d, v, rd), pk, ru, my, fit, i))

def stay(+two: Nat, +most: U32, +n: Nat, +q0: U32, +x: U32, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, +bg: Lo.Big(m), +v0: S.Control.is(v, 0, 0), i: Lt.Inv(Md.Has.host(most), q0, x, waits, m, v), st: Tc.Stay(m, v, m2, u)) -> Lt.Inv(Md.Has.host(most), q0, x, False{}, m2, u):
  (a, b) = st
  (+a1, +a2) = a
  (+b1, +b2) = b
  Mo.stays(Md.Has.host(most), q0, x, waits, m, v, m2, u, bg, v0, a1, a2, b1, b2, i)

# of the steps with a dispatch that goes on (b = True), and with one that is over
def Goes(b: Bool, +two: Nat, +most: U32, +n: Nat, +q: Qr.Rule, +h0: List<&2, Word(8n)>, +q0: U32, +x: U32, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +p: Nat) -> Type:
  match b:
    case True{}:
      @+waits: Bool -> @+us: Fw.Vs() -> @+m: Mm.Buffers -> @+d: S.Cpu -> @+v: Mm.Buffers -> Fw.Ready(two, most, n, waits, Nil{}, us, m, d, v) -> Lt.Inv(Md.Has.host(most), q0, x, waits, m, v) -> F.Paged(Md.Has.host(most), two, v) -> Fs.Good(Qr.Steps(q, p, On(us, m, 1n, Nil{}, h0, q0, x, c, qs), most)) -> Fw.Tail(False{}, two, most, p, waits, On(us, m, 1n, Nil{}, h0, q0, x, c, qs), d, v)
    case False{}:
      @+ts: Fw.Rs() -> @+tz: {Sv.Spirv.turn(ts) == 0n : Nat} -> @+ta: {Fe.After(ts) == Nil{} : Fw.Rs()} -> @+us: Fw.Vs() -> @+m: Mm.Buffers -> @+d: S.Cpu -> @+v: Mm.Buffers -> Fw.Stopped(two, most, n, Nil{}, us, m, d, v) -> Lt.Inv(Md.Has.host(most), q0, x, False{}, m, v) -> F.Paged(Md.Has.host(most), two, v) -> Fs.Good(Qr.Steps(q, p, On(us, m, 0n, ts, h0, q0, x, c, qs), most)) -> Fw.Tail(False{}, two, most, p, False{}, On(us, m, 0n, ts, h0, q0, x, c, qs), d, v)

def run.if(mk: Bool, +two: Nat, +most: U32, +n: Nat, +q: Qr.Rule, +h0: List<&2, Word(8n)>, +q0: U32, +x: U32, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +lx: Yes(U32.is_le(x, q0)), +e: Fw.Env(two, most, n), +p: Nat, +waits: Bool, +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +rd: Fw.Ready(two, most, n, waits, Nil{}, us, m, d, v), +i: Lt.Inv(Md.Has.host(most), q0, x, waits, m, v), +pg: F.Paged(Md.Has.host(most), two, v), +h: Fs.Good(Qr.Steps(q, 1n+p, On(us, m, 1n, Nil{}, h0, q0, x, c, qs), most)), +em: {Mk.Cfg.mark(On(us, m, 1n, Nil{}, h0, q0, x, c, qs)) == mk : Bool}, +pl: Off(Md.Plain(most)), k: @+b: Bool -> Goes(b, two, most, n, q, h0, q0, x, c, qs, p)) ->
  Fw.Tail(False{}, two, most, 1n+p, waits, On(us, m, 1n, Nil{}, h0, q0, x, c, qs), d, v):
  match mk em:
    case True{} +em:
      mark.of(two, most, n, q, h0, q0, x, c, qs, False{}, p, Nil{}, waits, us, m, d, v, rd, pg, h, {==}, +m2 => +u => st => +s => stay(two, most, n, q0, x, waits, m, v, m2, u, big(two, most, n, waits, m, v, sim(two, most, n, waits, us, m, d, v, rd)), zero(two, most, n, waits, us, m, d, v, rd), i, st),
        +us2 => +m2 => +d1 => +u => r => j => g => o => k(True{})(False{})(us2)(m2)(d1)(u)(r)(j)(g)(o), Tc.cells(two, most, n, waits, Nil{}, d, v, q, us, m, R(Nil{}, h0, q0, x, c, qs), e, rd, em, Fw.good.head(q, p, On(us, m, 1n, Nil{}, h0, q0, x, c, qs), most, h)))
    case False{} +em:
      turn.of(two, most, n, q, h0, q0, x, c, qs, False{}, p, Nil{}, waits, us, m, d, v, rd, pg, h, {==}, +us2 => +m2 => +d1 => +u => r => j => g => o => k(False{})(Nil{})({==})({==})(us2)(m2)(d1)(u)(r)(j)(g)(o),
        any.late(two, most, n, q, h0, q0, x, c, qs, lx, waits, us, m, d, v, e, rd, i, em, Fw.good.head(q, p, On(us, m, 1n, Nil{}, h0, q0, x, c, qs), most, h), pl, Fu.near.of(Md.Has.host(most), two, n, waits, Nil{}, m, v, zero(two, most, n, waits, us, m, d, v, rd), sim(two, most, n, waits, us, m, d, v, rd))))

# The answer
# ----------
def Given(+two: Nat, +most: U32, +n: Nat, +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, w => K.P2(An.Good(two, most, v, w), L.Sim(Md.Has.host(most), two, n, False{}, Con{w, Nil{}}, m, v))>

def given.same(+two: Nat, +most: U32, +n: Nat, +m: Mm.Buffers, +v: Mm.Buffers, s: L.Sim(Md.Has.host(most), two, n, False{}, Nil{}, m, v), h: An.There(two, most, v)) -> Given(two, most, n, m, v):
  (+w, h1) = h
  (g, +e1) = h1
  (w, (g, An.sim.same(Md.Has.host(most), two, n, False{}, m, v, w, e1, s)))

def given.more(+two: Nat, +most: U32, +n: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +p: U32, h: An.Mine(two, most, n, m, v, p)) -> Given(two, most, n, m, v):
  (+w, h1) = h
  (g, h2) = h1
  (_, s) = h2
  (w, (g, s))

def pages.m(+n: Nat, +two: Nat, +m: Mm.Buffers, +v: Mm.Buffers, s: L.Sim(True{}, two, n, False{}, Nil{}, m, v)) -> Sigma<&2, &2, U32, p => F.Pages(m, 1, p)>:
  (_, s1) = s
  (s2, _) = s1
  (s3, _) = s2
  (_, s4) = s3
  (+p, s5) = s4
  (_, s6) = s5
  (_, s7) = s6
  (s8, _) = s7
  (a, _) = s8
  (p, a)

def mine.of(+two: Nat, +most: U32, +n: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +hh: {Md.Has.host(most) == True{} : Bool}, +gv: {Md.Gives(most) == True{} : Bool}, +en: {n == U32.to_nat(1073741824) : Nat}, +f: {Nm.fits(Nu.n32(), Sl.Slice.size(two)) == True{} : Bool}, +bv: Lo.Big(v), +v0: S.Control.is(v, 0, 4), +v3: S.Control.is(v, 3, 1), +v4: S.Control.is(v, 4, Sv.Spirv.control(v, 4)), +pg: F.Paged.at(True{}, v), +s: L.Sim(Md.Has.host(most), two, n, False{}, Nil{}, m, v), p1: Hp.Ex(U32, p => F.Pages(v, 1, p))) -> Sigma<&2, &2, U32, p => An.Mine(two, most, n, m, v, p)>:
  (+p, +pv) = p1
  (p, An.memory(two, most, n, m, v, p, gv, hh, f, bv, v0, v3, v4, pv, en, s, pg, pages.m(n, two, m, v, (%hh : L.Sim(_, two, n, False{}, Nil{}, m, v); s))))

def given.mine(+two: Nat, +most: U32, +n: Nat, +m: Mm.Buffers, +v: Mm.Buffers, h: Sigma<&2, &2, U32, p => An.Mine(two, most, n, m, v, p)>) -> Given(two, most, n, m, v):
  (+p, h1) = h
  given.more(two, most, n, m, v, p, h1)

def first.pages(+v: Mm.Buffers, h: F.Paged.at(True{}, v)) -> Hp.Ex(U32, p => F.Pages(v, 1, p)):
  (a, _) = h
  a

def given.if(h: Bool, +two: Nat, +most: U32, +n: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +hh: {Md.Has.host(most) == h : Bool}, +gv: {Md.Gives(most) == h : Bool}, +en: {n == U32.to_nat(1073741824) : Nat}, +f: {Nm.fits(Nu.n32(), Sl.Slice.size(two)) == True{} : Bool}, +bv: Lo.Big(v), +v0: S.Control.is(v, 0, 4), v3: Gc.Alt(S.Control.is(v, 3, 1), S.Control.is(v, 3, 2)), +v4: S.Control.is(v, 4, Sv.Spirv.control(v, 4)), pg: F.Paged.at(h, v), +s: L.Sim(Md.Has.host(most), two, n, False{}, Nil{}, m, v)) -> Given(two, most, n, m, v):
  match h hh gv v3 pg:
    case False{} +hh +gv _ pg:
      given.same(two, most, n, m, v, s, An.answer(False{}, two, most, v, Sv.Spirv.control(v, 4), hh, gv, bv, v0, Inl{{==}}, v4, f, pg))
    case True{} +hh +gv Inr{v3} pg:
      given.same(two, most, n, m, v, s, An.answer(True{}, two, most, v, Sv.Spirv.control(v, 4), hh, gv, bv, v0, Inr{v3}, v4, f, pg))
    case True{} +hh +gv Inl{+v3} +pg:
      given.mine(two, most, n, m, v, mine.of(two, most, n, m, v, hh, gv, en, f, bv, v0, v3, v4, pg, s, first.pages(v, pg)))

# LEMMA
def given(+two: Nat, +most: U32, +n: Nat, +m: Mm.Buffers, +v: Mm.Buffers, e: Fw.Env(two, most, n), pg: F.Paged(Md.Has.host(most), two, v), +s: L.Sim(Md.Has.host(most), two, n, False{}, Nil{}, m, v), pa: Ws.Pages(v)) -> Given(two, most, n, m, v):
  (_, e1) = e
  (+pl, +en) = e1
  (+f, pg1) = pg
  (+v0, v3) = pa
  +bv = {Ws.big(Md.Has.host(most), two, n, False{}, Nil{}, m, v, s) : Lo.Big(v)}
  given.if(Md.Has.host(most), two, most, n, m, v, {==}, Equal.sym(Bool, Md.Has.host(most), Md.Gives(most), Fk.gives(most, pl)), en, f, bv, v0, v3, Fb.told(v, 4, bv, {==}), pg1, s)

# behind it
def paid.of(+two: Nat, +most: U32, +n: Nat, +q0: U32, +x: U32, +us2: Fw.Vs(), +m: Mm.Buffers, +m2: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +bm: Lo.Big(m), +r: Fw.Ready(two, most, n, True{}, Nil{}, us2, m2, d, w), g: An.Good(two, most, v, w), pd: Fk.Paid(most, m, v, w, m2), i: Lt.Inv(Md.Has.host(most), q0, x, False{}, m, v)) -> Lt.Inv(Md.Has.host(most), q0, x, True{}, m2, w):
  (_, g1) = g
  (_, nu) = g1
  Mo.paid(Md.Has.host(most), most, q0, x, m, v, w, m2, big(two, most, n, True{}, m2, w, sim(two, most, n, True{}, us2, m2, d, w, r)), bm, {==}, nu, pd, i)

def paged.w(+two: Nat, +most: U32, +v: Mm.Buffers, +w: Mm.Buffers, pg: F.Paged(Md.Has.host(most), two, v), g: An.Good(two, most, v, w)) -> F.Paged(Md.Has.host(most), two, w):
  (g1, _) = g
  (+bp, +an) = g1
  Pd.host(Md.Has.host(most), most, two, v, w, pg, bp, F.puts.of(Md.Has.host(most), most, v, w, an))

# the rest behind an end or an answer, where no round is left
def next(+waits: Bool, +two: Nat, +most: U32, +n: Nat, +q: Qr.Rule, +h0: List<&2, Word(8n)>, +q0: U32, +x: U32, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +p: Nat, +ts: Fw.Rs(), +ta: {Fe.After(ts) == Nil{} : Fw.Rs()}, +us2: Fw.Vs(), +m2: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, k: Goes(True{}, two, most, n, q, h0, q0, x, c, qs, p), r: Fw.Ready(two, most, n, waits, Nil{}, us2, m2, d, v), i: Lt.Inv(Md.Has.host(most), q0, x, waits, m2, v), pg: F.Paged(Md.Has.host(most), two, v), h: Fs.Good(Qr.Steps(q, p, On(us2, m2, 1n, Fe.After(ts), h0, q0, x, c, qs), most))) -> Fw.Tail(False{}, two, most, p, waits, On(us2, m2, 1n, Fe.After(ts), h0, q0, x, c, qs), d, v):
  %Equal.sym(Fw.Rs(), Fe.After(ts), Nil{}, ta) : Fw.Tail(False{}, two, most, p, waits, On(us2, m2, 1n, _, h0, q0, x, c, qs), d, v)
  k(waits)(us2)(m2)(d)(v)(r)(i)(pg)(%ta : Fs.Good(Qr.Steps(q, p, On(us2, m2, 1n, _, h0, q0, x, c, qs), most)); h)

def calm(+two: Nat, +most: U32, +n: Nat, +q0: U32, +x: U32, +m: Mm.Buffers, +v: Mm.Buffers, +m2: Mm.Buffers, +bg: Lo.Big(m), +v0: S.Control.is(v, 0, 0), i: Lt.Inv(Md.Has.host(most), q0, x, False{}, m, v), ca: Fe.Calm34(m, m2)) -> Lt.Inv(Md.Has.host(most), q0, x, False{}, m2, v):
  (+a, +b) = ca
  Mo.stays(Md.Has.host(most), q0, x, False{}, m, v, m2, v, bg, v0, a, {==}, b, {==}, i)

def sim0(+two: Nat, +most: U32, +n: Nat, +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, h: Fw.Stopped(two, most, n, Nil{}, us, m, d, v)) -> L.Sim(Md.Has.host(most), two, n, False{}, Nil{}, m, v):
  (_, h1) = h
  (s, _) = h1
  s

def ask.in(+two: Nat, +most: U32, +n: Nat, +q: Qr.Rule, +h0: List<&2, Word(8n)>, +q0: U32, +x: U32, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +e: Fw.Env(two, most, n), +p: Nat, +ts: Fw.Rs(), +tz: {Sv.Spirv.turn(ts) == 0n : Nat}, +ta: {Fe.After(ts) == Nil{} : Fw.Rs()}, +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +st: Fw.Stopped(two, most, n, Nil{}, us, m, d, v), +i: Lt.Inv(Md.Has.host(most), q0, x, False{}, m, v), +pg: F.Paged(Md.Has.host(most), two, v), +h: Fs.Good(Qr.Steps(q, 1n+p, On(us, m, 0n, ts, h0, q0, x, c, qs), most)), +v0: S.Control.is(v, 0, 4), k: Goes(True{}, two, most, n, q, h0, q0, x, c, qs, p), g: Given(two, most, n, m, v)) -> Fw.Tail(False{}, two, most, 1n+p, False{}, On(us, m, 0n, ts, h0, q0, x, c, qs), d, v):
  (+w, g1) = g
  (+g2, sw) = g1
  ask.of(two, most, n, q, h0, q0, x, c, qs, False{}, False{}, p, ts, tz, us, m, d, v, w, e, st, v0, g2, sw, h,
    +us2 => +m2 => +r => pd => o => next(True{}, two, most, n, q, h0, q0, x, c, qs, p, ts, ta, us2, m2, d, w, k, r, paid.of(two, most, n, q0, x, us2, m, m2, d, v, w, big(two, most, n, False{}, m, v, sim0(two, most, n, us, m, d, v, st)), r, g2, pd, i), paged.w(two, most, v, w, pg, g2), o))

def stop.if(+two: Nat, +most: U32, +n: Nat, +q: Qr.Rule, +h0: List<&2, Word(8n)>, +q0: U32, +x: U32, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +e: Fw.Env(two, most, n), +p: Nat, +ts: Fw.Rs(), +tz: {Sv.Spirv.turn(ts) == 0n : Nat}, +ta: {Fe.After(ts) == Nil{} : Fw.Rs()}, +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +st: Fw.Stopped(two, most, n, Nil{}, us, m, d, v), +i: Lt.Inv(Md.Has.host(most), q0, x, False{}, m, v), +pg: F.Paged(Md.Has.host(most), two, v), +h: Fs.Good(Qr.Steps(q, 1n+p, On(us, m, 0n, ts, h0, q0, x, c, qs), most)), k: Goes(True{}, two, most, n, q, h0, q0, x, c, qs, p), w: Ws.What(v, On(us, m, 0n, ts, h0, q0, x, c, qs), most)) -> Fw.Tail(False{}, two, most, 1n+p, False{}, On(us, m, 0n, ts, h0, q0, x, c, qs), d, v):
  match w:
    case Inl{+v0}:
      end.of(two, most, n, q, h0, q0, x, c, qs, False{}, p, ts, us, m, d, v, st, h, +us2 => +m2 => r => ca => o => next(False{}, two, most, n, q, h0, q0, x, c, qs, p, ts, ta, us2, m2, d, v, k, r, calm(two, most, n, q0, x, m, v, m2, big(two, most, n, False{}, m, v, sim0(two, most, n, us, m, d, v, st)), v0, i, ca), pg, o),
        Fe.stopped(q, two, most, n, Nil{}, us, d, m, v, ts, tz, Nil{}, Lt.Inputs(h0, q0, x), Con{c, qs}, e, v0, st, Fw.good.head(q, p, On(us, m, 0n, ts, h0, q0, x, c, qs), most, h)))
    case Inr{Inl{+pa}}:
      ask.in(two, most, n, q, h0, q0, x, c, qs, e, p, ts, tz, ta, us, m, d, v, st, i, pg, h, K.p2.fst(S.Control.is(v, 0, 4), Gc.Alt(S.Control.is(v, 3, 1), S.Control.is(v, 3, 2)), pa), k, given(two, most, n, m, v, e, pg, sim0(two, most, n, us, m, d, v, st), pa))
    case Inr{Inr{l}}:
      last(two, most, False{}, p, On(us, m, 0n, ts, h0, q0, x, c, qs), d, v, Fw.stopped.meets(two, most, n, Nil{}, us, m, d, v, 0n, R(ts, h0, q0, x, c, qs), st), l)

# LEMMA
def go(p: Nat, +b: Bool, +two: Nat, +most: U32, +n: Nat, +q: Qr.Rule, +h0: List<&2, Word(8n)>, +q0: U32, +x: U32, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +lg: Se.Long(h0), +lx: Yes(U32.is_le(x, q0)), +e: Fw.Env(two, most, n), +pl: Off(Md.Plain(most))) -> Goes(b, two, most, n, q, h0, q0, x, c, qs, p):
  match p b:
    case 0n True{}:
      +waits => +us => +m => +d => +v => rd => _ => _ => _ => Pu.stay(False{}, two, most, 0n, waits, On(us, m, 1n, Nil{}, h0, q0, x, c, qs), d, v, Fw.ready.meets(two, most, n, waits, Nil{}, us, m, d, v, 1n, R(Nil{}, h0, q0, x, c, qs), rd), Inl{{==}})
    case 0n False{}:
      +ts => +tz => +ta => +us => +m => +d => +v => st => _ => _ => _ => Pu.stay(False{}, two, most, 0n, False{}, On(us, m, 0n, ts, h0, q0, x, c, qs), d, v, Fw.stopped.meets(two, most, n, Nil{}, us, m, d, v, 0n, R(ts, h0, q0, x, c, qs), st), Inl{{==}})
    case 1n++p True{}:
      +waits => +us => +m => +d => +v => +rd => +i => +pg => +h => run.if(Mk.Cfg.mark(On(us, m, 1n, Nil{}, h0, q0, x, c, qs)), two, most, n, q, h0, q0, x, c, qs, lx, e, p, waits, us, m, d, v, rd, i, pg, h, {==}, pl, +b => go(p, b, two, most, n, q, h0, q0, x, c, qs, lg, lx, e, pl))
    case 1n++p False{}:
      +ts => +tz => +ta => +us => +m => +d => +v => +st => +i => +pg => +h => stop.if(two, most, n, q, h0, q0, x, c, qs, e, p, ts, tz, ta, us, m, d, v, st, i, pg, h, go(p, True{}, two, most, n, q, h0, q0, x, c, qs, lg, lx, e, pl), Ws.which(q, two, most, n, Nil{}, us, d, m, v, ts, Nil{}, h0, Con{Lt.Bytes.of(U32.to_nat(q0)), Lt.Rows.of(U32.to_nat(x))}, Con{c, qs}, lg, st, Fw.good.head(q, p, On(us, m, 0n, ts, h0, q0, x, c, qs), most, h)))
