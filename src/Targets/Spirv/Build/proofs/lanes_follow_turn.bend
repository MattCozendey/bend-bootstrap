# LAW, found: a turn of a lane beside the step of the model
# =========================================================
#
# Turn.law of ./lanes_follow_way.bend. The model makes a plain turn (./lanes_follow_plain.bend), the rule says that it sees the right pages (./lanes_follow_take.bend), and then the lane makes the same turn (./lanes_follow_host.bend)
# from the variables of the model. What the lane does does not depend on the other variables (Tr.turn.all), so this is the turn that it made.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/may_memory.bend as Mz
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/group_turn.bend as Gv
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
import ./lanes_follow_run.bend as Fr
import ./lanes_follow_near.bend as Fn
import ./lanes_follow_hat.bend as Fh
import ./lanes_follow_blind.bend as Fb
import ./lanes_follow_take.bend as Ft
import ./lanes_follow_host.bend as Fo
import ./lanes_follow_plain.bend as Fp

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# The step of the model
# ---------------------

def Good(c: Md.Cfg) -> Data:
  Fw.Good(c)

# the variables behind the step
def Last(short: Bool, +ws: Tr.Vs()) -> Tr.Vs():
  match short:
    case True{}:
      Me.With(U32, ws, Ma.Run(), 0, 0)
    case False{}:
      ws

def shut(short: Bool, +ws: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest) -> {Su.Shut(short, Md.Cfg.on{ws, m, b, r}) == Md.Cfg.on{Last(short, ws), m, b, r} : Md.Cfg}:
  match short:
    case True{}:
      {==}
    case False{}:
      {==}

def shut.good(short: Bool, c: Md.Cfg, h: Good(Su.Shut(short, c))) -> Good(c):
  match short c:
    case False{} _:
      h
    case True{} Md.Cfg.bad{}:
      h
    case True{} Md.Cfg.on{_, _, _, _}:
      {==}
    case True{} Md.Cfg.end{_}:
      {==}

def Ran(+e: R.End()) -> Data:
  Sigma<&2, &2, Tr.Vs(), ws => Sigma<&2, &2, Mm.Buffers, m => {e == Some{Me.St{ws, m}} : R.End()}>>

def ran(e: R.End(), +r: Md.Rest, h: Good(Md.On(e, 0n, r))) -> Ran(e):
  match e:
    case None{}:
      K.ft(Ran(None{}), h)
    case Some{Me.St{+ws, +m}}:
      (ws, (m, {==}))

def if.ran(ok: Bool, +e: R.End(), +r: Md.Rest, h: Good(Su.Turn.if(ok, Md.On(e, 0n, r)))) -> K.P2(Yes(ok), Ran(e)):
  match ok:
    case True{}:
      ({==}, ran(e, r, h))
    case False{}:
      K.ft(K.P2(Yes(False{}), Ran(e)), h)

def Fits(+vs: Tr.Vs(), +m: Mm.Buffers, +z: Mm.Buffers, +r: Md.Rest, +most: U32) -> Bool:
  Su.Turn.fits(vs, m, z, most) && Su.Turn.may(vs, z, r)

# the turn of the model that is no bad one
def Steps1(+us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32) -> Data:
  K.P2(Yes(Fits(F.Full(us, most), m, F.Sees(us, m, r, most), r, most)), Ran(R.Run(Ma.Turn(), 0, 0, F.Full(us, most), F.Sees(us, m, r, most))))

def one(+us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32, +h1: S.Vars.has(us, Ma.Run(), 1)) -> {Su.Step(Md.Cfg.on{us, m, 1n, r}, most) == Su.Turns.on(Su.Short(us, most), F.Full(us, most), m, 1n, r, most) : Md.Cfg}:
  %Equal.sym(Mu(), Me.At(U32, us, 0, 0), Some{1}, h1) : {Su.Step.on(_, us, m, 1n, r, most) == Su.Turns.on(Su.Short(us, most), F.Full(us, most), m, 1n, r, most) : Md.Cfg}
  {==}

def steps.one(+us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32, +h1: S.Vars.has(us, Ma.Run(), 1), h: Good(Su.Step(Md.Cfg.on{us, m, 1n, r}, most))) -> Steps1(us, m, r, most):
  if.ran(Fits(F.Full(us, most), m, F.Sees(us, m, r, most), r, most), R.Run(Ma.Turn(), 0, 0, F.Full(us, most), F.Sees(us, m, r, most)), r,
    shut.good(Su.Short(us, most), Su.Turn.on(F.Full(us, most), m, F.Sees(us, m, r, most), 1n, r, most), (%one(us, m, r, most, h1) : Good(_); h)))

def step.eq(+us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32, +h1: S.Vars.has(us, Ma.Run(), 1), +ok: Yes(Fits(F.Full(us, most), m, F.Sees(us, m, r, most), r, most)), +ws: Tr.Vs(), +m2: Mm.Buffers, +run: {R.Run(Ma.Turn(), 0, 0, F.Full(us, most), F.Sees(us, m, r, most)) == Some{Me.St{ws, m2}} : R.End()}) ->
  {Su.Step(Md.Cfg.on{us, m, 1n, r}, most) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, 0n, r}) : Md.Cfg}:
  Equal.trans(Md.Cfg, Su.Step(Md.Cfg.on{us, m, 1n, r}, most), Su.Turns.on(Su.Short(us, most), F.Full(us, most), m, 1n, r, most), Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, 0n, r}), one(us, m, r, most, h1),
    (%Equal.sym(Bool, Fits(F.Full(us, most), m, F.Sees(us, m, r, most), r, most), True{}, ok) : {Su.Shut(Su.Short(us, most), Su.Turn.if(_, Md.On(R.Run(Ma.Turn(), 0, 0, F.Full(us, most), F.Sees(us, m, r, most)), 0n, r))) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, 0n, r}) : Md.Cfg};
      (%Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, F.Full(us, most), F.Sees(us, m, r, most)), Some{Me.St{ws, m2}}, run) : {Su.Shut(Su.Short(us, most), Su.Turn.if(True{}, Md.On(_, 0n, r))) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, 0n, r}) : Md.Cfg}; {==})))

# What the rule asks of the place
# -------------------------------

def guard.both(+q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32, +d: Md.Cfg, +h1: S.Vars.has(us, Ma.Run(), 1), h: Yes(Qr.Guard(q, Md.Cfg.on{us, m, 1n, r}, d, most))) ->
  Yes((Mk.Sure.of(F.Sees(us, m, r, most), Mk.Two.of(F.Full(us, most)), Me.At(U32, F.Full(us, most), Ma.Pc(), 0)) && Qr.Mem.may(q, F.Full(us, most), F.Sees(us, m, r, most))) && Qr.Owns(F.Full(us, most), F.Sees(us, m, r, most))):
  +vs = F.Full(us, most)
  +z = F.Sees(us, m, r, most)
  +k = {(%h1 : Yes(Qr.Run.fine(_, Qr.Asks.fine(us, m), Qr.Vars.may(q, Mk.Chosen(us, m, r), vs, z), q, d)); h) : Yes(Qr.Vars.may(q, Mk.Chosen(us, m, r), vs, z) && Qr.Cfg.fine(q, d))}
  +k2 = {K.and.l(Qr.Vars.may(q, Mk.Chosen(us, m, r), vs, z), Qr.Cfg.fine(q, d), k) : Yes(Qr.Vars.may(q, Mk.Chosen(us, m, r), vs, z))}
  K.and.r(Bool.not(Mk.Vars.mark(vs, z) && Mk.Chosen(us, m, r)), (Mk.Sure.of(z, Mk.Two.of(vs), Me.At(U32, vs, Ma.Pc(), 0)) && Qr.Mem.may(q, vs, z)) && Qr.Owns(vs, z), k2)

def guard.may(+q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32, +d: Md.Cfg, +h1: S.Vars.has(us, Ma.Run(), 1), h: Yes(Qr.Guard(q, Md.Cfg.on{us, m, 1n, r}, d, most))) -> Yes(Mk.Sure.of(F.Sees(us, m, r, most), Mk.Two.of(F.Full(us, most)), Me.At(U32, F.Full(us, most), Ma.Pc(), 0))):
  +vs = F.Full(us, most)
  +z = F.Sees(us, m, r, most)
  K.and.l(Mk.Sure.of(z, Mk.Two.of(vs), Me.At(U32, vs, Ma.Pc(), 0)), Qr.Mem.may(q, vs, z), K.and.l(Mk.Sure.of(z, Mk.Two.of(vs), Me.At(U32, vs, Ma.Pc(), 0)) && Qr.Mem.may(q, vs, z), Qr.Owns(vs, z), guard.both(q, us, m, r, most, d, h1, h)))

# LEMMA: the turn goes to no function, or it is deep, or the machine ends there, or the rule lets it
def guard.hops(+q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32, +d: Md.Cfg, +h1: S.Vars.has(us, Ma.Run(), 1), h: Yes(Qr.Guard(q, Md.Cfg.on{us, m, 1n, r}, d, most))) -> Yes(Qr.Hop.may(q, F.Full(us, most), F.Sees(us, m, r, most))):
  +vs = F.Full(us, most)
  +z = F.Sees(us, m, r, most)
  K.and.r(Mz.Touches.may(Qr.Rule.zo(q), T.Code.touches(Ma.Turn(), 0, 0, 0, vs, z)), Qr.Hop.may(q, vs, z), K.and.r(Mk.Sure.of(z, Mk.Two.of(vs), Me.At(U32, vs, Ma.Pc(), 0)), Qr.Mem.may(q, vs, z), K.and.l(Mk.Sure.of(z, Mk.Two.of(vs), Me.At(U32, vs, Ma.Pc(), 0)) && Qr.Mem.may(q, vs, z), Qr.Owns(vs, z), guard.both(q, us, m, r, most, d, h1, h))))

def guard.owns(+q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32, +d: Md.Cfg, +h1: S.Vars.has(us, Ma.Run(), 1), h: Yes(Qr.Guard(q, Md.Cfg.on{us, m, 1n, r}, d, most))) -> Yes(Qr.Owns(F.Full(us, most), F.Sees(us, m, r, most))):
  +vs = F.Full(us, most)
  +z = F.Sees(us, m, r, most)
  K.and.r(Mk.Sure.of(z, Mk.Two.of(vs), Me.At(U32, vs, Ma.Pc(), 0)) && Qr.Mem.may(q, vs, z), Qr.Owns(vs, z), guard.both(q, us, m, r, most, d, h1, h))

def guard.counts(+q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32, +d: Md.Cfg, +h1: S.Vars.has(us, Ma.Run(), 1), h: Yes(Qr.Guard(q, Md.Cfg.on{us, m, 1n, r}, d, most))) -> Yes(Qr.Counts(F.Full(us, most), F.Sees(us, m, r, most))):
  +vs = F.Full(us, most)
  +z = F.Sees(us, m, r, most)
  K.and.l(Qr.Counts(vs, z), Ls.Touches.may(Su.Turn.two(vs), F.Turn.touches(vs, z)), guard.owns(q, us, m, r, most, d, h1, h))

def guard.own(+q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32, +d: Md.Cfg, +h1: S.Vars.has(us, Ma.Run(), 1), h: Yes(Qr.Guard(q, Md.Cfg.on{us, m, 1n, r}, d, most))) -> Yes(Ls.Touches.may(Su.Turn.two(F.Full(us, most)), F.Turn.touches(F.Full(us, most), F.Sees(us, m, r, most)))):
  +vs = F.Full(us, most)
  +z = F.Sees(us, m, r, most)
  K.and.r(Qr.Counts(vs, z), Ls.Touches.may(Su.Turn.two(vs), F.Turn.touches(vs, z)), guard.owns(q, us, m, r, most, d, h1, h))

# The variables
# -------------

def full.from(s: Bool, +two: Nat, +us: Tr.Vs(), +d: S.Cpu, f: Tr.From(two, us, d)) -> Tr.From(two, Su.Full(s, us), d):
  match s:
    case True{}:
      Fr.from.with(two, us, d, Ma.Left(), 1, {==}, {==}, {==}, {==}, {==}, {==}, f)
    case False{}:
      f

def full.next(s: Bool, +us: Tr.Vs(), +x: U32, h: S.Vars.has(us, Ma.Next(), x)) -> S.Vars.has(Su.Full(s, us), Ma.Next(), x):
  match s:
    case True{}:
      Fr.has.with(us, Ma.Left(), Ma.Next(), 1, x, {==}, h)
    case False{}:
      h

def last.from(s: Bool, +two: Nat, +ws: Tr.Vs(), +d: S.Cpu, f: Tr.From(two, ws, d)) -> Tr.From(two, Last(s, ws), d):
  match s:
    case True{}:
      Fr.from.with(two, ws, d, Ma.Run(), 0, {==}, {==}, {==}, {==}, {==}, {==}, f)
    case False{}:
      f

def no.first(x: Gv.Vars()) -> Bool:
  match x:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def run.with(ws: Tr.Vs(), h: Gv.Full(ws)) -> S.Vars.has(Me.With(U32, ws, Ma.Run(), 0, 0), Ma.Run(), 0):
  match ws:
    case Nil{}:
      K.ff(S.Vars.has(Me.With(U32, Nil{}, Ma.Run(), 0, 0), Ma.Run(), 0), Equal.cong(Gv.Vars(), Bool, x => no.first(x), Nil{}, Gv.First(), h))
    case Con{_, _}:
      {==}

def last.run(s: Bool, +us: Tr.Vs(), +z: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +h0: S.Vars.has(us, Ma.Left(), 0), fw: Gv.Full(ws), run: {R.Run(Ma.Turn(), 0, 0, Su.Full(s, us), z) == Some{Me.St{ws, m2}} : R.End()}) -> S.Vars.has(Last(s, ws), Ma.Run(), 0):
  match s:
    case True{}:
      run.with(ws, fw)
    case False{}:
      Fr.run.stops(us, z, Me.St{ws, m2}, h0, run)

def two.val(+two: Nat, +us: Tr.Vs(), h: S.Vars.has(us, Ma.Two(), Gr.U(two))) -> {Su.Turn.two(us) == Gr.U(two) : U32}:
  %Equal.sym(Mu(), Me.At(U32, us, Ma.Two(), 0), Some{Gr.U(two)}, h) : {Maybe.default(&2, U32, _, 0) == Gr.U(two) : U32}
  {==}

def from.two(+two: Nat, +us: Tr.Vs(), +d: S.Cpu, f: Tr.From(two, us, d)) -> S.Vars.has(us, Ma.Two(), Gr.U(two)):
  (_, f1) = f
  (_, t) = f1
  t

# the turn of the lane that the model follows is the one that it made
def same.end(+us: Tr.Vs(), +v: Mm.Buffers, +ws: Tr.Vs(), +y: Mm.Buffers, +xs: Tr.Vs(), +u: Mm.Buffers, +d1: S.Cpu, +c: S.Vars.cpu(xs, d1), +r: {R.Run(Ma.Turn(), 0, 0, us, v) == Some{Me.St{ws, y}} : R.End()}, h: Ts.Same(Tr.More(), R.Run(Ma.Turn(), 0, 0, us, v), Me.St{xs, u})) -> K.P2({y == u : Mm.Buffers}, S.Vars.cpu(ws, d1)):
  match h:
    case Tuple{+zs, Tuple{+g, Tuple{+q, _}}}:
      +e = {K.some.inj(Me.St, Me.St{zs, u}, Me.St{ws, y}, Equal.trans(R.End(), Some{Me.St{zs, u}}, R.Run(Ma.Turn(), 0, 0, us, v), Some{Me.St{ws, y}}, Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, us, v), Some{Me.St{zs, u}}, g), r)) : {Me.St{zs, u} == Me.St{ws, y} : Me.St}}
      +ez = {Equal.cong(Me.St, Tr.Vs(), s => Tr.St.vars(s), Me.St{zs, u}, Me.St{ws, y}, e) : {zs == ws : Tr.Vs()}}
      (Equal.sym(Mm.Buffers, u, y, Equal.cong(Me.St, Mm.Buffers, s => Tr.St.bufs(s), Me.St{zs, u}, Me.St{ws, y}, e)), (%ez : S.Vars.cpu(_, d1); Tr.cpu.move(xs, zs, d1, u, q, c)))

# The likeness
# ------------

def near.of(+host: Bool, +two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +m: Mm.Buffers, +v: Mm.Buffers, +v0: S.Control.is(v, 0, 0), +s: L.Sim(host, two, n, waits, hs, m, v)) -> K.P2(Fn.Near(two, n, waits, hs, m, v), F.Pages.like(host, m, v)):
  (a, s1) = s
  (b, s2) = s1
  (pg, _) = b
  (mt, fx) = s2
  (((%Lr.asked.is(v, 0, v0) : L.Words(two, _, waits, m, v); a), (mt, (fx, (Fe.status(host, two, n, waits, hs, m, v, 0, s, v0), v0)))), pg)

# LAW
# ---

# what the rule gives
def rule.of(+two: Nat, +most: U32, +waits: Bool, +us: Tr.Vs(), +m: Mm.Buffers, +z: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +g: Word(16n), +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +t: S.Vars.has(us, Ma.Two(), Gr.U(two)), +nx: S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)), +run: Fb.Turned(us, z, ws, m2), +ok: Yes(Fits(us, m, z, Ft.Rest(g, False{}, ts, gs, xs, x, qs), most)), lo: Yes(Ls.Touches.may(Su.Turn.two(us), F.Turn.touches(us, z)))) ->
  K.P2(Fo.Rule(two, most, waits, us, z, ws, m2), Yes(Su.Turn.told(us, m, z, most))):
  +r = Ft.Rest(g, False{}, ts, gs, xs, x, qs)
  +fi = {K.and.l(Su.Turn.fits(us, m, z, most), Su.Turn.may(us, z, r), ok) : Yes(Su.Turn.told(us, m, z, most) && Su.Turn.counts(us, z, most))}
  +ma = {K.and.r(Su.Turn.fits(us, m, z, most), Su.Turn.may(us, z, r), ok) : Yes(Su.Turn.may(us, z, r))}
  (((%two.val(two, us, t) : Yes(Ls.Touches.may(_, F.Turn.touches(us, z))); lo), (run, (Ft.reads(waits, us, two, z, g, False{}, ts, gs, xs, x, qs, two.val(two, us, t), nx, ma), K.and.r(Su.Turn.told(us, m, z, most), Su.Turn.counts(us, z, most), fi)))),
    K.and.l(Su.Turn.told(us, m, z, most), Su.Turn.counts(us, z, most), fi))

def done(+vs: Tr.Vs(), +two: Nat, +most: U32, +n: Nat, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +q: Qr.Rule, +hs: L.Hs(), +us: Tr.Vs(), +m: Mm.Buffers, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +ws: Tr.Vs(), +m2: Mm.Buffers, +y: Mm.Buffers, +same: Fw.Same(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), +eq: {Mk.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, 0n, Fo.Round(vs, v, ts, gs, xs, x, qs)}) : Md.Cfg}, +f1: Tr.From(two, F.Full(us, most), d), +v0: S.Control.is(v, 0, 0), +mv: N.Turn.may(two, F.Full(us, most), v), +mz: N.Turn.may(two, F.Full(us, most), F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most)), +run: Fb.Turned(F.Full(us, most), F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most), ws, m2), +left: S.Vars.has(us, Ma.Left(), 0),
  +z0: S.Control.is(F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most), 0, 0), +ry: Fb.Turned(F.Full(us, most), v, ws, y), +t: {F.Turn.touches(F.Full(us, most), v) == F.Turn.touches(F.Full(us, most), F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most)) : T.Touches()}, +sm: L.Sim(Md.Has.host(most), two, n, False{}, hs, m2, y), +sg: F.Sights(two, most, F.Full(us, most), F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most), v), e: K.P2({y == u : Mm.Buffers}, S.Vars.cpu(ws, d1))) -> K.P2(Fw.Same(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), K.P2(F.Turn.both(two, most, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, d, v, d1, u), Fw.To.stopped(two, most, n, hs, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, Con{Fw.Rd(Fh.Half(Fb.Goal(vs, v)), False{}), ts}, gs, xs, Con{x, qs}, d1, u))):
  (+ey, +c1) = e
  +fw = {Fr.from(two, F.Full(us, most), F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most), ws, m2, d, d1, f1, c1, run) : Tr.From(two, ws, d1)}
  (same, ((us, (m, (0n, (Fo.Round(vs, v, ts, gs, xs, x, qs), (ws, (m2, (({==}, eq), ((f1, c1), ((((z0, mz), run), ((v0, mv), (%ey : Fb.Turned(F.Full(us, most), v, ws, _); ry))), (sg, t)))))))))),
    (Last(Su.Short(us, most), ws), (m2, (Equal.trans(Md.Cfg, Mk.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, 0n, Fo.Round(vs, v, ts, gs, xs, x, qs)}), Md.Cfg.on{Last(Su.Short(us, most), ws), m2, 0n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, eq, shut(Su.Short(us, most), ws, m2, 0n, Fo.Round(vs, v, ts, gs, xs, x, qs))),
      (last.from(Su.Short(us, most), two, ws, d1, fw), ((%ey : L.Sim(Md.Has.host(most), two, n, False{}, hs, m2, _); sm), last.run(Su.Short(us, most), us, F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most), ws, m2, left, Fb.full.of(two, ws, d1, fw), run))))))))

def out(+vs: Tr.Vs(), +two: Nat, +most: U32, +n: Nat, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +q: Qr.Rule, +hs: L.Hs(), +us: Tr.Vs(), +m: Mm.Buffers, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +xs0: Tr.Vs(), +ws: Tr.Vs(), +m2: Mm.Buffers, +f0: Tr.From(two, vs, d), +run0: Fb.Turned(vs, v, xs0, u), +c0: S.Vars.cpu(xs0, d1), +same: Fw.Same(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), +eq: {Mk.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, 0n, Fo.Round(vs, v, ts, gs, xs, x, qs)}) : Md.Cfg}, +f1: Tr.From(two, F.Full(us, most), d), +v0: S.Control.is(v, 0, 0), +mv: N.Turn.may(two, F.Full(us, most), v), +mz: N.Turn.may(two, F.Full(us, most), F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most)), +run: Fb.Turned(F.Full(us, most), F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most), ws, m2), +left: S.Vars.has(us, Ma.Left(), 0),
  o: Fo.Out(Md.Has.host(most), two, most, n, hs, F.Full(us, most), F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most), v, ws, m2)) -> K.P2(Fw.Same(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), K.P2(F.Turn.both(two, most, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, d, v, d1, u), Fw.To.stopped(two, most, n, hs, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, Con{Fw.Rd(Fh.Half(Fb.Goal(vs, v)), False{}), ts}, gs, xs, Con{x, qs}, d1, u))):
  (+z0, o1) = o
  (+y, o2) = o1
  (+ry, o3) = o2
  (+t, o4) = o3
  (+sm, +sg) = o4
  done(vs, two, most, n, waits, d, v, d1, u, q, hs, us, m, ts, gs, xs, x, qs, ws, m2, y, same, eq, f1, v0, mv, mz, run, left, z0, ry, t, sm, sg, same.end(F.Full(us, most), v, ws, y, xs0, u, d1, c0, ry, Tr.turn.all(vs, F.Full(us, most), v, Me.St{xs0, u}, Fb.agree(two, vs, F.Full(us, most), d, f0, f1), Fb.full.of(two, vs, d, f0), Fb.full.of(two, F.Full(us, most), d, f1), run0)))

def ruled(+vs: Tr.Vs(), +two: Nat, +most: U32, +n: Nat, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +q: Qr.Rule, +hs: L.Hs(), +us: Tr.Vs(), +m: Mm.Buffers, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +xs0: Tr.Vs(), +ws: Tr.Vs(), +m2: Mm.Buffers, +f0: Tr.From(two, vs, d), +run0: Fb.Turned(vs, v, xs0, u), +c0: S.Vars.cpu(xs0, d1), +same: Fw.Same(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), +eq: {Mk.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, 0n, Fo.Round(vs, v, ts, gs, xs, x, qs)}) : Md.Cfg}, +f1: Tr.From(two, F.Full(us, most), d), +v0: S.Control.is(v, 0, 0), +mv: N.Turn.may(two, F.Full(us, most), v), +mz: N.Turn.may(two, F.Full(us, most), F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most)), +run: Fb.Turned(F.Full(us, most), F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most), ws, m2), +left: S.Vars.has(us, Ma.Left(), 0),
  +pl: Off(Md.Plain(most)), nr: K.P2(Fn.Near(two, n, waits, hs, m, v), F.Pages.like(Md.Has.host(most), m, v)), ru: K.P2(Fo.Rule(two, most, waits, F.Full(us, most), F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most), ws, m2), Yes(Su.Turn.told(F.Full(us, most), m, F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most), most)))) -> K.P2(Fw.Same(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), K.P2(F.Turn.both(two, most, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, d, v, d1, u), Fw.To.stopped(two, most, n, hs, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, Con{Fw.Rd(Fh.Half(Fb.Goal(vs, v)), False{}), ts}, gs, xs, Con{x, qs}, d1, u))):
  (bn, pg) = nr
  (rl, td) = ru
  out(vs, two, most, n, waits, d, v, d1, u, q, hs, us, m, ts, gs, xs, x, qs, xs0, ws, m2, f0, run0, c0, same, eq, f1, v0, mv, mz, run, left, Fo.host(two, most, n, waits, hs, vs, F.Full(us, most), d, f0, f1, m, F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most), v, ws, m2, ts, gs, xs, x, qs, pl, {==}, bn, v0, pg, rl, td))

def stepped(+vs: Tr.Vs(), +two: Nat, +most: U32, +n: Nat, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +q: Qr.Rule, +hs: L.Hs(), +us: Tr.Vs(), +m: Mm.Buffers, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +xs0: Tr.Vs(), +f0: Tr.From(two, vs, d), +run0: Fb.Turned(vs, v, xs0, u), +c0: S.Vars.cpu(xs0, d1), +same: Fw.Same(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), +pe: {Mk.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most) == Su.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most) : Md.Cfg}, +f1: Tr.From(two, F.Full(us, most), d), +v0: S.Control.is(v, 0, 0), +mv: N.Turn.may(two, F.Full(us, most), v), +mz: N.Turn.may(two, F.Full(us, most), F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most)), lo: Yes(Ls.Touches.may(Su.Turn.two(F.Full(us, most)), F.Turn.touches(F.Full(us, most), F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most)))), +h1: S.Vars.has(us, Ma.Run(), 1), +left: S.Vars.has(us, Ma.Left(), 0), +next: S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)),
  +pl: Off(Md.Plain(most)), +s: L.Sim(Md.Has.host(most), two, n, waits, hs, m, v), st: Steps1(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most)) -> K.P2(Fw.Same(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), K.P2(F.Turn.both(two, most, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, d, v, d1, u), Fw.To.stopped(two, most, n, hs, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, Con{Fw.Rd(Fh.Half(Fb.Goal(vs, v)), False{}), ts}, gs, xs, Con{x, qs}, d1, u))):
  (+ok, st1) = st
  (+ws, st2) = st1
  (+m2, +run) = st2
  ruled(vs, two, most, n, waits, d, v, d1, u, q, hs, us, m, ts, gs, xs, x, qs, xs0, ws, m2, f0, run0, c0, same, Equal.trans(Md.Cfg, Mk.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), Su.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, 0n, Fo.Round(vs, v, ts, gs, xs, x, qs)}), pe, step.eq(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most, h1, ok, ws, m2, run)), f1, v0, mv, mz, run, left, pl, near.of(Md.Has.host(most), two, n, waits, hs, m, v, v0, s),
    rule.of(two, most, waits, F.Full(us, most), m, F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most), ws, m2, Fh.Half(Fb.Goal(vs, v)), ts, gs, xs, x, qs, from.two(two, F.Full(us, most), d, f1), full.next(Su.Short(us, most), us, Bool.pick(U32, waits, 0, 1), next), run, ok, lo))

def marked(+vs: Tr.Vs(), +two: Nat, +most: U32, +n: Nat, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +q: Qr.Rule, +hs: L.Hs(), +us: Tr.Vs(), +m: Mm.Buffers, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +xs0: Tr.Vs(), +fi: {U32.to_nat(Gr.U(two)) == two : Nat}, +pl: Off(Md.Plain(most)), +f0: Tr.From(two, vs, d), +run0: Fb.Turned(vs, v, xs0, u), +c0: S.Vars.cpu(xs0, d1), +v0: S.Control.is(v, 0, 0), +my: N.Turn.may(two, vs, v), +f: Tr.From(two, us, d), +s: L.Sim(Md.Has.host(most), two, n, waits, hs, m, v), +h1: S.Vars.has(us, Ma.Run(), 1), +left: S.Vars.has(us, Ma.Left(), 0), +next: S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)),
  +h: Good(Qr.Step(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most)), +mk: Off(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}))) -> K.P2(Fw.Same(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), K.P2(F.Turn.both(two, most, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, d, v, d1, u), Fw.To.stopped(two, most, n, hs, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, Con{Fw.Rd(Fh.Half(Fb.Goal(vs, v)), False{}), ts}, gs, xs, Con{x, qs}, d1, u))):
  +f1 = {full.from(Su.Short(us, most), two, us, d, f) : Tr.From(two, F.Full(us, most), d)}
  +same = {Fs.same(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most, h) : Fw.Same(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most)}
  +pe = {Fs.plain(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most, mk) : {Mk.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most) == Su.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most) : Md.Cfg}}
  stepped(vs, two, most, n, waits, d, v, d1, u, q, hs, us, m, ts, gs, xs, x, qs, xs0, f0, run0, c0, same, pe, f1, v0, Fp.may.move(two, vs, F.Full(us, most), v, Fb.agree(two, vs, F.Full(us, most), d, f0, f1), my),
    Fp.may.of(two, F.Full(us, most), F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most), Fp.two.is(two, F.Full(us, most), fi, from.two(two, F.Full(us, most), d, f1)), guard.may(q, us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most, Su.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), h1, Fs.guard(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most, mk, h))), guard.own(q, us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most, Su.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), h1, Fs.guard(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most, mk, h)), h1, left, next, pl, s, steps.one(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most, h1, (%pe : Good(_); (%same : Good(_); h))))

def words.of(+host: Bool, +two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +m: Mm.Buffers, +v: Mm.Buffers, s: L.Sim(host, two, n, waits, hs, m, v)) -> L.Words(two, F.Asked(v), waits, m, v):
  (a, _) = s
  a

def code.of(+two: Nat, +n: Nat, +m: Mm.Buffers, +v: Mm.Buffers, h: L.Fixed(two, n, m, v)) -> {Mm.Buffers.at(m, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}:
  (_, h1) = h
  (a, _) = h1
  a

def ready(+vs: Tr.Vs(), +two: Nat, +most: U32, +n: Nat, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +q: Qr.Rule, +hs: L.Hs(), +us: Tr.Vs(), +m: Mm.Buffers, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +xs0: Tr.Vs(), +fi: {U32.to_nat(Gr.U(two)) == two : Nat}, +pl: Off(Md.Plain(most)), +f0: Tr.From(two, vs, d), +run0: Fb.Turned(vs, v, xs0, u), +c0: S.Vars.cpu(xs0, d1), +v0: S.Control.is(v, 0, 0), +my: N.Turn.may(two, vs, v), rd: Fw.Ready(two, most, n, waits, hs, us, m, d, v), +h: Good(Qr.Step(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most))) -> K.P2(Fw.Same(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), K.P2(F.Turn.both(two, most, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, d, v, d1, u), Fw.To.stopped(two, most, n, hs, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, Con{Fw.Rd(Fh.Half(Fb.Goal(vs, v)), False{}), ts}, gs, xs, Con{x, qs}, d1, u))):
  (+f, rd1) = rd
  (+s, rd2) = rd1
  (rd3, rd4) = rd2
  (_, +h1) = rd3
  (+left, +next) = rd4
  +fx = {Fe.fixed.of(Md.Has.host(most), two, n, waits, hs, m, v, s) : L.Fixed(two, n, m, v)}
  marked(vs, two, most, n, waits, d, v, d1, u, q, hs, us, m, ts, gs, xs, x, qs, xs0, fi, pl, f0, run0, c0, v0, my, f, s, h1, left, next, h, Fp.no.mark(two, F.Asked(v), waits, us, m, v, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs), words.of(Md.Has.host(most), two, n, waits, hs, m, v, s), Lr.fixed.size(two, n, m, v, fx), Lr.fixed.big(two, n, m, v, fx), code.of(two, n, m, v, fx), {==}, Fp.two.is(two, us, fi, from.two(two, us, d, f)), Fp.may.move(two, vs, us, v, Fb.agree(two, vs, us, d, f0, f), my)))

def turn.at(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +ks: N.Halfs(), e: Fw.Env(two, most, n), s: Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, ks)) -> Fw.Turn.at(two, most, n, waits, d, v, d1, u):
  (+fi, e1) = e
  (+pl, _) = e1
  (+vs, s1) = s
  (+xs0, s2) = s1
  (+f0, s3) = s2
  (tu, s4) = s3
  (ca, +run0) = tu
  (+v0, +my) = ca
  (+c0, _) = s4
  (Fh.Half(Fb.Goal(vs, v)), +q => +hs => +us => +m => +ts => +gs => +xs => +x => +qs => rd => +h => ready(vs, two, most, n, waits, d, v, d1, u, q, hs, us, m, ts, gs, xs, x, qs, xs0, fi, pl, f0, run0, c0, v0, my, rd, h))

def turn() -> Fw.Turn.law():
  +two => +most => +n => +waits => +d => +v => +d1 => +u => +ks => e => s => turn.at(two, most, n, waits, d, v, d1, u, ks, e, s)
