# The turn of the lane behind the way
# ===================================
#
# For Tail.law of ./lanes_follow_way.bend. As any of ./lanes_follow_any.bend, for each rest of the host (r), and with Inv of ./lanes_follow_late.bend behind it. LEMMA any.

import Base
import ../../../../Shared/proofs/order.bend as Od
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
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/may_pages.bend as Pg
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Su
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_like.bend as L
import ./lanes_like_rest.bend as Lr
import ./lanes_follow_grant.bend as Gt
import ./lanes_follow_near.bend as Fn
import ./lanes_follow_hat.bend as Fh
import ./lanes_follow_blind.bend as Fb
import ./lanes_follow_take.bend as Ft
import ../../../../Shared/shared.bend as Sd
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/host/rule.bend as Qr
import ./lanes_follow_gave.bend as Fv
import ./lanes_follow_host.bend as Fo
import ./lanes_follow_blank.bend as Fk
import ./lanes_follow_keeps.bend as Kp
import ../../Machine/proofs/host/mark.bend as Mk
import ./lanes_now.bend as N
import ./lanes_inside_phase.bend as Ip
import ./lanes_follow_way.bend as Fw
import ./lanes_follow_same.bend as Fs
import ./lanes_follow_end.bend as Fe
import ./lanes_follow_far.bend as Ff
import ./lanes_follow_plain.bend as Fp
import ./lanes_follow_turn.bend as Fu
import ./lanes_follow_any.bend as Fa
import ./lanes_follow_late.bend as Lt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Machine/proofs/may_answer.bend as An
import ../../Machine/proofs/may_arrays.bend as Ar
import ../../Machine/proofs/may_start.bend as Bo
import ./lanes_follow_run.bend as Fr
import ../../Machine/proofs/turn_same.bend as Ts

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Good(c: Md.Cfg) -> Data:
  Fw.Good(c)

# The reads
# ---------

def first.no(+us: Tr.Vs(), n: S.Vars.has(us, Ma.Next(), 1)) -> Off(Su.First(us)):
  Equal.cong(Mu(), Bool, y => U32.is_eq(Maybe.default(&2, U32, y, 1), 0), Me.At(U32, us, Ma.Next(), 0), Some{1}, n)

def and.no(c: Bool, +d: Bool, h: Yes((c && False{}) || d)) -> Yes(False{} || d):
  match c:
    case True{}:
      h
    case False{}:
      h

def less.no(a: Bool, b: Bool, +c: Bool, +d: Bool, h: Yes(a || (b || ((c && False{}) || d)))) -> Yes(a || (b || (False{} || d))):
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      and.no(c, d, h)

# what may.no asks: the turn may read no answer, or only one that waits
def may.any(+us: Tr.Vs(), +z: Mm.Buffers, +r: Md.Rest, +er: Off(Su.is.none(Md.Rest.reqs(r))), h: Yes(Su.Turn.may(us, z, r))) -> Yes(Pg.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z)) || (Ar.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z)) || ((An.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z)) && (Su.First(us) || False{})) || Bo.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z))))):
  (%er : Yes(Pg.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z)) || (Ar.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z)) || ((An.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z)) && (Su.First(us) || _)) || Bo.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z))))); h)

def reads(+waits: Bool, +us: Tr.Vs(), +z: Mm.Buffers, +r: Md.Rest, +er: Off(Su.is.none(Md.Rest.reqs(r))), nx: S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)), h: Yes(Su.Turn.may(us, z, r))) -> Sa.Alt(Yes(waits), Off(Fn.Answers(F.Turn.touches(us, z)))):
  Ft.reads.if(Pg.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z)), Ar.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z)), An.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z)) && (Su.First(us) || False{}), waits, us, Su.Turn.two(us), Su.Turn.touches(us, z), {==}, {==}, nx, {==}, may.any(us, z, r, er, h))

def no.wait(+us: Tr.Vs(), +z: Mm.Buffers, +nx: S.Vars.has(us, Ma.Next(), 1), h: Yes(Pg.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z)) || (Ar.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z)) || ((An.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z)) && (Su.First(us) || False{})) || Bo.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z)))))) -> Yes(Sp.Spares(F.Turn.touches(us, z), 0, 34)):
  Kp.still(Pg.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z)), Ar.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z)), Su.Turn.two(us), Su.Turn.touches(us, z), {==}, {==},
    less.no(Pg.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z)), Ar.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z)), An.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z)), Bo.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z)),
      (%first.no(us, nx) : Yes(Pg.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z)) || (Ar.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z)) || ((An.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z)) && (_ || False{})) || Bo.Touches.may(Su.Turn.two(us), Su.Turn.touches(us, z))))); h)))

def writes(waits: Bool, +us: Tr.Vs(), +z: Mm.Buffers, +r: Md.Rest, +er: Off(Su.is.none(Md.Rest.reqs(r))), nx: S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)), h: Yes(Su.Turn.may(us, z, r)), c: Yes(Qr.Counts(us, z))) -> Kp.May(waits, us, z):
  match waits:
    case True{}:
      c
    case False{}:
      no.wait(us, z, nx, may.any(us, z, r, er, h))

def rule(+two: Nat, +most: U32, +waits: Bool, +us: Tr.Vs(), +m: Mm.Buffers, +z: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +r: Md.Rest, +er: Off(Su.is.none(Md.Rest.reqs(r))), +t: S.Vars.has(us, Ma.Two(), Gr.U(two)), +nx: S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)), +run: Fb.Turned(us, z, ws, m2), +c: Yes(Qr.Counts(us, z)), +ok: Yes(Fu.Fits(us, m, z, r, most)), lo: Yes(Ls.Touches.may(Su.Turn.two(us), F.Turn.touches(us, z)))) ->
  K.P2(Fo.Rule(two, most, waits, us, z, ws, m2), K.P2(Yes(Su.Turn.told(us, m, z, most)), Kp.May(waits, us, z))):
  +fi = {K.and.l(Su.Turn.fits(us, m, z, most), Su.Turn.may(us, z, r), ok) : Yes(Su.Turn.told(us, m, z, most) && Su.Turn.counts(us, z, most))}
  +ma = {K.and.r(Su.Turn.fits(us, m, z, most), Su.Turn.may(us, z, r), ok) : Yes(Su.Turn.may(us, z, r))}
  (((%Fu.two.val(two, us, t) : Yes(Ls.Touches.may(_, F.Turn.touches(us, z))); lo), (run, (reads(waits, us, z, r, er, nx, ma), K.and.r(Su.Turn.told(us, m, z, most), Su.Turn.counts(us, z, most), fi)))),
    (K.and.l(Su.Turn.told(us, m, z, most), Su.Turn.counts(us, z, most), fi), writes(waits, us, z, r, er, nx, ma, c)))

# The turn
# --------

# the model c is at the end of a dispatch, before the rest r
def Stop(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +c: Md.Cfg, +r: Md.Rest, +d1: S.Cpu, +u: Mm.Buffers, +q0: U32, +x: U32) -> Data:
  Sigma<&2, &2, Tr.Vs(), us2 => Sigma<&2, &2, Mm.Buffers, m2 => K.P2({Mk.Step(c, most) == Md.Cfg.on{us2, m2, 0n, r} : Md.Cfg}, K.P2(Fw.Stopped(two, most, n, hs, us2, m2, d1, u), Lt.Inv(Md.Has.host(most), q0, x, False{}, m2, u)))>>

def At(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +q: Qr.Rule, +c: Md.Cfg, +r: Md.Rest, +q0: U32, +x: U32, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs()) -> Data:
  K.P2(Fw.Same(q, c, most), K.P2(K.P2(F.Turn.both(two, most, c, d, v, d1, u), Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs)), Stop(two, most, n, hs, c, r, d1, u, q0, x)))

def Any(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +q: Qr.Rule, +c: Md.Cfg, +r: Md.Rest, +q0: U32, +x: U32) -> Data:
  Sigma<&2, &2, S.Cpu, d1 => Sigma<&2, &2, Mm.Buffers, u => Sigma<&2, &2, N.Halfs(), gs => At(two, most, n, hs, d, v, q, c, r, q0, x, d1, u, gs)>>>

def out(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +q0: U32, +x: U32, +ws: Tr.Vs(), +m2: Mm.Buffers, +same: Fw.Same(q, Md.Cfg.on{us, m, 1n, r}, most), +eq: {Mk.Step(Md.Cfg.on{us, m, 1n, r}, most) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, 0n, r}) : Md.Cfg}, +f1: Tr.From(two, F.Full(us, most), d), +v0: S.Control.is(v, 0, 0), +mv: N.Turn.may(two, F.Full(us, most), v), +mz: N.Turn.may(two, F.Full(us, most), F.Sees(us, m, r, most)), +run: Fb.Turned(F.Full(us, most), F.Sees(us, m, r, most), ws, m2), +left: S.Vars.has(us, Ma.Left(), 0),
  o: Lt.Out(Md.Has.host(most), two, most, n, hs, F.Full(us, most), F.Sees(us, m, r, most), v, ws, m2, q0, x), e: Hp.Ex(S.Cpu, d1 => S.Vars.cpu(ws, d1))) -> Any(two, most, n, hs, d, v, q, Md.Cfg.on{us, m, 1n, r}, r, q0, x):
  (+z0, o1) = o
  (+u, o2) = o1
  (+ry, o3) = o2
  (+t, o4) = o3
  (+sm, o5) = o4
  (+sg, +iv) = o5
  (+d1, +c1) = e
  +fw = {Fr.from(two, F.Full(us, most), F.Sees(us, m, r, most), ws, m2, d, d1, f1, c1, run) : Tr.From(two, ws, d1)}
  (d1, (u, (N.Turn.half(ws, u), (same, (((us, (m, (0n, (r, (ws, (m2, (({==}, eq), ((f1, c1), ((((z0, mz), run), ((v0, mv), ry)), (sg, t)))))))))), (F.Full(us, most), (ws, (f1, (((v0, mv), ry), (c1, {==})))))),
    (Fu.Last(Su.Short(us, most), ws), (m2, (Equal.trans(Md.Cfg, Mk.Step(Md.Cfg.on{us, m, 1n, r}, most), Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, 0n, r}), Md.Cfg.on{Fu.Last(Su.Short(us, most), ws), m2, 0n, r}, eq, Fu.shut(Su.Short(us, most), ws, m2, 0n, r)),
      ((Fu.last.from(Su.Short(us, most), two, ws, d1, fw), (sm, Fu.last.run(Su.Short(us, most), us, F.Sees(us, m, r, most), ws, m2, left, Fb.full.of(two, ws, d1, fw), run))), iv)))))))))

def ruled(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +q0: U32, +x: U32, +ws: Tr.Vs(), +m2: Mm.Buffers, +same: Fw.Same(q, Md.Cfg.on{us, m, 1n, r}, most), +eq: {Mk.Step(Md.Cfg.on{us, m, 1n, r}, most) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, 0n, r}) : Md.Cfg}, +f1: Tr.From(two, F.Full(us, most), d), +v0: S.Control.is(v, 0, 0), +mv: N.Turn.may(two, F.Full(us, most), v), +mz: N.Turn.may(two, F.Full(us, most), F.Sees(us, m, r, most)), +run: Fb.Turned(F.Full(us, most), F.Sees(us, m, r, most), ws, m2), +left: S.Vars.has(us, Ma.Left(), 0),
  hf: @+ws: Tr.Vs() -> @+m2: Mm.Buffers -> Fo.Rule(two, most, waits, F.Full(us, most), F.Sees(us, m, r, most), ws, m2) -> Yes(Su.Turn.told(F.Full(us, most), m, F.Sees(us, m, r, most), most)) -> Kp.May(waits, F.Full(us, most), F.Sees(us, m, r, most)) -> Lt.Out(Md.Has.host(most), two, most, n, hs, F.Full(us, most), F.Sees(us, m, r, most), v, ws, m2, q0, x), ru: K.P2(Fo.Rule(two, most, waits, F.Full(us, most), F.Sees(us, m, r, most), ws, m2), K.P2(Yes(Su.Turn.told(F.Full(us, most), m, F.Sees(us, m, r, most), most)), Kp.May(waits, F.Full(us, most), F.Sees(us, m, r, most))))) -> Any(two, most, n, hs, d, v, q, Md.Cfg.on{us, m, 1n, r}, r, q0, x):
  (+rl, ru1) = ru
  (+td, +my) = ru1
  out(two, most, n, waits, hs, d, v, q, us, m, r, q0, x, ws, m2, same, eq, f1, v0, mv, mz, run, left, hf(ws)(m2)(rl)(td)(my), Tr.cpu.there(ws, m2, Tr.turn.full(two, F.Full(us, most), F.Sees(us, m, r, most), ws, m2, d, f1, run)))

def stepped(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +q0: U32, +x: U32, +er: Off(Su.is.none(Md.Rest.reqs(r))), +same: Fw.Same(q, Md.Cfg.on{us, m, 1n, r}, most), +pe: {Mk.Step(Md.Cfg.on{us, m, 1n, r}, most) == Su.Step(Md.Cfg.on{us, m, 1n, r}, most) : Md.Cfg}, +f1: Tr.From(two, F.Full(us, most), d), +v0: S.Control.is(v, 0, 0), +mv: N.Turn.may(two, F.Full(us, most), v), +mz: N.Turn.may(two, F.Full(us, most), F.Sees(us, m, r, most)), +ct: Yes(Qr.Counts(F.Full(us, most), F.Sees(us, m, r, most))), lo: Yes(Ls.Touches.may(Su.Turn.two(F.Full(us, most)), F.Turn.touches(F.Full(us, most), F.Sees(us, m, r, most)))),
  +h1: S.Vars.has(us, Ma.Run(), 1), +left: S.Vars.has(us, Ma.Left(), 0), +next: S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)), hf: @+ws: Tr.Vs() -> @+m2: Mm.Buffers -> Fo.Rule(two, most, waits, F.Full(us, most), F.Sees(us, m, r, most), ws, m2) -> Yes(Su.Turn.told(F.Full(us, most), m, F.Sees(us, m, r, most), most)) -> Kp.May(waits, F.Full(us, most), F.Sees(us, m, r, most)) -> Lt.Out(Md.Has.host(most), two, most, n, hs, F.Full(us, most), F.Sees(us, m, r, most), v, ws, m2, q0, x), st: Fu.Steps1(us, m, r, most)) -> Any(two, most, n, hs, d, v, q, Md.Cfg.on{us, m, 1n, r}, r, q0, x):
  (+ok, st1) = st
  (+ws, st2) = st1
  (+m2, +run) = st2
  ruled(two, most, n, waits, hs, d, v, q, us, m, r, q0, x, ws, m2, same, Equal.trans(Md.Cfg, Mk.Step(Md.Cfg.on{us, m, 1n, r}, most), Su.Step(Md.Cfg.on{us, m, 1n, r}, most), Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, 0n, r}), pe, Fu.step.eq(us, m, r, most, h1, ok, ws, m2, run)), f1, v0, mv, mz, run, left, hf,
    rule(two, most, waits, F.Full(us, most), m, F.Sees(us, m, r, most), ws, m2, r, er, Fu.from.two(two, F.Full(us, most), d, f1), Fu.full.next(Su.Short(us, most), us, Bool.pick(U32, waits, 0, 1), next), run, ct, ok, lo))

def ready(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +q0: U32, +x: U32, +er: Off(Su.is.none(Md.Rest.reqs(r))), +fi: {U32.to_nat(Gr.U(two)) == two : Nat}, +f: Tr.From(two, us, d), +s: L.Sim(Md.Has.host(most), two, n, waits, hs, m, v), +v0: S.Control.is(v, 0, 0), +h1: S.Vars.has(us, Ma.Run(), 1), +left: S.Vars.has(us, Ma.Left(), 0), +next: S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)),
  +mk: Off(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, r})), +h: Good(Qr.Step(q, Md.Cfg.on{us, m, 1n, r}, most)), hf: @+ws: Tr.Vs() -> @+m2: Mm.Buffers -> Fo.Rule(two, most, waits, F.Full(us, most), F.Sees(us, m, r, most), ws, m2) -> Yes(Su.Turn.told(F.Full(us, most), m, F.Sees(us, m, r, most), most)) -> Kp.May(waits, F.Full(us, most), F.Sees(us, m, r, most)) -> Lt.Out(Md.Has.host(most), two, most, n, hs, F.Full(us, most), F.Sees(us, m, r, most), v, ws, m2, q0, x)) -> Any(two, most, n, hs, d, v, q, Md.Cfg.on{us, m, 1n, r}, r, q0, x):
  +f1 = {Fu.full.from(Su.Short(us, most), two, us, d, f) : Tr.From(two, F.Full(us, most), d)}
  +same = {Fs.same(q, Md.Cfg.on{us, m, 1n, r}, most, h) : Fw.Same(q, Md.Cfg.on{us, m, 1n, r}, most)}
  +pe = {Fs.plain(Md.Cfg.on{us, m, 1n, r}, most, mk) : {Mk.Step(Md.Cfg.on{us, m, 1n, r}, most) == Su.Step(Md.Cfg.on{us, m, 1n, r}, most) : Md.Cfg}}
  +gd = {Fs.guard(q, Md.Cfg.on{us, m, 1n, r}, most, mk, h) : Yes(Qr.Guard(q, Md.Cfg.on{us, m, 1n, r}, Su.Step(Md.Cfg.on{us, m, 1n, r}, most), most))}
  +fx = {Fe.fixed.of(Md.Has.host(most), two, n, waits, hs, m, v, s) : L.Fixed(two, n, m, v)}
  +mz = {Fp.may.of(two, F.Full(us, most), F.Sees(us, m, r, most), Fp.two.is(two, F.Full(us, most), fi, Fu.from.two(two, F.Full(us, most), d, f1)), Fu.guard.may(q, us, m, r, most, Su.Step(Md.Cfg.on{us, m, 1n, r}, most), h1, gd)) : N.Turn.may(two, F.Full(us, most), F.Sees(us, m, r, most))}
  stepped(two, most, n, waits, hs, d, v, q, us, m, r, q0, x, er, same, pe, f1, v0, Fa.may.back(two, F.Asked(v), waits, us, F.Full(us, most), m, v, r, most, Fu.words.of(Md.Has.host(most), two, n, waits, hs, m, v, s), Lr.fixed.size(two, n, m, v, fx), Lr.fixed.big(two, n, m, v, fx), Fu.code.of(two, n, m, v, fx), mz), mz, Fu.guard.counts(q, us, m, r, most, Su.Step(Md.Cfg.on{us, m, 1n, r}, most), h1, gd), Fu.guard.own(q, us, m, r, most, Su.Step(Md.Cfg.on{us, m, 1n, r}, most), h1, gd), h1, left, next, hf, Fu.steps.one(us, m, r, most, h1, (%pe : Good(_); (%same : Good(_); h))))

# LEMMA. A turn that is no step with the cells. hf: what the lane makes of it
def any(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +q0: U32, +x: U32, +er: Off(Su.is.none(Md.Rest.reqs(r))), e: Fw.Env(two, most, n), rd: Fw.Ready(two, most, n, waits, hs, us, m, d, v), +mk: Off(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, r})), +h: Good(Qr.Step(q, Md.Cfg.on{us, m, 1n, r}, most)), hf: @+ws: Tr.Vs() -> @+m2: Mm.Buffers -> Fo.Rule(two, most, waits, F.Full(us, most), F.Sees(us, m, r, most), ws, m2) -> Yes(Su.Turn.told(F.Full(us, most), m, F.Sees(us, m, r, most), most)) -> Kp.May(waits, F.Full(us, most), F.Sees(us, m, r, most)) -> Lt.Out(Md.Has.host(most), two, most, n, hs, F.Full(us, most), F.Sees(us, m, r, most), v, ws, m2, q0, x)) -> Any(two, most, n, hs, d, v, q, Md.Cfg.on{us, m, 1n, r}, r, q0, x):
  (+fi, _) = e
  (+f, rd1) = rd
  (+s, rd2) = rd1
  (rd3, rd4) = rd2
  (+v0, +h1) = rd3
  (+left, +next) = rd4
  ready(two, most, n, waits, hs, d, v, q, us, m, r, q0, x, er, fi, f, s, v0, h1, left, next, mk, h, hf)
