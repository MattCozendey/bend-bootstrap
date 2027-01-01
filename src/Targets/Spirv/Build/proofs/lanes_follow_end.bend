import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/act.bend as Ac
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/rule.bend as Qr
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_like.bend as L
import ./lanes_like_rest.bend as Lr
import ./lanes_follow_way.bend as Fw
import ./lanes_follow_same.bend as Fs

# End.law of ./lanes_follow_way.bend
# ==================================

def Mu() -> Data:
  Maybe<&2, U32>

def Kept(d: S.Cpu, +left: U32, +two: Nat, +m: Mm.Buffers, +run: U32) -> T.Kept:
  match d:
    case S.Cpu{pc, fp, alt, sp, acc}:
      T.Kept{run, left, pc, fp, alt, sp, Gr.U(two), acc, m}

def has(+m: Mm.Buffers, +i: U32, +g: Lo.Big(m), +l: {U32.is_lt(i, 127) == True{} : Bool}) -> Sigma<&2, &2, U32, x => S.Control.is(m, i, x)>:
  Sa.in.some(m, 0, i, Lo.big.in(m, i, g, l))

# the status that the lane has is the one of the model
def status(+host: Bool, +two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +m: Mm.Buffers, +v: Mm.Buffers, +x: U32, s: L.Sim(host, two, n, waits, hs, m, v), +z: S.Control.is(v, 0, x)) -> S.Control.is(m, 0, x):
  (a, s1) = s
  (_, s2) = s1
  (_, +f) = s2
  Equal.trans(Mu(), Me.Read(m, 0, 0), Me.Read(v, 0, 0), Some{x}, L.word.is(two, F.Asked(v), waits, m, v, 0, a, Lr.fixed.size(two, n, m, v, f), Lo.big.in(m, 0, Lr.fixed.big(two, n, m, v, f), {==}), {==}), z)

def fixed.of(+host: Bool, +two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +m: Mm.Buffers, +v: Mm.Buffers, s: L.Sim(host, two, n, waits, hs, m, v)) -> L.Fixed(two, n, m, v):
  (_, s1) = s
  (_, s2) = s1
  (_, f) = s2
  f

def one.of(+two: Nat, +n: Nat, +m: Mm.Buffers, +v: Mm.Buffers, f: L.Fixed(two, n, m, v)) -> K.P2(S.Control.is(m, 1, 0), {Me.Read(m, 3, 4) == Some{Gr.U(two)} : Mu()}):
  (_, f1) = f
  (_, f2) = f1
  (a, f3) = f2
  (b, _) = f3
  (a, b)

# a frame at 0 is no end of a dispatch under a rule
def frame.of(x: Mu(), a: Mu(), b: Mu(), +fp: U32, +e: {x == Some{0} : Mu()}, h: Fs.Yes(Qr.Asks.of(x, Some{fp}, a, b))) -> Fs.Yes(U32.is_ne(fp, 0)):
  (%e : Fs.Yes(Qr.Asks.of(_, Some{fp}, a, b)); h)

def nz(+q: Qr.Rule, +most: U32, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +two: U32, o: Lv.Other, +m: Mm.Buffers, +r: Md.Rest, +st: S.Control.is(m, 0, 0), h: Fs.Good(Qr.Step(q, Md.Cfg.on{Lv.Vars(T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, o), m, 0n, r}, most))) -> Fs.Yes(U32.is_ne(fp, 0)):
  match o:
    case Lv.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      frame.of(Me.Read(m, 0, 0), Me.Read(m, 0, 3), Me.Read(m, 0, 5), fp, st, Fs.guard(q, Md.Cfg.on{Lv.Vars(T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, Lv.Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm}), m, 0n, r}, most, {==}, h))

# The next dispatch
# -----------------

def late.vars(z: T.Kept, o: Lv.Other) -> Fw.Vs():
  Me.With(U32, Lv.Vars(z, o), Ma.Next(), 0, 1)

def ready(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, o: Lv.Other, +z: Mm.Buffers, +v: Mm.Buffers, +st: S.Control.is(v, 0, 0), s: L.Sim(Md.Has.host(most), two, n, False{}, hs, z, v)) ->
  Fw.Ready(two, most, n, False{}, hs, late.vars(T.Kept{1, 0, pc, fp, alt, sp, Gr.U(two), acc, z}, o), z, S.Cpu{pc, fp, alt, sp, acc}, v):
  match o:
    case Lv.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      (({==}, (({==}, ({==}, ({==}, ({==}, {==})))), {==})), (s, ((st, {==}), ({==}, {==}))))

def shared(+most: U32, +p: {Md.Plain(most) == False{} : Bool}) -> {Md.Shared(most) == True{} : Bool}:
  %Equal.sym(Bool, Md.Plain(most), False{}, p) : {Bool.not(_) == True{} : Bool}
  {==}

def late(+most: U32, +c: Md.Cfg, +z: T.Kept, +o: Lv.Other, +b: Nat, +r: Md.Rest, +p: {Md.Plain(most) == False{} : Bool}, e: {c == Md.Cfg.on{Lv.Vars(z, o), Lv.Mem(z), b, r} : Md.Cfg}) -> {Su.Idle(Md.Shared(most), c) == Md.Cfg.on{late.vars(z, o), Lv.Mem(z), b, r} : Md.Cfg}:
  %Equal.sym(Bool, Md.Shared(most), True{}, shared(most, p)) : {Su.Idle(_, c) == Md.Cfg.on{late.vars(z, o), Lv.Mem(z), b, r} : Md.Cfg}
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Lv.Vars(z, o), Lv.Mem(z), b, r}, e) : {Su.Idle(True{}, _) == Md.Cfg.on{late.vars(z, o), Lv.Mem(z), b, r} : Md.Cfg}
  {==}

# what the machine keeps and the host writes, all in one
def Written(+pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32) -> List<&2, Lo.Low>:
  List.append(&2, Lo.Low, Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(0n))

def zero.after(+m: Mm.Buffers, +g: Lo.Big(m)) -> S.Control.is(Md.Ready(m, 0n), 0, 0):
  +m1 = Sv.Spirv.with_control(m, 0, 0)
  +w1 = Lo.wrote(m, 0, 0, g, {==})
  Ov.stays(m1, 2, U32.from_nat(0n), Md.Ready(m, 0n), 0, 0, Lo.wrote(m1, 2, U32.from_nat(0n), Lo.big.move(m, m1, g, W.size(m, 0, 0, 0, m1, 0, w1)), {==}), {==}, W.there(m, 0, 0, 0, m1, w1))

def sim(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +m5: Mm.Buffers, +v: Mm.Buffers, +st: S.Control.is(m, 0, 0), +g5: Lo.Big(m5), +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5), s: L.Sim(Md.Has.host(most), two, n, waits, hs, m, v)) ->
  L.Sim(Md.Has.host(most), two, n, waits, hs, Md.Ready(m5, 0n), v):
  +ws = Written(pc, fp, alt, sp, acc)
  +h = {Lo.join(Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(0n), m, m5, Md.Ready(m5, 0n), l, Ov.ready(m5, 0n, g5)) : Lo.Lows(ws, m, Md.Ready(m5, 0n))}
  Fs.sim(Md.Has.host(most), two, n, waits, hs, ws, m, Md.Ready(m5, 0n), v, h, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inr{{==}}, (Inl{{==}}, Unit{}))))))),
    Equal.trans(Mu(), Me.Read(Md.Ready(m5, 0n), 0, 0), Some{0}, Me.Read(m, 0, 0), zero.after(m5, g5), Equal.sym(Mu(), Me.Read(m, 0, 0), Some{0}, st)), Fs.lows.off(ws, m, Md.Ready(m5, 0n), 1, h, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))), s)

# The step
# --------

def Cfg(+two: Nat, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +o: Lv.Other, +m: Mm.Buffers, +r: Md.Rest) -> Md.Cfg:
  Md.Cfg.on{Lv.Vars(T.Kept{0, left, pc, fp, alt, sp, Gr.U(two), acc, m}, o), m, 0n, r}

def no.mark(+two: Nat, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, o: Lv.Other, +m: Mm.Buffers, +r: Md.Rest) -> {Mk.Cfg.mark(Cfg(two, left, pc, fp, alt, sp, acc, o, m, r)) == False{} : Bool}:
  match o:
    case Lv.Other{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def over(+two: Nat, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, o: Lv.Other, +m: Mm.Buffers, +r: Md.Rest, +st: U32, h: S.Control.is(m, 0, st)) -> F.Over(Cfg(two, left, pc, fp, alt, sp, acc, o, m, r), st):
  match o:
    case Lv.Other{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      ({==}, h)

def After(+rs: Fw.Rs()) -> Fw.Rs():
  Sv.Spirv.rest(Sv.Spirv.Round, rs)

# what stays of the pages of the memory
def Calm34(+m: Mm.Buffers, +z: Mm.Buffers) -> Data:
  K.P2(F.Word.same(m, z, 34), F.Size.same(m, z, 1))

def stays(+pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +m5: Mm.Buffers, +g5: Lo.Big(m5), +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5)) -> Calm34(m, Md.Ready(m5, 0n)):
  +ws = Written(pc, fp, alt, sp, acc)
  +h = {Lo.join(Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(0n), m, m5, Md.Ready(m5, 0n), l, Ov.ready(m5, 0n, g5)) : Lo.Lows(ws, m, Md.Ready(m5, 0n))}
  (Fs.lows.off(ws, m, Md.Ready(m5, 0n), 34, h, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))), Lo.size(ws, m, Md.Ready(m5, 0n), 1, h))

# Fw.To.ready, and what stays
def To.kept(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +m: Mm.Buffers, +c: Md.Cfg, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +qs: Md.Bytes(), +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Sigma<&2, &2, Fw.Vs(), us2 => Sigma<&2, &2, Mm.Buffers, m2 => K.P2({Mk.Step(c, most) == Fw.On(us2, m2, 1n, ts, gs, xs, qs) : Md.Cfg}, K.P2(Fw.Ready(two, most, n, False{}, hs, us2, m2, d1, u), Calm34(m, m2)))>>

def to.ready(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +m: Mm.Buffers, +c: Md.Cfg, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +qs: Md.Bytes(), +d1: S.Cpu, +u: Mm.Buffers, h: To.kept(two, most, n, hs, m, c, ts, gs, xs, qs, d1, u)) -> Fw.To.ready(two, most, n, False{}, hs, c, ts, gs, xs, qs, d1, u):
  (+us2, h1) = h
  (+m2, h2) = h1
  (e, h3) = h2
  (r, _) = h3
  (us2, (m2, (e, r)))

def next(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +m5: Mm.Buffers, +v: Mm.Buffers, +a: U32, +rs: Fw.Rs(), +tz: {Sv.Spirv.turn(rs) == 0n : Nat}, +gs: Fw.Grants(), +xs: Md.Bytes(), +qs: Md.Bytes(), +c: Md.Cfg, +p: {Md.Plain(most) == False{} : Bool}, +st: S.Control.is(v, 0, 0),
  +e: {Mk.Step(c, most) == Su.After(0, a, Md.Next(m5, Md.Rest{rs, gs, xs, qs}), most) : Md.Cfg}, s: L.Sim(Md.Has.host(most), two, n, False{}, hs, Md.Ready(m5, 0n), v), kt: Calm34(m, Md.Ready(m5, 0n)),
  f: Lv.Live(Md.Next(m5, Md.Rest{rs, gs, xs, qs}), T.Kept{1, 0, pc, fp, alt, sp, Gr.U(two), acc, Md.Ready(m5, 0n)}, 1n, Md.Rest{After(rs), gs, xs, qs})) -> To.kept(two, most, n, hs, m, c, After(rs), gs, xs, qs, S.Cpu{pc, fp, alt, sp, acc}, v):
  (+o, f1) = f
  +z = {T.Kept{1, 0, pc, fp, alt, sp, Gr.U(two), acc, Md.Ready(m5, 0n)} : T.Kept}
  (late.vars(z, o), (Md.Ready(m5, 0n), (Equal.trans(Md.Cfg, Mk.Step(c, most), Su.Idle(Md.Shared(most), Md.Next(m5, Md.Rest{rs, gs, xs, qs})), Fw.On(late.vars(z, o), Md.Ready(m5, 0n), 1n, After(rs), gs, xs, qs), e, late(most, Md.Next(m5, Md.Rest{rs, gs, xs, qs}), z, o, 1n, Md.Rest{After(rs), gs, xs, qs}, p, f1)),
    (ready(two, most, n, hs, pc, fp, alt, sp, acc, o, Md.Ready(m5, 0n), v, st, s), kt))))

def served(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +v: Mm.Buffers, +a: U32, +k: U32, +rs: Fw.Rs(), +tz: {Sv.Spirv.turn(rs) == 0n : Nat}, +gs: Fw.Grants(), +xs: Md.Bytes(), +qs: Md.Bytes(), +c: Md.Cfg, +p: {Md.Plain(most) == False{} : Bool}, +st: S.Control.is(v, 0, 0),
  +mk: {Mk.Cfg.mark(c) == False{} : Bool}, +nn: Fs.Yes(U32.is_ne(fp, 0)), +s: L.Sim(Md.Has.host(most), two, n, False{}, hs, m, v), h: Ac.Served(c, m, pc, fp, alt, sp, acc, Md.Rest{rs, gs, xs, qs}, most, 0, a, k)) -> To.kept(two, most, n, hs, m, c, After(rs), gs, xs, qs, S.Cpu{pc, fp, alt, sp, acc}, v):
  (+m5, h1) = h
  (e, h2) = h1
  (+kp, +l) = h2
  +fx = {fixed.of(Md.Has.host(most), two, n, False{}, hs, m, v, s) : L.Fixed(two, n, m, v)}
  +bg = {Lr.fixed.big(two, n, m, v, fx) : Lo.Big(m)}
  +g5 = {Lo.big.move(m, m5, bg, Lo.size(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 0, l)) : Lo.Big(m5)}
  +on = {one.of(two, n, m, v, fx) : K.P2(S.Control.is(m, 1, 0), {Me.Read(m, 3, 4) == Some{Gr.U(two)} : Mu()})}
  next(two, most, n, hs, pc, fp, alt, sp, acc, m, m5, v, a, rs, tz, gs, xs, qs, c, p, st, Equal.trans(Md.Cfg, Mk.Step(c, most), Su.Step(c, most), Su.After(0, a, Md.Next(m5, Md.Rest{rs, gs, xs, qs}), most), Fs.plain(c, most, mk), e),
    sim(two, most, n, False{}, hs, pc, fp, alt, sp, acc, m, m5, v, status(Md.Has.host(most), two, n, False{}, hs, m, v, 0, s, st), g5, l, s), stays(pc, fp, alt, sp, acc, m, m5, g5, l),
    (%tz : Lv.Live(Md.Next(m5, Md.Rest{rs, gs, xs, qs}), T.Kept{1, U32.from_nat(_), pc, fp, alt, sp, Gr.U(two), acc, Md.Ready(m5, _)}, 1n+_, Md.Rest{After(rs), gs, xs, qs});
      Ov.next(m5, rs, gs, xs, qs, pc, fp, alt, sp, Gr.U(two), acc, g5, nn, Ov.low(m, m5, pc, fp, alt, sp, acc, 1, 0, l, {==}, K.p2.fst(S.Control.is(m, 1, 0), {Me.Read(m, 3, 4) == Some{Gr.U(two)} : Mu()}, on)),
      Equal.trans(Mu(), Me.Read(m5, 3, 4), Me.Read(m, 3, 4), Some{Gr.U(two)}, Lo.other(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 3, 4, l, {==}), K.p2.snd(S.Control.is(m, 1, 0), {Me.Read(m, 3, 4) == Some{Gr.U(two)} : Mu()}, on)), kp)))

def asked(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +o: Lv.Other, +m: Mm.Buffers, +v: Mm.Buffers, +rs: Fw.Rs(), +tz: {Sv.Spirv.turn(rs) == 0n : Nat}, +gs: Fw.Grants(), +xs: Md.Bytes(), +qs: Md.Bytes(), +p: {Md.Plain(most) == False{} : Bool}, +st: S.Control.is(v, 0, 0),
  +nn: Fs.Yes(U32.is_ne(fp, 0)), +s: L.Sim(Md.Has.host(most), two, n, False{}, hs, m, v), +ms: S.Control.is(m, 0, 0), +bg: Lo.Big(m), x3: Sigma<&2, &2, U32, x => S.Control.is(m, 3, x)>, x4: Sigma<&2, &2, U32, x => S.Control.is(m, 4, x)>) ->
  To.kept(two, most, n, hs, m, Cfg(two, left, pc, fp, alt, sp, acc, o, m, Md.Rest{rs, gs, xs, qs}), After(rs), gs, xs, qs, S.Cpu{pc, fp, alt, sp, acc}, v):
  (+a, r3) = x3
  (+k, r4) = x4
  +r = {Md.Rest{rs, gs, xs, qs} : Md.Rest}
  +c = {Cfg(two, left, pc, fp, alt, sp, acc, o, m, r) : Md.Cfg}
  served(two, most, n, hs, pc, fp, alt, sp, acc, m, v, a, k, rs, tz, gs, xs, qs, c, p, st, no.mark(two, left, pc, fp, alt, sp, acc, o, m, r), nn, s, Ac.over(c, m, left, pc, fp, alt, sp, Gr.U(two), acc, 0n, r, most, 0, a, k, bg, (o, {==}), ms, r3, r4))

def go(d: S.Cpu, +q: Qr.Rule, +two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +us: Fw.Vs(), +left: U32, +o: Lv.Other, +m: Mm.Buffers, +v: Mm.Buffers, +rs: Fw.Rs(), +tz: {Sv.Spirv.turn(rs) == 0n : Nat}, +gs: Fw.Grants(), +xs: Md.Bytes(), +qs: Md.Bytes(), +p: {Md.Plain(most) == False{} : Bool}, +st: S.Control.is(v, 0, 0), +e: Fs.At(us, m, d, Gr.U(two), 0, left, o),
  +s: L.Sim(Md.Has.host(most), two, n, False{}, hs, m, v), +h: Fs.Good(Qr.Step(q, Fw.On(us, m, 0n, rs, gs, xs, qs), most))) ->
  K.P2(Fw.Same(q, Fw.On(us, m, 0n, rs, gs, xs, qs), most), K.P2(F.Over(Fw.On(us, m, 0n, rs, gs, xs, qs), 0), To.kept(two, most, n, hs, m, Fw.On(us, m, 0n, rs, gs, xs, qs), After(rs), gs, xs, qs, d, v))):
  match d:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      +r = {Md.Rest{rs, gs, xs, qs} : Md.Rest}
      +ms = {status(Md.Has.host(most), two, n, False{}, hs, m, v, 0, s, st) : S.Control.is(m, 0, 0)}
      +bg = {Lr.fixed.big(two, n, m, v, fixed.of(Md.Has.host(most), two, n, False{}, hs, m, v, s)) : Lo.Big(m)}
      +nn = {nz(q, most, left, pc, fp, alt, sp, acc, Gr.U(two), o, m, r, ms, (%e : Fs.Good(Qr.Step(q, Fw.On(_, m, 0n, rs, gs, xs, qs), most)); h)) : Fs.Yes(U32.is_ne(fp, 0))}
      (Fs.same(q, Fw.On(us, m, 0n, rs, gs, xs, qs), most, h),
        ((%Equal.sym(Fw.Vs(), us, Lv.Vars(T.Kept{0, left, pc, fp, alt, sp, Gr.U(two), acc, m}, o), e) : F.Over(Fw.On(_, m, 0n, rs, gs, xs, qs), 0); over(two, left, pc, fp, alt, sp, acc, o, m, r, 0, ms)),
         (%Equal.sym(Fw.Vs(), us, Lv.Vars(T.Kept{0, left, pc, fp, alt, sp, Gr.U(two), acc, m}, o), e) : To.kept(two, most, n, hs, m, Fw.On(_, m, 0n, rs, gs, xs, qs), After(rs), gs, xs, qs, S.Cpu{pc, fp, alt, sp, acc}, v);
           asked(two, most, n, hs, left, pc, fp, alt, sp, acc, o, m, v, rs, tz, gs, xs, qs, p, st, nn, s, ms, bg, has(m, 3, bg, {==}), has(m, 4, bg, {==})))))

def form(+q: Qr.Rule, +two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +us: Fw.Vs(), +d: S.Cpu, +m: Mm.Buffers, +v: Mm.Buffers, +rs: Fw.Rs(), +tz: {Sv.Spirv.turn(rs) == 0n : Nat}, +gs: Fw.Grants(), +xs: Md.Bytes(), +qs: Md.Bytes(), +p: {Md.Plain(most) == False{} : Bool}, +st: S.Control.is(v, 0, 0), e: Sigma<&2, &2, U32, left => Sigma<&2, &2, Lv.Other, o => Fs.At(us, m, d, Gr.U(two), 0, left, o)>>,
  s: L.Sim(Md.Has.host(most), two, n, False{}, hs, m, v), h: Fs.Good(Qr.Step(q, Fw.On(us, m, 0n, rs, gs, xs, qs), most))) ->
  K.P2(Fw.Same(q, Fw.On(us, m, 0n, rs, gs, xs, qs), most), K.P2(F.Over(Fw.On(us, m, 0n, rs, gs, xs, qs), 0), To.kept(two, most, n, hs, m, Fw.On(us, m, 0n, rs, gs, xs, qs), After(rs), gs, xs, qs, d, v))):
  (+left, e1) = e
  (+o, e2) = e1
  go(d, q, two, most, n, hs, us, left, o, m, v, rs, tz, gs, xs, qs, p, st, e2, s, h)

def stopped(+q: Qr.Rule, +two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +us: Fw.Vs(), +d: S.Cpu, +m: Mm.Buffers, +v: Mm.Buffers, +rs: Fw.Rs(), +tz: {Sv.Spirv.turn(rs) == 0n : Nat}, +gs: Fw.Grants(), +xs: Md.Bytes(), +qs: Md.Bytes(), ev: Fw.Env(two, most, n), +st: S.Control.is(v, 0, 0), w: Fw.Stopped(two, most, n, hs, us, m, d, v), h: Fs.Good(Qr.Step(q, Fw.On(us, m, 0n, rs, gs, xs, qs), most))) ->
  K.P2(Fw.Same(q, Fw.On(us, m, 0n, rs, gs, xs, qs), most), K.P2(F.Over(Fw.On(us, m, 0n, rs, gs, xs, qs), 0), To.kept(two, most, n, hs, m, Fw.On(us, m, 0n, rs, gs, xs, qs), After(rs), gs, xs, qs, d, v))):
  (_, ev1) = ev
  (p, _) = ev1
  (f, w1) = w
  (s, r) = w1
  form(q, two, most, n, hs, us, d, m, v, rs, tz, gs, xs, qs, p, st, Fs.at(us, m, d, two, 0, f, r), s, h)

def end.ready(+q: Qr.Rule, +two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +m: Mm.Buffers, +c: Md.Cfg, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +qs: Md.Bytes(), +d: S.Cpu, +v: Mm.Buffers, h: K.P2(Fw.Same(q, c, most), K.P2(F.Over(c, 0), To.kept(two, most, n, hs, m, c, ts, gs, xs, qs, d, v)))) -> K.P2(Fw.Same(q, c, most), K.P2(F.Over(c, 0), Fw.To.ready(two, most, n, False{}, hs, c, ts, gs, xs, qs, d, v))):
  (a, h1) = h
  (b, h2) = h1
  (a, (b, to.ready(two, most, n, hs, m, c, ts, gs, xs, qs, d, v, h2)))

# LAW, found
def end() -> Fw.End.law():
  +two => +most => +n => +d => +v => +ev => +st => +q => +hs => +us => +m => +ts => +gs => +xs => +x => +qs => +g => +b => w => h =>
    end.ready(q, two, most, n, hs, m, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, gs, xs, Con{x, qs}), ts, gs, xs, Con{x, qs}, d, v, stopped(q, two, most, n, hs, us, d, m, v, Con{Fw.Rd(g, b), ts}, {==}, gs, xs, Con{x, qs}, ev, st, w, h))
