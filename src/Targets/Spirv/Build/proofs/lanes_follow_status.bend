import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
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
import ../../Machine/proofs/host/act.bend as Ac
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/turns.bend as Tu
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_like.bend as L
import ./lanes_like_rest.bend as Lr
import ./lanes_inside_phase.bend as Ip
import ./lanes_follow_way.bend as Fw
import ./lanes_follow_same.bend as Fs
import ./lanes_follow_end.bend as Fe
import ./lanes_follow_serves.bend as Se

# What a dispatch that ended asks for
# ===================================
#
# For Tail.law of ./lanes_follow_way.bend: behind the way the dispatch is over, and the next input is longer than any may be. LEMMA which: the lane asks for nothing, or for pages; or the next step is the end of the run; or it is a request that says text (3), which is no step of a lane.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Pages(+v: Mm.Buffers) -> Data:
  Gc.And(S.Control.is(v, 0, 4), Gc.Alt(S.Control.is(v, 3, 1), S.Control.is(v, 3, 2)))

def What(+v: Mm.Buffers, +c: Md.Cfg, +most: U32) -> Data:
  Gc.Alt(S.Control.is(v, 0, 0), Gc.Alt(Pages(v), Gc.Alt(Yes(F.Is.end(Mk.Step(c, most))), F.Over(c, 3))))

# A word of the lane is the one of the model
# ------------------------------------------
def word(+host: Bool, +two: Nat, +n: Nat, +hs: L.Hs(), +m: Mm.Buffers, +v: Mm.Buffers, +i: U32, +x: U32, +a: Bool, +as: {F.Asked(v) == a : Bool}, +f: {F.Free(i, a, False{}) == False{} : Bool}, s: L.Sim(host, two, n, False{}, hs, m, v), +z: S.Control.is(m, i, x)) -> S.Control.is(v, i, x):
  (w, s1) = s
  (_, s2) = s1
  (_, +fx) = s2
  Equal.trans(Mu(), Me.Read(v, 0, i), Me.Read(m, 0, i), Some{x}, Equal.sym(Mu(), Me.Read(m, 0, i), Me.Read(v, 0, i), L.word.is(two, F.Asked(v), False{}, m, v, i, w, Lr.fixed.size(two, n, m, v, fx), Ip.in.read(m, i, x, z), (%Equal.sym(Bool, F.Asked(v), a, as) : {F.Free(i, _, False{}) == False{} : Bool}; f))), z)

def last(+host: Bool, +two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +m: Mm.Buffers, +v: Mm.Buffers, +x: U32, s: L.Sim(host, two, n, waits, hs, m, v), +z: S.Control.is(m, 127, x)) -> S.Control.is(v, 127, x):
  (w, s1) = s
  (_, s2) = s1
  (_, +fx) = s2
  Equal.trans(Mu(), Me.Read(v, 0, 127), Me.Read(m, 0, 127), Some{x}, Equal.sym(Mu(), Me.Read(m, 0, 127), Me.Read(v, 0, 127), L.word.is(two, F.Asked(v), waits, m, v, 127, w, Lr.fixed.size(two, n, m, v, fx), Ip.in.read(m, 127, x, z), {==})), z)

def big.in(+v: Mm.Buffers, h: W.In(v, 0, 127)) -> Lo.Big(v):
  (+k, h1) = h
  (e, l) = h1
  (k, (e, K.and.r(U32.is_lt(127, 1073741824), U32.is_lt(127, k), l)))

def big.read(+host: Bool, +two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +m: Mm.Buffers, +v: Mm.Buffers, +s: L.Sim(host, two, n, waits, hs, m, v), x: Sigma<&2, &2, U32, x => S.Control.is(m, 127, x)>) -> Lo.Big(v):
  (+k, +z) = x
  big.in(v, Ip.in.read(v, 127, k, last(host, two, n, waits, hs, m, v, k, s, z)))

def big.at(+m: Mm.Buffers, h: Lo.Big(m)) -> W.In(m, 0, 127):
  (+k, h1) = h
  (e, l) = h1
  (k, (e, l))

# LEMMA: the lane has more than 127 words of control too
def big(+host: Bool, +two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +m: Mm.Buffers, +v: Mm.Buffers, +s: L.Sim(host, two, n, waits, hs, m, v)) -> Lo.Big(v):
  big.read(host, two, n, waits, hs, m, v, s, Sa.in.some(m, 0, 127, big.at(m, Lr.fixed.big(two, n, m, v, Fe.fixed.of(host, two, n, waits, hs, m, v, s)))))

# Which one
# ---------
def one.two(a: Bool, b: Bool, +x: U32, +ea: {U32.is_eq(x, 1) == a : Bool}, +eb: {U32.is_eq(x, 2) == b : Bool}, h: Yes(Bool.or(U32.is_eq(x, 1), U32.is_eq(x, 2)))) -> Gc.Alt({Some{x} == Some{1} : Mu()}, {Some{x} == Some{2} : Mu()}):
  match a b:
    case True{} _:
      Inl{Equal.cong(U32, Mu(), y => Some{y}, x, 1, Q.eq.of(x, 1, ea))}
    case False{} True{}:
      Inr{Equal.cong(U32, Mu(), y => Some{y}, x, 2, Q.eq.of(x, 2, eb))}
    case False{} False{}:
      K.ff(Gc.Alt({Some{x} == Some{1} : Mu()}, {Some{x} == Some{2} : Mu()}), (%ea : {Bool.or(_, False{}) == True{} : Bool}; (%eb : {Bool.or(U32.is_eq(x, 1), _) == True{} : Bool}; h)))

def pages.of(a: Mu(), b: Mu(), h: Yes(Qr.Asks.pages(a, b))) -> Gc.Alt({a == Some{1} : Mu()}, {a == Some{2} : Mu()}):
  match a b:
    case None{} None{}:
      K.ff(Gc.Alt({None{} == Some{1} : Mu()}, {None{} == Some{2} : Mu()}), h)
    case None{} Some{_}:
      K.ff(Gc.Alt({None{} == Some{1} : Mu()}, {None{} == Some{2} : Mu()}), h)
    case Some{+x} None{}:
      K.ff(Gc.Alt({Some{x} == Some{1} : Mu()}, {Some{x} == Some{2} : Mu()}), h)
    case Some{+x} Some{+y}:
      one.two(U32.is_eq(x, 1), U32.is_eq(x, 2), x, {==}, {==}, K.and.l(Bool.or(U32.is_eq(x, 1), U32.is_eq(x, 2)), U32.is_eq(y, 0), h))

def asks.of(x: Mu(), +a: Mu(), +b: Mu(), +fp: U32, +e: {x == Some{4} : Mu()}, h: Yes(Qr.Asks.of(x, Some{fp}, a, b))) -> Gc.Alt({a == Some{1} : Mu()}, {a == Some{2} : Mu()}):
  pages.of(a, b, K.and.r(U32.is_ne(fp, 0), Qr.Asks.pages(a, b), (%e : Yes(Qr.Asks.of(_, Some{fp}, a, b)); h)))

def asks(+q: Qr.Rule, +most: U32, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +two: U32, o: Lv.Other, +m: Mm.Buffers, +r: Md.Rest, +st: S.Control.is(m, 0, 4), h: Fs.Good(Qr.Step(q, Md.Cfg.on{Lv.Vars(T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, o), m, 0n, r}, most))) -> Gc.Alt(S.Control.is(m, 3, 1), S.Control.is(m, 3, 2)):
  match o:
    case Lv.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      asks.of(Me.Read(m, 0, 0), Me.Read(m, 0, 3), Me.Read(m, 0, 5), fp, st, Fs.guard(q, Md.Cfg.on{Lv.Vars(T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, Lv.Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm}), m, 0n, r}, most, {==}, h))

def asked(+host: Bool, +two: Nat, +n: Nat, +hs: L.Hs(), +m: Mm.Buffers, +v: Mm.Buffers, +v0: S.Control.is(v, 0, 4), +s: L.Sim(host, two, n, False{}, hs, m, v), h: Gc.Alt(S.Control.is(m, 3, 1), S.Control.is(m, 3, 2))) -> Pages(v):
  match h:
    case Inl{e}:
      (v0, Inl{word(host, two, n, hs, m, v, 3, 1, True{}, Lr.asked.is(v, 4, v0), {==}, s, e)})
    case Inr{e}:
      (v0, Inr{word(host, two, n, hs, m, v, 3, 2, True{}, Lr.asked.is(v, 4, v0), {==}, s, e)})

def what(+s: U32, +y: Md.Cfg, +v: Mm.Buffers, +c: Md.Cfg, +most: U32, +e: {Mk.Step(c, most) == y : Md.Cfg}, +v0: S.Control.is(v, 0, s), +ov: F.Over(c, s), +g: Fs.Good(y), as: @+e: {s == 4 : U32} -> Pages(v), h: Se.Then(s, y)) -> What(v, c, most):
  match h:
    case Inl{Inl{+e0}}:
      Inl{(%e0 : S.Control.is(v, 0, _); v0)}
    case Inl{Inr{+e4}}:
      Inr{Inl{as(e4)}}
    case Inr{Inl{+e3}}:
      Inr{Inr{Inr{(%e3 : F.Over(c, _); ov)}}}
    case Inr{Inr{Inl{i}}}:
      Inr{Inr{Inl{(%Equal.sym(Md.Cfg, Mk.Step(c, most), y, e) : Yes(F.Is.end(_)); i)}}}
    case Inr{Inr{Inr{b}}}:
      K.ft(What(v, c, most), Equal.trans(Bool, True{}, Tu.is_bad(y), False{}, Equal.sym(Bool, Tu.is_bad(y), True{}, b), g))

def zero(+host: Bool, +two: Nat, +n: Nat, +hs: L.Hs(), +m: Mm.Buffers, +v: Mm.Buffers, +x: U32, a: Bool, +as: {F.Asked(v) == a : Bool}, +s: L.Sim(host, two, n, False{}, hs, m, v), +z: S.Control.is(m, 0, x)) -> S.Control.is(v, 0, x):
  match a as:
    case True{} as:
      word(host, two, n, hs, m, v, 0, x, True{}, as, {==}, s, z)
    case False{} as:
      word(host, two, n, hs, m, v, 0, x, False{}, as, {==}, s, z)

def good.of(+q: Qr.Rule, +c: Md.Cfg, +most: U32, +y: Md.Cfg, +e: {Mk.Step(c, most) == y : Md.Cfg}, +h: Fs.Good(Qr.Step(q, c, most))) -> Fs.Good(y):
  %e : Fs.Good(_)
  %Fs.same(q, c, most, h) : Fs.Good(_)
  h

def served(+q: Qr.Rule, +two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +o: Lv.Other, +m: Mm.Buffers, +v: Mm.Buffers, +rs: Fw.Rs(), +gs: Fw.Grants(), +x: List<&2, Word(8n)>, +xs: Md.Bytes(), +qs: Md.Bytes(), +lg: Se.Long(x), +s: L.Sim(Md.Has.host(most), two, n, False{}, hs, m, v), +st: U32, +a: U32, +k: U32, +ms: S.Control.is(m, 0, st),
  +h: Fs.Good(Qr.Step(q, Fe.Cfg(two, left, pc, fp, alt, sp, acc, o, m, Md.Rest{rs, gs, Con{x, xs}, qs}), most)), sv: Ac.Served(Fe.Cfg(two, left, pc, fp, alt, sp, acc, o, m, Md.Rest{rs, gs, Con{x, xs}, qs}), m, pc, fp, alt, sp, acc, Md.Rest{rs, gs, Con{x, xs}, qs}, most, st, a, k)) -> What(v, Fe.Cfg(two, left, pc, fp, alt, sp, acc, o, m, Md.Rest{rs, gs, Con{x, xs}, qs}), most):
  (+m5, h1) = sv
  (+e, _) = h1
  +r = {Md.Rest{rs, gs, Con{x, xs}, qs} : Md.Rest}
  +c = {Fe.Cfg(two, left, pc, fp, alt, sp, acc, o, m, r) : Md.Cfg}
  +y = {Se.Step(st, m5, a, k, r, most) : Md.Cfg}
  +eq = {Equal.trans(Md.Cfg, Mk.Step(c, most), Su.Step(c, most), y, Fs.plain(c, most, Fe.no.mark(two, left, pc, fp, alt, sp, acc, o, m, r)), e) : {Mk.Step(c, most) == y : Md.Cfg}}
  +v0 = {zero(Md.Has.host(most), two, n, hs, m, v, st, F.Asked(v), {==}, s, ms) : S.Control.is(v, 0, st)}
  what(st, y, v, c, most, eq, v0, Fe.over(two, left, pc, fp, alt, sp, acc, o, m, r, st, ms), good.of(q, c, most, y, eq, h),
    +e4 => asked(Md.Has.host(most), two, n, hs, m, v, (%e4 : S.Control.is(v, 0, _); v0), s, asks(q, most, left, pc, fp, alt, sp, acc, Gr.U(two), o, m, r, (%e4 : S.Control.is(m, 0, _); ms), h)), Se.serves(st, m5, a, k, rs, gs, x, xs, qs, most, lg))

def read(+q: Qr.Rule, +two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +o: Lv.Other, +m: Mm.Buffers, +v: Mm.Buffers, +rs: Fw.Rs(), +gs: Fw.Grants(), +x: List<&2, Word(8n)>, +xs: Md.Bytes(), +qs: Md.Bytes(), +lg: Se.Long(x), +s: L.Sim(Md.Has.host(most), two, n, False{}, hs, m, v), +bg: Lo.Big(m), +h: Fs.Good(Qr.Step(q, Fe.Cfg(two, left, pc, fp, alt, sp, acc, o, m, Md.Rest{rs, gs, Con{x, xs}, qs}), most)),
  x0: Sigma<&2, &2, U32, x => S.Control.is(m, 0, x)>, x3: Sigma<&2, &2, U32, x => S.Control.is(m, 3, x)>, x4: Sigma<&2, &2, U32, x => S.Control.is(m, 4, x)>) -> What(v, Fe.Cfg(two, left, pc, fp, alt, sp, acc, o, m, Md.Rest{rs, gs, Con{x, xs}, qs}), most):
  (+st, +ms) = x0
  (+a, r3) = x3
  (+k, r4) = x4
  +r = {Md.Rest{rs, gs, Con{x, xs}, qs} : Md.Rest}
  +c = {Fe.Cfg(two, left, pc, fp, alt, sp, acc, o, m, r) : Md.Cfg}
  served(q, two, most, n, hs, left, pc, fp, alt, sp, acc, o, m, v, rs, gs, x, xs, qs, lg, s, st, a, k, ms, h, Ac.over(c, m, left, pc, fp, alt, sp, Gr.U(two), acc, 0n, r, most, st, a, k, bg, (o, {==}), ms, r3, r4))

def go(d: S.Cpu, +q: Qr.Rule, +two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +us: Fw.Vs(), +left: U32, +o: Lv.Other, +m: Mm.Buffers, +v: Mm.Buffers, +rs: Fw.Rs(), +gs: Fw.Grants(), +x: List<&2, Word(8n)>, +xs: Md.Bytes(), +qs: Md.Bytes(), +lg: Se.Long(x), +e: Fs.At(us, m, d, Gr.U(two), 0, left, o), +s: L.Sim(Md.Has.host(most), two, n, False{}, hs, m, v), +h: Fs.Good(Qr.Step(q, Fw.On(us, m, 0n, rs, gs, Con{x, xs}, qs), most))) ->
  What(v, Fw.On(us, m, 0n, rs, gs, Con{x, xs}, qs), most):
  match d:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      +bg = {Lr.fixed.big(two, n, m, v, Fe.fixed.of(Md.Has.host(most), two, n, False{}, hs, m, v, s)) : Lo.Big(m)}
      %Equal.sym(Fw.Vs(), us, Lv.Vars(T.Kept{0, left, pc, fp, alt, sp, Gr.U(two), acc, m}, o), e) : What(v, Fw.On(_, m, 0n, rs, gs, Con{x, xs}, qs), most)
      read(q, two, most, n, hs, left, pc, fp, alt, sp, acc, o, m, v, rs, gs, x, xs, qs, lg, s, bg, (%e : Fs.Good(Qr.Step(q, Fw.On(_, m, 0n, rs, gs, Con{x, xs}, qs), most)); h), Fe.has(m, 0, bg, {==}), Fe.has(m, 3, bg, {==}), Fe.has(m, 4, bg, {==}))

def form(+q: Qr.Rule, +two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +us: Fw.Vs(), +d: S.Cpu, +m: Mm.Buffers, +v: Mm.Buffers, +rs: Fw.Rs(), +gs: Fw.Grants(), +x: List<&2, Word(8n)>, +xs: Md.Bytes(), +qs: Md.Bytes(), +lg: Se.Long(x), e: Sigma<&2, &2, U32, left => Sigma<&2, &2, Lv.Other, o => Fs.At(us, m, d, Gr.U(two), 0, left, o)>>, s: L.Sim(Md.Has.host(most), two, n, False{}, hs, m, v), h: Fs.Good(Qr.Step(q, Fw.On(us, m, 0n, rs, gs, Con{x, xs}, qs), most))) ->
  What(v, Fw.On(us, m, 0n, rs, gs, Con{x, xs}, qs), most):
  (+left, e1) = e
  (+o, e2) = e1
  go(d, q, two, most, n, hs, us, left, o, m, v, rs, gs, x, xs, qs, lg, e2, s, h)

# LEMMA
def which(+q: Qr.Rule, +two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +us: Fw.Vs(), +d: S.Cpu, +m: Mm.Buffers, +v: Mm.Buffers, +rs: Fw.Rs(), +gs: Fw.Grants(), +x: List<&2, Word(8n)>, +xs: Md.Bytes(), +qs: Md.Bytes(), +lg: Se.Long(x), w: Fw.Stopped(two, most, n, hs, us, m, d, v), h: Fs.Good(Qr.Step(q, Fw.On(us, m, 0n, rs, gs, Con{x, xs}, qs), most))) -> What(v, Fw.On(us, m, 0n, rs, gs, Con{x, xs}, qs), most):
  (f, w1) = w
  (s, r) = w1
  form(q, two, most, n, hs, us, d, m, v, rs, gs, x, xs, qs, lg, Fs.at(us, m, d, two, 0, f, r), s, h)
