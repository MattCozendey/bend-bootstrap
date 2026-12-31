# A turn of Scan.bulk is some steps of Rt.scan: the whole turn
# ============================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/u32_group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_copy.bend as Cp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as S
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as Gr
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/words.bend as Mw
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Machine/proofs/bulk_slide.bend as Bs
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./tests.bend as Te
import ./cells.bend as Ce
import ./slide_spec.bend as Ss
import ./slide_means.bend as Sm
import ./slide_cells.bend as Sc
import ./scan_spec.bend as Sp
import ./scan_look.bend as Lo
import ./turn_spec.bend as Ts
import ./turn_vars.bend as Tv
import ./turn_mem.bend as Tm
import ./turn_ctl.bend as Tc
import ./turn_copy.bend as Ty
import ../../Machine/proofs/floats/common.bend as Fc

import ./turn_rest.bend as Tr
import ./state.bend as St
import ./refs.bend as Rf
import ./slide_word.bend as Sw
import ./scan_word.bend as Wv
import ./scan_cases.bend as Ca
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as Ta
import ../../../shared/word.bend as Wo
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_move.bend as Mv
import ../../../../Compiler/Runtime/proofs/scan_code.bend as Co

import ./turn_words.bend as Tw

import ./turn_move.bend as Tq
import ./scan_means.bend as Se
import ./turn_find.bend as Tf

# How a turn ends, for any part of its code
# -----------------------------------------

def Out(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +s: Ts.Kept, +c: Sh.Code, +vs: Tv.Vs(), +m: Mm.Buffers) -> Type:
  Sigma<&1, &1, Tv.Vs(), +us => Sigma<&1, &1, Mm.Buffers, +m2 => Sigma<&1, &1, Nat, +d => Sigma<&1, &1, Ts.Kept, +s2 =>
    B.Both(Tv.Does(c, vs, m, us, m2), B.Both({S.Pass.steps(d, Ts.Kept.pass(s), lo, hi) == Ts.Kept.pass(s2) : S.Pass},
      B.Both(K.P2(K.P2(Sp.Good(n, q, Ts.Kept.words(s2), m2), Ts.Control(m2, fp, rel, lo, hi, s2)), K.P2(K.P2(Ts.Rest(lo, hi, base, s2), Sp.Inv(Ts.Kept.pass(s2), base, end)), K.P2(Ts.Goes(us, pc, s2), K.P2(Ts.Works(us, pc, d, s, s2), {B.Scan.rest(us) == B.Scan.rest(vs0) : Tv.Vs()})))),
        Ts.Else(m, m2, fp, rel, lo, hi, base, end))))>>>>

# code before it
def out.map(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +s: Ts.Kept, +c: Sh.Code, +vs: Tv.Vs(), +m: Mm.Buffers, +c1: Sh.Code, +vs1: Tv.Vs(), +m1: Mm.Buffers, f: @+us: Tv.Vs() -> @+m2: Mm.Buffers -> @+h: Tv.Does(c, vs, m, us, m2) -> Tv.Does(c1, vs1, m1, us, m2), g: Ts.Else(m1, m, fp, rel, lo, hi, base, end), h: Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, s, c, vs, m)) -> Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, s, c1, vs1, m1):
  (+us, h1) = h
  (+m2, h2) = h1
  (+d, h3) = h2
  (+s2, h4) = h3
  (+does, h5) = h4
  (st, h6) = h5
  (all, els) = h6
  (us, (m2, (d, (s2, (f(us, m2, does), (st, (all, Tc.else.then(m1, m, m2, fp, rel, lo, hi, base, end, g, els))))))))

def out.let(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +s: Ts.Kept, +i: U32, +e: Sh.Exp, +c: Sh.Code, +vs: Tv.Vs(), +m: Mm.Buffers, +x: U32, +g: R.Is(e, vs, m, x), h: Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, s, c, Bs.W(vs, i, x), m)) -> Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, s, Ma.Let(i, e, c), vs, m):
  out.map(n, q, vs0, fp, rel, pc, lo, hi, base, end, s, c, Bs.W(vs, i, x), m, Ma.Let(i, e, c), vs, m, +us => +m2 => +h => Tv.let(i, e, c, vs, m, x, us, m2, g, h), Tc.else.none(m, fp, rel, lo, hi, base, end), h)

def out.yes(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +s: Ts.Kept, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +vs: Tv.Vs(), +m: Mm.Buffers, +x: U32, +g: R.Is(t, vs, m, x), +y: {U32.is_ne(x, 0) == True{} : Bool}, h: Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, s, a, vs, m)) -> Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, s, Sh.Code.if{t, a, b, Ma.End()}, vs, m):
  out.map(n, q, vs0, fp, rel, pc, lo, hi, base, end, s, a, vs, m, Sh.Code.if{t, a, b, Ma.End()}, vs, m, +us => +m2 => +h => Tv.yes(t, a, b, Ma.End(), vs, m, x, us, m2, us, m2, g, y, h, {==}), Tc.else.none(m, fp, rel, lo, hi, base, end), h)

def out.no(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +s: Ts.Kept, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +vs: Tv.Vs(), +m: Mm.Buffers, +x: U32, +g: R.Is(t, vs, m, x), +y: {U32.is_ne(x, 0) == False{} : Bool}, h: Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, s, b, vs, m)) -> Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, s, Sh.Code.if{t, a, b, Ma.End()}, vs, m):
  out.map(n, q, vs0, fp, rel, pc, lo, hi, base, end, s, b, vs, m, Sh.Code.if{t, a, b, Ma.End()}, vs, m, +us => +m2 => +h => Tv.no(t, a, b, Ma.End(), vs, m, x, us, m2, us, m2, g, y, h, {==}), Tc.else.none(m, fp, rel, lo, hi, base, end), h)

def out.seq(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +s: Ts.Kept, +a: Sh.Code, +c: Sh.Code, +vs: Tv.Vs(), +m: Mm.Buffers, +vs1: Tv.Vs(), +g: Tv.Does(a, vs, m, vs1, m), h: Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, s, c, vs1, m)) -> Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, s, Gr.Seq(a, c), vs, m):
  out.map(n, q, vs0, fp, rel, pc, lo, hi, base, end, s, c, vs1, m, Gr.Seq(a, c), vs, m, +us => +m2 => +h => Tv.seq(a, c, vs, m, vs1, m, us, m2, g, h), Tc.else.none(m, fp, rel, lo, hi, base, end), h)

# Control
# -------

def control.of(+m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +ws: S.Ws(), +top: Nat, +x: Nat, +last: Bool, +k: Nat, +a: Nat, +c: Nat, +y: U32, +z: U32, +i: S.If(Nat.is_lt(0n, k), K.P2({y == Cd.Low8(a) : U32}, {z == Cd.Low8(c) : U32})), h: Tc.Ctl(m, fp, rel, lo, hi, x, top, Me.Bit(last), U32.from_nat(k), y, z)) -> Ts.Control(m, fp, rel, lo, hi, Ts.Kept{ws, top, x, last, k, a, c}):
  (h20, (h22, (hx, (ht, (hf, (hk, (hy, (hz, _)))))))) = h
  ((h20, h22), ((ht, hx), ((hf, hk), (y, (z, ((hy, hz), i))))))

def Ctls(+m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +top: Nat, +x: Nat, +last: Bool, +k: Nat, +a: Nat, +c: Nat) -> Data:
  Sigma<&2, &2, U32, +y => Sigma<&2, &2, U32, +z => K.P2(Tc.Ctl(m, fp, rel, lo, hi, x, top, Me.Bit(last), U32.from_nat(k), y, z), S.If(Nat.is_lt(0n, k), K.P2({y == Cd.Low8(a) : U32}, {z == Cd.Low8(c) : U32})))>>

def control.to(+m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +ws: S.Ws(), +top: Nat, +x: Nat, +last: Bool, +k: Nat, +a: Nat, +c: Nat, h: Ts.Control(m, fp, rel, lo, hi, Ts.Kept{ws, top, x, last, k, a, c})) -> Ctls(m, fp, rel, lo, hi, top, x, last, k, a, c):
  (a1, b1) = h
  (h20, h22) = a1
  (a2, b2) = b1
  (ht, hx) = a2
  (a3, b3) = b2
  (hf, hk) = a3
  (y, b4) = b3
  (z, b5) = b4
  (a4, i) = b5
  (hy, hz) = a4
  (y, (z, ((h20, (h22, (hx, (ht, (hf, (hk, (hy, (hz, Unit{})))))))), i)))

# The flag at the end of a turn
# -----------------------------

def Pass.x(s: S.Pass) -> Nat:
  match s:
    case S.Pass{_, _, x, _}:
      x

def Vars(+vs0: Tv.Vs(), +us: Tv.Vs(), +next: U32, +t: U32) -> Data:
  K.P2(B.V(us, Ma.Next(), next), K.P2(B.V(us, Gr.T(), t), {B.Scan.rest(us) == B.Scan.rest(vs0) : Tv.Vs()}))

def vars.of(e: Tv.Ev, +vs0: Tv.Vs(), +us: Tv.Vs(), +next: U32, +t: U32, +en: {Tq.Ev.next(e) == next : U32}, +et: {Tq.Ev.t(e) == t : U32}, +kn: Tv.Known(vs0, us, e)) -> Vars(vs0, us, next, t):
  match e:
    case Tv.Ev{+a, +kl, +gl, +gh, +b, +two, +into, +cl, +ch}:
      ((%en : B.V(us, Ma.Next(), _); Tv.get.next(vs0, us, a, kl, gl, gh, b, two, into, cl, ch, kn)), ((%et : B.V(us, Gr.T(), _); Tv.get.t(vs0, us, a, kl, gl, gh, b, two, into, cl, ch, kn)), Tv.get.rest(vs0, us, a, kl, gl, gh, b, two, into, cl, ch, kn)))

def hold.last(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +s: Ts.Kept, +c: Sh.Code, +vs: Tv.Vs(), +m: Mm.Buffers, +us: Tv.Vs(), +m1: Mm.Buffers, +x: Nat, +lw: U32, +p: S.Pass, +d: Nat, +ws: S.Ws(), +top: Nat, +x2: Nat, +last: Bool, +k: Nat, +a: Nat, +b: Nat, +r0: B.V(vs0, Gr.Rel(), rel), +d0: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +st: {S.Pass.steps(d, Ts.Kept.pass(s), lo, hi) == p : S.Pass}, +iv: Sp.Inv(p, base, end), +xp: {Pass.x(p) == x : Nat}, +wk: K.P2(Li.Le(1n, d), {S.Pass.more(Ts.Kept.pass(s)) == True{} : Bool}), +does: Tv.Does(c, vs, m, us, m1), +vr: Vars(vs0, us, pc, Me.Bit(last)), +ep: {p == Ts.Kept.pass(Ts.Kept{ws, top, x2, last, k, a, b}) : S.Pass}, +good: Sp.Good(n, q, ws, m1), +rest: Ts.Rest(lo, hi, base, Ts.Kept{ws, top, x2, last, k, a, b}), +y: U32, +z: U32, +i: S.If(Nat.is_lt(0n, k), K.P2({y == Cd.Low8(a) : U32}, {z == Cd.Low8(b) : U32})), +ctl: Tc.Ctl(m1, fp, rel, lo, hi, x, top, lw, U32.from_nat(k), y, z), els: Ts.Else(m, m1, fp, rel, lo, hi, base, end), h: W.Can(m1, 0, Ts.Follow(rel), Me.Bit(last))) -> Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, s, Gr.Seq(c, Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End())), vs, m):
  (+vn, vr1) = vr
  (+vt, +vv) = vr1
  (+m3, +w) = h
  +c3 = Tc.all.set(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), lw, U32.from_nat(k), y, z], 4n, m1, m3, Ts.Follow(rel), Me.Bit(last), w, {==}, d0, ctl)
  +ex = Equal.trans(Nat, x, Pass.x(p), x2, Equal.sym(Nat, Pass.x(p), x, xp), Equal.cong(S.Pass, Nat, z => Pass.x(z), p, Ts.Kept.pass(Ts.Kept{ws, top, x2, last, k, a, b}), ep))
  (us, (m3, (d, (Ts.Kept{ws, top, x2, last, k, a, b}, (Tv.seq(c, Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End()), vs, m, us, m1, us, m3, does, Tv.put(0, Ma.Add(Ma.V(Gr.Rel()), Ma.K(Gr.At.follow())), Ma.V(Gr.T()), Ma.End(), us, m1, Ts.Follow(rel), Me.Bit(last), m3, us, m3, Tc.slice.at(Gr.At.follow(), us, m1, rel, Tq.rel.of(vs0, us, rel, vv, r0)), vt, w, {==})),
    (Equal.trans(S.Pass, S.Pass.steps(d, Ts.Kept.pass(s), lo, hi), p, Ts.Kept.pass(Ts.Kept{ws, top, x2, last, k, a, b}), st, ep),
      (((Tm.good.same(n, q, ws, m1, m3, Tm.same.write(m1, 0, Ts.Follow(rel), Me.Bit(last), m3, 1, {==}, w), good), control.of(m3, fp, rel, lo, hi, ws, top, x2, last, k, a, b, y, z, i, (%ex : Tc.Ctl(m3, fp, rel, lo, hi, _, top, Me.Bit(last), U32.from_nat(k), y, z); c3))),
        ((rest, (%ep : Sp.Inv(_, base, end); iv)), (Inl{vn}, (Inl{wk}, vv)))),
        Tc.else.then(m, m1, m3, fp, rel, lo, hi, base, end, els, Tc.else.ctl(m1, m3, fp, rel, lo, hi, base, end, 2n, Ts.Follow(rel), Me.Bit(last), w, {==})))))))))

def hold.at(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +s: Ts.Kept, +c: Sh.Code, +vs: Tv.Vs(), +m: Mm.Buffers, +us: Tv.Vs(), +m1: Mm.Buffers, +x: Nat, +lw: U32, +p: S.Pass, +d: Nat, +ws: S.Ws(), +top: Nat, +x2: Nat, +last: Bool, +k: Nat, +a: Nat, +b: Nat, +r0: B.V(vs0, Gr.Rel(), rel), +d0: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +st: {S.Pass.steps(d, Ts.Kept.pass(s), lo, hi) == p : S.Pass}, +iv: Sp.Inv(p, base, end), +xp: {Pass.x(p) == x : Nat}, +wk: K.P2(Li.Le(1n, d), {S.Pass.more(Ts.Kept.pass(s)) == True{} : Bool}), +does: Tv.Does(c, vs, m, us, m1), +vr: Vars(vs0, us, pc, Me.Bit(last)), +ep: {p == Ts.Kept.pass(Ts.Kept{ws, top, x2, last, k, a, b}) : S.Pass}, +good: Sp.Good(n, q, ws, m1), +rest: Ts.Rest(lo, hi, base, Ts.Kept{ws, top, x2, last, k, a, b}), ctl: Tq.Ctl(m1, fp, rel, lo, hi, x, lw, Ts.Kept{ws, top, x2, last, k, a, b}), els: Ts.Else(m, m1, fp, rel, lo, hi, base, end)) -> Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, s, Gr.Seq(c, Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End())), vs, m):
  (+y, h1) = ctl
  (+z, h2) = h1
  (+c1, +i) = h2
  hold.last(n, q, vs0, fp, rel, pc, lo, hi, base, end, s, c, vs, m, us, m1, x, lw, p, d, ws, top, x2, last, k, a, b, r0, d0, st, iv, xp, wk, does, vr, ep, good, rest, y, z, i, c1, els, Tm.can(m1, 0, Ts.Follow(rel), Me.Bit(last), lw, Tc.all.get(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), lw, U32.from_nat(k), y, z], 4n, m1, Ts.Follow(rel), lw, {==}, {==}, c1)))

def hold.on(s2: Ts.Kept, +n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +s: Ts.Kept, +c: Sh.Code, +vs: Tv.Vs(), +m: Mm.Buffers, +us: Tv.Vs(), +m1: Mm.Buffers, +x: Nat, +lw: U32, +p: S.Pass, +d: Nat, +r0: B.V(vs0, Gr.Rel(), rel), +d0: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +st: {S.Pass.steps(d, Ts.Kept.pass(s), lo, hi) == p : S.Pass}, +iv: Sp.Inv(p, base, end), +xp: {Pass.x(p) == x : Nat}, +wk: K.P2(Li.Le(1n, d), {S.Pass.more(Ts.Kept.pass(s)) == True{} : Bool}), +does: Tv.Does(c, vs, m, us, m1), +vr: Vars(vs0, us, pc, Me.Bit(Tq.Kept.last(s2))), +ep: {p == Ts.Kept.pass(s2) : S.Pass}, +good: Sp.Good(n, q, Ts.Kept.words(s2), m1), +rest: Ts.Rest(lo, hi, base, s2), ctl: Tq.Ctl(m1, fp, rel, lo, hi, x, lw, s2), els: Ts.Else(m, m1, fp, rel, lo, hi, base, end)) -> Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, s, Gr.Seq(c, Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End())), vs, m):
  match s2:
    case Ts.Kept{+ws, +top, +x2, +last, +k, +a, +b}:
      hold.at(n, q, vs0, fp, rel, pc, lo, hi, base, end, s, c, vs, m, us, m1, x, lw, p, d, ws, top, x2, last, k, a, b, r0, d0, st, iv, xp, wk, does, vr, ep, good, rest, ctl, els)

# LAW: the code c goes to p, and then the flag T is written
def hold(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +s: Ts.Kept, +c: Sh.Code, +vs: Tv.Vs(), +m: Mm.Buffers, +x: Nat, +lw: U32, +p: S.Pass, +d: Nat, +r0: B.V(vs0, Gr.Rel(), rel), +d0: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +st: {S.Pass.steps(d, Ts.Kept.pass(s), lo, hi) == p : S.Pass}, +iv: Sp.Inv(p, base, end), +xp: {Pass.x(p) == x : Nat}, +wk: K.P2(Li.Le(1n, d), {S.Pass.more(Ts.Kept.pass(s)) == True{} : Bool}), h: Tq.Went(n, q, c, vs0, vs, m, fp, rel, lo, hi, base, end, pc, x, lw, p)) -> Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, s, Gr.Seq(c, Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End())), vs, m):
  (+m1, h1) = h
  (+us, h2) = h1
  (+e, h3) = h2
  (+s2, h4) = h3
  (h5, els) = h4
  (h6, h7) = h5
  (+does, +kn) = h6
  (h8, h9) = h7
  (+en, +et) = h8
  (+ep, h10) = h9
  (+good, h11) = h10
  (+rest, ctl) = h11
  hold.on(s2, n, q, vs0, fp, rel, pc, lo, hi, base, end, s, c, vs, m, us, m1, x, lw, p, d, r0, d0, st, iv, xp, wk, does, vars.of(e, vs0, us, pc, Me.Bit(Tq.Kept.last(s2)), en, et, kn), ep, good, rest, ctl, els)

# Steps
# -----

def steps.last.if(z: Bool, +d: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +t: S.Pass, +w: {S.Pass.more(t) == True{} : Bool}, +q: {S.Pass.more(s) == z : Bool}, +e: {Bool.pick(S.Pass, z, S.Pass.steps(d, S.Pass.step(s, lo, hi), lo, hi), s) == t : S.Pass},
  rest: @+e: {S.Pass.steps(d, S.Pass.step(s, lo, hi), lo, hi) == t : S.Pass} -> {S.Pass.steps(1n+d, S.Pass.step(s, lo, hi), lo, hi) == S.Pass.step(t, lo, hi) : S.Pass}) -> {Bool.pick(S.Pass, z, S.Pass.steps(1n+d, S.Pass.step(s, lo, hi), lo, hi), s) == S.Pass.step(t, lo, hi) : S.Pass}:
  match z:
    case True{}:
      rest(e)
    case False{}:
      K.ff({s == S.Pass.step(t, lo, hi) : S.Pass}, Equal.trans(Bool, False{}, S.Pass.more(s), True{}, Equal.sym(Bool, S.Pass.more(s), False{}, q), Equal.trans(Bool, S.Pass.more(s), S.Pass.more(t), True{}, Equal.cong(S.Pass, Bool, u => S.Pass.more(u), s, t, e), w)))

def steps.last(d: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +t: S.Pass, +w: {S.Pass.more(t) == True{} : Bool}, +e: {S.Pass.steps(d, s, lo, hi) == t : S.Pass}) -> {S.Pass.steps(1n+d, s, lo, hi) == S.Pass.step(t, lo, hi) : S.Pass}:
  match d:
    case 0n:
      %e : {S.Pass.steps(1n, s, lo, hi) == S.Pass.step(_, lo, hi) : S.Pass}
      %Equal.sym(Bool, S.Pass.more(s), True{}, (%Equal.sym(S.Pass, s, t, e) : {S.Pass.more(_) == True{} : Bool}; w)) : {Bool.pick(S.Pass, _, S.Pass.step(s, lo, hi), s) == S.Pass.step(s, lo, hi) : S.Pass}
      {==}
    case 1n+(+p):
      steps.last.if(S.Pass.more(s), p, s, lo, hi, t, w, {==}, e, +e1 => steps.last(p, S.Pass.step(s, lo, hi), lo, hi, t, w, e1))

def grown.x(o: Maybe<&2, Nt.Wd>, +t: Nt.Cell, +d: Bool, +o0: Bool, +b: Nat, +ws: S.Ws(), +a: Nat, +top: Nat, +x: Nat) -> {Pass.x(S.Grown(o, t, d, o0, b, ws, a, top, x)) == x : Nat}:
  match o:
    case None{}:
      {==}
    case Some{Nt.Wd.num{_}}:
      {==}
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.ctor{_}}:
      {==}
    case Some{Nt.Wd.odd{_}}:
      {==}
    case Some{Nt.Wd.lab{_}}:
      {==}
    case Some{Nt.Wd.rfl{}}:
      {==}
    case Some{Nt.Wd.opq{}}:
      {==}
    case Some{Nt.Wd.nil{}}:
      {==}
    case Some{Nt.Wd.nat{_}}:
      {==}
    case Some{Nt.Wd.word{_, _}}:
      {==}
    case Some{Nt.Wd.u32{_}}:
      {==}
    case Some{Nt.Wd.fun{_}}:
      {==}
    case Some{Nt.Wd.exp{_}}:
      {==}
    case Some{Nt.Wd.none{}}:
      {==}
    case Some{Nt.Wd.hdr{_, _}}:
      {==}
    case Some{Nt.Wd.fwd{_}}:
      {==}
    case Some{Nt.Wd.adr{_}}:
      {==}
    case Some{Nt.Wd.arr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.flat{_, _}}:
      {==}
    case Some{Nt.Wd.slot{_, _}}:
      {==}
    case Some{Nt.Wd.raw{_}}:
      {==}

def moved.x(f: Nt.Wd, +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +ws: S.Ws(), +a: Nat, +top: Nat, +x: Nat) -> {Pass.x(S.Moved(f, t, d, o, b, ws, a, top, x)) == x : Nat}:
  match f:
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.ptr{+u1, +u2, +u3, +u4}:
      grown.x(Nt.Op.size.of(t, Nt.Wd.ptr{u1, u2, u3, u4}), t, d, o, b, ws, a, top, x)
    case Nt.Wd.ctor{+u1}:
      grown.x(Nt.Op.size.of(t, Nt.Wd.ctor{u1}), t, d, o, b, ws, a, top, x)
    case Nt.Wd.odd{+u1}:
      grown.x(Nt.Op.size.of(t, Nt.Wd.odd{u1}), t, d, o, b, ws, a, top, x)
    case Nt.Wd.lab{+u1}:
      grown.x(Nt.Op.size.of(t, Nt.Wd.lab{u1}), t, d, o, b, ws, a, top, x)
    case Nt.Wd.rfl{}:
      grown.x(Nt.Op.size.of(t, Nt.Wd.rfl{}), t, d, o, b, ws, a, top, x)
    case Nt.Wd.opq{}:
      grown.x(Nt.Op.size.of(t, Nt.Wd.opq{}), t, d, o, b, ws, a, top, x)
    case Nt.Wd.nil{}:
      grown.x(Nt.Op.size.of(t, Nt.Wd.nil{}), t, d, o, b, ws, a, top, x)
    case Nt.Wd.nat{+u1}:
      grown.x(Nt.Op.size.of(t, Nt.Wd.nat{u1}), t, d, o, b, ws, a, top, x)
    case Nt.Wd.word{+u1, +u2}:
      grown.x(Nt.Op.size.of(t, Nt.Wd.word{u1, u2}), t, d, o, b, ws, a, top, x)
    case Nt.Wd.u32{+u1}:
      grown.x(Nt.Op.size.of(t, Nt.Wd.u32{u1}), t, d, o, b, ws, a, top, x)
    case Nt.Wd.fun{+u1}:
      grown.x(Nt.Op.size.of(t, Nt.Wd.fun{u1}), t, d, o, b, ws, a, top, x)
    case Nt.Wd.exp{+u1}:
      grown.x(Nt.Op.size.of(t, Nt.Wd.exp{u1}), t, d, o, b, ws, a, top, x)
    case Nt.Wd.none{}:
      grown.x(Nt.Op.size.of(t, Nt.Wd.none{}), t, d, o, b, ws, a, top, x)
    case Nt.Wd.hdr{+u1, +u2}:
      grown.x(Nt.Op.size.of(t, Nt.Wd.hdr{u1, u2}), t, d, o, b, ws, a, top, x)
    case Nt.Wd.num{+u1}:
      grown.x(Nt.Op.size.of(t, Nt.Wd.num{u1}), t, d, o, b, ws, a, top, x)
    case Nt.Wd.adr{+u1}:
      grown.x(Nt.Op.size.of(t, Nt.Wd.adr{u1}), t, d, o, b, ws, a, top, x)
    case Nt.Wd.arr{+u1, +u2, +u3, +u4}:
      grown.x(Nt.Op.size.of(t, Nt.Wd.arr{u1, u2, u3, u4}), t, d, o, b, ws, a, top, x)
    case Nt.Wd.flat{+u1, +u2}:
      grown.x(Nt.Op.size.of(t, Nt.Wd.flat{u1, u2}), t, d, o, b, ws, a, top, x)
    case Nt.Wd.slot{+u1, +u2}:
      grown.x(Nt.Op.size.of(t, Nt.Wd.slot{u1, u2}), t, d, o, b, ws, a, top, x)
    case Nt.Wd.raw{+u1}:
      grown.x(Nt.Op.size.of(t, Nt.Wd.raw{u1}), t, d, o, b, ws, a, top, x)

def pick.x(z: Bool, +p: S.Pass, +p2: S.Pass, +x: Nat, h: {Pass.x(p) == x : Nat}, g: {Pass.x(p2) == x : Nat}) -> {Pass.x(Bool.pick(S.Pass, z, p, p2)) == x : Nat}:
  match z:
    case True{}:
      h
    case False{}:
      g

# a look does not change the local
def at.x(w: Nt.Wd, +ws: S.Ws(), +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat) -> {Pass.x(S.Pass.at(w, ws, a, top, x, lo, hi)) == x : Nat}:
  match w:
    case Nt.Wd.ptr{+t, +d, +b, +o}:
      pick.x(Bool.and(Nat.is_le(lo, b), Nat.is_lt(b, hi)), S.Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x), S.Pass{ws, top, x, False{}}, x, moved.x(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x), {==})
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}

# A cell moves
# ------------

def moving.fine(+n: Re.Nums, +m: Mm.Buffers, +ws: S.Ws(), +a: Nat, +top: Nat, +lo: Nat, +hi: Nat, +end: Nat, +l: U32, +h: U32, mv: Tf.Moving(n, m, ws, a, top, lo, hi, end, l, h)) -> S.Word.fine(Nt.Mem.get(ws, a), ws, top, lo, hi, end):
  match mv:
    case Tuple{+t, Tuple{+d, Tuple{+b, Tuple{+o, Tuple{Tuple{+ew, _}, Tuple{_, Tuple{_, +cell}}}}}}}:
      Inr{(t, (d, (b, (o, (ew, Inr{cell})))))}

def go(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +a: Nat, +top: Nat, +x1: Nat, +lw: U32, +l: U32, +h: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +y: U32, +z: U32, +r0: B.V(vs0, Gr.Rel(), rel), +d0: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +la: Li.Le(base, a), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +room: Li.Le(end, Q.times2(13n, q)), +hb: Li.Le(hi, base), +kn: Tv.Known(vs0, vs, Tv.Ev{pc, Cd.Low8(a), l, h, 1, two, into, cl, ch}), +c0: Tc.Ctl(m, fp, rel, lo, hi, x1, top, lw, 0, y, z), +good: Sp.Good(n, q, ws, m), mv: Tf.Moving(n, m, ws, a, top, lo, hi, end, l, h)) -> Tq.Went(n, q, Gr.Scan.move(), vs0, vs, m, fp, rel, lo, hi, base, end, pc, x1, lw, S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x1, lo, hi)):
  match mv:
    case Tuple{+t, Tuple{+d, Tuple{+b, Tuple{+o, Tuple{Tuple{+ew, +hw}, Tuple{+ha, Tuple{Tuple{+lb, +ub}, +cell}}}}}}}:
      Tq.move(n, q, fq, vs0, vs, m, fp, rel, lo, hi, base, end, ws, a, b, top, x1, x1, lw, pc, h, two, into, cl, ch, y, z, t, d, o, l, ew, hw, kn, la, lt, te, room, hb, lb, ub, r0, d0, c0, good, ha, cell)

# the word stays: the code does nothing
def rests(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +top: Nat, +x1: Nat, +lw: U32, +p: S.Pass, +kl: U32, +l: U32, +h: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +y: U32, +z: U32, +kn: Tv.Known(vs0, vs, Tv.Ev{pc, kl, l, h, 0, two, into, cl, ch}), +c0: Tc.Ctl(m, fp, rel, lo, hi, x1, top, lw, 0, y, z), +good: Sp.Good(n, q, ws, m), +e: {p == S.Pass{ws, top, x1, False{}} : S.Pass}) -> Tq.Went(n, q, Ma.End(), vs0, vs, m, fp, rel, lo, hi, base, end, pc, x1, lw, p):
  (m, (vs, (Tv.Ev{pc, kl, l, h, 0, two, into, cl, ch}, (Ts.Kept{ws, top, x1, False{}, 0n, 0n, 0n}, ((({==}, kn), (({==}, {==}), (e, (good, (Unit{}, (y, (z, (c0, Unit{})))))))), Tc.else.none(m, fp, rel, lo, hi, base, end))))))

# The last word comes next
# ------------------------

def last.end(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +y0: Nat, +x: Nat, +a: Nat, +c: Nat, +fq: Sm.Pages(q), +room: Li.Le(end, Q.times2(13n, q)), +hb: Li.Le(hi, base), +be: Li.Le(base, end), +ord: Li.Le(lo, hi), +r0: B.V(vs0, Gr.Rel(), rel), +d0: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +vs: Tv.Vs(), +m: Mm.Buffers, +y: U32, +z: U32, +c0: Tc.Ctl(m, fp, rel, lo, hi, x, 1n+y0, 1, 0, y, z), +good: Sp.Good(n, q, ws, m), +bx: Li.Le(base, x), +xt: Li.Le(x, 1n+y0), +te: Li.Le(1n+y0, end), +bt: Li.Le(1n+base, 1n+y0), +fine: S.Word.fine(Nt.Mem.get(ws, y0), ws, 1n+y0, lo, hi, end), +two: U32, +into: U32, +cl: U32, +ch: U32, h: Tf.Looked(n, vs0, vs, m, ws, y0, 1n+y0, x, lo, hi, end, pc, two, into, cl, ch)) -> Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, 1n+y0, x, True{}, 0n, a, c}, Gr.Seq(Gr.Scan.find(), Gr.Seq(Gr.When(Ma.V(Gr.T()), Gr.Scan.move()), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End()))), vs, m):
  match h:
    case Tuple{+us, Tuple{+l, Tuple{+h, Tuple{+does, Inl{(+kn, +e)}}}}}:
      out.seq(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, 1n+y0, x, True{}, 0n, a, c}, Gr.Scan.find(), Gr.Seq(Gr.When(Ma.V(Gr.T()), Gr.Scan.move()), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End())), vs, m, us, does,
        hold(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, 1n+y0, x, True{}, 0n, a, c}, Gr.When(Ma.V(Gr.T()), Gr.Scan.move()), us, m, x, 1, S.Pass.at(Nt.Mem.get(ws, y0), ws, y0, 1n+y0, x, lo, hi), 1n, r0, d0, {==}, Se.inv.at(ws, y0, 1n+y0, x, lo, hi, base, end, bt, K.le.refl(1n+y0), te, bx, xt, fine), at.x(Nt.Mem.get(ws, y0), ws, y0, 1n+y0, x, lo, hi), ({==}, {==}),
          Tq.went.no(n, q, vs0, us, m, fp, rel, lo, hi, base, end, pc, x, 1, S.Pass.at(Nt.Mem.get(ws, y0), ws, y0, 1n+y0, x, lo, hi), Ma.V(Gr.T()), Gr.Scan.move(), Ma.End(), 0, Tv.get.t(vs0, us, pc, Cd.Low8(1n+y0), l, h, 0, two, into, cl, ch, kn), {==}, rests(n, q, vs0, us, m, fp, rel, pc, lo, hi, base, end, ws, 1n+y0, x, 1, S.Pass.at(Nt.Mem.get(ws, y0), ws, y0, 1n+y0, x, lo, hi), Cd.Low8(1n+y0), l, h, two, into, cl, ch, y, z, kn, c0, good, e))))
    case Tuple{+us, Tuple{+l, Tuple{+h, Tuple{+does, Inr{(+kn, +mv)}}}}}:
      out.seq(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, 1n+y0, x, True{}, 0n, a, c}, Gr.Scan.find(), Gr.Seq(Gr.When(Ma.V(Gr.T()), Gr.Scan.move()), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End())), vs, m, us, does,
        hold(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, 1n+y0, x, True{}, 0n, a, c}, Gr.When(Ma.V(Gr.T()), Gr.Scan.move()), us, m, x, 1, S.Pass.at(Nt.Mem.get(ws, y0), ws, y0, 1n+y0, x, lo, hi), 1n, r0, d0, {==}, Se.inv.at(ws, y0, 1n+y0, x, lo, hi, base, end, bt, K.le.refl(1n+y0), te, bx, xt, fine), at.x(Nt.Mem.get(ws, y0), ws, y0, 1n+y0, x, lo, hi), ({==}, {==}),
          Tq.went.yes(n, q, vs0, us, m, fp, rel, lo, hi, base, end, pc, x, 1, S.Pass.at(Nt.Mem.get(ws, y0), ws, y0, 1n+y0, x, lo, hi), Ma.V(Gr.T()), Gr.Scan.move(), Ma.End(), 1, Tv.get.t(vs0, us, pc, Cd.Low8(y0), l, h, 1, two, into, cl, ch, kn), {==}, go(n, q, fq, vs0, us, m, fp, rel, pc, lo, hi, base, end, ws, y0, 1n+y0, x, 1, l, h, two, into, cl, ch, y, z, r0, d0, bt, K.le.refl(1n+y0), te, room, hb, kn, c0, good, mv))))

def last(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +y0: Nat, +x: Nat, +a: Nat, +c: Nat, +fq: Sm.Pages(q), +room: Li.Le(end, Q.times2(13n, q)), +hb: Li.Le(hi, base), +be: Li.Le(base, end), +ord: Li.Le(lo, hi), +r0: B.V(vs0, Gr.Rel(), rel), +d0: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +vs: Tv.Vs(), +m: Mm.Buffers, +y: U32, +z: U32, +c0: Tc.Ctl(m, fp, rel, lo, hi, x, 1n+y0, 1, 0, y, z), +good: Sp.Good(n, q, ws, m), +bx: Li.Le(base, x), +xt: Li.Le(x, 1n+y0), +te: Li.Le(1n+y0, end), +bt: Li.Le(1n+base, 1n+y0), +fine: S.Word.fine(Nt.Mem.get(ws, y0), ws, 1n+y0, lo, hi, end), +kl: U32, +gl: U32, +gh: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +kn: Tv.Known(vs0, vs, Tv.Ev{pc, kl, gl, gh, 0, two, into, cl, ch})) -> Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, 1n+y0, x, True{}, 0n, a, c}, Ma.Let(Gr.KL(), Ma.Sub(Gr.Reg(24), Ma.K(8)), Gr.Seq(Gr.Scan.find(), Gr.Seq(Gr.When(Ma.V(Gr.T()), Gr.Scan.move()), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End())))), vs, m):
  +h20 = Tc.all.get(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(1n+y0), 1, 0, y, z], 0n, m, 20, Cd.Low8(lo), {==}, {==}, c0)
  +h22 = Tc.all.get(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(1n+y0), 1, 0, y, z], 1n, m, 22, Cd.Low8(hi), {==}, {==}, c0)
  +h24 = Tc.all.get(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(1n+y0), 1, 0, y, z], 3n, m, 24, Cd.Low8(1n+y0), {==}, {==}, c0)
  +v1 = Bs.W(vs, Gr.KL(), Cd.Low8(y0))
  +k1 = Tv.set.kl(vs0, vs, pc, kl, gl, gh, 0, two, into, cl, ch, Cd.Low8(y0), kn)
  out.let(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, 1n+y0, x, True{}, 0n, a, c}, Gr.KL(), Ma.Sub(Gr.Reg(24), Ma.K(8)), Gr.Seq(Gr.Scan.find(), Gr.Seq(Gr.When(Ma.V(Gr.T()), Gr.Scan.move()), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End()))), vs, m, Cd.Low8(y0), R.bin(Sh.Bin.sub{}, Gr.Reg(24), Ma.K(8), vs, m, Cd.Low8(1n+y0), 8, Cd.Low8(y0), Bs.reg.is(24, vs, m, Cd.Low8(1n+y0), h24), {==}, R.some(U32.sub(Cd.Low8(1n+y0), 8), Cd.Low8(y0), Se.back(y0))),
    last.end(n, q, vs0, fp, rel, pc, lo, hi, base, end, ws, y0, x, a, c, fq, room, hb, be, ord, r0, d0, v1, m, y, z, c0, good, bx, xt, te, bt, fine, two, into, cl, ch, Tf.look(n, q, fq, vs0, v1, m, ws, y0, 1n+y0, x, lo, hi, end, pc, gl, gh, two, into, cl, ch, k1, h20, h22, h24, good, room, K.le.trans(hi, base, end, hb, be), ord, K.le.refl(1n+y0), te, fine)))

# The word at the local comes next
# --------------------------------

# the looks were steps, or the scan was over
def Did(+d: Nat, +x: Nat, +top: Nat, +j: Nat) -> Data:
  Either<&2, &2, K.P2(Li.Le(1n, d), {Nat.is_lt(x, top) == True{} : Bool}), K.P2({Nat.is_lt(x, top) == False{} : Bool}, {Nat.is_lt(j, top) == False{} : Bool})>

def steps.over(d: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +e: {S.Pass.more(s) == False{} : Bool}) -> {S.Pass.steps(d, s, lo, hi) == s : S.Pass}:
  match d:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Bool, S.Pass.more(s), False{}, e) : {Bool.pick(S.Pass, _, S.Pass.steps(p, S.Pass.step(s, lo, hi), lo, hi), s) == s : S.Pass}
      {==}

def did.none(+ws: S.Ws(), +top: Nat, +x: Nat, +j: Nat, +ez: {Nat.is_lt(x, top) == True{} : Bool}, +st: {S.Pass{ws, top, x, False{}} == S.Pass{ws, top, j, False{}} : S.Pass}, e: Either<&2, &2, {0n == 4n : Nat}, Li.Le(top, j)>) -> Li.Le(1n, 0n):
  match e:
    case Inl{+f}:
      Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), 0n, 4n, f)
    case Inr{+f}:
      Equal.trans(Bool, False{}, Nat.is_lt(x, top), True{}, Equal.sym(Bool, Nat.is_lt(x, top), False{}, Equal.trans(Bool, Nat.is_lt(x, top), Nat.is_lt(j, top), False{}, Equal.cong(S.Pass, Bool, z => Nat.is_lt(Pass.x(z), top), S.Pass{ws, top, x, False{}}, S.Pass{ws, top, j, False{}}, st), Sm.lt.no(j, top, f))), ez)

def did.some(d: Nat, +ws: S.Ws(), +top: Nat, +x: Nat, +j: Nat, +lo: Nat, +hi: Nat, +ez: {Nat.is_lt(x, top) == True{} : Bool}, +st: {S.Pass.steps(d, S.Pass{ws, top, x, False{}}, lo, hi) == S.Pass{ws, top, j, False{}} : S.Pass}, +e: Either<&2, &2, {d == 4n : Nat}, Li.Le(top, j)>) -> Li.Le(1n, d):
  match d:
    case 1n+(+p):
      K.le.of_zero(p)
    case 0n:
      did.none(ws, top, x, j, ez, st, e)

def did.if(z: Bool, +d: Nat, +ws: S.Ws(), +top: Nat, +x: Nat, +j: Nat, +lo: Nat, +hi: Nat, +ez: {Nat.is_lt(x, top) == z : Bool}, +st: {S.Pass.steps(d, S.Pass{ws, top, x, False{}}, lo, hi) == S.Pass{ws, top, j, False{}} : S.Pass}, +e: Either<&2, &2, {d == 4n : Nat}, Li.Le(top, j)>) -> Did(d, x, top, j):
  match z:
    case True{}:
      Inl{(did.some(d, ws, top, x, j, lo, hi, ez, st, e), ez)}
    case False{}:
      Inr{(ez, Equal.trans(Bool, Nat.is_lt(j, top), Nat.is_lt(x, top), False{}, Equal.cong(S.Pass, Bool, z => Nat.is_lt(Pass.x(z), top), S.Pass{ws, top, j, False{}}, S.Pass{ws, top, x, False{}},
        Equal.trans(S.Pass, S.Pass{ws, top, j, False{}}, S.Pass.steps(d, S.Pass{ws, top, x, False{}}, lo, hi), S.Pass{ws, top, x, False{}}, Equal.sym(S.Pass, S.Pass.steps(d, S.Pass{ws, top, x, False{}}, lo, hi), S.Pass{ws, top, j, False{}}, st), steps.over(d, S.Pass{ws, top, x, False{}}, lo, hi, ez))), ez))}

def works.on(+us: Tv.Vs(), +pc: U32, +ws: S.Ws(), +top: Nat, +x: Nat, +j: Nat, +d: Nat, +a: Nat, +c: Nat, +e: {Nat.is_lt(j, top) == True{} : Bool}, h: Did(d, x, top, j)) -> Ts.Works(us, pc, d, Ts.Kept{ws, top, x, False{}, 0n, a, c}, Ts.Kept{ws, top, j, False{}, 0n, a, c}):
  match h:
    case Inl{+f}:
      Inl{f}
    case Inr{(_, +f)}:
      K.ff(Ts.Works(us, pc, d, Ts.Kept{ws, top, x, False{}, 0n, a, c}, Ts.Kept{ws, top, j, False{}, 0n, a, c}), Equal.trans(Bool, False{}, Nat.is_lt(j, top), True{}, Equal.sym(Bool, Nat.is_lt(j, top), False{}, f), e))

def works.out(+us: Tv.Vs(), +pc: U32, +ws: S.Ws(), +top: Nat, +x: Nat, +j: Nat, +d: Nat, +a: Nat, +c: Nat, +v: B.V(us, Ma.Next(), U32.add(pc, 4)), h: Did(d, x, top, j)) -> Ts.Works(us, pc, d, Ts.Kept{ws, top, x, False{}, 0n, a, c}, Ts.Kept{ws, top, j, False{}, 0n, a, c}):
  match h:
    case Inl{+f}:
      Inl{f}
    case Inr{(+f, _)}:
      Inr{Inr{(f, v)}}

def ge.is(+vs: Tv.Vs(), +m: Mm.Buffers, +j: Nat, +top: Nat, +v: Bool, +fj: Sw.Fit(j), +ft: Sw.Fit(top), +g: B.V(vs, Gr.KL(), Cd.Low8(j)), +r: Tm.Holds(m, 24, Cd.Low8(top)), +e: {Nat.is_lt(j, top) == v : Bool}) -> R.Is(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), vs, m, Me.Bit(Bool.not(v))):
  R.bin(Sh.Bin.ge{}, Ma.V(Gr.KL()), Gr.Reg(24), vs, m, Cd.Low8(j), Cd.Low8(top), Me.Bit(Bool.not(v)), g, Bs.reg.is(24, vs, m, Cd.Low8(top), r), R.some(Me.Bit(U32.is_ge(Cd.Low8(j), Cd.Low8(top))), Me.Bit(Bool.not(v)), Equal.cong(Bool, U32, u => Me.Bit(u), U32.is_ge(Cd.Low8(j), Cd.Low8(top)), Bool.not(v),
    Equal.trans(Bool, U32.is_ge(Cd.Low8(j), Cd.Low8(top)), Bool.not(U32.is_lt(Cd.Low8(j), Cd.Low8(top))), Bool.not(v), Sw.ge.lt(U32.cmp(Cd.Low8(j), Cd.Low8(top))), Equal.cong(Bool, Bool, u => Bool.not(u), U32.is_lt(Cd.Low8(j), Cd.Low8(top)), v, Equal.trans(Bool, U32.is_lt(Cd.Low8(j), Cd.Low8(top)), Nat.is_lt(j, top), v, Sw.low8.lt(j, top, fj, ft), e))))))

def bye.if(v: Bool, +n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +top: Nat, +x: Nat, +a: Nat, +c: Nat, +fq: Sm.Pages(q), +room: Li.Le(end, Q.times2(13n, q)), +hb: Li.Le(hi, base), +be: Li.Le(base, end), +ord: Li.Le(lo, hi), +r0: B.V(vs0, Gr.Rel(), rel), +d0: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +f0: B.V(vs0, Ma.Fp(), fp), +p0: B.V(vs0, Ma.Pc(), pc), +vs: Tv.Vs(), +m: Mm.Buffers, +y: U32, +z: U32, +c0: Tc.Ctl(m, fp, rel, lo, hi, x, top, 0, 0, y, z), +good: Sp.Good(n, q, ws, m), +bx: Li.Le(base, x), +xt: Li.Le(x, top), +te: Li.Le(top, end), +j: Nat, +d: Nat, +l: U32, +h: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +st: {S.Pass.steps(d, S.Pass{ws, top, x, False{}}, lo, hi) == S.Pass{ws, top, j, False{}} : S.Pass}, +xj: Li.Le(x, j), +jt: Li.Le(j, top), +kn: Tv.Known(vs0, vs, Tv.Ev{pc, Cd.Low8(j), l, h, 0, two, into, cl, ch}), +m1: Mm.Buffers, +w: Tm.Wr(m, 0, Ts.Local(fp), Cd.Low8(j), m1), +e: {Nat.is_lt(j, top) == v : Bool}, +g: R.Is(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), vs, m1, Me.Bit(Bool.not(v))), +wk: Did(d, x, top, j)) -> Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, False{}, 0n, a, c}, Ma.Put(0, Gr.Bulk.local(0), Ma.V(Gr.KL()), Gr.When(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End()))), vs, m):
  match v:
    case True{}:
      +does = Tv.put(0, Gr.Bulk.local(0), Ma.V(Gr.KL()), Gr.When(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End())), vs, m, Ts.Local(fp), Cd.Low8(j), m1, vs, m1, Bs.local.is(0, vs, m, fp, Tv.fixed(vs0, vs, Ma.Fp(), fp, {==}, Tv.get.rest(vs0, vs, pc, Cd.Low8(j), l, h, 0, two, into, cl, ch, kn), f0)), Tv.get.kl(vs0, vs, pc, Cd.Low8(j), l, h, 0, two, into, cl, ch, kn), w,
        Tv.no(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End()), Ma.End(), Ma.End(), vs, m1, 0, vs, m1, vs, m1, g, {==}, {==}, {==}))
      (vs, (m1, (d, (Ts.Kept{ws, top, j, False{}, 0n, a, c}, (does, (st, (((Tm.good.same(n, q, ws, m, m1, Tm.same.write(m, 0, Ts.Local(fp), Cd.Low8(j), m1, 1, {==}, w), good), control.of(m1, fp, rel, lo, hi, ws, top, j, False{}, 0n, a, c, y, z, Unit{}, Tc.all.set(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), 0, 0, y, z], 2n, m, m1, Ts.Local(fp), Cd.Low8(j), w, {==}, d0, c0))),
        ((Unit{}, ((K.le.trans(base, x, j, bx, xj), jt), (te, Unit{}))), (Inl{Tv.get.next(vs0, vs, pc, Cd.Low8(j), l, h, 0, two, into, cl, ch, kn)}, (works.on(vs, pc, ws, top, x, j, d, a, c, e, wk), Tv.get.rest(vs0, vs, pc, Cd.Low8(j), l, h, 0, two, into, cl, ch, kn))))), Tc.else.ctl(m, m1, fp, rel, lo, hi, base, end, 0n, Ts.Local(fp), Cd.Low8(j), w, {==}))))))))
    case False{}:
      +us = Bs.W(vs, Ma.Next(), U32.add(pc, 4))
      +k1 = Tv.set.next(vs0, vs, pc, Cd.Low8(j), l, h, 0, two, into, cl, ch, U32.add(pc, 4), kn)
      +does = Tv.put(0, Gr.Bulk.local(0), Ma.V(Gr.KL()), Gr.When(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End())), vs, m, Ts.Local(fp), Cd.Low8(j), m1, us, m1, Bs.local.is(0, vs, m, fp, Tv.fixed(vs0, vs, Ma.Fp(), fp, {==}, Tv.get.rest(vs0, vs, pc, Cd.Low8(j), l, h, 0, two, into, cl, ch, kn), f0)), Tv.get.kl(vs0, vs, pc, Cd.Low8(j), l, h, 0, two, into, cl, ch, kn), w,
        Tv.yes(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End()), Ma.End(), Ma.End(), vs, m1, 1, us, m1, us, m1, g, {==},
          Tv.let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End(), vs, m1, U32.add(pc, 4), us, m1, R.bin(Sh.Bin.add{}, Ma.V(Ma.Pc()), Ma.K(4), vs, m1, pc, 4, U32.add(pc, 4), Tv.fixed(vs0, vs, Ma.Pc(), pc, {==}, Tv.get.rest(vs0, vs, pc, Cd.Low8(j), l, h, 0, two, into, cl, ch, kn), p0), {==}, {==}), {==}), {==}))
      (us, (m1, (d, (Ts.Kept{ws, top, j, False{}, 0n, a, c}, (does, (st, (((Tm.good.same(n, q, ws, m, m1, Tm.same.write(m, 0, Ts.Local(fp), Cd.Low8(j), m1, 1, {==}, w), good), control.of(m1, fp, rel, lo, hi, ws, top, j, False{}, 0n, a, c, y, z, Unit{}, Tc.all.set(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), 0, 0, y, z], 2n, m, m1, Ts.Local(fp), Cd.Low8(j), w, {==}, d0, c0))),
        ((Unit{}, ((K.le.trans(base, x, j, bx, xj), jt), (te, Unit{}))), (Inr{(Tv.get.next(vs0, us, U32.add(pc, 4), Cd.Low8(j), l, h, 0, two, into, cl, ch, k1), ({==}, e))}, (works.out(us, pc, ws, top, x, j, d, a, c, Tv.get.next(vs0, us, U32.add(pc, 4), Cd.Low8(j), l, h, 0, two, into, cl, ch, k1), wk), Tv.get.rest(vs0, us, U32.add(pc, 4), Cd.Low8(j), l, h, 0, two, into, cl, ch, k1))))), Tc.else.ctl(m, m1, fp, rel, lo, hi, base, end, 0n, Ts.Local(fp), Cd.Low8(j), w, {==}))))))))

def bye(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +top: Nat, +x: Nat, +a: Nat, +c: Nat, +fq: Sm.Pages(q), +room: Li.Le(end, Q.times2(13n, q)), +hb: Li.Le(hi, base), +be: Li.Le(base, end), +ord: Li.Le(lo, hi), +r0: B.V(vs0, Gr.Rel(), rel), +d0: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +f0: B.V(vs0, Ma.Fp(), fp), +p0: B.V(vs0, Ma.Pc(), pc), +vs: Tv.Vs(), +m: Mm.Buffers, +y: U32, +z: U32, +c0: Tc.Ctl(m, fp, rel, lo, hi, x, top, 0, 0, y, z), +good: Sp.Good(n, q, ws, m), +bx: Li.Le(base, x), +xt: Li.Le(x, top), +te: Li.Le(top, end), +j: Nat, +d: Nat, +l: U32, +h: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +st: {S.Pass.steps(d, S.Pass{ws, top, x, False{}}, lo, hi) == S.Pass{ws, top, j, False{}} : S.Pass}, +xj: Li.Le(x, j), +jt: Li.Le(j, top), +kn: Tv.Known(vs0, vs, Tv.Ev{pc, Cd.Low8(j), l, h, 0, two, into, cl, ch}), +wk: Did(d, x, top, j), cn: W.Can(m, 0, Ts.Local(fp), Cd.Low8(j))) -> Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, False{}, 0n, a, c}, Ma.Put(0, Gr.Bulk.local(0), Ma.V(Gr.KL()), Gr.When(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End()))), vs, m):
  (+m1, +w) = cn
  +tq = K.le.trans(top, end, Q.times2(13n, q), te, room)
  +c1 = Tc.all.set(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), 0, 0, y, z], 2n, m, m1, Ts.Local(fp), Cd.Low8(j), w, {==}, d0, c0)
  +r24 = Tc.all.get(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(j), Cd.Low8(top), 0, 0, y, z], 3n, m1, 24, Cd.Low8(top), {==}, {==}, c1)
  bye.if(Nat.is_lt(j, top), n, q, vs0, fp, rel, pc, lo, hi, base, end, ws, top, x, a, c, fq, room, hb, be, ord, r0, d0, f0, p0, vs, m, y, z, c0, good, bx, xt, te, j, d, l, h, two, into, cl, ch, st, xj, jt, kn, m1, w, {==}, ge.is(vs, m1, j, top, Nat.is_lt(j, top), Sm.fit.in(j, q, fq, K.le.trans(j, top, Q.times2(13n, q), jt, tq)), Sm.fit.in(top, q, fq, tq), Tv.get.kl(vs0, vs, pc, Cd.Low8(j), l, h, 0, two, into, cl, ch, kn), r24, {==}), wk)

def moving.same(+n: Re.Nums, +m: Mm.Buffers, +m1: Mm.Buffers, +ws: S.Ws(), +a: Nat, +top: Nat, +lo: Nat, +hi: Nat, +end: Nat, +l: U32, +h: U32, +e: Tm.Same(m, m1, 1), mv: Tf.Moving(n, m, ws, a, top, lo, hi, end, l, h)) -> Tf.Moving(n, m1, ws, a, top, lo, hi, end, l, h):
  (t, (d, (b, (o, (e1, (ha, more)))))) = mv
  (r1, r2) = ha
  (t, (d, (b, (o, (e1, ((Equal.trans(Tm.Mu(), Me.Read(m1, 1, St.At(a)), Me.Read(m, 1, St.At(a)), Some{l}, Tm.same.read(m, m1, 1, St.At(a), e), r1), Equal.trans(Tm.Mu(), Me.Read(m1, 1, U32.add(St.At(a), 1)), Me.Read(m, 1, U32.add(St.At(a), 1)), Some{h}, Tm.same.read(m, m1, 1, U32.add(St.At(a), 1), e), r2)), more))))))

def found(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +top: Nat, +x: Nat, +a: Nat, +c: Nat, +fq: Sm.Pages(q), +room: Li.Le(end, Q.times2(13n, q)), +hb: Li.Le(hi, base), +be: Li.Le(base, end), +ord: Li.Le(lo, hi), +r0: B.V(vs0, Gr.Rel(), rel), +d0: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +f0: B.V(vs0, Ma.Fp(), fp), +p0: B.V(vs0, Ma.Pc(), pc), +vs: Tv.Vs(), +m: Mm.Buffers, +y: U32, +z: U32, +c0: Tc.Ctl(m, fp, rel, lo, hi, x, top, 0, 0, y, z), +good: Sp.Good(n, q, ws, m), +bx: Li.Le(base, x), +xt: Li.Le(x, top), +te: Li.Le(top, end), +j: Nat, +d: Nat, +l: U32, +h: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +st: {S.Pass.steps(d, S.Pass{ws, top, x, False{}}, lo, hi) == S.Pass{ws, top, j, False{}} : S.Pass}, +xj: Li.Le(x, j), +jt: Li.Le(j, top), +kn: Tv.Known(vs0, vs, Tv.Ev{pc, Cd.Low8(j), l, h, 1, two, into, cl, ch}), +lt: Li.Le(1n+j, top), +mv: Tf.Moving(n, m, ws, j, top, lo, hi, end, l, h), cn: W.Can(m, 0, Ts.Local(fp), Cd.Low8(1n+j))) -> Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, False{}, 0n, a, c}, Ma.Put(0, Gr.Bulk.local(0), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Gr.Seq(Gr.Scan.move(), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End()))), vs, m):
  (+m1, +w) = cn
  +sm = Tm.same.write(m, 0, Ts.Local(fp), Cd.Low8(1n+j), m1, 1, {==}, w)
  +c1 = Tc.all.set(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), 0, 0, y, z], 2n, m, m1, Ts.Local(fp), Cd.Low8(1n+j), w, {==}, d0, c0)
  +bj = K.le.trans(base, x, j, bx, xj)
  +at = Bs.local.is(0, vs, m, fp, Tv.fixed(vs0, vs, Ma.Fp(), fp, {==}, Tv.get.rest(vs0, vs, pc, Cd.Low8(j), l, h, 1, two, into, cl, ch, kn), f0))
  +nx = R.bin(Sh.Bin.add{}, Ma.V(Gr.KL()), Ma.K(8), vs, m, Cd.Low8(j), 8, Cd.Low8(1n+j), Tv.get.kl(vs0, vs, pc, Cd.Low8(j), l, h, 1, two, into, cl, ch, kn), {==}, R.some(U32.add(Cd.Low8(j), 8), Cd.Low8(1n+j), Sm.next(j)))
  out.map(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, False{}, 0n, a, c}, Gr.Seq(Gr.Scan.move(), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End())), vs, m1, Ma.Put(0, Gr.Bulk.local(0), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Gr.Seq(Gr.Scan.move(), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End()))), vs, m,
    +us => +m2 => +h => Tv.put(0, Gr.Bulk.local(0), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Gr.Seq(Gr.Scan.move(), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End())), vs, m, Ts.Local(fp), Cd.Low8(1n+j), m1, us, m2, at, nx, w, h),
    Tc.else.ctl(m, m1, fp, rel, lo, hi, base, end, 0n, Ts.Local(fp), Cd.Low8(1n+j), w, {==}),
    hold(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, False{}, 0n, a, c}, Gr.Scan.move(), vs, m1, 1n+j, 0, S.Pass.at(Nt.Mem.get(ws, j), ws, j, top, 1n+j, lo, hi), 1n+d, r0, d0, steps.last(d, S.Pass{ws, top, x, False{}}, lo, hi, S.Pass{ws, top, j, False{}}, K.le.lt(j, top, lt), st),
      Se.inv.at(ws, j, top, 1n+j, lo, hi, base, end, bj, lt, te, K.le.succ(base, j, bj), lt, moving.fine(n, m, ws, j, top, lo, hi, end, l, h, mv)), at.x(Nt.Mem.get(ws, j), ws, j, top, 1n+j, lo, hi), (K.le.of_zero(d), K.le.lt(x, top, K.le.trans(1n+x, 1n+j, top, xj, lt))),
      go(n, q, fq, vs0, vs, m1, fp, rel, pc, lo, hi, base, end, ws, j, top, 1n+j, 0, l, h, two, into, cl, ch, y, z, r0, d0, bj, lt, te, room, hb, kn, c1, Tm.good.same(n, q, ws, m, m1, sm, good), moving.same(n, m, m1, ws, j, top, lo, hi, end, l, h, sm, mv))))

def next.end(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +top: Nat, +x: Nat, +a: Nat, +c: Nat, +fq: Sm.Pages(q), +room: Li.Le(end, Q.times2(13n, q)), +hb: Li.Le(hi, base), +be: Li.Le(base, end), +ord: Li.Le(lo, hi), +r0: B.V(vs0, Gr.Rel(), rel), +d0: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +f0: B.V(vs0, Ma.Fp(), fp), +p0: B.V(vs0, Ma.Pc(), pc), +vs: Tv.Vs(), +m: Mm.Buffers, +y: U32, +z: U32, +c0: Tc.Ctl(m, fp, rel, lo, hi, x, top, 0, 0, y, z), +good: Sp.Good(n, q, ws, m), +bx: Li.Le(base, x), +xt: Li.Le(x, top), +te: Li.Le(top, end), +two: U32, +into: U32, +cl: U32, +ch: U32, h: Tf.Seen(n, vs0, vs, m, ws, x, top, lo, hi, end, pc, two, into, cl, ch, 4n)) -> Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, False{}, 0n, a, c}, Gr.Seq(Tf.Finds(4n), Sh.Code.if{Ma.V(Gr.T()), Ma.Put(0, Gr.Bulk.local(0), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Gr.Seq(Gr.Scan.move(), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End()))), Ma.Put(0, Gr.Bulk.local(0), Ma.V(Gr.KL()), Gr.When(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End()))), Ma.End()}), vs, m):
  match h:
    case Tuple{+us, Tuple{+l, Tuple{+h, Tuple{+j, Tuple{+d, Tuple{Tuple{+does, Tuple{+st, Tuple{+xj, +jt}}}, Inl{(+kn, +e)}}}}}}}:
      out.seq(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, False{}, 0n, a, c}, Tf.Finds(4n), Sh.Code.if{Ma.V(Gr.T()), Ma.Put(0, Gr.Bulk.local(0), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Gr.Seq(Gr.Scan.move(), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End()))), Ma.Put(0, Gr.Bulk.local(0), Ma.V(Gr.KL()), Gr.When(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End()))), Ma.End()}, vs, m, us, does, out.no(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, False{}, 0n, a, c}, Ma.V(Gr.T()), Ma.Put(0, Gr.Bulk.local(0), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Gr.Seq(Gr.Scan.move(), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End()))), Ma.Put(0, Gr.Bulk.local(0), Ma.V(Gr.KL()), Gr.When(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End()))), us, m, 0, Tv.get.t(vs0, us, pc, Cd.Low8(j), l, h, 0, two, into, cl, ch, kn), {==},
        bye(n, q, vs0, fp, rel, pc, lo, hi, base, end, ws, top, x, a, c, fq, room, hb, be, ord, r0, d0, f0, p0, us, m, y, z, c0, good, bx, xt, te, j, d, l, h, two, into, cl, ch, st, xj, jt, kn, did.if(Nat.is_lt(x, top), d, ws, top, x, j, lo, hi, {==}, st, e), Tm.can(m, 0, Ts.Local(fp), Cd.Low8(j), Cd.Low8(x), Tc.all.get(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), 0, 0, y, z], 2n, m, Ts.Local(fp), Cd.Low8(x), {==}, {==}, c0)))))
    case Tuple{+us, Tuple{+l, Tuple{+h, Tuple{+j, Tuple{+d, Tuple{Tuple{+does, Tuple{+st, Tuple{+xj, +jt}}}, Inr{(+kn, (+lt, +mv))}}}}}}}:
      out.seq(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, False{}, 0n, a, c}, Tf.Finds(4n), Sh.Code.if{Ma.V(Gr.T()), Ma.Put(0, Gr.Bulk.local(0), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Gr.Seq(Gr.Scan.move(), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End()))), Ma.Put(0, Gr.Bulk.local(0), Ma.V(Gr.KL()), Gr.When(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End()))), Ma.End()}, vs, m, us, does, out.yes(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, False{}, 0n, a, c}, Ma.V(Gr.T()), Ma.Put(0, Gr.Bulk.local(0), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Gr.Seq(Gr.Scan.move(), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End()))), Ma.Put(0, Gr.Bulk.local(0), Ma.V(Gr.KL()), Gr.When(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End()))), us, m, 1, Tv.get.t(vs0, us, pc, Cd.Low8(j), l, h, 1, two, into, cl, ch, kn), {==},
        found(n, q, vs0, fp, rel, pc, lo, hi, base, end, ws, top, x, a, c, fq, room, hb, be, ord, r0, d0, f0, p0, us, m, y, z, c0, good, bx, xt, te, j, d, l, h, two, into, cl, ch, st, xj, jt, kn, lt, mv, Tm.can(m, 0, Ts.Local(fp), Cd.Low8(1n+j), Cd.Low8(x), Tc.all.get(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), 0, 0, y, z], 2n, m, Ts.Local(fp), Cd.Low8(x), {==}, {==}, c0)))))

def next(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +top: Nat, +x: Nat, +a: Nat, +c: Nat, +fq: Sm.Pages(q), +room: Li.Le(end, Q.times2(13n, q)), +hb: Li.Le(hi, base), +be: Li.Le(base, end), +ord: Li.Le(lo, hi), +r0: B.V(vs0, Gr.Rel(), rel), +d0: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +f0: B.V(vs0, Ma.Fp(), fp), +p0: B.V(vs0, Ma.Pc(), pc), +vs: Tv.Vs(), +m: Mm.Buffers, +y: U32, +z: U32, +c0: Tc.Ctl(m, fp, rel, lo, hi, x, top, 0, 0, y, z), +good: Sp.Good(n, q, ws, m), +bx: Li.Le(base, x), +xt: Li.Le(x, top), +te: Li.Le(top, end), +fine: S.Fine(4n, S.Pass{ws, top, x, False{}}, lo, hi, end), +kl: U32, +gl: U32, +gh: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +kn: Tv.Known(vs0, vs, Tv.Ev{pc, kl, gl, gh, 0, two, into, cl, ch})) -> Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, False{}, 0n, a, c}, Ma.Let(Gr.KL(), Sh.Exp.at{0, Gr.Bulk.local(0)}, Gr.Seq(Tf.Finds(4n), Sh.Code.if{Ma.V(Gr.T()), Ma.Put(0, Gr.Bulk.local(0), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Gr.Seq(Gr.Scan.move(), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End()))), Ma.Put(0, Gr.Bulk.local(0), Ma.V(Gr.KL()), Gr.When(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End()))), Ma.End()})), vs, m):
  +h20 = Tc.all.get(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), 0, 0, y, z], 0n, m, 20, Cd.Low8(lo), {==}, {==}, c0)
  +h22 = Tc.all.get(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), 0, 0, y, z], 1n, m, 22, Cd.Low8(hi), {==}, {==}, c0)
  +hx = Tc.all.get(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), 0, 0, y, z], 2n, m, Ts.Local(fp), Cd.Low8(x), {==}, {==}, c0)
  +h24 = Tc.all.get(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), 0, 0, y, z], 3n, m, 24, Cd.Low8(top), {==}, {==}, c0)
  +v1 = Bs.W(vs, Gr.KL(), Cd.Low8(x))
  +k1 = Tv.set.kl(vs0, vs, pc, kl, gl, gh, 0, two, into, cl, ch, Cd.Low8(x), kn)
  out.let(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, False{}, 0n, a, c}, Gr.KL(), Sh.Exp.at{0, Gr.Bulk.local(0)}, Gr.Seq(Tf.Finds(4n), Sh.Code.if{Ma.V(Gr.T()), Ma.Put(0, Gr.Bulk.local(0), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Gr.Seq(Gr.Scan.move(), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End()))), Ma.Put(0, Gr.Bulk.local(0), Ma.V(Gr.KL()), Gr.When(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End()))), Ma.End()}), vs, m, Cd.Low8(x), Tc.local(vs, m, fp, Cd.Low8(x), Tv.fixed(vs0, vs, Ma.Fp(), fp, {==}, Tv.get.rest(vs0, vs, pc, kl, gl, gh, 0, two, into, cl, ch, kn), f0), hx),
    next.end(n, q, vs0, fp, rel, pc, lo, hi, base, end, ws, top, x, a, c, fq, room, hb, be, ord, r0, d0, f0, p0, v1, m, y, z, c0, good, bx, xt, te, two, into, cl, ch, Tf.finds(4n, n, q, fq, vs0, v1, m, ws, x, top, lo, hi, end, pc, gl, gh, two, into, cl, ch, k1, h20, h22, h24, good, room, K.le.trans(hi, base, end, hb, be), ord, xt, te, fine)))

# Words are left to copy
# ----------------------

def cells(+ws: S.Ws(), +top: Nat, +x: Nat, +last: Bool, +base: Nat, +end: Nat, h: Sp.Inv(S.Pass{ws, top, x, last}, base, end)) -> Li.Le(top, end):
  (_, (te, _)) = h
  te

def eight.if(z: Bool, +y: Nat, +w: Nat) -> S.If(z, K.P2({Cd.Low8(y) == Cd.Low8(y) : U32}, {Cd.Low8(w) == Cd.Low8(w) : U32})):
  match z:
    case True{}:
      ({==}, {==})
    case False{}:
      Unit{}

def rest.end(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +top: Nat, +x: Nat, +last: Bool, +r: Nat, +a: Nat, +c: Nat, +fq: Sm.Pages(q), +room: Li.Le(end, Q.times2(13n, q)), +hb: Li.Le(hi, base), +r0: B.V(vs0, Gr.Rel(), rel), +d0: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +vs: Tv.Vs(), +m: Mm.Buffers, +inv: Sp.Inv(Ts.Kept.pass(Ts.Kept{ws, top, x, last, 1n+r, a, c}), base, end), +la: Li.Le(lo, a), +ka: Li.Le(Nat.add(1n+r, a), hi), +bc: Li.Le(base, c), +et: {Nat.add(1n+r, c) == top : Nat}, +kl: U32, +gh: U32, +t: U32, +cl: U32, +ch: U32, +us: Tv.Vs(), +kn: Tv.Known(vs0, us, Tv.Ev{pc, kl, Cd.Low8(a), gh, t, U32.from_nat(1n+r), Cd.Low8(c), cl, ch}), h: Tr.Rested(n, q, Tr.Tail(), us, us, m, fp, rel, lo, hi, base, end, x, top, Me.Bit(last), ws, 1n+r, a, c)) -> Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, last, 1n+r, a, c}, Tr.Tail(), us, m):
  (+m2, h1) = h
  (h2, els) = h1
  (does, h3) = h2
  (ctl, good) = h3
  +eq = Equal.cong(S.Ws(), S.Pass, z => S.Pass{z, top, x, last}, Cp.Copied(1n+r, ws, a, c), Cp.Copied(Nat.sub(1n+r, 8n), Cp.Copied(Nat.min(8n, 1n+r), ws, a, c), 8n+a, 8n+c), Equal.sym(S.Ws(), Cp.Copied(Nat.sub(1n+r, 8n), Cp.Copied(Nat.min(8n, 1n+r), ws, a, c), 8n+a, 8n+c), Cp.Copied(1n+r, ws, a, c), Tr.parts(1n+r, ws, a, c, K.le.trans(Nat.add(1n+r, a), hi, c, ka, K.le.trans(hi, base, c, hb, bc)))))
  (us, (m2, (0n, (Ts.Kept{Cp.Copied(Nat.min(8n, 1n+r), ws, a, c), top, x, last, Nat.sub(1n+r, 8n), 8n+a, 8n+c}, (does, (eq,
    (((good, control.of(m2, fp, rel, lo, hi, Cp.Copied(Nat.min(8n, 1n+r), ws, a, c), top, x, last, Nat.sub(1n+r, 8n), 8n+a, 8n+c, Cd.Low8(8n+a), Cd.Low8(8n+c), eight.if(Nat.is_lt(0n, Nat.sub(1n+r, 8n)), 8n+a, 8n+c), ctl)),
      ((Tw.later.at(1n+r, Cp.Copied(Nat.min(8n, 1n+r), ws, a, c), a, c, top, x, last, lo, hi, base, la, ka, bc, et), (%eq : Sp.Inv(_, base, end); inv)),
        (Inl{Tv.get.next(vs0, us, pc, kl, Cd.Low8(a), gh, t, U32.from_nat(1n+r), Cd.Low8(c), cl, ch, kn)}, (Inr{Inl{K.sub.le(r, 7n)}}, Tv.get.rest(vs0, us, pc, kl, Cd.Low8(a), gh, t, U32.from_nat(1n+r), Cd.Low8(c), cl, ch, kn))))), els)))))))

def rest(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +top: Nat, +x: Nat, +last: Bool, +r: Nat, +a: Nat, +c: Nat, +fq: Sm.Pages(q), +room: Li.Le(end, Q.times2(13n, q)), +hb: Li.Le(hi, base), +r0: B.V(vs0, Gr.Rel(), rel), +d0: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +vs: Tv.Vs(), +m: Mm.Buffers, +inv: Sp.Inv(Ts.Kept.pass(Ts.Kept{ws, top, x, last, 1n+r, a, c}), base, end), +la: Li.Le(lo, a), +ka: Li.Le(Nat.add(1n+r, a), hi), +bc: Li.Le(base, c), +et: {Nat.add(1n+r, c) == top : Nat}, +y: U32, +z: U32, +c0: Tc.Ctl(m, fp, rel, lo, hi, x, top, Me.Bit(last), U32.from_nat(1n+r), Cd.Low8(a), Cd.Low8(c)), +good: Sp.Good(n, q, ws, m), +kl: U32, +gl: U32, +gh: U32, +t: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +kn: Tv.Known(vs0, vs, Tv.Ev{pc, kl, gl, gh, t, two, into, cl, ch})) -> Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, last, 1n+r, a, c}, Gr.Scan.rest(), vs, m):
  +ae = K.le.trans(Nat.add(1n+r, a), hi, c, ka, K.le.trans(hi, base, c, hb, bc))
  +ce = {(%Equal.sym(Nat, Nat.add(1n+r, c), top, et) : Li.Le(_, end); cells(Cp.Copied(1n+r, ws, a, c), top, x, last, base, end, inv)) : Li.Le(Nat.add(1n+r, c), end)}
  +rl = Tq.rel.of(vs0, vs, rel, Tv.get.rest(vs0, vs, pc, kl, gl, gh, t, two, into, cl, ch, kn), r0)
  +v1 = Bs.W(vs, Gr.T2(), U32.from_nat(1n+r))
  +k1 = Tv.set.two(vs0, vs, pc, kl, gl, gh, t, two, into, cl, ch, U32.from_nat(1n+r), kn)
  +r1 = Tq.rel.of(vs0, v1, rel, Tv.get.rest(vs0, v1, pc, kl, gl, gh, t, U32.from_nat(1n+r), into, cl, ch, k1), r0)
  +v2 = Bs.W(v1, Gr.GL(), Cd.Low8(a))
  +k2 = Tv.set.gl(vs0, v1, pc, kl, gl, gh, t, U32.from_nat(1n+r), into, cl, ch, Cd.Low8(a), k1)
  +r2 = Tq.rel.of(vs0, v2, rel, Tv.get.rest(vs0, v2, pc, kl, Cd.Low8(a), gh, t, U32.from_nat(1n+r), into, cl, ch, k2), r0)
  +v3 = Bs.W(v2, Gr.U0(), Cd.Low8(c))
  +k3 = Tv.set.into(vs0, v2, pc, kl, Cd.Low8(a), gh, t, U32.from_nat(1n+r), into, cl, ch, Cd.Low8(c), k2)
  +r3 = Tq.rel.of(vs0, v3, rel, Tv.get.rest(vs0, v3, pc, kl, Cd.Low8(a), gh, t, U32.from_nat(1n+r), Cd.Low8(c), cl, ch, k3), r0)
  +g5 = Tc.all.get(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), Me.Bit(last), U32.from_nat(1n+r), Cd.Low8(a), Cd.Low8(c)], 5n, m, Ts.Many(rel), U32.from_nat(1n+r), {==}, {==}, c0)
  +g6 = Tc.all.get(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), Me.Bit(last), U32.from_nat(1n+r), Cd.Low8(a), Cd.Low8(c)], 6n, m, Ts.From(rel), Cd.Low8(a), {==}, {==}, c0)
  +g7 = Tc.all.get(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), Me.Bit(last), U32.from_nat(1n+r), Cd.Low8(a), Cd.Low8(c)], 7n, m, Ts.Into(rel), Cd.Low8(c), {==}, {==}, c0)
  out.let(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, last, 1n+r, a, c}, Gr.T2(), Gr.M(Ma.K(Gr.At.copy())), Ma.Let(Gr.GL(), Gr.M(Ma.K(U32.add(Gr.At.copy(), 1))), Ma.Let(Gr.U0(), Gr.M(Ma.K(U32.add(Gr.At.copy(), 2))), Tr.Tail())), vs, m, U32.from_nat(1n+r), Tc.slice(Gr.At.copy(), vs, m, rel, U32.from_nat(1n+r), rl, g5),
    out.let(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, last, 1n+r, a, c}, Gr.GL(), Gr.M(Ma.K(U32.add(Gr.At.copy(), 1))), Ma.Let(Gr.U0(), Gr.M(Ma.K(U32.add(Gr.At.copy(), 2))), Tr.Tail()), v1, m, Cd.Low8(a), Tc.slice(U32.add(Gr.At.copy(), 1), v1, m, rel, Cd.Low8(a), r1, g6),
      out.let(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, last, 1n+r, a, c}, Gr.U0(), Gr.M(Ma.K(U32.add(Gr.At.copy(), 2))), Tr.Tail(), v2, m, Cd.Low8(c), Tc.slice(U32.add(Gr.At.copy(), 2), v2, m, rel, Cd.Low8(c), r2, g7),
        rest.end(n, q, vs0, fp, rel, pc, lo, hi, base, end, ws, top, x, last, r, a, c, fq, room, hb, r0, d0, vs, m, inv, la, ka, bc, et, kl, gh, t, cl, ch, v3, k3, Tr.tail(n, q, fq, v3, m, fp, rel, lo, hi, base, end, x, top, Me.Bit(last), ws, 1n+r, a, c, Cd.Low8(a), Cd.Low8(c), r3, d0, Tv.get.two(vs0, v3, pc, kl, Cd.Low8(a), gh, t, U32.from_nat(1n+r), Cd.Low8(c), cl, ch, k3), Tv.get.gl(vs0, v3, pc, kl, Cd.Low8(a), gh, t, U32.from_nat(1n+r), Cd.Low8(c), cl, ch, k3), Tv.get.into(vs0, v3, pc, kl, Cd.Low8(a), gh, t, U32.from_nat(1n+r), Cd.Low8(c), cl, ch, k3), c0, good, room, bc, ae, ce)))))

# The whole turn
# --------------

def looks.last(top: Nat, +n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +x: Nat, +a: Nat, +c: Nat, +fq: Sm.Pages(q), +room: Li.Le(end, Q.times2(13n, q)), +hb: Li.Le(hi, base), +be: Li.Le(base, end), +ord: Li.Le(lo, hi), +r0: B.V(vs0, Gr.Rel(), rel), +d0: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +f0: B.V(vs0, Ma.Fp(), fp), +p0: B.V(vs0, Ma.Pc(), pc), +vs: Tv.Vs(), +m: Mm.Buffers, +y: U32, +z: U32, +good: Sp.Good(n, q, ws, m), +c0: Tc.Ctl(m, fp, rel, lo, hi, x, top, 1, 0, y, z), +inv: Sp.Inv(S.Pass{ws, top, x, True{}}, base, end), +fine: S.Fine(4n, S.Pass{ws, top, x, True{}}, lo, hi, end), +kl: U32, +gl: U32, +gh: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +kn: Tv.Known(vs0, vs, Tv.Ev{pc, kl, gl, gh, 0, two, into, cl, ch})) -> Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, True{}, 0n, a, c}, Sh.Code.if{Gr.M(Ma.K(Gr.At.follow())), Ma.Let(Gr.KL(), Ma.Sub(Gr.Reg(24), Ma.K(8)), Gr.Seq(Gr.Scan.find(), Gr.Seq(Gr.When(Ma.V(Gr.T()), Gr.Scan.move()), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End())))), Ma.Let(Gr.KL(), Sh.Exp.at{0, Gr.Bulk.local(0)}, Gr.Seq(Tf.Finds(4n), Sh.Code.if{Ma.V(Gr.T()), Ma.Put(0, Gr.Bulk.local(0), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Gr.Seq(Gr.Scan.move(), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End()))), Ma.Put(0, Gr.Bulk.local(0), Ma.V(Gr.KL()), Gr.When(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End()))), Ma.End()})), Ma.End()}, vs, m):
  match top inv:
    case 0n Tuple{_, Tuple{_, no}}:
      K.ff(Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, 0n, x, True{}, 0n, a, c}, Sh.Code.if{Gr.M(Ma.K(Gr.At.follow())), Ma.Let(Gr.KL(), Ma.Sub(Gr.Reg(24), Ma.K(8)), Gr.Seq(Gr.Scan.find(), Gr.Seq(Gr.When(Ma.V(Gr.T()), Gr.Scan.move()), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End())))), Ma.Let(Gr.KL(), Sh.Exp.at{0, Gr.Bulk.local(0)}, Gr.Seq(Tf.Finds(4n), Sh.Code.if{Ma.V(Gr.T()), Ma.Put(0, Gr.Bulk.local(0), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Gr.Seq(Gr.Scan.move(), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End()))), Ma.Put(0, Gr.Bulk.local(0), Ma.V(Gr.KL()), Gr.When(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End()))), Ma.End()})), Ma.End()}, vs, m), no)
    case 1n+(+y0) Tuple{Tuple{+bx, +xt}, Tuple{+te, +bt}}:
      +f1 = K.p2.fst(S.Pass.fine(S.Pass{ws, 1n+y0, x, True{}}, lo, hi, end), S.Fine(3n, S.Pass.step(S.Pass{ws, 1n+y0, x, True{}}, lo, hi), lo, hi, end), fine)
      out.yes(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, 1n+y0, x, True{}, 0n, a, c}, Gr.M(Ma.K(Gr.At.follow())), Ma.Let(Gr.KL(), Ma.Sub(Gr.Reg(24), Ma.K(8)), Gr.Seq(Gr.Scan.find(), Gr.Seq(Gr.When(Ma.V(Gr.T()), Gr.Scan.move()), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End())))), Ma.Let(Gr.KL(), Sh.Exp.at{0, Gr.Bulk.local(0)}, Gr.Seq(Tf.Finds(4n), Sh.Code.if{Ma.V(Gr.T()), Ma.Put(0, Gr.Bulk.local(0), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Gr.Seq(Gr.Scan.move(), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End()))), Ma.Put(0, Gr.Bulk.local(0), Ma.V(Gr.KL()), Gr.When(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End()))), Ma.End()})), vs, m, 1, Tc.slice(Gr.At.follow(), vs, m, rel, 1, Tq.rel.of(vs0, vs, rel, Tv.get.rest(vs0, vs, pc, kl, gl, gh, 0, two, into, cl, ch, kn), r0), Tc.all.get(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(1n+y0), 1, 0, y, z], 4n, m, Ts.Follow(rel), 1, {==}, {==}, c0)), {==},
        last(n, q, vs0, fp, rel, pc, lo, hi, base, end, ws, y0, x, a, c, fq, room, hb, be, ord, r0, d0, vs, m, y, z, c0, good, bx, xt, te, bt, f1, kl, gl, gh, two, into, cl, ch, kn))

def looks.next(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +top: Nat, +x: Nat, +a: Nat, +c: Nat, +fq: Sm.Pages(q), +room: Li.Le(end, Q.times2(13n, q)), +hb: Li.Le(hi, base), +be: Li.Le(base, end), +ord: Li.Le(lo, hi), +r0: B.V(vs0, Gr.Rel(), rel), +d0: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +f0: B.V(vs0, Ma.Fp(), fp), +p0: B.V(vs0, Ma.Pc(), pc), +vs: Tv.Vs(), +m: Mm.Buffers, +y: U32, +z: U32, +good: Sp.Good(n, q, ws, m), +c0: Tc.Ctl(m, fp, rel, lo, hi, x, top, 0, 0, y, z), +inv: Sp.Inv(S.Pass{ws, top, x, False{}}, base, end), +fine: S.Fine(4n, S.Pass{ws, top, x, False{}}, lo, hi, end), +kl: U32, +gl: U32, +gh: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +kn: Tv.Known(vs0, vs, Tv.Ev{pc, kl, gl, gh, 0, two, into, cl, ch})) -> Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, False{}, 0n, a, c}, Sh.Code.if{Gr.M(Ma.K(Gr.At.follow())), Ma.Let(Gr.KL(), Ma.Sub(Gr.Reg(24), Ma.K(8)), Gr.Seq(Gr.Scan.find(), Gr.Seq(Gr.When(Ma.V(Gr.T()), Gr.Scan.move()), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End())))), Ma.Let(Gr.KL(), Sh.Exp.at{0, Gr.Bulk.local(0)}, Gr.Seq(Tf.Finds(4n), Sh.Code.if{Ma.V(Gr.T()), Ma.Put(0, Gr.Bulk.local(0), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Gr.Seq(Gr.Scan.move(), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End()))), Ma.Put(0, Gr.Bulk.local(0), Ma.V(Gr.KL()), Gr.When(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End()))), Ma.End()})), Ma.End()}, vs, m):
  (h1, h2) = inv
  (+bx, +xt) = h1
  (+te, _) = h2
  out.no(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, False{}, 0n, a, c}, Gr.M(Ma.K(Gr.At.follow())), Ma.Let(Gr.KL(), Ma.Sub(Gr.Reg(24), Ma.K(8)), Gr.Seq(Gr.Scan.find(), Gr.Seq(Gr.When(Ma.V(Gr.T()), Gr.Scan.move()), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End())))), Ma.Let(Gr.KL(), Sh.Exp.at{0, Gr.Bulk.local(0)}, Gr.Seq(Tf.Finds(4n), Sh.Code.if{Ma.V(Gr.T()), Ma.Put(0, Gr.Bulk.local(0), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Gr.Seq(Gr.Scan.move(), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End()))), Ma.Put(0, Gr.Bulk.local(0), Ma.V(Gr.KL()), Gr.When(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End()))), Ma.End()})), vs, m, 0, Tc.slice(Gr.At.follow(), vs, m, rel, 0, Tq.rel.of(vs0, vs, rel, Tv.get.rest(vs0, vs, pc, kl, gl, gh, 0, two, into, cl, ch, kn), r0), Tc.all.get(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), 0, 0, y, z], 4n, m, Ts.Follow(rel), 0, {==}, {==}, c0)), {==},
    next(n, q, vs0, fp, rel, pc, lo, hi, base, end, ws, top, x, a, c, fq, room, hb, be, ord, r0, d0, f0, p0, vs, m, y, z, c0, good, bx, xt, te, fine, kl, gl, gh, two, into, cl, ch, kn))

def looks(last: Bool, +n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +top: Nat, +x: Nat, +a: Nat, +c: Nat, +fq: Sm.Pages(q), +room: Li.Le(end, Q.times2(13n, q)), +hb: Li.Le(hi, base), +be: Li.Le(base, end), +ord: Li.Le(lo, hi), +r0: B.V(vs0, Gr.Rel(), rel), +d0: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +f0: B.V(vs0, Ma.Fp(), fp), +p0: B.V(vs0, Ma.Pc(), pc), +vs: Tv.Vs(), +m: Mm.Buffers, +y: U32, +z: U32, +good: Sp.Good(n, q, ws, m), +c0: Tc.Ctl(m, fp, rel, lo, hi, x, top, Me.Bit(last), 0, y, z), +inv: Sp.Inv(S.Pass{ws, top, x, last}, base, end), +fine: S.Fine(4n, S.Pass{ws, top, x, last}, lo, hi, end), +kl: U32, +gl: U32, +gh: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +kn: Tv.Known(vs0, vs, Tv.Ev{pc, kl, gl, gh, 0, two, into, cl, ch})) -> Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, last, 0n, a, c}, Sh.Code.if{Gr.M(Ma.K(Gr.At.follow())), Ma.Let(Gr.KL(), Ma.Sub(Gr.Reg(24), Ma.K(8)), Gr.Seq(Gr.Scan.find(), Gr.Seq(Gr.When(Ma.V(Gr.T()), Gr.Scan.move()), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End())))), Ma.Let(Gr.KL(), Sh.Exp.at{0, Gr.Bulk.local(0)}, Gr.Seq(Tf.Finds(4n), Sh.Code.if{Ma.V(Gr.T()), Ma.Put(0, Gr.Bulk.local(0), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Gr.Seq(Gr.Scan.move(), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End()))), Ma.Put(0, Gr.Bulk.local(0), Ma.V(Gr.KL()), Gr.When(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End()))), Ma.End()})), Ma.End()}, vs, m):
  match last:
    case True{}:
      looks.last(top, n, q, vs0, fp, rel, pc, lo, hi, base, end, ws, x, a, c, fq, room, hb, be, ord, r0, d0, f0, p0, vs, m, y, z, good, c0, inv, fine, kl, gl, gh, two, into, cl, ch, kn)
    case False{}:
      looks.next(n, q, vs0, fp, rel, pc, lo, hi, base, end, ws, top, x, a, c, fq, room, hb, be, ord, r0, d0, f0, p0, vs, m, y, z, good, c0, inv, fine, kl, gl, gh, two, into, cl, ch, kn)

def some.ne(+r: Nat, +f: {N.fits(Nms.n32(), 1n+r) == True{} : Bool}) -> {U32.is_ne(U32.from_nat(1n+r), 0) == True{} : Bool}:
  Equal.trans(Bool, U32.is_ne(U32.from_nat(1n+r), 0), Bool.not(U32.is_eq(U32.from_nat(1n+r), 0)), True{}, {==}, Equal.cong(Bool, Bool, u => Bool.not(u), U32.is_eq(U32.from_nat(1n+r), U32.from_nat(0n)), False{}, Te.num.eq(1n+r, 0n, f, {==})))

def main(k: Nat, +last: Bool, +n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +top: Nat, +x: Nat, +a: Nat, +c: Nat, +fq: Sm.Pages(q), +room: Li.Le(end, Q.times2(13n, q)), +hb: Li.Le(hi, base), +be: Li.Le(base, end), +ord: Li.Le(lo, hi), +r0: B.V(vs0, Gr.Rel(), rel), +d0: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +f0: B.V(vs0, Ma.Fp(), fp), +p0: B.V(vs0, Ma.Pc(), pc), +vs: Tv.Vs(), +m: Mm.Buffers, +y: U32, +z: U32, +good: Sp.Good(n, q, ws, m), +c0: Tc.Ctl(m, fp, rel, lo, hi, x, top, Me.Bit(last), U32.from_nat(k), y, z), +i: S.If(Nat.is_lt(0n, k), K.P2({y == Cd.Low8(a) : U32}, {z == Cd.Low8(c) : U32})), +rst: Ts.Rest(lo, hi, base, Ts.Kept{ws, top, x, last, k, a, c}), +inv: Sp.Inv(Ts.Kept.pass(Ts.Kept{ws, top, x, last, k, a, c}), base, end), +fine: S.Fine(4n, Ts.Kept.pass(Ts.Kept{ws, top, x, last, k, a, c}), lo, hi, end), +kl: U32, +gl: U32, +gh: U32, +t: U32, +two: U32, +into: U32, +cl: U32, +ch: U32, +kn: Tv.Known(vs0, vs, Tv.Ev{pc, kl, gl, gh, t, two, into, cl, ch})) -> Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, last, k, a, c}, Sh.Code.if{Gr.M(Ma.K(Gr.At.copy())), Gr.Scan.rest(), Ma.Let(Gr.T(), Ma.K(0), Sh.Code.if{Gr.M(Ma.K(Gr.At.follow())), Ma.Let(Gr.KL(), Ma.Sub(Gr.Reg(24), Ma.K(8)), Gr.Seq(Gr.Scan.find(), Gr.Seq(Gr.When(Ma.V(Gr.T()), Gr.Scan.move()), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End())))), Ma.Let(Gr.KL(), Sh.Exp.at{0, Gr.Bulk.local(0)}, Gr.Seq(Tf.Finds(4n), Sh.Code.if{Ma.V(Gr.T()), Ma.Put(0, Gr.Bulk.local(0), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Gr.Seq(Gr.Scan.move(), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End()))), Ma.Put(0, Gr.Bulk.local(0), Ma.V(Gr.KL()), Gr.When(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End()))), Ma.End()})), Ma.End()}), Ma.End()}, vs, m):
  match k:
    case 0n:
      out.no(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, last, 0n, a, c}, Gr.M(Ma.K(Gr.At.copy())), Gr.Scan.rest(), Ma.Let(Gr.T(), Ma.K(0), Sh.Code.if{Gr.M(Ma.K(Gr.At.follow())), Ma.Let(Gr.KL(), Ma.Sub(Gr.Reg(24), Ma.K(8)), Gr.Seq(Gr.Scan.find(), Gr.Seq(Gr.When(Ma.V(Gr.T()), Gr.Scan.move()), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End())))), Ma.Let(Gr.KL(), Sh.Exp.at{0, Gr.Bulk.local(0)}, Gr.Seq(Tf.Finds(4n), Sh.Code.if{Ma.V(Gr.T()), Ma.Put(0, Gr.Bulk.local(0), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Gr.Seq(Gr.Scan.move(), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End()))), Ma.Put(0, Gr.Bulk.local(0), Ma.V(Gr.KL()), Gr.When(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End()))), Ma.End()})), Ma.End()}), vs, m, 0, Tc.slice(Gr.At.copy(), vs, m, rel, 0, Tq.rel.of(vs0, vs, rel, Tv.get.rest(vs0, vs, pc, kl, gl, gh, t, two, into, cl, ch, kn), r0), Tc.all.get(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), Me.Bit(last), 0, y, z], 5n, m, Ts.Many(rel), 0, {==}, {==}, c0)), {==},
        out.let(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, last, 0n, a, c}, Gr.T(), Ma.K(0), Sh.Code.if{Gr.M(Ma.K(Gr.At.follow())), Ma.Let(Gr.KL(), Ma.Sub(Gr.Reg(24), Ma.K(8)), Gr.Seq(Gr.Scan.find(), Gr.Seq(Gr.When(Ma.V(Gr.T()), Gr.Scan.move()), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End())))), Ma.Let(Gr.KL(), Sh.Exp.at{0, Gr.Bulk.local(0)}, Gr.Seq(Tf.Finds(4n), Sh.Code.if{Ma.V(Gr.T()), Ma.Put(0, Gr.Bulk.local(0), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Gr.Seq(Gr.Scan.move(), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End()))), Ma.Put(0, Gr.Bulk.local(0), Ma.V(Gr.KL()), Gr.When(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End()))), Ma.End()})), Ma.End()}, vs, m, 0, {==}, looks(last, n, q, vs0, fp, rel, pc, lo, hi, base, end, ws, top, x, a, c, fq, room, hb, be, ord, r0, d0, f0, p0, Bs.W(vs, Gr.T(), 0), m, y, z, good, c0, inv, fine, kl, gl, gh, two, into, cl, ch, Tv.set.t(vs0, vs, pc, kl, gl, gh, t, two, into, cl, ch, 0, kn))))
    case 1n+(+r):
      (+ey, +ez) = i
      (q1, q2) = rst
      (+la, +ka) = q1
      (+bc, +et) = q2
      +c1 = {(%ey : Tc.Ctl(m, fp, rel, lo, hi, x, top, Me.Bit(last), U32.from_nat(1n+r), _, Cd.Low8(c)); %ez : Tc.Ctl(m, fp, rel, lo, hi, x, top, Me.Bit(last), U32.from_nat(1n+r), y, _); c0) : Tc.Ctl(m, fp, rel, lo, hi, x, top, Me.Bit(last), U32.from_nat(1n+r), Cd.Low8(a), Cd.Low8(c))}
      +kq = K.le.trans(1n+r, Nat.add(1n+r, a), Q.times2(13n, q), K.le.add(1n+r, a), K.le.trans(Nat.add(1n+r, a), hi, Q.times2(13n, q), ka, K.le.trans(hi, base, Q.times2(13n, q), hb, K.le.trans(base, end, Q.times2(13n, q), be, room))))
      out.yes(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, last, 1n+r, a, c}, Gr.M(Ma.K(Gr.At.copy())), Gr.Scan.rest(), Ma.Let(Gr.T(), Ma.K(0), Sh.Code.if{Gr.M(Ma.K(Gr.At.follow())), Ma.Let(Gr.KL(), Ma.Sub(Gr.Reg(24), Ma.K(8)), Gr.Seq(Gr.Scan.find(), Gr.Seq(Gr.When(Ma.V(Gr.T()), Gr.Scan.move()), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End())))), Ma.Let(Gr.KL(), Sh.Exp.at{0, Gr.Bulk.local(0)}, Gr.Seq(Tf.Finds(4n), Sh.Code.if{Ma.V(Gr.T()), Ma.Put(0, Gr.Bulk.local(0), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Gr.Seq(Gr.Scan.move(), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End()))), Ma.Put(0, Gr.Bulk.local(0), Ma.V(Gr.KL()), Gr.When(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End()))), Ma.End()})), Ma.End()}), vs, m, U32.from_nat(1n+r), Tc.slice(Gr.At.copy(), vs, m, rel, U32.from_nat(1n+r), Tq.rel.of(vs0, vs, rel, Tv.get.rest(vs0, vs, pc, kl, gl, gh, t, two, into, cl, ch, kn), r0), Tc.all.get(Tc.Places(fp, rel), [Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(x), Cd.Low8(top), Me.Bit(last), U32.from_nat(1n+r), y, z], 5n, m, Ts.Many(rel), U32.from_nat(1n+r), {==}, {==}, c0)), some.ne(r, Ty.fit32(1n+r, q, fq, kq)),
        rest(n, q, vs0, fp, rel, pc, lo, hi, base, end, ws, top, x, last, r, a, c, fq, room, hb, r0, d0, vs, m, inv, la, ka, bc, et, y, z, c1, good, kl, gl, gh, t, two, into, cl, ch, kn))

def bulk.is() -> {Gr.Scan.bulk() == Ma.Let(Ma.Next(), Ma.V(Ma.Pc()), Sh.Code.if{Gr.M(Ma.K(Gr.At.copy())), Gr.Scan.rest(), Ma.Let(Gr.T(), Ma.K(0), Sh.Code.if{Gr.M(Ma.K(Gr.At.follow())), Ma.Let(Gr.KL(), Ma.Sub(Gr.Reg(24), Ma.K(8)), Gr.Seq(Gr.Scan.find(), Gr.Seq(Gr.When(Ma.V(Gr.T()), Gr.Scan.move()), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End())))), Ma.Let(Gr.KL(), Sh.Exp.at{0, Gr.Bulk.local(0)}, Gr.Seq(Tf.Finds(4n), Sh.Code.if{Ma.V(Gr.T()), Ma.Put(0, Gr.Bulk.local(0), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Gr.Seq(Gr.Scan.move(), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End()))), Ma.Put(0, Gr.Bulk.local(0), Ma.V(Gr.KL()), Gr.When(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End()))), Ma.End()})), Ma.End()}), Ma.End()}) : Sh.Code}:
  {==}

def start(+n: Re.Nums, +q: Nat, +vs0: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +ws: S.Ws(), +top: Nat, +x: Nat, +last: Bool, +k: Nat, +a: Nat, +c: Nat, +fq: Sm.Pages(q), +room: Li.Le(end, Q.times2(13n, q)), +hb: Li.Le(hi, base), +be: Li.Le(base, end), +ord: Li.Le(lo, hi), +r0: B.V(vs0, Gr.Rel(), rel), +d0: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +f0: B.V(vs0, Ma.Fp(), fp), +p0: B.V(vs0, Ma.Pc(), pc), +m: Mm.Buffers, +good: Sp.Good(n, q, ws, m), +rst: Ts.Rest(lo, hi, base, Ts.Kept{ws, top, x, last, k, a, c}), +inv: Sp.Inv(Ts.Kept.pass(Ts.Kept{ws, top, x, last, k, a, c}), base, end), +fine: S.Fine(4n, Ts.Kept.pass(Ts.Kept{ws, top, x, last, k, a, c}), lo, hi, end), h: Ctls(m, fp, rel, lo, hi, top, x, last, k, a, c), g: Tv.Start(vs0)) -> Out(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, last, k, a, c}, Gr.Scan.bulk(), vs0, m):
  match h g:
    case Tuple{+y, Tuple{+z, Tuple{+c0, +i}}} Tuple{Tv.Ev{+nx, +kl, +gl, +gh, +t, +two, +into, +cl, +ch}, +kn}:
      out.let(n, q, vs0, fp, rel, pc, lo, hi, base, end, Ts.Kept{ws, top, x, last, k, a, c}, Ma.Next(), Ma.V(Ma.Pc()), Sh.Code.if{Gr.M(Ma.K(Gr.At.copy())), Gr.Scan.rest(), Ma.Let(Gr.T(), Ma.K(0), Sh.Code.if{Gr.M(Ma.K(Gr.At.follow())), Ma.Let(Gr.KL(), Ma.Sub(Gr.Reg(24), Ma.K(8)), Gr.Seq(Gr.Scan.find(), Gr.Seq(Gr.When(Ma.V(Gr.T()), Gr.Scan.move()), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End())))), Ma.Let(Gr.KL(), Sh.Exp.at{0, Gr.Bulk.local(0)}, Gr.Seq(Tf.Finds(4n), Sh.Code.if{Ma.V(Gr.T()), Ma.Put(0, Gr.Bulk.local(0), Ma.Add(Ma.V(Gr.KL()), Ma.K(8)), Gr.Seq(Gr.Scan.move(), Gr.Hold(Ma.K(Gr.At.follow()), Ma.V(Gr.T()), Ma.End()))), Ma.Put(0, Gr.Bulk.local(0), Ma.V(Gr.KL()), Gr.When(Ma.Ge(Ma.V(Gr.KL()), Gr.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.End()))), Ma.End()})), Ma.End()}), Ma.End()}, vs0, m, pc, p0,
        main(k, last, n, q, vs0, fp, rel, pc, lo, hi, base, end, ws, top, x, a, c, fq, room, hb, be, ord, r0, d0, f0, p0, Bs.W(vs0, Ma.Next(), pc), m, y, z, good, c0, i, rst, inv, fine, kl, gl, gh, t, two, into, cl, ch, Tv.set.next(vs0, vs0, nx, kl, gl, gh, t, two, into, cl, ch, pc, kn)))

def turn.at(s: Ts.Kept, +n: Re.Nums, +q: Nat, +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +vars: K.P2(B.V(vs, Ma.Fp(), fp), K.P2(B.V(vs, Gr.Rel(), rel), B.V(vs, Ma.Pc(), pc))), +size: {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs)) == True{} : Bool}, +d0: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +good: Sp.Good(n, q, Ts.Kept.words(s), m), +fq: Sm.Pages(q), +room: Li.Le(end, Q.times2(13n, q)), +ord: Li.Le(lo, hi), +hb: Li.Le(hi, base), +be: Li.Le(base, end), +ctl: Ts.Control(m, fp, rel, lo, hi, s), +rst: Ts.Rest(lo, hi, base, s), +inv: Sp.Inv(Ts.Kept.pass(s), base, end), +fine: S.Fine(4n, Ts.Kept.pass(s), lo, hi, end)) -> Out(n, q, vs, fp, rel, pc, lo, hi, base, end, s, Gr.Scan.bulk(), vs, m):
  match s:
    case Ts.Kept{+ws, +top, +x, +last, +k, +a, +c}:
      (+f0, v1) = vars
      (+r0, +p0) = v1
      start(n, q, vs, fp, rel, pc, lo, hi, base, end, ws, top, x, last, k, a, c, fq, room, hb, be, ord, r0, d0, f0, p0, m, good, rst, inv, fine, control.to(m, fp, rel, lo, hi, ws, top, x, last, k, a, c, ctl), Tv.start(vs, size))

# LAW: a turn of Scan.bulk
def turn() -> Ts.Turn():
  +n => +q => +vs => +m => +fp => +rel => +pc => +lo => +hi => +base => +end => +s => +vars => +size => +differ => +good => +fq => +room => +ord => +high => +low => +control => +rest => +inv => +fine =>
    turn.at(s, n, q, vs, m, fp, rel, pc, lo, hi, base, end, vars, size, differ, good, fq, room, ord, high, low, control, rest, inv, fine)
