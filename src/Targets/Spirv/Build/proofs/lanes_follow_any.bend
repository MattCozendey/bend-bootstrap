# The turn of the lane that the model finds
# =========================================
#
# ./lanes_follow_turn.bend starts from a turn that the lane made. Here nothing is known of it: the rule of the model says that a plain turn may start at the place, and ./lanes_follow_host.bend makes the turn of the lane from that of
# the model. LEMMA may.back: what the model sees and the lane have the same links and the same code. LEMMA any: the turn of the lane, and both sides behind it, for each rest of the work.

import Base
import ../../Machine/proofs/may_loose.bend as Ls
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

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Good(c: Md.Cfg) -> Data:
  Fw.Good(c)

# What the model sees
# -------------------

def big.move(+m: Mm.Buffers, +z: Mm.Buffers, h: Lo.Big(m), e: {W.Size(z, 0) == W.Size(m, 0) : Mu()}) -> Lo.Big(z):
  (+n, h1) = h
  (a, l) = h1
  (n, (Equal.trans(Mu(), W.Size(z, 0), W.Size(m, 0), Some{n}, e, a), l))

def apart(+i: U32, +j: U32, +h: {U32.is_eq(j, i) == False{} : Bool}) -> {W.Apart(0, i, 0, j) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(j, i), False{}, h) : {Bool.or(Bool.not(U32.is_eq(0, 0)), Bool.not(_)) == True{} : Bool}
  {==}

# the word j of control, not 34 and not 35
def Still(+m: Mm.Buffers, +z: Mm.Buffers, +j: U32) -> Data:
  {Me.Read(z, 0, j) == Me.Read(m, 0, j) : Mu()}

def paged(+m: Mm.Buffers, b: Mm.Buffer, +p: U32, +j: U32, +bg: Lo.Big(m), +n4: {U32.is_eq(j, 34) == False{} : Bool}, +n5: {U32.is_eq(j, 35) == False{} : Bool}) -> Still(m, Su.Paged(m, b, p), j):
  match b:
    case Mm.Buffer{+s, +ws, +cs}:
      +d = {Mm.Buffer{U32.mul(p, 16384), ws, cs} : Mm.Buffer}
      +m1 = Mm.Buffers.with(m, 1, d)
      +m2 = Sv.Spirv.with_control(m1, 34, p)
      +e0 = {W.with.other(m, 1, d, 0, {==}) : {Mm.Buffers.at(m1, 0) == Mm.Buffers.at(m, 0) : Maybe<&2, Mm.Buffer>}}
      +b1 = {big.move(m, m1, bg, Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), x => W.Size.of(x), Mm.Buffers.at(m1, 0), Mm.Buffers.at(m, 0), e0)) : Lo.Big(m1)}
      +w1 = {Lo.wrote(m1, 34, p, b1, {==}) : {Me.Write(m1, 0, 34, p) == Some{m2} : Maybe<&2, Mm.Buffers>}}
      +w2 = {Lo.wrote(m2, 35, 0, big.move(m1, m2, b1, W.size(m1, 0, 34, p, m2, 0, w1)), {==}) : {Me.Write(m2, 0, 35, 0) == Some{Sv.Spirv.with_control(m2, 35, 0)} : Maybe<&2, Mm.Buffers>}}
      K.trans3(Mu(), Me.Read(Sv.Spirv.with_control(m2, 35, 0), 0, j), Me.Read(m2, 0, j), Me.Read(m1, 0, j), Me.Read(m, 0, j), W.other(m2, 0, 35, 0, Sv.Spirv.with_control(m2, 35, 0), 0, j, w2, apart(35, j, n5)), W.other(m1, 0, 34, p, m2, 0, j, w1, apart(34, j, n4)),
        Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), x => Maybe.bind(&2, Mm.Buffer, U32, x, c => Me.Read.of(c, j)), Mm.Buffers.at(m1, 0), Mm.Buffers.at(m, 0), e0))

def given.at(b: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +g: Nat, +most: U32, +j: U32, +bg: Lo.Big(m), +n4: {U32.is_eq(j, 34) == False{} : Bool}, +n5: {U32.is_eq(j, 35) == False{} : Bool}) -> Still(m, Su.Given.at(b, m, g, most), j):
  match b:
    case None{}:
      {==}
    case Some{+d}:
      paged(m, d, Sv.Spirv.grown(Some{g}, Sv.Spirv.pages(d), 0, Md.Cap(most)), j, bg, n4, n5)

def given.if(ok: Bool, +m: Mm.Buffers, +g: Nat, +most: U32, +j: U32, +bg: Lo.Big(m), +n4: {U32.is_eq(j, 34) == False{} : Bool}, +n5: {U32.is_eq(j, 35) == False{} : Bool}) -> Still(m, Su.Given.if(ok, m, g, most), j):
  match ok:
    case True{}:
      given.at(Mm.Buffers.at(m, 1), m, g, most, j, bg, n4, n5)
    case False{}:
      {==}

def sees.if(ok: Bool, +m: Mm.Buffers, +g: Nat, +most: U32, +j: U32, +bg: Lo.Big(m), +n4: {U32.is_eq(j, 34) == False{} : Bool}, +n5: {U32.is_eq(j, 35) == False{} : Bool}) -> Still(m, Bool.pick(Mm.Buffers, ok, Su.Given(m, g, most), m), j):
  match ok:
    case True{}:
      given.if(Bool.not(Nat.is_eq(g, 0n)), m, g, most, j, bg, n4, n5)
    case False{}:
      {==}

def sees.word(+us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32, +j: U32, +bg: Lo.Big(m), +n4: {U32.is_eq(j, 34) == False{} : Bool}, +n5: {U32.is_eq(j, 35) == False{} : Bool}) -> Still(m, Su.Turn.sees(us, m, r, most), j):
  sees.if(Su.Looks(us, m) && Md.Gives(most), m, Su.Gift(m, Su.Blind(us, m), r), most, j, bg, n4, n5)

# The links
# ---------

def not.low(b: Bool, +j: U32, +i: U32, +e: {U32.is_eq(j, i) == b : Bool}, +n: {U32.is_le(64, i) == False{} : Bool}, +h: Yes(U32.is_le(64, j))) -> Off(b):
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft(Off(True{}), Equal.trans(Bool, True{}, U32.is_le(64, i), False{}, Equal.sym(Bool, U32.is_le(64, i), True{}, (%Q.eq.of(j, i, e) : Yes(U32.is_le(64, _)); h)), n))

def link.in(+two: Nat, +a: Bool, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +z: Mm.Buffers, +j: U32, +x: U32, ws: L.Words(two, a, waits, m, v), +e: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +f: Fp.Fits(Gr.U(Sl.Slice.size(two)), j), w: Still(m, z, j), +h: {Me.Read(z, 0, j) == Some{x} : Mu()}) -> {Me.Read(v, 0, j) == Some{x} : Mu()}:
  (+g, +l) = f
  +hm = {Equal.trans(Mu(), Me.Read(m, 0, j), Me.Read(z, 0, j), Some{x}, Equal.sym(Mu(), Me.Read(z, 0, j), Me.Read(m, 0, j), w), h) : {Me.Read(m, 0, j) == Some{x} : Mu()}}
  Equal.trans(Mu(), Me.Read(v, 0, j), Me.Read(m, 0, j), Some{x}, Equal.sym(Mu(), Me.Read(m, 0, j), Me.Read(v, 0, j), L.word.is(two, a, waits, m, v, j, ws, e, (Gr.U(Sl.Slice.size(two)), (e, K.and.i(U32.is_lt(j, 1073741824), U32.is_lt(j, Gr.U(Sl.Slice.size(two))), Fp.small(m, j, Ip.in.read(m, j, x, hm)), l))), Ff.far(j, a, waits, g))), hm)

def fits.at(+two: Nat, +i: U32, +c: U32, +p: Nat, +e: {U32.add(i, c) == 128 : U32}, +ec: {U32.to_nat(c) == 1n+p : Nat}, +le: Fp.Nle(Nat.add(U32.to_nat(c), 64n), 128n), +l: Yes(U32.is_lt(127, Gr.U(Sl.Slice.size(two))))) -> Fp.Fits(Gr.U(Sl.Slice.size(two)), Fp.At(two, i)):
  %Equal.sym(U32, Fp.At(two, i), U32.sub(Gr.U(Sl.Slice.size(two)), c), Fp.at.is(two, i, c, e)) : Fp.Fits(Gr.U(Sl.Slice.size(two)), _)
  Fp.fits(Gr.U(Sl.Slice.size(two)), c, p, ec, le, l)

def link.fit(+two: Nat, +a: Bool, +waits: Bool, +us: Tr.Vs(), +m: Mm.Buffers, +v: Mm.Buffers, +r: Md.Rest, +most: U32, +j: U32, +x: U32, ws: L.Words(two, a, waits, m, v), +e: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +bg: Lo.Big(m), +f: Fp.Fits(Gr.U(Sl.Slice.size(two)), j), +h: {Me.Read(F.Sees(us, m, r, most), 0, j) == Some{x} : Mu()}) -> {Me.Read(v, 0, j) == Some{x} : Mu()}:
  +g = {K.p2.fst(Yes(U32.is_le(64, j)), Yes(U32.is_lt(j, Gr.U(Sl.Slice.size(two)))), f) : Yes(U32.is_le(64, j))}
  link.in(two, a, waits, m, v, F.Sees(us, m, r, most), j, x, ws, e, f, sees.word(F.Full(us, most), m, r, most, j, bg, not.low(U32.is_eq(j, 34), j, 34, {==}, {==}, g), not.low(U32.is_eq(j, 35), j, 35, {==}, {==}, g)), h)

def none.back(+two: Nat, +a: Bool, +waits: Bool, +us: Tr.Vs(), +m: Mm.Buffers, +v: Mm.Buffers, +r: Md.Rest, +most: U32, +ws: L.Words(two, a, waits, m, v), +es: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +bg: Lo.Big(m), h: N.Scan.none(F.Sees(us, m, r, most), two)) -> N.Scan.none(v, two):
  (+h1, +h2) = h
  +l = {Fp.big.size(m, Gr.U(Sl.Slice.size(two)), bg, es) : Yes(U32.is_lt(127, Gr.U(Sl.Slice.size(two))))}
  (link.fit(two, a, waits, us, m, v, r, most, Fp.At(two, 96), 0, ws, es, bg, fits.at(two, 96, 32, 31n, {==}, {==}, {==}, l), h1), link.fit(two, a, waits, us, m, v, r, most, Fp.At(two, 97), 0, ws, es, bg, fits.at(two, 97, 31, 30n, {==}, {==}, {==}, l), h2))

def bare.back(+us: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +e: {Mm.Buffers.at(z, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}, h: N.Unmarked(us, z)) -> N.Unmarked(us, v):
  (+pc, h1) = h
  (+k, h2) = h1
  (a, h3) = h2
  (b, c) = h3
  (pc, (k, (a, (Equal.trans(Mu(), Me.Read(v, 3, pc), Me.Read(z, 3, pc), Some{k}, Equal.sym(Mu(), Me.Read(z, 3, pc), Me.Read(v, 3, pc), Fp.code.same(z, v, pc, e)), b), c))))

# LEMMA
def may.back(+two: Nat, +a: Bool, +waits: Bool, +us: Tr.Vs(), +ys: Tr.Vs(), +m: Mm.Buffers, +v: Mm.Buffers, +r: Md.Rest, +most: U32, +ws: L.Words(two, a, waits, m, v), +es: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +bg: Lo.Big(m), +e3: {Mm.Buffers.at(m, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}, h: N.Turn.may(two, ys, F.Sees(us, m, r, most))) -> N.Turn.may(two, ys, v):
  match h:
    case Inl{x}:
      Inl{bare.back(ys, F.Sees(us, m, r, most), v, Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(F.Sees(us, m, r, most), 3), Mm.Buffers.at(m, 3), Mm.Buffers.at(v, 3), Mk.sees.code(F.Full(us, most), m, r, most), e3), x)}
    case Inr{y}:
      Inr{none.back(two, a, waits, us, m, v, r, most, ws, es, bg, y)}

# The turn
# --------

# the turn of the lane, and the two sides behind it, for each place that its variables give
def Any(+vs: Tr.Vs(), +two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes()) -> Type:
  Sigma<&2, &1, Tr.Vs(), ws => Sigma<&2, &1, Mm.Buffers, y => Fb.Turned(F.Full(us, most), v, ws, y) & @+d1: S.Cpu -> S.Vars.cpu(ws, d1) -> K.P2(Fw.Same(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), K.P2(F.Turn.both(two, most, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, d, v, d1, y), Fw.To.stopped(two, most, n, hs, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, Con{Fw.Rd(Fh.Half(Fb.Goal(vs, v)), False{}), ts}, gs, xs, Con{x, qs}, d1, y)))>>

def out(+vs: Tr.Vs(), +two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +ws: Tr.Vs(), +m2: Mm.Buffers, +same: Fw.Same(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), +eq: {Mk.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, 0n, Fo.Round(vs, v, ts, gs, xs, x, qs)}) : Md.Cfg}, +f1: Tr.From(two, F.Full(us, most), d), +v0: S.Control.is(v, 0, 0), +mv: N.Turn.may(two, F.Full(us, most), v), +mz: N.Turn.may(two, F.Full(us, most), F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most)), +run: Fb.Turned(F.Full(us, most), F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most), ws, m2), +left: S.Vars.has(us, Ma.Left(), 0),
  o: Fo.Out(Md.Has.host(most), two, most, n, hs, F.Full(us, most), F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most), v, ws, m2)) -> Any(vs, two, most, n, waits, hs, d, v, q, us, m, ts, gs, xs, x, qs):
  (+z0, o1) = o
  (+y, o2) = o1
  (+ry, o3) = o2
  (+t, o4) = o3
  (+sm, +sg) = o4
  (ws, (y, (ry, +d1 => c => Ft.done(vs, two, most, n, waits, d, v, d1, y, q, hs, us, m, ts, gs, xs, x, qs, ws, m2, y, same, eq, f1, v0, mv, mz, run, left, z0, ry, t, sm, sg, ({==}, c)))))

def ruled(+vs: Tr.Vs(), +two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +ws: Tr.Vs(), +m2: Mm.Buffers, +same: Fw.Same(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), +eq: {Mk.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, 0n, Fo.Round(vs, v, ts, gs, xs, x, qs)}) : Md.Cfg}, +f0: Tr.From(two, vs, d), +f1: Tr.From(two, F.Full(us, most), d), +v0: S.Control.is(v, 0, 0), +mv: N.Turn.may(two, F.Full(us, most), v), +mz: N.Turn.may(two, F.Full(us, most), F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most)), +run: Fb.Turned(F.Full(us, most), F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most), ws, m2), +left: S.Vars.has(us, Ma.Left(), 0),
  +pl: Off(Md.Plain(most)), nr: K.P2(Fn.Near(two, n, waits, hs, m, v), F.Pages.like(Md.Has.host(most), m, v)), ru: K.P2(Fo.Rule(two, most, waits, F.Full(us, most), F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most), ws, m2), Yes(Su.Turn.told(F.Full(us, most), m, F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most), most)))) -> Any(vs, two, most, n, waits, hs, d, v, q, us, m, ts, gs, xs, x, qs):
  (bn, pg) = nr
  (rl, td) = ru
  out(vs, two, most, n, waits, hs, d, v, q, us, m, ts, gs, xs, x, qs, ws, m2, same, eq, f1, v0, mv, mz, run, left, Fo.host(two, most, n, waits, hs, vs, F.Full(us, most), d, f0, f1, m, F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most), v, ws, m2, ts, gs, xs, x, qs, pl, {==}, bn, v0, pg, rl, td))

def stepped(+vs: Tr.Vs(), +two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +same: Fw.Same(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), +pe: {Mk.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most) == Su.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most) : Md.Cfg}, +f0: Tr.From(two, vs, d), +f1: Tr.From(two, F.Full(us, most), d), +v0: S.Control.is(v, 0, 0), +mv: N.Turn.may(two, F.Full(us, most), v), +mz: N.Turn.may(two, F.Full(us, most), F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most)), lo: Yes(Ls.Touches.may(Su.Turn.two(F.Full(us, most)), F.Turn.touches(F.Full(us, most), F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most)))), +h1: S.Vars.has(us, Ma.Run(), 1), +left: S.Vars.has(us, Ma.Left(), 0), +next: S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)),
  +pl: Off(Md.Plain(most)), +s: L.Sim(Md.Has.host(most), two, n, waits, hs, m, v), st: Ft.Steps1(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most)) -> Any(vs, two, most, n, waits, hs, d, v, q, us, m, ts, gs, xs, x, qs):
  (+ok, st1) = st
  (+ws, st2) = st1
  (+m2, +run) = st2
  ruled(vs, two, most, n, waits, hs, d, v, q, us, m, ts, gs, xs, x, qs, ws, m2, same, Equal.trans(Md.Cfg, Mk.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), Su.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, 0n, Fo.Round(vs, v, ts, gs, xs, x, qs)}), pe, Ft.step.eq(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most, h1, ok, ws, m2, run)), f0, f1, v0, mv, mz, run, left, pl, Ft.near.of(Md.Has.host(most), two, n, waits, hs, m, v, v0, s),
    Ft.rule.of(two, most, waits, F.Full(us, most), m, F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most), ws, m2, Fh.Half(Fb.Goal(vs, v)), ts, gs, xs, x, qs, Ft.from.two(two, F.Full(us, most), d, f1), Ft.full.next(Su.Short(us, most), us, Bool.pick(U32, waits, 0, 1), next), run, ok, lo))

def ready(+vs: Tr.Vs(), +two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +fi: {U32.to_nat(Gr.U(two)) == two : Nat}, +pl: Off(Md.Plain(most)), +f0: Tr.From(two, vs, d), +f: Tr.From(two, us, d), +s: L.Sim(Md.Has.host(most), two, n, waits, hs, m, v), +v0: S.Control.is(v, 0, 0), +h1: S.Vars.has(us, Ma.Run(), 1), +left: S.Vars.has(us, Ma.Left(), 0), +next: S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)),
  +mk: Off(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)})), +h: Good(Qr.Step(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most))) -> Any(vs, two, most, n, waits, hs, d, v, q, us, m, ts, gs, xs, x, qs):
  +f1 = {Ft.full.from(Su.Short(us, most), two, us, d, f) : Tr.From(two, F.Full(us, most), d)}
  +same = {Fs.same(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most, h) : Fw.Same(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most)}
  +pe = {Fs.plain(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most, mk) : {Mk.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most) == Su.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most) : Md.Cfg}}
  +fx = {Fe.fixed.of(Md.Has.host(most), two, n, waits, hs, m, v, s) : L.Fixed(two, n, m, v)}
  +mz = {Fp.may.of(two, F.Full(us, most), F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most), Fp.two.is(two, F.Full(us, most), fi, Ft.from.two(two, F.Full(us, most), d, f1)), Ft.guard.may(q, us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most, Su.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), h1, Fs.guard(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most, mk, h))) : N.Turn.may(two, F.Full(us, most), F.Sees(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most))}
  stepped(vs, two, most, n, waits, hs, d, v, q, us, m, ts, gs, xs, x, qs, same, pe, f0, f1, v0, may.back(two, F.Asked(v), waits, us, F.Full(us, most), m, v, Fo.Round(vs, v, ts, gs, xs, x, qs), most, Ft.words.of(Md.Has.host(most), two, n, waits, hs, m, v, s), Lr.fixed.size(two, n, m, v, fx), Lr.fixed.big(two, n, m, v, fx), Ft.code.of(two, n, m, v, fx), mz), mz, Ft.guard.own(q, us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most, Su.Step(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most), h1, Fs.guard(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most, mk, h)), h1, left, next, pl, s, Ft.steps.one(us, m, Fo.Round(vs, v, ts, gs, xs, x, qs), most, h1, (%pe : Good(_); (%same : Good(_); h))))

# LEMMA
def any(+vs: Tr.Vs(), +two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: L.Hs(), +d: S.Cpu, +v: Mm.Buffers, +q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes(), e: Fw.Env(two, most, n), +f0: Tr.From(two, vs, d), rd: Fw.Ready(two, most, n, waits, hs, us, m, d, v), +mk: Off(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)})), +h: Good(Qr.Step(q, Md.Cfg.on{us, m, 1n, Fo.Round(vs, v, ts, gs, xs, x, qs)}, most))) -> Any(vs, two, most, n, waits, hs, d, v, q, us, m, ts, gs, xs, x, qs):
  (+fi, e1) = e
  (+pl, _) = e1
  (+f, rd1) = rd
  (+s, rd2) = rd1
  (rd3, rd4) = rd2
  (+v0, +h1) = rd3
  (+left, +next) = rd4
  ready(vs, two, most, n, waits, hs, d, v, q, us, m, ts, gs, xs, x, qs, fi, pl, f0, f, s, v0, h1, left, next, mk, h)
