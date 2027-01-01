# lanes: the first lane is back at the checkpoint, the proof (lanes_home.bend)
# ===========================================================================

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/rel.bend as Lr
import ../../tuning.bend as Tu
import ./lanes_spares.bend as Np
import ./lanes_quits_run.bend as Qr
import ./lanes_state.bend as S
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/group.bend as Sl
import ./lanes_words.bend as Lw
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_holds.bend as H
import ./lanes_ground.bend as E
import ./lanes_boots_act.bend as Boa
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ./lanes_apart.bend as Ap
import ./lanes_memory.bend as Em
import ./lanes_real_offer.bend as Ro
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_home.bend as Hm

# The places
# ----------

def Fit(+from: Nt.Wd, +to: Nt.Wd, +top: Nat, +e0: Nat, +olds: H.Spots()) -> Data:
  Gc.And(Gc.Regs.aged(from, to, olds, Rt.Layout.old(Tu.layout()), top), Gc.Le(top, e0))

def fit.of(+from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e0: Nat, +next0: Nt.Wd, +olds: H.Spots(), h: Gc.Regs.fit(Tu.layout(), Hm.Regs(Tu.layout(), from, to, top, full, e0, next0), Nil{}, olds)) -> Fit(from, to, top, e0, olds):
  match h:
    case Inl{(_, (_, (_, (ag, te))))}:
      (ag, te)
    case Inr{(a, _)}:
      K.ff((Fit(from, to, top, e0, olds)), a)

def aged.old(+from: Nt.Wd, +to: Nt.Wd, +top: Nat, +olds: H.Spots(), h: Gc.Regs.aged(from, to, olds, Rt.Layout.old(Tu.layout()), top)) -> Gc.Le(Rt.Layout.old(Tu.layout()), top):
  match h:
    case (_, (_, a)):
      Ap.aged.le(olds, Rt.Layout.old(Tu.layout()), top, Gc.Wd.place(from), a)

def old.end(+from: Nt.Wd, +to: Nt.Wd, +top: Nat, +e0: Nat, +end: Nat, +olds: H.Spots(), +le: Gc.Le(e0, end), h: Fit(from, to, top, e0, olds)) -> Gc.Le(Rt.Layout.old(Tu.layout()), end):
  match h:
    case (a, t):
      K.le.trans(Rt.Layout.old(Tu.layout()), top, end, aged.old(from, to, top, olds, a), K.le.trans(top, e0, end, t, le))

def top.end(+from: Nt.Wd, +to: Nt.Wd, +top: Nat, +e0: Nat, +end: Nat, +olds: H.Spots(), +le: Gc.Le(e0, end), h: Fit(from, to, top, e0, olds)) -> Gc.Le(top, end):
  match h:
    case (_, t):
      K.le.trans(top, e0, end, t, le)

# LEMMA: the places are those of one lane
def fine(+m: H.Mem(), +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +e0: Nat, +le: Gc.Le(e0, end), h: Fit(from, to, top, e0, olds)) -> S.Cells.fine(Tu.layout(), Hm.Cells(m, Hm.Space(Tu.layout(), from, to, top, full, end, next, olds))):
  match h:
    case (a, t):
      ((({==}, Inl{({==}, ({==}, ({==}, (a, K.le.trans(top, e0, end, t, le)))))}), Unit{}), (({==}, (Unit{}, (Unit{}, Unit{}))), {==}))

def add.sub(+a: Nat, +b: Nat, +c: Nat, +le: Gc.Le(a, b), +bc: Gc.Le(b, c)) -> Gc.Le(Nat.add(Nat.sub(b, a), a), c):
  %K.add.comm(a, Nat.sub(b, a)) : Gc.Le(_, c)
  %Equal.sym(Nat, Nat.add(a, Nat.sub(b, a)), b, K.le.sub(a, b, le)) : Gc.Le(_, c)
  bc

# and they are in the memory
def real(+m: H.Mem(), +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +bs: Mm.Buffers, +n: U32, +size: {W.Size(bs, 1) == Some{n} : Maybe<&2, U32>}, +oe: Gc.Le(Rt.Layout.old(Tu.layout()), end), +en: Gc.Le(end, U32.to_nat(U32.shrn(n, 1n)))) -> N.Cells.real(Tu.layout(), bs, Hm.Cells(m, Hm.Space(Tu.layout(), from, to, top, full, end, next, olds))):
  +hi = U32.to_nat(U32.shrn(n, 1n))
  +on = {K.le.trans(Rt.Layout.old(Tu.layout()), end, hi, oe, en) : Gc.Le(Rt.Layout.old(Tu.layout()), hi)}
  (({==}, ({==}, ({==}, Unit{}))), (n, (size, ((K.le.of_zero(Nat.sub(Rt.Layout.start(Tu.layout()), S.Watch.words())), K.le.trans(Nat.add(S.Watch.words(), Nat.sub(Rt.Layout.start(Tu.layout()), S.Watch.words())), Rt.Layout.old(Tu.layout()), hi, {==}, on)),
    ((K.le.of_zero(Rt.Layout.start(Tu.layout())), K.le.trans(Nat.add(Nat.sub(Nat.add(Rt.Layout.spare(Tu.layout()), Rt.Layout.lim(Tu.layout())), Rt.Layout.start(Tu.layout())), Rt.Layout.start(Tu.layout())), Rt.Layout.old(Tu.layout()), hi, {==}, on)),
      ((K.le.of_zero(Rt.Layout.old(Tu.layout())), add.sub(Rt.Layout.old(Tu.layout()), end, hi, oe, en)), Unit{}))))))

# The words
# ---------

def link.on(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +j: U32, +a: U32, +f: Boa.Fits(two), +vw: S.View.of(bs, 0n, two, v), h: S.Link.is(v, two, j, a)) -> S.Link.is(bs, two, j, a):
  Boa.view.read(v, bs, two, U32.add(Gr.U(Sl.Slice.links(two)), j), a, f, vw, h)

def layout.of(q: Ss.Fix, r: Gc.Regs, g: Hp.Eng, +m: H.Mem(), +olds: H.Spots(), ey: {E.Fix.layout(q) == Tu.layout() : Rt.Layout}, h: Ss.Here.tight(q, Ss.Here{m, r, g, Nil{}, olds})) -> Gc.Regs.fit(Tu.layout(), r, Nil{}, olds):
  E.fit.of(q, Tu.layout(), m, r, g, Nil{}, olds, ey, h)

# LEMMA: the task goes on
def goes(+bb: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +c: Ss.Call, +m: H.Mem(), +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e0: Nat, +next0: Nt.Wd, +g0: Hp.Eng, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +e: U32, +x: S.Cpu, +v: Mm.Buffers, +bs: Mm.Buffers, +vw: S.View.of(bs, 0n, two, v), lv: Hm.Leaves(nn, two, e, m, Hm.Space(Tu.layout(), from, to, top, full, end, next, olds), x, v), cm: Hm.Comes(nn, ms, tp, two, c, m, Hm.Space(Tu.layout(), from, to, top, full, end, next, olds), x, v)) -> N.Task.goes(N.Prog{bb, nn, Tu.layout(), tp, two, ms}, e, Nil{}, Hm.Cells(m, Hm.Space(Tu.layout(), from, to, top, full, end, next, olds)), bs, S.Task{None{}, S.Hand.runs{0n}, S.Point.call{c}, Nil{}}):
  match lv cm:
    case Tuple{(+sv, (+st, +sc)), ((+z0, (+z1, (+z2, (+z3, (+z4, (+z5, (+z6, (+z7, (+z8, (+z9, (+z10, (+z11, (+z12, _))))))))))))), (+ep, (+cl, (+ro, (+mo, +rk)))))} Tuple{+j, (+k, +way)}:
      (Unit{}, (v, (vw, (ep, ((z0, (z1, (0, (z3, (Unit{}, {==}))))), (Hm.Space(Tu.layout(), from, to, top, full, end, next, olds), ({==}, Inr{Inl{(({==}, ({==}, {==})), (x, (v, (j, (k, ((sv, ((Ro.both.self(Nat.double(List.length(&2, Nt.Wd, m)), v, 1, 0n), ({==}, ({==}, Ro.both.self(Nat.sub(Sl.Slice.links(two), 16n), v, 0, 16n)))), (Ro.both.self(4n, v, 0, Nat.add(Sl.Slice.links(two), 96n)), (st, ((G.Mode.off(), (mo, {==})), (((G.Mode.off(), (mo, {==})), (z11, z12)), z2)))))), (((sc, Qr.size(bs, 0n, two, v, vw)), way), (rk,
        ((Nil{}, (Nil{}, ({==}, ({==}, (Unit{}, ({==}, (z6, (0, (z7, Inl{{==}}))))))))), (z4, (Unit{}, (Unit{}, ((Inr{(z5, ({==}, Np.spares(c)))}, Inl{z5}), (ro, Unit{}))))))))))))))}})))))))

def pages.of(+e0: Nat, +end: Nat, +bs: Mm.Buffers, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +next: Nt.Wd, +olds: H.Spots(), h: Hp.Ex(Nat, p => Gc.And({end == Nat.mul(p, N.Page.words()) : Nat}, Gc.And(Gc.Le(Rt.Layout.pages(Tu.layout()), p), Gc.Le(p, N.Pages.most())))), te: Gc.Le(top, end)) -> N.Spaces.pages([S.Lane{0n, Hm.Space(Tu.layout(), from, to, top, full, end, next, olds)}], Tu.layout()):
  (h, (te, Unit{}))

def class.of(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +f: Boa.Fits(two), +vw: S.View.of(bs, 0n, two, v), h: N.Class.now(v, two)) -> N.Root.rests([S.Lane{0n, Hm.Space(Tu.layout(), from, to, top, full, end, next, olds)}], Tu.layout(), two, bs, G.Mode.off(), None{}, 0n):
  match h:
    case (+a, (l, _)):
      Inr{(a, (link.on(two, v, bs, G.At.class(), a, f, vw, l), ({==}, ({==}, {==}))))}

# LEMMA: there is no checkpoint
def memory(+bb: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +c: Ss.Call, +m: H.Mem(), +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e0: Nat, +next0: Nt.Wd, +g0: Hp.Eng, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +e: U32, +x: S.Cpu, +v: Mm.Buffers, +bs: Mm.Buffers, +f: Boa.Fits(two), +vw: S.View.of(bs, 0n, two, v), +ey: {E.Fix.layout(q) == Tu.layout() : Rt.Layout}, was: Hm.Was(q, Tu.layout(), m, from, to, top, full, e0, next0, g0, end, olds, bs), lv: Hm.Leaves(nn, two, e, m, Hm.Space(Tu.layout(), from, to, top, full, end, next, olds), x, v)) -> N.Memory.now(N.Prog{bb, nn, Tu.layout(), tp, two, ms}, q, Hm.Cells(m, Hm.Space(Tu.layout(), from, to, top, full, end, next, olds)), bs, G.Mode.off(), None{}):
  match was lv:
    case Tuple{+t, (+le, (+pg, _))} Tuple{_, ((_, (_, (_, (_, (_, (_, (_, (_, (+z8, (+z9, (+z10, _))))))))))), (_, (+cl, (_, (_, +kp)))))}:
      ((0n, (link.on(two, v, bs, G.At.ground(), 0, f, vw, z8), (({==}, ({==}, {==})), ((0n, (link.on(two, v, bs, G.At.hole(), 0, f, vw, z9), Inl{{==}})), (link.on(two, v, bs, G.At.last(), 0, f, vw, z10), class.of(two, v, bs, from, to, top, full, end, next, olds, f, vw, cl), (Unit{}, kp)))))),
        (pages.of(e0, end, bs, from, to, top, full, next, olds, pg, top.end(from, to, top, e0, end, olds, le, fit.of(from, to, top, full, e0, next0, olds, layout.of(q, Hm.Regs(Tu.layout(), from, to, top, full, e0, next0), g0, m, olds, ey, t)))), ({==}, Em.first.back(q, Ss.Here{m, Hm.Regs(Tu.layout(), from, to, top, full, e0, next0), g0, Nil{}, olds}, Rt.Layout.start(Tu.layout()), Rt.Layout.lim(Tu.layout()), from, to, top, full, e0, next0, end, next, le, {==}, t))))

def echo.of(+nn: Lr.Nums, +two: Nat, +e: U32, +m: H.Mem(), +s: S.Space, +x: S.Cpu, +v: Mm.Buffers, +bs: Mm.Buffers, +f: Boa.Fits(two), +vw: S.View.of(bs, 0n, two, v), h: Hm.Leaves(nn, two, e, m, s, x, v)) -> S.Link.is(bs, two, G.At.echo(), 0):
  match h:
    case (_, ((_, (_, (a, _))), _)):
      link.on(two, v, bs, G.At.echo(), 0, f, vw, a)

def places(+q: Ss.Fix, +m: H.Mem(), +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +e0: Nat, +next0: Nt.Wd, +g0: Hp.Eng, +bs: Mm.Buffers, +ey: {E.Fix.layout(q) == Tu.layout() : Rt.Layout}, was: Hm.Was(q, Tu.layout(), m, from, to, top, full, e0, next0, g0, end, olds, bs)) -> Gc.And(S.Cells.fine(Tu.layout(), Hm.Cells(m, Hm.Space(Tu.layout(), from, to, top, full, end, next, olds))), N.Cells.real(Tu.layout(), bs, Hm.Cells(m, Hm.Space(Tu.layout(), from, to, top, full, end, next, olds)))):
  match was:
    case (+t, (+le, (_, (+n, (+size, +en))))):
      +ft = {fit.of(from, to, top, full, e0, next0, olds, layout.of(q, Hm.Regs(Tu.layout(), from, to, top, full, e0, next0), g0, m, olds, ey, t)) : Fit(from, to, top, e0, olds)}
      (fine(m, from, to, top, full, end, next, olds, e0, le, ft), real(m, from, to, top, full, end, next, olds, bs, n, size, old.end(from, to, top, e0, end, olds, le, ft), en))

def placed.of(-A: Data, -B: Data, -C: Data, h: Gc.And(A, B), t: C) -> Gc.And(A, Gc.And(B, C)):
  match h:
    case (a, b):
      (a, (b, t))

def placed(+nn: Lr.Nums, +ms: Lw.Marks(), +q: Ss.Fix, +m: H.Mem(), +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +e0: Nat, +next0: Nt.Wd, +g0: Hp.Eng, +bs: Mm.Buffers, +ey: {E.Fix.layout(q) == Tu.layout() : Rt.Layout}, was: Hm.Was(q, Tu.layout(), m, from, to, top, full, e0, next0, g0, end, olds, bs), told: Se.Cells.told(nn, ms, bs, Hm.Cells(m, Hm.Space(Tu.layout(), from, to, top, full, end, next, olds)))) -> Gc.And(S.Cells.fine(Tu.layout(), Hm.Cells(m, Hm.Space(Tu.layout(), from, to, top, full, end, next, olds))), Gc.And(N.Cells.real(Tu.layout(), bs, Hm.Cells(m, Hm.Space(Tu.layout(), from, to, top, full, end, next, olds))), Se.Cells.told(nn, ms, bs, Hm.Cells(m, Hm.Space(Tu.layout(), from, to, top, full, end, next, olds))))):
  placed.of(S.Cells.fine(Tu.layout(), Hm.Cells(m, Hm.Space(Tu.layout(), from, to, top, full, end, next, olds))), N.Cells.real(Tu.layout(), bs, Hm.Cells(m, Hm.Space(Tu.layout(), from, to, top, full, end, next, olds))), Se.Cells.told(nn, ms, bs, Hm.Cells(m, Hm.Space(Tu.layout(), from, to, top, full, end, next, olds))), places(q, m, from, to, top, full, end, next, olds, e0, next0, g0, bs, ey, was), told)

def of.prog(g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +m: H.Mem(), +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e0: Nat, +next0: Nt.Wd, +g0: Hp.Eng, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +e: U32, +x: S.Cpu, +v: Mm.Buffers, +bs: Mm.Buffers, eg: {N.Prog.layout(g) == Tu.layout() : Rt.Layout}) -> {E.Fix.layout(q) == N.Prog.layout(g) : Rt.Layout} -> Boa.Fits(N.Prog.two(g)) -> S.View.of(bs, 0n, N.Prog.two(g), v) -> N.Call.goes(c) -> Hm.Was(q, N.Prog.layout(g), m, from, to, top, full, e0, next0, g0, end, olds, bs) -> Se.Cells.told(N.Prog.nums(g), Hm.Prog.marks(g), bs, Hm.Cells(m, Hm.Space(N.Prog.layout(g), from, to, top, full, end, next, olds))) ->
    Hm.Leaves(N.Prog.nums(g), N.Prog.two(g), e, m, Hm.Space(N.Prog.layout(g), from, to, top, full, end, next, olds), x, v) -> Hm.Comes(N.Prog.nums(g), Hm.Prog.marks(g), Hm.Prog.top(g), N.Prog.two(g), c, m, Hm.Space(N.Prog.layout(g), from, to, top, full, end, next, olds), x, v) -> N.Root.back(g, q, e, c, bs):
  match g eg:
    case N.Prog{+bb, +nn, +y, +tp, +two, +ms} +e1:
      %Equal.sym(Rt.Layout, y, Tu.layout(), e1) : {E.Fix.layout(q) == _ : Rt.Layout} -> Boa.Fits(two) -> S.View.of(bs, 0n, two, v) -> N.Call.goes(c) -> Hm.Was(q, _, m, from, to, top, full, e0, next0, g0, end, olds, bs) -> Se.Cells.told(nn, ms, bs, Hm.Cells(m, Hm.Space(_, from, to, top, full, end, next, olds))) ->
        Hm.Leaves(nn, two, e, m, Hm.Space(_, from, to, top, full, end, next, olds), x, v) -> Hm.Comes(nn, ms, tp, two, c, m, Hm.Space(_, from, to, top, full, end, next, olds), x, v) -> N.Root.back(N.Prog{bb, nn, _, tp, two, ms}, q, e, c, bs)
      +ey => +f => +vw => +go => +was => +to2 => +lv => cm =>
        (m, (Hm.Space(Tu.layout(), from, to, top, full, end, next, olds), (((placed(nn, ms, q, m, from, to, top, full, end, next, olds, e0, next0, g0, bs, ey, was, to2), (({==}, {==}), Unit{})), (echo.of(nn, two, e, m, Hm.Space(Tu.layout(), from, to, top, full, end, next, olds), x, v, bs, f, vw, lv), goes(bb, nn, tp, two, ms, q, c, m, from, to, top, full, e0, next0, g0, end, next, olds, e, x, v, bs, vw, lv, cm))), (memory(bb, nn, tp, two, ms, q, c, m, from, to, top, full, e0, next0, g0, end, next, olds, e, x, v, bs, f, vw, ey, was, lv), go))))

# LAW
def home() -> Hm.Home.law():
  +g => +q => +c => +m => +from => +to => +top => +full => +e0 => +next0 => +g0 => +end => +next => +olds => +e => +x => +v => +bs => eg => of.prog(g, q, c, m, from, to, top, full, e0, next0, g0, end, next, olds, e, x, v, bs, eg)
