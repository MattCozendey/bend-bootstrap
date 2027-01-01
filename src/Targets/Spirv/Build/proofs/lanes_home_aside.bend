# lanes: the way back gives the state, while others still work
# ==========================================================
#
# As lanes_home_proof.bend, for N.Root.aside of lanes_now.bend: the memory of the checkpoint and its cells end at the word b, and the first lane is on its way.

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
import ./lanes_home_proof.bend as Pr
import ./lanes_pieces.bend as P
import ./lanes_spares.bend as Np
import ./lanes_quits_run.bend as Qr

# THE STATEMENT
def Aside.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+c: Ss.Call -> @+m: H.Mem() -> @+from: Nt.Wd -> @+to: Nt.Wd -> @+top: Nat -> @+full: Nat -> @+e0: Nat -> @+next0: Nt.Wd -> @+g0: Hp.Eng -> @+end: Nat -> @+next: Nt.Wd -> @+olds: H.Spots() -> @+e: U32 -> @+x: S.Cpu -> @+v: Mm.Buffers -> @+bs: Mm.Buffers -> @+b: Nat -> Gc.Le(List.length(&2, Nt.Wd, m), b) -> Gc.Le(top, b) ->
    {N.Prog.layout(g) == Tu.layout() : Rt.Layout} -> {E.Fix.layout(q) == N.Prog.layout(g) : Rt.Layout} -> Boa.Fits(N.Prog.two(g)) -> S.View.of(bs, 0n, N.Prog.two(g), v) -> N.Call.goes(c) -> Hm.Was(q, N.Prog.layout(g), m, from, to, top, full, e0, next0, g0, end, olds, bs) -> Se.Cells.told(N.Prog.nums(g), Hm.Prog.marks(g), bs, Hm.Cells(m, Hm.Space(N.Prog.layout(g), from, to, top, full, end, next, olds))) ->
      Hm.Leaves(N.Prog.nums(g), N.Prog.two(g), e, m, Hm.Space(N.Prog.layout(g), from, to, top, full, end, next, olds), x, v) -> Hm.Comes(N.Prog.nums(g), Hm.Prog.marks(g), Hm.Prog.top(g), N.Prog.two(g), c, m, Hm.Space(N.Prog.layout(g), from, to, top, full, end, next, olds), x, v) -> N.Root.aside.far(None{}, g, q, e, c, b, bs)

# LEMMA: places before hi, which is at most b
def cover(ps: H.Spots(), +lo: Nat, +hi: Nat, +b: Nat, +le: Gc.Le(hi, b), h: Gc.And(Gc.Le(lo, hi), Ap.Within(ps, lo, hi))) -> P.Cover(ps, [Gc.Spot{lo, Nat.sub(b, lo)}]):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{+l, Tuple{Tuple{+x, +y}, more}}:
      +e = {Equal.trans(Nat, Nat.add(Nat.sub(b, lo), lo), Nat.add(lo, Nat.sub(b, lo)), b, K.add.comm(Nat.sub(b, lo), lo), K.le.sub(lo, b, K.le.trans(lo, hi, b, l, le))) : {Nat.add(Nat.sub(b, lo), lo) == b : Nat}}
      (Inl{(x, (%Equal.sym(Nat, Nat.add(Nat.sub(b, lo), lo), b, e) : Gc.Le(Nat.add(n, a), _); K.le.trans(Nat.add(n, a), hi, b, y, le)))}, cover(rest, lo, hi, b, le, (l, more)))

def aged(+from: Nt.Wd, +to: Nt.Wd, +top: Nat, +e0: Nat, +olds: H.Spots(), h: Pr.Fit(from, to, top, e0, olds)) -> Gc.And(Gc.Le(Rt.Layout.old(Tu.layout()), top), Ap.Within(olds, Rt.Layout.old(Tu.layout()), top)):
  match h:
    case Tuple{Tuple{_, Tuple{_, +a}}, _}:
      (Ap.aged.le(olds, Rt.Layout.old(Tu.layout()), top, Gc.Wd.place(from), a), Ap.aged.within(olds, Rt.Layout.old(Tu.layout()), top, Gc.Wd.place(from), a))

def tight(+q: Ss.Fix, +y: Rt.Layout, +m: H.Mem(), +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e0: Nat, +next0: Nt.Wd, +g0: Hp.Eng, +e: Nat, +olds: H.Spots(), +bs: Mm.Buffers, h: Hm.Was(q, y, m, from, to, top, full, e0, next0, g0, e, olds, bs)) -> Ss.Here.tight(q, Ss.Here{m, Hm.Regs(y, from, to, top, full, e0, next0), g0, Nil{}, olds}):
  match h:
    case (t, _):
      t

def walk(+bb: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +c: Ss.Call, +m: H.Mem(), +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e0: Nat, +next0: Nt.Wd, +g0: Hp.Eng, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +e: U32, +x: S.Cpu, +v: Mm.Buffers, +bs: Mm.Buffers, +vw: S.View.of(bs, 0n, two, v), lv: Hm.Leaves(nn, two, e, m, Hm.Space(Tu.layout(), from, to, top, full, end, next, olds), x, v), cm: Hm.Comes(nn, ms, tp, two, c, m, Hm.Space(Tu.layout(), from, to, top, full, end, next, olds), x, v)) -> N.Root.walk.far(None{}, N.Prog{bb, nn, Tu.layout(), tp, two, ms}, e, c, Hm.Cells(m, Hm.Space(Tu.layout(), from, to, top, full, end, next, olds)), Hm.Space(Tu.layout(), from, to, top, full, end, next, olds), bs):
  match lv cm:
    case Tuple{(+sv, (+st, +sc)), ((+z0, (+z1, (+z2, (+z3, (+z4, (+z5, (+z6, (+z7, (+z8, (+z9, (+z10, (+z11, (+z12, _))))))))))))), (+ep, (+cl, (+ro, (+mo, +rk)))))} Tuple{+j, (+k, +way)}:
      (v, (vw, (ep, ((z0, (z1, (0, (z3, (Unit{}, {==}))))), (({==}, ({==}, {==})), (x, (v, (j, (k, ((sv, ((Ro.both.self(Nat.double(List.length(&2, Nt.Wd, m)), v, 1, 0n), ({==}, ({==}, Ro.both.self(Nat.sub(Sl.Slice.links(two), 16n), v, 0, 16n)))), (Ro.both.self(4n, v, 0, Nat.add(Sl.Slice.links(two), 96n)), (st, ((G.Mode.off(), (mo, {==})), (((G.Mode.off(), (mo, {==})), (z11, z12)), z2)))))), (((sc, Qr.size(bs, 0n, two, v, vw)), way), (rk,
        ((Nil{}, (Nil{}, ({==}, ({==}, (Unit{}, ({==}, (z6, (0, (z7, Inl{{==}}))))))))), (z4, (Unit{}, (Unit{}, ((Inr{(z5, ({==}, Np.spares(c)))}, Inl{z5}), (ro, Unit{}))))))))))))))))))

def of.prog(g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +m: H.Mem(), +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e0: Nat, +next0: Nt.Wd, +g0: Hp.Eng, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +e: U32, +x: S.Cpu, +v: Mm.Buffers, +bs: Mm.Buffers, +b: Nat, +lm: Gc.Le(List.length(&2, Nt.Wd, m), b), +tb: Gc.Le(top, b), eg: {N.Prog.layout(g) == Tu.layout() : Rt.Layout}) -> {E.Fix.layout(q) == N.Prog.layout(g) : Rt.Layout} -> Boa.Fits(N.Prog.two(g)) -> S.View.of(bs, 0n, N.Prog.two(g), v) -> N.Call.goes(c) -> Hm.Was(q, N.Prog.layout(g), m, from, to, top, full, e0, next0, g0, end, olds, bs) -> Se.Cells.told(N.Prog.nums(g), Hm.Prog.marks(g), bs, Hm.Cells(m, Hm.Space(N.Prog.layout(g), from, to, top, full, end, next, olds))) ->
    Hm.Leaves(N.Prog.nums(g), N.Prog.two(g), e, m, Hm.Space(N.Prog.layout(g), from, to, top, full, end, next, olds), x, v) -> Hm.Comes(N.Prog.nums(g), Hm.Prog.marks(g), Hm.Prog.top(g), N.Prog.two(g), c, m, Hm.Space(N.Prog.layout(g), from, to, top, full, end, next, olds), x, v) -> N.Root.aside.far(None{}, g, q, e, c, b, bs):
  match g eg:
    case N.Prog{+bb, +nn, +y, +tp, +two, +ms} +e1:
      %Equal.sym(Rt.Layout, y, Tu.layout(), e1) : {E.Fix.layout(q) == _ : Rt.Layout} -> Boa.Fits(two) -> S.View.of(bs, 0n, two, v) -> N.Call.goes(c) -> Hm.Was(q, _, m, from, to, top, full, e0, next0, g0, end, olds, bs) -> Se.Cells.told(nn, ms, bs, Hm.Cells(m, Hm.Space(_, from, to, top, full, end, next, olds))) ->
        Hm.Leaves(nn, two, e, m, Hm.Space(_, from, to, top, full, end, next, olds), x, v) -> Hm.Comes(nn, ms, tp, two, c, m, Hm.Space(_, from, to, top, full, end, next, olds), x, v) -> N.Root.aside.far(None{}, N.Prog{bb, nn, _, tp, two, ms}, q, e, c, b, bs)
      +ey => +f => +vw => +go => +was => +to2 => +lv => cm =>
        (m, (Hm.Space(Tu.layout(), from, to, top, full, end, next, olds), ((lm, cover(olds, Rt.Layout.old(Tu.layout()), top, b, tb, aged(from, to, top, e0, olds, Pr.fit.of(from, to, top, full, e0, next0, olds, Pr.layout.of(q, Hm.Regs(Tu.layout(), from, to, top, full, e0, next0), g0, m, olds, ey, tight(q, Tu.layout(), m, from, to, top, full, e0, next0, g0, end, olds, bs, was)))))), (((Pr.placed(nn, ms, q, m, from, to, top, full, end, next, olds, e0, next0, g0, bs, ey, was, to2), (({==}, {==}), Unit{})), (Pr.echo.of(nn, two, e, m, Hm.Space(Tu.layout(), from, to, top, full, end, next, olds), x, v, bs, f, vw, lv), walk(bb, nn, tp, two, ms, q, c, m, from, to, top, full, e0, next0, g0, end, next, olds, e, x, v, bs, vw, lv, cm))), (Pr.memory(bb, nn, tp, two, ms, q, c, m, from, to, top, full, e0, next0, g0, end, next, olds, e, x, v, bs, f, vw, ey, was, lv), go)))))

# LAW
def aside() -> Aside.law():
  +g => +q => +c => +m => +from => +to => +top => +full => +e0 => +next0 => +g0 => +end => +next => +olds => +e => +x => +v => +bs => +b => +lm => +tb => eg => of.prog(g, q, c, m, from, to, top, full, e0, next0, g0, end, next, olds, e, x, v, bs, b, lm, tb, eg)
