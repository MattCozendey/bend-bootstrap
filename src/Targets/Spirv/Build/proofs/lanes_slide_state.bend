# The state of the link after a marked turn of a lane in Rt.slide
# ===============================================================
#
# lanes_slides.bend says what the marked turns of Rt.slide do on the slice alone. Here is the state of the link with them (StateInv of Link/proofs/contracts.bend, for any callers), as lanes_scan_state.bend has it for Rt.scan. LAW bulk: one
# marked turn goes from the state of the link in a slide to such a state again, or to the one of the end. LAW whole: so do any number of them. LAW ends: from any place of the slide there are such turns to the end. LAW start: a machine
# at the mark with the state of the link and a right heap (Slides) is at a place of the slide. LAW same: Native has from there the result that it has from the end.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gu
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Gm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Code/impl.bend as Cd
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/puts.bend as Pu
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/scan_state.bend as Ss
import ../../Link/proofs/slide_means.bend as Sm
import ../../Link/proofs/slide_word.bend as Sw
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/turn_spec.bend as Ts
import ./lanes_scans.bend as Sc
import ./lanes_scan_fit.bend as Sf
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ../../../../Compiler/Runtime/proofs/lane_slide.bend as Lsl
import ../../../../Compiler/Runtime/proofs/gc_slide.bend as Gsl
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Machine/proofs/marked_turn.bend as Mt
import ../../Machine/proofs/host/low.bend as Lo
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/slide_spec.bend as Sls
import ../../Link/proofs/slide_code.bend as Slc
import ../../Link/proofs/turn.bend as Tt
import ./lanes_scan_state.bend as Sst
import ./lanes_slides.bend as Sd
import ./lanes_slide_fit.bend as Sdf

# The state
# ---------

# what stays: the size of the frames, the registers, the pages, the callers
type Fx is Data:
  Fx{n: Lr.Nums, top: Nat, tw: U32, gs: List<&2, Nt.Wd>, pg: Nat, max: Nat, cs: List<&2, Fr.Saved>, bank: Bool, most: U32}

def Fx.n(f: Fx) -> Lr.Nums:
  match f:
    case Fx{n, _, _, _, _, _, _, _, _}:
      n

def Fx.top(f: Fx) -> Nat:
  match f:
    case Fx{_, top, _, _, _, _, _, _, _}:
      top

def Fx.cs(f: Fx) -> List<&2, Fr.Saved>:
  match f:
    case Fx{_, _, _, _, _, _, cs, _, _}:
      cs

# the slot of the local 0
def Fx.slot(f: Fx) -> Nat:
  match f:
    case Fx{_, +top, _, _, _, _, +cs, +bank, _}:
      Ss.Slot(cs, top, bank)

def Fx.two(+f: Fx) -> Nat:
  Nat.double(Fx.top(f))

# the callers are no more than there is room for
def Fx.fine(+f: Fx) -> Data:
  Gc.And(Li.Le(1n, Fx.top(f)), Li.Le(1n+Fr.Depth(Fx.cs(f)), Nms.n16()))

# the state of the link with the words ws, the register top a and the locals x and y
def State(f: Fx, +ws: Ss.Ws(), +a: Nat, +x: Nat, +y: Nat, +v: Mm.Buffers) -> Data:
  match f:
    case Fx{+n, +top, +tw, +gs, +pg, +max, +cs, +bank, +most}:
      Ic.StateInv(n, top, tw, ws, Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{a}), pg, max, [Nt.Wd.adr{x}, Nt.Wd.adr{y}], cs, bank, v, most)

# in the slide g at the place s, and at its end
def Link(+f: Fx, +g: Sd.Goal, +s: Sd.Row, +v: Mm.Buffers) -> Data:
  State(f, Sd.Row.ws(s), Sd.Goal.top(g), Sd.Row.i(s), Sd.Row.j(s), v)

def Last(+f: Fx, +g: Sd.Goal, +v: Mm.Buffers) -> Data:
  State(f, Sd.Goal.e(g), Sd.Goal.top(g), Sd.Goal.top(g), Sd.Goal.last(g), v)

# the machine of the lane at pc
def Dev(+f: Fx, +pc: U32, +alt: U32, +sp: U32, +acc: U32) -> S.Cpu:
  S.Cpu{pc, U32.from_nat(Fx.slot(f)), alt, sp, acc}

# Another state from this one
# ---------------------------

# all of control below the frame is the same, and so are the two high words of the locals
def Kept(+J: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  K.P2(K.P2(Ss.Ctl(1n+J, J, v, u), {Me.Read(u, 0, U32.add(Ls.At(1n+J), 1)) == Me.Read(v, 0, U32.add(Ls.At(1n+J), 1)) : Ss.Mu()}), K.P2({Me.Read(u, 3, 4) == Me.Read(v, 3, 4) : Ss.Mu()}, K.P2({Mm.Buffers.at(u, 2) == Mm.Buffers.at(v, 2) : Maybe<&2, Mm.Buffer>}, K.P2({W.Size(u, 0) == W.Size(v, 0) : Ss.Mu()}, {W.Size(u, 1) == W.Size(v, 1) : Ss.Mu()}))))

def New(+n: Lr.Nums, +J: Nat, +ws: Ss.Ws(), +a: Nat, +x: Nat, +y: Nat, +u: Mm.Buffers) -> Data:
  K.P2(Ls.Words(ws, n, u, 1, 0n), K.P2({Me.Read(u, 0, 24) == Some{Cd.Low8(a)} : Ss.Mu()}, K.P2({Me.Read(u, 0, Ls.At(J)) == Some{Cd.Low8(x)} : Ss.Mu()}, {Me.Read(u, 0, Ls.At(1n+J)) == Some{Cd.Low8(y)} : Ss.Mu()})))

def move(+n: Lr.Nums, +top: Nat, +two: U32, +ws: Ss.Ws(), +ws2: Ss.Ws(), +gs: Ss.Ws(), +a: Nat, +pg: Nat, +max: Nat, +x: Nat, +x2: Nat, +y: Nat, +y2: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +most: U32,
  +sp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +fa: Sw.Fit(a), +fx: Sw.Fit(x), +fx2: Sw.Fit(x2), +fy: Sw.Fit(y), +fy2: Sw.Fit(y2), +flat: {Ss.Flat(ws2) == Ss.Flat(ws) : Nt.Wd}, +sl: Ss.Slots(top, Ss.Slot(cs, top, bank), cs), +mv: Kept(Ss.Slot(cs, top, bank), v, u), +nw: New(n, Ss.Slot(cs, top, bank), ws2, a, x2, y2, u),
  h: State(Fx{n, top, two, gs, pg, max, cs, bank, most}, ws, a, x, y, v)) -> State(Fx{n, top, two, gs, pg, max, cs, bank, most}, ws2, a, x2, y2, u):
  (_, (+j64, +jb)) = sl
  ((+c, +c1), (+c4, (+at2, (+s0, +s1)))) = mv
  (+cells, (+n24, (+nx, +ny))) = nw
  (((+big, (+w0, (+w1, +w4))), (+room, ((+hg, (_, (+cp, (+ar, +cp2)))), ((+hx, (+hy, _)), +hc)))), (+r5, (+fz, (+b1, (+b2, (+pg1, (+gl, +gp))))))) = h
  +J = Ss.Slot(cs, top, bank)
  +e = {1n+J : Nat}
  +je = K.le.refl(1n+J)
  +s2 = {Equal.cong(Maybe<&2, Mm.Buffer>, Ss.Mu(), z => W.Size.of(z), Mm.Buffers.at(u, 2), Mm.Buffers.at(v, 2), at2) : {W.Size(u, 2) == W.Size(v, 2) : Ss.Mu()}}
  +l22 = Li.le([J], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{0n}}], Li.E.k{20n}, Li.E.v{0n}, (j64, Unit{}), {==})
  +back = Equal.sym(Nt.Wd, Ss.Flat(ws2), Ss.Flat(ws), flat)
  (((Lo.big.move(v, u, big, s0), (Ss.small(J, e, je, j64, v, u, 0n, {==}, 0, c, w0), (Ss.small(J, e, je, j64, v, u, 1n, {==}, 0, c, w1), Ss.read.to(Me.Read(u, 3, 4), Me.Read(v, 3, 4), two, c4, w4)))),
     (Fr.room.move(v, u, top, s0, c4, room),
       ((Ss.regs(gs, Nt.Reg.top(), e, J, je, n, v, u, a, a, fa, fa, 8n, {==}, Li.le([Nv.Wds.length(Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{a}))], [Li.Two{Li.E.v{0n}, Li.E.k{24n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.k{Nms.n32()}, (gl, Unit{}), {==}), j64, c, n24, hg),
          (cells, (Ss.counts(Lr.Nums.has_host(n), e, J, je, v, u, 1, Nms.n16(), pg, {==}, K.le.trans(18n, 20n, J, {==}, l22), c, s1, cp),
            (%back : Ls.Arrays(_, n, u); (Tt.words.same.buf(Nt.Flat.ws(Ss.Flat(ws)), n, v, u, 2, 0n, at2, ar), Ss.counts(Lr.Nums.has_host(n), e, J, je, v, u, 2, Nms.n18(), Nt.Flat.pages(Ss.Flat(ws)), {==}, l22, c, s2, cp2)))))),
        ((Ss.adr(n, J, v, u, x, x2, fx, fx2, Ss.high(e, J, v, u, J, je, c), nx, hx), (Ss.adr(n, 1n+J, v, u, y, y2, fy, fy2, c1, ny, hy), Unit{})), Ss.calls(cs, e, J, je, n, top, v, u, jb, Li.le([Fr.Depth(cs)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n16()}}], Li.E.v{0n}, Li.E.k{Nms.n16()}, (sp, Unit{}), {==}), c, hc))))),
    (Ss.small(J, e, je, j64, v, u, 5n, {==}, 0, c, r5), ((%back : Ce.FlatZero(u, Nv.Wds.length(Nt.Flat.ws(_))); (%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 2), Mm.Buffers.at(v, 2), at2) : Ce.BufTreeZero(_, Nat.double(Nv.Wds.length(Nt.Flat.ws(Ss.Flat(ws))))); fz)),
      (Gw.size.bound.same(v, u, 1, most, s1, b1), (Gw.size.bound.same(v, u, 2, most, s2, b2), (pg1, (gl, gp)))))))
