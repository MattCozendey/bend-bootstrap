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
import ../../Link/proofs/turn_mem.bend as Tm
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

def move.fx(f: Fx, +ws: Ss.Ws(), +ws2: Ss.Ws(), +a: Nat, +x: Nat, +x2: Nat, +y: Nat, +y2: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +fine: Fx.fine(f), +fa: Sw.Fit(a), +fx: Sw.Fit(x), +fx2: Sw.Fit(x2), +fy: Sw.Fit(y), +fy2: Sw.Fit(y2), +flat: {Ss.Flat(ws2) == Ss.Flat(ws) : Nt.Wd}, +mv: Kept(Fx.slot(f), v, u), +nw: New(Fx.n(f), Fx.slot(f), ws2, a, x2, y2, u), h: State(f, ws, a, x, y, v)) -> State(f, ws2, a, x2, y2, u):
  match f:
    case Fx{+n, +top, +tw, +gs, +pg, +max, +cs, +bank, +most}:
      move(n, top, tw, ws, ws2, gs, a, pg, max, x, x2, y, y2, cs, bank, v, u, most, K.p2.snd(Li.Le(1n, top), Li.Le(1n+Fr.Depth(cs), Nms.n16()), fine), fa, fx, fx2, fy, fy2, flat, Ss.slots(top, cs, bank, K.p2.fst(Li.Le(1n, top), Li.Le(1n+Fr.Depth(cs), Nms.n16()), fine), K.p2.snd(Li.Le(1n, top), Li.Le(1n+Fr.Depth(cs), Nms.n16()), fine)), mv, nw, h)

# Where the frame lies
# --------------------

# twice the slot, and the bounds of the slice
def Lies(+f: Fx) -> Data:
  Gc.And(Li.Le(128n, Nat.double(Fx.slot(f))), Gc.And(Li.Le(2n+Nat.double(Fx.slot(f)), Sl.Slice.links(Fx.two(f))), Sst.Lim(Fx.two(f))))

def state.room(f: Fx, +ws: Ss.Ws(), +a: Nat, +x: Nat, +y: Nat, +v: Mm.Buffers, h: State(f, ws, a, x, y, v)) -> Fr.Room(v, Fx.top(f)):
  match f:
    case Fx{_, _, _, _, _, _, _, _, _}:
      ((_, (r, _)), _) = h
      r

def lies(f: Fx, +v: Mm.Buffers, +fine: Fx.fine(f), +r: Fr.Room(v, Fx.top(f))) -> Lies(f):
  match f:
    case Fx{+n, +top, +tw, +gs, +pg, +max, +cs, +bank, +most}:
      +sl = Ss.slots(top, cs, bank, K.p2.fst(Li.Le(1n, top), Li.Le(1n+Fr.Depth(cs), Nms.n16()), fine), K.p2.snd(Li.Le(1n, top), Li.Le(1n+Fr.Depth(cs), Nms.n16()), fine))
      (Sst.frame.ge(top, Ss.Slot(cs, top, bank), cs, sl), (Sst.frame.lt(top, Ss.Slot(cs, top, bank), cs, sl), Sst.lim(top, Ss.Slot(cs, top, bank), cs, v, sl, r)))

def lies.fit(+f: Fx, h: Lies(f)) -> Sd.Fit(Fx.two(f), U32.from_nat(Fx.slot(f))):
  (+a, (+b, +c)) = h
  Sdf.fit(Fx.two(f), Fx.slot(f), a, b, c)

# What a marked turn leaves
# -------------------------

def el(+n: Lr.Nums, +g: Sd.Goal, +d: S.Cpu, +s: Sd.Row, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +b: U32, +o: U32, +ne: {U32.is_eq(b, 1) == False{} : Bool}, +c: {Bool.and(U32.is_eq(b, 0), Ts.Among(Sd.Writes(Sc.Cpu.fp(d)), o)) == False{} : Bool}, h: Sd.Turned(n, g, d, s, v, d1, u)) -> {Me.Read(u, b, o) == Me.Read(v, b, o) : Ss.Mu()}:
  (_, f) = h
  f(b, o, Inl{ne}, c)

def data(+n: Lr.Nums, +g: Sd.Goal, +d: S.Cpu, +s: Sd.Row, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Sd.Turned(n, g, d, s, v, d1, u)) -> Gc.And(Sd.After(n, g, d, s, d1, u), Sd.Held(v, u)):
  (a, _) = h
  a

# a word of the frame or below it that is none of the two
def free(+J: Nat, +two: Nat, +p: Nat, +l: Li.Le(2n+p, 3n+Nat.double(J)), +ge: Li.Le(128n, Nat.double(J)), +lt: Li.Le(2n+Nat.double(J), Sl.Slice.links(two)), +f: Sst.Lim(two), +e: {Nat.is_eq(p, Nat.double(J)) == False{} : Bool}) -> Sd.Not(U32.from_nat(J), Gu.U(p)):
  +m = Sl.Slice.links(two)
  Sdf.off(J, p, Nm.fits.le(Nms.n32(), p, 99n+m, Li.le([p, Nat.double(J), m], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.a{Li.E.k{99n}, Li.E.v{2n}}, (l, (lt, Unit{})), {==}), f), Sdf.fits.two(Nat.double(J), m, ge, lt, f), e, Gm.ne.lt(p, 2n+Nat.double(J), l))

def one.if(x: Bool, +f: Fx, +g: Sd.Goal, +pc: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Sd.Row, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d1: S.Cpu, +fit: Sd.Fit(Fx.two(f), U32.from_nat(Fx.slot(f))), +a: Sd.At(Fx.n(f), g, Dev(f, pc, alt, sp, acc), v, s), +fr: Sc.From(vs, Dev(f, pc, alt, sp, acc)), +b: N.Bulk(Fx.two(f), vs, v, ws, u), +c: S.Vars.cpu(ws, d1), +ge: Li.Le(128n, Nat.double(Fx.slot(f))), +lt: Li.Le(2n+Nat.double(Fx.slot(f)), Sl.Slice.links(Fx.two(f))), +lm: Sst.Lim(Fx.two(f)), +p: Nat, +l: Li.Le(2n+p, 3n+Nat.double(Fx.slot(f))), +e: {Nat.is_eq(p, Nat.double(Fx.slot(f))) == x : Bool}) -> Ss.Same(Fx.slot(f), v, u, p):
  match x:
    case True{}:
      Inl{e}
    case False{}:
      Inr{Inr{el(Fx.n(f), g, Dev(f, pc, alt, sp, acc), s, v, d1, u, 0, Gu.U(p), {==}, free(Fx.slot(f), Fx.two(f), p, l, ge, lt, lm, e), Sd.turn(Fx.n(f), Fx.two(f), g, Dev(f, pc, alt, sp, acc), v, s, vs, ws, u, d1, fit, a, fr, b, c))}}

def all(q: Nat, +f: Fx, +g: Sd.Goal, +pc: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Sd.Row, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d1: S.Cpu, +fit: Sd.Fit(Fx.two(f), U32.from_nat(Fx.slot(f))), +a: Sd.At(Fx.n(f), g, Dev(f, pc, alt, sp, acc), v, s), +fr: Sc.From(vs, Dev(f, pc, alt, sp, acc)), +b: N.Bulk(Fx.two(f), vs, v, ws, u), +c: S.Vars.cpu(ws, d1), +ge: Li.Le(128n, Nat.double(Fx.slot(f))), +lt: Li.Le(2n+Nat.double(Fx.slot(f)), Sl.Slice.links(Fx.two(f))), +lm: Sst.Lim(Fx.two(f)), +l: Li.Le(q, 2n+Nat.double(Fx.slot(f)))) -> Ss.Sames(q, Fx.slot(f), v, u):
  match q:
    case 0n:
      Unit{}
    case 1n++p:
      (one.if(Nat.is_eq(p, Nat.double(Fx.slot(f))), f, g, pc, alt, sp, acc, v, s, vs, ws, u, d1, fit, a, fr, b, c, ge, lt, lm, p, l, {==}), all(p, f, g, pc, alt, sp, acc, v, s, vs, ws, u, d1, fit, a, fr, b, c, ge, lt, lm, K.le.trans(p, 1n+p, 2n+Nat.double(Fx.slot(f)), K.le.succ(p, p, K.le.refl(p)), l)))

# the high word of the local 1
def high(+two: Nat, +J: Nat, h: Sd.Fit(two, U32.from_nat(J))) -> Sd.Not(U32.from_nat(J), U32.add(Ls.At(1n+J), 1)):
  ((_, (_, (_, (n, _)))), _) = h
  %Equal.sym(U32, Ls.At(1n+J), B.Local(U32.from_nat(J), 1), Sdf.one.at(J)) : Sd.Not(U32.from_nat(J), U32.add(_, 1))
  n

def moved(+f: Fx, +g: Sd.Goal, +pc: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Sd.Row, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d1: S.Cpu, +fit: Sd.Fit(Fx.two(f), U32.from_nat(Fx.slot(f))), +a: Sd.At(Fx.n(f), g, Dev(f, pc, alt, sp, acc), v, s), +fr: Sc.From(vs, Dev(f, pc, alt, sp, acc)), +b: N.Bulk(Fx.two(f), vs, v, ws, u), +c: S.Vars.cpu(ws, d1), h: Lies(f)) -> Kept(Fx.slot(f), v, u):
  (+ge, (+lt, +lm)) = h
  ((all(2n+Nat.double(Fx.slot(f)), f, g, pc, alt, sp, acc, v, s, vs, ws, u, d1, fit, a, fr, b, c, ge, lt, lm, K.le.refl(2n+Nat.double(Fx.slot(f)))),
      el(Fx.n(f), g, Dev(f, pc, alt, sp, acc), s, v, d1, u, 0, U32.add(Ls.At(1n+Fx.slot(f)), 1), {==}, high(Fx.two(f), Fx.slot(f), fit), Sd.turn(Fx.n(f), Fx.two(f), g, Dev(f, pc, alt, sp, acc), v, s, vs, ws, u, d1, fit, a, fr, b, c))),
    (el(Fx.n(f), g, Dev(f, pc, alt, sp, acc), s, v, d1, u, 3, 4, {==}, {==}, Sd.turn(Fx.n(f), Fx.two(f), g, Dev(f, pc, alt, sp, acc), v, s, vs, ws, u, d1, fit, a, fr, b, c)),
      (K.p2.fst(Tm.Same(v, u, 2), Gc.And(Tm.Same(v, u, 3), {Me.Read(u, 0, 0) == Me.Read(v, 0, 0) : Ss.Mu()}), K.p2.snd(Sd.After(Fx.n(f), g, Dev(f, pc, alt, sp, acc), s, d1, u), Sd.Held(v, u), data(Fx.n(f), g, Dev(f, pc, alt, sp, acc), s, v, d1, u, Sd.turn(Fx.n(f), Fx.two(f), g, Dev(f, pc, alt, sp, acc), v, s, vs, ws, u, d1, fit, a, fr, b, c)))),
        (Sst.size(Fx.two(f), vs, v, ws, u, 0, b), Sst.size(Fx.two(f), vs, v, ws, u, 1, b)))))

# The words of a slide
# --------------------

# the word that says where the arrays are is below the cells that a slide writes
def flat.down(n: Nat, +x: Nat, +to: Nat, +top: Nat, +ws: Ss.Ws(), +i: Nat, +j: Nat, +l: Li.Le(2n, j)) -> {Ss.Flat(Sls.Down(n, x, to, top, ws, i, j)) == Ss.Flat(ws) : Nt.Wd}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      +w = Lsl.Shift.word(x, to, top, Nt.Mem.get(ws, i))
      Equal.trans(Nt.Wd, Ss.Flat(Sls.Down(p, x, to, top, Nt.Wds.set(ws, j, w), 1n+i, 1n+j)), Ss.Flat(Nt.Wds.set(ws, j, w)), Ss.Flat(ws), flat.down(p, x, to, top, Nt.Wds.set(ws, j, w), 1n+i, 1n+j, K.le.succ(2n, j, l)), Ss.flat.set(ws, j, w, l))

# what a place of the slide says of its addresses and of those of the end
def Known(+g: Sd.Goal, +s: Sd.Row) -> Data:
  Gc.And(Gc.And(Sw.Fit(Sd.Goal.top(g)), Sw.Fit(Sd.Goal.last(g))), Gc.And(Gc.And(Sw.Fit(Sd.Row.i(s)), Sw.Fit(Sd.Row.j(s))), {Ss.Flat(Sd.Goal.e(g)) == Ss.Flat(Sd.Row.ws(s)) : Nt.Wd}))

def fit.below(+a: Nat, +top: Nat, +q: Nat, r: Sc.Room(q, top), +l: Li.Le(a, top)) -> Sw.Fit(a):
  (+fq, +le) = r
  Sm.fit.in(a, q, fq, K.le.trans(a, top, Q.times2(13n, q), l, le))

def known.at(+lo: Nat, +last: Nat, +x: Nat, +to: Nat, +top: Nat, +e: Ss.Ws(), +c: Nat, +i: Nat, +j: Nat, +ws: Ss.Ws(), +q: Nat, +r: Sc.Room(q, top), +lo2: Li.Le(2n, lo), h: Sd.Ord(Sd.Goal{lo, last, x, to, top, e}, Sd.Row{c, i, j, ws})) -> Known(Sd.Goal{lo, last, x, to, top, e}, Sd.Row{c, i, j, ws}):
  ((+ci, +cj), ((+lj, +ji), (_, (_, +de)))) = h
  +it = {(%ci : Li.Le(i, _); K.le.right(c, i)) : Li.Le(i, top)}
  +jt = K.le.trans(j, i, top, ji, it)
  +lt = {(%cj : Li.Le(_, top); %ci : Li.Le(Nat.add(c, j), _); Li.le([c, i, j], [Li.Two{Li.E.v{2n}, Li.E.v{1n}}], Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (ji, Unit{}), {==})) : Li.Le(last, top)}
  ((fit.below(top, top, q, r, K.le.refl(top)), fit.below(last, top, q, r, lt)), ((fit.below(i, top, q, r, it), fit.below(j, top, q, r, jt)),
    (%de : {Ss.Flat(_) == Ss.Flat(ws) : Nt.Wd}; flat.down(c, x, to, top, ws, i, j, K.le.trans(2n, lo, j, lo2, lj)))))

def known(+n: Lr.Nums, g: Sd.Goal, +d: S.Cpu, +v: Mm.Buffers, s: Sd.Row, +lo2: Li.Le(2n, Sd.Goal.lo(g)), a: Sd.At(n, g, d, v, s)) -> Known(g, s):
  match g s:
    case Sd.Goal{+lo, +last, +x, +to, +top, +e} Sd.Row{+c, +i, +j, +ws}:
      (+q, (+r, (_, (_, (_, (_, +o)))))) = a
      known.at(lo, last, x, to, top, e, c, i, j, ws, q, r, lo2, o)

# the words of the locals and the word 24
def new.of(+n: Lr.Nums, +J: Nat, +ws: Ss.Ws(), +i: Nat, +j: Nat, +to: Nat, +a: Nat, +u: Mm.Buffers, +cells: Ls.Words(ws, n, u, 1, 0n), h: B.Slide.has(u, U32.from_nat(J), Cd.Low8(i), Cd.Low8(j), Cd.Low8(to), Cd.Low8(a))) -> New(n, J, ws, a, i, j, u):
  ((+h0, +h1), (_, +h24)) = h
  (cells, (h24, ((%Sst.local.at(J) : {Me.Read(u, 0, _) == Some{Cd.Low8(i)} : Ss.Mu()}; h0), (%Equal.sym(U32, Ls.At(1n+J), B.Local(U32.from_nat(J), 1), Sdf.one.at(J)) : {Me.Read(u, 0, _) == Some{Cd.Low8(j)} : Ss.Mu()}; h1))))

def new.kept(+f: Fx, +g: Sd.Goal, +pc: U32, +alt: U32, +sp: U32, +acc: U32, +u: Mm.Buffers, +s: Sd.Row, a: Sd.At(Fx.n(f), g, Dev(f, pc, alt, sp, acc), u, s)) -> New(Fx.n(f), Fx.slot(f), Sd.Row.ws(s), Sd.Goal.top(g), Sd.Row.i(s), Sd.Row.j(s), u):
  (_, (_, (_, (_, ((+cells, _), (+regs, _)))))) = a
  new.of(Fx.n(f), Fx.slot(f), Sd.Row.ws(s), Sd.Row.i(s), Sd.Row.j(s), Sd.Goal.to(g), Sd.Goal.top(g), u, cells, regs)

def new.over(+f: Fx, +g: Sd.Goal, +pc: U32, +alt: U32, +sp: U32, +acc: U32, +u: Mm.Buffers, a: Sd.Over(Fx.n(f), g, Dev(f, pc, alt, sp, acc), u)) -> New(Fx.n(f), Fx.slot(f), Sd.Goal.e(g), Sd.Goal.top(g), Sd.Goal.top(g), Sd.Goal.last(g), u):
  (_, (_, (_, ((+cells, _), +regs)))) = a
  new.of(Fx.n(f), Fx.slot(f), Sd.Goal.e(g), Sd.Goal.top(g), Sd.Goal.last(g), Sd.Goal.to(g), Sd.Goal.top(g), u, cells, regs)

# LAW bulk
# --------

def Went(+f: Fx, +g: Sd.Goal, +d: S.Cpu, +s: Sd.Row, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.Alt(Gc.And({d1 == d : S.Cpu}, Hp.Ex(Sd.Row, s2 => Gc.And(Gc.And(Sd.At(Fx.n(f), g, d, u, s2), Li.Le(1n+Sd.Row.c(s2), Sd.Row.c(s))), Link(f, g, s2, u)))), Gc.And({d1 == Sc.Cpu.next(d) : S.Cpu}, Gc.And(Sd.Over(Fx.n(f), g, d, u), Last(f, g, u))))

def went.kept(+f: Fx, +g: Sd.Goal, +pc: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Sd.Row, +u: Mm.Buffers, +s2: Sd.Row, +fine: Fx.fine(f), +a2: Sd.At(Fx.n(f), g, Dev(f, pc, alt, sp, acc), u, s2), +mv: Kept(Fx.slot(f), v, u), +li: Link(f, g, s, v), k1: Known(g, s), k2: Known(g, s2)) -> Link(f, g, s2, u):
  ((+ft, _), ((+fi, +fj), +fl)) = k1
  (_, ((+fi2, +fj2), +fl2)) = k2
  move.fx(f, Sd.Row.ws(s), Sd.Row.ws(s2), Sd.Goal.top(g), Sd.Row.i(s), Sd.Row.i(s2), Sd.Row.j(s), Sd.Row.j(s2), v, u, fine, ft, fi, fi2, fj, fj2, Equal.trans(Nt.Wd, Ss.Flat(Sd.Row.ws(s2)), Ss.Flat(Sd.Goal.e(g)), Ss.Flat(Sd.Row.ws(s)), Equal.sym(Nt.Wd, Ss.Flat(Sd.Goal.e(g)), Ss.Flat(Sd.Row.ws(s2)), fl2), fl), mv, new.kept(f, g, pc, alt, sp, acc, u, s2, a2), li)

def went.last(+f: Fx, +g: Sd.Goal, +pc: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Sd.Row, +u: Mm.Buffers, +fine: Fx.fine(f), +ov: Sd.Over(Fx.n(f), g, Dev(f, pc, alt, sp, acc), u), +mv: Kept(Fx.slot(f), v, u), +li: Link(f, g, s, v), k1: Known(g, s)) -> Last(f, g, u):
  ((+ft, +fe), ((+fi, +fj), +fl)) = k1
  move.fx(f, Sd.Row.ws(s), Sd.Goal.e(g), Sd.Goal.top(g), Sd.Row.i(s), Sd.Goal.top(g), Sd.Row.j(s), Sd.Goal.last(g), v, u, fine, ft, fi, ft, fj, fe, fl, mv, new.over(f, g, pc, alt, sp, acc, u, ov), li)

def went(+f: Fx, +g: Sd.Goal, +pc: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Sd.Row, +u: Mm.Buffers, +d1: S.Cpu, +fine: Fx.fine(f), +lo2: Li.Le(2n, Sd.Goal.lo(g)), +a: Sd.At(Fx.n(f), g, Dev(f, pc, alt, sp, acc), v, s), +mv: Kept(Fx.slot(f), v, u), +li: Link(f, g, s, v), h: Sd.After(Fx.n(f), g, Dev(f, pc, alt, sp, acc), s, d1, u)) -> Went(f, g, Dev(f, pc, alt, sp, acc), s, d1, u):
  match h:
    case Inl{Tuple{+e, Tuple{+s2, Tuple{+a2, +l}}}}:
      Inl{(e, (s2, ((a2, l), went.kept(f, g, pc, alt, sp, acc, v, s, u, s2, fine, a2, mv, li, known(Fx.n(f), g, Dev(f, pc, alt, sp, acc), v, s, lo2, a), known(Fx.n(f), g, Dev(f, pc, alt, sp, acc), u, s2, lo2, a2)))))}
    case Inr{Tuple{+e, +ov}}:
      Inr{(e, (ov, went.last(f, g, pc, alt, sp, acc, v, s, u, fine, ov, mv, li, known(Fx.n(f), g, Dev(f, pc, alt, sp, acc), v, s, lo2, a))))}

def bulk.fit(+f: Fx, +g: Sd.Goal, +pc: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Sd.Row, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d1: S.Cpu, +fit: Sd.Fit(Fx.two(f), U32.from_nat(Fx.slot(f))), +a: Sd.At(Fx.n(f), g, Dev(f, pc, alt, sp, acc), v, s), +fr: Sc.From(vs, Dev(f, pc, alt, sp, acc)), +b: N.Bulk(Fx.two(f), vs, v, ws, u), +c: S.Vars.cpu(ws, d1), +fine: Fx.fine(f), +lo2: Li.Le(2n, Sd.Goal.lo(g)), +li: Link(f, g, s, v), +ls: Lies(f)) -> Went(f, g, Dev(f, pc, alt, sp, acc), s, d1, u):
  went(f, g, pc, alt, sp, acc, v, s, u, d1, fine, lo2, a, moved(f, g, pc, alt, sp, acc, v, s, vs, ws, u, d1, fit, a, fr, b, c, ls), li, K.p2.fst(Sd.After(Fx.n(f), g, Dev(f, pc, alt, sp, acc), s, d1, u), Sd.Held(v, u), data(Fx.n(f), g, Dev(f, pc, alt, sp, acc), s, v, d1, u, Sd.turn(Fx.n(f), Fx.two(f), g, Dev(f, pc, alt, sp, acc), v, s, vs, ws, u, d1, fit, a, fr, b, c))))

def fit.at(+f: Fx, +g: Sd.Goal, +s: Sd.Row, +v: Mm.Buffers, +fine: Fx.fine(f), +li: Link(f, g, s, v)) -> Lies(f):
  lies(f, v, fine, state.room(f, Sd.Row.ws(s), Sd.Goal.top(g), Sd.Row.i(s), Sd.Row.j(s), v, li))

# LAW bulk: from the state of the link in the slide, one turn with a mark
def bulk(+f: Fx, +g: Sd.Goal, +pc: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +s: Sd.Row, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d1: S.Cpu, +a: Sd.At(Fx.n(f), g, Dev(f, pc, alt, sp, acc), v, s), +fr: Sc.From(vs, Dev(f, pc, alt, sp, acc)), +b: N.Bulk(Fx.two(f), vs, v, ws, u), +c: S.Vars.cpu(ws, d1), +fine: Fx.fine(f), +lo2: Li.Le(2n, Sd.Goal.lo(g)), +li: Link(f, g, s, v)) -> Went(f, g, Dev(f, pc, alt, sp, acc), s, d1, u):
  +ls = fit.at(f, g, s, v, fine, li)
  bulk.fit(f, g, pc, alt, sp, acc, v, s, vs, ws, u, d1, lies.fit(f, ls), a, fr, b, c, fine, lo2, li, ls)
