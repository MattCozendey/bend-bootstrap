# A turn of one instruction, for a part of the way
# ================================================
#
# For the laws of ./lanes_done_parts.bend. LEMMA turn: the turn that runs the instruction with the operation n at the depth 0 is one of a part (Turn and Bare.at of ./lanes_part_step.bend), when n is no test, no jump, no call and no array.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/step.bend as Ms
import ../../Machine/proofs/host/mark.bend as Mk
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_ticks.bend as Tk
import ./lanes_track.bend as Tr
import ./lanes_turn_reads.bend as Re
import ../../Link/proofs/cells.bend as Ce
import ../../Machine/proofs/host/rule.bend as Qr
import ./lanes_done_parts.bend as Dp
import ./lanes_done_way.bend as Dw
import ./lanes_part_step.bend as Ps
import ./lanes_part_turn.bend as Pt
import ./lanes_says.bend as Sy
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lane_same.bend as La
import ./lanes_behind_lead.bend as Ld
import ./lanes_over_run.bend as Ov
import ./lanes_over_run.bend as Or
import ./lanes_flagged.bend as Fg
import ./lanes_steps.bend as T

def Mu() -> Data:
  Maybe<&2, U32>

# no jump to a frame
def Frameless(+k: U32) -> Data:
  Gc.And({U32.is_eq(k, Ma.Op.number(Ma.Op.jump_one{})) == False{} : Bool}, Gc.And({U32.is_eq(k, Ma.Op.number(Ma.Op.jump_two{})) == False{} : Bool}, {U32.is_eq(k, Ma.Op.number(Ma.Op.goto_one{})) == False{} : Bool}))

# what the number of the operation says
def Kind.ok(+n: U32) -> Data:
  Gc.And(Gc.And({U32.is_eq(n, 189) == False{} : Bool}, {U32.is_eq(n, 49) == False{} : Bool}), Gc.And(Gc.And(Mk.Is.other(n), {Qr.Hop.bad(False{}, n) == False{} : Bool}), Gc.And({U32.is_eq(U32.and(n, 128), 128) == False{} : Bool}, Frameless(U32.and(n, 127)))))

def bare(+pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +n: U32, +k: {U32.is_eq(U32.and(n, 128), 128) == False{} : Bool}, o: Pt.Op(v, pc, n)) -> Ps.Bare.at(S.Cpu{pc, fp, alt, sp, acc}, v):
  (+c, (r, +e)) = o
  (c, (r, (%Ce.u32.and.assoc(c, 255, 128) : {U32.is_eq(_, 128) == False{} : Bool}; %Equal.sym(U32, U32.and(c, 255), n, e) : {U32.is_eq(U32.and(_, 128), 128) == False{} : Bool}; k)))

def no.hop(+v: Mm.Buffers, +pc: U32, +n: U32, +k: {Qr.Hop.bad(False{}, n) == False{} : Bool}, o: Pt.Op(v, pc, n)) -> {Qr.Hop.at(False{}, v, Some{pc}) == False{} : Bool}:
  (+c, (+r, +e)) = o
  %Equal.sym(Mu(), Me.Read(v, 3, pc), Some{c}, r) : {Qr.Hop.word(False{}, _) == False{} : Bool}
  %Equal.sym(U32, U32.and(c, 255), n, e) : {Qr.Hop.bad(False{}, _) == False{} : Bool}
  k

# LEMMA
def frames.at(+k: U32, +xs: Tr.Vs(), +v: Mm.Buffers, h: Frameless(k)) -> Fg.Frames(k, xs, v):
  match h:
    case Tuple{+a, Tuple{+b, +c}}:
      (%Equal.sym(Bool, U32.is_eq(k, Ma.Op.number(Ma.Op.jump_one{})), False{}, a) : Gt.Only(_, Fg.Framed(Ma.XL(), Ma.XHi(), xs, v)); Unit{},
        (%Equal.sym(Bool, U32.is_eq(k, Ma.Op.number(Ma.Op.jump_two{})), False{}, b) : Gt.Only(_, Fg.Framed(Ma.YL(), Ma.YHi(), xs, v)); Unit{},
          %Equal.sym(Bool, U32.is_eq(k, Ma.Op.number(Ma.Op.goto_one{})), False{}, c) : Gt.Only(_, Fg.Framed(Ma.YL(), Ma.YHi(), xs, v)); Unit{}))

def code.of(+n: U32, +c: U32, +xs: Tr.Vs(), +e: {U32.and(c, 255) == n : U32}, +hc: La.V(xs, Ma.Code(), U32.and(c, 255)), +k: Frameless(U32.and(n, 127))) -> Frameless(U32.and(T.D(xs, Ma.Code()), 127)):
  %Equal.sym(Mu(), Me.At(U32, xs, Ma.Code(), 0), Some{U32.and(c, 255)}, hc) : Frameless(U32.and(Maybe.default(&2, U32, _, 0), 127))
  %Equal.sym(U32, U32.and(c, 255), n, e) : Frameless(U32.and(_, 127))
  k

def flagged.by(+two: Nat, +n: U32, +pc: U32, +fp: U32, +alt: U32, +acc: U32, +v: Mm.Buffers, +k: Frameless(U32.and(n, 127)), +vs: Tr.Vs(), +fr: Tr.From(two, vs, S.Cpu{pc, fp, alt, 0, acc}), +full: Gt.Full(vs), +hv: La.V(vs, Ma.Pc(), pc), o: Pt.Op(v, pc, n), h: Hp.Ex(Tr.Vs(), xs => Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, v))) -> Dp.Flagged(two, S.Cpu{pc, fp, alt, 0, acc}, v):
  match o h:
    case Tuple{+c, Tuple{+r, +e}} Tuple{+xs, +hd}:
      (vs, (xs, (fr, (hd, frames.at(U32.and(T.D(xs, Ma.Code()), 127), xs, v, code.of(n, c, xs, e, Or.head.code(vs, v, pc, c, xs, v, Ov.fits.full(vs, full), hv, r, hd), k))))))

def flagged(+two: Nat, +waits: Bool, +n: U32, +pc: U32, +fp: U32, +alt: U32, +acc: U32, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +k: Frameless(U32.and(n, 127)), +o: Pt.Op(v, pc, n), h: Pt.Sure(two, waits, S.Cpu{pc, fp, alt, 0, acc}, v, d1, u)) -> Dp.Flagged(two, S.Cpu{pc, fp, alt, 0, acc}, v):
  match h:
    case Tuple{Tuple{+us, Tuple{+ws, Tuple{Tuple{+full, Tuple{Tuple{+hv, +cu}, +tw}}, Tuple{Tuple{_, +run}, _}}}}, _}:
      flagged.by(two, n, pc, fp, alt, acc, v, k, us, (full, ((hv, cu), tw)), full, hv, o, Ld.head.of(us, v, (ws, (u, run))))

def turn(+p: Dw.Part, +waits: Bool, +n: U32, +pc: U32, +fp: U32, +alt: U32, +acc: U32, +v: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +w: Mm.Buffers, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +f: Re.Fits(Dw.Part.two(p)), +z0: S.Control.is(v, 0, 0), +k: Kind.ok(n),
  +i: Ms.Ins(Gr.U(Dw.Part.two(p)), v, pc, fp, n, e, d, x1, x2, y1, y2), t: Ms.Turns(Gr.U(Dw.Part.two(p)), pc, fp, alt, 0, acc, v, stop, pc2, fp2, alt2, sp2, acc2, w), m: Ps.Mild(v, w), s: Sy.Status(S.Cpu{pc2, fp2, alt2, sp2, acc2}, w, False{}), g: Dw.Gate(p, S.Cpu{pc, fp, alt, 0, acc}), +rg: Dp.Regs(Dw.call.of(p), v)) ->
  Gc.And(Ps.Turn(p, waits, S.Cpu{pc, fp, alt, 0, acc}, v, S.Cpu{pc2, fp2, alt2, sp2, acc2}, w), Ps.Bare.at(S.Cpu{pc, fp, alt, 0, acc}, v)):
  ((+a, +b), ((+c, +h), (+q, +nf))) = k
  +o = {Pt.op.of(Gr.U(Dw.Part.two(p)), v, pc, fp, n, e, d, x1, x2, y1, y2, i) : Pt.Op(v, pc, n)}
  +su = {Pt.sure(Dw.Part.two(p), waits, n, pc, fp, alt, 0, acc, v, stop, pc2, fp2, alt2, sp2, acc2, w, f, z0, Tk.plain(Gr.U(Dw.Part.two(p)), n, v, pc, a, fp, e, d, x1, x2, y1, y2, i), b, o, t) : Pt.Sure(Dw.Part.two(p), waits, S.Cpu{pc, fp, alt, 0, acc}, v, S.Cpu{pc2, fp2, alt2, sp2, acc2}, w)}
  ((su,
    ((m, s), (g, ((rg, (flagged(Dw.Part.two(p), waits, n, pc, fp, alt, acc, v, S.Cpu{pc2, fp2, alt2, sp2, acc2}, w, nf, o, su), Inl{Inl{no.hop(v, pc, n, h, o)}})), Pt.no.mark(v, pc, n, c, o))))), bare(pc, fp, alt, 0, acc, v, n, q, o))
