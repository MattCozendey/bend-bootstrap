# The turn in front of a body that the machine may leave
# ======================================================
#
# ./layout.bend, Lead: a jump to such a function comes to an instruction that goes to the code. It is one turn, and the same state.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/lane.bend as L
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Sure
import ../../Machine/proofs/host/awake.bend as Aw
import ./rel.bend as Re
import ./block.bend as Bl
import ./buffers.bend as Bf
import ./step.bend as Sp
import ./state.bend as St
import ./frames.bend as Fr
import ./refs.bend as Rf
import ./may_slots.bend as Ms
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/writes.bend as W
import ./layout.bend as Ly
import ./control.bend as Ct
import ./exp.bend as Ex
import ./host_step.bend as Hs
import ./contracts.bend as Ic
import ./ins_step.bend as Is

# the instruction goes 8 words on, as without its mark
def does(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) ->
  S.Does(189, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, False{}, U32.add(pc, d), fp, alt, sp, acc, d, x1, x2, fp, 0, m):
  +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w,
    ({==},
      S.Op.quiet(189, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

# the operands
# ------------
# Its halves name two locals of the frame. Nobody asks what they are, and the frame has them.

def Slot(+m: Mm.Buffers, +fp: U32, +pc: U32, +i: U32) -> Data:
  Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, h => O.Arg(O.Mode.local{}, i, 0, pc, fp, m, l, h)>>

def slot.of(+m: Mm.Buffers, +i: Nat, +fp: Nat, +pc: U32, +ok: My.Yes(My.Loads(St.At(Nat.add(i, fp)))),
  a: Sigma<&2, &2, U32, l => F.At(m, 0, St.At(Nat.add(i, fp)), l)>, b: Sigma<&2, &2, U32, h => F.At(m, 0, U32.add(St.At(Nat.add(i, fp)), 1), h)>) -> Slot(m, U32.from_nat(fp), pc, U32.from_nat(i)):
  (+l, hl) = a
  (+h, hh) = b
  (l, (h, ((%St.at.place(i, fp) : My.Yes(My.Loads(_)); ok), (%St.at.place(i, fp) : O.Two(m, 0, _, l, h); (hl, hh)))))

def slot.in(+m: Mm.Buffers, +i: Nat, +fp: Nat, +pc: U32, ok: My.Yes(My.Loads(St.At(Nat.add(i, fp)))), h: K.P2(W.In(m, 0, St.At(Nat.add(i, fp))), W.In(m, 0, U32.add(St.At(Nat.add(i, fp)), 1)))) -> Slot(m, U32.from_nat(fp), pc, U32.from_nat(i)):
  (h0, h1) = h
  slot.of(m, i, fp, pc, ok, Rf.read.in(m, 0, St.At(Nat.add(i, fp)), h0), Rf.read.in(m, 0, U32.add(St.At(Nat.add(i, fp)), 1), h1))

def slot(+m: Mm.Buffers, +top: Nat, +sp: Nat, +bank: Bool, +i: Nat, +pc: U32, +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, Nu.n16()), +hi: Li.Le(1n+i, top)) -> Slot(m, U32.from_nat(Fr.Fp(sp, top, bank)), pc, U32.from_nat(i)):
  +fp = Fr.Fp(sp, top, bank)
  +lt = {(%K.add.comm(fp, i) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, i, hsp, hi)) : Li.Le(1n+Nat.add(i, fp), Fr.Frame.end(top))}
  slot.in(m, i, fp, pc, Ms.loads(Nat.add(i, fp), Fr.room.fits(m, top, Nat.add(i, fp), hr, lt), Li.le([i, fp], [Li.Two{Li.E.k{Nu.n64()}, Li.E.v{1n}}], Li.E.k{25n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})),
    Fr.room.in.slot(m, top, Nat.add(i, fp), hr, lt))

def Reads(+m: Mm.Buffers, +pc: U32, +fp: U32) -> Data:
  Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m, pc, fp, 189, 0, 8, xl, xh, yl, yh)>>>>

def ins(+m: Mm.Buffers, +pc: U32, +fp: U32, h: Ly.Front(m, pc), x: Slot(m, fp, pc, 3), y: Slot(m, fp, pc, 0)) -> Reads(m, pc, fp):
  (_, (a0, (a1, (a2, (a3, _))))) = h
  (+xl, (+xh, ax)) = x
  (+yl, (+yh, ay)) = y
  (xl, (xh, (yl, (yh, (189, (3, (0, (O.Mode.local{}, (O.Mode.local{}, ((a0, (a1, (a2, a3))), (({==}, ({==}, ({==}, {==}))), (ax, ay))))))))))))

def at.same3(+m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +w: U32, +s3: Bl.Same3(m, m2), h: F.At(m, 3, pc, w)) -> F.At(m2, 3, pc, w):
  K.p2.fst(F.At(m2, 3, pc, w), Unit, Bl.code.same3([w], m, m2, pc, s3, (h, Unit{})))

def front.same3(+m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +s3: Bl.Same3(m, m2), h: Ly.Front(m, pc)) -> Ly.Front(m2, pc):
  (+x, (a0, (a1, (a2, (a3, a4))))) = h
  (x, (at.same3(m, m2, pc, 189, s3, a0), (at.same3(m, m2, U32.add(pc, 1), 3, s3, a1), (at.same3(m, m2, U32.add(pc, 2), 0, s3, a2), (at.same3(m, m2, U32.add(pc, 3), 8, s3, a3), at.same3(m, m2, U32.add(pc, 4), x, s3, a4))))))

# the turn
def exec(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s125: Ct.Same125(m, m2), hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  up: Aw.Up(Sure.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, b, Sp.Rest(ts, io)),
  hi: Reads(m2, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)))) ->
  Ct.GoStep(n, top, two, s, vs, cs, bank, U32.add(pc, 8), c, m, acc, io, most):
  (+xl, (+xh, (+yl, (+yh, i)))) = hi
  +sp = U32.from_nat(Fr.Depth(cs))
  +fp = U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank))
  +alt = U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank))
  +at2 = Aw.going(Sure.Steps(k, c, most), left, two, pc, fp, alt, sp, acc, m2, U32.add(pc, 8), fp, alt, sp, acc, m2, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, up,
    D.none(189, two, pc, fp, alt, sp, acc, 0, 8, xl, xh, yl, yh, m2, False{}, U32.add(pc, 8), fp, alt, sp, acc, 8, xl, xh, fp, m2, i, does(two, pc, fp, alt, sp, acc, 0, 8, xl, xh, yl, yh, m2), ({==}, {==})))
  (1n+k, (m2, (hk, (s3, (s125, (hi2,
    %Equal.sym(Md.Cfg, Sure.Steps(1n+k, c, most), Sure.Step(Sure.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
      Sp.At(_, m2, U32.add(pc, 8), fp, alt, sp, two, acc, io);
    at2))))))

def woke(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32, +h4: Li.Le(4n, top), +hr: Fr.Room(m, top),
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top), hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), hf: Ly.Front(m, pc),
  wk: Ex.WokeCalm5(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most)) ->
  Ct.GoStep(n, top, two, s, vs, cs, bank, U32.add(pc, 8), c, m, acc, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, (+er5, up)))))))))) = wk
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +sp = Fr.Depth(cs)
  +r2 = Fr.room.low(ws, m, m2, top, lw, hr)
  exec(n, top, two, s, vs, cs, bank, c, k, m, m2, pc, acc, left, b, ts, io, most, hk, s3, Ct.same125.low(ws, m, m2, lw, er5),
    Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi), up, ins(m2, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), front.same3(m, m2, pc, s3, hf),
      slot(m2, top, sp, bank, 3n, pc, r2, hsp, h4), slot(m2, top, sp, bank, 0n, pc, r2, hsp, K.le.trans(1n, 4n, top, {==}, h4))))

def step(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +h4: Li.Le(4n, top), +hgs: Li.Le(Nv.Wds.length(St.State.regs(s)), 8n), +hvs: Li.Le(Nv.Wds.length(vs), top), +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), hf: Ly.Front(m, pc), at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io)) ->
  Ct.GoStep(n, top, two, s, vs, cs, bank, U32.add(pc, 8), c, m, acc, io, most):
  (calm, (+hr, _)) = hi
  +sp = Fr.Depth(cs)
  woke(n, top, two, s, vs, cs, bank, c, m, pc, acc, io, most, h4, hr, (hgs, (hvs, hsp)), hi, hf,
    Ex.wake.same5(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io, most, calm, Fr.fp.ne0(m, sp, top, bank, hr, hsp, K.le.trans(1n, 4n, top, {==}, h4)), at))

# A jump that comes there
# -----------------------

def swap(+at: U32) -> {U32.add(U32.add(at, 1), 8) == U32.add(U32.add(at, 8), 1) : U32}:
  Gr.eq([], [at], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{1}}, Gr.G.k{8}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{8}}, Gr.G.k{1}}, {==})

def jump.go(+b: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +at: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32, +k1: Nat, +hge: L.Le(1n, k1), +hk: L.Le(k1, b), +s3: Bl.Same3(m, m1),
  +si: Ic.StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), ws_out, cs, Bool.not(bank), m1, most),
  h: Ct.GoStep(n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, ws_out, cs, Bool.not(bank), U32.add(U32.add(at, 1), 8), Sure.Steps(k1, c, most), m1, acc, io, most)) ->
  Is.JumpOut5(Nat.add(b, 2n), n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, U32.add(at, 8), c, m, acc, io, most):
  (+k2, (+m2, (+hk2, (+s3_2, (s125, (hi2, at2)))))) = h
  (Nat.add(k1, k2), (m2,
    (Li.le([k1, k2], [Li.Two{Li.E.k{1n}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (hge, Unit{}), {==}),
      (Ct.le.add(k1, b, k2, 2n, hk, hk2), (Bf.trans(3, m2, m1, m, s3_2, s3),
        (Is.state_inv.of_same125(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), ws_out, ws_out, cs, cs, Bool.not(bank), Bool.not(bank), m1, m2, most, s125, hi2, si),
          (%Equal.sym(Md.Cfg, Sure.Steps(Nat.add(k1, k2), c, most), Sure.Steps(k2, Sure.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
              Sp.InFrame(_, m2, U32.add(U32.add(at, 8), 1), Fr.Depth(cs), top, Bool.not(bank), two, acc, io);
            %swap(at) : Sp.InFrame(Sure.Steps(k2, Sure.Steps(k1, c, most), most), m2, _, Fr.Depth(cs), top, Bool.not(bank), two, acc, io);
            at2)))))))

def jump.on(+b: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +at: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32, +h4: Li.Le(4n, top), +hvs: Li.Le(Nv.Wds.length(ws_out), top), +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()), hf: Ly.Front(m, U32.add(at, 1)),
  h: Is.JumpOut5(b, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, at, c, m, acc, io, most)) ->
  Is.JumpOut5(Nat.add(b, 2n), n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, U32.add(at, 8), c, m, acc, io, most):
  (+k1, (+m1, (+hge, (+hk, (+s3, (+si, at1)))))) = h
  jump.go(b, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, at, c, m, m1, acc, io, most, k1, hge, hk, s3, si,
    step(n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, ws_out, cs, Bool.not(bank), Sure.Steps(k1, c, most), m1, U32.add(at, 1), acc, io, most, h4,
      Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), ws_out, cs, Bool.not(bank), m1, most, si), hvs, hsp,
      Ic.state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), ws_out, cs, Bool.not(bank), m1, most, si), front.same3(m, m1, U32.add(at, 1), s3, hf), at1))

# LAW: a jump to a function comes to its code, in two steps more at most
def jump(+f: Nt.Fn, +to: U32, +b: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +at: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32, +h4: Li.Le(4n, top), +hvs: Li.Le(Nv.Wds.length(ws_out), top), +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()), hl: Ly.Lead(f, m, at, to),
  h: Is.JumpOut5(b, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, at, c, m, acc, io, most)) ->
  Is.JumpOut5(Nat.add(b, 2n), n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, to, c, m, acc, io, most):
  match hl h:
    case Inl{e} Tuple{+k1, Tuple{+m1, Tuple{hge, Tuple{hk, r}}}}:
      %Equal.sym(U32, to, at, e) : Is.JumpOut5(Nat.add(b, 2n), n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, _, c, m, acc, io, most)
      (k1, (m1, (hge, (K.le.trans(k1, b, Nat.add(b, 2n), hk, K.le.add(b, 2n)), r))))
    case Inr{Tuple{_, Tuple{hf, e}}} h0:
      %Equal.sym(U32, to, U32.add(at, 8), e) : Is.JumpOut5(Nat.add(b, 2n), n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, _, c, m, acc, io, most)
      jump.on(b, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, at, c, m, acc, io, most, h4, hvs, hsp, hf, h0)

# a function of the runtime has no front
def rt(+f: Nt.Fn, +m: Mm.Buffers, +at: U32, +to: U32, +no: {Ly.Fn.is_def(f) == False{} : Bool}, h: Ly.Lead(f, m, at, to)) -> {to == at : U32}:
  match h:
    case Inl{e}: e
    case Inr{Tuple{+d, _}}: K.ff({to == at : U32}, Equal.trans(Bool, False{}, Ly.Fn.is_def(f), True{}, Equal.sym(Bool, Ly.Fn.is_def(f), False{}, no), d))
