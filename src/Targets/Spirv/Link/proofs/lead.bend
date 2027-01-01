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
import ../../Code/impl.bend as Cd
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

# the instruction goes some words on, as without its mark
def does(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) ->
  S.Does(189, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, False{}, U32.add(pc, d), fp, alt, sp, acc, d, x1, x2, fp, 0, m):
  +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w,
    ({==},
      S.Op.quiet(189, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

# the operands
# ------------
# Its halves name two locals of the frame. Nobody asks what they are, and the frame has them.

def Slot(+two: U32, +m: Mm.Buffers, +fp: U32, +pc: U32, +i: U32) -> Data:
  Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, h => O.Arg(O.Mode.local{}, two, i, 0, pc, fp, m, l, h)>>

def slot.of(+two: U32, +m: Mm.Buffers, +i: Nat, +fp: Nat, +pc: U32, +ok: My.Yes(My.Loads.in(two, St.At(Nat.add(i, fp)))),
  a: Sigma<&2, &2, U32, l => F.At(m, 0, St.At(Nat.add(i, fp)), l)>, b: Sigma<&2, &2, U32, h => F.At(m, 0, U32.add(St.At(Nat.add(i, fp)), 1), h)>) -> Slot(two, m, U32.from_nat(fp), pc, U32.from_nat(i)):
  (+l, hl) = a
  (+h, hh) = b
  (l, (h, ((%St.at.place(i, fp) : My.Yes(My.Loads.in(two, _)); ok), (%St.at.place(i, fp) : O.Two(m, 0, _, l, h); (hl, hh)))))

def slot.in(+two: U32, +m: Mm.Buffers, +i: Nat, +fp: Nat, +pc: U32, ok: My.Yes(My.Loads.in(two, St.At(Nat.add(i, fp)))), h: K.P2(W.In(m, 0, St.At(Nat.add(i, fp))), W.In(m, 0, U32.add(St.At(Nat.add(i, fp)), 1)))) -> Slot(two, m, U32.from_nat(fp), pc, U32.from_nat(i)):
  (h0, h1) = h
  slot.of(two, m, i, fp, pc, ok, Rf.read.in(m, 0, St.At(Nat.add(i, fp)), h0), Rf.read.in(m, 0, U32.add(St.At(Nat.add(i, fp)), 1), h1))

def slot(+two: U32, +m: Mm.Buffers, +top: Nat, +sp: Nat, +bank: Bool, +i: Nat, +pc: U32, +r4: F.At(m, 3, 4, two), +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, Nu.n16()), +hi: Li.Le(1n+i, top)) -> Slot(two, m, U32.from_nat(Fr.Fp(sp, top, bank)), pc, U32.from_nat(i)):
  +fp = Fr.Fp(sp, top, bank)
  +lt = {(%K.add.comm(fp, i) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, i, hsp, hi)) : Li.Le(1n+Nat.add(i, fp), Fr.Frame.end(top))}
  slot.in(two, m, i, fp, pc, Ms.loads.far(m, top, two, Nat.add(i, fp), r4, hr, Li.le([i, fp], [Li.Two{Li.E.k{Nu.n64()}, Li.E.v{1n}}], Li.E.k{27n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==}), lt),
    Fr.room.in.slot(m, top, Nat.add(i, fp), hr, lt))

def Reads(+two: U32, +d: U32, +m: Mm.Buffers, +pc: U32, +fp: U32) -> Data:
  Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(two, m, pc, fp, 189, 0, d, xl, xh, yl, yh)>>>>

def ins(+two: U32, +i: Nat, +d: U32, +m: Mm.Buffers, +pc: U32, +fp: U32, h: Ly.Skip(i, d, m, pc), x: Slot(two, m, fp, pc, U32.from_nat(i)), y: Slot(two, m, fp, pc, 0)) -> Reads(two, d, m, pc, fp):
  (a0, (a1, (a2, a3))) = h
  (+xl, (+xh, ax)) = x
  (+yl, (+yh, ay)) = y
  (xl, (xh, (yl, (yh, (189, (U32.from_nat(i), (0, (O.Mode.local{}, (O.Mode.local{}, ((a0, (a1, (a2, a3))), (({==}, ({==}, ({==}, {==}))), (ax, ay))))))))))))

def at.same3(+m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +w: U32, +s3: Bl.Same3(m, m2), h: F.At(m, 3, pc, w)) -> F.At(m2, 3, pc, w):
  K.p2.fst(F.At(m2, 3, pc, w), Unit, Bl.code.same3([w], m, m2, pc, s3, (h, Unit{})))

def skip.same3(+i: Nat, +d: U32, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +s3: Bl.Same3(m, m2), h: Ly.Skip(i, d, m, pc)) -> Ly.Skip(i, d, m2, pc):
  (a0, (a1, (a2, a3))) = h
  (at.same3(m, m2, pc, 189, s3, a0), (at.same3(m, m2, U32.add(pc, 1), U32.from_nat(i), s3, a1), (at.same3(m, m2, U32.add(pc, 2), 0, s3, a2), at.same3(m, m2, U32.add(pc, 3), d, s3, a3))))

def front.skip(+m: Mm.Buffers, +pc: U32, h: Ly.Front(m, pc)) -> Ly.Skip(3n, 8, m, pc):
  (_, (a0, (a1, (a2, (a3, _))))) = h
  (a0, (a1, (a2, a3)))

def one(+i: Nat, +top: Nat, +h: Li.Le(1n+i, top)) -> Li.Le(1n, top):
  Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (h, Unit{}), {==})

# the turn
def exec(+d: U32, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s125: Ct.Same125(m, m2), hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  up: Aw.Up(Sure.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, b, Sp.Rest(ts, io)),
  hi: Reads(two, d, m2, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)))) ->
  Ct.GoStep(n, top, two, s, vs, cs, bank, U32.add(pc, d), c, m, acc, io, most):
  (+xl, (+xh, (+yl, (+yh, r)))) = hi
  +sp = U32.from_nat(Fr.Depth(cs))
  +fp = U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank))
  +alt = U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank))
  +at2 = Aw.going(Sure.Steps(k, c, most), left, two, pc, fp, alt, sp, acc, m2, U32.add(pc, d), fp, alt, sp, acc, m2, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, up,
    D.none(189, two, pc, fp, alt, sp, acc, 0, d, xl, xh, yl, yh, m2, False{}, U32.add(pc, d), fp, alt, sp, acc, d, xl, xh, fp, m2, r, does(two, pc, fp, alt, sp, acc, 0, d, xl, xh, yl, yh, m2), ({==}, {==})))
  (1n+k, (m2, (hk, (s3, (s125, (hi2,
    %Equal.sym(Md.Cfg, Sure.Steps(1n+k, c, most), Sure.Step(Sure.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
      Sp.At(_, m2, U32.add(pc, d), fp, alt, sp, two, acc, io);
    at2))))))

def woke(+i: Nat, +d: U32, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32, +hi4: Li.Le(1n+i, top), +hr: Fr.Room(m, top),
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top), hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), hf: Ly.Skip(i, d, m, pc),
  wk: Ex.WokeCalm5(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most)) ->
  Ct.GoStep(n, top, two, s, vs, cs, bank, U32.add(pc, d), c, m, acc, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, (+er5, up)))))))))) = wk
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +sp = Fr.Depth(cs)
  +i2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +r4 = Sp.inv.r4(n, top, two, s, vs, cs, bank, m2, i2)
  +r2 = Fr.room.low(ws, m, m2, top, lw, hr)
  exec(d, n, top, two, s, vs, cs, bank, c, k, m, m2, pc, acc, left, b, ts, io, most, hk, s3, Ct.same125.low(ws, m, m2, lw, er5),
    i2, up, ins(two, i, d, m2, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), skip.same3(i, d, m, m2, pc, s3, hf),
      slot(two, m2, top, sp, bank, i, pc, r4, r2, hsp, hi4), slot(two, m2, top, sp, bank, 0n, pc, r4, r2, hsp, one(i, top, hi4))))

def step(+i: Nat, +d: U32, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hi4: Li.Le(1n+i, top), +hgs: St.Regs(St.State.regs(s)), +hvs: Li.Le(Nv.Wds.length(vs), top), +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), hf: Ly.Skip(i, d, m, pc), at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io)) ->
  Ct.GoStep(n, top, two, s, vs, cs, bank, U32.add(pc, d), c, m, acc, io, most):
  (calm, (+hr, _)) = hi
  +sp = Fr.Depth(cs)
  woke(i, d, n, top, two, s, vs, cs, bank, c, m, pc, acc, io, most, hi4, hr, (hgs, (hvs, hsp)), hi, hf,
    Ex.wake.same5(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io, most, calm, Fr.fp.ne0(m, sp, top, bank, hr, hsp, one(i, top, hi4)), at))

# A jump that comes there
# -----------------------

def swap(+at: U32, +d: U32) -> {U32.add(U32.add(at, 1), d) == U32.add(U32.add(at, d), 1) : U32}:
  Gr.eq([], [at, d], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{1}}, Gr.G.v{1n}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.k{1}}, {==})

def jump.go(+d: U32, +b: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +at: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32, +k1: Nat, +hge: L.Le(1n, k1), +hk: L.Le(k1, b), +s3: Bl.Same3(m, m1),
  +si: Ic.StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), ws_out, cs, Bool.not(bank), m1, most),
  h: Ct.GoStep(n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, ws_out, cs, Bool.not(bank), U32.add(U32.add(at, 1), d), Sure.Steps(k1, c, most), m1, acc, io, most)) ->
  Is.JumpOut5(Nat.add(b, 2n), n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, U32.add(at, d), c, m, acc, io, most):
  (+k2, (+m2, (+hk2, (+s3_2, (s125, (hi2, at2)))))) = h
  (Nat.add(k1, k2), (m2,
    (Li.le([k1, k2], [Li.Two{Li.E.k{1n}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (hge, Unit{}), {==}),
      (Ct.le.add(k1, b, k2, 2n, hk, hk2), (Bf.trans(3, m2, m1, m, s3_2, s3),
        (Is.state_inv.of_same125(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), ws_out, ws_out, cs, cs, Bool.not(bank), Bool.not(bank), m1, m2, most, s125, hi2, si),
          (%Equal.sym(Md.Cfg, Sure.Steps(Nat.add(k1, k2), c, most), Sure.Steps(k2, Sure.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
              Sp.InFrame(_, m2, U32.add(U32.add(at, d), 1), Fr.Depth(cs), top, Bool.not(bank), two, acc, io);
            %swap(at, d) : Sp.InFrame(Sure.Steps(k2, Sure.Steps(k1, c, most), most), m2, _, Fr.Depth(cs), top, Bool.not(bank), two, acc, io);
            at2)))))))

def jump.on(+i: Nat, +d: U32, +b: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +at: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32, +hi4: Li.Le(1n+i, top), +hvs: Li.Le(Nv.Wds.length(ws_out), top), +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()), hf: Ly.Skip(i, d, m, U32.add(at, 1)),
  h: Is.JumpOut5(b, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, at, c, m, acc, io, most)) ->
  Is.JumpOut5(Nat.add(b, 2n), n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, U32.add(at, d), c, m, acc, io, most):
  (+k1, (+m1, (+hge, (+hk, (+s3, (+si, at1)))))) = h
  jump.go(d, b, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, at, c, m, m1, acc, io, most, k1, hge, hk, s3, si,
    step(i, d, n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, ws_out, cs, Bool.not(bank), Sure.Steps(k1, c, most), m1, U32.add(at, 1), acc, io, most, hi4,
      Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), ws_out, cs, Bool.not(bank), m1, most, si), hvs, hsp,
      Ic.state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), ws_out, cs, Bool.not(bank), m1, most, si), skip.same3(i, d, m, m1, U32.add(at, 1), s3, hf), at1))

# LAW: a jump to a function comes to its code, in two steps more at most
def jump(+f: Nt.Fn, +to: U32, +b: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +at: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32, +h4: Li.Le(4n, top), +hvs: Li.Le(Nv.Wds.length(ws_out), top), +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()), hl: Ly.Lead(f, m, at, to),
  h: Is.JumpOut5(b, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, at, c, m, acc, io, most)) ->
  Is.JumpOut5(Nat.add(b, 2n), n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, to, c, m, acc, io, most):
  match hl h:
    case Inl{e} Tuple{+k1, Tuple{+m1, Tuple{hge, Tuple{hk, r}}}}:
      %Equal.sym(U32, to, at, e) : Is.JumpOut5(Nat.add(b, 2n), n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, _, c, m, acc, io, most)
      (k1, (m1, (hge, (K.le.trans(k1, b, Nat.add(b, 2n), hk, K.le.add(b, 2n)), r))))
    case Inr{Inl{Tuple{_, Tuple{hf, e}}}} h0:
      %Equal.sym(U32, to, U32.add(at, 8), e) : Is.JumpOut5(Nat.add(b, 2n), n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, _, c, m, acc, io, most)
      jump.on(3n, 8, b, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, at, c, m, acc, io, most, h4, hvs, hsp, front.skip(m, U32.add(at, 1), hf), h0)
    case Inr{Inr{Tuple{+i, Tuple{Tuple{l, _}, Tuple{_, Tuple{hf, e}}}}}} h0:
      %Equal.sym(U32, to, U32.add(at, 4), e) : Is.JumpOut5(Nat.add(b, 2n), n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, _, c, m, acc, io, most)
      jump.on(i, 4, b, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, at, c, m, acc, io, most, K.le.trans(1n+i, 4n, top, l, h4), hvs, hsp, hf, h0)

# A call that comes there
# -----------------------

def call.go(+d: U32, +b: Nat, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +vs: List<&2, Nt.Wd>, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +at: U32, +ar: Nat, +r: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32, +k1: Nat, +pc: U32, +kc: U32, +hge: L.Le(1n, k1), +hk: L.Le(k1, b), +s3: Bl.Same3(m, m1),
  +hd: F.At(m1, 3, U32.add(pc, 3), U32.from_nat(ar)), hb: Bl.Block(Ex.Out.xs(r), n, m1, U32.add(pc, 4), kc),
  +si: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, U32.to_nat(most), ws_out, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, m1, most),
  h: Ct.GoStep(n, top, U32.from_nat(Nat.double(top)), Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, ws_out, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, U32.add(U32.add(at, 1), d), Sure.Steps(k1, c, most), m1, acc, io, most)) ->
  Is.CallOut5(Nat.add(b, 2n), n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, U32.add(at, d), ar, r, c, m, acc, io, most):
  (+k2, (+m2, (+hk2, (+s3_2, (s125, (hi2, at2)))))) = h
  +two = U32.from_nat(Nat.double(top))
  +c2 = {Con{Fr.Saved{pc, bank, vs}, cs} : List<&2, Fr.Saved>}
  (Nat.add(k1, k2), (m2, (pc, (kc,
    (Li.le([k1, k2], [Li.Two{Li.E.k{1n}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (hge, Unit{}), {==}),
      (Ct.le.add(k1, b, k2, 2n, hk, hk2), (Bf.trans(3, m2, m1, m, s3_2, s3),
        (at.same3(m1, m2, U32.add(pc, 3), U32.from_nat(ar), s3_2, hd), (Bl.block.same3(Ex.Out.xs(r), n, m1, m2, U32.add(pc, 4), kc, s3_2, hb),
          (Is.state_inv.of_same125(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), ws_out, ws_out, c2, c2, False{}, False{}, m1, m2, most, s125, hi2, si),
            (%Equal.sym(Md.Cfg, Sure.Steps(Nat.add(k1, k2), c, most), Sure.Steps(k2, Sure.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
                Sp.InFrame(_, m2, U32.add(U32.add(at, d), 1), Fr.Depth(c2), top, False{}, two, acc, io);
              %swap(at, d) : Sp.InFrame(Sure.Steps(k2, Sure.Steps(k1, c, most), most), m2, _, Fr.Depth(c2), top, False{}, two, acc, io);
              at2)))))))))))

def call.on(+i: Nat, +d: U32, +b: Nat, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +vs: List<&2, Nt.Wd>, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +at: U32, +ar: Nat, +r: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32, +hi4: Li.Le(1n+i, top), +hvs: Li.Le(Nv.Wds.length(ws_out), top), +hsp: Li.Le(2n+Fr.Depth(cs), Nu.n16()), hf: Ly.Skip(i, d, m, U32.add(at, 1)),
  h: Is.CallOut5(b, n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, at, ar, r, c, m, acc, io, most)) ->
  Is.CallOut5(Nat.add(b, 2n), n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, U32.add(at, d), ar, r, c, m, acc, io, most):
  (+k1, (+m1, (+pc, (+kc, (+hge, (+hk, (+s3, (+hd, (hb, (+si, at1)))))))))) = h
  +two = U32.from_nat(Nat.double(top))
  +c2 = {Con{Fr.Saved{pc, bank, vs}, cs} : List<&2, Fr.Saved>}
  call.go(d, b, n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, at, ar, r, c, m, m1, acc, io, most, k1, pc, kc, hge, hk, s3, hd, hb, si,
    step(i, d, n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, ws_out, c2, False{}, Sure.Steps(k1, c, most), m1, U32.add(at, 1), acc, io, most, hi4,
      Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), ws_out, c2, False{}, m1, most, si), hvs, hsp,
      Ic.state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), ws_out, c2, False{}, m1, most, si), skip.same3(i, d, m, m1, U32.add(at, 1), s3, hf), at1))

# LAW: a call of a function comes to its code, in two steps more at most
def call(+f: Nt.Fn, +to: U32, +b: Nat, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +vs: List<&2, Nt.Wd>, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +at: U32, +ar: Nat, +r: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32, +h4: Li.Le(4n, top), +hvs: Li.Le(Nv.Wds.length(ws_out), top), +hsp: Li.Le(2n+Fr.Depth(cs), Nu.n16()), hl: Ly.Lead(f, m, at, to),
  h: Is.CallOut5(b, n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, at, ar, r, c, m, acc, io, most)) ->
  Is.CallOut5(Nat.add(b, 2n), n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, to, ar, r, c, m, acc, io, most):
  match hl h:
    case Inl{e} Tuple{+k1, Tuple{+m1, Tuple{+pc, Tuple{+kc, Tuple{hge, Tuple{hk, x}}}}}}:
      %Equal.sym(U32, to, at, e) : Is.CallOut5(Nat.add(b, 2n), n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, _, ar, r, c, m, acc, io, most)
      (k1, (m1, (pc, (kc, (hge, (K.le.trans(k1, b, Nat.add(b, 2n), hk, K.le.add(b, 2n)), x))))))
    case Inr{Inl{Tuple{_, Tuple{hf, e}}}} h0:
      %Equal.sym(U32, to, U32.add(at, 8), e) : Is.CallOut5(Nat.add(b, 2n), n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, _, ar, r, c, m, acc, io, most)
      call.on(3n, 8, b, n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, at, ar, r, c, m, acc, io, most, h4, hvs, hsp, front.skip(m, U32.add(at, 1), hf), h0)
    case Inr{Inr{Tuple{+i, Tuple{Tuple{l, _}, Tuple{_, Tuple{hf, e}}}}}} h0:
      %Equal.sym(U32, to, U32.add(at, 4), e) : Is.CallOut5(Nat.add(b, 2n), n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, _, ar, r, c, m, acc, io, most)
      call.on(i, 4, b, n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, at, ar, r, c, m, acc, io, most, K.le.trans(1n+i, 4n, top, l, h4), hvs, hsp, hf, h0)

# the other functions of the runtime have nothing in front
def rt(+f: Nt.Fn, +m: Mm.Buffers, +at: U32, +to: U32, +no: {Ly.Fn.is_def(f) == False{} : Bool}, +nb: {Ly.Fn.is_bulk(f) == False{} : Bool}, h: Ly.Lead(f, m, at, to)) -> {to == at : U32}:
  match h:
    case Inl{e}: e
    case Inr{Inl{Tuple{+d, _}}}: K.ff({to == at : U32}, Equal.trans(Bool, False{}, Ly.Fn.is_def(f), True{}, Equal.sym(Bool, Ly.Fn.is_def(f), False{}, no), d))
    case Inr{Inr{Tuple{_, Tuple{_, Tuple{+d, _}}}}}: K.ff({to == at : U32}, Equal.trans(Bool, False{}, Ly.Fn.is_bulk(f), True{}, Equal.sym(Bool, Ly.Fn.is_bulk(f), False{}, nb), d))
