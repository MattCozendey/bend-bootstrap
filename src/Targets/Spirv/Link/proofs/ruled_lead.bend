import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Sure
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./block.bend as Bl
import ./buffers.bend as Bf
import ./step.bend as Sp
import ./ruled_step.bend as Spq
import ./state.bend as St
import ./frames.bend as Fr
import ./refs.bend as Rf
import ./may_slots.bend as Ms
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/writes.bend as W
import ./layout.bend as Ly
import ./control.bend as Ct
import ./ruled_control.bend as Ctq
import ./exp.bend as Ex
import ./ruled_exp.bend as Exq
import ./ruled_host_step.bend as Hsq
import ./contracts.bend as Ic
import ./ins_step.bend as Is
import ./ruled_ins_step.bend as Isq
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/turn_memory.bend as Mt
import ./lead.bend as Own
import ./ruled_keep.bend as Kq

# The lemmas of ./lead.bend for steps that keep the rule ru (../../Machine/proofs/host/rule.bend)
#
# Such a step at the mark of Rt.slide or Rt.scan may do more than one turn, and at the front it stops when a cell is half moved (../../Machine/proofs/host/mark.bend). So the turn here asks for a place with none of these (Qr.Free), and a jump and a call
# ask that the function is none of the two and that no cell is half moved (Done), which then holds behind them.

def Done(+two: U32, +m: Mm.Buffers) -> Data:
  {Mk.Whole(m, U32.to_nat(two)) == True{} : Bool}

def Keeps(+two: U32, +m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  {Mk.Whole(m2, U32.to_nat(two)) == Mk.Whole(m, U32.to_nat(two)) : Bool}

def done.keeps(+two: U32, +m: Mm.Buffers, +m2: Mm.Buffers, k: Keeps(two, m, m2), h: Done(two, m)) -> Done(two, m2):
  Equal.trans(Bool, Mk.Whole(m2, U32.to_nat(two)), Mk.Whole(m, U32.to_nat(two)), True{}, k, h)

# the links are behind the first words of control
def Link(+two: U32, +i: Nat) -> U32:
  U32.add(Gr.U(Sl.Slice.links(U32.to_nat(two))), Gr.U(i))

# n times the first variable
def Many(n: Nat) -> Li.E:
  match n:
    case 0n:
      Li.E.k{0n}
    case 1n+(+m):
      Li.E.a{Li.E.v{0n}, Many(m)}

def link.far(+t: Nat, +z: Nat, +i: Nat, +hi: Li.Le(i, 128n), +fz: {N.fits(Nu.n30(), z) == True{} : Bool}, +lz: Li.Le(Nat.double(Nat.add(Nu.n64(), Nat.mul(Nu.n16(), t))), z)) ->
  {U32.is_lt(U32.add(Gr.U(Sl.Slice.links(t)), Gr.U(i)), 12) == False{} : Bool}:
  +a = Nat.add(Sl.Slice.links(t), i)
  +fa = {N.fits.le(Nu.n31(), a, Nat.double(z), Li.le([t, z, i], [Li.Two{Li.E.d{Li.E.a{Li.E.k{Nu.n64()}, Many(16n)}}, Li.E.v{1n}}, Li.Two{Li.E.d{Li.E.a{Li.E.k{Nu.n64()}, Many(16n)}}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.k{128n}}],
      Li.E.a{Li.E.a{Li.E.k{128n}, Many(32n)}, Li.E.v{2n}}, Li.E.d{Li.E.v{1n}}, (lz, (lz, (hi, Unit{}))), {==}), Q.fits.double(z, Nu.n30(), fz)) : {N.fits(Nu.n31(), a) == True{} : Bool}}
  %Gr.nat(Sl.Slice.links(t), i) : {U32.is_lt(_, 12) == False{} : Bool}
  Fn.lt.no(a, 12n, Fn.small(Nu.n31(), a, {==}, fa), {==}, Li.le([t, i], [], Li.E.k{12n}, Li.E.a{Li.E.a{Li.E.k{128n}, Many(32n)}, Li.E.v{1n}}, Unit{}, {==}))

def width(+t: Nat, +z: Nat, +fz: {N.fits(Nu.n30(), z) == True{} : Bool}, +lz: Li.Le(Nat.double(Nat.add(Nu.n64(), Nat.mul(Nu.n16(), t))), z)) -> {U32.to_nat(U32.from_nat(t)) == t : Nat}:
  %Equal.sym(U32, U32.from_nat(t), Gr.U(t), N.u32.from(t)) : {U32.to_nat(_) == t : Nat}
  N.fits.eq(Nu.n32(), t, Fn.small(Nu.n30(), t, {==}, N.fits.le(Nu.n30(), t, z, Li.le([t, z], [Li.Two{Li.E.d{Li.E.a{Li.E.k{Nu.n64()}, Many(16n)}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (lz, Unit{}), {==}), fz)))

def same.link(ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +j: U32, h: Lo.Lows(ws, m, m2), e: {U32.is_lt(j, 12) == False{} : Bool}) -> {Me.Read(m2, 0, j) == Me.Read(m, 0, j) : Maybe<&2, U32>}:
  Lo.other(ws, m, m2, 0, j, h, (%Equal.sym(Bool, U32.is_lt(j, 12), False{}, e) : Lo.Yes(Bool.or(Bool.not(U32.is_eq(0, 0)), Bool.not(_))); {==}))

def keeps(+m: Mm.Buffers, +m2: Mm.Buffers, +two: U32, a: {Me.Read(m2, 0, Link(two, 96n)) == Me.Read(m, 0, Link(two, 96n)) : Maybe<&2, U32>}, b: {Me.Read(m2, 0, Link(two, 97n)) == Me.Read(m, 0, Link(two, 97n)) : Maybe<&2, U32>}) -> Keeps(two, m, m2):
  %Equal.sym(Maybe<&2, U32>, Me.Read(m2, 0, Link(two, 96n)), Me.Read(m, 0, Link(two, 96n)), a) : {(Mk.Nought(_) && Mk.Nought(Me.Read(m2, 0, Link(two, 97n)))) == Mk.Whole(m, U32.to_nat(two)) : Bool}
  %Equal.sym(Maybe<&2, U32>, Me.Read(m2, 0, Link(two, 97n)), Me.Read(m, 0, Link(two, 97n)), b) : {(Mk.Nought(Me.Read(m, 0, Link(two, 96n))) && Mk.Nought(_)) == Mk.Whole(m, U32.to_nat(two)) : Bool}
  {==}

def far.word(+top: Nat, +z: Nat, +i: Nat, +hi: Li.Le(i, 128n), +fz: {N.fits(Nu.n30(), z) == True{} : Bool}, +lz: Li.Le(Nat.double(Fr.Frame.end(top)), z)) -> {U32.is_lt(Link(U32.from_nat(Nat.double(top)), i), 12) == False{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(Nat.double(top))), Nat.double(top), width(Nat.double(top), z, fz, lz)) : {U32.is_lt(U32.add(Gr.U(Sl.Slice.links(_)), Gr.U(i)), 12) == False{} : Bool}
  link.far(Nat.double(top), z, i, hi, fz, lz)

# LEMMA: what the host writes between two turns moves no cell
def keeps.low(+ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +top: Nat, +two: U32, +h: Lo.Lows(ws, m, m2), +r4: F.At(m, 3, 4, two), hr: Fr.Room(m, top)) -> Keeps(two, m, m2):
  (sp, +rt) = hr
  (+z, h1) = sp
  (_, h2) = h1
  (+fz, +lz) = h2
  +w = U32.from_nat(Nat.double(top))
  %K.some.inj(U32, w, two, Equal.trans(Maybe<&2, U32>, Some{w}, Me.Read(m, 3, 4), Some{two}, Equal.sym(Maybe<&2, U32>, Me.Read(m, 3, 4), Some{w}, rt), r4)) : Keeps(_, m, m2)
  keeps(m, m2, w, same.link(ws, m, m2, Link(w, 96n), h, far.word(top, z, 96n, {==}, fz, lz)), same.link(ws, m, m2, Link(w, 97n), h, far.word(top, z, 97n, {==}, fz, lz)))

def free.low(+ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +two: U32, +pc: U32, +h: Lo.Lows(ws, m, m2), +k: Keeps(two, m, m2), f: Qr.Free(two, m, pc)) -> Qr.Free(two, m2, pc):
  (at, su) = f
  +a = {Lo.other(ws, m, m2, 3, pc, h, {==}) : {Me.Read(m2, 3, pc) == Me.Read(m, 3, pc) : Maybe<&2, U32>}}
  +b = {Lo.other(ws, m, m2, 3, U32.add(pc, 1), h, {==}) : {Me.Read(m2, 3, U32.add(pc, 1)) == Me.Read(m, 3, U32.add(pc, 1)) : Maybe<&2, U32>}}
  ((%Equal.sym(Maybe<&2, U32>, Me.Read(m2, 3, pc), Me.Read(m, 3, pc), a) : {Mk.Is.mark(_, Me.Read(m2, 3, U32.add(pc, 1))) == False{} : Bool};
    %Equal.sym(Maybe<&2, U32>, Me.Read(m2, 3, U32.add(pc, 1)), Me.Read(m, 3, U32.add(pc, 1)), b) : {Mk.Is.mark(Me.Read(m, 3, pc), _) == False{} : Bool}; at),
   (%Equal.sym(Maybe<&2, U32>, Me.Read(m2, 3, pc), Me.Read(m, 3, pc), a) : {(Mk.Bare(_) || Mk.Whole(m2, U32.to_nat(two))) == True{} : Bool};
    %Equal.sym(Bool, Mk.Whole(m2, U32.to_nat(two)), Mk.Whole(m, U32.to_nat(two)), k) : {(Mk.Bare(Me.Read(m, 3, pc)) || _) == True{} : Bool}; su))

def sure.done(b: Bool, +w: Bool, h: {w == True{} : Bool}) -> {(b || w) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: h

# the front is free when no cell is half moved
def free.front(+m: Mm.Buffers, +two: U32, +pc: U32, +d: U32, h: Ly.Skip(3n, d, m, pc), w: Done(two, m)) -> Qr.Free(two, m, pc):
  (_, (a1, _)) = h
  (Mk.front(m, pc, 3, a1, {==}), sure.done(Mk.Bare(Me.Read(m, 3, pc)), Mk.Whole(m, U32.to_nat(two)), w))

# the state behind the turn, with Keeps
def GoKeep(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc2: U32, -c: Md.Cfg, +m: Mm.Buffers, +acc: U32, -io: Sp.Streams, -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => K.P2(Keeps(two, m, m2), K.P2(L.Le(k, 2n), K.P2(Kq.Same3(m, m2), K.P2(Ct.Same125(m, m2), K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m2),
    Sp.InFrame(Sure.Steps(ru, k, c, most), m2, pc2, Fr.Depth(cs), top, bank, two, acc, io))))))>>

# JumpOut5 and CallOut5 of ./ruled_ins_step.bend, with Done
def JumpDone(+ru: Qr.Rule, +bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +place: U32,
  -c: Md.Cfg, +m: Mm.Buffers, +acc: U32, -io: Sp.Streams, +most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => K.P2(Done(two, m2), K.P2(L.Le(1n, k), K.P2(L.Le(k, bound), K.P2(Kq.Same3(m, m2), K.P2(Ic.StateInv(n, top, two, ws_m, gs_r, pg, Md.Max(most), ws_out, cs, Bool.not(bank), m2, most),
    Sp.InFrame(Sure.Steps(ru, k, c, most), m2, U32.add(place, 1), Fr.Depth(cs), top, Bool.not(bank), two, acc, io))))))>>

def CallDone(+ru: Qr.Rule, +bound: Nat, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +vs: List<&2, Nt.Wd>, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +place: U32, +d: Nat, +r: Cd.Out,
  -c: Md.Cfg, +m: Mm.Buffers, +acc: U32, -io: Sp.Streams, +most: U32) -> Data:
  +sp = Fr.Depth(cs)
  +two = U32.from_nat(Nat.double(top))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, pc_call => Sigma<&2, &2, U32, kc_after =>
    K.P2(Done(two, m2), K.P2(L.Le(1n, k), K.P2(L.Le(k, bound), K.P2(Kq.Same3(m, m2), K.P2(F.At(m2, 3, U32.add(pc_call, 3), U32.from_nat(d)), K.P2(Bl.Block(Ex.Out.xs(r), n, m2, U32.add(pc_call, 4), kc_after),
      K.P2(Ic.StateInv(n, top, two, ws_m, gs_r, pg, Md.Max(most), ws_out, Con{Fr.Saved{pc_call, bank, vs}, cs}, False{}, m2, most),
        Sp.At(Sure.Steps(ru, k, c, most), m2, U32.add(place, 1), U32.from_nat(Fr.Fp(1n+sp, top, False{})), U32.from_nat(Fr.Alt(1n+sp, top, False{})), U32.from_nat(1n+sp), two, acc, io))))))))>>>>

def Slot(+ru: Qr.Rule, +two: U32, +m: Mm.Buffers, +fp: U32, +pc: U32, +i: U32) -> Data:
  Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, h => O.Arg(O.Mode.local{}, two, i, 0, pc, fp, m, l, h)>>

def slot.of(+ru: Qr.Rule, +two: U32, +m: Mm.Buffers, +i: Nat, +fp: Nat, +pc: U32, +ok: My.Yes(My.Loads.in(two, St.At(Nat.add(i, fp)))),
  a: Sigma<&2, &2, U32, l => F.At(m, 0, St.At(Nat.add(i, fp)), l)>, b: Sigma<&2, &2, U32, h => F.At(m, 0, U32.add(St.At(Nat.add(i, fp)), 1), h)>) -> Slot(ru, two, m, U32.from_nat(fp), pc, U32.from_nat(i)):
  (+l, hl) = a
  (+h, hh) = b
  (l, (h, ((%St.at.place(i, fp) : My.Yes(My.Loads.in(two, _)); ok), (%St.at.place(i, fp) : O.Two(m, 0, _, l, h); (hl, hh)))))

def slot.in(+ru: Qr.Rule, +two: U32, +m: Mm.Buffers, +i: Nat, +fp: Nat, +pc: U32, ok: My.Yes(My.Loads.in(two, St.At(Nat.add(i, fp)))), h: K.P2(W.In(m, 0, St.At(Nat.add(i, fp))), W.In(m, 0, U32.add(St.At(Nat.add(i, fp)), 1)))) -> Slot(ru, two, m, U32.from_nat(fp), pc, U32.from_nat(i)):
  (h0, h1) = h
  slot.of(ru, two, m, i, fp, pc, ok, Rf.read.in(m, 0, St.At(Nat.add(i, fp)), h0), Rf.read.in(m, 0, U32.add(St.At(Nat.add(i, fp)), 1), h1))

def slot(+ru: Qr.Rule, +two: U32, +m: Mm.Buffers, +top: Nat, +sp: Nat, +bank: Bool, +i: Nat, +pc: U32, +r4: F.At(m, 3, 4, two), +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, Nu.n16()), +hi: Li.Le(1n+i, top)) -> Slot(ru, two, m, U32.from_nat(Fr.Fp(sp, top, bank)), pc, U32.from_nat(i)):
  +fp = Fr.Fp(sp, top, bank)
  +lt = {(%K.add.comm(fp, i) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, i, hsp, hi)) : Li.Le(1n+Nat.add(i, fp), Fr.Frame.end(top))}
  slot.in(ru, two, m, i, fp, pc, Ms.loads.far(m, top, two, Nat.add(i, fp), r4, hr, Li.le([i, fp], [Li.Two{Li.E.k{Nu.n64()}, Li.E.v{1n}}], Li.E.k{27n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==}), lt),
    Fr.room.in.slot(m, top, Nat.add(i, fp), hr, lt))

def Reads(+ru: Qr.Rule, +two: U32, +d: U32, +m: Mm.Buffers, +pc: U32, +fp: U32) -> Data:
  Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => Mt.Ins(two, Qr.Rule.zo(ru), m, pc, fp, 189, 0, d, xl, xh, yl, yh)>>>>

def ins(+ru: Qr.Rule, +two: U32, +i: Nat, +d: U32, +m: Mm.Buffers, +pc: U32, +fp: U32, h: Ly.Skip(i, d, m, pc), x: Slot(ru, two, m, fp, pc, U32.from_nat(i)), y: Slot(ru, two, m, fp, pc, 0)) -> Reads(ru, two, d, m, pc, fp):
  (a0, (a1, (a2, a3))) = h
  (+xl, (+xh, ax)) = x
  (+yl, (+yh, ay)) = y
  (xl, (xh, (yl, (yh, (189, (U32.from_nat(i), (0, (O.Mode.local{}, (O.Mode.local{}, ((a0, (a1, (a2, a3))), (({==}, ({==}, ({==}, {==}))), ((ax, Unit{}), (ay, Unit{})))))))))))))

def exec(+ru: Qr.Rule, +d: U32, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +kp: Keeps(two, m, m2), +fr: Qr.Free(two, m2, pc), +hk: L.Le(k, 1n), +s3: Kq.Same3(m, m2), +s125: Ct.Same125(m, m2), hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  up: Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, b, Sp.Rest(ts, io)),
  hi: Reads(ru, two, d, m2, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)))) ->
  GoKeep(ru, n, top, two, s, vs, cs, bank, U32.add(pc, d), c, m, acc, io, most):
  (+xl, (+xh, (+yl, (+yh, r)))) = hi
  +sp = U32.from_nat(Fr.Depth(cs))
  +fp = U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank))
  +alt = U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank))
  +at2 = Qr.going(ru, Sure.Steps(ru, k, c, most), left, two, pc, fp, alt, sp, acc, m2, U32.add(pc, d), fp, alt, sp, acc, m2, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, up,
    Qr.none.front(ru, 189, two, pc, fp, alt, sp, acc, 0, d, xl, xh, yl, yh, m2, False{}, U32.add(pc, d), fp, alt, sp, acc, d, xl, xh, fp, m2, r, Own.does(two, pc, fp, alt, sp, acc, 0, d, xl, xh, yl, yh, m2), ({==}, {==}), fr, {==}, ({==}, {==})))
  (1n+k, (m2, (kp, (hk, (s3, (s125, (hi2,
    %Equal.sym(Md.Cfg, Sure.Steps(ru, 1n+k, c, most), Sure.Step(ru, Sure.Steps(ru, k, c, most), most), Spq.steps.succ(ru, k, c, most)) :
      Sp.At(_, m2, U32.add(pc, d), fp, alt, sp, two, acc, io);
    at2)))))))

def woke(+ru: Qr.Rule, +i: Nat, +d: U32, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32, +hi4: Li.Le(1n+i, top), +hr: Fr.Room(m, top),
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top), +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), hf: Ly.Skip(i, d, m, pc),
  +fr: Qr.Free(two, m, pc), wk: Exq.WokeCalm5(ru, c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most)) ->
  GoKeep(ru, n, top, two, s, vs, cs, bank, U32.add(pc, d), c, m, acc, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, (+er5, up)))))))))) = wk
  +s3 = Kq.low(ws, m, m2, lw)
  +sp = Fr.Depth(cs)
  +i2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +r4 = Sp.inv.r4(n, top, two, s, vs, cs, bank, m2, i2)
  +r2 = Fr.room.low(ws, m, m2, top, lw, hr)
  +kp = keeps.low(ws, m, m2, top, two, lw, Sp.inv.r4(n, top, two, s, vs, cs, bank, m, hi), hr)
  exec(ru, d, n, top, two, s, vs, cs, bank, c, k, m, m2, pc, acc, left, b, ts, io, most, kp, free.low(ws, m, m2, two, pc, lw, kp, fr), hk, s3, Ct.same125.low(ws, m, m2, lw, er5),
    i2, up, ins(ru, two, i, d, m2, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), Kq.skip(i, d, m, m2, pc, s3, hf),
      slot(ru, two, m2, top, sp, bank, i, pc, r4, r2, hsp, hi4), slot(ru, two, m2, top, sp, bank, 0n, pc, r4, r2, hsp, Own.one(i, top, hi4))))

def step(+ru: Qr.Rule, +i: Nat, +d: U32, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hi4: Li.Le(1n+i, top), +hgs: St.Regs(St.State.regs(s)), +hvs: Li.Le(Nv.Wds.length(vs), top), +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), hf: Ly.Skip(i, d, m, pc), +fr: Qr.Free(two, m, pc), at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io)) ->
  GoKeep(ru, n, top, two, s, vs, cs, bank, U32.add(pc, d), c, m, acc, io, most):
  (calm, (+hr, _)) = hi
  +sp = Fr.Depth(cs)
  woke(ru, i, d, n, top, two, s, vs, cs, bank, c, m, pc, acc, io, most, hi4, hr, (hgs, (hvs, hsp)), hi, hf, fr,
    Exq.wake.same5(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io, most, calm, Fr.fp.ne0(m, sp, top, bank, hr, hsp, Own.one(i, top, hi4)), at))

def jump.go(+ru: Qr.Rule, +d: U32, +b: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +at: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32, +k1: Nat, +w1: Done(two, m1), +hge: L.Le(1n, k1), +hk: L.Le(k1, b), +s3: Kq.Same3(m, m1),
  +si: Ic.StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), ws_out, cs, Bool.not(bank), m1, most),
  h: GoKeep(ru, n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, ws_out, cs, Bool.not(bank), U32.add(U32.add(at, 1), d), Sure.Steps(ru, k1, c, most), m1, acc, io, most)) ->
  JumpDone(ru, Nat.add(b, 2n), n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, U32.add(at, d), c, m, acc, io, most):
  (+k2, (+m2, (+kp, (+hk2, (+s3_2, (s125, (hi2, at2))))))) = h
  (Nat.add(k1, k2), (m2, (done.keeps(two, m1, m2, kp, w1),
    (Li.le([k1, k2], [Li.Two{Li.E.k{1n}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (hge, Unit{}), {==}),
      (Ct.le.add(k1, b, k2, 2n, hk, hk2), (Kq.trans(m2, m1, m, s3_2, s3),
        (Is.state_inv.of_same125(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), ws_out, ws_out, cs, cs, Bool.not(bank), Bool.not(bank), m1, m2, most, s125, hi2, si),
          (%Equal.sym(Md.Cfg, Sure.Steps(ru, Nat.add(k1, k2), c, most), Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), Hsq.steps.add(ru, k1, k2, c, most)) :
              Sp.InFrame(_, m2, U32.add(U32.add(at, d), 1), Fr.Depth(cs), top, Bool.not(bank), two, acc, io);
            %Own.swap(at, d) : Sp.InFrame(Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), m2, _, Fr.Depth(cs), top, Bool.not(bank), two, acc, io);
            at2))))))))

def jump.on(+ru: Qr.Rule, +d: U32, +b: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +at: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32, +hi4: Li.Le(4n, top), +hvs: Li.Le(Nv.Wds.length(ws_out), top), +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()), hf: Ly.Skip(3n, d, m, U32.add(at, 1)),
  h: JumpDone(ru, b, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, at, c, m, acc, io, most)) ->
  JumpDone(ru, Nat.add(b, 2n), n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, U32.add(at, d), c, m, acc, io, most):
  (+k1, (+m1, (+w1, (+hge, (+hk, (+s3, (+si, at1))))))) = h
  +sk = Kq.skip(3n, d, m, m1, U32.add(at, 1), s3, hf)
  jump.go(ru, d, b, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, at, c, m, m1, acc, io, most, k1, w1, hge, hk, s3, si,
    step(ru, 3n, d, n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, ws_out, cs, Bool.not(bank), Sure.Steps(ru, k1, c, most), m1, U32.add(at, 1), acc, io, most, hi4,
      Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), ws_out, cs, Bool.not(bank), m1, most, si), hvs, hsp,
      Ic.state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), ws_out, cs, Bool.not(bank), m1, most, si), sk, free.front(m1, two, U32.add(at, 1), d, sk, w1), at1))

def jump(+ru: Qr.Rule, +f: Nt.Fn, +to: U32, +b: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +at: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32, +h4: Li.Le(4n, top), +hvs: Li.Le(Nv.Wds.length(ws_out), top), +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()), +hb: {Ly.Fn.is_bulk(f) == False{} : Bool}, hl: Ly.Lead(f, m, at, to),
  h: JumpDone(ru, b, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, at, c, m, acc, io, most)) ->
  JumpDone(ru, Nat.add(b, 2n), n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, to, c, m, acc, io, most):
  match hl h:
    case Inl{e} Tuple{+k1, Tuple{+m1, Tuple{w1, Tuple{hge, Tuple{hk, r}}}}}:
      %Equal.sym(U32, to, at, e) : JumpDone(ru, Nat.add(b, 2n), n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, _, c, m, acc, io, most)
      (k1, (m1, (w1, (hge, (K.le.trans(k1, b, Nat.add(b, 2n), hk, K.le.add(b, 2n)), r)))))
    case Inr{Inl{Tuple{_, Tuple{hf, e}}}} h0:
      %Equal.sym(U32, to, U32.add(at, 8), e) : JumpDone(ru, Nat.add(b, 2n), n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, _, c, m, acc, io, most)
      jump.on(ru, 8, b, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, at, c, m, acc, io, most, h4, hvs, hsp, Own.front.skip(m, U32.add(at, 1), hf), h0)
    case Inr{Inr{Tuple{_, Tuple{_, Tuple{eb, _}}}}} _:
      K.ft(JumpDone(ru, Nat.add(b, 2n), n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, to, c, m, acc, io, most), Equal.trans(Bool, True{}, Ly.Fn.is_bulk(f), False{}, Equal.sym(Bool, Ly.Fn.is_bulk(f), True{}, eb), hb))

def call.go(+ru: Qr.Rule, +d: U32, +b: Nat, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +vs: List<&2, Nt.Wd>, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +at: U32, +ar: Nat, +r: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32, +k1: Nat, +pc: U32, +kc: U32, +w1: Done(U32.from_nat(Nat.double(top)), m1), +hge: L.Le(1n, k1), +hk: L.Le(k1, b), +s3: Kq.Same3(m, m1),
  +hd: F.At(m1, 3, U32.add(pc, 3), U32.from_nat(ar)), hb: Bl.Block(Ex.Out.xs(r), n, m1, U32.add(pc, 4), kc),
  +si: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, U32.to_nat(most), ws_out, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, m1, most),
  h: GoKeep(ru, n, top, U32.from_nat(Nat.double(top)), Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, ws_out, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, U32.add(U32.add(at, 1), d), Sure.Steps(ru, k1, c, most), m1, acc, io, most)) ->
  CallDone(ru, Nat.add(b, 2n), n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, U32.add(at, d), ar, r, c, m, acc, io, most):
  (+k2, (+m2, (+kp, (+hk2, (+s3_2, (s125, (hi2, at2))))))) = h
  +two = U32.from_nat(Nat.double(top))
  +c2 = {Con{Fr.Saved{pc, bank, vs}, cs} : List<&2, Fr.Saved>}
  (Nat.add(k1, k2), (m2, (pc, (kc, (done.keeps(two, m1, m2, kp, w1),
    (Li.le([k1, k2], [Li.Two{Li.E.k{1n}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (hge, Unit{}), {==}),
      (Ct.le.add(k1, b, k2, 2n, hk, hk2), (Kq.trans(m2, m1, m, s3_2, s3),
        (Kq.at(m1, m2, U32.add(pc, 3), U32.from_nat(ar), s3_2, hd), (Kq.block(Ex.Out.xs(r), n, m1, m2, U32.add(pc, 4), kc, s3_2, hb),
          (Is.state_inv.of_same125(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), ws_out, ws_out, c2, c2, False{}, False{}, m1, m2, most, s125, hi2, si),
            (%Equal.sym(Md.Cfg, Sure.Steps(ru, Nat.add(k1, k2), c, most), Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), Hsq.steps.add(ru, k1, k2, c, most)) :
                Sp.InFrame(_, m2, U32.add(U32.add(at, d), 1), Fr.Depth(c2), top, False{}, two, acc, io);
              %Own.swap(at, d) : Sp.InFrame(Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), m2, _, Fr.Depth(c2), top, False{}, two, acc, io);
              at2))))))))))))

def call.on(+ru: Qr.Rule, +d: U32, +b: Nat, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +vs: List<&2, Nt.Wd>, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +at: U32, +ar: Nat, +r: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32, +hi4: Li.Le(4n, top), +hvs: Li.Le(Nv.Wds.length(ws_out), top), +hsp: Li.Le(2n+Fr.Depth(cs), Nu.n16()), hf: Ly.Skip(3n, d, m, U32.add(at, 1)),
  h: CallDone(ru, b, n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, at, ar, r, c, m, acc, io, most)) ->
  CallDone(ru, Nat.add(b, 2n), n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, U32.add(at, d), ar, r, c, m, acc, io, most):
  (+k1, (+m1, (+pc, (+kc, (+w1, (+hge, (+hk, (+s3, (+hd, (hb, (+si, at1))))))))))) = h
  +two = U32.from_nat(Nat.double(top))
  +sk = Kq.skip(3n, d, m, m1, U32.add(at, 1), s3, hf)
  +c2 = {Con{Fr.Saved{pc, bank, vs}, cs} : List<&2, Fr.Saved>}
  call.go(ru, d, b, n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, at, ar, r, c, m, m1, acc, io, most, k1, pc, kc, w1, hge, hk, s3, hd, hb, si,
    step(ru, 3n, d, n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, ws_out, c2, False{}, Sure.Steps(ru, k1, c, most), m1, U32.add(at, 1), acc, io, most, hi4,
      Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), ws_out, c2, False{}, m1, most, si), hvs, hsp,
      Ic.state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), ws_out, c2, False{}, m1, most, si), sk, free.front(m1, two, U32.add(at, 1), d, sk, w1), at1))

def call(+ru: Qr.Rule, +f: Nt.Fn, +to: U32, +b: Nat, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +vs: List<&2, Nt.Wd>, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +at: U32, +ar: Nat, +r: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32, +h4: Li.Le(4n, top), +hvs: Li.Le(Nv.Wds.length(ws_out), top), +hsp: Li.Le(2n+Fr.Depth(cs), Nu.n16()), +hb: {Ly.Fn.is_bulk(f) == False{} : Bool}, hl: Ly.Lead(f, m, at, to),
  h: CallDone(ru, b, n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, at, ar, r, c, m, acc, io, most)) ->
  CallDone(ru, Nat.add(b, 2n), n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, to, ar, r, c, m, acc, io, most):
  match hl h:
    case Inl{e} Tuple{+k1, Tuple{+m1, Tuple{+pc, Tuple{+kc, Tuple{w1, Tuple{hge, Tuple{hk, x}}}}}}}:
      %Equal.sym(U32, to, at, e) : CallDone(ru, Nat.add(b, 2n), n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, _, ar, r, c, m, acc, io, most)
      (k1, (m1, (pc, (kc, (w1, (hge, (K.le.trans(k1, b, Nat.add(b, 2n), hk, K.le.add(b, 2n)), x)))))))
    case Inr{Inl{Tuple{_, Tuple{hf, e}}}} h0:
      %Equal.sym(U32, to, U32.add(at, 8), e) : CallDone(ru, Nat.add(b, 2n), n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, _, ar, r, c, m, acc, io, most)
      call.on(ru, 8, b, n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, at, ar, r, c, m, acc, io, most, h4, hvs, hsp, Own.front.skip(m, U32.add(at, 1), hf), h0)
    case Inr{Inr{Tuple{_, Tuple{_, Tuple{eb, _}}}}} _:
      K.ft(CallDone(ru, Nat.add(b, 2n), n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, to, ar, r, c, m, acc, io, most), Equal.trans(Bool, True{}, Ly.Fn.is_bulk(f), False{}, Equal.sym(Bool, Ly.Fn.is_bulk(f), True{}, eb), hb))

# The links are behind the frames (Far of ./ruled_keep.bend)
# ----------------------------------------------------------

def less.no(+t: Nat, +z: Nat, +i: Nat, +b: Nat, +hi: Li.Le(i, 128n), +fz: {N.fits(Nu.n30(), z) == True{} : Bool}, +lz: Li.Le(Nat.double(Nat.add(Nu.n64(), Nat.mul(Nu.n16(), t))), z), +hb: Li.Le(b, Nat.double(Nat.add(Nu.n64(), Nat.mul(Nu.n16(), t)))),
  +ge: Li.Le(b, Nat.add(Sl.Slice.links(t), i))) -> {U32.is_lt(U32.add(Gr.U(Sl.Slice.links(t)), Gr.U(i)), Gr.U(b)) == False{} : Bool}:
  +a = Nat.add(Sl.Slice.links(t), i)
  +fa = {N.fits.le(Nu.n31(), a, Nat.double(z), Li.le([t, z, i], [Li.Two{Li.E.d{Li.E.a{Li.E.k{Nu.n64()}, Many(16n)}}, Li.E.v{1n}}, Li.Two{Li.E.d{Li.E.a{Li.E.k{Nu.n64()}, Many(16n)}}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.k{128n}}],
      Li.E.a{Li.E.a{Li.E.k{128n}, Many(32n)}, Li.E.v{2n}}, Li.E.d{Li.E.v{1n}}, (lz, (lz, (hi, Unit{}))), {==}), Q.fits.double(z, Nu.n30(), fz)) : {N.fits(Nu.n31(), a) == True{} : Bool}}
  %Gr.nat(Sl.Slice.links(t), i) : {U32.is_lt(_, Gr.U(b)) == False{} : Bool}
  Fn.lt.no(a, b, Fn.small(Nu.n31(), a, {==}, fa), Fn.small(Nu.n30(), b, {==}, N.fits.le(Nu.n30(), b, z, K.le.trans(b, Nat.double(Nat.add(Nu.n64(), Nat.mul(Nu.n16(), t))), z, hb, lz), fz)), ge)

def under.no(+top: Nat, +z: Nat, +i: Nat, +hi: Li.Le(i, 128n), +fz: {N.fits(Nu.n30(), z) == True{} : Bool}, +lz: Li.Le(Nat.double(Fr.Frame.end(top)), z)) -> {My.Under(U32.from_nat(Nat.double(top)), Link(U32.from_nat(Nat.double(top)), i)) == False{} : Bool}:
  +t = Nat.double(top)
  +ft = Fn.small(Nu.n30(), t, {==}, N.fits.le(Nu.n30(), t, z, Li.le([t, z], [Li.Two{Li.E.d{Li.E.a{Li.E.k{Nu.n64()}, Many(16n)}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (lz, Unit{}), {==}), fz))
  %Equal.sym(U32, My.End(U32.from_nat(t)), Gr.U(Nat.double(Fr.Frame.end(top))), Ms.end(top, ft)) : {(U32.is_lt(Link(U32.from_nat(t), i), 128) || U32.is_lt(Link(U32.from_nat(t), i), _)) == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(t)), t, width(t, z, fz, lz)) : {(U32.is_lt(U32.add(Gr.U(Sl.Slice.links(_)), Gr.U(i)), 128) || U32.is_lt(U32.add(Gr.U(Sl.Slice.links(_)), Gr.U(i)), Gr.U(Nat.double(Fr.Frame.end(top))))) == False{} : Bool}
  %Equal.sym(Bool, U32.is_lt(U32.add(Gr.U(Sl.Slice.links(t)), Gr.U(i)), 128), False{}, less.no(t, z, i, 128n, hi, fz, lz, Li.le([t], [], Li.E.k{128n}, Li.E.d{Li.E.a{Li.E.k{Nu.n64()}, Many(16n)}}, Unit{}, {==}), Li.le([t, i], [], Li.E.k{128n}, Li.E.a{Li.E.a{Li.E.k{128n}, Many(32n)}, Li.E.v{1n}}, Unit{}, {==}))) :
    {(_ || U32.is_lt(U32.add(Gr.U(Sl.Slice.links(t)), Gr.U(i)), Gr.U(Nat.double(Fr.Frame.end(top))))) == False{} : Bool}
  less.no(t, z, i, Nat.double(Fr.Frame.end(top)), hi, fz, lz, K.le.refl(Nat.double(Fr.Frame.end(top))), Li.le([t, i], [], Li.E.d{Li.E.a{Li.E.k{Nu.n64()}, Many(16n)}}, Li.E.a{Li.E.a{Li.E.k{128n}, Many(32n)}, Li.E.v{1n}}, Unit{}, {==}))

def out.link(+top: Nat, +z: Nat, +i: Nat, +hi: Li.Le(i, 128n), +fz: {N.fits(Nu.n30(), z) == True{} : Bool}, +lz: Li.Le(Nat.double(Fr.Frame.end(top)), z)) -> {Kq.Out(U32.from_nat(Nat.double(top)), Link(U32.from_nat(Nat.double(top)), i)) == True{} : Bool}:
  +w = U32.from_nat(Nat.double(top))
  %Equal.sym(Bool, U32.is_lt(Link(w, i), 12), False{}, far.word(top, z, i, hi, fz, lz)) : {(Bool.not(_) && Bool.not(My.Under(w, Link(w, i)))) == True{} : Bool}
  %Equal.sym(Bool, My.Under(w, Link(w, i)), False{}, under.no(top, z, i, hi, fz, lz)) : {Bool.not(_) == True{} : Bool}
  {==}

def far(+m: Mm.Buffers, +top: Nat, hr: Fr.Room(m, top)) -> {Kq.Far(U32.from_nat(Nat.double(top))) == True{} : Bool}:
  (sp, rt) = hr
  (+z, h1) = sp
  (_, h2) = h1
  (+fz, +lz) = h2
  +w = U32.from_nat(Nat.double(top))
  K.and.i(Kq.Out(w, Link(w, 96n)) && Kq.Out(w, Link(w, 97n)), Kq.Out(w, Link(w, 98n)) && Kq.Out(w, Link(w, 99n)),
    K.and.i(Kq.Out(w, Link(w, 96n)), Kq.Out(w, Link(w, 97n)), out.link(top, z, 96n, {==}, fz, lz), out.link(top, z, 97n, {==}, fz, lz)),
    K.and.i(Kq.Out(w, Link(w, 98n)), Kq.Out(w, Link(w, 99n)), out.link(top, z, 98n, {==}, fz, lz), out.link(top, z, 99n, {==}, fz, lz)))

# no cell is half moved, for the frames that the code says
def all.of(+two: U32, +m: Mm.Buffers, +top: Nat, +r4: F.At(m, 3, 4, two), +hr: Fr.Room(m, top), h: Kq.Done(m)) -> {(Mk.Whole(m, U32.to_nat(two)) && Kq.Long(two, m)) == True{} : Bool}:
  +w = U32.from_nat(Nat.double(top))
  +rt = K.p2.snd(Fr.Space(m, 0, Fr.Frame.end(top)), F.At(m, 3, 4, w), hr)
  +h1 = {(%Kq.two.is(m, w, rt) : {Kq.Whole.at(_, m) == True{} : Bool}; h) : {Kq.Whole.at(w, m) == True{} : Bool}}
  %K.some.inj(U32, w, two, Equal.trans(Maybe<&2, U32>, Some{w}, Me.Read(m, 3, 4), Some{two}, Equal.sym(Maybe<&2, U32>, Me.Read(m, 3, 4), Some{w}, rt), r4)) : {(Mk.Whole(m, U32.to_nat(_)) && Kq.Long(_, m)) == True{} : Bool}
  (%far(m, top, hr) : {Bool.pick(Bool, _, Mk.Whole(m, U32.to_nat(w)) && Kq.Long(w, m), True{}) == True{} : Bool}; h1)

def done.of(+two: U32, +m: Mm.Buffers, +top: Nat, +r4: F.At(m, 3, 4, two), +hr: Fr.Room(m, top), h: Kq.Done(m)) -> Done(two, m):
  K.and.l(Mk.Whole(m, U32.to_nat(two)), Kq.Long(two, m), all.of(two, m, top, r4, hr, h))

def long.of(+two: U32, +m: Mm.Buffers, +top: Nat, +r4: F.At(m, 3, 4, two), +hr: Fr.Room(m, top), h: Kq.Done(m)) -> {Kq.Long(two, m) == True{} : Bool}:
  K.and.r(Mk.Whole(m, U32.to_nat(two)), Kq.Long(two, m), all.of(two, m, top, r4, hr, h))

def call.drop(+ru: Qr.Rule, +b: Nat, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +vs: List<&2, Nt.Wd>, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +at: U32, +ar: Nat, +r: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32, h: CallDone(ru, b, n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, at, ar, r, c, m, acc, io, most)) -> Isq.CallOut5(ru, b, n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, at, ar, r, c, m, acc, io, most):
  (+k2, (+m2, (+pc2, (+kc2, (_, x))))) = h
  (k2, (m2, (pc2, (kc2, x))))

def jump.drop(+ru: Qr.Rule, +b: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +at: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32, h: JumpDone(ru, b, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, at, c, m, acc, io, most)) -> Isq.JumpOut5(ru, b, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, at, c, m, acc, io, most):
  (+k2, (+m2, (_, x))) = h
  (k2, (m2, x))

# the same for a call and a jump to a function without a mark, from a memory where no cell is half moved (Kq.Done)
def call.of(+ru: Qr.Rule, +f: Nt.Fn, +to: U32, +b: Nat, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +vs: List<&2, Nt.Wd>, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +at: U32, +ar: Nat, +r: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32, +h4: Li.Le(4n, top), +hvs: Li.Le(Nv.Wds.length(ws_out), top), +hsp: Li.Le(2n+Fr.Depth(cs), Nu.n16()), +hb: {Ly.Fn.is_bulk(f) == False{} : Bool}, +dn: Kq.Done(m), hl: Ly.Lead(f, m, at, to),
  h: Isq.CallOut5(ru, b, n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, at, ar, r, c, m, acc, io, most)) ->
  Isq.CallOut5(ru, Nat.add(b, 2n), n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, to, ar, r, c, m, acc, io, most):
  (+k1, (+m1, (+pc, (+kc, (+hge, (+hk, (+s3, (hd, (hbr, (+si, at1)))))))))) = h
  +two = U32.from_nat(Nat.double(top))
  +c2 = {Con{Fr.Saved{pc, bank, vs}, cs} : List<&2, Fr.Saved>}
  +s = {Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}} : Nt.State}
  +hi = Ic.state_inv.inv(n, top, two, ws_m, gs_r, pg, Md.Max(most), ws_out, c2, False{}, m1, most, si)
  call.drop(ru, Nat.add(b, 2n), n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, to, ar, r, c, m, acc, io, most, call(ru, f, to, b, n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, at, ar, r, c, m, acc, io, most, h4, hvs, hsp, hb, hl,
    (k1, (m1, (pc, (kc, (done.of(two, m1, top, Sp.inv.r4(n, top, two, s, ws_out, c2, False{}, m1, hi), Sp.inv.room(n, top, two, s, ws_out, c2, False{}, m1, hi), Kq.done(m, m1, s3, dn)), (hge, (hk, (s3, (hd, (hbr, (si, at1)))))))))))))

def jump.of(+ru: Qr.Rule, +f: Nt.Fn, +to: U32, +b: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +at: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32, +h4: Li.Le(4n, top), +hvs: Li.Le(Nv.Wds.length(ws_out), top), +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()), +hb: {Ly.Fn.is_bulk(f) == False{} : Bool}, +dn: Kq.Done(m), hl: Ly.Lead(f, m, at, to),
  h: Isq.JumpOut5(ru, b, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, at, c, m, acc, io, most)) ->
  Isq.JumpOut5(ru, Nat.add(b, 2n), n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, to, c, m, acc, io, most):
  (+k1, (+m1, (+hge, (+hk, (+s3, (+si, at1)))))) = h
  +s = {Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}} : Nt.State}
  +hi = Ic.state_inv.inv(n, top, two, ws_m, gs_r, pg, Md.Max(most), ws_out, cs, Bool.not(bank), m1, most, si)
  jump.drop(ru, Nat.add(b, 2n), n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, to, c, m, acc, io, most, jump(ru, f, to, b, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, at, c, m, acc, io, most, h4, hvs, hsp, hb, hl,
    (k1, (m1, (done.of(two, m1, top, Sp.inv.r4(n, top, two, s, ws_out, cs, Bool.not(bank), m1, hi), Sp.inv.room(n, top, two, s, ws_out, cs, Bool.not(bank), m1, hi), Kq.done(m, m1, s3, dn)), (hge, (hk, (s3, (si, at1)))))))))

# the way to the code of a function of the runtime is as it was
def lead.same(+u: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +at: U32, +to: U32, +s: Kq.Same3(m, m1), h: Ly.Lead(Nt.Fn.rt{u}, m, at, to)) -> Ly.Lead(Nt.Fn.rt{u}, m1, at, to):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{Tuple{d, _}}}:
      K.ff(Ly.Lead(Nt.Fn.rt{u}, m1, at, to), d)
    case Inr{Inr{Tuple{+k, Tuple{hk, Tuple{hb, Tuple{sk, e}}}}}}:
      Inr{Inr{(k, (hk, (hb, (Kq.skip(k, 4, m, m1, U32.add(at, 1), s, sk), e))))}}
