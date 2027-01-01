import Base
import ./valid.bend as Va
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/memory.bend as Mm
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Shader/proofs/lane.bend as L
import ../../Machine/impl.bend as Ma
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Sure
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ../../Code/proofs/extend.bend as Pf
import ./contracts.bend as Ic
import ./rel.bend as Re
import ./state.bend as St
import ./frames.bend as Fr
import ./block.bend as Bl
import ./step.bend as Sp
import ./nums.bend as Ln
import ./ruled_host_step.bend as Hsq
import ./exp.bend as Ex
import ./ruled_exp.bend as Exq
import ./cells.bend as Ce
import ./ruled_cells.bend as Ceq
import ./control.bend as Ct
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Machine/proofs/host/rule.bend as Qr
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Machine/proofs/turn_memory.bend as Mt
import ./touch.bend as Tz
import ./ins_step.bend as Own
import ./ruled_keep.bend as Kq
import ./ruled_ins_step.bend as Isq
import ./order_cells.bend as Occ
import ../../Machine/proofs/host/order.bend as Or
import ../../Machine/proofs/host/kept.bend as Kt
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/may.bend as May

# The instructions of Native that make a cell, and the fork of the cell
# =====================================================================
#
# Made from ruled_ins_step.bend by a script: the step of a cell, with the forks of its turns in order (./order_cells.bend).

def Step5O(+zo: Ck.Rule, +ct: Nt.Cell, +h: Nat, +bound: Nat, +n: Re.Nums, +top: Nat, +ws2: List<&2, Nt.Wd>, +gs_r2: List<&2, Nt.Wd>, +pg2: Nat,
  +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +r: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +io: Sp.Streams, +most: U32) -> Data:
  +two = U32.from_nat(Nat.double(top))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, pc2 => Sigma<&2, &2, U32, kc2 =>
    K.P2(K.P2(L.Le(k, bound), Or.Ord(k, Occ.Made(ct, h), c, most)),
      K.P2(Kq.Same3(m, m2),
        K.P2(Bl.Block(Ex.Out.xs(r), n, m2, pc2, kc2),
          K.P2(Ic.StateInv(n, top, two, ws2, gs_r2, pg2, Md.Max(most), vs2, cs, bank, m2, most),
            Sp.InFrame(Sure.Steps(Or.Only(zo, Occ.Made(ct, h)), k, c, most), m2, pc2, Fr.Depth(cs), top, bank, two, acc, io)))))>>>>

# a cell that is no frame
def wrap.nil(+zo: Ck.Rule, +qu: Bk.Quan, -A: Data, +h: Nat, +bound: Nat, +n: Re.Nums, +top: Nat, +ws2: List<&2, Nt.Wd>, +gs_r2: List<&2, Nt.Wd>, +pg2: Nat,
  +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +io: Sp.Streams, +most: U32,
  p: K.P2(A, Isq.Step5(Or.Only(zo, Nil{}), bound, n, top, ws2, gs_r2, pg2, vs2, cs, bank, r, c, m, 4294967295, io, most))) ->
  K.P2(A, Step5O(zo, Nt.Cell.pair{qu}, h, bound, n, top, ws2, gs_r2, pg2, vs2, cs, bank, r, c, m, 4294967295, io, most)):
  (a, (+k, (+m2, (+pc2, (+kc2, (hk, (s3, (hb, (hsi, +at))))))))) = p
  +q : Sure.Rule = Or.Only(zo, Nil{})
  +kp = {K.p2.fst({Kt.Steps.kept(q, k, c, most) == True{} : Bool}, {Sure.Steps(q, k, c, most) == Mk.Steps(k, c, most) : Md.Cfg},
    Or.sound.kept(q, k, c, most, Occ.sound.in(Sure.Steps(q, k, c, most), m2, pc2, Fr.Depth(cs), top, bank, U32.from_nat(Nat.double(top)), 4294967295, io, at))) : {Kt.Steps.kept(q, k, c, most) == True{} : Bool}}
  (a, (k, (m2, (pc2, (kc2, ((hk, Or.ord.nil(k, zo, False{}, c, most, kp)), (s3, (hb, (hsi, at)))))))))

def step5.of_cells(+zo: Ck.Rule, +ct: Nt.Cell, +h: Nat, +b1: Nat, +b2: Nat, +bt: Nat, +n: Re.Nums, +top: Nat,
  +ws: List<&2, Nt.Wd>, +ws2: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +gs_r2: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc2: U32, +kc2: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hle: L.Le(Nat.add(b1, b2), bt), +hk1: L.Le(k1, b1), +s3_1: Kq.Same3(m, m1),
  +eflat: {Nt.Mem.get(ws2, Nt.Flat.at()) == Nt.Mem.get(ws, Nt.Flat.at()) : Nt.Wd},
  +hgs2: St.Regs(gs_r2),
  +hsi1: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, Md.Max(most), vs, cs, bank, m1, most),
  hbr1: Bl.Block(Ex.Out.xs(r), n, m1, pc2, kc2),
  +so: May.Sound(Sure.Steps(Or.Only(zo, Nil{}), k1, c, most)),
  st2: Occ.StepToO(zo, ct, h, b2, n, top, U32.from_nat(Nat.double(top)), Nt.State{ws2, gs_r2, pg, Md.Max(most), Nil{}}, vs2, cs, bank, Sure.Steps(Or.Only(zo, Nil{}), k1, c, most), m1, pc2, acc, io, most)) ->
  Step5O(zo, ct, h, bt, n, top, ws2, gs_r2, pg, vs2, cs, bank, r, c, m, acc, io, most):
  (+k2, (+m2, ((+hk2, +o2), (+s3_2, (sm2, (hi5_2, at2)))))) = st2
  +sp = Fr.Depth(cs)
  +two = U32.from_nat(Nat.double(top))
  +ra : Sure.Rule = Or.Only(zo, Occ.Made(ct, h))
  +d = Sure.Steps(Or.Only(zo, Nil{}), k1, c, most)
  +jo = Or.join(zo, Occ.Made(ct, h), k1, k2, c, most, so, o2)
  (Nat.add(k1, k2), (m2, (pc2, (kc2,
    ((K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bt, Ct.le.add(k1, b1, k2, b2, hk1, hk2), hle), Or.join.ord(zo, Occ.Made(ct, h), k1, k2, c, most, jo)),
     (Kq.trans(m2, m1, m, s3_2, s3_1),
      (Kq.block(Ex.Out.xs(r), n, m1, m2, pc2, kc2, s3_2, hbr1),
       (Own.state_inv.of_cells(n, top, two, ws, ws2, gs_r, gs_r2, pg, Md.Max(most), vs, vs2, cs, bank, m1, m2, most, eflat, hgs2, sm2, hi5_2, hsi1),
        %Equal.sym(Md.Cfg, Sure.Steps(ra, Nat.add(k1, k2), c, most), Sure.Steps(ra, k2, d, most), Or.join.cfg(zo, Occ.Made(ct, h), k1, k2, c, most, jo)) :
          Sp.InFrame(_, m2, pc2, sp, top, bank, two, acc, io);
        at2))))))))

def step.cell.two.step2(+zo: Ck.Rule, +ct: Nt.Cell, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32,
  +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(x)), +s3_1: Kq.Same3(m, m1),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(2n, h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  hheld: Re.Held(n, ct), +hnot_q0: {Ce.Cell.not_q0(ct) == True{} : Bool},
  +hfl: Ce.FieldsFlagged(Cd.Cell.asks(ct), [wx, wy]),
  +hut_x: Li.Le(Cd.Exp.next(x, True{}, Nv.Wds.length(vs)), top),
  +hrx : Re.Is(n, wx, xl, xh),
  +rmx1: Exq.RefMatch(Or.Only(zo, Nil{}), Cd.Exp.ref(x, True{}, Nv.Wds.length(vs)), n, m1, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  +rbx: Ex.RefBound(Cd.Exp.ref(x, True{}, Nv.Wds.length(vs)), Cd.Exp.next(x, True{}, Nv.Wds.length(vs))),
  +nax: Ex.NotAny(Cd.Exp.ref(x, True{}, Nv.Wds.length(vs))),
  +hsi1: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m1, most),
  ne: Exq.NeedRes(Or.Only(zo, Nil{}), y, Cd.Exp.ok2(x, True{}, Nv.Wds.length(vs)), Cd.Exp.next(x, True{}, Nv.Wds.length(vs)),
    Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, Nv.Wds.length(vs)), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, Nv.Wds.length(vs)), Cd.Exp.next(x, True{}, Nv.Wds.length(vs))), 0n,
      Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r)),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}}, vs, cs, bank, wy, Ex.Exp.budget(y), Sure.Steps(Or.Only(zo, Nil{}), k1, c, most), m1, pc1, 4294967295, io, most), +hz: {Ck.Puts.ok(Qr.Rule.zo(Or.Only(zo, Nil{})), h, 2n) == True{} : Bool}) ->
  Step5O(zo, ct, h, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top,
    Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
    Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, [wx, wy]), h, True{}}),
    cs, bank, r, c, m, 4294967295, io, most):
  (+k2, (+m2, (+kc2, (+yl, (+yh, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (+hi2, (+hry, (+rmy2, (+rby, (+nay, (+hlvy, (_, (+hut_y, (+htr2, (+hb2, at2)))))))))))))))))))) = ne
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +t = Nv.Wds.length(vs)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +rx = Cd.Exp.ref(x, True{}, t)
  +ry = Cd.Exp.ref(y, ok2, u)
  +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
  +r_c2 = Cd.Put(Ma.Op.cell_two{}, rx, ry, 0n, gnew)
  +pc2 = Ex.JumpTarget(pc1, Cd.Out.count(Cd.Exp.need(y, ok2, u, r_c2)), Cd.Out.count(r_c2))
  +i_c2 : Cd.Instr = Cd.Instr{Ma.Op.cell_two{}, rx, ry, 0, Cd.Word32.k{0}}
  +i_nw : Cd.Instr = Cd.Instr{Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, 0, Cd.Word32.k{U32.from_nat(t)}}
  +hb_c2 : Bl.Block(Con{i_c2, Ex.Out.xs(gnew)}, n, m2, pc2, kc2) = (%Ex.out.xs.ins(gnew, i_c2) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +kc_nw = U32.add(kc2, Bl.Mode.consts(Cd.Ref.mode(rx, U32.sub(kc2, pc2)), Cd.Ref.mode(ry, U32.add(U32.sub(kc2, pc2), Cd.Mode.size(Cd.Ref.mode(rx, U32.sub(kc2, pc2)))))))
  +hb_nw = Own.block.tail(Ma.Op.cell_two{}, rx, ry, 0, Cd.Word32.k{0}, Ex.Out.xs(gnew), n, m2, pc2, kc2, hb_c2)
  +e_nw = Equal.trans(List<&2, Cd.Instr>, Ex.Out.xs(gnew), Ex.Out.xs(Cd.Put(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)),
    Con{i_nw, Ex.Out.xs(r)}, Ex.out.xs.uses(Cd.Put(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r), t), Ex.out.xs.ins(r, i_nw))
  +kc_r = U32.add(kc_nw, Bl.Mode.consts(Cd.Ref.mode(Cd.Const(Cd.Cell.asks(ct), 0), U32.sub(kc_nw, U32.add(pc2, 4))), Cd.Ref.mode(Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, U32.add(U32.sub(kc_nw, U32.add(pc2, 4)), Cd.Mode.size(Cd.Ref.mode(Cd.Const(Cd.Cell.asks(ct), 0), U32.sub(kc_nw, U32.add(pc2, 4))))))))
  +hbr2 = Own.block.tail(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, 0, Cd.Word32.k{U32.from_nat(t)}, Ex.Out.xs(r), n, m2, U32.add(pc2, 4), kc_nw, (%e_nw : Bl.Block(_, n, m2, U32.add(pc2, 4), kc_nw); hb_nw))
  +hsi2 = Own.state_inv.of_exp(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, vs, cs, bank, m1, m2, most, sm2, hi2, hsi1)
  +hr2 = Sp.inv.room(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}}, vs, cs, bank, m2, hi2)
  +ht_gnew = K.p2.fst(Li.Le(1n+t, Ex.Out.top(gnew)), Li.Le(Ex.Out.top(r), Ex.Out.top(gnew)), Own.out.top.give.ge(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r))
  +hvs_top : Li.Le(1n+t, top) = K.le.trans(1n+t, Ex.Out.top(gnew), top, ht_gnew, (%Ex.out.top.ins(gnew, i_c2) : Li.Le(_, top); htr2))
  +rmx2 = Exq.ref.match.keep_below(Or.Only(zo, Nil{}), rx, n, m1, m2, fp, u, xl, xh, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rbx, rmx1)
  +rbx_top = Own.ref_bound.mono(rx, u, top, hut_x, rbx)
  +rby_top = Own.ref_bound.mono(ry, Cd.Exp.next(y, ok2, u), top, hut_y, rby)
  +hcomp = Exq.compat.ok2(Or.Only(zo, Nil{}), ok2, rx, ry, n, m2, fp, xl, xh, yl, yh, {==}, hlvy, rmx2, rmy2)
  +k12 = Nat.add(k1, k2)
  +s3_12 = Kq.trans(m2, m1, m, s3_2, s3_1)
  +at2p : Sp.At(Sure.Steps(Or.Only(zo, Nil{}), k12, c, most), m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, 4294967295, io) =
    (%Equal.sym(Md.Cfg, Sure.Steps(Or.Only(zo, Nil{}), k12, c, most), Sure.Steps(Or.Only(zo, Nil{}), k2, Sure.Steps(Or.Only(zo, Nil{}), k1, c, most), most), Hsq.steps.add(Or.Only(zo, Nil{}), k1, k2, c, most)) : Sp.At(_, m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, 4294967295, io); at2)
  +hge2 = K.lt.le(1n, h, hgt1)
  +hlen_q : Li.Le(2n+h, Q.times2(13n, pg)) = (%Fr.mul.times2(13n, pg) : Li.Le(2n+h, _); hlen)
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs_top, Unit{}), {==})
  +hvs_le = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs_top, Unit{}), {==})
  +asks = Cd.Cell.asks(ct)
  +hasks = Ce.cell.asks.cases(ct)
  +fbit1 = Ce.fields.fbit.head(U32.is_eq(asks, 16), wx, [wy], n, xl, xh, hfl, hrx)
  +hfl1 = Ce.fields.fl.tail(U32.is_eq(asks, 16), wx, [wy], hfl)
  +fbit2 = Ce.fields.fbit.head(U32.is_eq(asks, 16), wy, Nil{}, n, yl, yh, hfl1, hry)
  +hacc1 = Ce.fields.acc.step(asks, 4294967295, xh, True{}, Nt.Wd.is_data(wx), Ce.cell.asks.acc0(ct), fbit1, hasks)
  +hacc12 : Ce.FieldsAcc(asks, U32.and(4294967295, U32.and(xh, yh)), Bool.and(True{}, Nt.Wd.all_data([wx, wy]))) =
    (%Equal.sym(Bool, Bool.and(Nt.Wd.is_data(wy), True{}), Nt.Wd.is_data(wy), Ce.bool.and.true(Nt.Wd.is_data(wy))) : Ce.FieldsAcc(asks, U32.and(4294967295, U32.and(xh, yh)), Bool.and(Nt.Wd.is_data(wx), _));
     %Ce.u32.and.assoc(4294967295, xh, yh) : Ce.FieldsAcc(asks, _, Bool.and(Nt.Wd.is_data(wx), Nt.Wd.is_data(wy)));
     Ce.fields.acc.step(asks, U32.and(4294967295, xh), yh, Nt.Wd.is_data(wx), Nt.Wd.is_data(wy), hacc1, fbit2, hasks))
  +st_c2 = Ceq.cell.step.drop(Or.Only(zo, Nil{}), n, top, two, Nt.State{Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}}, vs, cs, bank,
    Sure.Steps(Or.Only(zo, Nil{}), k12, c, most), m2, U32.add(pc2, 4), U32.and(4294967295, U32.and(xh, yh)), io, most,
    {N.fits(Nu.n31(), Nv.Wds.length(Nt.Mem.put([wx, wy], ws, h))) == True{} : Bool},
    Ceq.cell_two.step(Or.Only(zo, Nil{}), n, top, two, ws, h, gs_rest, pg, Md.Max(most), Nil{}, vs, cs, bank, 0n, wx, Own.InsE(rx, ry, pc2, kc2), xl, xh, wy, yl, yh,
      Sure.Steps(Or.Only(zo, Nil{}), k12, c, most), m2, pc2, 4294967295, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most,
      Ic.state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m2, most, hsi2),
      hvs_le, hsp, htop, hge2, hlen_q, Own.state_inv.ws_fits31(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m2, most, hsi2),
      hrx, hry, Own.state_inv.inv5(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m2, most, hsi2), at2p,
      +m3 => +ws3 => +lw =>
        (%Ex.number.k(n, 0) : Mt.Ins(two, Qr.Rule.zo(Or.Only(zo, Nil{})), m3, pc2, U32.from_nat(fp), 60, Own.InsE(rx, ry, pc2, kc2), _, xl, xh, yl, yh);
         Isq.decode.ins.two(Or.Only(zo, Nil{}), two, Ma.Op.cell_two{}, rx, ry, Cd.Word32.k{0}, Ex.Out.xs(gnew), n, m3, pc2, kc2, fp, xl, xh, yl, yh, nax, nay, hcomp,
           Exq.ref.match.low(Or.Only(zo, Nil{}), rx, n, ws3, m2, m3, sp, top, bank, xl, xh, lw, hr2, hsp, rbx_top, rmx2),
           Exq.ref.match.low(Or.Only(zo, Nil{}), ry, n, ws3, m2, m3, sp, top, bank, yl, yh, lw, hr2, hsp, rby_top, rmy2), Ex.ref.may(two, rx, m2, top, sp, bank, Sp.inv.r4(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}}, vs, cs, bank, m2, hi2), hr2, hsp, rbx_top), Ex.ref.may(two, ry, m2, top, sp, bank, Sp.inv.r4(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}}, vs, cs, bank, m2, hi2), hr2, hsp, rby_top),
           Kq.block(Con{i_c2, Ex.Out.xs(gnew)}, n, m2, m3, pc2, kc2, Kq.low(ws3, m2, m3, lw), hb_c2))), Tz.puts.two(Qr.Rule.zo(Or.Only(zo, Nil{})), h, 0n, 0n, hz)))
  step5.of_cells(zo, ct, h, Nat.add(Ex.Exp.budget(x), Ex.Exp.budget(y)), 4n, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)),
    n, top, ws, Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{h}, gs_rest}, Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
    vs, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, [wx, wy]), h, True{}}),
    cs, bank, r, c, k12, m, m2, U32.add(U32.add(pc2, 4), 4), kc_r, 4294967295, io, most,
    Li.le([Ex.Exp.budget(x), Ex.Exp.budget(y)], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{4n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{6n}}}, Unit{}, {==}),
    Ct.le.add(k1, Ex.Exp.budget(x), k2, Ex.Exp.budget(y), hk1, hk2), s3_12, Own.mem.get.put.gt1([wx, wy], ws, h, hgt1),
    Ic.state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m2, most, hsi2), hsi2, hbr2,
    Occ.sound.in(Sure.Steps(Or.Only(zo, Nil{}), k12, c, most), m2, pc2, sp, top, bank, two, 4294967295, io, at2p),
    Occ.cell.general.step.of(zo, ct, [wx, wy], n, top, two, ws, h, gs_rest, pg, Md.Max(most), Nil{}, vs, cs, bank, 0,
      Sure.Steps(Or.Only(zo, Nil{}), k12, c, most), m2, pc2, io, most,
      (Ic.state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m2, most, hsi2), (hvs_top, hsp)), hlen_q, hheld, hnot_q0, (U32.and(4294967295, U32.and(xh, yh)), (hacc12, st_c2)),
      +m3 => +s3_23 => +ws3 => +m4 => +lw =>
        Isq.decode.new(Or.Only(zo, Nil{}), two, ct, 2n, 2n, t, r, n, m2, m3, m4, ws3, U32.add(pc2, 4), kc_nw, fp, {==}, s3_23, lw, hb_nw)))

def step.cell.two.step1(+zo: Ck.Rule, +ct: Nt.Cell, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32,
  +io: Sp.Streams, +most: U32, +nv: Nat,
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvy: {Va.Exp.is_valid(y, nv) == True{} : Bool}, +hoky: Ex.ExpOk(Own.ScrubExp(y), n),
  +evy: {Ck.Exp.run(Qr.Rule.zo(Or.Only(zo, Nil{})), y, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg) == Some{wy} : Maybe<&2, Nt.Wd>},
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(2n, h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  hheld: Re.Held(n, ct), +hnot_q0: {Ce.Cell.not_q0(ct) == True{} : Bool},
  +hfl: Ce.FieldsFlagged(Cd.Cell.asks(ct), [wx, wy]),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m, most),
  nx: Exq.NeedRes(Or.Only(zo, Nil{}), x, True{}, Nv.Wds.length(vs),
    Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, Nv.Wds.length(vs)), Cd.Exp.next(x, True{}, Nv.Wds.length(vs)),
      Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, Nv.Wds.length(vs)), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, Nv.Wds.length(vs)), Cd.Exp.next(x, True{}, Nv.Wds.length(vs))), 0n,
        Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r))),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}}, vs, cs, bank, wx, Ex.Exp.budget(x), c, m, pc, 4294967295, io, most), +hz: {Ck.Puts.ok(Qr.Rule.zo(Or.Only(zo, Nil{})), h, 2n) == True{} : Bool}) ->
  Step5O(zo, ct, h, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top,
    Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
    Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, [wx, wy]), h, True{}}),
    cs, bank, r, c, m, 4294967295, io, most):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (hrx, (rmx1, (+rbx, (+nax, (_, (+htu, (+hut_x, (+htr1, (+hb1, at1)))))))))))))))))))) = nx
  +two = U32.from_nat(Nat.double(top))
  +t = Nv.Wds.length(vs)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
  +r_c2 = Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok2, u), 0n, gnew)
  +r1 = Cd.Exp.need(y, ok2, u, r_c2)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, True{}, t, r1)), Cd.Out.count(r1))
  +hsi1 = Own.state_inv.of_exp(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  step.cell.two.step2(zo, ct, n, top, ws, h, gs_rest, pg, vs, cs, bank, x, y, wx, wy, xl, xh, r, c, k1, m, m1, pc1, io, most,
    hk1, s3_1, hsp, hgt1, hlen, hheld, hnot_q0, hfl, hut_x, hrx, rmx1, rbx, nax, hsi1,
    Isq.exp.need.of_code(Or.Only(zo, Nil{}), y, ok2, u, r_c2, n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}, vs, cs, bank, wy,
      Sure.Steps(Or.Only(zo, Nil{}), k1, c, most), m1, pc1, kc1, 4294967295, io, most, nv,
      Ic.state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m1, most, hsi1),
      htu, hut_x, htr1, hsp, hbool, hu, hvy, hoky, evy, hi1, hb1, at1), hz)

def step.cell.two(+zo: Ck.Rule, +ct: Nt.Cell, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +io: Sp.Streams, +most: U32, +nv: Nat,
  +hvs_top: Li.Le(Nv.Wds.length(vs), top),
  +htop_o: Li.Le(Ex.Out.top(Pf.CellFieldsTwo(x, y, Nv.Wds.length(vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r))), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvx: {Va.Exp.is_valid(x, nv) == True{} : Bool}, +hvy: {Va.Exp.is_valid(y, nv) == True{} : Bool},
  +evx: {Ck.Exp.run(Qr.Rule.zo(Or.Only(zo, Nil{})), x, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg) == Some{wx} : Maybe<&2, Nt.Wd>},
  +evy: {Ck.Exp.run(Qr.Rule.zo(Or.Only(zo, Nil{})), y, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg) == Some{wy} : Maybe<&2, Nt.Wd>},
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(2n, h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  +hnot_q0: {Ce.Cell.not_q0(ct) == True{} : Bool},
  +hfits: {Nt.Cell.fits(ct, 2n, [wx, wy]) == True{} : Bool},
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Pf.CellFieldsTwo(x, y, Nv.Wds.length(vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r))), n),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Pf.CellFieldsTwo(x, y, Nv.Wds.length(vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r))), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, U32.from_nat(Nat.double(top)), 4294967295, io), +hz: {Ck.Puts.ok(Qr.Rule.zo(Or.Only(zo, Nil{})), h, 2n) == True{} : Bool}) ->
  K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n),
    Step5O(zo, ct, h, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top,
      Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
      Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, [wx, wy]), h, True{}}),
      cs, bank, r, c, m, 4294967295, io, most)):
  +two = U32.from_nat(Nat.double(top))
  +t = Nv.Wds.length(vs)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
  +r1 = Cd.Exp.need(y, ok2, u, Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok2, u), 0n, gnew))
  +sc = Own.need.ok.two(x, True{}, t, y, ok2, u, Ma.Op.cell_two{}, 0, Cd.Word32.k{0}, gnew, n, nv, hbool, hvx, hvy, hiw)
  +hokx = K.p2.fst(Ex.ExpOk(Own.ScrubExp(x), n), K.P2(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(gnew), n)), sc)
  +sc1 = K.p2.snd(Ex.ExpOk(Own.ScrubExp(x), n), K.P2(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(gnew), n)), sc)
  +hoky = K.p2.fst(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(gnew), n), sc1)
  +hiw_gn = K.p2.snd(Ex.ExpOk(Own.ScrubExp(y), n), Own.InstrWordsOk(Ex.Out.xs(gnew), n), sc1)
  +gn_ok = Own.gnew.ok(ct, 2n, t, r, n, hiw_gn)
  +hwk = K.p2.fst(Own.Word32Ok(Cd.Ptr.high(ct, False{}, True{}), n), Own.InstrWordsOk(Ex.Out.xs(r), n), gn_ok)
  +hiw_r = K.p2.snd(Own.Word32Ok(Cd.Ptr.high(ct, False{}, True{}), n), Own.InstrWordsOk(Ex.Out.xs(r), n), gn_ok)
  +hheld = Own.cell.fits.held(ct, [wx, wy], n, hwk, hfits)
  +hfl = Own.cell.fits.flagged(ct, [wx, wy], hnot_q0, hfits)
  (hiw_r,
   step.cell.two.step1(zo, ct, n, top, ws, h, gs_rest, pg, vs, cs, bank, x, y, wx, wy, r, c, m, pc, io, most, nv,
     hsp, hbool, hu, hvy, hoky, evy, hgt1, hlen, hheld, hnot_q0, hfl, hsi,
     Isq.exp.need.of_code(Or.Only(zo, Nil{}), x, True{}, t, r1, n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}, vs, cs, bank, wx, c, m, pc, kc, 4294967295, io, most, nv,
       Ic.state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m, most, hsi),
       K.le.refl(t), hvs_top, htop_o, hsp, hbool, hu, hvx, hokx, evx,
       Ic.state_inv.inv(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m, most, hsi), hb, at), hz))

def step.cell.gen.fin(+zo: Ck.Rule, +ct: Nt.Cell, +es: List<&2, Nt.Exp>, +vals: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, Own.ExpsNeedBudget(es)), +s3_1: Kq.Same3(m, m1),
  +elen: {Nv.Wds.length(vals) == List.length(&2, Nt.Exp, es) : Nat},
  +efs: {Ce.FieldsSteps(vals) == Own.FieldsStepsExp(es) : Nat},
  +hvs_top: Li.Le(1n+Nv.Wds.length(vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  hheld: Re.Held(n, ct), +hnot_q0: {Ce.Cell.not_q0(ct) == True{} : Bool},
  +hfl: Ce.FieldsFlagged(Cd.Cell.asks(ct), vals),
  +hsi1: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m1, most),
  +at1: Sp.InFrame(Sure.Steps(Or.Only(zo, Nil{}), k1, c, most), m1, pc1, Fr.Depth(cs), top, bank, U32.from_nat(Nat.double(top)), 4294967295, io),
  fb: Sigma<&2, &1, U32, kc_nw =>
    Ce.P2T(Bl.Block(Ex.Out.xs(Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r)), n, m1, U32.add(pc1, U32.shln(U32.from_nat(Ce.FieldsSteps(vals)), 2n)), kc_nw),
      Ceq.FieldsIns(Or.Only(zo, Nil{}), U32.from_nat(Nat.double(top)), vals, n, m1, pc1, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 0n))>, +hz: {Ck.Puts.ok(Qr.Rule.zo(Or.Only(zo, Nil{})), h, Nv.Wds.length(vals)) == True{} : Bool}) ->
  Step5O(zo, ct, h, Nat.add(Own.ExpsNeedBudget(es), Nat.add(Nat.double(Own.FieldsStepsExp(es)), 2n)), n, top,
    Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg,
    Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}),
    cs, bank, r, c, m, 4294967295, io, most):
  (+kc_nw, (+hb_nw, fi)) = fb
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +t = Nv.Wds.length(vs)
  +len_es = List.length(&2, Nt.Exp, es)
  +pc_nw = U32.add(pc1, U32.shln(U32.from_nat(Ce.FieldsSteps(vals)), 2n))
  +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
  +i_nw : Cd.Instr = Cd.Instr{Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, 0, Cd.Word32.k{U32.from_nat(t)}}
  +e_nw = Equal.trans(List<&2, Cd.Instr>, Ex.Out.xs(gnew), Ex.Out.xs(Cd.Put(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)),
    Con{i_nw, Ex.Out.xs(r)}, Ex.out.xs.uses(Cd.Put(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, t, r), t), Ex.out.xs.ins(r, i_nw))
  +kc_r = U32.add(kc_nw, Bl.Mode.consts(Cd.Ref.mode(Cd.Const(Cd.Cell.asks(ct), 0), U32.sub(kc_nw, pc_nw)), Cd.Ref.mode(Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, U32.add(U32.sub(kc_nw, pc_nw), Cd.Mode.size(Cd.Ref.mode(Cd.Const(Cd.Cell.asks(ct), 0), U32.sub(kc_nw, pc_nw)))))))
  +hbr1 = Own.block.tail(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, 0, Cd.Word32.k{U32.from_nat(t)}, Ex.Out.xs(r), n, m1, pc_nw, kc_nw, (%e_nw : Bl.Block(_, n, m1, pc_nw, kc_nw); hb_nw))
  step5.of_cells(zo, ct, h, Own.ExpsNeedBudget(es), Nat.add(Nat.double(Ce.FieldsSteps(vals)), 2n),
    Nat.add(Own.ExpsNeedBudget(es), Nat.add(Nat.double(Own.FieldsStepsExp(es)), 2n)),
    n, top, ws, Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{h}, gs_rest}, Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg,
    vs, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}),
    cs, bank, r, c, k1, m, m1, U32.add(pc_nw, 4), kc_r, 4294967295, io, most,
    (%Equal.sym(Nat, Ce.FieldsSteps(vals), Own.FieldsStepsExp(es), efs) : L.Le(Nat.add(Own.ExpsNeedBudget(es), Nat.add(Nat.double(_), 2n)), Nat.add(Own.ExpsNeedBudget(es), Nat.add(Nat.double(Own.FieldsStepsExp(es)), 2n))); K.le.refl(Nat.add(Own.ExpsNeedBudget(es), Nat.add(Nat.double(Own.FieldsStepsExp(es)), 2n)))),
    hk1, s3_1, Own.mem.get.put.gt1(vals, ws, h, hgt1),
    Ic.state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m1, most, hsi1), hsi1, hbr1,
    Occ.sound.in(Sure.Steps(Or.Only(zo, Nil{}), k1, c, most), m1, pc1, Fr.Depth(cs), top, bank, two, 4294967295, io, at1),
    Occ.cell.general.step(zo, ct, vals, n, top, two, ws, h, gs_rest, pg, Md.Max(most), Nil{}, vs, cs, bank, 0,
      Sure.Steps(Or.Only(zo, Nil{}), k1, c, most), m1, pc1, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most,
      Ic.state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m1, most, hsi1),
      hvs_top, hsp, hgt1, hlen, Own.state_inv.ws_fits31(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m1, most, hsi1),
      hheld, hnot_q0, hfl, Own.state_inv.inv5(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m1, most, hsi1), at1, fi,
      +m2 => +s3_12 => +ws2 => +m3 => +lw =>
        Isq.decode.new(Or.Only(zo, Nil{}), two, ct, len_es, Nv.Wds.length(vals), t, r, n, m1, m2, m3, ws2, pc_nw, kc_nw, fp, elen, s3_12, lw, hb_nw), hz))

def step.cell.gen.of(+zo: Ck.Rule, +ct: Nt.Cell, +es: List<&2, Nt.Exp>, +vals: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +io: Sp.Streams, +most: U32,
  +elen: {Nv.Wds.length(vals) == List.length(&2, Nt.Exp, es) : Nat},
  +efs: {Ce.FieldsSteps(vals) == Own.FieldsStepsExp(es) : Nat},
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  hheld: Re.Held(n, ct), +hnot_q0: {Ce.Cell.not_q0(ct) == True{} : Bool},
  +hfl: Ce.FieldsFlagged(Cd.Cell.asks(ct), vals),
  en: Isq.ExpsNeedRes(Or.Only(zo, Nil{}), es, vals, Nv.Wds.length(vs),
    Cd.Fields.put(es, 0n, Nv.Wds.length(vs),
      Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r)),
    n, top, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, vs, cs, bank, c, m, pc, 4294967295, io, most), +hz: {Ck.Puts.ok(Qr.Rule.zo(Or.Only(zo, Nil{})), h, Nv.Wds.length(vals)) == True{} : Bool}) ->
  Step5O(zo, ct, h, Nat.add(Own.ExpsNeedBudget(es), Nat.add(Nat.double(Own.FieldsStepsExp(es)), 2n)), n, top,
    Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg,
    Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}),
    cs, bank, r, c, m, 4294967295, io, most):
  (+k1, (+m1, (+kc1, (+hk1, (+s3_1, (_, (_, (_, (+hsi1, (+ht_fp, (hro, (hb1, at1)))))))))))) = en
  +sp = Fr.Depth(cs)
  +two = U32.from_nat(Nat.double(top))
  +t = Nv.Wds.length(vs)
  +len_es = List.length(&2, Nt.Exp, es)
  +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
  +rf = Cd.Fields.put(es, 0n, t, gnew)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exps.need(es, t, rf)), Cd.Out.count(rf))
  +hr1 = Sp.inv.room(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}}, vs, cs, bank, m1,
    Ic.state_inv.inv(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m1, most, hsi1))
  +r41 = Sp.inv.r4(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), Nil{}}, vs, cs, bank, m1,
    Ic.state_inv.inv(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m1, most, hsi1))
  +ht_gnew = K.p2.fst(Li.Le(1n+t, Ex.Out.top(gnew)), Li.Le(Ex.Out.top(r), Ex.Out.top(gnew)),
    Own.out.top.give.ge(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, t, r))
  +hvs_top : Li.Le(1n+t, top) = K.le.trans(1n+t, Ex.Out.top(gnew), top, ht_gnew, (%Own.out.top.fields_put.eq(es, 0n, t, gnew) : Li.Le(_, top); ht_fp))
  step.cell.gen.fin(zo, ct, es, vals, n, top, ws, h, gs_rest, pg, vs, cs, bank, r, c, k1, m, m1, pc1, io, most,
    hk1, s3_1, elen, efs, hvs_top, hsp, hgt1, hlen, hheld, hnot_q0, hfl, hsi1, at1,
    Isq.fields.ins.build(Or.Only(zo, Nil{}), two, es, vals, 0n, t, gnew, n, m1, pc1, kc1, sp, top, bank, r41, hr1, hsp, hro, hb1), hz)

def step.cell.gen(+zo: Ck.Rule, +ct: Nt.Cell, +es: List<&2, Nt.Exp>, +vals: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +io: Sp.Streams, +most: U32, +nv: Nat,
  +hvs_top: Li.Le(Nv.Wds.length(vs), top),
  +htop_o: Li.Le(Ex.Out.top(Pf.CellFieldsGen(es, Nv.Wds.length(vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r))), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Va.Exp.all_valid(es, nv) == True{} : Bool},
  +elen: {Nv.Wds.length(vals) == List.length(&2, Nt.Exp, es) : Nat},
  +hev: Isq.ExpsEval(Or.Only(zo, Nil{}), es, vals, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg),
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  +hnot_q0: {Ce.Cell.not_q0(ct) == True{} : Bool},
  +hfits: {Nt.Cell.fits(ct, Nv.Wds.length(vals), vals) == True{} : Bool},
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Pf.CellFieldsGen(es, Nv.Wds.length(vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r))), n),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Pf.CellFieldsGen(es, Nv.Wds.length(vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r))), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, U32.from_nat(Nat.double(top)), 4294967295, io), +hz: {Ck.Puts.ok(Qr.Rule.zo(Or.Only(zo, Nil{})), h, Nv.Wds.length(vals)) == True{} : Bool}) ->
  K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n),
    Step5O(zo, ct, h, Nat.add(Own.ExpsNeedBudget(es), Nat.add(Nat.double(Own.FieldsStepsExp(es)), 2n)), n, top,
      Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg,
      Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}),
      cs, bank, r, c, m, 4294967295, io, most)):
  +t = Nv.Wds.length(vs)
  +len_es = List.length(&2, Nt.Exp, es)
  +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
  +rf = Cd.Fields.put(es, 0n, t, gnew)
  +sc = Own.exps.need.ok(es, t, rf, n, nv, hbool, hv, hiw, Own.InstrWordsOk(Ex.Out.xs(gnew), n),
    hi_rf => Own.fields.put.ok(es, 0n, t, gnew, n, hi_rf))
  +hoks = K.p2.fst(Own.ExpsOk(es, n), Own.InstrWordsOk(Ex.Out.xs(gnew), n), sc)
  +hiw_gn = K.p2.snd(Own.ExpsOk(es, n), Own.InstrWordsOk(Ex.Out.xs(gnew), n), sc)
  +gn_ok = Own.gnew.ok(ct, len_es, t, r, n, hiw_gn)
  +hwk = K.p2.fst(Own.Word32Ok(Cd.Ptr.high(ct, False{}, True{}), n), Own.InstrWordsOk(Ex.Out.xs(r), n), gn_ok)
  +hiw_r = K.p2.snd(Own.Word32Ok(Cd.Ptr.high(ct, False{}, True{}), n), Own.InstrWordsOk(Ex.Out.xs(r), n), gn_ok)
  +hheld = Own.cell.fits.held(ct, vals, n, hwk, hfits)
  +hfl = Own.cell.fits.flagged(ct, vals, hnot_q0, hfits)
  +efs = Isq.fields_steps.eq(Or.Only(zo, Nil{}), es, vals, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, hev)
  (hiw_r,
   step.cell.gen.of(zo, ct, es, vals, n, top, ws, h, gs_rest, pg, vs, cs, bank, r, c, m, pc, io, most,
     elen, efs, hsp, hgt1, hlen, hheld, hnot_q0, hfl,
     Isq.exps.need.all(Or.Only(zo, Nil{}), es, vals, t, rf, n, top, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, vs, cs, bank, c, m, pc, kc, 4294967295, io, most, nv,
       K.le.refl(t), hvs_top, htop_o, hsp, hbool, hu, hv, hoks, hev, hsi, hb, at), hz))

def step.cell.two.dispatch(+zo: Ck.Rule, +ct: Nt.Cell, +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +io: Sp.Streams, +most: U32, +nv: Nat,
  +hvs_top: Li.Le(Nv.Wds.length(vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Cell.put(ct, [x, y], Nv.Wds.length(vs), r)), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvx: {Va.Exp.is_valid(x, nv) == True{} : Bool}, +hvy: {Va.Exp.is_valid(y, nv) == True{} : Bool},
  +evx: {Ck.Exp.run(Qr.Rule.zo(Or.Only(zo, Nil{})), x, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg) == Some{wx} : Maybe<&2, Nt.Wd>},
  +evy: {Ck.Exp.run(Qr.Rule.zo(Or.Only(zo, Nil{})), y, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg) == Some{wy} : Maybe<&2, Nt.Wd>},
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(2n, h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  +hfits: {Nt.Cell.fits(ct, 2n, [wx, wy]) == True{} : Bool},
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Cd.Cell.put(ct, [x, y], Nv.Wds.length(vs), r)), n),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Cell.put(ct, [x, y], Nv.Wds.length(vs), r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, U32.from_nat(Nat.double(top)), 4294967295, io),
  sw: Either<&2, &1,
    K.P2({ct == Nt.Cell.pair{Bk.Quan.Q0{}} : Nt.Cell}, {Cd.Cell.fields(ct, [x, y], Nv.Wds.length(vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r)) == Pf.CellFieldsQ0(x, y, Nv.Wds.length(vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r)) : Cd.Out}),
    K.P2({Ce.Cell.not_q0(ct) == True{} : Bool}, {Cd.Cell.fields(ct, [x, y], Nv.Wds.length(vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r)) == Pf.CellFieldsTwo(x, y, Nv.Wds.length(vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, Nv.Wds.length(vs), r)) : Cd.Out})>, +hz: {Ck.Puts.ok(Qr.Rule.zo(Or.Only(zo, Nil{})), h, 2n) == True{} : Bool}) ->
  K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n),
    Step5O(zo, ct, h, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top,
      Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
      Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, [wx, wy]), h, True{}}),
      cs, bank, r, c, m, 4294967295, io, most)):
  match sw:
    case Inl{Tuple{+ect, +ecf}}:
      +t = Nv.Wds.length(vs)
      +gn_q0 = Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, t, r)
      +hfits_q0 : {Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q0{}}, 2n, [wx, wy]) == True{} : Bool} = (%ect : {Nt.Cell.fits(_, 2n, [wx, wy]) == True{} : Bool}; hfits)
      +htop_q0 : Li.Le(Ex.Out.top(Pf.CellFieldsQ0(x, y, t, gn_q0)), top) =
        (%ect : Li.Le(Ex.Out.top(Pf.CellFieldsQ0(x, y, t, Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(_), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(_, False{}, True{})}, t, r))), top);
         %ecf : Li.Le(Ex.Out.top(_), top); htop_o)
      +hiw_q0 : Own.InstrWordsOk(Ex.Out.xs(Pf.CellFieldsQ0(x, y, t, gn_q0)), n) =
        (%ect : Own.InstrWordsOk(Ex.Out.xs(Pf.CellFieldsQ0(x, y, t, Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(_), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(_, False{}, True{})}, t, r))), n);
         %ecf : Own.InstrWordsOk(Ex.Out.xs(_), n); hiw)
      +hb_q0 : Bl.Block(Ex.Out.xs(Pf.CellFieldsQ0(x, y, t, gn_q0)), n, m, pc, kc) =
        (%ect : Bl.Block(Ex.Out.xs(Pf.CellFieldsQ0(x, y, t, Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(_), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(_, False{}, True{})}, t, r))), n, m, pc, kc);
         %ecf : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb)
      %Equal.sym(Nt.Cell, ct, Nt.Cell.pair{Bk.Quan.Q0{}}, ect) :
        K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n), Step5O(zo, _, h, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top, Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{_, Nt.Cell.is_data(_, [wx, wy]), h, True{}}), cs, bank, r, c, m, 4294967295, io, most))
      wrap.nil(zo, Bk.Quan.Q0{}, Own.InstrWordsOk(Ex.Out.xs(r), n), h, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top, Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, [wx, wy]), h, True{}}), cs, bank, r, c, m, io, most,
        Isq.step.cell.q0(Or.Only(zo, Nil{}), n, top, ws, h, gs_rest, pg, vs, cs, bank, x, y, wx, wy, r, c, m, pc, kc, io, most, nv,
        hvs_top, htop_q0, hsp, hbool, hu, hvx, hvy, evx, evy, hgt1, hlen, Own.cell.fits.q0.flagged(wx, wy, hfits_q0), hiw_q0, hsi, hb_q0, at, hz))
    case Inr{Tuple{+hnot_q0, +ecf}}:
      +t = Nv.Wds.length(vs)
      +gn = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
      step.cell.two(zo, ct, n, top, ws, h, gs_rest, pg, vs, cs, bank, x, y, wx, wy, r, c, m, pc, kc, io, most, nv,
        hvs_top, (%ecf : Li.Le(Ex.Out.top(_), top); htop_o), hsp, hbool, hu, hvx, hvy, evx, evy, hgt1, hlen, hnot_q0, hfits,
        (%ecf : Own.InstrWordsOk(Ex.Out.xs(_), n); hiw), hsi, (%ecf : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb), at, hz)

def step.cell(+zo: Ck.Rule, +ct: Nt.Cell, es: List<&2, Nt.Exp>, vals: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hvs_top: Li.Le(Nv.Wds.length(vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Cell.put(ct, es, Nv.Wds.length(vs), r)), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Va.Exp.all_valid(es, nv) == True{} : Bool},
  +elen: {Nv.Wds.length(vals) == List.length(&2, Nt.Exp, es) : Nat},
  +hev: Isq.ExpsEval(Or.Only(zo, Nil{}), es, vals, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg),
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  +hfits: {Nt.Cell.fits(ct, Nv.Wds.length(vals), vals) == True{} : Bool},
  +hiw: Own.InstrWordsOk(Ex.Out.xs(Cd.Cell.put(ct, es, Nv.Wds.length(vs), r)), n),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, Md.Max(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Cell.put(ct, es, Nv.Wds.length(vs), r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs), +hz: {Ck.Puts.ok(Qr.Rule.zo(Or.Only(zo, Nil{})), h, Nv.Wds.length(vals)) == True{} : Bool}) ->
  K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n),
    Step5O(zo, ct, h, Own.CellBudget(es), n, top,
      Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg,
      Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}),
      cs, bank, r, c, m, 4294967295, Sp.Streams{gs, xs, qs}, most)):
  match es vals htop_o hv elen hev hlen hfits hiw hb hz:
    case Nil{} Nil{} hto hv0 el0 hev0 hl0 hf0 hiw0 hb0 +hz0:
      +t = Nv.Wds.length(vs)
      +gn = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(0n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
      +eq = Pf.cell_fields.eq.nil(ct, t, gn)
      step.cell.gen(zo, ct, Nil{}, Nil{}, n, top, ws, h, gs_rest, pg, vs, cs, bank, r, c, m, pc, kc, Sp.Streams{gs, xs, qs}, most, nv,
        hvs_top, (%eq : Li.Le(Ex.Out.top(_), top); hto), hsp, hbool, hu, hv0, el0, hev0, hgt1, hl0,
        Own.cell.fits.not_q0(ct, Nil{}, {==}, hf0), hf0, (%eq : Own.InstrWordsOk(Ex.Out.xs(_), n); hiw0), hsi, (%eq : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb0), at, hz0)
    case Con{+x, Nil{}} Con{+wx, Nil{}} hto hv0 el0 hev0 hl0 hf0 hiw0 hb0 +hz0:
      +t = Nv.Wds.length(vs)
      +gn = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(1n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
      +eq = Pf.cell_fields.eq.one(ct, x, t, gn)
      +ez : {Nat.add(Ex.Exp.budget(x), 0n) == Ex.Exp.budget(x) : Nat} = K.add.zero(Ex.Exp.budget(x))
      %ez :
        K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n), Step5O(zo, ct, h, Nat.add(_, 4n), n, top, Nt.Mem.put([wx], ws, h), Con{Nt.Wd.adr{Nat.add(1n, h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, [wx]), h, True{}}), cs, bank, r, c, m, 4294967295, Sp.Streams{gs, xs, qs}, most))
      step.cell.gen(zo, ct, [x], [wx], n, top, ws, h, gs_rest, pg, vs, cs, bank, r, c, m, pc, kc, Sp.Streams{gs, xs, qs}, most, nv,
        hvs_top, (%eq : Li.Le(Ex.Out.top(_), top); hto), hsp, hbool, hu, hv0, el0, hev0, hgt1, hl0,
        Own.cell.fits.not_q0(ct, [wx], {==}, hf0), hf0, (%eq : Own.InstrWordsOk(Ex.Out.xs(_), n); hiw0), hsi, (%eq : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb0), at, hz0)
    case Con{+x, Con{+y, Nil{}}} Con{+wx, Con{+wy, Nil{}}} hto hv0 _ Tuple{evx, Tuple{evy, _}} hl0 hf0 hiw0 hb0 +hz0:
      +t = Nv.Wds.length(vs)
      +gn = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
      +hvx = K.and.l(Va.Exp.is_valid(x, nv), Va.Exp.all_valid([y], nv), hv0)
      +hvy = K.and.l(Va.Exp.is_valid(y, nv), True{}, K.and.r(Va.Exp.is_valid(x, nv), Va.Exp.all_valid([y], nv), hv0))
      step.cell.two.dispatch(zo, ct, x, y, wx, wy, n, top, ws, h, gs_rest, pg, vs, cs, bank, r, c, m, pc, kc, Sp.Streams{gs, xs, qs}, most, nv,
        hvs_top, hto, hsp, hbool, hu, hvx, hvy, evx, evy, hgt1, hl0, hf0, hiw0, hsi, hb0, at, Own.cell_fields.eq.two.not_q0(ct, x, y, t, gn), hz0)
    case Con{+x, Con{+y, Con{+z, +er}}} Con{+wx, Con{+wy, Con{+wz, +vr}}} hto hv0 el0 hev0 hl0 hf0 hiw0 hb0 +hz0:
      +t = Nv.Wds.length(vs)
      +es0 : List<&2, Nt.Exp> = Con{x, Con{y, Con{z, er}}}
      +vs0 : List<&2, Nt.Wd> = Con{wx, Con{wy, Con{wz, vr}}}
      +gn = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es0))}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
      +eq = Pf.cell_fields.eq.many(ct, x, y, z, er, t, gn)
      step.cell.gen(zo, ct, es0, vs0, n, top, ws, h, gs_rest, pg, vs, cs, bank, r, c, m, pc, kc, Sp.Streams{gs, xs, qs}, most, nv,
        hvs_top, (%eq : Li.Le(Ex.Out.top(_), top); hto), hsp, hbool, hu, hv0, el0, hev0, hgt1, hl0,
        Own.cell.fits.not_q0(ct, vs0, {==}, hf0), hf0, (%eq : Own.InstrWordsOk(Ex.Out.xs(_), n); hiw0), hsi, (%eq : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb0), at, hz0)
    case Nil{} Con{_, _} _ _ _ hf _ _ _ _ +hz0:
      Empty.absurd(K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n), Step5O(zo, ct, h, Own.CellBudget(es), n, top, Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}), cs, bank, r, c, m, 4294967295, Sp.Streams{gs, xs, qs}, most)), hf)
    case Con{_, _} Nil{} _ _ _ hf _ _ _ _ +hz0:
      Empty.absurd(K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n), Step5O(zo, ct, h, Own.CellBudget(es), n, top, Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}), cs, bank, r, c, m, 4294967295, Sp.Streams{gs, xs, qs}, most)), hf)
    case Con{_, Nil{}} Con{_, Con{_, _}} _ _ _ Tuple{_, hf} _ _ _ _ +hz0:
      Empty.absurd(K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n), Step5O(zo, ct, h, Own.CellBudget(es), n, top, Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}), cs, bank, r, c, m, 4294967295, Sp.Streams{gs, xs, qs}, most)), hf)
    case Con{_, Con{_, _}} Con{_, Nil{}} _ _ _ Tuple{_, hf} _ _ _ _ +hz0:
      Empty.absurd(K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n), Step5O(zo, ct, h, Own.CellBudget(es), n, top, Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}), cs, bank, r, c, m, 4294967295, Sp.Streams{gs, xs, qs}, most)), hf)
    case Con{_, Con{_, Nil{}}} Con{_, Con{_, Con{_, _}}} _ _ _ Tuple{_, Tuple{_, hf}} _ _ _ _ +hz0:
      Empty.absurd(K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n), Step5O(zo, ct, h, Own.CellBudget(es), n, top, Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}), cs, bank, r, c, m, 4294967295, Sp.Streams{gs, xs, qs}, most)), hf)
    case Con{_, Con{_, Con{_, _}}} Con{_, Con{_, Nil{}}} _ _ _ Tuple{_, Tuple{_, hf}} _ _ _ _ +hz0:
      Empty.absurd(K.P2(Own.InstrWordsOk(Ex.Out.xs(r), n), Step5O(zo, ct, h, Own.CellBudget(es), n, top, Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}), cs, bank, r, c, m, 4294967295, Sp.Streams{gs, xs, qs}, most)), hf)
