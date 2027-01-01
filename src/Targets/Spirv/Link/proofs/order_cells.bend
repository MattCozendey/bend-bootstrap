import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Shader/proofs/lane.bend as L
import ../../Machine/proofs/tail.bend as T
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Sure
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./state.bend as St
import ./frames.bend as Fr
import ./step.bend as Sp
import ./ruled_step.bend as Spq
import ./ruled_host_step.bend as Hsq
import ../../../../Shared/proofs/nums.bend as Nms
import ../../Machine/proofs/host/rule.bend as Qr
import ./ruled_ops.bend as Qo
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Machine/proofs/turn_memory.bend as Mt
import ./touch.bend as Tz
import ./cells.bend as Own
import ./ruled_keep.bend as Kq
import ../../../../Shared/proofs/numop.bend as Nq
import ./ruled_cells.bend as Ceq
import ../../Machine/proofs/host/order.bend as Or
import ../../Machine/proofs/host/kept.bend as Kt
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/may.bend as May
import ../../Machine/proofs/host/live.bend as Lv

# The cell of Native, and its fork
# ================================
#
# Made from ruled_cells.bend by a script. There the turns of a cell keep one rule. Here the turns that write its fields push no fork, and the last turn, that of the cell itself, pushes the fork of a frame (Or.Ord of ../../Machine/proofs/host/order.bend).

# the forks of a cell t at h
def Made(t: Nt.Cell, h: Nat) -> Or.Lows():
  match t:
    case Nt.Cell.frame{}:
      Con{Cd.Low8(h), Nil{}}
    case _:
      Nil{}

def among.own(+x: U32) -> {(U32.is_eq(x, x) || False{}) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(x, x), True{}, Nq.eq.same(x)) : {(_ || False{}) == True{} : Bool}
  {==}

def made.ok(+zo: Ck.Rule, t: Nt.Cell, +h: Nat) -> {Qo.Cell.ok(Or.Only(zo, Made(t, h)), t, h) == True{} : Bool}:
  match t:
    case Nt.Cell.frame{}:
      among.own(Cd.Low8(h))
    case Nt.Cell.ctor{_, _}:
      {==}
    case Nt.Cell.pair{_}:
      {==}
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}

def made.one(t: Nt.Cell, +h: Nat, +c: Md.Cfg, +most: U32, o: Or.One(Made(t, h), c, most)) -> Or.Ord(1n, Made(t, h), c, most):
  match t:
    case Nt.Cell.frame{}:
      Inr{(Cd.Low8(h), (Nil{}, ({==}, (o, {==}))))}
    case Nt.Cell.ctor{_, _}:
      Inl{(o, {==})}
    case Nt.Cell.pair{_}:
      Inl{(o, {==})}
    case Nt.Cell.con{}:
      Inl{(o, {==})}
    case Nt.Cell.fun{}:
      Inl{(o, {==})}
    case Nt.Cell.exp{}:
      Inl{(o, {==})}

def StepToO(+zo: Ck.Rule, +t: Nt.Cell, +h: Nat, +max_k: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32, +io: Sp.Streams, +most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 =>
    K.P2(K.P2(L.Le(k, max_k), Or.Ord(k, Made(t, h), c, most)),
      K.P2(Kq.Same3(m, m3),
        K.P2(Own.SameMem(m, m3),
          K.P2(Sp.Inv5(n, top, two, s2, vs2, cs, bank, m3),
            Sp.InFrame(Sure.Steps(Or.Only(zo, Made(t, h)), k, c, most), m3, pc2, Fr.Depth(cs), top, bank, two, acc2, io)))))>>

def sound(+c: Md.Cfg, +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, e: {c == Md.Cfg.on{vs, m, b, r} : Md.Cfg}) -> May.Sound(c):
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{vs, m, b, r}, e) : May.Sound(_)
  {==}

def sound.up(+c: Md.Cfg, +m: Mm.Buffers, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +b: Nat, +r: Md.Rest, h: Aw.Up(c, m, left, pc, fp, alt, sp, two, acc, b, r)) -> May.Sound(c):
  ((+o, e), _) = h
  sound(c, Lv.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, b, r, e)

def sound.at(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), h: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) -> May.Sound(c):
  (+up, (+left, (+b, (+ts, ((+o, e), _))))) = h
  sound(c, Lv.Vars(T.Kept{Bool.pick(U32, up, 1, 0), left, pc, fp, alt, sp, two, acc, m}, o), m, b, Md.Rest{ts, gs, xs, qs}, e)

def sound.in(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +sp: Nat, +top: Nat, +bank: Bool, +two: U32, +acc: U32, +io: Sp.Streams, h: Sp.InFrame(c, m, pc, sp, top, bank, two, acc, io)) -> May.Sound(c):
  sound.at(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), h)

def step.trans.of(+zo: Ck.Rule, +t: Nt.Cell, +h: Nat, +k1: Nat, +k2: Nat, +j1: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +pc2: U32, +acc2: U32,
  +io: Sp.Streams, +most: U32,
  +hj1: L.Le(j1, k1), +s3_1: Kq.Same3(m, m1), sm_1: Own.SameMem(m, m1), so: May.Sound(Sure.Steps(Or.Only(zo, Nil{}), j1, c, most)),
  st2: StepToO(zo, t, h, k2, n, top, two, s2, vs2, cs, bank, Sure.Steps(Or.Only(zo, Nil{}), j1, c, most), m1, pc2, acc2, io, most)) ->
  StepToO(zo, t, h, Nat.add(k1, k2), n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most):
  (+j2, (+m2, ((+hj2, +o2), (+s3_2, (sm_2, (hi2, hat2)))))) = st2
  +sp = Fr.Depth(cs)
  +ra : Sure.Rule = Or.Only(zo, Made(t, h))
  +d = Sure.Steps(Or.Only(zo, Nil{}), j1, c, most)
  +jo = Or.join(zo, Made(t, h), j1, j2, c, most, so, o2)
  +e = Or.join.cfg(zo, Made(t, h), j1, j2, c, most, jo)
  +o = Or.join.ord(zo, Made(t, h), j1, j2, c, most, jo)
  +hj = Li.le([j1, k1, j2, k2], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.v{3n}}, (hj1, (hj2, Unit{})), {==})
  (Nat.add(j1, j2), (m2,
    ((hj, o),
     (Kq.trans(m2, m1, m, s3_2, s3_1),
      (Own.same.mem.trans(m, m1, m2, sm_1, sm_2),
       (hi2,
        %Equal.sym(Md.Cfg, Sure.Steps(ra, Nat.add(j1, j2), c, most), Sure.Steps(ra, j2, d, most), e) :
          Sp.InFrame(_, m2, pc2, sp, top, bank, two, acc2, io);
        hat2))))))

def step.trans(+zo: Ck.Rule, +t: Nt.Cell, +h: Nat, +k1: Nat, +k2: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s1: Nt.State, +vs1: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc1: U32, +acc1: U32, +pc2: U32, +acc2: U32,
  +io: Sp.Streams, +most: U32,
  st1: Ceq.StepTo(Or.Only(zo, Nil{}), k1, n, top, two, s1, vs1, cs, bank, c, m, pc1, acc1, io, most),
  go: @+c1: Md.Cfg -> @+m1: Mm.Buffers -> Kq.Same3(m, m1) -> Sp.Inv5(n, top, two, s1, vs1, cs, bank, m1) ->
    Sp.InFrame(c1, m1, pc1, Fr.Depth(cs), top, bank, two, acc1, io) ->
    StepToO(zo, t, h, k2, n, top, two, s2, vs2, cs, bank, c1, m1, pc2, acc2, io, most)) ->
  StepToO(zo, t, h, Nat.add(k1, k2), n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most):
  (+j1, (+m1, (+hj1, (+s3_1, (sm_1, (hi1, +hat1)))))) = st1
  +d = Sure.Steps(Or.Only(zo, Nil{}), j1, c, most)
  step.trans.of(zo, t, h, k1, k2, j1, n, top, two, s2, vs2, cs, bank, c, m, m1, pc2, acc2, io, most, hj1, s3_1, sm_1,
    sound.in(d, m1, pc1, Fr.Depth(cs), top, bank, two, acc1, io, hat1), go(d)(m1)(s3_1)(hi1)(hat1))

def wake.turn.fin(+zo: Ck.Rule, +t: Nt.Cell, +h: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32,
  +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3_1: Kq.Same3(m, m1), sm_1: Own.SameMem(m, m1),
  +hup: Aw.Up(Sure.Steps(Or.Only(zo, Nil{}), k, c, most), m1, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, b, Sp.Rest(ts, io)),
  res: Sigma<&2, &1, Mm.Buffers, m2 =>
      Own.P2T(Kq.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, s2, vs2, cs, bank, m2),
        Spq.Advance(Or.Only(zo, Made(t, h)), two, pc, Fr.Depth(cs), top, bank, acc, m1, pc2, acc2, m2))))>) ->
  StepToO(zo, t, h, 2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most):
  (+m2, (+s3_2, (sm_2, (hi2, turn)))) = res
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +ra : Sure.Rule = Or.Only(zo, Made(t, h))
  +d = Sure.Steps(Or.Only(zo, Nil{}), k, c, most)
  +at2 : Sp.InFrame(Sure.Steps(ra, 1n, d, most), m2, pc2, sp, top, bank, two, acc2, io) = Qr.going(ra, d, left, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m1, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc2, m2, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hup, turn)
  +kp = {K.p2.fst({Kt.Steps.kept(ra, 1n, d, most) == True{} : Bool}, {Sure.Steps(ra, 1n, d, most) == Mk.Steps(1n, d, most) : Md.Cfg}, Or.sound.kept(ra, 1n, d, most, sound.in(Sure.Steps(ra, 1n, d, most), m2, pc2, sp, top, bank, two, acc2, io, at2))) : {Kt.Steps.kept(ra, 1n, d, most) == True{} : Bool}}
  +o1 = {made.one(t, h, d, most, (zo, (False{}, K.and.l(Kt.Step.kept(ra, d, most), True{}, kp)))) : Or.Ord(1n, Made(t, h), d, most)}
  +jo = Or.join(zo, Made(t, h), k, 1n, c, most, sound.up(d, m1, left, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, b, Sp.Rest(ts, io), hup), o1)
  +e = Or.join.cfg(zo, Made(t, h), k, 1n, c, most, jo)
  +o = Or.join.ord(zo, Made(t, h), k, 1n, c, most, jo)
  (Nat.add(k, 1n), (m2,
    ((Li.le([k], [Li.Two{Li.E.v{0n}, Li.E.k{1n}}], Li.E.a{Li.E.v{0n}, Li.E.k{1n}}, Li.E.k{2n}, (hk, Unit{}), {==}), o),
     (Kq.trans(m2, m1, m, s3_2, s3_1),
      (Own.same.mem.trans(m, m1, m2, sm_1, sm_2),
       (hi2,
        %Equal.sym(Md.Cfg, Sure.Steps(ra, Nat.add(k, 1n), c, most), Sure.Steps(ra, 1n, d, most), e) :
          Sp.InFrame(_, m2, pc2, sp, top, bank, two, acc2, io);
        at2))))))

def wake.turn.go(+zo: Ck.Rule, +t: Nt.Cell, +h: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32,
  +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  wk: Hsq.Woke5(Or.Only(zo, Nil{}), c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most),
  body: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Sp.Inv5(n, top, two, s, vs, cs, bank, m1) ->
    Sigma<&2, &1, Mm.Buffers, m2 =>
      Own.P2T(Kq.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, s2, vs2, cs, bank, m2),
        Spq.Advance(Or.Only(zo, Made(t, h)), two, pc, Fr.Depth(cs), top, bank, acc, m1, pc2, acc2, m2))))>) ->
  StepToO(zo, t, h, 2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (+k, (+m1, (+ws1, (+left, (+b, (+ts, (+hk, (+lw, (calm1, (r5_1, hup)))))))))) = wk
  +s3_1 = Kq.low(ws1, m, m1, lw)
  +sm_1 = Own.same.mem.low(ws1, m, m1, lw)
  +hi1 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws1, m, m1, lw, hgs, hvs, hsp, calm1, hi)
  wake.turn.fin(zo, t, h, n, top, two, s2, vs2, cs, bank, c, k, m, m1, pc, acc, pc2, acc2, left, b, ts, io, most, hk, s3_1, sm_1, hup,
    body(m1)(ws1)(lw)((hi1, r5_1)))

def wake.turn(+zo: Ck.Rule, +t: Nt.Cell, +h: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32,
  +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +htop: Li.Le(1n, top),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  body: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Sp.Inv5(n, top, two, s, vs, cs, bank, m1) ->
    Sigma<&2, &1, Mm.Buffers, m2 =>
      Own.P2T(Kq.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, s2, vs2, cs, bank, m2),
        Spq.Advance(Or.Only(zo, Made(t, h)), two, pc, Fr.Depth(cs), top, bank, acc, m1, pc2, acc2, m2))))>) ->
  StepToO(zo, t, h, 2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (+hi, r5) = hi5
  +sp = Fr.Depth(cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, Sp.inv.room(n, top, two, s, vs, cs, bank, m, hi), hsp, htop)
  wake.turn.go(zo, t, h, n, top, two, s, vs, s2, vs2, cs, bank, c, m, pc, acc, pc2, acc2, io, most, (hgs, (hvs, hsp)), hi,
    Hsq.wake5(Or.Only(zo, Nil{}), c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, Sp.inv.calm(n, top, two, s, vs, cs, bank, m, hi), r5, nz, hat),
    body)

def new.step(+zo: Ck.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +t: Nt.Cell, +is_d: Bool, +len: Nat, +x2: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.Regs(Con{Nt.Wd.adr{h}, gs_rest}),
  +hvs: Li.Le(1n+Nv.Wds.length(vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hlen: Li.Le(Nat.add(len, h), Q.times2(13n, pg)),
  hheld: Re.Held(n, t),
  +hacc: {U32.and(acc, Cd.Cell.asks(t)) == Bool.pick(U32, is_d, 16, 0) : U32},
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Mt.Ins(two, Qr.Rule.zo(Or.Only(zo, Nil{})), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 49, 0, U32.from_nat(Nv.Wds.length(vs)), Cd.Cell.asks(t), x2, Cd.Low8(len), Re.Number(n, Cd.Ptr.high(t, False{}, True{})))) ->
  StepToO(zo, t, h, 2n, n, top, two, Nt.State{ws, Con{Nt.Wd.adr{Nat.add(len, h)}, gs_rest}, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.ptr{t, is_d, h, True{}}), cs, bank, c, m, U32.add(pc, 4), 4294967295, Sp.Streams{gs_h, xs, qs}, most):
  +htop = Li.le([Nv.Wds.length(vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +hvs_le = Li.le([Nv.Wds.length(vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  wake.turn(zo, t, h, n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs,
    Nt.State{ws, Con{Nt.Wd.adr{Nat.add(len, h)}, gs_rest}, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.ptr{t, is_d, h, True{}}), cs, bank, c, m, pc, acc, U32.add(pc, 4), 4294967295, Sp.Streams{gs_h, xs, qs}, most,
    (hgs, (hvs_le, hsp)), htop, hi5, hat, +m1 => +ws1 => lw => hi1 =>
      Ceq.new.body(Or.Only(zo, Made(t, h)), n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, t, is_d, len, x2, m1, pc, acc, (hgs, (hvs, hsp)), hlen, hheld, hacc, hi1, fins(m1)(ws1)(lw), made.ok(zo, t, h)))

def cell.general.step.of(+zo: Ck.Rule, +t: Nt.Cell, +vals: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +x2_new: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(Con{Nt.Wd.adr{h}, gs_rest}, 1n+Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hlen_q: Li.Le(Nat.add(Nv.Wds.length(vals), h), Q.times2(13n, pg)),
  hheld: Re.Held(n, t),
  +hnot_q0: {Own.Cell.not_q0(t) == True{} : Bool},
  res1: Sigma<&2, &2, U32, acc2 =>
    K.P2(Own.FieldsAcc(Cd.Cell.asks(t), acc2, Bool.and(True{}, Nt.Wd.all_data(vals))),
      Ceq.StepTo(Or.Only(zo, Nil{}), Nat.double(Own.FieldsSteps(vals)), n, top, two, Nt.State{Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, U32.shln(U32.from_nat(Own.FieldsSteps(vals)), 2n)), acc2, io, most))>,
  fnew: @+m1: Mm.Buffers -> Kq.Same3(m, m1) -> @+ws1: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> Lo.Lows(ws1, m1, m2) ->
    Mt.Ins(two, Qr.Rule.zo(Or.Only(zo, Nil{})), m2, U32.add(pc, U32.shln(U32.from_nat(Own.FieldsSteps(vals)), 2n)), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 49, 0, U32.from_nat(Nv.Wds.length(vs)), Cd.Cell.asks(t), x2_new, Cd.Low8(Nv.Wds.length(vals)), Re.Number(n, Cd.Ptr.high(t, False{}, True{})))) ->
  StepToO(zo, t, h, Nat.add(Nat.double(Own.FieldsSteps(vals)), 2n), n, top, two,
    Nt.State{Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg, cap, ok},
    Nt.Wds.snoc(vs, Nt.Wd.ptr{t, Nt.Cell.is_data(t, vals), h, True{}}),
    cs, bank, c, m, U32.add(U32.add(pc, U32.shln(U32.from_nat(Own.FieldsSteps(vals)), 2n)), 4), 4294967295, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (+acc2, (+hacc2, st1)) = res1
  +hacc_d : {U32.and(acc2, Cd.Cell.asks(t)) == Bool.pick(U32, Nt.Cell.is_data(t, vals), 16, 0) : U32} =
    (%Own.cell.is_data.of(t, vals, hnot_q0) : {U32.and(acc2, Cd.Cell.asks(t)) == Bool.pick(U32, _, 16, 0) : U32}; hacc2)
  step.trans(zo, t, h, Nat.double(Own.FieldsSteps(vals)), 2n, n, top, two,
    Nt.State{Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs,
    Nt.State{Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg, cap, ok},
    Nt.Wds.snoc(vs, Nt.Wd.ptr{t, Nt.Cell.is_data(t, vals), h, True{}}),
    cs, bank, c, m, U32.add(pc, U32.shln(U32.from_nat(Own.FieldsSteps(vals)), 2n)), acc2,
    U32.add(U32.add(pc, U32.shln(U32.from_nat(Own.FieldsSteps(vals)), 2n)), 4), 4294967295, io, most, st1,
    +c1 => +m1 => s3_1 => hi1 => hat1 =>
      new.step(zo, n, top, two, Nt.Mem.put(vals, ws, h), h, gs_rest, pg, cap, ok, vs, cs, bank, t, Nt.Cell.is_data(t, vals), Nv.Wds.length(vals), x2_new,
        c1, m1, U32.add(pc, U32.shln(U32.from_nat(Own.FieldsSteps(vals)), 2n)), acc2, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hgs, hvs, hsp, hlen_q, hheld, hacc_d, hi1, hat1,
        +m2 => +ws2 => lw2 => fnew(m1)(s3_1)(ws2)(m2)(lw2)))

def cell.general.step(+zo: Ck.Rule, +t: Nt.Cell, +vals: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +x2_new: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.Regs(Con{Nt.Wd.adr{h}, gs_rest}),
  +hvs: Li.Le(1n+Nv.Wds.length(vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  hheld: Re.Held(n, t),
  +hnot_q0: {Own.Cell.not_q0(t) == True{} : Bool},
  +hfl: Own.FieldsFlagged(Cd.Cell.asks(t), vals),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, 4294967295, gs_h, xs, qs),
  fi: Ceq.FieldsIns(Or.Only(zo, Nil{}), two, vals, n, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 0n),
  fnew: @+m1: Mm.Buffers -> Kq.Same3(m, m1) -> @+ws1: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> Lo.Lows(ws1, m1, m2) ->
    Mt.Ins(two, Qr.Rule.zo(Or.Only(zo, Nil{})), m2, U32.add(pc, U32.shln(U32.from_nat(Own.FieldsSteps(vals)), 2n)), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 49, 0, U32.from_nat(Nv.Wds.length(vs)), Cd.Cell.asks(t), x2_new, Cd.Low8(Nv.Wds.length(vals)), Re.Number(n, Cd.Ptr.high(t, False{}, True{}))), +hz: {Ck.Puts.ok(Qr.Rule.zo(Or.Only(zo, Nil{})), h, Nv.Wds.length(vals)) == True{} : Bool}) ->
  StepToO(zo, t, h, Nat.add(Nat.double(Own.FieldsSteps(vals)), 2n), n, top, two,
    Nt.State{Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg, cap, ok},
    Nt.Wds.snoc(vs, Nt.Wd.ptr{t, Nt.Cell.is_data(t, vals), h, True{}}),
    cs, bank, c, m, U32.add(U32.add(pc, U32.shln(U32.from_nat(Own.FieldsSteps(vals)), 2n)), 4), 4294967295, Sp.Streams{gs_h, xs, qs}, most):
  +hge2 = K.lt.le(1n, h, hgt1)
  +hlen_q : Li.Le(Nat.add(Nv.Wds.length(vals), h), Q.times2(13n, pg)) = (%Fr.mul.times2(13n, pg) : Li.Le(Nat.add(Nv.Wds.length(vals), h), _); hlen)
  +htop = Li.le([Nv.Wds.length(vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +hvs_le = Li.le([Nv.Wds.length(vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  cell.general.step.of(zo, t, vals, n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, x2_new, c, m, pc, Sp.Streams{gs_h, xs, qs}, most,
    (hgs, (hvs, hsp)), hlen_q, hheld, hnot_q0,
    Ceq.fields.put.step(Or.Only(zo, Nil{}), vals, n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, 0n, Cd.Cell.asks(t), True{},
      c, m, pc, 4294967295, gs_h, xs, qs, most, hgs, hvs_le, hsp, htop, hge2, hlen_q, hws, Own.cell.asks.cases(t), Own.cell.asks.acc0(t), hfl, hi5, hat, fi, Tz.puts.all(Qr.Rule.zo(Or.Only(zo, Nil{})), h, Nv.Wds.length(vals), hz)),
    fnew)
