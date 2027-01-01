import Base
import ./valid.bend as Va
import ../../../shared/proofs/fit.bend as Fit
import ../../../../Shared/proofs/sized.bend as Sz
import ../../../shared/proofs/word.bend as Wp
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/shared.bend as Sd
import ../../../../Program/impl.bend as Pg
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nat.bend as Na
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../../shared/word.bend as Wo
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/values.bend as V
import ../../Machine/proofs/results.bend as Rs
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/writes.bend as W
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Sure
import ../../Machine/proofs/may.bend as My
import ./may_slots.bend as Ms
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/act.bend as Ac
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ./buffers.bend as Bf
import ./rel.bend as Re
import ./decode.bend as De
import ./ruled_decode.bend as Deq
import ./state.bend as St
import ./frames.bend as Fr
import ./block.bend as Bl
import ./step.bend as Sp
import ./ruled_step.bend as Spq
import ./refs.bend as Rf
import ./nums.bend as Ln
import ./layout.bend as La
import ../../../../Shared/proofs/nums.bend as Nms
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/sure.bend as Sl0
import ./ruled_ops.bend as Qo
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Machine/proofs/turn_memory.bend as Mt
import ../../Machine/proofs/may_memory.bend as Mz
import ../../Machine/proofs/op_memory.bend as Mo
import ./touch.bend as Tz
import ./exp.bend as Own

# Generated from exp.bend by handover/tools/ruled/gen.py: the same lemmas for steps that keep the rule ru (../../Machine/proofs/host/rule.bend)

def WokeCalm5(+ru: Qr.Rule, -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  -io: Sp.Streams, -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    Sigma<&2, &2, U32, left => Sigma<&2, &2, Nat, b => Sigma<&2, &2, List<&2, Sv.Spirv.Round>, ts =>
      K.P2(L.Le(k, 1n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two),
        K.P2({Me.Read(m2, 0, 5) == Me.Read(m, 0, 5) : Maybe<&2, U32>},
          Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, fp, alt, sp, two, acc, b, Sp.Rest(ts, io))))))>>>>>>

def idle_s5.of(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +a: U32, +n: U32, +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two),
  +m5: Mm.Buffers, e: {Sure.Step(ru, c, most) == Sl0.After(0, a, Md.Serve(0, m5, a, n, Sp.Rest(ts, io), most), most) : Md.Cfg},
  k: Ov.Kept(m5, pc, fp, alt, sp, acc), +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5)) ->
  WokeCalm5(ru, c, m, pc, fp, alt, sp, two, acc, io, most):
  +t = Sv.Spirv.turn(ts)
  +g5 = Lo.big.move(m, m5, g, Lo.size(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 0, l))
  +lr = Ov.ready(m5, t, g5)
  +lall = Lo.join(Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t), m, m5, Md.Ready(m5, t), l, lr)
  +m_r = Md.Ready(m5, t)
  +g_r = Lo.big.move(m5, m_r, g5, Lo.size(Ov.Given(t), m5, m_r, 0, lr))
  +one5 = Ov.low(m, m5, pc, fp, alt, sp, acc, 1, 0, l, {==}, one)
  +r4_5 = Equal.trans(Maybe<&2, U32>, Me.Read(m5, 3, 4), Me.Read(m, 3, 4), Some{two},
    Lo.other(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 3, 4, l, {==}), r4)
  +r0_r = Ov.stays(Sv.Spirv.with_control(m5, 0, 0), 2, U32.from_nat(t), m_r, 0, 0,
    Lo.wrote(Sv.Spirv.with_control(m5, 0, 0), 2, U32.from_nat(t), Lo.big.move(m5, Sv.Spirv.with_control(m5, 0, 0), g5, W.size(m5, 0, 0, 0, Sv.Spirv.with_control(m5, 0, 0), 0, Lo.wrote(m5, 0, 0, g5, {==}))), {==}),
    {==}, W.there(m5, 0, 0, 0, Sv.Spirv.with_control(m5, 0, 0), Lo.wrote(m5, 0, 0, g5, {==})))
  +one_r = Ov.after(m5, t, 1, 0, g5, {==}, {==}, one5)
  +r4_r = Equal.trans(Maybe<&2, U32>, Me.Read(m_r, 3, 4), Me.Read(m5, 3, 4), Some{two}, Lo.other(Ov.Given(t), m5, m_r, 3, 4, lr, {==}), r4_5)
  +er5 = Equal.trans(Maybe<&2, U32>, Me.Read(m_r, 0, 5), Me.Read(m5, 0, 5), Me.Read(m, 0, 5),
    Own.read5.given(m5, t, g5), Own.read5.keeps(m, m5, pc, fp, alt, sp, acc, l))
  (1n, (m_r, (List.append(&2, Lo.Low, Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t)), (U32.from_nat(t), (1n+t, (Sv.Spirv.rest(Sv.Spirv.Round, ts),
    ({==}, (lall, ((g_r, (r0_r, (one_r, r4_r))), (er5,
      (Aw.kept.move(Sure.Step(ru, c, most), Sl0.Idle(Md.Shared(most), Md.Next(m5, Sp.Rest(ts, io))), Ov.Again(m5, t, pc, fp, alt, sp, two, acc), 1n+t, Ov.Later(ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io)), e, Ac.idle(Md.Shared(most), Md.Next(m5, Sp.Rest(ts, io)), Ov.Again(m5, t, pc, fp, alt, sp, two, acc), 1n+t, Ov.Later(ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io)), Ov.next(m5, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), pc, fp, alt, sp, two, acc, g5, nz, one5, r4_5, k))), Na.bits.le(t))))))))))))

def idle_s5.in(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +a: U32, +n: U32, +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two),
  h: Qr.Served(ru, c, m, pc, fp, alt, sp, acc, Sp.Rest(ts, io), most, 0, a, n)) ->
  WokeCalm5(ru, c, m, pc, fp, alt, sp, two, acc, io, most):
  (+m5, (e, (k, l))) = h
  idle_s5.of(ru, c, m, pc, fp, alt, sp, two, acc, ts, io, most, a, n, g, nz, one, r4, m5, e, k, l)

def idle_s5.at(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +g: Lo.Big(m), +nz: Ov.Yes(U32.is_ne(fp, 0)), +st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two),
  l: Lv.Live(c, T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, b, Sp.Rest(ts, io)),
  h3: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 3, x)>, h4: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 4, x)>) ->
  WokeCalm5(ru, c, m, pc, fp, alt, sp, two, acc, io, most):
  (+a, +i) = h3
  (+n, j) = h4
  idle_s5.in(ru, c, m, pc, fp, alt, sp, two, acc, ts, io, most, a, n, g, nz, one, r4,
    Qr.over(ru, c, m, left, pc, fp, alt, sp, two, acc, b, Sp.Rest(ts, io), most, 0, a, n, g, l, st, i, j, Qr.asked(m, fp, 0, a, st, i, nz)))

def wake.same5.of(+ru: Qr.Rule, up: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +g: Lo.Big(m), st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two), nz: Ov.Yes(U32.is_ne(fp, 0)),
  l: Lv.Live(c, T.Kept{Bool.pick(U32, up, 1, 0), left, pc, fp, alt, sp, two, acc, m}, b, Sp.Rest(ts, io)),
  h: Bool.pick(Data, up, L.Le(1n+U32.to_nat(left), b), Unit)) ->
  WokeCalm5(ru, c, m, pc, fp, alt, sp, two, acc, io, most):
  match up l h:
    case True{} l0 h0:
      (0n, (m, (Nil{}, (left, (b, (ts, ({==}, ({==}, ((g, (st, (one, r4))), ({==}, (l0, h0)))))))))))
    case False{} l0 _:
      idle_s5.at(ru, c, m, pc, fp, alt, sp, two, acc, left, b, ts, io, most, g, nz, st, one, r4, l0,
        Aw.word(m, 3, g, {==}), Aw.word(m, 4, g, {==}))

def wake.same5(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  calm: Aw.Calm(m, two), nz: Ov.Yes(U32.is_ne(fp, 0)),
  at: Sp.At(c, m, pc, fp, alt, sp, two, acc, io)) ->
  WokeCalm5(ru, c, m, pc, fp, alt, sp, two, acc, io, most):
  (g, (st, (one, r4))) = calm
  (+up, (+left, (+b, (+ts, (l, h))))) = at
  wake.same5.of(ru, up, c, m, pc, fp, alt, sp, two, acc, left, b, ts, io, most, g, st, one, r4, nz, l, h)

def RefMatch(+ru: Qr.Rule, r: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +lo: U32, +hi: U32) -> Data:
  match r:
    case Cd.Ref.local{i}:
      W.Holds(m, 0, St.At(Nat.add(i, fp)), lo, hi)
    case Cd.Ref.const{wl, wh}:
      K.P2({lo == Re.Number(n, wl) : U32}, {hi == Re.Hi.of(n, wl, wh) : U32})
    case Cd.Ref.cell{j, i}:
      Sigma<&2, &2, U32, p =>
        K.P2({Nat.is_lt(i, Nms.n1000()) == True{} : Bool},
          K.P2(F.At(m, 0, St.At(Nat.add(j, fp)), p),
            K.P2(O.Two(m, 1, U32.add(O.Right(p, 2n), O.Left(U32.from_nat(i), 1n)), lo, hi), Mz.Yes(Mo.Pair.ok(Qr.Rule.zo(ru), U32.add(O.Right(p, 2n), O.Left(U32.from_nat(i), 1n)))))))>
    case Cd.Ref.reg{ridx}:
      Sigma<&2, &2, Nat, k =>
        K.P2({ridx == U32.add(8, U32.from_nat(k)) : U32},
          K.P2({Va.Reg.is_valid(k) == True{} : Bool}, W.Holds(m, 0, St.At(Nat.add(k, 8n)), lo, hi)))>
    case Cd.Ref.any{}:
      Unit

def ref.match.keep_below(+ru: Qr.Rule, r: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat, +t: Nat, +lo: U32, +hi: U32,
  +s1: Own.Same1(m, m2), sr: Own.SameRegs(m, m2), kb: Own.KeepBelow(t, m, m2, fp),
  rb: Own.RefBound(r, t), rm: RefMatch(ru, r, n, m, fp, lo, hi)) -> RefMatch(ru, r, n, m2, fp, lo, hi):
  match r rb rm:
    case Cd.Ref.local{+i} +hi0 hh:
      Own.holds.same_slot(m, m2, 0, Nat.add(i, fp), lo, hi, Own.keep.below.at(t, i, m, m2, fp, hi0, kb), hh)
    case Cd.Ref.const{_, _} _ h0:
      h0
    case Cd.Ref.cell{+j, +i} +hj0 Tuple{+p, Tuple{+hlt, Tuple{hp, Tuple{Tuple{hl, hh}, pz}}}}:
      +ss = Own.keep.below.at(t, j, m, m2, fp, hj0, kb)
      +a = K.p2.fst({Me.Read(m2, 0, St.At(Nat.add(j, fp))) == Me.Read(m, 0, St.At(Nat.add(j, fp))) : Maybe<&2, U32>},
        {Me.Read(m2, 0, U32.add(St.At(Nat.add(j, fp)), 1)) == Me.Read(m, 0, U32.add(St.At(Nat.add(j, fp)), 1)) : Maybe<&2, U32>}, ss)
      +addr = U32.add(O.Right(p, 2n), O.Left(U32.from_nat(i), 1n))
      (p, (hlt, (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, St.At(Nat.add(j, fp))), Me.Read(m, 0, St.At(Nat.add(j, fp))), Some{p}, a, hp),
        ((Equal.trans(Maybe<&2, U32>, Me.Read(m2, 1, addr), Me.Read(m, 1, addr), Some{lo}, Own.same1.read(m, m2, addr, s1), hl),
         Equal.trans(Maybe<&2, U32>, Me.Read(m2, 1, U32.add(addr, 1)), Me.Read(m, 1, U32.add(addr, 1)), Some{hi}, Own.same1.read(m, m2, U32.add(addr, 1), s1), hh)), pz))))
    case Cd.Ref.reg{_} _ Tuple{+k, Tuple{ek, Tuple{+hk, hh}}}:
      (k, (ek, (hk, Own.holds.same_slot(m, m2, 0, Nat.add(k, 8n), lo, hi, Own.keep.below.at(24n, k, m, m2, 8n, Va.small(k, hk), sr), hh))))
    case Cd.Ref.any{} _ _:
      Unit{}

def ref.match.no_local(+ru: Qr.Rule, r: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat, +lo: U32, +hi: U32,
  sr: Own.SameRegs(m, m2), nl: Own.RefNoLocal(r), rm: RefMatch(ru, r, n, m, fp, lo, hi)) -> RefMatch(ru, r, n, m2, fp, lo, hi):
  match r nl rm:
    case Cd.Ref.const{_, _} _ h0:
      h0
    case Cd.Ref.reg{_} _ Tuple{+k, Tuple{ek, Tuple{+hk, hh}}}:
      (k, (ek, (hk, Own.holds.same_slot(m, m2, 0, Nat.add(k, 8n), lo, hi, Own.keep.below.at(24n, k, m, m2, 8n, Va.small(k, hk), sr), hh))))
    case Cd.Ref.any{} _ _:
      Unit{}
    case Cd.Ref.local{+i} e _:
      Empty.absurd(RefMatch(ru, Cd.Ref.local{i}, n, m2, fp, lo, hi), e)
    case Cd.Ref.cell{+j, +i} e _:
      Empty.absurd(RefMatch(ru, Cd.Ref.cell{j, i}, n, m2, fp, lo, hi), e)

def ref.match.low(+ru: Qr.Rule, r: Cd.Ref, +n: Re.Nums, +ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers,
  +sp: Nat, +top: Nat, +bank: Bool, +lo: U32, +hi: U32,
  +l: Lo.Lows(ws, m, m2), +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, Nms.n16()),
  rb: Own.RefBound(r, top), rm: RefMatch(ru, r, n, m, Fr.Fp(sp, top, bank), lo, hi)) ->
  RefMatch(ru, r, n, m2, Fr.Fp(sp, top, bank), lo, hi):
  ref.match.keep_below(ru, r, n, m, m2, Fr.Fp(sp, top, bank), top, lo, hi,
    Own.same1.low(ws, m, m2, l), Own.same_regs.low(ws, m, m2, l), Own.keep.low(ws, m, m2, sp, top, bank, l, hr, hsp), rb, rm)

def code.head2(+ru: Qr.Rule, +two: U32, ws: List<&2, U32>, +m: Mm.Buffers, +pc: U32, +e: U32, +fp: U32,
  hc: De.Code(ws, m, pc), hlen: {List.length(&2, U32, ws) == 4n : Nat}) ->
  Sigma<&2, &2, U32, w0 => Sigma<&2, &2, U32, w1 => O.Arg(O.Mode.const{}, two, 0, e, pc, fp, m, w0, w1)>>:
  match ws hc hlen:
    case Con{+w0, Con{+w1, Con{+w2, Con{+w3, Nil{}}}}} hc0 _:
      (w0, (w1, Bl.any.arg(two, w0, w1, w2, w3, m, e, pc, fp, hc0)))
    case Nil{} _ hl:
      K.ff(Sigma<&2, &2, U32, w0 => Sigma<&2, &2, U32, w1 => O.Arg(O.Mode.const{}, two, 0, e, pc, fp, m, w0, w1)>>, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), 0n, 4n, hl))
    case Con{_, Nil{}} _ hl:
      K.ff(Sigma<&2, &2, U32, w0 => Sigma<&2, &2, U32, w1 => O.Arg(O.Mode.const{}, two, 0, e, pc, fp, m, w0, w1)>>, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), 1n, 4n, hl))
    case Con{_, Con{_, Nil{}}} _ hl:
      K.ff(Sigma<&2, &2, U32, w0 => Sigma<&2, &2, U32, w1 => O.Arg(O.Mode.const{}, two, 0, e, pc, fp, m, w0, w1)>>, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), 2n, 4n, hl))
    case Con{_, Con{_, Con{_, Nil{}}}} _ hl:
      K.ff(Sigma<&2, &2, U32, w0 => Sigma<&2, &2, U32, w1 => O.Arg(O.Mode.const{}, two, 0, e, pc, fp, m, w0, w1)>>, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), 3n, 4n, hl))
    case Con{_, Con{_, Con{_, Con{_, Con{_, rest}}}}} _ hl:
      K.ff(Sigma<&2, &2, U32, w0 => Sigma<&2, &2, U32, w1 => O.Arg(O.Mode.const{}, two, 0, e, pc, fp, m, w0, w1)>>, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), 5n+List.length(&2, U32, rest), 4n, hl))

def ref.to.arg.any(+ru: Qr.Rule, +two: U32, +e: U32, +pc: U32, +fp: Nat, +m: Mm.Buffers, +lo: U32, +hi: U32, +at: U32,
  h: Sigma<&2, &2, U32, w0 => Sigma<&2, &2, U32, w1 => O.Arg(O.Mode.const{}, two, 0, e, pc, U32.from_nat(fp), m, w0, w1)>>) ->
  Sigma<&2, &2, O.Mode, mo => Sigma<&2, &2, U32, v1 => Sigma<&2, &2, U32, v2 =>
    K.P2(Own.IsVal(Cd.Ref.any{}, lo, hi, v1, v2),
      K.P2({De.Mode.m(Cd.Ref.mode(Cd.Ref.any{}, at)) == O.Mode.number(mo) : U32},
        Qo.Arg(two, mo, Qr.Rule.zo(ru), De.Mode.a(Cd.Ref.mode(Cd.Ref.any{}, at)), e, pc, U32.from_nat(fp), m, v1, v2)))>>>:
  (+w0, h1) = h
  (+w1, ha) = h1
  (O.Mode.const{}, (w0, (w1, (Unit{}, ({==}, (ha, Unit{}))))))

def ref.to.arg(+ru: Qr.Rule, +two: U32, r: Cd.Ref, +at: U32, +e: U32, +pc: U32, +fp: Nat, +kc: U32, +n: Re.Nums, +m: Mm.Buffers,
  +lo: U32, +hi: U32, +rest_k: List<&2, U32>, +ins_ws: List<&2, U32>,
  +eqkc: {U32.add(pc, at) == kc : U32},
  +he_cell: Own.CellE(r, e),
  hc: De.Code(ins_ws, m, pc), hlen: {List.length(&2, U32, ins_ws) == 4n : Nat},
  hk: De.Code(De.Link.words(Re.Pool(n, r, Nil{}), n, rest_k), m, kc),
  rm: RefMatch(ru, r, n, m, fp, lo, hi), ok: Own.RefMay(two, r, fp)) ->
  Sigma<&2, &2, O.Mode, mo => Sigma<&2, &2, U32, v1 => Sigma<&2, &2, U32, v2 =>
    K.P2(Own.IsVal(r, lo, hi, v1, v2),
      K.P2({De.Mode.m(Cd.Ref.mode(r, at)) == O.Mode.number(mo) : U32},
        Qo.Arg(two, mo, Qr.Rule.zo(ru), De.Mode.a(Cd.Ref.mode(r, at)), e, pc, U32.from_nat(fp), m, v1, v2)))>>>:
  match r he_cell hk rm ok:
    case Cd.Ref.local{+i} _ _ hh ok0:
      (O.Mode.local{}, (lo, (hi, (({==}, {==}), ({==}, (((%St.at.place(i, fp) : My.Yes(My.Loads.in(two, _)); ok0), (%St.at.place(i, fp) : O.Two(m, 0, _, lo, hi); hh)), Unit{}))))))
    case Cd.Ref.const{+wl, +wh} _ hk0 Tuple{+el, +eh} _:
      (O.Mode.const{}, (lo, (hi, (({==}, {==}), ({==},
        ((%Equal.sym(U32, lo, Re.Number(n, wl), el) : O.Arg(O.Mode.const{}, two, at, e, pc, U32.from_nat(fp), m, _, hi);
         %Equal.sym(U32, hi, Re.Hi.of(n, wl, wh), eh) : O.Arg(O.Mode.const{}, two, at, e, pc, U32.from_nat(fp), m, Re.Number(n, wl), _);
         Bl.const.arg(two, wl, Re.Hi.word(n, wl, wh), rest_k, n, m, at, e, pc, U32.from_nat(fp), kc, eqkc, hk0)), Unit{}))))))
    case Cd.Ref.cell{+j, +i} +he0 _ Tuple{+p, Tuple{_, Tuple{hp, Tuple{htwo, pz}}}} ok0:
      +hp2 : F.At(m, 0, O.Left(U32.add(U32.from_nat(fp), U32.from_nat(j)), 1n), p) =
        (%St.at.place(fp, j) : F.At(m, 0, _, p); %K.add.comm(j, fp) : F.At(m, 0, St.At(_), p); hp)
      (O.Mode.cell{p}, (lo, (hi, (({==}, {==}), ({==},
        (((%St.at.place(fp, j) : My.Yes(My.Reads.in(two, _)); %K.add.comm(j, fp) : My.Yes(My.Reads.in(two, St.At(_))); ok0),
         (hp2, (%Equal.sym(U32, e, U32.from_nat(i), he0) : O.Two(m, 1, U32.add(O.Right(p, 2n), O.Left(_, 1n)), lo, hi); htwo))), (%Equal.sym(U32, e, U32.from_nat(i), he0) : Mz.Yes(Mo.Pair.ok(Qr.Rule.zo(ru), U32.add(O.Right(p, 2n), O.Left(_, 1n)))); pz)))))))
    case Cd.Ref.reg{+ridx} _ _ Tuple{+k, Tuple{+er, Tuple{+hk8, hh}}} _:
      +ea = {(%Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.add(U32.add(8, _), 0) == U32.from_nat(Nat.add(k, 8n)) : U32};
        %Equal.sym(U32, U32.from_nat(Nat.add(k, 8n)), Gr.U(Nat.add(k, 8n)), N.u32.from(Nat.add(k, 8n))) : {U32.add(U32.add(8, Gr.U(k)), 0) == _ : U32};
        Gr.eq([k], [], Gr.G.a{Gr.G.a{Gr.G.k{8}, Gr.G.n{Li.E.v{0n}}}, Gr.G.k{0}}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.k{8n}}}, {==})) :
        {U32.add(U32.add(8, U32.from_nat(k)), 0) == U32.from_nat(Nat.add(k, 8n)) : U32}}
      (O.Mode.reg{}, (lo, (hi, (({==}, {==}), ({==},
        (((%Equal.sym(U32, ridx, U32.add(8, U32.from_nat(k)), er) : My.Yes(My.Loads.in(two, O.Left(U32.add(_, 0), 1n)));
          %Equal.sym(U32, U32.add(U32.add(8, U32.from_nat(k)), 0), U32.from_nat(Nat.add(k, 8n)), ea) : My.Yes(My.Loads.in(two, O.Left(_, 1n))); Ms.reg.loads(two, k, hk8)),
         (%Equal.sym(U32, ridx, U32.add(8, U32.from_nat(k)), er) : O.Two(m, 0, O.Left(U32.add(_, 0), 1n), lo, hi);
         %Equal.sym(U32, U32.add(U32.add(8, U32.from_nat(k)), 0), U32.from_nat(Nat.add(k, 8n)), ea) : O.Two(m, 0, O.Left(_, 1n), lo, hi); hh)), Unit{}))))))
    case Cd.Ref.any{} _ _ _ _:
      ref.to.arg.any(ru, two, e, pc, fp, m, lo, hi, at, code.head2(ru, two, ins_ws, m, pc, e, U32.from_nat(fp), hc, hlen))

def decode.ins.of(+ru: Qr.Rule, +two: U32, +op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +he: {N.fits(Nms.n20(), U32.to_nat(U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))))) == True{} : Bool},
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))), Ma.Op.number(Re.Op.here(n, op, d)), 0, d, Nil{}), n, Nil{}), m, pc),
  rx: Sigma<&2, &2, O.Mode, mo => Sigma<&2, &2, U32, x1 => Sigma<&2, &2, U32, x2 =>
    K.P2(Own.IsVal(x, xl, xh, x1, x2), K.P2({De.Mode.m(Cd.Ref.mode(x, U32.sub(kc, pc))) == O.Mode.number(mo) : U32},
      Qo.Arg(two, mo, Qr.Rule.zo(ru), De.Mode.a(Cd.Ref.mode(x, U32.sub(kc, pc))), U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))), pc, U32.from_nat(fp), m, x1, x2)))>>>,
  ry: Sigma<&2, &2, O.Mode, mo => Sigma<&2, &2, U32, y1 => Sigma<&2, &2, U32, y2 =>
    K.P2(Own.IsVal(y, yl, yh, y1, y2), K.P2({De.Mode.m(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))) == O.Mode.number(mo) : U32},
      Qo.Arg(two, mo, Qr.Rule.zo(ru), De.Mode.a(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))), U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))), pc, U32.from_nat(fp), m, y1, y2)))>>>) ->
  Sigma<&2, &2, U32, x1 => Sigma<&2, &2, U32, x2 => Sigma<&2, &2, U32, y1 => Sigma<&2, &2, U32, y2 =>
    K.P2(Own.IsVal(x, xl, xh, x1, x2), K.P2(Own.IsVal(y, yl, yh, y1, y2),
      Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, op, d)), U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))), Re.Number(n, d), x1, x2, y1, y2)))>>>>:
  (+px, rx1) = rx
  (+x1, rx2) = rx1
  (+x2, rx3) = rx2
  (vx, rx4) = rx3
  (hm, hx) = rx4
  (+py, ry1) = ry
  (+y1, ry2) = ry1
  (+y2, ry3) = ry2
  (vy, ry4) = ry3
  (hl, hy) = ry4
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(mx)))
  (x1, (x2, (y1, (y2, (vx, (vy,
    Deq.instr(ru, two, m, pc, U32.from_nat(fp), Re.Op.here(n, op, d), mx, my, 0, d, Nil{}, n, px, py, x1, x2, y1, y2, hm, hl, he, hc, hx, hy)))))))

def decode.ins(+ru: Qr.Rule, +two: U32, +op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +hcomp: Own.Compat(x, y),
  rmx: RefMatch(ru, x, n, m, fp, xl, xh), rmy: RefMatch(ru, y, n, m, fp, yl, yh), okx: Own.RefMay(two, x, fp), oky: Own.RefMay(two, y, fp),
  hb: Bl.Block(Con{Cd.Instr{op, x, y, 0, d}, rest}, n, m, pc, kc)) ->
  Sigma<&2, &2, U32, x1 => Sigma<&2, &2, U32, x2 => Sigma<&2, &2, U32, y1 => Sigma<&2, &2, U32, y2 =>
    K.P2(Own.IsVal(x, xl, xh, x1, x2), K.P2(Own.IsVal(y, yl, yh, y1, y2),
      Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, op, d)), U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))), Re.Number(n, d), x1, x2, y1, y2)))>>>>:
  (+hc, hb1) = hb
  (hk, _) = hb1
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +a2 = U32.add(at, Cd.Mode.size(mx))
  +my = Cd.Ref.mode(y, a2)
  +ee = U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my)))
  +ins_ws = De.Link.words(Cd.Modes.instr(mx, my, Ma.Op.number(Re.Op.here(n, op, d)), 0, d, Nil{}), n, Nil{})
  +hlen : {List.length(&2, U32, ins_ws) == 4n : Nat} =
    Equal.trans(Nat, List.length(&2, U32, ins_ws), List.length(&2, Cd.Word32, Cd.Modes.instr(mx, my, Ma.Op.number(Re.Op.here(n, op, d)), 0, d, Nil{})), 4n,
      La.link.len.nil(Cd.Modes.instr(mx, my, Ma.Op.number(Re.Op.here(n, op, d)), 0, d, Nil{}), n),
      La.modes.instr.len(mx, my, Ma.Op.number(Re.Op.here(n, op, d)), 0, d))
  +sp_k = Own.link.mode.split(x, y, at, n, m, kc, hk)
  +hkx = K.p2.fst(De.Code(De.Link.words(Re.Pool(n, x, Nil{}), n, De.Link.words(Re.Pool(n, y, Nil{}), n, Nil{})), m, kc),
    De.Code(De.Link.words(Re.Pool(n, y, Nil{}), n, Nil{}), m, U32.add(kc, Cd.Mode.size(mx))), sp_k)
  +hky = K.p2.snd(De.Code(De.Link.words(Re.Pool(n, x, Nil{}), n, De.Link.words(Re.Pool(n, y, Nil{}), n, Nil{})), m, kc),
    De.Code(De.Link.words(Re.Pool(n, y, Nil{}), n, Nil{}), m, U32.add(kc, Cd.Mode.size(mx))), sp_k)
  decode.ins.of(ru, two, op, x, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, Own.compat.e(x, y, at, a2, hcomp), hc,
    ref.to.arg(ru, two, x, at, ee, pc, fp, kc, n, m, xl, xh, De.Link.words(Re.Pool(n, y, Nil{}), n, Nil{}), ins_ws,
      Bl.u32.sub.cancel(pc, kc), Own.compat.ex(x, y, at, a2, hcomp), hc, hlen, hkx, rmx, okx),
    ref.to.arg(ru, two, y, a2, ee, pc, fp, U32.add(kc, Cd.Mode.size(mx)), n, m, yl, yh, Nil{}, ins_ws,
      Bl.u32.sub.cancel.off(pc, kc, Cd.Mode.size(mx)), Own.compat.ey(x, y, at, a2, hcomp), hc, hlen, hky, rmy, oky))

def wd.ref.match.of(+ru: Qr.Rule, +n: Re.Nums, +w: Nt.Wd, +m: Mm.Buffers, +fp: Nat,
  hc: Sigma<&2, &2, Cd.Word32, wl => Sigma<&2, &2, Cd.Word32, wh => {Cd.Wd.ref(w) == Cd.Ref.const{wl, wh} : Cd.Ref}>>) ->
  RefMatch(ru, Cd.Wd.ref(w), n, m, fp, Re.Lo(n, Cd.Wd.ref(w)), Re.Hi(n, Cd.Wd.ref(w))):
  (+wl, h1) = hc
  (+wh, er) = h1
  %Equal.sym(Cd.Ref, Cd.Wd.ref(w), Cd.Ref.const{wl, wh}, er) : RefMatch(ru, _, n, m, fp, Re.Lo(n, _), Re.Hi(n, _))
  ({==}, {==})

def wd.ref.match(+ru: Qr.Rule, +n: Re.Nums, +w: Nt.Wd, +m: Mm.Buffers, +fp: Nat) ->
  RefMatch(ru, Cd.Wd.ref(w), n, m, fp, Re.Lo(n, Cd.Wd.ref(w)), Re.Hi(n, Cd.Wd.ref(w))):
  wd.ref.match.of(ru, n, w, m, fp, Bl.wd.ref.is_const(w))

def load.place.pack(+ru: Qr.Rule, +j: Nat, +i: Nat, +w: Nt.Wd, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +len_vs: Nat,
  +xl: U32, +hlt: {Nat.is_lt(i, Nms.n1000()) == True{} : Bool},
  hplo: F.At(m, 0, St.At(Nat.add(j, fp)), xl),
  hj: Li.Le(1n+j, len_vs),
  dec: Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh =>
    K.P2(Re.Is(n, w, wl, wh), K.P2(O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh), Mz.Yes(Mo.Pair.ok(Qr.Rule.zo(ru), U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n))))))>>) ->
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi =>
    K.P2(Re.Is(n, w, lo, hi),
      K.P2(RefMatch(ru, Cd.Ref.cell{j, i}, n, m, fp, lo, hi),
        Own.RefBound(Cd.Ref.cell{j, i}, len_vs)))>>:
  (+wl, d1) = dec
  (+wh, d2) = d1
  (rw, htwo) = d2
  (wl, (wh, (rw, ((xl, (hlt, (hplo, htwo))), hj))))

def load.place.has(+ru: Qr.Rule, +j: Nat, +i: Nat, +xw: Nt.Wd, +w: Nt.Wd, +n: Re.Nums,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +m: Mm.Buffers, +fp: Nat, +len_vs: Nat,
  +hlt: {Nat.is_lt(i, Nms.n1000()) == True{} : Bool},
  +hl: {Ck.Mem.load(Qr.Rule.zo(ru), ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>},
  hj: Li.Le(1n+j, len_vs),
  +his: St.Is(n, Nt.State{ws, gs, pg, cap, oks}, m),
  has: St.Has(n, xw, m, 0, Nat.add(j, fp))) ->
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi =>
    K.P2(Re.Is(n, w, lo, hi),
      K.P2(RefMatch(ru, Cd.Ref.cell{j, i}, n, m, fp, lo, hi),
        Own.RefBound(Cd.Ref.cell{j, i}, len_vs)))>>:
  (+xl, h1) = has
  (+xh, h2) = h1
  (+rx, h3) = h2
  (hplo, _) = h3
  load.place.pack(ru, j, i, w, n, m, fp, len_vs, xl, hlt, hplo, hj,
    Tz.load.decode(Qr.Rule.zo(ru), n, ws, gs, pg, cap, oks, m, xw, i, w, xl, xh, rx, hl, his))

def load.place.match(+ru: Qr.Rule, +j: Nat, +i: Nat, +w: Nt.Wd, +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  +hlt: {Nat.is_lt(i, Nms.n1000()) == True{} : Bool},
  +he: {Ck.Exp.load.run(Qr.Rule.zo(ru), ws, pg, Nt.Wds.get(vs, j), i) == Some{w} : Maybe<&2, Nt.Wd>},
  hinv: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  got: Maybe<&2, Nt.Wd>, +eg: {Nt.Wds.get(vs, j) == got : Maybe<&2, Nt.Wd>}) ->
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi =>
    K.P2(Re.Is(n, w, lo, hi),
      K.P2(RefMatch(ru, Cd.Ref.cell{j, i}, n, m, Fr.Fp(Fr.Depth(cs), top, bank), lo, hi),
        Own.RefBound(Cd.Ref.cell{j, i}, Nv.Wds.length(vs))))>>:
  (_, hi1) = hinv
  (_, hi2) = hi1
  (+his, hi3) = hi2
  (hloc, _) = hi3
  match got eg:
    case None{} eg0:
      K.none.some(Nt.Wd, Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => K.P2(Re.Is(n, w, lo, hi), K.P2(RefMatch(ru, Cd.Ref.cell{j, i}, n, m, Fr.Fp(Fr.Depth(cs), top, bank), lo, hi), Own.RefBound(Cd.Ref.cell{j, i}, Nv.Wds.length(vs))))>>,
        w, (%eg0 : {Ck.Exp.load.run(Qr.Rule.zo(ru), ws, pg, _, i) == Some{w} : Maybe<&2, Nt.Wd>}; he))
    case Some{+xw} eg0:
      +fp = Fr.Fp(Fr.Depth(cs), top, bank)
      +elg = Equal.trans(Maybe<&2, Nt.Wd>, List.get(&2, Nt.Wd, vs, j), Nt.Wds.get(vs, j), Some{xw}, Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(vs, j), List.get(&2, Nt.Wd, vs, j), Rf.wds.get.eq(vs, j)), eg0)
      +hl : {Ck.Mem.load(Qr.Rule.zo(ru), ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>} = (%eg0 : {Ck.Exp.load.run(Qr.Rule.zo(ru), ws, pg, _, i) == Some{w} : Maybe<&2, Nt.Wd>}; he)
      load.place.has(ru, j, i, xw, w, n, ws, gs, pg, cap, oks, m, fp, Nv.Wds.length(vs), hlt, hl,
        Own.get.lt.len(vs, j, xw, elg), his, St.word.get(vs, j, n, m, 0, fp, xw, hloc, elg))

def place.loc.of(+ru: Qr.Rule, +i: Nat, +ok: Bool, +rf: Cd.Ref, +w: Nt.Wd, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +len_vs: Nat,
  +erf: {rf == Cd.Ref.local{i} : Cd.Ref}, hi: Li.Le(1n+i, len_vs),
  has: St.Has(n, w, m, 0, Nat.add(i, fp))) ->
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi =>
    K.P2(Re.Is(n, w, lo, hi),
      K.P2(RefMatch(ru, rf, n, m, fp, lo, hi),
        K.P2(Own.RefBound(rf, len_vs),
          K.P2(Own.NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})))))>>:
  (+lo, h1) = has
  (+hi0, h2) = h1
  (rw, hh) = h2
  (lo, (hi0, (rw,
    (%Equal.sym(Cd.Ref, rf, Cd.Ref.local{i}, erf) : K.P2(RefMatch(ru, _, n, m, fp, lo, hi0), K.P2(Own.RefBound(_, len_vs), K.P2(Own.NotAny(_), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(_) == True{} : Bool}))));
     (hh, (hi, (Unit{}, Own.pick.leaves.true(ok, Cd.Ref.local{i}, {==}))))))))

def place.reg.of(+ru: Qr.Rule, +i: Nat, +ok: Bool, +rf: Cd.Ref, +w: Nt.Wd, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +len_vs: Nat,
  +erf: {rf == Cd.Ref.reg{U32.add(8, U32.from_nat(i))} : Cd.Ref}, hi8: {Va.Reg.is_valid(i) == True{} : Bool},
  has: St.Has(n, w, m, 0, Nat.add(i, 8n))) ->
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi =>
    K.P2(Re.Is(n, w, lo, hi),
      K.P2(RefMatch(ru, rf, n, m, fp, lo, hi),
        K.P2(Own.RefBound(rf, len_vs),
          K.P2(Own.NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})))))>>:
  (+lo, h1) = has
  (+hi0, h2) = h1
  (rw, hh) = h2
  (lo, (hi0, (rw,
    (%Equal.sym(Cd.Ref, rf, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, erf) : K.P2(RefMatch(ru, _, n, m, fp, lo, hi0), K.P2(Own.RefBound(_, len_vs), K.P2(Own.NotAny(_), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(_) == True{} : Bool}))));
     ((i, ({==}, (hi8, hh))), (Unit{}, (Unit{}, Own.pick.leaves.true(ok, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, {==}))))))))

def place.load.pack(+ru: Qr.Rule, +ok: Bool, +rf: Cd.Ref, +j: Nat, +i: Nat, +w: Nt.Wd, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +len_vs: Nat,
  +eok: {ok == True{} : Bool}, +erf: {rf == Cd.Ref.cell{j, i} : Cd.Ref},
  res: Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi =>
    K.P2(Re.Is(n, w, lo, hi),
      K.P2(RefMatch(ru, Cd.Ref.cell{j, i}, n, m, fp, lo, hi), Own.RefBound(Cd.Ref.cell{j, i}, len_vs)))>>) ->
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi =>
    K.P2(Re.Is(n, w, lo, hi),
      K.P2(RefMatch(ru, rf, n, m, fp, lo, hi),
        K.P2(Own.RefBound(rf, len_vs),
          K.P2(Own.NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})))))>>:
  (+lo, r1) = res
  (+hi0, r2) = r1
  (rw, r3) = r2
  (rm, rb) = r3
  (lo, (hi0, (rw,
    (%Equal.sym(Cd.Ref, rf, Cd.Ref.cell{j, i}, erf) : K.P2(RefMatch(ru, _, n, m, fp, lo, hi0), K.P2(Own.RefBound(_, len_vs), K.P2(Own.NotAny(_), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(_) == True{} : Bool}))));
     (rm, (rb, (Unit{}, (%Equal.sym(Bool, ok, True{}, eok) : Bool.pick(Data, _, Unit, {Cd.Ref.leaves(Cd.Ref.cell{j, i}) == True{} : Bool}); Unit{}))))))))

def place.load.of(+ru: Qr.Rule, +ok: Bool, +x: Nt.Exp, +i: Nat, +rf: Cd.Ref, +w: Nt.Wd,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  ev: {Ck.Exp.load.run(Qr.Rule.zo(ru), ws, pg, Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg), i) == Some{w} : Maybe<&2, Nt.Wd>},
  hinv: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  lp: Sigma<&2, &2, Nat, j => K.P2({ok == True{} : Bool}, K.P2({Nat.is_lt(i, Nms.n1000()) == True{} : Bool}, K.P2({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})))>) ->
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi =>
    K.P2(Re.Is(n, w, lo, hi),
      K.P2(RefMatch(ru, rf, n, m, Fr.Fp(Fr.Depth(cs), top, bank), lo, hi),
        K.P2(Own.RefBound(rf, Nv.Wds.length(vs)),
          K.P2(Own.NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})))))>>:
  (+j, +lp1) = lp
  +eok = K.p2.fst({ok == True{} : Bool}, K.P2({Nat.is_lt(i, Nms.n1000()) == True{} : Bool}, K.P2({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})), lp1)
  +lp2 = K.p2.snd({ok == True{} : Bool}, K.P2({Nat.is_lt(i, Nms.n1000()) == True{} : Bool}, K.P2({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})), lp1)
  +hlt = K.p2.fst({Nat.is_lt(i, Nms.n1000()) == True{} : Bool}, K.P2({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref}), lp2)
  +lp3 = K.p2.snd({Nat.is_lt(i, Nms.n1000()) == True{} : Bool}, K.P2({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref}), lp2)
  +ex = K.p2.fst({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref}, lp3)
  +erf = K.p2.snd({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref}, lp3)
  +ev2 : {Ck.Exp.load.run(Qr.Rule.zo(ru), ws, pg, Nt.Wds.get(vs, j), i) == Some{w} : Maybe<&2, Nt.Wd>} =
    (%ex : {Ck.Exp.load.run(Qr.Rule.zo(ru), ws, pg, Ck.Exp.run(Qr.Rule.zo(ru), _, vs, ws, gs, pg), i) == Some{w} : Maybe<&2, Nt.Wd>}; ev)
  place.load.pack(ru, ok, rf, j, i, w, n, m, Fr.Fp(Fr.Depth(cs), top, bank), Nv.Wds.length(vs), eok, erf,
    load.place.match(ru, j, i, w, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, m, hlt, ev2, hinv, Nt.Wds.get(vs, j), {==}))

def exp.place.match(+ru: Qr.Rule, e: Nt.Exp, +ok: Bool, +rf: Cd.Ref, +w: Nt.Wd,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  +hgs: St.Regs(gs),
  +hok: Own.ExpOk(e, n),
  ep: {Cd.Exp.place(e, ok) == Some{rf} : Maybe<&2, Cd.Ref>},
  ev: {Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>},
  hinv: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m)) ->
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi =>
    K.P2(Re.Is(n, w, lo, hi),
      K.P2(RefMatch(ru, rf, n, m, Fr.Fp(Fr.Depth(cs), top, bank), lo, hi),
        K.P2(Own.RefBound(rf, Nv.Wds.length(vs)),
          K.P2(Own.NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})))))>>:
  match e hok ep ev hinv:
    case Nt.Exp.loc{+i} _ ep0 ev0 Tuple{_, Tuple{_, Tuple{_, Tuple{hloc, _}}}}:
      +fp = Fr.Fp(Fr.Depth(cs), top, bank)
      +erf = Equal.sym(Cd.Ref, Cd.Ref.local{i}, rf, K.some.inj(Cd.Ref, Cd.Ref.local{i}, rf, ep0))
      +elg = Equal.trans(Maybe<&2, Nt.Wd>, List.get(&2, Nt.Wd, vs, i), Nt.Wds.get(vs, i), Some{w}, Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(vs, i), List.get(&2, Nt.Wd, vs, i), Rf.wds.get.eq(vs, i)), ev0)
      place.loc.of(ru, i, ok, rf, w, n, m, fp, Nv.Wds.length(vs), erf, Own.get.lt.len(vs, i, w, elg),
        St.word.get(vs, i, n, m, 0, fp, w, hloc, elg))
    case Nt.Exp.imm{+w0} hok0 ep0 ev0 _:
      +fp = Fr.Fp(Fr.Depth(cs), top, bank)
      +ew = K.some.inj(Nt.Wd, w0, w, ev0)
      +erf = Equal.sym(Cd.Ref, Cd.Wd.ref(w0), rf, K.some.inj(Cd.Ref, Cd.Wd.ref(w0), rf, ep0))
      (Re.Lo(n, Cd.Wd.ref(w0)), (Re.Hi(n, Cd.Wd.ref(w0)),
        ((%ew : Re.Is(n, _, Re.Lo(n, Cd.Wd.ref(w0)), Re.Hi(n, Cd.Wd.ref(w0))); Own.ok.is.whole(n, w0, hok0)),
         (%Equal.sym(Cd.Ref, rf, Cd.Wd.ref(w0), erf) : K.P2(RefMatch(ru, _, n, m, fp, Re.Lo(n, Cd.Wd.ref(w0)), Re.Hi(n, Cd.Wd.ref(w0))), K.P2(Own.RefBound(_, Nv.Wds.length(vs)), K.P2(Own.NotAny(_), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(_) == True{} : Bool}))));
          (wd.ref.match(ru, n, w0, m, fp), (Own.wd.ref.bound(w0, Nv.Wds.length(vs)), (Own.wd.ref.not_any(w0), Own.pick.leaves.true(ok, Cd.Wd.ref(w0), Own.wd.ref.leaves(w0)))))))))
    case Nt.Exp.reg{+i} hi8 ep0 ev0 Tuple{_, Tuple{_, Tuple{Tuple{hreg, _}, _}}}:
      +fp = Fr.Fp(Fr.Depth(cs), top, bank)
      +erf = Equal.sym(Cd.Ref, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, rf, K.some.inj(Cd.Ref, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, rf, ep0))
      +elg = Equal.trans(Maybe<&2, Nt.Wd>, List.get(&2, Nt.Wd, gs, i), Nt.Wds.get(gs, i), Some{w}, Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(gs, i), List.get(&2, Nt.Wd, gs, i), Rf.wds.get.eq(gs, i)), ev0)
      place.reg.of(ru, i, ok, rf, w, n, m, fp, Nv.Wds.length(vs), erf, hi8,
        St.word.get(gs, i, n, m, 0, 8n, w, hreg, elg))
    case Nt.Exp.load{+x, +i} _ ep0 ev0 hinv0:
      place.load.of(ru, ok, x, i, rf, w, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, m, ev0, hinv0,
        Own.load.ref.place(ok, x, i, rf, ep0))
    case Nt.Exp.field{_, _, _} _ ep0 _ _:
      K.none.some(Cd.Ref, Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => K.P2(Re.Is(n, w, lo, hi), K.P2(RefMatch(ru, rf, n, m, Fr.Fp(Fr.Depth(cs), top, bank), lo, hi), K.P2(Own.RefBound(rf, Nv.Wds.length(vs)), K.P2(Own.NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})))))>>, rf, ep0)
    case Nt.Exp.byte{_, _} _ ep0 _ _:
      K.none.some(Cd.Ref, Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => K.P2(Re.Is(n, w, lo, hi), K.P2(RefMatch(ru, rf, n, m, Fr.Fp(Fr.Depth(cs), top, bank), lo, hi), K.P2(Own.RefBound(rf, Nv.Wds.length(vs)), K.P2(Own.NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})))))>>, rf, ep0)
    case Nt.Exp.op{_, _, _} _ ep0 _ _:
      K.none.some(Cd.Ref, Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => K.P2(Re.Is(n, w, lo, hi), K.P2(RefMatch(ru, rf, n, m, Fr.Fp(Fr.Depth(cs), top, bank), lo, hi), K.P2(Own.RefBound(rf, Nv.Wds.length(vs)), K.P2(Own.NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})))))>>, rf, ep0)
    case Nt.Exp.if{_, _, _, _, _} _ ep0 _ _:
      K.none.some(Cd.Ref, Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => K.P2(Re.Is(n, w, lo, hi), K.P2(RefMatch(ru, rf, n, m, Fr.Fp(Fr.Depth(cs), top, bank), lo, hi), K.P2(Own.RefBound(rf, Nv.Wds.length(vs)), K.P2(Own.NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})))))>>, rf, ep0)

def PutExact(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +rl: U32, +rh: U32, +d: Nat, +t: Nat, +r: Cd.Out, +o: Cd.Out, +budget: Nat,
  -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, -io: Sp.Streams, -most: U32) -> Data:
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +pc2 = Own.JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, kc2 =>
    K.P2(L.Le(k, budget),
      K.P2(Bl.Same3(m, m2),
        K.P2(Own.SameMem(sp, top, bank, m, m2),
          K.P2(Own.SameRegs(m, m2),
            K.P2(Own.KeepOther(t, d, m, m2, fp),
              K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m2),
                K.P2(W.Holds(m2, 0, St.At(Nat.add(d, fp)), rl, rh),
                  K.P2(Bl.Block(Own.Out.xs(r), n, m2, pc2, kc2),
                    Sp.At(Sure.Steps(ru, k, c, most), m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io)))))))))>>>

def PutRes(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +d: Nat, +t: Nat, +r: Cd.Out, +o: Cd.Out, +budget: Nat,
  -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, -io: Sp.Streams, -most: U32) -> Data:
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +pc2 = Own.JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, kc2 =>
    K.P2(L.Le(k, budget),
      K.P2(Bl.Same3(m, m2),
        K.P2(Own.SameMem(sp, top, bank, m, m2),
          K.P2(Own.SameRegs(m, m2),
            K.P2(Own.KeepOther(t, d, m, m2, fp),
              K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m2),
                K.P2(St.Has(n, w, m2, 0, Nat.add(d, fp)),
                  K.P2(Bl.Block(Own.Out.xs(r), n, m2, pc2, kc2),
                    Sp.At(Sure.Steps(ru, k, c, most), m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io)))))))))>>>

def put_exact.to_res(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +rl: U32, +rh: U32, +d: Nat, +t: Nat, +r: Cd.Out, +o: Cd.Out, +budget: Nat,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  rw: Re.Is(n, w, rl, rh),
  ex: PutExact(ru, n, top, two, s, vs, cs, bank, rl, rh, d, t, r, o, budget, c, m, pc, acc, io, most)) ->
  PutRes(ru, n, top, two, s, vs, cs, bank, w, d, t, r, o, budget, c, m, pc, acc, io, most):
  (+k, e1) = ex
  (+m2, e2) = e1
  (+kc2, e3) = e2
  (hk, e4) = e3
  (s3, e5) = e4
  (s1, e6) = e5
  (sr, e7) = e6
  (ko, e8) = e7
  (hi, e9) = e8
  (hh, e10) = e9
  (k, (m2, (kc2, (hk, (s3, (s1, (sr, (ko, (hi, ((rl, (rh, (rw, hh))), e10))))))))))

def give.step.pack(+ru: Qr.Rule, +op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +rl: U32, +rh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m3: Mm.Buffers, +pc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m3), +s1: Own.SameMem(Fr.Depth(cs), top, bank, m, m3), +sr: Own.SameRegs(m, m3),
  +ko: Own.KeepOther(top, d, m, m3, Fr.Fp(Fr.Depth(cs), top, bank)),
  hi3: Sp.Inv(n, top, two, s, vs, cs, bank, m3),
  hh3: W.Holds(m3, 0, St.At(Nat.add(d, Fr.Fp(Fr.Depth(cs), top, bank))), rl, rh),
  at3: Sp.InFrame(Sure.Step(ru, Sure.Steps(ru, k, c, most), most), m3, U32.add(pc, 4), Fr.Depth(cs), top, bank, two, acc, io),
  peeled: Sigma<&2, &2, U32, kc2 => Bl.Block(Own.Out.xs(r), n, m3, Own.JumpTarget(pc, Cd.Out.count(Cd.Give(op, x, y, d, r)), Cd.Out.count(r)), kc2)>) ->
  PutExact(ru, n, top, two, s, vs, cs, bank, rl, rh, d, top, r, Cd.Give(op, x, y, d, r), 2n, c, m, pc, acc, io, most):
  (+kc2, hbr) = peeled
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +o = Cd.Give(op, x, y, d, r)
  +ecnt : {Cd.Out.count(o) == U32.inc(Cd.Out.count(r)) : U32} =
    Equal.trans(U32, Cd.Out.count(o), Cd.Out.count(Cd.Put(op, x, y, d, r)), U32.inc(Cd.Out.count(r)),
      Own.out.count.uses(Cd.Put(op, x, y, d, r), d), Own.out.count.ins(r, Cd.Instr{op, x, y, 0, Cd.Word32.k{U32.from_nat(d)}}))
  +epc : {U32.add(pc, 4) == Own.JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r)) : U32} =
    (%Equal.sym(U32, Cd.Out.count(o), U32.inc(Cd.Out.count(r)), ecnt) : {U32.add(pc, 4) == Own.JumpTarget(pc, _, Cd.Out.count(r)) : U32};
     Own.jump.inc.self(pc, Cd.Out.count(r)))
  (1n+k, (m3, (kc2, (hk, (s3, (s1, (sr, (ko, (hi3, (hh3, (hbr,
    (%Equal.sym(Md.Cfg, Sure.Steps(ru, 1n+k, c, most), Sure.Step(ru, Sure.Steps(ru, k, c, most), most), Spq.steps.succ(ru, k, c, most)) :
      Sp.At(_, m3, Own.JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r)), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io);
     %epc : Sp.At(Sure.Step(ru, Sure.Steps(ru, k, c, most), most), m3, _, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io);
     at3))))))))))))

def give.step.put(+ru: Qr.Rule, +op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, oo: Qo.Seen(ru, op, x, y, xl, xh, yl, yh), +rl: U32, +rh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +ws: List<&2, Lo.Low>, +pc: U32, +kc: U32, +acc: U32,
  +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3_1: Bl.Same3(m, m2), +s1_1: Own.SameMem(Fr.Depth(cs), top, bank, m, m2), +sr_1: Own.SameRegs(m, m2),
  +kb_1: Own.KeepBelow(top, m, m2, Fr.Fp(Fr.Depth(cs), top, bank)),
  +lw: Lo.Lows(ws, m, m2),
  +bounds: Sp.ScratchBounds(St.State.regs(s), vs, cs, d, top),
  +hlt_end: Li.Le(1n+Nat.add(d, Fr.Fp(Fr.Depth(cs), top, bank)), Fr.Frame.end(top)),
  fturn: @+ws0: List<&2, Lo.Low> -> @+m0: Mm.Buffers -> @+x1: U32 -> @+x2: U32 -> @+y1: U32 -> @+y2: U32 ->
    Lo.Lows(ws0, m, m0) -> Own.IsVal(x, xl, xh, x1, x2) -> Own.IsVal(y, yl, yh, y1, y2) ->
    Own.GiveTurn(op, x1, x2, y1, y2, rl, rh, m0),
  +hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  up: Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, b, Sp.Rest(ts, io)),
  hb: Bl.Block(Own.Out.xs(Cd.Give(op, x, y, d, r)), n, m, pc, kc),
  dec: Sigma<&2, &2, U32, x1 => Sigma<&2, &2, U32, x2 => Sigma<&2, &2, U32, y1 => Sigma<&2, &2, U32, y2 =>
    K.P2(Own.IsVal(x, xl, xh, x1, x2), K.P2(Own.IsVal(y, yl, yh, y1, y2),
      Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), Ma.Op.number(op), U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))), Re.Number(n, Cd.Word32.k{U32.from_nat(d)}), x1, x2, y1, y2)))>>>>,
  can: W.Can.two(m2, 0, St.At(Nat.add(d, Fr.Fp(Fr.Depth(cs), top, bank))), rl, rh)) ->
  PutExact(ru, n, top, two, s, vs, cs, bank, rl, rh, d, top, r, Cd.Give(op, x, y, d, r), 2n, c, m, pc, acc, io, most):
  (+hgs, (+hvs_d, (+hd, +hsp))) = bounds
  (+x1, d1) = dec
  (+x2, d2) = d1
  (+y1, d3) = d2
  (+y2, d4) = d3
  (+vx, d5) = d4
  (+vy, ins0) = d5
  (+m3, +hp) = can
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +ee = U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))))))
  +ins = {(%Own.number.k(n, U32.from_nat(d)) : Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), Ma.Op.number(op), ee, _, x1, x2, y1, y2); ins0) :
    Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), Ma.Op.number(op), ee, U32.from_nat(d), x1, x2, y1, y2)}
  +hp2 = {(%Equal.sym(U32, S.Place(U32.from_nat(fp), U32.from_nat(d)), St.At(Nat.add(d, fp)), Sp.place.comm(fp, d)) :
    {T.Puts(m2, 0, _, rl, rh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp) :
    {T.Puts(m2, 0, S.Place(U32.from_nat(fp), U32.from_nat(d)), rl, rh) == Some{m3} : Maybe<&2, Mm.Buffers>}}
  +at3 = Qr.going(ru, Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m3, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, up,
    (Qo.fine(ru, Ma.Op.number(op), two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, ee, U32.from_nat(d), x1, x2, y1, y2, m2, ins, oo(x1)(x2)(y1)(y2)(vx)(vy)),
      fturn(ws)(m2)(x1)(x2)(y1)(y2)(lw)(vx)(vy)(two)(pc)(U32.from_nat(fp))(U32.from_nat(Fr.Alt(sp, top, bank)))(U32.from_nat(sp))(acc)(ee)(U32.from_nat(d))(m3)(Qr.ins.plain(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), Ma.Op.number(op), ee, U32.from_nat(d), x1, x2, y1, y2, ins))(hp2)(Ms.local.puts(m2, top, two, sp, bank, d, Sp.inv.r4(n, top, two, s, vs, cs, bank, m2, hi2), Sp.inv.room(n, top, two, s, vs, cs, bank, m2, hi2), hsp, hd))))
  +s3_2 = Bl.same3.put(m2, 0, St.At(Nat.add(d, fp)), rl, rh, m3, hp, {==})
  +s3 = Bf.trans(3, m3, m2, m, s3_2, s3_1)
  +hr2 = Sp.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +s1 = Own.same_mem.trans(sp, top, bank, m, m2, m3, s1_1, Own.same_mem.put(m2, m3, sp, top, bank, d, rl, rh, hp, hr2, hsp, hd))
  +hfd = Fr.room.fits(m2, top, Nat.add(d, fp), hr2, hlt_end)
  +hge64 = Li.le([d, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{Nms.n64()}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +sr = Own.same_regs.trans(m, m2, m3, sr_1, Own.same_regs.put.local(m2, m3, Nat.add(d, fp), rl, rh, hp, hfd, hge64))
  +ko = Own.keep.other.trans(top, d, m, m2, m3, fp, Own.keep.below.to.other(top, d, m, m2, fp, kb_1), Own.keep.put.other(m2, m3, sp, top, bank, d, rl, rh, hp, hr2, hsp, hd))
  +hi3 = K.p2.fst(Sp.Inv(n, top, two, s, vs, cs, bank, m3), St.Has(n, Nt.Wd.raw{Nil{}}, m3, 0, Nat.add(d, fp)),
    Own.inv.put.local(n, top, two, s, vs, cs, bank, d, Nt.Wd.raw{Nil{}}, rl, rh, m2, m3, hgs, hvs_d, hd, hsp, hp, Unit{}, hi2))
  +hh3 = W.puts.there(m2, 0, St.At(Nat.add(d, fp)), rl, rh, m3, St.at.ne.next(Nat.add(d, fp), hfd), hp)
  give.step.pack(ru, op, x, y, d, r, n, top, two, s, vs, cs, bank, rl, rh, c, k, m, m3, pc, acc, io, most,
    hk, s3, s1, sr, ko, hi3, hh3, at3,
    Own.peel.give(op, x, y, d, r)(n)(m3)(pc)(kc)(Bl.block.same3(Own.Out.xs(Cd.Give(op, x, y, d, r)), n, m, m3, pc, kc, s3, hb)))

def give.step.woke(+ru: Qr.Rule, +op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, oo: Qo.Seen(ru, op, x, y, xl, xh, yl, yh), +rl: U32, +rh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.ScratchBounds(St.State.regs(s), vs, cs, d, top),
  +hcomp: Own.Compat(x, y),
  +rbx: Own.RefBound(x, top), +rby: Own.RefBound(y, top),
  rmx: RefMatch(ru, x, n, m, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  rmy: RefMatch(ru, y, n, m, Fr.Fp(Fr.Depth(cs), top, bank), yl, yh),
  fturn: @+ws: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> @+x1: U32 -> @+x2: U32 -> @+y1: U32 -> @+y2: U32 ->
    Lo.Lows(ws, m, m2) -> Own.IsVal(x, xl, xh, x1, x2) -> Own.IsVal(y, yl, yh, y1, y2) ->
    Own.GiveTurn(op, x1, x2, y1, y2, rl, rh, m2),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  +hb: Bl.Block(Own.Out.xs(Cd.Give(op, x, y, d, r)), n, m, pc, kc),
  wk: WokeCalm5(ru, c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most)) ->
  PutExact(ru, n, top, two, s, vs, cs, bank, rl, rh, d, top, r, Cd.Give(op, x, y, d, r), 2n, c, m, pc, acc, io, most):
  (+hgs, (+hvs_d, (+hd, +hsp))) = bounds
  (+k, wk1) = wk
  (+m2, wk2) = wk1
  (+ws, wk3) = wk2
  (+left, wk4) = wk3
  (+b, wk5) = wk4
  (+ts, wk6) = wk5
  (+hk, wk7) = wk6
  (+lw, wk8) = wk7
  (calm2, (er5, up)) = wk8
  +hr = Sp.inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +s3_1 = Bl.same3.low(ws, m, m2, lw)
  +s1_1 = Own.same_mem.low(ws, m, m2, sp, top, bank, lw, er5, hr, hsp)
  +sr_1 = Own.same_regs.low(ws, m, m2, lw)
  +kb_1 = Own.keep.low(ws, m, m2, sp, top, bank, lw, hr, hsp)
  +hvs_le = Li.le([Nv.Wds.length(vs), d, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hvs_d, (hd, Unit{})), {==})
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs_le, hsp, calm2, hi)
  +hr2 = Sp.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +rmx2 = ref.match.low(ru, x, n, ws, m, m2, sp, top, bank, xl, xh, lw, hr, hsp, rbx, rmx)
  +rmy2 = ref.match.low(ru, y, n, ws, m, m2, sp, top, bank, yl, yh, lw, hr, hsp, rby, rmy)
  +o = Cd.Give(op, x, y, d, r)
  +hb2 = Bl.block.same3(Own.Out.xs(o), n, m, m2, pc, kc, s3_1, hb)
  +hb2_c : Bl.Block(Con{Cd.Instr{op, x, y, 0, Cd.Word32.k{U32.from_nat(d)}}, Own.Out.xs(r)}, n, m2, pc, kc) =
    (%Equal.trans(List<&2, Cd.Instr>, Own.Out.xs(o), Own.Out.xs(Cd.Put(op, x, y, d, r)), Con{Cd.Instr{op, x, y, 0, Cd.Word32.k{U32.from_nat(d)}}, Own.Out.xs(r)},
      Own.out.xs.uses(Cd.Put(op, x, y, d, r), d), Own.out.xs.ins(r, Cd.Instr{op, x, y, 0, Cd.Word32.k{U32.from_nat(d)}})) : Bl.Block(_, n, m2, pc, kc); hb2)
  +hlt_end = {(%K.add.comm(fp, d) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, d, hsp, hd)) : Li.Le(1n+Nat.add(d, fp), Fr.Frame.end(top))}
  give.step.put(ru, op, x, y, d, r, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, oo, rl, rh, c, k, m, m2, ws, pc, kc, acc, left, b, ts, io, most, hk, s3_1, s1_1, sr_1, kb_1, lw, (hgs, (hvs_d, (hd, hsp))), hlt_end, fturn, hi2, up, hb, decode.ins(ru, two, op, x, y, Cd.Word32.k{U32.from_nat(d)}, Own.Out.xs(r), n, m2, pc, kc, fp, xl, xh, yl, yh, hcomp, rmx2, rmy2, Own.ref.may(two, x, m, top, sp, bank, Sp.inv.r4(n, top, two, s, vs, cs, bank, m, hi), hr, hsp, rbx), Own.ref.may(two, y, m, top, sp, bank, Sp.inv.r4(n, top, two, s, vs, cs, bank, m, hi), hr, hsp, rby), hb2_c), Fr.room.can(m2, top, Nat.add(d, fp), rl, rh, hr2, hlt_end))

def give.step.exact(+ru: Qr.Rule, +op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, oo: Qo.Seen(ru, op, x, y, xl, xh, yl, yh), +rl: U32, +rh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.Regs(St.State.regs(s)),
  +hvs_d: Li.Le(Nv.Wds.length(vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hcomp: Own.Compat(x, y),
  +rbx: Own.RefBound(x, top), +rby: Own.RefBound(y, top),
  rmx: RefMatch(ru, x, n, m, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  rmy: RefMatch(ru, y, n, m, Fr.Fp(Fr.Depth(cs), top, bank), yl, yh),
  fturn: @+ws: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> @+x1: U32 -> @+x2: U32 -> @+y1: U32 -> @+y2: U32 ->
    Lo.Lows(ws, m, m2) -> Own.IsVal(x, xl, xh, x1, x2) -> Own.IsVal(y, yl, yh, y1, y2) ->
    Own.GiveTurn(op, x1, x2, y1, y2, rl, rh, m2),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Give(op, x, y, d, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs, xs, qs)) ->
  PutExact(ru, n, top, two, s, vs, cs, bank, rl, rh, d, top, r, Cd.Give(op, x, y, d, r), 2n, c, m, pc, acc, Sp.Streams{gs, xs, qs}, most):
  (calm, hi1) = hi
  (hr, _) = hi1
  +sp = Fr.Depth(cs)
  +htop = Li.le([d, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hd, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  give.step.woke(ru, op, x, y, d, r, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, oo, rl, rh, c, m, pc, kc, acc, Sp.Streams{gs, xs, qs}, most, (hgs, (hvs_d, (hd, hsp))), hcomp, rbx, rby, rmx, rmy, fturn, hi, hb, wake.same5(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, Sp.Streams{gs, xs, qs}, most, calm, nz, at))

def give.step(+ru: Qr.Rule, +op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32, oo: Qo.Seen(ru, op, x, y, xl, xh, yl, yh), +rl: U32, +rh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.Regs(St.State.regs(s)),
  +hvs_d: Li.Le(Nv.Wds.length(vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hcomp: Own.Compat(x, y),
  +rbx: Own.RefBound(x, top), +rby: Own.RefBound(y, top),
  rmx: RefMatch(ru, x, n, m, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  rmy: RefMatch(ru, y, n, m, Fr.Fp(Fr.Depth(cs), top, bank), yl, yh),
  rw: Re.Is(n, w, rl, rh),
  fturn: @+ws: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> @+x1: U32 -> @+x2: U32 -> @+y1: U32 -> @+y2: U32 ->
    Lo.Lows(ws, m, m2) -> Own.IsVal(x, xl, xh, x1, x2) -> Own.IsVal(y, yl, yh, y1, y2) ->
    Own.GiveTurn(op, x1, x2, y1, y2, rl, rh, m2),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Give(op, x, y, d, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs, xs, qs)) ->
  PutRes(ru, n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Give(op, x, y, d, r), 2n, c, m, pc, acc, Sp.Streams{gs, xs, qs}, most):
  put_exact.to_res(ru, n, top, two, s, vs, cs, bank, w, rl, rh, d, top, r, Cd.Give(op, x, y, d, r), 2n, c, m, pc, acc, Sp.Streams{gs, xs, qs}, most, rw,
    give.step.exact(ru, op, x, y, d, r, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, oo, rl, rh, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs_d, hd, hsp, hcomp, rbx, rby, rmx, rmy, fturn, hi, hb, at))

def JumpRes(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc_out: U32, +budget: Nat,
  -c: Md.Cfg, +m: Mm.Buffers, +acc: U32, -io: Sp.Streams, -most: U32) -> Data:
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, budget),
      K.P2(Bl.Same3(m, m2),
        K.P2(Own.SameMem(sp, top, bank, m, m2),
          K.P2(Own.SameRegs(m, m2),
            K.P2(Own.KeepBelow(top, m, m2, fp),
              K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m2),
                Sp.At(Sure.Steps(ru, k, c, most), m2, pc_out, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io)))))))>>

def go.step.dec(+ru: Qr.Rule, +k_tgt: U32, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32,
  +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s1: Own.SameMem(Fr.Depth(cs), top, bank, m, m2), +sr: Own.SameRegs(m, m2),
  +kb: Own.KeepBelow(top, m, m2, Fr.Fp(Fr.Depth(cs), top, bank)),
  hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  up: Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, b, Sp.Rest(ts, io)),
  dec: Sigma<&2, &2, U32, x1 => Sigma<&2, &2, U32, x2 => Sigma<&2, &2, U32, y1 => Sigma<&2, &2, U32, y2 =>
    K.P2(Own.IsVal(Cd.Ref.any{}, 0, 0, x1, x2), K.P2(Own.IsVal(Cd.Ref.any{}, 0, 0, y1, y2),
      Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 61, 0, Re.Number(n, Cd.Far(k_tgt, r)), x1, x2, y1, y2)))>>>>) ->
  JumpRes(ru, n, top, two, s, vs, cs, bank, Own.JumpTarget(pc, Cd.Out.count(Cd.Go(k_tgt, r)), k_tgt), 2n, c, m, acc, io, most):
  (+x1, d1) = dec
  (+x2, d2) = d1
  (+y1, d3) = d2
  (+y2, d4) = d3
  (_, d5) = d4
  (_, ins) = d5
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +o = Cd.Go(k_tgt, r)
  +dv = Re.Number(n, Cd.Far(k_tgt, r))
  +at2 = Qr.going(ru, Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m2, U32.add(pc, dv), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m2, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, up,
    Qr.none(ru, 61, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, 0, dv, x1, x2, y1, y2, m2, False{}, U32.add(pc, dv), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, dv, x1, x2, U32.from_nat(fp), m2, ins, Ch.go(two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, 0, dv, x1, x2, y1, y2, m2), ({==}, {==}), ({==}, {==})))
  +epc : {U32.add(pc, dv) == Own.JumpTarget(pc, Cd.Out.count(o), k_tgt) : U32} =
    (%Equal.sym(U32, Cd.Out.count(o), U32.inc(Cd.Out.count(r)), Own.out.count.ins(r, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(k_tgt, r)})) : {U32.add(pc, dv) == Own.JumpTarget(pc, _, k_tgt) : U32};
     Own.jump.far(n, pc, k_tgt, r))
  (1n+k, (m2, (hk, (s3, (s1, (sr, (kb, (hi2,
    (%Equal.sym(Md.Cfg, Sure.Steps(ru, 1n+k, c, most), Sure.Step(ru, Sure.Steps(ru, k, c, most), most), Spq.steps.succ(ru, k, c, most)) :
      Sp.At(_, m2, Own.JumpTarget(pc, Cd.Out.count(o), k_tgt), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io);
     %epc : Sp.At(Sure.Step(ru, Sure.Steps(ru, k, c, most), most), m2, _, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io);
     at2)))))))))

def go.step.woke(+ru: Qr.Rule, +k_tgt: U32, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Go(k_tgt, r)), n, m, pc, kc),
  wk: WokeCalm5(ru, c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most)) ->
  JumpRes(ru, n, top, two, s, vs, cs, bank, Own.JumpTarget(pc, Cd.Out.count(Cd.Go(k_tgt, r)), k_tgt), 2n, c, m, acc, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (+k, wk1) = wk
  (+m2, wk2) = wk1
  (+ws, wk3) = wk2
  (+left, wk4) = wk3
  (+b, wk5) = wk4
  (+ts, wk6) = wk5
  (+hk, wk7) = wk6
  (+lw, wk8) = wk7
  (calm2, (er5, up)) = wk8
  +hr = Sp.inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +s1 = Own.same_mem.low(ws, m, m2, sp, top, bank, lw, er5, hr, hsp)
  +sr = Own.same_regs.low(ws, m, m2, lw)
  +kb = Own.keep.low(ws, m, m2, sp, top, bank, lw, hr, hsp)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +o = Cd.Go(k_tgt, r)
  +hb2 = Bl.block.same3(Own.Out.xs(o), n, m, m2, pc, kc, s3, hb)
  +hb2_c : Bl.Block(Con{Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(k_tgt, r)}, Own.Out.xs(r)}, n, m2, pc, kc) =
    (%Own.out.xs.ins(r, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(k_tgt, r)}) : Bl.Block(_, n, m2, pc, kc); hb2)
  go.step.dec(ru, k_tgt, r, n, top, two, s, vs, cs, bank, c, k, m, m2, pc, acc, left, b, ts, io, most,
    hk, s3, s1, sr, kb, hi2, up,
    decode.ins(ru, two, Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, Cd.Far(k_tgt, r), Own.Out.xs(r), n, m2, pc, kc, fp, 0, 0, 0, 0, Unit{}, Unit{}, Unit{}, Unit{}, Unit{}, hb2_c))

def go.step(+ru: Qr.Rule, +k_tgt: U32, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.Regs(St.State.regs(s)),
  +hvs: Li.Le(Nv.Wds.length(vs), top),
  +htop: Li.Le(1n, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Go(k_tgt, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs, xs, qs)) ->
  JumpRes(ru, n, top, two, s, vs, cs, bank, Own.JumpTarget(pc, Cd.Out.count(Cd.Go(k_tgt, r)), k_tgt), 2n, c, m, acc, Sp.Streams{gs, xs, qs}, most):
  (calm, hi1) = hi
  (hr, _) = hi1
  +sp = Fr.Depth(cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  go.step.woke(ru, k_tgt, r, n, top, two, s, vs, cs, bank, c, m, pc, kc, acc, Sp.Streams{gs, xs, qs}, most, (hgs, (hvs, hsp)), hi, hb,
    wake.same5(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, Sp.Streams{gs, xs, qs}, most, calm, nz, at))

def test.step.dec(+ru: Qr.Rule, +to: Own.TestOp, +x: Cd.Ref, +y: Cd.Ref, +k_tgt: U32, +r: Cd.Out, +res: Bool,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s1: Own.SameMem(Fr.Depth(cs), top, bank, m, m2), +sr: Own.SameRegs(m, m2),
  +kb: Own.KeepBelow(top, m, m2, Fr.Fp(Fr.Depth(cs), top, bank)),
  +heval: {Own.TestOp.eval(to, xl, xh, yl, yh) == res : Bool},
  +nax: Own.NotAny(x), +nay: Own.NotAny(y),
  hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  up: Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, b, Sp.Rest(ts, io)),
  dec: Sigma<&2, &2, U32, x1 => Sigma<&2, &2, U32, x2 => Sigma<&2, &2, U32, y1 => Sigma<&2, &2, U32, y2 =>
    K.P2(Own.IsVal(x, xl, xh, x1, x2), K.P2(Own.IsVal(y, yl, yh, y1, y2),
      Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), Ma.Op.number(Own.TestOp.op(to)), U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))), Re.Number(n, Cd.Far(k_tgt, r)), x1, x2, y1, y2)))>>>>) ->
  JumpRes(ru, n, top, two, s, vs, cs, bank, Bool.pick(U32, res, U32.add(pc, 4), Own.JumpTarget(pc, Cd.Out.count(Cd.Test(Own.TestOp.op(to), x, y, k_tgt, r)), k_tgt)), 2n, c, m, acc, io, most):
  (+x1, d1) = dec
  (+x2, d2) = d1
  (+y1, d3) = d2
  (+y2, d4) = d3
  (vx, d5) = d4
  (vy, +ins) = d5
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +o = Cd.Test(Own.TestOp.op(to), x, y, k_tgt, r)
  +eqx = Own.isval.eq(x, xl, xh, x1, x2, nax, vx)
  +ex1 = K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, eqx)
  +ex2 = K.p2.snd({x1 == xl : U32}, {x2 == xh : U32}, eqx)
  +eqy = Own.isval.eq(y, yl, yh, y1, y2, nay, vy)
  +ey1 = K.p2.fst({y1 == yl : U32}, {y2 == yh : U32}, eqy)
  +ey2 = K.p2.snd({y1 == yl : U32}, {y2 == yh : U32}, eqy)
  +dv = Re.Number(n, Cd.Far(k_tgt, r))
  +ee = U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))))))
  +at2 = Qr.going(ru, Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m2, Bool.pick(U32, Own.TestOp.eval(to, x1, x2, y1, y2), U32.add(pc, 4), U32.add(pc, dv)), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m2, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, up,
    (Qr.fine.calm(ru, Ma.Op.number(Own.TestOp.op(to)), two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, ee, dv, x1, x2, y1, y2, m2, ins, Qo.test(to)),
      Own.test.op.turn(to, x1, x2, y1, y2, m2, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, ee, dv, Qr.ins.plain(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), Ma.Op.number(Own.TestOp.op(to)), ee, dv, x1, x2, y1, y2, ins))))
  +eev : {Own.TestOp.eval(to, x1, x2, y1, y2) == res : Bool} =
    (%Equal.sym(U32, x1, xl, ex1) : {Own.TestOp.eval(to, _, x2, y1, y2) == res : Bool};
     %Equal.sym(U32, x2, xh, ex2) : {Own.TestOp.eval(to, xl, _, y1, y2) == res : Bool};
     %Equal.sym(U32, y1, yl, ey1) : {Own.TestOp.eval(to, xl, xh, _, y2) == res : Bool};
     %Equal.sym(U32, y2, yh, ey2) : {Own.TestOp.eval(to, xl, xh, yl, _) == res : Bool}; heval)
  +efar : {U32.add(pc, dv) == Own.JumpTarget(pc, Cd.Out.count(o), k_tgt) : U32} =
    (%Equal.sym(U32, Cd.Out.count(o), U32.inc(Cd.Out.count(r)), Own.out.count.ins(r, Cd.Instr{Own.TestOp.op(to), x, y, 0, Cd.Far(k_tgt, r)})) : {U32.add(pc, dv) == Own.JumpTarget(pc, _, k_tgt) : U32};
     Own.jump.far(n, pc, k_tgt, r))
  (1n+k, (m2, (hk, (s3, (s1, (sr, (kb, (hi2,
    (%Equal.sym(Md.Cfg, Sure.Steps(ru, 1n+k, c, most), Sure.Step(ru, Sure.Steps(ru, k, c, most), most), Spq.steps.succ(ru, k, c, most)) :
      Sp.At(_, m2, Bool.pick(U32, res, U32.add(pc, 4), Own.JumpTarget(pc, Cd.Out.count(o), k_tgt)), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io);
     %eev : Sp.At(Sure.Step(ru, Sure.Steps(ru, k, c, most), most), m2, Bool.pick(U32, _, U32.add(pc, 4), Own.JumpTarget(pc, Cd.Out.count(o), k_tgt)), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io);
     %efar : Sp.At(Sure.Step(ru, Sure.Steps(ru, k, c, most), most), m2, Bool.pick(U32, Own.TestOp.eval(to, x1, x2, y1, y2), U32.add(pc, 4), _), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io);
     at2)))))))))

def test.step.woke(+ru: Qr.Rule, +to: Own.TestOp, +x: Cd.Ref, +y: Cd.Ref, +k_tgt: U32, +r: Cd.Out, +res: Bool,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +heval: {Own.TestOp.eval(to, xl, xh, yl, yh) == res : Bool},
  +nax: Own.NotAny(x), +nay: Own.NotAny(y),
  +hcomp: Own.Compat(x, y), +rbx: Own.RefBound(x, top), +rby: Own.RefBound(y, top),
  rmx: RefMatch(ru, x, n, m, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  rmy: RefMatch(ru, y, n, m, Fr.Fp(Fr.Depth(cs), top, bank), yl, yh),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Test(Own.TestOp.op(to), x, y, k_tgt, r)), n, m, pc, kc),
  wk: WokeCalm5(ru, c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most)) ->
  JumpRes(ru, n, top, two, s, vs, cs, bank, Bool.pick(U32, res, U32.add(pc, 4), Own.JumpTarget(pc, Cd.Out.count(Cd.Test(Own.TestOp.op(to), x, y, k_tgt, r)), k_tgt)), 2n, c, m, acc, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (+k, wk1) = wk
  (+m2, wk2) = wk1
  (+ws, wk3) = wk2
  (+left, wk4) = wk3
  (+b, wk5) = wk4
  (+ts, wk6) = wk5
  (+hk, wk7) = wk6
  (+lw, wk8) = wk7
  (calm2, (er5, up)) = wk8
  +hr = Sp.inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +s1 = Own.same_mem.low(ws, m, m2, sp, top, bank, lw, er5, hr, hsp)
  +sr = Own.same_regs.low(ws, m, m2, lw)
  +kb = Own.keep.low(ws, m, m2, sp, top, bank, lw, hr, hsp)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +rmx2 = ref.match.low(ru, x, n, ws, m, m2, sp, top, bank, xl, xh, lw, hr, hsp, rbx, rmx)
  +rmy2 = ref.match.low(ru, y, n, ws, m, m2, sp, top, bank, yl, yh, lw, hr, hsp, rby, rmy)
  +o = Cd.Test(Own.TestOp.op(to), x, y, k_tgt, r)
  +hb2 = Bl.block.same3(Own.Out.xs(o), n, m, m2, pc, kc, s3, hb)
  +hb2_c : Bl.Block(Con{Cd.Instr{Own.TestOp.op(to), x, y, 0, Cd.Far(k_tgt, r)}, Own.Out.xs(r)}, n, m2, pc, kc) =
    (%Own.out.xs.ins(r, Cd.Instr{Own.TestOp.op(to), x, y, 0, Cd.Far(k_tgt, r)}) : Bl.Block(_, n, m2, pc, kc); hb2)
  test.step.dec(ru, to, x, y, k_tgt, r, res, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, c, k, m, m2, pc, kc, acc, left, b, ts, io, most,
    hk, s3, s1, sr, kb, heval, nax, nay, hi2, up,
    decode.ins(ru, two, Own.TestOp.op(to), x, y, Cd.Far(k_tgt, r), Own.Out.xs(r), n, m2, pc, kc, fp, xl, xh, yl, yh, hcomp, rmx2, rmy2, Own.ref.may(two, x, m, top, sp, bank, Sp.inv.r4(n, top, two, s, vs, cs, bank, m, hi), hr, hsp, rbx), Own.ref.may(two, y, m, top, sp, bank, Sp.inv.r4(n, top, two, s, vs, cs, bank, m, hi), hr, hsp, rby), hb2_c))

def test.step(+ru: Qr.Rule, +to: Own.TestOp, +x: Cd.Ref, +y: Cd.Ref, +k_tgt: U32, +r: Cd.Out, +res: Bool,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.Regs(St.State.regs(s)),
  +hvs: Li.Le(Nv.Wds.length(vs), top),
  +htop: Li.Le(1n, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +heval: {Own.TestOp.eval(to, xl, xh, yl, yh) == res : Bool},
  +nax: Own.NotAny(x), +nay: Own.NotAny(y),
  +hcomp: Own.Compat(x, y), +rbx: Own.RefBound(x, top), +rby: Own.RefBound(y, top),
  rmx: RefMatch(ru, x, n, m, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  rmy: RefMatch(ru, y, n, m, Fr.Fp(Fr.Depth(cs), top, bank), yl, yh),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Test(Own.TestOp.op(to), x, y, k_tgt, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs, xs, qs)) ->
  JumpRes(ru, n, top, two, s, vs, cs, bank, Bool.pick(U32, res, U32.add(pc, 4), Own.JumpTarget(pc, Cd.Out.count(Cd.Test(Own.TestOp.op(to), x, y, k_tgt, r)), k_tgt)), 2n, c, m, acc, Sp.Streams{gs, xs, qs}, most):
  (calm, hi1) = hi
  (hr, _) = hi1
  +sp = Fr.Depth(cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  test.step.woke(ru, to, x, y, k_tgt, r, res, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, c, m, pc, kc, acc, Sp.Streams{gs, xs, qs}, most,
    (hgs, (hvs, hsp)), heval, nax, nay, hcomp, rbx, rby, rmx, rmy, hi, hb,
    wake.same5(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, Sp.Streams{gs, xs, qs}, most, calm, nz, at))

def StepReady(+ru: Qr.Rule, st: Cd.Step, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat, +b: Bool) -> Data:
  match st:
    case Cd.Step.need{o, x, y}:
      Sigma<&2, &2, Own.TestOp, to => Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
        K.P2({o == Own.TestOp.op(to) : Ma.Op},
          K.P2({Own.TestOp.eval(to, xl, xh, yl, yh) == b : Bool},
            K.P2(Own.NotAny(x), K.P2(Own.NotAny(y), K.P2(Own.Compat(x, y), K.P2(Own.RefBound(x, top), K.P2(Own.RefBound(y, top),
              K.P2(RefMatch(ru, x, n, m, fp, xl, xh), RefMatch(ru, y, n, m, fp, yl, yh)))))))))>>>>>
    case Cd.Step.hit{o, x, y}:
      Sigma<&2, &2, Own.BaseTest, bt => Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
        K.P2({o == Own.BaseTest.op(bt) : Ma.Op},
          K.P2({Own.BaseTest.eval(bt, xl, xh, yl, yh) == b : Bool},
            K.P2(Own.NotAny(x), K.P2(Own.NotAny(y), K.P2(Own.Compat(x, y), K.P2(Own.RefBound(x, top), K.P2(Own.RefBound(y, top),
              K.P2(RefMatch(ru, x, n, m, fp, xl, xh), RefMatch(ru, y, n, m, fp, yl, yh)))))))))>>>>>

def StepsEval(+ru: Qr.Rule, ss: List<&2, Cd.Step>, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat, +res: Bool) -> Data:
  match ss:
    case Nil{}:
      {res == True{} : Bool}
    case Con{Cd.Step.need{o, x, y}, rest}:
      Sigma<&2, &2, Bool, b =>
        K.P2(StepReady(ru, Cd.Step.need{o, x, y}, n, m, fp, top, b),
          Bool.pick(Data, b, StepsEval(ru, rest, n, m, fp, top, res), {res == False{} : Bool}))>
    case Con{Cd.Step.hit{o, x, y}, rest}:
      Sigma<&2, &2, Bool, b =>
        K.P2(StepReady(ru, Cd.Step.hit{o, x, y}, n, m, fp, top, b),
          Bool.pick(Data, b, {res == True{} : Bool}, StepsEval(ru, rest, n, m, fp, top, res)))>

def step.ready.keep(+ru: Qr.Rule, st: Cd.Step, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat, +top: Nat, +b: Bool,
  +s1: Own.Same1(m, m2), +sr: Own.SameRegs(m, m2), +kb: Own.KeepBelow(top, m, m2, fp), h: StepReady(ru, st, n, m, fp, top, b)) ->
  StepReady(ru, st, n, m2, fp, top, b):
  match st h:
    case Cd.Step.need{+o, +x, +y} Tuple{+to, Tuple{+xl, Tuple{+xh, Tuple{+yl, Tuple{+yh, Tuple{eo, Tuple{hev, Tuple{nax, Tuple{nay, Tuple{hc, Tuple{+rbx, Tuple{+rby, Tuple{rmx, rmy}}}}}}}}}}}}}:
      (to, (xl, (xh, (yl, (yh, (eo, (hev, (nax, (nay, (hc, (rbx, (rby,
        (ref.match.keep_below(ru, x, n, m, m2, fp, top, xl, xh, s1, sr, kb, rbx, rmx),
         ref.match.keep_below(ru, y, n, m, m2, fp, top, yl, yh, s1, sr, kb, rby, rmy))))))))))))))
    case Cd.Step.hit{+o, +x, +y} Tuple{+bt, Tuple{+xl, Tuple{+xh, Tuple{+yl, Tuple{+yh, Tuple{eo, Tuple{hev, Tuple{nax, Tuple{nay, Tuple{hc, Tuple{+rbx, Tuple{+rby, Tuple{rmx, rmy}}}}}}}}}}}}}:
      (bt, (xl, (xh, (yl, (yh, (eo, (hev, (nax, (nay, (hc, (rbx, (rby,
        (ref.match.keep_below(ru, x, n, m, m2, fp, top, xl, xh, s1, sr, kb, rbx, rmx),
         ref.match.keep_below(ru, y, n, m, m2, fp, top, yl, yh, s1, sr, kb, rby, rmy))))))))))))))

def steps.eval.keep(+ru: Qr.Rule, ss: List<&2, Cd.Step>, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat, +top: Nat, +res: Bool,
  +s1: Own.Same1(m, m2), +sr: Own.SameRegs(m, m2), +kb: Own.KeepBelow(top, m, m2, fp), h: StepsEval(ru, ss, n, m, fp, top, res)) ->
  StepsEval(ru, ss, n, m2, fp, top, res):
  match ss h:
    case Nil{} e:
      e
    case Con{Cd.Step.need{+o, +x, +y}, +rest} Tuple{True{}, Tuple{hs0, hr0}}:
      (True{}, (step.ready.keep(ru, Cd.Step.need{o, x, y}, n, m, m2, fp, top, True{}, s1, sr, kb, hs0),
        steps.eval.keep(ru, rest, n, m, m2, fp, top, res, s1, sr, kb, hr0)))
    case Con{Cd.Step.need{+o, +x, +y}, +rest} Tuple{False{}, Tuple{hs0, hr0}}:
      (False{}, (step.ready.keep(ru, Cd.Step.need{o, x, y}, n, m, m2, fp, top, False{}, s1, sr, kb, hs0), hr0))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest} Tuple{True{}, Tuple{hs0, hr0}}:
      (True{}, (step.ready.keep(ru, Cd.Step.hit{o, x, y}, n, m, m2, fp, top, True{}, s1, sr, kb, hs0), hr0))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest} Tuple{False{}, Tuple{hs0, hr0}}:
      (False{}, (step.ready.keep(ru, Cd.Step.hit{o, x, y}, n, m, m2, fp, top, False{}, s1, sr, kb, hs0),
        steps.eval.keep(ru, rest, n, m, m2, fp, top, res, s1, sr, kb, hr0)))

def steps.add(+ru: Qr.Rule, a: Nat, +b: Nat, +c: Md.Cfg, +most: U32) -> {Sure.Steps(ru, Nat.add(a, b), c, most) == Sure.Steps(ru, b, Sure.Steps(ru, a, c, most), most) : Md.Cfg}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      steps.add(ru, p, b, Sure.Step(ru, c, most), most)

def jump.seq.of(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc2: U32, +b1: Nat, +b2: Nat, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1), +s1_1: Own.SameMem(Fr.Depth(cs), top, bank, m, m1), +sr_1: Own.SameRegs(m, m1),
  +kb_1: Own.KeepBelow(top, m, m1, Fr.Fp(Fr.Depth(cs), top, bank)),
  r2: JumpRes(ru, n, top, two, s, vs, cs, bank, pc2, b2, Sure.Steps(ru, k1, c, most), m1, acc, io, most)) ->
  JumpRes(ru, n, top, two, s, vs, cs, bank, pc2, Nat.add(b1, b2), c, m, acc, io, most):
  (+k2, r2_1) = r2
  (+m2, r2_2) = r2_1
  (+hk2, r2_3) = r2_2
  (s3_2, r2_4) = r2_3
  (s1_2, r2_5) = r2_4
  (sr_2, r2_6) = r2_5
  (kb_2, r2_7) = r2_6
  (hi2, at2) = r2_7
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  (Nat.add(k1, k2), (m2,
    (Li.le([k1, b1, k2, b2], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}], Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.v{3n}}, (hk1, (hk2, Unit{})), {==}),
     (Bf.trans(3, m2, m1, m, s3_2, s3_1),
      (Own.same_mem.trans(sp, top, bank, m, m1, m2, s1_1, s1_2),
       (Own.same_regs.trans(m, m1, m2, sr_1, sr_2),
        (Own.keep.below.trans(top, m, m1, m2, fp, kb_1, kb_2),
         (hi2,
          (%Equal.sym(Md.Cfg, Sure.Steps(ru, Nat.add(k1, k2), c, most), Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), steps.add(ru, k1, k2, c, most)) :
            Sp.At(_, m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io); at2)))))))))

def jump.seq(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc1: U32, +pc2: U32, +b1: Nat, +b2: Nat, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32,
  r1: JumpRes(ru, n, top, two, s, vs, cs, bank, pc1, b1, c, m, acc, io, most),
  f2: @+k1: Nat -> @+m1: Mm.Buffers ->
    Bl.Same3(m, m1) -> Own.Same1(m, m1) -> Own.SameRegs(m, m1) -> Own.KeepBelow(top, m, m1, Fr.Fp(Fr.Depth(cs), top, bank)) ->
    Sp.Inv(n, top, two, s, vs, cs, bank, m1) ->
    Sp.InFrame(Sure.Steps(ru, k1, c, most), m1, pc1, Fr.Depth(cs), top, bank, two, acc, io) ->
    JumpRes(ru, n, top, two, s, vs, cs, bank, pc2, b2, Sure.Steps(ru, k1, c, most), m1, acc, io, most)) ->
  JumpRes(ru, n, top, two, s, vs, cs, bank, pc2, Nat.add(b1, b2), c, m, acc, io, most):
  (+k1, r1_1) = r1
  (+m1, r1_2) = r1_1
  (+hk1, r1_3) = r1_2
  (+s3_1, r1_4) = r1_3
  (+s1_1, r1_5) = r1_4
  (+sr_1, r1_6) = r1_5
  (+kb_1, r1_7) = r1_6
  (hi1, at1) = r1_7
  jump.seq.of(ru, n, top, two, s, vs, cs, bank, pc2, b1, b2, c, k1, m, m1, acc, io, most, hk1, s3_1, s1_1, sr_1, kb_1,
    f2(k1)(m1)(s3_1)(Own.same_mem.s1(Fr.Depth(cs), top, bank, m, m1, s1_1))(sr_1)(kb_1)(hi1)(at1))

def jump.weaken(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc_out: U32, +b1: Nat, +b2: Nat, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32,
  +hle: Li.Le(b1, b2),
  r: JumpRes(ru, n, top, two, s, vs, cs, bank, pc_out, b1, c, m, acc, io, most)) ->
  JumpRes(ru, n, top, two, s, vs, cs, bank, pc_out, b2, c, m, acc, io, most):
  (+k, r1) = r
  (+m2, r2) = r1
  (+hk, rest) = r2
  (k, (m2, (K.le.trans(k, b1, b2, hk, hle), rest)))

def steps.put(+ru: Qr.Rule, ss: List<&2, Cd.Step>, +h: U32, +k_tgt: U32, +r: Cd.Out, +res: Bool,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(St.State.regs(s)),
  +hvs: Li.Le(Nv.Wds.length(vs), top),
  +htop: Li.Le(1n, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +eh: {h == Cd.Out.count(r) : U32},
  hev: StepsEval(ru, ss, n, m, Fr.Fp(Fr.Depth(cs), top, bank), top, res),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  +hb: Bl.Block(Own.Out.xs(Cd.Steps.put(ss, h, k_tgt, r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io)) ->
  JumpRes(ru, n, top, two, s, vs, cs, bank, Own.JumpTarget(pc, Cd.Out.count(Cd.Steps.put(ss, h, k_tgt, r)), Bool.pick(U32, res, h, k_tgt)), Nat.double(List.length(&2, Cd.Step, ss)), c, m, acc, io, most):
  match ss hev hb:
    case Nil{} +et _:
      +sp = Fr.Depth(cs)
      +fp = Fr.Fp(sp, top, bank)
      +epc : {Own.JumpTarget(pc, Cd.Out.count(r), Bool.pick(U32, res, h, k_tgt)) == pc : U32} =
        (%Equal.sym(Bool, res, True{}, et) : {Own.JumpTarget(pc, Cd.Out.count(r), Bool.pick(U32, _, h, k_tgt)) == pc : U32};
         %Equal.sym(U32, h, Cd.Out.count(r), eh) : {Own.JumpTarget(pc, Cd.Out.count(r), _) == pc : U32};
         Own.jump.refl(pc, Cd.Out.count(r)))
      (0n, (m, ({==}, ({==}, (Own.same_mem.refl(sp, top, bank, m), (Own.same_regs.refl(m), (Own.keep.refl(top, m, fp), (hi,
        (%Equal.sym(U32, Own.JumpTarget(pc, Cd.Out.count(r), Bool.pick(U32, res, h, k_tgt)), pc, epc) :
          Sp.At(c, m, _, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io); at)))))))))
    case Con{Cd.Step.need{+op, +x, +y}, +rest} Tuple{True{}, Tuple{Tuple{+to, Tuple{+xl, Tuple{+xh, Tuple{+yl, Tuple{+yh, Tuple{+eo, Tuple{+hev1t, Tuple{+nax, Tuple{+nay, Tuple{+hc, Tuple{+rbx, Tuple{+rby, Tuple{rmx, rmy}}}}}}}}}}}}}, hrest_t}} +hb0:
      +sp = Fr.Depth(cs)
      +fp = Fr.Fp(sp, top, bank)
      +rs = Cd.Steps.put(rest, h, k_tgt, r)
      +cur = Cd.Test(op, x, y, k_tgt, rs)
      +ecnt : {Cd.Out.count(cur) == U32.inc(Cd.Out.count(rs)) : U32} = Own.out.count.ins(rs, Cd.Instr{op, x, y, 0, Cd.Far(k_tgt, rs)})
      +hb_to : Bl.Block(Own.Out.xs(Cd.Test(Own.TestOp.op(to), x, y, k_tgt, rs)), n, m, pc, kc) =
        (%eo : Bl.Block(Own.Out.xs(Cd.Test(_, x, y, k_tgt, rs)), n, m, pc, kc); hb0)
      +r1 = test.step(ru, to, x, y, k_tgt, rs, True{}, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, c, m, pc, kc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hgs, hvs, htop, hsp, hev1t, nax, nay, hc, rbx, rby, rmx, rmy, hi, hb_to, at)
      +etgt : {Own.JumpTarget(U32.add(pc, 4), Cd.Out.count(rs), Bool.pick(U32, res, h, k_tgt)) == Own.JumpTarget(pc, Cd.Out.count(cur), Bool.pick(U32, res, h, k_tgt)) : U32} =
        (%Equal.sym(U32, Cd.Out.count(cur), U32.inc(Cd.Out.count(rs)), ecnt) : {Own.JumpTarget(U32.add(pc, 4), Cd.Out.count(rs), Bool.pick(U32, res, h, k_tgt)) == Own.JumpTarget(pc, _, Bool.pick(U32, res, h, k_tgt)) : U32};
         Own.jump.step(pc, Cd.Out.count(rs), Bool.pick(U32, res, h, k_tgt)))
      jump.seq(ru, n, top, two, s, vs, cs, bank, U32.add(pc, 4), Own.JumpTarget(pc, Cd.Out.count(cur), Bool.pick(U32, res, h, k_tgt)), 2n, Nat.double(List.length(&2, Cd.Step, rest)), c, m, acc, io, most, r1,
        +k1 => +m1 => s3_1 => s1_1 => sr_1 => kb_1 => hi1 => at1 =>
          +hb_cur1 = Bl.block.same3(Own.Out.xs(cur), n, m, m1, pc, kc, s3_1, hb0)
          +hb_c1 : Bl.Block(Con{Cd.Instr{op, x, y, 0, Cd.Far(k_tgt, rs)}, Own.Out.xs(rs)}, n, m1, pc, kc) =
            (%Own.out.xs.ins(rs, Cd.Instr{op, x, y, 0, Cd.Far(k_tgt, rs)}) : Bl.Block(_, n, m1, pc, kc); hb_cur1)
          +hb_rs1 = Own.block.ins.tail(op, x, y, 0, Cd.Far(k_tgt, rs), rs, n, m1, pc, kc, hb_c1)
          +kc1 = U32.add(kc, Bl.Mode.consts(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))
          +hrest1 = steps.eval.keep(ru, rest, n, m, m1, fp, top, res, s1_1, sr_1, kb_1, hrest_t)
          %etgt : JumpRes(ru, n, top, two, s, vs, cs, bank, _, Nat.double(List.length(&2, Cd.Step, rest)), Sure.Steps(ru, k1, c, most), m1, acc, io, most)
          steps.put(ru, rest, h, k_tgt, r, res, n, top, two, s, vs, cs, bank, Sure.Steps(ru, k1, c, most), m1, U32.add(pc, 4), kc1, acc, io, most, hgs, hvs, htop, hsp, eh, hrest1, hi1, hb_rs1, at1))
    case Con{Cd.Step.need{+op, +x, +y}, +rest} Tuple{False{}, Tuple{Tuple{+to, Tuple{+xl, Tuple{+xh, Tuple{+yl, Tuple{+yh, Tuple{+eo, Tuple{+hev1f, Tuple{+nax, Tuple{+nay, Tuple{+hc, Tuple{+rbx, Tuple{+rby, Tuple{rmx, rmy}}}}}}}}}}}}}, +ef}} hb0:
      +rs = Cd.Steps.put(rest, h, k_tgt, r)
      +cur = Cd.Test(op, x, y, k_tgt, rs)
      +hb_to : Bl.Block(Own.Out.xs(Cd.Test(Own.TestOp.op(to), x, y, k_tgt, rs)), n, m, pc, kc) =
        (%eo : Bl.Block(Own.Out.xs(Cd.Test(_, x, y, k_tgt, rs)), n, m, pc, kc); hb0)
      +r1 = test.step(ru, to, x, y, k_tgt, rs, False{}, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, c, m, pc, kc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hgs, hvs, htop, hsp, hev1f, nax, nay, hc, rbx, rby, rmx, rmy, hi, hb_to, at)
      +r1_op : JumpRes(ru, n, top, two, s, vs, cs, bank, Own.JumpTarget(pc, Cd.Out.count(cur), k_tgt), 2n, c, m, acc, io, most) =
        (%Equal.sym(Ma.Op, op, Own.TestOp.op(to), eo) : JumpRes(ru, n, top, two, s, vs, cs, bank, Own.JumpTarget(pc, Cd.Out.count(Cd.Test(_, x, y, k_tgt, rs)), k_tgt), 2n, c, m, acc, io, most); r1)
      %Equal.sym(Bool, res, False{}, ef) : JumpRes(ru, n, top, two, s, vs, cs, bank, Own.JumpTarget(pc, Cd.Out.count(cur), Bool.pick(U32, _, h, k_tgt)), 2n+Nat.double(List.length(&2, Cd.Step, rest)), c, m, acc, io, most)
      jump.weaken(ru, n, top, two, s, vs, cs, bank, Own.JumpTarget(pc, Cd.Out.count(cur), k_tgt), 2n, 2n+Nat.double(List.length(&2, Cd.Step, rest)), c, m, acc, io, most,
        Li.le([Nat.double(List.length(&2, Cd.Step, rest))], [], Li.E.k{2n}, Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Unit{}, {==}), r1_op)
    case Con{Cd.Step.hit{+op, +x, +y}, +rest} Tuple{True{}, Tuple{Tuple{+bt, Tuple{+xl, Tuple{+xh, Tuple{+yl, Tuple{+yh, Tuple{+eo, Tuple{+hev1t, Tuple{+nax, Tuple{+nay, Tuple{+hc, Tuple{+rbx, Tuple{+rby, Tuple{rmx, rmy}}}}}}}}}}}}}, +et}} hb0:
      +rs = Cd.Steps.put(rest, h, k_tgt, r)
      +cur = Cd.Test(Ma.Op.no{op}, x, y, h, rs)
      +to : Own.TestOp = Own.TestOp{bt, True{}}
      +eo_no : {Ma.Op.no{op} == Own.TestOp.op(to) : Ma.Op} = Equal.cong(Ma.Op, Ma.Op, z => Ma.Op.no{z}, op, Own.BaseTest.op(bt), eo)
      +hb_to : Bl.Block(Own.Out.xs(Cd.Test(Own.TestOp.op(to), x, y, h, rs)), n, m, pc, kc) =
        (%eo_no : Bl.Block(Own.Out.xs(Cd.Test(_, x, y, h, rs)), n, m, pc, kc); hb0)
      +hev_no : {Own.TestOp.eval(to, xl, xh, yl, yh) == False{} : Bool} =
        Equal.cong(Bool, Bool, z => Bool.not(z), Own.BaseTest.eval(bt, xl, xh, yl, yh), True{}, hev1t)
      +r1 = test.step(ru, to, x, y, h, rs, False{}, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, c, m, pc, kc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hgs, hvs, htop, hsp, hev_no, nax, nay, hc, rbx, rby, rmx, rmy, hi, hb_to, at)
      +r1_op : JumpRes(ru, n, top, two, s, vs, cs, bank, Own.JumpTarget(pc, Cd.Out.count(cur), h), 2n, c, m, acc, io, most) =
        (%Equal.sym(Ma.Op, Ma.Op.no{op}, Own.TestOp.op(to), eo_no) : JumpRes(ru, n, top, two, s, vs, cs, bank, Own.JumpTarget(pc, Cd.Out.count(Cd.Test(_, x, y, h, rs)), h), 2n, c, m, acc, io, most); r1)
      %Equal.sym(Bool, res, True{}, et) : JumpRes(ru, n, top, two, s, vs, cs, bank, Own.JumpTarget(pc, Cd.Out.count(cur), Bool.pick(U32, _, h, k_tgt)), 2n+Nat.double(List.length(&2, Cd.Step, rest)), c, m, acc, io, most)
      jump.weaken(ru, n, top, two, s, vs, cs, bank, Own.JumpTarget(pc, Cd.Out.count(cur), h), 2n, 2n+Nat.double(List.length(&2, Cd.Step, rest)), c, m, acc, io, most,
        Li.le([Nat.double(List.length(&2, Cd.Step, rest))], [], Li.E.k{2n}, Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Unit{}, {==}), r1_op)
    case Con{Cd.Step.hit{+op, +x, +y}, +rest} Tuple{False{}, Tuple{Tuple{+bt, Tuple{+xl, Tuple{+xh, Tuple{+yl, Tuple{+yh, Tuple{+eo, Tuple{+hev1f, Tuple{+nax, Tuple{+nay, Tuple{+hc, Tuple{+rbx, Tuple{+rby, Tuple{rmx, rmy}}}}}}}}}}}}}, hrest_f}} +hb0:
      +sp = Fr.Depth(cs)
      +fp = Fr.Fp(sp, top, bank)
      +rs = Cd.Steps.put(rest, h, k_tgt, r)
      +cur = Cd.Test(Ma.Op.no{op}, x, y, h, rs)
      +to : Own.TestOp = Own.TestOp{bt, True{}}
      +eo_no : {Ma.Op.no{op} == Own.TestOp.op(to) : Ma.Op} = Equal.cong(Ma.Op, Ma.Op, z => Ma.Op.no{z}, op, Own.BaseTest.op(bt), eo)
      +hb_to : Bl.Block(Own.Out.xs(Cd.Test(Own.TestOp.op(to), x, y, h, rs)), n, m, pc, kc) =
        (%eo_no : Bl.Block(Own.Out.xs(Cd.Test(_, x, y, h, rs)), n, m, pc, kc); hb0)
      +ecnt : {Cd.Out.count(cur) == U32.inc(Cd.Out.count(rs)) : U32} = Own.out.count.ins(rs, Cd.Instr{Ma.Op.no{op}, x, y, 0, Cd.Far(h, rs)})
      +hev_no : {Own.TestOp.eval(to, xl, xh, yl, yh) == True{} : Bool} =
        Equal.cong(Bool, Bool, z => Bool.not(z), Own.BaseTest.eval(bt, xl, xh, yl, yh), False{}, hev1f)
      +r1 = test.step(ru, to, x, y, h, rs, True{}, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, c, m, pc, kc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hgs, hvs, htop, hsp, hev_no, nax, nay, hc, rbx, rby, rmx, rmy, hi, hb_to, at)
      +etgt : {Own.JumpTarget(U32.add(pc, 4), Cd.Out.count(rs), Bool.pick(U32, res, h, k_tgt)) == Own.JumpTarget(pc, Cd.Out.count(cur), Bool.pick(U32, res, h, k_tgt)) : U32} =
        (%Equal.sym(U32, Cd.Out.count(cur), U32.inc(Cd.Out.count(rs)), ecnt) : {Own.JumpTarget(U32.add(pc, 4), Cd.Out.count(rs), Bool.pick(U32, res, h, k_tgt)) == Own.JumpTarget(pc, _, Bool.pick(U32, res, h, k_tgt)) : U32};
         Own.jump.step(pc, Cd.Out.count(rs), Bool.pick(U32, res, h, k_tgt)))
      jump.seq(ru, n, top, two, s, vs, cs, bank, U32.add(pc, 4), Own.JumpTarget(pc, Cd.Out.count(cur), Bool.pick(U32, res, h, k_tgt)), 2n, Nat.double(List.length(&2, Cd.Step, rest)), c, m, acc, io, most, r1,
        +k1 => +m1 => s3_1 => s1_1 => sr_1 => kb_1 => hi1 => at1 =>
          +hb_cur1 = Bl.block.same3(Own.Out.xs(cur), n, m, m1, pc, kc, s3_1, hb0)
          +hb_c1 : Bl.Block(Con{Cd.Instr{Ma.Op.no{op}, x, y, 0, Cd.Far(h, rs)}, Own.Out.xs(rs)}, n, m1, pc, kc) =
            (%Own.out.xs.ins(rs, Cd.Instr{Ma.Op.no{op}, x, y, 0, Cd.Far(h, rs)}) : Bl.Block(_, n, m1, pc, kc); hb_cur1)
          +hb_rs1 = Own.block.ins.tail(Ma.Op.no{op}, x, y, 0, Cd.Far(h, rs), rs, n, m1, pc, kc, hb_c1)
          +kc1 = U32.add(kc, Bl.Mode.consts(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))
          +hrest1 = steps.eval.keep(ru, rest, n, m, m1, fp, top, res, s1_1, sr_1, kb_1, hrest_f)
          %etgt : JumpRes(ru, n, top, two, s, vs, cs, bank, _, Nat.double(List.length(&2, Cd.Step, rest)), Sure.Steps(ru, k1, c, most), m1, acc, io, most)
          steps.put(ru, rest, h, k_tgt, r, res, n, top, two, s, vs, cs, bank, Sure.Steps(ru, k1, c, most), m1, U32.add(pc, 4), kc1, acc, io, most, hgs, hvs, htop, hsp, eh, hrest1, hi1, hb_rs1, at1))

def put.weaken(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +d: Nat, +t: Nat, +r: Cd.Out, +o: Cd.Out, +b1: Nat, +b2: Nat,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hle: Li.Le(b1, b2),
  pr: PutRes(ru, n, top, two, s, vs, cs, bank, w, d, t, r, o, b1, c, m, pc, acc, io, most)) ->
  PutRes(ru, n, top, two, s, vs, cs, bank, w, d, t, r, o, b2, c, m, pc, acc, io, most):
  (+k, p1) = pr
  (+m2, p2) = p1
  (+kc2, p3) = p2
  (+hk, rest) = p3
  (k, (m2, (kc2, (K.le.trans(k, b1, b2, hk, hle), rest))))

def put.narrow(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +d: Nat, +t1: Nat, +t2: Nat, +r: Cd.Out, +o: Cd.Out, +budget: Nat,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hle: Li.Le(t1, t2),
  pr: PutRes(ru, n, top, two, s, vs, cs, bank, w, d, t2, r, o, budget, c, m, pc, acc, io, most)) ->
  PutRes(ru, n, top, two, s, vs, cs, bank, w, d, t1, r, o, budget, c, m, pc, acc, io, most):
  (+k, p1) = pr
  (+m2, p2) = p1
  (+kc2, p3) = p2
  (hk, p4) = p3
  (s3, p5) = p4
  (s1, p6) = p5
  (sr, p7) = p6
  (ko, rest) = p7
  +fp = Fr.Fp(Fr.Depth(cs), top, bank)
  (k, (m2, (kc2, (hk, (s3, (s1, (sr, (Own.keep.other.mono(t1, t2, d, m, m2, fp, hle, ko), rest))))))))

def put_exact.seq.put.of(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +d: Nat, +t: Nat, +r1: Cd.Out, +r2: Cd.Out, +o: Cd.Out, +b1: Nat, +b2: Nat,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1), +s1_1: Own.SameMem(Fr.Depth(cs), top, bank, m, m1), +sr_1: Own.SameRegs(m, m1),
  +ko_1: Own.KeepOther(t, d, m, m1, Fr.Fp(Fr.Depth(cs), top, bank)),
  p2: PutRes(ru, n, top, two, s, vs, cs, bank, w, d, t, r2, r1, b2, Sure.Steps(ru, k1, c, most), m1, Own.JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r1)), acc, io, most)) ->
  PutRes(ru, n, top, two, s, vs, cs, bank, w, d, t, r2, o, Nat.add(b1, b2), c, m, pc, acc, io, most):
  (+k2, q1) = p2
  (+m2, q2) = q1
  (+kc2, q3) = q2
  (+hk2, q4) = q3
  (s3_2, q5) = q4
  (s1_2, q6) = q5
  (sr_2, q7) = q6
  (ko_2, q8) = q7
  (hi2, q9) = q8
  (hhas2, q10) = q9
  (hbr2, at2) = q10
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +et = Own.jump.trans(pc, Cd.Out.count(o), Cd.Out.count(r1), Cd.Out.count(r2))
  (Nat.add(k1, k2), (m2, (kc2,
    (Li.le([k1, b1, k2, b2], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}], Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.v{3n}}, (hk1, (hk2, Unit{})), {==}),
     (Bf.trans(3, m2, m1, m, s3_2, s3_1),
      (Own.same_mem.trans(sp, top, bank, m, m1, m2, s1_1, s1_2),
       (Own.same_regs.trans(m, m1, m2, sr_1, sr_2),
        (Own.keep.other.trans(t, d, m, m1, m2, fp, ko_1, ko_2),
         (hi2, (hhas2,
           ((%et : Bl.Block(Own.Out.xs(r2), n, m2, _, kc2); hbr2),
            (%Equal.sym(Md.Cfg, Sure.Steps(ru, Nat.add(k1, k2), c, most), Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), steps.add(ru, k1, k2, c, most)) :
              Sp.At(_, m2, Own.JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r2)), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io);
             %et : Sp.At(Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), m2, _, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io);
             at2))))))))))))

def put_exact.seq.put(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +ml: U32, +mh: U32, +w: Nt.Wd, +d: Nat, +t: Nat, +r1: Cd.Out, +r2: Cd.Out, +o: Cd.Out, +b1: Nat, +b2: Nat,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  p1: PutExact(ru, n, top, two, s, vs, cs, bank, ml, mh, d, t, r1, o, b1, c, m, pc, acc, io, most),
  f2: @+k1: Nat -> @+m1: Mm.Buffers -> @+kc1: U32 ->
    Bl.Same3(m, m1) -> Own.Same1(m, m1) -> Own.SameRegs(m, m1) -> Own.KeepOther(t, d, m, m1, Fr.Fp(Fr.Depth(cs), top, bank)) ->
    Sp.Inv(n, top, two, s, vs, cs, bank, m1) ->
    W.Holds(m1, 0, St.At(Nat.add(d, Fr.Fp(Fr.Depth(cs), top, bank))), ml, mh) ->
    Bl.Block(Own.Out.xs(r1), n, m1, Own.JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r1)), kc1) ->
    Sp.InFrame(Sure.Steps(ru, k1, c, most), m1, Own.JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r1)), Fr.Depth(cs), top, bank, two, acc, io) ->
    PutRes(ru, n, top, two, s, vs, cs, bank, w, d, t, r2, r1, b2, Sure.Steps(ru, k1, c, most), m1, Own.JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r1)), acc, io, most)) ->
  PutRes(ru, n, top, two, s, vs, cs, bank, w, d, t, r2, o, Nat.add(b1, b2), c, m, pc, acc, io, most):
  (+k1, q1) = p1
  (+m1, q2) = q1
  (+kc1, q3) = q2
  (+hk1, q4) = q3
  (+s3_1, q5) = q4
  (+s1_1, q6) = q5
  (+sr_1, q7) = q6
  (+ko_1, q8) = q7
  (hi1, q9) = q8
  (hh1, q10) = q9
  (hbr1, at1) = q10
  put_exact.seq.put.of(ru, n, top, two, s, vs, cs, bank, w, d, t, r1, r2, o, b1, b2, c, k1, m, m1, pc, acc, io, most,
    hk1, s3_1, s1_1, sr_1, ko_1, f2(k1)(m1)(kc1)(s3_1)(Own.same_mem.s1(Fr.Depth(cs), top, bank, m, m1, s1_1))(sr_1)(ko_1)(hi1)(hh1)(hbr1)(at1))

def jump.then.put(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +d: Nat, +t: Nat, +o1: Cd.Out, +r: Cd.Out, +o: Cd.Out, +b1: Nat, +b2: Nat,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +ht: Li.Le(t, top),
  jr: JumpRes(ru, n, top, two, s, vs, cs, bank, Own.JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(o1)), b1, c, m, acc, io, most),
  f2: @+k1: Nat -> @+m1: Mm.Buffers ->
    Bl.Same3(m, m1) -> Own.Same1(m, m1) -> Own.SameRegs(m, m1) -> Own.KeepBelow(top, m, m1, Fr.Fp(Fr.Depth(cs), top, bank)) ->
    Sp.Inv(n, top, two, s, vs, cs, bank, m1) ->
    Sp.InFrame(Sure.Steps(ru, k1, c, most), m1, Own.JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(o1)), Fr.Depth(cs), top, bank, two, acc, io) ->
    PutRes(ru, n, top, two, s, vs, cs, bank, w, d, t, r, o1, b2, Sure.Steps(ru, k1, c, most), m1, Own.JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(o1)), acc, io, most)) ->
  PutRes(ru, n, top, two, s, vs, cs, bank, w, d, t, r, o, Nat.add(b1, b2), c, m, pc, acc, io, most):
  (+k1, j1) = jr
  (+m1, j2) = j1
  (+hk1, j3) = j2
  (+s3_1, j4) = j3
  (+s1_1, j5) = j4
  (+sr_1, j6) = j5
  (+kb_1, j7) = j6
  (hi1, at1) = j7
  +fp = Fr.Fp(Fr.Depth(cs), top, bank)
  +ko_td = Own.keep.below.to.other(t, d, m, m1, fp, Own.keep.below.mono(t, top, m, m1, fp, ht, kb_1))
  put_exact.seq.put.of(ru, n, top, two, s, vs, cs, bank, w, d, t, o1, r, o, b1, b2, c, k1, m, m1, pc, acc, io, most,
    hk1, s3_1, s1_1, sr_1, ko_td, f2(k1)(m1)(s3_1)(Own.same_mem.s1(Fr.Depth(cs), top, bank, m, m1, s1_1))(sr_1)(kb_1)(hi1)(at1))

def put.then.jump.pack(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +d: Nat, +t: Nat, +r: Cd.Out, +o: Cd.Out, +b1: Nat, +b2: Nat,
  +c: Md.Cfg, +k1: Nat, +k2: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, b1), +hk2: L.Le(k2, b2),
  +s3: Bl.Same3(m, m2), +s1: Own.SameMem(Fr.Depth(cs), top, bank, m, m2), +sr: Own.SameRegs(m, m2),
  +ko: Own.KeepOther(t, d, m, m2, Fr.Fp(Fr.Depth(cs), top, bank)),
  hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hhas2: St.Has(n, w, m2, 0, Nat.add(d, Fr.Fp(Fr.Depth(cs), top, bank))),
  at2: Sp.InFrame(Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), m2, Own.JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r)), Fr.Depth(cs), top, bank, two, acc, io),
  peeled: Sigma<&2, &2, U32, kc2 => Bl.Block(Own.Out.xs(r), n, m2, Own.JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r)), kc2)>) ->
  PutRes(ru, n, top, two, s, vs, cs, bank, w, d, t, r, o, Nat.add(b1, b2), c, m, pc, acc, io, most):
  (+kc2, hbr) = peeled
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  (Nat.add(k1, k2), (m2, (kc2,
    (Li.le([k1, b1, k2, b2], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}], Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.v{3n}}, (hk1, (hk2, Unit{})), {==}),
     (s3, (s1, (sr, (ko, (hi2, (hhas2, (hbr,
       (%Equal.sym(Md.Cfg, Sure.Steps(ru, Nat.add(k1, k2), c, most), Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), steps.add(ru, k1, k2, c, most)) :
         Sp.At(_, m2, Own.JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r)), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io); at2))))))))))))

def put.then.jump.of(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +d: Nat, +t: Nat, +r: Cd.Out, +o: Cd.Out, +b1: Nat, +b2: Nat,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hd: Li.Le(1n+d, top), +ht: Li.Le(t, top),
  +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1), +s1_1: Own.SameMem(Fr.Depth(cs), top, bank, m, m1), +sr_1: Own.SameRegs(m, m1),
  +ko_1: Own.KeepOther(t, d, m, m1, Fr.Fp(Fr.Depth(cs), top, bank)),
  hhas1: St.Has(n, w, m1, 0, Nat.add(d, Fr.Fp(Fr.Depth(cs), top, bank))),
  hb: Bl.Block(Own.Out.xs(o), n, m, pc, kc),
  po: Own.Peel(o, r),
  jr: JumpRes(ru, n, top, two, s, vs, cs, bank, Own.JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r)), b2, Sure.Steps(ru, k1, c, most), m1, acc, io, most)) ->
  PutRes(ru, n, top, two, s, vs, cs, bank, w, d, t, r, o, Nat.add(b1, b2), c, m, pc, acc, io, most):
  (+k2, j1) = jr
  (+m2, j2) = j1
  (+hk2, j3) = j2
  (s3_2, j4) = j3
  (s1_2, j5) = j4
  (sr_2, j6) = j5
  (+kb_2, j7) = j6
  (hi2, at2) = j7
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +s3 = Bf.trans(3, m2, m1, m, s3_2, s3_1)
  +s1 = Own.same_mem.trans(sp, top, bank, m, m1, m2, s1_1, s1_2)
  +sr = Own.same_regs.trans(m, m1, m2, sr_1, sr_2)
  +ko = Own.keep.other.trans(t, d, m, m1, m2, fp, ko_1, Own.keep.below.to.other(t, d, m1, m2, fp, Own.keep.below.mono(t, top, m1, m2, fp, ht, kb_2)))
  +hhas2 = Own.has.same_slot(n, w, m1, m2, 0, Nat.add(d, fp), Own.keep.below.at(top, d, m1, m2, fp, hd, kb_2), hhas1)
  put.then.jump.pack(ru, n, top, two, s, vs, cs, bank, w, d, t, r, o, b1, b2, c, k1, k2, m, m2, pc, acc, io, most,
    hk1, hk2, s3, s1, sr, ko, hi2, hhas2, at2, po(n)(m2)(pc)(kc)(Bl.block.same3(Own.Out.xs(o), n, m, m2, pc, kc, s3, hb)))

def put.then.jump(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +d: Nat, +t: Nat, +g: Cd.Out, +r: Cd.Out, +o: Cd.Out, +b1: Nat, +b2: Nat,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hd: Li.Le(1n+d, top), +ht: Li.Le(t, top),
  hb: Bl.Block(Own.Out.xs(o), n, m, pc, kc),
  po: Own.Peel(o, r),
  p1: PutRes(ru, n, top, two, s, vs, cs, bank, w, d, t, g, o, b1, c, m, pc, acc, io, most),
  f2: @+k1: Nat -> @+m1: Mm.Buffers -> @+kc1: U32 ->
    Sp.Inv(n, top, two, s, vs, cs, bank, m1) ->
    Bl.Block(Own.Out.xs(g), n, m1, Own.JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(g)), kc1) ->
    Sp.InFrame(Sure.Steps(ru, k1, c, most), m1, Own.JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(g)), Fr.Depth(cs), top, bank, two, acc, io) ->
    JumpRes(ru, n, top, two, s, vs, cs, bank, Own.JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r)), b2, Sure.Steps(ru, k1, c, most), m1, acc, io, most)) ->
  PutRes(ru, n, top, two, s, vs, cs, bank, w, d, t, r, o, Nat.add(b1, b2), c, m, pc, acc, io, most):
  (+k1, q1) = p1
  (+m1, q2) = q1
  (+kc1, q3) = q2
  (+hk1, q4) = q3
  (+s3_1, q5) = q4
  (+s1_1, q6) = q5
  (+sr_1, q7) = q6
  (+ko_1, q8) = q7
  (hi1, q9) = q8
  (hhas1, q10) = q9
  (hbg1, at1) = q10
  put.then.jump.of(ru, n, top, two, s, vs, cs, bank, w, d, t, r, o, b1, b2, c, k1, m, m1, pc, kc, acc, io, most,
    hd, ht, hk1, s3_1, s1_1, sr_1, ko_1, hhas1, hb, po, f2(k1)(m1)(kc1)(hi1)(hbg1)(at1))

def compat.const.r(+ru: Qr.Rule, x: Cd.Ref, +wl: Cd.Word32, +wh: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +lo: U32, +hi: U32,
  rm: RefMatch(ru, x, n, m, fp, lo, hi)) -> Own.Compat(x, Cd.Ref.const{wl, wh}):
  match x rm:
    case Cd.Ref.cell{_, _} Tuple{_, Tuple{hlt, _}}:
      hlt
    case Cd.Ref.local{_} _:
      Unit{}
    case Cd.Ref.const{_, _} _:
      Unit{}
    case Cd.Ref.reg{_} _:
      Unit{}
    case Cd.Ref.any{} _:
      Unit{}

def compat.any.r(+ru: Qr.Rule, x: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +lo: U32, +hi: U32,
  rm: RefMatch(ru, x, n, m, fp, lo, hi)) -> Own.Compat(x, Cd.Ref.any{}):
  match x rm:
    case Cd.Ref.cell{_, _} Tuple{_, Tuple{hlt, _}}:
      hlt
    case Cd.Ref.local{_} _:
      Unit{}
    case Cd.Ref.const{_, _} _:
      Unit{}
    case Cd.Ref.reg{_} _:
      Unit{}
    case Cd.Ref.any{} _:
      Unit{}

def compat.leaves.r(+ru: Qr.Rule, x: Cd.Ref, y: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +lo: U32, +hi: U32,
  hl: {Cd.Ref.leaves(y) == True{} : Bool}, rm: RefMatch(ru, x, n, m, fp, lo, hi)) -> Own.Compat(x, y):
  match x y hl rm:
    case Cd.Ref.cell{+j1, +i1} Cd.Ref.cell{+j2, +i2} hf _:
      K.ff(Own.Compat(Cd.Ref.cell{j1, i1}, Cd.Ref.cell{j2, i2}), hf)
    case Cd.Ref.cell{_, _} Cd.Ref.local{_} _ Tuple{_, Tuple{hlt, _}}:
      hlt
    case Cd.Ref.cell{_, _} Cd.Ref.const{_, _} _ Tuple{_, Tuple{hlt, _}}:
      hlt
    case Cd.Ref.cell{_, _} Cd.Ref.reg{_} _ Tuple{_, Tuple{hlt, _}}:
      hlt
    case Cd.Ref.cell{_, _} Cd.Ref.any{} _ Tuple{_, Tuple{hlt, _}}:
      hlt
    case Cd.Ref.local{_} Cd.Ref.cell{_, +i} hf _:
      K.ff({Nat.is_lt(i, Nms.n1000()) == True{} : Bool}, hf)
    case Cd.Ref.const{_, _} Cd.Ref.cell{_, +i} hf _:
      K.ff({Nat.is_lt(i, Nms.n1000()) == True{} : Bool}, hf)
    case Cd.Ref.reg{_} Cd.Ref.cell{_, +i} hf _:
      K.ff({Nat.is_lt(i, Nms.n1000()) == True{} : Bool}, hf)
    case Cd.Ref.any{} Cd.Ref.cell{_, +i} hf _:
      K.ff({Nat.is_lt(i, Nms.n1000()) == True{} : Bool}, hf)
    case Cd.Ref.local{_} Cd.Ref.local{_} _ _: Unit{}
    case Cd.Ref.local{_} Cd.Ref.const{_, _} _ _: Unit{}
    case Cd.Ref.local{_} Cd.Ref.reg{_} _ _: Unit{}
    case Cd.Ref.local{_} Cd.Ref.any{} _ _: Unit{}
    case Cd.Ref.const{_, _} Cd.Ref.local{_} _ _: Unit{}
    case Cd.Ref.const{_, _} Cd.Ref.const{_, _} _ _: Unit{}
    case Cd.Ref.const{_, _} Cd.Ref.reg{_} _ _: Unit{}
    case Cd.Ref.const{_, _} Cd.Ref.any{} _ _: Unit{}
    case Cd.Ref.reg{_} Cd.Ref.local{_} _ _: Unit{}
    case Cd.Ref.reg{_} Cd.Ref.const{_, _} _ _: Unit{}
    case Cd.Ref.reg{_} Cd.Ref.reg{_} _ _: Unit{}
    case Cd.Ref.reg{_} Cd.Ref.any{} _ _: Unit{}
    case Cd.Ref.any{} Cd.Ref.local{_} _ _: Unit{}
    case Cd.Ref.any{} Cd.Ref.const{_, _} _ _: Unit{}
    case Cd.Ref.any{} Cd.Ref.reg{_} _ _: Unit{}
    case Cd.Ref.any{} Cd.Ref.any{} _ _: Unit{}

def compat.leaves.l(+ru: Qr.Rule, x: Cd.Ref, y: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +lo: U32, +hi: U32,
  hl: {Cd.Ref.leaves(x) == True{} : Bool}, rm: RefMatch(ru, y, n, m, fp, lo, hi)) -> Own.Compat(x, y):
  match x y hl rm:
    case Cd.Ref.cell{+j, +i} _ hf _:
      K.ff(Own.Compat(Cd.Ref.cell{j, i}, y), hf)
    case Cd.Ref.local{_} Cd.Ref.cell{_, _} _ Tuple{_, Tuple{hlt, _}}: hlt
    case Cd.Ref.const{_, _} Cd.Ref.cell{_, _} _ Tuple{_, Tuple{hlt, _}}: hlt
    case Cd.Ref.reg{_} Cd.Ref.cell{_, _} _ Tuple{_, Tuple{hlt, _}}: hlt
    case Cd.Ref.any{} Cd.Ref.cell{_, _} _ Tuple{_, Tuple{hlt, _}}: hlt
    case Cd.Ref.local{_} Cd.Ref.local{_} _ _: Unit{}
    case Cd.Ref.local{_} Cd.Ref.const{_, _} _ _: Unit{}
    case Cd.Ref.local{_} Cd.Ref.reg{_} _ _: Unit{}
    case Cd.Ref.local{_} Cd.Ref.any{} _ _: Unit{}
    case Cd.Ref.const{_, _} Cd.Ref.local{_} _ _: Unit{}
    case Cd.Ref.const{_, _} Cd.Ref.const{_, _} _ _: Unit{}
    case Cd.Ref.const{_, _} Cd.Ref.reg{_} _ _: Unit{}
    case Cd.Ref.const{_, _} Cd.Ref.any{} _ _: Unit{}
    case Cd.Ref.reg{_} Cd.Ref.local{_} _ _: Unit{}
    case Cd.Ref.reg{_} Cd.Ref.const{_, _} _ _: Unit{}
    case Cd.Ref.reg{_} Cd.Ref.reg{_} _ _: Unit{}
    case Cd.Ref.reg{_} Cd.Ref.any{} _ _: Unit{}
    case Cd.Ref.any{} Cd.Ref.local{_} _ _: Unit{}
    case Cd.Ref.any{} Cd.Ref.const{_, _} _ _: Unit{}
    case Cd.Ref.any{} Cd.Ref.reg{_} _ _: Unit{}
    case Cd.Ref.any{} Cd.Ref.any{} _ _: Unit{}

def GiveReadyExact(+ru: Qr.Rule, +op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat, +rl: U32, +rh: U32) -> Type:
  @-R: Type ->
  (@+xl: U32 -> @+xh: U32 -> @+yl: U32 -> @+yh: U32 ->
   Own.Compat(x, y) -> Own.RefBound(x, top) -> Own.RefBound(y, top) ->
   RefMatch(ru, x, n, m, fp, xl, xh) -> RefMatch(ru, y, n, m, fp, yl, yh) ->
   (@+ws: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> @+x1: U32 -> @+x2: U32 -> @+y1: U32 -> @+y2: U32 ->
    Lo.Lows(ws, m, m2) -> Own.IsVal(x, xl, xh, x1, x2) -> Own.IsVal(y, yl, yh, y1, y2) ->
    Own.GiveTurn(op, x1, x2, y1, y2, rl, rh, m2)) -> R) -> R

def GiveReady(+ru: Qr.Rule, +op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat, +w: Nt.Wd) -> Type:
  @-R: Type ->
  (@+rl: U32 -> @+rh: U32 -> Re.Is(n, w, rl, rh) -> GiveReadyExact(ru, op, x, y, n, m, fp, top, rl, rh) -> R) -> R

def CalcReady(+ru: Qr.Rule, c: Cd.Calc, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat, +w: Nt.Wd) -> Type:
  match c:
    case Cd.Calc{o, x, y}:
      GiveReady(ru, o, x, y, n, m, fp, top, w)
    case Cd.Calc.two{o, x, y, p, z}:
      @-R: Type ->
      (@+ml: U32 -> @+mh: U32 -> @+zl: U32 -> @+zh: U32 -> @+rl: U32 -> @+rh: U32 ->
       GiveReadyExact(ru, o, x, y, n, m, fp, top, ml, mh) ->
       Own.RefNoLocal(z) -> RefMatch(ru, z, n, m, fp, zl, zh) ->
       Re.Is(n, w, rl, rh) ->
       (@+m1: Mm.Buffers -> @+ws: List<&2, Lo.Low> -> @+m2: Mm.Buffers ->
        @+x1: U32 -> @+x2: U32 -> @+y1: U32 -> @+y2: U32 ->
        Own.Same1(m, m1) -> Lo.Lows(ws, m1, m2) ->
        {x1 == ml : U32} -> {x2 == mh : U32} -> Own.IsVal(z, zl, zh, y1, y2) ->
        Own.GiveTurn(p, x1, x2, y1, y2, rl, rh, m2)) -> R) -> R

def calc.put(+ru: Qr.Rule, c: Cd.Calc, co: Qo.Calc.ok(c), +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(St.State.regs(s)),
  +hvs_d: Li.Le(Nv.Wds.length(vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  cr: CalcReady(ru, c, n, m, Fr.Fp(Fr.Depth(cs), top, bank), top, w),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Calc.put(c, d, r)), n, m, pc, kc),
  at: Sp.InFrame(cfg, m, pc, Fr.Depth(cs), top, bank, two, acc, io)) ->
  PutRes(ru, n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Calc.put(c, d, r), Own.Calc.budget(c), cfg, m, pc, acc, io, most):
  match c co cr hb:
    case Cd.Calc{+o, +x, +y} +co1 cr0 hb0:
      cr0(PutRes(ru, n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Give(o, x, y, d, r), 2n, cfg, m, pc, acc, io, most))(
        +rl => +rh => rw => gr =>
          gr(PutRes(ru, n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Give(o, x, y, d, r), 2n, cfg, m, pc, acc, io, most))(
            +xl => +xh => +yl => +yh => hc => rbx => rby => rmx => rmy => ft =>
              give.step(ru, o, x, y, d, r, n, top, two, s, vs, cs, bank, w, xl, xh, yl, yh, Qo.seen(ru, o, x, y, xl, xh, yl, yh, co1), rl, rh, cfg, m, pc, kc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hgs, hvs_d, hd, hsp, hc, rbx, rby, rmx, rmy, rw, ft, hi, hb0, at)))
    case Cd.Calc.two{+o, +x, +y, +p, +z} Tuple{+co1, +co2} cr0 hb0:
      +r1 = Cd.Give(p, Cd.Ref.local{d}, z, d, r)
      +o0 = Cd.Give(o, x, y, d, r1)
      +fp = Fr.Fp(Fr.Depth(cs), top, bank)
      cr0(PutRes(ru, n, top, two, s, vs, cs, bank, w, d, top, r, o0, 4n, cfg, m, pc, acc, io, most))(
        +ml => +mh => +zl => +zh => +rl => +rh => gr1 => +nlz => +rmz => rw => ft2 =>
          gr1(PutRes(ru, n, top, two, s, vs, cs, bank, w, d, top, r, o0, 4n, cfg, m, pc, acc, io, most))(
            +xl => +xh => +yl => +yh => hc1 => rbx1 => rby1 => rmx1 => rmy1 => ft1 =>
              put_exact.seq.put(ru, n, top, two, s, vs, cs, bank, ml, mh, w, d, top, r1, r, o0, 2n, 2n, cfg, m, pc, acc, io, most,
                give.step.exact(ru, o, x, y, d, r1, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, Qo.seen(ru, o, x, y, xl, xh, yl, yh, co1), ml, mh, cfg, m, pc, kc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hgs, hvs_d, hd, hsp, hc1, rbx1, rby1, rmx1, rmy1, ft1, hi, hb0, at),
                +k1 => +m1 => +kc1 => s3_1 => +s1_1 => sr_1 => _ => hi1 => hh1 => hbr1 => at1 =>
                  give.step(ru, p, Cd.Ref.local{d}, z, d, r, n, top, two, s, vs, cs, bank, w, ml, mh, zl, zh, Qo.seen(ru, p, Cd.Ref.local{d}, z, ml, mh, zl, zh, co2), rl, rh, Sure.Steps(ru, k1, cfg, most), m1, Own.JumpTarget(pc, Cd.Out.count(o0), Cd.Out.count(r1)), kc1, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hgs, hvs_d, hd, hsp, Own.ref.no_local.compat_local(d, z, nlz), hd, Own.ref.no_local.bound(z, top, nlz), hh1, ref.match.no_local(ru, z, n, m, m1, fp, zl, zh, sr_1, nlz, rmz), rw, +ws => +m2 => +x1 => +x2 => +y1 => +y2 => lw => +vx => vy =>
                      ft2(m1)(ws)(m2)(x1)(x2)(y1)(y2)(s1_1)(lw)(K.p2.fst({x1 == ml : U32}, {x2 == mh : U32}, vx))(K.p2.snd({x1 == ml : U32}, {x2 == mh : U32}, vx))(vy), hi1, hbr1, at1))))

def load.put.of(+ru: Qr.Rule, +x: Cd.Ref, +i: Nat, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.ScratchBounds(St.State.regs(s), vs, cs, d, top),
  +nax: Own.NotAny(x), +rbx: Own.RefBound(x, top),
  +rmx: RefMatch(ru, x, n, m, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Load.put(x, i, d, r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  dec: Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh =>
    K.P2(Re.Is(n, w, wl, wh), K.P2(O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh), Mz.Yes(Mo.Pair.ok(Qr.Rule.zo(ru), U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n))))))>>) ->
  PutRes(ru, n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Load.put(x, i, d, r), 2n, c, m, pc, acc, io, most):
  (+hgs, (+hvs_d, (+hd, +hsp))) = bounds
  (+wl, d1) = dec
  (+wh, d2) = d1
  (rw, d3) = d2
  (+htwo, +pz) = d3
  +fp = Fr.Fp(Fr.Depth(cs), top, bank)
  +rmy : RefMatch(ru, Cd.Num(i), n, m, fp, U32.from_nat(i), 0) =
    (Equal.sym(U32, Re.Number(n, Cd.Word32.k{U32.from_nat(i)}), U32.from_nat(i), Own.number.k(n, U32.from_nat(i))),
     Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, Own.number.k(n, 0)))
  give.step(ru, Ma.Op.load{}, x, Cd.Num(i), d, r, n, top, two, s, vs, cs, bank, w, xl, xh, U32.from_nat(i), 0, Tz.load.seen(ru, x, i, xl, xh, nax, pz), wl, wh, c, m, pc, kc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hgs, hvs_d, hd, hsp, compat.const.r(ru, x, Cd.Word32.k{U32.from_nat(i)}, Cd.Word32.k{0}, n, m, fp, xl, xh, rmx), rbx, Unit{}, rmx, rmy, rw, +ws => +m2 => +x1 => +x2 => +y1 => +y2 => lw => vx => vy => Own.load.turn(x, i, xl, xh, wl, wh, m, nax, htwo, ws, m2, x1, x2, y1, y2, lw, vx, vy), hi, hb, at)

def load.put(+ru: Qr.Rule, +x: Cd.Ref, +i: Nat, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xw: Nt.Wd, +w: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.ScratchBounds(gs, vs, cs, d, top),
  +nax: Own.NotAny(x), +rbx: Own.RefBound(x, top),
  rmx: RefMatch(ru, x, n, m, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  +rx: Re.Is(n, xw, xl, xh),
  hl: {Ck.Mem.load(Qr.Rule.zo(ru), ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Load.put(x, i, d, r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io)) ->
  PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Load.put(x, i, d, r), 2n, c, m, pc, acc, io, most):
  (_, hi1) = hi
  (_, hi2) = hi1
  (+his, _) = hi2
  load.put.of(ru, x, i, d, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, xl, xh, c, m, pc, kc, acc, io, most,
    bounds, nax, rbx, rmx, hi, hb, at, Tz.load.decode(Qr.Rule.zo(ru), n, ws, gs, pg, cap, oks, m, xw, i, w, xl, xh, rx, hl, his))

def special.field.succ(+ru: Qr.Rule, +p: Nat, +xr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat, +xl: U32, +xh: U32,
  +nax: Own.NotAny(xr), +rbx: Own.RefBound(xr, top), +rmx: RefMatch(ru, xr, n, m, fp, xl, xh),
  +rx: Re.Is(n, Nt.Wd.nat{1n+p}, xl, xh)) ->
  CalcReady(ru, Cd.Special.field(Nt.Special.succ{}, 0n, xr), n, m, fp, top, Nt.Wd.nat{p}):
  +w0 : Nt.Wd = Nt.Wd.nat{1n+p}
  +hok = K.p2.fst(Re.Ok(n, w0), K.P2({xl == Re.Lo(n, Cd.Wd.ref(w0)) : U32}, {xh == Re.Hi(n, Cd.Wd.ref(w0)) : U32}), rx)
  +r1 = K.p2.snd(Re.Ok(n, w0), K.P2({xl == Re.Lo(n, Cd.Wd.ref(w0)) : U32}, {xh == Re.Hi(n, Cd.Wd.ref(w0)) : U32}), rx)
  +hfit = K.p2.fst({Nt.Wd.fit(w0) == Some{w0} : Maybe<&2, Nt.Wd>}, Re.Sound(n, w0), hok)
  +elo = K.p2.fst({xl == Re.Lo(n, Cd.Wd.ref(w0)) : U32}, {xh == Re.Hi(n, Cd.Wd.ref(w0)) : U32}, r1)
  +ehi = K.p2.snd({xl == Re.Lo(n, Cd.Wd.ref(w0)) : U32}, {xh == Re.Hi(n, Cd.Wd.ref(w0)) : U32}, r1)
  +hf1 : {N.fits(Nms.n32(), 1n+p) == True{} : Bool} =
    (%Wp.nat.fits.eq(1n+p) : {_ == True{} : Bool};
     Fit.cond(Nt.Nat.fits(1n+p), Nt.Wd.nat{1n+p}, Nt.Wd.nat{1n+p}, hfit))
  +hfp : {Nt.Nat.fits(p) == True{} : Bool} =
    (%Equal.sym(Bool, Nt.Nat.fits(p), N.fits(Nms.n32(), p), Wp.nat.fits.eq(p)) : {_ == True{} : Bool};
     N.fits.le(Nms.n32(), p, 1n+p, Li.le([p], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), hf1))
  +exl : {xl == U32.from_nat(1n+p) : U32} = Equal.trans(U32, xl, Re.Number(n, Cd.Word32.k{U32.from_nat(1n+p)}), U32.from_nat(1n+p), elo, Own.number.k(n, U32.from_nat(1n+p)))
  +exh : {xh == Wo.High(Wo.Kind.nat(), 16) : U32} = Equal.trans(U32, xh, Re.Number(n, Cd.Word32.k{Wo.High(Wo.Kind.nat(), 16)}), Wo.High(Wo.Kind.nat(), 16), ehi, Own.number.k(n, Wo.High(Wo.Kind.nat(), 16)))
  +rw : Re.Is(n, Nt.Wd.nat{p}, U32.from_nat(p), Wo.High(Wo.Kind.nat(), 16)) =
    (((%Equal.sym(Bool, Nt.Nat.fits(p), True{}, hfp) : {Nt.Op.fit(_, Nt.Wd.nat{p}) == Some{Nt.Wd.nat{p}} : Maybe<&2, Nt.Wd>}; {==}), Unit{}),
     (Equal.sym(U32, Re.Number(n, Cd.Word32.k{U32.from_nat(p)}), U32.from_nat(p), Own.number.k(n, U32.from_nat(p))),
      Equal.sym(U32, Re.Number(n, Cd.Word32.k{Wo.High(Wo.Kind.nat(), 16)}), Wo.High(Wo.Kind.nat(), 16), Own.number.k(n, Wo.High(Wo.Kind.nat(), 16)))))
  +rmy : RefMatch(ru, Cd.Const(1, 0), n, m, fp, 1, 0) =
    (Equal.sym(U32, Re.Number(n, Cd.Word32.k{1}), 1, Own.number.k(n, 1)), Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, Own.number.k(n, 0)))
  R => k => k(U32.from_nat(p))(Wo.High(Wo.Kind.nat(), 16))(rw)(R2 => k2 =>
    k2(xl)(xh)(1)(0)(compat.const.r(ru, xr, Cd.Word32.k{1}, Cd.Word32.k{0}, n, m, fp, xl, xh, rmx))(rbx)(Unit{})(rmx)(rmy)(
      +ws => +m2 => +x1 => +x2 => +y1 => +y2 => _ => vx => vy =>
        +eqx = Own.isval.eq(xr, xl, xh, x1, x2, nax, vx)
        +ex1 = Equal.trans(U32, x1, xl, U32.from_nat(1n+p), K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, eqx), exl)
        +ex2 = Equal.trans(U32, x2, xh, Wo.High(Wo.Kind.nat(), 16), K.p2.snd({x1 == xl : U32}, {x2 == xh : U32}, eqx), exh)
        +ey1 = K.p2.fst({y1 == 1 : U32}, {y2 == 0 : U32}, vy)
        +erl : {U32.sub(x1, y1) == U32.from_nat(p) : U32} =
          (%Equal.sym(U32, x1, U32.from_nat(1n+p), ex1) : {U32.sub(_, y1) == U32.from_nat(p) : U32};
           %Equal.sym(U32, y1, 1, ey1) : {U32.sub(U32.from_nat(1n+p), _) == U32.from_nat(p) : U32}; U321.succ.pred(p))
        %erl : Own.GiveTurn(Ma.Op.sub{}, x1, x2, y1, y2, _, Wo.High(Wo.Kind.nat(), 16), m2)
        %ex2 : Own.GiveTurn(Ma.Op.sub{}, x1, x2, y1, y2, U32.sub(x1, y1), _, m2)
        Own.give.turn.plain(Ma.Op.sub{}, x1, x2, y1, y2, U32.sub(x1, y1), x2, m2, ({==}, {==}), V.sub(x1, x2, y1, y2, m2))))

def special.field.wcon0(+ru: Qr.Rule, +p: Nat, +b: Bool, +t: Word(p), +xr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat, +xl: U32, +xh: U32,
  +hb: Ln.Bools(Own.Nums.ls(n)), +nax: Own.NotAny(xr), +rbx: Own.RefBound(xr, top), +rmx: RefMatch(ru, xr, n, m, fp, xl, xh),
  rx: Re.Is(n, Nt.Wd.word{1n+p, WCon{b, t}}, xl, xh)) ->
  CalcReady(ru, Cd.Special.field(Nt.Special.wcon{}, 0n, xr), n, m, fp, top, Nt.Wd.ctor{Nt.Name.bool(b)}):
  (_, r1) = rx
  (+elo, _) = r1
  +exl : {xl == U32{WCon{b, Sd.Word.resize(p, Nms.n31(), t)}} : U32} =
    Equal.trans(U32, xl, Re.Number(n, Cd.Word32.k{U32{WCon{b, Sd.Word.resize(p, Nms.n31(), t)}}}), U32{WCon{b, Sd.Word.resize(p, Nms.n31(), t)}},
      elo, Own.number.k(n, U32{WCon{b, Sd.Word.resize(p, Nms.n31(), t)}}))
  +rh = Me.Pick(Bool.to_u32(b), Wo.Word.true(), Wo.Word.false())
  R => k => k(0)(rh)(Own.bool.ctor.is(b, n, hb))(R2 => k2 =>
    k2(xl)(xh)(0)(0)(compat.any.r(ru, xr, n, m, fp, xl, xh, rmx))(rbx)(Unit{})(rmx)(Unit{})(
      +ws => +m2 => +x1 => +x2 => +y1 => +y2 => _ => vx => _ =>
        +eqx = Own.isval.eq(xr, xl, xh, x1, x2, nax, vx)
        +ex1 = Equal.trans(U32, x1, xl, U32{WCon{b, Sd.Word.resize(p, Nms.n31(), t)}}, K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, eqx), exl)
        +eand : {U32.and(x1, 1) == Bool.to_u32(b) : U32} =
          (%Equal.sym(U32, x1, U32{WCon{b, Sd.Word.resize(p, Nms.n31(), t)}}, ex1) : {U32.and(_, 1) == Bool.to_u32(b) : U32};
           U321.and.one(U32{WCon{b, Sd.Word.resize(p, Nms.n31(), t)}}))
        %eand : Own.GiveTurn(Ma.Op.bool{}, x1, x2, y1, y2, 0, Me.Pick(_, Wo.Word.true(), Wo.Word.false()), m2)
        Own.give.turn.plain(Ma.Op.bool{}, x1, x2, y1, y2, 0, Me.Pick(U32.and(x1, 1), Wo.Word.true(), Wo.Word.false()), m2, ({==}, {==}), Rs.bool(x1, x2, y1, y2, m2))))

def special.field.wcon1(+ru: Qr.Rule, +p: Nat, +b: Bool, +t: Word(p), +xr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat, +xl: U32, +xh: U32,
  +nax: Own.NotAny(xr), +rbx: Own.RefBound(xr, top), +rmx: RefMatch(ru, xr, n, m, fp, xl, xh),
  +rx: Re.Is(n, Nt.Wd.word{1n+p, WCon{b, t}}, xl, xh)) ->
  CalcReady(ru, Cd.Special.field(Nt.Special.wcon{}, 1n, xr), n, m, fp, top, Nt.Wd.word{p, t}):
  +w0 : Nt.Wd = Nt.Wd.word{1n+p, WCon{b, t}}
  +hok = K.p2.fst(Re.Ok(n, w0), K.P2({xl == Re.Lo(n, Cd.Wd.ref(w0)) : U32}, {xh == Re.Hi(n, Cd.Wd.ref(w0)) : U32}), rx)
  +r1 = K.p2.snd(Re.Ok(n, w0), K.P2({xl == Re.Lo(n, Cd.Wd.ref(w0)) : U32}, {xh == Re.Hi(n, Cd.Wd.ref(w0)) : U32}), rx)
  +hfit = K.p2.fst({Nt.Wd.fit(w0) == Some{w0} : Maybe<&2, Nt.Wd>}, Re.Sound(n, w0), hok)
  +elo = K.p2.fst({xl == Re.Lo(n, Cd.Wd.ref(w0)) : U32}, {xh == Re.Hi(n, Cd.Wd.ref(w0)) : U32}, r1)
  +ehi = K.p2.snd({xl == Re.Lo(n, Cd.Wd.ref(w0)) : U32}, {xh == Re.Hi(n, Cd.Wd.ref(w0)) : U32}, r1)
  +hle32 : Li.Le(1n+p, Nms.n32()) = Fit.cond(Nat.is_le(1n+p, Nms.n32()), Nt.Wd.word{1n+p, WCon{b, t}}, Nt.Wd.word{1n+p, WCon{b, t}}, hfit)
  +hle_p : Li.Le(p, Nms.n32()) = Li.le([p], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n32()}}], Li.E.v{0n}, Li.E.k{Nms.n32()}, (hle32, Unit{}), {==})
  +exl : {xl == U32{Sd.Word.resize(1n+p, Nms.n32(), WCon{b, t})} : U32} =
    Equal.trans(U32, xl, Re.Number(n, Cd.Word32.k{U32{Sd.Word.resize(1n+p, Nms.n32(), WCon{b, t})}}), U32{Sd.Word.resize(1n+p, Nms.n32(), WCon{b, t})},
      elo, Own.number.k(n, U32{Sd.Word.resize(1n+p, Nms.n32(), WCon{b, t})}))
  +exh : {xh == Wo.High(Wo.Kind.word(1n+p), 16) : U32} =
    Equal.trans(U32, xh, Re.Number(n, Cd.Word32.k{Wo.High(Wo.Kind.word(1n+p), 16)}), Wo.High(Wo.Kind.word(1n+p), 16),
      ehi, Own.number.k(n, Wo.High(Wo.Kind.word(1n+p), 16)))
  +rl : U32 = U32{Sd.Word.resize(p, Nms.n32(), t)}
  +rh = Wo.High(Wo.Kind.word(p), 16)
  +rw : Re.Is(n, Nt.Wd.word{p, t}, rl, rh) =
    (((%Equal.sym(Bool, Nat.is_le(p, Nms.n32()), True{}, hle_p) : {Nt.Op.fit(_, Nt.Wd.word{p, t}) == Some{Nt.Wd.word{p, t}} : Maybe<&2, Nt.Wd>}; {==}), Unit{}),
     (Equal.sym(U32, Re.Number(n, Cd.Word32.k{rl}), rl, Own.number.k(n, rl)),
      Equal.sym(U32, Re.Number(n, Cd.Word32.k{rh}), rh, Own.number.k(n, rh))))
  +rmy : RefMatch(ru, Cd.Const(4294967295, 4294967168), n, m, fp, 4294967295, 4294967168) =
    (Equal.sym(U32, Re.Number(n, Cd.Word32.k{4294967295}), 4294967295, Own.number.k(n, 4294967295)),
     Equal.sym(U32, Re.Number(n, Cd.Word32.k{4294967168}), 4294967168, Own.number.k(n, 4294967168)))
  R => k => k(rl)(rh)(rw)(R2 => k2 =>
    k2(xl)(xh)(4294967295)(4294967168)(compat.const.r(ru, xr, Cd.Word32.k{4294967295}, Cd.Word32.k{4294967168}, n, m, fp, xl, xh, rmx))(rbx)(Unit{})(rmx)(rmy)(
      +ws => +m2 => +x1 => +x2 => +y1 => +y2 => _ => vx => +vy =>
        +eqx = Own.isval.eq(xr, xl, xh, x1, x2, nax, vx)
        +ex1 = Equal.trans(U32, x1, xl, U32{Sd.Word.resize(1n+p, Nms.n32(), WCon{b, t})}, K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, eqx), exl)
        +ex2 = Equal.trans(U32, x2, xh, Wo.High(Wo.Kind.word(1n+p), 16), K.p2.snd({x1 == xl : U32}, {x2 == xh : U32}, eqx), exh)
        +ey1 = K.p2.fst({y1 == 4294967295 : U32}, {y2 == 4294967168 : U32}, vy)
        +ey2 = K.p2.snd({y1 == 4294967295 : U32}, {y2 == 4294967168 : U32}, vy)
        +erl : {O.Right(x1, 1n) == rl : U32} =
          (%Equal.sym(U32, x1, U32{Sd.Word.resize(1n+p, Nms.n32(), WCon{b, t})}, ex1) : {O.Right(_, 1n) == rl : U32}; Own.shr.resize32(p, b, t, hle32))
        +erh : {U32.add(U32.and(x2, y1), y2) == rh : U32} =
          (%Equal.sym(U32, x2, Wo.High(Wo.Kind.word(1n+p), 16), ex2) : {U32.add(U32.and(_, y1), y2) == rh : U32};
           %Equal.sym(U32, y1, 4294967295, ey1) : {U32.add(U32.and(Wo.High(Wo.Kind.word(1n+p), 16), _), y2) == rh : U32};
           %Equal.sym(U32, y2, 4294967168, ey2) : {U32.add(U32.and(Wo.High(Wo.Kind.word(1n+p), 16), 4294967295), _) == rh : U32};
           %Equal.sym(U32, U32.and(Wo.High(Wo.Kind.word(1n+p), 16), 4294967295), Wo.High(Wo.Kind.word(1n+p), 16), Own.u32.and.max(Wo.High(Wo.Kind.word(1n+p), 16))) : {U32.add(_, 4294967168) == rh : U32};
           Own.word.high.pred(p))
        %erl : Own.GiveTurn(Ma.Op.half{}, x1, x2, y1, y2, _, rh, m2)
        %erh : Own.GiveTurn(Ma.Op.half{}, x1, x2, y1, y2, O.Right(x1, 1n), _, m2)
        Own.give.turn.plain(Ma.Op.half{}, x1, x2, y1, y2, O.Right(x1, 1n), U32.add(U32.and(x2, y1), y2), m2, ({==}, {==}), V.half(x1, x2, y1, y2, m2))))

def special.field.u32(+ru: Qr.Rule, +w0: Word(Nms.n32()), +xr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat, +xl: U32, +xh: U32,
  +nax: Own.NotAny(xr), +rbx: Own.RefBound(xr, top), +rmx: RefMatch(ru, xr, n, m, fp, xl, xh),
  rx: Re.Is(n, Nt.Wd.u32{w0}, xl, xh)) ->
  CalcReady(ru, Cd.Special.field(Nt.Special.u32{}, 0n, xr), n, m, fp, top, Nt.Wd.word{Nms.n32(), w0}):
  (_, r1) = rx
  (+elo, _) = r1
  +exl : {xl == U32{w0} : U32} = Equal.trans(U32, xl, Re.Number(n, Cd.Word32.k{U32{w0}}), U32{w0}, elo, Own.number.k(n, U32{w0}))
  +rh = Wo.High(Wo.Kind.word(Nms.n32()), 16)
  +rw : Re.Is(n, Nt.Wd.word{Nms.n32(), w0}, U32{w0}, rh) =
    (({==}, Unit{}),
     (Equal.trans(U32, U32{w0}, U32{Sd.Word.resize(Nms.n32(), Nms.n32(), w0)}, Re.Number(n, Cd.Word32.k{U32{Sd.Word.resize(Nms.n32(), Nms.n32(), w0)}}),
        Equal.sym(U32, U32{Sd.Word.resize(Nms.n32(), Nms.n32(), w0)}, U32{w0}, Equal.cong(Word(Nms.n32()), U32, z => U32{z}, Sd.Word.resize(Nms.n32(), Nms.n32(), w0), w0, Sz.same(Nms.n32(), w0))),
        Equal.sym(U32, Re.Number(n, Cd.Word32.k{U32{Sd.Word.resize(Nms.n32(), Nms.n32(), w0)}}), U32{Sd.Word.resize(Nms.n32(), Nms.n32(), w0)}, Own.number.k(n, U32{Sd.Word.resize(Nms.n32(), Nms.n32(), w0)}))),
      Equal.sym(U32, Re.Number(n, Cd.Word32.k{rh}), rh, Own.number.k(n, rh))))
  +rmy : RefMatch(ru, Cd.Const(0, rh), n, m, fp, 0, rh) =
    (Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, Own.number.k(n, 0)), Equal.sym(U32, Re.Number(n, Cd.Word32.k{rh}), rh, Own.number.k(n, rh)))
  R => k => k(U32{w0})(rh)(rw)(R2 => k2 =>
    k2(xl)(xh)(0)(rh)(compat.const.r(ru, xr, Cd.Word32.k{0}, Cd.Word32.k{rh}, n, m, fp, xl, xh, rmx))(rbx)(Unit{})(rmx)(rmy)(
      +ws => +m2 => +x1 => +x2 => +y1 => +y2 => _ => vx => +vy =>
        +eqx = Own.isval.eq(xr, xl, xh, x1, x2, nax, vx)
        +ex1 = Equal.trans(U32, x1, xl, U32{w0}, K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, eqx), exl)
        +ey1 = K.p2.fst({y1 == 0 : U32}, {y2 == rh : U32}, vy)
        +ey2 = K.p2.snd({y1 == 0 : U32}, {y2 == rh : U32}, vy)
        +erh : {U32.add(U32.and(x2, y1), y2) == rh : U32} =
          (%Equal.sym(U32, y1, 0, ey1) : {U32.add(U32.and(x2, _), y2) == rh : U32};
           %Equal.sym(U32, y2, rh, ey2) : {U32.add(U32.and(x2, 0), _) == rh : U32};
           %Equal.sym(U32, U32.and(x2, 0), 0, H.u32.and.zero(x2)) : {U32.add(_, rh) == rh : U32}; Gr.zero.l(rh))
        %ex1 : Own.GiveTurn(Ma.Op.tag{}, x1, x2, y1, y2, _, rh, m2)
        %erh : Own.GiveTurn(Ma.Op.tag{}, x1, x2, y1, y2, x1, _, m2)
        Own.give.turn.plain(Ma.Op.tag{}, x1, x2, y1, y2, x1, U32.add(U32.and(x2, y1), y2), m2, ({==}, {==}), V.tag(x1, x2, y1, y2, m2))))

def field.put.packed(+ru: Qr.Rule, +s0: Nt.Special, +i: Nat, +xr: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.ScratchBounds(St.State.regs(s), vs, cs, d, top),
  +nax: Own.NotAny(xr), +rbx: Own.RefBound(xr, top),
  +rmx: RefMatch(ru, xr, n, m, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  +htest: {Own.BaseTest.eval(Own.BaseTest.kind{}, xl, xh, 0, 64) == True{} : Bool},
  +heq_put: {Cd.Field.put(s0, i, xr, d, r) == Cd.Test(Ma.Op.kind{}, xr, Cd.Packed(), Cd.Out.count(Cd.Load.put(xr, i, d, r)), Cd.Calc.put(Cd.Special.field(s0, i, xr), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(xr, i, d, r)))) : Cd.Out},
  fcr: @+m1: Mm.Buffers -> RefMatch(ru, xr, n, m1, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh) -> CalcReady(ru, Cd.Special.field(s0, i, xr), n, m1, Fr.Fp(Fr.Depth(cs), top, bank), top, w),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  +hb: Bl.Block(Own.Out.xs(Cd.Field.put(s0, i, xr, d, r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io)) ->
  PutRes(ru, n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(s0, i, xr, d, r), 6n, c, m, pc, acc, io, most):
  (+hgs, (+hvs_d, (+hd, +hsp))) = bounds
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +cell = Cd.Load.put(xr, i, d, r)
  +g = Cd.Go(Cd.Out.count(r), cell)
  +cp = Cd.Calc.put(Cd.Special.field(s0, i, xr), d, g)
  +o = Cd.Test(Ma.Op.kind{}, xr, Cd.Packed(), Cd.Out.count(cell), cp)
  +hb0 : Bl.Block(Own.Out.xs(o), n, m, pc, kc) = (%heq_put : Bl.Block(Own.Out.xs(_), n, m, pc, kc); hb)
  +htop = Li.le([d, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hd, Unit{}), {==})
  +hvs = Li.le([Nv.Wds.length(vs), d, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hvs_d, (hd, Unit{})), {==})
  +rmp : RefMatch(ru, Cd.Packed(), n, m, fp, 0, 64) =
    (Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, Own.number.k(n, 0)), Equal.sym(U32, Re.Number(n, Cd.Word32.k{64}), 64, Own.number.k(n, 64)))
  +ecnt : {Cd.Out.count(o) == U32.inc(Cd.Out.count(cp)) : U32} = Own.out.count.ins(cp, Cd.Instr{Ma.Op.kind{}, xr, Cd.Packed(), 0, Cd.Far(Cd.Out.count(cell), cp)})
  +epc1 : {U32.add(pc, 4) == Own.JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(cp)) : U32} =
    (%Equal.sym(U32, Cd.Out.count(o), U32.inc(Cd.Out.count(cp)), ecnt) : {U32.add(pc, 4) == Own.JumpTarget(pc, _, Cd.Out.count(cp)) : U32};
     Own.jump.inc.self(pc, Cd.Out.count(cp)))
  +j1 : JumpRes(ru, n, top, two, s, vs, cs, bank, Own.JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(cp)), 2n, c, m, acc, io, most) =
    (%epc1 : JumpRes(ru, n, top, two, s, vs, cs, bank, _, 2n, c, m, acc, io, most);
     test.step(ru, Own.TestOp{Own.BaseTest.kind{}, False{}}, xr, Cd.Packed(), Cd.Out.count(cell), cp, True{}, n, top, two, s, vs, cs, bank, xl, xh, 0, 64, c, m, pc, kc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most,
       hgs, hvs, htop, hsp, htest, nax, Unit{}, compat.const.r(ru, xr, Cd.Word32.k{0}, Cd.Word32.k{64}, n, m, fp, xl, xh, rmx), rbx, Unit{}, rmx, rmp, hi, hb0, at))
  +ec_sp = Own.special.field.budget(s0, i, xr)
  +res : PutRes(ru, n, top, two, s, vs, cs, bank, w, d, top, r, o, 6n, c, m, pc, acc, io, most) =
    jump.then.put(ru, n, top, two, s, vs, cs, bank, w, d, top, cp, r, o, 2n, 4n, c, m, pc, acc, io, most, K.le.refl(top), j1,
      +k1 => +m1 => s3_1 => s1_1 => sr_1 => kb_1 => hi1 => at1 =>
        +hb_o1 = Bl.block.same3(Own.Out.xs(o), n, m, m1, pc, kc, s3_1, hb0)
        +hb_c1 : Bl.Block(Con{Cd.Instr{Ma.Op.kind{}, xr, Cd.Packed(), 0, Cd.Far(Cd.Out.count(cell), cp)}, Own.Out.xs(cp)}, n, m1, pc, kc) =
          (%Own.out.xs.ins(cp, Cd.Instr{Ma.Op.kind{}, xr, Cd.Packed(), 0, Cd.Far(Cd.Out.count(cell), cp)}) : Bl.Block(_, n, m1, pc, kc); hb_o1)
        +kc1 = U32.add(kc, Bl.Mode.consts(Cd.Ref.mode(xr, U32.sub(kc, pc)), Cd.Ref.mode(Cd.Packed(), U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(xr, U32.sub(kc, pc)))))))
        +pc1 = Own.JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(cp))
        +hb_cp1 : Bl.Block(Own.Out.xs(cp), n, m1, pc1, kc1) =
          (%epc1 : Bl.Block(Own.Out.xs(cp), n, m1, _, kc1); Own.block.ins.tail(Ma.Op.kind{}, xr, Cd.Packed(), 0, Cd.Far(Cd.Out.count(cell), cp), cp, n, m1, pc, kc, hb_c1))
        +rmx1 = ref.match.keep_below(ru, xr, n, m, m1, fp, top, xl, xh, s1_1, sr_1, kb_1, rbx, rmx)
        +p_cp : PutRes(ru, n, top, two, s, vs, cs, bank, w, d, top, g, cp, 2n, Sure.Steps(ru, k1, c, most), m1, pc1, acc, io, most) =
          (%ec_sp : PutRes(ru, n, top, two, s, vs, cs, bank, w, d, top, g, cp, _, Sure.Steps(ru, k1, c, most), m1, pc1, acc, io, most);
           calc.put(ru, Cd.Special.field(s0, i, xr), Qo.field(s0, i, xr), d, g, n, top, two, s, vs, cs, bank, w, Sure.Steps(ru, k1, c, most), m1, pc1, kc1, acc, io, most, hgs, hvs_d, hd, hsp, fcr(m1)(rmx1), hi1, hb_cp1, at1))
        put.then.jump(ru, n, top, two, s, vs, cs, bank, w, d, top, g, r, cp, 2n, 2n, Sure.Steps(ru, k1, c, most), m1, pc1, kc1, acc, io, most,
          hd, K.le.refl(top), hb_cp1,
          Own.peel.trans(cp, g, r, Own.peel.calc(Cd.Special.field(s0, i, xr), d, g), Own.peel.trans(g, cell, r, Own.peel.go(Cd.Out.count(r), cell), Own.peel.load(xr, i, d, r))),
          p_cp,
          +k2 => +m2 => +kc2 => hi2 => hbg2 => at2 =>
            %Own.jump.trans(pc1, Cd.Out.count(cp), Cd.Out.count(g), Cd.Out.count(r)) : JumpRes(ru, n, top, two, s, vs, cs, bank, _, 2n, Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), m2, acc, io, most)
            go.step(ru, Cd.Out.count(r), cell, n, top, two, s, vs, cs, bank, Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), m2, Own.JumpTarget(pc1, Cd.Out.count(cp), Cd.Out.count(g)), kc2, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hgs, hvs, htop, hsp, hi2, hbg2, at2)))
  %Equal.sym(Cd.Out, Cd.Field.put(s0, i, xr, d, r), o, heq_put) : PutRes(ru, n, top, two, s, vs, cs, bank, w, d, top, r, _, 6n, c, m, pc, acc, io, most)
  res

def field.put.ptr.load(+ru: Qr.Rule, +xr: Cd.Ref, +i: Nat, +d: Nat, +r: Cd.Out, +pc_cell: U32,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xw: Nt.Wd, +w: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.ScratchBounds(gs, vs, cs, d, top),
  +nax: Own.NotAny(xr), +rbx: Own.RefBound(xr, top),
  rmx: RefMatch(ru, xr, n, m, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  rx: Re.Is(n, xw, xl, xh),
  hl: {Ck.Mem.load(Qr.Rule.zo(ru), ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>},
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  pl: Sigma<&2, &2, U32, kc_c => Bl.Block(Own.Out.xs(Cd.Load.put(xr, i, d, r)), n, m, pc_cell, kc_c)>,
  at: Sp.InFrame(c, m, pc_cell, Fr.Depth(cs), top, bank, two, acc, io)) ->
  PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Load.put(xr, i, d, r), 2n, c, m, pc_cell, acc, io, most):
  (+kc_c, hb_c) = pl
  load.put(ru, xr, i, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, w, xl, xh, c, m, pc_cell, kc_c, acc, io, most,
    bounds, nax, rbx, rmx, rx, hl, hi, hb_c, at)

def field.put.ptr.sp(+ru: Qr.Rule, +s0: Nt.Special, +i: Nat, +xr: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +k0: Re.Bs(), +cm: Nat, +dd: Bool, +a: Nat, +u: Bool, +w: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.ScratchBounds(gs, vs, cs, d, top),
  +nax: Own.NotAny(xr), +rbx: Own.RefBound(xr, top),
  +rmx: RefMatch(ru, xr, n, m, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  +rx: Re.Is(n, Nt.Wd.ptr{Nt.Cell.ctor{k0, cm}, dd, a, u}, xl, xh),
  +hl: {Ck.Mem.load(Qr.Rule.zo(ru), ws, pg, Nt.Wd.ptr{Nt.Cell.ctor{k0, cm}, dd, a, u}, i) == Some{w} : Maybe<&2, Nt.Wd>},
  +heq_put: {Cd.Field.put(s0, i, xr, d, r) == Cd.Test(Ma.Op.kind{}, xr, Cd.Packed(), Cd.Out.count(Cd.Load.put(xr, i, d, r)), Cd.Calc.put(Cd.Special.field(s0, i, xr), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(xr, i, d, r)))) : Cd.Out},
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  +hb: Bl.Block(Own.Out.xs(Cd.Field.put(s0, i, xr, d, r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io)) ->
  PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(s0, i, xr, d, r), 6n, c, m, pc, acc, io, most):
  (+hgs, (+hvs_d, (+hd, +hsp))) = bounds
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +cell = Cd.Load.put(xr, i, d, r)
  +g = Cd.Go(Cd.Out.count(r), cell)
  +cp = Cd.Calc.put(Cd.Special.field(s0, i, xr), d, g)
  +o = Cd.Test(Ma.Op.kind{}, xr, Cd.Packed(), Cd.Out.count(cell), cp)
  +hb0 : Bl.Block(Own.Out.xs(o), n, m, pc, kc) = (%heq_put : Bl.Block(Own.Out.xs(_), n, m, pc, kc); hb)
  +htop = Li.le([d, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hd, Unit{}), {==})
  +hvs = Li.le([Nv.Wds.length(vs), d, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hvs_d, (hd, Unit{})), {==})
  +rmp : RefMatch(ru, Cd.Packed(), n, m, fp, 0, 64) =
    (Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, Own.number.k(n, 0)), Equal.sym(U32, Re.Number(n, Cd.Word32.k{64}), 64, Own.number.k(n, 64)))
  +j1 = test.step(ru, Own.TestOp{Own.BaseTest.kind{}, False{}}, xr, Cd.Packed(), Cd.Out.count(cell), cp, False{}, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xl, xh, 0, 64, c, m, pc, kc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most,
    hgs, hvs, htop, hsp, Own.ctor.ptr.not_packed(n, k0, cm, dd, a, u, xl, xh, rx), nax, Unit{}, compat.const.r(ru, xr, Cd.Word32.k{0}, Cd.Word32.k{64}, n, m, fp, xl, xh, rmx), rbx, Unit{}, rmx, rmp, hi, hb0, at)
  +res4 : PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, o, 4n, c, m, pc, acc, io, most) =
    jump.then.put(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, cell, r, o, 2n, 2n, c, m, pc, acc, io, most, K.le.refl(top), j1,
      +k1 => +m1 => s3_1 => s1_1 => sr_1 => kb_1 => hi1 => at1 =>
        peel_cell = Own.peel.trans(o, cp, cell, Own.peel.test(Ma.Op.kind{}, xr, Cd.Packed(), Cd.Out.count(cell), cp),
          Own.peel.trans(cp, g, cell, Own.peel.calc(Cd.Special.field(s0, i, xr), d, g), Own.peel.go(Cd.Out.count(r), cell)))
        +pl = peel_cell(n)(m1)(pc)(kc)(Bl.block.same3(Own.Out.xs(o), n, m, m1, pc, kc, s3_1, hb0))
        +rmx1 = ref.match.keep_below(ru, xr, n, m, m1, fp, top, xl, xh, s1_1, sr_1, kb_1, rbx, rmx)
        field.put.ptr.load(ru, xr, i, d, r, Own.JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(cell)), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank,
          Nt.Wd.ptr{Nt.Cell.ctor{k0, cm}, dd, a, u}, w, xl, xh, Sure.Steps(ru, k1, c, most), m1, acc, io, most,
          (hgs, (hvs_d, (hd, hsp))), nax, rbx, rmx1, rx, hl, hi1, pl, at1))
  %Equal.sym(Cd.Out, Cd.Field.put(s0, i, xr, d, r), o, heq_put) : PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, _, 6n, c, m, pc, acc, io, most)
  put.weaken(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, o, 4n, 6n, c, m, pc, acc, io, most, {==}, res4)

def field.if.true(+ru: Qr.Rule, ok: Bool, +ws: List<&2, Nt.Wd>, +pg: Nat, +xw: Nt.Wd, +i: Nat, +w: Nt.Wd,
  h: {Ck.Exp.field.if(Qr.Rule.zo(ru), ok, ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> {ok == True{} : Bool}:
  match ok h:
    case True{} _:
      {==}
    case False{} h0:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, h0)

def field.put.ptr.case(+ru: Qr.Rule, sp0: Nt.Special, +i: Nat, +xr: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +k0: Re.Bs(), +cm: Nat, +dd: Bool, +a: Nat, +u: Bool, +w: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(gs),
  +hvs_d: Li.Le(Nv.Wds.length(vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +nax: Own.NotAny(xr), +rbx: Own.RefBound(xr, top),
  rmx: RefMatch(ru, xr, n, m, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  rx: Re.Is(n, Nt.Wd.ptr{Nt.Cell.ctor{k0, cm}, dd, a, u}, xl, xh),
  hl: {Ck.Mem.load(Qr.Rule.zo(ru), ws, pg, Nt.Wd.ptr{Nt.Cell.ctor{k0, cm}, dd, a, u}, i) == Some{w} : Maybe<&2, Nt.Wd>},
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Field.put(sp0, i, xr, d, r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io)) ->
  PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(sp0, i, xr, d, r), 6n, c, m, pc, acc, io, most):
  match sp0 hb:
    case Nt.Special.none{} hb0:
      put.weaken(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Load.put(xr, i, d, r), 2n, 6n, c, m, pc, acc, io, most, {==},
        load.put(ru, xr, i, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, Nt.Wd.ptr{Nt.Cell.ctor{k0, cm}, dd, a, u}, w, xl, xh, c, m, pc, kc, acc, io, most,
          (hgs, (hvs_d, (hd, hsp))), nax, rbx, rmx, rx, hl, hi, hb0, at))
    case Nt.Special.zero{} hb0:
      field.put.ptr.sp(ru, Nt.Special.zero{}, i, xr, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, k0, cm, dd, a, u, w, xl, xh, c, m, pc, kc, acc, io, most,
        (hgs, (hvs_d, (hd, hsp))), nax, rbx, rmx, rx, hl, {==}, hi, hb0, at)
    case Nt.Special.succ{} hb0:
      field.put.ptr.sp(ru, Nt.Special.succ{}, i, xr, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, k0, cm, dd, a, u, w, xl, xh, c, m, pc, kc, acc, io, most,
        (hgs, (hvs_d, (hd, hsp))), nax, rbx, rmx, rx, hl, {==}, hi, hb0, at)
    case Nt.Special.wnil{} hb0:
      field.put.ptr.sp(ru, Nt.Special.wnil{}, i, xr, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, k0, cm, dd, a, u, w, xl, xh, c, m, pc, kc, acc, io, most,
        (hgs, (hvs_d, (hd, hsp))), nax, rbx, rmx, rx, hl, {==}, hi, hb0, at)
    case Nt.Special.wcon{} hb0:
      field.put.ptr.sp(ru, Nt.Special.wcon{}, i, xr, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, k0, cm, dd, a, u, w, xl, xh, c, m, pc, kc, acc, io, most,
        (hgs, (hvs_d, (hd, hsp))), nax, rbx, rmx, rx, hl, {==}, hi, hb0, at)
    case Nt.Special.u32{} hb0:
      field.put.ptr.sp(ru, Nt.Special.u32{}, i, xr, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, k0, cm, dd, a, u, w, xl, xh, c, m, pc, kc, acc, io, most,
        (hgs, (hvs_d, (hd, hsp))), nax, rbx, rmx, rx, hl, {==}, hi, hb0, at)

def field.put.nat(+ru: Qr.Rule, +k: Re.Bs(), i: Nat, +p: Nat, +xr: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(St.State.regs(s)),
  +hvs_d: Li.Le(Nv.Wds.length(vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +nax: Own.NotAny(xr), +rbx: Own.RefBound(xr, top),
  +rmx: RefMatch(ru, xr, n, m, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  +rx: Re.Is(n, Nt.Wd.nat{1n+p}, xl, xh),
  +ek: {Nt.Name.succ() == k : Re.Bs()},
  hf: {Nt.Wd.part(Nt.Wd.nat{1n+p}, i) == Some{w} : Maybe<&2, Nt.Wd>},
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Field.put(Nt.Special.of(k), i, xr, d, r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io)) ->
  PutRes(ru, n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most):
  match i hf hb:
    case 0n hf0 hb0:
      (_, r1) = rx
      (_, +ehi) = r1
      +ew = K.some.inj(Nt.Wd, Nt.Wd.nat{p}, w, hf0)
      +fp = Fr.Fp(Fr.Depth(cs), top, bank)
      +exh : {xh == Wo.High(Wo.Kind.nat(), 16) : U32} =
        Equal.trans(U32, xh, Re.Number(n, Cd.Word32.k{Wo.High(Wo.Kind.nat(), 16)}), Wo.High(Wo.Kind.nat(), 16), ehi, Own.number.k(n, Wo.High(Wo.Kind.nat(), 16)))
      +htest : {Own.BaseTest.eval(Own.BaseTest.kind{}, xl, xh, 0, 64) == True{} : Bool} =
        (%Equal.sym(U32, xh, Wo.High(Wo.Kind.nat(), 16), exh) : {Own.BaseTest.eval(Own.BaseTest.kind{}, xl, _, 0, 64) == True{} : Bool}; {==})
      +hb1 : Bl.Block(Own.Out.xs(Cd.Field.put(Nt.Special.succ{}, 0n, xr, d, r)), n, m, pc, kc) =
        (%Equal.sym(Re.Bs(), Nt.Name.succ(), k, ek) : Bl.Block(Own.Out.xs(Cd.Field.put(Nt.Special.of(_), 0n, xr, d, r)), n, m, pc, kc); hb0)
      %ek : PutRes(ru, n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(_), 0n, xr, d, r), 6n, c, m, pc, acc, io, most)
      %ew : PutRes(ru, n, top, two, s, vs, cs, bank, _, d, top, r, Cd.Field.put(Nt.Special.succ{}, 0n, xr, d, r), 6n, c, m, pc, acc, io, most)
      field.put.packed(ru, Nt.Special.succ{}, 0n, xr, d, r, n, top, two, s, vs, cs, bank, Nt.Wd.nat{p}, xl, xh, c, m, pc, kc, acc, io, most,
        (hgs, (hvs_d, (hd, hsp))), nax, rbx, rmx, htest, {==},
        +m1 => rmx1 => special.field.succ(ru, p, xr, n, m1, fp, top, xl, xh, nax, rbx, rmx1, rx), hi, hb1, at)
    case 1n++j hf0 _:
      K.none.some(Nt.Wd, PutRes(ru, n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), 1n+j, xr, d, r), 6n, c, m, pc, acc, io, most), w, hf0)

def field.put.wcon(+ru: Qr.Rule, +k: Re.Bs(), i: Nat, +p: Nat, +b: Bool, +t: Word(p), +xr: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(St.State.regs(s)),
  +hvs_d: Li.Le(Nv.Wds.length(vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hbool: Ln.Bools(Own.Nums.ls(n)),
  +nax: Own.NotAny(xr), +rbx: Own.RefBound(xr, top),
  +rmx: RefMatch(ru, xr, n, m, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  +rx: Re.Is(n, Nt.Wd.word{1n+p, WCon{b, t}}, xl, xh),
  +ek: {Pg.Program.name.wcon() == k : Re.Bs()},
  hf: {Nt.Wd.part(Nt.Wd.word{1n+p, WCon{b, t}}, i) == Some{w} : Maybe<&2, Nt.Wd>},
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Field.put(Nt.Special.of(k), i, xr, d, r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io)) ->
  PutRes(ru, n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most):
  match i hf hb:
    case 0n hf0 hb0:
      (hok, r1) = rx
      (hfit, _) = hok
      (_, +ehi) = r1
      +ew = K.some.inj(Nt.Wd, Nt.Wd.ctor{Nt.Name.bool(b)}, w, hf0)
      +fp = Fr.Fp(Fr.Depth(cs), top, bank)
      +hle32 = Fit.cond(Nat.is_le(1n+p, Nms.n32()), Nt.Wd.word{1n+p, WCon{b, t}}, Nt.Wd.word{1n+p, WCon{b, t}}, hfit)
      +exh : {xh == Wo.High(Wo.Kind.word(1n+p), 16) : U32} =
        Equal.trans(U32, xh, Re.Number(n, Cd.Word32.k{Wo.High(Wo.Kind.word(1n+p), 16)}), Wo.High(Wo.Kind.word(1n+p), 16), ehi, Own.number.k(n, Wo.High(Wo.Kind.word(1n+p), 16)))
      +htest : {Own.BaseTest.eval(Own.BaseTest.kind{}, xl, xh, 0, 64) == True{} : Bool} =
        (%Equal.sym(U32, xh, Wo.High(Wo.Kind.word(1n+p), 16), exh) : {Own.BaseTest.eval(Own.BaseTest.kind{}, xl, _, 0, 64) == True{} : Bool};
         Own.word.kind.lt64(p, hle32))
      +hb1 : Bl.Block(Own.Out.xs(Cd.Field.put(Nt.Special.wcon{}, 0n, xr, d, r)), n, m, pc, kc) =
        (%Equal.sym(Re.Bs(), Pg.Program.name.wcon(), k, ek) : Bl.Block(Own.Out.xs(Cd.Field.put(Nt.Special.of(_), 0n, xr, d, r)), n, m, pc, kc); hb0)
      %ek : PutRes(ru, n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(_), 0n, xr, d, r), 6n, c, m, pc, acc, io, most)
      %ew : PutRes(ru, n, top, two, s, vs, cs, bank, _, d, top, r, Cd.Field.put(Nt.Special.wcon{}, 0n, xr, d, r), 6n, c, m, pc, acc, io, most)
      field.put.packed(ru, Nt.Special.wcon{}, 0n, xr, d, r, n, top, two, s, vs, cs, bank, Nt.Wd.ctor{Nt.Name.bool(b)}, xl, xh, c, m, pc, kc, acc, io, most,
        (hgs, (hvs_d, (hd, hsp))), nax, rbx, rmx, htest, {==},
        +m1 => rmx1 => special.field.wcon0(ru, p, b, t, xr, n, m1, fp, top, xl, xh, hbool, nax, rbx, rmx1, rx), hi, hb1, at)
    case 1n hf0 hb0:
      (hok, r1) = rx
      (hfit, _) = hok
      (_, +ehi) = r1
      +ew = K.some.inj(Nt.Wd, Nt.Wd.word{p, t}, w, hf0)
      +fp = Fr.Fp(Fr.Depth(cs), top, bank)
      +hle32 = Fit.cond(Nat.is_le(1n+p, Nms.n32()), Nt.Wd.word{1n+p, WCon{b, t}}, Nt.Wd.word{1n+p, WCon{b, t}}, hfit)
      +exh : {xh == Wo.High(Wo.Kind.word(1n+p), 16) : U32} =
        Equal.trans(U32, xh, Re.Number(n, Cd.Word32.k{Wo.High(Wo.Kind.word(1n+p), 16)}), Wo.High(Wo.Kind.word(1n+p), 16), ehi, Own.number.k(n, Wo.High(Wo.Kind.word(1n+p), 16)))
      +htest : {Own.BaseTest.eval(Own.BaseTest.kind{}, xl, xh, 0, 64) == True{} : Bool} =
        (%Equal.sym(U32, xh, Wo.High(Wo.Kind.word(1n+p), 16), exh) : {Own.BaseTest.eval(Own.BaseTest.kind{}, xl, _, 0, 64) == True{} : Bool};
         Own.word.kind.lt64(p, hle32))
      +hb1 : Bl.Block(Own.Out.xs(Cd.Field.put(Nt.Special.wcon{}, 1n, xr, d, r)), n, m, pc, kc) =
        (%Equal.sym(Re.Bs(), Pg.Program.name.wcon(), k, ek) : Bl.Block(Own.Out.xs(Cd.Field.put(Nt.Special.of(_), 1n, xr, d, r)), n, m, pc, kc); hb0)
      %ek : PutRes(ru, n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(_), 1n, xr, d, r), 6n, c, m, pc, acc, io, most)
      %ew : PutRes(ru, n, top, two, s, vs, cs, bank, _, d, top, r, Cd.Field.put(Nt.Special.wcon{}, 1n, xr, d, r), 6n, c, m, pc, acc, io, most)
      field.put.packed(ru, Nt.Special.wcon{}, 1n, xr, d, r, n, top, two, s, vs, cs, bank, Nt.Wd.word{p, t}, xl, xh, c, m, pc, kc, acc, io, most,
        (hgs, (hvs_d, (hd, hsp))), nax, rbx, rmx, htest, {==},
        +m1 => rmx1 => special.field.wcon1(ru, p, b, t, xr, n, m1, fp, top, xl, xh, nax, rbx, rmx1, rx), hi, hb1, at)
    case 2n++j hf0 _:
      K.none.some(Nt.Wd, PutRes(ru, n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), 2n+j, xr, d, r), 6n, c, m, pc, acc, io, most), w, hf0)

def field.put.u32(+ru: Qr.Rule, +k: Re.Bs(), i: Nat, +w0: Word(Nms.n32()), +xr: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(St.State.regs(s)),
  +hvs_d: Li.Le(Nv.Wds.length(vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +nax: Own.NotAny(xr), +rbx: Own.RefBound(xr, top),
  +rmx: RefMatch(ru, xr, n, m, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  +rx: Re.Is(n, Nt.Wd.u32{w0}, xl, xh),
  +ek: {Nt.Name.u32() == k : Re.Bs()},
  hf: {Nt.Wd.part(Nt.Wd.u32{w0}, i) == Some{w} : Maybe<&2, Nt.Wd>},
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Field.put(Nt.Special.of(k), i, xr, d, r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io)) ->
  PutRes(ru, n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most):
  match i hf hb:
    case 0n hf0 hb0:
      (_, r1) = rx
      (_, +ehi) = r1
      +ew = K.some.inj(Nt.Wd, Nt.Wd.word{Nms.n32(), w0}, w, hf0)
      +fp = Fr.Fp(Fr.Depth(cs), top, bank)
      +exh : {xh == Wo.High(Wo.Kind.u32(), 16) : U32} =
        Equal.trans(U32, xh, Re.Number(n, Cd.Word32.k{Wo.High(Wo.Kind.u32(), 16)}), Wo.High(Wo.Kind.u32(), 16), ehi, Own.number.k(n, Wo.High(Wo.Kind.u32(), 16)))
      +htest : {Own.BaseTest.eval(Own.BaseTest.kind{}, xl, xh, 0, 64) == True{} : Bool} =
        (%Equal.sym(U32, xh, Wo.High(Wo.Kind.u32(), 16), exh) : {Own.BaseTest.eval(Own.BaseTest.kind{}, xl, _, 0, 64) == True{} : Bool}; {==})
      +hb1 : Bl.Block(Own.Out.xs(Cd.Field.put(Nt.Special.u32{}, 0n, xr, d, r)), n, m, pc, kc) =
        (%Equal.sym(Re.Bs(), Nt.Name.u32(), k, ek) : Bl.Block(Own.Out.xs(Cd.Field.put(Nt.Special.of(_), 0n, xr, d, r)), n, m, pc, kc); hb0)
      %ek : PutRes(ru, n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(_), 0n, xr, d, r), 6n, c, m, pc, acc, io, most)
      %ew : PutRes(ru, n, top, two, s, vs, cs, bank, _, d, top, r, Cd.Field.put(Nt.Special.u32{}, 0n, xr, d, r), 6n, c, m, pc, acc, io, most)
      field.put.packed(ru, Nt.Special.u32{}, 0n, xr, d, r, n, top, two, s, vs, cs, bank, Nt.Wd.word{Nms.n32(), w0}, xl, xh, c, m, pc, kc, acc, io, most,
        (hgs, (hvs_d, (hd, hsp))), nax, rbx, rmx, htest, {==},
        +m1 => rmx1 => special.field.u32(ru, w0, xr, n, m1, fp, top, xl, xh, nax, rbx, rmx1, rx), hi, hb1, at)
    case 1n++j hf0 _:
      K.none.some(Nt.Wd, PutRes(ru, n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), 1n+j, xr, d, r), 6n, c, m, pc, acc, io, most), w, hf0)

def field.put.of(+ru: Qr.Rule, +k: Re.Bs(), +i: Nat, +xr: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  xw: Nt.Wd, +w: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(gs),
  +hvs_d: Li.Le(Nv.Wds.length(vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hbool: Ln.Bools(Own.Nums.ls(n)),
  +nax: Own.NotAny(xr), +rbx: Own.RefBound(xr, top),
  rmx: RefMatch(ru, xr, n, m, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  rx: Re.Is(n, xw, xl, xh),
  hlab: {Nt.Label.is(Nt.Wd.label(xw), k) == True{} : Bool},
  hf: {Ck.Exp.field.if(Qr.Rule.zo(ru), True{}, ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>},
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Field.put(Nt.Special.of(k), i, xr, d, r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io)) ->
  PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most):
  match xw rx hlab hf:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k0, +cm}, +dd, +a, +u} rx0 _ hf0:
      field.put.ptr.case(ru, Nt.Special.of(k), i, xr, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, k0, cm, dd, a, u, w, xl, xh, c, m, pc, kc, acc, io, most,
        hgs, hvs_d, hd, hsp, nax, rbx, rmx, rx0, hf0, hi, hb, at)
    case Nt.Wd.ptr{Nt.Cell.pair{_}, _, _, _} _ hlab0 _:
      K.ff(PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most), hlab0)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} _ hlab0 _:
      K.ff(PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most), hlab0)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} _ hlab0 _:
      K.ff(PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most), hlab0)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} _ hlab0 _:
      K.ff(PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most), hlab0)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} _ hlab0 _:
      K.ff(PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most), hlab0)
    case Nt.Wd.nat{0n} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most), w, hf0)
    case Nt.Wd.nat{1n++p} rx0 hlab0 hf0:
      field.put.nat(ru, k, i, p, xr, d, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, xl, xh, c, m, pc, kc, acc, io, most,
        hgs, hvs_d, hd, hsp, nax, rbx, rmx, rx0, Own.label.is.eq(Nt.Name.succ(), k, hlab0), hf0, hi, hb, at)
    case Nt.Wd.word{0n, _} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most), w, hf0)
    case Nt.Wd.word{1n++p, WCon{+b, +t}} rx0 hlab0 hf0:
      field.put.wcon(ru, k, i, p, b, t, xr, d, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, xl, xh, c, m, pc, kc, acc, io, most,
        hgs, hvs_d, hd, hsp, hbool, nax, rbx, rmx, rx0, Own.label.is.eq(Pg.Program.name.wcon(), k, hlab0), hf0, hi, hb, at)
    case Nt.Wd.u32{+w0} rx0 hlab0 hf0:
      field.put.u32(ru, k, i, w0, xr, d, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, xl, xh, c, m, pc, kc, acc, io, most,
        hgs, hvs_d, hd, hsp, nax, rbx, rmx, rx0, Own.label.is.eq(Nt.Name.u32(), k, hlab0), hf0, hi, hb, at)
    case Nt.Wd.ctor{_} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most), w, hf0)
    case Nt.Wd.odd{_} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most), w, hf0)
    case Nt.Wd.lab{_} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most), w, hf0)
    case Nt.Wd.rfl{} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most), w, hf0)
    case Nt.Wd.opq{} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most), w, hf0)
    case Nt.Wd.nil{} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most), w, hf0)
    case Nt.Wd.fun{_} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most), w, hf0)
    case Nt.Wd.exp{_} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most), w, hf0)
    case Nt.Wd.none{} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most), w, hf0)
    case Nt.Wd.hdr{_, _} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most), w, hf0)
    case Nt.Wd.fwd{_} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most), w, hf0)
    case Nt.Wd.adr{_} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most), w, hf0)
    case Nt.Wd.num{_} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most), w, hf0)
    case Nt.Wd.arr{_, _, _, _} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most), w, hf0)
    case Nt.Wd.flat{_, _} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most), w, hf0)
    case Nt.Wd.slot{_, _} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most), w, hf0)
    case Nt.Wd.raw{_} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most), w, hf0)

def field.put(+ru: Qr.Rule, +k: Re.Bs(), +i: Nat, +xr: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xw: Nt.Wd, +w: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.ScratchBounds(gs, vs, cs, d, top),
  +hbool: Ln.Bools(Own.Nums.ls(n)),
  +nax: Own.NotAny(xr), +rbx: Own.RefBound(xr, top),
  rmx: RefMatch(ru, xr, n, m, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  rx: Re.Is(n, xw, xl, xh),
  +hf: {Ck.Exp.field.run(Qr.Rule.zo(ru), ws, pg, k, Some{xw}, i) == Some{w} : Maybe<&2, Nt.Wd>},
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Field.put(Nt.Special.of(k), i, xr, d, r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io)) ->
  PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, io, most):
  (+hgs, (+hvs_d, (+hd, +hsp))) = bounds
  +ok = Nt.Label.is(Nt.Wd.label(xw), k) && Nat.is_lt(i, Nt.Wd.count(xw))
  +hok = field.if.true(ru, ok, ws, pg, xw, i, w, hf)
  +hlab = K.and.l(Nt.Label.is(Nt.Wd.label(xw), k), Nat.is_lt(i, Nt.Wd.count(xw)), hok)
  +hf_t : {Ck.Exp.field.if(Qr.Rule.zo(ru), True{}, ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>} =
    (%hok : {Ck.Exp.field.if(Qr.Rule.zo(ru), _, ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>}; hf)
  field.put.of(ru, k, i, xr, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, w, xl, xh, c, m, pc, kc, acc, io, most,
    hgs, hvs_d, hd, hsp, hbool, nax, rbx, rmx, rx, hlab, hf_t, hi, hb, at)

def byte.put.run(+ru: Qr.Rule, +xr: Cd.Ref, +yr: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.ScratchBounds(St.State.regs(s), vs, cs, d, top),
  +nax: Own.NotAny(xr), +nay: Own.NotAny(yr), +hcomp: Own.Compat(xr, yr), +rbx: Own.RefBound(xr, top), +rby: Own.RefBound(yr, top),
  rmx: RefMatch(ru, xr, n, m, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  rmy: RefMatch(ru, yr, n, m, Fr.Fp(Fr.Depth(cs), top, bank), yl, yh),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Give(Ma.Op.byte{}, xr, yr, d, r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  decz: Tz.Byted(Qr.Rule.zo(ru), n, m, w, xl, yl)) ->
  PutRes(ru, n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, io, most):
  (+hgs, (+hvs_d, (+hd, +hsp))) = bounds
  (+pz, dec) = decz
  (+rl, d1) = dec
  (+rh, d2) = d1
  (+l, d3) = d2
  (rw, d4) = d3
  (hat, d5) = d4
  (erl, erh) = d5
  give.step(ru, Ma.Op.byte{}, xr, yr, d, r, n, top, two, s, vs, cs, bank, w, xl, xh, yl, yh, Tz.byte.seen(ru, xr, yr, xl, xh, yl, yh, nax, nay, pz), rl, rh, c, m, pc, kc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hgs, hvs_d, hd, hsp, hcomp, rbx, rby, rmx, rmy, rw, +m_ws => +m2 => +x1 => +x2 => +y1 => +y2 => lw => vx => vy => Own.byte.turn(xr, yr, xl, xh, yl, yh, rl, rh, l, m, nax, nay, hat, erl, erh, m_ws, m2, x1, x2, y1, y2, lw, vx, vy), hi, hb, at)

def byte.put.of(+ru: Qr.Rule, +xr: Cd.Ref, +yr: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  xw: Nt.Wd, yw: Nt.Wd, +w: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.ScratchBounds(gs, vs, cs, d, top),
  +nax: Own.NotAny(xr), +nay: Own.NotAny(yr), +hcomp: Own.Compat(xr, yr), +rbx: Own.RefBound(xr, top), +rby: Own.RefBound(yr, top),
  rmx: RefMatch(ru, xr, n, m, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  rmy: RefMatch(ru, yr, n, m, Fr.Fp(Fr.Depth(cs), top, bank), yl, yh),
  rx: Re.Is(n, xw, xl, xh), ry: Re.Is(n, yw, yl, yh),
  hb_run: {Ck.Exp.byte.run(Qr.Rule.zo(ru), ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Give(Ma.Op.byte{}, xr, yr, d, r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io)) ->
  PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, io, most):
  (_, (_, (+his, _))) = hi
  Nv.wd.at.f(15n, Maybe<&2, Nt.Wd>, xw, x => Ck.Exp.byte.run(Qr.Rule.zo(ru), ws, pg, Some{x}, Some{yw}), _ => None{},
    x => out => Re.Is(n, x, xl, xh) -> {out == Some{w} : Maybe<&2, Nt.Wd>} -> PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, io, most),
    _ => _ => bad => K.none.some(Nt.Wd, PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, io, most), w, bad), {==},
    +b => h => got =>
      +exlo = Re.whole.lo(n, Nt.Wd.adr{b}, xl, xh, h)
      Nv.wd.at.f(Nms.n16(), Maybe<&2, Nt.Wd>, yw, y => Ck.Exp.byte.run(Qr.Rule.zo(ru), ws, pg, Some{Nt.Wd.adr{b}}, Some{y}), _ => None{},
        y => out => Re.Is(n, y, yl, yh) -> {out == Some{w} : Maybe<&2, Nt.Wd>} -> PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, io, most),
        _ => _ => bad => K.none.some(Nt.Wd, PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, io, most), w, bad), {==},
        +off => h0 => hb0 =>
          +eylo = Re.whole.lo(n, Nt.Wd.num{off}, yl, yh, h0)
          +exl = Equal.trans(U32, xl, Re.Number(n, Cd.Word32.k{U32.shln(U32.from_nat(b), 3n)}), U32.shln(U32.from_nat(b), 3n), exlo, Own.number.k(n, U32.shln(U32.from_nat(b), 3n)))
          +eyl = Equal.trans(U32, yl, Re.Number(n, Cd.Word32.k{U32.from_nat(off)}), U32.from_nat(off), eylo, Own.number.k(n, U32.from_nat(off)))
          byte.put.run(ru, xr, yr, d, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, xl, xh, yl, yh, c, m, pc, kc, acc, io, most,
            bounds, nax, nay, hcomp, rbx, rby, rmx, rmy, hi, hb, at,
            Tz.byte.decode(Qr.Rule.zo(ru), Nt.Place.of(off, b), b, off, w, xl, yl, n, ws, gs, pg, cap, oks, m, {==}, exl, eyl, hb0, his)))(ry)(got))(rx)(hb_run)

def byte.put(+ru: Qr.Rule, +xr: Cd.Ref, +yr: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xw: Nt.Wd, +yw: Nt.Wd, +w: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: St.Regs(gs),
  +hvs_d: Li.Le(Nv.Wds.length(vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +nax: Own.NotAny(xr), +nay: Own.NotAny(yr), +hcomp: Own.Compat(xr, yr), +rbx: Own.RefBound(xr, top), +rby: Own.RefBound(yr, top),
  rmx: RefMatch(ru, xr, n, m, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  rmy: RefMatch(ru, yr, n, m, Fr.Fp(Fr.Depth(cs), top, bank), yl, yh),
  rx: Re.Is(n, xw, xl, xh), ry: Re.Is(n, yw, yl, yh),
  hb_run: {Ck.Exp.byte.run(Qr.Rule.zo(ru), ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>},
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Give(Ma.Op.byte{}, xr, yr, d, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, mgs, mxs, mqs)) ->
  PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, Sp.Streams{mgs, mxs, mqs}, most):
  byte.put.of(ru, xr, yr, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, yw, w, xl, xh, yl, yh, c, m, pc, kc, acc, Sp.Streams{mgs, mxs, mqs}, most,
    (hgs, (hvs_d, (hd, hsp))), nax, nay, hcomp, rbx, rby, rmx, rmy, rx, ry, hb_run, hi, hb, at)

def OpTurn1(+ru: Qr.Rule, +o: Nt.Op, +n: Re.Nums) -> Type:
  @+xr: Cd.Ref -> @+yr: Cd.Ref -> @+xw: Nt.Wd -> @+yw: Nt.Wd -> @+w: Nt.Wd ->
  @+xl: U32 -> @+xh: U32 -> @+yl: U32 -> @+yh: U32 ->
  @+m: Mm.Buffers -> @+fp: Nat -> @+top: Nat ->
  Ln.Bools(Own.Nums.ls(n)) ->
  Own.NotAny(xr) -> Own.NotAny(yr) -> Own.Compat(xr, yr) -> Own.RefBound(xr, top) -> Own.RefBound(yr, top) ->
  RefMatch(ru, xr, n, m, fp, xl, xh) -> RefMatch(ru, yr, n, m, fp, yl, yh) ->
  Re.Is(n, xw, xl, xh) -> Re.Is(n, yw, yl, yh) ->
  {Nt.Op.run(o, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>} ->
  CalcReady(ru, Cd.Op.calc(o, xr, yr), n, m, fp, top, w)

def TestVal1(+ru: Qr.Rule, +o: Nt.Test, +n: Re.Nums) -> Type:
  @+xr: Cd.Ref -> @+yr: Cd.Ref -> @+xw: Nt.Wd -> @+yw: Nt.Wd -> @+res: Bool ->
  @+xl: U32 -> @+xh: U32 -> @+yl: U32 -> @+yh: U32 ->
  @+m: Mm.Buffers -> @+fp: Nat -> @+top: Nat ->
  Ln.Bools(Own.Nums.ls(n)) -> Own.TestOk(o, n) ->
  Own.NotAny(xr) -> Own.NotAny(yr) -> Own.Compat(xr, yr) -> Own.RefBound(xr, top) -> Own.RefBound(yr, top) ->
  RefMatch(ru, xr, n, m, fp, xl, xh) -> RefMatch(ru, yr, n, m, fp, yl, yh) ->
  Re.Is(n, xw, xl, xh) -> Re.Is(n, yw, yl, yh) ->
  {Nt.Test.run(o, xw, yw) == Some{res} : Maybe<&2, Bool>} ->
  StepsEval(ru, Cd.Test.steps(o, xr, yr), n, m, fp, top, res)

def ExpWits(+ru: Qr.Rule, e: Nt.Exp, +n: Re.Nums) -> Type:
  match e:
    case Nt.Exp.loc{_}:
      Unit
    case Nt.Exp.imm{_}:
      Unit
    case Nt.Exp.reg{_}:
      Unit
    case Nt.Exp.load{x, _}:
      ExpWits(ru, x, n)
    case Nt.Exp.field{_, x, _}:
      ExpWits(ru, x, n)
    case Nt.Exp.byte{x, y}:
      Own.PairT(ExpWits(ru, x, n), ExpWits(ru, y, n))
    case Nt.Exp.op{o, x, y}:
      Own.PairT(OpTurn1(ru, o, n), Own.PairT(ExpWits(ru, x, n), ExpWits(ru, y, n)))
    case Nt.Exp.if{o, x, y, a, b}:
      Own.PairT(TestVal1(ru, o, n), Own.PairT(Own.PairT(ExpWits(ru, x, n), ExpWits(ru, y, n)), Own.PairT(ExpWits(ru, a, n), ExpWits(ru, b, n))))

def compat.ok2(+ru: Qr.Rule, ok: Bool, +xr: Cd.Ref, +yr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +eok: {Cd.Ref.leaves(xr) == ok : Bool},
  +hy: Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(yr) == True{} : Bool}),
  rmx: RefMatch(ru, xr, n, m, fp, xl, xh), rmy: RefMatch(ru, yr, n, m, fp, yl, yh)) -> Own.Compat(xr, yr):
  match ok eok hy:
    case True{} eok0 _:
      compat.leaves.l(ru, xr, yr, n, m, fp, yl, yh, eok0, rmy)
    case False{} _ hy0:
      compat.leaves.r(ru, xr, yr, n, m, fp, xl, xh, hy0, rmx)

def move.put(+ru: Qr.Rule, +rf: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.ScratchBounds(St.State.regs(s), vs, cs, d, top),
  +nax: Own.NotAny(rf), +rbx: Own.RefBound(rf, top),
  +rmx: RefMatch(ru, rf, n, m, Fr.Fp(Fr.Depth(cs), top, bank), xl, xh),
  rw: Re.Is(n, w, xl, xh),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Give(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io)) ->
  PutRes(ru, n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r), 2n, c, m, pc, acc, io, most):
  (+hgs, (+hvs_d, (+hd, +hsp))) = bounds
  +fp = Fr.Fp(Fr.Depth(cs), top, bank)
  give.step(ru, Ma.Op.move{}, rf, Cd.Ref.any{}, d, r, n, top, two, s, vs, cs, bank, w, xl, xh, 0, 0, Qo.seen(ru, Ma.Op.move{}, rf, Cd.Ref.any{}, xl, xh, 0, 0, ({==}, {==})), xl, xh, c, m, pc, kc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hgs, hvs_d, hd, hsp, compat.any.r(ru, rf, n, m, fp, xl, xh, rmx), rbx, Unit{}, rmx, Unit{}, rw, +ws => +m2 => +x1 => +x2 => +y1 => +y2 => _ => vx => _ =>
      +eqx = Own.isval.eq(rf, xl, xh, x1, x2, nax, vx)
      +ex1 = K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, eqx)
      +ex2 = K.p2.snd({x1 == xl : U32}, {x2 == xh : U32}, eqx)
      (%ex1 : Own.GiveTurn(Ma.Op.move{}, x1, x2, y1, y2, _, xh, m2);
       %ex2 : Own.GiveTurn(Ma.Op.move{}, x1, x2, y1, y2, x1, _, m2);
       Own.give.turn.plain(Ma.Op.move{}, x1, x2, y1, y2, x1, x2, m2, ({==}, {==}), V.move(x1, x2, y1, y2, m2))), hi, hb, at)

def NeedRes(+ru: Qr.Rule, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +ew: Nt.Wd, +budget: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32) -> Data:
  +rf = Cd.Exp.ref(e, ok, t)
  +u = Cd.Exp.next(e, ok, t)
  +o = Cd.Exp.need(e, ok, t, r)
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, Mm.Buffers, m1 =>
  Sigma<&2, &2, U32, kc1 =>
  Sigma<&2, &2, U32, el =>
  Sigma<&2, &2, U32, eh =>
    K.P2(L.Le(k, budget),
      K.P2(Bl.Same3(m, m1),
        K.P2(Own.SameMem(sp, top, bank, m, m1),
          K.P2(Own.SameRegs(m, m1),
            K.P2(Own.KeepBelow(t, m, m1, fp),
              K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m1),
                K.P2(Re.Is(n, ew, el, eh),
                  K.P2(RefMatch(ru, rf, n, m1, fp, el, eh),
                    K.P2(Own.RefBound(rf, u),
                      K.P2(Own.NotAny(rf),
                        K.P2(Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool}),
                          K.P2(Li.Le(t, u),
                            K.P2(Li.Le(u, top),
                              K.P2(Li.Le(Own.Out.top(r), top),
                                K.P2(Bl.Block(Own.Out.xs(r), n, m1, Own.JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r)), kc1),
                                  Sp.At(Sure.Steps(ru, k, c, most), m1, Own.JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r)), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io))))))))))))))))>>>>>

def need.of_put.some(+ru: Qr.Rule, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, +rf: Cd.Ref,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +ew: Nt.Wd, +budget: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hvs_t: Li.Le(Nv.Wds.length(vs), t),
  +ht_top: Li.Le(t, top),
  +htop_r: Li.Le(Own.Out.top(r), top),
  +ep: {Cd.Exp.place(e, ok) == Some{rf} : Maybe<&2, Cd.Ref>},
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(r), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  pm: Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi0 =>
    K.P2(Re.Is(n, ew, lo, hi0),
      K.P2(RefMatch(ru, rf, n, m, Fr.Fp(Fr.Depth(cs), top, bank), lo, hi0),
        K.P2(Own.RefBound(rf, Nv.Wds.length(vs)),
          K.P2(Own.NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})))))>>) ->
  NeedRes(ru, e, ok, t, r, n, top, two, s, vs, cs, bank, ew, budget, c, m, pc, acc, io, most):
  (+el, p1) = pm
  (+eh, +p2) = p1
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +rew = K.p2.fst(Re.Is(n, ew, el, eh), K.P2(RefMatch(ru, rf, n, m, fp, el, eh), K.P2(Own.RefBound(rf, Nv.Wds.length(vs)), K.P2(Own.NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})))), p2)
  +p3 = K.p2.snd(Re.Is(n, ew, el, eh), K.P2(RefMatch(ru, rf, n, m, fp, el, eh), K.P2(Own.RefBound(rf, Nv.Wds.length(vs)), K.P2(Own.NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})))), p2)
  +rm = K.p2.fst(RefMatch(ru, rf, n, m, fp, el, eh), K.P2(Own.RefBound(rf, Nv.Wds.length(vs)), K.P2(Own.NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool}))), p3)
  +p4 = K.p2.snd(RefMatch(ru, rf, n, m, fp, el, eh), K.P2(Own.RefBound(rf, Nv.Wds.length(vs)), K.P2(Own.NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool}))), p3)
  +rb_vs = K.p2.fst(Own.RefBound(rf, Nv.Wds.length(vs)), K.P2(Own.NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})), p4)
  +p5 = K.p2.snd(Own.RefBound(rf, Nv.Wds.length(vs)), K.P2(Own.NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})), p4)
  +na = K.p2.fst(Own.NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool}), p5)
  +hlv = K.p2.snd(Own.NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool}), p5)
  +rb_t = Own.ref_bound.mono(rf, Nv.Wds.length(vs), t, hvs_t, rb_vs)
  +ej = Own.jump.refl(pc, Cd.Out.count(r))
  +erf : {Cd.Exp.ref(e, ok, t) == rf : Cd.Ref} = (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(e, ok), Some{rf}, ep) : {Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}) == rf : Cd.Ref}; {==})
  +eu : {Cd.Exp.next(e, ok, t) == t : Nat} = (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(e, ok), Some{rf}, ep) : {Bool.pick(Nat, Maybe.is_some(&2, Cd.Ref, _), t, 1n+t) == t : Nat}; {==})
  +eo : {Cd.Exp.need(e, ok, t, r) == r : Cd.Out} = (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(e, ok), Some{rf}, ep) : {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), r, Cd.Exp.put(e, t, t, r)) == r : Cd.Out}; {==})
  +erf_s = Equal.sym(Cd.Ref, Cd.Exp.ref(e, ok, t), rf, erf)
  +eu_s = Equal.sym(Nat, Cd.Exp.next(e, ok, t), t, eu)
  +eo_s = Equal.sym(Cd.Out, Cd.Exp.need(e, ok, t, r), r, eo)
  (0n, (m, (kc, (el, (eh,
    (K.le.of_zero(budget), ({==}, (Own.same_mem.refl(sp, top, bank, m), (Own.same_regs.refl(m), (Own.keep.refl(t, m, fp), (hi, (rew,
      ((%erf_s : RefMatch(ru, _, n, m, fp, el, eh); rm),
       ((%erf_s : Own.RefBound(_, Cd.Exp.next(e, ok, t)); %eu_s : Own.RefBound(rf, _); rb_t),
        ((%erf_s : Own.NotAny(_); na),
         ((%erf_s : Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(_) == True{} : Bool}); hlv),
          ((%eu_s : Li.Le(t, _); K.le.refl(t)),
           ((%eu_s : Li.Le(_, top); ht_top),
            (htop_r,
             ((%eo_s : Bl.Block(Own.Out.xs(r), n, m, Own.JumpTarget(pc, Cd.Out.count(_), Cd.Out.count(r)), kc);
               %Equal.sym(U32, Own.JumpTarget(pc, Cd.Out.count(r), Cd.Out.count(r)), pc, ej) : Bl.Block(Own.Out.xs(r), n, m, _, kc); hb),
              (%eo_s : Sp.At(c, m, Own.JumpTarget(pc, Cd.Out.count(_), Cd.Out.count(r)), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io);
               %Equal.sym(U32, Own.JumpTarget(pc, Cd.Out.count(r), Cd.Out.count(r)), pc, ej) : Sp.At(c, m, _, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io); at)))))))))))))))))))))

def need.of_put.none.pack(+ru: Qr.Rule, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +ew: Nt.Wd, +budget: Nat, +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +kc1: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, budget), +s3: Bl.Same3(m, m1), +s1: Own.SameMem(Fr.Depth(cs), top, bank, m, m1), +sr: Own.SameRegs(m, m1),
  +kb: Own.KeepBelow(t, m, m1, Fr.Fp(Fr.Depth(cs), top, bank)),
  +ht1: Li.Le(1n+t, top), +htop_r: Li.Le(Own.Out.top(r), top),
  +ep: {Cd.Exp.place(e, ok) == None{} : Maybe<&2, Cd.Ref>},
  hi1: Sp.Inv(n, top, two, s, vs, cs, bank, m1),
  hbr1: Bl.Block(Own.Out.xs(r), n, m1, Own.JumpTarget(pc, Cd.Out.count(Cd.Exp.put(e, t, t, r)), Cd.Out.count(r)), kc1),
  at1: Sp.InFrame(Sure.Steps(ru, k, c, most), m1, Own.JumpTarget(pc, Cd.Out.count(Cd.Exp.put(e, t, t, r)), Cd.Out.count(r)), Fr.Depth(cs), top, bank, two, acc, io),
  hhas: St.Has(n, ew, m1, 0, Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank)))) ->
  NeedRes(ru, e, ok, t, r, n, top, two, s, vs, cs, bank, ew, budget, c, m, pc, acc, io, most):
  (+el, h1) = hhas
  (+eh, +h2) = h1
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +rew = K.p2.fst(Re.Is(n, ew, el, eh), W.Holds(m1, 0, St.At(Nat.add(t, fp)), el, eh), h2)
  +hholds = K.p2.snd(Re.Is(n, ew, el, eh), W.Holds(m1, 0, St.At(Nat.add(t, fp)), el, eh), h2)
  +erf : {Cd.Exp.ref(e, ok, t) == Cd.Ref.local{t} : Cd.Ref} = (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(e, ok), None{}, ep) : {Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}) == Cd.Ref.local{t} : Cd.Ref}; {==})
  +eu : {Cd.Exp.next(e, ok, t) == 1n+t : Nat} = (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(e, ok), None{}, ep) : {Bool.pick(Nat, Maybe.is_some(&2, Cd.Ref, _), t, 1n+t) == 1n+t : Nat}; {==})
  +eo : {Cd.Exp.need(e, ok, t, r) == Cd.Exp.put(e, t, t, r) : Cd.Out} = (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(e, ok), None{}, ep) : {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), r, Cd.Exp.put(e, t, t, r)) == Cd.Exp.put(e, t, t, r) : Cd.Out}; {==})
  +erf_s = Equal.sym(Cd.Ref, Cd.Exp.ref(e, ok, t), Cd.Ref.local{t}, erf)
  +eu_s = Equal.sym(Nat, Cd.Exp.next(e, ok, t), 1n+t, eu)
  +eo_s = Equal.sym(Cd.Out, Cd.Exp.need(e, ok, t, r), Cd.Exp.put(e, t, t, r), eo)
  (k, (m1, (kc1, (el, (eh,
    (hk, (s3, (s1, (sr, (kb, (hi1, (rew,
      ((%erf_s : RefMatch(ru, _, n, m1, fp, el, eh); hholds),
       ((%erf_s : Own.RefBound(_, Cd.Exp.next(e, ok, t)); %eu_s : Own.RefBound(Cd.Ref.local{t}, _); K.le.refl(1n+t)),
        ((%erf_s : Own.NotAny(_); Unit{}),
         ((%erf_s : Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(_) == True{} : Bool}); Own.pick.leaves.true(ok, Cd.Ref.local{t}, {==})),
          ((%eu_s : Li.Le(t, _); Li.le([t], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==})),
           ((%eu_s : Li.Le(_, top); ht1),
            (htop_r,
             ((%eo_s : Bl.Block(Own.Out.xs(r), n, m1, Own.JumpTarget(pc, Cd.Out.count(_), Cd.Out.count(r)), kc1); hbr1),
              (%eo_s : Sp.At(Sure.Steps(ru, k, c, most), m1, Own.JumpTarget(pc, Cd.Out.count(_), Cd.Out.count(r)), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io); at1)))))))))))))))))))))

def need.of_put.none(+ru: Qr.Rule, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +ew: Nt.Wd, +budget: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +htop_p: Li.Le(Own.Out.top(Cd.Exp.put(e, t, t, r)), top),
  +ep: {Cd.Exp.place(e, ok) == None{} : Maybe<&2, Cd.Ref>},
  pr: PutRes(ru, n, top, two, s, vs, cs, bank, ew, t, t, r, Cd.Exp.put(e, t, t, r), budget, c, m, pc, acc, io, most)) ->
  NeedRes(ru, e, ok, t, r, n, top, two, s, vs, cs, bank, ew, budget, c, m, pc, acc, io, most):
  (+k, q1) = pr
  (+m1, q2) = q1
  (+kc1, q3) = q2
  (+hk, q4) = q3
  (s3, q5) = q4
  (s1, q6) = q5
  (sr, q7) = q6
  (ko, q8) = q7
  (hi1, q9) = q8
  (hhas, q10) = q9
  (hbr1, at1) = q10
  +fp = Fr.Fp(Fr.Depth(cs), top, bank)
  +ot = Own.out.top.exp(e, t, t, r)
  +ht1 = K.le.trans(1n+t, Own.Out.top(Cd.Exp.put(e, t, t, r)), top, K.p2.fst(Li.Le(1n+t, Own.Out.top(Cd.Exp.put(e, t, t, r))), Li.Le(Own.Out.top(r), Own.Out.top(Cd.Exp.put(e, t, t, r))), ot), htop_p)
  +htop_r = K.le.trans(Own.Out.top(r), Own.Out.top(Cd.Exp.put(e, t, t, r)), top, K.p2.snd(Li.Le(1n+t, Own.Out.top(Cd.Exp.put(e, t, t, r))), Li.Le(Own.Out.top(r), Own.Out.top(Cd.Exp.put(e, t, t, r))), ot), htop_p)
  need.of_put.none.pack(ru, e, ok, t, r, n, top, two, s, vs, cs, bank, ew, budget, c, k, m, m1, pc, kc1, acc, io, most,
    hk, s3, s1, sr, Own.keep.other.to.below(t, t, m, m1, fp, K.le.refl(t), ko), ht1, htop_r, ep, hi1, hbr1, at1, hhas)

def need.of_put.go(+ru: Qr.Rule, mp: Maybe<&2, Cd.Ref>, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +ew: Nt.Wd, +budget: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(gs),
  +hvs_t: Li.Le(Nv.Wds.length(vs), t),
  +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Own.Out.top(Cd.Exp.need(e, ok, t, r)), top),
  +hok: Own.ExpOk(e, n),
  +ev: {Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws, gs, pg) == Some{ew} : Maybe<&2, Nt.Wd>},
  +ep: {Cd.Exp.place(e, ok) == mp : Maybe<&2, Cd.Ref>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Exp.need(e, ok, t, r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fput: {Cd.Exp.place(e, ok) == None{} : Maybe<&2, Cd.Ref>} ->
    Li.Le(Own.Out.top(Cd.Exp.put(e, t, t, r)), top) ->
    Bl.Block(Own.Out.xs(Cd.Exp.put(e, t, t, r)), n, m, pc, kc) ->
    PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, ew, t, t, r, Cd.Exp.put(e, t, t, r), budget, c, m, pc, acc, io, most)) ->
  NeedRes(ru, e, ok, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, ew, budget, c, m, pc, acc, io, most):
  match mp ep:
    case Some{+rf} ep0:
      +eo : {Cd.Exp.need(e, ok, t, r) == r : Cd.Out} = (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(e, ok), Some{rf}, ep0) : {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), r, Cd.Exp.put(e, t, t, r)) == r : Cd.Out}; {==})
      +htop_r : Li.Le(Own.Out.top(r), top) = (%eo : Li.Le(Own.Out.top(_), top); htop_o)
      +hbr : Bl.Block(Own.Out.xs(r), n, m, pc, kc) = (%eo : Bl.Block(Own.Out.xs(_), n, m, pc, kc); hb)
      need.of_put.some(ru, e, ok, t, r, rf, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, ew, budget, c, m, pc, kc, acc, io, most,
        hvs_t, ht_top, htop_r, ep0, hi, hbr, at,
        exp.place.match(ru, e, ok, rf, ew, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, m, hgs, hok, ep0, ev, hi))
    case None{} ep0:
      +eo : {Cd.Exp.need(e, ok, t, r) == Cd.Exp.put(e, t, t, r) : Cd.Out} = (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(e, ok), None{}, ep0) : {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), r, Cd.Exp.put(e, t, t, r)) == Cd.Exp.put(e, t, t, r) : Cd.Out}; {==})
      +htop_p : Li.Le(Own.Out.top(Cd.Exp.put(e, t, t, r)), top) = (%eo : Li.Le(Own.Out.top(_), top); htop_o)
      +hbp : Bl.Block(Own.Out.xs(Cd.Exp.put(e, t, t, r)), n, m, pc, kc) = (%eo : Bl.Block(Own.Out.xs(_), n, m, pc, kc); hb)
      need.of_put.none(ru, e, ok, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, ew, budget, c, m, pc, acc, io, most,
        htop_p, ep0, fput(ep0)(htop_p)(hbp))

def need.of_put(+ru: Qr.Rule, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +ew: Nt.Wd, +budget: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(gs),
  +hvs_t: Li.Le(Nv.Wds.length(vs), t),
  +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Own.Out.top(Cd.Exp.need(e, ok, t, r)), top),
  +hok: Own.ExpOk(e, n),
  +ev: {Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws, gs, pg) == Some{ew} : Maybe<&2, Nt.Wd>},
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Exp.need(e, ok, t, r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fput: {Cd.Exp.place(e, ok) == None{} : Maybe<&2, Cd.Ref>} ->
    Li.Le(Own.Out.top(Cd.Exp.put(e, t, t, r)), top) ->
    Bl.Block(Own.Out.xs(Cd.Exp.put(e, t, t, r)), n, m, pc, kc) ->
    PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, ew, t, t, r, Cd.Exp.put(e, t, t, r), budget, c, m, pc, acc, io, most)) ->
  NeedRes(ru, e, ok, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, ew, budget, c, m, pc, acc, io, most):
  need.of_put.go(ru, Cd.Exp.place(e, ok), e, ok, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, ew, budget, c, m, pc, kc, acc, io, most,
    hgs, hvs_t, ht_top, htop_o, hok, ev, {==}, hi, hb, at, fput)

def need.seq.put(+ru: Qr.Rule, +e: Nt.Exp, +ok: Bool, +t: Nat, +t_out: Nat, +d: Nat, +p: Cd.Out, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +ew: Nt.Wd, +w: Nt.Wd, +b1: Nat, +b2: Nat,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hle_out: Li.Le(t_out, t),
  nr: NeedRes(ru, e, ok, t, p, n, top, two, s, vs, cs, bank, ew, b1, c, m, pc, acc, io, most),
  f2: @+k1: Nat -> @+m1: Mm.Buffers -> @+kc1: U32 -> @+el: U32 -> @+eh: U32 ->
    Bl.Same3(m, m1) -> Own.Same1(m, m1) -> Own.SameRegs(m, m1) ->
    Own.KeepBelow(t, m, m1, Fr.Fp(Fr.Depth(cs), top, bank)) ->
    Sp.Inv(n, top, two, s, vs, cs, bank, m1) ->
    Re.Is(n, ew, el, eh) ->
    RefMatch(ru, Cd.Exp.ref(e, ok, t), n, m1, Fr.Fp(Fr.Depth(cs), top, bank), el, eh) ->
    Own.RefBound(Cd.Exp.ref(e, ok, t), Cd.Exp.next(e, ok, t)) ->
    Own.NotAny(Cd.Exp.ref(e, ok, t)) ->
    Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(Cd.Exp.ref(e, ok, t)) == True{} : Bool}) ->
    Li.Le(t, Cd.Exp.next(e, ok, t)) ->
    Li.Le(Cd.Exp.next(e, ok, t), top) ->
    Li.Le(Own.Out.top(p), top) ->
    Bl.Block(Own.Out.xs(p), n, m1, Own.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, ok, t, p)), Cd.Out.count(p)), kc1) ->
    Sp.InFrame(Sure.Steps(ru, k1, c, most), m1, Own.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, ok, t, p)), Cd.Out.count(p)), Fr.Depth(cs), top, bank, two, acc, io) ->
    PutRes(ru, n, top, two, s, vs, cs, bank, w, d, t_out, r, p, b2, Sure.Steps(ru, k1, c, most), m1, Own.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, ok, t, p)), Cd.Out.count(p)), acc, io, most)) ->
  PutRes(ru, n, top, two, s, vs, cs, bank, w, d, t_out, r, Cd.Exp.need(e, ok, t, p), Nat.add(b1, b2), c, m, pc, acc, io, most):
  (+k1, n1) = nr
  (+m1, n2) = n1
  (+kc1, n3) = n2
  (+el, n4) = n3
  (+eh, n5) = n4
  (+hk1, n6) = n5
  (+s3_1, n7) = n6
  (+s1_1, n8) = n7
  (+sr_1, n9) = n8
  (+kb_1, n10) = n9
  (hi1, n11) = n10
  (rew, n12) = n11
  (rm, n13) = n12
  (rb, n14) = n13
  (na, n15) = n14
  (hlv, n16) = n15
  (htu, n17) = n16
  (hutop, n18) = n17
  (htop_p, n19) = n18
  (hbp1, at1) = n19
  +fp = Fr.Fp(Fr.Depth(cs), top, bank)
  +ko1 = Own.keep.below.to.other(t_out, d, m, m1, fp, Own.keep.below.mono(t_out, t, m, m1, fp, hle_out, kb_1))
  put_exact.seq.put.of(ru, n, top, two, s, vs, cs, bank, w, d, t_out, p, r, Cd.Exp.need(e, ok, t, p), b1, b2, c, k1, m, m1, pc, acc, io, most,
    hk1, s3_1, s1_1, sr_1, ko1,
    f2(k1)(m1)(kc1)(el)(eh)(s3_1)(Own.same_mem.s1(Fr.Depth(cs), top, bank, m, m1, s1_1))(sr_1)(kb_1)(hi1)(rew)(rm)(rb)(na)(hlv)(htu)(hutop)(htop_p)(hbp1)(at1))

def exp.load.some(+ru: Qr.Rule, mw: Maybe<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +pg: Nat, +i: Nat, +w: Nt.Wd,
  h: {Ck.Exp.load.run(Qr.Rule.zo(ru), ws, pg, mw, i) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Sigma<&2, &2, Nt.Wd, xw => K.P2({mw == Some{xw} : Maybe<&2, Nt.Wd>}, {Ck.Mem.load(Qr.Rule.zo(ru), ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>})>:
  match mw h:
    case Some{+xw} h0: (xw, ({==}, h0))
    case None{} h0: K.none.some(Nt.Wd, Sigma<&2, &2, Nt.Wd, xw => K.P2({None{} == Some{xw} : Maybe<&2, Nt.Wd>}, {Ck.Mem.load(Qr.Rule.zo(ru), ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>})>, w, h0)

def exp.field.some(+ru: Qr.Rule, mw: Maybe<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +pg: Nat, +k: Re.Bs(), +i: Nat, +w: Nt.Wd,
  h: {Ck.Exp.field.run(Qr.Rule.zo(ru), ws, pg, k, mw, i) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Sigma<&2, &2, Nt.Wd, xw => K.P2({mw == Some{xw} : Maybe<&2, Nt.Wd>}, {Ck.Exp.field.run(Qr.Rule.zo(ru), ws, pg, k, Some{xw}, i) == Some{w} : Maybe<&2, Nt.Wd>})>:
  match mw h:
    case Some{+xw} h0: (xw, ({==}, h0))
    case None{} h0: K.none.some(Nt.Wd, Sigma<&2, &2, Nt.Wd, xw => K.P2({None{} == Some{xw} : Maybe<&2, Nt.Wd>}, {Ck.Exp.field.run(Qr.Rule.zo(ru), ws, pg, k, Some{xw}, i) == Some{w} : Maybe<&2, Nt.Wd>})>, w, h0)

def byte.run.none(+ru: Qr.Rule, xw: Nt.Wd, +ws: List<&2, Nt.Wd>, +pg: Nat) -> {Ck.Exp.byte.run(Qr.Rule.zo(ru), ws, pg, Some{xw}, None{}) == None{} : Maybe<&2, Nt.Wd>}:
  Nv.wd.eq(Maybe<&2, Nt.Wd>, xw, x => Ck.Exp.byte.run(Qr.Rule.zo(ru), ws, pg, Some{x}, None{}), _ => None{}, {==})

def exp.byte.some(+ru: Qr.Rule, mx: Maybe<&2, Nt.Wd>, my: Maybe<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  h: {Ck.Exp.byte.run(Qr.Rule.zo(ru), ws, pg, mx, my) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Sigma<&2, &2, Nt.Wd, xw => Sigma<&2, &2, Nt.Wd, yw =>
    K.P2({mx == Some{xw} : Maybe<&2, Nt.Wd>}, K.P2({my == Some{yw} : Maybe<&2, Nt.Wd>}, {Ck.Exp.byte.run(Qr.Rule.zo(ru), ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>}))>>:
  match mx my h:
    case Some{+xw} Some{+yw} h0: (xw, (yw, ({==}, ({==}, h0))))
    case Some{+xw} None{} h0:
      K.none.some(Nt.Wd, Sigma<&2, &2, Nt.Wd, xw0 => Sigma<&2, &2, Nt.Wd, yw0 => K.P2({Some{xw} == Some{xw0} : Maybe<&2, Nt.Wd>}, K.P2({None{} == Some{yw0} : Maybe<&2, Nt.Wd>}, {Ck.Exp.byte.run(Qr.Rule.zo(ru), ws, pg, Some{xw0}, Some{yw0}) == Some{w} : Maybe<&2, Nt.Wd>}))>>, w,
        Equal.trans(Maybe<&2, Nt.Wd>, None{}, Ck.Exp.byte.run(Qr.Rule.zo(ru), ws, pg, Some{xw}, None{}), Some{w}, Equal.sym(Maybe<&2, Nt.Wd>, Ck.Exp.byte.run(Qr.Rule.zo(ru), ws, pg, Some{xw}, None{}), None{}, byte.run.none(ru, xw, ws, pg)), h0))
    case None{} _ h0: K.none.some(Nt.Wd, Sigma<&2, &2, Nt.Wd, xw0 => Sigma<&2, &2, Nt.Wd, yw0 => K.P2({None{} == Some{xw0} : Maybe<&2, Nt.Wd>}, K.P2({my == Some{yw0} : Maybe<&2, Nt.Wd>}, {Ck.Exp.byte.run(Qr.Rule.zo(ru), ws, pg, Some{xw0}, Some{yw0}) == Some{w} : Maybe<&2, Nt.Wd>}))>>, w, h0)

def exp.put.place_move(+ru: Qr.Rule, +rf: Cd.Ref, +d: Nat, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(St.State.regs(s)),
  +hvs_d: Li.Le(Nv.Wds.length(vs), d),
  +ht_top: Li.Le(t, top),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Give(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  pm: Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi0 =>
    K.P2(Re.Is(n, w, lo, hi0),
      K.P2(RefMatch(ru, rf, n, m, Fr.Fp(Fr.Depth(cs), top, bank), lo, hi0),
        K.P2(Own.RefBound(rf, Nv.Wds.length(vs)),
          K.P2(Own.NotAny(rf), Unit))))>>) ->
  PutRes(ru, n, top, two, s, vs, cs, bank, w, d, t, r, Cd.Give(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r), 2n, c, m, pc, acc, io, most):
  (+xl, p1) = pm
  (+xh, +p2) = p1
  +fp = Fr.Fp(Fr.Depth(cs), top, bank)
  +rw = K.p2.fst(Re.Is(n, w, xl, xh), K.P2(RefMatch(ru, rf, n, m, fp, xl, xh), K.P2(Own.RefBound(rf, Nv.Wds.length(vs)), K.P2(Own.NotAny(rf), Unit))), p2)
  +p3 = K.p2.snd(Re.Is(n, w, xl, xh), K.P2(RefMatch(ru, rf, n, m, fp, xl, xh), K.P2(Own.RefBound(rf, Nv.Wds.length(vs)), K.P2(Own.NotAny(rf), Unit))), p2)
  +rmx = K.p2.fst(RefMatch(ru, rf, n, m, fp, xl, xh), K.P2(Own.RefBound(rf, Nv.Wds.length(vs)), K.P2(Own.NotAny(rf), Unit)), p3)
  +p4 = K.p2.snd(RefMatch(ru, rf, n, m, fp, xl, xh), K.P2(Own.RefBound(rf, Nv.Wds.length(vs)), K.P2(Own.NotAny(rf), Unit)), p3)
  +rb_vs = K.p2.fst(Own.RefBound(rf, Nv.Wds.length(vs)), K.P2(Own.NotAny(rf), Unit), p4)
  +p5 = K.p2.snd(Own.RefBound(rf, Nv.Wds.length(vs)), K.P2(Own.NotAny(rf), Unit), p4)
  +nax = K.p2.fst(Own.NotAny(rf), Unit, p5)
  +hvs_top = Li.le([Nv.Wds.length(vs), d, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hvs_d, (hd, Unit{})), {==})
  +rbx = Own.ref_bound.mono(rf, Nv.Wds.length(vs), top, hvs_top, rb_vs)
  put.narrow(ru, n, top, two, s, vs, cs, bank, w, d, t, top, r, Cd.Give(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r), 2n, c, m, pc, acc, io, most, ht_top,
    move.put(ru, rf, d, r, n, top, two, s, vs, cs, bank, w, xl, xh, c, m, pc, kc, acc, io, most, (hgs, (hvs_d, (hd, hsp))), nax, rbx, rmx, rw, hi, hb, at))

def exp.put.load.need(+ru: Qr.Rule, +x: Nt.Exp, +i: Nat, +d: Nat, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(gs),
  +hvs_d: Li.Le(Nv.Wds.length(vs), d),
  +hvs_t: Li.Le(Nv.Wds.length(vs), t),
  +ht_top: Li.Le(t, top),
  +hd: Li.Le(1n+d, top),
  +htop_n: Li.Le(Own.Out.top(Cd.Exp.need(x, False{}, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r))), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hok: Own.ExpOk(x, n),
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Exp.need(x, False{}, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r))), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  frec: @+xw: Nt.Wd -> {Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    Li.Le(Own.Out.top(Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r))), top) ->
    Bl.Block(Own.Out.xs(Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r))), n, m, pc, kc) ->
    PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xw, t, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r), Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r)), Own.Exp.budget(x), c, m, pc, acc, io, most),
  sx: Sigma<&2, &2, Nt.Wd, xw => K.P2({Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Ck.Mem.load(Qr.Rule.zo(ru), ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>})>) ->
  PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.need(x, False{}, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r)), Nat.add(Own.Exp.budget(x), 2n), c, m, pc, acc, io, most):
  (+xw, +sx1) = sx
  +evx = K.p2.fst({Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Ck.Mem.load(Qr.Rule.zo(ru), ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>}, sx1)
  +hl = K.p2.snd({Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Ck.Mem.load(Qr.Rule.zo(ru), ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>}, sx1)
  +ld = Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r)
  +nr = need.of_put(ru, x, False{}, t, ld, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, Own.Exp.budget(x), c, m, pc, kc, acc, io, most,
    hgs, hvs_t, ht_top, htop_n, hok, evx, hi, hb, at, _ => htop_p => hbp => frec(xw)(evx)(htop_p)(hbp))
  need.seq.put(ru, x, False{}, t, t, d, ld, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xw, w, Own.Exp.budget(x), 2n, c, m, pc, acc, io, most, K.le.refl(t), nr,
    +k1 => +m1 => +kc1 => +xl => +xh => _ => _ => _ => _ => hi1 => rx => rmx => rbx => nax => _ => _ => hutop => _ => hbp1 => at1 =>
      put.narrow(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, top, r, ld, 2n, Sure.Steps(ru, k1, c, most), m1, Own.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, False{}, t, ld)), Cd.Out.count(ld)), acc, io, most, ht_top,
        load.put(ru, Cd.Exp.ref(x, False{}, t), i, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, w, xl, xh, Sure.Steps(ru, k1, c, most), m1, Own.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, False{}, t, ld)), Cd.Out.count(ld)), kc1, acc, io, most,
          (hgs, (hvs_d, (hd, hsp))), nax, Own.ref_bound.mono(Cd.Exp.ref(x, False{}, t), Cd.Exp.next(x, False{}, t), top, hutop, rbx), rmx, rx, hl, hi1, hbp1, at1)))

def exp.put.load.case(+ru: Qr.Rule, mp: Maybe<&2, Cd.Ref>, +x: Nt.Exp, +i: Nat, +d: Nat, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(gs),
  +hvs_d: Li.Le(Nv.Wds.length(vs), d),
  +hvs_t: Li.Le(Nv.Wds.length(vs), t),
  +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Own.Out.top(Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r)), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hok: Own.ExpOk(x, n),
  +ev: {Ck.Exp.load.run(Qr.Rule.zo(ru), ws, pg, Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg), i) == Some{w} : Maybe<&2, Nt.Wd>},
  +ep: {Cd.Exp.place(Nt.Exp.load{x, i}, True{}) == mp : Maybe<&2, Cd.Ref>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  frec: @+xw: Nt.Wd -> {Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    Li.Le(Own.Out.top(Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r))), top) ->
    Bl.Block(Own.Out.xs(Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r))), n, m, pc, kc) ->
    PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xw, t, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r), Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r)), Own.Exp.budget(x), c, m, pc, acc, io, most)) ->
  PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r), Nat.add(Own.Exp.budget(x), 2n), c, m, pc, acc, io, most):
  match mp ep:
    case Some{+rf} ep0:
      +eo : {Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r) == Cd.Give(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r) : Cd.Out} =
        (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(Nt.Exp.load{x, i}, True{}), Some{rf}, ep0) :
          {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), Cd.Give(Ma.Op.move{}, Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}), Cd.Ref.any{}, d, r),
            Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r), Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r)))) ==
           Cd.Give(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r) : Cd.Out}; {==})
      +hd = K.le.trans(1n+d, Own.Out.top(Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r)), top,
        K.p2.fst(Li.Le(1n+d, Own.Out.top(Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r))), Li.Le(Own.Out.top(r), Own.Out.top(Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r))), Own.out.top.exp(Nt.Exp.load{x, i}, d, t, r)), htop_o)
      +hb0 : Bl.Block(Own.Out.xs(Cd.Give(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r)), n, m, pc, kc) = (%eo : Bl.Block(Own.Out.xs(_), n, m, pc, kc); hb)
      +res2 = exp.put.place_move(ru, rf, d, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, c, m, pc, kc, acc, io, most,
        hgs, hvs_d, ht_top, hd, hsp, hi, hb0, at,
        exp.place.match(ru, Nt.Exp.load{x, i}, True{}, rf, w, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, m, hgs, hok, ep0, ev, hi))
      %Equal.sym(Cd.Out, Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r), Cd.Give(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r), eo) :
        PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, _, Nat.add(Own.Exp.budget(x), 2n), c, m, pc, acc, io, most)
      put.weaken(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Give(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r), 2n, Nat.add(Own.Exp.budget(x), 2n), c, m, pc, acc, io, most,
        Li.le([Own.Exp.budget(x)], [], Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Unit{}, {==}), res2)
    case None{} ep0:
      +ld = Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r)
      +eo : {Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r) == Cd.Exp.need(x, False{}, t, ld) : Cd.Out} =
        Equal.trans(Cd.Out, Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r),
          Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), ld, Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r))),
          Cd.Exp.need(x, False{}, t, ld),
          (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(Nt.Exp.load{x, i}, True{}), None{}, ep0) :
            {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), Cd.Give(Ma.Op.move{}, Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}), Cd.Ref.any{}, d, r),
              Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), ld, Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r)))) ==
             Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), ld, Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r))) : Cd.Out}; {==}),
          Own.load.need.eq(Cd.Exp.place(x, False{}), x, i, d, t, r, {==}))
      +hd = K.le.trans(1n+d, Own.Out.top(Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r)), top,
        K.p2.fst(Li.Le(1n+d, Own.Out.top(Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r))), Li.Le(Own.Out.top(r), Own.Out.top(Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r))), Own.out.top.exp(Nt.Exp.load{x, i}, d, t, r)), htop_o)
      +htop_n : Li.Le(Own.Out.top(Cd.Exp.need(x, False{}, t, ld)), top) = (%eo : Li.Le(Own.Out.top(_), top); htop_o)
      +hbn : Bl.Block(Own.Out.xs(Cd.Exp.need(x, False{}, t, ld)), n, m, pc, kc) = (%eo : Bl.Block(Own.Out.xs(_), n, m, pc, kc); hb)
      %Equal.sym(Cd.Out, Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r), Cd.Exp.need(x, False{}, t, ld), eo) :
        PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, _, Nat.add(Own.Exp.budget(x), 2n), c, m, pc, acc, io, most)
      exp.put.load.need(ru, x, i, d, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, c, m, pc, kc, acc, io, most,
        hgs, hvs_d, hvs_t, ht_top, hd, htop_n, hsp, hok, hi, hbn, at, frec,
        exp.load.some(ru, Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg), ws, pg, i, w, ev))

def exp.put.field.of(+ru: Qr.Rule, +k: Re.Bs(), +x: Nt.Exp, +i: Nat, +d: Nat, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(gs),
  +hvs_d: Li.Le(Nv.Wds.length(vs), d),
  +hvs_t: Li.Le(Nv.Wds.length(vs), t),
  +ht_top: Li.Le(t, top),
  +hd: Li.Le(1n+d, top),
  +htop_o: Li.Le(Own.Out.top(Cd.Exp.need(x, False{}, t, Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r))), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hbool: Ln.Bools(Own.Nums.ls(n)),
  +hok: Own.ExpOk(x, n),
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Exp.need(x, False{}, t, Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r))), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  frec: @+xw: Nt.Wd -> {Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    Li.Le(Own.Out.top(Cd.Exp.put(x, t, t, Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r))), top) ->
    Bl.Block(Own.Out.xs(Cd.Exp.put(x, t, t, Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r))), n, m, pc, kc) ->
    PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xw, t, t, Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r), Cd.Exp.put(x, t, t, Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r)), Own.Exp.budget(x), c, m, pc, acc, io, most),
  sx: Sigma<&2, &2, Nt.Wd, xw => K.P2({Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Ck.Exp.field.run(Qr.Rule.zo(ru), ws, pg, k, Some{xw}, i) == Some{w} : Maybe<&2, Nt.Wd>})>) ->
  PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.need(x, False{}, t, Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r)), Nat.add(Own.Exp.budget(x), 6n), c, m, pc, acc, io, most):
  (+xw, +sx1) = sx
  +evx = K.p2.fst({Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Ck.Exp.field.run(Qr.Rule.zo(ru), ws, pg, k, Some{xw}, i) == Some{w} : Maybe<&2, Nt.Wd>}, sx1)
  +hf = K.p2.snd({Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Ck.Exp.field.run(Qr.Rule.zo(ru), ws, pg, k, Some{xw}, i) == Some{w} : Maybe<&2, Nt.Wd>}, sx1)
  +fld = Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r)
  +nr = need.of_put(ru, x, False{}, t, fld, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, Own.Exp.budget(x), c, m, pc, kc, acc, io, most,
    hgs, hvs_t, ht_top, htop_o, hok, evx, hi, hb, at, _ => htop_p => hbp => frec(xw)(evx)(htop_p)(hbp))
  need.seq.put(ru, x, False{}, t, t, d, fld, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xw, w, Own.Exp.budget(x), 6n, c, m, pc, acc, io, most, K.le.refl(t), nr,
    +k1 => +m1 => +kc1 => +xl => +xh => _ => _ => _ => _ => hi1 => rx => rmx => rbx => nax => _ => _ => hutop => _ => hbp1 => at1 =>
      put.narrow(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, top, r, fld, 6n, Sure.Steps(ru, k1, c, most), m1, Own.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, False{}, t, fld)), Cd.Out.count(fld)), acc, io, most, ht_top,
        field.put(ru, k, i, Cd.Exp.ref(x, False{}, t), d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, w, xl, xh, Sure.Steps(ru, k1, c, most), m1, Own.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, False{}, t, fld)), Cd.Out.count(fld)), kc1, acc, io, most,
          (hgs, (hvs_d, (hd, hsp))), hbool, nax, Own.ref_bound.mono(Cd.Exp.ref(x, False{}, t), Cd.Exp.next(x, False{}, t), top, hutop, rbx), rmx, rx, hf, hi1, hbp1, at1)))

def exp.put.byte.of(+ru: Qr.Rule, +x: Nt.Exp, +y: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(gs),
  +hvs_d: Li.Le(Nv.Wds.length(vs), d),
  +hvs_t: Li.Le(Nv.Wds.length(vs), t),
  +ht_top: Li.Le(t, top),
  +hd: Li.Le(1n+d, top),
  +htop_o: Li.Le(Own.Out.top(Cd.Exp.put(Nt.Exp.byte{x, y}, d, t, r)), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hokx: Own.ExpOk(x, n), +hoky: Own.ExpOk(y, n),
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Exp.put(Nt.Exp.byte{x, y}, d, t, r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fx: @+xw: Nt.Wd -> {Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    Li.Le(Own.Out.top(Cd.Exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), d, r)))), top) ->
    Bl.Block(Own.Out.xs(Cd.Exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), d, r)))), n, m, pc, kc) ->
    PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xw, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), d, r)), Cd.Exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), d, r))), Own.Exp.budget(x), c, m, pc, acc, io, most),
  fy: @+yw: Nt.Wd -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    {Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>} ->
    Li.Le(Nv.Wds.length(vs), Cd.Exp.next(x, True{}, t)) ->
    Li.Le(Cd.Exp.next(x, True{}, t), top) ->
    Li.Le(Own.Out.top(Cd.Exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), d, r))), top) ->
    Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m1) ->
    Bl.Block(Own.Out.xs(Cd.Exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), d, r))), n, m1, pc1, kc1) ->
    Sp.InFrame(Sure.Steps(ru, k1, c, most), m1, pc1, Fr.Depth(cs), top, bank, two, acc, io) ->
    PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, yw, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), d, r), Cd.Exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), d, r)), Own.Exp.budget(y), Sure.Steps(ru, k1, c, most), m1, pc1, acc, io, most),
  sxy: Sigma<&2, &2, Nt.Wd, xw => Sigma<&2, &2, Nt.Wd, yw =>
    K.P2({Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, K.P2({Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Ck.Exp.byte.run(Qr.Rule.zo(ru), ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>}))>>) ->
  PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.byte{x, y}, d, t, r), Nat.add(Own.Exp.budget(x), Nat.add(Own.Exp.budget(y), 2n)), c, m, pc, acc, io, most):
  (+xw, s1) = sxy
  (+yw, +s2) = s1
  +fp = Fr.Fp(Fr.Depth(cs), top, bank)
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +xr = Cd.Exp.ref(x, True{}, t)
  +yr = Cd.Exp.ref(y, ok, u)
  +o0 = Cd.Give(Ma.Op.byte{}, xr, yr, d, r)
  +p0 = Cd.Exp.need(y, ok, u, o0)
  +evx = K.p2.fst({Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, K.P2({Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Ck.Exp.byte.run(Qr.Rule.zo(ru), ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>}), s2)
  +s3 = K.p2.snd({Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, K.P2({Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Ck.Exp.byte.run(Qr.Rule.zo(ru), ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>}), s2)
  +evy = K.p2.fst({Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Ck.Exp.byte.run(Qr.Rule.zo(ru), ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>}, s3)
  +hb_run = K.p2.snd({Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Ck.Exp.byte.run(Qr.Rule.zo(ru), ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>}, s3)
  +nrx = need.of_put(ru, x, True{}, t, p0, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, Own.Exp.budget(x), c, m, pc, kc, acc, io, most,
    hgs, hvs_t, ht_top, htop_o, hokx, evx, hi, hb, at, _ => htop_px => hbpx => fx(xw)(evx)(htop_px)(hbpx))
  need.seq.put(ru, x, True{}, t, t, d, p0, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xw, w, Own.Exp.budget(x), Nat.add(Own.Exp.budget(y), 2n), c, m, pc, acc, io, most, K.le.refl(t), nrx,
    +k1 => +m1 => +kc1 => +xl => +xh => _ => _ => _ => _ => +hi1 => rx => rmx1 => +rbx_u => nax => _ => +htu => +hutop => htop_p => hbp1 => +at1 =>
      +pc1 = Own.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, True{}, t, p0)), Cd.Out.count(p0))
      +hvs_u = K.le.trans(Nv.Wds.length(vs), t, u, hvs_t, htu)
      +nry = need.of_put(ru, y, ok, u, o0, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, yw, Own.Exp.budget(y), Sure.Steps(ru, k1, c, most), m1, pc1, kc1, acc, io, most,
        hgs, hvs_u, hutop, htop_p, hoky, evy, hi1, hbp1, at1, _ => htop_py => hbpy => fy(yw)(k1)(m1)(pc1)(kc1)(evy)(hvs_u)(hutop)(htop_py)(hi1)(hbpy)(at1))
      need.seq.put(ru, y, ok, u, t, d, o0, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, yw, w, Own.Exp.budget(y), 2n, Sure.Steps(ru, k1, c, most), m1, pc1, acc, io, most, htu, nry,
        +k2 => +m2 => +kc2 => +yl => +yh => _ => s1_2 => sr_2 => kb_u => hi2 => ry => +rmy2 => rby_u2 => nay => hy_lv => _ => hu2top => _ => hbo2 => at2 =>
          +pc2 = Own.JumpTarget(pc1, Cd.Out.count(p0), Cd.Out.count(o0))
          +rmx2 = ref.match.keep_below(ru, xr, n, m1, m2, fp, u, xl, xh, s1_2, sr_2, kb_u, rbx_u, rmx1)
          +hcomp = compat.ok2(ru, ok, xr, yr, n, m2, fp, xl, xh, yl, yh, {==}, hy_lv, rmx2, rmy2)
          +rbx_top = Own.ref_bound.mono(xr, u, top, hutop, rbx_u)
          +rby_top = Own.ref_bound.mono(yr, Cd.Exp.next(y, ok, u), top, hu2top, rby_u2)
          put.narrow(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, top, r, o0, 2n, Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), m2, pc2, acc, io, most, ht_top,
            byte.put(ru, xr, yr, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, yw, w, xl, xh, yl, yh, Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), m2, pc2, kc2, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most,
              hgs, hvs_d, hd, hsp, nax, nay, hcomp, rbx_top, rby_top, rmx2, rmy2, rx, ry, hb_run, hi2, hbo2, at2))))

def exp.put.op.of(+ru: Qr.Rule, +op: Nt.Op, +x: Nt.Exp, +y: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(gs),
  +hvs_d: Li.Le(Nv.Wds.length(vs), d),
  +hvs_t: Li.Le(Nv.Wds.length(vs), t),
  +ht_top: Li.Le(t, top),
  +hd: Li.Le(1n+d, top),
  +htop_o: Li.Le(Own.Out.top(Cd.Exp.put(Nt.Exp.op{op, x, y}, d, t, r)), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hbool: Ln.Bools(Own.Nums.ls(n)),
  +hokx: Own.ExpOk(x, n), +hoky: Own.ExpOk(y, n),
  op_turn: OpTurn1(ru, op, n),
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Exp.put(Nt.Exp.op{op, x, y}, d, t, r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fx: @+xw: Nt.Wd -> {Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    Li.Le(Own.Out.top(Cd.Exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), d, r)))), top) ->
    Bl.Block(Own.Out.xs(Cd.Exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), d, r)))), n, m, pc, kc) ->
    PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xw, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), d, r)), Cd.Exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), d, r))), Own.Exp.budget(x), c, m, pc, acc, io, most),
  fy: @+yw: Nt.Wd -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    {Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>} ->
    Li.Le(Nv.Wds.length(vs), Cd.Exp.next(x, True{}, t)) ->
    Li.Le(Cd.Exp.next(x, True{}, t), top) ->
    Li.Le(Own.Out.top(Cd.Exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), d, r))), top) ->
    Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m1) ->
    Bl.Block(Own.Out.xs(Cd.Exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), d, r))), n, m1, pc1, kc1) ->
    Sp.InFrame(Sure.Steps(ru, k1, c, most), m1, pc1, Fr.Depth(cs), top, bank, two, acc, io) ->
    PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, yw, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), d, r), Cd.Exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), d, r)), Own.Exp.budget(y), Sure.Steps(ru, k1, c, most), m1, pc1, acc, io, most),
  sxy: Sigma<&2, &2, Nt.Wd, xw => Sigma<&2, &2, Nt.Wd, yw =>
    K.P2({Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, K.P2({Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Nt.Op.run(op, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>}))>>) ->
  PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.op{op, x, y}, d, t, r), Nat.add(Own.Exp.budget(x), Nat.add(Own.Exp.budget(y), 4n)), c, m, pc, acc, io, most):
  (+xw, s1) = sxy
  (+yw, +s2) = s1
  +fp = Fr.Fp(Fr.Depth(cs), top, bank)
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +xr = Cd.Exp.ref(x, True{}, t)
  +yr = Cd.Exp.ref(y, ok, u)
  +calc = Cd.Op.calc(op, xr, yr)
  +q0 = Cd.Calc.put(calc, d, r)
  +p0 = Cd.Exp.need(y, ok, u, q0)
  +evx = K.p2.fst({Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, K.P2({Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Nt.Op.run(op, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>}), s2)
  +s3 = K.p2.snd({Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, K.P2({Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Nt.Op.run(op, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>}), s2)
  +evy = K.p2.fst({Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Nt.Op.run(op, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>}, s3)
  +hop = K.p2.snd({Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Nt.Op.run(op, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>}, s3)
  +nrx = need.of_put(ru, x, True{}, t, p0, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, Own.Exp.budget(x), c, m, pc, kc, acc, io, most,
    hgs, hvs_t, ht_top, htop_o, hokx, evx, hi, hb, at, _ => htop_px => hbpx => fx(xw)(evx)(htop_px)(hbpx))
  need.seq.put(ru, x, True{}, t, t, d, p0, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xw, w, Own.Exp.budget(x), Nat.add(Own.Exp.budget(y), 4n), c, m, pc, acc, io, most, K.le.refl(t), nrx,
    +k1 => +m1 => +kc1 => +xl => +xh => _ => _ => _ => _ => +hi1 => rx => rmx1 => +rbx_u => nax => _ => +htu => +hutop => htop_p => hbp1 => +at1 =>
      +pc1 = Own.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, True{}, t, p0)), Cd.Out.count(p0))
      +hvs_u = K.le.trans(Nv.Wds.length(vs), t, u, hvs_t, htu)
      +nry = need.of_put(ru, y, ok, u, q0, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, yw, Own.Exp.budget(y), Sure.Steps(ru, k1, c, most), m1, pc1, kc1, acc, io, most,
        hgs, hvs_u, hutop, htop_p, hoky, evy, hi1, hbp1, at1, _ => htop_py => hbpy => fy(yw)(k1)(m1)(pc1)(kc1)(evy)(hvs_u)(hutop)(htop_py)(hi1)(hbpy)(at1))
      need.seq.put(ru, y, ok, u, t, d, q0, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, yw, w, Own.Exp.budget(y), 4n, Sure.Steps(ru, k1, c, most), m1, pc1, acc, io, most, htu, nry,
        +k2 => +m2 => +kc2 => +yl => +yh => _ => s1_2 => sr_2 => kb_u => hi2 => ry => +rmy2 => rby_u2 => nay => hy_lv => _ => hu2top => _ => hbq2 => at2 =>
          +pc2 = Own.JumpTarget(pc1, Cd.Out.count(p0), Cd.Out.count(q0))
          +rmx2 = ref.match.keep_below(ru, xr, n, m1, m2, fp, u, xl, xh, s1_2, sr_2, kb_u, rbx_u, rmx1)
          +hcomp = compat.ok2(ru, ok, xr, yr, n, m2, fp, xl, xh, yl, yh, {==}, hy_lv, rmx2, rmy2)
          +rbx_top = Own.ref_bound.mono(xr, u, top, hutop, rbx_u)
          +rby_top = Own.ref_bound.mono(yr, Cd.Exp.next(y, ok, u), top, hu2top, rby_u2)
          +pr = calc.put(ru, calc, Qo.op(op, xr, yr), d, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), m2, pc2, kc2, acc, io, most,
            hgs, hvs_d, hd, hsp, op_turn(xr)(yr)(xw)(yw)(w)(xl)(xh)(yl)(yh)(m2)(fp)(top)(hbool)(nax)(nay)(hcomp)(rbx_top)(rby_top)(rmx2)(rmy2)(rx)(ry)(hop), hi2, hbq2, at2)
          put.narrow(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, top, r, q0, 4n, Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), m2, pc2, acc, io, most, ht_top,
            put.weaken(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, q0, Own.Calc.budget(calc), 4n, Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), m2, pc2, acc, io, most, Own.calc.budget.le4(calc), pr))))

def exp.put.if.peel_true(+ru: Qr.Rule, +a: Nt.Exp, +b: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out, +pc_h: U32,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(St.State.regs(s)),
  +hvs_d: Li.Le(Nv.Wds.length(vs), d),
  +ht_top: Li.Le(t, top),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  pl: Sigma<&2, &2, U32, kc_h => Bl.Block(Own.Out.xs(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), n, m, pc_h, kc_h)>,
  fa: @+kc_h: U32 -> Bl.Block(Own.Out.xs(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), n, m, pc_h, kc_h) ->
    PutRes(ru, n, top, two, s, vs, cs, bank, w, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))), Own.Exp.budget(a), c, m, pc_h, acc, io, most)) ->
  PutRes(ru, n, top, two, s, vs, cs, bank, w, d, t, r, Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))), Nat.add(Own.Exp.budget(a), 2n), c, m, pc_h, acc, io, most):
  (+kc_h, +hb_h) = pl
  +m0 = Cd.Exp.put(b, d, t, r)
  +g0 = Cd.Go(Cd.Out.count(r), m0)
  +h0 = Cd.Exp.put(a, d, t, g0)
  +htop = Li.le([d, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hd, Unit{}), {==})
  +hvs = Li.le([Nv.Wds.length(vs), d, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hvs_d, (hd, Unit{})), {==})
  put.then.jump(ru, n, top, two, s, vs, cs, bank, w, d, t, g0, r, h0, Own.Exp.budget(a), 2n, c, m, pc_h, kc_h, acc, io, most, hd, ht_top, hb_h,
    Own.peel.trans(h0, g0, r, Own.peel.exp(a, d, t, g0), Own.peel.trans(g0, m0, r, Own.peel.go(Cd.Out.count(r), m0), Own.peel.exp(b, d, t, r))),
    fa(kc_h)(hb_h),
    +ka => +ma => +kca => hia => hbga => ata =>
      %Own.jump.trans(pc_h, Cd.Out.count(h0), Cd.Out.count(g0), Cd.Out.count(r)) : JumpRes(ru, n, top, two, s, vs, cs, bank, _, 2n, Sure.Steps(ru, ka, c, most), ma, acc, io, most)
      go.step(ru, Cd.Out.count(r), m0, n, top, two, s, vs, cs, bank, Sure.Steps(ru, ka, c, most), ma, Own.JumpTarget(pc_h, Cd.Out.count(h0), Cd.Out.count(g0)), kca, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hgs, hvs, htop, hsp, hia, hbga, ata))

def exp.put.if.peel_false(+ru: Qr.Rule, +b: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out, +pc_m: U32,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +io: Sp.Streams, +most: U32,
  pl: Sigma<&2, &2, U32, kc_m => Bl.Block(Own.Out.xs(Cd.Exp.put(b, d, t, r)), n, m, pc_m, kc_m)>,
  fb: @+kc_m: U32 -> Bl.Block(Own.Out.xs(Cd.Exp.put(b, d, t, r)), n, m, pc_m, kc_m) ->
    PutRes(ru, n, top, two, s, vs, cs, bank, w, d, t, r, Cd.Exp.put(b, d, t, r), Own.Exp.budget(b), c, m, pc_m, acc, io, most)) ->
  PutRes(ru, n, top, two, s, vs, cs, bank, w, d, t, r, Cd.Exp.put(b, d, t, r), Own.Exp.budget(b), c, m, pc_m, acc, io, most):
  (+kc_m, hb_m) = pl
  fb(kc_m)(hb_m)

def exp.put.if.branch(+ru: Qr.Rule, res: Bool, +ss: List<&2, Cd.Step>, +a: Nt.Exp, +b: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(St.State.regs(s)),
  +hvs_d: Li.Le(Nv.Wds.length(vs), d),
  +ht_top: Li.Le(t, top),
  +hd: Li.Le(1n+d, top),
  +htop_q: Li.Le(Own.Out.top(Cd.Steps.put(ss, Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hs_le4: Li.Le(Nat.double(List.length(&2, Cd.Step, ss)), 4n),
  hev: StepsEval(ru, ss, n, m, Fr.Fp(Fr.Depth(cs), top, bank), top, res),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  +hb: Bl.Block(Own.Out.xs(Cd.Steps.put(ss, Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fa: {res == True{} : Bool} -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc1: U32 ->
    Li.Le(Own.Out.top(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), top) ->
    Sp.Inv(n, top, two, s, vs, cs, bank, m1) ->
    Bl.Block(Own.Out.xs(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), n, m1, Own.JumpTarget(pc, Cd.Out.count(Cd.Steps.put(ss, Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), kc1) ->
    Sp.InFrame(Sure.Steps(ru, k1, c, most), m1, Own.JumpTarget(pc, Cd.Out.count(Cd.Steps.put(ss, Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), Fr.Depth(cs), top, bank, two, acc, io) ->
    PutRes(ru, n, top, two, s, vs, cs, bank, w, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))), Own.Exp.budget(a), Sure.Steps(ru, k1, c, most), m1, Own.JumpTarget(pc, Cd.Out.count(Cd.Steps.put(ss, Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), acc, io, most),
  fb: {res == False{} : Bool} -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc1: U32 ->
    Li.Le(Own.Out.top(Cd.Exp.put(b, d, t, r)), top) ->
    Sp.Inv(n, top, two, s, vs, cs, bank, m1) ->
    Bl.Block(Own.Out.xs(Cd.Exp.put(b, d, t, r)), n, m1, Own.JumpTarget(pc, Cd.Out.count(Cd.Steps.put(ss, Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), Cd.Out.count(Cd.Exp.put(b, d, t, r))), kc1) ->
    Sp.InFrame(Sure.Steps(ru, k1, c, most), m1, Own.JumpTarget(pc, Cd.Out.count(Cd.Steps.put(ss, Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), Cd.Out.count(Cd.Exp.put(b, d, t, r))), Fr.Depth(cs), top, bank, two, acc, io) ->
    PutRes(ru, n, top, two, s, vs, cs, bank, w, d, t, r, Cd.Exp.put(b, d, t, r), Own.Exp.budget(b), Sure.Steps(ru, k1, c, most), m1, Own.JumpTarget(pc, Cd.Out.count(Cd.Steps.put(ss, Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), Cd.Out.count(Cd.Exp.put(b, d, t, r))), acc, io, most)) ->
  PutRes(ru, n, top, two, s, vs, cs, bank, w, d, t, r, Cd.Steps.put(ss, Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Nat.add(6n, Nat.max(Own.Exp.budget(a), Own.Exp.budget(b))), c, m, pc, acc, io, most):
  match res hev fa fb:
    case True{} hev0 fa0 _:
      +m0 = Cd.Exp.put(b, d, t, r)
      +g0 = Cd.Go(Cd.Out.count(r), m0)
      +h0 = Cd.Exp.put(a, d, t, g0)
      +q0 = Cd.Steps.put(ss, Cd.Out.count(h0), Cd.Out.count(m0), h0)
      +htop = Li.le([d, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hd, Unit{}), {==})
      +hvs = Li.le([Nv.Wds.length(vs), d, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hvs_d, (hd, Unit{})), {==})
      +eq_top = Own.out.top.steps(ss, Cd.Out.count(h0), Cd.Out.count(m0), h0)
      +htop_h : Li.Le(Own.Out.top(h0), top) = (%eq_top : Li.Le(_, top); htop_q)
      +j1 = jump.weaken(ru, n, top, two, s, vs, cs, bank, Own.JumpTarget(pc, Cd.Out.count(q0), Cd.Out.count(h0)), Nat.double(List.length(&2, Cd.Step, ss)), 4n, c, m, acc, io, most, hs_le4,
        steps.put(ru, ss, Cd.Out.count(h0), Cd.Out.count(m0), h0, True{}, n, top, two, s, vs, cs, bank, c, m, pc, kc, acc, io, most, hgs, hvs, htop, hsp, {==}, hev0, hi, hb, at))
      +pr = jump.then.put(ru, n, top, two, s, vs, cs, bank, w, d, t, h0, r, q0, 4n, Nat.add(Own.Exp.budget(a), 2n), c, m, pc, acc, io, most, ht_top, j1,
        +k1 => +m1 => s3_1 => _ => _ => _ => hi1 => at1 =>
          +pc1 = Own.JumpTarget(pc, Cd.Out.count(q0), Cd.Out.count(h0))
          +pl = Own.peel.steps(ss, Cd.Out.count(h0), Cd.Out.count(m0), h0)(n)(m1)(pc)(kc)(Bl.block.same3(Own.Out.xs(q0), n, m, m1, pc, kc, s3_1, hb))
          exp.put.if.peel_true(ru, a, b, d, t, r, pc1, n, top, two, s, vs, cs, bank, w, Sure.Steps(ru, k1, c, most), m1, acc, io, most,
            hgs, hvs_d, ht_top, hd, hsp, pl, +kc1 => hbh1 => fa0({==})(k1)(m1)(kc1)(htop_h)(hi1)(hbh1)(at1)))
      +hle_b = Li.le([Own.Exp.budget(a), Nat.max(Own.Exp.budget(a), Own.Exp.budget(b))], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}],
        Li.E.a{Li.E.k{4n}, Li.E.a{Li.E.v{0n}, Li.E.k{2n}}}, Li.E.a{Li.E.k{6n}, Li.E.v{1n}}, (Mx.max.l(Own.Exp.budget(a), Own.Exp.budget(b)), Unit{}), {==})
      put.weaken(ru, n, top, two, s, vs, cs, bank, w, d, t, r, q0, Nat.add(4n, Nat.add(Own.Exp.budget(a), 2n)), Nat.add(6n, Nat.max(Own.Exp.budget(a), Own.Exp.budget(b))), c, m, pc, acc, io, most, hle_b, pr)
    case False{} hev0 _ fb0:
      +m0 = Cd.Exp.put(b, d, t, r)
      +g0 = Cd.Go(Cd.Out.count(r), m0)
      +h0 = Cd.Exp.put(a, d, t, g0)
      +q0 = Cd.Steps.put(ss, Cd.Out.count(h0), Cd.Out.count(m0), h0)
      +htop = Li.le([d, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hd, Unit{}), {==})
      +hvs = Li.le([Nv.Wds.length(vs), d, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hvs_d, (hd, Unit{})), {==})
      +eq_top = Own.out.top.steps(ss, Cd.Out.count(h0), Cd.Out.count(m0), h0)
      +htop_h : Li.Le(Own.Out.top(h0), top) = (%eq_top : Li.Le(_, top); htop_q)
      +htop_g = K.le.trans(Own.Out.top(g0), Own.Out.top(h0), top, K.p2.snd(Li.Le(1n+d, Own.Out.top(h0)), Li.Le(Own.Out.top(g0), Own.Out.top(h0)), Own.out.top.exp(a, d, t, g0)), htop_h)
      +htop_m : Li.Le(Own.Out.top(m0), top) = (%Own.out.top.ins(m0, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(r), m0)}) : Li.Le(_, top); htop_g)
      +j1 = jump.weaken(ru, n, top, two, s, vs, cs, bank, Own.JumpTarget(pc, Cd.Out.count(q0), Cd.Out.count(m0)), Nat.double(List.length(&2, Cd.Step, ss)), 4n, c, m, acc, io, most, hs_le4,
        steps.put(ru, ss, Cd.Out.count(h0), Cd.Out.count(m0), h0, False{}, n, top, two, s, vs, cs, bank, c, m, pc, kc, acc, io, most, hgs, hvs, htop, hsp, {==}, hev0, hi, hb, at))
      +pr = jump.then.put(ru, n, top, two, s, vs, cs, bank, w, d, t, m0, r, q0, 4n, Own.Exp.budget(b), c, m, pc, acc, io, most, ht_top, j1,
        +k1 => +m1 => s3_1 => _ => _ => _ => hi1 => at1 =>
          +pc1 = Own.JumpTarget(pc, Cd.Out.count(q0), Cd.Out.count(m0))
          peel_m = Own.peel.trans(q0, h0, m0, Own.peel.steps(ss, Cd.Out.count(h0), Cd.Out.count(m0), h0),
            Own.peel.trans(h0, g0, m0, Own.peel.exp(a, d, t, g0), Own.peel.go(Cd.Out.count(r), m0)))
          +pl = peel_m(n)(m1)(pc)(kc)(Bl.block.same3(Own.Out.xs(q0), n, m, m1, pc, kc, s3_1, hb))
          exp.put.if.peel_false(ru, b, d, t, r, pc1, n, top, two, s, vs, cs, bank, w, Sure.Steps(ru, k1, c, most), m1, acc, io, most,
            pl, +kc1 => hbm1 => fb0({==})(k1)(m1)(kc1)(htop_m)(hi1)(hbm1)(at1)))
      +hle_b = Li.le([Own.Exp.budget(b), Nat.max(Own.Exp.budget(a), Own.Exp.budget(b))], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}],
        Li.E.a{Li.E.k{4n}, Li.E.v{0n}}, Li.E.a{Li.E.k{6n}, Li.E.v{1n}}, (Mx.max.r(Own.Exp.budget(a), Own.Exp.budget(b)), Unit{}), {==})
      put.weaken(ru, n, top, two, s, vs, cs, bank, w, d, t, r, q0, Nat.add(4n, Own.Exp.budget(b)), Nat.add(6n, Nat.max(Own.Exp.budget(a), Own.Exp.budget(b))), c, m, pc, acc, io, most, hle_b, pr)

def exp.put.if.of(+ru: Qr.Rule, +op: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +b: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(gs),
  +hvs_d: Li.Le(Nv.Wds.length(vs), d),
  +hvs_t: Li.Le(Nv.Wds.length(vs), t),
  +ht_top: Li.Le(t, top),
  +hd: Li.Le(1n+d, top),
  +htop_o: Li.Le(Own.Out.top(Cd.Exp.put(Nt.Exp.if{op, x, y, a, b}, d, t, r)), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hbool: Ln.Bools(Own.Nums.ls(n)),
  +htok: Own.TestOk(op, n), +hokx: Own.ExpOk(x, n), +hoky: Own.ExpOk(y, n),
  test_val: TestVal1(ru, op, n),
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Exp.put(Nt.Exp.if{op, x, y, a, b}, d, t, r)), n, m, pc, kc),
  at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fx: @+xw: Nt.Wd -> {Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    Li.Le(Own.Out.top(Cd.Exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))))), top) ->
    Bl.Block(Own.Out.xs(Cd.Exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))))), n, m, pc, kc) ->
    PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xw, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), Cd.Exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))))), Own.Exp.budget(x), c, m, pc, acc, io, most),
  fy: @+yw: Nt.Wd -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    {Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>} ->
    Li.Le(Nv.Wds.length(vs), Cd.Exp.next(x, True{}, t)) ->
    Li.Le(Cd.Exp.next(x, True{}, t), top) ->
    Li.Le(Own.Out.top(Cd.Exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))))), top) ->
    Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m1) ->
    Bl.Block(Own.Out.xs(Cd.Exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))))), n, m1, pc1, kc1) ->
    Sp.InFrame(Sure.Steps(ru, k1, c, most), m1, pc1, Fr.Depth(cs), top, bank, two, acc, io) ->
    PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, yw, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), Own.Exp.budget(y), Sure.Steps(ru, k1, c, most), m1, pc1, acc, io, most),
  fa: @+ca: Md.Cfg -> @+ma: Mm.Buffers -> @+pca: U32 -> @+kca: U32 ->
    {Ck.Exp.run(Qr.Rule.zo(ru), a, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} ->
    Li.Le(Own.Out.top(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), top) ->
    Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, ma) ->
    Bl.Block(Own.Out.xs(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), n, ma, pca, kca) ->
    Sp.InFrame(ca, ma, pca, Fr.Depth(cs), top, bank, two, acc, io) ->
    PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))), Own.Exp.budget(a), ca, ma, pca, acc, io, most),
  fb: @+cb: Md.Cfg -> @+mb: Mm.Buffers -> @+pcb: U32 -> @+kcb: U32 ->
    {Ck.Exp.run(Qr.Rule.zo(ru), b, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} ->
    Li.Le(Own.Out.top(Cd.Exp.put(b, d, t, r)), top) ->
    Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, mb) ->
    Bl.Block(Own.Out.xs(Cd.Exp.put(b, d, t, r)), n, mb, pcb, kcb) ->
    Sp.InFrame(cb, mb, pcb, Fr.Depth(cs), top, bank, two, acc, io) ->
    PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(b, d, t, r), Own.Exp.budget(b), cb, mb, pcb, acc, io, most),
  sxy: Sigma<&2, &2, Nt.Wd, xw => Sigma<&2, &2, Nt.Wd, yw => Sigma<&2, &2, Bool, res =>
    K.P2({Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
      K.P2({Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>},
        K.P2({Nt.Test.run(op, xw, yw) == Some{res} : Maybe<&2, Bool>},
             {Bool.pick(Maybe<&2, Nt.Wd>, res, Ck.Exp.run(Qr.Rule.zo(ru), a, vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>})))>>>) ->
  PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.if{op, x, y, a, b}, d, t, r), Nat.add(Own.Exp.budget(x), Nat.add(Own.Exp.budget(y), Nat.add(6n, Nat.max(Own.Exp.budget(a), Own.Exp.budget(b))))), c, m, pc, acc, io, most):
  (+xw, s1) = sxy
  (+yw, s2) = s1
  (+res, +s3) = s2
  +fp = Fr.Fp(Fr.Depth(cs), top, bank)
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +xr = Cd.Exp.ref(x, True{}, t)
  +yr = Cd.Exp.ref(y, ok, u)
  +m0 = Cd.Exp.put(b, d, t, r)
  +h0 = Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), m0))
  +ss = Cd.Test.steps(op, xr, yr)
  +q0 = Cd.Steps.put(ss, Cd.Out.count(h0), Cd.Out.count(m0), h0)
  +p0 = Cd.Exp.need(y, ok, u, q0)
  +evx = K.p2.fst({Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, K.P2({Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Test.run(op, xw, yw) == Some{res} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res, Ck.Exp.run(Qr.Rule.zo(ru), a, vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>})), s3)
  +s4 = K.p2.snd({Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, K.P2({Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Test.run(op, xw, yw) == Some{res} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res, Ck.Exp.run(Qr.Rule.zo(ru), a, vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>})), s3)
  +evy = K.p2.fst({Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Test.run(op, xw, yw) == Some{res} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res, Ck.Exp.run(Qr.Rule.zo(ru), a, vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}), s4)
  +s5 = K.p2.snd({Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Test.run(op, xw, yw) == Some{res} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res, Ck.Exp.run(Qr.Rule.zo(ru), a, vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}), s4)
  +htest = K.p2.fst({Nt.Test.run(op, xw, yw) == Some{res} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res, Ck.Exp.run(Qr.Rule.zo(ru), a, vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}, s5)
  +hbr = K.p2.snd({Nt.Test.run(op, xw, yw) == Some{res} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res, Ck.Exp.run(Qr.Rule.zo(ru), a, vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}, s5)
  +nrx = need.of_put(ru, x, True{}, t, p0, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, Own.Exp.budget(x), c, m, pc, kc, acc, io, most,
    hgs, hvs_t, ht_top, htop_o, hokx, evx, hi, hb, at, _ => htop_px => hbpx => fx(xw)(evx)(htop_px)(hbpx))
  need.seq.put(ru, x, True{}, t, t, d, p0, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xw, w, Own.Exp.budget(x), Nat.add(Own.Exp.budget(y), Nat.add(6n, Nat.max(Own.Exp.budget(a), Own.Exp.budget(b)))), c, m, pc, acc, io, most, K.le.refl(t), nrx,
    +k1 => +m1 => +kc1 => +xl => +xh => _ => _ => _ => _ => +hi1 => rx => rmx1 => +rbx_u => nax => _ => +htu => +hutop => htop_p => hbp1 => +at1 =>
      +pc1 = Own.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, True{}, t, p0)), Cd.Out.count(p0))
      +hvs_u = K.le.trans(Nv.Wds.length(vs), t, u, hvs_t, htu)
      +nry = need.of_put(ru, y, ok, u, q0, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, yw, Own.Exp.budget(y), Sure.Steps(ru, k1, c, most), m1, pc1, kc1, acc, io, most,
        hgs, hvs_u, hutop, htop_p, hoky, evy, hi1, hbp1, at1, _ => htop_py => hbpy => fy(yw)(k1)(m1)(pc1)(kc1)(evy)(hvs_u)(hutop)(htop_py)(hi1)(hbpy)(at1))
      need.seq.put(ru, y, ok, u, t, d, q0, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, yw, w, Own.Exp.budget(y), Nat.add(6n, Nat.max(Own.Exp.budget(a), Own.Exp.budget(b))), Sure.Steps(ru, k1, c, most), m1, pc1, acc, io, most, htu, nry,
        +k2 => +m2 => +kc2 => +yl => +yh => _ => s1_2 => sr_2 => kb_u => hi2 => ry => +rmy2 => rby_u2 => nay => hy_lv => _ => hu2top => htop_q => hbq2 => at2 =>
          +pc2 = Own.JumpTarget(pc1, Cd.Out.count(p0), Cd.Out.count(q0))
          +rmx2 = ref.match.keep_below(ru, xr, n, m1, m2, fp, u, xl, xh, s1_2, sr_2, kb_u, rbx_u, rmx1)
          +hcomp = compat.ok2(ru, ok, xr, yr, n, m2, fp, xl, xh, yl, yh, {==}, hy_lv, rmx2, rmy2)
          +rbx_top = Own.ref_bound.mono(xr, u, top, hutop, rbx_u)
          +rby_top = Own.ref_bound.mono(yr, Cd.Exp.next(y, ok, u), top, hu2top, rby_u2)
          +hev = test_val(xr)(yr)(xw)(yw)(res)(xl)(xh)(yl)(yh)(m2)(fp)(top)(hbool)(htok)(nax)(nay)(hcomp)(rbx_top)(rby_top)(rmx2)(rmy2)(rx)(ry)(htest)
          exp.put.if.branch(ru, res, ss, a, b, d, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), m2, pc2, kc2, acc, io, most,
            hgs, hvs_d, ht_top, hd, htop_q, hsp, Own.test.steps.budget(op, xr, yr), hev, hi2, hbq2, at2,
            ert => +k3 => +m3 => +kc3 => htop_h => hi3 => hbh3 => at3 =>
              +eva : {Ck.Exp.run(Qr.Rule.zo(ru), a, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} = (%ert : {Bool.pick(Maybe<&2, Nt.Wd>, _, Ck.Exp.run(Qr.Rule.zo(ru), a, vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}; hbr)
              fa(Sure.Steps(ru, k3, Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), most))(m3)(Own.JumpTarget(pc2, Cd.Out.count(q0), Cd.Out.count(h0)))(kc3)(eva)(htop_h)(hi3)(hbh3)(at3),
            erf => +k3 => +m3 => +kc3 => htop_m => hi3 => hbm3 => at3 =>
              +evb : {Ck.Exp.run(Qr.Rule.zo(ru), b, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} = (%erf : {Bool.pick(Maybe<&2, Nt.Wd>, _, Ck.Exp.run(Qr.Rule.zo(ru), a, vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}; hbr)
              fb(Sure.Steps(ru, k3, Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), most))(m3)(Own.JumpTarget(pc2, Cd.Out.count(q0), Cd.Out.count(m0)))(kc3)(evb)(htop_m)(hi3)(hbm3)(at3))))

def exp.put(+ru: Qr.Rule, e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(gs),
  +hvs_d: Li.Le(Nv.Wds.length(vs), d),
  +hvs_t: Li.Le(Nv.Wds.length(vs), t),
  +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Own.Out.top(Cd.Exp.put(e, d, t, r)), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hbool: Ln.Bools(Own.Nums.ls(n)),
  +hok: Own.ExpOk(e, n),
  wits: ExpWits(ru, e, n),
  +ev: {Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Exp.put(e, d, t, r)), n, m, pc, kc),
  +at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io)) ->
  PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(e, d, t, r), Own.Exp.budget(e), c, m, pc, acc, io, most):
  match e htop_o hok wits ev hb:
    case Nt.Exp.loc{+i} htop0 hok0 _ ev0 hb0:
      +hd = K.le.trans(1n+d, Own.Out.top(Cd.Exp.put(Nt.Exp.loc{i}, d, t, r)), top,
        K.p2.fst(Li.Le(1n+d, Own.Out.top(Cd.Exp.put(Nt.Exp.loc{i}, d, t, r))), Li.Le(Own.Out.top(r), Own.Out.top(Cd.Exp.put(Nt.Exp.loc{i}, d, t, r))), Own.out.top.exp(Nt.Exp.loc{i}, d, t, r)), htop0)
      exp.put.place_move(ru, Cd.Ref.local{i}, d, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, c, m, pc, kc, acc, io, most,
        hgs, hvs_d, ht_top, hd, hsp, hi, hb0, at,
        exp.place.match(ru, Nt.Exp.loc{i}, True{}, Cd.Ref.local{i}, w, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, m, hgs, hok0, {==}, ev0, hi))
    case Nt.Exp.imm{+w0} htop0 hok0 _ ev0 hb0:
      +hd = K.le.trans(1n+d, Own.Out.top(Cd.Exp.put(Nt.Exp.imm{w0}, d, t, r)), top,
        K.p2.fst(Li.Le(1n+d, Own.Out.top(Cd.Exp.put(Nt.Exp.imm{w0}, d, t, r))), Li.Le(Own.Out.top(r), Own.Out.top(Cd.Exp.put(Nt.Exp.imm{w0}, d, t, r))), Own.out.top.exp(Nt.Exp.imm{w0}, d, t, r)), htop0)
      exp.put.place_move(ru, Cd.Wd.ref(w0), d, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, c, m, pc, kc, acc, io, most,
        hgs, hvs_d, ht_top, hd, hsp, hi, hb0, at,
        exp.place.match(ru, Nt.Exp.imm{w0}, True{}, Cd.Wd.ref(w0), w, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, m, hgs, hok0, {==}, ev0, hi))
    case Nt.Exp.reg{+i} htop0 hok0 _ ev0 hb0:
      +hd = K.le.trans(1n+d, Own.Out.top(Cd.Exp.put(Nt.Exp.reg{i}, d, t, r)), top,
        K.p2.fst(Li.Le(1n+d, Own.Out.top(Cd.Exp.put(Nt.Exp.reg{i}, d, t, r))), Li.Le(Own.Out.top(r), Own.Out.top(Cd.Exp.put(Nt.Exp.reg{i}, d, t, r))), Own.out.top.exp(Nt.Exp.reg{i}, d, t, r)), htop0)
      exp.put.place_move(ru, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, d, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, c, m, pc, kc, acc, io, most,
        hgs, hvs_d, ht_top, hd, hsp, hi, hb0, at,
        exp.place.match(ru, Nt.Exp.reg{i}, True{}, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, w, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, m, hgs, hok0, {==}, ev0, hi))
    case Nt.Exp.load{+x, +i} htop0 hok0 wx ev0 hb0:
      exp.put.load.case(ru, Cd.Exp.place(Nt.Exp.load{x, i}, True{}), x, i, d, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, c, m, pc, kc, acc, io, most,
        hgs, hvs_d, hvs_t, ht_top, htop0, hsp, hok0, ev0, {==}, hi, hb0, at,
        +xw => evx => htop_p => hbp =>
          exp.put(ru, x, t, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, c, m, pc, kc, acc, io, most,
            hgs, hvs_t, hvs_t, ht_top, htop_p, hsp, hbool, hok0, wx, evx, hi, hbp, at))
    case Nt.Exp.field{+k, +x, +i} htop0 hok0 wx ev0 hb0:
      +hd = K.le.trans(1n+d, Own.Out.top(Cd.Exp.put(Nt.Exp.field{k, x, i}, d, t, r)), top,
        K.p2.fst(Li.Le(1n+d, Own.Out.top(Cd.Exp.put(Nt.Exp.field{k, x, i}, d, t, r))), Li.Le(Own.Out.top(r), Own.Out.top(Cd.Exp.put(Nt.Exp.field{k, x, i}, d, t, r))), Own.out.top.exp(Nt.Exp.field{k, x, i}, d, t, r)), htop0)
      exp.put.field.of(ru, k, x, i, d, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, c, m, pc, kc, acc, io, most,
        hgs, hvs_d, hvs_t, ht_top, hd, htop0, hsp, hbool, hok0, hi, hb0, at,
        +xw => evx => htop_p => hbp =>
          exp.put(ru, x, t, t, Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, c, m, pc, kc, acc, io, most,
            hgs, hvs_t, hvs_t, ht_top, htop_p, hsp, hbool, hok0, wx, evx, hi, hbp, at),
        exp.field.some(ru, Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg), ws, pg, k, i, w, ev0))
    case Nt.Exp.byte{+x, +y} htop0 +hok0 wxy ev0 hb0:
      +hd = K.le.trans(1n+d, Own.Out.top(Cd.Exp.put(Nt.Exp.byte{x, y}, d, t, r)), top,
        K.p2.fst(Li.Le(1n+d, Own.Out.top(Cd.Exp.put(Nt.Exp.byte{x, y}, d, t, r))), Li.Le(Own.Out.top(r), Own.Out.top(Cd.Exp.put(Nt.Exp.byte{x, y}, d, t, r))), Own.out.top.exp(Nt.Exp.byte{x, y}, d, t, r)), htop0)
      +hokx = K.p2.fst(Own.ExpOk(x, n), Own.ExpOk(y, n), hok0)
      +hoky = K.p2.snd(Own.ExpOk(x, n), Own.ExpOk(y, n), hok0)
      wxy(PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.byte{x, y}, d, t, r), Nat.add(Own.Exp.budget(x), Nat.add(Own.Exp.budget(y), 2n)), c, m, pc, acc, io, most))(
        wx => wy =>
          exp.put.byte.of(ru, x, y, d, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, c, m, pc, kc, acc, io, most,
            hgs, hvs_d, hvs_t, ht_top, hd, htop0, hsp, hokx, hoky, hi, hb0, at,
            +xw => evx => htop_px => hbpx =>
              exp.put(ru, x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), d, r)), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, c, m, pc, kc, acc, io, most,
                hgs, hvs_t, hvs_t, ht_top, htop_px, hsp, hbool, hokx, wx, evx, hi, hbpx, at),
            +yw => +k1 => +m1 => +pc1 => +kc1 => evy => +hvs_u => hutop => htop_py => hi1 => hbpy => at1 =>
              exp.put(ru, y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), d, r), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, yw, Sure.Steps(ru, k1, c, most), m1, pc1, kc1, acc, io, most,
                hgs, hvs_u, hvs_u, hutop, htop_py, hsp, hbool, hoky, wy, evy, hi1, hbpy, at1),
            exp.byte.some(ru, Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg), ws, pg, w, ev0)))
    case Nt.Exp.op{+op, +x, +y} htop0 +hok0 wop ev0 hb0:
      +hd = K.le.trans(1n+d, Own.Out.top(Cd.Exp.put(Nt.Exp.op{op, x, y}, d, t, r)), top,
        K.p2.fst(Li.Le(1n+d, Own.Out.top(Cd.Exp.put(Nt.Exp.op{op, x, y}, d, t, r))), Li.Le(Own.Out.top(r), Own.Out.top(Cd.Exp.put(Nt.Exp.op{op, x, y}, d, t, r))), Own.out.top.exp(Nt.Exp.op{op, x, y}, d, t, r)), htop0)
      +hokx = K.p2.fst(Own.ExpOk(x, n), Own.ExpOk(y, n), hok0)
      +hoky = K.p2.snd(Own.ExpOk(x, n), Own.ExpOk(y, n), hok0)
      wop(PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.op{op, x, y}, d, t, r), Nat.add(Own.Exp.budget(x), Nat.add(Own.Exp.budget(y), 4n)), c, m, pc, acc, io, most))(
        op_turn => wxy =>
          wxy(PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.op{op, x, y}, d, t, r), Nat.add(Own.Exp.budget(x), Nat.add(Own.Exp.budget(y), 4n)), c, m, pc, acc, io, most))(
            wx => wy =>
              exp.put.op.of(ru, op, x, y, d, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, c, m, pc, kc, acc, io, most,
                hgs, hvs_d, hvs_t, ht_top, hd, htop0, hsp, hbool, hokx, hoky, op_turn, hi, hb0, at,
                +xw => evx => htop_px => hbpx =>
                  exp.put(ru, x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), d, r)), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, c, m, pc, kc, acc, io, most,
                    hgs, hvs_t, hvs_t, ht_top, htop_px, hsp, hbool, hokx, wx, evx, hi, hbpx, at),
                +yw => +k1 => +m1 => +pc1 => +kc1 => evy => +hvs_u => hutop => htop_py => hi1 => hbpy => at1 =>
                  exp.put(ru, y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), d, r), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, yw, Sure.Steps(ru, k1, c, most), m1, pc1, kc1, acc, io, most,
                    hgs, hvs_u, hvs_u, hutop, htop_py, hsp, hbool, hoky, wy, evy, hi1, hbpy, at1),
                Own.exp.op.some(op, Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg), w, ev0))))
    case Nt.Exp.if{+op, +x, +y, +a, +b} htop0 +hok0 wif ev0 hb0:
      +hd = K.le.trans(1n+d, Own.Out.top(Cd.Exp.put(Nt.Exp.if{op, x, y, a, b}, d, t, r)), top,
        K.p2.fst(Li.Le(1n+d, Own.Out.top(Cd.Exp.put(Nt.Exp.if{op, x, y, a, b}, d, t, r))), Li.Le(Own.Out.top(r), Own.Out.top(Cd.Exp.put(Nt.Exp.if{op, x, y, a, b}, d, t, r))), Own.out.top.exp(Nt.Exp.if{op, x, y, a, b}, d, t, r)), htop0)
      +htok = K.p2.fst(Own.TestOk(op, n), K.P2(Own.ExpOk(x, n), K.P2(Own.ExpOk(y, n), K.P2(Own.ExpOk(a, n), Own.ExpOk(b, n)))), hok0)
      +hok1 = K.p2.snd(Own.TestOk(op, n), K.P2(Own.ExpOk(x, n), K.P2(Own.ExpOk(y, n), K.P2(Own.ExpOk(a, n), Own.ExpOk(b, n)))), hok0)
      +hokx = K.p2.fst(Own.ExpOk(x, n), K.P2(Own.ExpOk(y, n), K.P2(Own.ExpOk(a, n), Own.ExpOk(b, n))), hok1)
      +hok2 = K.p2.snd(Own.ExpOk(x, n), K.P2(Own.ExpOk(y, n), K.P2(Own.ExpOk(a, n), Own.ExpOk(b, n))), hok1)
      +hoky = K.p2.fst(Own.ExpOk(y, n), K.P2(Own.ExpOk(a, n), Own.ExpOk(b, n)), hok2)
      +hok3 = K.p2.snd(Own.ExpOk(y, n), K.P2(Own.ExpOk(a, n), Own.ExpOk(b, n)), hok2)
      +hoka = K.p2.fst(Own.ExpOk(a, n), Own.ExpOk(b, n), hok3)
      +hokb = K.p2.snd(Own.ExpOk(a, n), Own.ExpOk(b, n), hok3)
      wif(PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.if{op, x, y, a, b}, d, t, r), Nat.add(Own.Exp.budget(x), Nat.add(Own.Exp.budget(y), Nat.add(6n, Nat.max(Own.Exp.budget(a), Own.Exp.budget(b))))), c, m, pc, acc, io, most))(
        test_val => w_all =>
          w_all(PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.if{op, x, y, a, b}, d, t, r), Nat.add(Own.Exp.budget(x), Nat.add(Own.Exp.budget(y), Nat.add(6n, Nat.max(Own.Exp.budget(a), Own.Exp.budget(b))))), c, m, pc, acc, io, most))(
            wxy => wab =>
              wxy(PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.if{op, x, y, a, b}, d, t, r), Nat.add(Own.Exp.budget(x), Nat.add(Own.Exp.budget(y), Nat.add(6n, Nat.max(Own.Exp.budget(a), Own.Exp.budget(b))))), c, m, pc, acc, io, most))(
                wx => wy =>
                  wab(PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.if{op, x, y, a, b}, d, t, r), Nat.add(Own.Exp.budget(x), Nat.add(Own.Exp.budget(y), Nat.add(6n, Nat.max(Own.Exp.budget(a), Own.Exp.budget(b))))), c, m, pc, acc, io, most))(
                    wa => wb =>
                      exp.put.if.of(ru, op, x, y, a, b, d, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, c, m, pc, kc, acc, io, most,
                        hgs, hvs_d, hvs_t, ht_top, hd, htop0, hsp, hbool, htok, hokx, hoky, test_val, hi, hb0, at,
                        +xw => evx => htop_px => hbpx =>
                          exp.put(ru, x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, c, m, pc, kc, acc, io, most,
                            hgs, hvs_t, hvs_t, ht_top, htop_px, hsp, hbool, hokx, wx, evx, hi, hbpx, at),
                        +yw => +k1 => +m1 => +pc1 => +kc1 => evy => +hvs_u => hutop => htop_py => hi1 => hbpy => at1 =>
                          exp.put(ru, y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, yw, Sure.Steps(ru, k1, c, most), m1, pc1, kc1, acc, io, most,
                            hgs, hvs_u, hvs_u, hutop, htop_py, hsp, hbool, hoky, wy, evy, hi1, hbpy, at1),
                        +ca => +ma => +pca => +kca => eva => htop_h => hia => hbha => ata =>
                          exp.put(ru, a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, ca, ma, pca, kca, acc, io, most,
                            hgs, hvs_d, hvs_t, ht_top, htop_h, hsp, hbool, hoka, wa, eva, hia, hbha, ata),
                        +cb => +mb => +pcb => +kcb => evb => htop_m => hib => hbmb => atb =>
                          exp.put(ru, b, d, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, cb, mb, pcb, kcb, acc, io, most,
                            hgs, hvs_d, hvs_t, ht_top, htop_m, hsp, hbool, hokb, wb, evb, hib, hbmb, atb),
                        Own.exp.if.some(op, Ck.Exp.run(Qr.Rule.zo(ru), x, vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), y, vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), a, vs, ws, gs, pg), Ck.Exp.run(Qr.Rule.zo(ru), b, vs, ws, gs, pg), w, ev0))))))

def exp.need(+ru: Qr.Rule, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(gs),
  +hvs_t: Li.Le(Nv.Wds.length(vs), t),
  +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Own.Out.top(Cd.Exp.need(e, ok, t, r)), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hbool: Ln.Bools(Own.Nums.ls(n)),
  +hok: Own.ExpOk(e, n),
  wits: ExpWits(ru, e, n),
  +ev: {Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Exp.need(e, ok, t, r)), n, m, pc, kc),
  +at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io)) ->
  NeedRes(ru, e, ok, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, Own.Exp.budget(e), c, m, pc, acc, io, most):
  need.of_put(ru, e, ok, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, Own.Exp.budget(e), c, m, pc, kc, acc, io, most,
    hgs, hvs_t, ht_top, htop_o, hok, ev, hi, hb, at,
    _ => htop_p => hbp =>
      exp.put(ru, e, t, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, c, m, pc, kc, acc, io, most,
        hgs, hvs_t, hvs_t, ht_top, htop_p, hsp, hbool, hok, wits, ev, hi, hbp, at))
