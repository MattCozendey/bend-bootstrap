import Base
import ../../../../Shared/proofs/half.bend as H
import ../../../shared/outcome.bend as Oc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/u32.bend as U321
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/writes.bend as W
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Sure
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./decode.bend as De
import ./ruled_decode.bend as Deq
import ./state.bend as St
import ./frames.bend as Fr
import ./block.bend as Bl
import ./step.bend as Sp
import ./ruled_step.bend as Spq
import ./ruled_host_step.bend as Hsq
import ../../../../Shared/proofs/nums.bend as Nms
import ../../Machine/proofs/host/rule.bend as Qr
import ./ruled_ops.bend as Qo
import ../../Machine/proofs/turn_memory.bend as Mt
import ../../Machine/proofs/may_memory.bend as Mz
import ../../Machine/proofs/op_memory.bend as Mo
import ./control.bend as Own
import ./ruled_keep.bend as Kq

# Generated from control.bend by handover/tools/ruled/gen.py: the same lemmas for steps that keep the rule ru (../../Machine/proofs/host/rule.bend)

def RefVal(+ru: Qr.Rule, +two: U32, r: Cd.Ref, +n: Re.Nums, +lo: U32, +hi: U32, +m: Mm.Buffers, +fp: Nat) -> Data:
  match r:
    case Cd.Ref.local{j}:
      K.P2({N.fits(Nms.n31(), Nat.add(j, fp)) == True{} : Bool},
        K.P2(K.P2(Li.Le(6n, Nat.add(j, fp)), My.Yes(My.Loads.in(two, St.At(Nat.add(j, fp))))), W.Holds(m, 0, St.At(Nat.add(j, fp)), lo, hi)))
    case Cd.Ref.const{wl, wh}:
      K.P2({lo == Re.Number(n, wl) : U32}, {hi == Re.Hi.of(n, wl, wh) : U32})
    case Cd.Ref.cell{j, k}:
      Sigma<&2, &2, U32, p =>
        K.P2({N.fits(Nms.n31(), Nat.add(j, fp)) == True{} : Bool},
          K.P2(K.P2(Li.Le(6n, Nat.add(j, fp)), My.Yes(My.Loads.in(two, St.At(Nat.add(j, fp))))),
            K.P2({N.fits(Nms.n20(), k) == True{} : Bool},
              K.P2(F.At(m, 0, St.At(Nat.add(j, fp)), p),
                K.P2(W.Holds(m, 1, U32.add(O.Right(p, 2n), O.Left(U32.from_nat(k), 1n)), lo, hi), Mz.Yes(Mo.Pair.ok(Qr.Rule.zo(ru), U32.add(O.Right(p, 2n), O.Left(U32.from_nat(k), 1n)))))))))>
    case Cd.Ref.reg{i}:
      K.P2({N.fits(Nms.n31(), U32.to_nat(i)) == True{} : Bool},
        K.P2(K.P2(Li.Le(6n, U32.to_nat(i)), My.Yes(My.Loads.in(two, St.At(U32.to_nat(i))))), W.Holds(m, 0, St.At(U32.to_nat(i)), lo, hi)))
    case Cd.Ref.any{}:
      Empty

def RefHolds(+ru: Qr.Rule, +two: U32, r: Cd.Ref, +n: Re.Nums, +w: Nt.Wd, +m: Mm.Buffers, +fp: Nat) -> Data:
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => K.P2(Re.Is(n, w, lo, hi), RefVal(ru, two, r, n, lo, hi, m, fp))>>

def ref.val.low(+ru: Qr.Rule, +two: U32, r: Cd.Ref, +ws: List<&2, Lo.Low>, +n: Re.Nums, +lo: U32, +hi: U32, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat,
  +l: Lo.Lows(ws, m, m2), h: RefVal(ru, two, r, n, lo, hi, m, fp)) -> RefVal(ru, two, r, n, lo, hi, m2, fp):
  match r h:
    case Cd.Ref.local{+j} Tuple{+hf, Tuple{Tuple{+h6, hl}, hh}}:
      (hf, ((h6, hl), St.holds.low(ws, m, m2, 0, St.At(Nat.add(j, fp)), lo, hi, l, St.at.far.lo(Nat.add(j, fp), hf, h6), St.at.far.hi(Nat.add(j, fp), hf, h6), hh)))
    case Cd.Ref.const{_, _} h0:
      h0
    case Cd.Ref.cell{+j, +k} Tuple{+p, Tuple{+hf, Tuple{Tuple{+h6, hl}, Tuple{+hk, Tuple{hp, Tuple{hh, pz}}}}}}:
      (p, (hf, ((h6, hl), (hk,
        (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, St.At(Nat.add(j, fp))), Me.Read(m, 0, St.At(Nat.add(j, fp))), Some{p},
          Lo.other(ws, m, m2, 0, St.At(Nat.add(j, fp)), l, St.at.far.lo(Nat.add(j, fp), hf, h6)), hp),
         (St.holds.low(ws, m, m2, 1, U32.add(O.Right(p, 2n), O.Left(U32.from_nat(k), 1n)), lo, hi, l, {==}, {==}, hh), pz))))))
    case Cd.Ref.reg{+i} Tuple{+hf, Tuple{Tuple{+h6, hl}, hh}}:
      (hf, ((h6, hl), St.holds.low(ws, m, m2, 0, St.At(U32.to_nat(i)), lo, hi, l, St.at.far.lo(U32.to_nat(i), hf, h6), St.at.far.hi(U32.to_nat(i), hf, h6), hh)))
    case Cd.Ref.any{} h0:
      Empty.absurd(Empty, h0)

def any.arg.of(+ru: Qr.Rule, +two: U32, mx: Cd.Mode, my: Cd.Mode, +o: U32, +e0: U32, +d: Cd.Word32, n: Re.Nums, +m: Mm.Buffers, +ee: U32, +pc: U32, +fp: U32,
  hc: De.Code(De.Link.words(Cd.Modes.instr(mx, my, o, e0, d, Nil{}), n, Nil{}), m, pc)) ->
  Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, h => Qo.Arg(two, O.Mode.const{}, Qr.Rule.zo(ru), 0, ee, pc, fp, m, l, h)>>:
  match mx my n hc:
    case Cd.Mode{+mv, +av, +iv, _} Cd.Mode{+lv, +bv, +jv, _} Re.Nums{+ps, +ls, +ms} Tuple{h0, Tuple{h1, _}}:
      +w0 = De.Pack(o, mv, lv, U32.or(e0, U32.or(iv, jv)))
      (w0, (av,
        (((%Equal.sym(U32, U32.add(pc, 0), pc, H.u32.add.zero(pc)) : F.At(m, 3, _, w0); h0),
         (%Equal.sym(U32, U32.add(U32.add(pc, 0), 1), U32.add(pc, 1), Equal.cong(U32, U32, z => U32.add(z, 1), U32.add(pc, 0), pc, H.u32.add.zero(pc))) : F.At(m, 3, _, av); h1)), Unit{})))

def ref.const.arg.of(+ru: Qr.Rule, +two: U32, +wl: Cd.Word32, +wh: Cd.Word32, +at: U32, +ee: U32, +pc: U32, +fp: Nat, +kc: U32, +tl: List<&2, Cd.Word32>,
  +n: Re.Nums, +m: Mm.Buffers, +lo: U32, +hi: U32,
  +eq: {U32.add(pc, at) == kc : U32}, +el: {lo == Re.Number(n, wl) : U32}, +eh: {hi == Re.Hi.of(n, wl, wh) : U32},
  hsplit: K.P2(De.Code(De.Link.words([wl, Re.Hi.word(n, wl, wh)], n, Nil{}), m, kc), De.Code(De.Link.words(tl, n, Nil{}), m, U32.add(kc, U32.from_nat(List.length(&2, U32, De.Link.words([wl, Re.Hi.word(n, wl, wh)], n, Nil{}))))))) ->
  Sigma<&2, &2, O.Mode, p => K.P2({De.Mode.m(Cd.Ref.mode(Cd.Ref.const{wl, wh}, at)) == O.Mode.number(p) : U32}, Qo.Arg(two, p, Qr.Rule.zo(ru), De.Mode.a(Cd.Ref.mode(Cd.Ref.const{wl, wh}, at)), ee, pc, U32.from_nat(fp), m, lo, hi))>:
  (hk2, _) = hsplit
  (O.Mode.const{}, ({==},
    (%Equal.sym(U32, lo, Re.Number(n, wl), el) : Qo.Arg(two, O.Mode.const{}, Qr.Rule.zo(ru), at, ee, pc, U32.from_nat(fp), m, _, hi);
     %Equal.sym(U32, hi, Re.Hi.of(n, wl, wh), eh) : Qo.Arg(two, O.Mode.const{}, Qr.Rule.zo(ru), at, ee, pc, U32.from_nat(fp), m, Re.Number(n, wl), _);
     (Bl.const.arg(two, wl, Re.Hi.word(n, wl, wh), Nil{}, n, m, at, ee, pc, U32.from_nat(fp), kc, eq, hk2), Unit{}))))

def ref.val.arg(+ru: Qr.Rule, +two: U32, r: Cd.Ref, +at: U32, +ee: U32, +pc: U32, +fp: Nat, +kc: U32, +tl: List<&2, Cd.Word32>,
  +n: Re.Nums, +m: Mm.Buffers, +lo: U32, +hi: U32,
  +eq: {U32.add(pc, at) == kc : U32},
  ecell: @+j: Nat -> @+k: Nat -> {r == Cd.Ref.cell{j, k} : Cd.Ref} -> {ee == U32.from_nat(k) : U32},
  hv: RefVal(ru, two, r, n, lo, hi, m, fp),
  hk: De.Code(De.Link.words(Re.Pool(n, r, tl), n, Nil{}), m, kc)) ->
  Sigma<&2, &2, O.Mode, p => K.P2({De.Mode.m(Cd.Ref.mode(r, at)) == O.Mode.number(p) : U32}, Qo.Arg(two, p, Qr.Rule.zo(ru), De.Mode.a(Cd.Ref.mode(r, at)), ee, pc, U32.from_nat(fp), m, lo, hi))>:
  match r ecell hv hk:
    case Cd.Ref.local{+j} _ Tuple{_, Tuple{Tuple{_, hl}, hh}} _:
      (O.Mode.local{}, ({==}, (((%St.at.place(j, fp) : My.Yes(My.Loads.in(two, _)); hl), (%St.at.place(j, fp) : O.Two(m, 0, _, lo, hi); hh)), Unit{})))
    case Cd.Ref.const{+wl, +wh} _ Tuple{+el, +eh} hk0:
      +hk1 = {(%Bl.link.words.app([wl, Re.Hi.word(n, wl, wh)], n, De.Link.words(tl, n, Nil{})) : De.Code(_, m, kc);
        %Bl.link.append([wl, Re.Hi.word(n, wl, wh)], tl, n, Nil{}) : De.Code(_, m, kc); hk0) : De.Code(List.append(&2, U32, De.Link.words([wl, Re.Hi.word(n, wl, wh)], n, Nil{}), De.Link.words(tl, n, Nil{})), m, kc)}
      ref.const.arg.of(ru, two, wl, wh, at, ee, pc, fp, kc, tl, n, m, lo, hi, eq, el, eh,
        Bl.code.split(De.Link.words([wl, Re.Hi.word(n, wl, wh)], n, Nil{}), De.Link.words(tl, n, Nil{}), m, kc, hk1))
    case Cd.Ref.cell{+j, +k} ec Tuple{+p, Tuple{_, Tuple{Tuple{_, hl}, Tuple{_, Tuple{hp, Tuple{hh, pz}}}}}} _:
      +ee_k : {ee == U32.from_nat(k) : U32} = ec(j)(k)({==})
      +hp2 : F.At(m, 0, O.Left(U32.add(U32.from_nat(fp), U32.from_nat(j)), 1n), p) =
        (%St.at.place(fp, j) : F.At(m, 0, _, p); %K.add.comm(j, fp) : F.At(m, 0, St.At(_), p); hp)
      (O.Mode.cell{p}, ({==}, (((%St.at.place(fp, j) : My.Yes(My.Reads.in(two, _)); %K.add.comm(j, fp) : My.Yes(My.Reads.in(two, St.At(_))); K.and.l(My.Reads.in(two, St.At(Nat.add(j, fp))), My.Reads.in(two, U32.add(St.At(Nat.add(j, fp)), 1)), hl)),
        (hp2, (%Equal.sym(U32, ee, U32.from_nat(k), ee_k) : O.Two(m, 1, U32.add(O.Right(p, 2n), O.Left(_, 1n)), lo, hi); hh))), (%Equal.sym(U32, ee, U32.from_nat(k), ee_k) : Mz.Yes(Mo.Pair.ok(Qr.Rule.zo(ru), U32.add(O.Right(p, 2n), O.Left(_, 1n)))); pz))))
    case Cd.Ref.reg{+i} _ Tuple{_, Tuple{Tuple{_, hl}, hh}} _:
      +ei : {U32.add(i, 0) == U32.from_nat(U32.to_nat(i)) : U32} =
        Equal.trans(U32, U32.add(i, 0), i, U32.from_nat(U32.to_nat(i)), H.u32.add.zero(i), Equal.sym(U32, U32.from_nat(U32.to_nat(i)), i, U321.back(i)))
      (O.Mode.reg{}, ({==}, (((%Equal.sym(U32, U32.add(i, 0), U32.from_nat(U32.to_nat(i)), ei) : My.Yes(My.Loads.in(two, O.Left(_, 1n))); hl), (%Equal.sym(U32, U32.add(i, 0), U32.from_nat(U32.to_nat(i)), ei) : O.Two(m, 0, O.Left(_, 1n), lo, hi); hh)), Unit{})))
    case Cd.Ref.any{} _ h0 _:
      Empty.absurd(Sigma<&2, &2, O.Mode, p => K.P2({De.Mode.m(Cd.Ref.mode(Cd.Ref.any{}, at)) == O.Mode.number(p) : U32}, Qo.Arg(two, p, Qr.Rule.zo(ru), De.Mode.a(Cd.Ref.mode(Cd.Ref.any{}, at)), ee, pc, U32.from_nat(fp), m, lo, hi))>, h0)

def cell.fits20(+ru: Qr.Rule, +two: U32, r: Cd.Ref, +at: U32, +n: Re.Nums, +lo: U32, +hi: U32, +m: Mm.Buffers, +fp: Nat, hv: RefVal(ru, two, r, n, lo, hi, m, fp)) ->
  {N.fits(Nms.n20(), U32.to_nat(De.Mode.e(Cd.Ref.mode(r, at)))) == True{} : Bool}:
  match r hv:
    case Cd.Ref.local{_} _:
      {==}
    case Cd.Ref.const{_, _} _:
      {==}
    case Cd.Ref.cell{_, +k} Tuple{_, Tuple{_, Tuple{_, Tuple{+hk, _}}}}:
      Own.fits20.from_nat(k, hk)
    case Cd.Ref.reg{_} _:
      {==}
    case Cd.Ref.any{} h0:
      Empty.absurd({N.fits(Nms.n20(), U32.to_nat(De.Mode.e(Cd.Ref.mode(Cd.Ref.any{}, at)))) == True{} : Bool}, h0)

def block.ins.none.of(+ru: Qr.Rule, +two: U32, +o: Ma.Op, +e0: U32, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat,
  +ee_eq: {U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(Cd.Ref.any{}, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), 0))))) == e0 : U32},
  +he: {N.fits(Nms.n20(), U32.to_nat(U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(Cd.Ref.any{}, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), 0))))))) == True{} : Bool},
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(Cd.Ref.any{}, U32.sub(kc, pc)), Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), 0)), Ma.Op.number(Re.Op.here(n, o, d)), e0, d, Nil{}), n, Nil{}), m, pc),
  ha: Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, h => Qo.Arg(two, O.Mode.const{}, Qr.Rule.zo(ru), 0, U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(Cd.Ref.any{}, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), 0))))), pc, U32.from_nat(fp), m, l, h)>>) ->
  Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, o, d)), e0, Re.Number(n, d), xl, xh, yl, yh)>>>>:
  (+xl, (+xh, +hx)) = ha
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Cd.Ref.any{}, at)
  +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 0))
  (xl, (xh, (xl, (xh,
    (%ee_eq : Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, o, d)), _, Re.Number(n, d), xl, xh, xl, xh);
     Deq.instr(ru, two, m, pc, U32.from_nat(fp), Re.Op.here(n, o, d), mx, my, e0, d, Nil{}, n, O.Mode.const{}, O.Mode.const{}, xl, xh, xl, xh, {==}, {==}, he, hc, hx, hx))))))

def block.ins.none(+ru: Qr.Rule, +two: U32, +o: Ma.Op, +e0: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat,
  +he0: {N.fits(Nms.n20(), U32.to_nat(e0)) == True{} : Bool},
  hb: Bl.Block(Con{Cd.Instr{o, Cd.Ref.any{}, Cd.Ref.any{}, e0, d}, rest}, n, m, pc, kc)) ->
  Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, o, d)), e0, Re.Number(n, d), xl, xh, yl, yh)>>>>:
  (+hc, _) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Cd.Ref.any{}, at)
  +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 0))
  +ee_eq = Own.ee.eq.noncell(e0, Cd.Ref.any{}, Cd.Ref.any{}, at, U32.add(at, 0), Unit{}, Unit{})
  +he : {N.fits(Nms.n20(), U32.to_nat(U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))), e0, ee_eq) : {N.fits(Nms.n20(), U32.to_nat(_)) == True{} : Bool}; he0)
  block.ins.none.of(ru, two, o, e0, d, n, m, pc, kc, fp, ee_eq, he, hc,
    any.arg.of(ru, two, mx, my, Ma.Op.number(Re.Op.here(n, o, d)), e0, d, n, m, U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))), pc, U32.from_nat(fp), hc))

def block.ins.x.of(+ru: Qr.Rule, +two: U32, +o: Ma.Op, +x: Cd.Ref, +e0: U32, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32,
  +ee_eq: {U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), 0)) == U32.or(e0, De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc)))) : U32},
  +he: {N.fits(Nms.n20(), U32.to_nat(U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), 0)))) == True{} : Bool},
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))), Ma.Op.number(Re.Op.here(n, o, d)), e0, d, Nil{}), n, Nil{}), m, pc),
  hpx: Sigma<&2, &2, O.Mode, p => K.P2({De.Mode.m(Cd.Ref.mode(x, U32.sub(kc, pc))) == O.Mode.number(p) : U32}, Qo.Arg(two, p, Qr.Rule.zo(ru), De.Mode.a(Cd.Ref.mode(x, U32.sub(kc, pc))), U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), 0)), pc, U32.from_nat(fp), m, xl, xh))>,
  hay: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => Qo.Arg(two, O.Mode.const{}, Qr.Rule.zo(ru), 0, U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), 0)), pc, U32.from_nat(fp), m, yl, yh)>>) ->
  Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, o, d)), U32.or(e0, De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc)))), Re.Number(n, d), xl, xh, yl, yh)>>:
  (+p, (+hm, hx)) = hpx
  (+yl, (+yh, hy)) = hay
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, Cd.Mode.size(mx)))
  (yl, (yh,
    (%ee_eq : Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, o, d)), _, Re.Number(n, d), xl, xh, yl, yh);
     Deq.instr(ru, two, m, pc, U32.from_nat(fp), Re.Op.here(n, o, d), mx, my, e0, d, Nil{}, n, p, O.Mode.const{}, xl, xh, yl, yh, hm, {==}, he, hc, hx, hy))))

def block.ins.x(+ru: Qr.Rule, +two: U32, +o: Ma.Op, +x: Cd.Ref, +e0: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32,
  +he0: {N.fits(Nms.n20(), U32.to_nat(U32.or(e0, De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc)))))) == True{} : Bool},
  ecell: @+j: Nat -> @+k: Nat -> {x == Cd.Ref.cell{j, k} : Cd.Ref} -> {U32.or(e0, De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc)))) == U32.from_nat(k) : U32},
  hx_val: RefVal(ru, two, x, n, xl, xh, m, fp),
  hb: Bl.Block(Con{Cd.Instr{o, x, Cd.Ref.any{}, e0, d}, rest}, n, m, pc, kc)) ->
  Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, o, d)), U32.or(e0, De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc)))), Re.Number(n, d), xl, xh, yl, yh)>>:
  (+hc, (hk, _)) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, Cd.Mode.size(mx)))
  +ee_eq : {U32.or(e0, U32.or(De.Mode.e(mx), 0)) == U32.or(e0, De.Mode.e(mx)) : U32} =
    Equal.cong(U32, U32, z => U32.or(e0, z), U32.or(De.Mode.e(mx), 0), De.Mode.e(mx), H.u32.or.zero(De.Mode.e(mx)))
  +he : {N.fits(Nms.n20(), U32.to_nat(U32.or(e0, U32.or(De.Mode.e(mx), 0)))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(e0, U32.or(De.Mode.e(mx), 0)), U32.or(e0, De.Mode.e(mx)), ee_eq) : {N.fits(Nms.n20(), U32.to_nat(_)) == True{} : Bool}; he0)
  block.ins.x.of(ru, two, o, x, e0, d, n, m, pc, kc, fp, xl, xh, ee_eq, he, hc,
    ref.val.arg(ru, two, x, at, U32.or(e0, U32.or(De.Mode.e(mx), 0)), pc, fp, kc, Nil{}, n, m, xl, xh, Bl.u32.sub.cancel(pc, kc),
      +j => +k => eq => Equal.trans(U32, U32.or(e0, U32.or(De.Mode.e(mx), 0)), U32.or(e0, De.Mode.e(mx)), U32.from_nat(k), ee_eq, ecell(j)(k)(eq)), hx_val, hk),
    any.arg.of(ru, two, mx, my, Ma.Op.number(Re.Op.here(n, o, d)), e0, d, n, m, U32.or(e0, U32.or(De.Mode.e(mx), 0)), pc, U32.from_nat(fp), hc))

def block.ins.y.of(+ru: Qr.Rule, +two: U32, +o: Ma.Op, +y: Cd.Ref, +e0: U32, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +yl: U32, +yh: U32,
  +ee_eq: {U32.or(e0, U32.or(0, De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), 0))))) == e0 : U32},
  +he: {N.fits(Nms.n20(), U32.to_nat(U32.or(e0, U32.or(0, De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), 0))))))) == True{} : Bool},
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(Cd.Ref.any{}, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), 0)), Ma.Op.number(Re.Op.here(n, o, d)), e0, d, Nil{}), n, Nil{}), m, pc),
  hax: Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Qo.Arg(two, O.Mode.const{}, Qr.Rule.zo(ru), 0, U32.or(e0, U32.or(0, De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), 0))))), pc, U32.from_nat(fp), m, xl, xh)>>,
  hqy: Sigma<&2, &2, O.Mode, q => K.P2({De.Mode.m(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), 0))) == O.Mode.number(q) : U32}, Qo.Arg(two, q, Qr.Rule.zo(ru), De.Mode.a(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), 0))), U32.or(e0, U32.or(0, De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), 0))))), pc, U32.from_nat(fp), m, yl, yh))>) ->
  Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh =>
    Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, o, d)), e0, Re.Number(n, d), xl, xh, yl, yh)>>:
  (+xl, (+xh, +hx)) = hax
  (+q, (+hl, hy)) = hqy
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Cd.Ref.any{}, at)
  +my = Cd.Ref.mode(y, U32.add(at, 0))
  (xl, (xh,
    (%ee_eq : Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, o, d)), _, Re.Number(n, d), xl, xh, yl, yh);
     Deq.instr(ru, two, m, pc, U32.from_nat(fp), Re.Op.here(n, o, d), mx, my, e0, d, Nil{}, n, O.Mode.const{}, q, xl, xh, yl, yh, {==}, hl, he, hc, hx, hy))))

def block.ins.y(+ru: Qr.Rule, +two: U32, +o: Ma.Op, +y: Cd.Ref, +e0: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +yl: U32, +yh: U32,
  +hy_nc: Own.NonCell(y),
  +he0: {N.fits(Nms.n20(), U32.to_nat(e0)) == True{} : Bool},
  hy_val: RefVal(ru, two, y, n, yl, yh, m, fp),
  hb: Bl.Block(Con{Cd.Instr{o, Cd.Ref.any{}, y, e0, d}, rest}, n, m, pc, kc)) ->
  Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh =>
    Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, o, d)), e0, Re.Number(n, d), xl, xh, yl, yh)>>:
  (+hc, (hk, _)) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Cd.Ref.any{}, at)
  +a2 = U32.add(at, 0)
  +my = Cd.Ref.mode(y, a2)
  +ee_eq = Own.ee.eq.noncell(e0, Cd.Ref.any{}, y, at, a2, Unit{}, hy_nc)
  +he : {N.fits(Nms.n20(), U32.to_nat(U32.or(e0, U32.or(0, De.Mode.e(my))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(e0, U32.or(0, De.Mode.e(my))), e0, ee_eq) : {N.fits(Nms.n20(), U32.to_nat(_)) == True{} : Bool}; he0)
  +hk_y = Own.hk.for.y(Cd.Ref.any{}, y, at, n, m, kc, hk)
  block.ins.y.of(ru, two, o, y, e0, d, n, m, pc, kc, fp, yl, yh, ee_eq, he, hc,
    any.arg.of(ru, two, mx, my, Ma.Op.number(Re.Op.here(n, o, d)), e0, d, n, m, U32.or(e0, U32.or(0, De.Mode.e(my))), pc, U32.from_nat(fp), hc),
    ref.val.arg(ru, two, y, a2, U32.or(e0, U32.or(0, De.Mode.e(my))), pc, fp, U32.add(kc, 0), Nil{}, n, m, yl, yh,
      Bl.u32.sub.cancel.off(pc, kc, 0),
      +j => +k => eq => Own.noncell.absurd({U32.or(e0, U32.or(0, De.Mode.e(my))) == U32.from_nat(k) : U32}, y, j, k, hy_nc, eq), hy_val, hk_y))

def block.ins.xy.nc.of(+ru: Qr.Rule, +two: U32, +o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +e0: U32, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +ee_eq: {U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))) == e0 : U32},
  +he: {N.fits(Nms.n20(), U32.to_nat(U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))))) == True{} : Bool},
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))), Ma.Op.number(Re.Op.here(n, o, d)), e0, d, Nil{}), n, Nil{}), m, pc),
  hpx: Sigma<&2, &2, O.Mode, p => K.P2({De.Mode.m(Cd.Ref.mode(x, U32.sub(kc, pc))) == O.Mode.number(p) : U32}, Qo.Arg(two, p, Qr.Rule.zo(ru), De.Mode.a(Cd.Ref.mode(x, U32.sub(kc, pc))), U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))), pc, U32.from_nat(fp), m, xl, xh))>,
  hqy: Sigma<&2, &2, O.Mode, q => K.P2({De.Mode.m(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))) == O.Mode.number(q) : U32}, Qo.Arg(two, q, Qr.Rule.zo(ru), De.Mode.a(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))), U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))), pc, U32.from_nat(fp), m, yl, yh))>) ->
  Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, o, d)), e0, Re.Number(n, d), xl, xh, yl, yh):
  (+p, (+hm, hx)) = hpx
  (+q, (+hl, hy)) = hqy
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(mx)))
  %ee_eq : Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, o, d)), _, Re.Number(n, d), xl, xh, yl, yh)
  Deq.instr(ru, two, m, pc, U32.from_nat(fp), Re.Op.here(n, o, d), mx, my, e0, d, Nil{}, n, p, q, xl, xh, yl, yh, hm, hl, he, hc, hx, hy)

def block.ins.xy.nc(+ru: Qr.Rule, +two: U32, +o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +e0: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +hx_nc: Own.NonCell(x), +hy_nc: Own.NonCell(y),
  +he0: {N.fits(Nms.n20(), U32.to_nat(e0)) == True{} : Bool},
  hx_val: RefVal(ru, two, x, n, xl, xh, m, fp), hy_val: RefVal(ru, two, y, n, yl, yh, m, fp),
  hb: Bl.Block(Con{Cd.Instr{o, x, y, e0, d}, rest}, n, m, pc, kc)) ->
  Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, o, d)), e0, Re.Number(n, d), xl, xh, yl, yh):
  (hc, (+hk, _)) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +a2 = U32.add(at, Cd.Mode.size(mx))
  +my = Cd.Ref.mode(y, a2)
  +ee_eq = Own.ee.eq.noncell(e0, x, y, at, a2, hx_nc, hy_nc)
  +he : {N.fits(Nms.n20(), U32.to_nat(U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))), e0, ee_eq) : {N.fits(Nms.n20(), U32.to_nat(_)) == True{} : Bool}; he0)
  +hk_y = Own.hk.for.y(x, y, at, n, m, kc, hk)
  block.ins.xy.nc.of(ru, two, o, x, y, e0, d, n, m, pc, kc, fp, xl, xh, yl, yh, ee_eq, he, hc,
    ref.val.arg(ru, two, x, at, U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))), pc, fp, kc, Re.Pool(n, y, Nil{}), n, m, xl, xh,
      Bl.u32.sub.cancel(pc, kc),
      +j => +k => eq => Own.noncell.absurd({U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))) == U32.from_nat(k) : U32}, x, j, k, hx_nc, eq), hx_val, hk),
    ref.val.arg(ru, two, y, a2, U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))), pc, fp, U32.add(kc, Cd.Mode.size(mx)), Nil{}, n, m, yl, yh,
      Bl.u32.sub.cancel.off(pc, kc, Cd.Mode.size(mx)),
      +j => +k => eq => Own.noncell.absurd({U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))) == U32.from_nat(k) : U32}, y, j, k, hy_nc, eq), hy_val, hk_y))

def block.ins.xy.e0.of(+ru: Qr.Rule, +two: U32, +o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +he: {N.fits(Nms.n20(), U32.to_nat(U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))))) == True{} : Bool},
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))), Ma.Op.number(Re.Op.here(n, o, d)), 0, d, Nil{}), n, Nil{}), m, pc),
  hpx: Sigma<&2, &2, O.Mode, p => K.P2({De.Mode.m(Cd.Ref.mode(x, U32.sub(kc, pc))) == O.Mode.number(p) : U32}, Qo.Arg(two, p, Qr.Rule.zo(ru), De.Mode.a(Cd.Ref.mode(x, U32.sub(kc, pc))), U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))), pc, U32.from_nat(fp), m, xl, xh))>,
  hqy: Sigma<&2, &2, O.Mode, q => K.P2({De.Mode.m(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))) == O.Mode.number(q) : U32}, Qo.Arg(two, q, Qr.Rule.zo(ru), De.Mode.a(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))), U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))), pc, U32.from_nat(fp), m, yl, yh))>) ->
  Sigma<&2, &2, U32, ee => Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, o, d)), ee, Re.Number(n, d), xl, xh, yl, yh)>:
  (+p, (+hm, hx)) = hpx
  (+q, (+hl, hy)) = hqy
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(mx)))
  (U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my))),
    Deq.instr(ru, two, m, pc, U32.from_nat(fp), Re.Op.here(n, o, d), mx, my, 0, d, Nil{}, n, p, q, xl, xh, yl, yh, hm, hl, he, hc, hx, hy))

def block.ins.xy.e0.noncell(+ru: Qr.Rule, +two: U32, +o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +hx_nc: Own.NonCell(x), hx_val: RefVal(ru, two, x, n, xl, xh, m, fp), +hy_val: RefVal(ru, two, y, n, yl, yh, m, fp),
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))), Ma.Op.number(Re.Op.here(n, o, d)), 0, d, Nil{}), n, Nil{}), m, pc),
  +hk: De.Code(De.Link.words(Re.Pool(n, x, Re.Pool(n, y, Nil{})), n, Nil{}), m, kc)) ->
  Sigma<&2, &2, U32, ee => Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, o, d)), ee, Re.Number(n, d), xl, xh, yl, yh)>:
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +a2 = U32.add(at, Cd.Mode.size(mx))
  +my = Cd.Ref.mode(y, a2)
  +ex = Own.mode.e.noncell(x, at, hx_nc)
  +ee_eq : {U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my))) == De.Mode.e(my) : U32} =
    (%Equal.sym(U32, De.Mode.e(mx), 0, ex) : {U32.or(0, U32.or(_, De.Mode.e(my))) == De.Mode.e(my) : U32};
     Equal.trans(U32, U32.or(0, U32.or(0, De.Mode.e(my))), U32.or(0, De.Mode.e(my)), De.Mode.e(my), H.u32.zero.or(U32.or(0, De.Mode.e(my))), H.u32.zero.or(De.Mode.e(my))))
  +he : {N.fits(Nms.n20(), U32.to_nat(U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my))), De.Mode.e(my), ee_eq) : {N.fits(Nms.n20(), U32.to_nat(_)) == True{} : Bool}; cell.fits20(ru, two, y, a2, n, yl, yh, m, fp, hy_val))
  +hk_y = Own.hk.for.y(x, y, at, n, m, kc, hk)
  block.ins.xy.e0.of(ru, two, o, x, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, he, hc,
    ref.val.arg(ru, two, x, at, U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my))), pc, fp, kc, Re.Pool(n, y, Nil{}), n, m, xl, xh,
      Bl.u32.sub.cancel(pc, kc),
      +j2 => +k2 => eq => Own.noncell.absurd({U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my))) == U32.from_nat(k2) : U32}, x, j2, k2, hx_nc, eq), hx_val, hk),
    ref.val.arg(ru, two, y, a2, U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my))), pc, fp, U32.add(kc, Cd.Mode.size(mx)), Nil{}, n, m, yl, yh,
      Bl.u32.sub.cancel.off(pc, kc, Cd.Mode.size(mx)),
      +j2 => +k2 => eq => Equal.trans(U32, U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my))), De.Mode.e(my), U32.from_nat(k2), ee_eq,
        Equal.cong(Cd.Ref, U32, r => De.Mode.e(Cd.Ref.mode(r, a2)), y, Cd.Ref.cell{j2, k2}, eq)), hy_val, hk_y))

def block.ins.xy.e0.go(+ru: Qr.Rule, +two: U32, +o: Ma.Op, x: Cd.Ref, +y: Cd.Ref, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  hy_if: {Cd.Ref.leaves(x) == False{} : Bool} -> Own.NonCell(y),
  hx_val: RefVal(ru, two, x, n, xl, xh, m, fp), hy_val: RefVal(ru, two, y, n, yl, yh, m, fp),
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))), Ma.Op.number(Re.Op.here(n, o, d)), 0, d, Nil{}), n, Nil{}), m, pc),
  +hk: De.Code(De.Link.words(Re.Pool(n, x, Re.Pool(n, y, Nil{})), n, Nil{}), m, kc)) ->
  Sigma<&2, &2, U32, ee => Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, o, d)), ee, Re.Number(n, d), xl, xh, yl, yh)>:
  match x hy_if hx_val hc hk:
    case Cd.Ref.cell{+j, +k} hyn Tuple{+p0, Tuple{+hf0, Tuple{+h60, Tuple{+hk20, Tuple{hp0, Tuple{hh0, pz}}}}}} hc0 +hk0:
      +at = U32.sub(kc, pc)
      +a2 = U32.add(at, 0)
      +my = Cd.Ref.mode(y, a2)
      +hy_nc = hyn({==})
      +ey = Own.mode.e.noncell(y, a2, hy_nc)
      +ee_eq : {U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))) == U32.from_nat(k) : U32} =
        (%Equal.sym(U32, De.Mode.e(my), 0, ey) : {U32.or(0, U32.or(U32.from_nat(k), _)) == U32.from_nat(k) : U32};
         Equal.trans(U32, U32.or(0, U32.or(U32.from_nat(k), 0)), U32.or(U32.from_nat(k), 0), U32.from_nat(k), H.u32.zero.or(U32.or(U32.from_nat(k), 0)), H.u32.or.zero(U32.from_nat(k))))
      +he : {N.fits(Nms.n20(), U32.to_nat(U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))))) == True{} : Bool} =
        (%Equal.sym(U32, U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))), U32.from_nat(k), ee_eq) : {N.fits(Nms.n20(), U32.to_nat(_)) == True{} : Bool}; Own.fits20.from_nat(k, hk20))
      +hk_y = Own.hk.for.y(Cd.Ref.cell{j, k}, y, at, n, m, kc, hk0)
      block.ins.xy.e0.of(ru, two, o, Cd.Ref.cell{j, k}, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, he, hc0,
        ref.val.arg(ru, two, Cd.Ref.cell{j, k}, at, U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))), pc, fp, kc, Re.Pool(n, y, Nil{}), n, m, xl, xh,
          Bl.u32.sub.cancel(pc, kc),
          +j2 => +k2 => eq => Equal.trans(U32, U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))), U32.from_nat(k), U32.from_nat(k2), ee_eq,
            Equal.cong(Cd.Ref, U32, r => De.Mode.e(Cd.Ref.mode(r, 0)), Cd.Ref.cell{j, k}, Cd.Ref.cell{j2, k2}, eq)),
          (p0, (hf0, (h60, (hk20, (hp0, (hh0, pz)))))), hk0),
        ref.val.arg(ru, two, y, a2, U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))), pc, fp, U32.add(kc, 0), Nil{}, n, m, yl, yh,
          Bl.u32.sub.cancel.off(pc, kc, 0),
          +j2 => +k2 => eq => Own.noncell.absurd({U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))) == U32.from_nat(k2) : U32}, y, j2, k2, hy_nc, eq), hy_val, hk_y))
    case Cd.Ref.local{+j} _ hx_v hc0 hk0:
      block.ins.xy.e0.noncell(ru, two, o, Cd.Ref.local{j}, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, Unit{}, hx_v, hy_val, hc0, hk0)
    case Cd.Ref.const{+wl, +wh} _ hx_v hc0 hk0:
      block.ins.xy.e0.noncell(ru, two, o, Cd.Ref.const{wl, wh}, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, Unit{}, hx_v, hy_val, hc0, hk0)
    case Cd.Ref.reg{+ri} _ hx_v hc0 hk0:
      block.ins.xy.e0.noncell(ru, two, o, Cd.Ref.reg{ri}, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, Unit{}, hx_v, hy_val, hc0, hk0)
    case Cd.Ref.any{} _ h0 _ _:
      Empty.absurd(Sigma<&2, &2, U32, ee => Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, o, d)), ee, Re.Number(n, d), xl, xh, yl, yh)>, h0)

def block.ins.xy.e0(+ru: Qr.Rule, +two: U32, +o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  hy_if: {Cd.Ref.leaves(x) == False{} : Bool} -> Own.NonCell(y),
  hx_val: RefVal(ru, two, x, n, xl, xh, m, fp), hy_val: RefVal(ru, two, y, n, yl, yh, m, fp),
  hb: Bl.Block(Con{Cd.Instr{o, x, y, 0, d}, rest}, n, m, pc, kc)) ->
  Sigma<&2, &2, U32, ee => Mt.Ins(two, Qr.Rule.zo(ru), m, pc, U32.from_nat(fp), Ma.Op.number(Re.Op.here(n, o, d)), ee, Re.Number(n, d), xl, xh, yl, yh)>:
  (hc, (hk, _)) = hb
  block.ins.xy.e0.go(ru, two, o, x, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, hy_if, hx_val, hy_val, hc, hk)

def stop6.served(+ru: Qr.Rule, +c: Md.Cfg, +k1: Nat, +m2: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32,
  +r: Md.Rest, +most: U32, +a: U32, +n: U32, +qs: Md.Bytes(),
  hk1: L.Le(k1, 1n), hs: Qr.Served(ru, Sure.Step(ru, Sure.Steps(ru, k1, c, most), most), m2, pc2, fp2, alt2, sp2, acc2, r, most, 6, a, n), hshut: Hsq.Shut(ru, c, Nat.add(k1, 2n), qs, most)) ->
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), Hsq.Stop(ru, c, k, Oc.Outcome.no_result{}, qs, most))>:
  (_, (esrv, _)) = hs
  +ec = Equal.trans(Md.Cfg, Sure.Steps(ru, Nat.add(k1, 2n), c, most), Sure.Step(ru, Sure.Step(ru, Sure.Steps(ru, k1, c, most), most), most), Md.Cfg.end{Oc.Outcome.no_result{}},
    Hsq.steps.add(ru, k1, 2n, c, most), esrv)
  (Nat.add(k1, 2n), (Li.le([k1], [Li.Two{Li.E.v{0n}, Li.E.k{1n}}], Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.k{3n}, (hk1, Unit{}), {==}), (hshut, ec)))

def stop6.words(+ru: Qr.Rule, +c: Md.Cfg, +k1: Nat, +m2: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +two: U32, +acc2: U32,
  +left2: U32, +b2: Nat, +ts2: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  hk1: L.Le(k1, 1n), +g2: Lo.Big(m2), +r0: Ov.Reads(m2, 0, 0, 6),
  +hlive: Lv.Live(Sure.Step(ru, Sure.Steps(ru, k1, c, most), most), T.Kept{0, left2, pc2, fp2, alt2, sp2, two, acc2, m2}, b2, Sp.Rest(ts2, io)),
  h3: Sigma<&2, &2, U32, a => Ov.Reads(m2, 0, 3, a)>,
  h4: Sigma<&2, &2, U32, nv => Ov.Reads(m2, 0, 4, nv)>) ->
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), Hsq.Stop(ru, c, k, Oc.Outcome.no_result{}, Sp.replies(io), most))>:
  (+a, +ha) = h3
  (+nv, hn) = h4
  stop6.served(ru, c, k1, m2, pc2, fp2, alt2, sp2, acc2, Sp.Rest(ts2, io), most, a, nv, Sp.replies(io), hk1,
    Qr.over(ru, Sure.Step(ru, Sure.Steps(ru, k1, c, most), most), m2, left2, pc2, fp2, alt2, sp2, two, acc2, b2, Sp.Rest(ts2, io), most, 6, a, nv, g2, hlive, r0, ha, hn, Qr.asked(m2, fp2, 6, a, r0, ha, {==})),
    Hsq.shut.of(ru, c, k1, T.Kept{0, left2, pc2, fp2, alt2, sp2, two, acc2, m2}, b2, ts2, io, most, hlive))

def stop6.none(+ru: Qr.Rule, +c: Md.Cfg, +k1: Nat, +m2: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +two: U32, +acc2: U32,
  +io: Sp.Streams, +most: U32,
  hk1: L.Le(k1, 1n), +g2: Lo.Big(m2), r0: Ov.Reads(m2, 0, 0, 6),
  hst: Aw.Stopped(Sure.Step(ru, Sure.Steps(ru, k1, c, most), most), m2, pc2, fp2, alt2, sp2, two, acc2, Sp.grants(io), Sp.inputs(io), Sp.replies(io))) ->
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), Hsq.Stop(ru, c, k, Oc.Outcome.no_result{}, Sp.replies(io), most))>:
  (+left2, (+b2, (+ts2, hlive))) = hst
  stop6.words(ru, c, k1, m2, pc2, fp2, alt2, sp2, two, acc2, left2, b2, ts2, io, most, hk1, g2, r0, hlive,
    Aw.word(m2, 3, g2, {==}), Aw.word(m2, 4, g2, {==}))

def GoStep(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc2: U32, -c: Md.Cfg, +m: Mm.Buffers, +acc: U32, -io: Sp.Streams, -most: U32) -> Data:
  +sp = Fr.Depth(cs)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n),
      K.P2(Kq.Same3(m, m2),
        K.P2(Own.Same125(m, m2),
          K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m2),
            Sp.InFrame(Sure.Steps(ru, k, c, most), m2, pc2, sp, top, bank, two, acc, io)))))>>

def TrapStep(+ru: Qr.Rule, -c: Md.Cfg, -qs: Md.Bytes(), -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), Hsq.Stop(ru, c, k, Oc.Outcome.no_result{}, qs, most))>

def goto.wrong.exec(+ru: Qr.Rule, +top: Nat, +two: U32, +sp: Nat, +bank: Bool,
  +place: U32, +gh: U32, +arity: U32, +f_arity: U32, +ee: U32,
  +c: Md.Cfg, +k: Nat, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +g2: Lo.Big(m2),
  +hat2: F.At(m2, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  up: Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, b, Sp.Rest(ts, io)),
  hins: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(Fr.Fp(sp, top, bank)), 65, ee, arity, place, gh, yl, yh)>>) ->
  TrapStep(ru, c, Sp.replies(io), most):
  (+yl, (+yh, ins)) = hins
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +m3 = Sv.Spirv.with_control(m2, 0, 6)
  +hw = Lo.wrote(m2, 0, 6, g2, {==})
  +g3 = Lo.big.move(m2, m3, g2, W.size(m2, 0, 0, 6, m3, 0, hw))
  +r0_3 = W.there(m2, 0, 0, 6, m3, hw)
  +hst = Qr.ending(ru, Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m3, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, up,
    Qr.none.ends(ru, 65, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, arity, place, gh, yl, yh, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, arity, place, gh, U32.from_nat(fp), m3,
      ins, Ch.goto.wrong(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, arity, place, gh, yl, yh, m2, f_arity, m3, hat2, ne, hw), Ch.goto.wrong(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, arity, place, gh, yl, yh, m2, f_arity, m3, hat2, ne, hw), ({==}, {==}), ({==}, {==})),
    Own.stop6.quiet(m3, most, r0_3))
  stop6.none(ru, c, k, m3, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, io, most, hk, g3, r0_3, hst)

def goto.wrong.woke(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +sp: Nat, +bank: Bool,
  +g: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +f_arity: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  hg: RefVal(ru, two, g, n, place, gh, m, Fr.Fp(sp, top, bank)),
  hat: F.At(m, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto{}, g, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  wk: Spq.WokeCalm(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io, most)) ->
  TrapStep(ru, c, Sp.replies(io), most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, ((+g2, _), up))))))))) = wk
  +fp = Fr.Fp(sp, top, bank)
  +s3 = Kq.low(ws, m, m2, lw)
  +hg2 = ref.val.low(ru, two, g, ws, n, place, gh, m, m2, fp, lw, hg)
  +hat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, place), Me.Read(m, 3, place), Some{f_arity}, Kq.read(m, m2, place, s3), hat)
  +hb2 = Kq.block(Con{Cd.Instr{Ma.Op.goto{}, g, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, rest}, n, m, m2, pc, kc, s3, hb)
  +at = U32.sub(kc, pc)
  +ee_eq = H.u32.zero.or(De.Mode.e(Cd.Ref.mode(g, at)))
  +he0 : {N.fits(Nms.n20(), U32.to_nat(U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), De.Mode.e(Cd.Ref.mode(g, at)), ee_eq) : {N.fits(Nms.n20(), U32.to_nat(_)) == True{} : Bool}; cell.fits20(ru, two, g, at, n, place, gh, m2, fp, hg2))
  +hins0 = block.ins.x(ru, two, Ma.Op.goto{}, g, 0, Cd.Word32.k{arity}, rest, n, m2, pc, kc, fp, place, gh, he0,
    +j => +k0 => eq => Equal.trans(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), De.Mode.e(Cd.Ref.mode(g, at)), U32.from_nat(k0), ee_eq, Equal.cong(Cd.Ref, U32, r => De.Mode.e(Cd.Ref.mode(r, at)), g, Cd.Ref.cell{j, k0}, eq)),
    hg2, hb2)
  +en = Own.number.k(n, arity)
  +hins = {(%en : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), 65, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), _, place, gh, yl, yh)>>; hins0) :
    Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), 65, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), arity, place, gh, yl, yh)>>}
  goto.wrong.exec(ru, top, two, sp, bank, place, gh, arity, f_arity, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), c, k, m2, pc, acc, left, b, ts, io, most, hk, g2, hat2, ne, up, hins)

def goto.wrong.step(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +f_arity: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hg: RefVal(ru, two, g, n, place, gh, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hat: F.At(m, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto{}, g, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs, xs, qs)) ->
  TrapStep(ru, c, qs, most):
  (calm, (hr, _)) = hi
  +sp = Fr.Depth(cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  goto.wrong.woke(ru, n, top, two, sp, bank, g, place, gh, arity, f_arity, rest, c, m, pc, kc, acc, Sp.Streams{gs, xs, qs}, most, hg, hat, ne, hb,
    Spq.wake.calm(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at))

def goto_one.wrong.woke(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +sp: Nat, +bank: Bool,
  +g: Cd.Ref, +y: Cd.Ref, +i: Nat, +place: U32, +gh: U32, +yl: U32, +yh: U32, +arity: U32, +f_arity: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hfi: {N.fits(Nms.n20(), i) == True{} : Bool},
  +hg_nc: Own.NonCell(g), +hy_nc: Own.NonCell(y),
  hg: RefVal(ru, two, g, n, place, gh, m, Fr.Fp(sp, top, bank)),
  hy: RefVal(ru, two, y, n, yl, yh, m, Fr.Fp(sp, top, bank)),
  +hat: F.At(m, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  wk: Spq.WokeCalm(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io, most)) ->
  TrapStep(ru, c, Sp.replies(io), most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, ((+g2, _), up))))))))) = wk
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +s3 = Kq.low(ws, m, m2, lw)
  +hg2 = ref.val.low(ru, two, g, ws, n, place, gh, m, m2, fp, lw, hg)
  +hy2 = ref.val.low(ru, two, y, ws, n, yl, yh, m, m2, fp, lw, hy)
  +hat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, place), Me.Read(m, 3, place), Some{f_arity}, Kq.read(m, m2, place, s3), hat)
  +hb2 = Kq.block(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}}, rest}, n, m, m2, pc, kc, s3, hb)
  +ins0 = block.ins.xy.nc(ru, two, Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}, rest, n, m2, pc, kc, fp, place, gh, yl, yh, hg_nc, hy_nc, Own.fits20.from_nat(i, hfi), hg2, hy2, hb2)
  +en = Own.number.k(n, arity)
  +ins = {(%en : Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), 66, U32.from_nat(i), _, place, gh, yl, yh); ins0) :
    Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), 66, U32.from_nat(i), arity, place, gh, yl, yh)}
  +m3 = Sv.Spirv.with_control(m2, 0, 6)
  +hw = Lo.wrote(m2, 0, 6, g2, {==})
  +g3 = Lo.big.move(m2, m3, g2, W.size(m2, 0, 0, 6, m3, 0, hw))
  +r0_3 = W.there(m2, 0, 0, 6, m3, hw)
  +hst = Qr.ending(ru, Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m3, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, up,
    Qr.none.ends(ru, 66, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), arity, place, gh, yl, yh, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, arity, place, gh, U32.from_nat(fp), m3,
      ins, Ch.goto_one.wrong(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), arity, place, gh, yl, yh, m2, f_arity, m3, hat2, ne, hw), Ch.goto_one.wrong(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), arity, place, gh, yl, yh, m2, f_arity, m3, hat2, ne, hw), ({==}, {==}), ({==}, {==})),
    Own.stop6.quiet(m3, most, r0_3))
  stop6.none(ru, c, k, m3, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, io, most, hk, g3, r0_3, hst)

def goto_one.wrong.step(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Cd.Ref, +y: Cd.Ref, +i: Nat, +place: U32, +gh: U32, +yl: U32, +yh: U32, +arity: U32, +f_arity: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hfi: {N.fits(Nms.n20(), i) == True{} : Bool},
  +hg_nc: Own.NonCell(g), +hy_nc: Own.NonCell(y),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hg: RefVal(ru, two, g, n, place, gh, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hy: RefVal(ru, two, y, n, yl, yh, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hat: F.At(m, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs, xs, qs)) ->
  TrapStep(ru, c, qs, most):
  (calm, (hr, _)) = hi
  +sp = Fr.Depth(cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  goto_one.wrong.woke(ru, n, top, two, sp, bank, g, y, i, place, gh, yl, yh, arity, f_arity, rest, c, m, pc, kc, acc, Sp.Streams{gs, xs, qs}, most, hfi, hg_nc, hy_nc, hg, hy, hat, ne, hb,
    Spq.wake.calm(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at))

def trap.exec(+ru: Qr.Rule, +top: Nat, +two: U32, +sp: Nat, +bank: Bool,
  +c: Md.Cfg, +k: Nat, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +g2: Lo.Big(m2),
  up: Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, b, Sp.Rest(ts, io)),
  hins: Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(Fr.Fp(sp, top, bank)), 70, 0, 6, xl, xh, yl, yh)>>>>) ->
  TrapStep(ru, c, Sp.replies(io), most):
  (+xl, (+xh, (+yl, (+yh, ins)))) = hins
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +m3 = Sv.Spirv.with_control(m2, 3, xl)
  +hw1 = Lo.wrote(m2, 3, xl, g2, {==})
  +g3 = Lo.big.move(m2, m3, g2, W.size(m2, 0, 3, xl, m3, 0, hw1))
  +m4 = Sv.Spirv.with_control(m3, 4, yl)
  +hw2 = Lo.wrote(m3, 4, yl, g3, {==})
  +g4 = Lo.big.move(m3, m4, g3, W.size(m3, 0, 4, yl, m4, 0, hw2))
  +m5 = Sv.Spirv.with_control(m4, 0, 6)
  +hw3 = Lo.wrote(m4, 0, 6, g4, {==})
  +g5 = Lo.big.move(m4, m5, g4, W.size(m4, 0, 0, 6, m5, 0, hw3))
  +r0_5 = W.there(m4, 0, 0, 6, m5, hw3)
  +hst = Qr.ending(ru, Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m5, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, up,
    Qr.none(ru, 70, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, 0, 6, xl, xh, yl, yh, m2, True{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, 6, xl, xh, U32.from_nat(fp), m5,
      ins, Ch.host(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, 0, 6, xl, xh, yl, yh, m2, m3, m4, m5, hw1, hw2, hw3), ({==}, {==}), ({==}, {==})),
    Own.stop6.quiet(m5, most, r0_5))
  stop6.none(ru, c, k, m5, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, io, most, hk, g5, r0_5, hst)

def trap.woke(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +sp: Nat, +bank: Bool,
  +rest: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}}, rest}, n, m, pc, kc),
  wk: Spq.WokeCalm(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io, most)) ->
  TrapStep(ru, c, Sp.replies(io), most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, ((+g2, _), up))))))))) = wk
  +fp = Fr.Fp(sp, top, bank)
  +s3 = Kq.low(ws, m, m2, lw)
  +hb2 = Kq.block(Con{Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}}, rest}, n, m, m2, pc, kc, s3, hb)
  +hins0 = block.ins.none(ru, two, Ma.Op.host{}, 0, Cd.Word32.k{6}, rest, n, m2, pc, kc, fp, {==}, hb2)
  +en = Own.number.k(n, 6)
  +hins = {(%en : Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), 70, 0, _, xl, xh, yl, yh)>>>>; hins0) :
    Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, U32.from_nat(fp), 70, 0, 6, xl, xh, yl, yh)>>>>}
  trap.exec(ru, top, two, sp, bank, c, k, m2, pc, acc, left, b, ts, io, most, hk, g2, up, hins)

def trap.step(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Host.put(6, Cd.Ref.any{}, Cd.Ref.any{}, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs, xs, qs)) ->
  TrapStep(ru, c, qs, most):
  (calm, (hr, _)) = hi
  +sp = Fr.Depth(cs)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}}
  +hba : Bl.Block(Con{ins0, Own.Out.xs(r)}, n, m, pc, kc) = (%Own.out.ins.xs(r, ins0) : Bl.Block(_, n, m, pc, kc); hb)
  trap.woke(ru, n, top, two, sp, bank, Own.Out.xs(r), c, m, pc, kc, acc, Sp.Streams{gs, xs, qs}, most, hba,
    Spq.wake.calm(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop), at))
