import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Spirv/impl.bend as Sv
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Book/impl.bend as Bk
import ../../../Names/impl.bend as Nm
import ../../../Names/proof.bend as Nmp
import ../../../Native/impl.bend as Nt
import ../../../Native/proofs/calc.bend as Nc
import ../../../Native/proofs/count.bend as Cn
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/program.bend as Rp
import ../../shared/word.bend as Wo
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/writes.bend as W
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/floats/group.bend as Gr
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ../../Code/proofs/made.bend as Mk
import ../impl.bend as Lk
import ../spec.bend as Ls
import ./rel.bend as Re
import ./decode.bend as De
import ./state.bend as St
import ./frames.bend as Fr
import ./block.bend as Bl
import ./step.bend as Sp
import ./refs.bend as Rf
import ./writes.bend as Wr
import ./nums.bend as Ln
import ./layout.bend as Ly
import ./host_step.bend as Hs
import ./exp.bend as Ex
import ./exp_wits.bend as Ew
import ./cells.bend as Ce
import ./grow.bend as Gw
import ./control.bend as Ct
import ./turn.bend as Tu
import ./prog_ok.bend as Pk
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/arith.bend as A1
import ../../../../Shared/proofs/half.bend as Zhalf
import ../../../../Shared/proofs/limits.bend as Zlimits
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/logic.bend as Lo1
import ./tests.bend as Stests
import ./ops_base.bend as Sops_ba
import ./boot.bend as Sboot
import ../../Machine/proofs/floats/numbers.bend as Num
import ../../Machine/proofs/run.bend as Run
import ../../Shader/impl.bend as Imp
import ../../Machine/proofs/words.bend as Wor
import ./terms.bend as Te
import ../../Build/proofs/terms.bend as Te2
import ../../Machine/proofs/terms.bend as Te3

# L8 Instruction Execution Support (`ins_step.bend`)
# ==================================================
#
# Shared contract types (`ProgEnv`, `StateInv`, `AllTrue`, `OpenAllTrue`, `CallWrong`,
# `CallMore`, `CallTrap`, `CallRet`, `CallOut`, `ExecFn`), `StateInv` preservation,
# `ProgEnv` lookup + `InstrWordsOk` + `ScrubExp`/`ScrubTest` bridges, `Cd.Ins.code`
# `CountOk`/`Out.top`/`Peel` lemmas, bounded `Same125` control wrappers, and
# single-instruction `StateInv` adapters for `ins.bend`.

# Section 1: Contract Types, `StateInv`, `OpenAllTrue`, and `Aw.At` -> `Md.Cfg.on`
# --------------------------------------------------------------------------------

def Give.Const(+ct: Nt.Cell, vs: List<&2, Nt.Wd>, r: Cd.Out) -> Cd.Out:
  Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Te.const.k(ct), List.length(&2, Nt.Wd, vs), r)

def add.mode(+kc1: U32, +re: Cd.Ref, +pc1: U32) -> U32:
  U32.add(kc1, Bl.Mode.consts(Te.mode.of2(re, kc1, pc1), Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc1, pc1), Cd.Mode.size(Te.mode.of2(re, kc1, pc1))))))

def Give.new(+ct: Nt.Cell, es: List<&2, Nt.Exp>, vs: List<&2, Nt.Wd>, r: Cd.Out) -> Cd.Out:
  Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Te2.k.Low8(es), Te.high.of2(ct)}, List.length(&2, Nt.Wd, vs), r)

def add.budget(x: Nt.Exp, y: Nt.Exp) -> Nat:
  Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n))

def add.of3(acc2: List<&2, Nt.Wd>, wrest: List<&2, Nt.Wd>) -> Nat:
  Nat.add(List.length(&2, Nt.Wd, acc2), 1n+List.length(&2, Nt.Wd, wrest))

def e.mode(x: Nt.Exp, t: Nat, at2: U32) -> U32:
  De.Mode.e(Cd.Ref.mode(Cd.Exp.ref(x, True{}, t), at2))

def add.of2(sp: Nat, two: U32) -> U32:
  U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two))

def const.k() -> Cd.Ref:
  Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}

def put.steps(o: Nt.Test, +x: Nt.Exp, +vs: List<&2, Nt.Wd>, y: Nt.Exp, +h0: Cd.Out, m0: Cd.Out) -> Cd.Out:
  Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs)))), Cd.Out.count(h0), Cd.Out.count(m0), h0)

def ProgEnv(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels, +m: Mm.Buffers) -> Data:
  +bs = Ls.Source.bodies(c)
  +n : Re.Nums = Re.Nums.trie(ps, ls)
  K.P2(K.Yes(Te.is_valid.program(c, ds)),
    K.P2(Li.Le(8n, top),
      K.P2(K.Yes(N.fits(24n, top)),
        K.P2(Pk.BodiesLocalsLe(bs, top),
          K.P2(Ln.BodiesPlaces(bs, n),
            K.P2(Ln.LabelsOk(Lk.Labels.trie(ls), Ln.Labels.n(ls)),
              K.P2(Ln.BodiesLabels(bs, n),
                K.P2(Ln.DistinctKeys(bs),
                  Ly.BodiesIn(bs, n, m)))))))))

def StateInv(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +most: U32) -> Data:
  K.P2(Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, max, Nil{}}, vs, cs, bank, m),
    K.P2(Ov.Reads(m, 0, 5, 0),
      K.P2(Ce.FlatZero(m, Te.length.of6(ws)),
        K.P2(Gw.SizeBound(m, 1, most),
          K.P2(Gw.SizeBound(m, 2, most),
            K.P2(Li.Le(1n, pg), Li.Le(List.length(&2, Nt.Wd, gs_r), 8n)))))))

def StateInv.of2(n: Re.Nums, +top: Nat, ws_m: List<&2, Nt.Wd>, gs_r: List<&2, Nt.Wd>, pg: Nat, +most: U32, vs: List<&2, Nt.Wd>, cs: List<&2, Fr.Saved>, bank: Bool, m: Mm.Buffers) -> Data:
  StateInv(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most)


def AllTrue(bs: List<&2, Bool>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2(K.Yes(b), AllTrue(rest))

def OpenAllTrue(+gs: List<&2, Maybe<&2, Nat>>, +oks: List<&2, Bool>) -> Data:
  Bool.pick(Data, Sv.Spirv.grants(gs), AllTrue(oks), Unit)

def Program.funs(c: Rp.Source) -> List<&2, Nt.Fun>:
  match c:
    case Rp.Source{rs, ss, ps}:
      List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps))
# Basic `two` equality and `StateInv` accessors / preservers
# ----------------------------------------------------------


def state_inv.inv(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +most: U32,
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) ->
  Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, max, Nil{}}, vs, cs, bank, m):
  (hi, _) = h
  hi

def state_inv.r5(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +most: U32,
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) -> Ov.Reads(m, 0, 5, 0):
  (_, (r5, _)) = h
  r5

def state_inv.inv5(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +most: U32,
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) ->
  Ce.Inv5(n, top, two, Nt.State{ws, gs_r, pg, max, Nil{}}, vs, cs, bank, m):
  (hi, (r5, _)) = h
  (hi, r5)

def state_inv.fz(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +most: U32,
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) ->
  Ce.FlatZero(m, Te.length.of6(ws)):
  (_, (_, (fz, _))) = h
  fz

def state_inv.sb1(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +most: U32,
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) -> Gw.SizeBound(m, 1, most):
  (_, (_, (_, (sb1, _)))) = h
  sb1

def state_inv.sb2(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +most: U32,
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) -> Gw.SizeBound(m, 2, most):
  (_, (_, (_, (_, (sb2, _))))) = h
  sb2

def state_inv.pg1(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +most: U32,
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) -> Li.Le(1n, pg):
  (_, (_, (_, (_, (_, (pg1, _)))))) = h
  pg1

def state_inv.gs8(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +most: U32,
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) -> Li.Le(List.length(&2, Nt.Wd, gs_r), 8n):
  (_, (_, (_, (_, (_, (_, gs8)))))) = h
  gs8

def gs8.of2(n: Re.Nums, top: Nat, two: U32, ws_m: List<&2, Nt.Wd>, gs_r: List<&2, Nt.Wd>, pg: Nat, +most: U32, vs: List<&2, Nt.Wd>, cs: List<&2, Fr.Saved>, bank: Bool, m: Mm.Buffers, hsi: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most)) -> Li.Le(List.length(&2, Nt.Wd, ( gs_r)), 8n):
  state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi)


def state_inv.ws_fits31(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +most: U32,
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) ->
  K.Yes(N.fits(31n, List.length(&2, Nt.Wd, ws))):
  ((_, (_, ((_, (hws, ((+q, (_, (hlt_q, (hsz, _)))), _))), _))), _) = h
  Tu.words.len.fits31(ws, n, m, 1, q, Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q)), hsz, hws)

def size_bound.to_hq(+m: Mm.Buffers, +b: U32, +most: U32, sb: Gw.SizeBound(m, b, most)) ->
  @+q: Nat -> {W.Size(m, b) == Some{Te.mul.of2(q)} : Maybe<&2, U32>} ->
    K.Yes(Nat.is_lt(q, 65536n)) -> Li.Le(q, U32.to_nat(most)):
  q => hsz => hlt => Gw.size.bound.at(m, b, most, q, sb, hsz, hlt)

def same_buf.size(+m: Mm.Buffers, +m2: Mm.Buffers, +b: U32,
  e: {Mm.Buffers.at(m2, b) == Mm.Buffers.at(m, b) : Maybe<&2, Mm.Buffer>}) ->
  {W.Size(m2, b) == W.Size(m, b) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, mb => Maybe.map(&2, Mm.Buffer, U32, d => Mm.Buffer.size(d), mb),
    Mm.Buffers.at(m2, b), Mm.Buffers.at(m, b), e)

def state_inv.of_same125(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +cs2: List<&2, Fr.Saved>, +bank: Bool, +bank2: Bool,
  +m: Mm.Buffers, +m2: Mm.Buffers, +most: U32,
  s125: Ct.Same125(m, m2),
  hi2: Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, max, Nil{}}, vs2, cs2, bank2, m2),
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) ->
  StateInv(n, top, two, ws, gs_r, pg, max, vs2, cs2, bank2, m2, most):
  (s1, (+s2, er5)) = s125
  (_, (r5, (fz, (sb1, (sb2, (pg1, gs8)))))) = h
  (hi2,
    (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 5), Me.Read(m, 0, 5), Some{0}, er5, r5),
      (Ce.flat.zero.move(m, m2, Te.length.of6(ws), s2, fz),
        (Gw.size.bound.same(m, m2, 1, most, same_buf.size(m, m2, 1, s1), sb1),
          (Gw.size.bound.same(m, m2, 2, most, same_buf.size(m, m2, 2, s2), sb2),
            (pg1, gs8))))))

def state_inv.of_exp(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +m2: Mm.Buffers, +most: U32,
  sm: Ex.SameMem(List.length(&2, Fr.Saved, cs), top, bank, m, m2),
  hi2: Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, max, Nil{}}, vs2, cs, bank, m2),
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) ->
  StateInv(n, top, two, ws, gs_r, pg, max, vs2, cs, bank, m2, most):
  state_inv.of_same125(n, top, two, ws, gs_r, pg, max, vs, vs2, cs, cs, bank, bank, m, m2, most,
    {\{Tuple: s1 => \{Tuple: s2 => \{Tuple: r5 => _ => (s1, (s2, r5)); \{}}; \{}}; \{}} : @sm2: Ex.SameMem(List.length(&2, Fr.Saved, cs), top, bank, m, m2) -> Ct.Same125(m, m2)}(sm), hi2, h)

def state_inv.of_cells(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +ws2: List<&2, Nt.Wd>,
  +gs_r: List<&2, Nt.Wd>, +gs_r2: List<&2, Nt.Wd>, +pg: Nat, +max: Nat,
  +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +m2: Mm.Buffers, +most: U32,
  +eflat: {Nt.Mem.get(ws2, Nt.Flat.at()) == Nt.Mem.get(ws, Nt.Flat.at()) : Nt.Wd},
  +hgs2: Li.Le(List.length(&2, Nt.Wd, gs_r2), 8n),
  sm: Ce.SameMem(m, m2),
  hi5: Ce.Inv5(n, top, two, Nt.State{ws2, gs_r2, pg, max, Nil{}}, vs2, cs, bank, m2),
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) ->
  StateInv(n, top, two, ws2, gs_r2, pg, max, vs2, cs, bank, m2, most):
  (s2, (sz1, sz2)) = sm
  (hi2, r5_2) = hi5
  (_, (_, (fz, (sb1, (sb2, (pg1, _)))))) = h
  (hi2,
    (r5_2,
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(ws2, Nt.Flat.at()), Nt.Mem.get(ws, Nt.Flat.at()), eflat) :
          Ce.FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.ws(_)));
        Ce.flat.zero.move(m, m2, Te.length.of6(ws), s2, fz)),
        (Gw.size.bound.same(m, m2, 1, most, sz1, sb1),
          (Gw.size.bound.same(m, m2, 2, most, sz2, sb2),
            (pg1, hgs2))))))

def state_inv.of_flat(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +ws2: List<&2, Nt.Wd>,
  +gs_r: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +m2: Mm.Buffers, +most: U32,
  sf: Ce.SameFlat(m, m2),
  hi5: Ce.Inv5(n, top, two, Nt.State{ws2, gs_r, pg, max, Nil{}}, vs2, cs, bank, m2),
  fz2: Ce.FlatZero(m2, Te.length.of6(ws2)),
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) ->
  StateInv(n, top, two, ws2, gs_r, pg, max, vs2, cs, bank, m2, most):
  (_, (sz1, sz2)) = sf
  (hi2, r5_2) = hi5
  (_, (_, (_, (sb1, (sb2, (pg1, gs8)))))) = h
  (hi2,
    (r5_2,
      (fz2,
        (Gw.size.bound.same(m, m2, 1, most, sz1, sb1),
          (Gw.size.bound.same(m, m2, 2, most, sz2, sb2),
            (pg1, gs8))))))

# Extract Md.Cfg.on from Aw.At (used for CallMore at nf = 0)
def at.cfg.on(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(),
  hat: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) ->
  Sigma<&2, &2, List<&2, U32>, vs_on => Sigma<&2, &2, Mm.Buffers, mb_on =>
    Sigma<&2, &2, Nat, b_on => Sigma<&2, &2, Md.Rest, r_on =>
      {c == Md.Cfg.on{vs_on, mb_on, b_on, r_on} : Md.Cfg}>>>>:
  (+up, (+left, (+b, (+ts, ((+o, ec), _))))) = hat
  (Lv.Vars(T.Kept{Bool.pick(U32, up, 1, 0), left, pc, fp, alt, sp, two, acc, m}, o),
    (m, (b, (Md.Rest{ts, gs, xs, qs}, ec))))

def open_all_true.nil(+gs: List<&2, Maybe<&2, Nat>>) -> OpenAllTrue(gs, Nil{}):
  By.bool(Sv.Spirv.grants(gs), g => Bool.pick(Data, g, Unit, Unit), Unit{}, Unit{})

def open_all_true.one(+gs: List<&2, Maybe<&2, Nat>>, +b: Bool,
  hb: K.Yes(Sv.Spirv.grants(gs)) -> K.Yes(b)) ->
  OpenAllTrue(gs, [b]):
  {\{True: et => (hb(et), Unit{}); \{False: _ => Unit{}; \{}}} : @g2: Bool -> @eg2: {Sv.Spirv.grants(gs) == g2 : Bool} -> Bool.pick(Data, g2, K.P2(K.Yes(b), Unit), Unit)}(Sv.Spirv.grants(gs), {==})

# Section 2: `ProgEnv` Lookup, `InstrWordsOk`, and `ScrubExp` / `ScrubTest`
# -------------------------------------------------------------------------

# Relating `Ls.Source.bodies(c)` to `Ls.Funs.bodies(Program.funs(c), Nil{})`
def FunsBodies(fs: List<&2, Nt.Fun>) -> List<&2, Cd.Body>:
  Ls.Funs.bodies(fs, Nil{})

def funs_bodies.acc(fs: List<&2, Nt.Fun>, +r: List<&2, Cd.Body>) ->
  {Ls.Funs.bodies(fs, r) == List.append(&2, Cd.Body, FunsBodies(fs), r) : List<&2, Cd.Body>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, rest}:
      %funs_bodies.acc(rest, r) : {Con{Cd.Fun.body(f), Ls.Funs.bodies(rest, r)} == Con{Cd.Fun.body(f), _} : List<&2, Cd.Body>}
      {==}

def funs_bodies.app(a: List<&2, Nt.Fun>, +b: List<&2, Nt.Fun>) ->
  {FunsBodies(List.append(&2, Nt.Fun, a, b)) == List.append(&2, Cd.Body, FunsBodies(a), FunsBodies(b)) : List<&2, Cd.Body>}:
  match a:
    case Nil{}:
      {==}
    case Con{+f, rest}:
      %funs_bodies.app(rest, b) : {Con{Cd.Fun.body(f), FunsBodies(List.append(&2, Nt.Fun, rest, b))} == Con{Cd.Fun.body(f), _} : List<&2, Cd.Body>}
      {==}

def parts_bodies.acc(ps: List<&2, Nt.Part>, +r: List<&2, Cd.Body>) ->
  {Ls.Parts.bodies(ps, r) == List.append(&2, Cd.Body, FunsBodies(Nt.Parts.funs(ps)), r) : List<&2, Cd.Body>}:
  match ps:
    case Nil{}:
      {==}
    case Con{Nt.Part{_, +fs}, +rest}:
      -t4 = FunsBodies(List.append(&2, Nt.Fun, fs, Nt.Parts.funs(rest)))
      +t2 = Ls.Parts.bodies(rest, r)
      -t5 = Ls.Funs.bodies(fs, t2)
      -t1 = FunsBodies(Nt.Parts.funs(rest))
      -t3 = List.append(&2, Cd.Body, FunsBodies(fs), t1)
      +p1 = funs_bodies.acc(fs, t2)
      +p2 = Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, zs => List.append(&2, Cd.Body, FunsBodies(fs), zs),
        t2, List.append(&2, Cd.Body, t1, r), parts_bodies.acc(rest, r))
      +p3 = Equal.sym(List<&2, Cd.Body>,
        List.append(&2, Cd.Body, t3, r),
        List.append(&2, Cd.Body, FunsBodies(fs), List.append(&2, Cd.Body, t1, r)),
        K.app.assoc(Cd.Body, FunsBodies(fs), t1, r))
      +p4 = Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, zs => Te.append.of2(zs, r),
        t3,
        t4,
        Equal.sym(List<&2, Cd.Body>, t4,
          t3, funs_bodies.app(fs, Nt.Parts.funs(rest))))
      %p4 : {t5 == _ : List<&2, Cd.Body>}
      %p3 : {t5 == _ : List<&2, Cd.Body>}
      %p2 : {t5 == _ : List<&2, Cd.Body>}
      p1

def locals.app.l(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +top: Nat,
  h: Pk.BodiesLocalsLe(Te.append.of2(xs, ys), top)) -> Pk.BodiesLocalsLe(xs, top):
  match xs h:
    case Nil{} _: Unit{}
    case Con{Cd.Body{_, _, _, _}, rest} Tuple{h0, hr}: (h0, locals.app.l(rest, ys, top, hr))

def locals.app.r(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +top: Nat,
  h: Pk.BodiesLocalsLe(Te.append.of2(xs, ys), top)) -> Pk.BodiesLocalsLe(ys, top):
  match xs h:
    case Nil{} h0: h0
    case Con{Cd.Body{_, _, _, _}, rest} Tuple{_, hr}: locals.app.r(rest, ys, top, hr)

def locals.app.i(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +top: Nat,
  hx: Pk.BodiesLocalsLe(xs, top), hy: Pk.BodiesLocalsLe(ys, top)) -> Pk.BodiesLocalsLe(Te.append.of2(xs, ys), top):
  match xs hx:
    case Nil{} _: hy
    case Con{Cd.Body{_, _, _, _}, rest} Tuple{h0, hr}: (h0, locals.app.i(rest, ys, top, hr, hy))

def places.app.l(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +n: Re.Nums,
  h: Ln.BodiesPlaces(Te.append.of2(xs, ys), n)) -> Ln.BodiesPlaces(xs, n):
  match xs h:
    case Nil{} _: Unit{}
    case Con{Cd.Body{_, _, _, _}, rest} Tuple{h0, hr}: (h0, places.app.l(rest, ys, n, hr))

def places.app.r(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +n: Re.Nums,
  h: Ln.BodiesPlaces(Te.append.of2(xs, ys), n)) -> Ln.BodiesPlaces(ys, n):
  match xs h:
    case Nil{} h0: h0
    case Con{Cd.Body{_, _, _, _}, rest} Tuple{_, hr}: places.app.r(rest, ys, n, hr)

def places.app.i(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +n: Re.Nums,
  hx: Ln.BodiesPlaces(xs, n), hy: Ln.BodiesPlaces(ys, n)) -> Ln.BodiesPlaces(Te.append.of2(xs, ys), n):
  match xs hx:
    case Nil{} _: hy
    case Con{Cd.Body{_, _, _, _}, rest} Tuple{h0, hr}: (h0, places.app.i(rest, ys, n, hr, hy))

def labels.app.l(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +n: Re.Nums,
  h: Ln.BodiesLabels(Te.append.of2(xs, ys), n)) -> Ln.BodiesLabels(xs, n):
  match xs h:
    case Nil{} _: Unit{}
    case Con{Cd.Body{_, _, _, _}, rest} Tuple{h0, hr}: (h0, labels.app.l(rest, ys, n, hr))

def labels.app.r(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +n: Re.Nums,
  h: Ln.BodiesLabels(Te.append.of2(xs, ys), n)) -> Ln.BodiesLabels(ys, n):
  match xs h:
    case Nil{} h0: h0
    case Con{Cd.Body{_, _, _, _}, rest} Tuple{_, hr}: labels.app.r(rest, ys, n, hr)

def labels.app.i(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +n: Re.Nums,
  hx: Ln.BodiesLabels(xs, n), hy: Ln.BodiesLabels(ys, n)) -> Ln.BodiesLabels(Te.append.of2(xs, ys), n):
  match xs hx:
    case Nil{} _: hy
    case Con{Cd.Body{_, _, _, _}, rest} Tuple{h0, hr}: (h0, labels.app.i(rest, ys, n, hr, hy))

def bin.app.l(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers,
  h: Ly.BodiesIn(Te.append.of2(xs, ys), n, m)) -> Ly.BodiesIn(xs, n, m):
  match xs h:
    case Nil{} _: Unit{}
    case Con{_, rest} Tuple{h0, hr}: (h0, bin.app.l(rest, ys, n, m, hr))

def bin.app.r(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers,
  h: Ly.BodiesIn(Te.append.of2(xs, ys), n, m)) -> Ly.BodiesIn(ys, n, m):
  match xs h:
    case Nil{} h0: h0
    case Con{_, rest} Tuple{_, hr}: bin.app.r(rest, ys, n, m, hr)

def bin.app.i(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers,
  hx: Ly.BodiesIn(xs, n, m), hy: Ly.BodiesIn(ys, n, m)) -> Ly.BodiesIn(Te.append.of2(xs, ys), n, m):
  match xs hx:
    case Nil{} _: hy
    case Con{_, rest} Tuple{h0, hr}: (h0, bin.app.i(rest, ys, n, m, hr, hy))

def fn.eq.is(a: Nt.Fn, b: Nt.Fn, h: K.Yes(Nt.Fn.is_eq(a, b))) -> {a == b : Nt.Fn}:
  match a b h:
    case Nt.Fn.def{+s1, +k1, +u1} Nt.Fn.def{+s2, +k2, +u2} +h0:
      +t2 = Sd.Name.is_eq(k1, k2)
      +t1 = Nt.Side.is_eq(s1, s2)
      +h1 = K.and.l(t1 && t2, Nat.is_eq(u1, u2), h0)
      +hu = K.and.r(t1 && t2, Nat.is_eq(u1, u2), h0)
      +hs = K.and.l(t1, t2, h1)
      +hk = K.and.r(t1, t2, h1)
      %{\{Nt.Side.call: \{Nt.Side.call: _ => {==}; \{Nt.Side.value: hf2 => K.ff({Nt.Side.call{} == Nt.Side.value{} : Nt.Side}, hf2); \{Nt.Side.tree: hf2 => K.ff({Nt.Side.call{} == Nt.Side.tree{} : Nt.Side}, hf2); \{}}}}; \{Nt.Side.value: \{Nt.Side.value: _ => {==}; \{Nt.Side.call: hf2 => K.ff({Nt.Side.value{} == Nt.Side.call{} : Nt.Side}, hf2); \{Nt.Side.tree: hf2 => K.ff({Nt.Side.value{} == Nt.Side.tree{} : Nt.Side}, hf2); \{}}}}; \{Nt.Side.tree: \{Nt.Side.tree: _ => {==}; \{Nt.Side.call: hf2 => K.ff({Nt.Side.tree{} == Nt.Side.call{} : Nt.Side}, hf2); \{Nt.Side.value: hf2 => K.ff({Nt.Side.tree{} == Nt.Side.value{} : Nt.Side}, hf2); \{}}}}; \{}}}} : @a2: Nt.Side -> @b2: Nt.Side -> @h2: K.Yes(Nt.Side.is_eq(a2, b2)) -> {a2 == b2 : Nt.Side}}(s1, s2, hs) : {a == Nt.Fn.def{_, k2, u2} : Nt.Fn}
      %Nmp.name.eq(k1, k2, hk) : {a == Nt.Fn.def{s1, _, u2} : Nt.Fn}
      %K.eq.nat(u1, u2, hu) : {a == Nt.Fn.def{s1, k1, _} : Nt.Fn}
      {==}
    case Nt.Fn.rt{+u1} Nt.Fn.rt{+u2} h0:
      Equal.cong(Nat, Nt.Fn, u => Nt.Fn.rt{u}, u1, u2, K.eq.nat(u1, u2, h0))
    case Nt.Fn.def{_, _, _} Nt.Fn.rt{_} hf:
      K.ff({a == b : Nt.Fn}, hf)
    case Nt.Fn.rt{_} Nt.Fn.def{_, _, _} hf:
      K.ff({a == b : Nt.Fn}, hf)

def FunProps(+all_fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +top: Nat, +n: Re.Nums, +m: Mm.Buffers, +f: Nt.Fn, +arity: Nat, +body: Nt.Ins) -> Data:
  +b = Cd.Fun.body(Nt.Fun{f, arity, body})
  +ws = Ly.Body.ws(b)
  K.P2(K.Yes(Nat.is_lt(arity, Nt.Fun.limit())),
    K.P2(K.Yes(Nt.Ins.is_valid(body, arity, all_fs, ds, Nt.Fn.depth(f, ds))),
      K.P2(Li.Le(Ex.Out.top(Te.code.Out(body, arity)), top),
        K.P2(Ln.WordsPlaces(ws, n),
          K.P2(Ln.WordsLabels(ws, n),
            Ly.BodyIn(n, m, b))))))

def Body.top(b: Cd.Body) -> Nat:
  match b:
    case Cd.Body{_, top, _, _}:
      top

def out.body.top(o: Cd.Out, +f: Nt.Fn, +k: Nat) ->
  {Body.top(Cd.Out.body(o, f, k)) == Ex.Out.top(o) : Nat}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def Fun.body(f: Nt.Fun) -> Nt.Ins:
  match f:
    case Nt.Fun{_, _, c}: c

def bodies.locals.head(b: Cd.Body, +rest: List<&2, Cd.Body>, +top: Nat,
  h: Pk.BodiesLocalsLe(Con{b, rest}, top)) -> Li.Le(Body.top(b), top):
  match b h:
    case Cd.Body{_, _, _, _} Tuple{h0, _}:
      h0

def bodies.locals.tail(b: Cd.Body, +rest: List<&2, Cd.Body>, +top: Nat,
  h: Pk.BodiesLocalsLe(Con{b, rest}, top)) -> Pk.BodiesLocalsLe(rest, top):
  match b h:
    case Cd.Body{_, _, _, _} Tuple{_, hr}:
      hr

def fun.find.props(gs: List<&2, Nt.Fun>, +all_fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +top: Nat, +n: Re.Nums, +m: Mm.Buffers,
  +f: Nt.Fn, +f0: Nt.Fn, +arity: Nat, +body: Nt.Ins,
  +hv: K.Yes(Nt.Fun.all_valid(gs, all_fs, ds)),
  +hl: Pk.BodiesLocalsLe(FunsBodies(gs), top),
  +hp: Ln.BodiesPlaces(FunsBodies(gs), n),
  +hlab: Ln.BodiesLabels(FunsBodies(gs), n),
  +hbi: Ly.BodiesIn(FunsBodies(gs), n, m),
  hfind: {Nt.Fun.find(gs, f) == Some{Nt.Fun{f0, arity, body}} : Maybe<&2, Nt.Fun>}) ->
  K.P2({f0 == f : Nt.Fn}, FunProps(all_fs, ds, top, n, m, f, arity, body)):
  match gs hv hl hp hlab hbi hfind:
    case Nil{} _ _ _ _ _ hf:
      K.none.some(Nt.Fun, K.P2({f0 == f : Nt.Fn}, FunProps(all_fs, ds, top, n, m, f, arity, body)), Nt.Fun{f0, arity, body}, hf)
    case Con{Nt.Fun{+g, +m0, +c0}, +rest} +hv0 +hl0 +hp0 +hlab0 Tuple{hbi0, hbi_r} hf:
      +t4: Nt.Fun = Nt.Fun{g, m0, c0}
      -t3: Nt.Fun = Nt.Fun{f0, arity, body}
      +t2 = FunsBodies(rest)
      +t1 = Nt.Ins.is_valid(c0, m0, all_fs, ds, Nt.Fn.depth(g, ds))
      +b0 = Cd.Fun.body(t4)
      +hv_head = K.and.l(Nat.is_lt(m0, Nt.Fun.limit()) && t1, Nt.Fun.all_valid(rest, all_fs, ds), hv0)
      +hv_rest = K.and.r(Nat.is_lt(m0, Nt.Fun.limit()) && t1, Nt.Fun.all_valid(rest, all_fs, ds), hv0)
      {\{True: et => es => (+efun = K.some.inj(Nt.Fun, t4, t3, es); +egf = fn.eq.is(g, f, et); +ef0 = Equal.trans(Nt.Fn, f0, g, f, Equal.sym(Nt.Fn, g, f0, Equal.cong(Nt.Fun, Nt.Fn, x => {\{Nt.Fun: g2 => _ => _ => g2; \{}} : @f2: Nt.Fun -> Nt.Fn}(x), t4, t3, efun)), egf); +em : {m0 == arity : Nat} = Equal.cong(Nt.Fun, Nat, x => {\{Nt.Fun: _ => n2 => _ => n2; \{}} : @f3: Nt.Fun -> Nat}(x), t4, t3, efun); +ec : {c0 == body : Nt.Ins} = Equal.cong(Nt.Fun, Nt.Ins, x => Fun.body(x), t4, t3, efun); +hlt = K.and.l(Nat.is_lt(m0, Nt.Fun.limit()), t1, hv_head); +hvi = K.and.r(Nat.is_lt(m0, Nt.Fun.limit()), t1, hv_head); +hl1 : Li.Le(Ex.Out.top(Te.code.Out(c0, m0)), top) = (%out.body.top(Te.code.Out(c0, m0), g, m0) : Li.Le(_, top); bodies.locals.head(b0, t2, top, hl0)); (ef0, (%egf : FunProps(all_fs, ds, top, n, m, _, arity, body); %em : FunProps(all_fs, ds, top, n, m, g, _, body); %ec : FunProps(all_fs, ds, top, n, m, g, m0, _); (hlt, (hvi, (hl1, ({\{Cd.Body: _ => _ => _ => _ => \{Tuple: h0 => _ => h0; \{}}; \{}} : @b2: Cd.Body -> @h2: Ln.BodiesPlaces(Con{b2, t2}, n) -> Ln.WordsPlaces(Ly.Body.ws(b2), n)}(b0, hp0), ({\{Cd.Body: _ => _ => _ => _ => \{Tuple: h02 => _ => h02; \{}}; \{}} : @b4: Cd.Body -> @h4: Ln.BodiesLabels(Con{b4, t2}, n) -> Ln.WordsLabels(Ly.Body.ws(b4), n)}(b0, hlab0), hbi0)))))))); \{False: _ => hr4 => fun.find.props(rest, all_fs, ds, top, n, m, f, f0, arity, body, hv_rest, bodies.locals.tail(b0, t2, top, hl0), {\{Cd.Body: _ => _ => _ => _ => \{Tuple: _ => hr2 => hr2; \{}}; \{}} : @b3: Cd.Body -> @h3: Ln.BodiesPlaces(Con{b3, t2}, n) -> Ln.BodiesPlaces(t2, n)}(b0, hp0), {\{Cd.Body: _ => _ => _ => _ => \{Tuple: _ => hr3 => hr3; \{}}; \{}} : @b5: Cd.Body -> @h5: Ln.BodiesLabels(Con{b5, t2}, n) -> Ln.BodiesLabels(t2, n)}(b0, hlab0), hbi_r, hr4); \{}}} : @hit2: Bool -> @ehit2: {Nt.Fn.is_eq(g, f) == hit2 : Bool} -> @hfind2: {Nt.Fun.find.if(hit2, t4, u => Nt.Fun.find(rest, f)) == Some{t3} : Maybe<&2, Nt.Fun>} -> K.P2({f0 == f : Nt.Fn}, FunProps(all_fs, ds, top, n, m, f, arity, body))}(Nt.Fn.is_eq(g, f), {==}, hf)

# Word32Ok / RefWordsOk / InstrWordsOk from WordsPlaces + WordsLabels
# -------------------------------------------------------------------

def Word32Ok(w: Cd.Word32, +n: Re.Nums) -> Data:
  match w:
    case Cd.Word32.k{_}:
      Unit
    case Cd.Word32.label{k}:
      Re.Label(n, k)
    case Cd.Word32.high{k, _}:
      Re.Label(n, k)
    case Cd.Word32.fn{f}:
      Re.Place(n, f)

def WordsOk(ws: List<&2, Cd.Word32>, +n: Re.Nums) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{w, rest}:
      K.P2(Word32Ok(w, n), WordsOk(rest, n))

def words_ok.of(ws: List<&2, Cd.Word32>, +n: Re.Nums,
  hp: Ln.WordsPlaces(ws, n), hl: Ln.WordsLabels(ws, n)) -> WordsOk(ws, n):
  match ws hp hl:
    case Nil{} _ _:
      Unit{}
    case Con{Cd.Word32.k{_}, rest} hp0 hl0:
      (Unit{}, words_ok.of(rest, n, hp0, hl0))
    case Con{Cd.Word32.label{_}, rest} hp0 Tuple{hl1, hl_r}:
      (hl1, words_ok.of(rest, n, hp0, hl_r))
    case Con{Cd.Word32.high{_, _}, rest} hp0 Tuple{hl1, hl_r}:
      (hl1, words_ok.of(rest, n, hp0, hl_r))
    case Con{Cd.Word32.fn{_}, rest} Tuple{hp1, hp_r} hl0:
      (hp1, words_ok.of(rest, n, hp_r, hl0))

def words_ok.rev.go(xs: List<&2, Cd.Word32>, +ys: List<&2, Cd.Word32>, +n: Re.Nums,
  h: WordsOk(Te2.go.of2(xs, ys), n)) -> K.P2(WordsOk(xs, n), WordsOk(ys, n)):
  match xs h:
    case Nil{} h0:
      (Unit{}, h0)
    case Con{+w, +rest} h0:
      {\{Tuple: hr => \{Tuple: hw => hy => ((hw, hr), hy); \{}}; \{}} : @h2: K.P2(WordsOk(rest, n), WordsOk(Con{w, ys}, n)) -> K.P2(WordsOk(Con{w, rest}, n), WordsOk(ys, n))}(words_ok.rev.go(rest, Con{w, ys}, n, h0))

def RefWordsOk(r: Cd.Ref, +n: Re.Nums) -> Data:
  match r:
    case Cd.Ref.const{wl, wh}:
      K.P2(Word32Ok(wl, n), Word32Ok(wh, n))
    case _:
      Unit

def InstrOk(i: Cd.Instr, +n: Re.Nums) -> Data:
  match i:
    case Cd.Instr{_, x, y, _, d}:
      K.P2(RefWordsOk(x, n), K.P2(RefWordsOk(y, n), Word32Ok(d, n)))

def InstrWordsOk(xs: List<&2, Cd.Instr>, +n: Re.Nums) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{i, rest}:
      K.P2(InstrOk(i, n), InstrWordsOk(rest, n))

def p2.P2(-x: Cd.Ref, -n: Re.Nums, -r: Cd.Out) -> Data:
  K.P2(RefWordsOk(x, n), K.P2(Unit, InstrWordsOk(Ex.Out.xs(r), n)))


def p2.RefWordsOk(-y: Cd.Ref, -n: Re.Nums, -r: Cd.Out) -> Data:
  K.P2(RefWordsOk(y, n), InstrWordsOk(Ex.Out.xs(r), n))


def InstrWordsOk.xs(out: Cd.Out, n: Re.Nums) -> Data:
  InstrWordsOk(Ex.Out.xs(out), n)


def mode_words.ref_ok(r: Cd.Ref, +at: U32, +tl: List<&2, Cd.Word32>, +n: Re.Nums,
  h: WordsOk(Cd.Mode.words(Cd.Ref.mode(r, at), tl), n)) -> K.P2(RefWordsOk(r, n), WordsOk(tl, n)):
  match r h:
    case Cd.Ref.local{_} h0: (Unit{}, h0)
    case Cd.Ref.const{_, _} Tuple{hl, Tuple{hh, htl}}: ((hl, hh), htl)
    case Cd.Ref.cell{_, _} h0: (Unit{}, h0)
    case Cd.Ref.reg{_} h0: (Unit{}, h0)
    case Cd.Ref.any{} h0: (Unit{}, h0)

def instrs_words.ok(xs: List<&2, Cd.Instr>, +at: U32, +ks: List<&2, Cd.Word32>, +n: Re.Nums,
  h: WordsOk(Cd.Instrs.words(xs, at, ks), n)) -> K.P2(InstrWordsOk(xs, n), WordsOk(ks, n)):
  match xs h:
    case Nil{} h0:
      (Unit{}, K.p2.fst(WordsOk(ks, n), WordsOk(xs, n), words_ok.rev.go(ks, xs, n, h0)))
    case Con{Cd.Instr{+o, +x, +y, +e, +d}, +rest} h0:
      +mx = Cd.Ref.mode(x, at)
      +a2 = U32.add(at, Cd.Mode.size(mx))
      +t1 = Cd.Mode.words(Cd.Ref.mode(y, a2), Nil{})
      +my = Cd.Ref.mode(y, a2)
      +mw = Te2.words.words(mx, my)
      +at2 = Te2.sub.of2(a2, my)
      +ks2 = Te2.go.of2(mw, ks)
      -t2 = Cd.Instrs.words(rest, at2, ks2)
      +p_d = {\{Cd.Mode: _ => _ => _ => _ => \{Cd.Mode: _ => _ => _ => _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: hd2 => hr => (hd2, hr); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @mx2: Cd.Mode -> @my2: Cd.Mode -> @h2: WordsOk(Cd.Modes.instr(mx2, my2, Ma.Op.number(o), e, d, t2), n) -> K.P2(Word32Ok(d, n), WordsOk(t2, n))}(mx, my, h0)
      +hd = K.p2.fst(Word32Ok(d, n), WordsOk(t2, n), p_d)
      +hrest = K.p2.snd(Word32Ok(d, n), WordsOk(t2, n), p_d)
      +p_r = instrs_words.ok(rest, at2, ks2, n, hrest)
      +hins_r = K.p2.fst(InstrWordsOk(rest, n), WordsOk(ks2, n), p_r)
      +hks2 = K.p2.snd(InstrWordsOk(rest, n), WordsOk(ks2, n), p_r)
      {\{Tuple: hmw => hks => (+p1 = mode_words.ref_ok(x, at, t1, n, hmw); +hx = K.p2.fst(RefWordsOk(x, n), WordsOk(t1, n), p1); +hmy = K.p2.snd(RefWordsOk(x, n), WordsOk(t1, n), p1); +hy = K.p2.fst(RefWordsOk(y, n), WordsOk(Nil{}, n), mode_words.ref_ok(y, a2, Nil{}, n, hmy)); (((hx, (hy, hd)), hins_r), hks)); \{}} : @hrev2: K.P2(WordsOk(Cd.Mode.words(Cd.Ref.mode(x, at), t1), n), WordsOk(ks, n)) -> K.P2(InstrWordsOk(Con{Cd.Instr{o, x, y, e, d}, rest}, n), WordsOk(ks, n))}(words_ok.rev.go(mw, ks, n, hks2))

# Section 3: `CountOk`, `Out.top`, and `Peel` for `Cd.Ins.code`
# -------------------------------------------------------------

def CountOk(o: Cd.Out) -> Data:
  {Cd.Out.count(o) == U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(o))) : U32}

def count_ok.on(ms: List<&2, Mk.Mark>, +z: Cd.Out, h: CountOk(z)) -> CountOk(Mk.Marks.on(ms, z)):
  match ms:
    case Nil{}:
      h
    case Con{Mk.Mark.ins{+i}, +rest}:
      {\{Cd.Out: +cnt => _ => xs => h0 => (+k = List.length(&2, Cd.Instr, xs); (%U321.add.one(U32.from_nat(k)) : {U32.inc(cnt) == _ : U32}; %Equal.sym(U32, U32.add(U32.from_nat(k), 1), U32.inc(U32.from_nat(k)), U321.add.one(U32.from_nat(k))) : {U32.inc(cnt) == _ : U32}; %h0 : {U32.inc(cnt) == U32.inc(_) : U32}; {==})); \{}} : @r2: Cd.Out -> @hr2: CountOk(r2) -> CountOk(Cd.Out.ins(r2, i))}(Mk.Marks.on(rest, z), count_ok.on(rest, z, h))
    case Con{Mk.Mark.uses{+d}, +rest}:
      {\{Cd.Out: _ => _ => _ => h02 => h02; \{}} : @r3: Cd.Out -> @hr3: CountOk(r3) -> CountOk(Cd.Out.uses(r3, d))}(Mk.Marks.on(rest, z), count_ok.on(rest, z, h))

def count_ok.ins_code(+c: Nt.Ins, +n: Nat, +r: Cd.Out, hr: CountOk(r)) -> CountOk(Cd.Ins.code(c, n, r)):
  {\{Tuple: ms => e => (%e : CountOk(_); count_ok.on(ms, r, hr)); \{}} : @m2: Mk.Made(r, Cd.Ins.code(c, n, r)) -> CountOk(Cd.Ins.code(c, n, r))}(Mk.ins_code(r, c, n, r, Mk.refl(r)))

# Out.top monotonicity: Out.top(r) <= Out.top(o) for every code emitter
def out.top.uses.ge(r: Cd.Out, +d: Nat) -> K.P2(Li.Le(1n+d, Ex.Out.top(Cd.Out.uses(r, d))), Li.Le(Ex.Out.top(r), Ex.Out.top(Cd.Out.uses(r, d)))):
  match r:
    case Cd.Out{_, +top, _}:
      (A1.max.l(1n+d, top), A1.max.r(1n+d, top))

def out.top.give.ge(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  K.P2(Li.Le(1n+d, Ex.Out.top(Cd.Give(o, x, y, d, r))), Li.Le(Ex.Out.top(r), Ex.Out.top(Cd.Give(o, x, y, d, r)))):
  +p = Cd.Put(o, x, y, d, r)
  -t2 = Li.Le(1n+d, Ex.Out.top(Cd.Out.uses(p, d)))
  -t1 = Li.Le(Ex.Out.top(p), Ex.Out.top(Cd.Out.uses(p, d)))
  +u = out.top.uses.ge(p, d)
  +hd = K.p2.fst(t2, t1, u)
  +hp = K.p2.snd(t2, t1, u)
  (hd, (%Ex.out.top.ins(r, Te2.Instr.k(o, x, y, d)) : Li.Le(_, Ex.Out.top(Cd.Give(o, x, y, d, r))); hp))

def out.top.need.ge(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out) -> Li.Le(Ex.Out.top(r), Ex.Out.top(Cd.Exp.need(e, ok, t, r))):
  By.bool(Te2.is_some.of2(e, ok), b => Li.Le(Ex.Out.top(r), Ex.Out.top(Bool.pick(Cd.Out, b, r, Cd.Exp.put(e, t, t, r)))), K.le.refl(Ex.Out.top(r)), K.p2.snd(Li.Le(1n+t, Ex.top.put(e, t, r)), Li.Le(Ex.Out.top(r), Ex.top.put(e, t, r)), Ex.out.top.exp(e, t, t, r)))

def out.top.fields_put.eq(es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out) -> {Ex.Out.top(Cd.Fields.put(es, i, t, r)) == Ex.Out.top(r) : Nat}:
  match es:
    case Nil{}: {==}
    case Con{+x, Nil{}}:
      Ex.out.top.ins(r, Cd.Instr{Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}})
    case Con{+x, Con{+y, +rest}}:
      +u = Cd.Exp.next(x, False{}, t)
      +v = Cd.Exp.next(y, False{}, u)
      %out.top.fields_put.eq(rest, 2n+i, v, r) : {Ex.Out.top(Cd.Fields.put(es, i, t, r)) == _ : Nat}
      Ex.out.top.ins(Cd.Fields.put(rest, 2n+i, v, r), Cd.Instr{Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), 0, Cd.Word32.k{U32.from_nat(i)}})

def out.top.grow.ge(+b: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +r: Cd.Out) ->
  K.P2(Li.Le(2n+t, Ex.Out.top(Cd.Grow.put(b, x, d, t, r))),
    K.P2(Li.Le(1n+d, Ex.Out.top(Cd.Grow.put(b, x, d, t, r))), Li.Le(Ex.Out.top(r), Ex.Out.top(Cd.Grow.put(b, x, d, t, r))))):
  +t4 = Cd.Grow.put(b, x, d, t, r)
  +p = U32.add(14, U32.shln(b, 1n))
  +q = U32.inc(p)
  +l = Cd.Local(t)
  +no = Cd.Give(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r)
  +g_no = out.top.give.ge(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r)
  +hd_no = Ex.fst.top(d, no, r, g_no)
  +hr_no = Ex.snd.Le(d, no, r, g_no)
  +g0 = Cd.Go(Cd.Out.count(r), no)
  +eg0 = Ex.out.top.ins(no, Te.Instr.go(r, no))
  +reg0 = Cd.Reg.put(p, l, g0)
  +ereg0 = Equal.trans(Nat, Ex.Out.top(reg0), Ex.Out.top(g0), Ex.Out.top(no),
    Ex.out.top.ins(g0, Cd.Instr{Ma.Op.set{}, l, Cd.Ref.any{}, 0, Cd.Word32.k{p}}), eg0)
  +yes = Cd.Give(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, reg0)
  +hreg_yes = K.p2.snd(Li.Le(1n+d, Ex.Out.top(yes)), Ex.le.top(reg0, yes), out.top.give.ge(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, reg0))
  +hno_yes : Ex.le.top(no, yes) = (%ereg0 : Li.Le(_, Ex.Out.top(yes)); hreg_yes)
  +n0 = Cd.Out.count(no)
  +t1 = Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n0, yes)
  +et1 = Ex.out.top.ins(yes, Cd.Instr{Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, 0, Cd.Far(n0, yes)})
  +r2 = Cd.Reg.put(q, Cd.Ref.reg{2}, t1)
  +er2 = Equal.trans(Nat, Ex.Out.top(r2), Ex.Out.top(t1), Ex.Out.top(yes),
    Ex.out.top.ins(t1, Cd.Instr{Ma.Op.set{}, Cd.Ref.reg{2}, Cd.Ref.any{}, 0, Cd.Word32.k{q}}), et1)
  +ask = Cd.Host.put(Cd.Status.pages(), Cd.Const(b, 0), Cd.Ref.local{1n+t}, r2)
  +eask = Equal.trans(Nat, Ex.Out.top(ask), Ex.Out.top(r2), Ex.Out.top(yes),
    Ex.out.top.ins(r2, Cd.Instr{Ma.Op.host{}, Cd.Const(b, 0), Cd.Ref.local{1n+t}, 0, Cd.Word32.k{Cd.Status.pages()}}), er2)
  +sub1 = Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask)
  +g_sub = out.top.give.ge(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask)
  +ht1_sub = K.p2.fst(Li.Le(2n+t, Ex.Out.top(sub1)), Ex.le.top(ask, sub1), g_sub)
  +hask_sub = K.p2.snd(Li.Le(2n+t, Ex.Out.top(sub1)), Ex.le.top(ask, sub1), g_sub)
  +hyes_sub : Ex.le.top(yes, sub1) = (%eask : Li.Le(_, Ex.Out.top(sub1)); hask_sub)
  +t2 = Cd.Test(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), sub1)
  +et2 = Ex.out.top.ins(sub1, Cd.Instr{Ma.Op.lt{}, Cd.Ref.reg{q}, l, 0, Cd.Far(Cd.Out.count(yes), sub1)})
  +t3 = Cd.Test(Ma.Op.lt{}, l, Cd.Const(65536, 0), n0, t2)
  +et3 = Equal.trans(Nat, Ex.Out.top(t3), Ex.Out.top(t2), Ex.Out.top(sub1),
    Ex.out.top.ins(t2, Cd.Instr{Ma.Op.lt{}, l, Cd.Const(65536, 0), 0, Cd.Far(n0, t2)}), et2)
  +add1 = Cd.Give(Ma.Op.add{}, Cd.Ref.reg{p}, x, t, t3)
  +ht3_add = K.p2.snd(Li.Le(1n+t, Ex.Out.top(add1)), Ex.le.top(t3, add1), out.top.give.ge(Ma.Op.add{}, Cd.Ref.reg{p}, x, t, t3))
  +hsub_add : Ex.le.top(sub1, add1) = (%et3 : Li.Le(_, Ex.Out.top(add1)); ht3_add)
  +efin = Ex.out.top.ins(add1, Cd.Instr{Ma.Op.lt{}, x, Cd.Const(65536, 0), 0, Cd.Far(n0, add1)})
  +hsub_fin : Li.Le(Ex.Out.top(sub1), Ex.Out.top(t4)) =
    (%Equal.sym(Nat, Ex.Out.top(t4), Ex.Out.top(add1), efin) : Li.Le(Ex.Out.top(sub1), _); hsub_add)
  +hno_fin = K.le.trans(Ex.Out.top(no), Ex.Out.top(yes), Ex.Out.top(t4), hno_yes,
    K.le.trans(Ex.Out.top(yes), Ex.Out.top(sub1), Ex.Out.top(t4), hyes_sub, hsub_fin))
  (K.le.trans(2n+t, Ex.Out.top(sub1), Ex.Out.top(t4), ht1_sub, hsub_fin),
   (K.le.trans(1n+d, Ex.Out.top(no), Ex.Out.top(t4), hd_no, hno_fin),
    K.le.trans(Ex.Out.top(r), Ex.Out.top(no), Ex.Out.top(t4), hr_no, hno_fin)))

def out.top.args_one.ge(+op: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out) -> Li.Le(Ex.Out.top(r), Ex.Out.top(Cd.Args.one(op, x, i, t, r))):
  Ex.out.top.le.of(r, Cd.Args.one(op, x, i, t, r), Mk.args_one(r, op, x, i, t, r, Mk.refl(r)))

def out.top.args_two.ge(+op: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out) -> Li.Le(Ex.Out.top(r), Ex.Out.top(Cd.Args.two(op, x, y, i, t, r))):
  Ex.out.top.le.of(r, Cd.Args.two(op, x, y, i, t, r), Mk.args_two(r, op, x, y, i, t, r, Mk.refl(r)))

def out.top.call.ge(es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out) ->
  K.P2(Li.Le(1n+d, Ex.Out.top(Cd.Call.put(es, f, d, i, t, r))), Li.Le(Ex.Out.top(r), Ex.Out.top(Cd.Call.put(es, f, d, i, t, r)))):
  match es:
    case Nil{}:
      +l = Te2.Last.call(f, d, r)
      -t2 = Li.Le(1n+d, Ex.Out.top(Cd.Out.uses(l, d)))
      -t1 = Li.Le(Ex.Out.top(l), Ex.Out.top(Cd.Out.uses(l, d)))
      +u = out.top.uses.ge(l, d)
      +hd = K.p2.fst(t2, t1, u)
      +hl = K.p2.snd(t2, t1, u)
      (hd, (%Ex.out.top.ins(r, Cd.Instr{Ma.Op.call{}, Cd.Ref.any{}, f, 0, Cd.Word32.k{U32.from_nat(d)}}) : Li.Le(_, Ex.Out.top(Cd.Call.put(es, f, d, i, t, r))); hl))
    case Con{+x, Nil{}}:
      +l = Te2.Last.call_one(x, t, f, i, d, r)
      +u0 = Cd.Out.uses(l, d)
      +u = out.top.uses.ge(l, d)
      +hd = Ex.fst.top(d, u0, l, u)
      +hl = Ex.snd.Le(d, u0, l, u)
      +hn = out.top.need.ge(x, False{}, t, u0)
      (K.le.trans(1n+d, Ex.Out.top(u0), Ex.Out.top(Cd.Call.put(es, f, d, i, t, r)), hd, hn),
       K.le.trans(Ex.Out.top(r), Ex.Out.top(u0), Ex.Out.top(Cd.Call.put(es, f, d, i, t, r)),
         (%Ex.out.top.ins(r, Cd.Instr{Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, U32.from_nat(i), Cd.Word32.k{U32.from_nat(d)}}) : Li.Le(_, Ex.Out.top(u0)); hl), hn))
    case Con{+x, Con{+y, Nil{}}}:
      +c1 = Cd.Call.put(Con{y, Nil{}}, f, d, 1n+i, t, r)
      +rec = out.top.call.ge(Con{y, Nil{}}, f, d, 1n+i, t, r)
      +hd = Ex.fst.top(d, c1, r, rec)
      +hr = Ex.snd.Le(d, c1, r, rec)
      +ha = out.top.args_one.ge(Ma.Op.call_arg{}, x, i, t, c1)
      (K.le.trans(1n+d, Ex.Out.top(c1), Ex.Out.top(Cd.Call.put(es, f, d, i, t, r)), hd, ha),
       K.le.trans(Ex.Out.top(r), Ex.Out.top(c1), Ex.Out.top(Cd.Call.put(es, f, d, i, t, r)), hr, ha))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +c1 = Cd.Call.put(Con{z, rest}, f, d, 2n+i, t, r)
      +rec = out.top.call.ge(Con{z, rest}, f, d, 2n+i, t, r)
      +hd = Ex.fst.top(d, c1, r, rec)
      +hr = Ex.snd.Le(d, c1, r, rec)
      +ha = out.top.args_two.ge(Ma.Op.call_arg_two{}, x, y, i, t, c1)
      (K.le.trans(1n+d, Ex.Out.top(c1), Ex.Out.top(Cd.Call.put(es, f, d, i, t, r)), hd, ha),
       K.le.trans(Ex.Out.top(r), Ex.Out.top(c1), Ex.Out.top(Cd.Call.put(es, f, d, i, t, r)), hr, ha))

def out.top.ins_code.ge(+c: Nt.Ins, +n: Nat, +r: Cd.Out) -> Li.Le(Ex.Out.top(r), Ex.Out.top(Cd.Ins.code(c, n, r))):
  Ex.out.top.le.of(r, Cd.Ins.code(c, n, r), Mk.ins_code(r, c, n, r, Mk.refl(r)))

def peel.grow(+b: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +r: Cd.Out) -> Ex.Peel(Cd.Grow.put(b, x, d, t, r), r):
  Ex.peel.of(r, Cd.Grow.put(b, x, d, t, r), Mk.grow(r, b, x, d, t, r, Mk.refl(r)))

# Suffix splitting for InstrWordsOk matching Peel
def instr_words_ok.ins(+r: Cd.Out, +i: Cd.Instr, +n: Re.Nums,
  h: InstrWordsOk(Ex.Out.xs(Cd.Out.ins(r, i)), n)) -> K.P2(InstrOk(i, n), InstrWordsOk(Ex.Out.xs(r), n)):
  (%Ex.out.xs.ins(r, i) : InstrWordsOk(_, n); h)

def snd.InstrOk(i2: Cd.Instr, n: Re.Nums, t2: Cd.Out, hi2: InstrWordsOk(Ex.Out.xs(Cd.Out.ins(t2, i2)), n)) ->  InstrWordsOk.xs(t2, n):
  K.p2.snd(InstrOk(i2, n), InstrWordsOk.xs(t2, n), instr_words_ok.ins(t2, i2, n, hi2))


def instr_words_ok.uses(+r: Cd.Out, +d: Nat, +n: Re.Nums,
  h: InstrWordsOk(Ex.Out.xs(Cd.Out.uses(r, d)), n)) -> InstrWordsOk(Ex.Out.xs(r), n):
  (%Ex.out.xs.uses(r, d) : InstrWordsOk(_, n); h)

def fun.any_takes.bound(gs: List<&2, Nt.Fun>, +all_fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +top: Nat, +k: Nat,
  +hv: K.Yes(Nt.Fun.all_valid(gs, all_fs, ds)),
  +hl: Pk.BodiesLocalsLe(FunsBodies(gs), top),
  ha: K.Yes(Nt.Fun.any_takes(gs, k))) ->
  K.P2(K.Yes(Nat.is_lt(k, Nt.Fun.limit())), Li.Le(k, top)):
  match gs hv hl ha:
    case Nil{} _ _ hf:
      K.ff(K.P2(K.Yes(Nat.is_lt(k, Nt.Fun.limit())), Li.Le(k, top)), hf)
    case Con{Nt.Fun{+g, +m0, +c0}, +rest} +hv0 +hl0 +ha0:
      +t1 = Nt.Ins.is_valid(c0, m0, all_fs, ds, Nt.Fn.depth(g, ds))
      +b0 = Cd.Fun.body(Nt.Fun{g, m0, c0})
      +hv_head = K.and.l(Nat.is_lt(m0, Nt.Fun.limit()) && t1, Nt.Fun.all_valid(rest, all_fs, ds), hv0)
      +hv_rest = K.and.r(Nat.is_lt(m0, Nt.Fun.limit()) && t1, Nt.Fun.all_valid(rest, all_fs, ds), hv0)
      {\{True: +hle => _ => (+hl1 : Li.Le(Ex.Out.top(Te.code.Out(c0, m0)), top) = (%out.body.top(Te.code.Out(c0, m0), g, m0) : Li.Le(_, top); bodies.locals.head(b0, FunsBodies(rest), top, hl0)); +hm_top = K.le.trans(m0, Ex.Out.top(Te.code.Out(c0, m0)), top, out.top.ins_code.ge(c0, m0, Cd.Out{0, m0, Nil{}}), hl1); (K.le.lt(k, Nt.Fun.limit(), K.le.trans(1n+k, 1n+m0, Nt.Fun.limit(), hle, K.lt.le(m0, Nt.Fun.limit(), K.and.l(Nat.is_lt(m0, Nt.Fun.limit()), t1, hv_head)))), K.le.trans(k, m0, top, hle, hm_top))); \{False: _ => hr2 => fun.any_takes.bound(rest, all_fs, ds, top, k, hv_rest, bodies.locals.tail(b0, FunsBodies(rest), top, hl0), hr2); \{}}} : @le2: Bool -> @ele2: {Nat.is_le(k, m0) == le2 : Bool} -> @ha2: K.Yes(Bool.or(le2, Nt.Fun.any_takes(rest, k))) -> K.P2(K.Yes(Nat.is_lt(k, Nt.Fun.limit())), Li.Le(k, top))}(Nat.is_le(k, m0), {==}, ha0)

# Complete function lookup from ProgEnv
def ProgBody(+all_fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +top: Nat, +n: Re.Nums, +m: Mm.Buffers,
  +f: Nt.Fn, +arity: Nat, +body: Nt.Ins) -> Data:
  +out = Te.code.Out(body, arity)
  Sigma<&2, &2, U32, at_f =>
    K.P2(Re.Place.at(n, f, at_f),
      K.P2(K.Yes(Nat.is_lt(arity, Nt.Fun.limit())),
        K.P2(K.Yes(Nt.Ins.is_valid(body, arity, all_fs, ds, Nt.Fn.depth(f, ds))),
          K.P2(Li.Le(Ex.Out.top(out), top),
            K.P2(InstrWordsOk.xs(out, n),
              K.P2(F.At(m, 3, at_f, U32.from_nat(arity)),
                Bl.Block(Ex.Out.xs(out), n, m, U32.add(at_f, 1), U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(out))), 2n)))))))))>

def prog_env.funs_props.of(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +n: Re.Nums, +m: Mm.Buffers,
  +hval: K.Yes(Te.is_valid.program(c, ds)),
  +hloc: Pk.BodiesLocalsLe(Ls.Source.bodies(c), top),
  +hpl: Ln.BodiesPlaces(Ls.Source.bodies(c), n),
  +hlab: Ln.BodiesLabels(Ls.Source.bodies(c), n),
  +hbi: Ly.BodiesIn(Ls.Source.bodies(c), n, m),
  sp: Sigma<&2, &2, List<&2, Cd.Body>, a => Sigma<&2, &2, List<&2, Cd.Body>, b =>
    K.P2({Ls.Source.bodies(c) == Te.append.of2(a, b) : List<&2, Cd.Body>},
      {FunsBodies(Program.funs(c)) == Te.append.of2(b, a) : List<&2, Cd.Body>})>>) ->
  K.P2(K.Yes(Nt.Fun.all_valid(Program.funs(c), Program.funs(c), ds)),
    K.P2(Pk.BodiesLocalsLe(FunsBodies(Program.funs(c)), top),
      K.P2(Ln.BodiesPlaces(FunsBodies(Program.funs(c)), n),
        K.P2(Ln.BodiesLabels(FunsBodies(Program.funs(c)), n),
          Ly.BodiesIn(FunsBodies(Program.funs(c)), n, m))))):
  (+a, (+b, (+esrc, +efun))) = sp
  -t3 = Te.append.of2(b, a)
  -t2 = Te.append.of2(a, b)
  -t1 = FunsBodies(Program.funs(c))
  +hloc_ab : Pk.BodiesLocalsLe(t2, top) = (%esrc : Pk.BodiesLocalsLe(_, top); hloc)
  +hpl_ab : Ln.BodiesPlaces(t2, n) = (%esrc : Ln.BodiesPlaces(_, n); hpl)
  +hlab_ab : Ln.BodiesLabels(t2, n) = (%esrc : Ln.BodiesLabels(_, n); hlab)
  +hbi_ab : Ly.BodiesIn(t2, n, m) = (%esrc : Ly.BodiesIn(_, n, m); hbi)
  +hval_f = {\{Rp.Source: +rs => +ss => +ps => h0 => (+all_ps : List<&2, Nt.Part> = Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, rs, ss)}, ps}; +fs = Program.funs(Rp.Source{rs, ss, ps}); K.and.r((Nt.Parts.are_named(all_ps) && Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n)) && Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n), Nt.Fun.all_valid(fs, fs, ds), h0)); \{}} : @c2: Rp.Source -> @h2: K.Yes(Te.is_valid.program(c2, ds)) -> K.Yes(Nt.Fun.all_valid(Program.funs(c2), Program.funs(c2), ds))}(c, hval)
  (hval_f,
    ((%Equal.sym(List<&2, Cd.Body>, t1, t3, efun) : Pk.BodiesLocalsLe(_, top);
      locals.app.i(b, a, top, locals.app.r(a, b, top, hloc_ab), locals.app.l(a, b, top, hloc_ab))),
     ((%Equal.sym(List<&2, Cd.Body>, t1, t3, efun) : Ln.BodiesPlaces(_, n);
       places.app.i(b, a, n, places.app.r(a, b, n, hpl_ab), places.app.l(a, b, n, hpl_ab))),
      ((%Equal.sym(List<&2, Cd.Body>, t1, t3, efun) : Ln.BodiesLabels(_, n);
        labels.app.i(b, a, n, labels.app.r(a, b, n, hlab_ab), labels.app.l(a, b, n, hlab_ab))),
       (%Equal.sym(List<&2, Cd.Body>, t1, t3, efun) : Ly.BodiesIn(_, n, m);
        bin.app.i(b, a, n, m, bin.app.r(a, b, n, m, hbi_ab), bin.app.l(a, b, n, m, hbi_ab)))))))

def prog_env.funs_props(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels, +m: Mm.Buffers,
  henv: ProgEnv(c, ds, top, ps, ls, m)) ->
  K.P2(K.Yes(Nt.Fun.all_valid(Program.funs(c), Program.funs(c), ds)),
    K.P2(Pk.BodiesLocalsLe(FunsBodies(Program.funs(c)), top),
      K.P2(Ln.BodiesPlaces(FunsBodies(Program.funs(c)), Re.Nums.trie(ps, ls)),
        K.P2(Ln.BodiesLabels(FunsBodies(Program.funs(c)), Re.Nums.trie(ps, ls)),
          Ly.BodiesIn(FunsBodies(Program.funs(c)), Re.Nums.trie(ps, ls), m))))):
  (hval, (_, (_, (hloc, (hpl, (_, (hlab, (_, hbi)))))))) = henv
  prog_env.funs_props.of(c, ds, top, Re.Nums.trie(ps, ls), m, hval, hloc, hpl, hlab, hbi, {\{Rp.Source: +rs => +ss => +ps2 => (-t2 = List.append(&2, Cd.Body, FunsBodies(rs), FunsBodies(ss)); (+t1 = Ls.Funs.bodies(rs, FunsBodies(ss)); (+a = FunsBodies(Nt.Parts.funs(ps2)); +b = FunsBodies(List.append(&2, Nt.Fun, rs, ss)); +e1 : {Te2.bodies.bodies(rs, ss) == b : List<&2, Cd.Body>} = Equal.trans(List<&2, Cd.Body>, t1, t2, b, funs_bodies.acc(rs, FunsBodies(ss)), Equal.sym(List<&2, Cd.Body>, b, t2, funs_bodies.app(rs, ss))); +esrc : {Ls.Source.bodies(Rp.Source{rs, ss, ps2}) == Te.append.of2(a, b) : List<&2, Cd.Body>} = Equal.trans(List<&2, Cd.Body>, Ls.Parts.bodies(ps2, t1), List.append(&2, Cd.Body, a, t1), Te.append.of2(a, b), parts_bodies.acc(ps2, t1), Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, zs => Te.append.of2(a, zs), t1, b, e1)); (a, (b, (esrc, funs_bodies.app(List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps2)))))))); \{}} : @c2: Rp.Source -> Sigma<&2, &2, List<&2, Cd.Body>, a2 => Sigma<&2, &2, List<&2, Cd.Body>, b2 => K.P2({Ls.Source.bodies(c2) == Te.append.of2(a2, b2) : List<&2, Cd.Body>}, {FunsBodies(Program.funs(c2)) == Te.append.of2(b2, a2) : List<&2, Cd.Body>})>>}(c))

def prog_env.lookup.run(+fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +top: Nat, +n: Re.Nums, +m: Mm.Buffers,
  +f: Nt.Fn, +f0: Nt.Fn, +arity: Nat, +body: Nt.Ins,
  hfind: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f0, arity, body}} : Maybe<&2, Nt.Fun>},
  hfp: K.P2(K.Yes(Nt.Fun.all_valid(fs, fs, ds)),
    K.P2(Pk.BodiesLocalsLe(FunsBodies(fs), top),
      K.P2(Ln.BodiesPlaces(FunsBodies(fs), n),
        K.P2(Ln.BodiesLabels(FunsBodies(fs), n),
          Ly.BodiesIn(FunsBodies(fs), n, m)))))) ->
  K.P2({f0 == f : Nt.Fn}, ProgBody(fs, ds, top, n, m, f, arity, body)):
  (hv, (hloc, (hpl, (hlab, hbi)))) = hfp
  +t2 = Te.code.Out(body, arity)
  -t1 = K.P2({f0 == f : Nt.Fn}, ProgBody(fs, ds, top, n, m, f, arity, body))
  {\{Tuple: ef0 => \{Tuple: hlt => \{Tuple: hvi => \{Tuple: hl1 => \{Tuple: hwp => \{Tuple: hwl => hbi0 => (+out = t2; +hiw = {\{Cd.Out: +cnt => _ => +xs => hp0 => hl0 => (+t3 = Cd.Instrs.words(xs, U32.shln(cnt, 2n), Nil{}); (+all_ws = words_ok.of(Con{Cd.Word32.k{U32.from_nat(arity)}, t3}, n, hp0, hl0); +hws = K.p2.snd(Unit, WordsOk(t3, n), all_ws); K.p2.fst(InstrWordsOk(xs, n), WordsOk(Nil{}, n), instrs_words.ok(xs, U32.shln(cnt, 2n), Nil{}, n, hws)))); \{}} : @+o2: Cd.Out -> @hp2: Ln.WordsPlaces(Ly.Body.ws(Cd.Out.body(o2, f, arity)), n) -> @hl2: Ln.WordsLabels(Ly.Body.ws(Cd.Out.body(o2, f, arity)), n) -> InstrWordsOk.xs(o2, n)}(out, hwp, hwl); {\{Tuple: at_f3 => \{Tuple: hplat => \{Tuple: hf_at2 => hbl2 => (ef0, (at_f3, (hplat, (hlt, (hvi, (hl1, (hiw, (hf_at2, hbl2)))))))); \{}}; \{}}; \{}} : @hu2: Sigma<&2, &2, U32, at_f4 => K.P2(Re.Place.at(n, f, at_f4), K.P2(F.At(m, 3, at_f4, U32.from_nat(arity)), Bl.Block(Ex.Out.xs(t2), n, m, U32.add(at_f4, 1), U32.add(U32.add(at_f4, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(t2))), 2n)))))> -> t1}({\{Cd.Out: cnt2 => top2 => +xs2 => hc0 => \{Tuple: +at_f => \{Tuple: hpl2 => hcode => {\{Tuple: hf_at => hbl => (at_f, (hpl2, (hf_at, hbl))); \{}} : @hb2: K.P2(F.At(m, 3, at_f, U32.from_nat(arity)), Bl.Block(xs2, n, m, U32.add(at_f, 1), U32.add(U32.add(at_f, 1), Te.shln.of2(xs2)))) -> Sigma<&2, &2, U32, at0 => K.P2(Re.Place.at(n, f, at0), K.P2(F.At(m, 3, at0, U32.from_nat(arity)), Bl.Block(xs2, n, m, U32.add(at0, 1), U32.add(U32.add(at0, 1), Te.shln.of2(xs2)))))>}(Ly.out.body.block(cnt2, top2, xs2, f, arity, n, m, at_f, hc0, hcode)); \{}}; \{}}; \{}} : @+o3: Cd.Out -> @hc2: CountOk(o3) -> @hbi2: Ly.BodyIn(n, m, Cd.Out.body(o3, f, arity)) -> Sigma<&2, &2, U32, at_f2 => K.P2(Re.Place.at(n, f, at_f2), K.P2(F.At(m, 3, at_f2, U32.from_nat(arity)), Bl.Block(Ex.Out.xs(o3), n, m, U32.add(at_f2, 1), U32.add(U32.add(at_f2, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(o3))), 2n)))))>}(out, count_ok.ins_code(body, arity, Cd.Out{0, arity, Nil{}}, {==}), hbi0))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @hp3: K.P2({f0 == f : Nt.Fn}, FunProps(fs, ds, top, n, m, f, arity, body)) -> t1}(fun.find.props(fs, fs, ds, top, n, m, f, f0, arity, body, hv, hloc, hpl, hlab, hbi, hfind))

# Section 3b: Wd.is_const -> Re.Ok, Cell.fits -> Re.Held, and ScrubExp/ScrubTest -> ExpOk/TestOk
# ----------------------------------------------------------------------------------------------

def op.fit.some(ok: Bool, +w: Nt.Wd, h: K.Yes(Maybe.is_some(&2, Nt.Wd, Nt.Op.fit(ok, w)))) ->
  {Nt.Op.fit(ok, w) == Some{w} : Maybe<&2, Nt.Wd>}:
  match ok h:
    case True{} _: {==}
    case False{} hf: K.ff({Nt.Op.fit(False{}, w) == Some{w} : Maybe<&2, Nt.Wd>}, hf)

def wd.fit.is_some(w: Nt.Wd, h: K.Yes(Maybe.is_some(&2, Nt.Wd, Nt.Wd.fit(w)))) ->
  {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}:
  match w h:
    case Nt.Wd.ptr{t, d, +a, u} h0: op.fit.some(Nt.Nat.fits8(a), Nt.Wd.ptr{t, d, a, u}, h0)
    case Nt.Wd.nat{+n} h0: op.fit.some(Nt.Nat.fits(n), Nt.Wd.nat{n}, h0)
    case Nt.Wd.word{+n, w0} h0: op.fit.some(Nat.is_le(n, 32n), Nt.Wd.word{n, w0}, h0)
    case Nt.Wd.num{+n} h0: op.fit.some(Nt.Nat.fits(n), Nt.Wd.num{n}, h0)
    case Nt.Wd.adr{+a} h0: op.fit.some(Nt.Nat.fits(a), Nt.Wd.adr{a}, h0)
    case Nt.Wd.slot{+a, +n} h0: op.fit.some(Nt.Nat.fits8(a) && Nt.Nat.fits(n), Nt.Wd.slot{a, n}, h0)
    case Nt.Wd.fwd{+a} h0: op.fit.some(Nt.Nat.fits8(a), Nt.Wd.fwd{a}, h0)
    case Nt.Wd.arr{+a, +s, +k, u} h0: op.fit.some(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k), Nt.Wd.arr{a, s, k, u}, h0)
    case Nt.Wd.ctor{_} _: {==}
    case Nt.Wd.odd{_} _: {==}
    case Nt.Wd.lab{_} _: {==}
    case Nt.Wd.rfl{} _: {==}
    case Nt.Wd.opq{} _: {==}
    case Nt.Wd.nil{} _: {==}
    case Nt.Wd.u32{_} _: {==}
    case Nt.Wd.fun{_} _: {==}
    case Nt.Wd.exp{_} _: {==}
    case Nt.Wd.none{} _: {==}
    case Nt.Wd.hdr{_, _} _: {==}
    case Nt.Wd.flat{_, _} _: {==}
    case Nt.Wd.raw{_} _: {==}

def wd.is_const.ok.ptr(t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +n: Re.Nums,
  hconst: K.Yes(Nt.Wd.is_const(Nt.Wd.ptr{t, d, a, u})),
  href: RefWordsOk(Cd.Wd.ref(Nt.Wd.ptr{t, d, a, u}), n)) -> Re.Ok(n, Nt.Wd.ptr{t, d, a, u}):
  match t hconst href:
    case Nt.Cell.ctor{+k, +m} +hc Tuple{_, hlab}:
      -t1: Nt.Wd = Nt.Wd.ptr{t, d, a, u}
      +h1 = K.and.l(Nat.is_lt(0n, m) && Nat.is_lt(m, 16n), Nt.Nat.fits8(a), hc)
      +ha = K.and.r(Nat.is_lt(0n, m) && Nat.is_lt(m, 16n), Nt.Nat.fits8(a), hc)
      +h0 = K.and.l(Nat.is_lt(0n, m), Nat.is_lt(m, 16n), h1)
      +h16 = K.and.r(Nat.is_lt(0n, m), Nat.is_lt(m, 16n), h1)
      +hfit : {Nt.Wd.fit(t1) == Some{t1} : Maybe<&2, Nt.Wd>} =
        (%Equal.sym(Bool, Nt.Nat.fits8(a), True{}, ha) : {Nt.Op.fit(_, t1) == Some{t1} : Maybe<&2, Nt.Wd>}; {==})
      (hfit, (hlab, (h0, h16)))
    case Nt.Cell.pair{+q} hc _:
      (wd.fit.is_some(Nt.Wd.ptr{t, d, a, u}, hc), Unit{})
    case Nt.Cell.con{} hc _:
      (wd.fit.is_some(Nt.Wd.ptr{t, d, a, u}, hc), Unit{})
    case Nt.Cell.fun{} hc _:
      (wd.fit.is_some(Nt.Wd.ptr{t, d, a, u}, hc), Unit{})
    case Nt.Cell.exp{} hc _:
      (wd.fit.is_some(Nt.Wd.ptr{t, d, a, u}, hc), Unit{})
    case Nt.Cell.frame{} hc _:
      (wd.fit.is_some(Nt.Wd.ptr{t, d, a, u}, hc), Unit{})

def wd.is_const.ok(w: Nt.Wd, +n: Re.Nums,
  hconst: K.Yes(Nt.Wd.is_const(w)),
  href: RefWordsOk(Cd.Wd.ref(w), n)) -> Re.Ok(n, w):
  match w hconst href:
    case Nt.Wd.ptr{t, +d, +a, +u} hc hr:
      wd.is_const.ok.ptr(t, d, a, u, n, hc, hr)
    case Nt.Wd.ctor{_} _ Tuple{_, hlab}: ({==}, hlab)
    case Nt.Wd.odd{_} _ Tuple{_, hlab}: ({==}, hlab)
    case Nt.Wd.lab{_} _ Tuple{hlab, _}: ({==}, hlab)
    case Nt.Wd.rfl{} _ _: ({==}, Unit{})
    case Nt.Wd.opq{} _ _: ({==}, Unit{})
    case Nt.Wd.nil{} _ _: ({==}, Unit{})
    case Nt.Wd.nat{+m} hc _: (wd.fit.is_some(Nt.Wd.nat{m}, hc), Unit{})
    case Nt.Wd.word{+m, +w0} hc _: (wd.fit.is_some(Nt.Wd.word{m, w0}, hc), Unit{})
    case Nt.Wd.u32{_} _ _: ({==}, Unit{})
    case Nt.Wd.fun{_} _ Tuple{hpl, _}: ({==}, hpl)
    case Nt.Wd.exp{_} _ Tuple{hpl, _}: ({==}, hpl)
    case Nt.Wd.none{} _ _: ({==}, Unit{})
    case Nt.Wd.hdr{+m, _} hc Tuple{hpl, _}: ({==}, (N.fits.le(18n, m, Nt.Cell.limit(), hc, {==}), hpl))
    case Nt.Wd.fwd{+a} hc _: (wd.fit.is_some(Nt.Wd.fwd{a}, hc), Unit{})
    case Nt.Wd.adr{+a} hc _: (wd.fit.is_some(Nt.Wd.adr{a}, hc), Unit{})
    case Nt.Wd.num{+m} hc _: (wd.fit.is_some(Nt.Wd.num{m}, hc), Unit{})
    case Nt.Wd.arr{+a, +s, +k, +u} hf _: K.ff(Re.Ok(n, Nt.Wd.arr{a, s, k, u}), hf)
    case Nt.Wd.flat{+fws, +fpg} hf _: K.ff(Re.Ok(n, Nt.Wd.flat{fws, fpg}), hf)
    case Nt.Wd.slot{+a, +m} hf _: K.ff(Re.Ok(n, Nt.Wd.slot{a, m}), hf)
    case Nt.Wd.raw{+bs} hf _: K.ff(Re.Ok(n, Nt.Wd.raw{bs}), hf)

# WdCountOk: every word in a valid state has Wd.count(w) < 16n
def AllCountOk(ws: List<&2, Nt.Wd>) -> Data:
  match ws:
    case Nil{}: Unit
    case Con{w, rest}: K.P2(K.Yes(Cn.Few(w)), AllCountOk(rest))

def words.all_count_ok(ws: List<&2, Nt.Wd>, +n: Re.Nums, +m: Mm.Buffers, +b: U32, +k: Nat,
  h: St.Words(ws, n, m, b, k)) -> AllCountOk(ws):
  match ws h:
    case Nil{} _: Unit{}
    case Con{+w, +rest} Tuple{Tuple{+lo, Tuple{+hi, Tuple{his, _}}}, hrest}:
      ({\{Nt.Wd.ptr: t => d => a => u => \{Tuple: \{Tuple: _ => hh => _ => {\{Nt.Cell.ctor: _ => _ => \{Tuple: _ => \{Tuple: _ => h16 => h16; \{}}; \{}}; \{Nt.Cell.pair: _ => _ => {==}; \{Nt.Cell.con: _ => {==}; \{Nt.Cell.fun: _ => {==}; \{Nt.Cell.exp: _ => {==}; \{Nt.Cell.frame: _ => {==}; \{}}}}}}} : @t2: Nt.Cell -> @h2: Re.Held(n, t2) -> K.Yes(Cn.Few(Nt.Wd.ptr{t2, d, a, u}))}(t, hh); \{}}; \{}}; \{Nt.Wd.ctor: _ => _ => {==}; \{Nt.Wd.odd: _ => _ => {==}; \{Nt.Wd.lab: _ => _ => {==}; \{Nt.Wd.rfl: _ => {==}; \{Nt.Wd.opq: _ => {==}; \{Nt.Wd.nil: _ => {==}; \{Nt.Wd.nat: \{Zero: _ => {==}; \{Succ: _ => _ => {==}; \{}}}; \{Nt.Wd.word: \{Zero: _ => _ => {==}; \{Succ: _ => _ => _ => {==}; \{}}}; \{Nt.Wd.u32: _ => _ => {==}; \{Nt.Wd.fun: _ => _ => {==}; \{Nt.Wd.exp: _ => _ => {==}; \{Nt.Wd.none: _ => {==}; \{Nt.Wd.hdr: _ => _ => _ => {==}; \{Nt.Wd.fwd: _ => _ => {==}; \{Nt.Wd.adr: _ => _ => {==}; \{Nt.Wd.num: _ => _ => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => _ => {==}; \{Nt.Wd.flat: _ => _ => _ => {==}; \{Nt.Wd.slot: _ => _ => _ => {==}; \{Nt.Wd.raw: _ => _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}} : @w2: Nt.Wd -> @h3: Re.Is(n, w2, lo, hi) -> K.Yes(Cn.Few(w2))}(w, his), words.all_count_ok(rest, n, m, b, 1n+k, hrest))

def all_count_ok.get(ws: List<&2, Nt.Wd>, i: Nat, +w: Nt.Wd,
  ha: AllCountOk(ws), hg: {Nt.Wds.get(ws, i) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  K.Yes(Cn.Few(w)):
  match ws i ha hg:
    case Nil{} _ _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Con{+x, _} 0n Tuple{hx, _} h0:
      %K.some.inj(Nt.Wd, x, w, h0) : K.Yes(Cn.Few(_))
      hx
    case Con{_, +rest} 1n+p Tuple{_, hr} h0:
      all_count_ok.get(rest, p, w, hr, h0)

def mem.load.if.count_ok(ok: Bool, +ws: List<&2, Nt.Wd>, +a: Nat, +w: Nt.Wd,
  ha: AllCountOk(ws), h: {Nt.Mem.load.if(ok, ws, a) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  K.Yes(Cn.Few(w)):
  match ok h:
    case True{} h0:
      %K.some.inj(Nt.Wd, Nt.Mem.get(ws, a), w, h0) : {Cn.Few(_) == ok : Bool}
      {\{Some: w2 => e0 => all_count_ok.get(ws, a, w2, ha, e0); \{None: _ => {==}; \{}}} : @mw2: Maybe<&2, Nt.Wd> -> @em2: {Nt.Wds.get(ws, a) == mw2 : Maybe<&2, Nt.Wd>} -> K.Yes(Cn.Few(Maybe.default(&2, Nt.Wd, mw2, Nt.Wd.raw{Nil{}})))}(Nt.Wds.get(ws, a), {==})
    case False{} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)

def mem.load.count_ok(+ws: List<&2, Nt.Wd>, +pg: Nat, xw: Nt.Wd, +i: Nat, +w: Nt.Wd,
  ha: AllCountOk(ws), h: {Nt.Mem.load(ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  K.Yes(Cn.Few(w)):
  match xw h:
    case Nt.Wd.ptr{_, _, +a, _} h0: mem.load.if.count_ok(Nt.Mem.has(Nat.add(i, a), pg), ws, Nat.add(i, a), w, ha, h0)
    case Nt.Wd.adr{+a} h0: mem.load.if.count_ok(Nt.Mem.has(Nat.add(i, a), pg), ws, Nat.add(i, a), w, ha, h0)
    case Nt.Wd.ctor{_} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.odd{_} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.lab{_} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.rfl{} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.opq{} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.nil{} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.nat{_} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.word{_, _} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.u32{_} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.fun{_} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.exp{_} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.none{} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.hdr{_, _} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.fwd{_} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.num{_} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.arr{_, _, _, _} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.flat{_, _} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.slot{_, _} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.raw{_} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)

def wd.part.count_ok(xw: Nt.Wd, i: Nat, +w: Nt.Wd, h: {Nt.Wd.part(xw, i) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  K.Yes(Cn.Few(w)):
  match xw i h:
    case Nt.Wd.nat{1n++m} 0n h0:
      %K.some.inj(Nt.Wd, Nt.Wd.nat{m}, w, h0) : K.Yes(Cn.Few(_))
      Cn.nat(m)
    case Nt.Wd.word{1n+_, WCon{b, _}} 0n h0:
      %K.some.inj(Nt.Wd, Nt.Wd.ctor{Nt.Name.bool(b)}, w, h0) : K.Yes(Cn.Few(_))
      {==}
    case Nt.Wd.word{1n++m, WCon{_, +t}} 1n h0:
      %K.some.inj(Nt.Wd, Nt.Wd.word{m, t}, w, h0) : K.Yes(Cn.Few(_))
      Cn.word(m, t)
    case Nt.Wd.u32{x} 0n h0:
      %K.some.inj(Nt.Wd, Nt.Wd.word{32n, x}, w, h0) : K.Yes(Cn.Few(_))
      {==}
    case Nt.Wd.ptr{_, _, _, _} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.ctor{_} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.odd{_} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.lab{_} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.rfl{} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.opq{} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.nil{} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.nat{0n} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.nat{1n+_} 1n+_ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.word{0n, _} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.word{1n+_, WCon{_, _}} 2n+_ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.u32{_} 1n+_ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.fun{_} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.exp{_} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.none{} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.hdr{_, _} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.fwd{_} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.adr{_} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.num{_} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.arr{_, _, _, _} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.flat{_, _} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.slot{_, _} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.raw{_} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)

def exp.byte.run.count_ok(+ws: List<&2, Nt.Wd>, +pg: Nat, xw: Nt.Wd, yw: Nt.Wd, +w: Nt.Wd,
  h: {Nt.Exp.byte.run(ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>}) -> K.Yes(Cn.Few(w)):
  match xw yw h:
    case Nt.Wd.adr{b} Nt.Wd.num{m} h0: {\{Nt.Place: a => i => h04 => {\{Some: \{Nt.Wd.raw: bs => h03 => {\{Some: b3 => h02 => (%K.some.inj(Nt.Wd, Nt.Wd.word{8n, b3}, w, h02) : K.Yes(Cn.Few(_)); {==}); \{None: h02 => K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h02); \{}}} : @mb2: Maybe<&2, Word(8n)> -> @h2: {Maybe.map(&2, Word(8n), Nt.Wd, b2 => Nt.Wd.word{8n, b2}, mb2) == Some{w} : Maybe<&2, Nt.Wd>} -> K.Yes(Cn.Few(w))}(List.get(&2, Word(8n), bs, i), h03); \{Nt.Wd.ptr: _ => _ => _ => _ => h03 => K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h03); \{Nt.Wd.ctor: _ => h03 => K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h03); \{Nt.Wd.odd: _ => h03 => K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h03); \{Nt.Wd.lab: _ => h03 => K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h03); \{Nt.Wd.rfl: h03 => K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h03); \{Nt.Wd.opq: h03 => K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h03); \{Nt.Wd.nil: h03 => K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h03); \{Nt.Wd.nat: _ => h03 => K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h03); \{Nt.Wd.word: _ => _ => h03 => K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h03); \{Nt.Wd.u32: _ => h03 => K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h03); \{Nt.Wd.fun: _ => h03 => K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h03); \{Nt.Wd.exp: _ => h03 => K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h03); \{Nt.Wd.none: h03 => K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h03); \{Nt.Wd.hdr: _ => _ => h03 => K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h03); \{Nt.Wd.fwd: _ => h03 => K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h03); \{Nt.Wd.adr: _ => h03 => K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h03); \{Nt.Wd.num: _ => h03 => K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h03); \{Nt.Wd.arr: _ => _ => _ => _ => h03 => K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h03); \{Nt.Wd.flat: _ => _ => h03 => K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h03); \{Nt.Wd.slot: _ => _ => h03 => K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h03); \{}}}}}}}}}}}}}}}}}}}}}}; \{None: h03 => K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h03); \{}}} : @mw2: Maybe<&2, Nt.Wd> -> @h3: {Nt.Raw.get(mw2, i) == Some{w} : Maybe<&2, Nt.Wd>} -> K.Yes(Cn.Few(w))}(Nt.Mem.load(ws, pg, Nt.Wd.adr{a}, 0n), h04); \{}} : @p2: Nt.Place -> @h4: {Nt.Mem.byte(ws, pg, p2) == Some{w} : Maybe<&2, Nt.Wd>} -> K.Yes(Cn.Few(w))}(Nt.Place.of(m, b), h0)
    case Nt.Wd.adr{_} Nt.Wd.ptr{_, _, _, _} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.ctor{_} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.odd{_} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.lab{_} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.rfl{} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.opq{} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.nil{} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.nat{_} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.word{_, _} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.u32{_} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.fun{_} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.exp{_} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.none{} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.hdr{_, _} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.fwd{_} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.adr{_} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.arr{_, _, _, _} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.flat{_, _} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.slot{_, _} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.raw{_} h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.ptr{_, _, _, _} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.ctor{_} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.odd{_} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.lab{_} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.rfl{} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.opq{} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.nil{} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.nat{_} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.word{_, _} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.u32{_} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.fun{_} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.exp{_} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.none{} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.hdr{_, _} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.fwd{_} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.num{_} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.arr{_, _, _, _} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.flat{_, _} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.slot{_, _} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)
    case Nt.Wd.raw{_} _ h0: K.none.some(Nt.Wd, K.Yes(Cn.Few(w)), w, h0)

# Scrubbing unused immediate operands and impossible exact-count labels
# whether the code of p reads its second operand: that of a float operation does, also when it takes one
def PrimCodeUsesY(p: Nt.Prim) -> Bool:
  match p:
    case Nt.Prim.f32{_}: True{}
    case +p0: Nt.Prim.is_two(p0)

def OpCodeUsesY(o: Nt.Op) -> Bool:
  match o:
    case Nt.Op.prim{p}: PrimCodeUsesY(p)
    case +o0: Nt.Op.is_two(o0)

def TestCodeUsesY(o: Nt.Test) -> Bool:
  match o:
    case Nt.Test.eq{}: True{}
    case Nt.Test.lt{}: True{}
    case Nt.Test.same{}: True{}
    case Nt.Test.bits{}: True{}
    case Nt.Test.rel{Nt.Rel.eq{}}: True{}
    case Nt.Test.rel{Nt.Rel.lt{}}: True{}
    case _: False{}

def ScrubTest(o: Nt.Test) -> Nt.Test:
  match o:
    case Nt.Test.exact{k, 1n+(+p)}:
      Bool.pick(Nt.Test, Nat.is_lt(p, 15n), Nt.Test.exact{k, 1n+p}, Nt.Test.exact{Nt.Name.bool(False{}), 1n+p})
    case o0:
      o0

def ScrubImm(use: Bool, e: Nt.Exp) -> Nt.Exp:
  match use e:
    case False{} Nt.Exp.imm{_}: Nt.Exp.imm{Nt.Wd.nil{}}
    case _ e0: e0

def ScrubExp(e: Nt.Exp) -> Nt.Exp:
  match e:
    case Nt.Exp.loc{i}: Nt.Exp.loc{i}
    case Nt.Exp.imm{w}: Nt.Exp.imm{w}
    case Nt.Exp.reg{i}: Nt.Exp.reg{i}
    case Nt.Exp.load{x, i}: Nt.Exp.load{ScrubExp(x), i}
    case Nt.Exp.field{k, x, i}: Nt.Exp.field{k, ScrubExp(x), i}
    case Nt.Exp.byte{x, y}: Nt.Exp.byte{ScrubExp(x), ScrubExp(y)}
    case Nt.Exp.op{+o, x, +y}: Nt.Exp.op{o, ScrubExp(x), ScrubImm(OpCodeUsesY(o), ScrubExp(y))}
    case Nt.Exp.if{+o, x, +y, a, b}: Nt.Exp.if{ScrubTest(o), ScrubExp(x), ScrubImm(TestCodeUsesY(o), ScrubExp(y)), ScrubExp(a), ScrubExp(b)}

def snd.ExpOk(-a: Nt.Exp, -n: Re.Nums, -g02: Cd.Out, ra: K.P2(Ex.ExpOk(ScrubExp(a), n), InstrWordsOk.xs(g02, n))) ->  InstrWordsOk.xs(g02, n):
  K.p2.snd(Ex.ExpOk(ScrubExp(a), n), InstrWordsOk.xs(g02, n), ra)


def fst.ExpOk(-a: Nt.Exp, -n: Re.Nums, -g02: Cd.Out, ra: K.P2(Ex.ExpOk(ScrubExp(a), n), InstrWordsOk.xs(g02, n))) -> Ex.ExpOk(ScrubExp(a), n):
  K.p2.fst(Ex.ExpOk(ScrubExp(a), n), InstrWordsOk.xs(g02, n), ra)


def p2.ScrubExp(-y: Nt.Exp, -n: Re.Nums, -r2: Cd.Out) -> Data:
  K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk.xs(r2, n))


def run.ScrubExp(e: Nt.Exp, vs: List<&2, Nt.Wd>, ws: List<&2, Nt.Wd>, gs: List<&2, Nt.Wd>, pg: Nat) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.run(ScrubExp(e), vs, ws, gs, pg)


def p2.ExpOk(-e: Nt.Exp, -n: Re.Nums, -r: Cd.Out) -> Data:
  K.P2(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n))


def ScrubUnused(use: Bool, e: Nt.Exp) -> Nt.Exp:
  ScrubImm(use, ScrubExp(e))

def TestCodeUsesY.of2(o: Nt.Test, y: Nt.Exp) -> Nt.Exp:
  ScrubUnused(TestCodeUsesY(o), y)


def op.calc.ignore_y(o: Nt.Op, +xr: Cd.Ref, +y1: Cd.Ref, +y2: Cd.Ref,
  h: K.No(OpCodeUsesY(o))) -> {Cd.Op.calc(o, xr, y1) == Cd.Op.calc(o, xr, y2) : Cd.Calc}:
  match o h:
    case Nt.Op.q1{} _: {==}
    case Nt.Op.succ{} _: {==}
    case Nt.Op.to_u32{} _: {==}
    case Nt.Op.label{} _: {==}
    case Nt.Op.odd{} _: {==}
    case Nt.Op.data{} _: {==}
    case Nt.Op.prim{+p} h0: {\{Nt.Prim.nat_double: _ => {==}; \{Nt.Prim.nat_pred: _ => {==}; \{Nt.Prim.u32_not: _ => {==}; \{Nt.Prim.u32_inc: _ => {==}; \{Nt.Prim.u32_shl: _ => {==}; \{Nt.Prim.u32_shr: _ => {==}; \{Nt.Prim.u32_to_nat: _ => {==}; \{Nt.Prim.u32_count: _ => _ => {==}; \{Nt.Prim.u32_from_nat: _ => {==}; \{Nt.Prim.u32_fit: _ => _ => {==}; \{Nt.Prim.word_u32: _ => _ => {==}; \{Nt.Prim.word_nat: _ => _ => {==}; \{Nt.Prim.u32_word: _ => {==}; \{Nt.Prim.word_tail: _ => _ => {==}; \{Nt.Prim.nat_add: hf2 => K.ft({Cd.Prim.calc(Nt.Prim.nat_add{}, xr, y1) == Cd.Prim.calc(Nt.Prim.nat_add{}, xr, y2) : Cd.Calc}, hf2); \{Nt.Prim.nat_sub: hf2 => K.ft({Cd.Prim.calc(Nt.Prim.nat_sub{}, xr, y1) == Cd.Prim.calc(Nt.Prim.nat_sub{}, xr, y2) : Cd.Calc}, hf2); \{Nt.Prim.nat_mul: hf2 => K.ft({Cd.Prim.calc(Nt.Prim.nat_mul{}, xr, y1) == Cd.Prim.calc(Nt.Prim.nat_mul{}, xr, y2) : Cd.Calc}, hf2); \{Nt.Prim.nat_div: hf2 => K.ft({Cd.Prim.calc(Nt.Prim.nat_div{}, xr, y1) == Cd.Prim.calc(Nt.Prim.nat_div{}, xr, y2) : Cd.Calc}, hf2); \{Nt.Prim.nat_mod: hf2 => K.ft({Cd.Prim.calc(Nt.Prim.nat_mod{}, xr, y1) == Cd.Prim.calc(Nt.Prim.nat_mod{}, xr, y2) : Cd.Calc}, hf2); \{Nt.Prim.u32_add: hf2 => K.ft({Cd.Prim.calc(Nt.Prim.u32_add{}, xr, y1) == Cd.Prim.calc(Nt.Prim.u32_add{}, xr, y2) : Cd.Calc}, hf2); \{Nt.Prim.u32_sub: hf2 => K.ft({Cd.Prim.calc(Nt.Prim.u32_sub{}, xr, y1) == Cd.Prim.calc(Nt.Prim.u32_sub{}, xr, y2) : Cd.Calc}, hf2); \{Nt.Prim.u32_mul: hf2 => K.ft({Cd.Prim.calc(Nt.Prim.u32_mul{}, xr, y1) == Cd.Prim.calc(Nt.Prim.u32_mul{}, xr, y2) : Cd.Calc}, hf2); \{Nt.Prim.u32_div: hf2 => K.ft({Cd.Prim.calc(Nt.Prim.u32_div{}, xr, y1) == Cd.Prim.calc(Nt.Prim.u32_div{}, xr, y2) : Cd.Calc}, hf2); \{Nt.Prim.u32_mod: hf2 => K.ft({Cd.Prim.calc(Nt.Prim.u32_mod{}, xr, y1) == Cd.Prim.calc(Nt.Prim.u32_mod{}, xr, y2) : Cd.Calc}, hf2); \{Nt.Prim.u32_and: hf2 => K.ft({Cd.Prim.calc(Nt.Prim.u32_and{}, xr, y1) == Cd.Prim.calc(Nt.Prim.u32_and{}, xr, y2) : Cd.Calc}, hf2); \{Nt.Prim.u32_or: hf2 => K.ft({Cd.Prim.calc(Nt.Prim.u32_or{}, xr, y1) == Cd.Prim.calc(Nt.Prim.u32_or{}, xr, y2) : Cd.Calc}, hf2); \{Nt.Prim.u32_xor: hf2 => K.ft({Cd.Prim.calc(Nt.Prim.u32_xor{}, xr, y1) == Cd.Prim.calc(Nt.Prim.u32_xor{}, xr, y2) : Cd.Calc}, hf2); \{Nt.Prim.u32_shln: hf2 => K.ft({Cd.Prim.calc(Nt.Prim.u32_shln{}, xr, y1) == Cd.Prim.calc(Nt.Prim.u32_shln{}, xr, y2) : Cd.Calc}, hf2); \{Nt.Prim.u32_shrn: hf2 => K.ft({Cd.Prim.calc(Nt.Prim.u32_shrn{}, xr, y1) == Cd.Prim.calc(Nt.Prim.u32_shrn{}, xr, y2) : Cd.Calc}, hf2); \{Nt.Prim.f32: f => hf2 => K.ft({Cd.Prim.calc(Nt.Prim.f32{f}, xr, y1) == Cd.Prim.calc(Nt.Prim.f32{f}, xr, y2) : Cd.Calc}, hf2); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : @p2: Nt.Prim -> @h2: K.No(PrimCodeUsesY(p2)) -> {Cd.Prim.calc(p2, xr, y1) == Cd.Prim.calc(p2, xr, y2) : Cd.Calc}}(p, h0)
    case Nt.Op.adr{} _: {==}
    case Nt.Op.fwd{} _: {==}
    case Nt.Op.half{} _: {==}
    case Nt.Op.words{} _: {==}
    case Nt.Op.left{} _: {==}
    case Nt.Op.right{} _: {==}
    case Nt.Op.from{} _: {==}
    case Nt.Op.count{} _: {==}
    case Nt.Op.num{} _: {==}
    case Nt.Op.u32_of_num{} _: {==}
    case Nt.Op.share{} _: {==}
    case Nt.Op.fresh{} _: {==}
    case Nt.Op.cons{} hf: K.ft({Cd.Op.calc(Nt.Op.cons{}, xr, y1) == Cd.Op.calc(Nt.Op.cons{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Op.snoc{} hf: K.ft({Cd.Op.calc(Nt.Op.snoc{}, xr, y1) == Cd.Op.calc(Nt.Op.snoc{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Op.build{} hf: K.ft({Cd.Op.calc(Nt.Op.build{}, xr, y1) == Cd.Op.calc(Nt.Op.build{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Op.move{} hf: K.ft({Cd.Op.calc(Nt.Op.move{}, xr, y1) == Cd.Op.calc(Nt.Op.move{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Op.size{} hf: K.ft({Cd.Op.calc(Nt.Op.size{}, xr, y1) == Cd.Op.calc(Nt.Op.size{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Op.plus{} hf: K.ft({Cd.Op.calc(Nt.Op.plus{}, xr, y1) == Cd.Op.calc(Nt.Op.plus{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Op.minus{} hf: K.ft({Cd.Op.calc(Nt.Op.minus{}, xr, y1) == Cd.Op.calc(Nt.Op.minus{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Op.at{} hf: K.ft({Cd.Op.calc(Nt.Op.at{}, xr, y1) == Cd.Op.calc(Nt.Op.at{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Op.span{} hf: K.ft({Cd.Op.calc(Nt.Op.span{}, xr, y1) == Cd.Op.calc(Nt.Op.span{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Op.add{} hf: K.ft({Cd.Op.calc(Nt.Op.add{}, xr, y1) == Cd.Op.calc(Nt.Op.add{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Op.sub{} hf: K.ft({Cd.Op.calc(Nt.Op.sub{}, xr, y1) == Cd.Op.calc(Nt.Op.sub{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Op.slot{} hf: K.ft({Cd.Op.calc(Nt.Op.slot{}, xr, y1) == Cd.Op.calc(Nt.Op.slot{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Op.arr{} hf: K.ft({Cd.Op.calc(Nt.Op.arr{}, xr, y1) == Cd.Op.calc(Nt.Op.arr{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Op.mul{} hf: K.ft({Cd.Op.calc(Nt.Op.mul{}, xr, y1) == Cd.Op.calc(Nt.Op.mul{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Op.keep{} hf: K.ft({Cd.Op.calc(Nt.Op.keep{}, xr, y1) == Cd.Op.calc(Nt.Op.keep{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Op.own{} hf: K.ft({Cd.Op.calc(Nt.Op.own{}, xr, y1) == Cd.Op.calc(Nt.Op.own{}, xr, y2) : Cd.Calc}, hf)

def special.count.ne_big(+s: Nt.Special, p: Nat, h: K.No(Nat.is_lt(p, 15n))) ->
  K.No(Nat.is_eq(Cd.Special.count(s), 1n+p)):
  match p h:
    case 0n hf: K.ft(K.No(Nat.is_eq(Cd.Special.count(s), 1n)), hf)
    case 1n hf: K.ft(K.No(Nat.is_eq(Cd.Special.count(s), 2n)), hf)
    case 2n+q _: {\{Nt.Special.zero: {==}; \{Nt.Special.succ: {==}; \{Nt.Special.wnil: {==}; \{Nt.Special.wcon: {==}; \{Nt.Special.u32: {==}; \{Nt.Special.none: {==}; \{}}}}}}} : @s2: Nt.Special -> K.No(Nat.is_eq(Cd.Special.count(s2), 3n+q))}(s)

def scrub.test.steps(o: Nt.Test, +xr: Cd.Ref, +yr: Cd.Ref) ->
  {Cd.Test.steps(ScrubTest(o), xr, yr) == Cd.Test.steps(o, xr, yr) : List<&2, Cd.Step>}:
  match o:
    case Nt.Test.exact{+k, 1n++p}: {\{True: _ => {==}; \{False: +ef => (+ek1 = special.count.ne_big(Nt.Special.of(k), p, ef); +ek2 = special.count.ne_big(Nt.Special.of(Nt.Name.bool(False{})), p, ef); %Equal.sym(Bool, Nat.is_lt(p, 15n), False{}, ef) : {Cd.Steps.join(Bool.pick(List<&2, Cd.Step>, Nat.is_eq(Cd.Special.count(Nt.Special.of(Nt.Name.bool(False{}))), 1n+p), Cd.Special.is(Nt.Special.of(Nt.Name.bool(False{})), xr), Nil{}), Bool.pick(List<&2, Cd.Step>, _, [Cd.Step.need{Ma.Op.high{}, xr, Cd.Ref.const{Cd.Word32.k{4294967215}, Cd.Word32.high{Nt.Name.bool(False{}), U32.or(32, U32.from_nat(1n+p))}}}], Cd.Never(xr))) == Cd.Steps.join(Bool.pick(List<&2, Cd.Step>, Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), 1n+p), Cd.Special.is(Nt.Special.of(k), xr), Nil{}), Bool.pick(List<&2, Cd.Step>, _, [Cd.Step.need{Ma.Op.high{}, xr, Cd.Ref.const{Cd.Word32.k{4294967215}, Cd.Word32.high{k, U32.or(32, U32.from_nat(1n+p))}}}], Cd.Never(xr))) : List<&2, Cd.Step>}; %Equal.sym(Bool, Nat.is_eq(Cd.Special.count(Nt.Special.of(Nt.Name.bool(False{}))), 1n+p), False{}, ek2) : {Cd.Steps.join(Bool.pick(List<&2, Cd.Step>, _, Cd.Special.is(Nt.Special.of(Nt.Name.bool(False{})), xr), Nil{}), Cd.Never(xr)) == Cd.Steps.join(Bool.pick(List<&2, Cd.Step>, Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), 1n+p), Cd.Special.is(Nt.Special.of(k), xr), Nil{}), Cd.Never(xr)) : List<&2, Cd.Step>}; %Equal.sym(Bool, Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), 1n+p), False{}, ek1) : {Cd.Never(xr) == Cd.Steps.join(Bool.pick(List<&2, Cd.Step>, _, Cd.Special.is(Nt.Special.of(k), xr), Nil{}), Cd.Never(xr)) : List<&2, Cd.Step>}; {==}); \{}}} : @b2: Bool -> @+eb2: {Nat.is_lt(p, 15n) == b2 : Bool} -> {Cd.Test.steps(Bool.pick(Nt.Test, b2, Nt.Test.exact{k, 1n+p}, Nt.Test.exact{Nt.Name.bool(False{}), 1n+p}), xr, yr) == Cd.Test.steps(Nt.Test.exact{k, 1n+p}, xr, yr) : List<&2, Cd.Step>}}(Nat.is_lt(p, 15n), {==})
    case Nt.Test.exact{_, 0n}: {==}
    case Nt.Test.eq{}: {==}
    case Nt.Test.lt{}: {==}
    case Nt.Test.is_ctor{}: {==}
    case Nt.Test.ctor{_}: {==}
    case Nt.Test.count{_, _}: {==}
    case Nt.Test.is_pair{}: {==}
    case Nt.Test.pair{_}: {==}
    case Nt.Test.live{}: {==}
    case Nt.Test.fun{}: {==}
    case Nt.Test.exp{}: {==}
    case Nt.Test.is_lab{}: {==}
    case Nt.Test.lab{_}: {==}
    case Nt.Test.same{}: {==}
    case Nt.Test.rfl{}: {==}
    case Nt.Test.nil{}: {==}
    case Nt.Test.con{}: {==}
    case Nt.Test.none{}: {==}
    case Nt.Test.small{}: {==}
    case Nt.Test.bits{}: {==}
    case Nt.Test.num{_}: {==}
    case Nt.Test.rel{_}: {==}
    case Nt.Test.ptr{}: {==}
    case Nt.Test.data{}: {==}
    case Nt.Test.fwd{}: {==}
    case Nt.Test.arr{}: {==}
    case Nt.Test.unique{}: {==}

def test.steps.ignore_y(o: Nt.Test, +xr: Cd.Ref, +y1: Cd.Ref, +y2: Cd.Ref,
  h: K.No(TestCodeUsesY(o))) ->
  {Cd.Test.steps(o, xr, y1) == Cd.Test.steps(o, xr, y2) : List<&2, Cd.Step>}:
  match o h:
    case Nt.Test.eq{} hf: K.ft({Cd.Test.steps(Nt.Test.eq{}, xr, y1) == Cd.Test.steps(Nt.Test.eq{}, xr, y2) : List<&2, Cd.Step>}, hf)
    case Nt.Test.lt{} hf: K.ft({Cd.Test.steps(Nt.Test.lt{}, xr, y1) == Cd.Test.steps(Nt.Test.lt{}, xr, y2) : List<&2, Cd.Step>}, hf)
    case Nt.Test.same{} hf: K.ft({Cd.Test.steps(Nt.Test.same{}, xr, y1) == Cd.Test.steps(Nt.Test.same{}, xr, y2) : List<&2, Cd.Step>}, hf)
    case Nt.Test.bits{} hf: K.ft({Cd.Test.steps(Nt.Test.bits{}, xr, y1) == Cd.Test.steps(Nt.Test.bits{}, xr, y2) : List<&2, Cd.Step>}, hf)
    case Nt.Test.rel{Nt.Rel.eq{}} hf: K.ft({Cd.Test.steps(Nt.Test.rel{Nt.Rel.eq{}}, xr, y1) == Cd.Test.steps(Nt.Test.rel{Nt.Rel.eq{}}, xr, y2) : List<&2, Cd.Step>}, hf)
    case Nt.Test.rel{Nt.Rel.lt{}} hf: K.ft({Cd.Test.steps(Nt.Test.rel{Nt.Rel.lt{}}, xr, y1) == Cd.Test.steps(Nt.Test.rel{Nt.Rel.lt{}}, xr, y2) : List<&2, Cd.Step>}, hf)
    case Nt.Test.rel{Nt.Rel.bit{}} _: {==}
    case Nt.Test.is_ctor{} _: {==}
    case Nt.Test.ctor{_} _: {==}
    case Nt.Test.count{_, _} _: {==}
    case Nt.Test.exact{_, _} _: {==}
    case Nt.Test.is_pair{} _: {==}
    case Nt.Test.pair{_} _: {==}
    case Nt.Test.live{} _: {==}
    case Nt.Test.fun{} _: {==}
    case Nt.Test.exp{} _: {==}
    case Nt.Test.is_lab{} _: {==}
    case Nt.Test.lab{_} _: {==}
    case Nt.Test.rfl{} _: {==}
    case Nt.Test.nil{} _: {==}
    case Nt.Test.con{} _: {==}
    case Nt.Test.none{} _: {==}
    case Nt.Test.small{} _: {==}
    case Nt.Test.num{_} _: {==}
    case Nt.Test.ptr{} _: {==}
    case Nt.Test.data{} _: {==}
    case Nt.Test.fwd{} _: {==}
    case Nt.Test.arr{} _: {==}
    case Nt.Test.unique{} _: {==}

def scrub.test.valid(o: Nt.Test) -> {Nt.Test.is_valid(ScrubTest(o)) == Nt.Test.is_valid(o) : Bool}:
  match o:
    case Nt.Test.exact{+k, 1n++p}: By.bool(Nat.is_lt(p, 15n), b => K.Yes(Nt.Test.is_valid(Bool.pick(Nt.Test, b, Nt.Test.exact{k, 1n+p}, Nt.Test.exact{Nt.Name.bool(False{}), 1n+p}))), {==}, {==})
    case Nt.Test.exact{_, 0n}: {==}
    case Nt.Test.eq{}: {==}
    case Nt.Test.lt{}: {==}
    case Nt.Test.is_ctor{}: {==}
    case Nt.Test.ctor{_}: {==}
    case Nt.Test.count{_, _}: {==}
    case Nt.Test.is_pair{}: {==}
    case Nt.Test.pair{_}: {==}
    case Nt.Test.live{}: {==}
    case Nt.Test.fun{}: {==}
    case Nt.Test.exp{}: {==}
    case Nt.Test.is_lab{}: {==}
    case Nt.Test.lab{_}: {==}
    case Nt.Test.same{}: {==}
    case Nt.Test.rfl{}: {==}
    case Nt.Test.nil{}: {==}
    case Nt.Test.con{}: {==}
    case Nt.Test.none{}: {==}
    case Nt.Test.small{}: {==}
    case Nt.Test.bits{}: {==}
    case Nt.Test.num{_}: {==}
    case Nt.Test.rel{_}: {==}
    case Nt.Test.ptr{}: {==}
    case Nt.Test.data{}: {==}
    case Nt.Test.fwd{}: {==}
    case Nt.Test.arr{}: {==}
    case Nt.Test.unique{}: {==}

def test.calc.exact.big.go(+x0: Nt.Wd, +k1: Re.Bs(), +k2: Re.Bs(), +p: Nat,
  +hx0: K.Yes(Cn.Few(x0)), +hge: K.No(Nat.is_lt(p, 15n))) ->
  {Some{Nt.Label.is(Nt.Wd.label(x0), k1) && Nat.is_eq(1n+p, Nt.Wd.count(x0))} ==
   Some{Nt.Label.is(Nt.Wd.label(x0), k2) && Nat.is_eq(1n+p, Nt.Wd.count(x0))} : Maybe<&2, Bool>}:
  +t2 = Nt.Label.is(Nt.Wd.label(x0), k1)
  +t1 = Nt.Label.is(Nt.Wd.label(x0), k2)
  +ene = Stests.nat.ge16.ne(p, Nt.Wd.count(x0), hge, hx0)
  %Equal.sym(Bool, Nat.is_eq(1n+p, Nt.Wd.count(x0)), False{}, ene) :
    {Some{t2 && _} == Some{t1 && _} : Maybe<&2, Bool>}
  %Equal.sym(Bool, t2 && False{}, False{}, K.and.f(t2)) :
    {Some{_} == Some{t1 && False{}} : Maybe<&2, Bool>}
  %Equal.sym(Bool, t1 && False{}, False{}, K.and.f(t1)) :
    {Some{False{}} == Some{_} : Maybe<&2, Bool>}
  {==}

def test.calc.exact.big(xw: Nt.Wd, +k1: Re.Bs(), +k2: Re.Bs(), +p: Nat, +yw: Nt.Wd,
  +hx: K.Yes(Cn.Few(xw)), +hge: K.No(Nat.is_lt(p, 15n))) ->
  {Nt.Test.calc(Nt.Test.exact{k1, 1n+p}, xw, yw) == Nt.Test.calc(Nt.Test.exact{k2, 1n+p}, xw, yw) : Maybe<&2, Bool>}:
  match xw hx:
    case Nt.Wd.odd{_} _: {==}
    case Nt.Wd.ptr{+t, +d, +a, +u} hx0: test.calc.exact.big.go(Nt.Wd.ptr{t, d, a, u}, k1, k2, p, hx0, hge)
    case Nt.Wd.ctor{+k} hx0: test.calc.exact.big.go(Nt.Wd.ctor{k}, k1, k2, p, hx0, hge)
    case Nt.Wd.lab{+k} hx0: test.calc.exact.big.go(Nt.Wd.lab{k}, k1, k2, p, hx0, hge)
    case Nt.Wd.rfl{} hx0: test.calc.exact.big.go(Nt.Wd.rfl{}, k1, k2, p, hx0, hge)
    case Nt.Wd.opq{} hx0: test.calc.exact.big.go(Nt.Wd.opq{}, k1, k2, p, hx0, hge)
    case Nt.Wd.nil{} hx0: test.calc.exact.big.go(Nt.Wd.nil{}, k1, k2, p, hx0, hge)
    case Nt.Wd.nat{+m} hx0: test.calc.exact.big.go(Nt.Wd.nat{m}, k1, k2, p, hx0, hge)
    case Nt.Wd.word{+m, +w0} hx0: test.calc.exact.big.go(Nt.Wd.word{m, w0}, k1, k2, p, hx0, hge)
    case Nt.Wd.u32{+w0} hx0: test.calc.exact.big.go(Nt.Wd.u32{w0}, k1, k2, p, hx0, hge)
    case Nt.Wd.fun{+f} hx0: test.calc.exact.big.go(Nt.Wd.fun{f}, k1, k2, p, hx0, hge)
    case Nt.Wd.exp{+f} hx0: test.calc.exact.big.go(Nt.Wd.exp{f}, k1, k2, p, hx0, hge)
    case Nt.Wd.none{} hx0: test.calc.exact.big.go(Nt.Wd.none{}, k1, k2, p, hx0, hge)
    case Nt.Wd.hdr{+m, +f} hx0: test.calc.exact.big.go(Nt.Wd.hdr{m, f}, k1, k2, p, hx0, hge)
    case Nt.Wd.fwd{+a} hx0: test.calc.exact.big.go(Nt.Wd.fwd{a}, k1, k2, p, hx0, hge)
    case Nt.Wd.adr{+a} hx0: test.calc.exact.big.go(Nt.Wd.adr{a}, k1, k2, p, hx0, hge)
    case Nt.Wd.num{+m} hx0: test.calc.exact.big.go(Nt.Wd.num{m}, k1, k2, p, hx0, hge)
    case Nt.Wd.arr{+a, +s, +k, +u} hx0: test.calc.exact.big.go(Nt.Wd.arr{a, s, k, u}, k1, k2, p, hx0, hge)
    case Nt.Wd.flat{+fws, +fpg} hx0: test.calc.exact.big.go(Nt.Wd.flat{fws, fpg}, k1, k2, p, hx0, hge)
    case Nt.Wd.slot{+a, +m} hx0: test.calc.exact.big.go(Nt.Wd.slot{a, m}, k1, k2, p, hx0, hge)
    case Nt.Wd.raw{+bs} hx0: test.calc.exact.big.go(Nt.Wd.raw{bs}, k1, k2, p, hx0, hge)

def scrub.test.run(o: Nt.Test, +xw: Nt.Wd, +yw: Nt.Wd, +hx: K.Yes(Cn.Few(xw))) ->
  {Nt.Test.run(ScrubTest(o), xw, yw) == Nt.Test.run(o, xw, yw) : Maybe<&2, Bool>}:
  match o:
    case Nt.Test.exact{+k, 1n++p}: {\{True: _ => {==}; \{False: ef => (%Equal.sym(Bool, Nt.Test.is_ok(Nt.Test.exact{Nt.Name.bool(False{}), 1n+p}, Nt.Wd.sort(xw)), Nt.Test.is_ok(Nt.Test.exact{k, 1n+p}, Nt.Wd.sort(xw)), {\{Nt.Sort.value: {==}; \{Nt.Sort.none: {==}; \{Nt.Sort.head: {==}; \{Nt.Sort.other: {==}; \{Nt.Sort.raw: {==}; \{}}}}}} : @s2: Nt.Sort -> {Nt.Test.is_ok(Nt.Test.exact{Nt.Name.bool(False{}), 1n+p}, s2) == Nt.Test.is_ok(Nt.Test.exact{k, 1n+p}, s2) : Bool}}(Nt.Wd.sort(xw))) : {Nt.Test.run.if(_, Nt.Test.calc(Nt.Test.exact{Nt.Name.bool(False{}), 1n+p}, xw, yw)) == Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.exact{k, 1n+p}, Nt.Wd.sort(xw)), Nt.Test.calc(Nt.Test.exact{k, 1n+p}, xw, yw)) : Maybe<&2, Bool>}; Equal.cong(Maybe<&2, Bool>, Maybe<&2, Bool>, r => Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.exact{k, 1n+p}, Nt.Wd.sort(xw)), r), Nt.Test.calc(Nt.Test.exact{Nt.Name.bool(False{}), 1n+p}, xw, yw), Nt.Test.calc(Nt.Test.exact{k, 1n+p}, xw, yw), test.calc.exact.big(xw, Nt.Name.bool(False{}), k, p, yw, hx, ef))); \{}}} : @b2: Bool -> @eb2: {Nat.is_lt(p, 15n) == b2 : Bool} -> {Nt.Test.run(Bool.pick(Nt.Test, b2, Nt.Test.exact{k, 1n+p}, Nt.Test.exact{Nt.Name.bool(False{}), 1n+p}), xw, yw) == Nt.Test.run(Nt.Test.exact{k, 1n+p}, xw, yw) : Maybe<&2, Bool>}}(Nat.is_lt(p, 15n), {==})
    case Nt.Test.exact{_, 0n}: {==}
    case Nt.Test.eq{}: {==}
    case Nt.Test.lt{}: {==}
    case Nt.Test.is_ctor{}: {==}
    case Nt.Test.ctor{_}: {==}
    case Nt.Test.count{_, _}: {==}
    case Nt.Test.is_pair{}: {==}
    case Nt.Test.pair{_}: {==}
    case Nt.Test.live{}: {==}
    case Nt.Test.fun{}: {==}
    case Nt.Test.exp{}: {==}
    case Nt.Test.is_lab{}: {==}
    case Nt.Test.lab{_}: {==}
    case Nt.Test.same{}: {==}
    case Nt.Test.rfl{}: {==}
    case Nt.Test.nil{}: {==}
    case Nt.Test.con{}: {==}
    case Nt.Test.none{}: {==}
    case Nt.Test.small{}: {==}
    case Nt.Test.bits{}: {==}
    case Nt.Test.num{_}: {==}
    case Nt.Test.rel{_}: {==}
    case Nt.Test.ptr{}: {==}
    case Nt.Test.data{}: {==}
    case Nt.Test.fwd{}: {==}
    case Nt.Test.arr{}: {==}
    case Nt.Test.unique{}: {==}

def test.calc.ignore_y.ptr_t(o: Nt.Test, t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +y1: Nt.Wd, +y2: Nt.Wd,
  h: K.No(TestCodeUsesY(o))) ->
  {Nt.Test.calc(o, Nt.Wd.ptr{t, d, a, u}, y1) == Nt.Test.calc(o, Nt.Wd.ptr{t, d, a, u}, y2) : Maybe<&2, Bool>}:
  match o t h:
    case Nt.Test.eq{} _ hf: K.ft({Nt.Test.calc(Nt.Test.eq{}, Nt.Wd.ptr{t, d, a, u}, y1) == Nt.Test.calc(Nt.Test.eq{}, Nt.Wd.ptr{t, d, a, u}, y2) : Maybe<&2, Bool>}, hf)
    case Nt.Test.lt{} _ hf: K.ft({Nt.Test.calc(Nt.Test.lt{}, Nt.Wd.ptr{t, d, a, u}, y1) == Nt.Test.calc(Nt.Test.lt{}, Nt.Wd.ptr{t, d, a, u}, y2) : Maybe<&2, Bool>}, hf)
    case Nt.Test.same{} _ hf: K.ft({Nt.Test.calc(Nt.Test.same{}, Nt.Wd.ptr{t, d, a, u}, y1) == Nt.Test.calc(Nt.Test.same{}, Nt.Wd.ptr{t, d, a, u}, y2) : Maybe<&2, Bool>}, hf)
    case Nt.Test.bits{} _ hf: K.ft({Nt.Test.calc(Nt.Test.bits{}, Nt.Wd.ptr{t, d, a, u}, y1) == Nt.Test.calc(Nt.Test.bits{}, Nt.Wd.ptr{t, d, a, u}, y2) : Maybe<&2, Bool>}, hf)
    case Nt.Test.rel{Nt.Rel.eq{}} _ hf: K.ft({Nt.Test.calc(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Wd.ptr{t, d, a, u}, y1) == Nt.Test.calc(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Wd.ptr{t, d, a, u}, y2) : Maybe<&2, Bool>}, hf)
    case Nt.Test.rel{Nt.Rel.lt{}} _ hf: K.ft({Nt.Test.calc(Nt.Test.rel{Nt.Rel.lt{}}, Nt.Wd.ptr{t, d, a, u}, y1) == Nt.Test.calc(Nt.Test.rel{Nt.Rel.lt{}}, Nt.Wd.ptr{t, d, a, u}, y2) : Maybe<&2, Bool>}, hf)
    case Nt.Test.rel{Nt.Rel.bit{}} _ _: {==}
    case Nt.Test.is_ctor{} _ _: {==}
    case Nt.Test.ctor{_} _ _: {==}
    case Nt.Test.count{_, _} _ _: {==}
    case Nt.Test.exact{_, _} _ _: {==}
    case Nt.Test.is_pair{} Nt.Cell.pair{_} _: {==}
    case Nt.Test.is_pair{} Nt.Cell.ctor{_, _} _: {==}
    case Nt.Test.is_pair{} Nt.Cell.con{} _: {==}
    case Nt.Test.is_pair{} Nt.Cell.fun{} _: {==}
    case Nt.Test.is_pair{} Nt.Cell.exp{} _: {==}
    case Nt.Test.is_pair{} Nt.Cell.frame{} _: {==}
    case Nt.Test.pair{_} Nt.Cell.pair{_} _: {==}
    case Nt.Test.pair{_} Nt.Cell.ctor{_, _} _: {==}
    case Nt.Test.pair{_} Nt.Cell.con{} _: {==}
    case Nt.Test.pair{_} Nt.Cell.fun{} _: {==}
    case Nt.Test.pair{_} Nt.Cell.exp{} _: {==}
    case Nt.Test.pair{_} Nt.Cell.frame{} _: {==}
    case Nt.Test.live{} Nt.Cell.pair{_} _: {==}
    case Nt.Test.live{} Nt.Cell.ctor{_, _} _: {==}
    case Nt.Test.live{} Nt.Cell.con{} _: {==}
    case Nt.Test.live{} Nt.Cell.fun{} _: {==}
    case Nt.Test.live{} Nt.Cell.exp{} _: {==}
    case Nt.Test.live{} Nt.Cell.frame{} _: {==}
    case Nt.Test.fun{} Nt.Cell.fun{} _: {==}
    case Nt.Test.fun{} Nt.Cell.ctor{_, _} _: {==}
    case Nt.Test.fun{} Nt.Cell.pair{_} _: {==}
    case Nt.Test.fun{} Nt.Cell.con{} _: {==}
    case Nt.Test.fun{} Nt.Cell.exp{} _: {==}
    case Nt.Test.fun{} Nt.Cell.frame{} _: {==}
    case Nt.Test.exp{} Nt.Cell.exp{} _: {==}
    case Nt.Test.exp{} Nt.Cell.ctor{_, _} _: {==}
    case Nt.Test.exp{} Nt.Cell.pair{_} _: {==}
    case Nt.Test.exp{} Nt.Cell.con{} _: {==}
    case Nt.Test.exp{} Nt.Cell.fun{} _: {==}
    case Nt.Test.exp{} Nt.Cell.frame{} _: {==}
    case Nt.Test.is_lab{} _ _: {==}
    case Nt.Test.lab{_} _ _: {==}
    case Nt.Test.rfl{} _ _: {==}
    case Nt.Test.nil{} _ _: {==}
    case Nt.Test.con{} Nt.Cell.con{} _: {==}
    case Nt.Test.con{} Nt.Cell.ctor{_, _} _: {==}
    case Nt.Test.con{} Nt.Cell.pair{_} _: {==}
    case Nt.Test.con{} Nt.Cell.fun{} _: {==}
    case Nt.Test.con{} Nt.Cell.exp{} _: {==}
    case Nt.Test.con{} Nt.Cell.frame{} _: {==}
    case Nt.Test.none{} _ _: {==}
    case Nt.Test.small{} _ _: {==}
    case Nt.Test.num{_} _ _: {==}
    case Nt.Test.ptr{} _ _: {==}
    case Nt.Test.data{} _ _: {==}
    case Nt.Test.fwd{} _ _: {==}
    case Nt.Test.arr{} _ _: {==}
    case Nt.Test.unique{} _ _: {==}

def test.calc.ignore_y(+o: Nt.Test, x: Nt.Wd, +y1: Nt.Wd, +y2: Nt.Wd,
  h: K.No(TestCodeUsesY(o))) ->
  {Nt.Test.calc(o, x, y1) == Nt.Test.calc(o, x, y2) : Maybe<&2, Bool>}:
  match o h:
    case Nt.Test.eq{} hf: K.ft({Nt.Test.calc(Nt.Test.eq{}, x, y1) == Nt.Test.calc(Nt.Test.eq{}, x, y2) : Maybe<&2, Bool>}, hf)
    case Nt.Test.lt{} hf: K.ft({Nt.Test.calc(Nt.Test.lt{}, x, y1) == Nt.Test.calc(Nt.Test.lt{}, x, y2) : Maybe<&2, Bool>}, hf)
    case Nt.Test.same{} hf: K.ft({Nt.Test.calc(Nt.Test.same{}, x, y1) == Nt.Test.calc(Nt.Test.same{}, x, y2) : Maybe<&2, Bool>}, hf)
    case Nt.Test.bits{} hf: K.ft({Nt.Test.calc(Nt.Test.bits{}, x, y1) == Nt.Test.calc(Nt.Test.bits{}, x, y2) : Maybe<&2, Bool>}, hf)
    case Nt.Test.rel{Nt.Rel.eq{}} hf: K.ft({Nt.Test.calc(Nt.Test.rel{Nt.Rel.eq{}}, x, y1) == Nt.Test.calc(Nt.Test.rel{Nt.Rel.eq{}}, x, y2) : Maybe<&2, Bool>}, hf)
    case Nt.Test.rel{Nt.Rel.lt{}} hf: K.ft({Nt.Test.calc(Nt.Test.rel{Nt.Rel.lt{}}, x, y1) == Nt.Test.calc(Nt.Test.rel{Nt.Rel.lt{}}, x, y2) : Maybe<&2, Bool>}, hf)
    case Nt.Test.rel{Nt.Rel.bit{}} _: By.maybe(Nt.Number, Nt.Wd.number(x), mx => {Nt.Rel.maybe(Nt.Rel.bit{}, mx, Nt.Wd.number(y1)) == Nt.Rel.maybe(Nt.Rel.bit{}, mx, Nt.Wd.number(y2)) : Maybe<&2, Bool>}, {==}, _ => {==})
    case Nt.Test.is_ctor{} _: match x: case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Test.ctor{_} _: {==}
    case Nt.Test.count{_, _} _: match x: case Nt.Wd.odd{_}: {==} case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Test.exact{_, _} _: match x: case Nt.Wd.odd{_}: {==} case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Test.is_pair{} _: match x: case Nt.Wd.ptr{t, d, a, u}: test.calc.ignore_y.ptr_t(Nt.Test.is_pair{}, t, d, a, u, y1, y2, {==}) case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Test.pair{q} _: match x: case Nt.Wd.ptr{t, d, a, u}: test.calc.ignore_y.ptr_t(Nt.Test.pair{q}, t, d, a, u, y1, y2, {==}) case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Test.live{} _: match x: case Nt.Wd.ptr{t, d, a, u}: test.calc.ignore_y.ptr_t(Nt.Test.live{}, t, d, a, u, y1, y2, {==}) case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Test.fun{} _: match x: case Nt.Wd.ptr{t, d, a, u}: test.calc.ignore_y.ptr_t(Nt.Test.fun{}, t, d, a, u, y1, y2, {==}) case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Test.exp{} _: match x: case Nt.Wd.ptr{t, d, a, u}: test.calc.ignore_y.ptr_t(Nt.Test.exp{}, t, d, a, u, y1, y2, {==}) case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Test.is_lab{} _: match x: case Nt.Wd.lab{_}: {==} case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Test.lab{_} _: match x: case Nt.Wd.lab{_}: {==} case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Test.rfl{} _: match x: case Nt.Wd.rfl{}: {==} case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Test.nil{} _: match x: case Nt.Wd.nil{}: {==} case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Test.con{} _: match x: case Nt.Wd.ptr{t, d, a, u}: test.calc.ignore_y.ptr_t(Nt.Test.con{}, t, d, a, u, y1, y2, {==}) case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Test.none{} _: match x: case Nt.Wd.none{}: {==} case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Test.small{} _: match x: case Nt.Wd.nat{_}: {==} case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Test.num{_} _: {==}
    case Nt.Test.ptr{} _: match x: case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Test.data{} _: {==}
    case Nt.Test.fwd{} _: match x: case Nt.Wd.fwd{_}: {==} case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Test.arr{} _: match x: case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Test.unique{} _: {==}

def scrub.exp.place(e: Nt.Exp, +ok: Bool) -> {Cd.Exp.place(ScrubExp(e), ok) == Cd.Exp.place(e, ok) : Maybe<&2, Cd.Ref>}:
  match e:
    case Nt.Exp.loc{_}: {==}
    case Nt.Exp.imm{_}: {==}
    case Nt.Exp.reg{_}: {==}
    case Nt.Exp.load{x, +i}: {\{False: _ => {==}; \{True: \{Nt.Exp.loc: _ => {==}; \{Nt.Exp.imm: _ => {==}; \{Nt.Exp.reg: _ => {==}; \{Nt.Exp.load: _ => _ => {==}; \{Nt.Exp.field: _ => _ => _ => {==}; \{Nt.Exp.byte: _ => _ => {==}; \{Nt.Exp.op: _ => _ => _ => {==}; \{Nt.Exp.if: _ => _ => _ => _ => _ => {==}; \{}}}}}}}}}; \{}}} : @b2: Bool -> @x2: Nt.Exp -> {Cd.Load.ref(b2, ScrubExp(x2), i) == Cd.Load.ref(b2, x2, i) : Maybe<&2, Cd.Ref>}}(ok && Nat.is_lt(i, 1000n), x)
    case Nt.Exp.field{_, _, _}: {==}
    case Nt.Exp.byte{_, _}: {==}
    case Nt.Exp.op{_, _, _}: {==}
    case Nt.Exp.if{_, _, _, _, _}: {==}

def scrub.exp.ref(+e: Nt.Exp, +ok: Bool, +t: Nat) -> {Cd.Exp.ref(ScrubExp(e), ok, t) == Cd.Exp.ref(e, ok, t) : Cd.Ref}:
  %scrub.exp.place(e, ok) : {Maybe.default(&2, Cd.Ref, Cd.Exp.place(ScrubExp(e), ok), Cd.Ref.local{t}) == Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}) : Cd.Ref}
  {==}

def scrub.exp.next(+e: Nt.Exp, +ok: Bool, +t: Nat) -> {Cd.Exp.next(ScrubExp(e), ok, t) == Cd.Exp.next(e, ok, t) : Nat}:
  Equal.cong(Maybe<&2, Cd.Ref>, Nat, mp => Bool.pick(Nat, Maybe.is_some(&2, Cd.Ref, mp), t, 1n+t),
    Cd.Exp.place(ScrubExp(e), ok), Cd.Exp.place(e, ok), scrub.exp.place(e, ok))

def scrub.exp.ok2(+e: Nt.Exp, +ok: Bool, +t: Nat) -> {Cd.Exp.ok2(ScrubExp(e), ok, t) == Cd.Exp.ok2(e, ok, t) : Bool}:
  %scrub.exp.ref(e, ok, t) : {Cd.Ref.leaves(Cd.Exp.ref(ScrubExp(e), ok, t)) == Cd.Ref.leaves(_) : Bool}
  {==}

def scrub.unused.need(+use: Bool, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  fput: @+d: Nat -> @+t0: Nat -> @+r0: Cd.Out -> {Cd.Exp.put(ScrubExp(e), d, t0, r0) == Cd.Exp.put(e, d, t0, r0) : Cd.Out}) ->
  {Cd.Exp.need(ScrubUnused(use, e), ok, t, r) == Cd.Exp.need(e, ok, t, r) : Cd.Out}:
  match use e fput:
    case False{} Nt.Exp.imm{_} _: {==}
    case False{} Nt.Exp.loc{_} _: {==}
    case False{} Nt.Exp.reg{_} _: {==}
    case False{} Nt.Exp.load{+x, +i} fp:
      %Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(ScrubExp(e), ok), Cd.Exp.place(e, ok), scrub.exp.place(e, ok)) :
        {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), r, Cd.Exp.put(ScrubExp(e), t, t, r)) ==
         Te2.pick.put(e, ok, r, t) : Cd.Out}
      %Equal.sym(Cd.Out, Cd.Exp.put(ScrubExp(e), t, t, r), Cd.Exp.put(e, t, t, r), fp(t)(t)(r)) :
        {Bool.pick(Cd.Out, Te2.is_some.of2(e, ok), r, _) ==
         Te2.pick.put(e, ok, r, t) : Cd.Out}
      {==}
    case False{} Nt.Exp.field{+k, +x, +i} fp: fp(t)(t)(r)
    case False{} Nt.Exp.byte{+x, +y} fp: fp(t)(t)(r)
    case False{} Nt.Exp.op{+o, +x, +y} fp: fp(t)(t)(r)
    case False{} Nt.Exp.if{+o, +x, +y, +a, +b} fp: fp(t)(t)(r)
    case True{} +e0 fp:
      %Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(ScrubExp(e0), ok), Cd.Exp.place(e0, ok), scrub.exp.place(e0, ok)) :
        {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), r, Cd.Exp.put(ScrubExp(e0), t, t, r)) ==
         Te2.pick.put(e0, ok, r, t) : Cd.Out}
      %Equal.sym(Cd.Out, Cd.Exp.put(ScrubExp(e0), t, t, r), Cd.Exp.put(e0, t, t, r), fp(t)(t)(r)) :
        {Bool.pick(Cd.Out, Te2.is_some.of2(e0, ok), r, _) ==
         Te2.pick.put(e0, ok, r, t) : Cd.Out}
      {==}

def scrub.test.steps.eq(+use: Bool, +o: Nt.Test, +xr: Cd.Ref, +y: Nt.Exp, +ok: Bool, +u: Nat,
  eu: {TestCodeUsesY(o) == use : Bool}) ->
  {Cd.Test.steps(ScrubTest(o), xr, Cd.Exp.ref(ScrubUnused(use, y), ok, u)) == Cd.Test.steps(o, xr, Cd.Exp.ref(y, ok, u)) : List<&2, Cd.Step>}:
  -t2 = Cd.Test.steps(o, xr, Cd.Exp.ref(y, ok, u))
  +t1 = Cd.Exp.ref(ScrubUnused(use, y), ok, u)
  Equal.trans(List<&2, Cd.Step>,
    Cd.Test.steps(ScrubTest(o), xr, t1),
    Cd.Test.steps(o, xr, t1),
    t2,
    scrub.test.steps(o, xr, t1),
    {\{True: _ => (%scrub.exp.ref(y, ok, u) : {Cd.Test.steps(o, xr, Cd.Exp.ref(ScrubExp(y), ok, u)) == Cd.Test.steps(o, xr, _) : List<&2, Cd.Step>}; {==}); \{False: ef => test.steps.ignore_y(o, xr, Cd.Exp.ref(ScrubUnused(False{}, y), ok, u), Cd.Exp.ref(y, ok, u), ef); \{}}} : @use2: Bool -> @eu2: {TestCodeUsesY(o) == use2 : Bool} -> {Cd.Test.steps(o, xr, Cd.Exp.ref(ScrubUnused(use2, y), ok, u)) == t2 : List<&2, Cd.Step>}}(use, eu))

def scrub.exp.put(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out) ->
  {Cd.Exp.put(ScrubExp(e), d, t, r) == Cd.Exp.put(e, d, t, r) : Cd.Out}:
  match e:
    case Nt.Exp.loc{_}: {==}
    case Nt.Exp.imm{_}: {==}
    case Nt.Exp.reg{_}: {==}
    case Nt.Exp.load{+x, +i}:
      -t3 = Te.Give.move(e, t, d, r)
      -t2 = Cd.Exp.put(ScrubExp(x), t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r))
      -t1 = Bool.pick(Cd.Out, Te2.is_some.of3(e),
           t3,
           Bool.pick(Cd.Out, Te2.is_some.of4(x), Te.put.ref(x, t, i, d, r),
             Te.put.put(x, t, i, d, r)))
      %Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(Nt.Exp.load{ScrubExp(x), i}, True{}), Cd.Exp.place(e, True{}), scrub.exp.place(e, True{})) :
        {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _),
           Cd.Give(Ma.Op.move{}, Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}), Cd.Ref.any{}, d, r),
           Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(ScrubExp(x), False{})), Cd.Load.put(Cd.Exp.ref(ScrubExp(x), False{}, t), i, d, r),
             t2)) ==
         t1 : Cd.Out}
      %Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(ScrubExp(x), False{}), Cd.Exp.place(x, False{}), scrub.exp.place(x, False{})) :
        {Bool.pick(Cd.Out, Te2.is_some.of3(e),
           t3,
           Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), Cd.Load.put(Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}), i, d, r),
             t2)) ==
         t1 : Cd.Out}
      %Equal.sym(Cd.Out, t2, Te.put.put(x, t, i, d, r),
        scrub.exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r))) :
        {Bool.pick(Cd.Out, Te2.is_some.of3(e),
           t3,
           Bool.pick(Cd.Out, Te2.is_some.of4(x), Te.put.ref(x, t, i, d, r), _)) ==
         t1 : Cd.Out}
      {==}
    case Nt.Exp.field{+k, +x, +i}:
      +o = Te.put.of(k, i, x, t, d, r)
      %Equal.sym(Cd.Ref, Cd.Exp.ref(ScrubExp(x), False{}, t), Cd.Exp.ref(x, False{}, t), scrub.exp.ref(x, False{}, t)) :
        {Cd.Exp.need(ScrubExp(x), False{}, t, Cd.Field.put(Nt.Special.of(k), i, _, d, r)) == Cd.Exp.need(x, False{}, t, o) : Cd.Out}
      scrub.unused.need(True{}, x, False{}, t, o, d0 => t0 => r0 => scrub.exp.put(x, d0, t0, r0))
    case Nt.Exp.byte{+x, +y}:
      +t7 = Cd.Exp.ref(x, True{}, t)
      -t6 = Cd.Exp.ref(ScrubExp(x), True{}, t)
      -t5 = Cd.Exp.ok2(ScrubExp(x), True{}, t)
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +o = Cd.Give(Ma.Op.byte{}, t7, Cd.Exp.ref(y, ok, u), d, r)
      +p = Cd.Exp.need(y, ok, u, o)
      -t4 = Cd.Exp.need(x, True{}, t, p)
      %Equal.sym(Nat, Cd.Exp.next(ScrubExp(x), True{}, t), u, scrub.exp.next(x, True{}, t)) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(ScrubExp(y), t5, _,
           Cd.Give(Ma.Op.byte{}, t6, Cd.Exp.ref(ScrubExp(y), t5, _), d, r))) ==
         t4 : Cd.Out}
      %Equal.sym(Bool, t5, ok, scrub.exp.ok2(x, True{}, t)) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(ScrubExp(y), _, u,
           Cd.Give(Ma.Op.byte{}, t6, Cd.Exp.ref(ScrubExp(y), _, u), d, r))) ==
         t4 : Cd.Out}
      %Equal.sym(Cd.Ref, t6, t7, scrub.exp.ref(x, True{}, t)) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(ScrubExp(y), ok, u,
           Cd.Give(Ma.Op.byte{}, _, Cd.Exp.ref(ScrubExp(y), ok, u), d, r))) ==
         t4 : Cd.Out}
      %Equal.sym(Cd.Ref, Cd.Exp.ref(ScrubExp(y), ok, u), Cd.Exp.ref(y, ok, u), scrub.exp.ref(y, ok, u)) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(ScrubExp(y), ok, u,
           Cd.Give(Ma.Op.byte{}, t7, _, d, r))) ==
         t4 : Cd.Out}
      %Equal.sym(Cd.Out, Cd.Exp.need(ScrubExp(y), ok, u, o), p, scrub.unused.need(True{}, y, ok, u, o, d0 => t0 => r0 => scrub.exp.put(y, d0, t0, r0))) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, _) == t4 : Cd.Out}
      scrub.unused.need(True{}, x, True{}, t, p, d0 => t0 => r0 => scrub.exp.put(x, d0, t0, r0))
    case Nt.Exp.op{+o, +x, +y}:
      -t11 = Cd.Exp.ref(ScrubExp(x), True{}, t)
      -t10 = Cd.Exp.ok2(ScrubExp(x), True{}, t)
      +t9 = Cd.Exp.ref(x, True{}, t)
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +t12 = Te.calc.ref(o, x, t, y, ok, u)
      +q = Cd.Calc.put(t12, d, r)
      +p = Cd.Exp.need(y, ok, u, q)
      -t8 = Cd.Exp.need(x, True{}, t, p)
      +sy = ScrubUnused(OpCodeUsesY(o), y)
      %Equal.sym(Nat, Cd.Exp.next(ScrubExp(x), True{}, t), u, scrub.exp.next(x, True{}, t)) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(sy, t10, _,
           Cd.Calc.put(Cd.Op.calc(o, t11, Cd.Exp.ref(sy, t10, _)), d, r))) ==
         t8 : Cd.Out}
      %Equal.sym(Bool, t10, ok, scrub.exp.ok2(x, True{}, t)) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(sy, _, u,
           Cd.Calc.put(Cd.Op.calc(o, t11, Cd.Exp.ref(sy, _, u)), d, r))) ==
         t8 : Cd.Out}
      %Equal.sym(Cd.Ref, t11, t9, scrub.exp.ref(x, True{}, t)) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(sy, ok, u,
           Cd.Calc.put(Cd.Op.calc(o, _, Cd.Exp.ref(sy, ok, u)), d, r))) ==
         t8 : Cd.Out}
      %Equal.sym(Cd.Calc, Te.calc.ref(o, x, t, sy, ok, u), t12,
        {\{True: _ => Equal.cong(Cd.Ref, Cd.Calc, rf => Cd.Op.calc(o, t9, rf), Cd.Exp.ref(ScrubExp(y), ok, u), Cd.Exp.ref(y, ok, u), scrub.exp.ref(y, ok, u)); \{False: ef => op.calc.ignore_y(o, t9, Cd.Exp.ref(ScrubUnused(False{}, y), ok, u), Cd.Exp.ref(y, ok, u), ef); \{}}} : @use2: Bool -> @eu2: {OpCodeUsesY(o) == use2 : Bool} -> {Cd.Op.calc(o, t9, Cd.Exp.ref(ScrubUnused(use2, y), ok, u)) == t12 : Cd.Calc}}(OpCodeUsesY(o), {==})) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(sy, ok, u, Cd.Calc.put(_, d, r))) == t8 : Cd.Out}
      %Equal.sym(Cd.Out, Cd.Exp.need(sy, ok, u, q), p, scrub.unused.need(OpCodeUsesY(o), y, ok, u, q, d0 => t0 => r0 => scrub.exp.put(y, d0, t0, r0))) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, _) == t8 : Cd.Out}
      scrub.unused.need(True{}, x, True{}, t, p, d0 => t0 => r0 => scrub.exp.put(x, d0, t0, r0))
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      +t20 = Cd.Exp.ref(x, True{}, t)
      -t19 = Cd.Exp.ref(ScrubExp(x), True{}, t)
      -t18 = Cd.Exp.ok2(ScrubExp(x), True{}, t)
      +t17 = Cd.Out.count(r)
      -t16 = Cd.Exp.put(ScrubExp(b), d, t, r)
      -t13 = Cd.Exp.put(ScrubExp(a), d, t, Cd.Go(t17, t16))
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +m0 = Cd.Exp.put(b, d, t, r)
      +h0 = Cd.Exp.put(a, d, t, Cd.Go(t17, m0))
      +q = Te2.put.steps(o, x, t, y, ok, u, h0, m0)
      +p = Cd.Exp.need(y, ok, u, q)
      -t14 = Cd.Exp.need(x, True{}, t, p)
      +sy = TestCodeUsesY.of2(o, y)
      -t15 = Cd.Test.steps(ScrubTest(o), t20, Cd.Exp.ref(sy, ok, u))
      %Equal.sym(Nat, Cd.Exp.next(ScrubExp(x), True{}, t), u, scrub.exp.next(x, True{}, t)) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(sy, t18, _,
           Cd.Steps.put(Cd.Test.steps(ScrubTest(o), t19, Cd.Exp.ref(sy, t18, _)),
             Cd.Out.count(t13),
             Cd.Out.count(t16),
             t13))) ==
         t14 : Cd.Out}
      %Equal.sym(Bool, t18, ok, scrub.exp.ok2(x, True{}, t)) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(sy, _, u,
           Cd.Steps.put(Cd.Test.steps(ScrubTest(o), t19, Cd.Exp.ref(sy, _, u)),
             Cd.Out.count(t13),
             Cd.Out.count(t16),
             t13))) ==
         t14 : Cd.Out}
      %Equal.sym(Cd.Ref, t19, t20, scrub.exp.ref(x, True{}, t)) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(sy, ok, u,
           Cd.Steps.put(Cd.Test.steps(ScrubTest(o), _, Cd.Exp.ref(sy, ok, u)),
             Cd.Out.count(t13),
             Cd.Out.count(t16),
             t13))) ==
         t14 : Cd.Out}
      %Equal.sym(Cd.Out, t16, m0, scrub.exp.put(b, d, t, r)) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(sy, ok, u,
           Cd.Steps.put(t15,
             Cd.Out.count(Cd.Exp.put(ScrubExp(a), d, t, Cd.Go(t17, _))),
             Cd.Out.count(_),
             Cd.Exp.put(ScrubExp(a), d, t, Cd.Go(t17, _))))) ==
         t14 : Cd.Out}
      %Equal.sym(Cd.Out, Cd.Exp.put(ScrubExp(a), d, t, Cd.Go(t17, m0)), h0, scrub.exp.put(a, d, t, Cd.Go(t17, m0))) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(sy, ok, u,
           Cd.Steps.put(t15,
             Cd.Out.count(_), Cd.Out.count(m0), _))) ==
         t14 : Cd.Out}
      %Equal.sym(List<&2, Cd.Step>, t15,
        Te2.steps.ref(o, x, t, y, ok, u),
        scrub.test.steps.eq(TestCodeUsesY(o), o, t20, y, ok, u, {==})) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(sy, ok, u, Cd.Steps.put(_, Cd.Out.count(h0), Cd.Out.count(m0), h0))) ==
         t14 : Cd.Out}
      %Equal.sym(Cd.Out, Cd.Exp.need(sy, ok, u, q), p, scrub.unused.need(TestCodeUsesY(o), y, ok, u, q, d0 => t0 => r0 => scrub.exp.put(y, d0, t0, r0))) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, _) == t14 : Cd.Out}
      scrub.unused.need(True{}, x, True{}, t, p, d0 => t0 => r0 => scrub.exp.put(x, d0, t0, r0))

def scrub.exp.need(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out) ->
  {Cd.Exp.need(ScrubExp(e), ok, t, r) == Cd.Exp.need(e, ok, t, r) : Cd.Out}:
  scrub.unused.need(True{}, e, ok, t, r, d0 => t0 => r0 => scrub.exp.put(e, d0, t0, r0))

def scrub.unused.budget(use: Bool, e: Nt.Exp, f: {Ex.Exp.budget(ScrubExp(e)) == Ex.Exp.budget(e) : Nat}) ->
  {Ex.Exp.budget(ScrubUnused(use, e)) == Ex.Exp.budget(e) : Nat}:
  match use e f:
    case False{} Nt.Exp.imm{_} _: {==}
    case False{} Nt.Exp.loc{_} f0: f0
    case False{} Nt.Exp.reg{_} f0: f0
    case False{} Nt.Exp.load{_, _} f0: f0
    case False{} Nt.Exp.field{_, _, _} f0: f0
    case False{} Nt.Exp.byte{_, _} f0: f0
    case False{} Nt.Exp.op{_, _, _} f0: f0
    case False{} Nt.Exp.if{_, _, _, _, _} f0: f0
    case True{} _ f0: f0

def scrub.exp.budget(e: Nt.Exp) -> {Ex.Exp.budget(ScrubExp(e)) == Ex.Exp.budget(e) : Nat}:
  match e:
    case Nt.Exp.loc{_}: {==}
    case Nt.Exp.imm{_}: {==}
    case Nt.Exp.reg{_}: {==}
    case Nt.Exp.load{+x, _}:
      %scrub.exp.budget(x) : {Nat.add(Ex.Exp.budget(ScrubExp(x)), 2n) == Nat.add(_, 2n) : Nat}
      {==}
    case Nt.Exp.field{_, +x, _}:
      %scrub.exp.budget(x) : {Nat.add(Ex.Exp.budget(ScrubExp(x)), 6n) == Nat.add(_, 6n) : Nat}
      {==}
    case Nt.Exp.byte{+x, +y}:
      %Equal.sym(Nat, Ex.Exp.budget(ScrubExp(x)), Ex.Exp.budget(x), scrub.exp.budget(x)) :
        {Nat.add(_, Nat.add(Ex.Exp.budget(ScrubExp(y)), 2n)) == Ex.add.budget2(x, y) : Nat}
      %Equal.sym(Nat, Ex.Exp.budget(ScrubExp(y)), Ex.Exp.budget(y), scrub.exp.budget(y)) :
        {Nat.add(Ex.Exp.budget(x), Nat.add(_, 2n)) == Ex.add.budget2(x, y) : Nat}
      {==}
    case Nt.Exp.op{+o, +x, +y}:
      %Equal.sym(Nat, Ex.Exp.budget(ScrubExp(x)), Ex.Exp.budget(x), scrub.exp.budget(x)) :
        {Nat.add(_, Nat.add(Ex.Exp.budget(ScrubUnused(OpCodeUsesY(o), y)), 4n)) == Ex.add.budget(x, y) : Nat}
      %Equal.sym(Nat, Ex.Exp.budget(ScrubUnused(OpCodeUsesY(o), y)), Ex.Exp.budget(y), scrub.unused.budget(OpCodeUsesY(o), y, scrub.exp.budget(y))) :
        {Nat.add(Ex.Exp.budget(x), Nat.add(_, 4n)) == Ex.add.budget(x, y) : Nat}
      {==}
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      -t1 = Nat.add(6n, Nat.max(Ex.Exp.budget(ScrubExp(a)), Ex.Exp.budget(ScrubExp(b))))
      %Equal.sym(Nat, Ex.Exp.budget(ScrubExp(x)), Ex.Exp.budget(x), scrub.exp.budget(x)) :
        {Nat.add(_, Nat.add(Ex.Exp.budget(TestCodeUsesY.of2(o, y)), t1)) ==
         Ex.add.budget3(x, y, a, b) : Nat}
      %Equal.sym(Nat, Ex.Exp.budget(TestCodeUsesY.of2(o, y)), Ex.Exp.budget(y), scrub.unused.budget(TestCodeUsesY(o), y, scrub.exp.budget(y))) :
        {Nat.add(Ex.Exp.budget(x), Nat.add(_, t1)) ==
         Ex.add.budget3(x, y, a, b) : Nat}
      %Equal.sym(Nat, Ex.Exp.budget(ScrubExp(a)), Ex.Exp.budget(a), scrub.exp.budget(a)) :
        {Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), Nat.add(6n, Nat.max(_, Ex.Exp.budget(ScrubExp(b)))))) ==
         Ex.add.budget3(x, y, a, b) : Nat}
      %Equal.sym(Nat, Ex.Exp.budget(ScrubExp(b)), Ex.Exp.budget(b), scrub.exp.budget(b)) :
        {Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), Nat.add(6n, Nat.max(Ex.Exp.budget(a), _)))) ==
         Ex.add.budget3(x, y, a, b) : Nat}
      {==}

def scrub.unused.valid(use: Bool, e: Nt.Exp, +nv: Nat,
  h: K.Yes(Nt.Exp.is_valid(ScrubExp(e), nv))) ->
  K.Yes(Nt.Exp.is_valid(ScrubUnused(use, e), nv)):
  match use e h:
    case False{} Nt.Exp.imm{_} _: {==}
    case False{} Nt.Exp.loc{_} h0: h0
    case False{} Nt.Exp.reg{_} h0: h0
    case False{} Nt.Exp.load{_, _} h0: h0
    case False{} Nt.Exp.field{_, _, _} h0: h0
    case False{} Nt.Exp.byte{_, _} h0: h0
    case False{} Nt.Exp.op{_, _, _} h0: h0
    case False{} Nt.Exp.if{_, _, _, _, _} h0: h0
    case True{} _ h0: h0

def scrub.exp.valid(e: Nt.Exp, +nv: Nat, h: K.Yes(Nt.Exp.is_valid(e, nv))) ->
  K.Yes(Nt.Exp.is_valid(ScrubExp(e), nv)):
  match e h:
    case Nt.Exp.loc{_} h0: h0
    case Nt.Exp.imm{_} h0: h0
    case Nt.Exp.reg{_} h0: h0
    case Nt.Exp.load{+x, _} h0: scrub.exp.valid(x, nv, h0)
    case Nt.Exp.field{_, +x, _} h0: scrub.exp.valid(x, nv, h0)
    case Nt.Exp.byte{+x, +y} +h0:
      K.and.i(Nt.Exp.is_valid(ScrubExp(x), nv), Nt.Exp.is_valid(ScrubExp(y), nv),
        scrub.exp.valid(x, nv, K.and.l(Nt.Exp.is_valid(x, nv), Nt.Exp.is_valid(y, nv), h0)),
        scrub.exp.valid(y, nv, K.and.r(Nt.Exp.is_valid(x, nv), Nt.Exp.is_valid(y, nv), h0)))
    case Nt.Exp.op{+o, +x, +y} +h0:
      +t2 = Nt.Exp.is_valid(x, nv)
      +t1 = Nt.Op.is_valid(o)
      +h1 = K.and.l(t1 && t2, Nt.Exp.is_valid(y, nv), h0)
      +hvy = K.and.r(t1 && t2, Nt.Exp.is_valid(y, nv), h0)
      +hvo = K.and.l(t1, t2, h1)
      +hvx = K.and.r(t1, t2, h1)
      K.and.i(t1 && Nt.Exp.is_valid(ScrubExp(x), nv), Nt.Exp.is_valid(ScrubUnused(OpCodeUsesY(o), y), nv),
        K.and.i(t1, Nt.Exp.is_valid(ScrubExp(x), nv), hvo, scrub.exp.valid(x, nv, hvx)),
        scrub.unused.valid(OpCodeUsesY(o), y, nv, scrub.exp.valid(y, nv, hvy)))
    case Nt.Exp.if{+o, +x, +y, +a, +b} +h0:
      +t9 = Nt.Exp.is_valid(a, nv)
      -t8 = Nt.Exp.is_valid(TestCodeUsesY.of2(o, y), nv)
      -t7 = Nt.Exp.is_valid(ScrubExp(x), nv)
      +t6 = Nt.Exp.is_valid(y, nv)
      +t5 = Nt.Test.is_valid(o)
      -t4 = Nt.Test.is_valid(ScrubTest(o))
      +t3 = Nt.Exp.is_valid(x, nv)
      +h1 = K.and.l(((t5 && t3) && t6) && t9, Nt.Exp.is_valid(b, nv), h0)
      +hvb = K.and.r(((t5 && t3) && t6) && t9, Nt.Exp.is_valid(b, nv), h0)
      +h2 = K.and.l((t5 && t3) && t6, t9, h1)
      +hva = K.and.r((t5 && t3) && t6, t9, h1)
      +h3 = K.and.l(t5 && t3, t6, h2)
      +hvy = K.and.r(t5 && t3, t6, h2)
      +hvo = K.and.l(t5, t3, h3)
      +hvx = K.and.r(t5, t3, h3)
      +hvo_s : K.Yes(t4) = (%Equal.sym(Bool, t4, t5, scrub.test.valid(o)) : K.Yes(_); hvo)
      K.and.i(((t4 && t7) && t8) && Nt.Exp.is_valid(ScrubExp(a), nv), Nt.Exp.is_valid(ScrubExp(b), nv),
        K.and.i((t4 && t7) && t8, Nt.Exp.is_valid(ScrubExp(a), nv),
          K.and.i(t4 && t7, t8,
            K.and.i(t4, t7, hvo_s, scrub.exp.valid(x, nv, hvx)),
            scrub.unused.valid(TestCodeUsesY(o), y, nv, scrub.exp.valid(y, nv, hvy))),
          scrub.exp.valid(a, nv, hva)),
        scrub.exp.valid(b, nv, hvb))

# Semantic preservation of ScrubExp + Cn.Few preservation
def scrub.unused.run(use: Bool, e: Nt.Exp, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +yw: Nt.Wd,
  h: {run.ScrubExp(e, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}) ->
  Sigma<&2, &2, Nt.Wd, yw2 =>
    K.P2({Nt.Exp.run(ScrubUnused(use, e), vs, ws, gs, pg) == Some{yw2} : Maybe<&2, Nt.Wd>},
      Bool.pick(Data, use, {yw2 == yw : Nt.Wd}, Unit))>:
  match use e h:
    case False{} Nt.Exp.imm{_} _: (Nt.Wd.nil{}, ({==}, Unit{}))
    case False{} Nt.Exp.loc{_} h0: (yw, (h0, Unit{}))
    case False{} Nt.Exp.reg{_} h0: (yw, (h0, Unit{}))
    case False{} Nt.Exp.load{_, _} h0: (yw, (h0, Unit{}))
    case False{} Nt.Exp.field{_, _, _} h0: (yw, (h0, Unit{}))
    case False{} Nt.Exp.byte{_, _} h0: (yw, (h0, Unit{}))
    case False{} Nt.Exp.op{_, _, _} h0: (yw, (h0, Unit{}))
    case False{} Nt.Exp.if{_, _, _, _, _} h0: (yw, (h0, Unit{}))
    case True{} _ h0: (yw, (h0, {==}))

def scrub.test.run.eq(use: Bool, +o: Nt.Test, +xw: Nt.Wd, +yw: Nt.Wd, +yw2: Nt.Wd,
  +hx: K.Yes(Cn.Few(xw)),
  eu: {TestCodeUsesY(o) == use : Bool},
  hu: Bool.pick(Data, use, {yw2 == yw : Nt.Wd}, Unit)) ->
  {Nt.Test.run(ScrubTest(o), xw, yw2) == Nt.Test.run(o, xw, yw) : Maybe<&2, Bool>}:
  -t1 = Nt.Test.run(o, xw, yw)
  Equal.trans(Maybe<&2, Bool>, Nt.Test.run(ScrubTest(o), xw, yw2), Nt.Test.run(o, xw, yw2), t1,
    scrub.test.run(o, xw, yw2, hx),
    {\{True: _ => ey => (%Equal.sym(Nt.Wd, yw2, yw, ey) : {Nt.Test.run(o, xw, _) == t1 : Maybe<&2, Bool>}; {==}); \{False: ef => _ => Equal.cong(Maybe<&2, Bool>, Maybe<&2, Bool>, r => Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Wd.sort(xw)), r), Nt.Test.calc(o, xw, yw2), Nt.Test.calc(o, xw, yw), test.calc.ignore_y(o, xw, yw2, yw, ef)); \{}}} : @use2: Bool -> @eu2: {TestCodeUsesY(o) == use2 : Bool} -> @hu2: Bool.pick(Data, use2, {yw2 == yw : Nt.Wd}, Unit) -> {Nt.Test.run(o, xw, yw2) == t1 : Maybe<&2, Bool>}}(use, eu, hu))

def scrub.exp.run.if.branch(res: Bool, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +b: Nt.Exp,
  +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  +et: {Nt.Exp.test.run(ScrubTest(o), Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Nt.Exp.run(ScrubUnused(TestCodeUsesY(o), y), vs, ws, gs, pg)) == Some{res} : Maybe<&2, Bool>},
  hb: {Bool.pick(Maybe<&2, Nt.Wd>, res, Nt.Exp.run(a, vs, ws, gs, pg), Nt.Exp.run(b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>},
  fa: {Nt.Exp.run(a, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} -> K.P2({Nt.Exp.run(ScrubExp(a), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {Cn.Few(w) == True{} : Bool}),
  fb: {Nt.Exp.run(b, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} -> K.P2({Nt.Exp.run(ScrubExp(b), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {Cn.Few(w) == True{} : Bool})) ->
  K.P2({Nt.Exp.if.run(Nt.Exp.test.run(ScrubTest(o), Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Nt.Exp.run(ScrubUnused(TestCodeUsesY(o), y), vs, ws, gs, pg)),
    Nt.Exp.run(ScrubExp(a), vs, ws, gs, pg), Nt.Exp.run(ScrubExp(b), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}, {Cn.Few(w) == True{} : Bool}):
  match res et hb:
    case True{} et0 hb0:
      +ra = fa(hb0)
      +eva_s = K.p2.fst({Nt.Exp.run(ScrubExp(a), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {Cn.Few(w) == res : Bool}, ra)
      +hw = K.p2.snd({Nt.Exp.run(ScrubExp(a), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {Cn.Few(w) == res : Bool}, ra)
      ((%Equal.sym(Maybe<&2, Bool>, Nt.Exp.test.run(ScrubTest(o), Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Nt.Exp.run(ScrubUnused(TestCodeUsesY(o), y), vs, ws, gs, pg)), Some{res}, et0) :
        {Nt.Exp.if.run(_, Nt.Exp.run(ScrubExp(a), vs, ws, gs, pg), Nt.Exp.run(ScrubExp(b), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}; eva_s), hw)
    case False{} et0 hb0:
      +rb = fb(hb0)
      +evb_s = K.p2.fst({Nt.Exp.run(ScrubExp(b), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {Cn.Few(w) == True{} : Bool}, rb)
      +hw = K.p2.snd({Nt.Exp.run(ScrubExp(b), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {Cn.Few(w) == True{} : Bool}, rb)
      ((%Equal.sym(Maybe<&2, Bool>, Nt.Exp.test.run(ScrubTest(o), Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Nt.Exp.run(ScrubUnused(TestCodeUsesY(o), y), vs, ws, gs, pg)), Some{res}, et0) :
        {Nt.Exp.if.run(_, Nt.Exp.run(ScrubExp(a), vs, ws, gs, pg), Nt.Exp.run(ScrubExp(b), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}; evb_s), hw)

def scrub.exp.run.if.of(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +b: Nt.Exp,
  +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  +xw: Nt.Wd, +yw: Nt.Wd, +res: Bool, +hx: {Cn.Few(xw) == True{} : Bool},
  +evx_s: {Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
  +ht: {Nt.Test.run(o, xw, yw) == Some{res} : Maybe<&2, Bool>},
  +hbr: {Bool.pick(Maybe<&2, Nt.Wd>, res, Nt.Exp.run(a, vs, ws, gs, pg), Nt.Exp.run(b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>},
  fa: {Nt.Exp.run(a, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} -> K.P2({Nt.Exp.run(ScrubExp(a), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {Cn.Few(w) == True{} : Bool}),
  fb: {Nt.Exp.run(b, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} -> K.P2({Nt.Exp.run(ScrubExp(b), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {Cn.Few(w) == True{} : Bool}),
  sy: Sigma<&2, &2, Nt.Wd, yw2 =>
    K.P2({Nt.Exp.run(ScrubUnused(TestCodeUsesY(o), y), vs, ws, gs, pg) == Some{yw2} : Maybe<&2, Nt.Wd>},
      Bool.pick(Data, TestCodeUsesY(o), {yw2 == yw : Nt.Wd}, Unit))>) ->
  K.P2({Nt.Exp.if.run(Nt.Exp.test.run(ScrubTest(o), Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Nt.Exp.run(ScrubUnused(TestCodeUsesY(o), y), vs, ws, gs, pg)),
    Nt.Exp.run(ScrubExp(a), vs, ws, gs, pg), Nt.Exp.run(ScrubExp(b), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}, {Cn.Few(w) == True{} : Bool}):
  (+yw2, (evy2, hy2)) = sy
  +et_run : {Nt.Test.run(ScrubTest(o), xw, yw2) == Some{res} : Maybe<&2, Bool>} =
    Equal.trans(Maybe<&2, Bool>, Nt.Test.run(ScrubTest(o), xw, yw2), Nt.Test.run(o, xw, yw), Some{res},
      scrub.test.run.eq(TestCodeUsesY(o), o, xw, yw, yw2, hx, {==}, hy2), ht)
  +et : {Nt.Exp.test.run(ScrubTest(o), Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Nt.Exp.run(ScrubUnused(TestCodeUsesY(o), y), vs, ws, gs, pg)) == Some{res} : Maybe<&2, Bool>} =
    (%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Some{xw}, evx_s) : {Nt.Exp.test.run(ScrubTest(o), _, Nt.Exp.run(ScrubUnused(TestCodeUsesY(o), y), vs, ws, gs, pg)) == Some{res} : Maybe<&2, Bool>};
     %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(ScrubUnused(TestCodeUsesY(o), y), vs, ws, gs, pg), Some{yw2}, evy2) : {Nt.Exp.test.run(ScrubTest(o), Some{xw}, _) == Some{res} : Maybe<&2, Bool>}; et_run)
  scrub.exp.run.if.branch(res, o, x, y, a, b, vs, ws, gs, pg, w, et, hbr, fa, fb)

def scrub.exp.run.if(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +b: Nt.Exp,
  +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  fx: @+xw: Nt.Wd -> {Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    K.P2({Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Cn.Few(xw) == True{} : Bool}),
  fy: @+yw: Nt.Wd -> {Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>} ->
    K.P2({Nt.Exp.run(ScrubExp(y), vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Cn.Few(yw) == True{} : Bool}),
  fa: {Nt.Exp.run(a, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} -> K.P2({Nt.Exp.run(ScrubExp(a), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {Cn.Few(w) == True{} : Bool}),
  fb: {Nt.Exp.run(b, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} -> K.P2({Nt.Exp.run(ScrubExp(b), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {Cn.Few(w) == True{} : Bool}),
  sif: Sigma<&2, &2, Nt.Wd, xw => Sigma<&2, &2, Nt.Wd, yw => Sigma<&2, &2, Bool, res =>
    K.P2({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
      K.P2({Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>},
        K.P2({Nt.Test.run(o, xw, yw) == Some{res} : Maybe<&2, Bool>},
          {Bool.pick(Maybe<&2, Nt.Wd>, res, Nt.Exp.run(a, vs, ws, gs, pg), Nt.Exp.run(b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>})))>>>) ->
  K.P2({Nt.Exp.if.run(Nt.Exp.test.run(ScrubTest(o), Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Nt.Exp.run(ScrubUnused(TestCodeUsesY(o), y), vs, ws, gs, pg)),
    Nt.Exp.run(ScrubExp(a), vs, ws, gs, pg), Nt.Exp.run(ScrubExp(b), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}, {Cn.Few(w) == True{} : Bool}):
  (+xw, (+yw, (+res, (evx, (evy, (ht, hbr)))))) = sif
  +rx = fx(xw)(evx)
  +evx_s = K.p2.fst({Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Cn.Few(xw) == True{} : Bool}, rx)
  +hx = K.p2.snd({Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Cn.Few(xw) == True{} : Bool}, rx)
  +evy_s = K.p2.fst({Nt.Exp.run(ScrubExp(y), vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Cn.Few(yw) == True{} : Bool}, fy(yw)(evy))
  scrub.exp.run.if.of(o, x, y, a, b, vs, ws, gs, pg, w, xw, yw, res, hx, evx_s, ht, hbr, fa, fb,
    scrub.unused.run(TestCodeUsesY(o), y, vs, ws, gs, pg, yw, evy_s))

def op.fit.out(ok: Bool, +w: Nt.Wd, +r: Nt.Wd, h: {Nt.Op.fit(ok, w) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  K.P2({ok == True{} : Bool}, {w == r : Nt.Wd}):
  match ok h:
    case True{} h0: ({==}, K.some.inj(Nt.Wd, w, r, h0))
    case False{} h0: K.none.some(Nt.Wd, K.P2({False{} == True{} : Bool}, {w == r : Nt.Wd}), r, h0)

def wd.fit.eq(w: Nt.Wd, +r: Nt.Wd, h: {Nt.Wd.fit(w) == Some{r} : Maybe<&2, Nt.Wd>}) -> {w == r : Nt.Wd}:
  match w h:
    case Nt.Wd.ptr{t, d, +a, u} h0: K.p2.snd({Nt.Nat.fits8(a) == True{} : Bool}, {Nt.Wd.ptr{t, d, a, u} == r : Nt.Wd}, op.fit.out(Nt.Nat.fits8(a), Nt.Wd.ptr{t, d, a, u}, r, h0))
    case Nt.Wd.nat{+m} h0: K.p2.snd({Nt.Nat.fits(m) == True{} : Bool}, {Nt.Wd.nat{m} == r : Nt.Wd}, op.fit.out(Nt.Nat.fits(m), Nt.Wd.nat{m}, r, h0))
    case Nt.Wd.word{+m, w0} h0: K.p2.snd({Nat.is_le(m, 32n) == True{} : Bool}, {Nt.Wd.word{m, w0} == r : Nt.Wd}, op.fit.out(Nat.is_le(m, 32n), Nt.Wd.word{m, w0}, r, h0))
    case Nt.Wd.num{+m} h0: K.p2.snd({Nt.Nat.fits(m) == True{} : Bool}, {Nt.Wd.num{m} == r : Nt.Wd}, op.fit.out(Nt.Nat.fits(m), Nt.Wd.num{m}, r, h0))
    case Nt.Wd.adr{+a} h0: K.p2.snd({Nt.Nat.fits(a) == True{} : Bool}, {Nt.Wd.adr{a} == r : Nt.Wd}, op.fit.out(Nt.Nat.fits(a), Nt.Wd.adr{a}, r, h0))
    case Nt.Wd.slot{+a, +m} h0: K.p2.snd({(Nt.Nat.fits8(a) && Nt.Nat.fits(m)) == True{} : Bool}, {Nt.Wd.slot{a, m} == r : Nt.Wd}, op.fit.out(Nt.Nat.fits8(a) && Nt.Nat.fits(m), Nt.Wd.slot{a, m}, r, h0))
    case Nt.Wd.fwd{+a} h0: K.p2.snd({Nt.Nat.fits8(a) == True{} : Bool}, {Nt.Wd.fwd{a} == r : Nt.Wd}, op.fit.out(Nt.Nat.fits8(a), Nt.Wd.fwd{a}, r, h0))
    case Nt.Wd.arr{+a, +s, +k, u} h0: K.p2.snd({(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k)) == True{} : Bool}, {Nt.Wd.arr{a, s, k, u} == r : Nt.Wd}, op.fit.out(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k), Nt.Wd.arr{a, s, k, u}, r, h0))
    case Nt.Wd.ctor{+k} h0: K.some.inj(Nt.Wd, Nt.Wd.ctor{k}, r, h0)
    case Nt.Wd.odd{+k} h0: K.some.inj(Nt.Wd, Nt.Wd.odd{k}, r, h0)
    case Nt.Wd.lab{+k} h0: K.some.inj(Nt.Wd, Nt.Wd.lab{k}, r, h0)
    case Nt.Wd.rfl{} h0: K.some.inj(Nt.Wd, Nt.Wd.rfl{}, r, h0)
    case Nt.Wd.opq{} h0: K.some.inj(Nt.Wd, Nt.Wd.opq{}, r, h0)
    case Nt.Wd.nil{} h0: K.some.inj(Nt.Wd, Nt.Wd.nil{}, r, h0)
    case Nt.Wd.u32{+w0} h0: K.some.inj(Nt.Wd, Nt.Wd.u32{w0}, r, h0)
    case Nt.Wd.fun{+f} h0: K.some.inj(Nt.Wd, Nt.Wd.fun{f}, r, h0)
    case Nt.Wd.exp{+f} h0: K.some.inj(Nt.Wd, Nt.Wd.exp{f}, r, h0)
    case Nt.Wd.none{} h0: K.some.inj(Nt.Wd, Nt.Wd.none{}, r, h0)
    case Nt.Wd.hdr{+m, +f} h0: K.some.inj(Nt.Wd, Nt.Wd.hdr{m, f}, r, h0)
    case Nt.Wd.flat{+fws, +fpg} h0: K.some.inj(Nt.Wd, Nt.Wd.flat{fws, fpg}, r, h0)
    case Nt.Wd.raw{+bs} h0: K.some.inj(Nt.Wd, Nt.Wd.raw{bs}, r, h0)

def op.run.count_ok.of(+o: Nt.Op, +x: Nt.Wd, +y: Nt.Wd, mc: Maybe<&2, Nt.Wd>, +w: Nt.Wd,
  +hx: {Cn.Few(x) == True{} : Bool},
  ec: {Nt.Op.calc(o, x, y) == mc : Maybe<&2, Nt.Wd>},
  h: {Maybe.bind(&2, Nt.Wd, Nt.Wd, mc, w0 => Nt.Wd.fit(w0)) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Cn.Few(w) == True{} : Bool}:
  match mc ec h:
    case Some{+w0} ec0 h0:
      %wd.fit.eq(w0, w, h0) : {Cn.Few(_) == True{} : Bool}
      Cn.calc(o, x, y, w0, hx, ec0)
    case None{} _ h0: K.none.some(Nt.Wd, {Cn.Few(w) == True{} : Bool}, w, h0)

def op.run.count_ok(+o: Nt.Op, +x: Nt.Wd, +y: Nt.Wd, +w: Nt.Wd,
  +hx: {Cn.Few(x) == True{} : Bool},
  h: {Nt.Op.run(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Cn.Few(w) == True{} : Bool}:
  op.run.count_ok.of(o, x, y, Nt.Op.calc(o, x, y), w, hx, {==}, h)

def prim.alone(p: Nt.Prim, h: {PrimCodeUsesY(p) == False{} : Bool}) -> {Nt.Prim.is_two(p) == False{} : Bool}:
  match p h:
    case Nt.Prim.nat_add{} h0: h0
    case Nt.Prim.nat_sub{} h0: h0
    case Nt.Prim.nat_mul{} h0: h0
    case Nt.Prim.nat_double{} h0: h0
    case Nt.Prim.nat_pred{} h0: h0
    case Nt.Prim.nat_div{} h0: h0
    case Nt.Prim.nat_mod{} h0: h0
    case Nt.Prim.u32_add{} h0: h0
    case Nt.Prim.u32_sub{} h0: h0
    case Nt.Prim.u32_mul{} h0: h0
    case Nt.Prim.u32_div{} h0: h0
    case Nt.Prim.u32_mod{} h0: h0
    case Nt.Prim.u32_and{} h0: h0
    case Nt.Prim.u32_or{} h0: h0
    case Nt.Prim.u32_xor{} h0: h0
    case Nt.Prim.u32_not{} h0: h0
    case Nt.Prim.u32_inc{} h0: h0
    case Nt.Prim.u32_shl{} h0: h0
    case Nt.Prim.u32_shr{} h0: h0
    case Nt.Prim.u32_shln{} h0: h0
    case Nt.Prim.u32_shrn{} h0: h0
    case Nt.Prim.u32_to_nat{} h0: h0
    case Nt.Prim.u32_count{_} h0: h0
    case Nt.Prim.u32_from_nat{} h0: h0
    case Nt.Prim.u32_fit{_} h0: h0
    case Nt.Prim.word_u32{_} h0: h0
    case Nt.Prim.word_nat{_} h0: h0
    case Nt.Prim.u32_word{} h0: h0
    case Nt.Prim.word_tail{_} h0: h0
    case Nt.Prim.f32{+o} h0: K.ft({Nt.Prim.is_two(Nt.Prim.f32{o}) == False{} : Bool}, h0)

def op.alone(o: Nt.Op, h: {OpCodeUsesY(o) == False{} : Bool}) -> {Nt.Op.is_two(o) == False{} : Bool}:
  match o h:
    case Nt.Op.q1{} h0: h0
    case Nt.Op.succ{} h0: h0
    case Nt.Op.cons{} h0: h0
    case Nt.Op.snoc{} h0: h0
    case Nt.Op.to_u32{} h0: h0
    case Nt.Op.label{} h0: h0
    case Nt.Op.build{} h0: h0
    case Nt.Op.odd{} h0: h0
    case Nt.Op.data{} h0: h0
    case Nt.Op.prim{p} h0: prim.alone(p, h0)
    case Nt.Op.move{} h0: h0
    case Nt.Op.adr{} h0: h0
    case Nt.Op.fwd{} h0: h0
    case Nt.Op.size{} h0: h0
    case Nt.Op.plus{} h0: h0
    case Nt.Op.minus{} h0: h0
    case Nt.Op.at{} h0: h0
    case Nt.Op.span{} h0: h0
    case Nt.Op.add{} h0: h0
    case Nt.Op.sub{} h0: h0
    case Nt.Op.half{} h0: h0
    case Nt.Op.words{} h0: h0
    case Nt.Op.slot{} h0: h0
    case Nt.Op.left{} h0: h0
    case Nt.Op.right{} h0: h0
    case Nt.Op.from{} h0: h0
    case Nt.Op.count{} h0: h0
    case Nt.Op.arr{} h0: h0
    case Nt.Op.num{} h0: h0
    case Nt.Op.mul{} h0: h0
    case Nt.Op.u32_of_num{} h0: h0
    case Nt.Op.share{} h0: h0
    case Nt.Op.keep{} h0: h0
    case Nt.Op.own{} h0: h0
    case Nt.Op.fresh{} h0: h0

def scrub.op.run.eq(use: Bool, +o: Nt.Op, +xw: Nt.Wd, +yw: Nt.Wd, +yw2: Nt.Wd,
  eu: {OpCodeUsesY(o) == use : Bool},
  hu: Bool.pick(Data, use, {yw2 == yw : Nt.Wd}, Unit)) ->
  {Nt.Op.run(o, xw, yw2) == Nt.Op.run(o, xw, yw) : Maybe<&2, Nt.Wd>}:
  match use eu hu:
    case True{} _ ey: %Equal.sym(Nt.Wd, yw2, yw, ey) : {Nt.Op.run(o, xw, _) == Nt.Op.run(o, xw, yw) : Maybe<&2, Nt.Wd>}; {==}
    case False{} ef _: Nc.alone(o, xw, yw2, yw, op.alone(o, ef))

def scrub.exp.run.op.of(+o: Nt.Op, +x: Nt.Exp, +y: Nt.Exp, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  +xw: Nt.Wd, +yw: Nt.Wd, +hx: {Cn.Few(xw) == True{} : Bool},
  +evx_s: {Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
  +hop: {Nt.Op.run(o, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>},
  sy: Sigma<&2, &2, Nt.Wd, yw2 =>
    K.P2({Nt.Exp.run(ScrubUnused(OpCodeUsesY(o), y), vs, ws, gs, pg) == Some{yw2} : Maybe<&2, Nt.Wd>},
      Bool.pick(Data, OpCodeUsesY(o), {yw2 == yw : Nt.Wd}, Unit))>) ->
  K.P2({Nt.Exp.op.run(o, Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Nt.Exp.run(ScrubUnused(OpCodeUsesY(o), y), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}, {Cn.Few(w) == True{} : Bool}):
  (+yw2, (evy2, hy2)) = sy
  +eop : {Nt.Op.run(o, xw, yw2) == Some{w} : Maybe<&2, Nt.Wd>} =
    Equal.trans(Maybe<&2, Nt.Wd>, Nt.Op.run(o, xw, yw2), Nt.Op.run(o, xw, yw), Some{w},
      scrub.op.run.eq(OpCodeUsesY(o), o, xw, yw, yw2, {==}, hy2), hop)
  ((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Some{xw}, evx_s) : {Nt.Exp.op.run(o, _, Nt.Exp.run(ScrubUnused(OpCodeUsesY(o), y), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>};
    %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(ScrubUnused(OpCodeUsesY(o), y), vs, ws, gs, pg), Some{yw2}, evy2) : {Nt.Exp.op.run(o, Some{xw}, _) == Some{w} : Maybe<&2, Nt.Wd>}; eop),
   op.run.count_ok(o, xw, yw, w, hx, hop))

def scrub.exp.run.op(+o: Nt.Op, +x: Nt.Exp, +y: Nt.Exp, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  fx: @+xw: Nt.Wd -> {Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    K.P2({Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Cn.Few(xw) == True{} : Bool}),
  fy: @+yw: Nt.Wd -> {Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>} ->
    K.P2({Nt.Exp.run(ScrubExp(y), vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Cn.Few(yw) == True{} : Bool}),
  sxy: Sigma<&2, &2, Nt.Wd, xw => Sigma<&2, &2, Nt.Wd, yw =>
    K.P2({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
      K.P2({Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>},
        {Nt.Op.run(o, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>}))>>) ->
  K.P2({Nt.Exp.op.run(o, Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Nt.Exp.run(ScrubUnused(OpCodeUsesY(o), y), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}, {Cn.Few(w) == True{} : Bool}):
  (+xw, (+yw, (evx, (evy, hop)))) = sxy
  +rx = fx(xw)(evx)
  +evx_s = K.p2.fst({Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Cn.Few(xw) == True{} : Bool}, rx)
  +hx = K.p2.snd({Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Cn.Few(xw) == True{} : Bool}, rx)
  +evy_s = K.p2.fst({Nt.Exp.run(ScrubExp(y), vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Cn.Few(yw) == True{} : Bool}, fy(yw)(evy))
  scrub.exp.run.op.of(o, x, y, vs, ws, gs, pg, w, xw, yw, hx, evx_s, hop,
    scrub.unused.run(OpCodeUsesY(o), y, vs, ws, gs, pg, yw, evy_s))

def scrub.exp.run.byte.go(+x: Nt.Exp, +y: Nt.Exp, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  +xw: Nt.Wd, +yw: Nt.Wd,
  +evx_s: {Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
  +evy_s: {Nt.Exp.run(ScrubExp(y), vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>},
  +hb: {Nt.Exp.byte.run(ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  K.P2({Nt.Exp.byte.run(ws, pg, Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Nt.Exp.run(ScrubExp(y), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}, {Cn.Few(w) == True{} : Bool}):
  ((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Some{xw}, evx_s) : {Nt.Exp.byte.run(ws, pg, _, Nt.Exp.run(ScrubExp(y), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>};
    %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(ScrubExp(y), vs, ws, gs, pg), Some{yw}, evy_s) : {Nt.Exp.byte.run(ws, pg, Some{xw}, _) == Some{w} : Maybe<&2, Nt.Wd>}; hb),
   exp.byte.run.count_ok(ws, pg, xw, yw, w, hb))

def scrub.exp.run.byte(+x: Nt.Exp, +y: Nt.Exp, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  fx: @+xw: Nt.Wd -> {Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    K.P2({Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Cn.Few(xw) == True{} : Bool}),
  fy: @+yw: Nt.Wd -> {Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>} ->
    K.P2({Nt.Exp.run(ScrubExp(y), vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Cn.Few(yw) == True{} : Bool}),
  sxy: Sigma<&2, &2, Nt.Wd, xw => Sigma<&2, &2, Nt.Wd, yw =>
    K.P2({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
      K.P2({Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>},
        {Nt.Exp.byte.run(ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>}))>>) ->
  K.P2({Nt.Exp.byte.run(ws, pg, Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Nt.Exp.run(ScrubExp(y), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}, {Cn.Few(w) == True{} : Bool}):
  (+xw, (+yw, (evx, (evy, hb)))) = sxy
  +evx_s = K.p2.fst({Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Cn.Few(xw) == True{} : Bool}, fx(xw)(evx))
  +evy_s = K.p2.fst({Nt.Exp.run(ScrubExp(y), vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Cn.Few(yw) == True{} : Bool}, fy(yw)(evy))
  scrub.exp.run.byte.go(x, y, vs, ws, gs, pg, w, xw, yw, evx_s, evy_s, hb)

def exp.field.if.count_ok(ok: Bool, +ws: List<&2, Nt.Wd>, +pg: Nat, xw: Nt.Wd, +i: Nat, +w: Nt.Wd,
  ha: AllCountOk(ws), h: {Nt.Exp.field.if(ok, ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Cn.Few(w) == True{} : Bool}:
  match ok xw h:
    case True{} Nt.Wd.ptr{t, d, a, u} h0: mem.load.count_ok(ws, pg, Nt.Wd.ptr{t, d, a, u}, i, w, ha, h0)
    case True{} Nt.Wd.ctor{k} h0: wd.part.count_ok(Nt.Wd.ctor{k}, i, w, h0)
    case True{} Nt.Wd.odd{k} h0: wd.part.count_ok(Nt.Wd.odd{k}, i, w, h0)
    case True{} Nt.Wd.lab{k} h0: wd.part.count_ok(Nt.Wd.lab{k}, i, w, h0)
    case True{} Nt.Wd.rfl{} h0: wd.part.count_ok(Nt.Wd.rfl{}, i, w, h0)
    case True{} Nt.Wd.opq{} h0: wd.part.count_ok(Nt.Wd.opq{}, i, w, h0)
    case True{} Nt.Wd.nil{} h0: wd.part.count_ok(Nt.Wd.nil{}, i, w, h0)
    case True{} Nt.Wd.nat{m} h0: wd.part.count_ok(Nt.Wd.nat{m}, i, w, h0)
    case True{} Nt.Wd.word{m, x} h0: wd.part.count_ok(Nt.Wd.word{m, x}, i, w, h0)
    case True{} Nt.Wd.u32{x} h0: wd.part.count_ok(Nt.Wd.u32{x}, i, w, h0)
    case True{} Nt.Wd.fun{f} h0: wd.part.count_ok(Nt.Wd.fun{f}, i, w, h0)
    case True{} Nt.Wd.exp{f} h0: wd.part.count_ok(Nt.Wd.exp{f}, i, w, h0)
    case True{} Nt.Wd.none{} h0: wd.part.count_ok(Nt.Wd.none{}, i, w, h0)
    case True{} Nt.Wd.hdr{m, f} h0: wd.part.count_ok(Nt.Wd.hdr{m, f}, i, w, h0)
    case True{} Nt.Wd.fwd{a} h0: wd.part.count_ok(Nt.Wd.fwd{a}, i, w, h0)
    case True{} Nt.Wd.adr{a} h0: wd.part.count_ok(Nt.Wd.adr{a}, i, w, h0)
    case True{} Nt.Wd.num{m} h0: wd.part.count_ok(Nt.Wd.num{m}, i, w, h0)
    case True{} Nt.Wd.arr{a, s, k, u} h0: wd.part.count_ok(Nt.Wd.arr{a, s, k, u}, i, w, h0)
    case True{} Nt.Wd.flat{fws, fpg} h0: wd.part.count_ok(Nt.Wd.flat{fws, fpg}, i, w, h0)
    case True{} Nt.Wd.slot{a, m} h0: wd.part.count_ok(Nt.Wd.slot{a, m}, i, w, h0)
    case True{} Nt.Wd.raw{bs} h0: wd.part.count_ok(Nt.Wd.raw{bs}, i, w, h0)
    case False{} _ h0: K.none.some(Nt.Wd, {Cn.Few(w) == True{} : Bool}, w, h0)

def scrub.exp.run.field(+k: Re.Bs(), +x: Nt.Exp, +i: Nat, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  +hws: AllCountOk(ws),
  fx: @+xw: Nt.Wd -> {Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    K.P2({Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Cn.Few(xw) == True{} : Bool}),
  sx: Sigma<&2, &2, Nt.Wd, xw => K.P2({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Nt.Exp.field.run(ws, pg, k, Some{xw}, i) == Some{w} : Maybe<&2, Nt.Wd>})>) ->
  K.P2({Nt.Exp.field.run(ws, pg, k, Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), i) == Some{w} : Maybe<&2, Nt.Wd>}, {Cn.Few(w) == True{} : Bool}):
  (+xw, (evx, +hf)) = sx
  +evx_s = K.p2.fst({Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Cn.Few(xw) == True{} : Bool}, fx(xw)(evx))
  ((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Some{xw}, evx_s) : {Nt.Exp.field.run(ws, pg, k, _, i) == Some{w} : Maybe<&2, Nt.Wd>}; hf),
   exp.field.if.count_ok(Nt.Label.is(Nt.Wd.label(xw), k) && Nat.is_lt(i, Nt.Wd.count(xw)), ws, pg, xw, i, w, hws, hf))

def scrub.exp.run.load(+x: Nt.Exp, +i: Nat, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  +hws: AllCountOk(ws),
  fx: @+xw: Nt.Wd -> {Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    K.P2({Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Cn.Few(xw) == True{} : Bool}),
  sx: Sigma<&2, &2, Nt.Wd, xw => K.P2({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Nt.Mem.load(ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>})>) ->
  K.P2({Nt.Exp.load.run(ws, pg, Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), i) == Some{w} : Maybe<&2, Nt.Wd>}, {Cn.Few(w) == True{} : Bool}):
  (+xw, (evx, +hl)) = sx
  +evx_s = K.p2.fst({Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Cn.Few(xw) == True{} : Bool}, fx(xw)(evx))
  ((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Some{xw}, evx_s) : {Nt.Exp.load.run(ws, pg, _, i) == Some{w} : Maybe<&2, Nt.Wd>}; hl),
   mem.load.count_ok(ws, pg, xw, i, w, hws, hl))

def wd.is_const.count_ok.ptr(t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool,
  hc: {Nt.Wd.is_const(Nt.Wd.ptr{t, d, a, u}) == True{} : Bool}) ->
  {Cn.Few(Nt.Wd.ptr{t, d, a, u}) == True{} : Bool}:
  match t hc:
    case Nt.Cell.ctor{_, +m} +hc0:
      K.and.r(Nat.is_lt(0n, m), Nat.is_lt(m, 16n), K.and.l(Nat.is_lt(0n, m) && Nat.is_lt(m, 16n), Nt.Nat.fits8(a), hc0))
    case Nt.Cell.pair{_} _: {==}
    case Nt.Cell.con{} _: {==}
    case Nt.Cell.fun{} _: {==}
    case Nt.Cell.exp{} _: {==}
    case Nt.Cell.frame{} _: {==}

def wd.is_const.count_ok(w: Nt.Wd, hc: {Nt.Wd.is_const(w) == True{} : Bool}) -> {Cn.Few(w) == True{} : Bool}:
  match w hc:
    case Nt.Wd.ptr{t, +d, +a, +u} hc0: wd.is_const.count_ok.ptr(t, d, a, u, hc0)
    case Nt.Wd.nat{0n} _: {==}
    case Nt.Wd.nat{1n+_} _: {==}
    case Nt.Wd.word{0n, _} _: {==}
    case Nt.Wd.word{1n+_, _} _: {==}
    case Nt.Wd.ctor{_} _: {==}
    case Nt.Wd.odd{_} _: {==}
    case Nt.Wd.lab{_} _: {==}
    case Nt.Wd.rfl{} _: {==}
    case Nt.Wd.opq{} _: {==}
    case Nt.Wd.nil{} _: {==}
    case Nt.Wd.u32{_} _: {==}
    case Nt.Wd.fun{_} _: {==}
    case Nt.Wd.exp{_} _: {==}
    case Nt.Wd.none{} _: {==}
    case Nt.Wd.hdr{_, _} _: {==}
    case Nt.Wd.fwd{_} _: {==}
    case Nt.Wd.adr{_} _: {==}
    case Nt.Wd.num{_} _: {==}
    case Nt.Wd.arr{_, _, _, _} _: {==}
    case Nt.Wd.flat{_, _} _: {==}
    case Nt.Wd.slot{_, _} _: {==}
    case Nt.Wd.raw{_} _: {==}

def scrub.exp.run(e: Nt.Exp, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +nv: Nat, +w: Nt.Wd,
  +hvs: AllCountOk(vs), +hws: AllCountOk(ws), +hgs: AllCountOk(gs),
  +hv: {Nt.Exp.is_valid(e, nv) == True{} : Bool},
  ev: {Nt.Exp.run(e, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  K.P2({Nt.Exp.run(ScrubExp(e), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {Cn.Few(w) == True{} : Bool}):
  match e hv ev:
    case Nt.Exp.loc{+i} _ +ev0: (ev0, all_count_ok.get(vs, i, w, hvs, ev0))
    case Nt.Exp.imm{+w0} +hv0 +ev0:
      (ev0, (%K.some.inj(Nt.Wd, w0, w, ev0) : {Cn.Few(_) == True{} : Bool}; wd.is_const.count_ok(w0, hv0)))
    case Nt.Exp.reg{+i} _ +ev0: (ev0, all_count_ok.get(gs, i, w, hgs, ev0))
    case Nt.Exp.load{+x, +i} +hv0 ev0:
      scrub.exp.run.load(x, i, vs, ws, gs, pg, w, hws,
        +xw => evx => scrub.exp.run(x, vs, ws, gs, pg, nv, xw, hvs, hws, hgs, hv0, evx),
        Ex.exp.load.some(Nt.Exp.run(x, vs, ws, gs, pg), ws, pg, i, w, ev0))
    case Nt.Exp.field{+k, +x, +i} +hv0 ev0:
      scrub.exp.run.field(k, x, i, vs, ws, gs, pg, w, hws,
        +xw => evx => scrub.exp.run(x, vs, ws, gs, pg, nv, xw, hvs, hws, hgs, hv0, evx),
        Ex.exp.field.some(Nt.Exp.run(x, vs, ws, gs, pg), ws, pg, k, i, w, ev0))
    case Nt.Exp.byte{+x, +y} +hv0 ev0:
      +hvx = K.and.l(Nt.Exp.is_valid(x, nv), Nt.Exp.is_valid(y, nv), hv0)
      +hvy = K.and.r(Nt.Exp.is_valid(x, nv), Nt.Exp.is_valid(y, nv), hv0)
      scrub.exp.run.byte(x, y, vs, ws, gs, pg, w,
        +xw => evx => scrub.exp.run(x, vs, ws, gs, pg, nv, xw, hvs, hws, hgs, hvx, evx),
        +yw => evy => scrub.exp.run(y, vs, ws, gs, pg, nv, yw, hvs, hws, hgs, hvy, evy),
        Ex.exp.byte.some(Nt.Exp.run(x, vs, ws, gs, pg), Nt.Exp.run(y, vs, ws, gs, pg), ws, pg, w, ev0))
    case Nt.Exp.op{+o, +x, +y} +hv0 ev0:
      +hv1 = K.and.l(Nt.Op.is_valid(o) && Nt.Exp.is_valid(x, nv), Nt.Exp.is_valid(y, nv), hv0)
      +hvx = K.and.r(Nt.Op.is_valid(o), Nt.Exp.is_valid(x, nv), hv1)
      +hvy = K.and.r(Nt.Op.is_valid(o) && Nt.Exp.is_valid(x, nv), Nt.Exp.is_valid(y, nv), hv0)
      scrub.exp.run.op(o, x, y, vs, ws, gs, pg, w,
        +xw => evx => scrub.exp.run(x, vs, ws, gs, pg, nv, xw, hvs, hws, hgs, hvx, evx),
        +yw => evy => scrub.exp.run(y, vs, ws, gs, pg, nv, yw, hvs, hws, hgs, hvy, evy),
        Ex.exp.op.some(o, Nt.Exp.run(x, vs, ws, gs, pg), Nt.Exp.run(y, vs, ws, gs, pg), w, ev0))
    case Nt.Exp.if{+o, +x, +y, +a, +b} +hv0 ev0:
      +hv1 = K.and.l(((Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, nv)) && Nt.Exp.is_valid(y, nv)) && Nt.Exp.is_valid(a, nv), Nt.Exp.is_valid(b, nv), hv0)
      +hvb = K.and.r(((Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, nv)) && Nt.Exp.is_valid(y, nv)) && Nt.Exp.is_valid(a, nv), Nt.Exp.is_valid(b, nv), hv0)
      +hv2 = K.and.l((Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, nv)) && Nt.Exp.is_valid(y, nv), Nt.Exp.is_valid(a, nv), hv1)
      +hva = K.and.r((Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, nv)) && Nt.Exp.is_valid(y, nv), Nt.Exp.is_valid(a, nv), hv1)
      +hv3 = K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, nv), Nt.Exp.is_valid(y, nv), hv2)
      +hvy = K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, nv), Nt.Exp.is_valid(y, nv), hv2)
      +hvx = K.and.r(Nt.Test.is_valid(o), Nt.Exp.is_valid(x, nv), hv3)
      scrub.exp.run.if(o, x, y, a, b, vs, ws, gs, pg, w,
        +xw => evx => scrub.exp.run(x, vs, ws, gs, pg, nv, xw, hvs, hws, hgs, hvx, evx),
        +yw => evy => scrub.exp.run(y, vs, ws, gs, pg, nv, yw, hvs, hws, hgs, hvy, evy),
        eva => scrub.exp.run(a, vs, ws, gs, pg, nv, w, hvs, hws, hgs, hva, eva),
        evb => scrub.exp.run(b, vs, ws, gs, pg, nv, w, hvs, hws, hgs, hvb, evb),
        Ex.exp.if.some(o, Nt.Exp.run(x, vs, ws, gs, pg), Nt.Exp.run(y, vs, ws, gs, pg), Nt.Exp.run(a, vs, ws, gs, pg), Nt.Exp.run(b, vs, ws, gs, pg), w, ev0))

# Extracting Ex.TestOk and Ex.ExpOk from InstrWordsOk
def instr_words_ok.steps.join(xs: List<&2, Cd.Step>, +ys: List<&2, Cd.Step>, +h: U32, +k: U32, +r: Cd.Out, +n: Re.Nums) ->
  {Cd.Steps.put(Cd.Steps.join(xs, ys), h, k, r) == Cd.Steps.put(xs, h, k, Cd.Steps.put(ys, h, k, r)) : Cd.Out}:
  match xs:
    case Nil{}: {==}
    case Con{Cd.Step.need{+o, +x, +y}, +rest}:
      %instr_words_ok.steps.join(rest, ys, h, k, r, n) : {Cd.Test(o, x, y, k, Cd.Steps.put(Cd.Steps.join(rest, ys), h, k, r)) == Cd.Test(o, x, y, k, _) : Cd.Out}
      {==}
    case Con{Cd.Step.hit{+o, +x, +y}, +rest}:
      %instr_words_ok.steps.join(rest, ys, h, k, r, n) : {Cd.Test(Ma.Op.no{o}, x, y, h, Cd.Steps.put(Cd.Steps.join(rest, ys), h, k, r)) == Cd.Test(Ma.Op.no{o}, x, y, h, _) : Cd.Out}
      {==}

def instr_words_ok.steps.peel(ss: List<&2, Cd.Step>, +h: U32, +k: U32, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Steps.put(ss, h, k, r)), n)) -> InstrWordsOk(Ex.Out.xs(r), n):
  match ss hi:
    case Nil{} hi0: hi0
    case Con{Cd.Step.need{+o, +x, +y}, +rest} hi0:
      +q = Cd.Steps.put(rest, h, k, r)
      instr_words_ok.steps.peel(rest, h, k, r, n,
        K.p2.snd(InstrOk(Cd.Instr{o, x, y, 0, Cd.Far(k, q)}, n), InstrWordsOk(Ex.Out.xs(q), n),
          instr_words_ok.ins(q, Cd.Instr{o, x, y, 0, Cd.Far(k, q)}, n, hi0)))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest} hi0:
      +q = Cd.Steps.put(rest, h, k, r)
      instr_words_ok.steps.peel(rest, h, k, r, n,
        K.p2.snd(InstrOk(Cd.Instr{Ma.Op.no{o}, x, y, 0, Cd.Far(h, q)}, n), InstrWordsOk(Ex.Out.xs(q), n),
          instr_words_ok.ins(q, Cd.Instr{Ma.Op.no{o}, x, y, 0, Cd.Far(h, q)}, n, hi0)))

def instr_words_ok.step_need(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +h: U32, +k: U32, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Steps.put([Cd.Step.need{o, x, y}], h, k, r)), n)) ->
  K.P2(RefWordsOk(x, n), p2.RefWordsOk(y, n, r)):
  {\{Tuple: \{Tuple: hx => \{Tuple: hy => _ => hr => (hx, (hy, hr)); \{}}; \{}}; \{}} : @p2: K.P2(InstrOk(Cd.Instr{o, x, y, 0, Cd.Far(k, r)}, n), InstrWordsOk(Ex.Out.xs(r), n)) -> K.P2(RefWordsOk(x, n), p2.RefWordsOk(y, n, r))}(instr_words_ok.ins(r, Cd.Instr{o, x, y, 0, Cd.Far(k, r)}, n, hi))

def step_need.drop_y(+x: Cd.Ref, +y: Cd.Ref, +r: Cd.Out, +n: Re.Nums,
  p: K.P2(RefWordsOk(x, n), p2.RefWordsOk(y, n, r))) ->
  p2.RefWordsOk(x, n, r):
  (hx, (_, hr)) = p
  (hx, hr)

def step_need.no_y(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +h: U32, +k: U32, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Steps.put([Cd.Step.need{o, x, y}], h, k, r)), n)) ->
  K.P2(Unit, p2.P2(x, n, r)):
  {\{Tuple: hx => hr => (Unit{}, (hx, (Unit{}, hr))); \{}} : @p2: p2.RefWordsOk(x, n, r) -> K.P2(Unit, p2.P2(x, n, r))}(step_need.drop_y(x, y, r, n, instr_words_ok.step_need(o, x, y, h, k, r, n, hi)))

def instr_words_ok.count_is(m: Nat, +xr: Cd.Ref, +h: U32, +k: U32, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Steps.put(Cd.Count.is(m, xr), h, k, r)), n)) ->
  p2.RefWordsOk(xr, n, r):
  match m hi:
    case 0n hi0:
      step_need.drop_y(xr, Cd.Const(63, 16), r, n,
        instr_words_ok.step_need(Ma.Op.high{}, xr, Cd.Const(63, 16), h, k, r, n, hi0))
    case 1n++p hi0:
      {\{True: hi1 => step_need.drop_y(xr, Cd.Const(47, Te.or.of2(p)), r, n, instr_words_ok.step_need(Ma.Op.high{}, xr, Cd.Const(47, Te.or.of2(p)), h, k, r, n, hi1)); \{False: hi1 => step_need.drop_y(xr, Cd.Zero(), r, n, instr_words_ok.step_need(Ma.Op.lt{}, xr, Cd.Zero(), h, k, r, n, hi1)); \{}}} : @b2: Bool -> @hi2: InstrWordsOk(Ex.Out.xs(Cd.Steps.put(Bool.pick(List<&2, Cd.Step>, b2, [Te.need.Const(xr, p)], Cd.Never(xr)), h, k, r)), n) -> p2.RefWordsOk(xr, n, r)}(Nat.is_lt(p, 15n), hi0)

def instr_words_ok.fields_is.pick(b: Bool, +m: Nat, +xr: Cd.Ref, +h: U32, +k: U32, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Steps.put(Con{Bool.pick(Cd.Step, b, Te2.hit.kind(xr), Te2.need.no(xr)), Cd.Count.is(m, xr)}, h, k, r)), n)) ->
  p2.RefWordsOk(xr, n, r):
  match b hi:
    case True{} hi1:
      +q = Cd.Steps.put(Cd.Count.is(m, xr), h, k, r)
      +t1: Cd.Instr = Cd.Instr{Ma.Op.no{Ma.Op.kind{}}, xr, Cd.Packed(), 0, Cd.Far(h, q)}
      +hiq = K.p2.snd(InstrOk(t1, n), InstrWordsOk(Ex.Out.xs(q), n),
        instr_words_ok.ins(q, t1, n, hi1))
      instr_words_ok.count_is(m, xr, h, k, r, n, hiq)
    case False{} hi1:
      +q = Cd.Steps.put(Cd.Count.is(m, xr), h, k, r)
      +t2: Cd.Instr = Cd.Instr{Ma.Op.no{Ma.Op.kind{}}, xr, Cd.Packed(), 0, Cd.Far(k, q)}
      +hiq = K.p2.snd(InstrOk(t2, n), InstrWordsOk(Ex.Out.xs(q), n),
        instr_words_ok.ins(q, t2, n, hi1))
      instr_words_ok.count_is(m, xr, h, k, r, n, hiq)

def step_need.hi_lab(+xr: Cd.Ref, +wl: Cd.Word32, +lab: Re.Bs(), +u: U32, +r: Cd.Out, +n: Re.Nums,
  p: K.P2(RefWordsOk(xr, n), K.P2(RefWordsOk(Cd.Ref.const{wl, Cd.Word32.high{lab, u}}, n), InstrWordsOk(Ex.Out.xs(r), n)))) ->
  K.P2(Re.Label(n, lab), p2.RefWordsOk(xr, n, r)):
  (hx, ((_, hlab), hr)) = p
  (hlab, (hx, hr))

def step_need.lo_lab(+xr: Cd.Ref, +lab: Re.Bs(), +wh: Cd.Word32, +r: Cd.Out, +n: Re.Nums,
  p: K.P2(RefWordsOk(xr, n), K.P2(RefWordsOk(Cd.Ref.const{Cd.Word32.label{lab}, wh}, n), InstrWordsOk(Ex.Out.xs(r), n)))) ->
  K.P2(Re.Label(n, lab), p2.P2(xr, n, r)):
  (hx, ((hlab, _), hr)) = p
  (hlab, (hx, (Unit{}, hr)))

def scrub.test.ok(o: Nt.Test, +xr: Cd.Ref, +yr: Cd.Ref, +h: U32, +k: U32, +r: Cd.Out, +n: Re.Nums,
  +hb: Ln.Bools(Ex.Nums.ls(n)),
  hi: InstrWordsOk(Ex.Out.xs(Cd.Steps.put(Cd.Test.steps(o, xr, yr), h, k, r)), n)) ->
  K.P2(Ex.TestOk(ScrubTest(o), n),
    K.P2(RefWordsOk(xr, n), K.P2(Bool.pick(Data, TestCodeUsesY(o), RefWordsOk(yr, n), Unit), InstrWordsOk(Ex.Out.xs(r), n)))):
  match o hi:
    case Nt.Test.eq{} hi0: (Unit{}, instr_words_ok.step_need(Ma.Op.eq{}, xr, yr, h, k, r, n, hi0))
    case Nt.Test.lt{} hi0: (Unit{}, instr_words_ok.step_need(Ma.Op.lt{}, xr, yr, h, k, r, n, hi0))
    case Nt.Test.is_ctor{} hi0: step_need.no_y(Ma.Op.kind{}, xr, Cd.Kinds(Wo.Kind.nat(), 33554416), h, k, r, n, hi0)
    case Nt.Test.ctor{+lab} hi0:
      +sp = Te.is.of(lab, xr)
      +c : List<&2, Cd.Step> = [Te.need.kind(xr, lab)]
      +hi1 : InstrWordsOk(Ex.Out.xs(Cd.Steps.put(sp, h, k, Cd.Steps.put(c, h, k, r))), n) =
        (%instr_words_ok.steps.join(sp, c, h, k, r, n) : InstrWordsOk(Ex.Out.xs(_), n); hi0)
      +hi2 = instr_words_ok.steps.peel(sp, h, k, Cd.Steps.put(c, h, k, r), n, hi1)
      step_need.lo_lab(xr, lab, Cd.Word32.k{1}, r, n, instr_words_ok.step_need(Ma.Op.kind{}, xr, Cd.Label(lab), h, k, r, n, hi2))
    case Nt.Test.count{+lab, +m} hi0:
      {\{Tuple: hx5 => hr4 => (Unit{}, (hx5, (Unit{}, hr4))); \{}} : @p5: p2.RefWordsOk(xr, n, r) -> K.P2(Unit, p2.P2(xr, n, r))}({\{Nt.Special.none: hi02 => instr_words_ok.count_is(m, xr, h, k, r, n, hi02); \{Nt.Special.zero: hi02 => instr_words_ok.fields_is.pick(Nat.is_eq(0n, m), m, xr, h, k, r, n, hi02); \{Nt.Special.succ: hi02 => instr_words_ok.fields_is.pick(Nat.is_eq(1n, m), m, xr, h, k, r, n, hi02); \{Nt.Special.wnil: hi02 => instr_words_ok.fields_is.pick(Nat.is_eq(0n, m), m, xr, h, k, r, n, hi02); \{Nt.Special.wcon: hi02 => instr_words_ok.fields_is.pick(Nat.is_eq(2n, m), m, xr, h, k, r, n, hi02); \{Nt.Special.u32: hi02 => instr_words_ok.fields_is.pick(Nat.is_eq(1n, m), m, xr, h, k, r, n, hi02); \{}}}}}}} : @s2: Nt.Special -> @hi3: InstrWordsOk(Ex.Out.xs(Cd.Steps.put(Cd.Fields.is(s2, m, xr), h, k, r)), n) -> p2.RefWordsOk(xr, n, r)}(Nt.Special.of(lab), hi0))
    case Nt.Test.exact{+lab, 0n} hi0:
      +sp = Bool.pick(List<&2, Cd.Step>, Nat.is_eq(Cd.Special.count(Nt.Special.of(lab)), 0n), Te.is.of(lab, xr), Nil{})
      +c = Cd.Cell.is(0n, lab, xr)
      +hi1 : InstrWordsOk(Ex.Out.xs(Cd.Steps.put(sp, h, k, Cd.Steps.put(c, h, k, r))), n) =
        (%instr_words_ok.steps.join(sp, c, h, k, r, n) : InstrWordsOk(Ex.Out.xs(_), n); hi0)
      +hi2 = instr_words_ok.steps.peel(sp, h, k, Cd.Steps.put(c, h, k, r), n, hi1)
      {\{Tuple: hlab2 => \{Tuple: hx4 => hr3 => (hlab2, (hx4, (Unit{}, hr3))); \{}}; \{}} : @p4: K.P2(Re.Label(n, lab), p2.RefWordsOk(xr, n, r)) -> K.P2(Re.Label(n, lab), p2.P2(xr, n, r))}(step_need.hi_lab(xr, Cd.Word32.k{0}, lab, 16, r, n, instr_words_ok.step_need(Ma.Op.eq{}, xr, Cd.Ref.const{Cd.Word32.k{0}, Cd.Word32.high{lab, 16}}, h, k, r, n, hi2)))
    case Nt.Test.exact{+lab, 1n++p} hi0:
      +sp = Bool.pick(List<&2, Cd.Step>, Nat.is_eq(Cd.Special.count(Nt.Special.of(lab)), 1n+p), Te.is.of(lab, xr), Nil{})
      +c = Cd.Cell.is(1n+p, lab, xr)
      +hi1 : InstrWordsOk(Ex.Out.xs(Cd.Steps.put(sp, h, k, Cd.Steps.put(c, h, k, r))), n) =
        (%instr_words_ok.steps.join(sp, c, h, k, r, n) : InstrWordsOk(Ex.Out.xs(_), n); hi0)
      +hi2 = instr_words_ok.steps.peel(sp, h, k, Cd.Steps.put(c, h, k, r), n, hi1)
      {\{True: _ => hi03 => {\{Tuple: hlab => \{Tuple: hx => hr => (hlab, (hx, (Unit{}, hr))); \{}}; \{}} : @p2: K.P2(Re.Label(n, lab), p2.RefWordsOk(xr, n, r)) -> K.P2(Re.Label(n, lab), p2.P2(xr, n, r))}(step_need.hi_lab(xr, Cd.Word32.k{4294967215}, lab, Te.or.of2(p), r, n, instr_words_ok.step_need(Ma.Op.high{}, xr, Cd.Ref.const{Cd.Word32.k{4294967215}, Cd.Word32.high{lab, Te.or.of2(p)}}, h, k, r, n, hi03))); \{False: _ => hi03 => {\{Tuple: hx2 => hr2 => ({\{Re.Nums: _ => _ => \{Tuple: hfalse => _ => (64, (hfalse, ({==}, {==}))); \{}}; \{}} : @n2: Re.Nums -> @hb2: Ln.Bools(Ex.Nums.ls(n2)) -> Re.Label(n2, Nt.Name.bool(False{}))}(n, hb), (hx2, (Unit{}, hr2))); \{}} : @p3: p2.RefWordsOk(xr, n, r) -> K.P2(Re.Label(n, Nt.Name.bool(False{})), p2.P2(xr, n, r))}(step_need.drop_y(xr, Cd.Zero(), r, n, instr_words_ok.step_need(Ma.Op.lt{}, xr, Cd.Zero(), h, k, r, n, hi03))); \{}}} : @b2: Bool -> @eb2: {Nat.is_lt(p, 15n) == b2 : Bool} -> @hi4: InstrWordsOk(Ex.Out.xs(Cd.Steps.put(Bool.pick(List<&2, Cd.Step>, b2, [Te.need.high(xr, lab, p)], Cd.Never(xr)), h, k, r)), n) -> K.P2(Ex.TestOk(Bool.pick(Nt.Test, b2, Nt.Test.exact{lab, 1n+p}, Nt.Test.exact{Nt.Name.bool(False{}), 1n+p}), n), p2.P2(xr, n, r))}(Nat.is_lt(p, 15n), {==}, hi2)
    case Nt.Test.is_pair{} hi0: step_need.no_y(Ma.Op.kind{}, xr, Cd.Kinds(6, 3), h, k, r, n, hi0)
    case Nt.Test.pair{+q} hi0: step_need.no_y(Ma.Op.kind{}, xr, Cd.Kinds(Wo.Kind.pair(q), 1), h, k, r, n, hi0)
    case Nt.Test.live{} hi0: step_need.no_y(Ma.Op.kind{}, xr, Cd.Kinds(7, 2), h, k, r, n, hi0)
    case Nt.Test.fun{} hi0: step_need.no_y(Ma.Op.kind{}, xr, Cd.Kinds(Wo.Kind.fun(), 1), h, k, r, n, hi0)
    case Nt.Test.exp{} hi0: step_need.no_y(Ma.Op.kind{}, xr, Cd.Kinds(Wo.Kind.exp(), 1), h, k, r, n, hi0)
    case Nt.Test.is_lab{} hi0: step_need.no_y(Ma.Op.kind{}, xr, Cd.Kinds(Wo.Kind.lab(), 1), h, k, r, n, hi0)
    case Nt.Test.lab{+lab} hi0:
      step_need.lo_lab(xr, lab, Cd.Word32.k{Wo.High(Wo.Kind.lab(), 16)}, r, n,
        instr_words_ok.step_need(Ma.Op.eq{}, xr, Cd.Wd.ref(Nt.Wd.lab{lab}), h, k, r, n, hi0))
    case Nt.Test.same{} hi0: (Unit{}, instr_words_ok.step_need(Ma.Op.eq{}, xr, yr, h, k, r, n, hi0))
    case Nt.Test.rfl{} hi0: step_need.no_y(Ma.Op.eq{}, xr, Cd.Wd.ref(Nt.Wd.rfl{}), h, k, r, n, hi0)
    case Nt.Test.nil{} hi0: step_need.no_y(Ma.Op.eq{}, xr, Cd.Wd.ref(Nt.Wd.nil{}), h, k, r, n, hi0)
    case Nt.Test.con{} hi0: step_need.no_y(Ma.Op.kind{}, xr, Cd.Kinds(Wo.Kind.con(), 1), h, k, r, n, hi0)
    case Nt.Test.none{} hi0: step_need.no_y(Ma.Op.eq{}, xr, Cd.None64(), h, k, r, n, hi0)
    case Nt.Test.small{} hi0: step_need.no_y(Ma.Op.near{}, xr, Cd.Const(0, Wo.High(Wo.Kind.nat(), 16)), h, k, r, n, hi0)
    case Nt.Test.bits{} hi0:
      +t2 = Cd.Kinds(Wo.Kind.word(0n), 32)
      +t1 = Cd.Steps.put([Cd.Step.need{Ma.Op.kind{}, yr, t2}], h, k, r)
      +q = t1
      {\{Tuple: \{Tuple: hx3 => _ => hi12 => (+p22 = step_need.drop_y(yr, t2, r, n, instr_words_ok.step_need(Ma.Op.kind{}, yr, t2, h, k, r, n, hi12)); (Unit{}, (hx3, p22))); \{}}; \{}} : @p12: K.P2(InstrOk(Cd.Instr{Ma.Op.high{}, xr, Cd.Const(4294967167, Wo.Word.false()), 0, Cd.Far(k, t1)}, n), InstrWordsOk(Ex.Out.xs(t1), n)) -> K.P2(Unit, K.P2(RefWordsOk(xr, n), p2.RefWordsOk(yr, n, r)))}(instr_words_ok.ins(q, Cd.Instr{Ma.Op.high{}, xr, Cd.Const(4294967167, Wo.Word.false()), 0, Cd.Far(k, q)}, n, hi0))
    case Nt.Test.num{+t} hi0: step_need.no_y(Ma.Op.kind{}, xr, Cd.Kinds(Wo.Num.kind(t), 1), h, k, r, n, hi0)
    case Nt.Test.rel{Nt.Rel.eq{}} hi0: (Unit{}, instr_words_ok.step_need(Ma.Op.eq{}, xr, yr, h, k, r, n, hi0))
    case Nt.Test.rel{Nt.Rel.lt{}} hi0: (Unit{}, instr_words_ok.step_need(Ma.Op.lt{}, xr, yr, h, k, r, n, hi0))
    case Nt.Test.rel{Nt.Rel.bit{}} hi0: step_need.no_y(Ma.Op.low{}, xr, Cd.Const(1, 1), h, k, r, n, hi0)
    case Nt.Test.ptr{} hi0: step_need.no_y(Ma.Op.high{}, xr, Cd.Const(32, 32), h, k, r, n, hi0)
    case Nt.Test.data{} hi0: step_need.no_y(Ma.Op.high{}, xr, Cd.Const(16, 16), h, k, r, n, hi0)
    case Nt.Test.fwd{} hi0: step_need.no_y(Ma.Op.kind{}, xr, Cd.Kinds(Wo.Kind.fwd(), 1), h, k, r, n, hi0)
    case Nt.Test.arr{} hi0: step_need.no_y(Ma.Op.high{}, xr, Cd.Const(2147483648, 2147483648), h, k, r, n, hi0)
    case Nt.Test.unique{} hi0: step_need.no_y(Ma.Op.high{}, xr, Cd.Const(64, 64), h, k, r, n, hi0)

def instr_words_ok.give(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Give(o, x, y, d, r)), n)) ->
  K.P2(RefWordsOk(x, n), p2.RefWordsOk(y, n, r)):
  +hi1 = instr_words_ok.uses(Cd.Put(o, x, y, d, r), d, n, hi)
  {\{Tuple: \{Tuple: hx => \{Tuple: hy => _ => hr => (hx, (hy, hr)); \{}}; \{}}; \{}} : @p2: K.P2(InstrOk(Te2.Instr.k(o, x, y, d), n), InstrWordsOk(Ex.Out.xs(r), n)) -> K.P2(RefWordsOk(x, n), p2.RefWordsOk(y, n, r))}(instr_words_ok.ins(r, Te2.Instr.k(o, x, y, d), n, hi1))

def give.no_y(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Give(o, x, y, d, r)), n)) ->
  p2.P2(x, n, r):
  {\{Tuple: hx => \{Tuple: _ => hr => (hx, (Unit{}, hr)); \{}}; \{}} : @p2: K.P2(RefWordsOk(x, n), p2.RefWordsOk(y, n, r)) -> p2.P2(x, n, r)}(instr_words_ok.give(o, x, y, d, r, n, hi))

def give.drop_both(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Give(o, x, y, d, r)), n)) ->
  InstrWordsOk(Ex.Out.xs(r), n):
  {\{Tuple: _ => \{Tuple: _ => hr => hr; \{}}; \{}} : @p2: K.P2(RefWordsOk(x, n), p2.RefWordsOk(y, n, r)) -> InstrWordsOk(Ex.Out.xs(r), n)}(instr_words_ok.give(o, x, y, d, r, n, hi))

def give.x_hr(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Give(o, x, y, d, r)), n)) ->
  p2.RefWordsOk(x, n, r):
  {\{Tuple: hx => \{Tuple: _ => hr => (hx, hr); \{}}; \{}} : @p2: K.P2(RefWordsOk(x, n), p2.RefWordsOk(y, n, r)) -> p2.RefWordsOk(x, n, r)}(instr_words_ok.give(o, x, y, d, r, n, hi))

def instr_words_ok.calc(c: Cd.Calc, +d: Nat, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Calc.put(c, d, r)), n)) -> InstrWordsOk(Ex.Out.xs(r), n):
  match c hi:
    case Cd.Calc{+o, +x, +y} hi0: give.drop_both(o, x, y, d, r, n, hi0)
    case Cd.Calc.two{+o, +x, +y, +p, +z} hi0:
      give.drop_both(p, Cd.Ref.local{d}, z, d, r, n, give.drop_both(o, x, y, d, Cd.Give(p, Cd.Ref.local{d}, z, d, r), n, hi0))

def instr_words_ok.field_put.sp(+s0: Nt.Special, +i: Nat, +xr: Cd.Ref, +d: Nat, +r: Cd.Out, +n: Re.Nums,
  p1: K.P2(InstrOk(Cd.Instr{Ma.Op.kind{}, xr, Cd.Packed(), 0, Cd.Far(Cd.Out.count(Cd.Load.put(xr, i, d, r)), Cd.Calc.put(Cd.Special.field(s0, i, xr), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(xr, i, d, r))))}, n),
           InstrWordsOk(Ex.Out.xs(Cd.Calc.put(Cd.Special.field(s0, i, xr), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(xr, i, d, r)))), n))) ->
  p2.RefWordsOk(xr, n, r):
  ((hx, _), hi1) = p1
  +cell = Cd.Load.put(xr, i, d, r)
  +hi2 = instr_words_ok.calc(Cd.Special.field(s0, i, xr), d, Cd.Go(Cd.Out.count(r), cell), n, hi1)
  +hi3 = K.p2.snd(InstrOk(Te.Instr.go(r, cell), n), InstrWordsOk.xs(cell, n),
    instr_words_ok.ins(cell, Te.Instr.go(r, cell), n, hi2))
  (hx, give.drop_both(Ma.Op.load{}, xr, Cd.Num(i), d, r, n, hi3))

def instr_words_ok.field_put(s: Nt.Special, +i: Nat, +xr: Cd.Ref, +d: Nat, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Field.put(s, i, xr, d, r)), n)) ->
  p2.RefWordsOk(xr, n, r):
  match s hi:
    case Nt.Special.none{} hi0: give.x_hr(Ma.Op.load{}, xr, Cd.Num(i), d, r, n, hi0)
    case Nt.Special.zero{} hi0:
      +cell = Cd.Load.put(xr, i, d, r)
      +q = Cd.Calc.put(Cd.Special.field(s, i, xr), d, Cd.Go(Cd.Out.count(r), cell))
      instr_words_ok.field_put.sp(s, i, xr, d, r, n,
        instr_words_ok.ins(q, Te.Instr.kind(xr, cell, q), n, hi0))
    case Nt.Special.succ{} hi0:
      +cell = Cd.Load.put(xr, i, d, r)
      +q = Cd.Calc.put(Cd.Special.field(s, i, xr), d, Cd.Go(Cd.Out.count(r), cell))
      instr_words_ok.field_put.sp(s, i, xr, d, r, n,
        instr_words_ok.ins(q, Te.Instr.kind(xr, cell, q), n, hi0))
    case Nt.Special.wnil{} hi0:
      +cell = Cd.Load.put(xr, i, d, r)
      +q = Cd.Calc.put(Cd.Special.field(s, i, xr), d, Cd.Go(Cd.Out.count(r), cell))
      instr_words_ok.field_put.sp(s, i, xr, d, r, n,
        instr_words_ok.ins(q, Te.Instr.kind(xr, cell, q), n, hi0))
    case Nt.Special.wcon{} hi0:
      +cell = Cd.Load.put(xr, i, d, r)
      +q = Cd.Calc.put(Cd.Special.field(s, i, xr), d, Cd.Go(Cd.Out.count(r), cell))
      instr_words_ok.field_put.sp(s, i, xr, d, r, n,
        instr_words_ok.ins(q, Te.Instr.kind(xr, cell, q), n, hi0))
    case Nt.Special.u32{} hi0:
      +cell = Cd.Load.put(xr, i, d, r)
      +q = Cd.Calc.put(Cd.Special.field(s, i, xr), d, Cd.Go(Cd.Out.count(r), cell))
      instr_words_ok.field_put.sp(s, i, xr, d, r, n,
        instr_words_ok.ins(q, Te.Instr.kind(xr, cell, q), n, hi0))

def instr_words_ok.op_calc(o: Nt.Op, +xr: Cd.Ref, +yr: Cd.Ref, +d: Nat, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Calc.put(Cd.Op.calc(o, xr, yr), d, r)), n)) ->
  K.P2(RefWordsOk(xr, n), K.P2(Bool.pick(Data, OpCodeUsesY(o), RefWordsOk(yr, n), Unit), InstrWordsOk(Ex.Out.xs(r), n))):
  match o hi:
    case Nt.Op.q1{} hi0: give.no_y(Ma.Op.tag{}, xr, Cd.Const(63, Wo.High(Wo.Kind.pair(Bk.Quan.Q1{}), 0)), d, r, n, hi0)
    case Nt.Op.succ{} hi0: give.no_y(Ma.Op.add{}, xr, Cd.Const(1, 0), d, r, n, hi0)
    case Nt.Op.cons{} hi0: instr_words_ok.give(Ma.Op.cons{}, xr, yr, d, r, n, hi0)
    case Nt.Op.snoc{} hi0: instr_words_ok.give(Ma.Op.snoc{}, xr, yr, d, r, n, hi0)
    case Nt.Op.to_u32{} hi0: give.no_y(Ma.Op.tag{}, xr, Cd.Const(0, Wo.High(Wo.Kind.u32(), 16)), d, r, n, hi0)
    case Nt.Op.label{} hi0: give.no_y(Ma.Op.label{}, xr, Cd.Ref.any{}, d, r, n, hi0)
    case Nt.Op.build{} hi0: instr_words_ok.give(Ma.Op.build{}, xr, yr, d, r, n, hi0)
    case Nt.Op.odd{} hi0: give.no_y(Ma.Op.odd{}, xr, Cd.Ref.any{}, d, r, n, hi0)
    case Nt.Op.data{} hi0: give.no_y(Ma.Op.tag{}, xr, Cd.Const(4294967279, 16), d, r, n, hi0)
    case Nt.Op.prim{p} hi0: {\{Nt.Prim.nat_add: hi02 => instr_words_ok.give(Ma.Op.nat_add{}, xr, yr, d, r, n, hi02); \{Nt.Prim.nat_sub: hi02 => instr_words_ok.give(Ma.Op.nat_sub{}, xr, yr, d, r, n, hi02); \{Nt.Prim.nat_mul: hi02 => instr_words_ok.give(Ma.Op.nat_mul{}, xr, yr, d, r, n, hi02); \{Nt.Prim.nat_double: hi02 => give.no_y(Ma.Op.nat_add{}, xr, xr, d, r, n, hi02); \{Nt.Prim.nat_pred: hi02 => give.no_y(Ma.Op.sub{}, xr, Cd.Const(1, 0), d, r, n, hi02); \{Nt.Prim.nat_div: hi02 => instr_words_ok.give(Ma.Op.div{}, xr, yr, d, r, n, hi02); \{Nt.Prim.nat_mod: hi02 => instr_words_ok.give(Ma.Op.mod{}, xr, yr, d, r, n, hi02); \{Nt.Prim.u32_add: hi02 => instr_words_ok.give(Ma.Op.add{}, xr, yr, d, r, n, hi02); \{Nt.Prim.u32_sub: hi02 => instr_words_ok.give(Ma.Op.sub{}, xr, yr, d, r, n, hi02); \{Nt.Prim.u32_mul: hi02 => instr_words_ok.give(Ma.Op.mul{}, xr, yr, d, r, n, hi02); \{Nt.Prim.u32_div: hi02 => instr_words_ok.give(Ma.Op.div{}, xr, yr, d, r, n, hi02); \{Nt.Prim.u32_mod: hi02 => instr_words_ok.give(Ma.Op.mod{}, xr, yr, d, r, n, hi02); \{Nt.Prim.u32_and: hi02 => instr_words_ok.give(Ma.Op.and{}, xr, yr, d, r, n, hi02); \{Nt.Prim.u32_or: hi02 => instr_words_ok.give(Ma.Op.or{}, xr, yr, d, r, n, hi02); \{Nt.Prim.u32_xor: hi02 => instr_words_ok.give(Ma.Op.xor{}, xr, yr, d, r, n, hi02); \{Nt.Prim.u32_not: hi02 => give.no_y(Ma.Op.xor{}, xr, Cd.Const(4294967295, 0), d, r, n, hi02); \{Nt.Prim.u32_inc: hi02 => give.no_y(Ma.Op.add{}, xr, Cd.Const(1, 0), d, r, n, hi02); \{Nt.Prim.u32_shl: hi02 => give.no_y(Ma.Op.shl{}, xr, Cd.Const(1, 0), d, r, n, hi02); \{Nt.Prim.u32_shr: hi02 => give.no_y(Ma.Op.shr{}, xr, Cd.Const(1, 0), d, r, n, hi02); \{Nt.Prim.u32_shln: hi02 => instr_words_ok.give(Ma.Op.shl{}, xr, yr, d, r, n, hi02); \{Nt.Prim.u32_shrn: hi02 => instr_words_ok.give(Ma.Op.shr{}, xr, yr, d, r, n, hi02); \{Nt.Prim.u32_to_nat: hi02 => give.no_y(Ma.Op.tag{}, xr, Cd.Const(0, Wo.High(Wo.Kind.nat(), 16)), d, r, n, hi02); \{Nt.Prim.u32_count: c => hi02 => give.no_y(Cd.Counts.op(c), xr, Cd.Const(0, Wo.High(Wo.Kind.nat(), 16)), d, r, n, hi02); \{Nt.Prim.u32_from_nat: hi02 => give.no_y(Ma.Op.tag{}, xr, Cd.Const(0, Wo.High(Wo.Kind.u32(), 16)), d, r, n, hi02); \{Nt.Prim.u32_fit: +m => hi02 => (+z = Cd.Const(0, Wo.High(Wo.Kind.word(m), 16)); +mask = Cd.Const(U32{Sd.Word.resize(m, 32n, Sd.Word.fill(m, True{}))}, 0); {\{Tuple: hx => hi1 => (hx, (Unit{}, give.drop_both(Ma.Op.tag{}, Cd.Ref.local{d}, Cd.Const(0, Wo.High(Wo.Kind.word(m), 16)), d, r, n, hi1))); \{}} : @p12: K.P2(RefWordsOk(xr, n), InstrWordsOk(Ex.Out.xs(Cd.Give(Ma.Op.tag{}, Cd.Ref.local{d}, Cd.Const(0, Wo.High(Wo.Kind.word(m), 16)), d, r)), n)) -> K.P2(RefWordsOk(xr, n), K.P2(Unit, InstrWordsOk(Ex.Out.xs(r), n)))}(give.x_hr(Ma.Op.and{}, xr, mask, d, Cd.Give(Ma.Op.tag{}, Cd.Ref.local{d}, z, d, r), n, hi02))); \{Nt.Prim.word_u32: _ => hi02 => give.no_y(Ma.Op.tag{}, xr, Cd.Const(0, Wo.High(Wo.Kind.u32(), 16)), d, r, n, hi02); \{Nt.Prim.word_nat: _ => hi02 => give.no_y(Ma.Op.tag{}, xr, Cd.Const(0, Wo.High(Wo.Kind.nat(), 16)), d, r, n, hi02); \{Nt.Prim.u32_word: hi02 => give.no_y(Ma.Op.tag{}, xr, Cd.Const(0, Wo.High(Wo.Kind.word(32n), 16)), d, r, n, hi02); \{Nt.Prim.word_tail: m => hi02 => give.no_y(Ma.Op.half{}, xr, Cd.Const(0, Wo.High(Wo.Kind.word(m), 16)), d, r, n, hi02); \{Nt.Prim.f32: f => hi02 => instr_words_ok.give(Ma.Op.flo{f}, xr, yr, d, r, n, hi02); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : @p2: Nt.Prim -> @hi2: InstrWordsOk(Ex.Out.xs(Cd.Calc.put(Cd.Prim.calc(p2, xr, yr), d, r)), n) -> K.P2(RefWordsOk(xr, n), K.P2(Bool.pick(Data, PrimCodeUsesY(p2), RefWordsOk(yr, n), Unit), InstrWordsOk(Ex.Out.xs(r), n)))}(p, hi0)
    case Nt.Op.move{} hi0: instr_words_ok.give(Ma.Op.with_low{}, xr, yr, d, r, n, hi0)
    case Nt.Op.adr{} hi0: give.no_y(Ma.Op.tag{}, xr, Cd.Const(0, 0), d, r, n, hi0)
    case Nt.Op.fwd{} hi0: give.no_y(Ma.Op.tag{}, xr, Cd.Const(0, Wo.High(Wo.Kind.fwd(), 0)), d, r, n, hi0)
    case Nt.Op.size{} hi0: instr_words_ok.give(Ma.Op.size{}, xr, yr, d, r, n, hi0)
    case Nt.Op.plus{} hi0: instr_words_ok.give(Ma.Op.plus{}, xr, yr, d, r, n, hi0)
    case Nt.Op.minus{} hi0: instr_words_ok.give(Ma.Op.minus{}, xr, yr, d, r, n, hi0)
    case Nt.Op.at{} hi0: instr_words_ok.give(Ma.Op.at{}, xr, yr, d, r, n, hi0)
    case Nt.Op.span{} hi0: instr_words_ok.give(Ma.Op.span{}, xr, yr, d, r, n, hi0)
    case Nt.Op.add{} hi0: instr_words_ok.give(Ma.Op.add{}, xr, yr, d, r, n, hi0)
    case Nt.Op.sub{} hi0: instr_words_ok.give(Ma.Op.sub{}, xr, yr, d, r, n, hi0)
    case Nt.Op.half{} hi0: give.no_y(Ma.Op.shr{}, xr, Cd.Const(1, 0), d, r, n, hi0)
    case Nt.Op.words{} hi0: give.no_y(Ma.Op.words{}, xr, Cd.Ref.any{}, d, r, n, hi0)
    case Nt.Op.slot{} hi0: instr_words_ok.give(Ma.Op.slot{}, xr, yr, d, r, n, hi0)
    case Nt.Op.left{} hi0: give.no_y(Ma.Op.left{}, xr, Cd.Ref.any{}, d, r, n, hi0)
    case Nt.Op.right{} hi0: give.no_y(Ma.Op.right{}, xr, Cd.Ref.any{}, d, r, n, hi0)
    case Nt.Op.from{} hi0: give.no_y(Ma.Op.from{}, xr, Cd.Ref.any{}, d, r, n, hi0)
    case Nt.Op.count{} hi0: give.no_y(Ma.Op.count{}, xr, Cd.Ref.any{}, d, r, n, hi0)
    case Nt.Op.arr{} hi0: instr_words_ok.give(Ma.Op.arr{}, xr, yr, d, r, n, hi0)
    case Nt.Op.num{} hi0: give.no_y(Ma.Op.tag{}, xr, Cd.Const(0, 0), d, r, n, hi0)
    case Nt.Op.mul{} hi0: instr_words_ok.give(Ma.Op.mul{}, xr, yr, d, r, n, hi0)
    case Nt.Op.u32_of_num{} hi0: give.no_y(Ma.Op.tag{}, xr, Cd.Const(0, Wo.High(Wo.Kind.u32(), 16)), d, r, n, hi0)
    case Nt.Op.share{} hi0: give.no_y(Ma.Op.keep{}, xr, Cd.Zero(), d, r, n, hi0)
    case Nt.Op.keep{} hi0: instr_words_ok.give(Ma.Op.keep{}, xr, yr, d, r, n, hi0)
    case Nt.Op.own{} hi0: instr_words_ok.give(Ma.Op.own{}, xr, yr, d, r, n, hi0)
    case Nt.Op.fresh{} hi0: give.no_y(Ma.Op.tag{}, xr, Cd.Const(4294967231, 64), d, r, n, hi0)

def load.ref.non_loc(b: Bool, x: Nt.Exp, +i: Nat, +rf: Cd.Ref, A: Data,
  ep: {Cd.Load.ref(b, x, i) == Some{rf} : Maybe<&2, Cd.Ref>},
  floc: @+j: Nat -> {x == Nt.Exp.loc{j} : Nt.Exp} -> A) -> A:
  match b x ep:
    case False{} _ e0: K.none.some(Cd.Ref, A, rf, e0)
    case True{} Nt.Exp.loc{j} _: floc(j)({==})
    case True{} Nt.Exp.imm{_} e0: K.none.some(Cd.Ref, A, rf, e0)
    case True{} Nt.Exp.reg{_} e0: K.none.some(Cd.Ref, A, rf, e0)
    case True{} Nt.Exp.load{_, _} e0: K.none.some(Cd.Ref, A, rf, e0)
    case True{} Nt.Exp.field{_, _, _} e0: K.none.some(Cd.Ref, A, rf, e0)
    case True{} Nt.Exp.byte{_, _} e0: K.none.some(Cd.Ref, A, rf, e0)
    case True{} Nt.Exp.op{_, _, _} e0: K.none.some(Cd.Ref, A, rf, e0)
    case True{} Nt.Exp.if{_, _, _, _, _} e0: K.none.some(Cd.Ref, A, rf, e0)

def scrub.place.exp_ok(+use: Bool, e: Nt.Exp, +ok: Bool, +t: Nat, +n: Re.Nums, +nv: Nat, +rf: Cd.Ref,
  ep: {Cd.Exp.place(e, ok) == Some{rf} : Maybe<&2, Cd.Ref>},
  hv: K.Yes(Nt.Exp.is_valid(e, nv)),
  hr: Bool.pick(Data, use, RefWordsOk(Cd.Exp.ref(e, ok, t), n), Unit)) -> Ex.ExpOk(ScrubUnused(use, e), n):
  match e ep hv hr:
    case Nt.Exp.loc{+i} _ _ _: By.bool(use, use2 => Ex.ExpOk(ScrubUnused(use2, Nt.Exp.loc{i}), n), Unit{}, Unit{})
    case Nt.Exp.reg{+i} _ _ _: By.bool(use, use3 => Ex.ExpOk(ScrubUnused(use3, Nt.Exp.reg{i}), n), Unit{}, Unit{})
    case Nt.Exp.imm{+w} _ +hv0 hr0: {\{True: href => wd.is_const.ok(w, n, hv0, href); \{False: _ => ({==}, Unit{}); \{}}} : @use5: Bool -> @hr02: Bool.pick(Data, use5, RefWordsOk(Cd.Wd.ref(w), n), Unit) -> Ex.ExpOk(ScrubUnused(use5, Nt.Exp.imm{w}), n)}(use, hr0)
    case Nt.Exp.load{+x, +i} ep0 _ _:
      load.ref.non_loc(ok && Nat.is_lt(i, 1000n), x, i, rf, Ex.ExpOk(ScrubUnused(use, e), n), ep0,
        +j => ex => (%Equal.sym(Nt.Exp, x, Nt.Exp.loc{j}, ex) : Ex.ExpOk(ScrubUnused(use, Nt.Exp.load{_, i}), n); By.bool(use, use4 => Ex.ExpOk(ScrubUnused(use4, Nt.Exp.load{Nt.Exp.loc{j}, i}), n), Unit{}, Unit{})))
    case Nt.Exp.field{k0, x0, i0} e0 _ _: K.none.some(Cd.Ref, Ex.ExpOk(ScrubUnused(use, Nt.Exp.field{k0, x0, i0}), n), rf, e0)
    case Nt.Exp.byte{x0, y0} e0 _ _: K.none.some(Cd.Ref, Ex.ExpOk(ScrubUnused(use, Nt.Exp.byte{x0, y0}), n), rf, e0)
    case Nt.Exp.op{o0, x0, y0} e0 _ _: K.none.some(Cd.Ref, Ex.ExpOk(ScrubUnused(use, Nt.Exp.op{o0, x0, y0}), n), rf, e0)
    case Nt.Exp.if{o0, x0, y0, a0, b0} e0 _ _: K.none.some(Cd.Ref, Ex.ExpOk(ScrubUnused(use, Nt.Exp.if{o0, x0, y0, a0, b0}), n), rf, e0)

def scrub.unused.none_eq.other(use: Bool, +e: Nt.Exp, h: {ScrubUnused(False{}, e) == ScrubExp(e) : Nt.Exp}) ->
  {ScrubUnused(use, e) == ScrubExp(e) : Nt.Exp}:
  match use:
    case True{}: {==}
    case False{}: h

def scrub.need.cps(A: Data, mp: Maybe<&2, Cd.Ref>, +use: Bool, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, +n: Re.Nums, +nv: Nat,
  +ep: {Cd.Exp.place(e, ok) == mp : Maybe<&2, Cd.Ref>},
  +hv: K.Yes(Nt.Exp.is_valid(e, nv)),
  hi: InstrWordsOk(Ex.Out.xs(Cd.Exp.need(e, ok, t, r)), n),
  fput: InstrWordsOk(Ex.Out.xs(Cd.Exp.put(e, t, t, r)), n) -> p2.ExpOk(e, n, r),
  fr: InstrWordsOk(Ex.Out.xs(r), n) -> K.P2(Bool.pick(Data, use, RefWordsOk(Cd.Exp.ref(e, ok, t), n), Unit), A)) ->
  K.P2(Ex.ExpOk(ScrubUnused(use, e), n), A):
  match mp ep:
    case Some{+rf} +ep0:
      -t1 = Bool.pick(Data, use, RefWordsOk(Cd.Exp.ref(e, ok, t), n), Unit)
      +hi_r : InstrWordsOk(Ex.Out.xs(r), n) =
        (%ep0 : InstrWordsOk(Ex.Out.xs(Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), r, Cd.Exp.put(e, t, t, r))), n); hi)
      +p = fr(hi_r)
      +href = K.p2.fst(t1, A, p)
      +a = K.p2.snd(t1, A, p)
      (scrub.place.exp_ok(use, e, ok, t, n, nv, rf, ep0, hv, href), a)
    case None{} +ep0:
      +hi_p : InstrWordsOk(Ex.Out.xs(Cd.Exp.put(e, t, t, r)), n) =
        (%ep0 : InstrWordsOk(Ex.Out.xs(Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), r, Cd.Exp.put(e, t, t, r))), n); hi)
      +p1 = fput(hi_p)
      +he = K.p2.fst(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n), p1)
      +hi_r = K.p2.snd(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n), p1)
      +a = K.p2.snd(Bool.pick(Data, use, RefWordsOk(Cd.Exp.ref(e, ok, t), n), Unit), A, fr(hi_r))
      ((%Equal.sym(Nt.Exp, ScrubUnused(use, e), ScrubExp(e), {\{Nt.Exp.imm: +w => e0 => K.none.some(Cd.Ref, {ScrubUnused(use, Nt.Exp.imm{w}) == ScrubExp(Nt.Exp.imm{w}) : Nt.Exp}, Cd.Wd.ref(w), Equal.sym(Maybe<&2, Cd.Ref>, Some{Cd.Wd.ref(w)}, None{}, e0)); \{Nt.Exp.loc: i => _ => scrub.unused.none_eq.other(use, Nt.Exp.loc{i}, {==}); \{Nt.Exp.reg: i => _ => scrub.unused.none_eq.other(use, Nt.Exp.reg{i}, {==}); \{Nt.Exp.load: x => i => _ => scrub.unused.none_eq.other(use, Nt.Exp.load{x, i}, {==}); \{Nt.Exp.field: k => x => i => _ => scrub.unused.none_eq.other(use, Nt.Exp.field{k, x, i}, {==}); \{Nt.Exp.byte: x => y => _ => scrub.unused.none_eq.other(use, Nt.Exp.byte{x, y}, {==}); \{Nt.Exp.op: o => x => y => _ => scrub.unused.none_eq.other(use, Nt.Exp.op{o, x, y}, {==}); \{Nt.Exp.if: o => x => y => a2 => b => _ => scrub.unused.none_eq.other(use, Nt.Exp.if{o, x, y, a2, b}, {==}); \{}}}}}}}}} : @e2: Nt.Exp -> @ep2: {Cd.Exp.place(e2, ok) == None{} : Maybe<&2, Cd.Ref>} -> {ScrubUnused(use, e2) == ScrubExp(e2) : Nt.Exp}}(e, ep0)) : Ex.ExpOk(_, n); he), a)

def swap_x_y(A: Data, B: Data, C: Data, p: K.P2(A, K.P2(B, C))) -> K.P2(B, K.P2(A, C)):
  (a, (b, c)) = p
  (b, (a, c))

def assoc_l_p2(A: Data, B: Data, C: Data, p: K.P2(A, K.P2(B, C))) -> K.P2(K.P2(A, B), C):
  (a, (b, c)) = p
  ((a, b), c)

def scrub.exp.ok(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out, +n: Re.Nums, +nv: Nat,
  +hb: Ln.Bools(Ex.Nums.ls(n)),
  +hv: K.Yes(Nt.Exp.is_valid(e, nv)),
  hi: InstrWordsOk(Ex.Out.xs(Cd.Exp.put(e, d, t, r)), n)) ->
  K.P2(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n)):
  match e hv hi:
    case Nt.Exp.loc{+i} _ hi0: (Unit{}, give.drop_both(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r, n, hi0))
    case Nt.Exp.imm{+w} +hv0 hi0: {\{Tuple: hx => hr2 => (wd.is_const.ok(w, n, hv0, hx), hr2); \{}} : @p2: K.P2(RefWordsOk(Cd.Wd.ref(w), n), InstrWordsOk(Ex.Out.xs(r), n)) -> K.P2(Re.Ok(n, w), InstrWordsOk(Ex.Out.xs(r), n))}(give.x_hr(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r, n, hi0))
    case Nt.Exp.reg{+i} _ hi0: (Unit{}, give.drop_both(Ma.Op.move{}, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, Cd.Ref.any{}, d, r, n, hi0))
    case Nt.Exp.load{+x, +i} +hv0 hi0:
      {\{Some: rf => +ep0 => (+hi_m : InstrWordsOk(Ex.Out.xs(Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r)), n) = (%ep0 : InstrWordsOk(Ex.Out.xs(Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r), Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r), Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r))))), n); hi0); +hr = give.drop_both(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r, n, hi_m); (scrub.place.exp_ok(True{}, Nt.Exp.load{x, i}, True{}, t, n, nv, rf, ep0, hv0, K.p2.fst(RefWordsOk(Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), n), InstrWordsOk(Ex.Out.xs(r), n), give.x_hr(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r, n, hi_m))), hr)); \{None: ep0 => (+hi_n : InstrWordsOk(Ex.Out.xs(Cd.Exp.need(x, False{}, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r))), n) = (%Ex.load.need.eq(Cd.Exp.place(x, False{}), x, i, d, t, r, {==}) : InstrWordsOk(Ex.Out.xs(_), n); %ep0 : InstrWordsOk(Ex.Out.xs(Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r), Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r), Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r))))), n); hi0); scrub.need.cps(InstrWordsOk(Ex.Out.xs(r), n), Cd.Exp.place(x, False{}), True{}, x, False{}, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r), n, nv, {==}, hv0, hi_n, hi_p2 => scrub.exp.ok(x, t, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r), n, nv, hb, hv0, hi_p2), hi_l => give.x_hr(Ma.Op.load{}, Cd.Exp.ref(x, False{}, t), Cd.Num(i), d, r, n, hi_l))); \{}}} : @mp2: Maybe<&2, Cd.Ref> -> @+ep2: {Cd.Exp.place(Nt.Exp.load{x, i}, True{}) == mp2 : Maybe<&2, Cd.Ref>} -> K.P2(Ex.ExpOk(ScrubExp(x), n), InstrWordsOk(Ex.Out.xs(r), n))}(Cd.Exp.place(e, True{}), {==})
    case Nt.Exp.field{+k, +x, +i} +hv0 hi0:
      +o = Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r)
      scrub.need.cps(InstrWordsOk(Ex.Out.xs(r), n), Cd.Exp.place(x, False{}), True{}, x, False{}, t, o, n, nv, {==}, hv0, hi0,
        hi_p => scrub.exp.ok(x, t, t, o, n, nv, hb, hv0, hi_p),
        hi_f => instr_words_ok.field_put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r, n, hi_f))
    case Nt.Exp.byte{+x, +y} +hv0 hi0:
      +hvx = K.and.l(Nt.Exp.is_valid(x, nv), Nt.Exp.is_valid(y, nv), hv0)
      +hvy = K.and.r(Nt.Exp.is_valid(x, nv), Nt.Exp.is_valid(y, nv), hv0)
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +o = Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)
      +p = Cd.Exp.need(y, ok, u, o)
      assoc_l_p2(Ex.ExpOk(ScrubExp(x), n), Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n),
        scrub.need.cps(K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n)),
          Cd.Exp.place(x, True{}), True{}, x, True{}, t, p, n, nv, {==}, hvx, hi0,
          hi_p => scrub.exp.ok(x, t, t, p, n, nv, hb, hvx, hi_p),
          hi_y =>
            swap_x_y(Ex.ExpOk(ScrubExp(y), n), RefWordsOk(Cd.Exp.ref(x, True{}, t), n), InstrWordsOk(Ex.Out.xs(r), n),
              scrub.need.cps(K.P2(RefWordsOk(Cd.Exp.ref(x, True{}, t), n), InstrWordsOk(Ex.Out.xs(r), n)),
                Cd.Exp.place(y, ok), True{}, y, ok, u, o, n, nv, {==}, hvy, hi_y,
                hi_yp => scrub.exp.ok(y, u, u, o, n, nv, hb, hvy, hi_yp),
                hi_b => swap_x_y(RefWordsOk(Cd.Exp.ref(x, True{}, t), n), RefWordsOk(Cd.Exp.ref(y, ok, u), n), InstrWordsOk(Ex.Out.xs(r), n),
                  instr_words_ok.give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r, n, hi_b))))))
    case Nt.Exp.op{+o, +x, +y} +hv0 hi0:
      +hv1 = K.and.l(Nt.Op.is_valid(o) && Nt.Exp.is_valid(x, nv), Nt.Exp.is_valid(y, nv), hv0)
      +hvx = K.and.r(Nt.Op.is_valid(o), Nt.Exp.is_valid(x, nv), hv1)
      +hvy = K.and.r(Nt.Op.is_valid(o) && Nt.Exp.is_valid(x, nv), Nt.Exp.is_valid(y, nv), hv0)
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +q = Cd.Calc.put(Cd.Op.calc(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r)
      +p = Cd.Exp.need(y, ok, u, q)
      assoc_l_p2(Ex.ExpOk(ScrubExp(x), n), Ex.ExpOk(ScrubUnused(OpCodeUsesY(o), y), n), InstrWordsOk(Ex.Out.xs(r), n),
        scrub.need.cps(K.P2(Ex.ExpOk(ScrubUnused(OpCodeUsesY(o), y), n), InstrWordsOk(Ex.Out.xs(r), n)),
          Cd.Exp.place(x, True{}), True{}, x, True{}, t, p, n, nv, {==}, hvx, hi0,
          hi_p => scrub.exp.ok(x, t, t, p, n, nv, hb, hvx, hi_p),
          hi_y =>
            swap_x_y(Ex.ExpOk(ScrubUnused(OpCodeUsesY(o), y), n), RefWordsOk(Cd.Exp.ref(x, True{}, t), n), InstrWordsOk(Ex.Out.xs(r), n),
              scrub.need.cps(K.P2(RefWordsOk(Cd.Exp.ref(x, True{}, t), n), InstrWordsOk(Ex.Out.xs(r), n)),
                Cd.Exp.place(y, ok), OpCodeUsesY(o), y, ok, u, q, n, nv, {==}, hvy, hi_y,
                hi_yp => scrub.exp.ok(y, u, u, q, n, nv, hb, hvy, hi_yp),
                hi_c => swap_x_y(RefWordsOk(Cd.Exp.ref(x, True{}, t), n), Bool.pick(Data, OpCodeUsesY(o), RefWordsOk(Cd.Exp.ref(y, ok, u), n), Unit), InstrWordsOk(Ex.Out.xs(r), n),
                  instr_words_ok.op_calc(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r, n, hi_c))))))
    case Nt.Exp.if{+o, +x, +y, +a, +b} +hv0 hi0:
      +hv1 = K.and.l(((Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, nv)) && Nt.Exp.is_valid(y, nv)) && Nt.Exp.is_valid(a, nv), Nt.Exp.is_valid(b, nv), hv0)
      +hvb = K.and.r(((Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, nv)) && Nt.Exp.is_valid(y, nv)) && Nt.Exp.is_valid(a, nv), Nt.Exp.is_valid(b, nv), hv0)
      +hv2 = K.and.l((Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, nv)) && Nt.Exp.is_valid(y, nv), Nt.Exp.is_valid(a, nv), hv1)
      +hva = K.and.r((Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, nv)) && Nt.Exp.is_valid(y, nv), Nt.Exp.is_valid(a, nv), hv1)
      +hv3 = K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, nv), Nt.Exp.is_valid(y, nv), hv2)
      +hvy = K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, nv), Nt.Exp.is_valid(y, nv), hv2)
      +hvx = K.and.r(Nt.Test.is_valid(o), Nt.Exp.is_valid(x, nv), hv3)
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +m0 = Cd.Exp.put(b, d, t, r)
      +g0 = Cd.Go(Cd.Out.count(r), m0)
      +h0 = Cd.Exp.put(a, d, t, g0)
      +q = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0)
      +p = Cd.Exp.need(y, ok, u, q)
      {\{Tuple: a2 => \{Tuple: b2 => \{Tuple: c => \{Tuple: d2 => \{Tuple: e2 => f => ((c, (a2, (b2, (d2, e2)))), f); \{}}; \{}}; \{}}; \{}}; \{}} : @p3: K.P2(Ex.ExpOk(ScrubExp(x), n), K.P2(Ex.ExpOk(ScrubUnused(TestCodeUsesY(o), y), n), K.P2(Ex.TestOk(ScrubTest(o), n), K.P2(Ex.ExpOk(ScrubExp(a), n), K.P2(Ex.ExpOk(ScrubExp(b), n), InstrWordsOk(Ex.Out.xs(r), n)))))) -> K.P2(K.P2(Ex.TestOk(ScrubTest(o), n), K.P2(Ex.ExpOk(ScrubExp(x), n), K.P2(Ex.ExpOk(ScrubUnused(TestCodeUsesY(o), y), n), K.P2(Ex.ExpOk(ScrubExp(a), n), Ex.ExpOk(ScrubExp(b), n))))), InstrWordsOk(Ex.Out.xs(r), n))}(scrub.need.cps(K.P2(Ex.ExpOk(ScrubUnused(TestCodeUsesY(o), y), n), K.P2(Ex.TestOk(ScrubTest(o), n), K.P2(Ex.ExpOk(ScrubExp(a), n), K.P2(Ex.ExpOk(ScrubExp(b), n), InstrWordsOk(Ex.Out.xs(r), n))))), Cd.Exp.place(x, True{}), True{}, x, True{}, t, p, n, nv, {==}, hvx, hi0, hi_p => scrub.exp.ok(x, t, t, p, n, nv, hb, hvx, hi_p), hi_y => swap_x_y(Ex.ExpOk(ScrubUnused(TestCodeUsesY(o), y), n), RefWordsOk(Cd.Exp.ref(x, True{}, t), n), K.P2(Ex.TestOk(ScrubTest(o), n), K.P2(Ex.ExpOk(ScrubExp(a), n), K.P2(Ex.ExpOk(ScrubExp(b), n), InstrWordsOk(Ex.Out.xs(r), n)))), scrub.need.cps(K.P2(RefWordsOk(Cd.Exp.ref(x, True{}, t), n), K.P2(Ex.TestOk(ScrubTest(o), n), K.P2(Ex.ExpOk(ScrubExp(a), n), K.P2(Ex.ExpOk(ScrubExp(b), n), InstrWordsOk(Ex.Out.xs(r), n))))), Cd.Exp.place(y, ok), TestCodeUsesY(o), y, ok, u, q, n, nv, {==}, hvy, hi_y, hi_yp => scrub.exp.ok(y, u, u, q, n, nv, hb, hvy, hi_yp), hi_st => {\{Tuple: ht0 => \{Tuple: hx0 => \{Tuple: hy0 => hi_a2 => (+m02 = Cd.Exp.put(b, d, t, r); +g02 = Cd.Go(Cd.Out.count(r), m02); +ra = scrub.exp.ok(a, d, t, g0, n, nv, hb, hva, hi_a2); +ha0 = K.p2.fst(Ex.ExpOk(ScrubExp(a), n), InstrWordsOk(Ex.Out.xs(g02), n), ra); +hi_g = K.p2.snd(Ex.ExpOk(ScrubExp(a), n), InstrWordsOk(Ex.Out.xs(g02), n), ra); +hi_b2 = K.p2.snd(InstrOk(Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(r), m02)}, n), InstrWordsOk(Ex.Out.xs(m02), n), instr_words_ok.ins(m02, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(r), m02)}, n, hi_g)); +rb = scrub.exp.ok(b, d, t, r, n, nv, hb, hvb, hi_b2); (hy0, (hx0, (ht0, (ha0, rb))))); \{}}; \{}}; \{}} : @pt2: K.P2(Ex.TestOk(ScrubTest(o), n), K.P2(RefWordsOk(Cd.Exp.ref(x, True{}, t), n), K.P2(Bool.pick(Data, TestCodeUsesY(o), RefWordsOk(Cd.Exp.ref(y, ok, u), n), Unit), InstrWordsOk(Ex.Out.xs(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), n)))) -> K.P2(Bool.pick(Data, TestCodeUsesY(o), RefWordsOk(Cd.Exp.ref(y, ok, u), n), Unit), K.P2(RefWordsOk(Cd.Exp.ref(x, True{}, t), n), K.P2(Ex.TestOk(ScrubTest(o), n), K.P2(Ex.ExpOk(ScrubExp(a), n), K.P2(Ex.ExpOk(ScrubExp(b), n), InstrWordsOk(Ex.Out.xs(r), n))))))}(scrub.test.ok(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), Cd.Out.count(h0), Cd.Out.count(m0), h0, n, hb, hi_st))))))

def scrub.need.ok(A: Data, +use: Bool, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, +n: Re.Nums, +nv: Nat,
  +hb: Ln.Bools(Ex.Nums.ls(n)),
  +hv: K.Yes(Nt.Exp.is_valid(e, nv)),
  hi: InstrWordsOk(Ex.Out.xs(Cd.Exp.need(e, ok, t, r)), n),
  fr: InstrWordsOk(Ex.Out.xs(r), n) -> K.P2(Bool.pick(Data, use, RefWordsOk(Cd.Exp.ref(e, ok, t), n), Unit), A)) ->
  K.P2(Ex.ExpOk(ScrubUnused(use, e), n), A):
  scrub.need.cps(A, Cd.Exp.place(e, ok), use, e, ok, t, r, n, nv, {==}, hv, hi,
    hi_p => scrub.exp.ok(e, t, t, r, n, nv, hb, hv, hi_p), fr)

# Clean top-level expression runners: no ScrubExp or Ex.ExpOk needed by callers!
def inv.all_count_ok(+n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m)) ->
  K.P2(AllCountOk(vs), K.P2(AllCountOk(ws), AllCountOk(gs))):
  (_, (_, ((hgs, (hws, _)), (hvs, _)))) = hi
  (words.all_count_ok(vs, n, m, 0, Fr.fp.of2(cs, top, bank), hvs),
   (words.all_count_ok(ws, n, m, 1, 0n, hws),
    words.all_count_ok(gs, n, m, 0, 8n, hgs)))

def exp.need.of_code(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +nv: Nat,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t),
  +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(e, ok, t, r)), top),
  +hsp: Fr.le.of2(cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)),
  +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: K.Yes(Nt.Exp.is_valid(e, nv)),
  +hok: Ex.ExpOk(ScrubExp(e), n),
  +ev: {Nt.Exp.run(e, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(e, ok, t, r)), n, m, pc, kc),
  +at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, mgs, mxs, mqs)) ->
  Ex.NeedRes(e, ok, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, Ex.Exp.budget(e), c, m, pc, acc, mgs, mxs, mqs, most):
  +se = ScrubExp(e)
  -t1 = Cd.Exp.need(se, ok, t, r)
  +en = scrub.exp.need(e, ok, t, r)
  +ac = inv.all_count_ok(n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, m, hi)
  +ac_vs = K.p2.fst(AllCountOk(vs), K.P2(AllCountOk(ws), AllCountOk(gs)), ac)
  +ac_wg = K.p2.snd(AllCountOk(vs), K.P2(AllCountOk(ws), AllCountOk(gs)), ac)
  +ac_ws = K.p2.fst(AllCountOk(ws), AllCountOk(gs), ac_wg)
  +ac_gs = K.p2.snd(AllCountOk(ws), AllCountOk(gs), ac_wg)
  +sr = scrub.exp.run(e, vs, ws, gs, pg, nv, w, ac_vs, ac_ws, ac_gs, hv, ev)
  +ev_s = K.p2.fst({Nt.Exp.run(se, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, K.Yes(Cn.Few(w)), sr)
  +htop_s : Li.Le(Ex.Out.top(t1), top) = (%Equal.sym(Cd.Out, t1, Cd.Exp.need(e, ok, t, r), en) : Li.Le(Ex.Out.top(_), top); htop_o)
  +hb_s : Bl.Block(Ex.Out.xs(t1), n, m, pc, kc) = (%Equal.sym(Cd.Out, t1, Cd.Exp.need(e, ok, t, r), en) : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb)
  {\{Tuple: +k => \{Tuple: +m1 => \{Tuple: +kc1 => \{Tuple: +el => \{Tuple: +eh => \{Tuple: hk => \{Tuple: s3 => \{Tuple: s1 => \{Tuple: sr0 => \{Tuple: kb => \{Tuple: hi1 => \{Tuple: rew => \{Tuple: rm => \{Tuple: rb => \{Tuple: na => \{Tuple: hlv => \{Tuple: htu => \{Tuple: hut => \{Tuple: htr => \{Tuple: hbr => at1 => (+se2 = ScrubExp(e); +en2 = scrub.exp.need(e, ok, t, r); +er = scrub.exp.ref(e, ok, t); +eu = scrub.exp.next(e, ok, t); +eb = scrub.exp.budget(e); +sp = List.length(&2, Fr.Saved, cs); +fp = Fr.Fp(sp, top, bank); (k, (m1, (kc1, (el, (eh, ((%eb : L.Le(k, _); hk), (s3, (s1, (sr0, (kb, (hi1, (rew, ((%er : Ex.RefMatch(_, n, m1, fp, el, eh); rm), ((%er : Ex.RefBound(_, Cd.Exp.next(e, ok, t)); %eu : Ex.RefBound(Cd.Exp.ref(se2, ok, t), _); rb), ((%er : Ex.NotAny(_); na), ((%er : Bool.pick(Data, ok, Unit, K.Yes(Cd.Ref.leaves(_))); hlv), ((%eu : Li.Le(t, _); htu), ((%eu : Li.Le(_, top); hut), (htr, ((%en2 : Bl.Block(Ex.Out.xs(r), n, m1, Ex.JumpTarget(pc, Cd.Out.count(_), Cd.Out.count(r)), kc1); hbr), (%en2 : Aw.At(Md.Steps(k, c, most), m1, Ex.JumpTarget(pc, Cd.Out.count(_), Cd.Out.count(r)), U32.from_nat(fp), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, mgs, mxs, mqs); at1)))))))))))))))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @res2: Ex.NeedRes(ScrubExp(e), ok, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, Ex.Exp.budget(ScrubExp(e)), c, m, pc, acc, mgs, mxs, mqs, most) -> Ex.NeedRes(e, ok, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, Ex.Exp.budget(e), c, m, pc, acc, mgs, mxs, mqs, most)}(Ew.exp.need.real(se, ok, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, c, m, pc, kc, acc, mgs, mxs, mqs, most, nv, hgs, hvs_t, ht_top, htop_s, hsp, hbool, hu, scrub.exp.valid(e, nv, hv), hok, ev_s, hi, hb_s, at))

def ref_val.of_match(r: Cd.Ref, +n: Re.Nums, +top: Nat, +sp: Nat, +bank: Bool,
  +lo: U32, +hi: U32, +m: Mm.Buffers,
  +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, 16n),
  +rb: Ex.RefBound(r, top), +rm: Ex.RefMatch(r, n, m, Fr.Fp(sp, top, bank), lo, hi), +na: Ex.NotAny(r)) ->
  Ct.RefVal(r, n, lo, hi, m, Fr.Fp(sp, top, bank)):
  match r rb rm na:
    case Cd.Ref.local{+j} +hj hh _:
      +fp = Fr.Fp(sp, top, bank)
      +hlt : Li.Le(1n+Nat.add(j, fp), Fr.Frame.end(top)) =
        (%K.add.comm(fp, j) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, j, hsp, hj))
      +hf31 = Fr.room.fits(m, top, Nat.add(j, fp), hr, hlt)
      +hge6 = Li.le([j, fp], [Li.F{Li.C{64n}, Li.V{1n}}], Li.C{6n}, Li.P{Li.V{0n}, Li.V{1n}}, (Fr.fp.ge64(sp, top, bank), {==}))
      (hf31, (hge6, hh))
    case Cd.Ref.const{_, _} _ hh _:
      hh
    case Cd.Ref.cell{+j, +k} +hj Tuple{+p, Tuple{+hlt1000, Tuple{hp, htwo}}} _:
      +fp = Fr.Fp(sp, top, bank)
      +hlt : Li.Le(1n+Nat.add(j, fp), Fr.Frame.end(top)) =
        (%K.add.comm(fp, j) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, j, hsp, hj))
      +hf31 = Fr.room.fits(m, top, Nat.add(j, fp), hr, hlt)
      +hge6 = Li.le([j, fp], [Li.F{Li.C{64n}, Li.V{1n}}], Li.C{6n}, Li.P{Li.V{0n}, Li.V{1n}}, (Fr.fp.ge64(sp, top, bank), {==}))
      +hfk = N.fits.le(20n, k, 1000n, Li.le([k], [Li.F{Li.P{Li.C{1n}, Li.V{0n}}, Li.C{1000n}}], Li.V{0n}, Li.C{1000n}, (K.lt.le(k, 1000n, hlt1000), {==})), {==})
      (p, (hf31, (hge6, (hfk, (hp, htwo)))))
    case Cd.Ref.reg{+ridx} _ Tuple{+k, Tuple{+eridx, Tuple{+hk, hh}}} _:
      -t3 = Gr.U(Nat.add(8n, k))
      -t2 = U32.to_nat(ridx)
      -t1 = U32.add(8, U32.from_nat(k))
      +et : {t2 == Nat.add(k, 8n) : Nat} =
        (%Equal.sym(U32, ridx, t1, eridx) : {U32.to_nat(_) == Nat.add(k, 8n) : Nat}; (+e1 : {t1 == t3 : U32} = (%Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.add(8, _) == t3 : U32}; Equal.sym(U32, t3, U32.add(Gr.U(8n), Gr.U(k)), Gr.nat(8n, k))); +e2 : {U32.to_nat(t1) == Nat.add(8n, k) : Nat} = (%Equal.sym(U32, t1, U32.from_nat(Nat.add(8n, k)), (%Equal.sym(U32, U32.from_nat(Nat.add(8n, k)), t3, N.u32.from(Nat.add(8n, k))) : {t1 == _ : U32}; e1)) : {U32.to_nat(_) == Nat.add(8n, k) : Nat}; U321.to.from(Nat.add(8n, k), N.fits.le(32n, Nat.add(8n, k), 16n, Li.le([k], [Li.f.P13()], Li.P{Li.C{8n}, Li.V{0n}}, Li.C{16n}, (hk, {==})), {==}))); (%K.add.comm(8n, k) : {U32.to_nat(t1) == _ : Nat}; e2)))
      +hf31 : K.Yes(N.fits(31n, t2)) =
        (%Equal.sym(Nat, t2, Nat.add(k, 8n), et) : K.Yes(N.fits(31n, _));
         N.fits.le(31n, Nat.add(k, 8n), 16n, Li.le([k], [Li.f.P13()], Li.P{Li.V{0n}, Li.C{8n}}, Li.C{16n}, (hk, {==})), {==}))
      +hge6 : Li.Le(6n, t2) =
        (%Equal.sym(Nat, t2, Nat.add(k, 8n), et) : Li.Le(6n, _);
         Li.le([k], [], Li.C{6n}, Li.P{Li.V{0n}, Li.C{8n}}, {==}))
      +hh2 : W.Holds(m, 0, St.At(t2), lo, hi) =
        (%Equal.sym(Nat, t2, Nat.add(k, 8n), et) : W.Holds(m, 0, St.At(_), lo, hi); hh)
      (hf31, (hge6, hh2))
    case Cd.Ref.any{} _ _ e:
      Empty.absurd(Ct.RefVal(r, n, lo, hi, m, Fr.Fp(sp, top, bank)), e)

def ref_holds.of_match(+r: Cd.Ref, +n: Re.Nums, +top: Nat, +sp: Nat, +bank: Bool,
  +w: Nt.Wd, +lo: U32, +hi: U32, +m: Mm.Buffers,
  +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, 16n),
  +rb: Ex.RefBound(r, top), rw: Re.Is(n, w, lo, hi), +rm: Ex.RefMatch(r, n, m, Fr.Fp(sp, top, bank), lo, hi), +na: Ex.NotAny(r)) ->
  Ct.RefHolds(r, n, w, m, Fr.Fp(sp, top, bank)):
  (lo, (hi, (rw, ref_val.of_match(r, n, top, sp, bank, lo, hi, m, hr, hsp, rb, rm, na))))

def ref_bound.mono(r: Cd.Ref, +b1: Nat, +b2: Nat, +hle: Li.Le(b1, b2), h: Ex.RefBound(r, b1)) -> Ex.RefBound(r, b2):
  match r h:
    case Cd.Ref.local{i} h0: K.le.trans(1n+i, b1, b2, h0, hle)
    case Cd.Ref.cell{j, _} h0: K.le.trans(1n+j, b1, b2, h0, hle)
    case Cd.Ref.const{_, _} _: Unit{}
    case Cd.Ref.reg{_} _: Unit{}
    case Cd.Ref.any{} _: Unit{}

def noncell.of_leaves(r: Cd.Ref, h: K.Yes(Cd.Ref.leaves(r))) -> Ct.NonCell(r):
  match r h:
    case Cd.Ref.local{_} _: Unit{}
    case Cd.Ref.const{_, _} _: Unit{}
    case Cd.Ref.reg{_} _: Unit{}
    case Cd.Ref.any{} _: Unit{}
    case Cd.Ref.cell{_, _} hf: K.ff(Empty, hf)

def words.keep_below.go(ws: List<&2, Nt.Wd>, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +base: Nat, +off: Nat, +lim: Nat,
  +hle: Li.Le(Nat.add(off, List.length(&2, Nt.Wd, ws)), lim),
  +kb: Ex.KeepBelow(lim, m, m2, base), hw: St.Words(ws, n, m, 0, Nat.add(off, base))) ->
  St.Words(ws, n, m2, 0, Nat.add(off, base)):
  match ws hle hw:
    case Nil{} _ _: Unit{}
    case Con{_, +rest} +hle0 Tuple{Tuple{+lo, Tuple{+hi, Tuple{rw, hh}}}, hrest}:
      +ho_lt = Li.le([off, List.length(&2, Nt.Wd, rest), lim], [Li.F{Li.p.P(), Li.V{2n}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.V{2n}, (hle0, {==}))
      +hh2 = Ex.holds.same_slot(m, m2, 0, Nat.add(off, base), lo, hi, Ex.keep.below.at(lim, off, m, m2, base, ho_lt, kb), hh)
      +hrest1 : St.Words(rest, n, m, 0, Nat.add(1n+off, base)) =
        (%Equal.sym(Nat, 1n+Nat.add(off, base), Nat.add(1n+off, base), {==}) : St.Words(rest, n, m, 0, _); hrest)
      +hle1 = Li.le([off, List.length(&2, Nt.Wd, rest), lim], [Li.F{Li.p.P(), Li.V{2n}}], Li.p.P2(), Li.V{2n}, (hle0, {==}))
      ((lo, (hi, (rw, hh2))), words.keep_below.go(rest, n, m, m2, base, 1n+off, lim, hle1, kb, hrest1))

def words.keep_below(+ws: List<&2, Nt.Wd>, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +base: Nat, +lim: Nat,
  +hle: Li.Le(List.length(&2, Nt.Wd, ws), lim), +kb: Ex.KeepBelow(lim, m, m2, base), hw: St.Words(ws, n, m, 0, base)) ->
  St.Words(ws, n, m2, 0, base):
  words.keep_below.go(ws, n, m, m2, base, 0n, lim, hle, kb, hw)

def words.same_mem.alt(+ws: List<&2, Nt.Wd>, +n: Re.Nums, +sp: Nat, +top: Nat, +bank: Bool,
  +m: Mm.Buffers, +m2: Mm.Buffers,
  +hle: Li.Le(List.length(&2, Nt.Wd, ws), top), +sm: Ex.SameMem(sp, top, bank, m, m2),
  hw: St.Words(ws, n, m, 0, Fr.Alt(sp, top, bank))) ->
  St.Words(ws, n, m2, 0, Fr.Alt(sp, top, bank)):
  words.keep_below(ws, n, m, m2, Fr.Alt(sp, top, bank), top, hle, Ex.same_mem.alt(sp, top, bank, m, m2, sm), hw)

def words.same_mem.next(+ws: List<&2, Nt.Wd>, +n: Re.Nums, +sp: Nat, +top: Nat, +bank: Bool,
  +m: Mm.Buffers, +m2: Mm.Buffers,
  +hsp: Li.Le(2n+sp, 16n), +hle: Li.Le(List.length(&2, Nt.Wd, ws), top), +sm: Ex.SameMem(sp, top, bank, m, m2),
  hw: St.Words(ws, n, m, 0, Fr.Base(1n+sp, top))) ->
  St.Words(ws, n, m2, 0, Fr.Base(1n+sp, top)):
  +hlt : K.Yes(Nat.is_lt(1n+sp, 16n)) = K.le.lt(1n+sp, 16n, hsp)
  +kn : Ex.KeepBelow(top, m, m2, Fr.Base(1n+sp, top)) =
    (%hlt : Ex.KeepBelow(Bool.pick(Nat, _, top, 0n), m, m2, Fr.Base(1n+sp, top)); Ex.same_mem.next(sp, top, bank, m, m2, sm))
  words.keep_below(ws, n, m, m2, Fr.Base(1n+sp, top), top, hle, kn, hw)

def fits20.of_limit(+i: Nat, +hle: Li.Le(i, Nt.Fun.limit())) -> K.Yes(N.fits(20n, i)):
  N.fits.le(20n, i, 32768n, hle, {==})

def save.fits31(+sp: Nat, +hsp: Li.Le(1n+sp, 16n)) -> K.Yes(N.fits(31n, Nat.add(32n, sp))):
  N.fits.le(31n, Nat.add(32n, sp), 48n,
    Li.le([sp], [Li.f.V()], Li.P{Li.C{32n}, Li.V{0n}}, Li.C{48n}, (hsp, {==})), {==})

# 4b. Bounded Same125 single-step control primitives
# --------------------------------------------------

def ArgStep5(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs2: List<&2, Nt.Wd>, -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 =>
    K.P2(L.Le(k, 2n),
      K.P2(Bl.Same3(m, m3),
        K.P2(Ct.Same125(m, m3),
          K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m3),
            K.P2(St.Words(acc_vs2, n, m3, 0, Fr.Alt(sp, top, bank)),
              Aw.At(Md.Steps(k, c, most), m3, U32.add(pc, 4), Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs))))))>>

def JumpStep5(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +callee_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, -c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(1n, k),
      K.P2(L.Le(k, 2n),
        K.P2(Bl.Same3(m, m2),
          K.P2(Ct.Same125(m, m2),
            K.P2(Sp.Inv(n, top, two, s, callee_vs, cs, Bool.not(bank), m2),
              Aw.At(Md.Steps(k, c, most), m2, U32.add(place, 1), U32.from_nat(Fr.Fp(sp, top, Bool.not(bank))), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs))))))>>

def CallArgStep5(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs2: List<&2, Nt.Wd>, -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 =>
    K.P2(L.Le(k, 2n),
      K.P2(Bl.Same3(m, m3),
        K.P2(Ct.Same125(m, m3),
          K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m3),
            K.P2(St.Words(acc_vs2, n, m3, 0, Fr.Base(1n+sp, top)),
              Aw.At(Md.Steps(k, c, most), m3, U32.add(pc, 4), Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs))))))>>

def CallStep5(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +callee_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +d: Nat, -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(1n, k),
      K.P2(L.Le(k, 2n),
        K.P2(Bl.Same3(m, m2),
          K.P2(Ct.Same125(m, m2),
            K.P2(F.At(m2, 3, U32.add(pc, 3), U32.from_nat(d)),
              K.P2(Sp.Inv(n, top, two, s, callee_vs, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, m2),
                Aw.At(Md.Steps(k, c, most), m2, U32.add(place, 1), U32.from_nat(Fr.Fp(1n+sp, top, False{})), U32.from_nat(Fr.Alt(1n+sp, top, False{})), U32.from_nat(1n+sp), two, acc, gs, xs, qs)))))))>>

def RetStep5(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs2_out: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank2: Bool,
  +pc2: U32, -c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  +sp_prev = Fr.length.of2(rest_cs)
  +two = U32.from_nat(Nat.double(top))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 =>
    K.P2(L.Le(k, 2n),
      K.P2(Bl.Same3(m, m3),
        K.P2(Ct.Same125(m, m3),
          K.P2(Sp.Inv(n, top, two, s, vs2_out, rest_cs, bank2, m3),
            Aw.At(Md.Steps(k, c, most), m3, U32.add(pc2, 4), Fr.of6.of2(sp_prev, top, bank2), Fr.of4.of2(sp_prev, top, bank2), U32.from_nat(sp_prev), two, acc, gs, xs, qs)))))>>

def r5.eq.low(+m: Mm.Buffers, +m2: Mm.Buffers, r5: Ov.Reads(m, 0, 5, 0), r5_2: Ov.Reads(m2, 0, 5, 0)) ->
  {Me.Read(m2, 0, 5) == Me.Read(m, 0, 5) : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.Read(m, 0, 5), Some{0}, r5) : {Me.Read(m2, 0, 5) == _ : Maybe<&2, U32>}
  r5_2

# 4b.1 arg.step5 (51)
def arg.step5.put(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +wx: Nt.Wd, +xl: U32, +xh: U32, +ee: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s125: Ct.Same125(m, m2),
  +hgs: St.le.regs(s),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs),
  +hacc: Li.Le(1n+Te.length.of2(acc_vs), top),
  +hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt.of2(cs, top, bank)),
  rwx: Re.Is(n, wx, xl, xh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m2, pc, Fr.of9.of2(cs, top, bank), 51, ee, Te.from_nat.of6(acc_vs), xl, xh, yl, yh)>>,
  can: W.Can.two(m2, 0, St.At(Nat.add(Fr.Alt.of2(cs, top, bank), Te.length.of2(acc_vs))), xl, xh)) ->
  ArgStep5(n, top, two, s, vs, cs, bank, Nt.Wds.snoc(acc_vs, wx), c, m, pc, acc, gs, xs, qs, most):
  (+yl, (+yh, ins)) = hins
  (+m3, +hp) = can
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +i = Te.length.of2(acc_vs)
  +hr2 = Ct.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hp_pl : {T.Puts(m2, 0, S.Place.of2(alt, i), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%St.at.place(alt, i) : {T.Puts(m2, 0, _, xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
  +hp_snoc : W.Put(m2, 0, St.At(Nat.add(i, alt)), xl, xh, m3) = (%K.add.comm(alt, i) : W.Put(m2, 0, St.At(_), xl, xh, m3); hp)
  +hf_k : N.Yes.fits3(alt, i) = Fr.room.fits(m2, top, Nat.add(alt, i), hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc))
  +hf_kc : N.Yes.fits3(i, alt) = (%K.add.comm(alt, i) : K.Yes(N.fits(31n, _)); hf_k)
  +s125_3 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(alt, i), xl, xh, m3, hp, hf_k, Ct.ge6.add.r(alt, i, Ct.alt.ge6(sp, top, bank))))
  +at3 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m3, b, ts, gs, xs, qs, most, up,
    D.one(51, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, U32.from_nat(i), xl, xh, yl, yh, m2, False{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), xl, xh, U32.from_nat(alt), m2, m3,
      ins, run => left => pa => pb => ok => u => w => fs => fe => fm => (u, (w, {==})), ({==}, {==}), hp_pl))
  (1n+k, (m3, (hk,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m2, 0, St.At(Nat.add(alt, i)), xl, xh, m3, hp, {==}), s3),
     (s125_3,
      (Wr.inv.put.alt(n, top, two, s, vs, cs, bank, m2, m3, i, xl, xh, hp, hsp, hgs, hvs, hacc, hi2),
       (St.words.put.snoc(acc_vs, m2, 0, xl, xh, m3, n, wx, alt, hp_snoc, hf_kc, rwx, hwords2),
        %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step.Steps(k, c, most), Sp.steps.succ(k, c, most)) :
          Aw.At(_, m3, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, gs, xs, qs);
        at3)))))))

def arg_two.step5.put1(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s125: Ct.Same125(m, m2),
  +hgs: St.le.regs(s),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs),
  +hacc: Li.Le(2n+Te.length.of2(acc_vs), top),
  +hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt.of2(cs, top, bank)),
  rwx: Re.Is(n, wx, xl, xh), rwy: Re.Is(n, wy, yl, yh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, ee => S.Ins(m2, pc, Fr.of9.of2(cs, top, bank), 52, ee, Te.from_nat.of6(acc_vs), xl, xh, yl, yh)>,
  can1: W.Can.two(m2, 0, St.At(Nat.add(Fr.Alt.of2(cs, top, bank), Te.length.of2(acc_vs))), xl, xh)) ->
  ArgStep5(n, top, two, s, vs, cs, bank, Te.snoc.snoc(acc_vs, wx, wy), c, m, pc, acc, gs, xs, qs, most):
  (+ee, ins) = hins
  (+m3, +hp1) = can1
  +sp = List.length(&2, Fr.Saved, cs)
  +alt = Fr.Alt(sp, top, bank)
  +i = Te.length.of2(acc_vs)
  +hacc1 = Li.le([i, top], [Li.f.C()], Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}, (hacc, {==}))
  +hr2 = Ct.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hp1_pl : {T.Puts(m2, 0, S.Place.of2(alt, i), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%St.at.place(alt, i) : {T.Puts(m2, 0, _, xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp1)
  +hp1_snoc : W.Put(m2, 0, St.At(Nat.add(i, alt)), xl, xh, m3) = (%K.add.comm(alt, i) : W.Put(m2, 0, St.At(_), xl, xh, m3); hp1)
  +hf_k1 : N.Yes.fits3(alt, i) = Fr.room.fits(m2, top, Nat.add(alt, i), hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc1))
  +hf_k1c : N.Yes.fits3(i, alt) = (%K.add.comm(alt, i) : K.Yes(N.fits(31n, _)); hf_k1)
  +hi3 = Wr.inv.put.alt(n, top, two, s, vs, cs, bank, m2, m3, i, xl, xh, hp1, hsp, hgs, hvs, hacc1, hi2)
  +t4 = Ct.inv.room(n, top, two, s, vs, cs, bank, m3, hi3)
  +hwords3 = St.words.put.snoc(acc_vs, m2, 0, xl, xh, m3, n, wx, alt, hp1_snoc, hf_k1c, rwx, hwords2)
  +s3_2 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m2, 0, St.At(Nat.add(alt, i)), xl, xh, m3, hp1, {==}), s3)
  +s125_2 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(alt, i), xl, xh, m3, hp1, hf_k1, Ct.ge6.add.r(alt, i, Ct.alt.ge6(sp, top, bank))))
  +hr3 = t4
  {\{Tuple: +m4 => +hp2 => (+sp2 = List.length(&2, Fr.Saved, cs); +fp = Fr.Fp(sp2, top, bank); +alt2 = Fr.Alt(sp2, top, bank); -t1 = Nat.add(Te.length.of3(acc_vs, wx), alt2); +i2 = Te.length.of2(acc_vs); -t3 = U32.add(S.Place.of2(alt2, i2), 2); +t2 = St.At(Nat.add(alt2, 1n+i2)); +hr32 = t4; +eaddr2 : {t3 == t2 : U32} = (%St.at.place(alt2, i2) : {U32.add(_, 2) == t2 : U32}; %Equal.sym(Nat, Nat.add(alt2, 1n+i2), 1n+Nat.add(alt2, i2), K.add.succ(alt2, i2)) : {U32.add(St.At(Nat.add(alt2, i2)), 2) == St.At(_) : U32}; Ct.at.add2(Nat.add(alt2, i2))); +hp2_pl : {T.Puts(m3, 0, t3, yl, yh) == Some{m4} : Maybe<&2, Mm.Buffers>} = (%Equal.sym(U32, t3, t2, eaddr2) : {T.Puts(m3, 0, _, yl, yh) == Some{m4} : Maybe<&2, Mm.Buffers>}; hp2); +elen1 : {t1 == Nat.add(alt2, 1n+i2) : Nat} = (%Equal.sym(Nat, Te.length.of3(acc_vs, wx), 1n+i2, Ct.snoc.len(acc_vs, wx)) : {Nat.add(_, alt2) == Nat.add(alt2, 1n+i2) : Nat}; K.add.comm(1n+i2, alt2)); +hp2_snoc : W.Put(m3, 0, St.At(t1), yl, yh, m4) = (%Equal.sym(Nat, t1, Nat.add(alt2, 1n+i2), elen1) : W.Put(m3, 0, St.At(_), yl, yh, m4); hp2); +hf_k2 : K.Yes(N.fits(31n, Nat.add(alt2, 1n+i2))) = Fr.room.fits(m3, top, Nat.add(alt2, 1n+i2), hr32, Wr.alt.lt.end(sp2, top, bank, 1n+i2, hsp, hacc)); +hf_k2c : K.Yes(N.fits(31n, t1)) = (%Equal.sym(Nat, t1, Nat.add(alt2, 1n+i2), elen1) : K.Yes(N.fits(31n, _)); hf_k2); +s125_4 = Ct.same125.trans(m, m3, m4, s125_2, Ct.same125.put(m3, Nat.add(alt2, 1n+i2), yl, yh, m4, hp2, hf_k2, Ct.ge6.add.r(alt2, 1n+i2, Ct.alt.ge6(sp2, top, bank)))); +at4 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt2), U32.from_nat(sp2), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt2), U32.from_nat(sp2), acc, m4, b, ts, gs, xs, qs, most, up, D.both(52, two, pc, U32.from_nat(fp), U32.from_nat(alt2), U32.from_nat(sp2), acc, ee, U32.from_nat(i2), xl, xh, yl, yh, m2, False{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt2), U32.from_nat(sp2), acc, U32.from_nat(i2), xl, xh, U32.from_nat(alt2), m2, m3, m4, ins, run => left => pa => pb => ok => u => w => fs => fe => fm => (u, (w, {==})), ({==}, {==}), hp1_pl, hp2_pl, Ct.add2.add1(S.Place.of2(alt2, i2)))); (1n+k, (m4, (hk, (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m4, 3), Mm.Buffers.at(m3, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m3, 0, t2, yl, yh, m4, hp2, {==}), s3_2), (s125_4, (Wr.inv.put.alt(n, top, two, s, vs, cs, bank, m3, m4, 1n+i2, yl, yh, hp2, hsp, hgs, hvs, hacc, hi3), (St.words.put.snoc(Nt.Wds.snoc(acc_vs, wx), m3, 0, yl, yh, m4, n, wy, alt2, hp2_snoc, hf_k2c, rwy, hwords3), %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step.Steps(k, c, most), Sp.steps.succ(k, c, most)) : Aw.At(_, m4, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt2), U32.from_nat(sp2), two, acc, gs, xs, qs); at4)))))))); \{}} : @can22: W.Can.two(m3, 0, St.At(Nat.add(Fr.Alt.of2(cs, top, bank), 1n+Te.length.of2(acc_vs))), yl, yh) -> ArgStep5(n, top, two, s, vs, cs, bank, Te.snoc.snoc(acc_vs, wx, wy), c, m, pc, acc, gs, xs, qs, most)}(Fr.room.can(m3, top, Nat.add(alt, 1n+i), yl, yh, hr3, Wr.alt.lt.end(sp, top, bank, 1n+i, hsp, hacc)))

def jump_one.step5.put(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +wx: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s125: Ct.Same125(m, m2),
  +hgs: St.le.regs(s),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs),
  +hacc: Li.Le(1n+Te.length.of2(acc_vs), top),
  +hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt.of2(cs, top, bank)),
  rwx: Re.Is(n, wx, xl, xh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m2, pc, Fr.of9.of2(cs, top, bank), 63, Te.from_nat.of6(acc_vs), Re.Number(n, f), xl, xh, yl, yh)>>,
  can: W.Can.two(m2, 0, St.At(Nat.add(Fr.Alt.of2(cs, top, bank), Te.length.of2(acc_vs))), xl, xh)) ->
  JumpStep5(n, top, two, s, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+yl, (+yh, ins)) = hins
  (+m3, +hp) = can
  -t1 = Md.Step.Steps(k, c, most)
  +sp = List.length(&2, Fr.Saved, cs)
  -t2 = U32.from_nat(Fr.Alt(sp, top, Bool.not(bank)))
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +i = Te.length.of2(acc_vs)
  +place = Re.Number(n, f)
  +hr2 = Ct.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hp_pl : {T.Puts(m2, 0, S.Place.of2(alt, i), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%St.at.place(alt, i) : {T.Puts(m2, 0, _, xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
  +hp_snoc : W.Put(m2, 0, St.At(Nat.add(i, alt)), xl, xh, m3) = (%K.add.comm(alt, i) : W.Put(m2, 0, St.At(_), xl, xh, m3); hp)
  +hf_k : N.Yes.fits3(alt, i) = Fr.room.fits(m2, top, Nat.add(alt, i), hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc))
  +hf_kc : N.Yes.fits3(i, alt) = (%K.add.comm(alt, i) : K.Yes(N.fits(31n, _)); hf_k)
  +hi3 = Wr.inv.put.alt(n, top, two, s, vs, cs, bank, m2, m3, i, xl, xh, hp, hsp, hgs, hvs, hacc, hi2)
  +hwords3 = St.words.put.snoc(acc_vs, m2, 0, xl, xh, m3, n, wx, alt, hp_snoc, hf_kc, rwx, hwords2)
  +s125_3 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(alt, i), xl, xh, m3, hp, hf_k, Ct.ge6.add.r(alt, i, Ct.alt.ge6(sp, top, bank))))
  +at3 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, m3, b, ts, gs, xs, qs, most, up,
    D.one(63, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), place, xl, xh, yl, yh, m2, False{}, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, U32.from_nat(i), xl, xh, U32.from_nat(alt), m2, m3,
      ins, run => left => pa => pb => ok => u => w => fs => fe => fm => (u, (w, {==})), ({==}, {==}), hp_pl))
  (1n+k, (m3, (Li.le([k], [], Li.C{1n}, Li.P{Li.C{1n}, Li.V{0n}}, {==}), (hk,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m2, 0, St.At(Nat.add(alt, i)), xl, xh, m3, hp, {==}), s3),
     (s125_3,
      (Ct.inv.swap(n, top, two, s, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, m3, hi3, hwords3),
       %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), t1, Sp.steps.succ(k, c, most)) :
         Aw.At(_, m3, U32.add(place, 1), U32.from_nat(Fr.Fp(sp, top, Bool.not(bank))), t2, U32.from_nat(sp), two, acc, gs, xs, qs);
       %Ct.fp.swap(sp, top, bank) :
         Aw.At(t1, m3, U32.add(place, 1), U32.from_nat(_), t2, U32.from_nat(sp), two, acc, gs, xs, qs);
       %Ct.alt.swap(sp, top, bank) :
         Aw.At(t1, m3, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(_), U32.from_nat(sp), two, acc, gs, xs, qs);
       at3)))))))

def jump_one.step5(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Cd.Ref, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.le.regs(s),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs),
  +hacc: Li.Le(1n+Te.length.of2(acc_vs), top),
  +hfi: K.Yes(N.fits(20n, Te.length.of2(acc_vs))),
  +hx_nc: Ct.NonCell(x),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt.of2(cs, top, bank)),
  hx: Ct.RefHolds(x, n, wx, m, Fr.fp.of2(cs, top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.jump_one{}, x, Cd.Ref.any{}, Te.from_nat.of6(acc_vs), f}, rest}, n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs, xs, qs)) ->
  JumpStep5(n, top, two, s, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +htop = Li.le([Te.length.of2(acc_vs), top], [Li.f.P()], Li.C{1n}, Li.V{1n}, (hacc, {==}))
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  {\{Tuple: +xl => \{Tuple: +xh => \{Tuple: rwx => hxv0 => \{Tuple: k => \{Tuple: +m2 => \{Tuple: +ws => \{Tuple: left => \{Tuple: b => \{Tuple: ts => \{Tuple: hk => \{Tuple: +lw => \{Tuple: calm2 => \{Tuple: r5_2 => up => (+sp2 = List.length(&2, Fr.Saved, cs); +fp = Fr.Fp(sp2, top, bank); +alt = Fr.Alt(sp2, top, bank); +i = Te.length.of2(acc_vs); +s3 = Bl.same3.low(ws, m, m2, lw); +s125 = Ct.same125.low(ws, m, m2, lw, r5.eq.low(m, m2, r5, r5_2)); +hacc_le = Li.le([i, top], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hacc, {==})); +hr3 = Ct.inv.room(n, top, two, s, vs, cs, bank, m, hi); +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi); +hr2 = Ct.inv.room(n, top, two, s, vs, cs, bank, m2, hi2); +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, alt, lw, Ct.alt.ge6(sp2, top, bank), Ct.alt.fits(m, sp2, top, bank, acc_vs, hr3, hsp, hacc_le), hwords); +hxv = Ct.ref.val.low(x, ws, n, xl, xh, m, m2, fp, lw, hxv0); +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.jump_one{}, x, Cd.Ref.any{}, U32.from_nat(i), f}, rest}, n, m, m2, pc, kc, s3, hb); +at2 = U32.sub(kc, pc); -t1 = U32.or(U32.from_nat(i), De.Mode.e(Cd.Ref.mode(x, at2))); +ex = Ct.mode.e.noncell(x, at2, hx_nc); +ee_eq : {t1 == U32.from_nat(i) : U32} = (%Equal.sym(U32, De.Mode.e(Cd.Ref.mode(x, at2)), 0, ex) : {U32.or(U32.from_nat(i), _) == U32.from_nat(i) : U32}; Zhalf.u32.or.zero(U32.from_nat(i))); +he0 : K.Yes(N.fits(20n, U32.to_nat(t1))) = (%Equal.sym(U32, t1, U32.from_nat(i), ee_eq) : K.Yes(N.fits(20n, U32.to_nat(_))); Ct.fits20.from_nat(i, hfi)); +hins0 = Ct.block.ins.x(Ma.Op.jump_one{}, x, U32.from_nat(i), f, rest, n, m2, pc, kc, fp, xl, xh, he0, j => +k0 => eq => Ct.noncell.absurd({t1 == U32.from_nat(k0) : U32}, x, j, k0, hx_nc, eq), hxv, hb2); +hins : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 63, U32.from_nat(i), Re.Number(n, f), xl, xh, yl, yh)>> = (%ee_eq : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 63, _, Re.Number(n, f), xl, xh, yl, yh)>>; hins0); jump_one.step5.put(n, top, two, s, vs, acc_vs, cs, bank, f, wx, xl, xh, c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most, hk, s3, s125, hgs, hvs, hsp, hacc, hi2, hwords2, rwx, up, hins, Fr.room.can(m2, top, Nat.add(alt, i), xl, xh, hr2, Wr.alt.lt.end(sp2, top, bank, i, hsp, hacc)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @hx2: Ct.RefHolds(x, n, wx, m, Fr.fp.of2(cs, top, bank)) -> @wk2: Hs.Woke5(c, m, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, gs, xs, qs, most) -> JumpStep5(n, top, two, s, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most)}(hx, Hs.wake5(c, m, pc, Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, r5, nz, at))

def jump_two.step5.put1(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s125: Ct.Same125(m, m2),
  +hgs: St.le.regs(s),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs),
  +hacc: Li.Le(2n+Te.length.of2(acc_vs), top),
  +hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt.of2(cs, top, bank)),
  rwx: Re.Is(n, wx, xl, xh), rwy: Re.Is(n, wy, yl, yh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  ins: S.Ins(m2, pc, Fr.of9.of2(cs, top, bank), 64, Te.from_nat.of6(acc_vs), Re.Number(n, f), xl, xh, yl, yh),
  can1: W.Can.two(m2, 0, St.At(Nat.add(Fr.Alt.of2(cs, top, bank), Te.length.of2(acc_vs))), xl, xh)) ->
  JumpStep5(n, top, two, s, Te.snoc.snoc(acc_vs, wx, wy), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+m3, +hp1) = can1
  -t5 = Md.Step.Steps(k, c, most)
  +sp = List.length(&2, Fr.Saved, cs)
  +alt = Fr.Alt(sp, top, bank)
  +i = Te.length.of2(acc_vs)
  +hacc1 = Li.le([i, top], [Li.f.C()], Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}, (hacc, {==}))
  +hr2 = Ct.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hp1_pl : {T.Puts(m2, 0, S.Place.of2(alt, i), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%St.at.place(alt, i) : {T.Puts(m2, 0, _, xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp1)
  +hp1_snoc : W.Put(m2, 0, St.At(Nat.add(i, alt)), xl, xh, m3) = (%K.add.comm(alt, i) : W.Put(m2, 0, St.At(_), xl, xh, m3); hp1)
  +hf_k1 : N.Yes.fits3(alt, i) = Fr.room.fits(m2, top, Nat.add(alt, i), hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc1))
  +hf_k1c : N.Yes.fits3(i, alt) = (%K.add.comm(alt, i) : K.Yes(N.fits(31n, _)); hf_k1)
  +hi3 = Wr.inv.put.alt(n, top, two, s, vs, cs, bank, m2, m3, i, xl, xh, hp1, hsp, hgs, hvs, hacc1, hi2)
  +t4 = Ct.inv.room(n, top, two, s, vs, cs, bank, m3, hi3)
  +hwords3 = St.words.put.snoc(acc_vs, m2, 0, xl, xh, m3, n, wx, alt, hp1_snoc, hf_k1c, rwx, hwords2)
  +s3_2 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m2, 0, St.At(Nat.add(alt, i)), xl, xh, m3, hp1, {==}), s3)
  +s125_2 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(alt, i), xl, xh, m3, hp1, hf_k1, Ct.ge6.add.r(alt, i, Ct.alt.ge6(sp, top, bank))))
  +hr3 = t4
  {\{Tuple: +m4 => +hp2 => (+sp2 = List.length(&2, Fr.Saved, cs); -t6 = U32.from_nat(Fr.Alt(sp2, top, Bool.not(bank))); +fp = Fr.Fp(sp2, top, bank); +alt2 = Fr.Alt(sp2, top, bank); -t1 = Nat.add(Te.length.of3(acc_vs, wx), alt2); +i2 = Te.length.of2(acc_vs); -t3 = U32.add(S.Place.of2(alt2, i2), 2); +t2 = St.At(Nat.add(alt2, 1n+i2)); +place = Re.Number(n, f); +hr32 = t4; +eaddr2 : {t3 == t2 : U32} = (%St.at.place(alt2, i2) : {U32.add(_, 2) == t2 : U32}; %Equal.sym(Nat, Nat.add(alt2, 1n+i2), 1n+Nat.add(alt2, i2), K.add.succ(alt2, i2)) : {U32.add(St.At(Nat.add(alt2, i2)), 2) == St.At(_) : U32}; Ct.at.add2(Nat.add(alt2, i2))); +hp2_pl : {T.Puts(m3, 0, t3, yl, yh) == Some{m4} : Maybe<&2, Mm.Buffers>} = (%Equal.sym(U32, t3, t2, eaddr2) : {T.Puts(m3, 0, _, yl, yh) == Some{m4} : Maybe<&2, Mm.Buffers>}; hp2); +elen1 : {t1 == Nat.add(alt2, 1n+i2) : Nat} = (%Equal.sym(Nat, Te.length.of3(acc_vs, wx), 1n+i2, Ct.snoc.len(acc_vs, wx)) : {Nat.add(_, alt2) == Nat.add(alt2, 1n+i2) : Nat}; K.add.comm(1n+i2, alt2)); +hp2_snoc : W.Put(m3, 0, St.At(t1), yl, yh, m4) = (%Equal.sym(Nat, t1, Nat.add(alt2, 1n+i2), elen1) : W.Put(m3, 0, St.At(_), yl, yh, m4); hp2); +hf_k2 : K.Yes(N.fits(31n, Nat.add(alt2, 1n+i2))) = Fr.room.fits(m3, top, Nat.add(alt2, 1n+i2), hr32, Wr.alt.lt.end(sp2, top, bank, 1n+i2, hsp, hacc)); +hf_k2c : K.Yes(N.fits(31n, t1)) = (%Equal.sym(Nat, t1, Nat.add(alt2, 1n+i2), elen1) : K.Yes(N.fits(31n, _)); hf_k2); +hi4 = Wr.inv.put.alt(n, top, two, s, vs, cs, bank, m3, m4, 1n+i2, yl, yh, hp2, hsp, hgs, hvs, hacc, hi3); +hwords4 = St.words.put.snoc(Nt.Wds.snoc(acc_vs, wx), m3, 0, yl, yh, m4, n, wy, alt2, hp2_snoc, hf_k2c, rwy, hwords3); +s125_4 = Ct.same125.trans(m, m3, m4, s125_2, Ct.same125.put(m3, Nat.add(alt2, 1n+i2), yl, yh, m4, hp2, hf_k2, Ct.ge6.add.r(alt2, 1n+i2, Ct.alt.ge6(sp2, top, bank)))); +at4 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt2), U32.from_nat(sp2), acc, m2, U32.add(place, 1), U32.from_nat(alt2), U32.from_nat(fp), U32.from_nat(sp2), acc, m4, b, ts, gs, xs, qs, most, up, D.both(64, two, pc, U32.from_nat(fp), U32.from_nat(alt2), U32.from_nat(sp2), acc, U32.from_nat(i2), place, xl, xh, yl, yh, m2, False{}, U32.add(place, 1), U32.from_nat(alt2), U32.from_nat(fp), U32.from_nat(sp2), acc, U32.from_nat(i2), xl, xh, U32.from_nat(alt2), m2, m3, m4, ins, run => left => pa => pb => ok => u => w => fs => fe => fm => (u, (w, {==})), ({==}, {==}), hp1_pl, hp2_pl, Ct.add2.add1(S.Place.of2(alt2, i2)))); (1n+k, (m4, (Li.le([k], [], Li.C{1n}, Li.P{Li.C{1n}, Li.V{0n}}, {==}), (hk, (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m4, 3), Mm.Buffers.at(m3, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m3, 0, t2, yl, yh, m4, hp2, {==}), s3_2), (s125_4, (Ct.inv.swap(n, top, two, s, vs, Te.snoc.snoc(acc_vs, wx, wy), cs, bank, m4, hi4, hwords4), %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), t5, Sp.steps.succ(k, c, most)) : Aw.At(_, m4, U32.add(place, 1), U32.from_nat(Fr.Fp(sp2, top, Bool.not(bank))), t6, U32.from_nat(sp2), two, acc, gs, xs, qs); %Ct.fp.swap(sp2, top, bank) : Aw.At(t5, m4, U32.add(place, 1), U32.from_nat(_), t6, U32.from_nat(sp2), two, acc, gs, xs, qs); %Ct.alt.swap(sp2, top, bank) : Aw.At(t5, m4, U32.add(place, 1), U32.from_nat(alt2), U32.from_nat(_), U32.from_nat(sp2), two, acc, gs, xs, qs); at4)))))))); \{}} : @can22: W.Can.two(m3, 0, St.At(Nat.add(Fr.Alt.of2(cs, top, bank), 1n+Te.length.of2(acc_vs))), yl, yh) -> JumpStep5(n, top, two, s, Te.snoc.snoc(acc_vs, wx, wy), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most)}(Fr.room.can(m3, top, Nat.add(alt, 1n+i), yl, yh, hr3, Wr.alt.lt.end(sp, top, bank, 1n+i, hsp, hacc)))

def goto.step5(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hgs: St.le.regs(s),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(Te.length.of2(acc_vs), top),
  +hsp: Fr.le.of2(cs),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt.of2(cs, top, bank)),
  hg: Ct.RefVal(g, n, place, gh, m, Fr.fp.of2(cs, top, bank)),
  hat: F.At(m, 3, place, arity),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto{}, g, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs, xs, qs)) ->
  JumpStep5(n, top, two, s, acc_vs, cs, bank, place, c, m, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  -t2 = JumpStep5(n, top, two, s, acc_vs, cs, bank, place, c, m, acc, gs, xs, qs, most)
  +sp = List.length(&2, Fr.Saved, cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  {\{Tuple: +k => (-t3 = Md.Step.Steps(k, c, most); \{Tuple: +m2 => \{Tuple: +ws => \{Tuple: left => \{Tuple: b => \{Tuple: ts => \{Tuple: hk => \{Tuple: +lw => \{Tuple: calm2 => \{Tuple: r5_2 => up => (+sp3 = List.length(&2, Fr.Saved, cs); +fp = Fr.Fp(sp3, top, bank); +alt = Fr.Alt(sp3, top, bank); +s3 = Bl.same3.low(ws, m, m2, lw); +s125 = Ct.same125.low(ws, m, m2, lw, r5.eq.low(m, m2, r5, r5_2)); +hr2 = Ct.inv.room(n, top, two, s, vs, cs, bank, m, hi); +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi); +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, alt, lw, Ct.alt.ge6(sp3, top, bank), Ct.alt.fits(m, sp3, top, bank, acc_vs, hr2, hsp, hacc), hwords); +hg2 = Ct.ref.val.low(g, ws, n, place, gh, m, m2, fp, lw, hg); +hat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, place), Me.Read(m, 3, place), Some{arity}, Bl.same3.read(m, m2, place, s3), hat); +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.goto{}, g, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, rest}, n, m, m2, pc, kc, s3, hb); +at3 = U32.sub(kc, pc); +t1 = De.or.mode(g, at3); +ee_eq = Zhalf.u32.zero.or(De.Mode.e(Cd.Ref.mode(g, at3))); +he0 : K.Yes(N.fits(20n, U32.to_nat(t1))) = (%Equal.sym(U32, t1, De.Mode.e(Cd.Ref.mode(g, at3)), ee_eq) : K.Yes(N.fits(20n, U32.to_nat(_))); Ct.cell.fits20(g, at3, n, place, gh, m2, fp, hg2)); +hins0 = Ct.block.ins.x(Ma.Op.goto{}, g, 0, Cd.Word32.k{arity}, rest, n, m2, pc, kc, fp, place, gh, he0, j => k0 => eq => (%eq : {t1 == De.Mode.e(Cd.Ref.mode(_, at3)) : U32}; ee_eq), hg2, hb2); +en = Ex.number.k(n, arity); +hins : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 65, t1, arity, place, gh, yl, yh)>> = (%en : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 65, t1, _, place, gh, yl, yh)>>; hins0); {\{Tuple: +yl2 => \{Tuple: +yh2 => ins => (+sp2 = List.length(&2, Fr.Saved, cs); -t4 = U32.from_nat(Fr.Alt(sp2, top, Bool.not(bank))); +fp2 = Fr.Fp(sp2, top, bank); +alt2 = Fr.Alt(sp2, top, bank); +at2 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp2), U32.from_nat(alt2), U32.from_nat(sp2), acc, m2, U32.add(place, 1), U32.from_nat(alt2), U32.from_nat(fp2), U32.from_nat(sp2), acc, m2, b, ts, gs, xs, qs, most, up, D.none(65, two, pc, U32.from_nat(fp2), U32.from_nat(alt2), U32.from_nat(sp2), acc, t1, arity, place, gh, yl2, yh2, m2, False{}, U32.add(place, 1), U32.from_nat(alt2), U32.from_nat(fp2), U32.from_nat(sp2), acc, t1, yl2, yh2, U32.from_nat(alt2), m2, ins, +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w, Run.if.yes(e0 => {e0 == Some{Me.St{[Te3.pick.of2(run), left, pc, U32.add(place, 1), U32.from_nat(alt2), U32.from_nat(fp2), U32.from_nat(sp2), two, acc, 65, t1, pa, pb, t1, place, gh, yl2, yh2, yl2, yh2, 0, U32.from_nat(alt2), ok, u, w, fs, fe, fm], m2}} : Run.End()}, Ma.Eq(Imp.Exp.at{3, Ma.X()}, Ma.V(Ma.PD())), Ma.Let(Ma.RL(), Ma.Y(), Ma.Let(Ma.RH(), Ma.YH(), Ma.Jump(Ma.X(), Ma.K(0)))), Ma.Stop(Ma.K(6)), Ma.End(), 65, 65, [run, left, pc, U32.add(pc, 4), U32.from_nat(fp2), U32.from_nat(alt2), U32.from_nat(sp2), two, acc, 65, t1, pa, pb, arity, place, gh, yl2, yh2, place, gh, 0, U32.from_nat(fp2), ok, u, w, fs, fe, fm], m2, Me.Bit(U32.is_eq(arity, arity)), Run.bin(Imp.Bin.eq{}, Imp.Exp.at{3, Ma.X()}, Ma.V(Ma.PD()), [run, left, pc, U32.add(pc, 4), U32.from_nat(fp2), U32.from_nat(alt2), U32.from_nat(sp2), two, acc, 65, t1, pa, pb, arity, place, gh, yl2, yh2, place, gh, 0, U32.from_nat(fp2), ok, u, w, fs, fe, fm], m2, arity, arity, Me.Bit(U32.is_eq(arity, arity)), Run.at(3, Ma.X(), [run, left, pc, U32.add(pc, 4), U32.from_nat(fp2), U32.from_nat(alt2), U32.from_nat(sp2), two, acc, 65, t1, pa, pb, arity, place, gh, yl2, yh2, place, gh, 0, U32.from_nat(fp2), ok, u, w, fs, fe, fm], m2, place, arity, {==}, hat2), {==}, {==}), Wor.bit.yes(U32.is_eq(arity, arity), Q.eq.same(arity)), {==}))), ({==}, {==}))); (1n+k, (m2, (Li.le([k], [], Li.C{1n}, Li.P{Li.C{1n}, Li.V{0n}}, {==}), (hk, (s3, (s125, (Ct.inv.swap(n, top, two, s, vs, acc_vs, cs, bank, m2, hi2, hwords2), %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), t3, Sp.steps.succ(k, c, most)) : Aw.At(_, m2, U32.add(place, 1), U32.from_nat(Fr.Fp(sp2, top, Bool.not(bank))), t4, U32.from_nat(sp2), two, acc, gs, xs, qs); %Ct.fp.swap(sp2, top, bank) : Aw.At(t3, m2, U32.add(place, 1), U32.from_nat(_), t4, U32.from_nat(sp2), two, acc, gs, xs, qs); %Ct.alt.swap(sp2, top, bank) : Aw.At(t3, m2, U32.add(place, 1), U32.from_nat(alt2), U32.from_nat(_), U32.from_nat(sp2), two, acc, gs, xs, qs); at2)))))))); \{}}; \{}} : @hins2: Sigma<&2, &2, U32, yl3 => Sigma<&2, &2, U32, yh3 => S.Ins(m2, pc, Fr.of9.of2(cs, top, bank), 65, t1, arity, place, gh, yl3, yh3)>> -> t2}(hins)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}); \{}} : @wk2: Hs.Woke5(c, m, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, gs, xs, qs, most) -> t2}(Hs.wake5(c, m, pc, Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, r5, nz, at))

def goto_one.step5.put(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +gh: U32, +arity: U32, +wy: Nt.Wd, +yl: U32, +yh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s125: Ct.Same125(m, m2),
  +hgs: St.le.regs(s),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs),
  +hacc: Li.Le(1n+Te.length.of2(acc_vs), top),
  +hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt.of2(cs, top, bank)),
  rwy: Re.Is(n, wy, yl, yh),
  hat2: F.At(m2, 3, place, arity),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  ins: S.Ins(m2, pc, Fr.of9.of2(cs, top, bank), 66, Te.from_nat.of6(acc_vs), arity, place, gh, yl, yh),
  can: W.Can.two(m2, 0, St.At(Nat.add(Fr.Alt.of2(cs, top, bank), Te.length.of2(acc_vs))), yl, yh)) ->
  JumpStep5(n, top, two, s, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+m3, +hp) = can
  -t1 = Md.Step.Steps(k, c, most)
  +sp = List.length(&2, Fr.Saved, cs)
  -t2 = U32.from_nat(Fr.Alt(sp, top, Bool.not(bank)))
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +i = Te.length.of2(acc_vs)
  +hr2 = Ct.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hp_pl : {T.Puts(m2, 0, S.Place.of2(alt, i), yl, yh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%St.at.place(alt, i) : {T.Puts(m2, 0, _, yl, yh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
  +hp_snoc : W.Put(m2, 0, St.At(Nat.add(i, alt)), yl, yh, m3) = (%K.add.comm(alt, i) : W.Put(m2, 0, St.At(_), yl, yh, m3); hp)
  +hf_k : N.Yes.fits3(alt, i) = Fr.room.fits(m2, top, Nat.add(alt, i), hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc))
  +hf_kc : N.Yes.fits3(i, alt) = (%K.add.comm(alt, i) : K.Yes(N.fits(31n, _)); hf_k)
  +hi3 = Wr.inv.put.alt(n, top, two, s, vs, cs, bank, m2, m3, i, yl, yh, hp, hsp, hgs, hvs, hacc, hi2)
  +hwords3 = St.words.put.snoc(acc_vs, m2, 0, yl, yh, m3, n, wy, alt, hp_snoc, hf_kc, rwy, hwords2)
  +s125_3 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(alt, i), yl, yh, m3, hp, hf_k, Ct.ge6.add.r(alt, i, Ct.alt.ge6(sp, top, bank))))
  +at3 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, m3, b, ts, gs, xs, qs, most, up,
    D.one(66, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), arity, place, gh, yl, yh, m2, False{}, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, U32.from_nat(i), yl, yh, U32.from_nat(alt), m2, m3,
      ins, +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w, Run.if.yes(e0 => {e0 == Some{Me.St{[Te3.pick.of2(run), left, pc, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), two, acc, 66, U32.from_nat(i), pa, pb, U32.from_nat(i), place, gh, yl, yh, yl, yh, 1, U32.from_nat(alt), ok, u, w, fs, fe, fm], m2}} : Run.End()}, Ma.Eq(Imp.Exp.at{3, Ma.X()}, Ma.V(Ma.PD())), Ma.Let(Ma.RL(), Ma.Y(), Ma.Let(Ma.RH(), Ma.YH(), Ma.Jump(Ma.X(), Ma.K(1)))), Ma.Stop(Ma.K(6)), Ma.End(), 66, 66, [run, left, pc, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, 66, U32.from_nat(i), pa, pb, arity, place, gh, yl, yh, place, gh, 0, U32.from_nat(fp), ok, u, w, fs, fe, fm], m2, Me.Bit(U32.is_eq(arity, arity)), Run.bin(Imp.Bin.eq{}, Imp.Exp.at{3, Ma.X()}, Ma.V(Ma.PD()), [run, left, pc, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, 66, U32.from_nat(i), pa, pb, arity, place, gh, yl, yh, place, gh, 0, U32.from_nat(fp), ok, u, w, fs, fe, fm], m2, arity, arity, Me.Bit(U32.is_eq(arity, arity)), Run.at(3, Ma.X(), [run, left, pc, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, 66, U32.from_nat(i), pa, pb, arity, place, gh, yl, yh, place, gh, 0, U32.from_nat(fp), ok, u, w, fs, fe, fm], m2, place, arity, {==}, hat2), {==}, {==}), Wor.bit.yes(U32.is_eq(arity, arity), Q.eq.same(arity)), {==}))), ({==}, {==}), hp_pl))
  (1n+k, (m3, (Li.le([k], [], Li.C{1n}, Li.P{Li.C{1n}, Li.V{0n}}, {==}), (hk,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m2, 0, St.At(Nat.add(alt, i)), yl, yh, m3, hp, {==}), s3),
     (s125_3,
      (Ct.inv.swap(n, top, two, s, vs, Nt.Wds.snoc(acc_vs, wy), cs, bank, m3, hi3, hwords3),
       %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), t1, Sp.steps.succ(k, c, most)) :
         Aw.At(_, m3, U32.add(place, 1), U32.from_nat(Fr.Fp(sp, top, Bool.not(bank))), t2, U32.from_nat(sp), two, acc, gs, xs, qs);
       %Ct.fp.swap(sp, top, bank) :
         Aw.At(t1, m3, U32.add(place, 1), U32.from_nat(_), t2, U32.from_nat(sp), two, acc, gs, xs, qs);
       %Ct.alt.swap(sp, top, bank) :
         Aw.At(t1, m3, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(_), U32.from_nat(sp), two, acc, gs, xs, qs);
       at3)))))))

def goto_one.step5(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Cd.Ref, +y: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +wy: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.le.regs(s),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs),
  +hacc: Li.Le(1n+Te.length.of2(acc_vs), top),
  +hfi: K.Yes(N.fits(20n, Te.length.of2(acc_vs))),
  +hg_nc: Ct.NonCell(g), +hy_nc: Ct.NonCell(y),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt.of2(cs, top, bank)),
  hg: Ct.RefVal(g, n, place, gh, m, Fr.fp.of2(cs, top, bank)),
  hy: Ct.RefHolds(y, n, wy, m, Fr.fp.of2(cs, top, bank)),
  hat: F.At(m, 3, place, arity),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, Te.from_nat.of6(acc_vs), Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs, xs, qs)) ->
  JumpStep5(n, top, two, s, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, c, m, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +htop = Li.le([Te.length.of2(acc_vs), top], [Li.f.P()], Li.C{1n}, Li.V{1n}, (hacc, {==}))
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  {\{Tuple: +yl => \{Tuple: +yh => \{Tuple: rwy => hyv0 => \{Tuple: k => \{Tuple: +m2 => \{Tuple: +ws => \{Tuple: left => \{Tuple: b => \{Tuple: ts => \{Tuple: hk => \{Tuple: +lw => \{Tuple: calm2 => \{Tuple: r5_2 => up => (+sp2 = List.length(&2, Fr.Saved, cs); +fp = Fr.Fp(sp2, top, bank); +alt = Fr.Alt(sp2, top, bank); +i = Te.length.of2(acc_vs); +s3 = Bl.same3.low(ws, m, m2, lw); +s125 = Ct.same125.low(ws, m, m2, lw, r5.eq.low(m, m2, r5, r5_2)); +hacc_le = Li.le([i, top], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hacc, {==})); +hr3 = Ct.inv.room(n, top, two, s, vs, cs, bank, m, hi); +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi); +hr2 = Ct.inv.room(n, top, two, s, vs, cs, bank, m2, hi2); +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, alt, lw, Ct.alt.ge6(sp2, top, bank), Ct.alt.fits(m, sp2, top, bank, acc_vs, hr3, hsp, hacc_le), hwords); +hg2 = Ct.ref.val.low(g, ws, n, place, gh, m, m2, fp, lw, hg); +hyv = Ct.ref.val.low(y, ws, n, yl, yh, m, m2, fp, lw, hyv0); +hat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, place), Me.Read(m, 3, place), Some{arity}, Bl.same3.read(m, m2, place, s3), hat); +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}}, rest}, n, m, m2, pc, kc, s3, hb); +ins0 = Ct.block.ins.xy.nc(Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}, rest, n, m2, pc, kc, fp, place, gh, yl, yh, hg_nc, hy_nc, Ct.fits20.from_nat(i, hfi), hg2, hyv, hb2); +en = Ex.number.k(n, arity); +ins : S.Ins(m2, pc, U32.from_nat(fp), 66, U32.from_nat(i), arity, place, gh, yl, yh) = (%en : S.Ins(m2, pc, U32.from_nat(fp), 66, U32.from_nat(i), _, place, gh, yl, yh); ins0); goto_one.step5.put(n, top, two, s, vs, acc_vs, cs, bank, place, gh, arity, wy, yl, yh, c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most, hk, s3, s125, hgs, hvs, hsp, hacc, hi2, hwords2, rwy, hat2, up, ins, Fr.room.can(m2, top, Nat.add(alt, i), yl, yh, hr2, Wr.alt.lt.end(sp2, top, bank, i, hsp, hacc)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @hy2: Ct.RefHolds(y, n, wy, m, Fr.fp.of2(cs, top, bank)) -> @wk2: Hs.Woke5(c, m, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, gs, xs, qs, most) -> JumpStep5(n, top, two, s, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, c, m, acc, gs, xs, qs, most)}(hy, Hs.wake5(c, m, pc, Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, r5, nz, at))

# 4b.5 call_arg.step5 (53), call_arg_two.step5 (54), call.step5 (67), call_one.step5 (68)
def call_arg.step5.put(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +wx: Nt.Wd, +xl: U32, +xh: U32, +ee: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s125: Ct.Same125(m, m2),
  +hgs: St.le.regs(s),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of3(cs),
  +hacc: Li.Le(1n+Te.length.of2(acc_vs), top),
  +hi2: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Base.of2(cs, top)),
  rwx: Re.Is(n, wx, xl, xh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), U32.from_nat(Nat.double(top)), acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m2, pc, Fr.of9.of2(cs, top, bank), 53, ee, Te.from_nat.of6(acc_vs), xl, xh, yl, yh)>>,
  can: W.Can.two(m2, 0, St.At(Nat.add(Fr.Base.of2(cs, top), Te.length.of2(acc_vs))), xl, xh)) ->
  CallArgStep5(n, top, s, vs, cs, bank, Nt.Wds.snoc(acc_vs, wx), c, m, pc, acc, gs, xs, qs, most):
  (+yl, (+yh, ins)) = hins
  (+m3, +hp) = can
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +nb = Fr.Base(1n+sp, top)
  +i = Te.length.of2(acc_vs)
  +hsp1 = Li.le([sp], [Li.f.P7()], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{16n}, (hsp, {==}))
  +hr2 = Ct.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +ebase = Ct.call.base.eq(sp, top, hsp1)
  +hp_pl : {T.Puts(m2, 0, S.Place(add.of2(sp, two), U32.from_nat(i)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, add.of2(sp, two), U32.from_nat(nb), ebase) :
      {T.Puts(m2, 0, S.Place(_, U32.from_nat(i)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>};
     %St.at.place(nb, i) : {T.Puts(m2, 0, _, xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
  +hp_snoc : W.Put(m2, 0, St.At(Nat.add(i, nb)), xl, xh, m3) = (%K.add.comm(nb, i) : W.Put(m2, 0, St.At(_), xl, xh, m3); hp)
  +hf_k : N.Yes.fits3(nb, i) = Fr.room.fits(m2, top, Nat.add(nb, i), hr2, Fr.local.lt.end(1n+sp, top, False{}, i, hsp, hacc))
  +hf_kc : N.Yes.fits3(i, nb) = (%K.add.comm(nb, i) : K.Yes(N.fits(31n, _)); hf_k)
  +s125_3 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(nb, i), xl, xh, m3, hp, hf_k, Ct.ge6.add.r(nb, i, Equal.sym(Bool, True{}, True{}, {==}))))
  +at3 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m3, b, ts, gs, xs, qs, most, up,
    D.one(53, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, U32.from_nat(i), xl, xh, yl, yh, m2, False{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), xl, xh, add.of2(sp, two), m2, m3,
      ins, Ch.call_arg(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, U32.from_nat(i), xl, xh, yl, yh, m2), ({==}, {==}), hp_pl))
  (1n+k, (m3, (hk,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m2, 0, St.At(Nat.add(nb, i)), xl, xh, m3, hp, {==}), s3),
     (s125_3,
      (Wr.inv.put.next(n, top, two, s, vs, cs, bank, m2, m3, i, xl, xh, hp, hsp, hgs, hvs, hacc, hi2),
       (St.words.put.snoc(acc_vs, m2, 0, xl, xh, m3, n, wx, nb, hp_snoc, hf_kc, rwx, hwords2),
        %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step.Steps(k, c, most), Sp.steps.succ(k, c, most)) :
          Aw.At(_, m3, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, gs, xs, qs);
        at3)))))))

def call_arg_two.step5.put1(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s125: Ct.Same125(m, m2),
  +hgs: St.le.regs(s),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of3(cs),
  +hacc: Li.Le(2n+Te.length.of2(acc_vs), top),
  +hi2: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Base.of2(cs, top)),
  rwx: Re.Is(n, wx, xl, xh), rwy: Re.Is(n, wy, yl, yh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), U32.from_nat(Nat.double(top)), acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, ee => S.Ins(m2, pc, Fr.of9.of2(cs, top, bank), 54, ee, Te.from_nat.of6(acc_vs), xl, xh, yl, yh)>,
  can1: W.Can.two(m2, 0, St.At(Nat.add(Fr.Base.of2(cs, top), Te.length.of2(acc_vs))), xl, xh)) ->
  CallArgStep5(n, top, s, vs, cs, bank, Te.snoc.snoc(acc_vs, wx, wy), c, m, pc, acc, gs, xs, qs, most):
  (+ee, ins) = hins
  (+m3, +hp1) = can1
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +nb = Fr.Base(1n+sp, top)
  +i = Te.length.of2(acc_vs)
  +hsp1 = Li.le([sp], [Li.f.P7()], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{16n}, (hsp, {==}))
  +hacc1 = Li.le([i, top], [Li.f.C()], Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}, (hacc, {==}))
  +hr2 = Ct.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +ebase = Ct.call.base.eq(sp, top, hsp1)
  +hp1_pl : {T.Puts(m2, 0, S.Place(add.of2(sp, two), U32.from_nat(i)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, add.of2(sp, two), U32.from_nat(nb), ebase) :
      {T.Puts(m2, 0, S.Place(_, U32.from_nat(i)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>};
     %St.at.place(nb, i) : {T.Puts(m2, 0, _, xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp1)
  +hp1_snoc : W.Put(m2, 0, St.At(Nat.add(i, nb)), xl, xh, m3) = (%K.add.comm(nb, i) : W.Put(m2, 0, St.At(_), xl, xh, m3); hp1)
  +hf_k1 : N.Yes.fits3(nb, i) = Fr.room.fits(m2, top, Nat.add(nb, i), hr2, Fr.local.lt.end(1n+sp, top, False{}, i, hsp, hacc1))
  +hf_k1c : N.Yes.fits3(i, nb) = (%K.add.comm(nb, i) : K.Yes(N.fits(31n, _)); hf_k1)
  +hi3 = Wr.inv.put.next(n, top, two, s, vs, cs, bank, m2, m3, i, xl, xh, hp1, hsp, hgs, hvs, hacc1, hi2)
  +hwords3 = St.words.put.snoc(acc_vs, m2, 0, xl, xh, m3, n, wx, nb, hp1_snoc, hf_k1c, rwx, hwords2)
  +s3_2 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m2, 0, St.At(Nat.add(nb, i)), xl, xh, m3, hp1, {==}), s3)
  +s125_2 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(nb, i), xl, xh, m3, hp1, hf_k1, Ct.ge6.add.r(nb, i, Equal.sym(Bool, True{}, True{}, {==}))))
  +hr3 = Ct.inv.room(n, top, two, s, vs, cs, bank, m3, hi3)
  {\{Tuple: +m4 => +hp2 => (+sp2 = List.length(&2, Fr.Saved, cs); +two2 = U32.from_nat(Nat.double(top)); +fp = Fr.Fp(sp2, top, bank); +alt = Fr.Alt(sp2, top, bank); +nb2 = Fr.Base(1n+sp2, top); -t1 = Nat.add(Te.length.of3(acc_vs, wx), nb2); +to_u32 = add.of2(sp2, two2); +i2 = Te.length.of2(acc_vs); +t3 = S.Place(to_u32, U32.from_nat(i2)); +t2 = St.At(Nat.add(nb2, 1n+i2)); +hsp12 = Li.le([sp2], [Li.f.P7()], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{16n}, (hsp, {==})); +hr32 = Ct.inv.room(n, top, two2, s, vs, cs, bank, m3, hi3); +ebase2 = Ct.call.base.eq(sp2, top, hsp12); +eaddr2 : {U32.add(t3, 2) == t2 : U32} = (%Equal.sym(U32, to_u32, U32.from_nat(nb2), ebase2) : {U32.add(S.Place(_, U32.from_nat(i2)), 2) == t2 : U32}; %St.at.place(nb2, i2) : {U32.add(_, 2) == t2 : U32}; %Equal.sym(Nat, Nat.add(nb2, 1n+i2), 1n+Nat.add(nb2, i2), K.add.succ(nb2, i2)) : {U32.add(St.At(Nat.add(nb2, i2)), 2) == St.At(_) : U32}; Ct.at.add2(Nat.add(nb2, i2))); +hp2_pl : {T.Puts(m3, 0, U32.add(t3, 2), yl, yh) == Some{m4} : Maybe<&2, Mm.Buffers>} = (%Equal.sym(U32, U32.add(t3, 2), t2, eaddr2) : {T.Puts(m3, 0, _, yl, yh) == Some{m4} : Maybe<&2, Mm.Buffers>}; hp2); +elen1 : {t1 == Nat.add(nb2, 1n+i2) : Nat} = (%Equal.sym(Nat, Te.length.of3(acc_vs, wx), 1n+i2, Ct.snoc.len(acc_vs, wx)) : {Nat.add(_, nb2) == Nat.add(nb2, 1n+i2) : Nat}; K.add.comm(1n+i2, nb2)); +hp2_snoc : W.Put(m3, 0, St.At(t1), yl, yh, m4) = (%Equal.sym(Nat, t1, Nat.add(nb2, 1n+i2), elen1) : W.Put(m3, 0, St.At(_), yl, yh, m4); hp2); +hf_k2 : K.Yes(N.fits(31n, Nat.add(nb2, 1n+i2))) = Fr.room.fits(m3, top, Nat.add(nb2, 1n+i2), hr32, Fr.local.lt.end(1n+sp2, top, False{}, 1n+i2, hsp, hacc)); +hf_k2c : K.Yes(N.fits(31n, t1)) = (%Equal.sym(Nat, t1, Nat.add(nb2, 1n+i2), elen1) : K.Yes(N.fits(31n, _)); hf_k2); +s125_4 = Ct.same125.trans(m, m3, m4, s125_2, Ct.same125.put(m3, Nat.add(nb2, 1n+i2), yl, yh, m4, hp2, hf_k2, Ct.ge6.add.r(nb2, 1n+i2, Equal.sym(Bool, True{}, True{}, {==})))); +at4 = Aw.going(Md.Steps(k, c, most), left, two2, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp2), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp2), acc, m4, b, ts, gs, xs, qs, most, up, D.both(54, two2, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp2), acc, ee, U32.from_nat(i2), xl, xh, yl, yh, m2, False{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp2), acc, U32.from_nat(i2), xl, xh, to_u32, m2, m3, m4, ins, run => left => pa => pb => ok => u => w => fs => fe => fm => (u, (w, {==})), ({==}, {==}), hp1_pl, hp2_pl, Ct.add2.add1(t3))); (1n+k, (m4, (hk, (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m4, 3), Mm.Buffers.at(m3, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m3, 0, t2, yl, yh, m4, hp2, {==}), s3_2), (s125_4, (Wr.inv.put.next(n, top, two2, s, vs, cs, bank, m3, m4, 1n+i2, yl, yh, hp2, hsp, hgs, hvs, hacc, hi3), (St.words.put.snoc(Nt.Wds.snoc(acc_vs, wx), m3, 0, yl, yh, m4, n, wy, nb2, hp2_snoc, hf_k2c, rwy, hwords3), %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step.Steps(k, c, most), Sp.steps.succ(k, c, most)) : Aw.At(_, m4, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp2), two2, acc, gs, xs, qs); at4)))))))); \{}} : @can22: W.Can.two(m3, 0, St.At(Nat.add(Fr.Base.of2(cs, top), 1n+Te.length.of2(acc_vs))), yl, yh) -> CallArgStep5(n, top, s, vs, cs, bank, Te.snoc.snoc(acc_vs, wx, wy), c, m, pc, acc, gs, xs, qs, most)}(Fr.room.can(m3, top, Nat.add(nb, 1n+i), yl, yh, hr3, Fr.local.lt.end(1n+sp, top, False{}, 1n+i, hsp, hacc)))

def call.step5(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Ref, +place: U32, +fh: U32, +d: Nat, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hgs: St.le.regs(s),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(Te.length.of2(acc_vs), top),
  +hsp: Fr.le.of3(cs),
  +hf_nc: Ct.NonCell(f),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base.of2(cs, top)),
  hf: Ct.RefVal(f, n, place, fh, m, Fr.fp.of2(cs, top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.call{}, Cd.Ref.any{}, f, 0, Cd.Word32.k{U32.from_nat(d)}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  CallStep5(n, top, s, vs, acc_vs, cs, bank, place, d, c, m, pc, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +t8: Cd.Word32 = Cd.Word32.k{U32.from_nat(d)}
  -t5 = Fr.of9.of2(cs, top, bank)
  +t4: Li.E = Li.P{Li.C{1n}, Li.V{0n}}
  -t2 = CallStep5(n, top, s, vs, acc_vs, cs, bank, place, d, c, m, pc, acc, gs, xs, qs, most)
  +sp = List.length(&2, Fr.Saved, cs)
  +hsp1 = Li.le([sp], [Li.f.P7()], t4, Li.C{16n}, (hsp, {==}))
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp1, htop)
  {\{Tuple: +k => (-t3 = Md.Step.Steps(k, c, most); \{Tuple: +m2 => \{Tuple: +ws => \{Tuple: left => \{Tuple: b => \{Tuple: ts => \{Tuple: hk => \{Tuple: +lw => \{Tuple: calm2 => \{Tuple: r5_2 => up => (+sp3 = List.length(&2, Fr.Saved, cs); +two = U32.from_nat(Nat.double(top)); +fp = Fr.Fp(sp3, top, bank); +nb = Fr.Base(1n+sp3, top); +s3 = Bl.same3.low(ws, m, m2, lw); +s125 = Ct.same125.low(ws, m, m2, lw, r5.eq.low(m, m2, r5, r5_2)); +hsp13 = Li.le([sp3], [Li.f.P7()], t4, Li.C{16n}, (hsp, {==})); +hr3 = Ct.inv.room(n, top, two, s, vs, cs, bank, m, hi); +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp13, calm2, hi); +hr2 = Ct.inv.room(n, top, two, s, vs, cs, bank, m2, hi2); +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, nb, lw, Equal.sym(Bool, True{}, True{}, {==}), Ct.next.fits(m, sp3, top, acc_vs, hr3, hsp, hacc), hwords); +hf2 = Ct.ref.val.low(f, ws, n, place, fh, m, m2, fp, lw, hf); +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.call{}, Cd.Ref.any{}, f, 0, t8}, rest}, n, m, m2, pc, kc, s3, hb); +en = Ex.number.k(n, U32.from_nat(d)); +hdat2 : F.At(m2, 3, U32.add(pc, 3), U32.from_nat(d)) = (%en : F.At(m2, 3, U32.add(pc, 3), _); Ct.block.d.at(Ma.Op.call{}, Cd.Ref.any{}, f, 0, t8, rest, n, m2, pc, kc, hb2)); +hins0 = Ct.block.ins.y(Ma.Op.call{}, f, 0, t8, rest, n, m2, pc, kc, fp, place, fh, hf_nc, {==}, hf2, hb2); +hins : Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => S.Ins(m2, pc, U32.from_nat(fp), 67, 0, U32.from_nat(d), xl, xh, place, fh)>> = (%en : Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => S.Ins(m2, pc, U32.from_nat(fp), 67, 0, _, xl, xh, place, fh)>>; hins0); {\{Tuple: +xl2 => \{Tuple: +xh2 => ins => \{Tuple: +m3 => +hp => (+sp2 = List.length(&2, Fr.Saved, cs); -t7 = U32.from_nat(Fr.Alt(1n+sp2, top, False{})); -t6 = U32.add(O.Left(U32.from_nat(sp2), 1n), 64); +two2 = U32.from_nat(Nat.double(top)); +t1 = add.of2(sp2, two2); +fp2 = Fr.Fp(sp2, top, bank); +alt = Fr.Alt(sp2, top, bank); +hsp12 = Li.le([sp2], [Li.f.P7()], t4, Li.C{16n}, (hsp, {==})); +hr22 = Ct.inv.room(n, top, two2, s, vs, cs, bank, m2, hi2); +htopf = Ct.room.fits.top(m2, top, hr22); +ebase = Ct.call.base.eq(sp2, top, hsp12); +ealt = Ct.call.alt.eq(sp2, top, hsp12, htopf); +esp = U321.add.one(U32.from_nat(sp2)); +hp_save : {T.Puts(m2, 0, t6, pc, U32.from_nat(fp2)) == Some{m3} : Maybe<&2, Mm.Buffers>} = (%Equal.sym(U32, t6, St.At(Nat.add(32n, sp2)), Ct.call.save.addr(sp2)) : {T.Puts(m2, 0, _, pc, U32.from_nat(fp2)) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp); +s3_23 = Bl.same3.put(m2, 0, St.At(Nat.add(32n, sp2)), pc, U32.from_nat(fp2), m3, hp, {==}); +s125_3 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(32n, sp2), pc, U32.from_nat(fp2), m3, hp, save.fits31(sp2, hsp12), Equal.sym(Bool, True{}, True{}, {==}))); +at3 = Aw.going(Md.Steps(k, c, most), left, two2, pc, U32.from_nat(fp2), U32.from_nat(alt), U32.from_nat(sp2), acc, m2, U32.add(place, 1), t1, U32.add(t1, O.Right(two2, 1n)), U32.add(U32.from_nat(sp2), 1), acc, m3, b, ts, gs, xs, qs, most, up, D.none(67, two2, pc, U32.from_nat(fp2), U32.from_nat(alt), U32.from_nat(sp2), acc, 0, U32.from_nat(d), xl2, xh2, place, fh, m2, False{}, U32.add(place, 1), t1, U32.add(t1, O.Right(two2, 1n)), U32.add(U32.from_nat(sp2), 1), acc, 0, xl2, xh2, t1, m3, ins, Ch.call(two2, pc, U32.from_nat(fp2), U32.from_nat(alt), U32.from_nat(sp2), acc, 0, U32.from_nat(d), xl2, xh2, place, fh, m2, m3, hp_save), ({==}, {==}))); (1n+k, (m3, (Li.le([k], [], Li.C{1n}, t4, {==}), (hk, (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_23, s3), (s125_3, (Equal.trans(Maybe<&2, U32>, Me.Read(m3, 3, U32.add(pc, 3)), Me.Read(m2, 3, U32.add(pc, 3)), Some{U32.from_nat(d)}, Bl.same3.read(m2, m3, U32.add(pc, 3), s3_23), hdat2), (Ct.inv.enter.call(n, top, s, vs, acc_vs, cs, bank, pc, m2, m3, hp, hsp, hgs, hvs, hacc, hi2, hwords2), %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), t3, Sp.steps.succ(k, c, most)) : Aw.At(_, m3, U32.add(place, 1), U32.from_nat(Fr.Fp(1n+sp2, top, False{})), t7, U32.from_nat(1n+sp2), two2, acc, gs, xs, qs); %ebase : Aw.At(t3, m3, U32.add(place, 1), _, t7, U32.from_nat(1n+sp2), two2, acc, gs, xs, qs); %ealt : Aw.At(t3, m3, U32.add(place, 1), t1, _, U32.from_nat(1n+sp2), two2, acc, gs, xs, qs); %esp : Aw.At(t3, m3, U32.add(place, 1), t1, U32.add(t1, O.Right(two2, 1n)), _, two2, acc, gs, xs, qs); at3))))))))); \{}}; \{}}; \{}} : @hins2: Sigma<&2, &2, U32, xl3 => Sigma<&2, &2, U32, xh3 => S.Ins(m2, pc, t5, 67, 0, U32.from_nat(d), xl3, xh3, place, fh)>> -> @can2: W.Can.two(m2, 0, St.At(Nat.add(32n, List.length(&2, Fr.Saved, cs))), pc, t5) -> t2}(hins, Fr.room.can(m2, top, Nat.add(32n, sp3), pc, U32.from_nat(fp), hr2, Ct.save.lt.end(sp3, top, hsp13)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}); \{}} : @wk2: Hs.Woke5(c, m, pc, t5, Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most) -> t2}(Hs.wake5(c, m, pc, Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most, calm, r5, nz, at))

def call_one.step5.put2(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +fh: U32, +d: Nat, +wx: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +m3: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3_2: Bl.Same3(m, m3), +s125_2: Ct.Same125(m, m3),
  +hgs: St.le.regs(s),
  +hacc: Li.Le(1n+Te.length.of2(acc_vs), top),
  +hsp: Fr.le.of3(cs),
  +hi3: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, acc_vs, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, m3),
  hdat3: F.At(m3, 3, U32.add(pc, 3), U32.from_nat(d)),
  rwx: Re.Is(n, wx, xl, xh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), U32.from_nat(Nat.double(top)), acc, b, Md.Rest{ts, gs, xs, qs}),
  ins: S.Ins(m2, pc, Fr.of9.of2(cs, top, bank), 68, Te.from_nat.of6(acc_vs), U32.from_nat(d), xl, xh, place, fh),
  +hp_save: {T.Puts(m2, 0, U32.add(O.Left(Fr.from_nat.of3(cs), 1n), 64), pc, Fr.of9.of2(cs, top, bank)) == Some{m3} : Maybe<&2, Mm.Buffers>},
  can2: W.Can.two(m3, 0, St.At(Nat.add(Fr.Base.of2(cs, top), Te.length.of2(acc_vs))), xl, xh)) ->
  CallStep5(n, top, s, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, place, d, c, m, pc, acc, gs, xs, qs, most):
  (+m4, +hp2) = can2
  -t1 = Md.Step.Steps(k, c, most)
  +sp = List.length(&2, Fr.Saved, cs)
  -t2 = U32.from_nat(Fr.Alt(1n+sp, top, False{}))
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +nb = Fr.Base(1n+sp, top)
  +i = Te.length.of2(acc_vs)
  +hsp1 = Li.le([sp], [Li.f.P7()], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{16n}, (hsp, {==}))
  +hr3 = Ct.inv.room(n, top, two, s, acc_vs, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, m3, hi3)
  +htopf = Ct.room.fits.top(m3, top, hr3)
  +ebase = Ct.call.base.eq(sp, top, hsp1)
  +ealt = Ct.call.alt.eq(sp, top, hsp1, htopf)
  +esp = U321.add.one(U32.from_nat(sp))
  +to_u32 = add.of2(sp, two)
  +hp2_pl : {T.Puts(m3, 0, S.Place(to_u32, U32.from_nat(i)), xl, xh) == Some{m4} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, to_u32, U32.from_nat(nb), ebase) : {T.Puts(m3, 0, S.Place(_, U32.from_nat(i)), xl, xh) == Some{m4} : Maybe<&2, Mm.Buffers>};
     %St.at.place(nb, i) : {T.Puts(m3, 0, _, xl, xh) == Some{m4} : Maybe<&2, Mm.Buffers>}; hp2)
  +hp2_snoc : W.Put(m3, 0, St.At(Nat.add(i, nb)), xl, xh, m4) = (%K.add.comm(nb, i) : W.Put(m3, 0, St.At(_), xl, xh, m4); hp2)
  +hf_k2 : N.Yes.fits3(nb, i) = Fr.room.fits(m3, top, Nat.add(nb, i), hr3, Fr.local.lt.end(1n+sp, top, False{}, i, hsp, hacc))
  +s3_34 = Bl.same3.put(m3, 0, St.At(Nat.add(nb, i)), xl, xh, m4, hp2, {==})
  +s125_4 = Ct.same125.trans(m, m3, m4, s125_2, Ct.same125.put(m3, Nat.add(nb, i), xl, xh, m4, hp2, hf_k2, Ct.ge6.add.r(nb, i, Equal.sym(Bool, True{}, True{}, {==}))))
  +at4 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2,
    U32.add(place, 1), to_u32, U32.add(to_u32, O.Right(two, 1n)), U32.add(U32.from_nat(sp), 1), acc, m4, b, ts, gs, xs, qs, most, up,
    D.one(68, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), U32.from_nat(d), xl, xh, place, fh, m2, False{},
      U32.add(place, 1), to_u32, U32.add(to_u32, O.Right(two, 1n)), U32.add(U32.from_nat(sp), 1), acc, U32.from_nat(i), xl, xh, to_u32, m3, m4,
      ins, Ch.call_one(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), U32.from_nat(d), xl, xh, place, fh, m2, m3, hp_save), ({==}, {==}), hp2_pl))
  (1n+k, (m4, (Li.le([k], [], Li.C{1n}, Li.P{Li.C{1n}, Li.V{0n}}, {==}), (hk,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m4, 3), Mm.Buffers.at(m3, 3), Mm.Buffers.at(m, 3), s3_34, s3_2),
     (s125_4,
      (Equal.trans(Maybe<&2, U32>, Me.Read(m4, 3, U32.add(pc, 3)), Me.Read(m3, 3, U32.add(pc, 3)), Some{U32.from_nat(d)}, Bl.same3.read(m3, m4, U32.add(pc, 3), s3_34), hdat3),
       (Sp.inv.put.snoc(n, top, two, s, acc_vs, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, wx, xl, xh, m3, m4, hgs, hacc, hsp, hp2_snoc, rwx, hi3),
        %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), t1, Sp.steps.succ(k, c, most)) :
          Aw.At(_, m4, U32.add(place, 1), U32.from_nat(Fr.Fp(1n+sp, top, False{})), t2, U32.from_nat(1n+sp), two, acc, gs, xs, qs);
        %ebase : Aw.At(t1, m4, U32.add(place, 1), _, t2, U32.from_nat(1n+sp), two, acc, gs, xs, qs);
        %ealt : Aw.At(t1, m4, U32.add(place, 1), to_u32, _, U32.from_nat(1n+sp), two, acc, gs, xs, qs);
        %esp : Aw.At(t1, m4, U32.add(place, 1), to_u32, U32.add(to_u32, O.Right(two, 1n)), _, two, acc, gs, xs, qs);
        at4))))))))

def call_one.step5(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +f: Cd.Ref, +place: U32, +fh: U32, +d: Nat, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.le.regs(s),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(1n+Te.length.of2(acc_vs), top),
  +hsp: Fr.le.of3(cs),
  +hfi: K.Yes(N.fits(20n, Te.length.of2(acc_vs))),
  +hx_nc: Ct.NonCell(x), +hf_nc: Ct.NonCell(f),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base.of2(cs, top)),
  hx: Ct.RefHolds(x, n, wx, m, Fr.fp.of2(cs, top, bank)),
  hf: Ct.RefVal(f, n, place, fh, m, Fr.fp.of2(cs, top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.call_one{}, x, f, Te.from_nat.of6(acc_vs), Cd.Word32.k{U32.from_nat(d)}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  CallStep5(n, top, s, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, place, d, c, m, pc, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +t3: Cd.Word32 = Cd.Word32.k{U32.from_nat(d)}
  -t1 = CallStep5(n, top, s, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, place, d, c, m, pc, acc, gs, xs, qs, most)
  +sp = List.length(&2, Fr.Saved, cs)
  +hsp1 = Li.le([sp], [Li.f.P7()], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{16n}, (hsp, {==}))
  +htop = Li.le([Te.length.of2(acc_vs), top], [Li.f.P()], Li.C{1n}, Li.V{1n}, (hacc, {==}))
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp1, htop)
  {\{Tuple: +xl => \{Tuple: +xh => \{Tuple: rwx => hxv0 => \{Tuple: k => \{Tuple: +m2 => \{Tuple: +ws => \{Tuple: left => \{Tuple: b => \{Tuple: ts => \{Tuple: hk => \{Tuple: +lw => \{Tuple: calm2 => \{Tuple: r5_2 => up => (+sp3 = List.length(&2, Fr.Saved, cs); +two = U32.from_nat(Nat.double(top)); +fp = Fr.Fp(sp3, top, bank); +nb = Fr.Base(1n+sp3, top); +i = Te.length.of2(acc_vs); +s3 = Bl.same3.low(ws, m, m2, lw); +s125 = Ct.same125.low(ws, m, m2, lw, r5.eq.low(m, m2, r5, r5_2)); +hsp13 = Li.le([sp3], [Li.f.P7()], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{16n}, (hsp, {==})); +hacc_le = Li.le([i, top], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hacc, {==})); +hr4 = Ct.inv.room(n, top, two, s, vs, cs, bank, m, hi); +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp13, calm2, hi); +hr2 = Ct.inv.room(n, top, two, s, vs, cs, bank, m2, hi2); +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, nb, lw, Equal.sym(Bool, True{}, True{}, {==}), Ct.next.fits(m, sp3, top, acc_vs, hr4, hsp, hacc_le), hwords); +hxv = Ct.ref.val.low(x, ws, n, xl, xh, m, m2, fp, lw, hxv0); +hf2 = Ct.ref.val.low(f, ws, n, place, fh, m, m2, fp, lw, hf); +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.call_one{}, x, f, U32.from_nat(i), t3}, rest}, n, m, m2, pc, kc, s3, hb); +en = Ex.number.k(n, U32.from_nat(d)); +hdat2 : F.At(m2, 3, U32.add(pc, 3), U32.from_nat(d)) = (%en : F.At(m2, 3, U32.add(pc, 3), _); Ct.block.d.at(Ma.Op.call_one{}, x, f, U32.from_nat(i), t3, rest, n, m2, pc, kc, hb2)); +ins0 = Ct.block.ins.xy.nc(Ma.Op.call_one{}, x, f, U32.from_nat(i), t3, rest, n, m2, pc, kc, fp, xl, xh, place, fh, hx_nc, hf_nc, Ct.fits20.from_nat(i, hfi), hxv, hf2, hb2); +ins : S.Ins(m2, pc, U32.from_nat(fp), 68, U32.from_nat(i), U32.from_nat(d), xl, xh, place, fh) = (%en : S.Ins(m2, pc, U32.from_nat(fp), 68, U32.from_nat(i), _, xl, xh, place, fh); ins0); {\{Tuple: +m3 => +hp1 => (+sp2 = List.length(&2, Fr.Saved, cs); -t2 = U32.add(O.Left(U32.from_nat(sp2), 1n), 64); +two2 = U32.from_nat(Nat.double(top)); +fp2 = Fr.Fp(sp2, top, bank); +nb2 = Fr.Base(1n+sp2, top); +i2 = Te.length.of2(acc_vs); +hsp12 = Li.le([sp2], [Li.f.P7()], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{16n}, (hsp, {==})); +hacc_le2 = Li.le([i2, top], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hacc, {==})); +hi3 = Ct.inv.enter.call(n, top, s, vs, acc_vs, cs, bank, pc, m2, m3, hp1, hsp, hgs, hvs, hacc_le2, hi2, hwords2); +hr3 = Ct.inv.room(n, top, two2, s, acc_vs, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, m3, hi3); +s3_23 = Bl.same3.put(m2, 0, St.At(Nat.add(32n, sp2)), pc, U32.from_nat(fp2), m3, hp1, {==}); +s3_2 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_23, s3); +s125_2 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(32n, sp2), pc, U32.from_nat(fp2), m3, hp1, save.fits31(sp2, hsp12), Equal.sym(Bool, True{}, True{}, {==}))); +hdat3 = Equal.trans(Maybe<&2, U32>, Me.Read(m3, 3, U32.add(pc, 3)), Me.Read(m2, 3, U32.add(pc, 3)), Some{U32.from_nat(d)}, Bl.same3.read(m2, m3, U32.add(pc, 3), s3_23), hdat2); +hp_save : {T.Puts(m2, 0, t2, pc, U32.from_nat(fp2)) == Some{m3} : Maybe<&2, Mm.Buffers>} = (%Equal.sym(U32, t2, St.At(Nat.add(32n, sp2)), Ct.call.save.addr(sp2)) : {T.Puts(m2, 0, _, pc, U32.from_nat(fp2)) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp1); call_one.step5.put2(n, top, s, vs, acc_vs, cs, bank, place, fh, d, wx, xl, xh, c, k, m, m2, m3, pc, acc, left, b, ts, gs, xs, qs, most, hk, s3_2, s125_2, hgs, hacc, hsp, hi3, hdat3, rwx, up, ins, hp_save, Fr.room.can(m3, top, Nat.add(nb2, i2), xl, xh, hr3, Fr.local.lt.end(1n+sp2, top, False{}, i2, hsp, hacc)))); \{}} : @can12: W.Can.two(m2, 0, St.At(Nat.add(32n, List.length(&2, Fr.Saved, cs))), pc, Fr.of9.of2(cs, top, bank)) -> t1}(Fr.room.can(m2, top, Nat.add(32n, sp3), pc, U32.from_nat(fp), hr2, Ct.save.lt.end(sp3, top, hsp13)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @hx2: Ct.RefHolds(x, n, wx, m, Fr.fp.of2(cs, top, bank)) -> @wk2: Hs.Woke5(c, m, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most) -> t1}(hx, Hs.wake5(c, m, pc, Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most, calm, r5, nz, at))

# 4b.6 return.step5 (69)
def return.step5.put(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +d2: Nat, +wx: Nt.Wd, +xl: U32, +xh: U32, +ee: U32, +d0: Cd.Word32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s125: Ct.Same125(m, m2),
  +hgs: St.le.regs(s),
  +hd2: Li.Le(1n+d2, top),
  +hsp: Fr.le.of22(rest_cs),
  hi2: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m2),
  hdat2: F.At(m2, 3, U32.add(pc2, 3), U32.from_nat(d2)),
  rwx: Re.Is(n, wx, xl, xh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, Fr.from_nat.of23(rest_cs, top, bank), Fr.from_nat.of22(rest_cs, top, bank), Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m2, pc, Fr.from_nat.of23(rest_cs, top, bank), 69, ee, Re.Number(n, d0), xl, xh, yl, yh)>>,
  can: W.Can.two(m2, 0, St.At(Nat.add(Fr.fp.of2(rest_cs, top, bank2), d2)), xl, xh)) ->
  RetStep5(n, top, s, Nt.Wds.set(vs2, d2, wx), rest_cs, bank2, pc2, c, m, acc, gs, xs, qs, most):
  (calm2, (+hr2, (his2, (_, ((+hvs2_le, (+hh_save, hwords_vs2)), hcalls_rest))))) = hi2
  (+yl, (+yh, ins)) = hins
  (+m3, +hp) = can
  -t6 = Md.Step.Steps(k, c, most)
  +sp_prev = Fr.length.of2(rest_cs)
  -t4 = U32.from_nat(sp_prev)
  -t3 = St.At(Nat.add(32n, sp_prev))
  +sp : Nat = 1n+sp_prev
  -t1 = U32.add(O.Left(U32.sub(U32.from_nat(sp), 1), 1n), 64)
  +two = U32.from_nat(Nat.double(top))
  +t5 = O.Right(two, 1n)
  +t2 = O.Left(U32.add(64, U32.mul(U32.sub(U32.from_nat(sp), 1), two)), 1n)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +fp2 = Fr.Fp(sp_prev, top, bank2)
  +alt2 = Fr.Alt(sp_prev, top, bank2)
  +hg_at = K.p2.fst({Me.Read(m2, 0, t3) == Some{pc2} : Maybe<&2, U32>}, {Me.Read(m2, 0, U32.add(t3, 1)) == Some{U32.from_nat(fp2)} : Maybe<&2, U32>}, hh_save)
  +hq_at = K.p2.snd({Me.Read(m2, 0, t3) == Some{pc2} : Maybe<&2, U32>}, {Me.Read(m2, 0, U32.add(t3, 1)) == Some{U32.from_nat(fp2)} : Maybe<&2, U32>}, hh_save)
  +hsp1 = Li.le([sp_prev], [Li.f.P7()], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{16n}, (hsp, {==}))
  +hspf = N.fits.le(32n, sp_prev, 16n, Li.le([sp_prev], [Li.f.P7()], Li.V{0n}, Li.C{16n}, (hsp, {==})), {==})
  +htopf = Ct.room.fits.top(m2, top, hr2)
  +esub = U321.succ.pred(sp_prev)
  +eaddr : {t1 == t3 : U32} =
    (%Equal.sym(U32, U32.sub(U32.from_nat(sp), 1), t4, esub) : {U32.add(O.Left(_, 1n), 64) == t3 : U32}; Ct.call.save.addr(sp_prev))
  +hg_ret : F.At(m2, 0, t1, pc2) =
    (%Equal.sym(U32, t1, t3, eaddr) : F.At(m2, 0, _, pc2); hg_at)
  +hq_ret : F.At(m2, 0, U32.add(t1, 1), U32.from_nat(fp2)) =
    (%Equal.sym(U32, t1, t3, eaddr) : F.At(m2, 0, U32.add(_, 1), U32.from_nat(fp2)); hq_at)
  +ealt2 : {U32.sub(U32.add(t2, t5), U32.from_nat(fp2)) == U32.from_nat(alt2) : U32} =
    (%Equal.sym(U32, U32.sub(U32.from_nat(sp), 1), t4, esub) :
      {U32.sub(U32.add(O.Left(U32.add(64, U32.mul(_, two)), 1n), t5), U32.from_nat(fp2)) == U32.from_nat(alt2) : U32};
     (+t14 = N.u32.from(Nat.add(Fr.Base(sp_prev, top), top)); -t12 = Gr.U(Nat.add(64n, Nat.mul(sp_prev, Nat.double(top)))); -t10 = U32.from_nat(Fr.Base(sp_prev, top)); -t9 = Fr.from_nat.of4(sp_prev, top, bank2); -t8 = Fr.from_nat.of6(sp_prev, top, bank2); +t7: Gr.G = Gr.G.n{Li.V{0n}}; -t5 = Gr.U(Nat.add(Fr.Base(sp_prev, top), top)); -t4 = U32.from_nat(Nat.add(Fr.Base(sp_prev, top), top)); -t2 = U32.from_nat(Nat.double(top)); -t13 = O.Right(t2, 1n); -t11 = U32.mul(U32.from_nat(sp_prev), t2); -t1 = Gr.U(Fr.Base(sp_prev, top)); -t6 = U32.add(t1, t1); -t3 = U32.add(t6, Gr.U(top)); +ebase : {U32.add(64, t11) == t1 : U32} = (%Equal.sym(U32, t11, Gr.U(Nat.mul(sp_prev, Nat.double(top))), Wr.u32.mul.nat(sp_prev, Nat.double(top), hspf)) : {U32.add(64, _) == t12 : U32}; Equal.sym(U32, t12, U32.add(Gr.U(64n), Gr.U(Nat.mul(sp_prev, Nat.double(top)))), Gr.nat(64n, Nat.mul(sp_prev, Nat.double(top))))); +e2base : {O.Left(t1, 1n) == t6 : U32} = Equal.trans(U32, O.Left(t1, 1n), Gr.U(Nat.double(Fr.Base(sp_prev, top))), t6, Num.left(1n, Fr.Base(sp_prev, top)), (%Equal.sym(Nat, Nat.double(Fr.Base(sp_prev, top)), Nat.add(Fr.Base(sp_prev, top), Fr.Base(sp_prev, top)), Q.twice(Fr.Base(sp_prev, top))) : {Gr.U(_) == t6 : U32}; Gr.nat(Fr.Base(sp_prev, top), Fr.Base(sp_prev, top)))); +eright : {t13 == Gr.U(top) : U32} = (%Equal.sym(U32, t2, Gr.U(Nat.double(top)), N.u32.from(Nat.double(top))) : {O.Right(_, 1n) == Gr.U(top) : U32}; (%Dou.half.double(top) : {O.Right(Gr.U(Nat.double(top)), 1n) == Gr.U(_) : U32}; Num.right(1n, Nat.double(top), Q.fits.double(top, 31n, htopf)))); %Equal.sym(U32, U32.add(64, t11), t1, ebase) : {U32.sub(U32.add(O.Left(_, 1n), t13), t8) == t9 : U32}; %Equal.sym(U32, O.Left(t1, 1n), t6, e2base) : {U32.sub(U32.add(_, t13), t8) == t9 : U32}; %Equal.sym(U32, t13, Gr.U(top), eright) : {U32.sub(U32.add(t6, _), t8) == t9 : U32}; By.bool(bank2, bank22 => {U32.sub(t3, Fr.of6.of2(sp_prev, top, bank22)) == Fr.of4.of2(sp_prev, top, bank22) : U32}, (%Equal.sym(U32, t4, t5, t14) : {U32.sub(t3, _) == t10 : U32}; %Equal.sym(U32, t10, t1, N.u32.from(Fr.Base(sp_prev, top))) : {U32.sub(t3, t5) == _ : U32}; Gr.eq([Fr.Base(sp_prev, top), top], [], Gr.G.s{Gr.G.a{Gr.G.a{t7, t7}, Gr.G.n{Li.V{1n}}}, Gr.G.n{Li.P{Li.V{0n}, Li.V{1n}}}}, t7, {==})), (%Equal.sym(U32, t10, t1, N.u32.from(Fr.Base(sp_prev, top))) : {U32.sub(t3, _) == t4 : U32}; %Equal.sym(U32, t4, t5, t14) : {U32.sub(t3, t1) == _ : U32}; Gr.eq([Fr.Base(sp_prev, top), top], [], Gr.G.s{Gr.G.a{Gr.G.a{t7, t7}, Gr.G.n{Li.V{1n}}}, t7}, Gr.G.n{Li.P{Li.V{0n}, Li.V{1n}}}, {==})))))
  +hp_pl : {T.Puts(m2, 0, S.Place.of2(fp2, d2), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%St.at.place(fp2, d2) : {T.Puts(m2, 0, _, xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
  +hp_comm : W.Put(m2, 0, St.At(Nat.add(d2, fp2)), xl, xh, m3) = (%K.add.comm(fp2, d2) : W.Put(m2, 0, St.At(_), xl, xh, m3); hp)
  +hf_k : N.Yes.fits3(fp2, d2) = Fr.room.fits(m2, top, Nat.add(fp2, d2), hr2, Fr.local.lt.end(sp_prev, top, bank2, d2, hsp1, hd2))
  +hge6_k : Li.Le(6n, Nat.add(fp2, d2)) = Li.le([fp2, d2], [Li.F{Li.C{64n}, Li.V{0n}}], Li.C{6n}, Li.P{Li.V{0n}, Li.V{1n}}, (Fr.fp.ge64(sp_prev, top, bank2), {==}))
  +s125_3 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(fp2, d2), xl, xh, m3, hp, hf_k, hge6_k))
  +hi_caller : Sp.Inv(n, top, two, s, vs2, rest_cs, bank2, m2) = (calm2, (hr2, (his2, (hwords_vs2, hcalls_rest))))
  +hi3 = Ct.inv.put.set(n, top, two, s, vs2, rest_cs, bank2, d2, wx, xl, xh, m2, m3, hgs, hvs2_le, hd2, hsp1, hp_comm, rwx, hi_caller)
  +at3 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2,
    U32.add(pc2, 4), U32.from_nat(fp2), U32.sub(U32.add(t2, t5), U32.from_nat(fp2)), U32.sub(U32.from_nat(sp), 1), acc, m3, b, ts, gs, xs, qs, most, up,
    D.one(69, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, Re.Number(n, d0), xl, xh, yl, yh, m2, False{},
      U32.add(pc2, 4), U32.from_nat(fp2), U32.sub(U32.add(t2, t5), U32.from_nat(fp2)), U32.sub(U32.from_nat(sp), 1), acc, U32.from_nat(d2), xl, xh, U32.from_nat(fp2), m2, m3,
      ins, Ch.returns(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, Re.Number(n, d0), xl, xh, yl, yh, m2, pc2, U32.from_nat(fp2), U32.from_nat(d2), hg_ret, hq_ret, hdat2), ({==}, {==}), hp_pl))
  (1n+k, (m3, (hk,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m2, 0, St.At(Nat.add(fp2, d2)), xl, xh, m3, hp, {==}), s3),
     (s125_3,
      (hi3,
       %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), t6, Sp.steps.succ(k, c, most)) :
         Aw.At(_, m3, U32.add(pc2, 4), U32.from_nat(fp2), U32.from_nat(alt2), t4, two, acc, gs, xs, qs);
       %ealt2 : Aw.At(t6, m3, U32.add(pc2, 4), U32.from_nat(fp2), _, t4, two, acc, gs, xs, qs);
       %esub : Aw.At(t6, m3, U32.add(pc2, 4), U32.from_nat(fp2), U32.sub(U32.add(t2, t5), U32.from_nat(fp2)), _, two, acc, gs, xs, qs);
       at3))))))

def return.step5(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +d0: Cd.Word32, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.le.regs(s),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hvs2: Li.Le(1n+List.length(&2, Nt.Wd, vs2), top),
  +hsp: Fr.le.of22(rest_cs),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hx: Ct.RefHolds(x, n, wx, m, Fr.Fp(1n+Fr.length.of2(rest_cs), top, bank)),
  hdat: F.At(m, 3, U32.add(pc2, 3), Te.from_nat.of2(vs2)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.return{}, x, Cd.Ref.any{}, 0, d0}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, Fr.from_nat.of23(rest_cs, top, bank), Fr.from_nat.of22(rest_cs, top, bank), Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  RetStep5(n, top, s, Nt.Wds.snoc(vs2, wx), rest_cs, bank2, pc2, c, m, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp : Nat = 1n+Fr.length.of2(rest_cs)
  +htop = Li.le([List.length(&2, Nt.Wd, vs2), top], [Li.f.P()], Li.C{1n}, Li.V{1n}, (hvs2, {==}))
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  %Ct.wds.set.len(vs2, wx) : RetStep5(n, top, s, _, rest_cs, bank2, pc2, c, m, acc, gs, xs, qs, most)
  {\{Tuple: +xl => \{Tuple: +xh => \{Tuple: rwx => hxv0 => \{Tuple: k => \{Tuple: +m2 => \{Tuple: +ws => \{Tuple: left => \{Tuple: b => \{Tuple: ts => \{Tuple: hk => \{Tuple: +lw => \{Tuple: calm2 => \{Tuple: r5_2 => up => (+sp_prev = Fr.length.of2(rest_cs); +sp2 : Nat = 1n+sp_prev; +two = U32.from_nat(Nat.double(top)); +fp = Fr.Fp(sp2, top, bank); +fp2 = Fr.Fp(sp_prev, top, bank2); +s3 = Bl.same3.low(ws, m, m2, lw); +s125 = Ct.same125.low(ws, m, m2, lw, r5.eq.low(m, m2, r5, r5_2)); +hsp1 = Li.le([sp_prev], [Li.f.P7()], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{16n}, (hsp, {==})); +hi2 = Sp.inv.low(n, top, two, s, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi); +hr2 = Ct.inv.room(n, top, two, s, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m2, hi2); +hxv = Ct.ref.val.low(x, ws, n, xl, xh, m, m2, fp, lw, hxv0); +hdat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, U32.add(pc2, 3)), Me.Read(m, 3, U32.add(pc2, 3)), Some{Te.from_nat.of2(vs2)}, Bl.same3.read(m, m2, U32.add(pc2, 3), s3), hdat); +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.return{}, x, Cd.Ref.any{}, 0, d0}, rest}, n, m, m2, pc, kc, s3, hb); +at2 = U32.sub(kc, pc); +t1 = De.or.mode(x, at2); +ee_eq = Zhalf.u32.zero.or(De.Mode.e(Cd.Ref.mode(x, at2))); +he0 : K.Yes(N.fits(20n, U32.to_nat(t1))) = (%Equal.sym(U32, t1, De.Mode.e(Cd.Ref.mode(x, at2)), ee_eq) : K.Yes(N.fits(20n, U32.to_nat(_))); Ct.cell.fits20(x, at2, n, xl, xh, m2, fp, hxv)); +hins = Ct.block.ins.x(Ma.Op.return{}, x, 0, d0, rest, n, m2, pc, kc, fp, xl, xh, he0, j => k0 => eq => (%eq : {t1 == De.Mode.e(Cd.Ref.mode(_, at2)) : U32}; ee_eq), hxv, hb2); return.step5.put(n, top, s, vs, pc2, bank2, vs2, rest_cs, bank, List.length(&2, Nt.Wd, vs2), wx, xl, xh, t1, d0, c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most, hk, s3, s125, hgs, hvs2, hsp, hi2, hdat2, rwx, up, hins, Fr.room.can(m2, top, Nat.add(fp2, List.length(&2, Nt.Wd, vs2)), xl, xh, hr2, Fr.local.lt.end(sp_prev, top, bank2, List.length(&2, Nt.Wd, vs2), hsp1, hvs2)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @hx2: Ct.RefHolds(x, n, wx, m, Fr.Fp(1n+Fr.length.of2(rest_cs), top, bank)) -> @wk2: Hs.Woke5(c, m, pc, Fr.from_nat.of23(rest_cs, top, bank), Fr.from_nat.of22(rest_cs, top, bank), Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most) -> RetStep5(n, top, s, Nt.Wds.set(vs2, List.length(&2, Nt.Wd, vs2), wx), rest_cs, bank2, pc2, c, m, acc, gs, xs, qs, most)}(hx, Hs.wake5(c, m, pc, Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most, calm, r5, nz, at))

# 4c. End-to-End StateInv Control Runners (jump, goto, call, return)
# ------------------------------------------------------------------

# 4c.1 ExpsEval, Exp.all_valid, and Ref.leaves helpers
def ExpsEval(es: List<&2, Nt.Exp>, ws: List<&2, Nt.Wd>, +vs: List<&2, Nt.Wd>,
  +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat) -> Data:
  match es ws:
    case Nil{} Nil{}:
      Unit
    case Con{e, er} Con{w, wr}:
      K.P2({Nt.Exp.run(e, vs, ws_m, gs_r, pg) == Some{w} : Maybe<&2, Nt.Wd>}, ExpsEval(er, wr, vs, ws_m, gs_r, pg))
    case _ _:
      Empty

def wds.cons.some(mw: Maybe<&2, Nt.Wd>, mws: Maybe<&2, List<&2, Nt.Wd>>, +ws: List<&2, Nt.Wd>,
  h: {Nt.Wds.cons(mw, mws) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}) ->
  Sigma<&2, &2, Nt.Wd, w => Sigma<&2, &2, List<&2, Nt.Wd>, rest =>
    K.P2({mw == Some{w} : Maybe<&2, Nt.Wd>},
      K.P2({mws == Some{rest} : Maybe<&2, List<&2, Nt.Wd>>},
        {ws == Con{w, rest} : List<&2, Nt.Wd>}))>>:
  match mw mws h:
    case Some{+w} Some{+rest} h0:
      (w, (rest, ({==}, ({==}, Equal.sym(List<&2, Nt.Wd>, Con{w, rest}, ws, K.some.inj(List<&2, Nt.Wd>, Con{w, rest}, ws, h0))))))
    case None{} _ hf:
      K.none.some(List<&2, Nt.Wd>, Sigma<&2, &2, Nt.Wd, w => Sigma<&2, &2, List<&2, Nt.Wd>, rest =>
        K.P2({mw == Some{w} : Maybe<&2, Nt.Wd>}, K.P2({mws == Some{rest} : Maybe<&2, List<&2, Nt.Wd>>}, {ws == Con{w, rest} : List<&2, Nt.Wd>}))>>, ws, hf)
    case Some{+w0} None{} hf:
      K.none.some(List<&2, Nt.Wd>, Sigma<&2, &2, Nt.Wd, w => Sigma<&2, &2, List<&2, Nt.Wd>, rest =>
        K.P2({mw == Some{w} : Maybe<&2, Nt.Wd>}, K.P2({mws == Some{rest} : Maybe<&2, List<&2, Nt.Wd>>}, {ws == Con{w, rest} : List<&2, Nt.Wd>}))>>, ws, hf)

def exps.runs.eval(es: List<&2, Nt.Exp>, +vs: List<&2, Nt.Wd>,
  +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +ws: List<&2, Nt.Wd>,
  h: {Nt.Exp.runs(es, vs, ws_m, gs_r, pg) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}) ->
  K.P2({List.length(&2, Nt.Wd, ws) == List.length(&2, Nt.Exp, es) : Nat}, ExpsEval(es, ws, vs, ws_m, gs_r, pg)):
  match es h:
    case Nil{} h0:
      +ews = Equal.sym(List<&2, Nt.Wd>, es, ws, K.some.inj(List<&2, Nt.Wd>, es, ws, h0))
      %Equal.sym(List<&2, Nt.Wd>, ws, es, ews) :
        K.P2({List.length(&2, Nt.Wd, _) == 0n : Nat}, ExpsEval(es, _, vs, ws_m, gs_r, pg))
      ({==}, Unit{})
    case Con{+e, +er} h0:
      -t2 = List.length(&2, Nt.Exp, er)
      -t1 = K.P2({List.length(&2, Nt.Wd, ws) == 1n+t2 : Nat}, ExpsEval(Con{e, er}, ws, vs, ws_m, gs_r, pg))
      {\{Tuple: w => \{Tuple: +wr2 => \{Tuple: ew => \{Tuple: ewr => ews2 => {\{Tuple: elen => hev => (%Equal.sym(List<&2, Nt.Wd>, ws, Con{w, wr2}, ews2) : K.P2({List.length(&2, Nt.Wd, _) == 1n+t2 : Nat}, ExpsEval(Con{e, er}, _, vs, ws_m, gs_r, pg)); (Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, Nt.Wd, wr2), t2, elen), (ew, hev))); \{}} : @hr2: K.P2({List.length(&2, Nt.Wd, wr2) == t2 : Nat}, ExpsEval(er, wr2, vs, ws_m, gs_r, pg)) -> t1}(exps.runs.eval(er, vs, ws_m, gs_r, pg, wr2, ewr)); \{}}; \{}}; \{}}; \{}} : @sp2: Sigma<&2, &2, Nt.Wd, w2 => Sigma<&2, &2, List<&2, Nt.Wd>, wr3 => K.P2({Nt.Exp.run(e, vs, ws_m, gs_r, pg) == Some{w2} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Exp.runs(er, vs, ws_m, gs_r, pg) == Some{wr3} : Maybe<&2, List<&2, Nt.Wd>>}, {ws == Con{w2, wr3} : List<&2, Nt.Wd>}))>> -> t1}(wds.cons.some(Nt.Exp.run(e, vs, ws_m, gs_r, pg), Nt.Exp.runs(er, vs, ws_m, gs_r, pg), ws, h0))

def exp.ok2.noncell(+x: Nt.Exp, +t: Nat, +y: Nt.Exp, +u: Nat,
  hlv: Bool.pick(Data, Cd.Exp.ok2(x, True{}, t), Unit, K.Yes(Cd.Ref.leaves(Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), u)))),
  hf: K.No(Cd.Ref.leaves(Cd.Exp.ref(x, True{}, t)))) ->
  Ct.NonCell(Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), u)):
  {\{True: et => _ => K.ft(Ct.NonCell(Cd.Exp.ref(y, True{}, u)), (%et : {_ == False{} : Bool}; hf)); \{False: _ => h0 => noncell.of_leaves(Cd.Exp.ref(y, False{}, u), h0); \{}}} : @b2: Bool -> @eb2: {Cd.Ref.leaves(Cd.Exp.ref(x, True{}, t)) == b2 : Bool} -> @hlv2: Bool.pick(Data, b2, Unit, K.Yes(Cd.Ref.leaves(Cd.Exp.ref(y, b2, u)))) -> Ct.NonCell(Cd.Exp.ref(y, b2, u))}(Cd.Ref.leaves(Cd.Exp.ref(x, True{}, t)), {==}, hlv)

# 4c.2 Args.one / Args.two StateInv runners
def ArgsRes(+n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +dest: Nat, +r: Cd.Out, +bound: Nat, -c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, pc2 => Sigma<&2, &2, U32, kc2 =>
    K.P2(L.Le(k, bound),
      K.P2(Bl.Same3(m, m2),
        K.P2(StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most),
          K.P2(St.Words(acc_out, n, m2, 0, dest),
            K.P2(Bl.Block(Ex.Out.xs(r), n, m2, pc2, kc2),
              Aw.At(Md.Steps(k, c, most), m2, pc2, Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs))))))>>>>

def need.ok.one(+x: Nt.Exp, +ok: Bool, +t: Nat, +op: Ma.Op, +ry: Cd.Ref, +e: U32, +d: Cd.Word32, +r: Cd.Out, +n: Re.Nums, +nv: Nat,
  +hb: Ln.Bools(Ex.Nums.ls(n)), +hv: K.Yes(Nt.Exp.is_valid(x, nv)),
  hi: InstrWordsOk(Ex.Out.xs(Cd.Exp.need(x, ok, t, Cd.Out.ins(r, Cd.Instr{op, Cd.Exp.ref(x, ok, t), ry, e, d}))), n)) ->
  K.P2(Ex.ExpOk(ScrubExp(x), n), InstrWordsOk(Ex.Out.xs(r), n)):
  +rx = Cd.Exp.ref(x, ok, t)
  +ins0 : Cd.Instr = Cd.Instr{op, rx, ry, e, d}
  scrub.need.ok(InstrWordsOk(Ex.Out.xs(r), n), True{}, x, ok, t, Cd.Out.ins(r, ins0), n, nv, hb, hv, hi,
    hi1 =>
      +p = instr_words_ok.ins(r, ins0, n, hi1)
      +hio = K.p2.fst(InstrOk(ins0, n), InstrWordsOk(Ex.Out.xs(r), n), p)
      +hr = K.p2.snd(InstrOk(ins0, n), InstrWordsOk(Ex.Out.xs(r), n), p)
      (K.p2.fst(RefWordsOk(rx, n), K.P2(RefWordsOk(ry, n), Word32Ok(d, n)), hio), hr))

def need.ok.one.uses(+x: Nt.Exp, +ok: Bool, +t: Nat, +op: Ma.Op, +ry: Cd.Ref, +e: U32, +d: Cd.Word32, +ud: Nat, +r: Cd.Out, +n: Re.Nums, +nv: Nat,
  +hb: Ln.Bools(Ex.Nums.ls(n)), +hv: K.Yes(Nt.Exp.is_valid(x, nv)),
  hi: InstrWordsOk(Ex.Out.xs(Cd.Exp.need(x, ok, t, Cd.Out.uses(Cd.Out.ins(r, Cd.Instr{op, Cd.Exp.ref(x, ok, t), ry, e, d}), ud))), n)) ->
  K.P2(Ex.ExpOk(ScrubExp(x), n), InstrWordsOk(Ex.Out.xs(r), n)):
  +rx = Cd.Exp.ref(x, ok, t)
  +ins0 : Cd.Instr = Cd.Instr{op, rx, ry, e, d}
  scrub.need.ok(InstrWordsOk(Ex.Out.xs(r), n), True{}, x, ok, t, Cd.Out.uses(Cd.Out.ins(r, ins0), ud), n, nv, hb, hv, hi,
    hi1 =>
      +p = instr_words_ok.ins(r, ins0, n, instr_words_ok.uses(Cd.Out.ins(r, ins0), ud, n, hi1))
      +hio = K.p2.fst(InstrOk(ins0, n), InstrWordsOk(Ex.Out.xs(r), n), p)
      +hr = K.p2.snd(InstrOk(ins0, n), InstrWordsOk(Ex.Out.xs(r), n), p)
      (K.p2.fst(RefWordsOk(rx, n), K.P2(RefWordsOk(ry, n), Word32Ok(d, n)), hio), hr))

def need.ok.two(+x: Nt.Exp, +ok1: Bool, +t: Nat, +y: Nt.Exp, +ok2: Bool, +u: Nat,
  +op: Ma.Op, +e: U32, +d: Cd.Word32, +r: Cd.Out, +n: Re.Nums, +nv: Nat,
  +hb: Ln.Bools(Ex.Nums.ls(n)),
  +hvx: K.Yes(Nt.Exp.is_valid(x, nv)), +hvy: K.Yes(Nt.Exp.is_valid(y, nv)),
  hi: InstrWordsOk(Ex.Out.xs(Cd.Exp.need(x, ok1, t, Cd.Exp.need(y, ok2, u, Cd.Out.ins(r, Cd.Instr{op, Cd.Exp.ref(x, ok1, t), Cd.Exp.ref(y, ok2, u), e, d})))), n)) ->
  K.P2(Ex.ExpOk(ScrubExp(x), n), K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n))):
  +rx = Cd.Exp.ref(x, ok1, t)
  +ry = Cd.Exp.ref(y, ok2, u)
  +ins0 : Cd.Instr = Cd.Instr{op, rx, ry, e, d}
  +r2 = Cd.Out.ins(r, ins0)
  +r1 = Cd.Exp.need(y, ok2, u, r2)
  scrub.need.ok(K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n)), True{}, x, ok1, t, r1, n, nv, hb, hvx, hi,
    hi1 =>
      +sy = scrub.need.ok(K.P2(RefWordsOk(rx, n), InstrWordsOk(Ex.Out.xs(r), n)), True{}, y, ok2, u, r2, n, nv, hb, hvy, hi1,
        hi2 =>
          +p = instr_words_ok.ins(r, ins0, n, hi2)
          +hio = K.p2.fst(InstrOk(ins0, n), InstrWordsOk(Ex.Out.xs(r), n), p)
          +hr = K.p2.snd(InstrOk(ins0, n), InstrWordsOk(Ex.Out.xs(r), n), p)
          +hxr = K.p2.fst(RefWordsOk(rx, n), K.P2(RefWordsOk(ry, n), Word32Ok(d, n)), hio)
          +hyr = K.p2.fst(RefWordsOk(ry, n), Word32Ok(d, n), K.p2.snd(RefWordsOk(rx, n), K.P2(RefWordsOk(ry, n), Word32Ok(d, n)), hio))
          (hyr, (hxr, hr)))
      +hoky = K.p2.fst(Ex.ExpOk(ScrubExp(y), n), K.P2(RefWordsOk(rx, n), InstrWordsOk(Ex.Out.xs(r), n)), sy)
      +rest = K.p2.snd(Ex.ExpOk(ScrubExp(y), n), K.P2(RefWordsOk(rx, n), InstrWordsOk(Ex.Out.xs(r), n)), sy)
      (K.p2.fst(RefWordsOk(rx, n), InstrWordsOk(Ex.Out.xs(r), n), rest), (hoky, K.p2.snd(RefWordsOk(rx, n), InstrWordsOk(Ex.Out.xs(r), n), rest))))

def block.tail(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +e: U32, +d: Cd.Word32, +xs: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  hb: Bl.Block(Con{Cd.Instr{o, x, y, e, d}, xs}, n, m, pc, kc)) ->
  Bl.Block(xs, n, m, U32.add(pc, 4), Bl.add.of2(kc, x, pc, y)):
  (_, (_, hbr)) = hb
  hbr

def args.step5.fin(+b1: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +dest: Nat, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +kc2: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1),
  +hsi1: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most),
  hbr1: Bl.Block(Ex.Out.xs(r), n, m1, U32.add(pc1, 4), kc2),
  hs: Sigma<&2, &2, Nat, k2 => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k2, 2n),
      K.P2(Bl.Same3(m1, m2),
        K.P2(Ct.Same125(m1, m2),
          K.P2(Sp.Inv(n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), vs, cs, bank, m2),
            K.P2(St.Words(acc_out, n, m2, 0, dest),
              Aw.At(Md.Steps.of3(k2, k1, c, most), m2, U32.add(pc1, 4), Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, gs, xs, qs))))))>>) ->
  ArgsRes(n, top, two, ws_m, gs_r, pg, vs, acc_out, cs, bank, dest, r, Nat.add(b1, 2n), c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+hk2, (+s3_2, (+s125_2, (hi2, (hwords2, at2))))))) = hs
  +sp = List.length(&2, Fr.Saved, cs)
  (Nat.add(k1, k2), (m2, (U32.add(pc1, 4), (kc2,
    (Li.le.sum(k1, b1, k2, 2n, hk1, hk2),
     (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
      (state_inv.of_same125(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, cs, bank, bank, m1, m2, most, s125_2, hi2, hsi1),
       (hwords2,
        (Bl.block.same3(Ex.Out.xs(r), n, m1, m2, U32.add(pc1, 4), kc2, s3_2, hbr1),
         %Equal.sym(Md.Cfg, Md.Steps.of2(k1, k2, c, most), Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) :
           Aw.At(_, m2, U32.add(pc1, 4), Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs);
         at2)))))))))

def args_one.alt5.step(+n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +wx: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(1n+Te.length.of2(acc_vs), top),
  +hsp: Fr.le.of2(cs),
  +hsi: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt.of2(cs, top, bank)),
  hn: Ex.NeedRes(x, True{}, t, Cd.Put(Ma.Op.arg{}, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, Te.length.of2(acc_vs), r),
    n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), vs, cs, bank, wx, Ex.Exp.budget(x), c, m, pc, acc, gs, xs, qs, most)) ->
  ArgsRes(n, top, two, ws_m, gs_r, pg, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, Fr.Alt.of2(cs, top, bank), r, Nat.add(Ex.Exp.budget(x), 2n), c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rwx, (rmx, (rbx, (nax, (_, (_, (+hut, (_, (+hb1, at1)))))))))))))))))))) = hn
  +t7 = Md.Steps(k1, c, most)
  +t6 = gs8.of2(n, top, two, ws_m, gs_r, pg, most, vs, cs, bank, m, hsi)
  +t2 = Te.of2.of2(ws_m, gs_r, pg, most)
  +t1 = Cd.Exp.ref(x, True{}, t)
  +sp = List.length(&2, Fr.Saved, cs)
  +r1 = Cd.Put(Ma.Op.arg{}, t1, Cd.Ref.any{}, Te.length.of2(acc_vs), r)
  +pc1 = Ex.JumpTarget.count2(pc, x, t, r1)
  -t3 = ArgStep5(n, top, two, t2, vs, cs, bank, Nt.Wds.snoc(acc_vs, wx), t7, m1, pc1, acc, gs, xs, qs, most)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.arg{}, t1, Cd.Ref.any{}, 0, Cd.Word32.k{Te.from_nat.of6(acc_vs)}}
  +hb1a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m1, pc1, kc1) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +hsi1 = state_inv.of_exp(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +t5 = state_inv.r5(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)
  +hacc_le = Li.le([Te.length.of2(acc_vs), top], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hacc, {==}))
  +hwords1 = words.same_mem.alt(acc_vs, n, sp, top, bank, m, m1, hacc_le, sm1, hwords)
  +hx1 = ref_holds.of_match(t1, n, top, sp, bank, wx, xl, xh, m1, Ct.inv.room(n, top, two, t2, vs, cs, bank, m1, hi1), hsp, ref_bound.mono(t1, Cd.Exp.next(x, True{}, t), top, hut, rbx), rwx, rmx, nax)
  +hbr1 = block.tail(Ma.Op.arg{}, t1, Cd.Ref.any{}, 0, Cd.Word32.k{Te.from_nat.of6(acc_vs)}, Ex.Out.xs(r), n, m1, pc1, kc1, hb1a)
  +kc2 = U32.add(kc1, Bl.Mode.consts(Cd.Ref.mode(t1, U32.sub(kc1, pc1)), Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc1, pc1), Cd.Mode.size(Cd.Ref.mode(t1, U32.sub(kc1, pc1)))))))
  args.step5.fin(Ex.Exp.budget(x), n, top, two, ws_m, gs_r, pg, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, Fr.Alt(sp, top, bank), r, c, k1, m, m1, pc1, kc2, acc, gs, xs, qs, most, hk1, s3_1, hsi1, hbr1,
    {\{Tuple: +calm => \{Tuple: +hr => +w2013 => (+sp3 = List.length(&2, Fr.Saved, cs); +htop = Li.le([Te.length.of2(acc_vs), top], [Li.f.P()], Li.C{1n}, Li.V{1n}, (hacc, {==})); +nz = Fr.fp.ne0(m1, sp3, top, bank, hr, hsp, htop); {\{Tuple: +xl2 => \{Tuple: +xh2 => \{Tuple: rwx2 => hxv0 => \{Tuple: k => \{Tuple: +m2 => \{Tuple: +ws => \{Tuple: left => \{Tuple: b => \{Tuple: ts => \{Tuple: hk => \{Tuple: +lw => \{Tuple: calm2 => \{Tuple: r5_2 => up => (+sp2 = List.length(&2, Fr.Saved, cs); +fp = Fr.Fp(sp2, top, bank); +alt = Fr.Alt(sp2, top, bank); +i = Te.length.of2(acc_vs); +s3 = Bl.same3.low(ws, m1, m2, lw); +s125 = Ct.same125.low(ws, m1, m2, lw, r5.eq.low(m1, m2, t5, r5_2)); +hacc_le2 = Li.le([i, top], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hacc, {==})); +hr3 = Ct.inv.room(n, top, two, t2, vs, cs, bank, m1, (calm, (hr, w2013))); +hi2 = Sp.inv.low(n, top, two, t2, vs, cs, bank, ws, m1, m2, lw, t6, hvs, hsp, calm2, (calm, (hr, w2013))); +hwords2 = St.words.low.ctl(acc_vs, ws, n, m1, m2, alt, lw, Ct.alt.ge6(sp2, top, bank), Ct.alt.fits(m1, sp2, top, bank, acc_vs, hr3, hsp, hacc_le2), hwords1); +hxv = Ct.ref.val.low(t1, ws, n, xl2, xh2, m1, m2, fp, lw, hxv0); +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.arg{}, t1, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, Ex.Out.xs(r)}, n, m1, m2, pc1, kc1, s3, hb1a); +at2 = U32.sub(kc1, pc1); +t4 = e.mode(x, t, at2); +ee_eq = Zhalf.u32.zero.or(t4); +he0 : K.Yes(N.fits(20n, U32.to_nat(U32.or(0, t4)))) = (%Equal.sym(U32, U32.or(0, t4), t4, ee_eq) : K.Yes(N.fits(20n, U32.to_nat(_))); Ct.cell.fits20(t1, at2, n, xl2, xh2, m2, fp, hxv)); +hr2 = Ct.inv.room(n, top, two, t2, vs, cs, bank, m2, hi2); +hins0 = Ct.block.ins.x(Ma.Op.arg{}, t1, 0, Cd.Word32.k{U32.from_nat(i)}, Ex.Out.xs(r), n, m2, pc1, kc1, fp, xl2, xh2, he0, j => k0 => eq => (%eq : {U32.or(0, t4) == De.Mode.e(Cd.Ref.mode(_, at2)) : U32}; ee_eq), hxv, hb2); +en = Ex.number.k(n, U32.from_nat(i)); +hins : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc1, U32.from_nat(fp), 51, U32.or(0, t4), U32.from_nat(i), xl2, xh2, yl, yh)>> = (%en : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc1, U32.from_nat(fp), 51, U32.or(0, t4), _, xl2, xh2, yl, yh)>>; hins0); arg.step5.put(n, top, two, t2, vs, cs, bank, acc_vs, wx, xl2, xh2, U32.or(0, t4), t7, k, m1, m2, pc1, acc, left, b, ts, gs, xs, qs, most, hk, s3, s125, t6, hvs, hsp, hacc, hi2, hwords2, rwx2, up, hins, Fr.room.can(m2, top, Nat.add(alt, i), xl2, xh2, hr2, Wr.alt.lt.end(sp2, top, bank, i, hsp, hacc)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @hx2: Ct.RefHolds(t1, n, wx, m1, Fr.fp.of2(cs, top, bank)) -> @wk2: Hs.Woke5(t7, m1, pc1, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, gs, xs, qs, most) -> t3}(hx1, Hs.wake5(t7, m1, pc1, Fr.of6.of2(sp3, top, bank), Fr.of4.of2(sp3, top, bank), U32.from_nat(sp3), two, acc, gs, xs, qs, most, calm, t5, nz, at1))); \{}}; \{}} : @+hi3: Sp.Inv(n, top, two, t2, vs, cs, bank, m1) -> t3}(hi1))

def args_one.alt5(+n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +wx: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Args.one(Ma.Op.arg{}, x, Te.length.of2(acc_vs), t, r)), top),
  +hacc: Li.Le(1n+Te.length.of2(acc_vs), top),
  +hsp: Fr.le.of2(cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: K.Yes(Nt.Exp.is_valid(x, nv)),
  +ev: {Nt.Exp.run(x, vs, ws_m, gs_r, pg) == Some{wx} : Maybe<&2, Nt.Wd>},
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Args.one(Ma.Op.arg{}, x, Te.length.of2(acc_vs), t, r)), n),
  +hsi: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt.of2(cs, top, bank)),
  hb: Bl.Block(Ex.Out.xs(Cd.Args.one(Ma.Op.arg{}, x, Te.length.of2(acc_vs), t, r)), n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs, xs, qs)) ->
  ArgsRes(n, top, two, ws_m, gs_r, pg, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, Fr.Alt.of2(cs, top, bank), r, Nat.add(Ex.Exp.budget(x), 2n), c, m, acc, gs, xs, qs, most):
  +r1 = Cd.Put(Ma.Op.arg{}, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, Te.length.of2(acc_vs), r)
  +hvs = K.le.trans(List.length(&2, Nt.Wd, vs), t, top, hvs_t, ht_top)
  +hok = K.p2.fst(Ex.ExpOk(ScrubExp(x), n), InstrWordsOk(Ex.Out.xs(r), n),
    need.ok.one(x, True{}, t, Ma.Op.arg{}, Cd.Ref.any{}, 0, Cd.Word32.k{Te.from_nat.of6(acc_vs)}, r, n, nv, hbool, hv, hiw))
  args_one.alt5.step(n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, x, wx, t, r, c, m, pc, acc, gs, xs, qs, most, hvs, hacc, hsp, hsi, hwords,
    exp.need.of_code(x, True{}, t, r1, n, top, two, ws_m, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wx, c, m, pc, kc, acc, gs, xs, qs, most, nv,
      gs8.of2(n, top, two, ws_m, gs_r, pg, most, vs, cs, bank, m, hsi), hvs_t, ht_top, htop_o, hsp, hbool, hu, hv, hok, ev,
      state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb, at))

def args_two.alt5.step2(+n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32, +t: Nat, +r: Cd.Out,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(x)), +s3_1: Bl.Same3(m, m1),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(2n+Te.length.of2(acc_vs), top),
  +hsp: Fr.le.of2(cs),
  +rbx: Ex.RefBound(Cd.Exp.ref(x, True{}, t), Cd.Exp.next(x, True{}, t)),
  +nax: Ex.NotAny(Cd.Exp.ref(x, True{}, t)),
  rwx: Re.Is(n, wx, xl, xh),
  rmx1: Ex.RefMatch(Cd.Exp.ref(x, True{}, t), n, m1, Fr.fp.of2(cs, top, bank), xl, xh),
  +hsi1: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most),
  hwords1: St.Words(acc_vs, n, m1, 0, Fr.Alt.of2(cs, top, bank)),
  hn2: Ex.NeedRes(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t),
    Cd.Put(Ma.Op.arg_two{}, Cd.Exp.ref(x, True{}, t), Te.ref.ok2(y, x, t), Te.length.of2(acc_vs), r),
    n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), vs, cs, bank, wy, Ex.Exp.budget(y), Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most)) ->
  ArgsRes(n, top, two, ws_m, gs_r, pg, vs, Te.snoc.snoc(acc_vs, wx, wy), cs, bank, Fr.Alt.of2(cs, top, bank), r, Ex.add.budget2(x, y), c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+kc2, (+yl, (+yh, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (+hi2, (rwy, (rmy, (rby, (nay, (hlvy, (+huv, (+hvt, (_, (+hb2, at2)))))))))))))))))))) = hn2
  +t7: Ma.Op = Ma.Op.arg_two{}
  +t6 = Te.snoc.snoc(acc_vs, wx, wy)
  +t5 = gs8.of2(n, top, two, ws_m, gs_r, pg, most, vs, cs, bank, m1, hsi1)
  +t2 = Md.Steps.of2(k1, k2, c, most)
  +t1 = Te.of2.of2(ws_m, gs_r, pg, most)
  +sp = List.length(&2, Fr.Saved, cs)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +rx = Cd.Exp.ref(x, True{}, t)
  +ry = Cd.Exp.ref(y, ok2, u)
  +r2 = Cd.Put(t7, rx, ry, Te.length.of2(acc_vs), r)
  +pc2 = Ex.JumpTarget(pc1, Cd.Out.count(Cd.Exp.need(y, ok2, u, r2)), Cd.Out.count(r2))
  -t3 = ArgStep5(n, top, two, t1, vs, cs, bank, t6, t2, m2, pc2, acc, gs, xs, qs, most)
  +ins0 : Cd.Instr = Cd.Instr{t7, rx, ry, 0, Cd.Word32.k{Te.from_nat.of6(acc_vs)}}
  +hb2a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m2, pc2, kc2) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +hsi2 = state_inv.of_exp(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m1, m2, most, sm2, hi2, hsi1)
  +t4 = state_inv.r5(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2)
  +hacc_le = Li.le([Te.length.of2(acc_vs), top], [Li.f.C()], Li.V{0n}, Li.V{1n}, (hacc, {==}))
  +hwords2 = words.same_mem.alt(acc_vs, n, sp, top, bank, m1, m2, hacc_le, sm2, hwords1)
  +hu_top = K.le.trans(u, Cd.Exp.next(y, ok2, u), top, huv, hvt)
  +rmx2 = Ex.ref.match.keep_below(rx, n, m1, m2, Fr.Fp(sp, top, bank), u, xl, xh, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rbx, rmx1)
  +hr2 = Ct.inv.room(n, top, two, t1, vs, cs, bank, m2, hi2)
  +hx2 = ref_holds.of_match(rx, n, top, sp, bank, wx, xl, xh, m2, hr2, hsp, ref_bound.mono(rx, u, top, hu_top, rbx), rwx, rmx2, nax)
  +hy2 = ref_holds.of_match(ry, n, top, sp, bank, wy, yl, yh, m2, hr2, hsp, ref_bound.mono(ry, Cd.Exp.next(y, ok2, u), top, hvt, rby), rwy, rmy, nay)
  +hbr2 = block.tail(t7, rx, ry, 0, Cd.Word32.k{Te.from_nat.of6(acc_vs)}, Ex.Out.xs(r), n, m2, pc2, kc2, hb2a)
  +kc3 = Bl.add.of2(kc2, rx, pc2, ry)
  %K.add.assoc(Ex.Exp.budget(x), Ex.Exp.budget(y), 2n) :
    ArgsRes(n, top, two, ws_m, gs_r, pg, vs, t6, cs, bank, Fr.Alt(sp, top, bank), r, _, c, m, acc, gs, xs, qs, most)
  args.step5.fin(Nat.add(Ex.Exp.budget(x), Ex.Exp.budget(y)), n, top, two, ws_m, gs_r, pg, vs, t6, cs, bank, Fr.Alt(sp, top, bank), r, c, Nat.add(k1, k2), m, m2, pc2, kc3, acc, gs, xs, qs, most,
    Li.le.sum(k1, Ex.Exp.budget(x), k2, Ex.Exp.budget(y), hk1, hk2),
    (%s3_1 : {Mm.Buffers.at(m2, 3) == _ : Maybe<&2, Mm.Buffer>}; s3_2), hsi2, hbr2,
    {\{Tuple: +calm => \{Tuple: +hr => +w2014 => (+sp3 = List.length(&2, Fr.Saved, cs); +htop = Li.le([Te.length.of2(acc_vs), top], [Li.f.C()], Li.C{1n}, Li.V{1n}, (hacc, {==})); +nz = Fr.fp.ne0(m2, sp3, top, bank, hr, hsp, htop); {\{Tuple: +xl2 => \{Tuple: +xh2 => \{Tuple: rwx2 => hxv0 => \{Tuple: +yl2 => \{Tuple: +yh2 => \{Tuple: rwy2 => hyv0 => \{Tuple: k => \{Tuple: +m22 => \{Tuple: +ws => \{Tuple: left => \{Tuple: b => \{Tuple: ts => \{Tuple: hk => \{Tuple: +lw => \{Tuple: calm2 => \{Tuple: r5_2 => up => (+sp2 = List.length(&2, Fr.Saved, cs); +fp = Fr.Fp(sp2, top, bank); +alt = Fr.Alt(sp2, top, bank); +i = Te.length.of2(acc_vs); +s3 = Bl.same3.low(ws, m2, m22, lw); +s125 = Ct.same125.low(ws, m2, m22, lw, r5.eq.low(m2, m22, t4, r5_2)); +hacc_le2 = Li.le([i, top], [Li.f.C()], Li.V{0n}, Li.V{1n}, (hacc, {==})); +hacc1 = Li.le([i, top], [Li.f.C()], Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}, (hacc, {==})); +hr3 = Ct.inv.room(n, top, two, t1, vs, cs, bank, m2, (calm, (hr, w2014))); +hi22 = Sp.inv.low(n, top, two, t1, vs, cs, bank, ws, m2, m22, lw, t5, hvs, hsp, calm2, (calm, (hr, w2014))); +hr22 = Ct.inv.room(n, top, two, t1, vs, cs, bank, m22, hi22); +hwords22 = St.words.low.ctl(acc_vs, ws, n, m2, m22, alt, lw, Ct.alt.ge6(sp2, top, bank), Ct.alt.fits(m2, sp2, top, bank, acc_vs, hr3, hsp, hacc_le2), hwords2); +hxv = Ct.ref.val.low(rx, ws, n, xl2, xh2, m2, m22, fp, lw, hxv0); +hyv = Ct.ref.val.low(ry, ws, n, yl2, yh2, m2, m22, fp, lw, hyv0); +hb22 = Bl.block.same3(Con{Cd.Instr{t7, rx, ry, 0, Cd.Word32.k{U32.from_nat(i)}}, Ex.Out.xs(r)}, n, m2, m22, pc2, kc2, s3, hb2a); +hins0 = Ct.block.ins.xy.e0(t7, rx, ry, Cd.Word32.k{U32.from_nat(i)}, Ex.Out.xs(r), n, m22, pc2, kc2, fp, xl2, xh2, yl2, yh2, hf => exp.ok2.noncell(x, t, y, u, hlvy, hf), hxv, hyv, hb22); +en = Ex.number.k(n, U32.from_nat(i)); +hins : Sigma<&2, &2, U32, ee => S.Ins(m22, pc2, U32.from_nat(fp), 52, ee, U32.from_nat(i), xl2, xh2, yl2, yh2)> = (%en : Sigma<&2, &2, U32, ee => S.Ins(m22, pc2, U32.from_nat(fp), 52, ee, _, xl2, xh2, yl2, yh2)>; hins0); arg_two.step5.put1(n, top, two, t1, vs, cs, bank, acc_vs, wx, wy, xl2, xh2, yl2, yh2, t2, k, m2, m22, pc2, acc, left, b, ts, gs, xs, qs, most, hk, s3, s125, t5, hvs, hsp, hacc, hi22, hwords22, rwx2, rwy2, up, hins, Fr.room.can(m22, top, Nat.add(alt, i), xl2, xh2, hr22, Wr.alt.lt.end(sp2, top, bank, i, hsp, hacc1)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @hx22: Ct.RefHolds(rx, n, wx, m2, Fr.fp.of2(cs, top, bank)) -> @hy22: Ct.RefHolds(ry, n, wy, m2, Fr.fp.of2(cs, top, bank)) -> @wk2: Hs.Woke5(t2, m2, pc2, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, gs, xs, qs, most) -> t3}(hx2, hy2, Hs.wake5(t2, m2, pc2, Fr.of6.of2(sp3, top, bank), Fr.of4.of2(sp3, top, bank), U32.from_nat(sp3), two, acc, gs, xs, qs, most, calm, t4, nz, (%Equal.sym(Md.Cfg, t2, Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) : Aw.At(_, m2, pc2, Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs); at2)))); \{}}; \{}} : @+hi3: Sp.Inv(n, top, two, t1, vs, cs, bank, m2) -> t3}(hi2))

def args_two.alt5(+n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Args.two(Ma.Op.arg_two{}, x, y, Te.length.of2(acc_vs), t, r)), top),
  +hacc: Li.Le(2n+Te.length.of2(acc_vs), top),
  +hsp: Fr.le.of2(cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvx: K.Yes(Nt.Exp.is_valid(x, nv)), +hvy: K.Yes(Nt.Exp.is_valid(y, nv)),
  +evx: {Nt.Exp.run(x, vs, ws_m, gs_r, pg) == Some{wx} : Maybe<&2, Nt.Wd>},
  +evy: {Nt.Exp.run(y, vs, ws_m, gs_r, pg) == Some{wy} : Maybe<&2, Nt.Wd>},
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Args.two(Ma.Op.arg_two{}, x, y, Te.length.of2(acc_vs), t, r)), n),
  +hsi: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt.of2(cs, top, bank)),
  hb: Bl.Block(Ex.Out.xs(Cd.Args.two(Ma.Op.arg_two{}, x, y, Te.length.of2(acc_vs), t, r)), n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs, xs, qs)) ->
  ArgsRes(n, top, two, ws_m, gs_r, pg, vs, Te.snoc.snoc(acc_vs, wx, wy), cs, bank, Fr.Alt.of2(cs, top, bank), r, Ex.add.budget2(x, y), c, m, acc, gs, xs, qs, most):
  +t3 = Cd.Exp.ref(x, True{}, t)
  +t2 = Cd.Exp.ok2(x, True{}, t)
  +t1 = gs8.of2(n, top, two, ws_m, gs_r, pg, most, vs, cs, bank, m, hsi)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = t2
  +r2 = Cd.Put(Ma.Op.arg_two{}, t3, Cd.Exp.ref(y, ok2, u), Te.length.of2(acc_vs), r)
  +r1 = Cd.Exp.need(y, ok2, u, r2)
  +sx = need.ok.two(x, True{}, t, y, ok2, u, Ma.Op.arg_two{}, 0, Cd.Word32.k{Te.from_nat.of6(acc_vs)}, r, n, nv, hbool, hvx, hvy, hiw)
  +hokx = K.p2.fst(Ex.ExpOk(ScrubExp(x), n), p2.ExpOk(y, n, r), sx)
  +hoky = K.p2.fst(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n), K.p2.snd(Ex.ExpOk(ScrubExp(x), n), p2.ExpOk(y, n, r), sx))
  {\{Tuple: +k1 => \{Tuple: +m1 => \{Tuple: kc1 => \{Tuple: xl => \{Tuple: xh => \{Tuple: hk1 => \{Tuple: s3_1 => \{Tuple: +sm1 => \{Tuple: _ => \{Tuple: _ => \{Tuple: +hi1 => \{Tuple: rwx => \{Tuple: rmx1 => \{Tuple: rbx => \{Tuple: nax => \{Tuple: _ => \{Tuple: htu => \{Tuple: hut => \{Tuple: htr1 => \{Tuple: hb1 => at1 => (+sp = List.length(&2, Fr.Saved, cs); +u2 = Cd.Exp.next(x, True{}, t); +ok22 = t2; +r22 = Cd.Put(Ma.Op.arg_two{}, t3, Cd.Exp.ref(y, ok22, u2), Te.length.of2(acc_vs), r); +r12 = Cd.Exp.need(y, ok22, u2, r22); +pc1 = Ex.JumpTarget.count2(pc, x, t, r12); +hvs = K.le.trans(List.length(&2, Nt.Wd, vs), t, top, hvs_t, ht_top); +hvs_u = K.le.trans(List.length(&2, Nt.Wd, vs), t, u2, hvs_t, htu); +hsi1 = state_inv.of_exp(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi); +hacc_le = Li.le([Te.length.of2(acc_vs), top], [Li.f.C()], Li.V{0n}, Li.V{1n}, (hacc, {==})); +hwords1 = words.same_mem.alt(acc_vs, n, sp, top, bank, m, m1, hacc_le, sm1, hwords); args_two.alt5.step2(n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, x, y, wx, wy, xl, xh, t, r, c, k1, m, m1, pc1, acc, gs, xs, qs, most, hk1, s3_1, hvs, hacc, hsp, rbx, nax, rwx, rmx1, hsi1, hwords1, exp.need.of_code(y, ok22, u2, r22, n, top, two, ws_m, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wy, Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most, nv, t1, hvs_u, hut, htr1, hsp, hbool, hu, hvy, hoky, evy, hi1, hb1, at1))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @hn12: Ex.NeedRes(x, True{}, t, Cd.Exp.need(y, t2, Cd.Exp.next(x, True{}, t), Cd.Put(Ma.Op.arg_two{}, t3, Te.ref.ok2(y, x, t), Te.length.of2(acc_vs), r)), n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), vs, cs, bank, wx, Ex.Exp.budget(x), c, m, pc, acc, gs, xs, qs, most) -> ArgsRes(n, top, two, ws_m, gs_r, pg, vs, Te.snoc.snoc(acc_vs, wx, wy), cs, bank, Fr.Alt.of2(cs, top, bank), r, Ex.add.budget2(x, y), c, m, acc, gs, xs, qs, most)}(exp.need.of_code(x, True{}, t, r1, n, top, two, ws_m, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wx, c, m, pc, kc, acc, gs, xs, qs, most, nv, t1, hvs_t, ht_top, htop_o, hsp, hbool, hu, hvx, hokx, evx, state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb, at))

def args_one.next5.step(+n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +wx: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(1n+Te.length.of2(acc_vs), top),
  +hsp: Fr.le.of3(cs),
  +hsi: StateInv.of2(n, top, ws_m, gs_r, pg, most, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base.of2(cs, top)),
  hn: Ex.NeedRes(x, True{}, t, Cd.Put(Ma.Op.call_arg{}, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, Te.length.of2(acc_vs), r),
    n, top, U32.from_nat(Nat.double(top)), Te.of2.of2(ws_m, gs_r, pg, most), vs, cs, bank, wx, Ex.Exp.budget(x), c, m, pc, acc, gs, xs, qs, most)) ->
  ArgsRes(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, Fr.Base.of2(cs, top), r, Nat.add(Ex.Exp.budget(x), 2n), c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rwx, (rmx, (rbx, (nax, (_, (_, (+hut, (_, (+hb1, at1)))))))))))))))))))) = hn
  +t8: Ma.Op = Ma.Op.call_arg{}
  +t7 = Md.Steps(k1, c, most)
  +t2 = Te.of2.of2(ws_m, gs_r, pg, most)
  +t1 = Cd.Exp.ref(x, True{}, t)
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +t6 = gs8.of2(n, top, two, ws_m, gs_r, pg, most, vs, cs, bank, m, hsi)
  +hsp1 = Li.le([sp], [Li.f.P7()], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{16n}, (hsp, {==}))
  +r1 = Cd.Put(t8, t1, Cd.Ref.any{}, Te.length.of2(acc_vs), r)
  +pc1 = Ex.JumpTarget.count2(pc, x, t, r1)
  -t3 = CallArgStep5(n, top, t2, vs, cs, bank, Nt.Wds.snoc(acc_vs, wx), t7, m1, pc1, acc, gs, xs, qs, most)
  +ins0 : Cd.Instr = Cd.Instr{t8, t1, Cd.Ref.any{}, 0, Cd.Word32.k{Te.from_nat.of6(acc_vs)}}
  +hb1a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m1, pc1, kc1) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +hsi1 = state_inv.of_exp(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +t5 = state_inv.r5(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)
  +hacc_le = Li.le([Te.length.of2(acc_vs), top], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hacc, {==}))
  +hwords1 = words.same_mem.next(acc_vs, n, sp, top, bank, m, m1, hsp, hacc_le, sm1, hwords)
  +hx1 = ref_holds.of_match(t1, n, top, sp, bank, wx, xl, xh, m1, Ct.inv.room(n, top, two, t2, vs, cs, bank, m1, hi1), hsp1, ref_bound.mono(t1, Cd.Exp.next(x, True{}, t), top, hut, rbx), rwx, rmx, nax)
  +hbr1 = block.tail(t8, t1, Cd.Ref.any{}, 0, Cd.Word32.k{Te.from_nat.of6(acc_vs)}, Ex.Out.xs(r), n, m1, pc1, kc1, hb1a)
  +kc2 = U32.add(kc1, Bl.Mode.consts(Cd.Ref.mode(t1, U32.sub(kc1, pc1)), Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc1, pc1), Cd.Mode.size(Cd.Ref.mode(t1, U32.sub(kc1, pc1)))))))
  args.step5.fin(Ex.Exp.budget(x), n, top, two, ws_m, gs_r, pg, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, Fr.Base(1n+sp, top), r, c, k1, m, m1, pc1, kc2, acc, gs, xs, qs, most, hk1, s3_1, hsi1, hbr1,
    {\{Tuple: +calm => \{Tuple: +hr => +w2018 => (+sp3 = List.length(&2, Fr.Saved, cs); +hsp13 = Li.le([sp3], [Li.f.P7()], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{16n}, (hsp, {==})); +htop = Li.le([Te.length.of2(acc_vs), top], [Li.f.P()], Li.C{1n}, Li.V{1n}, (hacc, {==})); +nz = Fr.fp.ne0(m1, sp3, top, bank, hr, hsp13, htop); {\{Tuple: +xl2 => \{Tuple: +xh2 => \{Tuple: rwx2 => hxv0 => \{Tuple: k => \{Tuple: +m2 => \{Tuple: +ws => \{Tuple: left => \{Tuple: b => \{Tuple: ts => \{Tuple: hk => \{Tuple: +lw => \{Tuple: calm2 => \{Tuple: r5_2 => up => (+sp2 = List.length(&2, Fr.Saved, cs); +two2 = U32.from_nat(Nat.double(top)); +fp = Fr.Fp(sp2, top, bank); +nb = Fr.Base(1n+sp2, top); +i = Te.length.of2(acc_vs); +s3 = Bl.same3.low(ws, m1, m2, lw); +s125 = Ct.same125.low(ws, m1, m2, lw, r5.eq.low(m1, m2, t5, r5_2)); +hsp12 = Li.le([sp2], [Li.f.P7()], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{16n}, (hsp, {==})); +hacc_le2 = Li.le([i, top], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hacc, {==})); +hr3 = Ct.inv.room(n, top, two2, t2, vs, cs, bank, m1, (calm, (hr, w2018))); +hi2 = Sp.inv.low(n, top, two2, t2, vs, cs, bank, ws, m1, m2, lw, t6, hvs, hsp12, calm2, (calm, (hr, w2018))); +hr2 = Ct.inv.room(n, top, two2, t2, vs, cs, bank, m2, hi2); +hwords2 = St.words.low.ctl(acc_vs, ws, n, m1, m2, nb, lw, Equal.sym(Bool, True{}, True{}, {==}), Ct.next.fits(m1, sp2, top, acc_vs, hr3, hsp, hacc_le2), hwords1); +hxv = Ct.ref.val.low(t1, ws, n, xl2, xh2, m1, m2, fp, lw, hxv0); +hb2 = Bl.block.same3(Con{Cd.Instr{t8, t1, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, Ex.Out.xs(r)}, n, m1, m2, pc1, kc1, s3, hb1a); +at2 = U32.sub(kc1, pc1); +t4 = e.mode(x, t, at2); +ee_eq = Zhalf.u32.zero.or(t4); +he0 : K.Yes(N.fits(20n, U32.to_nat(U32.or(0, t4)))) = (%Equal.sym(U32, U32.or(0, t4), t4, ee_eq) : K.Yes(N.fits(20n, U32.to_nat(_))); Ct.cell.fits20(t1, at2, n, xl2, xh2, m2, fp, hxv)); +hins0 = Ct.block.ins.x(t8, t1, 0, Cd.Word32.k{U32.from_nat(i)}, Ex.Out.xs(r), n, m2, pc1, kc1, fp, xl2, xh2, he0, j => k0 => eq => (%eq : {U32.or(0, t4) == De.Mode.e(Cd.Ref.mode(_, at2)) : U32}; ee_eq), hxv, hb2); +en = Ex.number.k(n, U32.from_nat(i)); +hins : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc1, U32.from_nat(fp), 53, U32.or(0, t4), U32.from_nat(i), xl2, xh2, yl, yh)>> = (%en : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc1, U32.from_nat(fp), 53, U32.or(0, t4), _, xl2, xh2, yl, yh)>>; hins0); call_arg.step5.put(n, top, t2, vs, cs, bank, acc_vs, wx, xl2, xh2, U32.or(0, t4), t7, k, m1, m2, pc1, acc, left, b, ts, gs, xs, qs, most, hk, s3, s125, t6, hvs, hsp, hacc, hi2, hwords2, rwx2, up, hins, Fr.room.can(m2, top, Nat.add(nb, i), xl2, xh2, hr2, Fr.local.lt.end(1n+sp2, top, False{}, i, hsp, hacc)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @hx2: Ct.RefHolds(t1, n, wx, m1, Fr.fp.of2(cs, top, bank)) -> @wk2: Hs.Woke5(t7, m1, pc1, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most) -> t3}(hx1, Hs.wake5(t7, m1, pc1, Fr.of6.of2(sp3, top, bank), Fr.of4.of2(sp3, top, bank), U32.from_nat(sp3), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most, calm, t5, nz, at1))); \{}}; \{}} : @+hi3: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), t2, vs, cs, bank, m1) -> t3}(hi1))

def args_two.next5.step2(+n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32, +t: Nat, +r: Cd.Out,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(x)), +s3_1: Bl.Same3(m, m1),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(2n+Te.length.of2(acc_vs), top),
  +hsp: Fr.le.of3(cs),
  +rbx: Ex.RefBound(Cd.Exp.ref(x, True{}, t), Cd.Exp.next(x, True{}, t)),
  +nax: Ex.NotAny(Cd.Exp.ref(x, True{}, t)),
  rwx: Re.Is(n, wx, xl, xh),
  rmx1: Ex.RefMatch(Cd.Exp.ref(x, True{}, t), n, m1, Fr.fp.of2(cs, top, bank), xl, xh),
  +hsi1: StateInv.of2(n, top, ws_m, gs_r, pg, most, vs, cs, bank, m1),
  hwords1: St.Words(acc_vs, n, m1, 0, Fr.Base.of2(cs, top)),
  hn2: Ex.NeedRes(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t),
    Cd.Put(Ma.Op.call_arg_two{}, Cd.Exp.ref(x, True{}, t), Te.ref.ok2(y, x, t), Te.length.of2(acc_vs), r),
    n, top, U32.from_nat(Nat.double(top)), Te.of2.of2(ws_m, gs_r, pg, most), vs, cs, bank, wy, Ex.Exp.budget(y), Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most)) ->
  ArgsRes(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, vs, Te.snoc.snoc(acc_vs, wx, wy), cs, bank, Fr.Base.of2(cs, top), r, Ex.add.budget2(x, y), c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+kc2, (+yl, (+yh, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (+hi2, (rwy, (rmy, (rby, (nay, (hlvy, (+huv, (+hvt, (_, (+hb2, at2)))))))))))))))))))) = hn2
  +t8 = Te.snoc.snoc(acc_vs, wx, wy)
  +t7: Li.E = Li.P{Li.C{1n}, Li.V{0n}}
  +t6: Ma.Op = Ma.Op.call_arg_two{}
  +t2 = Md.Steps.of2(k1, k2, c, most)
  +t1 = Te.of2.of2(ws_m, gs_r, pg, most)
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +t5 = gs8.of2(n, top, two, ws_m, gs_r, pg, most, vs, cs, bank, m1, hsi1)
  +hsp1 = Li.le([sp], [Li.f.P7()], t7, Li.C{16n}, (hsp, {==}))
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +rx = Cd.Exp.ref(x, True{}, t)
  +ry = Cd.Exp.ref(y, ok2, u)
  +r2 = Cd.Put(t6, rx, ry, Te.length.of2(acc_vs), r)
  +pc2 = Ex.JumpTarget(pc1, Cd.Out.count(Cd.Exp.need(y, ok2, u, r2)), Cd.Out.count(r2))
  -t3 = CallArgStep5(n, top, t1, vs, cs, bank, t8, t2, m2, pc2, acc, gs, xs, qs, most)
  +ins0 : Cd.Instr = Cd.Instr{t6, rx, ry, 0, Cd.Word32.k{Te.from_nat.of6(acc_vs)}}
  +hb2a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m2, pc2, kc2) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +hsi2 = state_inv.of_exp(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m1, m2, most, sm2, hi2, hsi1)
  +t4 = state_inv.r5(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2)
  +hacc_le = Li.le([Te.length.of2(acc_vs), top], [Li.f.C()], Li.V{0n}, Li.V{1n}, (hacc, {==}))
  +hwords2 = words.same_mem.next(acc_vs, n, sp, top, bank, m1, m2, hsp, hacc_le, sm2, hwords1)
  +hu_top = K.le.trans(u, Cd.Exp.next(y, ok2, u), top, huv, hvt)
  +rmx2 = Ex.ref.match.keep_below(rx, n, m1, m2, Fr.Fp(sp, top, bank), u, xl, xh, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rbx, rmx1)
  +hr2 = Ct.inv.room(n, top, two, t1, vs, cs, bank, m2, hi2)
  +hx2 = ref_holds.of_match(rx, n, top, sp, bank, wx, xl, xh, m2, hr2, hsp1, ref_bound.mono(rx, u, top, hu_top, rbx), rwx, rmx2, nax)
  +hy2 = ref_holds.of_match(ry, n, top, sp, bank, wy, yl, yh, m2, hr2, hsp1, ref_bound.mono(ry, Cd.Exp.next(y, ok2, u), top, hvt, rby), rwy, rmy, nay)
  +hbr2 = block.tail(t6, rx, ry, 0, Cd.Word32.k{Te.from_nat.of6(acc_vs)}, Ex.Out.xs(r), n, m2, pc2, kc2, hb2a)
  +kc3 = Bl.add.of2(kc2, rx, pc2, ry)
  %K.add.assoc(Ex.Exp.budget(x), Ex.Exp.budget(y), 2n) :
    ArgsRes(n, top, two, ws_m, gs_r, pg, vs, t8, cs, bank, Fr.Base(1n+sp, top), r, _, c, m, acc, gs, xs, qs, most)
  args.step5.fin(Nat.add(Ex.Exp.budget(x), Ex.Exp.budget(y)), n, top, two, ws_m, gs_r, pg, vs, t8, cs, bank, Fr.Base(1n+sp, top), r, c, Nat.add(k1, k2), m, m2, pc2, kc3, acc, gs, xs, qs, most,
    Li.le.sum(k1, Ex.Exp.budget(x), k2, Ex.Exp.budget(y), hk1, hk2),
    (%s3_1 : {Mm.Buffers.at(m2, 3) == _ : Maybe<&2, Mm.Buffer>}; s3_2), hsi2, hbr2,
    {\{Tuple: +calm => \{Tuple: +hr => +w2019 => (+sp3 = List.length(&2, Fr.Saved, cs); +hsp13 = Li.le([sp3], [Li.f.P7()], t7, Li.C{16n}, (hsp, {==})); +htop = Li.le([Te.length.of2(acc_vs), top], [Li.f.C()], Li.C{1n}, Li.V{1n}, (hacc, {==})); +nz = Fr.fp.ne0(m2, sp3, top, bank, hr, hsp13, htop); {\{Tuple: +xl2 => \{Tuple: +xh2 => \{Tuple: rwx2 => hxv0 => \{Tuple: +yl2 => \{Tuple: +yh2 => \{Tuple: rwy2 => hyv0 => \{Tuple: k => \{Tuple: +m22 => \{Tuple: +ws => \{Tuple: left => \{Tuple: b => \{Tuple: ts => \{Tuple: hk => \{Tuple: +lw => \{Tuple: calm2 => \{Tuple: r5_2 => up => (+sp2 = List.length(&2, Fr.Saved, cs); +two2 = U32.from_nat(Nat.double(top)); +fp = Fr.Fp(sp2, top, bank); +nb = Fr.Base(1n+sp2, top); +i = Te.length.of2(acc_vs); +s3 = Bl.same3.low(ws, m2, m22, lw); +s125 = Ct.same125.low(ws, m2, m22, lw, r5.eq.low(m2, m22, t4, r5_2)); +hsp12 = Li.le([sp2], [Li.f.P7()], t7, Li.C{16n}, (hsp, {==})); +hacc_le2 = Li.le([i, top], [Li.f.C()], Li.V{0n}, Li.V{1n}, (hacc, {==})); +hacc1 = Li.le([i, top], [Li.f.C()], t7, Li.V{1n}, (hacc, {==})); +hr3 = Ct.inv.room(n, top, two2, t1, vs, cs, bank, m2, (calm, (hr, w2019))); +hi22 = Sp.inv.low(n, top, two2, t1, vs, cs, bank, ws, m2, m22, lw, t5, hvs, hsp12, calm2, (calm, (hr, w2019))); +hr22 = Ct.inv.room(n, top, two2, t1, vs, cs, bank, m22, hi22); +hwords22 = St.words.low.ctl(acc_vs, ws, n, m2, m22, nb, lw, Equal.sym(Bool, True{}, True{}, {==}), Ct.next.fits(m2, sp2, top, acc_vs, hr3, hsp, hacc_le2), hwords2); +hxv = Ct.ref.val.low(rx, ws, n, xl2, xh2, m2, m22, fp, lw, hxv0); +hyv = Ct.ref.val.low(ry, ws, n, yl2, yh2, m2, m22, fp, lw, hyv0); +hb22 = Bl.block.same3(Con{Cd.Instr{t6, rx, ry, 0, Cd.Word32.k{U32.from_nat(i)}}, Ex.Out.xs(r)}, n, m2, m22, pc2, kc2, s3, hb2a); +hins0 = Ct.block.ins.xy.e0(t6, rx, ry, Cd.Word32.k{U32.from_nat(i)}, Ex.Out.xs(r), n, m22, pc2, kc2, fp, xl2, xh2, yl2, yh2, hf => exp.ok2.noncell(x, t, y, u, hlvy, hf), hxv, hyv, hb22); +en = Ex.number.k(n, U32.from_nat(i)); +hins : Sigma<&2, &2, U32, ee => S.Ins(m22, pc2, U32.from_nat(fp), 54, ee, U32.from_nat(i), xl2, xh2, yl2, yh2)> = (%en : Sigma<&2, &2, U32, ee => S.Ins(m22, pc2, U32.from_nat(fp), 54, ee, _, xl2, xh2, yl2, yh2)>; hins0); call_arg_two.step5.put1(n, top, t1, vs, cs, bank, acc_vs, wx, wy, xl2, xh2, yl2, yh2, t2, k, m2, m22, pc2, acc, left, b, ts, gs, xs, qs, most, hk, s3, s125, t5, hvs, hsp, hacc, hi22, hwords22, rwx2, rwy2, up, hins, Fr.room.can(m22, top, Nat.add(nb, i), xl2, xh2, hr22, Fr.local.lt.end(1n+sp2, top, False{}, i, hsp, hacc1)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @hx22: Ct.RefHolds(rx, n, wx, m2, Fr.fp.of2(cs, top, bank)) -> @hy22: Ct.RefHolds(ry, n, wy, m2, Fr.fp.of2(cs, top, bank)) -> @wk2: Hs.Woke5(t2, m2, pc2, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most) -> t3}(hx2, hy2, Hs.wake5(t2, m2, pc2, Fr.of6.of2(sp3, top, bank), Fr.of4.of2(sp3, top, bank), U32.from_nat(sp3), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most, calm, t4, nz, (%Equal.sym(Md.Cfg, t2, Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) : Aw.At(_, m2, pc2, Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs); at2)))); \{}}; \{}} : @+hi3: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), t1, vs, cs, bank, m2) -> t3}(hi2))

# 4c.3 End-to-end jump.put5, goto.put.ok5, goto.put.wrong5, call.put5, ret.code5
def JumpOut5(+bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +place: U32,
  -c: Md.Cfg, +m: Mm.Buffers, +acc: U32, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(1n, k),
      K.P2(L.Le(k, bound),
        K.P2(Bl.Same3(m, m2),
          K.P2(StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), ws_out, cs, Bool.not(bank), m2, most),
            Aw.At(Md.Steps(k, c, most), m2, U32.add(place, 1), U32.from_nat(Fr.Fp(sp, top, Bool.not(bank))), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs)))))>>

def jump.out5.chain(+b1: Nat, +b2: Nat, +bt: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +place: U32,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: L.Le(Nat.add(b1, b2), bt), +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1),
  h2: JumpOut5(b2, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, Md.Steps(k1, c, most), m1, acc, gs, xs, qs, most)) ->
  JumpOut5(bt, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+hge2, (+hk2, (+s3_2, (hsi2, at2)))))) = h2
  +sp = List.length(&2, Fr.Saved, cs)
  (Nat.add(k1, k2), (m2,
    (Li.le([k1, k2], [Li.F{Li.C{1n}, Li.V{1n}}], Li.C{1n}, Li.P{Li.V{0n}, Li.V{1n}}, (hge2, {==})),
     (K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bt, Li.le.sum(k1, b1, k2, b2, hk1, hk2), hle),
      (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
       (hsi2,
        %Equal.sym(Md.Cfg, Md.Steps.of2(k1, k2, c, most), Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) :
          Aw.At(_, m2, U32.add(place, 1), U32.from_nat(Fr.Fp(sp, top, Bool.not(bank))), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs);
        at2))))))

def jump.step5.fin(+b1: Nat, +bt: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +place: U32,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: L.Le(Nat.add(b1, 2n), bt), +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1),
  +hsi1: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most),
  hs: Sigma<&2, &2, Nat, k2 => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(1n, k2),
      K.P2(L.Le(k2, 2n),
        K.P2(Bl.Same3(m1, m2),
          K.P2(Ct.Same125(m1, m2),
            K.P2(Sp.Inv(n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), ws_out, cs, Bool.not(bank), m2),
              Aw.At(Md.Steps.of3(k2, k1, c, most), m2, U32.add(place, 1), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, Bool.not(bank))), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, Bool.not(bank))), Fr.from_nat.of3(cs), two, acc, gs, xs, qs))))))>>) ->
  JumpOut5(bt, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+hge2, (+hk2, (+s3_2, (+s125_2, (hi2, at2))))))) = hs
  jump.out5.chain(b1, 2n, bt, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, c, k1, m, m1, acc, gs, xs, qs, most, hle, hk1, s3_1,
    (k2, (m2, (hge2, (hk2, (s3_2, (state_inv.of_same125(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, ws_out, cs, cs, bank, Bool.not(bank), m1, m2, most, s125_2, hi2, hsi1), at2)))))))

def jump.put5.one(+n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Nt.Exp, +wx: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(1n+Te.length.of2(acc_vs), top),
  +hlim: Li.Le(1n+Te.length.of2(acc_vs), 32768n),
  +hsp: Fr.le.of2(cs),
  +hsi: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt.of2(cs, top, bank)),
  hn: Ex.NeedRes(x, False{}, t, Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, Te.length.of2(acc_vs), f, r),
    n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), vs, cs, bank, wx, Ex.Exp.budget(x), c, m, pc, acc, gs, xs, qs, most)) ->
  JumpOut5(Ct.Exps.budget([x]), n, top, two, ws_m, gs_r, pg, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rwx, (rmx, (rbx, (nax, (hlvx, (_, (+hut, (_, (+hb1, at1)))))))))))))))))))) = hn
  +t1 = Cd.Exp.ref(x, False{}, t)
  +sp = List.length(&2, Fr.Saved, cs)
  +r1 = Cd.Last(Ma.Op.jump_one{}, t1, Cd.Ref.any{}, Te.length.of2(acc_vs), f, r)
  +pc1 = Ex.JumpTarget.need(pc, x, t, r1)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.jump_one{}, t1, Cd.Ref.any{}, Te.from_nat.of6(acc_vs), f}
  +hb1a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m1, pc1, kc1) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +hsi1 = state_inv.of_exp(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +hacc_le = Li.le([Te.length.of2(acc_vs), top], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hacc, {==}))
  +hwords1 = words.same_mem.alt(acc_vs, n, sp, top, bank, m, m1, hacc_le, sm1, hwords)
  +hx1 = ref_holds.of_match(t1, n, top, sp, bank, wx, xl, xh, m1, Ct.inv.room(n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), vs, cs, bank, m1, hi1), hsp, ref_bound.mono(t1, Cd.Exp.next(x, False{}, t), top, hut, rbx), rwx, rmx, nax)
  +hfi = fits20.of_limit(Te.length.of2(acc_vs), Li.le([Te.length.of2(acc_vs)], [Li.f.P12()], Li.V{0n}, Li.C{32768n}, (hlim, {==})))
  jump.step5.fin(Ex.Exp.budget(x), Ct.Exps.budget([x]), n, top, two, ws_m, gs_r, pg, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, f), c, k1, m, m1, acc, gs, xs, qs, most,
    Li.le([Ex.Exp.budget(x)], [], Li.P{Li.V{0n}, Li.C{2n}}, Li.P{Li.P{Li.V{0n}, Li.C{2n}}, Li.C{3n}}, {==}), hk1, s3_1, hsi1,
    jump_one.step5(n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), vs, acc_vs, cs, bank, f, t1, wx, Ex.Out.xs(r),
      Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most, gs8.of2(n, top, two, ws_m, gs_r, pg, most, vs, cs, bank, m, hsi), hvs, hsp, hacc, hfi, noncell.of_leaves(t1, hlvx), hi1, state_inv.r5(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), hwords1, hx1, hb1a, at1))

def jump.put5.two.step2(+n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32, +t: Nat, +r: Cd.Out,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(x)), +s3_1: Bl.Same3(m, m1),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(2n+Te.length.of2(acc_vs), top),
  +hlim: Li.Le(2n+Te.length.of2(acc_vs), 32768n),
  +hsp: Fr.le.of2(cs),
  +rbx: Ex.RefBound(Cd.Exp.ref(x, False{}, t), Cd.Exp.next(x, False{}, t)),
  +nax: Ex.NotAny(Cd.Exp.ref(x, False{}, t)),
  +hx_nc: Ct.NonCell(Cd.Exp.ref(x, False{}, t)),
  rwx: Re.Is(n, wx, xl, xh),
  rmx1: Ex.RefMatch(Cd.Exp.ref(x, False{}, t), n, m1, Fr.fp.of2(cs, top, bank), xl, xh),
  +hsi1: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most),
  hwords1: St.Words(acc_vs, n, m1, 0, Fr.Alt.of2(cs, top, bank)),
  hn2: Ex.NeedRes(y, False{}, Cd.Exp.next(x, False{}, t),
    Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, Cd.Exp.next(x, False{}, t)), Te.length.of2(acc_vs), f, r),
    n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), vs, cs, bank, wy, Ex.Exp.budget(y), Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most)) ->
  JumpOut5(Ct.Exps.budget([x, y]), n, top, two, ws_m, gs_r, pg, Te.snoc.snoc(acc_vs, wx, wy), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+kc2, (+yl, (+yh, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (+hi2, (rwy, (rmy, (rby, (nay, (hlvy, (+huv, (+hvt, (_, (+hb2, at2)))))))))))))))))))) = hn2
  +t5 = gs8.of2(n, top, two, ws_m, gs_r, pg, most, vs, cs, bank, m1, hsi1)
  +t3 = Md.Steps.of2(k1, k2, c, most)
  +t1 = Te.of2.of2(ws_m, gs_r, pg, most)
  -t2 = JumpStep5(n, top, two, t1, Te.snoc.snoc(acc_vs, wx, wy), cs, bank, Re.Number(n, f), t3, m2, acc, gs, xs, qs, most)
  +sp = List.length(&2, Fr.Saved, cs)
  +u = Cd.Exp.next(x, False{}, t)
  +rx = Cd.Exp.ref(x, False{}, t)
  +ry = Cd.Exp.ref(y, False{}, u)
  +r2 = Cd.Last(Ma.Op.jump_two{}, rx, ry, Te.length.of2(acc_vs), f, r)
  +pc2 = Ex.JumpTarget.need(pc1, y, u, r2)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.jump_two{}, rx, ry, Te.from_nat.of6(acc_vs), f}
  +hb2a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m2, pc2, kc2) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +hsi2 = state_inv.of_exp(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m1, m2, most, sm2, hi2, hsi1)
  +t4 = state_inv.r5(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2)
  +hacc_le = Li.le([Te.length.of2(acc_vs), top], [Li.f.C()], Li.V{0n}, Li.V{1n}, (hacc, {==}))
  +hwords2 = words.same_mem.alt(acc_vs, n, sp, top, bank, m1, m2, hacc_le, sm2, hwords1)
  +hu_top = K.le.trans(u, Cd.Exp.next(y, False{}, u), top, huv, hvt)
  +rmx2 = Ex.ref.match.keep_below(rx, n, m1, m2, Fr.Fp(sp, top, bank), u, xl, xh, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rbx, rmx1)
  +hr2 = Ct.inv.room(n, top, two, t1, vs, cs, bank, m2, hi2)
  +hx2 = ref_holds.of_match(rx, n, top, sp, bank, wx, xl, xh, m2, hr2, hsp, ref_bound.mono(rx, u, top, hu_top, rbx), rwx, rmx2, nax)
  +hy2 = ref_holds.of_match(ry, n, top, sp, bank, wy, yl, yh, m2, hr2, hsp, ref_bound.mono(ry, Cd.Exp.next(y, False{}, u), top, hvt, rby), rwy, rmy, nay)
  +hfi = fits20.of_limit(Te.length.of2(acc_vs), Li.le([Te.length.of2(acc_vs)], [Li.F{Li.P{Li.C{2n}, Li.V{0n}}, Li.C{32768n}}], Li.V{0n}, Li.C{32768n}, (hlim, {==})))
  jump.step5.fin(Nat.add(Ex.Exp.budget(x), Ex.Exp.budget(y)), Ct.Exps.budget([x, y]), n, top, two, ws_m, gs_r, pg, vs, Te.snoc.snoc(acc_vs, wx, wy), cs, bank, Re.Number(n, f), c, Nat.add(k1, k2), m, m2, acc, gs, xs, qs, most,
    Li.le([Ex.Exp.budget(x), Ex.Exp.budget(y)], [], Li.P{Li.P{Li.V{0n}, Li.V{1n}}, Li.C{2n}}, Li.P{Li.P{Li.V{0n}, Li.C{2n}}, Li.P{Li.P{Li.V{1n}, Li.C{2n}}, Li.C{3n}}}, {==}),
    Li.le.sum(k1, Ex.Exp.budget(x), k2, Ex.Exp.budget(y), hk1, hk2),
    (%s3_1 : {Mm.Buffers.at(m2, 3) == _ : Maybe<&2, Mm.Buffer>}; s3_2), hsi2,
    {\{Tuple: +calm => \{Tuple: +hr => +w2017 => (+sp3 = List.length(&2, Fr.Saved, cs); +htop = Li.le([Te.length.of2(acc_vs), top], [Li.f.C()], Li.C{1n}, Li.V{1n}, (hacc, {==})); +nz = Fr.fp.ne0(m2, sp3, top, bank, hr, hsp, htop); {\{Tuple: +xl2 => \{Tuple: +xh2 => \{Tuple: rwx2 => hxv0 => \{Tuple: +yl2 => \{Tuple: +yh2 => \{Tuple: rwy2 => hyv0 => \{Tuple: k => \{Tuple: +m22 => \{Tuple: +ws => \{Tuple: left => \{Tuple: b => \{Tuple: ts => \{Tuple: hk => \{Tuple: +lw => \{Tuple: calm2 => \{Tuple: r5_2 => up => (+sp2 = List.length(&2, Fr.Saved, cs); +fp = Fr.Fp(sp2, top, bank); +alt = Fr.Alt(sp2, top, bank); +i = Te.length.of2(acc_vs); +s3 = Bl.same3.low(ws, m2, m22, lw); +s125 = Ct.same125.low(ws, m2, m22, lw, r5.eq.low(m2, m22, t4, r5_2)); +hacc_le2 = Li.le([i, top], [Li.f.C()], Li.V{0n}, Li.V{1n}, (hacc, {==})); +hacc1 = Li.le([i, top], [Li.f.C()], Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}, (hacc, {==})); +hr3 = Ct.inv.room(n, top, two, t1, vs, cs, bank, m2, (calm, (hr, w2017))); +hi22 = Sp.inv.low(n, top, two, t1, vs, cs, bank, ws, m2, m22, lw, t5, hvs, hsp, calm2, (calm, (hr, w2017))); +hr22 = Ct.inv.room(n, top, two, t1, vs, cs, bank, m22, hi22); +hwords22 = St.words.low.ctl(acc_vs, ws, n, m2, m22, alt, lw, Ct.alt.ge6(sp2, top, bank), Ct.alt.fits(m2, sp2, top, bank, acc_vs, hr3, hsp, hacc_le2), hwords2); +hxv = Ct.ref.val.low(rx, ws, n, xl2, xh2, m2, m22, fp, lw, hxv0); +hyv = Ct.ref.val.low(ry, ws, n, yl2, yh2, m2, m22, fp, lw, hyv0); +hb22 = Bl.block.same3(Con{Cd.Instr{Ma.Op.jump_two{}, rx, ry, U32.from_nat(i), f}, Ex.Out.xs(r)}, n, m2, m22, pc2, kc2, s3, hb2a); +ins = Ct.block.ins.xy.nc(Ma.Op.jump_two{}, rx, ry, U32.from_nat(i), f, Ex.Out.xs(r), n, m22, pc2, kc2, fp, xl2, xh2, yl2, yh2, hx_nc, noncell.of_leaves(ry, hlvy), Ct.fits20.from_nat(i, hfi), hxv, hyv, hb22); jump_two.step5.put1(n, top, two, t1, vs, acc_vs, cs, bank, f, wx, wy, xl2, xh2, yl2, yh2, t3, k, m2, m22, pc2, acc, left, b, ts, gs, xs, qs, most, hk, s3, s125, t5, hvs, hsp, hacc, hi22, hwords22, rwx2, rwy2, up, ins, Fr.room.can(m22, top, Nat.add(alt, i), xl2, xh2, hr22, Wr.alt.lt.end(sp2, top, bank, i, hsp, hacc1)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @hx22: Ct.RefHolds(rx, n, wx, m2, Fr.fp.of2(cs, top, bank)) -> @hy22: Ct.RefHolds(ry, n, wy, m2, Fr.fp.of2(cs, top, bank)) -> @wk2: Hs.Woke5(t3, m2, pc2, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, gs, xs, qs, most) -> t2}(hx2, hy2, Hs.wake5(t3, m2, pc2, Fr.of6.of2(sp3, top, bank), Fr.of4.of2(sp3, top, bank), U32.from_nat(sp3), two, acc, gs, xs, qs, most, calm, t4, nz, (%Equal.sym(Md.Cfg, t3, Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) : Aw.At(_, m2, pc2, Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs); at2)))); \{}}; \{}} : @+hi3: Sp.Inv(n, top, two, t1, vs, cs, bank, m2) -> t2}(hi2))

# LAW: End-to-end Cd.Jump.put simulation preserving StateInv in 1 <= k <= Ct.Exps.budget(es) steps
def jump.put5(+es: List<&2, Nt.Exp>, ws: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top),
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Jump.put(es, f, Te.length.of2(acc_vs), t, r)), top),
  +hlen: Li.Le(Nat.add(Te.length.of2(acc_vs), List.length(&2, Nt.Wd, ws)), top),
  +hlim: Li.Le(Nat.add(Te.length.of2(acc_vs), List.length(&2, Nt.Wd, ws)), 32768n),
  +hsp: Fr.le.of2(cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: K.Yes(Nt.Exp.all_valid(es, nv)),
  +hev: ExpsEval(es, ws, vs, ws_m, gs_r, pg),
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Jump.put(es, f, Te.length.of2(acc_vs), t, r)), n),
  +hsi: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt.of2(cs, top, bank)),
  hb: Bl.Block(Ex.Out.xs(Cd.Jump.put(es, f, Te.length.of2(acc_vs), t, r)), n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs, xs, qs)) ->
  JumpOut5(Ct.Exps.budget(es), n, top, two, ws_m, gs_r, pg, Te.append.of3(acc_vs, ws), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  match es ws htop_o hlen hlim hv hev hiw hb:
    case Nil{} Nil{} _ hle _ _ _ _ hb0:
      +t4 = Re.Number(n, f)
      +t3 = state_inv.r5(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi)
      +t2 = Te.of3.of2(ws_m, gs_r, pg, most, es)
      -t1 = JumpStep5(n, top, two, t2, acc_vs, cs, bank, t4, c, m, acc, gs, xs, qs, most)
      +ins0 : Cd.Instr = Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, f}
      +hb0a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m, pc, kc) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m, pc, kc); hb0)
      +hacc : Li.Le(Te.length.of2(acc_vs), top) = (%K.add.zero(Te.length.of2(acc_vs)) : Li.Le(_, top); hle)
      +hvs = K.le.trans(List.length(&2, Nt.Wd, vs), t, top, hvs_t, ht_top)
      %Equal.sym(List<&2, Nt.Wd>, Te.append.of3(acc_vs, es), acc_vs, K.app.nil(Nt.Wd, acc_vs)) :
        JumpOut5(3n, n, top, two, ws_m, gs_r, pg, _, cs, bank, t4, c, m, acc, gs, xs, qs, most)
      jump.step5.fin(0n, 3n, n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, t4, c, 0n, m, m, acc, gs, xs, qs, most, {==}, {==}, {==}, hsi,
        {\{Tuple: +calm => \{Tuple: +hr => +w2016 => (+sp = List.length(&2, Fr.Saved, cs); +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop); {\{Tuple: +k => (-t5 = Md.Step.Steps(k, c, most); \{Tuple: +m2 => \{Tuple: +ws2 => \{Tuple: left => \{Tuple: b => \{Tuple: ts => \{Tuple: hk => \{Tuple: +lw => \{Tuple: calm2 => \{Tuple: r5_2 => up => (+sp3 = List.length(&2, Fr.Saved, cs); +fp = Fr.Fp(sp3, top, bank); +alt = Fr.Alt(sp3, top, bank); +s3 = Bl.same3.low(ws2, m, m2, lw); +s125 = Ct.same125.low(ws2, m, m2, lw, r5.eq.low(m, m2, t3, r5_2)); +hr2 = Ct.inv.room(n, top, two, t2, vs, cs, bank, m, (calm, (hr, w2016))); +hi2 = Sp.inv.low(n, top, two, t2, vs, cs, bank, ws2, m, m2, lw, gs8.of2(n, top, two, ws_m, gs_r, pg, most, vs, cs, bank, m, hsi), hvs, hsp, calm2, (calm, (hr, w2016))); +hwords2 = St.words.low.ctl(acc_vs, ws2, n, m, m2, alt, lw, Ct.alt.ge6(sp3, top, bank), Ct.alt.fits(m, sp3, top, bank, acc_vs, hr2, hsp, hacc), hwords); +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, f}, Ex.Out.xs(r)}, n, m, m2, pc, kc, s3, hb0a); {\{Tuple: +xl => \{Tuple: +xh => \{Tuple: +yl => \{Tuple: +yh => ins => (+sp2 = List.length(&2, Fr.Saved, cs); -t6 = U32.from_nat(Fr.Alt(sp2, top, Bool.not(bank))); +fp2 = Fr.Fp(sp2, top, bank); +alt2 = Fr.Alt(sp2, top, bank); +place = t4; +at2 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp2), U32.from_nat(alt2), U32.from_nat(sp2), acc, m2, U32.add(place, 1), U32.from_nat(alt2), U32.from_nat(fp2), U32.from_nat(sp2), acc, m2, b, ts, gs, xs, qs, most, up, D.none(62, two, pc, U32.from_nat(fp2), U32.from_nat(alt2), U32.from_nat(sp2), acc, 0, place, xl, xh, yl, yh, m2, False{}, U32.add(place, 1), U32.from_nat(alt2), U32.from_nat(fp2), U32.from_nat(sp2), acc, 0, xl, xh, U32.from_nat(alt2), m2, ins, Ch.jump(two, pc, U32.from_nat(fp2), U32.from_nat(alt2), U32.from_nat(sp2), acc, 0, place, xl, xh, yl, yh, m2), ({==}, {==}))); (1n+k, (m2, (Li.le([k], [], Li.C{1n}, Li.P{Li.C{1n}, Li.V{0n}}, {==}), (hk, (s3, (s125, (Ct.inv.swap(n, top, two, t2, vs, acc_vs, cs, bank, m2, hi2, hwords2), %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), t5, Sp.steps.succ(k, c, most)) : Aw.At(_, m2, U32.add(place, 1), U32.from_nat(Fr.Fp(sp2, top, Bool.not(bank))), t6, U32.from_nat(sp2), two, acc, gs, xs, qs); %Ct.fp.swap(sp2, top, bank) : Aw.At(t5, m2, U32.add(place, 1), U32.from_nat(_), t6, U32.from_nat(sp2), two, acc, gs, xs, qs); %Ct.alt.swap(sp2, top, bank) : Aw.At(t5, m2, U32.add(place, 1), U32.from_nat(alt2), U32.from_nat(_), U32.from_nat(sp2), two, acc, gs, xs, qs); at2)))))))); \{}}; \{}}; \{}}; \{}} : @hins2: Sigma<&2, &2, U32, xl2 => Sigma<&2, &2, U32, xh2 => Sigma<&2, &2, U32, yl2 => Sigma<&2, &2, U32, yh2 => S.Ins(m2, pc, Fr.of9.of2(cs, top, bank), 62, 0, t4, xl2, xh2, yl2, yh2)>>>> -> t1}(Ct.block.ins.none(Ma.Op.jump{}, 0, f, Ex.Out.xs(r), n, m2, pc, kc, fp, {==}, hb2))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}); \{}} : @wk2: Hs.Woke5(c, m, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, gs, xs, qs, most) -> t1}(Hs.wake5(c, m, pc, Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, t3, nz, at))); \{}}; \{}} : @+hi3: Sp.Inv(n, top, two, t2, vs, cs, bank, m) -> t1}(state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi)))
    case Con{+x, Nil{}} Con{+wx, Nil{}} hto hle hli hv0 Tuple{evx, _} hiw0 hb0:
      +hvx = K.and.l(Nt.Exp.is_valid(x, nv), True{}, hv0)
      +hacc : Li.Le(1n+Te.length.of2(acc_vs), top) = (%K.add.comm(Te.length.of2(acc_vs), 1n) : Li.Le(_, top); hle)
      +hlim1 : Li.Le(1n+Te.length.of2(acc_vs), 32768n) = (%K.add.comm(Te.length.of2(acc_vs), 1n) : Li.Le(_, 32768n); hli)
      +hvs = K.le.trans(List.length(&2, Nt.Wd, vs), t, top, hvs_t, ht_top)
      +r1 = Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, Te.length.of2(acc_vs), f, r)
      +hokx = K.p2.fst(Ex.ExpOk(ScrubExp(x), n), InstrWordsOk(Ex.Out.xs(r), n),
        need.ok.one(x, False{}, t, Ma.Op.jump_one{}, Cd.Ref.any{}, Te.from_nat.of6(acc_vs), f, r, n, nv, hbool, hvx, hiw0))
      %Ct.snoc.app(acc_vs, wx) :
        JumpOut5(Ct.Exps.budget([x]), n, top, two, ws_m, gs_r, pg, _, cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most)
      jump.put5.one(n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, f, x, wx, t, r, c, m, pc, acc, gs, xs, qs, most, hvs, hacc, hlim1, hsp, hsi, hwords,
        exp.need.of_code(x, False{}, t, r1, n, top, two, ws_m, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wx, c, m, pc, kc, acc, gs, xs, qs, most, nv,
          gs8.of2(n, top, two, ws_m, gs_r, pg, most, vs, cs, bank, m, hsi), hvs_t, ht_top, hto, hsp, hbool, hu, hvx, hokx, evx,
          state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb0, at))
    case Con{+x, Con{+y, Nil{}}} Con{+wx, Con{+wy, Nil{}}} hto hle hli hv0 Tuple{evx, Tuple{evy, _}} hiw0 hb0:
      +t9 = gs8.of2(n, top, two, ws_m, gs_r, pg, most, vs, cs, bank, m, hsi)
      +t8 = Cd.Exp.ref(x, False{}, t)
      -t7 = Te.snoc.snoc(acc_vs, wx, wy)
      +hvx = K.and.l(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid([y], nv), hv0)
      +hvy = K.and.l(Nt.Exp.is_valid(y, nv), True{}, K.and.r(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid([y], nv), hv0))
      +hacc : Li.Le(2n+Te.length.of2(acc_vs), top) = (%K.add.comm(Te.length.of2(acc_vs), 2n) : Li.Le(_, top); hle)
      +hlim2 : Li.Le(2n+Te.length.of2(acc_vs), 32768n) = (%K.add.comm(Te.length.of2(acc_vs), 2n) : Li.Le(_, 32768n); hli)
      +u = Cd.Exp.next(x, False{}, t)
      +r2 = Cd.Last(Ma.Op.jump_two{}, t8, Cd.Exp.ref(y, False{}, u), Te.length.of2(acc_vs), f, r)
      +r1 = Te2.need.of2(y, u, r2)
      +sx = need.ok.two(x, False{}, t, y, False{}, u, Ma.Op.jump_two{}, Te.from_nat.of6(acc_vs), f, r, n, nv, hbool, hvx, hvy, hiw0)
      +hokx = K.p2.fst(Ex.ExpOk(ScrubExp(x), n), p2.ExpOk(y, n, r), sx)
      +hoky = K.p2.fst(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n), K.p2.snd(Ex.ExpOk(ScrubExp(x), n), p2.ExpOk(y, n, r), sx))
      +e2 : {List.append(&2, Nt.Wd, acc_vs, [wx, wy]) == t7 : List<&2, Nt.Wd>} =
        %Sboot.app.snoc(acc_vs, wx, [wy]) : {_ == t7 : List<&2, Nt.Wd>}
        Equal.sym(List<&2, Nt.Wd>, t7, List.append(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx), [wy]), Ct.snoc.app(Nt.Wds.snoc(acc_vs, wx), wy))
      %Equal.sym(List<&2, Nt.Wd>, List.append(&2, Nt.Wd, acc_vs, [wx, wy]), t7, e2) :
        JumpOut5(Ct.Exps.budget([x, y]), n, top, two, ws_m, gs_r, pg, _, cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most)
      {\{Tuple: +k1 => \{Tuple: +m12 => \{Tuple: kc12 => \{Tuple: xl3 => \{Tuple: xh3 => \{Tuple: hk1 => \{Tuple: s3_1 => \{Tuple: +sm1 => \{Tuple: _ => \{Tuple: _ => \{Tuple: +hi1 => \{Tuple: rwx => \{Tuple: rmx1 => \{Tuple: rbx => \{Tuple: nax => \{Tuple: hlvx => \{Tuple: htu => \{Tuple: hut => \{Tuple: htr1 => \{Tuple: hb12 => at12 => (+sp4 = List.length(&2, Fr.Saved, cs); +u2 = Cd.Exp.next(x, False{}, t); +r22 = Cd.Last(Ma.Op.jump_two{}, t8, Cd.Exp.ref(y, False{}, u2), Te.length.of2(acc_vs), f, r); +r12 = Te2.need.of2(y, u2, r22); +pc12 = Ex.JumpTarget.need(pc, x, t, r12); +hvs2 = K.le.trans(List.length(&2, Nt.Wd, vs), t, top, hvs_t, ht_top); +hvs_u = K.le.trans(List.length(&2, Nt.Wd, vs), t, u2, hvs_t, htu); +hsi12 = state_inv.of_exp(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m12, most, sm1, hi1, hsi); +hacc_le = Li.le([Te.length.of2(acc_vs), top], [Li.f.C()], Li.V{0n}, Li.V{1n}, (hacc, {==})); +hwords12 = words.same_mem.alt(acc_vs, n, sp4, top, bank, m, m12, hacc_le, sm1, hwords); jump.put5.two.step2(n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, f, x, y, wx, wy, xl3, xh3, t, r, c, k1, m, m12, pc12, acc, gs, xs, qs, most, hk1, s3_1, hvs2, hacc, hlim2, hsp, rbx, nax, noncell.of_leaves(t8, hlvx), rwx, rmx1, hsi12, hwords12, exp.need.of_code(y, False{}, u2, r22, n, top, two, ws_m, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wy, Md.Steps(k1, c, most), m12, pc12, kc12, acc, gs, xs, qs, most, nv, t9, hvs_u, hut, htr1, hsp, hbool, hu, hvy, hoky, evy, hi1, hb12, at12))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @hn12: Ex.NeedRes(x, False{}, t, Cd.Exp.need(y, False{}, Cd.Exp.next(x, False{}, t), Cd.Last(Ma.Op.jump_two{}, t8, Cd.Exp.ref(y, False{}, Cd.Exp.next(x, False{}, t)), Te.length.of2(acc_vs), f, r)), n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), vs, cs, bank, wx, Ex.Exp.budget(x), c, m, pc, acc, gs, xs, qs, most) -> JumpOut5(Ct.Exps.budget([x, y]), n, top, two, ws_m, gs_r, pg, t7, cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most)}(exp.need.of_code(x, False{}, t, r1, n, top, two, ws_m, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wx, c, m, pc, kc, acc, gs, xs, qs, most, nv, t9, hvs_t, ht_top, hto, hsp, hbool, hu, hvx, hokx, evx, state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb0, at))
    case Con{+x, Con{+y, Con{+z, +erest}}} Con{+wx, Con{+wy, Con{+wz, +wrest}}} hto hle hli hv0 Tuple{evx, Tuple{evy, hevr}} hiw0 hb0:
      +t13 = Nt.Wds.snoc(acc_vs, wx)
      +t12 = Te.snoc.snoc(acc_vs, wx, wy)
      -t11 = List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}})
      +i = Te.length.of2(acc_vs)
      +hvx = K.and.l(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid(Con{y, Con{z, erest}}, nv), hv0)
      +hvyz = K.and.r(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid(Con{y, Con{z, erest}}, nv), hv0)
      +hvy = K.and.l(Nt.Exp.is_valid(y, nv), Nt.Exp.all_valid(Con{z, erest}, nv), hvyz)
      +hvzr = K.and.r(Nt.Exp.is_valid(y, nv), Nt.Exp.all_valid(Con{z, erest}, nv), hvyz)
      +hacc = Li.le([i, List.length(&2, Nt.Wd, wrest), top], [Li.F{Li.p.V4(), Li.V{2n}}], Li.P{Li.C{2n}, Li.V{0n}}, Li.V{2n}, (hle, {==}))
      +acc2 = t12
      -t10 = List.length(&2, Nt.Wd, acc2)
      +elen2 : {t10 == 2n+i : Nat} =
        %Ct.snoc.len(acc_vs, wx) : {t10 == 1n+_ : Nat}
        Ct.snoc.len(t13, wy)
      +hlen2 : Li.Le(add.of3(acc2, wrest), top) =
        (%Equal.sym(Nat, t10, 2n+i, elen2) : Li.Le(Nat.add(_, 1n+List.length(&2, Nt.Wd, wrest)), top);
         Li.le([i, List.length(&2, Nt.Wd, wrest), top], [Li.F{Li.p.V4(), Li.V{2n}}], Li.p.P10(), Li.V{2n}, (hle, {==})))
      +hlim2 : Li.Le(add.of3(acc2, wrest), 32768n) =
        (%Equal.sym(Nat, t10, 2n+i, elen2) : Li.Le(Nat.add(_, 1n+List.length(&2, Nt.Wd, wrest)), 32768n);
         Li.le([i, List.length(&2, Nt.Wd, wrest)], [Li.F{Li.p.V4(), Li.C{32768n}}], Li.p.P10(), Li.C{32768n}, (hli, {==})))
      +r2 = Cd.Jump.put(Con{z, erest}, f, 2n+i, t, r)
      +htop2 = K.le.trans(Ex.Out.top(r2), Ex.Out.top(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, r2)), top, out.top.args_two.ge(Ma.Op.arg_two{}, x, y, i, t, r2), hto)
      +u = Cd.Exp.next(x, True{}, t)
      +ok2 = Cd.Exp.ok2(x, True{}, t)
      +hiw2 = K.p2.snd(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk.xs(r2, n),
        K.p2.snd(Ex.ExpOk(ScrubExp(x), n), p2.ScrubExp(y, n, r2),
          need.ok.two(x, True{}, t, y, ok2, u, Ma.Op.arg_two{}, 0, Cd.Word32.k{U32.from_nat(i)}, r2, n, nv, hbool, hvx, hvy, hiw0)))
      {\{Tuple: +k12 => \{Tuple: +m13 => \{Tuple: +pc13 => \{Tuple: +kc13 => \{Tuple: hk12 => \{Tuple: s3_12 => \{Tuple: hsi13 => \{Tuple: hwords13 => \{Tuple: hb13 => at13 => (+evs : {List.append(&2, Nt.Wd, t12, Con{wz, wrest}) == t11 : List<&2, Nt.Wd>} = Equal.trans(List<&2, Nt.Wd>, List.append(&2, Nt.Wd, t12, Con{wz, wrest}), List.append(&2, Nt.Wd, t13, Con{wy, Con{wz, wrest}}), t11, Sboot.app.snoc(t13, wy, Con{wz, wrest}), Sboot.app.snoc(acc_vs, wx, Con{wy, Con{wz, wrest}})); %evs : JumpOut5(Ct.Exps.budget(Con{x, Con{y, Con{z, erest}}}), n, top, two, ws_m, gs_r, pg, _, cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most); jump.out5.chain(Ex.add.budget2(x, y), Ct.Exps.budget(Con{z, erest}), Ct.Exps.budget(Con{x, Con{y, Con{z, erest}}}), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, t12, Con{wz, wrest}), cs, bank, Re.Number(n, f), c, k12, m, m13, acc, gs, xs, qs, most, Li.le([Ex.Exp.budget(x), Ex.Exp.budget(y), Ct.Exps.budget(Con{z, erest})], [], Li.P{Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.C{2n}}}, Li.V{2n}}, Li.P{Li.P{Li.V{0n}, Li.C{2n}}, Li.P{Li.P{Li.V{1n}, Li.C{2n}}, Li.V{2n}}}, {==}), hk12, s3_12, jump.put5(Con{z, erest}, Con{wz, wrest}, n, top, two, ws_m, gs_r, pg, vs, acc2, cs, bank, f, t, r, Md.Steps(k12, c, most), m13, pc13, kc13, acc, gs, xs, qs, most, nv, htop, hvs_t, ht_top, (%Equal.sym(Nat, t10, 2n+i, elen2) : Li.Le(Ex.Out.top(Cd.Jump.put(Con{z, erest}, f, _, t, r)), top); htop2), hlen2, hlim2, hsp, hbool, hu, hvzr, hevr, (%Equal.sym(Nat, t10, 2n+i, elen2) : InstrWordsOk(Ex.Out.xs(Cd.Jump.put(Con{z, erest}, f, _, t, r)), n); hiw2), hsi13, hwords13, (%Equal.sym(Nat, t10, 2n+i, elen2) : Bl.Block(Ex.Out.xs(Cd.Jump.put(Con{z, erest}, f, _, t, r)), n, m13, pc13, kc13); hb13), at13))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h12: ArgsRes(n, top, two, ws_m, gs_r, pg, vs, t12, cs, bank, Fr.Alt.of2(cs, top, bank), r2, Ex.add.budget2(x, y), c, m, acc, gs, xs, qs, most) -> JumpOut5(Ct.Exps.budget(Con{x, Con{y, Con{z, erest}}}), n, top, two, ws_m, gs_r, pg, t11, cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most)}(args_two.alt5(n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, x, y, wx, wy, t, r2, c, m, pc, kc, acc, gs, xs, qs, most, nv, hvs_t, ht_top, hto, hacc, hsp, hbool, hu, hvx, hvy, evx, evy, hiw0, hsi, hwords, hb0, at))
    case Nil{} Con{_, _} _ _ _ _ h0 _ _:
      Empty.absurd(JumpOut5(Ct.Exps.budget(es), n, top, two, ws_m, gs_r, pg, Te.append.of3(acc_vs, ws), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most), h0)
    case Con{_, _} Nil{} _ _ _ _ h0 _ _:
      Empty.absurd(JumpOut5(Ct.Exps.budget(es), n, top, two, ws_m, gs_r, pg, Te.append.of3(acc_vs, ws), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most), h0)
    case Con{_, Nil{}} Con{_, Con{_, _}} _ _ _ _ Tuple{_, h0} _ _:
      Empty.absurd(JumpOut5(Ct.Exps.budget(es), n, top, two, ws_m, gs_r, pg, Te.append.of3(acc_vs, ws), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most), h0)
    case Con{_, Con{_, _}} Con{_, Nil{}} _ _ _ _ Tuple{_, h0} _ _:
      Empty.absurd(JumpOut5(Ct.Exps.budget(es), n, top, two, ws_m, gs_r, pg, Te.append.of3(acc_vs, ws), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most), h0)
    case Con{_, Con{_, Nil{}}} Con{_, Con{_, Con{_, _}}} _ _ _ _ Tuple{_, Tuple{_, h0}} _ _:
      Empty.absurd(JumpOut5(Ct.Exps.budget(es), n, top, two, ws_m, gs_r, pg, Te.append.of3(acc_vs, ws), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most), h0)
    case Con{_, Con{_, Con{_, _}}} Con{_, Con{_, Nil{}}} _ _ _ _ Tuple{_, Tuple{_, h0}} _ _:
      Empty.absurd(JumpOut5(Ct.Exps.budget(es), n, top, two, ws_m, gs_r, pg, Te.append.of3(acc_vs, ws), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most), h0)

# 4c.4 End-to-end goto.put.ok5 and goto.put.wrong5
def goto.put.ok5.nil(+n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +wg: Nt.Wd, +place: U32, +arity: U32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(Te.length.of2(acc_vs), top),
  +hsp: Fr.le.of2(cs),
  elo: @+lo: U32 -> @+hi: U32 -> Re.Is(n, wg, lo, hi) -> {lo == place : U32},
  hat: F.At(m, 3, place, arity),
  +hsi: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt.of2(cs, top, bank)),
  hn: Ex.NeedRes(g, False{}, t, Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, Cd.Word32.k{arity}, r),
    n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), vs, cs, bank, wg, Ex.Exp.budget(g), c, m, pc, acc, gs, xs, qs, most)) ->
  JumpOut5(Nat.add(Ex.Exp.budget(g), 3n), n, top, two, ws_m, gs_r, pg, acc_vs, cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+gl, (+gh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rwg, (rmg, (rbg, (nag, (_, (_, (+hut, (_, (+hb1, at1)))))))))))))))))))) = hn
  +sp = List.length(&2, Fr.Saved, cs)
  +rg = Cd.Exp.ref(g, False{}, t)
  +r1 = Cd.Last(Ma.Op.goto{}, rg, Cd.Ref.any{}, 0n, Cd.Word32.k{arity}, r)
  +pc1 = Ex.JumpTarget.need(pc, g, t, r1)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.goto{}, rg, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}
  +hb1a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m1, pc1, kc1) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +hsi1 = state_inv.of_exp(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +hwords1 = words.same_mem.alt(acc_vs, n, sp, top, bank, m, m1, hacc, sm1, hwords)
  +eg = elo(gl)(gh)(rwg)
  +hg1 : Ct.RefVal(rg, n, place, gh, m1, Fr.Fp(sp, top, bank)) =
    (%eg : Ct.RefVal(rg, n, _, gh, m1, Fr.Fp(sp, top, bank));
     ref_val.of_match(rg, n, top, sp, bank, gl, gh, m1, Ct.inv.room(n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), vs, cs, bank, m1, hi1), hsp, ref_bound.mono(rg, Cd.Exp.next(g, False{}, t), top, hut, rbg), rmg, nag))
  +hat1 = Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, place), Me.Read(m, 3, place), Some{arity}, Bl.same3.read(m, m1, place, s3_1), hat)
  jump.step5.fin(Ex.Exp.budget(g), Nat.add(Ex.Exp.budget(g), 3n), n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, place, c, k1, m, m1, acc, gs, xs, qs, most,
    Li.le([Ex.Exp.budget(g)], [], Li.P{Li.V{0n}, Li.C{2n}}, Li.P{Li.V{0n}, Li.C{3n}}, {==}), hk1, s3_1, hsi1,
    goto.step5(n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), vs, acc_vs, cs, bank, rg, place, gh, arity, Ex.Out.xs(r),
      Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most, htop, gs8.of2(n, top, two, ws_m, gs_r, pg, most, vs, cs, bank, m, hsi), hvs, hacc, hsp,
      hi1, state_inv.r5(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), hwords1, hg1, hat1, hb1a, at1))

def goto.put.ok5.one.step2(+n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +y: Nt.Exp, +wy: Nt.Wd, +place: U32, +gh: U32, +arity: U32, +t: Nat, +r: Cd.Out,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(g)), +s3_1: Bl.Same3(m, m1),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(1n+Te.length.of2(acc_vs), top),
  +hlim: Li.Le(1n+Te.length.of2(acc_vs), 32768n),
  +hsp: Fr.le.of2(cs),
  +rbg: Ex.RefBound(Cd.Exp.ref(g, False{}, t), Cd.Exp.next(g, False{}, t)),
  +nag: Ex.NotAny(Cd.Exp.ref(g, False{}, t)),
  +hg_nc: Ct.NonCell(Cd.Exp.ref(g, False{}, t)),
  rmg1: Ex.RefMatch(Cd.Exp.ref(g, False{}, t), n, m1, Fr.fp.of2(cs, top, bank), place, gh),
  hat1: F.At(m1, 3, place, arity),
  +hsi1: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most),
  hwords1: St.Words(acc_vs, n, m1, 0, Fr.Alt.of2(cs, top, bank)),
  hn2: Ex.NeedRes(y, False{}, Cd.Exp.next(g, False{}, t),
    Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, Cd.Exp.next(g, False{}, t)), Te.length.of2(acc_vs), Cd.Word32.k{arity}, r),
    n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), vs, cs, bank, wy, Ex.Exp.budget(y), Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most)) ->
  JumpOut5(Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([y])), n, top, two, ws_m, gs_r, pg, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+kc2, (+yl, (+yh, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (+hi2, (rwy, (rmy, (rby, (nay, (hlvy, (+huv, (+hvt, (_, (+hb2, at2)))))))))))))))))))) = hn2
  +sp = List.length(&2, Fr.Saved, cs)
  +u = Cd.Exp.next(g, False{}, t)
  +rg = Cd.Exp.ref(g, False{}, t)
  +ry = Cd.Exp.ref(y, False{}, u)
  +r2 = Cd.Last(Ma.Op.goto_one{}, rg, ry, Te.length.of2(acc_vs), Cd.Word32.k{arity}, r)
  +pc2 = Ex.JumpTarget.need(pc1, y, u, r2)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.goto_one{}, rg, ry, Te.from_nat.of6(acc_vs), Cd.Word32.k{arity}}
  +hb2a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m2, pc2, kc2) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +hsi2 = state_inv.of_exp(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m1, m2, most, sm2, hi2, hsi1)
  +hacc_le = Li.le([Te.length.of2(acc_vs), top], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hacc, {==}))
  +hwords2 = words.same_mem.alt(acc_vs, n, sp, top, bank, m1, m2, hacc_le, sm2, hwords1)
  +hu_top = K.le.trans(u, Cd.Exp.next(y, False{}, u), top, huv, hvt)
  +rmg2 = Ex.ref.match.keep_below(rg, n, m1, m2, Fr.Fp(sp, top, bank), u, place, gh, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rbg, rmg1)
  +hr2 = Ct.inv.room(n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), vs, cs, bank, m2, hi2)
  +hg2 = ref_val.of_match(rg, n, top, sp, bank, place, gh, m2, hr2, hsp, ref_bound.mono(rg, u, top, hu_top, rbg), rmg2, nag)
  +hy2 = ref_holds.of_match(ry, n, top, sp, bank, wy, yl, yh, m2, hr2, hsp, ref_bound.mono(ry, Cd.Exp.next(y, False{}, u), top, hvt, rby), rwy, rmy, nay)
  +hat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, place), Me.Read(m1, 3, place), Some{arity}, Bl.same3.read(m1, m2, place, s3_2), hat1)
  +hfi = fits20.of_limit(Te.length.of2(acc_vs), Li.le([Te.length.of2(acc_vs)], [Li.f.P12()], Li.V{0n}, Li.C{32768n}, (hlim, {==})))
  jump.step5.fin(Nat.add(Ex.Exp.budget(g), Ex.Exp.budget(y)), Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([y])), n, top, two, ws_m, gs_r, pg, vs, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, c, Nat.add(k1, k2), m, m2, acc, gs, xs, qs, most,
    Li.le([Ex.Exp.budget(g), Ex.Exp.budget(y)], [], Li.P{Li.P{Li.V{0n}, Li.V{1n}}, Li.C{2n}}, Li.P{Li.V{0n}, Li.P{Li.P{Li.V{1n}, Li.C{2n}}, Li.C{3n}}}, {==}),
    Li.le.sum(k1, Ex.Exp.budget(g), k2, Ex.Exp.budget(y), hk1, hk2),
    (%s3_1 : {Mm.Buffers.at(m2, 3) == _ : Maybe<&2, Mm.Buffer>}; s3_2), hsi2,
    goto_one.step5(n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), vs, acc_vs, cs, bank, rg, ry, place, gh, arity, wy, Ex.Out.xs(r),
      Md.Steps.of2(k1, k2, c, most), m2, pc2, kc2, acc, gs, xs, qs, most,
      gs8.of2(n, top, two, ws_m, gs_r, pg, most, vs, cs, bank, m1, hsi1), hvs, hsp, hacc, hfi, hg_nc, noncell.of_leaves(ry, hlvy), hi2, state_inv.r5(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), hwords2, hg2, hy2, hat2, hb2a,
      (%Equal.sym(Md.Cfg, Md.Steps.of2(k1, k2, c, most), Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) :
        Aw.At(_, m2, pc2, Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs); at2)))

def goto.put.ok5.one.step1(+n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +y: Nt.Exp, +wg: Nt.Wd, +wy: Nt.Wd, +place: U32, +arity: U32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_top: Li.Le(t, top),
  +hacc: Li.Le(1n+Te.length.of2(acc_vs), top),
  +hlim: Li.Le(1n+Te.length.of2(acc_vs), 32768n),
  +hsp: Fr.le.of2(cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvy: K.Yes(Nt.Exp.is_valid(y, nv)),
  +evy: {Nt.Exp.run(y, vs, ws_m, gs_r, pg) == Some{wy} : Maybe<&2, Nt.Wd>},
  +hoky: Ex.ExpOk(ScrubExp(y), n),
  elo: @+lo: U32 -> @+hi: U32 -> Re.Is(n, wg, lo, hi) -> {lo == place : U32},
  hat: F.At(m, 3, place, arity),
  +hsi: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt.of2(cs, top, bank)),
  hn1: Ex.NeedRes(g, False{}, t,
    Cd.Exp.need(y, False{}, Cd.Exp.next(g, False{}, t),
      Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, Cd.Exp.next(g, False{}, t)), Te.length.of2(acc_vs), Cd.Word32.k{arity}, r)),
    n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), vs, cs, bank, wg, Ex.Exp.budget(g), c, m, pc, acc, gs, xs, qs, most)) ->
  JumpOut5(Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([y])), n, top, two, ws_m, gs_r, pg, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+gl, (+gh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rwg, (rmg1, (rbg, (nag, (hlvg, (+htu, (+hut, (+htr1, (hb1, at1)))))))))))))))))))) = hn1
  +sp = List.length(&2, Fr.Saved, cs)
  +u = Cd.Exp.next(g, False{}, t)
  +rg = Cd.Exp.ref(g, False{}, t)
  +r2 = Cd.Last(Ma.Op.goto_one{}, rg, Cd.Exp.ref(y, False{}, u), Te.length.of2(acc_vs), Cd.Word32.k{arity}, r)
  +r1 = Te2.need.of2(y, u, r2)
  +pc1 = Ex.JumpTarget.need(pc, g, t, r1)
  +hvs = K.le.trans(List.length(&2, Nt.Wd, vs), t, top, hvs_t, ht_top)
  +hvs_u = K.le.trans(List.length(&2, Nt.Wd, vs), t, u, hvs_t, htu)
  +hsi1 = state_inv.of_exp(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +hacc_le = Li.le([Te.length.of2(acc_vs), top], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hacc, {==}))
  +hwords1 = words.same_mem.alt(acc_vs, n, sp, top, bank, m, m1, hacc_le, sm1, hwords)
  +eg = elo(gl)(gh)(rwg)
  +rmg1p : Ex.RefMatch(rg, n, m1, Fr.Fp(sp, top, bank), place, gh) = (%eg : Ex.RefMatch(rg, n, m1, Fr.Fp(sp, top, bank), _, gh); rmg1)
  +hat1 = Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, place), Me.Read(m, 3, place), Some{arity}, Bl.same3.read(m, m1, place, s3_1), hat)
  goto.put.ok5.one.step2(n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, g, y, wy, place, gh, arity, t, r, c, k1, m, m1, pc1, acc, gs, xs, qs, most,
    hk1, s3_1, hvs, hacc, hlim, hsp, rbg, nag, noncell.of_leaves(rg, hlvg), rmg1p, hat1, hsi1, hwords1,
    exp.need.of_code(y, False{}, u, r2, n, top, two, ws_m, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wy, Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most, nv,
      gs8.of2(n, top, two, ws_m, gs_r, pg, most, vs, cs, bank, m, hsi), hvs_u, hut, htr1, hsp, hbool, hu, hvy, hoky, evy, hi1, hb1, at1))

# LAW: End-to-end Cd.Goto.put (arity match) preserving StateInv in 1 <= k <= budget(g) + Exps.budget(es) steps
def goto.put.ok5(es: List<&2, Nt.Exp>, ws: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +wg: Nt.Wd, +place: U32, +arity: U32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top),
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Goto.put(es, g, Cd.Word32.k{arity}, Te.length.of2(acc_vs), t, r)), top),
  +hlen: Li.Le(Nat.add(Te.length.of2(acc_vs), List.length(&2, Nt.Wd, ws)), top),
  +hlim: Li.Le(Nat.add(Te.length.of2(acc_vs), List.length(&2, Nt.Wd, ws)), 32768n),
  +hsp: Fr.le.of2(cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvg: K.Yes(Nt.Exp.is_valid(g, nv)),
  +hv: K.Yes(Nt.Exp.all_valid(es, nv)),
  +evg: {Nt.Exp.run(g, vs, ws_m, gs_r, pg) == Some{wg} : Maybe<&2, Nt.Wd>},
  +hev: ExpsEval(es, ws, vs, ws_m, gs_r, pg),
  elo: @+lo: U32 -> @+hi: U32 -> Re.Is(n, wg, lo, hi) -> {lo == place : U32},
  hat: F.At(m, 3, place, arity),
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Goto.put(es, g, Cd.Word32.k{arity}, Te.length.of2(acc_vs), t, r)), n),
  +hsi: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt.of2(cs, top, bank)),
  hb: Bl.Block(Ex.Out.xs(Cd.Goto.put(es, g, Cd.Word32.k{arity}, Te.length.of2(acc_vs), t, r)), n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs, xs, qs)) ->
  JumpOut5(Ct.add.budget(g, es), n, top, two, ws_m, gs_r, pg, Te.append.of3(acc_vs, ws), cs, bank, place, c, m, acc, gs, xs, qs, most):
  match es ws htop_o hlen hlim hv hev hiw hb:
    case Nil{} Nil{} hto hle _ _ _ hiw0 hb0:
      +hacc : Li.Le(Te.length.of2(acc_vs), top) = (%K.add.zero(Te.length.of2(acc_vs)) : Li.Le(_, top); hle)
      +hvs = K.le.trans(List.length(&2, Nt.Wd, vs), t, top, hvs_t, ht_top)
      +r1 = Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, Cd.Word32.k{arity}, r)
      +hokg = K.p2.fst(Ex.ExpOk(ScrubExp(g), n), InstrWordsOk(Ex.Out.xs(r), n),
        need.ok.one(g, False{}, t, Ma.Op.goto{}, Cd.Ref.any{}, 0, Cd.Word32.k{arity}, r, n, nv, hbool, hvg, hiw0))
      %Equal.sym(List<&2, Nt.Wd>, Te.append.of3(acc_vs, es), acc_vs, K.app.nil(Nt.Wd, acc_vs)) :
        JumpOut5(Nat.add(Ex.Exp.budget(g), 3n), n, top, two, ws_m, gs_r, pg, _, cs, bank, place, c, m, acc, gs, xs, qs, most)
      goto.put.ok5.nil(n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, g, wg, place, arity, t, r, c, m, pc, acc, gs, xs, qs, most,
        htop, hvs, hacc, hsp, elo, hat, hsi, hwords,
        exp.need.of_code(g, False{}, t, r1, n, top, two, ws_m, gs_r, pg, U32.to_nat(most), es, vs, cs, bank, wg, c, m, pc, kc, acc, gs, xs, qs, most, nv,
          gs8.of2(n, top, two, ws_m, gs_r, pg, most, vs, cs, bank, m, hsi), hvs_t, ht_top, hto, hsp, hbool, hu, hvg, hokg, evg,
          state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb0, at))
    case Con{+y, Nil{}} Con{+wy, Nil{}} hto hle hli hv0 Tuple{evy, _} hiw0 hb0:
      +hvy = K.and.l(Nt.Exp.is_valid(y, nv), True{}, hv0)
      +hacc : Li.Le(1n+Te.length.of2(acc_vs), top) = (%K.add.comm(Te.length.of2(acc_vs), 1n) : Li.Le(_, top); hle)
      +hlim1 : Li.Le(1n+Te.length.of2(acc_vs), 32768n) = (%K.add.comm(Te.length.of2(acc_vs), 1n) : Li.Le(_, 32768n); hli)
      +u = Cd.Exp.next(g, False{}, t)
      +r2 = Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), Te.length.of2(acc_vs), Cd.Word32.k{arity}, r)
      +r1 = Te2.need.of2(y, u, r2)
      +sg = need.ok.two(g, False{}, t, y, False{}, u, Ma.Op.goto_one{}, Te.from_nat.of6(acc_vs), Cd.Word32.k{arity}, r, n, nv, hbool, hvg, hvy, hiw0)
      +hokg = K.p2.fst(Ex.ExpOk(ScrubExp(g), n), p2.ExpOk(y, n, r), sg)
      +hoky = K.p2.fst(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n), K.p2.snd(Ex.ExpOk(ScrubExp(g), n), p2.ExpOk(y, n, r), sg))
      %Ct.snoc.app(acc_vs, wy) :
        JumpOut5(Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([y])), n, top, two, ws_m, gs_r, pg, _, cs, bank, place, c, m, acc, gs, xs, qs, most)
      goto.put.ok5.one.step1(n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, g, y, wg, wy, place, arity, t, r, c, m, pc, acc, gs, xs, qs, most, nv,
        hvs_t, ht_top, hacc, hlim1, hsp, hbool, hu, hvy, evy, hoky, elo, hat, hsi, hwords,
        exp.need.of_code(g, False{}, t, r1, n, top, two, ws_m, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wg, c, m, pc, kc, acc, gs, xs, qs, most, nv,
          gs8.of2(n, top, two, ws_m, gs_r, pg, most, vs, cs, bank, m, hsi), hvs_t, ht_top, hto, hsp, hbool, hu, hvg, hokg, evg,
          state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb0, at))
    case Con{+x, Con{+y, Nil{}}} Con{+wx, Con{+wy, Nil{}}} hto hle hli hv0 Tuple{evx, Tuple{evy, _}} hiw0 hb0:
      +t2 = Nt.Wds.snoc(acc_vs, wx)
      +i = Te.length.of2(acc_vs)
      +hvx = K.and.l(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid([y], nv), hv0)
      +hvy_all = K.and.r(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid([y], nv), hv0)
      +hacc = Li.le([i, top], [Li.F{Li.P{Li.V{0n}, Li.C{2n}}, Li.V{1n}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}, (hle, {==}))
      +acc1 = t2
      -t1 = List.length(&2, Nt.Wd, acc1)
      +elen1 = Ct.snoc.len(acc_vs, wx)
      +hlen1 : Li.Le(Nat.add(t1, 1n), top) =
        (%Equal.sym(Nat, t1, 1n+i, elen1) : Li.Le(Nat.add(_, 1n), top);
         Li.le([i, top], [Li.F{Li.P{Li.V{0n}, Li.C{2n}}, Li.V{1n}}], Li.P{Li.P{Li.C{1n}, Li.V{0n}}, Li.C{1n}}, Li.V{1n}, (hle, {==})))
      +hlim1 : Li.Le(Nat.add(t1, 1n), 32768n) =
        (%Equal.sym(Nat, t1, 1n+i, elen1) : Li.Le(Nat.add(_, 1n), 32768n);
         Li.le([i], [Li.F{Li.P{Li.V{0n}, Li.C{2n}}, Li.C{32768n}}], Li.P{Li.P{Li.C{1n}, Li.V{0n}}, Li.C{1n}}, Li.C{32768n}, (hli, {==})))
      +r2 = Cd.Goto.put([y], g, Cd.Word32.k{arity}, 1n+i, t, r)
      +htop2 = K.le.trans(Ex.Out.top(r2), Ex.Out.top(Cd.Args.one(Ma.Op.arg{}, x, i, t, r2)), top, out.top.args_one.ge(Ma.Op.arg{}, x, i, t, r2), hto)
      +hiw2 = K.p2.snd(Ex.ExpOk(ScrubExp(x), n), InstrWordsOk.xs(r2, n),
        need.ok.one(x, True{}, t, Ma.Op.arg{}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}, r2, n, nv, hbool, hvx, hiw0))
      {\{Tuple: +k1 => \{Tuple: +m12 => \{Tuple: +pc12 => \{Tuple: +kc12 => \{Tuple: hk1 => \{Tuple: +s3_12 => \{Tuple: hsi12 => \{Tuple: hwords12 => \{Tuple: hb12 => at12 => (%Sboot.app.snoc(acc_vs, wx, [wy]) : JumpOut5(Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([x, y])), n, top, two, ws_m, gs_r, pg, _, cs, bank, place, c, m, acc, gs, xs, qs, most); jump.out5.chain(Nat.add(Ex.Exp.budget(x), 2n), Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([y])), Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([x, y])), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, t2, [wy]), cs, bank, place, c, k1, m, m12, acc, gs, xs, qs, most, Li.le([Ex.Exp.budget(g), Ex.Exp.budget(x), Ct.Exps.budget([y])], [], Li.P{Li.P{Li.V{1n}, Li.C{2n}}, Li.P{Li.V{0n}, Li.V{2n}}}, Li.P{Li.V{0n}, Li.P{Li.P{Li.V{1n}, Li.C{2n}}, Li.V{2n}}}, {==}), hk1, s3_12, goto.put.ok5([y], [wy], n, top, two, ws_m, gs_r, pg, vs, acc1, cs, bank, g, wg, place, arity, t, r, Md.Steps(k1, c, most), m12, pc12, kc12, acc, gs, xs, qs, most, nv, htop, hvs_t, ht_top, (%Equal.sym(Nat, t1, 1n+i, elen1) : Li.Le(Ex.Out.top(Cd.Goto.put([y], g, Cd.Word32.k{arity}, _, t, r)), top); htop2), hlen1, hlim1, hsp, hbool, hu, hvg, hvy_all, evg, (evy, Unit{}), elo, (%hat : {Me.Read(m12, 3, place) == _ : Maybe<&2, U32>}; Bl.same3.read(m, m12, place, s3_12)), (%Equal.sym(Nat, t1, 1n+i, elen1) : InstrWordsOk(Ex.Out.xs(Cd.Goto.put([y], g, Cd.Word32.k{arity}, _, t, r)), n); hiw2), hsi12, hwords12, (%Equal.sym(Nat, t1, 1n+i, elen1) : Bl.Block(Ex.Out.xs(Cd.Goto.put([y], g, Cd.Word32.k{arity}, _, t, r)), n, m12, pc12, kc12); hb12), at12))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h12: ArgsRes(n, top, two, ws_m, gs_r, pg, vs, t2, cs, bank, Fr.Alt.of2(cs, top, bank), r2, Nat.add(Ex.Exp.budget(x), 2n), c, m, acc, gs, xs, qs, most) -> JumpOut5(Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([x, y])), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, [wx, wy]), cs, bank, place, c, m, acc, gs, xs, qs, most)}(args_one.alt5(n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, x, wx, t, r2, c, m, pc, kc, acc, gs, xs, qs, most, nv, hvs_t, ht_top, hto, hacc, hsp, hbool, hu, hvx, evx, hiw0, hsi, hwords, hb0, at))
    case Con{+x, Con{+y, Con{+z, +erest}}} Con{+wx, Con{+wy, Con{+wz, +wrest}}} hto hle hli hv0 Tuple{evx, Tuple{evy, hevr}} hiw0 hb0:
      +t6 = Nt.Wds.snoc(acc_vs, wx)
      +t5 = Te.snoc.snoc(acc_vs, wx, wy)
      -t4 = List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}})
      +i = Te.length.of2(acc_vs)
      +hvx = K.and.l(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid(Con{y, Con{z, erest}}, nv), hv0)
      +hvyz = K.and.r(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid(Con{y, Con{z, erest}}, nv), hv0)
      +hvy = K.and.l(Nt.Exp.is_valid(y, nv), Nt.Exp.all_valid(Con{z, erest}, nv), hvyz)
      +hvzr = K.and.r(Nt.Exp.is_valid(y, nv), Nt.Exp.all_valid(Con{z, erest}, nv), hvyz)
      +hacc = Li.le([i, List.length(&2, Nt.Wd, wrest), top], [Li.F{Li.p.V4(), Li.V{2n}}], Li.P{Li.C{2n}, Li.V{0n}}, Li.V{2n}, (hle, {==}))
      +acc2 = t5
      -t3 = List.length(&2, Nt.Wd, acc2)
      +elen2 : {t3 == 2n+i : Nat} =
        %Ct.snoc.len(acc_vs, wx) : {t3 == 1n+_ : Nat}
        Ct.snoc.len(t6, wy)
      +hlen2 : Li.Le(add.of3(acc2, wrest), top) =
        (%Equal.sym(Nat, t3, 2n+i, elen2) : Li.Le(Nat.add(_, 1n+List.length(&2, Nt.Wd, wrest)), top);
         Li.le([i, List.length(&2, Nt.Wd, wrest), top], [Li.F{Li.p.V4(), Li.V{2n}}], Li.p.P10(), Li.V{2n}, (hle, {==})))
      +hlim2 : Li.Le(add.of3(acc2, wrest), 32768n) =
        (%Equal.sym(Nat, t3, 2n+i, elen2) : Li.Le(Nat.add(_, 1n+List.length(&2, Nt.Wd, wrest)), 32768n);
         Li.le([i, List.length(&2, Nt.Wd, wrest)], [Li.F{Li.p.V4(), Li.C{32768n}}], Li.p.P10(), Li.C{32768n}, (hli, {==})))
      +r2 = Cd.Goto.put(Con{z, erest}, g, Cd.Word32.k{arity}, 2n+i, t, r)
      +htop2 = K.le.trans(Ex.Out.top(r2), Ex.Out.top(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, r2)), top, out.top.args_two.ge(Ma.Op.arg_two{}, x, y, i, t, r2), hto)
      +u = Cd.Exp.next(x, True{}, t)
      +ok2 = Cd.Exp.ok2(x, True{}, t)
      +hiw2 = K.p2.snd(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk.xs(r2, n),
        K.p2.snd(Ex.ExpOk(ScrubExp(x), n), p2.ScrubExp(y, n, r2),
          need.ok.two(x, True{}, t, y, ok2, u, Ma.Op.arg_two{}, 0, Cd.Word32.k{U32.from_nat(i)}, r2, n, nv, hbool, hvx, hvy, hiw0)))
      {\{Tuple: +k12 => \{Tuple: +m13 => \{Tuple: +pc13 => \{Tuple: +kc13 => \{Tuple: hk12 => \{Tuple: +s3_13 => \{Tuple: hsi13 => \{Tuple: hwords13 => \{Tuple: hb13 => at13 => (+evs : {List.append(&2, Nt.Wd, t5, Con{wz, wrest}) == t4 : List<&2, Nt.Wd>} = Equal.trans(List<&2, Nt.Wd>, List.append(&2, Nt.Wd, t5, Con{wz, wrest}), List.append(&2, Nt.Wd, t6, Con{wy, Con{wz, wrest}}), t4, Sboot.app.snoc(t6, wy, Con{wz, wrest}), Sboot.app.snoc(acc_vs, wx, Con{wy, Con{wz, wrest}})); %evs : JumpOut5(Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(Con{x, Con{y, Con{z, erest}}})), n, top, two, ws_m, gs_r, pg, _, cs, bank, place, c, m, acc, gs, xs, qs, most); jump.out5.chain(Ex.add.budget2(x, y), Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(Con{z, erest})), Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(Con{x, Con{y, Con{z, erest}}})), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, t5, Con{wz, wrest}), cs, bank, place, c, k12, m, m13, acc, gs, xs, qs, most, Li.le([Ex.Exp.budget(g), Ex.Exp.budget(x), Ex.Exp.budget(y), Ct.Exps.budget(Con{z, erest})], [], Li.P{Li.P{Li.V{1n}, Li.P{Li.V{2n}, Li.C{2n}}}, Li.P{Li.V{0n}, Li.V{3n}}}, Li.P{Li.V{0n}, Li.P{Li.P{Li.V{1n}, Li.C{2n}}, Li.P{Li.P{Li.V{2n}, Li.C{2n}}, Li.V{3n}}}}, {==}), hk12, s3_13, goto.put.ok5(Con{z, erest}, Con{wz, wrest}, n, top, two, ws_m, gs_r, pg, vs, acc2, cs, bank, g, wg, place, arity, t, r, Md.Steps(k12, c, most), m13, pc13, kc13, acc, gs, xs, qs, most, nv, htop, hvs_t, ht_top, (%Equal.sym(Nat, t3, 2n+i, elen2) : Li.Le(Ex.Out.top(Cd.Goto.put(Con{z, erest}, g, Cd.Word32.k{arity}, _, t, r)), top); htop2), hlen2, hlim2, hsp, hbool, hu, hvg, hvzr, evg, hevr, elo, (%hat : {Me.Read(m13, 3, place) == _ : Maybe<&2, U32>}; Bl.same3.read(m, m13, place, s3_13)), (%Equal.sym(Nat, t3, 2n+i, elen2) : InstrWordsOk(Ex.Out.xs(Cd.Goto.put(Con{z, erest}, g, Cd.Word32.k{arity}, _, t, r)), n); hiw2), hsi13, hwords13, (%Equal.sym(Nat, t3, 2n+i, elen2) : Bl.Block(Ex.Out.xs(Cd.Goto.put(Con{z, erest}, g, Cd.Word32.k{arity}, _, t, r)), n, m13, pc13, kc13); hb13), at13))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h13: ArgsRes(n, top, two, ws_m, gs_r, pg, vs, t5, cs, bank, Fr.Alt.of2(cs, top, bank), r2, Ex.add.budget2(x, y), c, m, acc, gs, xs, qs, most) -> JumpOut5(Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(Con{x, Con{y, Con{z, erest}}})), n, top, two, ws_m, gs_r, pg, t4, cs, bank, place, c, m, acc, gs, xs, qs, most)}(args_two.alt5(n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, x, y, wx, wy, t, r2, c, m, pc, kc, acc, gs, xs, qs, most, nv, hvs_t, ht_top, hto, hacc, hsp, hbool, hu, hvx, hvy, evx, evy, hiw0, hsi, hwords, hb0, at))
    case Nil{} Con{_, _} _ _ _ _ h0 _ _:
      Empty.absurd(JumpOut5(Ct.add.budget(g, es), n, top, two, ws_m, gs_r, pg, Te.append.of3(acc_vs, ws), cs, bank, place, c, m, acc, gs, xs, qs, most), h0)
    case Con{_, _} Nil{} _ _ _ _ h0 _ _:
      Empty.absurd(JumpOut5(Ct.add.budget(g, es), n, top, two, ws_m, gs_r, pg, Te.append.of3(acc_vs, ws), cs, bank, place, c, m, acc, gs, xs, qs, most), h0)
    case Con{_, Nil{}} Con{_, Con{_, _}} _ _ _ _ Tuple{_, h0} _ _:
      Empty.absurd(JumpOut5(Ct.add.budget(g, es), n, top, two, ws_m, gs_r, pg, Te.append.of3(acc_vs, ws), cs, bank, place, c, m, acc, gs, xs, qs, most), h0)
    case Con{_, Con{_, _}} Con{_, Nil{}} _ _ _ _ Tuple{_, h0} _ _:
      Empty.absurd(JumpOut5(Ct.add.budget(g, es), n, top, two, ws_m, gs_r, pg, Te.append.of3(acc_vs, ws), cs, bank, place, c, m, acc, gs, xs, qs, most), h0)
    case Con{_, Con{_, Nil{}}} Con{_, Con{_, Con{_, _}}} _ _ _ _ Tuple{_, Tuple{_, h0}} _ _:
      Empty.absurd(JumpOut5(Ct.add.budget(g, es), n, top, two, ws_m, gs_r, pg, Te.append.of3(acc_vs, ws), cs, bank, place, c, m, acc, gs, xs, qs, most), h0)
    case Con{_, Con{_, Con{_, _}}} Con{_, Con{_, Nil{}}} _ _ _ _ Tuple{_, Tuple{_, h0}} _ _:
      Empty.absurd(JumpOut5(Ct.add.budget(g, es), n, top, two, ws_m, gs_r, pg, Te.append.of3(acc_vs, ws), cs, bank, place, c, m, acc, gs, xs, qs, most), h0)

# TrapOut5 for goto.put.wrong5 and trap
def TrapOut5(+bound: Nat, -c: Md.Cfg, +most: U32) -> Data:
  Sigma<&2, &2, Nat, k =>
    K.P2(L.Le(k, bound), {Md.Steps(k, c, most) == Md.end.no_result() : Md.Cfg})>

def trap.out5.chain(+b1: Nat, +b2: Nat, +bt: Nat, +c: Md.Cfg, +k1: Nat, +most: U32,
  +hle: L.Le(Nat.add(b1, b2), bt), +hk1: L.Le(k1, b1),
  h2: TrapOut5(b2, Md.Steps(k1, c, most), most)) -> TrapOut5(bt, c, most):
  (+k2, (+hk2, hend)) = h2
  (Nat.add(k1, k2),
    (K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bt, Li.le.sum(k1, b1, k2, b2, hk1, hk2), hle),
     (%hend : {Md.Steps.of2(k1, k2, c, most) == _ : Md.Cfg}; Hs.steps.add(k1, k2, c, most))))

def goto.put.wrong5.nil(+n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +wg: Nt.Wd, +place: U32, +arity: U32, +f_arity: U32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top), +hsp: Fr.le.of2(cs),
  elo: @+lo: U32 -> @+hi: U32 -> Re.Is(n, wg, lo, hi) -> {lo == place : U32},
  hat: F.At(m, 3, place, f_arity), +ne: K.No(U32.is_eq(f_arity, arity)),
  hn: Ex.NeedRes(g, False{}, t, Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, Cd.Word32.k{arity}, r),
    n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), vs, cs, bank, wg, Ex.Exp.budget(g), c, m, pc, acc, gs, xs, qs, most)) ->
  TrapOut5(Nat.add(Ex.Exp.budget(g), 3n), c, most):
  (+k1, (+m1, (+kc1, (+gl, (+gh, (+hk1, (+s3_1, (_, (_, (_, (+hi1, (rwg, (rmg, (rbg, (nag, (_, (_, (+hut, (_, (+hb1, at1)))))))))))))))))))) = hn
  +sp = List.length(&2, Fr.Saved, cs)
  +rg = Cd.Exp.ref(g, False{}, t)
  +r1 = Cd.Last(Ma.Op.goto{}, rg, Cd.Ref.any{}, 0n, Cd.Word32.k{arity}, r)
  +pc1 = Ex.JumpTarget.need(pc, g, t, r1)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.goto{}, rg, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}
  +hb1a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m1, pc1, kc1) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +eg = elo(gl)(gh)(rwg)
  +hg1 : Ct.RefVal(rg, n, place, gh, m1, Fr.Fp(sp, top, bank)) =
    (%eg : Ct.RefVal(rg, n, _, gh, m1, Fr.Fp(sp, top, bank));
     ref_val.of_match(rg, n, top, sp, bank, gl, gh, m1, Ct.inv.room(n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), vs, cs, bank, m1, hi1), hsp, ref_bound.mono(rg, Cd.Exp.next(g, False{}, t), top, hut, rbg), rmg, nag))
  +hat1 = Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, place), Me.Read(m, 3, place), Some{f_arity}, Bl.same3.read(m, m1, place, s3_1), hat)
  trap.out5.chain(Ex.Exp.budget(g), 3n, Nat.add(Ex.Exp.budget(g), 3n), c, k1, most, K.le.refl(Nat.add(Ex.Exp.budget(g), 3n)), hk1,
    Ct.goto.wrong.step(n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), vs, cs, bank, rg, place, gh, arity, f_arity, Ex.Out.xs(r),
      Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most, htop, hsp, hi1, hg1, hat1, ne, hb1a, at1))

def goto.put.wrong5.one.step2(+n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +y: Nt.Exp, +wy: Nt.Wd, +place: U32, +gh: U32, +arity: U32, +f_arity: U32, +t: Nat, +r: Cd.Out,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(g)),
  +htop: Li.Le(1n, top), +hlim: Li.Le(1n+Te.length.of2(acc_vs), 32768n),
  +hsp: Fr.le.of2(cs),
  +rbg: Ex.RefBound(Cd.Exp.ref(g, False{}, t), Cd.Exp.next(g, False{}, t)),
  +nag: Ex.NotAny(Cd.Exp.ref(g, False{}, t)),
  +hg_nc: Ct.NonCell(Cd.Exp.ref(g, False{}, t)),
  rmg1: Ex.RefMatch(Cd.Exp.ref(g, False{}, t), n, m1, Fr.fp.of2(cs, top, bank), place, gh),
  hat1: F.At(m1, 3, place, f_arity), +ne: K.No(U32.is_eq(f_arity, arity)),
  hn2: Ex.NeedRes(y, False{}, Cd.Exp.next(g, False{}, t),
    Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, Cd.Exp.next(g, False{}, t)), Te.length.of2(acc_vs), Cd.Word32.k{arity}, r),
    n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), vs, cs, bank, wy, Ex.Exp.budget(y), Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most)) ->
  TrapOut5(Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([y])), c, most):
  (+k2, (+m2, (+kc2, (+yl, (+yh, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (+hi2, (_, (rmy, (rby, (nay, (hlvy, (+huv, (+hvt, (_, (+hb2, at2)))))))))))))))))))) = hn2
  +sp = List.length(&2, Fr.Saved, cs)
  +u = Cd.Exp.next(g, False{}, t)
  +rg = Cd.Exp.ref(g, False{}, t)
  +ry = Cd.Exp.ref(y, False{}, u)
  +r2 = Cd.Last(Ma.Op.goto_one{}, rg, ry, Te.length.of2(acc_vs), Cd.Word32.k{arity}, r)
  +pc2 = Ex.JumpTarget.need(pc1, y, u, r2)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.goto_one{}, rg, ry, Te.from_nat.of6(acc_vs), Cd.Word32.k{arity}}
  +hb2a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m2, pc2, kc2) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +hu_top = K.le.trans(u, Cd.Exp.next(y, False{}, u), top, huv, hvt)
  +rmg2 = Ex.ref.match.keep_below(rg, n, m1, m2, Fr.Fp(sp, top, bank), u, place, gh, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rbg, rmg1)
  +hr2 = Ct.inv.room(n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), vs, cs, bank, m2, hi2)
  +hg2 = ref_val.of_match(rg, n, top, sp, bank, place, gh, m2, hr2, hsp, ref_bound.mono(rg, u, top, hu_top, rbg), rmg2, nag)
  +hy2 = ref_val.of_match(ry, n, top, sp, bank, yl, yh, m2, hr2, hsp, ref_bound.mono(ry, Cd.Exp.next(y, False{}, u), top, hvt, rby), rmy, nay)
  +hat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, place), Me.Read(m1, 3, place), Some{f_arity}, Bl.same3.read(m1, m2, place, s3_2), hat1)
  +hfi = fits20.of_limit(Te.length.of2(acc_vs), Li.le([Te.length.of2(acc_vs)], [Li.f.P12()], Li.V{0n}, Li.C{32768n}, (hlim, {==})))
  +h23 = trap.out5.chain(Ex.Exp.budget(y), 3n, Nat.add(Ex.Exp.budget(y), 3n), Md.Steps(k1, c, most), k2, most, K.le.refl(Nat.add(Ex.Exp.budget(y), 3n)), hk2,
    Ct.goto_one.wrong.step(n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), vs, cs, bank, rg, ry, Te.length.of2(acc_vs), place, gh, yl, yh, arity, f_arity, Ex.Out.xs(r),
      Md.Steps.of3(k2, k1, c, most), m2, pc2, kc2, acc, gs, xs, qs, most, htop, hsp, hfi, hg_nc, noncell.of_leaves(ry, hlvy), hi2, hg2, hy2, hat2, ne, hb2a, at2))
  trap.out5.chain(Ex.Exp.budget(g), Nat.add(Ex.Exp.budget(y), 3n), Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([y])), c, k1, most,
    Li.le([Ex.Exp.budget(g), Ex.Exp.budget(y)], [], Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.C{3n}}}, Li.P{Li.V{0n}, Li.P{Li.P{Li.V{1n}, Li.C{2n}}, Li.C{3n}}}, {==}), hk1, h23)

def goto.put.wrong5.one.step1(+n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +y: Nt.Exp, +wg: Nt.Wd, +wy: Nt.Wd, +place: U32, +arity: U32, +f_arity: U32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top), +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t),
  +hlim: Li.Le(1n+Te.length.of2(acc_vs), 32768n),
  +hsp: Fr.le.of2(cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvy: K.Yes(Nt.Exp.is_valid(y, nv)),
  +evy: {Nt.Exp.run(y, vs, ws_m, gs_r, pg) == Some{wy} : Maybe<&2, Nt.Wd>},
  +hoky: Ex.ExpOk(ScrubExp(y), n),
  elo: @+lo: U32 -> @+hi: U32 -> Re.Is(n, wg, lo, hi) -> {lo == place : U32},
  hat: F.At(m, 3, place, f_arity), +ne: K.No(U32.is_eq(f_arity, arity)),
  +hsi: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hn1: Ex.NeedRes(g, False{}, t,
    Cd.Exp.need(y, False{}, Cd.Exp.next(g, False{}, t),
      Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, Cd.Exp.next(g, False{}, t)), Te.length.of2(acc_vs), Cd.Word32.k{arity}, r)),
    n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), vs, cs, bank, wg, Ex.Exp.budget(g), c, m, pc, acc, gs, xs, qs, most)) ->
  TrapOut5(Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([y])), c, most):
  (+k1, (+m1, (+kc1, (+gl, (+gh, (+hk1, (+s3_1, (_, (_, (_, (+hi1, (rwg, (rmg1, (rbg, (nag, (hlvg, (+htu, (+hut, (+htr1, (hb1, at1)))))))))))))))))))) = hn1
  +sp = List.length(&2, Fr.Saved, cs)
  +u = Cd.Exp.next(g, False{}, t)
  +rg = Cd.Exp.ref(g, False{}, t)
  +r2 = Cd.Last(Ma.Op.goto_one{}, rg, Cd.Exp.ref(y, False{}, u), Te.length.of2(acc_vs), Cd.Word32.k{arity}, r)
  +r1 = Te2.need.of2(y, u, r2)
  +pc1 = Ex.JumpTarget.need(pc, g, t, r1)
  +hvs_u = K.le.trans(List.length(&2, Nt.Wd, vs), t, u, hvs_t, htu)
  +eg = elo(gl)(gh)(rwg)
  +rmg1p : Ex.RefMatch(rg, n, m1, Fr.Fp(sp, top, bank), place, gh) = (%eg : Ex.RefMatch(rg, n, m1, Fr.Fp(sp, top, bank), _, gh); rmg1)
  +hat1 = Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, place), Me.Read(m, 3, place), Some{f_arity}, Bl.same3.read(m, m1, place, s3_1), hat)
  goto.put.wrong5.one.step2(n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, g, y, wy, place, gh, arity, f_arity, t, r, c, k1, m, m1, pc1, acc, gs, xs, qs, most,
    hk1, htop, hlim, hsp, rbg, nag, noncell.of_leaves(rg, hlvg), rmg1p, hat1, ne,
    exp.need.of_code(y, False{}, u, r2, n, top, two, ws_m, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wy, Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most, nv,
      gs8.of2(n, top, two, ws_m, gs_r, pg, most, vs, cs, bank, m, hsi), hvs_u, hut, htr1, hsp, hbool, hu, hvy, hoky, evy, hi1, hb1, at1))

def goto.put.wrong5.args(+b1: Nat, +b2: Nat, +bt: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +r2: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: L.Le(Nat.add(b1, b2), bt),
  h1: ArgsRes(n, top, two, ws_m, gs_r, pg, vs, acc_out, cs, bank, Fr.Alt.of2(cs, top, bank), r2, b1, c, m, acc, gs, xs, qs, most),
  rec: @+c1: Md.Cfg -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 -> Bl.Same3(m, m1) ->
    StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most) ->
    St.Words(acc_out, n, m1, 0, Fr.Alt.of2(cs, top, bank)) ->
    Bl.Block(Ex.Out.xs(r2), n, m1, pc1, kc1) ->
    Fr.at.Fp(c1, m1, pc1, cs, top, bank, two, acc, gs, xs, qs) ->
    TrapOut5(b2, c1, most)) ->
  TrapOut5(bt, c, most):
  (+k1, (+m1, (+pc1, (+kc1, (+hk1, (+s3_1, (hsi1, (hwords1, (hb1, at1))))))))) = h1
  trap.out5.chain(b1, b2, bt, c, k1, most, hle, hk1, rec(Md.Steps(k1, c, most))(m1)(pc1)(kc1)(s3_1)(hsi1)(hwords1)(hb1)(at1))

# LAW: End-to-end Cd.Goto.put (arity mismatch) traps with Outcome.no_result in <= budget(g) + Exps.budget(es) steps
def goto.put.wrong5(es: List<&2, Nt.Exp>, ws: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +wg: Nt.Wd, +place: U32, +arity: U32, +f_arity: U32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top),
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Goto.put(es, g, Cd.Word32.k{arity}, Te.length.of2(acc_vs), t, r)), top),
  +hlen: Li.Le(Nat.add(Te.length.of2(acc_vs), List.length(&2, Nt.Wd, ws)), top),
  +hlim: Li.Le(Nat.add(Te.length.of2(acc_vs), List.length(&2, Nt.Wd, ws)), 32768n),
  +hsp: Fr.le.of2(cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvg: K.Yes(Nt.Exp.is_valid(g, nv)),
  +hv: K.Yes(Nt.Exp.all_valid(es, nv)),
  +evg: {Nt.Exp.run(g, vs, ws_m, gs_r, pg) == Some{wg} : Maybe<&2, Nt.Wd>},
  +hev: ExpsEval(es, ws, vs, ws_m, gs_r, pg),
  elo: @+lo: U32 -> @+hi: U32 -> Re.Is(n, wg, lo, hi) -> {lo == place : U32},
  hat: F.At(m, 3, place, f_arity), +ne: K.No(U32.is_eq(f_arity, arity)),
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Goto.put(es, g, Cd.Word32.k{arity}, Te.length.of2(acc_vs), t, r)), n),
  +hsi: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt.of2(cs, top, bank)),
  hb: Bl.Block(Ex.Out.xs(Cd.Goto.put(es, g, Cd.Word32.k{arity}, Te.length.of2(acc_vs), t, r)), n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs, xs, qs)) ->
  TrapOut5(Ct.add.budget(g, es), c, most):
  match es ws htop_o hlen hlim hv hev hiw hb:
    case Nil{} Nil{} hto _ _ _ _ hiw0 hb0:
      +r1 = Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, Cd.Word32.k{arity}, r)
      +hokg = K.p2.fst(Ex.ExpOk(ScrubExp(g), n), InstrWordsOk(Ex.Out.xs(r), n),
        need.ok.one(g, False{}, t, Ma.Op.goto{}, Cd.Ref.any{}, 0, Cd.Word32.k{arity}, r, n, nv, hbool, hvg, hiw0))
      goto.put.wrong5.nil(n, top, two, ws_m, gs_r, pg, vs, cs, bank, g, wg, place, arity, f_arity, t, r, c, m, pc, acc, gs, xs, qs, most, htop, hsp, elo, hat, ne,
        exp.need.of_code(g, False{}, t, r1, n, top, two, ws_m, gs_r, pg, U32.to_nat(most), es, vs, cs, bank, wg, c, m, pc, kc, acc, gs, xs, qs, most, nv,
          gs8.of2(n, top, two, ws_m, gs_r, pg, most, vs, cs, bank, m, hsi), hvs_t, ht_top, hto, hsp, hbool, hu, hvg, hokg, evg,
          state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb0, at))
    case Con{+y, Nil{}} Con{+wy, Nil{}} hto _ hli hv0 Tuple{evy, _} hiw0 hb0:
      +hvy = K.and.l(Nt.Exp.is_valid(y, nv), True{}, hv0)
      +hlim1 : Li.Le(1n+Te.length.of2(acc_vs), 32768n) = (%K.add.comm(Te.length.of2(acc_vs), 1n) : Li.Le(_, 32768n); hli)
      +u = Cd.Exp.next(g, False{}, t)
      +r2 = Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), Te.length.of2(acc_vs), Cd.Word32.k{arity}, r)
      +r1 = Te2.need.of2(y, u, r2)
      +sg = need.ok.two(g, False{}, t, y, False{}, u, Ma.Op.goto_one{}, Te.from_nat.of6(acc_vs), Cd.Word32.k{arity}, r, n, nv, hbool, hvg, hvy, hiw0)
      +hokg = K.p2.fst(Ex.ExpOk(ScrubExp(g), n), p2.ExpOk(y, n, r), sg)
      +hoky = K.p2.fst(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n), K.p2.snd(Ex.ExpOk(ScrubExp(g), n), p2.ExpOk(y, n, r), sg))
      goto.put.wrong5.one.step1(n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, g, y, wg, wy, place, arity, f_arity, t, r, c, m, pc, acc, gs, xs, qs, most, nv,
        htop, hvs_t, hlim1, hsp, hbool, hu, hvy, evy, hoky, elo, hat, ne, hsi,
        exp.need.of_code(g, False{}, t, r1, n, top, two, ws_m, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wg, c, m, pc, kc, acc, gs, xs, qs, most, nv,
          gs8.of2(n, top, two, ws_m, gs_r, pg, most, vs, cs, bank, m, hsi), hvs_t, ht_top, hto, hsp, hbool, hu, hvg, hokg, evg,
          state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb0, at))
    case Con{+x, Con{+y, Nil{}}} Con{+wx, Con{+wy, Nil{}}} hto hle hli hv0 Tuple{evx, Tuple{evy, _}} hiw0 hb0:
      +i = Te.length.of2(acc_vs)
      +hvx = K.and.l(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid([y], nv), hv0)
      +hvy_all = K.and.r(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid([y], nv), hv0)
      +hacc = Li.le([i, top], [Li.F{Li.P{Li.V{0n}, Li.C{2n}}, Li.V{1n}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}, (hle, {==}))
      +acc1 = Nt.Wds.snoc(acc_vs, wx)
      -t1 = List.length(&2, Nt.Wd, acc1)
      +elen1 = Ct.snoc.len(acc_vs, wx)
      +hlen1 : Li.Le(Nat.add(t1, 1n), top) =
        (%Equal.sym(Nat, t1, 1n+i, elen1) : Li.Le(Nat.add(_, 1n), top);
         Li.le([i, top], [Li.F{Li.P{Li.V{0n}, Li.C{2n}}, Li.V{1n}}], Li.P{Li.P{Li.C{1n}, Li.V{0n}}, Li.C{1n}}, Li.V{1n}, (hle, {==})))
      +hlim1 : Li.Le(Nat.add(t1, 1n), 32768n) =
        (%Equal.sym(Nat, t1, 1n+i, elen1) : Li.Le(Nat.add(_, 1n), 32768n);
         Li.le([i], [Li.F{Li.P{Li.V{0n}, Li.C{2n}}, Li.C{32768n}}], Li.P{Li.P{Li.C{1n}, Li.V{0n}}, Li.C{1n}}, Li.C{32768n}, (hli, {==})))
      +r2 = Cd.Goto.put([y], g, Cd.Word32.k{arity}, 1n+i, t, r)
      +htop2 = K.le.trans(Ex.Out.top(r2), Ex.Out.top(Cd.Args.one(Ma.Op.arg{}, x, i, t, r2)), top, out.top.args_one.ge(Ma.Op.arg{}, x, i, t, r2), hto)
      +hiw2 = K.p2.snd(Ex.ExpOk(ScrubExp(x), n), InstrWordsOk.xs(r2, n),
        need.ok.one(x, True{}, t, Ma.Op.arg{}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}, r2, n, nv, hbool, hvx, hiw0))
      goto.put.wrong5.args(Nat.add(Ex.Exp.budget(x), 2n), Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([y])), Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([x, y])),
        n, top, two, ws_m, gs_r, pg, vs, acc1, cs, bank, r2, c, m, acc, gs, xs, qs, most,
        Li.le([Ex.Exp.budget(g), Ex.Exp.budget(x), Ct.Exps.budget([y])], [], Li.P{Li.P{Li.V{1n}, Li.C{2n}}, Li.P{Li.V{0n}, Li.V{2n}}}, Li.P{Li.V{0n}, Li.P{Li.P{Li.V{1n}, Li.C{2n}}, Li.V{2n}}}, {==}),
        args_one.alt5(n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, x, wx, t, r2, c, m, pc, kc, acc, gs, xs, qs, most, nv, hvs_t, ht_top, hto, hacc, hsp, hbool, hu, hvx, evx, hiw0, hsi, hwords, hb0, at),
        c1 => +m1 => +pc1 => +kc1 => s3_1 => hsi1 => hwords1 => hb1 => at1 =>
          goto.put.wrong5([y], [wy], n, top, two, ws_m, gs_r, pg, vs, acc1, cs, bank, g, wg, place, arity, f_arity, t, r, c1, m1, pc1, kc1, acc, gs, xs, qs, most, nv,
            htop, hvs_t, ht_top,
            (%Equal.sym(Nat, t1, 1n+i, elen1) : Li.Le(Ex.Out.top(Cd.Goto.put([y], g, Cd.Word32.k{arity}, _, t, r)), top); htop2),
            hlen1, hlim1, hsp, hbool, hu, hvg, hvy_all, evg, (evy, Unit{}), elo,
            (%hat : {Me.Read(m1, 3, place) == _ : Maybe<&2, U32>}; Bl.same3.read(m, m1, place, s3_1)), ne,
            (%Equal.sym(Nat, t1, 1n+i, elen1) : InstrWordsOk(Ex.Out.xs(Cd.Goto.put([y], g, Cd.Word32.k{arity}, _, t, r)), n); hiw2),
            hsi1, hwords1,
            (%Equal.sym(Nat, t1, 1n+i, elen1) : Bl.Block(Ex.Out.xs(Cd.Goto.put([y], g, Cd.Word32.k{arity}, _, t, r)), n, m1, pc1, kc1); hb1), at1))
    case Con{+x, Con{+y, Con{+z, +erest}}} Con{+wx, Con{+wy, Con{+wz, +wrest}}} hto hle hli hv0 Tuple{evx, Tuple{evy, hevr}} hiw0 hb0:
      +i = Te.length.of2(acc_vs)
      +hvx = K.and.l(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid(Con{y, Con{z, erest}}, nv), hv0)
      +hvyz = K.and.r(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid(Con{y, Con{z, erest}}, nv), hv0)
      +hvy = K.and.l(Nt.Exp.is_valid(y, nv), Nt.Exp.all_valid(Con{z, erest}, nv), hvyz)
      +hvzr = K.and.r(Nt.Exp.is_valid(y, nv), Nt.Exp.all_valid(Con{z, erest}, nv), hvyz)
      +hacc = Li.le([i, List.length(&2, Nt.Wd, wrest), top], [Li.F{Li.p.V4(), Li.V{2n}}], Li.P{Li.C{2n}, Li.V{0n}}, Li.V{2n}, (hle, {==}))
      +acc2 = Te.snoc.snoc(acc_vs, wx, wy)
      -t2 = List.length(&2, Nt.Wd, acc2)
      +elen2 : {t2 == 2n+i : Nat} =
        %Ct.snoc.len(acc_vs, wx) : {t2 == 1n+_ : Nat}
        Ct.snoc.len(Nt.Wds.snoc(acc_vs, wx), wy)
      +hlen2 : Li.Le(add.of3(acc2, wrest), top) =
        (%Equal.sym(Nat, t2, 2n+i, elen2) : Li.Le(Nat.add(_, 1n+List.length(&2, Nt.Wd, wrest)), top);
         Li.le([i, List.length(&2, Nt.Wd, wrest), top], [Li.F{Li.p.V4(), Li.V{2n}}], Li.p.P10(), Li.V{2n}, (hle, {==})))
      +hlim2 : Li.Le(add.of3(acc2, wrest), 32768n) =
        (%Equal.sym(Nat, t2, 2n+i, elen2) : Li.Le(Nat.add(_, 1n+List.length(&2, Nt.Wd, wrest)), 32768n);
         Li.le([i, List.length(&2, Nt.Wd, wrest)], [Li.F{Li.p.V4(), Li.C{32768n}}], Li.p.P10(), Li.C{32768n}, (hli, {==})))
      +r2 = Cd.Goto.put(Con{z, erest}, g, Cd.Word32.k{arity}, 2n+i, t, r)
      +htop2 = K.le.trans(Ex.Out.top(r2), Ex.Out.top(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, r2)), top, out.top.args_two.ge(Ma.Op.arg_two{}, x, y, i, t, r2), hto)
      +u = Cd.Exp.next(x, True{}, t)
      +ok2 = Cd.Exp.ok2(x, True{}, t)
      +hiw2 = K.p2.snd(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk.xs(r2, n),
        K.p2.snd(Ex.ExpOk(ScrubExp(x), n), p2.ScrubExp(y, n, r2),
          need.ok.two(x, True{}, t, y, ok2, u, Ma.Op.arg_two{}, 0, Cd.Word32.k{U32.from_nat(i)}, r2, n, nv, hbool, hvx, hvy, hiw0)))
      goto.put.wrong5.args(Ex.add.budget2(x, y), Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(Con{z, erest})), Ct.add.budget(g, es),
        n, top, two, ws_m, gs_r, pg, vs, acc2, cs, bank, r2, c, m, acc, gs, xs, qs, most,
        Li.le([Ex.Exp.budget(g), Ex.Exp.budget(x), Ex.Exp.budget(y), Ct.Exps.budget(Con{z, erest})], [], Li.P{Li.P{Li.V{1n}, Li.P{Li.V{2n}, Li.C{2n}}}, Li.P{Li.V{0n}, Li.V{3n}}}, Li.P{Li.V{0n}, Li.P{Li.P{Li.V{1n}, Li.C{2n}}, Li.P{Li.P{Li.V{2n}, Li.C{2n}}, Li.V{3n}}}}, {==}),
        args_two.alt5(n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, x, y, wx, wy, t, r2, c, m, pc, kc, acc, gs, xs, qs, most, nv, hvs_t, ht_top, hto, hacc, hsp, hbool, hu, hvx, hvy, evx, evy, hiw0, hsi, hwords, hb0, at),
        c1 => +m1 => +pc1 => +kc1 => s3_1 => hsi1 => hwords1 => hb1 => at1 =>
          goto.put.wrong5(Con{z, erest}, Con{wz, wrest}, n, top, two, ws_m, gs_r, pg, vs, acc2, cs, bank, g, wg, place, arity, f_arity, t, r, c1, m1, pc1, kc1, acc, gs, xs, qs, most, nv,
            htop, hvs_t, ht_top,
            (%Equal.sym(Nat, t2, 2n+i, elen2) : Li.Le(Ex.Out.top(Cd.Goto.put(Con{z, erest}, g, Cd.Word32.k{arity}, _, t, r)), top); htop2),
            hlen2, hlim2, hsp, hbool, hu, hvg, hvzr, evg, hevr, elo,
            (%hat : {Me.Read(m1, 3, place) == _ : Maybe<&2, U32>}; Bl.same3.read(m, m1, place, s3_1)), ne,
            (%Equal.sym(Nat, t2, 2n+i, elen2) : InstrWordsOk(Ex.Out.xs(Cd.Goto.put(Con{z, erest}, g, Cd.Word32.k{arity}, _, t, r)), n); hiw2),
            hsi1, hwords1,
            (%Equal.sym(Nat, t2, 2n+i, elen2) : Bl.Block(Ex.Out.xs(Cd.Goto.put(Con{z, erest}, g, Cd.Word32.k{arity}, _, t, r)), n, m1, pc1, kc1); hb1), at1))
    case Nil{} Con{_, _} _ _ _ _ h0 _ _:
      Empty.absurd(TrapOut5(Ct.add.budget(g, es), c, most), h0)
    case Con{_, _} Nil{} _ _ _ _ h0 _ _:
      Empty.absurd(TrapOut5(Ct.add.budget(g, es), c, most), h0)
    case Con{_, Nil{}} Con{_, Con{_, _}} _ _ _ _ Tuple{_, h0} _ _:
      Empty.absurd(TrapOut5(Ct.add.budget(g, es), c, most), h0)
    case Con{_, Con{_, _}} Con{_, Nil{}} _ _ _ _ Tuple{_, h0} _ _:
      Empty.absurd(TrapOut5(Ct.add.budget(g, es), c, most), h0)
    case Con{_, Con{_, Nil{}}} Con{_, Con{_, Con{_, _}}} _ _ _ _ Tuple{_, Tuple{_, h0}} _ _:
      Empty.absurd(TrapOut5(Ct.add.budget(g, es), c, most), h0)
    case Con{_, Con{_, Con{_, _}}} Con{_, Con{_, Nil{}}} _ _ _ _ Tuple{_, Tuple{_, h0}} _ _:
      Empty.absurd(TrapOut5(Ct.add.budget(g, es), c, most), h0)

# 4c.5 End-to-end call.put5
def CallOut5(+bound: Nat, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +d: Nat, +r: Cd.Out, -c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, pc_call => Sigma<&2, &2, U32, kc_after =>
    K.P2(L.Le(1n, k),
      K.P2(L.Le(k, bound),
        K.P2(Bl.Same3(m, m2),
          K.P2(F.At(m2, 3, U32.add(pc_call, 3), U32.from_nat(d)),
            K.P2(Bl.Block(Ex.Out.xs(r), n, m2, U32.add(pc_call, 4), kc_after),
              K.P2(StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), ws_out, Con{Fr.Saved{pc_call, bank, vs}, cs}, False{}, m2, most),
                Aw.At(Md.Steps(k, c, most), m2, U32.add(place, 1), U32.from_nat(Fr.Fp(1n+sp, top, False{})), U32.from_nat(Fr.Alt(1n+sp, top, False{})), U32.from_nat(1n+sp), two, acc, gs, xs, qs)))))))>>>>

def call.out5.chain(+b1: Nat, +b2: Nat, +bt: Nat, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +place: U32, +d: Nat, +r: Cd.Out,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: L.Le(Nat.add(b1, b2), bt), +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1),
  h2: CallOut5(b2, n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, place, d, r, Md.Steps(k1, c, most), m1, acc, gs, xs, qs, most)) ->
  CallOut5(bt, n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, place, d, r, c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+pc_call, (+kc_after, (+hge2, (+hk2, (+s3_2, (hdat, (hbr, (hsi2, at2)))))))))) = h2
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  (Nat.add(k1, k2), (m2, (pc_call, (kc_after,
    (Li.le([k1, k2], [Li.F{Li.C{1n}, Li.V{1n}}], Li.C{1n}, Li.P{Li.V{0n}, Li.V{1n}}, (hge2, {==})),
     (K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bt, Li.le.sum(k1, b1, k2, b2, hk1, hk2), hle),
      (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
       (hdat, (hbr, (hsi2,
        %Equal.sym(Md.Cfg, Md.Steps.of2(k1, k2, c, most), Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) :
          Aw.At(_, m2, U32.add(place, 1), U32.from_nat(Fr.Fp(1n+sp, top, False{})), U32.from_nat(Fr.Alt(1n+sp, top, False{})), U32.from_nat(1n+sp), two, acc, gs, xs, qs);
        at2))))))))))

def call.step5.fin(+b1: Nat, +bt: Nat, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +d: Nat, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +kc2: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: L.Le(Nat.add(b1, 2n), bt), +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1),
  +hsi1: StateInv.of2(n, top, ws_m, gs_r, pg, most, vs, cs, bank, m1),
  hbr1: Bl.Block(Ex.Out.xs(r), n, m1, U32.add(pc1, 4), kc2),
  hs: Sigma<&2, &2, Nat, k2 => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(1n, k2),
      K.P2(L.Le(k2, 2n),
        K.P2(Bl.Same3(m1, m2),
          K.P2(Ct.Same125(m1, m2),
            K.P2(F.At(m2, 3, U32.add(pc1, 3), U32.from_nat(d)),
              K.P2(Sp.Inv(n, top, U32.from_nat(Nat.double(top)), Te.of2.of2(ws_m, gs_r, pg, most), ws_out, Con{Fr.Saved{pc1, bank, vs}, cs}, False{}, m2),
                Aw.At(Md.Steps.of3(k2, k1, c, most), m2, U32.add(place, 1), U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, cs), top, False{})), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, cs), top, False{})), U32.from_nat(1n+List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)))))))>>) ->
  CallOut5(bt, n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, place, d, r, c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+hge2, (+hk2, (+s3_2, (+s125_2, (hdat2, (hi2, at2)))))))) = hs
  +two = U32.from_nat(Nat.double(top))
  call.out5.chain(b1, 2n, bt, n, top, ws_m, gs_r, pg, vs, ws_out, cs, bank, place, d, r, c, k1, m, m1, acc, gs, xs, qs, most, hle, hk1, s3_1,
    (k2, (m2, (pc1, (kc2, (hge2, (hk2, (s3_2, (hdat2, (Bl.block.same3(Ex.Out.xs(r), n, m1, m2, U32.add(pc1, 4), kc2, s3_2, hbr1),
      (state_inv.of_same125(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, ws_out, cs, Con{Fr.Saved{pc1, bank, vs}, cs}, bank, False{}, m1, m2, most, s125_2, hi2, hsi1), at2)))))))))))

def call.put5.one(+n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +wl: Cd.Word32, +wh: Cd.Word32, +d: Nat, +x: Nt.Exp, +wx: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(1n+Te.length.of2(acc_vs), top),
  +hlim: Li.Le(1n+Te.length.of2(acc_vs), 32768n),
  +hsp: Fr.le.of3(cs),
  +hsi: StateInv.of2(n, top, ws_m, gs_r, pg, most, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base.of2(cs, top)),
  hn: Ex.NeedRes(x, False{}, t, Cd.Out.uses(Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.const{wl, wh}, Te.length.of2(acc_vs), Cd.Word32.k{U32.from_nat(d)}, r), d),
    n, top, U32.from_nat(Nat.double(top)), Te.of2.of2(ws_m, gs_r, pg, most), vs, cs, bank, wx, Ex.Exp.budget(x), c, m, pc, acc, gs, xs, qs, most)) ->
  CallOut5(Ct.Exps.budget([x]), n, top, ws_m, gs_r, pg, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rwx, (rmx, (rbx, (nax, (hlvx, (_, (+hut, (_, (+hb1, at1)))))))))))))))))))) = hn
  +t2: Cd.Word32 = Cd.Word32.k{U32.from_nat(d)}
  +t1: Cd.Ref = Cd.Ref.const{wl, wh}
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +hsp1 = Li.le([sp], [Li.f.P7()], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{16n}, (hsp, {==}))
  +rx = Cd.Exp.ref(x, False{}, t)
  +r1 = Cd.Out.uses(Cd.Last(Ma.Op.call_one{}, rx, t1, Te.length.of2(acc_vs), t2, r), d)
  +pc1 = Ex.JumpTarget.need(pc, x, t, r1)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.call_one{}, rx, t1, Te.from_nat.of6(acc_vs), t2}
  +e1 = Equal.trans(List<&2, Cd.Instr>, Ex.Out.xs(r1), Ex.Out.xs(Cd.Out.ins(r, ins0)), Con{ins0, Ex.Out.xs(r)}, Ex.out.xs.uses(Cd.Out.ins(r, ins0), d), Ex.out.xs.ins(r, ins0))
  +hb1a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m1, pc1, kc1) = (%e1 : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +hsi1 = state_inv.of_exp(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +hacc_le = Li.le([Te.length.of2(acc_vs), top], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hacc, {==}))
  +hwords1 = words.same_mem.next(acc_vs, n, sp, top, bank, m, m1, hsp, hacc_le, sm1, hwords)
  +hx1 = ref_holds.of_match(rx, n, top, sp, bank, wx, xl, xh, m1, Ct.inv.room(n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), vs, cs, bank, m1, hi1), hsp1, ref_bound.mono(rx, Cd.Exp.next(x, False{}, t), top, hut, rbx), rwx, rmx, nax)
  +hfi = fits20.of_limit(Te.length.of2(acc_vs), Li.le([Te.length.of2(acc_vs)], [Li.f.P12()], Li.V{0n}, Li.C{32768n}, (hlim, {==})))
  +hbr1 = block.tail(Ma.Op.call_one{}, rx, t1, Te.from_nat.of6(acc_vs), t2, Ex.Out.xs(r), n, m1, pc1, kc1, hb1a)
  +kc2 = U32.add(kc1, Bl.Mode.consts(Te.mode.of2(rx, kc1, pc1), Cd.Ref.mode(t1, U32.add(U32.sub(kc1, pc1), Cd.Mode.size(Te.mode.of2(rx, kc1, pc1))))))
  call.step5.fin(Ex.Exp.budget(x), Ct.Exps.budget([x]), n, top, ws_m, gs_r, pg, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, wl), d, r, c, k1, m, m1, pc1, kc2, acc, gs, xs, qs, most,
    Li.le([Ex.Exp.budget(x)], [], Li.P{Li.V{0n}, Li.C{2n}}, Li.P{Li.P{Li.V{0n}, Li.C{2n}}, Li.C{3n}}, {==}), hk1, s3_1, hsi1, hbr1,
    call_one.step5(n, top, Te.of2.of2(ws_m, gs_r, pg, most), vs, acc_vs, cs, bank, rx, t1, Re.Number(n, wl), Re.Number(n, wh), d, wx, Ex.Out.xs(r),
      Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most, gs8.of2(n, top, two, ws_m, gs_r, pg, most, vs, cs, bank, m, hsi), hvs, hacc, hsp, hfi, noncell.of_leaves(rx, hlvx), Unit{}, hi1, state_inv.r5(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), hwords1, hx1, ({==}, {==}), hb1a, at1))

# LAW: End-to-end Cd.Call.put simulation preserving StateInv in 1 <= k <= Ct.Exps.budget(es) steps
def call.put5(es: List<&2, Nt.Exp>, ws: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +wl: Cd.Word32, +wh: Cd.Word32, +d: Nat, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top),
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Call.put(es, Cd.Ref.const{wl, wh}, d, Te.length.of2(acc_vs), t, r)), top),
  +hlen: Li.Le(Nat.add(Te.length.of2(acc_vs), List.length(&2, Nt.Wd, ws)), top),
  +hlim: Li.Le(Nat.add(Te.length.of2(acc_vs), List.length(&2, Nt.Wd, ws)), 32768n),
  +hsp: Fr.le.of3(cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: K.Yes(Nt.Exp.all_valid(es, nv)),
  +hev: ExpsEval(es, ws, vs, ws_m, gs_r, pg),
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Call.put(es, Cd.Ref.const{wl, wh}, d, Te.length.of2(acc_vs), t, r)), n),
  +hsi: StateInv.of2(n, top, ws_m, gs_r, pg, most, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base.of2(cs, top)),
  hb: Bl.Block(Ex.Out.xs(Cd.Call.put(es, Cd.Ref.const{wl, wh}, d, Te.length.of2(acc_vs), t, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  CallOut5(Ct.Exps.budget(es), n, top, ws_m, gs_r, pg, vs, Te.append.of3(acc_vs, ws), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most):
  match es ws htop_o hlen hlim hv hev hiw hb:
    case Nil{} Nil{} _ hle _ _ _ _ hb0:
      +t1: Cd.Ref = Cd.Ref.const{wl, wh}
      +two = U32.from_nat(Nat.double(top))
      +ins0 : Cd.Instr = Cd.Instr{Ma.Op.call{}, Cd.Ref.any{}, t1, 0, Cd.Word32.k{U32.from_nat(d)}}
      +e0 = Equal.trans(List<&2, Cd.Instr>, Ex.Out.xs(Cd.Out.uses(Cd.Out.ins(r, ins0), d)), Ex.Out.xs(Cd.Out.ins(r, ins0)), Con{ins0, Ex.Out.xs(r)}, Ex.out.xs.uses(Cd.Out.ins(r, ins0), d), Ex.out.xs.ins(r, ins0))
      +hb0a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m, pc, kc) = (%e0 : Bl.Block(_, n, m, pc, kc); hb0)
      +hacc : Li.Le(Te.length.of2(acc_vs), top) = (%K.add.zero(Te.length.of2(acc_vs)) : Li.Le(_, top); hle)
      +hvs = K.le.trans(List.length(&2, Nt.Wd, vs), t, top, hvs_t, ht_top)
      %Equal.sym(List<&2, Nt.Wd>, Te.append.of3(acc_vs, es), acc_vs, K.app.nil(Nt.Wd, acc_vs)) :
        CallOut5(3n, n, top, ws_m, gs_r, pg, vs, _, cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most)
      +hbr0 = block.tail(Ma.Op.call{}, Cd.Ref.any{}, t1, 0, Cd.Word32.k{U32.from_nat(d)}, Ex.Out.xs(r), n, m, pc, kc, hb0a)
      +kc_after = U32.add(kc, Bl.Mode.consts(Cd.Ref.mode(Cd.Ref.any{}, U32.sub(kc, pc)), Cd.Ref.mode(t1, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(Cd.Ref.any{}, U32.sub(kc, pc)))))))
      call.step5.fin(0n, 3n, n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, Re.Number(n, wl), d, r, c, 0n, m, m, pc, kc_after, acc, gs, xs, qs, most, {==}, {==}, {==}, hsi, hbr0,
        call.step5(n, top, Te.of3.of2(ws_m, gs_r, pg, most, es), vs, acc_vs, cs, bank, t1, Re.Number(n, wl), Re.Number(n, wh), d, Ex.Out.xs(r),
          c, m, pc, kc, acc, gs, xs, qs, most, htop, gs8.of2(n, top, two, ws_m, gs_r, pg, most, vs, cs, bank, m, hsi), hvs, hacc, hsp, Unit{},
          state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), state_inv.r5(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hwords, ({==}, {==}), hb0a, at))
    case Con{+x, Nil{}} Con{+wx, Nil{}} hto hle hli hv0 Tuple{evx, _} hiw0 hb0:
      +two = U32.from_nat(Nat.double(top))
      +hsp1 = Li.le([List.length(&2, Fr.Saved, cs)], [Li.f.P7()], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{16n}, (hsp, {==}))
      +hvx = K.and.l(Nt.Exp.is_valid(x, nv), True{}, hv0)
      +hacc : Li.Le(1n+Te.length.of2(acc_vs), top) = (%K.add.comm(Te.length.of2(acc_vs), 1n) : Li.Le(_, top); hle)
      +hlim1 : Li.Le(1n+Te.length.of2(acc_vs), 32768n) = (%K.add.comm(Te.length.of2(acc_vs), 1n) : Li.Le(_, 32768n); hli)
      +hvs = K.le.trans(List.length(&2, Nt.Wd, vs), t, top, hvs_t, ht_top)
      +r1 = Cd.Out.uses(Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.const{wl, wh}, Te.length.of2(acc_vs), Cd.Word32.k{U32.from_nat(d)}, r), d)
      +hokx = K.p2.fst(Ex.ExpOk(ScrubExp(x), n), InstrWordsOk(Ex.Out.xs(r), n),
        need.ok.one.uses(x, False{}, t, Ma.Op.call_one{}, Cd.Ref.const{wl, wh}, Te.from_nat.of6(acc_vs), Cd.Word32.k{U32.from_nat(d)}, d, r, n, nv, hbool, hvx, hiw0))
      %Ct.snoc.app(acc_vs, wx) :
        CallOut5(Ct.Exps.budget([x]), n, top, ws_m, gs_r, pg, vs, _, cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most)
      call.put5.one(n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, wl, wh, d, x, wx, t, r, c, m, pc, acc, gs, xs, qs, most, hvs, hacc, hlim1, hsp, hsi, hwords,
        exp.need.of_code(x, False{}, t, r1, n, top, two, ws_m, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wx, c, m, pc, kc, acc, gs, xs, qs, most, nv,
          gs8.of2(n, top, two, ws_m, gs_r, pg, most, vs, cs, bank, m, hsi), hvs_t, ht_top, hto, hsp1, hbool, hu, hvx, hokx, evx,
          state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb0, at))
    case Con{+x, Con{+y, Nil{}}} Con{+wx, Con{+wy, Nil{}}} hto hle hli hv0 Tuple{evx, Tuple{evy, _}} hiw0 hb0:
      +t6 = Nt.Wds.snoc(acc_vs, wx)
      +t5: Cd.Ref = Cd.Ref.const{wl, wh}
      +t4: Ma.Op = Ma.Op.call_arg{}
      +t3: Li.E = Li.P{Li.C{1n}, Li.V{0n}}
      +i = Te.length.of2(acc_vs)
      +hvx = K.and.l(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid([y], nv), hv0)
      +hvy_all = K.and.r(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid([y], nv), hv0)
      +hacc = Li.le([i, top], [Li.F{Li.P{Li.V{0n}, Li.C{2n}}, Li.V{1n}}], t3, Li.V{1n}, (hle, {==}))
      +acc1 = t6
      -t2 = List.length(&2, Nt.Wd, acc1)
      +elen1 = Ct.snoc.len(acc_vs, wx)
      +hlen1 : Li.Le(Nat.add(t2, 1n), top) =
        (%Equal.sym(Nat, t2, 1n+i, elen1) : Li.Le(Nat.add(_, 1n), top);
         Li.le([i, top], [Li.F{Li.P{Li.V{0n}, Li.C{2n}}, Li.V{1n}}], Li.P{t3, Li.C{1n}}, Li.V{1n}, (hle, {==})))
      +hlim1 : Li.Le(Nat.add(t2, 1n), 32768n) =
        (%Equal.sym(Nat, t2, 1n+i, elen1) : Li.Le(Nat.add(_, 1n), 32768n);
         Li.le([i], [Li.F{Li.P{Li.V{0n}, Li.C{2n}}, Li.C{32768n}}], Li.P{t3, Li.C{1n}}, Li.C{32768n}, (hli, {==})))
      +r2 = Cd.Call.put([y], t5, d, 1n+i, t, r)
      +htop2 = K.le.trans(Ex.Out.top(r2), Ex.Out.top(Cd.Args.one(t4, x, i, t, r2)), top, out.top.args_one.ge(t4, x, i, t, r2), hto)
      +hiw2 = K.p2.snd(Ex.ExpOk(ScrubExp(x), n), InstrWordsOk.xs(r2, n),
        need.ok.one(x, True{}, t, t4, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}, r2, n, nv, hbool, hvx, hiw0))
      {\{Tuple: +k12 => \{Tuple: +m13 => \{Tuple: +pc13 => \{Tuple: +kc13 => \{Tuple: hk12 => \{Tuple: s3_12 => \{Tuple: hsi13 => \{Tuple: hwords13 => \{Tuple: hb13 => at13 => (%Sboot.app.snoc(acc_vs, wx, [wy]) : CallOut5(Ct.Exps.budget([x, y]), n, top, ws_m, gs_r, pg, vs, _, cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most); call.out5.chain(Nat.add(Ex.Exp.budget(x), 2n), Ct.Exps.budget([y]), Ct.Exps.budget([x, y]), n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, t6, [wy]), cs, bank, Re.Number(n, wl), d, r, c, k12, m, m13, acc, gs, xs, qs, most, K.le.refl(Ct.Exps.budget([x, y])), hk12, s3_12, call.put5([y], [wy], n, top, ws_m, gs_r, pg, vs, acc1, cs, bank, wl, wh, d, t, r, Md.Steps(k12, c, most), m13, pc13, kc13, acc, gs, xs, qs, most, nv, htop, hvs_t, ht_top, (%Equal.sym(Nat, t2, 1n+i, elen1) : Li.Le(Ex.Out.top(Cd.Call.put([y], t5, d, _, t, r)), top); htop2), hlen1, hlim1, hsp, hbool, hu, hvy_all, (evy, Unit{}), (%Equal.sym(Nat, t2, 1n+i, elen1) : InstrWordsOk(Ex.Out.xs(Cd.Call.put([y], t5, d, _, t, r)), n); hiw2), hsi13, hwords13, (%Equal.sym(Nat, t2, 1n+i, elen1) : Bl.Block(Ex.Out.xs(Cd.Call.put([y], t5, d, _, t, r)), n, m13, pc13, kc13); hb13), at13))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h12: ArgsRes(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, vs, t6, cs, bank, Fr.Base.of2(cs, top), r2, Nat.add(Ex.Exp.budget(x), 2n), c, m, acc, gs, xs, qs, most) -> CallOut5(Ct.Exps.budget([x, y]), n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, acc_vs, [wx, wy]), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most)}((+two2 = U32.from_nat(Nat.double(top)); +hsp12 = Li.le([List.length(&2, Fr.Saved, cs)], [Li.f.P7()], t3, Li.C{16n}, (hsp, {==})); +r12 = Cd.Put(t4, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, Te.length.of2(acc_vs), r2); +hvs2 = K.le.trans(List.length(&2, Nt.Wd, vs), t, top, hvs_t, ht_top); +hok = K.p2.fst(Ex.ExpOk(ScrubExp(x), n), InstrWordsOk.xs(r2, n), need.ok.one(x, True{}, t, t4, Cd.Ref.any{}, 0, Cd.Word32.k{Te.from_nat.of6(acc_vs)}, r2, n, nv, hbool, hvx, hiw0)); args_one.next5.step(n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, x, wx, t, r2, c, m, pc, acc, gs, xs, qs, most, hvs2, hacc, hsp, hsi, hwords, exp.need.of_code(x, True{}, t, r12, n, top, two2, ws_m, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wx, c, m, pc, kc, acc, gs, xs, qs, most, nv, gs8.of2(n, top, two2, ws_m, gs_r, pg, most, vs, cs, bank, m, hsi), hvs_t, ht_top, hto, hsp12, hbool, hu, hvx, hok, evx, state_inv.inv(n, top, two2, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb0, at))))
    case Con{+x, Con{+y, Con{+z, +erest}}} Con{+wx, Con{+wy, Con{+wz, +wrest}}} hto hle hli hv0 Tuple{evx, Tuple{evy, hevr}} hiw0 hb0:
      +t16 = Nt.Wds.snoc(acc_vs, wx)
      +t15: Cd.Ref = Cd.Ref.const{wl, wh}
      +t14 = Cd.Exp.ref(x, True{}, t)
      -t13 = Ex.ExpOk(ScrubExp(x), n)
      +t12 = Cd.Exp.ok2(x, True{}, t)
      +t11: Ma.Op = Ma.Op.call_arg_two{}
      +t10 = Te.snoc.snoc(acc_vs, wx, wy)
      -t9 = List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}})
      +i = Te.length.of2(acc_vs)
      +hvx = K.and.l(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid(Con{y, Con{z, erest}}, nv), hv0)
      +hvyz = K.and.r(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid(Con{y, Con{z, erest}}, nv), hv0)
      +hvy = K.and.l(Nt.Exp.is_valid(y, nv), Nt.Exp.all_valid(Con{z, erest}, nv), hvyz)
      +hvzr = K.and.r(Nt.Exp.is_valid(y, nv), Nt.Exp.all_valid(Con{z, erest}, nv), hvyz)
      +hacc = Li.le([i, List.length(&2, Nt.Wd, wrest), top], [Li.F{Li.p.V4(), Li.V{2n}}], Li.P{Li.C{2n}, Li.V{0n}}, Li.V{2n}, (hle, {==}))
      +acc2 = t10
      -t8 = List.length(&2, Nt.Wd, acc2)
      +elen2 : {t8 == 2n+i : Nat} =
        %Ct.snoc.len(acc_vs, wx) : {t8 == 1n+_ : Nat}
        Ct.snoc.len(t16, wy)
      +hlen2 : Li.Le(add.of3(acc2, wrest), top) =
        (%Equal.sym(Nat, t8, 2n+i, elen2) : Li.Le(Nat.add(_, 1n+List.length(&2, Nt.Wd, wrest)), top);
         Li.le([i, List.length(&2, Nt.Wd, wrest), top], [Li.F{Li.p.V4(), Li.V{2n}}], Li.p.P10(), Li.V{2n}, (hle, {==})))
      +hlim2 : Li.Le(add.of3(acc2, wrest), 32768n) =
        (%Equal.sym(Nat, t8, 2n+i, elen2) : Li.Le(Nat.add(_, 1n+List.length(&2, Nt.Wd, wrest)), 32768n);
         Li.le([i, List.length(&2, Nt.Wd, wrest)], [Li.F{Li.p.V4(), Li.C{32768n}}], Li.p.P10(), Li.C{32768n}, (hli, {==})))
      +r2 = Cd.Call.put(Con{z, erest}, t15, d, 2n+i, t, r)
      -t17 = p2.ScrubExp(y, n, r2)
      -t7 = ArgsRes(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, vs, t10, cs, bank, Fr.Base.of2(cs, top), r2, Ex.add.budget2(x, y), c, m, acc, gs, xs, qs, most)
      +htop2 = K.le.trans(Ex.Out.top(r2), Ex.Out.top(Cd.Args.two(t11, x, y, i, t, r2)), top, out.top.args_two.ge(t11, x, y, i, t, r2), hto)
      +u = Cd.Exp.next(x, True{}, t)
      +ok2 = t12
      +hiw2 = K.p2.snd(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk.xs(r2, n),
        K.p2.snd(t13, t17,
          need.ok.two(x, True{}, t, y, ok2, u, t11, 0, Cd.Word32.k{U32.from_nat(i)}, r2, n, nv, hbool, hvx, hvy, hiw0)))
      {\{Tuple: +k13 => \{Tuple: +m14 => \{Tuple: +pc14 => \{Tuple: +kc14 => \{Tuple: hk13 => \{Tuple: s3_13 => \{Tuple: hsi14 => \{Tuple: hwords14 => \{Tuple: hb14 => at14 => (+evs : {List.append(&2, Nt.Wd, t10, Con{wz, wrest}) == t9 : List<&2, Nt.Wd>} = Equal.trans(List<&2, Nt.Wd>, List.append(&2, Nt.Wd, t10, Con{wz, wrest}), List.append(&2, Nt.Wd, t16, Con{wy, Con{wz, wrest}}), t9, Sboot.app.snoc(t16, wy, Con{wz, wrest}), Sboot.app.snoc(acc_vs, wx, Con{wy, Con{wz, wrest}})); %evs : CallOut5(Ct.Exps.budget(Con{x, Con{y, Con{z, erest}}}), n, top, ws_m, gs_r, pg, vs, _, cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most); call.out5.chain(Ex.add.budget2(x, y), Ct.Exps.budget(Con{z, erest}), Ct.Exps.budget(Con{x, Con{y, Con{z, erest}}}), n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, t10, Con{wz, wrest}), cs, bank, Re.Number(n, wl), d, r, c, k13, m, m14, acc, gs, xs, qs, most, Li.le([Ex.Exp.budget(x), Ex.Exp.budget(y), Ct.Exps.budget(Con{z, erest})], [], Li.P{Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.C{2n}}}, Li.V{2n}}, Li.P{Li.P{Li.V{0n}, Li.C{2n}}, Li.P{Li.P{Li.V{1n}, Li.C{2n}}, Li.V{2n}}}, {==}), hk13, s3_13, call.put5(Con{z, erest}, Con{wz, wrest}, n, top, ws_m, gs_r, pg, vs, acc2, cs, bank, wl, wh, d, t, r, Md.Steps(k13, c, most), m14, pc14, kc14, acc, gs, xs, qs, most, nv, htop, hvs_t, ht_top, (%Equal.sym(Nat, t8, 2n+i, elen2) : Li.Le(Ex.Out.top(Cd.Call.put(Con{z, erest}, t15, d, _, t, r)), top); htop2), hlen2, hlim2, hsp, hbool, hu, hvzr, hevr, (%Equal.sym(Nat, t8, 2n+i, elen2) : InstrWordsOk(Ex.Out.xs(Cd.Call.put(Con{z, erest}, t15, d, _, t, r)), n); hiw2), hsi14, hwords14, (%Equal.sym(Nat, t8, 2n+i, elen2) : Bl.Block(Ex.Out.xs(Cd.Call.put(Con{z, erest}, t15, d, _, t, r)), n, m14, pc14, kc14); hb14), at14))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h13: t7 -> CallOut5(Ct.Exps.budget(Con{x, Con{y, Con{z, erest}}}), n, top, ws_m, gs_r, pg, vs, t9, cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most)}((+two3 = U32.from_nat(Nat.double(top)); +hsp13 = Li.le([List.length(&2, Fr.Saved, cs)], [Li.f.P7()], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{16n}, (hsp, {==})); +u3 = Cd.Exp.next(x, True{}, t); +ok23 = t12; +r23 = Cd.Put(t11, t14, Cd.Exp.ref(y, ok23, u3), Te.length.of2(acc_vs), r2); +r13 = Cd.Exp.need(y, ok23, u3, r23); +sx = need.ok.two(x, True{}, t, y, ok23, u3, t11, 0, Cd.Word32.k{Te.from_nat.of6(acc_vs)}, r2, n, nv, hbool, hvx, hvy, hiw0); +hokx2 = K.p2.fst(t13, t17, sx); +hoky = K.p2.fst(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk.xs(r2, n), K.p2.snd(t13, t17, sx)); {\{Tuple: +k1 => \{Tuple: +m12 => \{Tuple: kc12 => \{Tuple: xl => \{Tuple: xh => \{Tuple: hk1 => \{Tuple: s3_1 => \{Tuple: +sm1 => \{Tuple: _ => \{Tuple: _ => \{Tuple: +hi1 => \{Tuple: rwx => \{Tuple: rmx1 => \{Tuple: rbx => \{Tuple: nax => \{Tuple: _ => \{Tuple: htu => \{Tuple: hut => \{Tuple: htr1 => \{Tuple: hb12 => at12 => (+sp = List.length(&2, Fr.Saved, cs); +two22 = U32.from_nat(Nat.double(top)); +hsp122 = Li.le([sp], [Li.f.P7()], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{16n}, (hsp, {==})); +u2 = Cd.Exp.next(x, True{}, t); +ok22 = t12; +r22 = Cd.Put(t11, t14, Cd.Exp.ref(y, ok22, u2), Te.length.of2(acc_vs), r2); +r122 = Cd.Exp.need(y, ok22, u2, r22); +pc12 = Ex.JumpTarget.count2(pc, x, t, r122); +hvs3 = K.le.trans(List.length(&2, Nt.Wd, vs), t, top, hvs_t, ht_top); +hvs_u = K.le.trans(List.length(&2, Nt.Wd, vs), t, u2, hvs_t, htu); +hsi12 = state_inv.of_exp(n, top, two22, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m12, most, sm1, hi1, hsi); +hacc_le = Li.le([Te.length.of2(acc_vs), top], [Li.f.C()], Li.V{0n}, Li.V{1n}, (hacc, {==})); +hwords12 = words.same_mem.next(acc_vs, n, sp, top, bank, m, m12, hsp, hacc_le, sm1, hwords); args_two.next5.step2(n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, x, y, wx, wy, xl, xh, t, r2, c, k1, m, m12, pc12, acc, gs, xs, qs, most, hk1, s3_1, hvs3, hacc, hsp, rbx, nax, rwx, rmx1, hsi12, hwords12, exp.need.of_code(y, ok22, u2, r22, n, top, two22, ws_m, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wy, Md.Steps(k1, c, most), m12, pc12, kc12, acc, gs, xs, qs, most, nv, gs8.of2(n, top, two22, ws_m, gs_r, pg, most, vs, cs, bank, m, hsi), hvs_u, hut, htr1, hsp122, hbool, hu, hvy, hoky, evy, hi1, hb12, at12))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @hn12: Ex.NeedRes(x, True{}, t, Cd.Exp.need(y, t12, Cd.Exp.next(x, True{}, t), Cd.Put(t11, t14, Te.ref.ok2(y, x, t), Te.length.of2(acc_vs), r2)), n, top, U32.from_nat(Nat.double(top)), Te.of2.of2(ws_m, gs_r, pg, most), vs, cs, bank, wx, Ex.Exp.budget(x), c, m, pc, acc, gs, xs, qs, most) -> t7}(exp.need.of_code(x, True{}, t, r13, n, top, two3, ws_m, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wx, c, m, pc, kc, acc, gs, xs, qs, most, nv, gs8.of2(n, top, two3, ws_m, gs_r, pg, most, vs, cs, bank, m, hsi), hvs_t, ht_top, hto, hsp13, hbool, hu, hvx, hokx2, evx, state_inv.inv(n, top, two3, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb0, at))))
    case Nil{} Con{_, _} _ _ _ _ h0 _ _:
      Empty.absurd(CallOut5(Ct.Exps.budget(es), n, top, ws_m, gs_r, pg, vs, Te.append.of3(acc_vs, ws), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most), h0)
    case Con{_, _} Nil{} _ _ _ _ h0 _ _:
      Empty.absurd(CallOut5(Ct.Exps.budget(es), n, top, ws_m, gs_r, pg, vs, Te.append.of3(acc_vs, ws), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most), h0)
    case Con{_, Nil{}} Con{_, Con{_, _}} _ _ _ _ Tuple{_, h0} _ _:
      Empty.absurd(CallOut5(Ct.Exps.budget(es), n, top, ws_m, gs_r, pg, vs, Te.append.of3(acc_vs, ws), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most), h0)
    case Con{_, Con{_, _}} Con{_, Nil{}} _ _ _ _ Tuple{_, h0} _ _:
      Empty.absurd(CallOut5(Ct.Exps.budget(es), n, top, ws_m, gs_r, pg, vs, Te.append.of3(acc_vs, ws), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most), h0)
    case Con{_, Con{_, Nil{}}} Con{_, Con{_, Con{_, _}}} _ _ _ _ Tuple{_, Tuple{_, h0}} _ _:
      Empty.absurd(CallOut5(Ct.Exps.budget(es), n, top, ws_m, gs_r, pg, vs, Te.append.of3(acc_vs, ws), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most), h0)
    case Con{_, Con{_, Con{_, _}}} Con{_, Con{_, Nil{}}} _ _ _ _ Tuple{_, Tuple{_, h0}} _ _:
      Empty.absurd(CallOut5(Ct.Exps.budget(es), n, top, ws_m, gs_r, pg, vs, Te.append.of3(acc_vs, ws), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most), h0)

# 4c.6 End-to-end ret.code5 and go.far5
def RetOut5(+bound: Nat, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs2_out: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank2: Bool, +pc2: U32,
  -c: Md.Cfg, +m: Mm.Buffers, +acc: U32, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  +sp_prev = Fr.length.of2(rest_cs)
  +two = U32.from_nat(Nat.double(top))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, bound),
      K.P2(Bl.Same3(m, m2),
        K.P2(StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs2_out, rest_cs, bank2, m2, most),
          Aw.At(Md.Steps(k, c, most), m2, U32.add(pc2, 4), Fr.of6.of2(sp_prev, top, bank2), Fr.of4.of2(sp_prev, top, bank2), U32.from_nat(sp_prev), two, acc, gs, xs, qs))))>>

def ret.step5.fin(+b1: Nat, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +we: Nt.Wd, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1),
  +hsi1: StateInv(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m1, most),
  hs: Sigma<&2, &2, Nat, k2 => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k2, 2n),
      K.P2(Bl.Same3(m1, m2),
        K.P2(Ct.Same125(m1, m2),
          K.P2(Sp.Inv(n, top, U32.from_nat(Nat.double(top)), Te.of2.of2(ws_m, gs_r, pg, most), Nt.Wds.snoc(vs2, we), rest_cs, bank2, m2),
            Aw.At(Md.Steps.of3(k2, k1, c, most), m2, U32.add(pc2, 4), Fr.of9.of2(rest_cs, top, bank2), Fr.of2.of2(rest_cs, top, bank2), Fr.from_nat.of3(rest_cs), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)))))>>) ->
  RetOut5(Nat.add(b1, 2n), n, top, ws_m, gs_r, pg, Nt.Wds.snoc(vs2, we), rest_cs, bank2, pc2, c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+hk2, (+s3_2, (+s125_2, (hi2, at2)))))) = hs
  +sp_prev = Fr.length.of2(rest_cs)
  +two = U32.from_nat(Nat.double(top))
  (Nat.add(k1, k2), (m2,
    (Li.le.sum(k1, b1, k2, 2n, hk1, hk2),
     (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
      (state_inv.of_same125(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, Nt.Wds.snoc(vs2, we), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, rest_cs, bank, bank2, m1, m2, most, s125_2, hi2, hsi1),
       %Equal.sym(Md.Cfg, Md.Steps.of2(k1, k2, c, most), Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) :
         Aw.At(_, m2, U32.add(pc2, 4), Fr.of6.of2(sp_prev, top, bank2), Fr.of4.of2(sp_prev, top, bank2), U32.from_nat(sp_prev), two, acc, gs, xs, qs);
       at2)))))

def ret.code5.step(+n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +e: Nt.Exp, +we: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hvs2: Li.Le(1n+List.length(&2, Nt.Wd, vs2), top),
  +hsp: Fr.le.of22(rest_cs),
  hdat: F.At(m, 3, U32.add(pc2, 3), Te.from_nat.of2(vs2)),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m, most),
  hn: Ex.NeedRes(e, True{}, t, Te2.Put.return(e, t, r),
    n, top, U32.from_nat(Nat.double(top)), Te.of2.of2(ws_m, gs_r, pg, most), vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, we, Ex.Exp.budget(e), c, m, pc, acc, gs, xs, qs, most)) ->
  RetOut5(Nat.add(Ex.Exp.budget(e), 2n), n, top, ws_m, gs_r, pg, Nt.Wds.snoc(vs2, we), rest_cs, bank2, pc2, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+el, (+eh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rwe, (rme, (rbe, (nae, (_, (_, (+hut, (_, (+hb1, at1)))))))))))))))))))) = hn
  +t1: Fr.Saved = Fr.Saved{pc2, bank2, vs2}
  +sp_prev = Fr.length.of2(rest_cs)
  +sp : Nat = 1n+sp_prev
  +two = U32.from_nat(Nat.double(top))
  +re = Cd.Exp.ref(e, True{}, t)
  +r1 = Cd.Put(Ma.Op.return{}, re, Cd.Ref.any{}, 0n, r)
  +pc1 = Ex.JumpTarget.count2(pc, e, t, r1)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.return{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{0}}
  +hb1a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m1, pc1, kc1) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +hsi1 = state_inv.of_exp(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, Con{t1, rest_cs}, bank, m, m1, most, sm1, hi1, hsi)
  +he1 = ref_holds.of_match(re, n, top, sp, bank, we, el, eh, m1, Ct.inv.room(n, top, two, Te.of2.of2(ws_m, gs_r, pg, most), vs, Con{t1, rest_cs}, bank, m1, hi1), hsp, ref_bound.mono(re, Cd.Exp.next(e, True{}, t), top, hut, rbe), rwe, rme, nae)
  +hdat1 = Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, U32.add(pc2, 3)), Me.Read(m, 3, U32.add(pc2, 3)), Some{Te.from_nat.of2(vs2)}, Bl.same3.read(m, m1, U32.add(pc2, 3), s3_1), hdat)
  ret.step5.fin(Ex.Exp.budget(e), n, top, ws_m, gs_r, pg, vs, pc2, bank2, vs2, we, rest_cs, bank, c, k1, m, m1, acc, gs, xs, qs, most, hk1, s3_1, hsi1,
    return.step5(n, top, Te.of2.of2(ws_m, gs_r, pg, most), vs, pc2, bank2, vs2, rest_cs, bank, re, Cd.Word32.k{0}, we, Ex.Out.xs(r),
      Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most, state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, Con{t1, rest_cs}, bank, m, most, hsi), hvs, hvs2, hsp,
      hi1, state_inv.r5(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, Con{t1, rest_cs}, bank, m1, most, hsi1), he1, hdat1, hb1a, at1))

# ======================================================================================
# Section 5: Single-Instruction `StateInv` Adapters for `ins.bend`
# ======================================================================================

# 5a. Common `Step5` result, `step.let`, `step.trap`, `step.test`, `step.fix.none_check`
# --------------------------------------------------------------------------------------

def Step5(+bound: Nat, +n: Re.Nums, +top: Nat, +ws2: List<&2, Nt.Wd>, +gs_r2: List<&2, Nt.Wd>, +pg2: Nat,
  +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +r: Cd.Out,
  -c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, pc2 => Sigma<&2, &2, U32, kc2 =>
    K.P2(L.Le(k, bound),
      K.P2(Bl.Same3(m, m2),
        K.P2(Bl.Block(Ex.Out.xs(r), n, m2, pc2, kc2),
          K.P2(StateInv(n, top, two, ws2, gs_r2, pg2, U32.to_nat(most), vs2, cs, bank, m2, most),
            Aw.At(Md.Steps(k, c, most), m2, pc2, Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs)))))>>>>

def words.snoc.of_has(vs: List<&2, Nt.Wd>, +n: Re.Nums, +m: Mm.Buffers, +b: U32, +base: Nat, +w: Nt.Wd,
  hvs: St.Words(vs, n, m, b, base), hhas: St.Has(n, w, m, b, Te.add.of2(vs, base))) ->
  St.Words(Nt.Wds.snoc(vs, w), n, m, b, base):
  match vs hvs hhas:
    case Nil{} _ hh0:
      (hh0, Unit{})
    case Con{_, +rest} Tuple{hv, hrest} hh0:
      +hh1 : St.Has(n, w, m, b, Te.add.of3(rest, base)) =
        (%Equal.sym(Nat, Te.add.of3(rest, base), 1n+Te.add.of2(rest, base), K.add.succ(List.length(&2, Nt.Wd, rest), base)) : St.Has(n, w, m, b, _); hh0)
      (hv, words.snoc.of_has(rest, n, m, b, 1n+base, w, hrest, hh1))

# LAW: Execute Nt.Ins.let's expression Cd.Exp.put(e, len(vs), len(vs), r) preserving StateInv in <= Ex.Exp.budget(e) steps
def step.let(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +e: Nt.Exp, +w: Nt.Wd, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.put(e, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Fr.le.of2(cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: K.Yes(Nt.Exp.is_valid(e, nv)),
  +ev: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{w} : Maybe<&2, Nt.Wd>},
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Exp.put(e, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: StateInv.of2(n, top, ws, gs_r, pg, most, vs, cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.put(e, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  K.P2(InstrWordsOk(Ex.Out.xs(r), n),
    Step5(Ex.Exp.budget(e), n, top, ws, gs_r, pg, Nt.Wds.snoc(vs, w), cs, bank, r, c, m, acc, gs, xs, qs, most)):
  -t6 = AllCountOk(gs_r)
  +t3 = Cd.Exp.put(e, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs), r)
  -t1 = Te.of2.of2(ws, gs_r, pg, most)
  +two = U32.from_nat(Nat.double(top))
  +t2 = state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi)
  +t = List.length(&2, Nt.Wd, vs)
  +t5 = scrub.exp.ok(e, t, t, r, n, nv, hbool, hv, hiw)
  +hiw_r = K.p2.snd(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n), t5)
  (hiw_r,
   {\{Tuple: k => \{Tuple: +m1 => \{Tuple: kc1 => \{Tuple: hk => \{Tuple: s3 => \{Tuple: sm => \{Tuple: _ => \{Tuple: _ => \{Tuple: hi1 => \{Tuple: hhas => \{Tuple: hbr => at1 => (+two2 = U32.from_nat(Nat.double(top)); +pc1 = Ex.JumpTarget(pc, Cd.Out.count(t3), Cd.Out.count(r)); +hi2 = {\{Tuple: calm => \{Tuple: room => \{Tuple: his => \{Tuple: hvs => hcalls => (calm, (room, (his, (words.snoc.of_has(vs, n, m1, 0, Fr.fp.of2(cs, top, bank), w, hvs, hhas), hcalls)))); \{}}; \{}}; \{}}; \{}} : @hi3: Sp.Inv(n, top, two2, t1, vs, cs, bank, m1) -> Sp.Inv(n, top, two2, t1, Nt.Wds.snoc(vs, w), cs, bank, m1)}(hi1); (k, (m1, (pc1, (kc1, (hk, (s3, (hbr, (state_inv.of_exp(n, top, two2, ws, gs_r, pg, U32.to_nat(most), vs, Nt.Wds.snoc(vs, w), cs, bank, m, m1, most, sm, hi2, hsi), at1))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @res2: Ex.PutRes(n, top, U32.from_nat(Nat.double(top)), t1, vs, cs, bank, w, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs), r, t3, Ex.Exp.budget(e), c, m, pc, acc, gs, xs, qs, most) -> Step5(Ex.Exp.budget(e), n, top, ws, gs_r, pg, Nt.Wds.snoc(vs, w), cs, bank, r, c, m, acc, gs, xs, qs, most)}((+se = ScrubExp(e); -t4 = Cd.Exp.put(se, t, t, r); +ep = scrub.exp.put(e, t, t, r); +eb = scrub.exp.budget(e); +ac = inv.all_count_ok(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, m, t2); +ac_vs = K.p2.fst(AllCountOk(vs), K.P2(AllCountOk(ws), t6), ac); +ac_wg = K.p2.snd(AllCountOk(vs), K.P2(AllCountOk(ws), t6), ac); +ac_ws = K.p2.fst(AllCountOk(ws), t6, ac_wg); +ac_gs = K.p2.snd(AllCountOk(ws), t6, ac_wg); +sr = scrub.exp.run(e, vs, ws, gs_r, pg, nv, w, ac_vs, ac_ws, ac_gs, hv, ev); +ev_s = K.p2.fst({Nt.Exp.run(se, vs, ws, gs_r, pg) == Some{w} : Maybe<&2, Nt.Wd>}, K.Yes(Cn.Few(w)), sr); +hok = K.p2.fst(Ex.ExpOk(se, n), InstrWordsOk(Ex.Out.xs(r), n), t5); +htop_s : Li.Le(Ex.top.put(se, t, r), top) = (%Equal.sym(Cd.Out, t4, Cd.Exp.put(e, t, t, r), ep) : Li.Le(Ex.Out.top(_), top); htop_o); +hb_s : Bl.Block(Ex.Out.xs(t4), n, m, pc, kc) = (%Equal.sym(Cd.Out, t4, Cd.Exp.put(e, t, t, r), ep) : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb); +res = Ex.exp.put(se, t, t, r, n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, w, c, m, pc, kc, acc, gs, xs, qs, most, gs8.of2(n, top, two, ws, gs_r, pg, most, vs, cs, bank, m, hsi), K.le.refl(t), K.le.refl(t), hvs_top, htop_s, hsp, hbool, hok, Ew.exp.wits.valid(se, n, nv, hu, scrub.exp.valid(e, nv, hv)), ev_s, t2, hb_s, at); %ep : Ex.PutRes(n, top, two, t1, vs, cs, bank, w, t, t, r, _, Ex.Exp.budget(e), c, m, pc, acc, gs, xs, qs, most); %eb : Ex.PutRes(n, top, two, t1, vs, cs, bank, w, t, t, r, t4, _, c, m, pc, acc, gs, xs, qs, most); res)))

# Shared test runner for Nt.Ins.if and Nt.Ins.fix
def exp.need.unused.of(+use: Bool, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +yw: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32, +nv: Nat,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(e, ok, t, r)), top),
  +hsp: Fr.le.of2(cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: K.Yes(Nt.Exp.is_valid(e, nv)),
  +hok: Ex.ExpOk(ScrubUnused(use, e), n),
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(e, ok, t, r)), n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, mgs, mxs, mqs),
  sr: Sigma<&2, &2, Nt.Wd, yw2 =>
    K.P2({Nt.Exp.run(ScrubUnused(use, e), vs, ws, gs, pg) == Some{yw2} : Maybe<&2, Nt.Wd>},
      Bool.pick(Data, use, {yw2 == yw : Nt.Wd}, Unit))>) ->
  Sigma<&2, &2, Nt.Wd, yw2 =>
    K.P2(Bool.pick(Data, use, {yw2 == yw : Nt.Wd}, Unit),
      Ex.NeedRes(ScrubUnused(use, e), ok, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, yw2, Ex.Exp.budget(e), c, m, pc, acc, mgs, mxs, mqs, most))>:
  (+yw2, (ev2, hy2)) = sr
  +sy = ScrubUnused(use, e)
  -t1 = Cd.Exp.need(sy, ok, t, r)
  +en = scrub.unused.need(use, e, ok, t, r, d0 => t0 => r0 => scrub.exp.put(e, d0, t0, r0))
  +eb = scrub.unused.budget(use, e, scrub.exp.budget(e))
  +htop_s : Li.Le(Ex.Out.top(t1), top) = (%Equal.sym(Cd.Out, t1, Cd.Exp.need(e, ok, t, r), en) : Li.Le(Ex.Out.top(_), top); htop_o)
  +hb_s : Bl.Block(Ex.Out.xs(t1), n, m, pc, kc) = (%Equal.sym(Cd.Out, t1, Cd.Exp.need(e, ok, t, r), en) : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb)
  +res = Ew.exp.need.real(sy, ok, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, yw2, c, m, pc, kc, acc, mgs, mxs, mqs, most, nv,
    hgs, hvs_t, ht_top, htop_s, hsp, hbool, hu, scrub.unused.valid(use, e, nv, scrub.exp.valid(e, nv, hv)), hok, ev2, hi, hb_s, at)
  (yw2, (hy2, (%eb : Ex.NeedRes(sy, ok, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, yw2, _, c, m, pc, acc, mgs, mxs, mqs, most); res)))

def step.test.step3(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h0: Cd.Out, +m0: Cd.Out, +res: Bool,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +k1: Nat, +k2: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +pc2: U32, +kc2: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(x)), +hk2: L.Le(k2, Ex.Exp.budget(y)),
  +s3_1: Bl.Same3(m, m1), +s3_2: Bl.Same3(m1, m2),
  +hsi2: StateInv.of2(n, top, ws, gs_r, pg, most, vs, cs, bank, m2),
  +hb2: Bl.Block(Ex.Out.xs(put.steps(o, x, vs, y, h0, m0)), n, m2, pc2, kc2),
  phm: Ex.Peel(h0, m0),
  jr: Ex.JumpRes(n, top, U32.from_nat(Nat.double(top)), Te.of2.of2(ws, gs_r, pg, most), vs, cs, bank,
    Ex.JumpTarget(pc2, Cd.Out.count(put.steps(o, x, vs, y, h0, m0)),
      Bool.pick(U32, res, Cd.Out.count(h0), Cd.Out.count(m0))),
    Nat.double(List.length(&2, Cd.Step, Cd.Test.steps(o, Te.ref.of2(x, vs), Te.ref.next(y, x, vs)))),
    Md.Steps.of3(k2, k1, c, most), m2, acc, gs, xs, qs, most)) ->
  Step5(Ex.add.budget(x, y), n, top, ws, gs_r, pg, vs, cs, bank, Bool.pick(Cd.Out, res, h0, m0), c, m, acc, gs, xs, qs, most):
  (+k3, (+m3, (+hk3, (+s3_3, (sm3, (_, (_, (hi3, at3)))))))) = jr
  -t5 = Md.Steps.Steps2(k3, k2, k1, c, most)
  +t4 = Cd.Out.count(m0)
  +t3 = Cd.Out.count(h0)
  -t1 = Md.Steps(Nat.add(k1, Nat.add(k2, k3)), c, most)
  +t = List.length(&2, Nt.Wd, vs)
  +ss = Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Te.ref.ok2(y, x, t))
  +st = Cd.Steps.put(ss, t3, t4, h0)
  +t6 = Bl.block.same3(Ex.Out.xs(st), n, m2, m3, pc2, kc2, s3_3, hb2)
  +hk3_4 = K.le.trans(k3, Te.double.of3(ss), 4n, hk3, Ex.test.steps.budget(o, Cd.Exp.ref(x, True{}, t), Te.ref.ok2(y, x, t)))
  {\{Tuple: kc3 => hbr3 => (+sp = List.length(&2, Fr.Saved, cs); +two = U32.from_nat(Nat.double(top)); +t2 = List.length(&2, Nt.Wd, vs); +st2 = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t2), Te.ref.ok2(y, x, t2)), t3, t4, h0); +pc_out = Ex.JumpTarget(pc2, Cd.Out.count(st2), Bool.pick(U32, res, t3, t4)); +s3_12 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1); +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_3, s3_12); +ecfg : {t1 == t5 : Md.Cfg} = Equal.trans(Md.Cfg, t1, Md.Steps(Nat.add(k2, k3), Md.Steps(k1, c, most), most), t5, Hs.steps.add(k1, Nat.add(k2, k3), c, most), Hs.steps.add(k2, k3, Md.Steps(k1, c, most), most)); (Nat.add(k1, Nat.add(k2, k3)), (m3, (pc_out, (kc3, (Li.le([k1, Ex.Exp.budget(x), k2, Ex.Exp.budget(y), k3], [Li.F{Li.V{0n}, Li.V{1n}}, Li.F{Li.V{2n}, Li.V{3n}}, Li.F{Li.V{4n}, Li.C{4n}}], Li.P{Li.V{0n}, Li.P{Li.V{2n}, Li.V{4n}}}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.C{4n}}}, (hk1, (hk2, (hk3_4, {==})))), (s3_all, (hbr3, (state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m2, m3, most, sm3, hi3, hsi2), %Equal.sym(Md.Cfg, t1, t5, ecfg) : Aw.At(_, m3, pc_out, Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs); at3))))))))); \{}} : @peeled2: Sigma<&2, &2, U32, kc32 => Bl.Block(Ex.Out.xs(Bool.pick(Cd.Out, res, h0, m0)), n, m3, Ex.JumpTarget(pc2, Cd.Out.count(put.steps(o, x, vs, y, h0, m0)), Bool.pick(U32, res, t3, t4)), kc32)> -> Step5(Ex.add.budget(x, y), n, top, ws, gs_r, pg, vs, cs, bank, Bool.pick(Cd.Out, res, h0, m0), c, m, acc, gs, xs, qs, most)}(By.bool(res, res2 => Sigma<&2, &2, U32, kc22 => Bl.Block(Ex.Out.xs(Bool.pick(Cd.Out, res2, h0, m0)), n, m3, Ex.JumpTarget(pc2, Cd.Out.count(st), Bool.pick(U32, res2, t3, t4)), kc22)>, Ex.peel.steps(ss, t3, t4, h0)(n)(m3)(pc2)(kc2)(t6), Ex.peel.trans(st, h0, m0, Ex.peel.steps(ss, t3, t4, h0), phm)(n)(m3)(pc2)(kc2)(t6)))

def step.test.step1(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h0: Cd.Out, +m0: Cd.Out,
  +xw: Nt.Wd, +yw: Nt.Wd, +res: Bool,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvo: K.Yes(Nt.Test.is_valid(o)), +hvy: K.Yes(Nt.Exp.is_valid(y, nv)),
  +htok: Ex.TestOk(ScrubTest(o), n), +hoky: Ex.ExpOk(TestCodeUsesY.of2(o, y), n),
  +hcx: K.Yes(Cn.Few(xw)),
  +evy: {Nt.Exp.run(y, vs, ws, gs_r, pg) == Some{yw} : Maybe<&2, Nt.Wd>},
  +hev: {Nt.Test.run(o, xw, yw) == Some{res} : Maybe<&2, Bool>},
  +hsi: StateInv.of2(n, top, ws, gs_r, pg, most, vs, cs, bank, m),
  phm: Ex.Peel(h0, m0),
  nx: Ex.NeedRes(x, True{}, List.length(&2, Nt.Wd, vs),
    Cd.Exp.need(y, Te.ok2.of2(x, vs), Te.next.of2(x, vs),
      put.steps(o, x, vs, y, h0, m0)),
    n, top, U32.from_nat(Nat.double(top)), Te.of2.of2(ws, gs_r, pg, most), vs, cs, bank, xw, Ex.Exp.budget(x), c, m, pc, acc, gs, xs, qs, most)) ->
  Step5(Ex.add.budget(x, y), n, top, ws, gs_r, pg, vs, cs, bank, Bool.pick(Cd.Out, res, h0, m0), c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rwx, (rmx1, (+rbx, (+nax, (_, (+htu, (+hut_x, (+htr1, (+hb1, at1)))))))))))))))))))) = nx
  -t4 = AllCountOk(gs_r)
  +t1 = TestCodeUsesY(o)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +st = Te2.put.steps(o, x, t, y, ok2, u, h0, m0)
  +r1 = Cd.Exp.need(y, ok2, u, st)
  +pc1 = Ex.JumpTarget.count2(pc, x, t, r1)
  +hsi1 = state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  {\{Tuple: +yw2 => \{Tuple: hy2 => \{Tuple: +k2 => \{Tuple: +m2 => \{Tuple: +kc2 => \{Tuple: +yl => \{Tuple: +yh => \{Tuple: hk2 => \{Tuple: s3_2 => \{Tuple: +sm2 => \{Tuple: sr2 => \{Tuple: kb2 => \{Tuple: +hi2 => \{Tuple: rwy2 => \{Tuple: +rmy2 => \{Tuple: rby2 => \{Tuple: nay2 => \{Tuple: hlvy2 => \{Tuple: _ => \{Tuple: hut_y => \{Tuple: _ => \{Tuple: +hb2 => at2 => (+sp = List.length(&2, Fr.Saved, cs); +fp = Fr.Fp(sp, top, bank); +two2 = U32.from_nat(Nat.double(top)); +t2 = List.length(&2, Nt.Wd, vs); +u2 = Cd.Exp.next(x, True{}, t2); +ok22 = Cd.Exp.ok2(x, True{}, t2); +rx = Cd.Exp.ref(x, True{}, t2); +sy = TestCodeUsesY.of2(o, y); +rsy = Cd.Exp.ref(sy, ok22, u2); +ry = Cd.Exp.ref(y, ok22, u2); +t3 = Cd.Test.steps(o, rx, ry); +st2 = Cd.Steps.put(t3, Cd.Out.count(h0), Cd.Out.count(m0), h0); +pc2 = Ex.JumpTarget(pc1, Cd.Out.count(Cd.Exp.need(sy, ok22, u2, st2)), Cd.Out.count(st2)); +rmx2 = Ex.ref.match.keep_below(rx, n, m1, m2, fp, u2, xl, xh, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rbx, rmx1); +hcomp = Ex.compat.ok2(ok22, rx, rsy, n, m2, fp, xl, xh, yl, yh, {==}, hlvy2, rmx2, rmy2); +hvo_s : K.Yes(Nt.Test.is_valid(ScrubTest(o))) = (%Equal.sym(Bool, Nt.Test.is_valid(ScrubTest(o)), Nt.Test.is_valid(o), scrub.test.valid(o)) : K.Yes(_); hvo); +hev_s : {Nt.Test.run(ScrubTest(o), xw, yw2) == Some{res} : Maybe<&2, Bool>} = Equal.trans(Maybe<&2, Bool>, Nt.Test.run(ScrubTest(o), xw, yw2), Nt.Test.run(o, xw, yw), Some{res}, scrub.test.run.eq(t1, o, xw, yw, yw2, hcx, {==}, hy2), hev); +hse_s = Ew.test.val1(ScrubTest(o), n, Ew.labels.inj(n, hu), hvo_s)(rx)(rsy)(xw)(yw2)(res)(xl)(xh)(yl)(yh)(m2)(fp)(top)(hbool)(htok)(nax)(nay2)(hcomp)(ref_bound.mono(rx, u2, top, hut_x, rbx))(ref_bound.mono(rsy, Cd.Exp.next(sy, ok22, u2), top, hut_y, rby2))(rmx2)(rmy2)(rwx)(rwy2)(hev_s); +hse : Ex.StepsEval(t3, n, m2, fp, top, res) = (%scrub.test.steps.eq(t1, o, rx, y, ok22, u2, {==}) : Ex.StepsEval(_, n, m2, fp, top, res); hse_s); +hsi2 = state_inv.of_exp(n, top, two2, ws, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m1, m2, most, sm2, hi2, hsi1); step.test.step3(o, x, y, h0, m0, res, n, top, ws, gs_r, pg, vs, cs, bank, c, k1, k2, m, m1, m2, pc2, kc2, acc, gs, xs, qs, most, hk1, hk2, s3_1, s3_2, hsi2, hb2, phm, Ex.steps.put(t3, Cd.Out.count(h0), Cd.Out.count(m0), h0, res, n, top, two2, Te.of2.of2(ws, gs_r, pg, most), vs, cs, bank, Md.Steps.of3(k2, k1, c, most), m2, pc2, kc2, acc, gs, xs, qs, most, gs8.of2(n, top, two2, ws, gs_r, pg, most, vs, cs, bank, m2, hsi2), hvs_top, htop, hsp, {==}, hse, hi2, hb2, at2))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @ny2: Sigma<&2, &2, Nt.Wd, yw22 => K.P2(Bool.pick(Data, t1, {yw22 == yw : Nt.Wd}, Unit), Ex.NeedRes(TestCodeUsesY.of2(o, y), Te.ok2.of2(x, vs), Te.next.of2(x, vs), put.steps(o, x, vs, y, h0, m0), n, top, U32.from_nat(Nat.double(top)), Te.of2.of2(ws, gs_r, pg, most), vs, cs, bank, yw22, Ex.Exp.budget(y), Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most))> -> Step5(Ex.add.budget(x, y), n, top, ws, gs_r, pg, vs, cs, bank, Bool.pick(Cd.Out, res, h0, m0), c, m, acc, gs, xs, qs, most)}((+ac = inv.all_count_ok(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, m1, hi1); +ac_vs = K.p2.fst(AllCountOk(vs), K.P2(AllCountOk(ws), t4), ac); +ac_wg = K.p2.snd(AllCountOk(vs), K.P2(AllCountOk(ws), t4), ac); +ac_ws = K.p2.fst(AllCountOk(ws), t4, ac_wg); +ac_gs = K.p2.snd(AllCountOk(ws), t4, ac_wg); +ev_s = K.p2.fst({run.ScrubExp(y, vs, ws, gs_r, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, K.Yes(Cn.Few(yw)), scrub.exp.run(y, vs, ws, gs_r, pg, nv, yw, ac_vs, ac_ws, ac_gs, hvy, evy)); exp.need.unused.of(t1, y, ok2, u, st, n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, yw, Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most, nv, gs8.of2(n, top, two, ws, gs_r, pg, most, vs, cs, bank, m1, hsi1), htu, hut_x, htr1, hsp, hbool, hu, hvy, hoky, hi1, hb1, at1, scrub.unused.run(t1, y, vs, ws, gs_r, pg, yw, ev_s))))

# LAW: Execute test prefix of Nt.Ins.if / Nt.Ins.fix, landing at h0 (True) or m0 (False) in <= budget(x) + budget(y) + 4 steps
def step.test(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h0: Cd.Out, +m0: Cd.Out,
  +xw: Nt.Wd, +yw: Nt.Wd, +res: Bool,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(x, True{}, List.length(&2, Nt.Wd, vs),
    Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs)),
      Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs)))), Cd.Out.count(h0), Cd.Out.count(m0), h0)))), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvo: K.Yes(Nt.Test.is_valid(o)),
  +hvx: K.Yes(Nt.Exp.is_valid(x, nv)), +hvy: K.Yes(Nt.Exp.is_valid(y, nv)),
  +evx: {Nt.Exp.run(x, vs, ws, gs_r, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
  +evy: {Nt.Exp.run(y, vs, ws, gs_r, pg) == Some{yw} : Maybe<&2, Nt.Wd>},
  +hev: {Nt.Test.run(o, xw, yw) == Some{res} : Maybe<&2, Bool>},
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Exp.need(x, True{}, List.length(&2, Nt.Wd, vs),
    Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs)),
      Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs)))), Cd.Out.count(h0), Cd.Out.count(m0), h0)))), n),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  phm: Ex.Peel(h0, m0),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(x, True{}, List.length(&2, Nt.Wd, vs),
    Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs)),
      Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs)))), Cd.Out.count(h0), Cd.Out.count(m0), h0)))), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  K.P2(InstrWordsOk(Ex.Out.xs(h0), n),
    Step5(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), n, top, ws, gs_r, pg, vs, cs, bank, Bool.pick(Cd.Out, res, h0, m0), c, m, acc, gs, xs, qs, most)):
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +rx = Cd.Exp.ref(x, True{}, t)
  +ry = Cd.Exp.ref(y, ok2, u)
  +st = Cd.Steps.put(Cd.Test.steps(o, rx, ry), Cd.Out.count(h0), Cd.Out.count(m0), h0)
  +r1 = Cd.Exp.need(y, ok2, u, st)
  +sc = scrub.need.ok(K.P2(Ex.ExpOk(ScrubUnused(TestCodeUsesY(o), y), n), K.P2(Ex.TestOk(ScrubTest(o), n), InstrWordsOk(Ex.Out.xs(h0), n))),
    True{}, x, True{}, t, r1, n, nv, hbool, hvx, hiw,
    hi_y =>
      swap_x_y(Ex.ExpOk(ScrubUnused(TestCodeUsesY(o), y), n), RefWordsOk(rx, n), K.P2(Ex.TestOk(ScrubTest(o), n), InstrWordsOk(Ex.Out.xs(h0), n)),
        scrub.need.ok(K.P2(RefWordsOk(rx, n), K.P2(Ex.TestOk(ScrubTest(o), n), InstrWordsOk(Ex.Out.xs(h0), n))),
          TestCodeUsesY(o), y, ok2, u, st, n, nv, hbool, hvy, hi_y,
          hi_st =>
            (+pt = scrub.test.ok(o, rx, ry, Cd.Out.count(h0), Cd.Out.count(m0), h0, n, hbool, hi_st);
             +ht0 = K.p2.fst(Ex.TestOk(ScrubTest(o), n), K.P2(RefWordsOk(rx, n), K.P2(Bool.pick(Data, TestCodeUsesY(o), RefWordsOk(ry, n), Unit), InstrWordsOk(Ex.Out.xs(h0), n))), pt);
             +pt1 = K.p2.snd(Ex.TestOk(ScrubTest(o), n), K.P2(RefWordsOk(rx, n), K.P2(Bool.pick(Data, TestCodeUsesY(o), RefWordsOk(ry, n), Unit), InstrWordsOk(Ex.Out.xs(h0), n))), pt);
             +hx0 = K.p2.fst(RefWordsOk(rx, n), K.P2(Bool.pick(Data, TestCodeUsesY(o), RefWordsOk(ry, n), Unit), InstrWordsOk(Ex.Out.xs(h0), n)), pt1);
             +pt2 = K.p2.snd(RefWordsOk(rx, n), K.P2(Bool.pick(Data, TestCodeUsesY(o), RefWordsOk(ry, n), Unit), InstrWordsOk(Ex.Out.xs(h0), n)), pt1);
             +hy0 = K.p2.fst(Bool.pick(Data, TestCodeUsesY(o), RefWordsOk(ry, n), Unit), InstrWordsOk(Ex.Out.xs(h0), n), pt2);
             +hi_h0 = K.p2.snd(Bool.pick(Data, TestCodeUsesY(o), RefWordsOk(ry, n), Unit), InstrWordsOk(Ex.Out.xs(h0), n), pt2);
             (hy0, (hx0, (ht0, hi_h0)))))))
  +hokx = K.p2.fst(Ex.ExpOk(ScrubExp(x), n), K.P2(Ex.ExpOk(ScrubUnused(TestCodeUsesY(o), y), n), K.P2(Ex.TestOk(ScrubTest(o), n), InstrWordsOk(Ex.Out.xs(h0), n))), sc)
  +sc1 = K.p2.snd(Ex.ExpOk(ScrubExp(x), n), K.P2(Ex.ExpOk(ScrubUnused(TestCodeUsesY(o), y), n), K.P2(Ex.TestOk(ScrubTest(o), n), InstrWordsOk(Ex.Out.xs(h0), n))), sc)
  +hoky = K.p2.fst(Ex.ExpOk(ScrubUnused(TestCodeUsesY(o), y), n), K.P2(Ex.TestOk(ScrubTest(o), n), InstrWordsOk(Ex.Out.xs(h0), n)), sc1)
  +sc2 = K.p2.snd(Ex.ExpOk(ScrubUnused(TestCodeUsesY(o), y), n), K.P2(Ex.TestOk(ScrubTest(o), n), InstrWordsOk(Ex.Out.xs(h0), n)), sc1)
  +htok = K.p2.fst(Ex.TestOk(ScrubTest(o), n), InstrWordsOk(Ex.Out.xs(h0), n), sc2)
  +hi_h0 = K.p2.snd(Ex.TestOk(ScrubTest(o), n), InstrWordsOk(Ex.Out.xs(h0), n), sc2)
  +hi0 = state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi)
  +ac = inv.all_count_ok(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, m, hi0)
  +ac_vs = K.p2.fst(AllCountOk(vs), K.P2(AllCountOk(ws), AllCountOk(gs_r)), ac)
  +ac_wg = K.p2.snd(AllCountOk(vs), K.P2(AllCountOk(ws), AllCountOk(gs_r)), ac)
  +ac_ws = K.p2.fst(AllCountOk(ws), AllCountOk(gs_r), ac_wg)
  +ac_gs = K.p2.snd(AllCountOk(ws), AllCountOk(gs_r), ac_wg)
  +hcx = K.p2.snd({Nt.Exp.run(ScrubExp(x), vs, ws, gs_r, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, K.Yes(Cn.Few(xw)),
    scrub.exp.run(x, vs, ws, gs_r, pg, nv, xw, ac_vs, ac_ws, ac_gs, hvx, evx))
  (hi_h0,
   step.test.step1(o, x, y, h0, m0, xw, yw, res, n, top, ws, gs_r, pg, vs, cs, bank, c, m, pc, acc, gs, xs, qs, most, nv,
     htop, hvs_top, hsp, hbool, hu, hvo, hvy, htok, hoky, hcx, evy, hev, hsi, phm,
     exp.need.of_code(x, True{}, t, r1, n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, xw, c, m, pc, kc, acc, gs, xs, qs, most, nv,
       state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi),
       K.le.refl(t), hvs_top, htop_o, hsp, hbool, hu, hvx, hokx, evx, hi0, hb, at)))

# Fix-call none-check: Test(eq, local(len(vs)), None64, count(q0), Put(return, Status.none, any, 0, q0))
def FixNoneRes(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +w: Nt.Wd, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +q0: Cd.Out, +b: Bool, -c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  match b:
    case True{}:
      RetOut5(4n, n, top, ws, gs_r, pg, Nt.Wds.snoc(vs2, Nt.Status.none()), rest_cs, bank2, pc2, c, m, acc, gs, xs, qs, most)
    case False{}:
      Step5(2n, n, top, ws, gs_r, pg, Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, q0, c, m, acc, gs, xs, qs, most)

def step.fix.none_check.ret(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +w: Nt.Wd, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +q0: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, 2n), +s3_1: Bl.Same3(m, m1),
  +hsi1: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m1, most),
  +hvs1: Li.Le(Te.length.of3(vs, w), top),
  +hvs2: Li.Le(1n+List.length(&2, Nt.Wd, vs2), top),
  +hsp: Fr.le.of22(rest_cs),
  hdat1: F.At(m1, 3, U32.add(pc2, 3), Te.from_nat.of2(vs2)),
  peeled: Sigma<&2, &2, U32, kc1 => Bl.Block(Ex.Out.xs(Te.Put.return(q0)), n, m1, pc1, kc1)>,
  at1: Aw.At(Md.Steps(k1, c, most), m1, pc1,
    Fr.from_nat.of23(rest_cs, top, bank),
    Fr.from_nat.of22(rest_cs, top, bank),
    Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  RetOut5(4n, n, top, ws, gs_r, pg, Nt.Wds.snoc(vs2, Nt.Status.none()), rest_cs, bank2, pc2, c, m, acc, gs, xs, qs, most):
  (+kc1, hbp1) = peeled
  +t2 = Nt.Wds.snoc(vs, w)
  +t1 = Nt.Status.none()
  +two = U32.from_nat(Nat.double(top))
  +ins0 : Cd.Instr = Te.Instr.return()
  +hbp1a : Bl.Block(Con{ins0, Ex.Out.xs(q0)}, n, m1, pc1, kc1) = (%Ex.out.xs.ins(q0, ins0) : Bl.Block(_, n, m1, pc1, kc1); hbp1)
  +rnone : Re.Is(n, t1, 2, 0) = (({==}, Unit{}), (Equal.sym(U32, Re.Number(n, Cd.Word32.k{2}), 2, Ex.number.k(n, 2)), Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, Ex.number.k(n, 0))))
  +he_none : Ct.RefHolds(Cd.Wd.ref(t1), n, t1, m1, Fr.Fp(1n+Fr.length.of2(rest_cs), top, bank)) =
    (2, (0, (rnone, (Equal.sym(U32, Re.Number(n, Cd.Word32.k{2}), 2, Ex.number.k(n, 2)), Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, Ex.number.k(n, 0))))))
  ret.step5.fin(2n, n, top, ws, gs_r, pg, t2, pc2, bank2, vs2, t1, rest_cs, bank, c, k1, m, m1, acc, gs, xs, qs, most, hk1, s3_1, hsi1,
    return.step5(n, top, Te.of2.of2(ws, gs_r, pg, most), t2, pc2, bank2, vs2, rest_cs, bank,
      Cd.Wd.ref(t1), Cd.Word32.k{0}, t1, Ex.Out.xs(q0),
      Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most,
      state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), t2, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m1, most, hsi1),
      hvs1, hvs2, hsp,
      state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), t2, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m1, most, hsi1),
      state_inv.r5(n, top, two, ws, gs_r, pg, U32.to_nat(most), t2, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m1, most, hsi1),
      he_none, hdat1, hbp1a, at1))

def words.snoc.last(vs: List<&2, Nt.Wd>, +n: Re.Nums, +m: Mm.Buffers, +b: U32, +base: Nat, +w: Nt.Wd,
  hw: St.Words(Nt.Wds.snoc(vs, w), n, m, b, base)) -> St.Has(n, w, m, b, Te.add.of2(vs, base)):
  match vs hw:
    case Nil{} Tuple{hh, _}:
      hh
    case Con{_, +rest} Tuple{_, hrest}:
      %K.add.succ(List.length(&2, Nt.Wd, rest), base) : St.Has(n, w, m, b, _)
      words.snoc.last(rest, n, m, b, 1n+base, w, hrest)

# LAW: Execute fix's none-check after recursive call: returns Status.none in <= 4 steps if none, else jumps to q0 in <= 2 steps
def step.fix.none_check(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +w: Nt.Wd, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +q0: Cd.Out, +b: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hvs_top: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hvs2: Li.Le(1n+List.length(&2, Nt.Wd, vs2), top),
  +hsp: Fr.le.of22(rest_cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hev: {Nt.Test.run(Nt.Test.none{}, w, w) == Some{b} : Maybe<&2, Bool>},
  hdat: F.At(m, 3, U32.add(pc2, 3), Te.from_nat.of2(vs2)),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m, most),
  +hb: Bl.Block(Ex.Out.xs(Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), Cd.Out.count(q0), Te.Put.return(q0))), n, m, pc, kc),
  at: Aw.At(c, m, pc,
    Fr.from_nat.of23(rest_cs, top, bank),
    Fr.from_nat.of22(rest_cs, top, bank),
    Fr.from_nat.of10(rest_cs), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  FixNoneRes(n, top, ws, gs_r, pg, vs, w, pc2, bank2, vs2, rest_cs, bank, q0, b, c, m, acc, gs, xs, qs, most):
  ((_, (_, (_, (hvs_w, _)))), _) = hsi
  +t5 = Cd.Out.count(q0)
  +t4 = Te.Put.return(q0)
  +t3: Fr.Saved = Fr.Saved{pc2, bank2, vs2}
  +t1 = Nt.Wds.snoc(vs, w)
  {\{Tuple: +wl => \{Tuple: +wh => \{Tuple: +rw => +hh => (+sp : Nat = 1n+Fr.length.of2(rest_cs); +fp = Fr.Fp(sp, top, bank); +two = U32.from_nat(Nat.double(top)); +t = List.length(&2, Nt.Wd, vs); +p1 = t4; +htop = Li.le([t, top], [Li.f.P()], Li.C{1n}, Li.V{1n}, (hvs_top, {==})); +hvs1 : Li.Le(Te.length.of3(vs, w), top) = (%Equal.sym(Nat, Te.length.of3(vs, w), 1n+t, Ct.snoc.len(vs, w)) : Li.Le(_, top); hvs_top); +hse = Ew.test.val1(Nt.Test.none{}, n, Ew.labels.inj(n, hu), {==})(Cd.Ref.local{t})(Cd.Ref.local{t})(w)(w)(b)(wl)(wh)(wl)(wh)(m)(fp)(top)(hbool)(Unit{})(Unit{})(Unit{})(Unit{})(hvs_top)(hvs_top)(hh)(hh)(rw)(rw)(hev); {\{True: \{Tuple: k1 => \{Tuple: +m1 => \{Tuple: hk1 => \{Tuple: +s3_1 => \{Tuple: sm1 => \{Tuple: _ => \{Tuple: _ => \{Tuple: hi1 => at1t => (+two2 = U32.from_nat(Nat.double(top)); +t2 = List.length(&2, Nt.Wd, vs); +p12 = t4; +tr = Te.Test.eq(t2, q0, p12); +hsi1 = state_inv.of_exp(n, top, two2, ws, gs_r, pg, U32.to_nat(most), t1, t1, Con{t3, rest_cs}, bank, m, m1, most, sm1, hi1, hsi); +hb1 = Bl.block.same3(Ex.Out.xs(tr), n, m, m1, pc, kc, s3_1, hb); ptr_p1 = Ex.peel.test(Ma.Op.eq{}, Cd.Ref.local{t2}, Cd.None64(), t5, p12); +hdat1 = Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, U32.add(pc2, 3)), Me.Read(m, 3, U32.add(pc2, 3)), Some{Te.from_nat.of2(vs2)}, Bl.same3.read(m, m1, U32.add(pc2, 3), s3_1), hdat); step.fix.none_check.ret(n, top, ws, gs_r, pg, vs, w, pc2, bank2, vs2, rest_cs, bank, q0, c, k1, m, m1, Ex.JumpTarget.count(pc, tr, p12), acc, gs, xs, qs, most, hk1, s3_1, hsi1, hvs1, hvs2, hsp, hdat1, ptr_p1(n)(m1)(pc)(kc)(hb1), at1t)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{False: \{Tuple: k1 => \{Tuple: +m1 => \{Tuple: hk1 => \{Tuple: +s3_1 => \{Tuple: sm1 => \{Tuple: _ => \{Tuple: _ => \{Tuple: hi1 => at1f => (+two2 = U32.from_nat(Nat.double(top)); +t2 = List.length(&2, Nt.Wd, vs); +p12 = t4; +tr = Te.Test.eq(t2, q0, p12); +hsi1 = state_inv.of_exp(n, top, two2, ws, gs_r, pg, U32.to_nat(most), t1, t1, Con{t3, rest_cs}, bank, m, m1, most, sm1, hi1, hsi); +hb1 = Bl.block.same3(Ex.Out.xs(tr), n, m, m1, pc, kc, s3_1, hb); ptr_p1 = Ex.peel.test(Ma.Op.eq{}, Cd.Ref.local{t2}, Cd.None64(), t5, p12); ptr_q0 = Ex.peel.trans(tr, p12, q0, ptr_p1, Ex.peel.put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0)); {\{Tuple: kc1 => hbq1 => (k1, (m1, (Ex.JumpTarget.count(pc, tr, q0), (kc1, (hk1, (s3_1, (hbq1, (hsi1, at1f)))))))); \{}} : @peeled2: Sigma<&2, &2, U32, kc12 => Bl.Block(Ex.Out.xs(q0), n, m1, Ex.JumpTarget.count(pc, tr, q0), kc12)> -> Step5(2n, n, top, ws, gs_r, pg, t1, Con{t3, rest_cs}, bank, q0, c, m, acc, gs, xs, qs, most)}(ptr_q0(n)(m1)(pc)(kc)(hb1))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @b2: Bool -> @jr2: Ex.JumpRes(n, top, U32.from_nat(Nat.double(top)), Te.of2.of2(ws, gs_r, pg, most), t1, Con{t3, rest_cs}, bank, Ex.JumpTarget(pc, Cd.Out.count(Cd.Test(Ma.Op.eq{}, Te.local.of2(vs), Cd.None64(), t5, t4)), Bool.pick(U32, b2, Cd.Out.count(t4), t5)), 2n, c, m, acc, gs, xs, qs, most) -> FixNoneRes(n, top, ws, gs_r, pg, vs, w, pc2, bank2, vs2, rest_cs, bank, q0, b2, c, m, acc, gs, xs, qs, most)}(b, Ex.steps.put(Cd.Test.steps(Nt.Test.none{}, Cd.Ref.local{t}, Cd.Ref.local{t}), Cd.Out.count(p1), t5, p1, b, n, top, two, Te.of2.of2(ws, gs_r, pg, most), t1, Con{t3, rest_cs}, bank, c, m, pc, kc, acc, gs, xs, qs, most, state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), t1, Con{t3, rest_cs}, bank, m, most, hsi), hvs1, htop, hsp, {==}, hse, state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), t1, Con{t3, rest_cs}, bank, m, most, hsi), hb, at))); \{}}; \{}}; \{}} : @hhas2: St.Has(n, w, m, 0, Nat.add(List.length(&2, Nt.Wd, vs), Fr.Fp(1n+Fr.length.of2(rest_cs), top, bank))) -> FixNoneRes(n, top, ws, gs_r, pg, vs, w, pc2, bank2, vs2, rest_cs, bank, q0, b, c, m, acc, gs, xs, qs, most)}(words.snoc.last(vs, n, m, 0, Fr.Fp(1n+Fr.length.of2(rest_cs), top, bank), w, hvs_w))

# 5b. Exact `S.Ins` Decoders & `step.set`, `step.store`, `step.put`, `step.flat_get`, `step.flat_set`
# ---------------------------------------------------------------------------------------------------

def InsE(+x: Cd.Ref, +y: Cd.Ref, +pc: U32, +kc: U32) -> U32:
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(mx)))
  U32.or(0, De.or.e(mx, my))

def decode.ins.two(+op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +nax: Ex.NotAny(x), +nay: Ex.NotAny(y), +hcomp: Ex.Compat(x, y),
  rmx: Ex.RefMatch(x, n, m, fp, xl, xh), rmy: Ex.RefMatch(y, n, m, fp, yl, yh),
  hb: Bl.Block(Con{Cd.Instr{op, x, y, 0, d}, rest}, n, m, pc, kc)) ->
  S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(op), InsE(x, y, pc, kc), Re.Number(n, d), xl, xh, yl, yh):
  -t4 = Re.Number(n, d)
  -t3 = Ma.Op.number(op)
  -t2 = U32.from_nat(fp)
  -t1 = InsE(x, y, pc, kc)
  {\{Tuple: +x1 => \{Tuple: +x2 => \{Tuple: +y1 => \{Tuple: +y2 => \{Tuple: vx => \{Tuple: vy => ins => (+qx = Ex.isval.eq(x, xl, xh, x1, x2, nax, vx); +ex1 = K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, qx); +ex2 = K.p2.snd({x1 == xl : U32}, {x2 == xh : U32}, qx); +qy = Ex.isval.eq(y, yl, yh, y1, y2, nay, vy); +ey1 = K.p2.fst({y1 == yl : U32}, {y2 == yh : U32}, qy); +ey2 = K.p2.snd({y1 == yl : U32}, {y2 == yh : U32}, qy); %ex1 : S.Ins(m, pc, t2, t3, t1, t4, _, xh, yl, yh); %ex2 : S.Ins(m, pc, t2, t3, t1, t4, x1, _, yl, yh); %ey1 : S.Ins(m, pc, t2, t3, t1, t4, x1, x2, _, yh); %ey2 : S.Ins(m, pc, t2, t3, t1, t4, x1, x2, y1, _); ins); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @dec2: Sigma<&2, &2, U32, x12 => Sigma<&2, &2, U32, x22 => Sigma<&2, &2, U32, y12 => Sigma<&2, &2, U32, y22 => K.P2(Ex.IsVal(x, xl, xh, x12, x22), K.P2(Ex.IsVal(y, yl, yh, y12, y22), S.Ins(m, pc, t2, t3, t1, t4, x12, x22, y12, y22)))>>>> -> S.Ins(m, pc, t2, t3, t1, t4, xl, xh, yl, yh)}(Ex.decode.ins(op, x, y, d, rest, n, m, pc, kc, fp, xl, xh, yl, yh, hcomp, rmx, rmy, hb))

def InsW0(+op: Ma.Op, +x: Cd.Ref, +pc: U32, +kc: U32) -> U32:
  +mx = Te.mode.of2(x, kc, pc)
  +ee = InsE(x, Cd.Ref.any{}, pc, kc)
  U32.or(U32.or(Ma.Op.number(op), U32.shln(De.Mode.m(mx), 8n)), U32.or(U32.shln(1, 10n), U32.shln(ee, 12n)))

def InsW1(+x: Cd.Ref, +pc: U32, +kc: U32) -> U32:
  De.Mode.a(Te.mode.of2(x, kc, pc))

def decode.ins.one(+op: Ma.Op, +x: Cd.Ref, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32,
  +nax: Ex.NotAny(x), +hcomp: Ex.Compat(x, Cd.Ref.any{}),
  rmx: Ex.RefMatch(x, n, m, fp, xl, xh),
  hb: Bl.Block(Con{Cd.Instr{op, x, Cd.Ref.any{}, 0, d}, rest}, n, m, pc, kc)) ->
  S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(op), InsE(x, Cd.Ref.any{}, pc, kc), Re.Number(n, d), xl, xh, InsW0(op, x, pc, kc), InsW1(x, pc, kc)):
  (+hc, (+hk, _)) = hb
  +t6 = Te.mode.of2(x, kc, pc)
  +t5 = InsW1(x, pc, kc)
  +t4 = InsW0(op, x, pc, kc)
  +t2 = InsE(x, Cd.Ref.any{}, pc, kc)
  +t1 = Ma.Op.number(op)
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +a2 = U32.add(at, Cd.Mode.size(mx))
  +my = Cd.Ref.mode(Cd.Ref.any{}, a2)
  +t3 = De.Link.words(Cd.Mode.words(my, Nil{}), n, Nil{})
  +ee = t2
  +ins_ws = De.Link.words(Cd.Modes.instr(mx, my, t1, 0, d, Nil{}), n, Nil{})
  +hlen : {List.length(&2, U32, ins_ws) == 4n : Nat} =
    %Ly.modes.instr.len(mx, my, t1, 0, d) : {List.length(&2, U32, ins_ws) == _ : Nat}
    Ly.link.len.nil(Cd.Modes.instr(mx, my, t1, 0, d, Nil{}), n)
  +sp_k = Ex.link.mode.split(x, Cd.Ref.any{}, at, n, m, kc, hk)
  +hkx = K.p2.fst(De.Code(De.Link.words(Cd.Mode.words(mx, Nil{}), n, t3), m, kc),
    De.Code(t3, m, U32.add(kc, Cd.Mode.size(mx))), sp_k)
  {\{Tuple: px => \{Tuple: +x1 => \{Tuple: +x2 => \{Tuple: vx => \{Tuple: hm => hx => (+qx = Ex.isval.eq(x, xl, xh, x1, x2, nax, vx); +ex1 = K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, qx); +ex2 = K.p2.snd({x1 == xl : U32}, {x2 == xh : U32}, qx); +at2 = U32.sub(kc, pc); +mx3 = Cd.Ref.mode(x, at2); +my2 = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at2, Cd.Mode.size(mx3))); %ex1 : S.Ins(m, pc, U32.from_nat(fp), t1, t2, Re.Number(n, d), _, xh, t4, t5); %ex2 : S.Ins(m, pc, U32.from_nat(fp), t1, t2, Re.Number(n, d), x1, _, t4, t5); De.instr(m, pc, U32.from_nat(fp), op, mx3, my2, 0, d, Nil{}, n, px, O.Mode.const{}, x1, x2, t4, t5, hm, {==}, Ex.compat.e(x, Cd.Ref.any{}, at, a2, hcomp), hc, hx, {\{Cd.Mode: m0 => a0 => i0 => _ => \{Re.Nums: ps0 => ls0 => hc0 => (+ee2 = U32.or(0, U32.or(i0, 0)); +w0 = U32.or(U32.or(t1, U32.shln(m0, 8n)), U32.or(U32.shln(1, 10n), U32.shln(ee2, 12n))); Bl.any.arg(w0, a0, 0, Re.Number(Re.Nums{ps0, ls0}, d), m, ee2, pc, U32.from_nat(fp), hc0)); \{}}; \{}} : @mx2: Cd.Mode -> @n2: Re.Nums -> @hc2: De.Code(De.Link.words(Cd.Modes.instr(mx2, Cd.Mode{1, 0, 0, Nil{}}, t1, 0, d, Nil{}), n2, Nil{}), m, pc) -> O.Arg(O.Mode.const{}, 0, U32.or(0, U32.or(De.Mode.e(mx2), 0)), pc, U32.from_nat(fp), m, U32.or(U32.or(t1, U32.shln(De.Mode.m(mx2), 8n)), U32.or(U32.shln(1, 10n), U32.shln(U32.or(0, U32.or(De.Mode.e(mx2), 0)), 12n))), De.Mode.a(mx2))}(t6, n, hc))); \{}}; \{}}; \{}}; \{}}; \{}} : @rx2: Sigma<&2, &2, O.Mode, mo => Sigma<&2, &2, U32, x12 => Sigma<&2, &2, U32, x22 => K.P2(Ex.IsVal(x, xl, xh, x12, x22), K.P2({De.Mode.m(t6) == O.Mode.number(mo) : U32}, O.Arg(mo, De.Mode.a(t6), t2, pc, U32.from_nat(fp), m, x12, x22)))>>> -> S.Ins(m, pc, U32.from_nat(fp), t1, t2, Re.Number(n, d), xl, xh, t4, t5)}(Ex.ref.to.arg(x, at, ee, pc, fp, kc, n, m, xl, xh, t3, ins_ws, Bl.u32.sub.cancel(pc, kc), Ex.compat.ex(x, Cd.Ref.any{}, at, a2, hcomp), hc, hlen, hkx, rmx))

# Word representation helpers

def wd.adr.lo(+n: Re.Nums, +a: Nat, +lo: U32, +hi: U32, hr: Re.Is(n, Nt.Wd.adr{a}, lo, hi)) -> {lo == Cd.Low8(a) : U32}:
  (_, (elo, _)) = hr
  %Ex.number.k(n, Cd.Low8(a)) : {lo == _ : U32}
  elo

def wd.num.lo(+n: Re.Nums, +k: Nat, +lo: U32, +hi: U32, hr: Re.Is(n, Nt.Wd.num{k}, lo, hi)) -> {lo == U32.from_nat(k) : U32}:
  (_, (elo, _)) = hr
  %Ex.number.k(n, U32.from_nat(k)) : {lo == _ : U32}
  elo

# Common StepTo -> Step5 packer (cells.bend operations)
def step5.of_cells(+b1: Nat, +b2: Nat, +bt: Nat, +n: Re.Nums, +top: Nat,
  +ws: List<&2, Nt.Wd>, +ws2: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +gs_r2: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc2: U32, +kc2: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: L.Le(Nat.add(b1, b2), bt), +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1),
  +eflat: {Nt.Mem.get(ws2, Nt.Flat.at()) == Nt.Mem.get(ws, Nt.Flat.at()) : Nt.Wd},
  +hgs2: Li.Le(List.length(&2, Nt.Wd, gs_r2), 8n),
  +hsi1: StateInv.of2(n, top, ws, gs_r, pg, most, vs, cs, bank, m1),
  hbr1: Bl.Block(Ex.Out.xs(r), n, m1, pc2, kc2),
  st2: Ce.StepTo(b2, n, top, U32.from_nat(Nat.double(top)), Te.of2.of2(ws2, gs_r2, pg, most), vs2, cs, bank, Md.Steps(k1, c, most), m1, pc2, acc, gs, xs, qs, most)) ->
  Step5(bt, n, top, ws2, gs_r2, pg, vs2, cs, bank, r, c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+hk2, (+s3_2, (sm2, (hi5_2, at2)))))) = st2
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  (Nat.add(k1, k2), (m2, (pc2, (kc2,
    (K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bt, Li.le.sum(k1, b1, k2, b2, hk1, hk2), hle),
     (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
      (Bl.block.same3(Ex.Out.xs(r), n, m1, m2, pc2, kc2, s3_2, hbr1),
       (state_inv.of_cells(n, top, two, ws, ws2, gs_r, gs_r2, pg, U32.to_nat(most), vs, vs2, cs, bank, m1, m2, most, eflat, hgs2, sm2, hi5_2, hsi1),
        %Equal.sym(Md.Cfg, Md.Steps.of2(k1, k2, c, most), Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) :
          Aw.At(_, m2, pc2, Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs);
        at2))))))))

# 5b.1 step.set
def step.set.of(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +e: Nt.Exp, +w: Nt.Wd, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hi8: Li.Le(1n+i, 8n), +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs),
  +hsi: StateInv.of2(n, top, ws, gs_r, pg, most, vs, cs, bank, m),
  ne: Ex.NeedRes(e, True{}, List.length(&2, Nt.Wd, vs), Cd.Reg.put(U32.add(8, U32.from_nat(i)), Te.ref.of2(e, vs), r),
    n, top, U32.from_nat(Nat.double(top)), Te.of2.of2(ws, gs_r, pg, most), vs, cs, bank, w, Ex.Exp.budget(e), c, m, pc, acc, gs, xs, qs, most)) ->
  Step5(Nat.add(Ex.Exp.budget(e), 2n), n, top, ws, Nt.Wds.set(gs_r, i, w), pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rw, (+rmx1, (+rbx, (+nax, (_, (_, (+hut, (_, (+hb1, at1)))))))))))))))))))) = ne
  +t1: Cd.Word32 = Cd.Word32.k{U32.add(8, U32.from_nat(i))}
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +re = Cd.Exp.ref(e, True{}, t)
  +r1 = Cd.Reg.put(U32.add(8, U32.from_nat(i)), re, r)
  +pc1 = Ex.JumpTarget.count2(pc, e, t, r1)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.set{}, re, Cd.Ref.any{}, 0, t1}
  +hb1a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m1, pc1, kc1) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +hbr1 = block.tail(Ma.Op.set{}, re, Cd.Ref.any{}, 0, t1, Ex.Out.xs(r), n, m1, pc1, kc1, hb1a)
  +kc2 = add.mode(kc1, re, pc1)
  +hsi1 = state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +hgs8 = gs8.of2(n, top, two, ws, gs_r, pg, most, vs, cs, bank, m1, hsi1)
  +hgs2 = Ce.wds.set.len.le(gs_r, i, w, 8n, hgs8, hi8)
  +hr1 = Ct.inv.room(n, top, two, Te.of2.of2(ws, gs_r, pg, most), vs, cs, bank, m1, hi1)
  +rbx_top = ref_bound.mono(re, Cd.Exp.next(e, True{}, t), top, hut, rbx)
  +hcomp = Ex.compat.any.r(re, n, m1, fp, xl, xh, rmx1)
  step5.of_cells(Ex.Exp.budget(e), 2n, Nat.add(Ex.Exp.budget(e), 2n), n, top, ws, ws, gs_r, Nt.Wds.set(gs_r, i, w), pg, vs, vs, cs, bank, r, c, k1, m, m1, U32.add(pc1, 4), kc2, acc, gs, xs, qs, most,
    K.le.refl(Nat.add(Ex.Exp.budget(e), 2n)), hk1, s3_1, {==}, hgs2, hsi1, hbr1,
    Ce.ins.set(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, i, w, InsE(re, Cd.Ref.any{}, pc1, kc1), xl, xh, InsW0(Ma.Op.set{}, re, pc1, kc1), InsW1(re, pc1, kc1),
      Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most, hi8, hgs8, hvs_top, hsp, htop, rw,
      state_inv.inv5(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), at1,
      +m2 => +ws2 => +lw =>
        (%Ex.number.k(n, U32.add(8, U32.from_nat(i))) : S.Ins(m2, pc1, U32.from_nat(fp), 58, InsE(re, Cd.Ref.any{}, pc1, kc1), _, xl, xh, InsW0(Ma.Op.set{}, re, pc1, kc1), InsW1(re, pc1, kc1));
         decode.ins.one(Ma.Op.set{}, re, t1, Ex.Out.xs(r), n, m2, pc1, kc1, fp, xl, xh, nax, hcomp,
           Ex.ref.match.low(re, n, ws2, m1, m2, sp, top, bank, xl, xh, lw, hr1, hsp, rbx_top, rmx1),
           Bl.block.same3(Con{ins0, Ex.Out.xs(r)}, n, m1, m2, pc1, kc1, Bl.same3.low(ws2, m1, m2, lw), hb1a)))))

# 5b.2 step.store
def step.store.step2(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +aw: Nt.Wd, +b: Nat, +ew: Nt.Wd, +al: U32, +ah: U32,
  +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(a)), +s3_1: Bl.Same3(m, m1),
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs),
  +hplus: {Nt.Wd.plus(Some{aw}, i) == Some{b} : Maybe<&2, Nat>},
  +hhas: K.Yes(Nt.Mem.has(b, pg)), +hne1: K.No(Nat.is_eq(b, 1n)),
  +hut_a: Li.Le(Te.next.of3(a, vs), top),
  raw: Re.Is(n, aw, al, ah),
  +rma1: Ex.RefMatch(Te.ref.of3(a, vs), n, m1, Fr.fp.of2(cs, top, bank), al, ah),
  +rba: Ex.RefBound(Te.ref.of3(a, vs), Te.next.of3(a, vs)),
  +naa: Ex.NotAny(Te.ref.of3(a, vs)),
  +hlva: K.Yes(Cd.Ref.leaves(Te.ref.of3(a, vs))),
  +hsi1: StateInv.of2(n, top, ws, gs_r, pg, most, vs, cs, bank, m1),
  ne: Ex.NeedRes(e, True{}, Te.next.of3(a, vs),
    Cd.Put(Ma.Op.store{}, Te.ref.of3(a, vs), Cd.Exp.ref(e, True{}, Te.next.of3(a, vs)), i, r),
    n, top, U32.from_nat(Nat.double(top)), Te.of2.of2(ws, gs_r, pg, most), vs, cs, bank, ew, Ex.Exp.budget(e), Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most)) ->
  Step5(Ex.add.budget2(a, e), n, top, Nt.Wds.set(ws, b, ew), gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+kc2, (+el, (+eh, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (+hi2, (rew, (+rme2, (+rbe, (+nae, (_, (_, (+hut_e, (_, (+hb2, at2)))))))))))))))))))) = ne
  +t3: Cd.Word32 = Cd.Word32.k{U32.from_nat(i)}
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +u = Cd.Exp.next(a, False{}, t)
  +ra = Cd.Exp.ref(a, False{}, t)
  +re = Cd.Exp.ref(e, True{}, u)
  +r2 = Cd.Put(Ma.Op.store{}, ra, re, i, r)
  +pc2 = Ex.JumpTarget.count2(pc1, e, u, r2)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.store{}, ra, re, 0, t3}
  +hb2a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m2, pc2, kc2) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +hbr2 = block.tail(Ma.Op.store{}, ra, re, 0, t3, Ex.Out.xs(r), n, m2, pc2, kc2, hb2a)
  +kc3 = Bl.add.of2(kc2, ra, pc2, re)
  +hsi2 = state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m1, m2, most, sm2, hi2, hsi1)
  +t1 = gs8.of2(n, top, two, ws, gs_r, pg, most, vs, cs, bank, m2, hsi2)
  +hr2 = Ct.inv.room(n, top, two, Te.of2.of2(ws, gs_r, pg, most), vs, cs, bank, m2, hi2)
  +rma2 = Ex.ref.match.keep_below(ra, n, m1, m2, fp, u, al, ah, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rba, rma1)
  +rba_top = ref_bound.mono(ra, u, top, hut_a, rba)
  +rbe_top = ref_bound.mono(re, Cd.Exp.next(e, True{}, u), top, hut_e, rbe)
  +hcomp = Ex.compat.leaves.l(ra, re, n, m2, fp, el, eh, hlva, rme2)
  +k12 = Nat.add(k1, k2)
  +t2 = Md.Steps(k12, c, most)
  +s3_12 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
  +at2p : Aw.At(t2, m2, pc2, U32.from_nat(fp), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs) =
    (%Equal.sym(Md.Cfg, t2, Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) : Aw.At(_, m2, pc2, U32.from_nat(fp), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs); at2)
  step5.of_cells(Nat.add(Ex.Exp.budget(a), Ex.Exp.budget(e)), 2n, Ex.add.budget2(a, e),
    n, top, ws, Nt.Wds.set(ws, b, ew), gs_r, gs_r, pg, vs, vs, cs, bank, r, c, k12, m, m2, U32.add(pc2, 4), kc3, acc, gs, xs, qs, most,
    Li.le([Ex.Exp.budget(a), Ex.Exp.budget(e)], [], Li.P{Li.P{Li.V{0n}, Li.V{1n}}, Li.C{2n}}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.C{2n}}}, {==}),
    Li.le.sum(k1, Ex.Exp.budget(a), k2, Ex.Exp.budget(e), hk1, hk2), s3_12, Ce.mem.get.set.ne1(ws, b, ew, hne1),
    t1, hsi2, hbr2,
    Ce.ins.store(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, aw, i, b, ew, InsE(ra, re, pc2, kc2), al, ah, el, eh,
      t2, m2, pc2, acc, gs, xs, qs, most,
      t1, hvs_top, hsp, htop,
      hplus, hhas, hne1, state_inv.ws_fits31(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2),
      raw, rew, state_inv.inv5(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), at2p,
      +m3 => +ws3 => +lw =>
        (%Ex.number.k(n, U32.from_nat(i)) : S.Ins(m3, pc2, U32.from_nat(fp), 55, InsE(ra, re, pc2, kc2), _, al, ah, el, eh);
         decode.ins.two(Ma.Op.store{}, ra, re, t3, Ex.Out.xs(r), n, m3, pc2, kc2, fp, al, ah, el, eh, naa, nae, hcomp,
           Ex.ref.match.low(ra, n, ws3, m2, m3, sp, top, bank, al, ah, lw, hr2, hsp, rba_top, rma2),
           Ex.ref.match.low(re, n, ws3, m2, m3, sp, top, bank, el, eh, lw, hr2, hsp, rbe_top, rme2),
           Bl.block.same3(Con{ins0, Ex.Out.xs(r)}, n, m2, m3, pc2, kc2, Bl.same3.low(ws3, m2, m3, lw), hb2a)))))

# 5b.3 step.put (add + need e + put byte)
def step.put.step4(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +a0: Nat, +off: Nat, +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd, +ah: U32,
  +r: Cd.Out, +c: Md.Cfg, +k123: Nat, +m: Mm.Buffers, +m3: Mm.Buffers, +pc3: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk123: L.Le(k123, Ex.add.budget2(a, x)), +s3_123: Bl.Same3(m, m3),
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs),
  +epl: {Nt.Place.of(off, a0) == Nt.Place{b, j} : Nt.Place},
  +hhas: K.Yes(Nt.Mem.has(b, pg)), +hne1: K.No(Nat.is_eq(b, 1n)),
  +hput: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  hhold3: W.Holds(m3, 0, St.At(Fr.add.of2(vs, cs, top, bank)), U32.add(Cd.Low8(a0), U32.from_nat(off)), ah),
  +hsi3: StateInv.of2(n, top, ws, gs_r, pg, most, vs, cs, bank, m3),
  ne: Ex.NeedRes(e, True{}, 1n+List.length(&2, Nt.Wd, vs),
    Cd.Put(Ma.Op.put{}, Te.local.of2(vs), Cd.Exp.ref(e, True{}, 1n+List.length(&2, Nt.Wd, vs)), 0n, r),
    n, top, U32.from_nat(Nat.double(top)), Te.of2.of2(ws, gs_r, pg, most), vs, cs, bank, Nt.Wd.word{8n, byte}, Ex.Exp.budget(e), Md.Steps(k123, c, most), m3, pc3, acc, gs, xs, qs, most)) ->
  Step5(Nat.add(Ex.Exp.budget(a), Ex.add.budget(x, e)), n, top, Nt.Wds.set(ws, b, w_new), gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most):
  (+k4, (+m4, (+kc4, (+el, (+eh, (+hk4, (+s3_4, (+sm4, (_, (+kb4, (+hi4, (rew, (+rme4, (+rbe, (+nae, (_, (_, (+hut_e, (_, (+hb4, at4)))))))))))))))))))) = ne
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  -t4 = U32.from_nat(fp)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +t1: Cd.Ref = Cd.Ref.local{t}
  +re = Cd.Exp.ref(e, True{}, 1n+t)
  +r4 = Cd.Put(Ma.Op.put{}, t1, re, 0n, r)
  +pc4 = Ex.JumpTarget(pc3, Cd.Out.count(Cd.Exp.need(e, True{}, 1n+t, r4)), Cd.Out.count(r4))
  +t5 = InsE(t1, re, pc4, kc4)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.put{}, t1, re, 0, Cd.Word32.k{0}}
  +hb4a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m4, pc4, kc4) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m4, pc4, kc4); hb4)
  +hbr4 = block.tail(Ma.Op.put{}, t1, re, 0, Cd.Word32.k{0}, Ex.Out.xs(r), n, m4, pc4, kc4, hb4a)
  +kc5 = U32.add(kc4, Bl.Mode.consts(Cd.Ref.mode(t1, U32.sub(kc4, pc4)), Cd.Ref.mode(re, U32.add(U32.sub(kc4, pc4), Cd.Mode.size(Cd.Ref.mode(t1, U32.sub(kc4, pc4)))))))
  +hsi4 = state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m3, m4, most, sm4, hi4, hsi3)
  +t2 = gs8.of2(n, top, two, ws, gs_r, pg, most, vs, cs, bank, m4, hsi4)
  +hr4 = Ct.inv.room(n, top, two, Te.of2.of2(ws, gs_r, pg, most), vs, cs, bank, m4, hi4)
  +hhold4 = Ex.holds.same_slot(m3, m4, 0, Nat.add(t, fp), U32.add(Cd.Low8(a0), U32.from_nat(off)), ah, Ex.keep.below.at(1n+t, t, m3, m4, fp, K.le.refl(1n+t), kb4), hhold3)
  +eel = {\{Tuple: _ => \{Tuple: elo => _ => (%Ex.number.k(n, U32{Sd.Word.resize(8n, 32n, byte)}) : {el == _ : U32}; elo); \{}}; \{}} : @hr2: Re.Is(n, Nt.Wd.word{8n, byte}, el, eh) -> {el == U32{Sd.Word.resize(8n, 32n, byte)} : U32}}(rew)
  +rbe_top = ref_bound.mono(re, Cd.Exp.next(e, True{}, 1n+t), top, hut_e, rbe)
  +hcomp = Ex.compat.leaves.l(t1, re, n, m4, fp, el, eh, {==}, rme4)
  +hvs_le = Li.le([t, top], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hvs_top, {==}))
  +k1234 = Nat.add(k123, k4)
  +t3 = Md.Steps(k1234, c, most)
  +s3_1234 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m4, 3), Mm.Buffers.at(m3, 3), Mm.Buffers.at(m, 3), s3_4, s3_123)
  +at4p : Aw.At(t3, m4, pc4, t4, Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs) =
    (%Equal.sym(Md.Cfg, t3, Md.Steps.of3(k4, k123, c, most), Hs.steps.add(k123, k4, c, most)) : Aw.At(_, m4, pc4, t4, Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs); at4)
  step5.of_cells(Nat.add(Ex.add.budget2(a, x), Ex.Exp.budget(e)), 2n,
    Nat.add(Ex.Exp.budget(a), Ex.add.budget(x, e)),
    n, top, ws, Nt.Wds.set(ws, b, w_new), gs_r, gs_r, pg, vs, vs, cs, bank, r, c, k1234, m, m4, U32.add(pc4, 4), kc5, acc, gs, xs, qs, most,
    Li.le([Ex.Exp.budget(a), Ex.Exp.budget(x), Ex.Exp.budget(e)], [], Li.P{Li.P{Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.C{2n}}}, Li.V{2n}}, Li.C{2n}}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.V{2n}, Li.C{4n}}}}, {==}),
    Li.le.sum(k123, Ex.add.budget2(a, x), k4, Ex.Exp.budget(e), hk123, hk4), s3_1234,
    Ce.mem.get.set.ne1(ws, b, w_new, hne1),
    t2, hsi4, hbr4,
    Ce.ins.put.byte.of(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, a0, off, b, j, byte, w_new, t5, ah, eh, t3, m4, pc4, acc, gs, xs, qs, most, t2, hvs_le, hsp, htop, epl, hhas, hne1, state_inv.ws_fits31(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m4, most, hsi4), hput, state_inv.inv5(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m4, most, hsi4), at4p, +m5 => +ws5 => +lw =>
        (%eel : S.Ins(m5, pc4, t4, 56, t5, 0, U32.add(Cd.Low8(a0), U32.from_nat(off)), ah, _, eh);
         %Ex.number.k(n, 0) : S.Ins(m5, pc4, t4, 56, t5, _, U32.add(Cd.Low8(a0), U32.from_nat(off)), ah, el, eh);
         decode.ins.two(Ma.Op.put{}, t1, re, Cd.Word32.k{0}, Ex.Out.xs(r), n, m5, pc4, kc4, fp, U32.add(Cd.Low8(a0), U32.from_nat(off)), ah, el, eh, Unit{}, nae, hcomp,
           Ex.ref.match.low(t1, n, ws5, m4, m5, sp, top, bank, U32.add(Cd.Low8(a0), U32.from_nat(off)), ah, lw, hr4, hsp, hvs_top, hhold4),
           Ex.ref.match.low(re, n, ws5, m4, m5, sp, top, bank, el, eh, lw, hr4, hsp, rbe_top, rme4),
           Bl.block.same3(Con{ins0, Ex.Out.xs(r)}, n, m4, m5, pc4, kc4, Bl.same3.low(ws5, m4, m5, lw), hb4a))), Ce.place.of.arith(off, a0)))

def step.put.step2(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +a0: Nat, +off: Nat, +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd, +al: U32, +ah: U32,
  +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hk1: L.Le(k1, Ex.Exp.budget(a)), +s3_1: Bl.Same3(m, m1),
  +htop: Li.Le(1n, top), +hsp: Fr.le.of2(cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hve: K.Yes(Nt.Exp.is_valid(e, nv)), +hoke: Ex.ExpOk(ScrubExp(e), n),
  +eve: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.word{8n, byte}} : Maybe<&2, Nt.Wd>},
  +epl: {Nt.Place.of(off, a0) == Nt.Place{b, j} : Nt.Place},
  +hhas: K.Yes(Nt.Mem.has(b, pg)), +hne1: K.No(Nat.is_eq(b, 1n)),
  +hput: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  +hut_a: Li.Le(Te.next.of2(a, vs), top),
  +eal: {al == Cd.Low8(a0) : U32},
  +rma1: Ex.RefMatch(Te.ref.of2(a, vs), n, m1, Fr.fp.of2(cs, top, bank), al, ah),
  +rba: Ex.RefBound(Te.ref.of2(a, vs), Te.next.of2(a, vs)),
  +naa: Ex.NotAny(Te.ref.of2(a, vs)),
  +hsi1: StateInv.of2(n, top, ws, gs_r, pg, most, vs, cs, bank, m1),
  nx: Ex.NeedRes(x, Te.ok2.of2(a, vs), Te.next.of2(a, vs),
    Cd.Give(Ma.Op.add{}, Te.ref.of2(a, vs), Te.ref.next(x, a, vs),
      List.length(&2, Nt.Wd, vs), Cd.Exp.need(e, True{}, 1n+List.length(&2, Nt.Wd, vs), Cd.Put(Ma.Op.put{}, Te.local.of2(vs), Cd.Exp.ref(e, True{}, 1n+List.length(&2, Nt.Wd, vs)), 0n, r))),
    n, top, U32.from_nat(Nat.double(top)), Te.of2.of2(ws, gs_r, pg, most), vs, cs, bank, Nt.Wd.num{off}, Ex.Exp.budget(x), Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most)) ->
  Step5(Nat.add(Ex.Exp.budget(a), Ex.add.budget(x, e)), n, top, Nt.Wds.set(ws, b, w_new), gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+kc2, (+xl, (+xh, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (+hi2, (rwx, (+rmx2, (+rbx, (+nax, (+hlvx, (_, (+hut_x, (+htr_g1, (+hb2, at2)))))))))))))))))))) = nx
  +t3 = Te.of2.of2(ws, gs_r, pg, most)
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  -t4 = U32.from_nat(fp)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +t7: Cd.Word32 = Cd.Word32.k{U32.from_nat(t)}
  +u = Cd.Exp.next(a, True{}, t)
  +ok2 = Cd.Exp.ok2(a, True{}, t)
  +ra = Cd.Exp.ref(a, True{}, t)
  +rx = Cd.Exp.ref(x, ok2, u)
  +r4 = Te.Put.put(t, e, r)
  +n2 = Cd.Exp.need(e, True{}, 1n+t, r4)
  +g1 = Cd.Give(Ma.Op.add{}, ra, rx, t, n2)
  +pc2 = Ex.JumpTarget(pc1, Cd.Out.count(Cd.Exp.need(x, ok2, u, g1)), Cd.Out.count(g1))
  +t1 = InsE(ra, rx, pc2, kc2)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.add{}, ra, rx, 0, t7}
  +e_g1 = Equal.trans(List<&2, Cd.Instr>, Ex.Out.xs(g1), Ex.Out.xs(Cd.Put(Ma.Op.add{}, ra, rx, t, n2)), Con{ins0, Ex.Out.xs(n2)},
    Ex.out.xs.uses(Cd.Put(Ma.Op.add{}, ra, rx, t, n2), t), Ex.out.xs.ins(n2, ins0))
  +hb2a : Bl.Block(Con{ins0, Ex.Out.xs(n2)}, n, m2, pc2, kc2) = (%e_g1 : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +hb_n2 = block.tail(Ma.Op.add{}, ra, rx, 0, t7, Ex.Out.xs(n2), n, m2, pc2, kc2, hb2a)
  +kc3 = Bl.add.of2(kc2, ra, pc2, rx)
  +gg1 = out.top.give.ge(Ma.Op.add{}, ra, rx, t, n2)
  +hvs_top = K.le.trans(1n+t, Ex.Out.top(g1), top, Ex.fst.top(t, g1, n2, gg1), htr_g1)
  +htop_n2 = K.le.trans(Ex.Out.top(n2), Ex.Out.top(g1), top, Ex.snd.Le(t, g1, n2, gg1), htr_g1)
  +hsi2 = state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m1, m2, most, sm2, hi2, hsi1)
  +hr2 = Ct.inv.room(n, top, two, t3, vs, cs, bank, m2, hi2)
  +rma2 = Ex.ref.match.keep_below(ra, n, m1, m2, fp, u, al, ah, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rba, rma1)
  +rba_top = ref_bound.mono(ra, u, top, hut_a, rba)
  +rbx_top = ref_bound.mono(rx, Cd.Exp.next(x, ok2, u), top, hut_x, rbx)
  +hcomp = Ex.compat.ok2(ok2, ra, rx, n, m2, fp, al, ah, xl, xh, {==}, hlvx, rma2, rmx2)
  +exl = wd.num.lo(n, off, xl, xh, rwx)
  +k12 = Nat.add(k1, k2)
  +t6 = Md.Steps(k12, c, most)
  +s3_12 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
  +at2p : Aw.At(t6, m2, pc2, t4, Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs) =
    (%Equal.sym(Md.Cfg, t6, Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) : Aw.At(_, m2, pc2, t4, Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs); at2)
  {\{Tuple: +k3 => \{Tuple: +m32 => \{Tuple: hk3 => \{Tuple: +s3_3 => \{Tuple: sm3 => \{Tuple: _ => \{Tuple: hi5_3 => \{Tuple: hhold3 => at3 => (+sp2 = List.length(&2, Fr.Saved, cs); +two2 = U32.from_nat(Nat.double(top)); +t2 = List.length(&2, Nt.Wd, vs); +r42 = Te.Put.put(t2, e, r); +n22 = Cd.Exp.need(e, True{}, 1n+t2, r42); +hsi3 = state_inv.of_cells(n, top, two2, ws, ws, gs_r, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m2, m32, most, {==}, gs8.of2(n, top, two2, ws, gs_r, pg, most, vs, cs, bank, m2, hsi2), sm3, hi5_3, hsi2); +k123 = Nat.add(k12, k3); +t5 = Md.Steps(k123, c, most); +s3_123 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m32, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_3, s3_12); +hk123 = K.le.trans(k123, Nat.add(Nat.add(Ex.Exp.budget(a), Ex.Exp.budget(x)), 2n), Ex.add.budget2(a, x), Li.le.sum(k12, Nat.add(Ex.Exp.budget(a), Ex.Exp.budget(x)), k3, 2n, Li.le.sum(k1, Ex.Exp.budget(a), k2, Ex.Exp.budget(x), hk1, hk2), hk3), Li.le([Ex.Exp.budget(a), Ex.Exp.budget(x)], [], Li.P{Li.P{Li.V{0n}, Li.V{1n}}, Li.C{2n}}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.C{2n}}}, {==})); +at3p : Aw.At(t5, m32, U32.add(pc2, 4), Fr.of6.of2(sp2, top, bank), Fr.of4.of2(sp2, top, bank), U32.from_nat(sp2), two2, acc, gs, xs, qs) = (%Equal.sym(Md.Cfg, t5, Md.Steps.of3(k3, k12, c, most), Hs.steps.add(k12, k3, c, most)) : Aw.At(_, m32, U32.add(pc2, 4), Fr.of6.of2(sp2, top, bank), Fr.of4.of2(sp2, top, bank), U32.from_nat(sp2), two2, acc, gs, xs, qs); at3); step.put.step4(n, top, ws, gs_r, pg, vs, cs, bank, a, x, e, a0, off, b, j, byte, w_new, ah, r, c, k123, m, m32, U32.add(pc2, 4), acc, gs, xs, qs, most, hk123, s3_123, htop, hvs_top, hsp, epl, hhas, hne1, hput, hhold3, hsi3, exp.need.of_code(e, True{}, 1n+t2, r42, n, top, two2, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, Nt.Wd.word{8n, byte}, t5, m32, U32.add(pc2, 4), kc3, acc, gs, xs, qs, most, nv, gs8.of2(n, top, two2, ws, gs_r, pg, most, vs, cs, bank, m32, hsi3), Li.le([t2], [], Li.V{0n}, Li.P{Li.C{1n}, Li.V{0n}}, {==}), hvs_top, htop_n2, hsp, hbool, hu, hve, hoke, eve, state_inv.inv(n, top, two2, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m32, most, hsi3), Bl.block.same3(Ex.Out.xs(n22), n, m2, m32, U32.add(pc2, 4), kc3, s3_3, hb_n2), at3p))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @padd2: Sigma<&2, &2, Nat, k32 => Sigma<&2, &2, Mm.Buffers, m33 => K.P2(L.Le(k32, 2n), K.P2(Bl.Same3(m2, m33), K.P2(Ce.SameMem(m2, m33), K.P2({Mm.Buffers.at(m33, 1) == Mm.Buffers.at(m2, 1) : Maybe<&2, Mm.Buffer>}, K.P2(Ce.Inv5(n, top, U32.from_nat(Nat.double(top)), t3, vs, cs, bank, m33), K.P2(W.Holds(m33, 0, St.At(Fr.add.of2(vs, cs, top, bank)), U32.add(Cd.Low8(a0), U32.from_nat(off)), ah), Aw.At(Md.Steps.of3(k32, k12, c, most), m33, U32.add(pc2, 4), Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)))))))>> -> Step5(Nat.add(Ex.Exp.budget(a), Ex.add.budget(x, e)), n, top, Nt.Wds.set(ws, b, w_new), gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most)}(Ce.put.add(n, top, two, t3, vs, cs, bank, t, t1, Cd.Low8(a0), ah, U32.from_nat(off), xh, t6, m2, pc2, acc, gs, xs, qs, most, gs8.of2(n, top, two, ws, gs_r, pg, most, vs, cs, bank, m2, hsi2), K.le.refl(t), hvs_top, hsp, state_inv.inv5(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), at2p, +m3 => +ws3 => +lw => (%eal : S.Ins(m3, pc2, t4, 7, t1, U32.from_nat(t), _, ah, U32.from_nat(off), xh); %exl : S.Ins(m3, pc2, t4, 7, t1, U32.from_nat(t), al, ah, _, xh); %Ex.number.k(n, U32.from_nat(t)) : S.Ins(m3, pc2, t4, 7, t1, _, al, ah, xl, xh); decode.ins.two(Ma.Op.add{}, ra, rx, t7, Ex.Out.xs(n2), n, m3, pc2, kc2, fp, al, ah, xl, xh, naa, nax, hcomp, Ex.ref.match.low(ra, n, ws3, m2, m3, sp, top, bank, al, ah, lw, hr2, hsp, rba_top, rma2), Ex.ref.match.low(rx, n, ws3, m2, m3, sp, top, bank, xl, xh, lw, hr2, hsp, rbx_top, rmx2), Bl.block.same3(Con{ins0, Ex.Out.xs(n2)}, n, m2, m3, pc2, kc2, Bl.same3.low(ws3, m2, m3, lw), hb2a)))))

def step.flat_get.of(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +e: Nt.Exp, +a: Nat, +w: Nt.Wd, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hsp: Fr.le.of2(cs),
  +hhas: K.Yes(Nt.Mem.has(a, Te.pages.get(ws))),
  +ew: {Maybe.default(&2, Nt.Wd, Nt.Wds.get(Te.ws.get(ws), a), Nt.Flat.word()) == w : Nt.Wd},
  +hsi: StateInv.of2(n, top, ws, gs_r, pg, most, vs, cs, bank, m),
  ne: Ex.NeedRes(e, True{}, List.length(&2, Nt.Wd, vs), Cd.Give(Ma.Op.flat_get{}, Te.ref.of2(e, vs), Cd.Ref.any{}, List.length(&2, Nt.Wd, vs), r),
    n, top, U32.from_nat(Nat.double(top)), Te.of2.of2(ws, gs_r, pg, most), vs, cs, bank, Nt.Wd.adr{a}, Ex.Exp.budget(e), c, m, pc, acc, gs, xs, qs, most)) ->
  Step5(Nat.add(Ex.Exp.budget(e), 2n), n, top, ws, gs_r, pg, Nt.Wds.snoc(vs, w), cs, bank, r, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+al, (+ah, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (raw, (+rma1, (+rba, (+naa, (_, (_, (+hut, (+htr1, (+hb1, at1)))))))))))))))))))) = ne
  +t1: Ma.Op = Ma.Op.flat_get{}
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +t4: Cd.Word32 = Cd.Word32.k{U32.from_nat(t)}
  +re = Cd.Exp.ref(e, True{}, t)
  +g0 = Cd.Give(t1, re, Cd.Ref.any{}, t, r)
  +pc1 = Ex.JumpTarget.count2(pc, e, t, g0)
  +t3 = InsW0(t1, re, pc1, kc1)
  +t2 = InsE(re, Cd.Ref.any{}, pc1, kc1)
  +ins0 : Cd.Instr = Cd.Instr{t1, re, Cd.Ref.any{}, 0, t4}
  +e_g0 = Equal.trans(List<&2, Cd.Instr>, Ex.Out.xs(g0), Ex.Out.xs(Cd.Put(t1, re, Cd.Ref.any{}, t, r)), Con{ins0, Ex.Out.xs(r)},
    Ex.out.xs.uses(Cd.Put(t1, re, Cd.Ref.any{}, t, r), t), Ex.out.xs.ins(r, ins0))
  +hb1a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m1, pc1, kc1) = (%e_g0 : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +hbr1 = block.tail(t1, re, Cd.Ref.any{}, 0, t4, Ex.Out.xs(r), n, m1, pc1, kc1, hb1a)
  +kc2 = add.mode(kc1, re, pc1)
  +hvs_top = K.le.trans(1n+t, Ex.Out.top(g0), top, K.p2.fst(Li.Le(1n+t, Ex.Out.top(g0)), Ex.le.top(r, g0), out.top.give.ge(t1, re, Cd.Ref.any{}, t, r)), htr1)
  +hsi1 = state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +hr1 = Ct.inv.room(n, top, two, Te.of2.of2(ws, gs_r, pg, most), vs, cs, bank, m1, hi1)
  +rba_top = ref_bound.mono(re, Cd.Exp.next(e, True{}, t), top, hut, rba)
  +hcomp = Ex.compat.any.r(re, n, m1, fp, al, ah, rma1)
  +eal = wd.adr.lo(n, a, al, ah, raw)
  {\{Tuple: +k2 => \{Tuple: +m22 => \{Tuple: hk2 => \{Tuple: +s3_2 => \{Tuple: sf2 => \{Tuple: hi5_2 => \{Tuple: fz2 => at2 => (+sp2 = List.length(&2, Fr.Saved, cs); +two2 = U32.from_nat(Nat.double(top)); (Nat.add(k1, k2), (m22, (U32.add(pc1, 4), (kc2, (Li.le.sum(k1, Ex.Exp.budget(e), k2, 2n, hk1, hk2), (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m22, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1), (Bl.block.same3(Ex.Out.xs(r), n, m1, m22, U32.add(pc1, 4), kc2, s3_2, hbr1), (state_inv.of_flat(n, top, two2, ws, ws, gs_r, pg, U32.to_nat(most), vs, Nt.Wds.snoc(vs, w), cs, bank, m1, m22, most, sf2, hi5_2, fz2, hsi1), %Equal.sym(Md.Cfg, Md.Steps.of2(k1, k2, c, most), Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) : Aw.At(_, m22, U32.add(pc1, 4), Fr.of6.of2(sp2, top, bank), Fr.of4.of2(sp2, top, bank), U32.from_nat(sp2), two2, acc, gs, xs, qs); at2))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @fg2: Sigma<&2, &2, Nat, k22 => Sigma<&2, &2, Mm.Buffers, m23 => K.P2(L.Le(k22, 2n), K.P2(Bl.Same3(m1, m23), K.P2(Ce.SameFlat(m1, m23), K.P2(Ce.Inv5(n, top, U32.from_nat(Nat.double(top)), Te.of2.of2(ws, gs_r, pg, most), Nt.Wds.snoc(vs, w), cs, bank, m23), K.P2(Ce.FlatZero(m23, Te.length.of6(ws)), Aw.At(Md.Steps.of3(k22, k1, c, most), m23, U32.add(pc1, 4), Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), U32.from_nat(Nat.double(top)), acc, gs, xs, qs))))))>> -> Step5(Nat.add(Ex.Exp.budget(e), 2n), n, top, ws, gs_r, pg, Nt.Wds.snoc(vs, w), cs, bank, r, c, m, acc, gs, xs, qs, most)}(Ce.ins.flat_get(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, a, w, t2, ah, t3, InsW1(re, pc1, kc1), Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most, gs8.of2(n, top, two, ws, gs_r, pg, most, vs, cs, bank, m1, hsi1), hvs_top, hsp, hhas, ew, state_inv.fz(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), state_inv.inv5(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), at1, +m2 => +ws2 => +lw => (%eal : S.Ins(m2, pc1, U32.from_nat(fp), 43, t2, U32.from_nat(t), _, ah, t3, InsW1(re, pc1, kc1)); %Ex.number.k(n, U32.from_nat(t)) : S.Ins(m2, pc1, U32.from_nat(fp), 43, t2, _, al, ah, t3, InsW1(re, pc1, kc1)); decode.ins.one(t1, re, t4, Ex.Out.xs(r), n, m2, pc1, kc1, fp, al, ah, naa, hcomp, Ex.ref.match.low(re, n, ws2, m1, m2, sp, top, bank, al, ah, lw, hr1, hsp, rba_top, rma1), Bl.block.same3(Con{ins0, Ex.Out.xs(r)}, n, m1, m2, pc1, kc1, Bl.same3.low(ws2, m1, m2, lw), hb1a)))))

def step.flat_set.step2(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nt.Exp, +e: Nt.Exp, +a0: Nat, +ew: Nt.Wd, +al: U32, +ah: U32,
  +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(a)), +s3_1: Bl.Same3(m, m1),
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs),
  +hhas: K.Yes(Nt.Mem.has(a0, Te.pages.get(ws))),
  +hut_a: Li.Le(Te.next.of2(a, vs), top),
  +eal: {al == Cd.Low8(a0) : U32},
  +rma1: Ex.RefMatch(Te.ref.of2(a, vs), n, m1, Fr.fp.of2(cs, top, bank), al, ah),
  +rba: Ex.RefBound(Te.ref.of2(a, vs), Te.next.of2(a, vs)),
  +naa: Ex.NotAny(Te.ref.of2(a, vs)),
  +hsi1: StateInv.of2(n, top, ws, gs_r, pg, most, vs, cs, bank, m1),
  ne: Ex.NeedRes(e, Te.ok2.of2(a, vs), Te.next.of2(a, vs),
    Cd.Put(Ma.Op.flat_set{}, Te.ref.of2(a, vs), Te.ref.next(e, a, vs), 0n, r),
    n, top, U32.from_nat(Nat.double(top)), Te.of2.of2(ws, gs_r, pg, most), vs, cs, bank, ew, Ex.Exp.budget(e), Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most)) ->
  Step5(Ex.add.budget2(a, e), n, top,
    Te.set.flat(ws, a0, ew),
    gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+kc2, (+el, (+eh, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (+hi2, (rew, (+rme2, (+rbe, (+nae, (+hlve, (_, (+hut_e, (_, (+hb2, at2)))))))))))))))))))) = ne
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  -t2 = U32.from_nat(fp)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +u = Cd.Exp.next(a, True{}, t)
  +ok2 = Cd.Exp.ok2(a, True{}, t)
  +ra = Cd.Exp.ref(a, True{}, t)
  +re = Cd.Exp.ref(e, ok2, u)
  +r2 = Cd.Put(Ma.Op.flat_set{}, ra, re, 0n, r)
  +pc2 = Ex.JumpTarget(pc1, Cd.Out.count(Cd.Exp.need(e, ok2, u, r2)), Cd.Out.count(r2))
  +t4 = InsE(ra, re, pc2, kc2)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.flat_set{}, ra, re, 0, Cd.Word32.k{0}}
  +hb2a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m2, pc2, kc2) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +hbr2 = block.tail(Ma.Op.flat_set{}, ra, re, 0, Cd.Word32.k{0}, Ex.Out.xs(r), n, m2, pc2, kc2, hb2a)
  +kc3 = Bl.add.of2(kc2, ra, pc2, re)
  +hsi2 = state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m1, m2, most, sm2, hi2, hsi1)
  +hr2 = Ct.inv.room(n, top, two, Te.of2.of2(ws, gs_r, pg, most), vs, cs, bank, m2, hi2)
  +rma2 = Ex.ref.match.keep_below(ra, n, m1, m2, fp, u, al, ah, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rba, rma1)
  +rba_top = ref_bound.mono(ra, u, top, hut_a, rba)
  +rbe_top = ref_bound.mono(re, Cd.Exp.next(e, ok2, u), top, hut_e, rbe)
  +hcomp = Ex.compat.ok2(ok2, ra, re, n, m2, fp, al, ah, el, eh, {==}, hlve, rma2, rme2)
  +k12 = Nat.add(k1, k2)
  +t3 = Md.Steps(k12, c, most)
  +s3_12 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
  +at2p : Aw.At(t3, m2, pc2, t2, Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs) =
    (%Equal.sym(Md.Cfg, t3, Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) : Aw.At(_, m2, pc2, t2, Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs); at2)
  {\{Tuple: +k3 => \{Tuple: +m32 => \{Tuple: hk3 => \{Tuple: +s3_3 => \{Tuple: sf3 => \{Tuple: hi5_3 => \{Tuple: fz3 => at3 => (+sp2 = List.length(&2, Fr.Saved, cs); +two2 = U32.from_nat(Nat.double(top)); +fws2 = Nt.Flat.sets(Te.ws.get(ws), a0, ew); +t1: Nt.Wd = Nt.Wd.flat{fws2, Te.pages.get(ws)}; +ws2 = Nt.Wds.set(ws, Nt.Flat.at(), t1); +fz3p : Ce.FlatZero(m32, Te.length.of6(ws2)) = (%Equal.sym(Nt.Wd, Nt.Mem.get(ws2, Nt.Flat.at()), t1, Wr.mem.get.set.at1(ws, t1)) : Ce.FlatZero(m32, List.length(&2, Nt.Wd, Nt.Flat.ws(_))); fz3); (Nat.add(k12, k3), (m32, (U32.add(pc2, 4), (kc3, (K.le.trans(Nat.add(k12, k3), Nat.add(Nat.add(Ex.Exp.budget(a), Ex.Exp.budget(e)), 2n), Ex.add.budget2(a, e), Li.le.sum(k12, Nat.add(Ex.Exp.budget(a), Ex.Exp.budget(e)), k3, 2n, Li.le.sum(k1, Ex.Exp.budget(a), k2, Ex.Exp.budget(e), hk1, hk2), hk3), Li.le([Ex.Exp.budget(a), Ex.Exp.budget(e)], [], Li.P{Li.P{Li.V{0n}, Li.V{1n}}, Li.C{2n}}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.C{2n}}}, {==})), (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m32, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_3, s3_12), (Bl.block.same3(Ex.Out.xs(r), n, m2, m32, U32.add(pc2, 4), kc3, s3_3, hbr2), (state_inv.of_flat(n, top, two2, ws, ws2, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m2, m32, most, sf3, hi5_3, fz3p, hsi2), %Equal.sym(Md.Cfg, Md.Steps.of2(k12, k3, c, most), Md.Steps.of3(k3, k12, c, most), Hs.steps.add(k12, k3, c, most)) : Aw.At(_, m32, U32.add(pc2, 4), Fr.of6.of2(sp2, top, bank), Fr.of4.of2(sp2, top, bank), U32.from_nat(sp2), two2, acc, gs, xs, qs); at3))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @fs2: Sigma<&2, &2, Nat, k32 => Sigma<&2, &2, Mm.Buffers, m33 => K.P2(L.Le(k32, 2n), K.P2(Bl.Same3(m2, m33), K.P2(Ce.SameFlat(m2, m33), K.P2(Ce.Inv5(n, top, U32.from_nat(Nat.double(top)), Nt.State{Te.set.flat(ws, a0, ew), gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m33), K.P2(Ce.FlatZero(m33, List.length(&2, Nt.Wd, Nt.Flat.sets(Te.ws.get(ws), a0, ew))), Aw.At(Md.Steps.of3(k32, k12, c, most), m33, U32.add(pc2, 4), Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), U32.from_nat(Nat.double(top)), acc, gs, xs, qs))))))>> -> Step5(Ex.add.budget2(a, e), n, top, Te.set.flat(ws, a0, ew), gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most)}(Ce.ins.flat_set(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, a0, ew, t4, ah, el, eh, t3, m2, pc2, acc, gs, xs, qs, most, gs8.of2(n, top, two, ws, gs_r, pg, most, vs, cs, bank, m2, hsi2), hvs_top, hsp, htop, state_inv.pg1(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), hhas, {\{Tuple: \{Tuple: _ => \{Tuple: _ => \{Tuple: \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: hfws => \{Tuple: +q => \{Tuple: _ => \{Tuple: hlt_q => \{Tuple: hsz => _ => _ => _ => Tu.words.len.fits31(Te.ws.get(ws), n, m2, 2, q, Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q)), hsz, hfws); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h2: StateInv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most) -> K.Yes(N.fits(31n, Te.length.of6(ws)))}(hsi2), rew, state_inv.fz(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), state_inv.inv5(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), at2p, +m3 => +ws3 => +lw => (%eal : S.Ins(m3, pc2, t2, 57, t4, 0, _, ah, el, eh); %Ex.number.k(n, 0) : S.Ins(m3, pc2, t2, 57, t4, _, al, ah, el, eh); decode.ins.two(Ma.Op.flat_set{}, ra, re, Cd.Word32.k{0}, Ex.Out.xs(r), n, m3, pc2, kc2, fp, al, ah, el, eh, naa, nae, hcomp, Ex.ref.match.low(ra, n, ws3, m2, m3, sp, top, bank, al, ah, lw, hr2, hsp, rba_top, rma2), Ex.ref.match.low(re, n, ws3, m2, m3, sp, top, bank, el, eh, lw, hr2, hsp, rbe_top, rme2), Bl.block.same3(Con{ins0, Ex.Out.xs(r)}, n, m2, m3, pc2, kc2, Bl.same3.low(ws3, m2, m3, lw), hb2a)))))

# 5c. `step.grow` and `step.flat_grow`
# ------------------------------------

def wd.num.hi(+n: Re.Nums, +k: Nat, +lo: U32, +hi: U32, hr: Re.Is(n, Nt.Wd.num{k}, lo, hi)) -> {hi == 0 : U32}:
  (_, (_, ehi)) = hr
  %Ex.number.k(n, 0) : {hi == _ : U32}
  ehi

def wd.num.fits32(+n: Re.Nums, +k: Nat, +lo: U32, +hi: U32, hr: Re.Is(n, Nt.Wd.num{k}, lo, hi)) ->
  K.Yes(N.fits(32n, k)):
  ((hfit, _), _) = hr
  %Zlimits.fits.eq(k) : {_ == True{} : Bool}
  Rf.op.fit.true(Nt.Nat.fits(k), Nt.Wd.num{k}, Nt.Wd.num{k}, hfit)

def flat_zero.of_same_buf2(+m1: Mm.Buffers, +m2: Mm.Buffers, +k: Nat,
  sb2: Gw.SameBuf2(m1, m2), fz1: Ce.FlatZero(m1, k)) -> Ce.FlatZero(m2, k):
  {\{None: \{None: _ => _ => Unit{}; \{Some: \{Mm.Buffer: _ => +ws2 => _ => e => _ => K.none.some(Tr.Tree<Word(32n)>, Ce.TreeZero(ws2, 32n, 0n, 1n, Nat.double(k)), ws2, Equal.sym(Maybe<&2, Tr.Tree<Word(32n)>>, Some{ws2}, None{}, e)); \{}}; \{}}}; \{Some: \{Mm.Buffer: _ => +ws1 => _ => \{None: e => _ => K.none.some(Tr.Tree<Word(32n)>, Unit, ws1, e); \{Some: \{Mm.Buffer: _ => +ws2 => _ => e => h1 => (%Equal.sym(Tr.Tree<Word(32n)>, ws2, ws1, K.some.inj(Tr.Tree<Word(32n)>, ws2, ws1, e)) : Ce.TreeZero(_, 32n, 0n, 1n, Nat.double(k)); h1); \{}}; \{}}}; \{}}; \{}}} : @mb12: Maybe<&2, Mm.Buffer> -> @mb22: Maybe<&2, Mm.Buffer> -> @eq2: {Maybe.map(&2, Mm.Buffer, Tr.Tree<Word(32n)>, buf => Gw.Buf.words(buf), mb22) == Maybe.map(&2, Mm.Buffer, Tr.Tree<Word(32n)>, buf => Gw.Buf.words(buf), mb12) : Maybe<&2, Tr.Tree<Word(32n)>>} -> @fz12: Ce.BufTreeZero(mb12, Nat.double(k)) -> Ce.BufTreeZero(mb22, Nat.double(k))}(Mm.Buffers.at(m1, 2), Mm.Buffers.at(m2, 2), sb2, fz1)

def u32.lt.max_pages(+most: U32, h: K.Yes(U32.is_lt(most, 65536))) ->
  K.Yes.of3(most):
  %Na.lt.to(most, 65536) : {_ == True{} : Bool}
  h

def jump_target.grow.out(+pc: U32, +b: U32, +x: Cd.Ref, +d: Nat, +t: Nat, r: Cd.Out) ->
  {Ex.JumpTarget(pc, Cd.Out.count(Cd.Grow.put(b, x, d, t, r)), Cd.Out.count(r)) == U32.add(pc, 48) : U32}:
  match r:
    case Cd.Out{+rc, +rtop, +rxs}:
      Equal.cong(U32, U32, u => U32.add(pc, U32.shln(u, 2n)), U32.sub(Gw.inc.n(12n, rc), rc), 12, Gw.far.diff(12n, 0n, rc))

def block.cast.out(+o1: Cd.Out, +o2: Cd.Out, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  eo: {o1 == o2 : Cd.Out}, hb: Bl.Block(Ex.Out.xs(o1), n, m, pc, kc)) -> Bl.Block(Ex.Out.xs(o2), n, m, pc, kc):
  %eo : Bl.Block(Ex.Out.xs(_), n, m, pc, kc)
  hb

def block.cast.out.gw(+o1: Cd.Out, +o2: Cd.Out, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  eo: {o1 == o2 : Cd.Out}, hb: Bl.Block(Ex.Out.xs(o1), n, m, pc, kc)) -> Bl.Block(Gw.Out.xs(o2), n, m, pc, kc):
  %{\{Cd.Out: _ => _ => _ => {==}; \{}} : @o3: Cd.Out -> {Ex.Out.xs(o3) == Gw.Out.xs(o3) : List<&2, Cd.Instr>}}(o2) : Bl.Block(_, n, m, pc, kc)
  %eo : Bl.Block(Ex.Out.xs(_), n, m, pc, kc)
  hb

def out.top.le.cast(+o1: Cd.Out, +o2: Cd.Out, +top: Nat,
  eo: {o1 == o2 : Cd.Out}, h: Li.Le(Ex.Out.top(o1), top)) -> Li.Le(Ex.Out.top(o2), top):
  %eo : Li.Le(Ex.Out.top(_), top)
  h

def open_grew.get(+gs_h: List<&2, Maybe<&2, Nat>>, +pg: Nat, +xv: Nat, +most: U32, +grew: Bool,
  og: Gw.OpenGrew(gs_h, pg, xv, most, grew),
  +hgr: K.Yes(Sv.Spirv.grants(gs_h)),
  +hin: K.Yes(Te.is_le.of2(xv, pg, most))) -> K.Yes(grew):
  %hin : Bool.pick(Data, _, K.Yes(grew), Unit)
  %hgr : Bool.pick(Data, _, Bool.pick(Data, Te.is_le.of2(xv, pg, most), K.Yes(grew), Unit), Unit)
  og

def refval.same_at(+t: Nat, +xv: Nat, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc_i: U32, +at_i: U32, +m: Mm.Buffers, +m1: Mm.Buffers,
  h0: W.Holds(m, 0, St.At(Nat.add(t, Fr.fp.of2(cs, top, bank))), U32.from_nat(xv), 0),
  hsa: Gw.SameAt(m, m1, Nat.add(t, Fr.fp.of2(cs, top, bank)))) ->
  Gw.RefVal(Cd.Ref.local{t}, xv, top, cs, bank, pc_i, at_i, m1):
  (hlo0, hhi0) = h0
  (eq_lo, eq_hi) = hsa
  +fp = Fr.fp.of2(cs, top, bank)
  -t1 = St.At(Nat.add(t, fp))
  +h1 : St.Holds.At(m1, t, fp, xv) =
    (Equal.trans(Maybe<&2, U32>, Me.Read(m1, 0, t1), Me.Read(m, 0, t1), Some{U32.from_nat(xv)}, eq_lo, hlo0),
     (%hhi0 : {Me.Read(m1, 0, U32.add(t1, 1)) == _ : Maybe<&2, U32>}; eq_hi))
  (O.Mode.local{}, ({==}, ({==},
    (%St.at.place(t, fp) : O.Two(m1, 0, _, U32.from_nat(xv), 0); h1))))

def refval.of_exp(e: Nt.Exp, +xv: Nat, +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +m1: Mm.Buffers, +pc_i: U32, +kc_i: U32, +at_i: U32, +extra: List<&2, Cd.Word32>,
  +eat: {U32.add(pc_i, at_i) == kc_i : U32},
  +ev: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>},
  rmx: Ex.RefMatch(Te.ref.of3(e, vs), n, m, Fr.fp.of2(cs, top, bank), U32.from_nat(xv), 0),
  hk: De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(Te.ref.of3(e, vs), at_i), extra), n, Nil{}), m1, kc_i),
  hi1: Gw.Inv5(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m1),
  hsa: Gw.SameAt(m, m1, Fr.add.of2(vs, cs, top, bank))) ->
  Gw.RefVal(Te.ref.of3(e, vs), xv, top, cs, bank, pc_i, at_i, m1):
  match e ev rmx hk:
    case Nt.Exp.loc{+j} ev0 _ _:
      ((_, (_, (_, (hloc1, _)))), _) = hi1
      +eget = Equal.trans(Maybe<&2, Nt.Wd>, List.get(&2, Nt.Wd, vs, j), Nt.Wds.get(vs, j), Some{Nt.Wd.num{xv}},
        Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(vs, j), List.get(&2, Nt.Wd, vs, j), Rf.wds.get.eq(vs, j)), ev0)
      {\{Tuple: +lo => \{Tuple: +hi => \{Tuple: +hr => h0 => (+elo = wd.num.lo(n, xv, lo, hi, hr); +ehi = wd.num.hi(n, xv, lo, hi, hr); +fp = Fr.fp.of2(cs, top, bank); +h1 : St.Holds.At(m1, j, fp, xv) = (%elo : W.Holds(m1, 0, St.At(Nat.add(j, fp)), _, 0); %ehi : W.Holds(m1, 0, St.At(Nat.add(j, fp)), lo, _); h0); (O.Mode.local{}, ({==}, ({==}, (%St.at.place(j, fp) : O.Two(m1, 0, _, U32.from_nat(xv), 0); h1))))); \{}}; \{}}; \{}} : @hh2: St.Has(n, Nt.Wd.num{xv}, m1, 0, Nat.add(j, Fr.fp.of2(cs, top, bank))) -> Gw.RefVal(Cd.Ref.local{j}, xv, top, cs, bank, pc_i, at_i, m1)}(St.word.get(vs, j, n, m1, 0, Fr.fp.of2(cs, top, bank), Nt.Wd.num{xv}, hloc1, eget))
    case Nt.Exp.reg{+i} ev0 _ _:
      ((_, (_, ((hregs1, _), _))), _) = hi1
      -t1 = U32.from_nat(xv)
      +eget = Equal.trans(Maybe<&2, Nt.Wd>, List.get(&2, Nt.Wd, gs_r, i), Nt.Wds.get(gs_r, i), Some{Nt.Wd.num{xv}},
        Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(gs_r, i), List.get(&2, Nt.Wd, gs_r, i), Rf.wds.get.eq(gs_r, i)), ev0)
      {\{Tuple: +lo2 => \{Tuple: +hi2 => \{Tuple: +hr2 => h02 => (+elo2 = wd.num.lo(n, xv, lo2, hi2, hr2); +ehi2 = wd.num.hi(n, xv, lo2, hi2, hr2); +h12 : W.Holds(m1, 0, St.At(Nat.add(i, 8n)), t1, 0) = (%elo2 : W.Holds(m1, 0, St.At(Nat.add(i, 8n)), _, 0); %ehi2 : W.Holds(m1, 0, St.At(Nat.add(i, 8n)), lo2, _); h02); (O.Mode.reg{}, ({==}, ({==}, (%Equal.sym(U32, U32.add(U32.add(8, U32.from_nat(i)), 0), U32.add(8, U32.from_nat(i)), Zhalf.u32.add.zero(U32.add(8, U32.from_nat(i)))) : O.Two(m1, 0, O.Left(_, 1n), t1, 0); %St.at.place(8n, i) : O.Two(m1, 0, _, t1, 0); %K.add.comm(i, 8n) : O.Two(m1, 0, St.At(_), t1, 0); h12))))); \{}}; \{}}; \{}} : @hh3: St.Has(n, Nt.Wd.num{xv}, m1, 0, Nat.add(i, 8n)) -> Gw.RefVal(Te.reg.of2(i), xv, top, cs, bank, pc_i, at_i, m1)}(St.word.get(gs_r, i, n, m1, 0, 8n, Nt.Wd.num{xv}, hregs1, eget))
    case Nt.Exp.imm{+w} ev0 _ hk0:
      +ew : {w == Nt.Wd.num{xv} : Nt.Wd} = K.some.inj(Nt.Wd, w, Nt.Wd.num{xv}, ev0)
      %Equal.sym(Nt.Wd, w, Nt.Wd.num{xv}, ew) : Gw.RefVal(Cd.Wd.ref(_), xv, top, cs, bank, pc_i, at_i, m1)
      {\{Re.Nums: _ => _ => \{Tuple: hlo => \{Tuple: hhi => _ => (O.Mode.const{}, ({==}, ({==}, (%Equal.sym(U32, U32.add(pc_i, at_i), kc_i, eat) : O.Two(m1, 3, _, U32.from_nat(xv), 0); (hlo, hhi))))); \{}}; \{}}; \{}} : @n2: Re.Nums -> @hk2: De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(Cd.Const(U32.from_nat(xv), 0), at_i), extra), n2, Nil{}), m1, kc_i) -> Gw.RefVal(Cd.Const(U32.from_nat(xv), 0), xv, top, cs, bank, pc_i, at_i, m1)}(n, (%ew : De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(Cd.Wd.ref(_), at_i), extra), n, Nil{}), m1, kc_i); hk0))
    case Nt.Exp.load{_, _} _ rmx0 _:
      refval.same_at(List.length(&2, Nt.Wd, vs), xv, top, cs, bank, pc_i, at_i, m, m1, rmx0, hsa)
    case Nt.Exp.field{_, _, _} _ rmx0 _:
      refval.same_at(List.length(&2, Nt.Wd, vs), xv, top, cs, bank, pc_i, at_i, m, m1, rmx0, hsa)
    case Nt.Exp.byte{_, _} _ rmx0 _:
      refval.same_at(List.length(&2, Nt.Wd, vs), xv, top, cs, bank, pc_i, at_i, m, m1, rmx0, hsa)
    case Nt.Exp.op{_, _, _} _ rmx0 _:
      refval.same_at(List.length(&2, Nt.Wd, vs), xv, top, cs, bank, pc_i, at_i, m, m1, rmx0, hsa)
    case Nt.Exp.if{_, _, _, _, _} _ rmx0 _:
      refval.same_at(List.length(&2, Nt.Wd, vs), xv, top, cs, bank, pc_i, at_i, m, m1, rmx0, hsa)

def xarg0.of_exp(+e: Nt.Exp, +xv: Nat, +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +ev: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>},
  +rmx: Ex.RefMatch(Te.ref.of3(e, vs), n, m, Fr.fp.of2(cs, top, bank), U32.from_nat(xv), 0)) ->
  Gw.XArg0(Te.ref.of3(e, vs), xv, n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m, pc, kc):
  m1 => hk => hi1 => hsa =>
    refval.of_exp(e, xv, n, top, two, ws, gs_r, pg, cap, ok, vs, cs, bank, m, m1, pc, kc, U32.sub(kc, pc), [Cd.Word32.k{65536}, Cd.Word32.k{0}],
      Bl.u32.sub.cancel(pc, kc), ev, rmx, hk, hi1, hsa)

def xarg1.of_exp(+e: Nt.Exp, +xv: Nat, +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +ev: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>},
  +rmx: Ex.RefMatch(Te.ref.of3(e, vs), n, m, Fr.fp.of2(cs, top, bank), U32.from_nat(xv), 0)) ->
  Gw.XArg1(Te.ref.of3(e, vs), xv, n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m, pc, kc):
  +pc1 = Gw.pc.step(1n, pc)
  +kc1 = Gw.Kc1(Te.ref.of3(e, vs), pc, kc)
  +at1 = U32.add(U32.sub(kc1, pc1), 0)
  +eat : {U32.add(pc1, at1) == kc1 : U32} =
    %Bl.u32.sub.cancel(pc1, kc1) : {U32.add(pc1, at1) == _ : U32}
    %Zhalf.u32.add.zero(U32.sub(kc1, pc1)) : {U32.add(pc1, at1) == U32.add(pc1, _) : U32}
    {==}
  m1 => hk => hi1 => hsa =>
    refval.of_exp(e, xv, n, top, two, ws, gs_r, pg, cap, ok, vs, cs, bank, m, m1, pc1, kc1, at1, Nil{}, eat, ev, rmx, hk, hi1, hsa)

def need.ok.grow(+b: U32, +e: Nt.Exp, +t: Nat, +r: Cd.Out, +n: Re.Nums, +nv: Nat,
  +hb: Ln.Bools(Ex.Nums.ls(n)), +hv: K.Yes(Nt.Exp.is_valid(e, nv)),
  hi: InstrWordsOk(Ex.Out.xs(Cd.Exp.need(e, False{}, t, Cd.Grow.put(b, Cd.Exp.ref(e, False{}, t), t, 1n+t, r))), n)) ->
  p2.ExpOk(e, n, r):
  +t4 = Cd.Const(65536, 0)
  +rx = Cd.Exp.ref(e, False{}, t)
  +p = U32.add(14, U32.shln(b, 1n))
  +q = U32.inc(p)
  +l = Cd.Local(1n+t)
  +no = Cd.Give(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, t, r)
  +g0 = Cd.Go(Cd.Out.count(r), no)
  +reg0 = Cd.Reg.put(p, l, g0)
  +yes = Cd.Give(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, t, reg0)
  +n0 = Cd.Out.count(no)
  +t1 = Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n0, yes)
  +r2 = Cd.Reg.put(q, Cd.Ref.reg{2}, t1)
  +ask = Cd.Host.put(Cd.Status.pages(), Cd.Const(b, 0), Cd.Ref.local{2n+t}, r2)
  +sub1 = Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 2n+t, ask)
  +t2 = Cd.Test(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), sub1)
  +t3 = Cd.Test(Ma.Op.lt{}, l, t4, n0, t2)
  +add1 = Cd.Give(Ma.Op.add{}, Cd.Ref.reg{p}, rx, 1n+t, t3)
  scrub.need.ok(InstrWordsOk(Ex.Out.xs(r), n), True{}, e, False{}, t, Cd.Grow.put(b, rx, t, 1n+t, r), n, nv, hb, hv, hi,
    hi0 =>
      +i0 : Cd.Instr = Cd.Instr{Ma.Op.lt{}, rx, t4, 0, Cd.Far(n0, add1)}
      +p0 = instr_words_ok.ins(add1, i0, n, hi0)
      +hrx = K.p2.fst(RefWordsOk(rx, n), K.P2(RefWordsOk(t4, n), Word32Ok(Cd.Far(n0, add1), n)),
        K.p2.fst(InstrOk(i0, n), InstrWordsOk.xs(add1, n), p0))
      +hi1 = K.p2.snd(InstrOk(i0, n), InstrWordsOk.xs(add1, n), p0)
      +i1 : Cd.Instr = Cd.Instr{Ma.Op.add{}, Cd.Ref.reg{p}, rx, 0, Cd.Word32.k{U32.from_nat(1n+t)}}
      +hi2 = K.p2.snd(InstrOk(i1, n), InstrWordsOk.xs(t3, n), instr_words_ok.ins(t3, i1, n, instr_words_ok.uses(Cd.Out.ins(t3, i1), 1n+t, n, hi1)))
      +i2 : Cd.Instr = Cd.Instr{Ma.Op.lt{}, l, t4, 0, Cd.Far(n0, t2)}
      +hi3 = snd.InstrOk(i2, n, t2, hi2)
      +i3 : Cd.Instr = Cd.Instr{Ma.Op.lt{}, Cd.Ref.reg{q}, l, 0, Cd.Far(Cd.Out.count(yes), sub1)}
      +hi4 = snd.InstrOk(i3, n, sub1, hi3)
      +i4 : Cd.Instr = Cd.Instr{Ma.Op.sub{}, l, Cd.Ref.reg{q}, 0, Cd.Word32.k{U32.from_nat(2n+t)}}
      +hi5 = K.p2.snd(InstrOk(i4, n), InstrWordsOk.xs(ask, n), instr_words_ok.ins(ask, i4, n, instr_words_ok.uses(Cd.Out.ins(ask, i4), 2n+t, n, hi4)))
      +i5 : Cd.Instr = Cd.Instr{Ma.Op.host{}, Cd.Const(b, 0), Cd.Ref.local{2n+t}, 0, Cd.Word32.k{Cd.Status.pages()}}
      +hi6 = snd.InstrOk(i5, n, r2, hi5)
      +i6 : Cd.Instr = Cd.Instr{Ma.Op.set{}, Cd.Ref.reg{2}, Cd.Ref.any{}, 0, Cd.Word32.k{q}}
      +hi7 = snd.InstrOk(i6, n, t1, hi6)
      +i7 : Cd.Instr = Cd.Instr{Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, 0, Cd.Far(n0, yes)}
      +hi8 = snd.InstrOk(i7, n, yes, hi7)
      +i8 : Cd.Instr = Cd.Instr{Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(t)}}
      +hi9 = K.p2.snd(InstrOk(i8, n), InstrWordsOk.xs(reg0, n), instr_words_ok.ins(reg0, i8, n, instr_words_ok.uses(Cd.Out.ins(reg0, i8), t, n, hi8)))
      +i9 : Cd.Instr = Cd.Instr{Ma.Op.set{}, l, Cd.Ref.any{}, 0, Cd.Word32.k{p}}
      +hi10 = snd.InstrOk(i9, n, g0, hi9)
      +i10 : Cd.Instr = Te.Instr.go(r, no)
      +hi11 = snd.InstrOk(i10, n, no, hi10)
      +i11 : Cd.Instr = Cd.Instr{Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(t)}}
      +hi_r = K.p2.snd(InstrOk(i11, n), InstrWordsOk(Ex.Out.xs(r), n), instr_words_ok.ins(r, i11, n, instr_words_ok.uses(Cd.Out.ins(r, i11), t, n, hi11)))
      (hrx, hi_r))

# Result of step.grow / step.flat_grow with exact Native Made relation and OpenAllTrue witness
def GrowStep5(+bound: Nat, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +r: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  -mk: List<&2, Bool> -> Nt.Made) -> Type:
  Sigma<&2, &1, List<&2, Bool>, oks1 =>
    Sigma<&2, &1, Nt.Wd, w_out =>
      Sigma<&2, &1, List<&2, Nt.Wd>, ws2 =>
        Sigma<&2, &1, Nat, pg2 =>
          Sigma<&2, &1, List<&2, Maybe<&2, Nat>>, gs2 =>
            Ce.P2T(
              K.P2(Gw.GrantsKept(gs, gs2),
                K.P2(OpenAllTrue(gs, oks1),
                  Step5(bound, n, top, ws2, gs_r, pg2, Nt.Wds.snoc(vs, w_out), cs, bank, r, c, m, acc, gs2, xs, qs, most))),
              @+tail: List<&2, Bool> ->
                {mk(List.append(&2, Bool, oks1, tail)) == Nt.Made{w_out, Te.of3.of2(ws2, gs_r, pg2, most, tail)} : Nt.Made})>>>>>

def step.grow.pack(+b1: Nat, +n: Re.Nums, +top: Nat,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xv: Nat, +rx: Cd.Ref, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1),
  +hsi1: StateInv.of2(n, top, ws, gs_r, pg, most, vs, cs, bank, m1),
  pbr: Sigma<&2, &2, U32, kc2 => Bl.Block(Ex.Out.xs(r), n, m1, Ex.JumpTarget(pc1, Cd.Out.count(Cd.Grow.put(1, rx, List.length(&2, Nt.Wd, vs), 1n+List.length(&2, Nt.Wd, vs), r)), Cd.Out.count(r)), kc2)>,
  gr: Gw.GrowMemResult(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, xv,
    Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most)) ->
  GrowStep5(Nat.add(b1, 23n), n, top, ws, gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most,
    oks => Nt.State.grow(Te.of3.of2(ws, gs_r, pg, most, oks), xv)):
  (+kc2, hbr_jt) = pbr
  (+grew, (+asked, (hle_most, (hk_gr, (og, st2))))) = gr
  +t2 = Te.is_le.of2(xv, pg, most)
  +t = List.length(&2, Nt.Wd, vs)
  +t3 = jump_target.grow.out(pc1, 1, rx, t, 1n+t, r)
  +t1 = Ex.JumpTarget(pc1, Cd.Out.count(Cd.Grow.put(1, rx, t, 1n+t, r)), Cd.Out.count(r))
  +gs_out = Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Te.rest.of2(gs), gs)
  {\{True: \{True: hin => _ => og2 => \{Tuple: +k2 => \{Tuple: +m2 => \{Tuple: hk2 => \{Tuple: +s3_2 => \{Tuple: sb2_2 => \{Tuple: \{Tuple: hi2 => r5_2 => \{Tuple: \{Tuple: szb1_2 => esz2 => at2 => (+sp = List.length(&2, Fr.Saved, cs); +two = U32.from_nat(Nat.double(top)); +pg2 = Nat.add(xv, pg); +hpg1 = state_inv.pg1(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1); +hpg2 = Li.le([xv, pg], [Li.F{Li.C{1n}, Li.V{1n}}], Li.C{1n}, Li.P{Li.V{0n}, Li.V{1n}}, (hpg1, {==})); +hsi2 : StateInv(n, top, two, ws, gs_r, pg2, U32.to_nat(most), Te.snoc.num(vs, pg), cs, bank, m2, most) = (hi2, (r5_2, (flat_zero.of_same_buf2(m1, m2, Te.length.of6(ws), sb2_2, state_inv.fz(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)), (szb1_2, (Gw.size.bound.same(m1, m2, 2, most, esz2, state_inv.sb2(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)), (hpg2, gs8.of2(n, top, two, ws, gs_r, pg, most, vs, cs, bank, m1, hsi1))))))); ([True{}], (Nt.Wd.num{pg}, (ws, (pg2, (gs_out, ((hk_gr, (open_all_true.one(gs, True{}, _ => {==}), (Nat.add(k1, k2), (m2, (U32.add(pc1, 48), (kc2, (Li.le.sum(k1, b1, k2, 23n, hk1, hk2), (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1), (Bl.block.same3(Ex.Out.xs(r), n, m1, m2, U32.add(pc1, 48), kc2, s3_2, Tu.block.norm.pc(Ex.Out.xs(r), n, m1, t1, U32.add(pc1, 48), kc2, t3, hbr_jt)), (hsi2, %Equal.sym(Md.Cfg, Md.Steps.of2(k1, k2, c, most), Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) : Aw.At(_, m2, U32.add(pc1, 48), Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs_out, xs, qs); at2)))))))))), +tail => (%Equal.sym(Bool, t2, True{}, hin) : {Nt.State.grow.if(_, xv, ws, gs_r, pg, U32.to_nat(most), Con{True{}, tail}) == Nt.Made{Nt.Wd.num{pg}, Te.of3.of2(ws, gs_r, pg2, most, tail)} : Nt.Made}; {==})))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{False: hin => _ => og2 => \{Tuple: +k2 => \{Tuple: +m2 => \{Tuple: hk2 => \{Tuple: +s3_2 => \{Tuple: sb2_2 => \{Tuple: \{Tuple: hi2 => r5_2 => \{Tuple: \{Tuple: szb1_2 => esz2 => at2 => (+sp = List.length(&2, Fr.Saved, cs); +two = U32.from_nat(Nat.double(top)); +hsi2 : StateInv(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, m2, most) = (hi2, (r5_2, (flat_zero.of_same_buf2(m1, m2, Te.length.of6(ws), sb2_2, state_inv.fz(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)), (szb1_2, (Gw.size.bound.same(m1, m2, 2, most, esz2, state_inv.sb2(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)), (state_inv.pg1(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), gs8.of2(n, top, two, ws, gs_r, pg, most, vs, cs, bank, m1, hsi1))))))); ([False{}], (Nt.Wd.none{}, (ws, (pg, (gs_out, ((hk_gr, (open_all_true.one(gs, False{}, hgr => open_grew.get(gs, pg, xv, most, False{}, og2, hgr, hin)), (Nat.add(k1, k2), (m2, (U32.add(pc1, 48), (kc2, (Li.le.sum(k1, b1, k2, 23n, hk1, hk2), (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1), (Bl.block.same3(Ex.Out.xs(r), n, m1, m2, U32.add(pc1, 48), kc2, s3_2, Tu.block.norm.pc(Ex.Out.xs(r), n, m1, t1, U32.add(pc1, 48), kc2, t3, hbr_jt)), (hsi2, %Equal.sym(Md.Cfg, Md.Steps.of2(k1, k2, c, most), Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) : Aw.At(_, m2, U32.add(pc1, 48), Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs_out, xs, qs); at2)))))))))), +tail => (%Equal.sym(Bool, t2, True{}, hin) : {Nt.State.grow.if(_, xv, ws, gs_r, pg, U32.to_nat(most), Con{False{}, tail}) == Nt.Made{Nt.Wd.none{}, Te.of3.of2(ws, gs_r, pg, most, tail)} : Nt.Made}; {==})))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}}; \{False: \{True: hno => hle => og2 => _ => K.ff(GrowStep5(Nat.add(b1, 23n), n, top, ws, gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most, oks2 => Nt.State.grow(Te.of3.of2(ws, gs_r, pg, most, oks2), xv)), (%hno : {_ == True{} : Bool}; hle)); \{False: hno => _ => og2 => \{Tuple: +k2 => \{Tuple: +m2 => \{Tuple: hk2 => \{Tuple: +s3_2 => \{Tuple: sb2_2 => \{Tuple: \{Tuple: hi2 => r5_2 => \{Tuple: \{Tuple: szb1_2 => esz2 => at2 => (+sp = List.length(&2, Fr.Saved, cs); +two = U32.from_nat(Nat.double(top)); +hsi2 : StateInv(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, m2, most) = (hi2, (r5_2, (flat_zero.of_same_buf2(m1, m2, Te.length.of6(ws), sb2_2, state_inv.fz(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)), (szb1_2, (Gw.size.bound.same(m1, m2, 2, most, esz2, state_inv.sb2(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)), (state_inv.pg1(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), gs8.of2(n, top, two, ws, gs_r, pg, most, vs, cs, bank, m1, hsi1))))))); (Nil{}, (Nt.Wd.none{}, (ws, (pg, (gs_out, ((hk_gr, (open_all_true.nil(gs), (Nat.add(k1, k2), (m2, (U32.add(pc1, 48), (kc2, (Li.le.sum(k1, b1, k2, 23n, hk1, hk2), (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1), (Bl.block.same3(Ex.Out.xs(r), n, m1, m2, U32.add(pc1, 48), kc2, s3_2, Tu.block.norm.pc(Ex.Out.xs(r), n, m1, t1, U32.add(pc1, 48), kc2, t3, hbr_jt)), (hsi2, %Equal.sym(Md.Cfg, Md.Steps.of2(k1, k2, c, most), Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) : Aw.At(_, m2, U32.add(pc1, 48), Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs_out, xs, qs); at2)))))))))), +tail => (%Equal.sym(Bool, t2, False{}, hno) : {Nt.State.grow.if(_, xv, ws, gs_r, pg, U32.to_nat(most), tail) == Nt.Made{Nt.Wd.none{}, Te.of3.of2(ws, gs_r, pg, most, tail)} : Nt.Made}; {==})))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}}; \{}}} : @in_lim2: Bool -> @grew2: Bool -> @+ein2: {t2 == in_lim2 : Bool} -> @+hle_most2: Bool.pick(Data, grew2, Li.Le(Nat.add(xv, pg), U32.to_nat(most)), Unit) -> @og2: Gw.OpenGrew(gs, pg, xv, most, grew2) -> @st22: Gw.StepP(23n, n, top, U32.from_nat(Nat.double(top)), Bool.pick(Nt.State, grew2, Nt.State{ws, gs_r, Nat.add(xv, pg), U32.to_nat(most), Nil{}}, Te.of2.of2(ws, gs_r, pg, most)), Nt.Wds.snoc(vs, Bool.pick(Nt.Wd, grew2, Nt.Wd.num{pg}, Nt.Wd.none{})), cs, bank, Md.Steps(k1, c, most), m1, U32.add(pc1, 48), acc, gs_out, xs, qs, most, m22 => K.P2(Gw.SizeBound(m22, 1, most), {W.Size(m22, 2) == W.Size(m1, 2) : Maybe<&2, U32>})) -> GrowStep5(Nat.add(b1, 23n), n, top, ws, gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most, oks3 => Nt.State.grow(Te.of3.of2(ws, gs_r, pg, most, oks3), xv))}(t2, grew, {==}, hle_most, og, st2)

def step.flat_grow.pack(+b1: Nat, +n: Re.Nums, +top: Nat,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xv: Nat, +rx: Cd.Ref, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1),
  +hsi1: StateInv.of2(n, top, ws, gs_r, pg, most, vs, cs, bank, m1),
  pbr: Sigma<&2, &2, U32, kc2 => Bl.Block(Ex.Out.xs(r), n, m1, Ex.JumpTarget(pc1, Cd.Out.count(Cd.Grow.put(2, rx, List.length(&2, Nt.Wd, vs), 1n+List.length(&2, Nt.Wd, vs), r)), Cd.Out.count(r)), kc2)>,
  gr: Gw.GrowFlatResult(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, xv,
    Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most)) ->
  GrowStep5(Nat.add(b1, 23n), n, top, ws, gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most,
    oks => Nt.State.flat.grow(Te.of3.of2(ws, gs_r, pg, most, oks), xv)):
  (+kc2, hbr_jt) = pbr
  (+grew, (+asked, (hle_most, (hk_gr, (og, st2))))) = gr
  +t3 = Nt.Mem.get(ws, Nt.Flat.at())
  +t = List.length(&2, Nt.Wd, vs)
  +t2 = jump_target.grow.out(pc1, 2, rx, t, 1n+t, r)
  +t1 = Ex.JumpTarget(pc1, Cd.Out.count(Cd.Grow.put(2, rx, t, 1n+t, r)), Cd.Out.count(r))
  +gs_out = Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Te.rest.of2(gs), gs)
  {\{True: \{True: hin => _ => og2 => \{Tuple: +k2 => \{Tuple: +m2 => \{Tuple: hk2 => \{Tuple: +s3_2 => \{Tuple: sb2_2 => \{Tuple: \{Tuple: hi2 => r5_2 => \{Tuple: \{Tuple: szb2_2 => esz1 => at2 => (+sp = List.length(&2, Fr.Saved, cs); +two = U32.from_nat(Nat.double(top)); +f = t3; +fws = Nt.Flat.ws(f); +fpg = Nt.Flat.pages(f); +t4: Nt.Wd = Nt.Wd.flat{fws, Nat.add(xv, fpg)}; +ws2 = Nt.Wds.set(ws, Nt.Flat.at(), t4); +fz2_raw = flat_zero.of_same_buf2(m1, m2, List.length(&2, Nt.Wd, fws), sb2_2, state_inv.fz(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)); +fz2 : Ce.FlatZero(m2, Te.length.of6(ws2)) = (%Equal.sym(Nt.Wd, Nt.Mem.get(ws2, Nt.Flat.at()), t4, Wr.mem.get.set.at1(ws, t4)) : Ce.FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.ws(_))); fz2_raw); +hsi2 : StateInv(n, top, two, ws2, gs_r, pg, U32.to_nat(most), Te.snoc.num(vs, fpg), cs, bank, m2, most) = (hi2, (r5_2, (fz2, (Gw.size.bound.same(m1, m2, 1, most, esz1, state_inv.sb1(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)), (szb2_2, (state_inv.pg1(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), gs8.of2(n, top, two, ws, gs_r, pg, most, vs, cs, bank, m1, hsi1))))))); ([True{}], (Nt.Wd.num{fpg}, (ws2, (pg, (gs_out, ((hk_gr, (open_all_true.one(gs, True{}, _ => {==}), (Nat.add(k1, k2), (m2, (U32.add(pc1, 48), (kc2, (Li.le.sum(k1, b1, k2, 23n, hk1, hk2), (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1), (Bl.block.same3(Ex.Out.xs(r), n, m1, m2, U32.add(pc1, 48), kc2, s3_2, Tu.block.norm.pc(Ex.Out.xs(r), n, m1, t1, U32.add(pc1, 48), kc2, t2, hbr_jt)), (hsi2, %Equal.sym(Md.Cfg, Md.Steps.of2(k1, k2, c, most), Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) : Aw.At(_, m2, U32.add(pc1, 48), Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs_out, xs, qs); at2)))))))))), +tail => (%Equal.sym(Bool, Te.is_le.of2(xv, fpg, most), True{}, hin) : {Nt.State.flat.grow.if(_, xv, f, ws, gs_r, pg, U32.to_nat(most), Con{True{}, tail}) == Nt.Made{Nt.Wd.num{fpg}, Te.of3.of2(ws2, gs_r, pg, most, tail)} : Nt.Made}; {==})))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{False: hin => _ => og2 => \{Tuple: +k2 => \{Tuple: +m2 => \{Tuple: hk2 => \{Tuple: +s3_2 => \{Tuple: sb2_2 => \{Tuple: \{Tuple: hi2 => r5_2 => \{Tuple: \{Tuple: szb2_2 => esz1 => at2 => (+sp = List.length(&2, Fr.Saved, cs); +two = U32.from_nat(Nat.double(top)); +f = t3; +fpg = Nt.Flat.pages(f); +hsi2 : StateInv(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, m2, most) = (hi2, (r5_2, (flat_zero.of_same_buf2(m1, m2, List.length(&2, Nt.Wd, Nt.Flat.ws(f)), sb2_2, state_inv.fz(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)), (Gw.size.bound.same(m1, m2, 1, most, esz1, state_inv.sb1(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)), (szb2_2, (state_inv.pg1(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), gs8.of2(n, top, two, ws, gs_r, pg, most, vs, cs, bank, m1, hsi1))))))); ([False{}], (Nt.Wd.none{}, (ws, (pg, (gs_out, ((hk_gr, (open_all_true.one(gs, False{}, hgr => open_grew.get(gs, fpg, xv, most, False{}, og2, hgr, hin)), (Nat.add(k1, k2), (m2, (U32.add(pc1, 48), (kc2, (Li.le.sum(k1, b1, k2, 23n, hk1, hk2), (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1), (Bl.block.same3(Ex.Out.xs(r), n, m1, m2, U32.add(pc1, 48), kc2, s3_2, Tu.block.norm.pc(Ex.Out.xs(r), n, m1, t1, U32.add(pc1, 48), kc2, t2, hbr_jt)), (hsi2, %Equal.sym(Md.Cfg, Md.Steps.of2(k1, k2, c, most), Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) : Aw.At(_, m2, U32.add(pc1, 48), Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs_out, xs, qs); at2)))))))))), +tail => (%Equal.sym(Bool, Te.is_le.of2(xv, fpg, most), True{}, hin) : {Nt.State.flat.grow.if(_, xv, f, ws, gs_r, pg, U32.to_nat(most), Con{False{}, tail}) == Nt.Made{Nt.Wd.none{}, Te.of3.of2(ws, gs_r, pg, most, tail)} : Nt.Made}; {==})))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}}; \{False: \{True: hno => hle => og2 => _ => (+fpg = Te.pages.get(ws); K.ff(GrowStep5(Nat.add(b1, 23n), n, top, ws, gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most, oks2 => Nt.State.flat.grow(Te.of3.of2(ws, gs_r, pg, most, oks2), xv)), (%hno : {_ == True{} : Bool}; hle))); \{False: hno => _ => og2 => \{Tuple: +k2 => \{Tuple: +m2 => \{Tuple: hk2 => \{Tuple: +s3_2 => \{Tuple: sb2_2 => \{Tuple: \{Tuple: hi2 => r5_2 => \{Tuple: \{Tuple: szb2_2 => esz1 => at2 => (+sp = List.length(&2, Fr.Saved, cs); +two = U32.from_nat(Nat.double(top)); +f = t3; +fpg = Nt.Flat.pages(f); +hsi2 : StateInv(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, m2, most) = (hi2, (r5_2, (flat_zero.of_same_buf2(m1, m2, List.length(&2, Nt.Wd, Nt.Flat.ws(f)), sb2_2, state_inv.fz(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)), (Gw.size.bound.same(m1, m2, 1, most, esz1, state_inv.sb1(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)), (szb2_2, (state_inv.pg1(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), gs8.of2(n, top, two, ws, gs_r, pg, most, vs, cs, bank, m1, hsi1))))))); (Nil{}, (Nt.Wd.none{}, (ws, (pg, (gs_out, ((hk_gr, (open_all_true.nil(gs), (Nat.add(k1, k2), (m2, (U32.add(pc1, 48), (kc2, (Li.le.sum(k1, b1, k2, 23n, hk1, hk2), (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1), (Bl.block.same3(Ex.Out.xs(r), n, m1, m2, U32.add(pc1, 48), kc2, s3_2, Tu.block.norm.pc(Ex.Out.xs(r), n, m1, t1, U32.add(pc1, 48), kc2, t2, hbr_jt)), (hsi2, %Equal.sym(Md.Cfg, Md.Steps.of2(k1, k2, c, most), Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) : Aw.At(_, m2, U32.add(pc1, 48), Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs_out, xs, qs); at2)))))))))), +tail => (%Equal.sym(Bool, Te.is_le.of2(xv, fpg, most), False{}, hno) : {Nt.State.flat.grow.if(_, xv, f, ws, gs_r, pg, U32.to_nat(most), tail) == Nt.Made{Nt.Wd.none{}, Te.of3.of2(ws, gs_r, pg, most, tail)} : Nt.Made}; {==})))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}}; \{}}} : @in_lim2: Bool -> @grew2: Bool -> @+ein2: {Nat.is_le(Nat.add(xv, Te.pages.get(ws)), U32.to_nat(most)) == in_lim2 : Bool} -> @+hle_most2: Bool.pick(Data, grew2, Li.Le(Nat.add(xv, Te.pages.get(ws)), U32.to_nat(most)), Unit) -> @og2: Gw.OpenGrew(gs, Te.pages.get(ws), xv, most, grew2) -> @st22: Gw.StepP(23n, n, top, U32.from_nat(Nat.double(top)), Bool.pick(Nt.State, grew2, Nt.State{Te.set.get(ws, xv), gs_r, pg, U32.to_nat(most), Nil{}}, Te.of2.of2(ws, gs_r, pg, most)), Nt.Wds.snoc(vs, Bool.pick(Nt.Wd, grew2, Nt.Wd.num{Te.pages.get(ws)}, Nt.Wd.none{})), cs, bank, Md.Steps(k1, c, most), m1, U32.add(pc1, 48), acc, gs_out, xs, qs, most, m22 => K.P2(Gw.SizeBound(m22, 2, most), {W.Size(m22, 1) == W.Size(m1, 1) : Maybe<&2, U32>})) -> GrowStep5(Nat.add(b1, 23n), n, top, ws, gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most, oks3 => Nt.State.flat.grow(Te.of3.of2(ws, gs_r, pg, most, oks3), xv))}(Nat.is_le(Nat.add(xv, Te.pages.get(ws)), U32.to_nat(most)), grew, {==}, hle_most, og, st2)

# 5d. `step.cell` (Q0 pair, non-Q0 2-field, and general `Exps.need` + `Fields.put` + `Ma.Op.new`)
# -----------------------------------------------------------------------------------------------

def ExpsNeedBudget(es: List<&2, Nt.Exp>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{e, rest}:
      Nat.add(Ex.Exp.budget(e), ExpsNeedBudget(rest))

def FieldsStepsExp(es: List<&2, Nt.Exp>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{_, Nil{}}:
      1n
    case Con{_, Con{_, rest}}:
      1n+FieldsStepsExp(rest)

def add.FieldsStepsExp(+es: List<&2, Nt.Exp>) -> Nat:
  Nat.add(ExpsNeedBudget(es), Nat.add(Nat.double(FieldsStepsExp(es)), 2n))


def CellBudget(es: List<&2, Nt.Exp>) -> Nat:
  match es:
    case Nil{}:
      2n
    case Con{x, Nil{}}:
      Nat.add(Ex.Exp.budget(x), 4n)
    case Con{x, Con{y, Nil{}}}:
      add.budget(x, y)
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      Nat.add(ExpsNeedBudget(es),
        Nat.add(Nat.double(FieldsStepsExp(es)), 2n))

def fields_steps.eq(es: List<&2, Nt.Exp>, vals: List<&2, Nt.Wd>, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  hev: ExpsEval(es, vals, vs, ws, gs_r, pg)) -> {Ce.FieldsSteps(vals) == FieldsStepsExp(es) : Nat}:
  match es vals hev:
    case Nil{} Nil{} _:
      {==}
    case Con{_, Nil{}} Con{_, Nil{}} _:
      {==}
    case Con{_, Con{_, er}} Con{_, Con{_, vr}} Tuple{_, Tuple{_, hr}}:
      %fields_steps.eq(er, vr, vs, ws, gs_r, pg, hr) : {1n+Ce.FieldsSteps(vr) == 1n+_ : Nat}
      {==}
    case Nil{} Con{_, _} hf:
      Empty.absurd({Ce.FieldsSteps(vals) == FieldsStepsExp(es) : Nat}, hf)
    case Con{_, _} Nil{} hf:
      Empty.absurd({Ce.FieldsSteps(vals) == FieldsStepsExp(es) : Nat}, hf)
    case Con{_, Nil{}} Con{_, Con{_, _}} Tuple{_, hf}:
      Empty.absurd({Ce.FieldsSteps(vals) == FieldsStepsExp(es) : Nat}, hf)
    case Con{_, Con{_, _}} Con{_, Nil{}} Tuple{_, hf}:
      Empty.absurd({Ce.FieldsSteps(vals) == FieldsStepsExp(es) : Nat}, hf)

def mem.get.put.gt1(vals: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +h: Nat, +hgt1: K.Yes(Nat.is_lt(1n, h))) ->
  {Nt.Mem.get(Nt.Mem.put(vals, ws, h), Nt.Flat.at()) == Nt.Mem.get(ws, Nt.Flat.at()) : Nt.Wd}:
  match vals:
    case Nil{}:
      {==}
    case Con{+w, rest}:
      +hge2 = K.lt.le(1n, h, hgt1)
      +hne1 = Ce.ge2.ne1(h, hge2)
      +hgt1_s : K.Yes(Nat.is_lt(1n, 1n+h)) =
        K.le.lt(1n, 1n+h, Li.le([h], [Li.F{Li.C{2n}, Li.V{0n}}], Li.C{2n}, Li.P{Li.C{1n}, Li.V{0n}}, (hge2, {==})))
      %Ce.mem.get.set.ne1(ws, h, w, hne1) : {Nt.Mem.get(Nt.Mem.put(rest, Nt.Wds.set(ws, h, w), 1n+h), Nt.Flat.at()) == _ : Nt.Wd}
      mem.get.put.gt1(rest, Nt.Wds.set(ws, h, w), 1n+h, hgt1_s)

def cell.fits.q0.con(+n: Nat, w0: Nt.Wd, +rest: List<&2, Nt.Wd>) ->
  {Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q0{}}, n, Con{w0, rest}) == Te.and.of3(n, rest) : Bool}:
  match w0:
    case Nt.Wd.ptr{_, _, _, _}: {==}
    case Nt.Wd.ctor{_}: {==}
    case Nt.Wd.odd{_}: {==}
    case Nt.Wd.lab{_}: {==}
    case Nt.Wd.rfl{}: {==}
    case Nt.Wd.opq{}: {==}
    case Nt.Wd.nil{}: {==}
    case Nt.Wd.nat{_}: {==}
    case Nt.Wd.word{_, _}: {==}
    case Nt.Wd.u32{_}: {==}
    case Nt.Wd.fun{_}: {==}
    case Nt.Wd.exp{_}: {==}
    case Nt.Wd.none{}: {==}
    case Nt.Wd.hdr{_, _}: {==}
    case Nt.Wd.adr{_}: {==}
    case Nt.Wd.fwd{_}: {==}
    case Nt.Wd.num{_}: {==}
    case Nt.Wd.arr{_, _, _, _}: {==}
    case Nt.Wd.flat{_, _}: {==}
    case Nt.Wd.slot{_, _}: {==}
    case Nt.Wd.raw{_}: {==}

def cell.fits.ctor.eq(+k: Re.Bs(), +m: Nat, +n: Nat, ws: List<&2, Nt.Wd>) ->
  {Nt.Cell.fits(Nt.Cell.ctor{k, m}, n, ws) == Bool.and(Te.and.of2(m, n), Nt.Wd.all_flagged(ws)) : Bool}:
  match ws:
    case Nil{}: {==}
    case Con{w0, rest}:
      match w0:
        case Nt.Wd.ptr{_, _, _, _}: {==}
        case Nt.Wd.ctor{_}: {==}
        case Nt.Wd.odd{_}: {==}
        case Nt.Wd.lab{_}: {==}
        case Nt.Wd.rfl{}: {==}
        case Nt.Wd.opq{}: {==}
        case Nt.Wd.nil{}: {==}
        case Nt.Wd.nat{_}: {==}
        case Nt.Wd.word{_, _}: {==}
        case Nt.Wd.u32{_}: {==}
        case Nt.Wd.fun{_}: {==}
        case Nt.Wd.exp{_}: {==}
        case Nt.Wd.none{}: {==}
        case Nt.Wd.hdr{_, _}: {==}
        case Nt.Wd.adr{_}: {==}
        case Nt.Wd.fwd{_}: {==}
        case Nt.Wd.num{_}: {==}
        case Nt.Wd.arr{_, _, _, _}: {==}
        case Nt.Wd.flat{_, _}: {==}
        case Nt.Wd.slot{_, _}: {==}
        case Nt.Wd.raw{_}: {==}

def cell.fits.pair.q1.eq(+n: Nat, ws: List<&2, Nt.Wd>) ->
  {Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q1{}}, n, ws) == Te.and.of3(n, ws) : Bool}:
  match ws:
    case Nil{}: {==}
    case Con{w0, rest}:
      match w0:
        case Nt.Wd.ptr{_, _, _, _}: {==}
        case Nt.Wd.ctor{_}: {==}
        case Nt.Wd.odd{_}: {==}
        case Nt.Wd.lab{_}: {==}
        case Nt.Wd.rfl{}: {==}
        case Nt.Wd.opq{}: {==}
        case Nt.Wd.nil{}: {==}
        case Nt.Wd.nat{_}: {==}
        case Nt.Wd.word{_, _}: {==}
        case Nt.Wd.u32{_}: {==}
        case Nt.Wd.fun{_}: {==}
        case Nt.Wd.exp{_}: {==}
        case Nt.Wd.none{}: {==}
        case Nt.Wd.hdr{_, _}: {==}
        case Nt.Wd.adr{_}: {==}
        case Nt.Wd.fwd{_}: {==}
        case Nt.Wd.num{_}: {==}
        case Nt.Wd.arr{_, _, _, _}: {==}
        case Nt.Wd.flat{_, _}: {==}
        case Nt.Wd.slot{_, _}: {==}
        case Nt.Wd.raw{_}: {==}

def cell.fits.pair.q2.eq(+n: Nat, ws: List<&2, Nt.Wd>) ->
  {Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q2{}}, n, ws) == Te.and.of3(n, ws) : Bool}:
  match ws:
    case Nil{}: {==}
    case Con{w0, rest}:
      match w0:
        case Nt.Wd.ptr{_, _, _, _}: {==}
        case Nt.Wd.ctor{_}: {==}
        case Nt.Wd.odd{_}: {==}
        case Nt.Wd.lab{_}: {==}
        case Nt.Wd.rfl{}: {==}
        case Nt.Wd.opq{}: {==}
        case Nt.Wd.nil{}: {==}
        case Nt.Wd.nat{_}: {==}
        case Nt.Wd.word{_, _}: {==}
        case Nt.Wd.u32{_}: {==}
        case Nt.Wd.fun{_}: {==}
        case Nt.Wd.exp{_}: {==}
        case Nt.Wd.none{}: {==}
        case Nt.Wd.hdr{_, _}: {==}
        case Nt.Wd.adr{_}: {==}
        case Nt.Wd.fwd{_}: {==}
        case Nt.Wd.num{_}: {==}
        case Nt.Wd.arr{_, _, _, _}: {==}
        case Nt.Wd.flat{_, _}: {==}
        case Nt.Wd.slot{_, _}: {==}
        case Nt.Wd.raw{_}: {==}

def cell.fits.not_q0(t: Nt.Cell, vals: List<&2, Nt.Wd>,
  hne2: K.No(Nat.is_eq(List.length(&2, Nt.Wd, vals), 2n)),
  hfits: K.Yes(Te.fits.of3(t, vals))) ->
  K.Yes(Ce.Cell.not_q0(t)):
  match t vals hne2 hfits:
    case Nt.Cell.pair{Bk.Quan.Q0{}} Nil{} _ hf:
      K.ff(K.Yes(False{}), hf)
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{w0, +rest} hne hf:
      +len : Nat = 1n+List.length(&2, Nt.Wd, rest)
      +hf1 : K.Yes(Te.and.of3(len, rest)) =
        %cell.fits.q0.con(len, w0, rest) : {_ == True{} : Bool}
        hf
      +heq2 = K.and.l(Nat.is_eq(len, 2n), Nt.Wd.all_flagged(rest), hf1)
      K.ff(K.Yes(False{}), (%hne : {_ == True{} : Bool}; heq2))
    case Nt.Cell.pair{Bk.Quan.Q1{}} _ _ _: {==}
    case Nt.Cell.pair{Bk.Quan.Q2{}} _ _ _: {==}
    case Nt.Cell.ctor{_, _} _ _ _: {==}
    case Nt.Cell.con{} _ _ _: {==}
    case Nt.Cell.fun{} _ _ _: {==}
    case Nt.Cell.exp{} _ _ _: {==}
    case Nt.Cell.frame{} _ _ _: {==}

def cell.fits.flagged(t: Nt.Cell, +vals: List<&2, Nt.Wd>,
  hnot_q0: K.Yes(Ce.Cell.not_q0(t)),
  hfits: K.Yes(Te.fits.of3(t, vals))) ->
  Ce.FieldsFlagged(Cd.Cell.asks(t), vals):
  match t hnot_q0 hfits:
    case Nt.Cell.ctor{+k, +m} _ hf:
      +len = List.length(&2, Nt.Wd, vals)
      -t1 = Bool.and(Te.and.of2(m, len), Nt.Wd.all_flagged(vals))
      +hf1 = Equal.trans(Bool, t1,
        Nt.Cell.fits(t, len, vals), True{},
        Equal.sym(Bool, Nt.Cell.fits(t, len, vals), t1, cell.fits.ctor.eq(k, m, len, vals)), hf)
      K.and.r(Te.and.of2(m, len), Nt.Wd.all_flagged(vals), hf1)
    case Nt.Cell.pair{Bk.Quan.Q0{}} hnq _:
      K.ff(K.Yes(Nt.Wd.all_flagged(vals)), hnq)
    case Nt.Cell.pair{Bk.Quan.Q1{}} _ hf:
      +len = List.length(&2, Nt.Wd, vals)
      +hf1 = Equal.trans(Bool, Te.and.of3(len, vals), Nt.Cell.fits(t, len, vals), True{},
        Equal.sym(Bool, Nt.Cell.fits(t, len, vals), Te.and.of3(len, vals), cell.fits.pair.q1.eq(len, vals)), hf)
      K.and.r(Nat.is_eq(len, 2n), Nt.Wd.all_flagged(vals), hf1)
    case Nt.Cell.pair{Bk.Quan.Q2{}} _ hf:
      +len = List.length(&2, Nt.Wd, vals)
      +hf1 = Equal.trans(Bool, Te.and.of3(len, vals), Nt.Cell.fits(t, len, vals), True{},
        Equal.sym(Bool, Nt.Cell.fits(t, len, vals), Te.and.of3(len, vals), cell.fits.pair.q2.eq(len, vals)), hf)
      K.and.r(Nat.is_eq(len, 2n), Nt.Wd.all_flagged(vals), hf1)
    case Nt.Cell.con{} _ _: Unit{}
    case Nt.Cell.fun{} _ _: Unit{}
    case Nt.Cell.exp{} _ _: Unit{}
    case Nt.Cell.frame{} _ _: Unit{}

def cell.fits.held(t: Nt.Cell, +vals: List<&2, Nt.Wd>, +n: Re.Nums,
  hwk: Word32Ok(Te.high.of2(t), n),
  hfits: K.Yes(Te.fits.of3(t, vals))) ->
  Re.Held(n, t):
  match t hwk hfits:
    case Nt.Cell.ctor{+k, +m} hlab hf:
      +len = List.length(&2, Nt.Wd, vals)
      -t1 = Bool.and(Te.and.of2(m, len), Nt.Wd.all_flagged(vals))
      +hf1 = Equal.trans(Bool, t1,
        Nt.Cell.fits(t, len, vals), True{},
        Equal.sym(Bool, Nt.Cell.fits(t, len, vals), t1, cell.fits.ctor.eq(k, m, len, vals)), hf)
      +l1 = K.and.l(Te.and.of2(m, len), Nt.Wd.all_flagged(vals), hf1)
      +h16 = K.and.r(Bool.and(Nat.is_eq(m, len), Nat.is_lt(0n, len)), Nat.is_lt(len, 16n), l1)
      +l2 = K.and.l(Bool.and(Nat.is_eq(m, len), Nat.is_lt(0n, len)), Nat.is_lt(len, 16n), l1)
      +h0 = K.and.r(Nat.is_eq(m, len), Nat.is_lt(0n, len), l2)
      +hm = K.eq.nat(m, len, K.and.l(Nat.is_eq(m, len), Nat.is_lt(0n, len), l2))
      (hlab,
       ((%Equal.sym(Nat, m, len, hm) : K.Yes(Nat.is_lt(0n, _)); h0),
        (%Equal.sym(Nat, m, len, hm) : K.Yes(Nat.is_lt(_, 16n)); h16)))
    case Nt.Cell.pair{_} _ _: Unit{}
    case Nt.Cell.con{} _ _: Unit{}
    case Nt.Cell.fun{} _ _: Unit{}
    case Nt.Cell.exp{} _ _: Unit{}
    case Nt.Cell.frame{} _ _: Unit{}

def ref.match.same_above6(r: Cd.Ref, +n: Re.Nums, +m0: Mm.Buffers, +m1: Mm.Buffers, +sp: Nat, +top: Nat, +bank: Bool,
  +xl: U32, +xh: U32, +hlv: K.Yes(Cd.Ref.leaves(r)),
  hr0: Fr.Room(m0, top), +hsp: Li.Le(1n+sp, 16n), rbr: Ex.RefBound(r, top),
  sa6: Ce.SameAbove6(m0, m1), rm: Ex.RefMatch(r, n, m0, Fr.Fp(sp, top, bank), xl, xh)) ->
  Ex.RefMatch(r, n, m1, Fr.Fp(sp, top, bank), xl, xh):
  match r hlv rbr rm:
    case Cd.Ref.local{+i} _ hlt Tuple{hlo, hhi}:
      +fp = Fr.Fp(sp, top, bank)
      +k = Nat.add(i, fp)
      -t2 = Me.Read(m0, 0, St.At(k))
      -t1 = Me.Read(m1, 0, St.At(k))
      +hlt_end : Li.Le(1n+k, Fr.Frame.end(top)) =
        (%K.add.comm(fp, i) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, i, hsp, hlt))
      +hfk = Fr.room.fits(m0, top, k, hr0, hlt_end)
      +hge6 = Li.le([i, fp], [Li.F{Li.C{64n}, Li.V{1n}}], Li.C{6n}, Li.P{Li.V{0n}, Li.V{1n}}, (Fr.fp.ge64(sp, top, bank), {==}))
      +pr = Ce.same_above6.read(m0, m1, k, hfk, hge6, sa6)
      (Equal.trans(Maybe<&2, U32>, t1, t2, Some{xl},
         K.p2.fst({t1 == t2 : Maybe<&2, U32>}, {St.Read.At(m1, k) == St.Read.At(m0, k) : Maybe<&2, U32>}, pr), hlo),
       (%hhi : {St.Read.At(m1, k) == _ : Maybe<&2, U32>}; K.p2.snd({t1 == t2 : Maybe<&2, U32>}, {St.Read.At(m1, k) == St.Read.At(m0, k) : Maybe<&2, U32>}, pr)))
    case Cd.Ref.const{_, _} _ _ rm0:
      rm0
    case Cd.Ref.cell{_, _} hf _ _:
      K.ff(Ex.RefMatch(r, n, m1, Fr.Fp(sp, top, bank), xl, xh), hf)
    case Cd.Ref.reg{_} _ _ Tuple{+k, Tuple{er, Tuple{+hk8, Tuple{hlo, hhi}}}}:
      +slot = Nat.add(k, 8n)
      -t4 = Me.Read(m0, 0, St.At(slot))
      -t3 = Me.Read(m1, 0, St.At(slot))
      +hfk = N.fits.le(31n, slot, 15n, Li.le([k], [Li.f.P13()], Li.P{Li.V{0n}, Li.C{8n}}, Li.C{15n}, (hk8, {==})), {==})
      +hge6 = Li.le([k], [], Li.C{6n}, Li.P{Li.V{0n}, Li.C{8n}}, {==})
      +pr = Ce.same_above6.read(m0, m1, slot, hfk, hge6, sa6)
      (k, (er, (hk8,
        (Equal.trans(Maybe<&2, U32>, t3, t4, Some{xl},
           K.p2.fst({t3 == t4 : Maybe<&2, U32>}, {St.Read.At(m1, slot) == St.Read.At(m0, slot) : Maybe<&2, U32>}, pr), hlo),
         (%hhi : {St.Read.At(m1, slot) == _ : Maybe<&2, U32>}; K.p2.snd({t3 == t4 : Maybe<&2, U32>}, {St.Read.At(m1, slot) == St.Read.At(m0, slot) : Maybe<&2, U32>}, pr))))))
    case Cd.Ref.any{} _ _ _:
      Unit{}

def decode.new(+t: Nt.Cell, +len_es: Nat, +len_vals: Nat, +d_loc: Nat, +r: Cd.Out,
  +n: Re.Nums, +m0: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +ws1: List<&2, Lo.Low>, +pc: U32, +kc: U32, +fp: Nat,
  +elen: {len_vals == len_es : Nat},
  +s3: Bl.Same3(m0, m1), +lw: Lo.Lows(ws1, m1, m2),
  +hb: Bl.Block(Ex.Out.xs(Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), Te.const.Low8(len_es, t), d_loc, r)), n, m0, pc, kc)) ->
  S.Ins(m2, pc, U32.from_nat(fp), 49, 0, U32.from_nat(d_loc), Cd.Cell.asks(t), 0, Cd.Low8(len_vals), Re.Number(n, Te.high.of2(t))):
  +t3 = Cd.Low8(len_es)
  +t2 = Re.Number(n, Te.high.of2(t))
  +t1 = Cd.Cell.asks(t)
  +rx = Cd.Const(t1, 0)
  +ry : Cd.Ref = Te.const.Low8(len_es, t)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.new{}, rx, ry, 0, Cd.Word32.k{U32.from_nat(d_loc)}}
  +e_g = Equal.trans(List<&2, Cd.Instr>, Ex.Out.xs(Cd.Give(Ma.Op.new{}, rx, ry, d_loc, r)),
    Ex.Out.xs(Cd.Put(Ma.Op.new{}, rx, ry, d_loc, r)), Con{ins0, Ex.Out.xs(r)},
    Ex.out.xs.uses(Cd.Put(Ma.Op.new{}, rx, ry, d_loc, r), d_loc), Ex.out.xs.ins(r, ins0))
  +hb0 : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m0, pc, kc) = (%e_g : Bl.Block(_, n, m0, pc, kc); hb)
  +s3_02 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m0, 3), Bl.same3.low(ws1, m1, m2, lw), s3)
  +rmx : Ex.RefMatch(rx, n, m2, fp, t1, 0) =
    (Equal.sym(U32, Re.Number(n, Cd.Word32.k{t1}), t1, Ex.number.k(n, t1)),
     Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, Ex.number.k(n, 0)))
  +rmy : Ex.RefMatch(ry, n, m2, fp, t3, t2) =
    (Equal.sym(U32, Re.Number(n, Cd.Word32.k{t3}), t3, Ex.number.k(n, t3)), {==})
  %Equal.sym(Nat, len_vals, len_es, elen) : S.Ins(m2, pc, U32.from_nat(fp), 49, 0, U32.from_nat(d_loc), t1, 0, Cd.Low8(_), t2)
  %Ex.number.k(n, U32.from_nat(d_loc)) : S.Ins(m2, pc, U32.from_nat(fp), 49, 0, _, t1, 0, t3, t2)
  decode.ins.two(Ma.Op.new{}, rx, ry, Cd.Word32.k{U32.from_nat(d_loc)}, Ex.Out.xs(r), n, m2, pc, kc, fp,
    t1, 0, t3, t2, Unit{}, Unit{}, Unit{}, rmx, rmy,
    Bl.block.same3(Con{ins0, Ex.Out.xs(r)}, n, m0, m2, pc, kc, s3_02, hb0))

def gnew.ok(+t: Nt.Cell, +len_es: Nat, +d_loc: Nat, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), Te.const.Low8(len_es, t), d_loc, r)), n)) ->
  K.P2(Word32Ok(Te.high.of2(t), n), InstrWordsOk(Ex.Out.xs(r), n)):
  +t1: Cd.Word32 = Cd.Word32.k{U32.from_nat(d_loc)}
  +rx = Cd.Const(Cd.Cell.asks(t), 0)
  +ry : Cd.Ref = Te.const.Low8(len_es, t)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.new{}, rx, ry, 0, t1}
  +p = instr_words_ok.ins(r, ins0, n, instr_words_ok.uses(Cd.Out.ins(r, ins0), d_loc, n, hi))
  +hio = K.p2.fst(InstrOk(ins0, n), InstrWordsOk(Ex.Out.xs(r), n), p)
  +hr = K.p2.snd(InstrOk(ins0, n), InstrWordsOk(Ex.Out.xs(r), n), p)
  +hry = K.p2.fst(RefWordsOk(ry, n), Word32Ok(t1, n), K.p2.snd(RefWordsOk(rx, n), K.P2(RefWordsOk(ry, n), Word32Ok(t1, n)), hio))
  (K.p2.snd(Word32Ok(Cd.Word32.k{Cd.Low8(len_es)}, n), Word32Ok(Te.high.of2(t), n), hry), hr)

def step.cell.q0.step2(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32,
  +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(x)), +s3_1: Bl.Same3(m, m1),
  +hsp: Fr.le.of2(cs),
  +hgt1: K.Yes(Nat.is_lt(1n, h)),
  +hlen: K.Yes(Nat.is_le(Nat.add(2n, h), Nat.mul(pg, Nt.Page.words()))),
  +hfy: K.Yes(Nt.Wd.is_flagged(wy)),
  +hut_x: Li.Le(Te.next.of3(x, vs), top),
  hrx: Re.Is(n, wx, xl, xh),
  +rmx1: Ex.RefMatch(Te.ref.of3(x, vs), n, m1, Fr.fp.of2(cs, top, bank), xl, xh),
  +rbx: Ex.RefBound(Te.ref.of3(x, vs), Te.next.of3(x, vs)),
  +nax: Ex.NotAny(Te.ref.of3(x, vs)),
  +hlvx: K.Yes(Cd.Ref.leaves(Te.ref.of3(x, vs))),
  +hsi1: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m1, most),
  ne: Ex.NeedRes(y, True{}, Te.next.of3(x, vs),
    Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, Te.next.of3(x, vs)), Cd.Ref.any{}, 1n,
      Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Te.ref.of3(x, vs), 0n,
        Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), const.k(), List.length(&2, Nt.Wd, vs), r))),
    n, top, U32.from_nat(Nat.double(top)), Te.State.adr2(ws, h, gs_rest, pg, most), vs, cs, bank, wy, Ex.Exp.budget(y), Md.Steps(k1, c, most), m1, pc1, 4294967295, gs, xs, qs, most)) ->
  Step5(add.budget(x, y), n, top,
    Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
    Te.snoc.ptr(vs, wx, wy, h),
    cs, bank, r, c, m, 4294967295, gs, xs, qs, most):
  (+k2, (+m2, (+kc2, (+yl, (+yh, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (+hi2, (+hry, (+rmy2, (+rby, (+nay, (_, (_, (+hut_y, (+htr2, (+hb2, at2)))))))))))))))))))) = ne
  +t3 = Cd.Const(16, 0)
  +t2 = Te.shrn.of2(h)
  -t8 = Re.Number(n, Cd.Word32.k{t2})
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  -t7 = U32.from_nat(fp)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +t13 = Cd.Put(Ma.Op.new{}, t3, const.k(), t, r)
  +u = Cd.Exp.next(x, False{}, t)
  +rx = Cd.Exp.ref(x, False{}, t)
  +ry = Cd.Exp.ref(y, True{}, u)
  +gnew = Cd.Give(Ma.Op.new{}, t3, const.k(), t, r)
  +t4 = Ex.Out.xs(gnew)
  +r_st = Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, rx, 0n, gnew)
  +t12 = Ex.Out.xs(r_st)
  +r_ce = Cd.Put(Ma.Op.cell{}, ry, Cd.Ref.any{}, 1n, r_st)
  +pc2 = Ex.JumpTarget.count2(pc1, y, u, r_ce)
  -t9 = U32.add(U32.add(pc2, 4), 4)
  +i_ce : Cd.Instr = Cd.Instr{Ma.Op.cell{}, ry, Cd.Ref.any{}, 0, Cd.Word32.k{1}}
  +i_st : Cd.Instr = Cd.Instr{Ma.Op.store{}, Cd.Ref.reg{8}, rx, 0, Cd.Word32.k{0}}
  +i_nw : Cd.Instr = Cd.Instr{Ma.Op.new{}, t3, const.k(), 0, Cd.Word32.k{U32.from_nat(t)}}
  +hb_ce : Bl.Block(Con{i_ce, t12}, n, m2, pc2, kc2) = (%Ex.out.xs.ins(r_st, i_ce) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +kc_st = add.mode(kc2, ry, pc2)
  -t11 = InsE(Cd.Ref.reg{8}, rx, U32.add(pc2, 4), kc_st)
  +t6 = Cd.Ref.mode(Cd.Ref.reg{8}, U32.sub(kc_st, U32.add(pc2, 4)))
  +hb_st0 = block.tail(Ma.Op.cell{}, ry, Cd.Ref.any{}, 0, Cd.Word32.k{1}, t12, n, m2, pc2, kc2, hb_ce)
  +hb_st : Bl.Block(Con{i_st, t4}, n, m2, U32.add(pc2, 4), kc_st) = (%Ex.out.xs.ins(gnew, i_st) : Bl.Block(_, n, m2, U32.add(pc2, 4), kc_st); hb_st0)
  +kc_nw = U32.add(kc_st, Bl.Mode.consts(t6, Cd.Ref.mode(rx, U32.add(U32.sub(kc_st, U32.add(pc2, 4)), Cd.Mode.size(t6)))))
  +t10 = Cd.Ref.mode(t3, U32.sub(kc_nw, U32.add(pc2, 8)))
  +hb_nw0 = block.tail(Ma.Op.store{}, Cd.Ref.reg{8}, rx, 0, Cd.Word32.k{0}, t4, n, m2, U32.add(pc2, 4), kc_st, hb_st)
  +e_nw = Equal.trans(List<&2, Cd.Instr>, t4, Ex.Out.xs(t13),
    Con{i_nw, Ex.Out.xs(r)}, Ex.out.xs.uses(t13, t), Ex.out.xs.ins(r, i_nw))
  +hb_nw1 : Bl.Block(Con{i_nw, Ex.Out.xs(r)}, n, m2, t9, kc_nw) = (%e_nw : Bl.Block(_, n, m2, t9, kc_nw); hb_nw0)
  +epc8 : {t9 == U32.add(pc2, 8) : U32} =
    Gr.eq([], [pc2], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.C{4n}}}, Gr.G.n{Li.C{4n}}}, Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.C{8n}}}, {==})
  +epc12 : {U32.add(U32.add(pc2, 8), 4) == U32.add(pc2, 12) : U32} =
    Gr.eq([], [pc2], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.C{8n}}}, Gr.G.n{Li.C{4n}}}, Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.C{12n}}}, {==})
  +hb_nw : Bl.Block(t4, n, m2, U32.add(pc2, 8), kc_nw) = (%epc8 : Bl.Block(t4, n, m2, _, kc_nw); hb_nw0)
  +kc_r = U32.add(kc_nw, Bl.Mode.consts(t10, Cd.Ref.mode(const.k(), U32.add(U32.sub(kc_nw, U32.add(pc2, 8)), Cd.Mode.size(t10)))))
  +hb_r0 = block.tail(Ma.Op.new{}, t3, const.k(), 0, Cd.Word32.k{U32.from_nat(t)}, Ex.Out.xs(r), n, m2, U32.add(pc2, 8), kc_nw, (%epc8 : Bl.Block(Con{i_nw, Ex.Out.xs(r)}, n, m2, _, kc_nw); hb_nw1))
  +hbr2 : Bl.Block(Ex.Out.xs(r), n, m2, U32.add(pc2, 12), kc_r) = (%epc12 : Bl.Block(Ex.Out.xs(r), n, m2, _, kc_r); hb_r0)
  +hsi2 = state_inv.of_exp(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, vs, cs, bank, m1, m2, most, sm2, hi2, hsi1)
  +t1 = state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2)
  +hr2 = Ct.inv.room(n, top, two, Te.State.adr2(ws, h, gs_rest, pg, most), vs, cs, bank, m2, hi2)
  +ht_gnew = K.p2.fst(Li.Le(1n+t, Ex.Out.top(gnew)), Ex.le.top(r, gnew), out.top.give.ge(Ma.Op.new{}, t3, const.k(), t, r))
  +er_top = Equal.trans(Nat, Ex.Out.top(r_ce), Ex.Out.top(r_st), Ex.Out.top(gnew), Ex.out.top.ins(r_st, i_ce), Ex.out.top.ins(gnew, i_st))
  +hvs_top : Li.Le(1n+t, top) = K.le.trans(1n+t, Ex.Out.top(gnew), top, ht_gnew, (%er_top : Li.Le(_, top); htr2))
  +rmx2 = Ex.ref.match.keep_below(rx, n, m1, m2, fp, u, xl, xh, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rbx, rmx1)
  +rbx_top = ref_bound.mono(rx, u, top, hut_x, rbx)
  +rby_top = ref_bound.mono(ry, Cd.Exp.next(y, True{}, u), top, hut_y, rby)
  +hcomp_y = Ex.compat.any.r(ry, n, m2, fp, yl, yh, rmy2)
  +hcomp_x = Ex.compat.leaves.l(Cd.Ref.reg{8}, rx, n, m2, fp, xl, xh, {==}, rmx2)
  +hreg8_2 = {\{Tuple: _ => \{Tuple: _ => \{Tuple: \{Tuple: \{Tuple: \{Tuple: +lo8 => \{Tuple: +hi8 => \{Tuple: +hr8 => h8 => _ => _ => _ => (+elo8 = wd.adr.lo(n, h, lo8, hi8, hr8); +ehi8 = Equal.trans(U32, hi8, t8, t2, K.p2.snd({lo8 == Re.Number(n, Cd.Word32.k{Cd.Low8(h)}) : U32}, {hi8 == t8 : U32}, K.p2.snd(Re.Ok(n, Nt.Wd.adr{h}), K.P2({lo8 == Re.Number(n, Cd.Word32.k{Cd.Low8(h)}) : U32}, {hi8 == t8 : U32}), hr8)), Ex.number.k(n, t2)); +hh0 : W.Holds(m2, 0, St.At(8n), Cd.Low8(h), t2) = (%elo8 : W.Holds(m2, 0, St.At(8n), _, t2); %ehi8 : W.Holds(m2, 0, St.At(8n), lo8, _); h8); (0n, ({==}, ({==}, hh0)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @hi3: Sp.Inv(n, top, two, Te.State.adr2(ws, h, gs_rest, pg, most), vs, cs, bank, m2) -> Ex.RefMatch(Cd.Ref.reg{8}, n, m2, Fr.fp.of2(cs, top, bank), Cd.Low8(h), t2)}(hi2)
  +k12 = Nat.add(k1, k2)
  +t5 = Md.Steps(k12, c, most)
  +s3_12 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
  +at2p : Aw.At(t5, m2, pc2, t7, Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, 4294967295, gs, xs, qs) =
    (%Equal.sym(Md.Cfg, t5, Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) : Aw.At(_, m2, pc2, t7, Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, 4294967295, gs, xs, qs); at2)
  step5.of_cells(Nat.add(Ex.Exp.budget(x), Ex.Exp.budget(y)), 6n, add.budget(x, y),
    n, top, ws, Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{h}, gs_rest}, Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
    vs, Te.snoc.ptr(vs, wx, wy, h),
    cs, bank, r, c, k12, m, m2, U32.add(pc2, 12), kc_r, 4294967295, gs, xs, qs, most,
    Li.le([Ex.Exp.budget(x), Ex.Exp.budget(y)], [], Li.P{Li.P{Li.V{0n}, Li.V{1n}}, Li.C{6n}}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.C{6n}}}, {==}),
    Li.le.sum(k1, Ex.Exp.budget(x), k2, Ex.Exp.budget(y), hk1, hk2), s3_12, mem.get.put.gt1([wx, wy], ws, h, hgt1),
    t1, hsi2, hbr2,
    (+hge2 = K.lt.le(1n, h, hgt1); +hlen_q : Li.Le(2n+h, Q.times2(13n, pg)) = (%Dou.mul.times2(13n, pg) : Li.Le(2n+h, _); hlen); +htop = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.f.P()], Li.C{1n}, Li.V{1n}, (hvs_top, {==})); +hvs_le = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hvs_top, {==})); Ce.cell.q0.step.of(n, top, two, ws, h, gs_rest, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wx, xl, xh, wy, yl, yh, 0, t5, m2, pc2, gs, xs, qs, most, t1, hvs_top, hsp, hge2, hlen_q, htop, hvs_le, hfy, hrx, hry, Ce.cell.step(n, top, two, ws, h, gs_rest, pg, U32.to_nat(most), Nil{}, vs, cs, bank, 1n, wy, InsE(ry, Cd.Ref.any{}, pc2, kc2), yl, yh, InsW0(Ma.Op.cell{}, ry, pc2, kc2), InsW1(ry, pc2, kc2), t5, m2, pc2, 4294967295, gs, xs, qs, most, t1, hvs_le, hsp, htop, hge2, hlen_q, state_inv.ws_fits31(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), hry, state_inv.inv5(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), at2p, +m3 => +ws3 => +lw =>
        (%Ex.number.k(n, 1) : S.Ins(m3, pc2, t7, 59, InsE(ry, Cd.Ref.any{}, pc2, kc2), _, yl, yh, InsW0(Ma.Op.cell{}, ry, pc2, kc2), InsW1(ry, pc2, kc2));
         decode.ins.one(Ma.Op.cell{}, ry, Cd.Word32.k{1}, t12, n, m3, pc2, kc2, fp, yl, yh, nay, hcomp_y,
           Ex.ref.match.low(ry, n, ws3, m2, m3, sp, top, bank, yl, yh, lw, hr2, hsp, rby_top, rmy2),
           Bl.block.same3(Con{i_ce, t12}, n, m2, m3, pc2, kc2, Bl.same3.low(ws3, m2, m3, lw), hb_ce)))), +m3 => +s3_23 => sa6_23 => +ws3 => +m4 => +lw =>
        +sa6_24 = Ce.same_above6.trans(m2, m3, m4, sa6_23, Ce.same_above6.low(ws3, m3, m4, lw))
        +s3_24 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m4, 3), Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Bl.same3.low(ws3, m3, m4, lw), s3_23)
        (%{(+at = U32.sub(kc_st, U32.add(pc2, 4)); +mx = Cd.Ref.mode(Cd.Ref.reg{8}, at); +a2 = U32.add(at, Cd.Mode.size(mx)); %Equal.sym(U32, De.Mode.e(Cd.Ref.mode(rx, a2)), 0, {\{Cd.Ref.local: _ => _ => {==}; \{Cd.Ref.const: _ => _ => _ => {==}; \{Cd.Ref.cell: _ => i => hf => K.ff({U32.from_nat(i) == 0 : U32}, hf); \{Cd.Ref.reg: _ => _ => {==}; \{Cd.Ref.any: _ => {==}; \{}}}}}} : @r2: Cd.Ref -> @hlv2: K.Yes(Cd.Ref.leaves(r2)) -> {De.Mode.e(Cd.Ref.mode(r2, a2)) == 0 : U32}}(rx, hlvx)) : {U32.or(0, U32.or(0, _)) == 0 : U32}; {==}) : {t11 == 0 : U32}} : S.Ins(m4, U32.add(pc2, 4), t7, 55, _, 0, Cd.Low8(h), t2, xl, xh);
         %Ex.number.k(n, 0) : S.Ins(m4, U32.add(pc2, 4), t7, 55, t11, _, Cd.Low8(h), t2, xl, xh);
         decode.ins.two(Ma.Op.store{}, Cd.Ref.reg{8}, rx, Cd.Word32.k{0}, t4, n, m4, U32.add(pc2, 4), kc_st, fp,
           Cd.Low8(h), t2, xl, xh, Unit{}, nax, hcomp_x,
           ref.match.same_above6(Cd.Ref.reg{8}, n, m2, m4, sp, top, bank, Cd.Low8(h), t2, {==}, hr2, hsp, Unit{}, sa6_24, hreg8_2),
           ref.match.same_above6(rx, n, m2, m4, sp, top, bank, xl, xh, hlvx, hr2, hsp, rbx_top, sa6_24, rmx2),
           Bl.block.same3(Con{i_st, t4}, n, m2, m4, U32.add(pc2, 4), kc_st, s3_24, hb_st))), m3 => s3_23 => ws3 => m4 => +lw =>
        decode.new(Nt.Cell.pair{Bk.Quan.Q0{}}, 2n, 2n, t, r, n, m2, m3, m4, ws3, U32.add(pc2, 8), kc_nw, fp, {==}, s3_23, lw, hb_nw))))

# 5d.2 Case 2: non-Q0 2-field ([x, y])
def step.cell.two.step2(+ct: Nt.Cell, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32,
  +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(x)), +s3_1: Bl.Same3(m, m1),
  +hsp: Fr.le.of2(cs),
  +hgt1: K.Yes(Nat.is_lt(1n, h)),
  +hlen: K.Yes(Nat.is_le(Nat.add(2n, h), Nat.mul(pg, Nt.Page.words()))),
  hheld: Re.Held(n, ct), +hnot_q0: K.Yes(Ce.Cell.not_q0(ct)),
  +hfl: Ce.FieldsFlagged(Cd.Cell.asks(ct), [wx, wy]),
  +hut_x: Li.Le(Te.next.of2(x, vs), top),
  +hrx : Re.Is(n, wx, xl, xh),
  +rmx1: Ex.RefMatch(Te.ref.of2(x, vs), n, m1, Fr.fp.of2(cs, top, bank), xl, xh),
  +rbx: Ex.RefBound(Te.ref.of2(x, vs), Te.next.of2(x, vs)),
  +nax: Ex.NotAny(Te.ref.of2(x, vs)),
  +hsi1: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m1, most),
  ne: Ex.NeedRes(y, Te.ok2.of2(x, vs), Te.next.of2(x, vs),
    Cd.Put(Ma.Op.cell_two{}, Te.ref.of2(x, vs), Te.ref.next(y, x, vs), 0n,
      Give.Const(ct, vs, r)),
    n, top, U32.from_nat(Nat.double(top)), Te.State.adr2(ws, h, gs_rest, pg, most), vs, cs, bank, wy, Ex.Exp.budget(y), Md.Steps(k1, c, most), m1, pc1, 4294967295, gs, xs, qs, most)) ->
  Step5(add.budget(x, y), n, top,
    Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
    Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, [wx, wy]), h, True{}}),
    cs, bank, r, c, m, 4294967295, gs, xs, qs, most):
  (+k2, (+m2, (+kc2, (+yl, (+yh, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (+hi2, (+hry, (+rmy2, (+rby, (+nay, (+hlvy, (_, (+hut_y, (+htr2, (+hb2, at2)))))))))))))))))))) = ne
  +t9 = Nt.Wd.is_data(wx)
  +t7 = Nt.Mem.put([wx, wy], ws, h)
  +t5 = Nt.Wd.is_data(wy)
  +t4 = Te.const.k(ct)
  +t2 = Cd.Const(Cd.Cell.asks(ct), 0)
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +rx = Cd.Exp.ref(x, True{}, t)
  +ry = Cd.Exp.ref(y, ok2, u)
  +gnew = Cd.Give(Ma.Op.new{}, t2, t4, t, r)
  +t6 = Ex.Out.xs(gnew)
  +r_c2 = Cd.Put(Ma.Op.cell_two{}, rx, ry, 0n, gnew)
  +pc2 = Ex.JumpTarget(pc1, Cd.Out.count(Cd.Exp.need(y, ok2, u, r_c2)), Cd.Out.count(r_c2))
  +i_c2 : Cd.Instr = Cd.Instr{Ma.Op.cell_two{}, rx, ry, 0, Cd.Word32.k{0}}
  +i_nw : Cd.Instr = Cd.Instr{Ma.Op.new{}, t2, t4, 0, Cd.Word32.k{U32.from_nat(t)}}
  +hb_c2 : Bl.Block(Con{i_c2, t6}, n, m2, pc2, kc2) = (%Ex.out.xs.ins(gnew, i_c2) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +kc_nw = Bl.add.of2(kc2, rx, pc2, ry)
  +t8 = Cd.Ref.mode(t2, U32.sub(kc_nw, U32.add(pc2, 4)))
  +hb_nw = block.tail(Ma.Op.cell_two{}, rx, ry, 0, Cd.Word32.k{0}, t6, n, m2, pc2, kc2, hb_c2)
  +e_nw = Equal.trans(List<&2, Cd.Instr>, t6, Ex.Out.xs(Cd.Put(Ma.Op.new{}, t2, t4, t, r)),
    Con{i_nw, Ex.Out.xs(r)}, Ex.out.xs.uses(Cd.Put(Ma.Op.new{}, t2, t4, t, r), t), Ex.out.xs.ins(r, i_nw))
  +kc_r = U32.add(kc_nw, Bl.Mode.consts(t8, Cd.Ref.mode(t4, U32.add(U32.sub(kc_nw, U32.add(pc2, 4)), Cd.Mode.size(t8)))))
  +hbr2 = block.tail(Ma.Op.new{}, t2, t4, 0, Cd.Word32.k{U32.from_nat(t)}, Ex.Out.xs(r), n, m2, U32.add(pc2, 4), kc_nw, (%e_nw : Bl.Block(_, n, m2, U32.add(pc2, 4), kc_nw); hb_nw))
  +hsi2 = state_inv.of_exp(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, vs, cs, bank, m1, m2, most, sm2, hi2, hsi1)
  +t1 = state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2)
  +hr2 = Ct.inv.room(n, top, two, Te.State.adr2(ws, h, gs_rest, pg, most), vs, cs, bank, m2, hi2)
  +ht_gnew = K.p2.fst(Li.Le(1n+t, Ex.Out.top(gnew)), Ex.le.top(r, gnew), out.top.give.ge(Ma.Op.new{}, t2, t4, t, r))
  +hvs_top : Li.Le(1n+t, top) = K.le.trans(1n+t, Ex.Out.top(gnew), top, ht_gnew, (%Ex.out.top.ins(gnew, i_c2) : Li.Le(_, top); htr2))
  +rmx2 = Ex.ref.match.keep_below(rx, n, m1, m2, fp, u, xl, xh, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rbx, rmx1)
  +rbx_top = ref_bound.mono(rx, u, top, hut_x, rbx)
  +rby_top = ref_bound.mono(ry, Cd.Exp.next(y, ok2, u), top, hut_y, rby)
  +hcomp = Ex.compat.ok2(ok2, rx, ry, n, m2, fp, xl, xh, yl, yh, {==}, hlvy, rmx2, rmy2)
  +k12 = Nat.add(k1, k2)
  +t3 = Md.Steps(k12, c, most)
  +s3_12 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
  +at2p : Aw.At(t3, m2, pc2, U32.from_nat(fp), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, 4294967295, gs, xs, qs) =
    (%Equal.sym(Md.Cfg, t3, Md.Steps.of3(k2, k1, c, most), Hs.steps.add(k1, k2, c, most)) : Aw.At(_, m2, pc2, U32.from_nat(fp), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, 4294967295, gs, xs, qs); at2)
  +hge2 = K.lt.le(1n, h, hgt1)
  +hlen_q : Li.Le(2n+h, Q.times2(13n, pg)) = (%Dou.mul.times2(13n, pg) : Li.Le(2n+h, _); hlen)
  +htop = Li.le([t, top], [Li.f.P()], Li.C{1n}, Li.V{1n}, (hvs_top, {==}))
  +hvs_le = Li.le([t, top], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hvs_top, {==}))
  +asks = Cd.Cell.asks(ct)
  +hasks = Ce.cell.asks.cases(ct)
  +fbit1 = Ce.fields.fbit.head(U32.is_eq(asks, 16), wx, [wy], n, xl, xh, hfl, hrx)
  +hfl1 = Ce.fields.fl.tail(U32.is_eq(asks, 16), wx, [wy], hfl)
  +fbit2 = Ce.fields.fbit.head(U32.is_eq(asks, 16), wy, Nil{}, n, yl, yh, hfl1, hry)
  +hacc1 = Ce.fields.acc.step(asks, 4294967295, xh, True{}, t9, Ce.cell.asks.acc0(ct), fbit1, hasks)
  +hacc12 : Ce.FieldsAcc(asks, U32.and(4294967295, U32.and(xh, yh)), Bool.and(True{}, Nt.Wd.all_data([wx, wy]))) =
    (%Equal.sym(Bool, Bool.and(t5, True{}), t5, K.and.t(t5)) : Ce.FieldsAcc(asks, U32.and(4294967295, U32.and(xh, yh)), Bool.and(t9, _));
     %Lo1.u32.and.assoc(4294967295, xh, yh) : Ce.FieldsAcc(asks, _, Bool.and(t9, t5));
     Ce.fields.acc.step(asks, U32.and(4294967295, xh), yh, t9, t5, hacc1, fbit2, hasks))
  +st_c2 = Ce.cell.step.drop(n, top, two, Nt.State{t7, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}}, vs, cs, bank,
    t3, m2, U32.add(pc2, 4), U32.and(4294967295, U32.and(xh, yh)), gs, xs, qs, most,
    K.Yes(N.fits(31n, List.length(&2, Nt.Wd, t7))),
    Ce.cell_two.step(n, top, two, ws, h, gs_rest, pg, U32.to_nat(most), Nil{}, vs, cs, bank, 0n, wx, InsE(rx, ry, pc2, kc2), xl, xh, wy, yl, yh,
      t3, m2, pc2, 4294967295, gs, xs, qs, most,
      t1,
      hvs_le, hsp, htop, hge2, hlen_q, state_inv.ws_fits31(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2),
      hrx, hry, state_inv.inv5(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), at2p,
      +m3 => +ws3 => +lw =>
        (%Ex.number.k(n, 0) : S.Ins(m3, pc2, U32.from_nat(fp), 60, InsE(rx, ry, pc2, kc2), _, xl, xh, yl, yh);
         decode.ins.two(Ma.Op.cell_two{}, rx, ry, Cd.Word32.k{0}, t6, n, m3, pc2, kc2, fp, xl, xh, yl, yh, nax, nay, hcomp,
           Ex.ref.match.low(rx, n, ws3, m2, m3, sp, top, bank, xl, xh, lw, hr2, hsp, rbx_top, rmx2),
           Ex.ref.match.low(ry, n, ws3, m2, m3, sp, top, bank, yl, yh, lw, hr2, hsp, rby_top, rmy2),
           Bl.block.same3(Con{i_c2, t6}, n, m2, m3, pc2, kc2, Bl.same3.low(ws3, m2, m3, lw), hb_c2)))))
  step5.of_cells(Nat.add(Ex.Exp.budget(x), Ex.Exp.budget(y)), 4n, add.budget(x, y),
    n, top, ws, t7, Con{Nt.Wd.adr{h}, gs_rest}, Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
    vs, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, [wx, wy]), h, True{}}),
    cs, bank, r, c, k12, m, m2, U32.add(U32.add(pc2, 4), 4), kc_r, 4294967295, gs, xs, qs, most,
    Li.le([Ex.Exp.budget(x), Ex.Exp.budget(y)], [], Li.P{Li.P{Li.V{0n}, Li.V{1n}}, Li.C{4n}}, Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.C{6n}}}, {==}),
    Li.le.sum(k1, Ex.Exp.budget(x), k2, Ex.Exp.budget(y), hk1, hk2), s3_12, mem.get.put.gt1([wx, wy], ws, h, hgt1),
    t1, hsi2, hbr2,
    Ce.cell.general.step.of(ct, [wx, wy], n, top, two, ws, h, gs_rest, pg, U32.to_nat(most), Nil{}, vs, cs, bank, 0,
      t3, m2, pc2, gs, xs, qs, most,
      t1,
      hvs_top, hsp, hlen_q, hheld, hnot_q0, (U32.and(4294967295, U32.and(xh, yh)), (hacc12, st_c2)),
      m3 => s3_23 => ws3 => m4 => +lw =>
        decode.new(ct, 2n, 2n, t, r, n, m2, m3, m4, ws3, U32.add(pc2, 4), kc_nw, fp, {==}, s3_23, lw, hb_nw)))

# 5d.3 Case 3: general Exps.need + Fields.put + Ma.Op.new (0, 1, or >= 3 fields)
def RefsOk(es: List<&2, Nt.Exp>, vals: List<&2, Nt.Wd>, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +t_loc: Nat, +top: Nat) -> Data:
  match es vals:
    case Nil{} Nil{}:
      Unit
    case Con{+e, er} Con{+w, wr}:
      +re = Cd.Exp.ref(e, False{}, t_loc)
      +u = Cd.Exp.next(e, False{}, t_loc)
      Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh =>
        K.P2(Re.Is(n, w, xl, xh),
          K.P2(Ex.RefMatch(re, n, m, fp, xl, xh),
            K.P2(Ex.RefBound(re, u),
              K.P2(Li.Le(u, top),
                K.P2(Ex.NotAny(re),
                  K.P2(K.Yes(Cd.Ref.leaves(re)),
                    RefsOk(er, wr, n, m, fp, u, top)))))))>>
    case _ _:
      Empty

def ExpsOk(es: List<&2, Nt.Exp>, +n: Re.Nums) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{e, rest}:
      K.P2(Ex.ExpOk(ScrubExp(e), n), ExpsOk(rest, n))

def FieldsRefsOk(es: List<&2, Nt.Exp>, +t_loc: Nat, +n: Re.Nums) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{+e, rest}:
      K.P2(RefWordsOk(Cd.Exp.ref(e, False{}, t_loc), n), FieldsRefsOk(rest, Cd.Exp.next(e, False{}, t_loc), n))

def fields.put.ok(es: List<&2, Nt.Exp>, +i: Nat, +t_loc: Nat, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Fields.put(es, i, t_loc, r)), n)) ->
  K.P2(FieldsRefsOk(es, t_loc, n), InstrWordsOk(Ex.Out.xs(r), n)):
  match es hi:
    case Nil{} h0:
      (Unit{}, h0)
    case Con{+x, Nil{}} h0:
      +rx = Cd.Exp.ref(x, False{}, t_loc)
      +ins0 : Cd.Instr = Cd.Instr{Ma.Op.cell{}, rx, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}
      +p = instr_words_ok.ins(r, ins0, n, h0)
      +hrx = K.p2.fst(RefWordsOk(rx, n), K.P2(RefWordsOk(Cd.Ref.any{}, n), Word32Ok(Cd.Word32.k{U32.from_nat(i)}, n)),
        K.p2.fst(InstrOk(ins0, n), InstrWordsOk(Ex.Out.xs(r), n), p))
      ((hrx, Unit{}), K.p2.snd(InstrOk(ins0, n), InstrWordsOk(Ex.Out.xs(r), n), p))
    case Con{+x, Con{+y, +rest}} h0:
      -t1 = Word32Ok(Cd.Word32.k{U32.from_nat(i)}, n)
      +u = Cd.Exp.next(x, False{}, t_loc)
      +v = Cd.Exp.next(y, False{}, u)
      +rx = Cd.Exp.ref(x, False{}, t_loc)
      +ry = Cd.Exp.ref(y, False{}, u)
      +rf = Cd.Fields.put(rest, 2n+i, v, r)
      +ins0 : Cd.Instr = Cd.Instr{Ma.Op.cell_two{}, rx, ry, 0, Cd.Word32.k{U32.from_nat(i)}}
      +p = instr_words_ok.ins(rf, ins0, n, h0)
      +hio = K.p2.fst(InstrOk(ins0, n), InstrWordsOk.xs(rf, n), p)
      +hrx = K.p2.fst(RefWordsOk(rx, n), K.P2(RefWordsOk(ry, n), t1), hio)
      +hry = K.p2.fst(RefWordsOk(ry, n), t1, K.p2.snd(RefWordsOk(rx, n), K.P2(RefWordsOk(ry, n), t1), hio))
      +pr = fields.put.ok(rest, 2n+i, v, r, n, K.p2.snd(InstrOk(ins0, n), InstrWordsOk.xs(rf, n), p))
      ((hrx, (hry, K.p2.fst(FieldsRefsOk(rest, v, n), InstrWordsOk(Ex.Out.xs(r), n), pr))),
       K.p2.snd(FieldsRefsOk(rest, v, n), InstrWordsOk(Ex.Out.xs(r), n), pr))

def exps.need.ok(es: List<&2, Nt.Exp>, +t_loc: Nat, +r: Cd.Out, +n: Re.Nums, +nv: Nat,
  +hb: Ln.Bools(Ex.Nums.ls(n)), +hv: K.Yes(Nt.Exp.all_valid(es, nv)),
  hi: InstrWordsOk(Ex.Out.xs(Cd.Exps.need(es, t_loc, r)), n),
  -R: Data,
  f: InstrWordsOk(Ex.Out.xs(r), n) -> K.P2(FieldsRefsOk(es, t_loc, n), R)) ->
  K.P2(ExpsOk(es, n), R):
  match es hv hi f:
    case Nil{} _ h0 f0:
      (Unit{}, K.p2.snd(Unit, R, f0(h0)))
    case Con{+e, +rest} hv0 h0 f0:
      -t2 = ExpsOk(rest, n)
      +hve = K.and.l(Nt.Exp.is_valid(e, nv), Nt.Exp.all_valid(rest, nv), hv0)
      +hvr = K.and.r(Nt.Exp.is_valid(e, nv), Nt.Exp.all_valid(rest, nv), hv0)
      +u = Cd.Exp.next(e, False{}, t_loc)
      +re = Cd.Exp.ref(e, False{}, t_loc)
      -t1 = RefWordsOk(re, n)
      +r1 = Cd.Exps.need(rest, u, r)
      +sc = scrub.need.ok(K.P2(t2, R), True{}, e, False{}, t_loc, r1, n, nv, hb, hve, h0,
        hi1 =>
          +sr = exps.need.ok(rest, u, r, n, nv, hb, hvr, hi1, K.P2(t1, R),
            hi2 =>
              +pf = f0(hi2)
              +hfr = K.p2.fst(FieldsRefsOk(es, t_loc, n), R, pf)
              (K.p2.snd(t1, FieldsRefsOk(rest, u, n), hfr),
               (K.p2.fst(t1, FieldsRefsOk(rest, u, n), hfr), K.p2.snd(FieldsRefsOk(es, t_loc, n), R, pf))))
          +hrest = K.p2.fst(t2, K.P2(t1, R), sr)
          +rpair = K.p2.snd(t2, K.P2(t1, R), sr)
          (K.p2.fst(t1, R, rpair), (hrest, K.p2.snd(t1, R, rpair))))
      +hoke = K.p2.fst(Ex.ExpOk(ScrubExp(e), n), K.P2(t2, R), sc)
      +rr = K.p2.snd(Ex.ExpOk(ScrubExp(e), n), K.P2(t2, R), sc)
      ((hoke, K.p2.fst(t2, R, rr)), K.p2.snd(t2, R, rr))

def ExpsNeedRes(es: List<&2, Nt.Exp>, vals: List<&2, Nt.Wd>, +t_loc: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +pc_end = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exps.need(es, t_loc, r)), Cd.Out.count(r))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, kc2 =>
    K.P2(L.Le(k, ExpsNeedBudget(es)),
      K.P2(Bl.Same3(m, m2),
        K.P2(Ex.SameMem(sp, top, bank, m, m2),
          K.P2(Ex.SameRegs(m, m2),
            K.P2(Ex.KeepBelow(t_loc, m, m2, fp),
              K.P2(StateInv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most),
                K.P2(Li.Le(Ex.Out.top(r), top),
                  K.P2(RefsOk(es, vals, n, m2, fp, t_loc, top),
                    K.P2(Bl.Block(Ex.Out.xs(r), n, m2, pc_end, kc2),
                      Aw.At(Md.Steps(k, c, most), m2, pc_end, U32.from_nat(fp), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs))))))))))>>>

def exps.need.all(es: List<&2, Nt.Exp>, vals: List<&2, Nt.Wd>, +t_loc: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t_loc), +ht_top: Li.Le(t_loc, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exps.need(es, t_loc, r)), top),
  +hsp: Fr.le.of2(cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: K.Yes(Nt.Exp.all_valid(es, nv)),
  +hok: ExpsOk(es, n),
  +hev: ExpsEval(es, vals, vs, ws, gs_r, pg),
  +hsi: StateInv.of2(n, top, ws, gs_r, pg, most, vs, cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Exps.need(es, t_loc, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  ExpsNeedRes(es, vals, t_loc, r, n, top, ws, gs_r, pg, vs, cs, bank, c, m, pc, acc, gs, xs, qs, most):
  match es vals htop_o hv hok hev hb:
    case Nil{} Nil{} hto _ _ _ hb0:
      +t1 = Cd.Out.count(r)
      +sp = List.length(&2, Fr.Saved, cs)
      +fp = Fr.Fp(sp, top, bank)
      +two = U32.from_nat(Nat.double(top))
      (0n, (m, (kc, ({==}, ({==}, (Ex.same_mem.refl(sp, top, bank, m), (Ex.same_regs.refl(m), (Ex.keep.refl(t_loc, m, fp),
        (hsi, (hto, (Unit{},
          ((%Equal.sym(U32, Ex.JumpTarget(pc, t1, t1), pc, Ex.jump.refl(pc, t1)) : Bl.Block(Ex.Out.xs(r), n, m, _, kc); hb0),
           (%Equal.sym(U32, Ex.JumpTarget(pc, t1, t1), pc, Ex.jump.refl(pc, t1)) : Aw.At(c, m, _, U32.from_nat(fp), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs); at)))))))))))))
    case Con{+e, +er} Con{+w, +wr} hto hv0 Tuple{hoke, hokr} Tuple{ev, hevr} hb0:
      -t2 = ExpsNeedRes(Con{e, er}, Con{w, wr}, t_loc, r, n, top, ws, gs_r, pg, vs, cs, bank, c, m, pc, acc, gs, xs, qs, most)
      +two = U32.from_nat(Nat.double(top))
      +u = Cd.Exp.next(e, False{}, t_loc)
      +hve = K.and.l(Nt.Exp.is_valid(e, nv), Nt.Exp.all_valid(er, nv), hv0)
      +hvr = K.and.r(Nt.Exp.is_valid(e, nv), Nt.Exp.all_valid(er, nv), hv0)
      {\{Tuple: +k12 => \{Tuple: +m12 => \{Tuple: kc12 => \{Tuple: +xl => \{Tuple: +xh => \{Tuple: hk1 => \{Tuple: s3_1 => \{Tuple: +sm1 => \{Tuple: sr1 => \{Tuple: kb1 => \{Tuple: hi1 => \{Tuple: rw => \{Tuple: rmx1 => \{Tuple: +rbx => \{Tuple: nax => \{Tuple: hlvx => \{Tuple: +htu2 => \{Tuple: +hut2 => \{Tuple: htr12 => \{Tuple: hb12 => at12 => (+two3 = U32.from_nat(Nat.double(top)); +u3 = Cd.Exp.next(e, False{}, t_loc); +r1 = Cd.Exps.need(er, u3, r); +pc12 = Ex.JumpTarget.need(pc, e, t_loc, r1); +hsi12 = state_inv.of_exp(n, top, two3, ws, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m12, most, sm1, hi1, hsi); {\{Tuple: +k2 => \{Tuple: +m2 => \{Tuple: +kc2 => \{Tuple: hk2 => \{Tuple: s3_2 => \{Tuple: +sm2 => \{Tuple: +sr2 => \{Tuple: +kb2 => \{Tuple: hsi2 => \{Tuple: htr2 => \{Tuple: hro2 => \{Tuple: hb2 => at2 => (+sp2 = List.length(&2, Fr.Saved, cs); +fp2 = Fr.Fp(sp2, top, bank); +two2 = U32.from_nat(Nat.double(top)); +u2 = Cd.Exp.next(e, False{}, t_loc); +r12 = Cd.Exps.need(er, u2, r); +t4 = Cd.Out.count(Te2.need.of2(e, t_loc, r12)); -t3 = Ex.JumpTarget.count(pc12, r12, r); +pc_end = Ex.JumpTarget(pc, t4, Cd.Out.count(r)); +epc_end : {t3 == pc_end : U32} = Equal.trans(U32, t3, Ex.JumpTarget(Ex.JumpTarget.need(pc, e, t_loc, r12), Cd.Out.count(r12), Cd.Out.count(r)), pc_end, Equal.cong(U32, U32, p0 => Ex.JumpTarget.count(p0, r12, r), pc12, Ex.JumpTarget.need(pc, e, t_loc, r12), {==}), Ex.jump.trans(pc, t4, Cd.Out.count(r12), Cd.Out.count(r))); +rmx2 = Ex.ref.match.keep_below(Cd.Exp.ref(e, False{}, t_loc), n, m12, m2, fp2, u2, xl, xh, Ex.same_mem.s1(sp2, top, bank, m12, m2, sm2), sr2, kb2, rbx, rmx1); (Nat.add(k12, k2), (m2, (kc2, (Li.le.sum(k12, Ex.Exp.budget(e), k2, ExpsNeedBudget(er), hk1, hk2), (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m12, 3), Mm.Buffers.at(m, 3), s3_2, s3_1), (Ex.same_mem.trans(sp2, top, bank, m, m12, m2, sm1, sm2), (Ex.same_regs.trans(m, m12, m2, sr1, sr2), (Ex.keep.below.trans(t_loc, m, m12, m2, fp2, kb1, Ex.keep.below.mono(t_loc, u2, m12, m2, fp2, htu2, kb2)), (hsi2, (htr2, ((xl, (xh, (rw, (rmx2, (rbx, (hut2, (nax, (hlvx, hro2)))))))), ((%epc_end : Bl.Block(Ex.Out.xs(r), n, m2, _, kc2); hb2), (%epc_end : Aw.At(Md.Steps.of2(k12, k2, c, most), m2, _, U32.from_nat(fp2), Fr.of4.of2(sp2, top, bank), U32.from_nat(sp2), two2, acc, gs, xs, qs); %Equal.sym(Md.Cfg, Md.Steps.of2(k12, k2, c, most), Md.Steps.of3(k2, k12, c, most), Hs.steps.add(k12, k2, c, most)) : Aw.At(_, m2, t3, U32.from_nat(fp2), Fr.of4.of2(sp2, top, bank), U32.from_nat(sp2), two2, acc, gs, xs, qs); at2)))))))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @res22: ExpsNeedRes(er, wr, Cd.Exp.next(e, False{}, t_loc), r, n, top, ws, gs_r, pg, vs, cs, bank, Md.Steps(k12, c, most), m12, pc12, acc, gs, xs, qs, most) -> t2}(exps.need.all(er, wr, u, r, n, top, ws, gs_r, pg, vs, cs, bank, Md.Steps(k12, c, most), m12, pc12, kc12, acc, gs, xs, qs, most, nv, K.le.trans(List.length(&2, Nt.Wd, vs), t_loc, u, hvs_t, htu2), hut2, htr12, hsp, hbool, hu, hvr, hokr, hevr, hsi12, hb12, at12))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @ne2: Ex.NeedRes(e, False{}, t_loc, Cd.Exps.need(er, Cd.Exp.next(e, False{}, t_loc), r), n, top, U32.from_nat(Nat.double(top)), Te.of2.of2(ws, gs_r, pg, most), vs, cs, bank, w, Ex.Exp.budget(e), c, m, pc, acc, gs, xs, qs, most) -> t2}(exp.need.of_code(e, False{}, t_loc, Cd.Exps.need(er, u, r), n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, w, c, m, pc, kc, acc, gs, xs, qs, most, nv, gs8.of2(n, top, two, ws, gs_r, pg, most, vs, cs, bank, m, hsi), hvs_t, ht_top, hto, hsp, hbool, hu, hve, hoke, ev, state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb0, at))
    case Nil{} Con{_, _} _ _ _ hf _:
      Empty.absurd(ExpsNeedRes(es, vals, t_loc, r, n, top, ws, gs_r, pg, vs, cs, bank, c, m, pc, acc, gs, xs, qs, most), hf)
    case Con{_, _} Nil{} _ _ _ hf _:
      Empty.absurd(ExpsNeedRes(es, vals, t_loc, r, n, top, ws, gs_r, pg, vs, cs, bank, c, m, pc, acc, gs, xs, qs, most), hf)

def fields.ins.build(es: List<&2, Nt.Exp>, vals: List<&2, Nt.Wd>, +i: Nat, +t_loc: Nat, +r: Cd.Out,
  +n: Re.Nums, +m0: Mm.Buffers, +pc: U32, +kc: U32, +sp: Nat, +top: Nat, +bank: Bool,
  +hr0: Fr.Room(m0, top), +hsp: Li.Le(1n+sp, 16n),
  hro: RefsOk(es, vals, n, m0, Fr.Fp(sp, top, bank), t_loc, top),
  hb: Bl.Block(Ex.Out.xs(Cd.Fields.put(es, i, t_loc, r)), n, m0, pc, kc)) ->
  Sigma<&2, &1, U32, kc_end =>
    Ce.P2T(Bl.Block(Ex.Out.xs(r), n, m0, U32.add(pc, Ce.shln.of2(vals)), kc_end),
      Ce.FieldsIns(vals, n, m0, pc, Fr.of6.of2(sp, top, bank), i))>:
  match es vals hro hb:
    case Nil{} Nil{} _ hb0:
      (kc, ((%Equal.sym(U32, U32.add(pc, 0), pc, Zhalf.u32.add.zero(pc)) : Bl.Block(Ex.Out.xs(r), n, m0, _, kc); hb0), Unit{}))
    case Con{+e, Nil{}} Con{_, Nil{}} Tuple{+xl, Tuple{+xh, Tuple{hr, Tuple{+rm, Tuple{+rb, Tuple{+hut, Tuple{+na, Tuple{+hlv, _}}}}}}}} hb0:
      +fp = Fr.Fp(sp, top, bank)
      +re = Cd.Exp.ref(e, False{}, t_loc)
      +ins0 : Cd.Instr = Cd.Instr{Ma.Op.cell{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}
      +hb1 : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m0, pc, kc) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m0, pc, kc); hb0)
      +kc2 = add.mode(kc, re, pc)
      +hbr = block.tail(Ma.Op.cell{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}, Ex.Out.xs(r), n, m0, pc, kc, hb1)
      +rb_top = ref_bound.mono(re, Cd.Exp.next(e, False{}, t_loc), top, hut, rb)
      +hcomp = Ex.compat.any.r(re, n, m0, fp, xl, xh, rm)
      (kc2,
        (hbr,
         (InsE(re, Cd.Ref.any{}, pc, kc), (xl, (xh, (InsW0(Ma.Op.cell{}, re, pc, kc), (InsW1(re, pc, kc), (hr,
           +m1 => s3_01 => sa6_01 => +ws1 => +m2 => +lw =>
             +s3_02 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m0, 3), Bl.same3.low(ws1, m1, m2, lw), s3_01)
             +sa6_02 = Ce.same_above6.trans(m0, m1, m2, sa6_01, Ce.same_above6.low(ws1, m1, m2, lw))
             (%Ex.number.k(n, U32.from_nat(i)) : S.Ins(m2, pc, U32.from_nat(fp), 59, InsE(re, Cd.Ref.any{}, pc, kc), _, xl, xh, InsW0(Ma.Op.cell{}, re, pc, kc), InsW1(re, pc, kc));
              decode.ins.one(Ma.Op.cell{}, re, Cd.Word32.k{U32.from_nat(i)}, Ex.Out.xs(r), n, m2, pc, kc, fp, xl, xh, na, hcomp,
                ref.match.same_above6(re, n, m0, m2, sp, top, bank, xl, xh, hlv, hr0, hsp, rb_top, sa6_02, rm),
                Bl.block.same3(Con{ins0, Ex.Out.xs(r)}, n, m0, m2, pc, kc, s3_02, hb1)))))))))))
    case Con{+e1, Con{+e2, +er}} Con{+w1, Con{+w2, +wr}} Tuple{+l1, Tuple{+h1, Tuple{hr1, Tuple{+rm1, Tuple{+rb1, Tuple{+hut1, Tuple{+na1, Tuple{+hlv1, Tuple{+l2, Tuple{+h2, Tuple{hr2, Tuple{+rm2, Tuple{+rb2, Tuple{+hut2, Tuple{+na2, Tuple{+hlv2, hro_r}}}}}}}}}}}}}}}} hb0:
      +t1: Cd.Word32 = Cd.Word32.k{U32.from_nat(i)}
      +u = Cd.Exp.next(e1, False{}, t_loc)
      +v = Cd.Exp.next(e2, False{}, u)
      +r1 = Cd.Exp.ref(e1, False{}, t_loc)
      +r2 = Cd.Exp.ref(e2, False{}, u)
      +rf = Cd.Fields.put(er, 2n+i, v, r)
      +ins0 : Cd.Instr = Cd.Instr{Ma.Op.cell_two{}, r1, r2, 0, t1}
      +hb1 : Bl.Block(Con{ins0, Ex.Out.xs(rf)}, n, m0, pc, kc) = (%Ex.out.xs.ins(rf, ins0) : Bl.Block(_, n, m0, pc, kc); hb0)
      +kc2 = Bl.add.of2(kc, r1, pc, r2)
      +hbr = block.tail(Ma.Op.cell_two{}, r1, r2, 0, t1, Ex.Out.xs(rf), n, m0, pc, kc, hb1)
      {\{Tuple: +kc_end2 => \{Tuple: hbr_end => fi_rest => (+fp2 = Fr.Fp(sp, top, bank); +u2 = Cd.Exp.next(e1, False{}, t_loc); +v2 = Cd.Exp.next(e2, False{}, u2); +r12 = Cd.Exp.ref(e1, False{}, t_loc); +r22 = Cd.Exp.ref(e2, False{}, u2); +rf2 = Cd.Fields.put(er, 2n+i, v2, r); +ins02 : Cd.Instr = Cd.Instr{Ma.Op.cell_two{}, r12, r22, 0, t1}; +hcomp2 = Ex.compat.leaves.l(r12, r22, n, m0, fp2, l2, h2, hlv1, rm2); (kc_end2, ((%Ce.u32.add.mul4(pc, Ce.FieldsSteps(wr)) : Bl.Block(Ex.Out.xs(r), n, m0, _, kc_end2); hbr_end), (InsE(r12, r22, pc, kc), (l1, (h1, (l2, (h2, (hr1, (hr2, (+m12 => s3_012 => sa6_012 => +ws12 => +m22 => +lw2 => (+s3_022 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m22, 3), Mm.Buffers.at(m12, 3), Mm.Buffers.at(m0, 3), Bl.same3.low(ws12, m12, m22, lw2), s3_012); +sa6_022 = Ce.same_above6.trans(m0, m12, m22, sa6_012, Ce.same_above6.low(ws12, m12, m22, lw2)); (%Ex.number.k(n, U32.from_nat(i)) : S.Ins(m22, pc, U32.from_nat(fp2), 60, InsE(r12, r22, pc, kc), _, l1, h1, l2, h2); decode.ins.two(Ma.Op.cell_two{}, r12, r22, t1, Ex.Out.xs(rf2), n, m22, pc, kc, fp2, l1, h1, l2, h2, na1, na2, hcomp2, ref.match.same_above6(r12, n, m0, m22, sp, top, bank, l1, h1, hlv1, hr0, hsp, ref_bound.mono(r1, u, top, hut1, rb1), sa6_022, rm1), ref.match.same_above6(r22, n, m0, m22, sp, top, bank, l2, h2, hlv2, hr0, hsp, ref_bound.mono(r2, v, top, hut2, rb2), sa6_022, rm2), Bl.block.same3(Con{ins02, Ex.Out.xs(rf2)}, n, m0, m22, pc, kc, s3_022, hb1)))), fi_rest))))))))))); \{}}; \{}} : @rec2: Sigma<&2, &1, U32, kc_end3 => Ce.P2T(Bl.Block(Ex.Out.xs(r), n, m0, U32.add(U32.add(pc, 4), Ce.shln.of2(wr)), kc_end3), Ce.FieldsIns(wr, n, m0, U32.add(pc, 4), Fr.of6.of2(sp, top, bank), 2n+i))> -> Sigma<&2, &1, U32, kc_end3 => Ce.P2T(Bl.Block(Ex.Out.xs(r), n, m0, U32.add(pc, U32.shln(U32.from_nat(1n+Ce.FieldsSteps(wr)), 2n)), kc_end3), Ce.FieldsIns(Con{w1, Con{w2, wr}}, n, m0, pc, Fr.of6.of2(sp, top, bank), i))>}(fields.ins.build(er, wr, 2n+i, v, r, n, m0, U32.add(pc, 4), kc2, sp, top, bank, hr0, hsp, hro_r, hbr))
    case Nil{} Con{_, _} hf _:
      Empty.absurd(Sigma<&2, &1, U32, kc_end => Ce.P2T(Bl.Block(Ex.Out.xs(r), n, m0, U32.add(pc, Ce.shln.of2(vals)), kc_end), Ce.FieldsIns(vals, n, m0, pc, Fr.of6.of2(sp, top, bank), i))>, hf)
    case Con{_, _} Nil{} hf _:
      Empty.absurd(Sigma<&2, &1, U32, kc_end => Ce.P2T(Bl.Block(Ex.Out.xs(r), n, m0, U32.add(pc, Ce.shln.of2(vals)), kc_end), Ce.FieldsIns(vals, n, m0, pc, Fr.of6.of2(sp, top, bank), i))>, hf)
    case Con{_, Nil{}} Con{_, Con{_, _}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, hf}}}}}}}} _:
      Empty.absurd(Sigma<&2, &1, U32, kc_end => Ce.P2T(Bl.Block(Ex.Out.xs(r), n, m0, U32.add(pc, Ce.shln.of2(vals)), kc_end), Ce.FieldsIns(vals, n, m0, pc, Fr.of6.of2(sp, top, bank), i))>, hf)
    case Con{_, Con{_, _}} Con{_, Nil{}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, hf}}}}}}}} _:
      Empty.absurd(Sigma<&2, &1, U32, kc_end => Ce.P2T(Bl.Block(Ex.Out.xs(r), n, m0, U32.add(pc, Ce.shln.of2(vals)), kc_end), Ce.FieldsIns(vals, n, m0, pc, Fr.of6.of2(sp, top, bank), i))>, hf)

def step.cell.gen.of(+ct: Nt.Cell, +es: List<&2, Nt.Exp>, +vals: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +elen: {List.length(&2, Nt.Wd, vals) == List.length(&2, Nt.Exp, es) : Nat},
  +efs: {Ce.FieldsSteps(vals) == FieldsStepsExp(es) : Nat},
  +hsp: Fr.le.of2(cs),
  +hgt1: K.Yes(Nat.is_lt(1n, h)),
  +hlen: K.Yes(Te.is_le.words(vals, h, pg)),
  hheld: Re.Held(n, ct), +hnot_q0: K.Yes(Ce.Cell.not_q0(ct)),
  +hfl: Ce.FieldsFlagged(Cd.Cell.asks(ct), vals),
  en: ExpsNeedRes(es, vals, List.length(&2, Nt.Wd, vs),
    Cd.Fields.put(es, 0n, List.length(&2, Nt.Wd, vs),
      Give.new(ct, es, vs, r)),
    n, top, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, vs, cs, bank, c, m, pc, 4294967295, gs, xs, qs, most)) ->
  Step5(add.FieldsStepsExp(es), n, top,
    Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Te.add.of2(vals, h)}, gs_rest}, pg,
    Nt.Wds.snoc(vs, Te.ptr.is_data(ct, vals, h)),
    cs, bank, r, c, m, 4294967295, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+hk1, (+s3_1, (_, (_, (_, (+hsi1, (+ht_fp, (hro, (hb1, at1)))))))))))) = en
  +t5 = Nt.Wds.snoc(vs, Te.ptr.is_data(ct, vals, h))
  +t3 = Cd.Const(Cd.Cell.asks(ct), 0)
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +len_es = List.length(&2, Nt.Exp, es)
  +gnew = Cd.Give(Ma.Op.new{}, t3, Te.const.Low8(len_es, ct), t, r)
  +rf = Cd.Fields.put(es, 0n, t, gnew)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exps.need(es, t, rf)), Cd.Out.count(rf))
  +hr1 = Ct.inv.room(n, top, two, Te.State.adr2(ws, h, gs_rest, pg, most), vs, cs, bank, m1,
    state_inv.inv(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1))
  +ht_gnew = K.p2.fst(Li.Le(1n+t, Ex.Out.top(gnew)), Ex.le.top(r, gnew),
    out.top.give.ge(Ma.Op.new{}, t3, Te.const.Low8(len_es, ct), t, r))
  +hvs_top : Li.Le(1n+t, top) = K.le.trans(1n+t, Ex.Out.top(gnew), top, ht_gnew, (%out.top.fields_put.eq(es, 0n, t, gnew) : Li.Le(_, top); ht_fp))
  {\{Tuple: +kc_nw => \{Tuple: +hb_nw => fi => (+sp2 = List.length(&2, Fr.Saved, cs); +fp = Fr.Fp(sp2, top, bank); +two2 = U32.from_nat(Nat.double(top)); +t1 = state_inv.gs8(n, top, two2, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1); +t2 = List.length(&2, Nt.Wd, vs); +len_es2 = List.length(&2, Nt.Exp, es); +t4 = Te.const.Low8(len_es2, ct); +pc_nw = U32.add(pc1, Ce.shln.of2(vals)); +gnew2 = Cd.Give(Ma.Op.new{}, t3, t4, t2, r); +i_nw : Cd.Instr = Cd.Instr{Ma.Op.new{}, t3, t4, 0, Cd.Word32.k{U32.from_nat(t2)}}; +e_nw = Equal.trans(List<&2, Cd.Instr>, Ex.Out.xs(gnew2), Ex.Out.xs(Cd.Put(Ma.Op.new{}, t3, t4, t2, r)), Con{i_nw, Ex.Out.xs(r)}, Ex.out.xs.uses(Cd.Put(Ma.Op.new{}, t3, t4, t2, r), t2), Ex.out.xs.ins(r, i_nw)); +kc_r = U32.add(kc_nw, Bl.Mode.consts(Cd.Ref.mode(t3, U32.sub(kc_nw, pc_nw)), Cd.Ref.mode(t4, U32.add(U32.sub(kc_nw, pc_nw), Cd.Mode.size(Cd.Ref.mode(t3, U32.sub(kc_nw, pc_nw))))))); +hbr1 = block.tail(Ma.Op.new{}, t3, t4, 0, Cd.Word32.k{U32.from_nat(t2)}, Ex.Out.xs(r), n, m1, pc_nw, kc_nw, (%e_nw : Bl.Block(_, n, m1, pc_nw, kc_nw); hb_nw)); step5.of_cells(ExpsNeedBudget(es), Nat.add(Nat.double(Ce.FieldsSteps(vals)), 2n), add.FieldsStepsExp(es), n, top, ws, Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{h}, gs_rest}, Con{Nt.Wd.adr{Te.add.of2(vals, h)}, gs_rest}, pg, vs, t5, cs, bank, r, c, k1, m, m1, U32.add(pc_nw, 4), kc_r, 4294967295, gs, xs, qs, most, (%Equal.sym(Nat, Ce.FieldsSteps(vals), FieldsStepsExp(es), efs) : L.Le(Nat.add(ExpsNeedBudget(es), Nat.add(Nat.double(_), 2n)), add.FieldsStepsExp(es)); K.le.refl(add.FieldsStepsExp(es))), hk1, s3_1, mem.get.put.gt1(vals, ws, h, hgt1), t1, hsi1, hbr1, (+hge2 = K.lt.le(1n, h, hgt1); +hlen_q : Li.Le(Te.add.of2(vals, h), Q.times2(13n, pg)) = (%Dou.mul.times2(13n, pg) : Li.Le(Te.add.of2(vals, h), _); hlen); +htop = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.f.P()], Li.C{1n}, Li.V{1n}, (hvs_top, {==})); +hvs_le = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hvs_top, {==})); Ce.cell.general.step.of(ct, vals, n, top, two2, ws, h, gs_rest, pg, U32.to_nat(most), Nil{}, vs, cs, bank, 0, Md.Steps(k1, c, most), m1, pc1, gs, xs, qs, most, t1, hvs_top, hsp, hlen_q, hheld, hnot_q0, Ce.fields.put.step(vals, n, top, two2, ws, h, gs_rest, pg, U32.to_nat(most), Nil{}, vs, cs, bank, 0n, Cd.Cell.asks(ct), True{}, Md.Steps(k1, c, most), m1, pc1, 4294967295, gs, xs, qs, most, t1, hvs_le, hsp, htop, hge2, hlen_q, state_inv.ws_fits31(n, top, two2, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), Ce.cell.asks.cases(ct), Ce.cell.asks.acc0(ct), hfl, state_inv.inv5(n, top, two2, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), at1, fi), m2 => s3_12 => ws2 => m3 => lw => decode.new(ct, len_es2, List.length(&2, Nt.Wd, vals), t2, r, n, m1, m2, m3, ws2, pc_nw, kc_nw, fp, elen, s3_12, lw, hb_nw))))); \{}}; \{}} : @fb2: Sigma<&2, &1, U32, kc_nw2 => Ce.P2T(Bl.Block(Ex.Out.xs(Give.new(ct, es, vs, r)), n, m1, U32.add(pc1, Ce.shln.of2(vals)), kc_nw2), Ce.FieldsIns(vals, n, m1, pc1, Fr.of9.of2(cs, top, bank), 0n))> -> Step5(add.FieldsStepsExp(es), n, top, Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Te.add.of2(vals, h)}, gs_rest}, pg, t5, cs, bank, r, c, m, 4294967295, gs, xs, qs, most)}(fields.ins.build(es, vals, 0n, t, gnew, n, m1, pc1, kc1, sp, top, bank, hr1, hsp, hro, hb1))

def step.cell.gen(+ct: Nt.Cell, +es: List<&2, Nt.Exp>, +vals: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Mk.CellFieldsGen(es, List.length(&2, Nt.Wd, vs), Give.new(ct, es, vs, r))), top),
  +hsp: Fr.le.of2(cs),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: K.Yes(Nt.Exp.all_valid(es, nv)),
  +elen: {List.length(&2, Nt.Wd, vals) == List.length(&2, Nt.Exp, es) : Nat},
  +hev: ExpsEval(es, vals, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg),
  +hgt1: K.Yes(Nat.is_lt(1n, h)),
  +hlen: K.Yes(Te.is_le.words(vals, h, pg)),
  +hnot_q0: K.Yes(Ce.Cell.not_q0(ct)),
  +hfits: K.Yes(Te.fits.of3(ct, vals)),
  +hiw: InstrWordsOk(Ex.Out.xs(Mk.CellFieldsGen(es, List.length(&2, Nt.Wd, vs), Give.new(ct, es, vs, r))), n),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Mk.CellFieldsGen(es, List.length(&2, Nt.Wd, vs), Give.new(ct, es, vs, r))), n, m, pc, kc),
  at: Aw.At(c, m, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs)) ->
  K.P2(InstrWordsOk(Ex.Out.xs(r), n),
    Step5(add.FieldsStepsExp(es), n, top,
      Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Te.add.of2(vals, h)}, gs_rest}, pg,
      Nt.Wds.snoc(vs, Te.ptr.is_data(ct, vals, h)),
      cs, bank, r, c, m, 4294967295, gs, xs, qs, most)):
  +t = List.length(&2, Nt.Wd, vs)
  +len_es = List.length(&2, Nt.Exp, es)
  +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Te.const.Low8(len_es, ct), t, r)
  -t1 = InstrWordsOk.xs(gnew, n)
  +rf = Cd.Fields.put(es, 0n, t, gnew)
  +sc = exps.need.ok(es, t, rf, n, nv, hbool, hv, hiw, t1,
    hi_rf => fields.put.ok(es, 0n, t, gnew, n, hi_rf))
  +hoks = K.p2.fst(ExpsOk(es, n), t1, sc)
  +hiw_gn = K.p2.snd(ExpsOk(es, n), t1, sc)
  +gn_ok = gnew.ok(ct, len_es, t, r, n, hiw_gn)
  +hwk = K.p2.fst(Word32Ok(Te.high.of2(ct), n), InstrWordsOk(Ex.Out.xs(r), n), gn_ok)
  +hiw_r = K.p2.snd(Word32Ok(Te.high.of2(ct), n), InstrWordsOk(Ex.Out.xs(r), n), gn_ok)
  +hheld = cell.fits.held(ct, vals, n, hwk, hfits)
  +hfl = cell.fits.flagged(ct, vals, hnot_q0, hfits)
  +efs = fields_steps.eq(es, vals, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, hev)
  (hiw_r,
   step.cell.gen.of(ct, es, vals, n, top, ws, h, gs_rest, pg, vs, cs, bank, r, c, m, pc, gs, xs, qs, most,
     elen, efs, hsp, hgt1, hlen, hheld, hnot_q0, hfl,
     exps.need.all(es, vals, t, rf, n, top, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, vs, cs, bank, c, m, pc, kc, 4294967295, gs, xs, qs, most, nv,
       K.le.refl(t), hvs_top, htop_o, hsp, hbool, hu, hv, hoks, hev, hsi, hb, at)))

# LAW: Execute Nt.Ins.cell (Cell.put) for any cell kind and field list preserving StateInv in <= CellBudget(es) steps
def step.cell(+ct: Nt.Cell, es: List<&2, Nt.Exp>, vals: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Cell.put(ct, es, List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: K.Yes(Nt.Exp.all_valid(es, nv)),
  +elen: {List.length(&2, Nt.Wd, vals) == List.length(&2, Nt.Exp, es) : Nat},
  +hev: ExpsEval(es, vals, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg),
  +hgt1: K.Yes(Nat.is_lt(1n, h)),
  +hlen: K.Yes(Nat.is_le(Nat.add(List.length(&2, Nt.Wd, vals), h), Nat.mul(pg, Nt.Page.words()))),
  +hfits: K.Yes(Nt.Cell.fits(ct, List.length(&2, Nt.Wd, vals), vals)),
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Cell.put(ct, es, List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Cell.put(ct, es, List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs)) ->
  K.P2(InstrWordsOk(Ex.Out.xs(r), n),
    Step5(CellBudget(es), n, top,
      Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, vals), h)}, gs_rest}, pg,
      Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}),
      cs, bank, r, c, m, 4294967295, gs, xs, qs, most)):
  match es vals htop_o hv elen hev hlen hfits hiw hb:
    case Nil{} Nil{} hto hv0 el0 hev0 hl0 hf0 hiw0 hb0:
      +t = List.length(&2, Nt.Wd, vs)
      +gn = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(0n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
      +eq = Mk.cell_fields.eq.nil(ct, t, gn)
      step.cell.gen(ct, es, es, n, top, ws, h, gs_rest, pg, vs, cs, bank, r, c, m, pc, kc, gs, xs, qs, most, nv,
        hvs_top, (%eq : Li.Le(Ex.Out.top(_), top); hto), hsp, hbool, hu, hv0, el0, hev0, hgt1, hl0,
        cell.fits.not_q0(ct, es, {==}, hf0), hf0, (%eq : InstrWordsOk(Ex.Out.xs(_), n); hiw0), hsi, (%eq : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb0), at)
    case Con{+x, Nil{}} Con{+wx, Nil{}} hto hv0 el0 hev0 hl0 hf0 hiw0 hb0:
      +t = List.length(&2, Nt.Wd, vs)
      +gn = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(1n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
      +eq = Mk.cell_fields.eq.one(ct, x, t, gn)
      +ez : {Nat.add(Ex.Exp.budget(x), 0n) == Ex.Exp.budget(x) : Nat} = K.add.zero(Ex.Exp.budget(x))
      %ez :
        K.P2(InstrWordsOk(Ex.Out.xs(r), n), Step5(Nat.add(_, 4n), n, top, Nt.Mem.put([wx], ws, h), Con{Nt.Wd.adr{Nat.add(1n, h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, [wx]), h, True{}}), cs, bank, r, c, m, 4294967295, gs, xs, qs, most))
      step.cell.gen(ct, [x], [wx], n, top, ws, h, gs_rest, pg, vs, cs, bank, r, c, m, pc, kc, gs, xs, qs, most, nv,
        hvs_top, (%eq : Li.Le(Ex.Out.top(_), top); hto), hsp, hbool, hu, hv0, el0, hev0, hgt1, hl0,
        cell.fits.not_q0(ct, [wx], {==}, hf0), hf0, (%eq : InstrWordsOk(Ex.Out.xs(_), n); hiw0), hsi, (%eq : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb0), at)
    case Con{+x, Con{+y, Nil{}}} Con{+wx, Con{+wy, Nil{}}} +hto hv0 _ Tuple{+evx, Tuple{+evy, _}} +hl0 +hf0 +hiw0 hb0:
      +t = List.length(&2, Nt.Wd, vs)
      +gn = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
      +hvx = K.and.l(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid([y], nv), hv0)
      +hvy = K.and.l(Nt.Exp.is_valid(y, nv), True{}, K.and.r(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid([y], nv), hv0))
      {\{Inl: \{Tuple: +ect => +ecf => (+t5 = List.length(&2, Nt.Wd, vs); +gn_q0 = Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, t5, r); +hfits_q0 : K.Yes(Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q0{}}, 2n, [wx, wy])) = (%ect : K.Yes(Nt.Cell.fits(_, 2n, [wx, wy])); hf0); +htop_q0 : Li.Le(Ex.Out.top(Mk.CellFieldsQ0(x, y, t5, gn_q0)), top) = (%ect : Li.Le(Ex.Out.top(Mk.CellFieldsQ0(x, y, t5, Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(_), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(_, False{}, True{})}, t5, r))), top); %ecf : Li.Le(Ex.Out.top(_), top); hto); +hiw_q0 : InstrWordsOk(Ex.Out.xs(Mk.CellFieldsQ0(x, y, t5, gn_q0)), n) = (%ect : InstrWordsOk(Ex.Out.xs(Mk.CellFieldsQ0(x, y, t5, Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(_), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(_, False{}, True{})}, t5, r))), n); %ecf : InstrWordsOk(Ex.Out.xs(_), n); hiw0); +hb_q0 : Bl.Block(Ex.Out.xs(Mk.CellFieldsQ0(x, y, t5, gn_q0)), n, m, pc, kc) = (%ect : Bl.Block(Ex.Out.xs(Mk.CellFieldsQ0(x, y, t5, Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(_), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(_, False{}, True{})}, t5, r))), n, m, pc, kc); %ecf : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb0); %Equal.sym(Nt.Cell, ct, Nt.Cell.pair{Bk.Quan.Q0{}}, ect) : K.P2(InstrWordsOk(Ex.Out.xs(r), n), Step5(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top, Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{_, Nt.Cell.is_data(_, [wx, wy]), h, True{}}), cs, bank, r, c, m, 4294967295, gs, xs, qs, most)); (+two = U32.from_nat(Nat.double(top)); +t3 = List.length(&2, Nt.Wd, vs); +u = Cd.Exp.next(x, False{}, t3); +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, t3, r); +r1 = Cd.Exp.need(y, True{}, u, Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, t3), 0n, gnew))); +sc = {(+u2 = Cd.Exp.next(x, False{}, t3); +rx = Cd.Exp.ref(x, False{}, t3); +ry = Cd.Exp.ref(y, True{}, u2); +gnew2 = Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, t3, r); +i_st : Cd.Instr = Cd.Instr{Ma.Op.store{}, Cd.Ref.reg{8}, rx, 0, Cd.Word32.k{0}}; +r_st = Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, rx, 0n, gnew2); +i_ce : Cd.Instr = Cd.Instr{Ma.Op.cell{}, ry, Cd.Ref.any{}, 0, Cd.Word32.k{1}}; +r_ce = Cd.Put(Ma.Op.cell{}, ry, Cd.Ref.any{}, 1n, r_st); +r12 = Cd.Exp.need(y, True{}, u2, r_ce); scrub.need.ok(K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n)), True{}, x, False{}, t3, r12, n, nv, hbool, hvx, hiw_q0, hi1 => (+sy = scrub.need.ok(K.P2(RefWordsOk(rx, n), InstrWordsOk(Ex.Out.xs(r), n)), True{}, y, True{}, u2, r_ce, n, nv, hbool, hvy, hi1, hi2 => (+p_ce = instr_words_ok.ins(r_st, i_ce, n, hi2); +hry = K.p2.fst(RefWordsOk(ry, n), K.P2(RefWordsOk(Cd.Ref.any{}, n), Word32Ok(Cd.Word32.k{1}, n)), K.p2.fst(InstrOk(i_ce, n), InstrWordsOk(Ex.Out.xs(r_st), n), p_ce)); +p_st = instr_words_ok.ins(gnew2, i_st, n, K.p2.snd(InstrOk(i_ce, n), InstrWordsOk(Ex.Out.xs(r_st), n), p_ce)); +hio_st = K.p2.fst(InstrOk(i_st, n), InstrWordsOk(Ex.Out.xs(gnew2), n), p_st); +hrx = K.p2.fst(RefWordsOk(rx, n), Word32Ok(Cd.Word32.k{0}, n), K.p2.snd(RefWordsOk(Cd.Ref.reg{8}, n), K.P2(RefWordsOk(rx, n), Word32Ok(Cd.Word32.k{0}, n)), hio_st)); +hi_r = K.p2.snd(Word32Ok(Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{}), n), InstrWordsOk(Ex.Out.xs(r), n), gnew.ok(Nt.Cell.pair{Bk.Quan.Q0{}}, 2n, t3, r, n, K.p2.snd(InstrOk(i_st, n), InstrWordsOk(Ex.Out.xs(gnew2), n), p_st))); (hry, (hrx, hi_r)))); +hoky2 = K.p2.fst(Ex.ExpOk(ScrubExp(y), n), K.P2(RefWordsOk(rx, n), InstrWordsOk(Ex.Out.xs(r), n)), sy); +rest = K.p2.snd(Ex.ExpOk(ScrubExp(y), n), K.P2(RefWordsOk(rx, n), InstrWordsOk(Ex.Out.xs(r), n)), sy); (K.p2.fst(RefWordsOk(rx, n), InstrWordsOk(Ex.Out.xs(r), n), rest), (hoky2, K.p2.snd(RefWordsOk(rx, n), InstrWordsOk(Ex.Out.xs(r), n), rest)))))) : K.P2(Ex.ExpOk(ScrubExp(x), n), K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n)))}; +hokx = K.p2.fst(Ex.ExpOk(ScrubExp(x), n), K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n)), sc); +sc1 = K.p2.snd(Ex.ExpOk(ScrubExp(x), n), K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n)), sc); +hoky = K.p2.fst(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n), sc1); +hiw_r = K.p2.snd(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n), sc1); (hiw_r, {\{Tuple: +k1 => \{Tuple: +m1 => \{Tuple: kc1 => \{Tuple: xl => \{Tuple: xh => \{Tuple: hk1 => \{Tuple: s3_1 => \{Tuple: sm1 => \{Tuple: _ => \{Tuple: _ => \{Tuple: +hi12 => \{Tuple: hrx2 => \{Tuple: rmx1 => \{Tuple: rbx => \{Tuple: nax => \{Tuple: hlvx => \{Tuple: htu => \{Tuple: +hut_x => \{Tuple: htr1 => \{Tuple: hb1 => at1 => (+two2 = U32.from_nat(Nat.double(top)); +t2 = List.length(&2, Nt.Wd, vs); +u3 = Cd.Exp.next(x, False{}, t2); +gnew3 = Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, t2, r); +r_ce2 = Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u3), Cd.Ref.any{}, 1n, Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, t2), 0n, gnew3)); +r13 = Cd.Exp.need(y, True{}, u3, r_ce2); +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, False{}, t2, r13)), Cd.Out.count(r13)); +hsi1 = state_inv.of_exp(n, top, two2, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi12, hsi); step.cell.q0.step2(n, top, ws, h, gs_rest, pg, vs, cs, bank, x, y, wx, wy, xl, xh, r, c, k1, m, m1, pc1, gs, xs, qs, most, hk1, s3_1, hsp, hgt1, hl0, (+hf1 : K.Yes(Bool.and(Nt.Wd.is_flagged(wy), True{})) = Equal.trans(Bool, Bool.and(Nt.Wd.is_flagged(wy), True{}), Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q0{}}, 2n, [wx, wy]), True{}, Equal.sym(Bool, Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q0{}}, 2n, [wx, wy]), Bool.and(Nt.Wd.is_flagged(wy), True{}), cell.fits.q0.con(2n, wx, [wy])), hfits_q0); K.and.l(Nt.Wd.is_flagged(wy), True{}, hf1)), hut_x, hrx2, rmx1, rbx, nax, hlvx, hsi1, exp.need.of_code(y, True{}, u3, r_ce2, n, top, two2, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wy, Md.Steps(k1, c, most), m1, pc1, kc1, 4294967295, gs, xs, qs, most, nv, state_inv.gs8(n, top, two2, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), htu, hut_x, htr1, hsp, hbool, hu, hvy, hoky, evy, hi12, hb1, at1))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @nx2: Ex.NeedRes(x, False{}, List.length(&2, Nt.Wd, vs), Cd.Exp.need(y, True{}, Cd.Exp.next(x, False{}, List.length(&2, Nt.Wd, vs)), Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, Cd.Exp.next(x, False{}, List.length(&2, Nt.Wd, vs))), Cd.Ref.any{}, 1n, Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, List.length(&2, Nt.Wd, vs)), 0n, Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, List.length(&2, Nt.Wd, vs), r)))), n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, wx, Ex.Exp.budget(x), c, m, pc, 4294967295, gs, xs, qs, most) -> Step5(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top, Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, [wx, wy]), h, True{}}), cs, bank, r, c, m, 4294967295, gs, xs, qs, most)}(exp.need.of_code(x, False{}, t3, r1, n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wx, c, m, pc, kc, 4294967295, gs, xs, qs, most, nv, state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), K.le.refl(t3), hvs_top, htop_q0, hsp, hbool, hu, hvx, hokx, evx, state_inv.inv(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb_q0, at))))); \{}}; \{Inr: \{Tuple: +hnot_q0 => +ecf => (+t5 = List.length(&2, Nt.Wd, vs); +gn2 = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t5, r); +two3 = U32.from_nat(Nat.double(top)); +t4 = List.length(&2, Nt.Wd, vs); +u4 = Cd.Exp.next(x, True{}, t4); +ok2 = Cd.Exp.ok2(x, True{}, t4); +gnew4 = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t4, r); +r14 = Cd.Exp.need(y, ok2, u4, Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, t4), Cd.Exp.ref(y, ok2, u4), 0n, gnew4)); +sc2 = need.ok.two(x, True{}, t4, y, ok2, u4, Ma.Op.cell_two{}, 0, Cd.Word32.k{0}, gnew4, n, nv, hbool, hvx, hvy, (%ecf : InstrWordsOk(Ex.Out.xs(_), n); hiw0)); +hokx2 = K.p2.fst(Ex.ExpOk(ScrubExp(x), n), K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(gnew4), n)), sc2); +sc12 = K.p2.snd(Ex.ExpOk(ScrubExp(x), n), K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(gnew4), n)), sc2); +hoky3 = K.p2.fst(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(gnew4), n), sc12); +hiw_gn = K.p2.snd(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(gnew4), n), sc12); +gn_ok = gnew.ok(ct, 2n, t4, r, n, hiw_gn); +hwk = K.p2.fst(Word32Ok(Cd.Ptr.high(ct, False{}, True{}), n), InstrWordsOk(Ex.Out.xs(r), n), gn_ok); +hiw_r2 = K.p2.snd(Word32Ok(Cd.Ptr.high(ct, False{}, True{}), n), InstrWordsOk(Ex.Out.xs(r), n), gn_ok); +hheld = cell.fits.held(ct, [wx, wy], n, hwk, hf0); +hfl = cell.fits.flagged(ct, [wx, wy], hnot_q0, hf0); (hiw_r2, {\{Tuple: +k12 => \{Tuple: +m12 => \{Tuple: kc12 => \{Tuple: xl2 => \{Tuple: xh2 => \{Tuple: hk12 => \{Tuple: s3_12 => \{Tuple: sm12 => \{Tuple: _ => \{Tuple: _ => \{Tuple: +hi13 => \{Tuple: hrx3 => \{Tuple: rmx12 => \{Tuple: rbx2 => \{Tuple: nax2 => \{Tuple: _ => \{Tuple: htu2 => \{Tuple: +hut_x2 => \{Tuple: htr12 => \{Tuple: hb12 => at12 => (+two22 = U32.from_nat(Nat.double(top)); +t22 = List.length(&2, Nt.Wd, vs); +u22 = Cd.Exp.next(x, True{}, t22); +ok22 = Cd.Exp.ok2(x, True{}, t22); +gnew22 = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t22, r); +r_c2 = Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, t22), Cd.Exp.ref(y, ok22, u22), 0n, gnew22); +r122 = Cd.Exp.need(y, ok22, u22, r_c2); +pc12 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, True{}, t22, r122)), Cd.Out.count(r122)); +hsi12 = state_inv.of_exp(n, top, two22, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, vs, cs, bank, m, m12, most, sm12, hi13, hsi); step.cell.two.step2(ct, n, top, ws, h, gs_rest, pg, vs, cs, bank, x, y, wx, wy, xl2, xh2, r, c, k12, m, m12, pc12, gs, xs, qs, most, hk12, s3_12, hsp, hgt1, hl0, hheld, hnot_q0, hfl, hut_x2, hrx3, rmx12, rbx2, nax2, hsi12, exp.need.of_code(y, ok22, u22, r_c2, n, top, two22, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wy, Md.Steps(k12, c, most), m12, pc12, kc12, 4294967295, gs, xs, qs, most, nv, state_inv.gs8(n, top, two22, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m12, most, hsi12), htu2, hut_x2, htr12, hsp, hbool, hu, hvy, hoky3, evy, hi13, hb12, at12))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @nx22: Ex.NeedRes(x, True{}, List.length(&2, Nt.Wd, vs), Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs))), 0n, Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, List.length(&2, Nt.Wd, vs), r))), n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, wx, Ex.Exp.budget(x), c, m, pc, 4294967295, gs, xs, qs, most) -> Step5(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top, Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, [wx, wy]), h, True{}}), cs, bank, r, c, m, 4294967295, gs, xs, qs, most)}(exp.need.of_code(x, True{}, t4, r14, n, top, two3, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wx, c, m, pc, kc, 4294967295, gs, xs, qs, most, nv, state_inv.gs8(n, top, two3, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), K.le.refl(t4), hvs_top, (%ecf : Li.Le(Ex.Out.top(_), top); hto), hsp, hbool, hu, hvx, hokx2, evx, state_inv.inv(n, top, two3, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), (%ecf : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb0), at)))); \{}}; \{}}} : @sw2: Either<&2, &1, K.P2({ct == Nt.Cell.pair{Bk.Quan.Q0{}} : Nt.Cell}, {Cd.Cell.fields(ct, [x, y], List.length(&2, Nt.Wd, vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, List.length(&2, Nt.Wd, vs), r)) == Mk.CellFieldsQ0(x, y, List.length(&2, Nt.Wd, vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, List.length(&2, Nt.Wd, vs), r)) : Cd.Out}), K.P2(K.Yes(Ce.Cell.not_q0(ct)), {Cd.Cell.fields(ct, [x, y], List.length(&2, Nt.Wd, vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, List.length(&2, Nt.Wd, vs), r)) == Mk.CellFieldsTwo(x, y, List.length(&2, Nt.Wd, vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, List.length(&2, Nt.Wd, vs), r)) : Cd.Out})> -> K.P2(InstrWordsOk(Ex.Out.xs(r), n), Step5(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top, Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, [wx, wy]), h, True{}}), cs, bank, r, c, m, 4294967295, gs, xs, qs, most))}({\{Nt.Cell.ctor: _ => _ => Inr{({==}, {==})}; \{Nt.Cell.pair: \{Bk.Quan.Q0: Inl{({==}, {==})}; \{Bk.Quan.Q1: Inr{({==}, {==})}; \{Bk.Quan.Q2: Inr{({==}, {==})}; \{}}}}; \{Nt.Cell.con: Inr{({==}, {==})}; \{Nt.Cell.fun: Inr{({==}, {==})}; \{Nt.Cell.exp: Inr{({==}, {==})}; \{Nt.Cell.frame: Inr{({==}, {==})}; \{}}}}}}} : @ct2: Nt.Cell -> Either<&2, &1, K.P2({ct2 == Nt.Cell.pair{Bk.Quan.Q0{}} : Nt.Cell}, {Cd.Cell.fields(ct2, [x, y], t, gn) == Mk.CellFieldsQ0(x, y, t, gn) : Cd.Out}), K.P2(K.Yes(Ce.Cell.not_q0(ct2)), {Cd.Cell.fields(ct2, [x, y], t, gn) == Mk.CellFieldsTwo(x, y, t, gn) : Cd.Out})>}(ct))
    case Con{+x, Con{+y, Con{+z, +er}}} Con{+wx, Con{+wy, Con{+wz, +vr}}} hto hv0 el0 hev0 hl0 hf0 hiw0 hb0:
      +t = List.length(&2, Nt.Wd, vs)
      +es0 : List<&2, Nt.Exp> = es
      +vs0 : List<&2, Nt.Wd> = vals
      +gn = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es0))}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
      +eq = Mk.cell_fields.eq.many(ct, x, y, z, er, t, gn)
      step.cell.gen(ct, es0, vs0, n, top, ws, h, gs_rest, pg, vs, cs, bank, r, c, m, pc, kc, gs, xs, qs, most, nv,
        hvs_top, (%eq : Li.Le(Ex.Out.top(_), top); hto), hsp, hbool, hu, hv0, el0, hev0, hgt1, hl0,
        cell.fits.not_q0(ct, vs0, {==}, hf0), hf0, (%eq : InstrWordsOk(Ex.Out.xs(_), n); hiw0), hsi, (%eq : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb0), at)
    case Nil{} Con{_, _} _ _ _ hf _ _ _ _:
      Empty.absurd(K.P2(InstrWordsOk(Ex.Out.xs(r), n), Step5(CellBudget(es), n, top, Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, vals), h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}), cs, bank, r, c, m, 4294967295, gs, xs, qs, most)), hf)
    case Con{_, _} Nil{} _ _ _ hf _ _ _ _:
      Empty.absurd(K.P2(InstrWordsOk(Ex.Out.xs(r), n), Step5(CellBudget(es), n, top, Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, vals), h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}), cs, bank, r, c, m, 4294967295, gs, xs, qs, most)), hf)
    case Con{_, Nil{}} Con{_, Con{_, _}} _ _ _ Tuple{_, hf} _ _ _ _:
      Empty.absurd(K.P2(InstrWordsOk(Ex.Out.xs(r), n), Step5(CellBudget(es), n, top, Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, vals), h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}), cs, bank, r, c, m, 4294967295, gs, xs, qs, most)), hf)
    case Con{_, Con{_, _}} Con{_, Nil{}} _ _ _ Tuple{_, hf} _ _ _ _:
      Empty.absurd(K.P2(InstrWordsOk(Ex.Out.xs(r), n), Step5(CellBudget(es), n, top, Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, vals), h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}), cs, bank, r, c, m, 4294967295, gs, xs, qs, most)), hf)
    case Con{_, Con{_, Nil{}}} Con{_, Con{_, Con{_, _}}} _ _ _ Tuple{_, Tuple{_, hf}} _ _ _ _:
      Empty.absurd(K.P2(InstrWordsOk(Ex.Out.xs(r), n), Step5(CellBudget(es), n, top, Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, vals), h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}), cs, bank, r, c, m, 4294967295, gs, xs, qs, most)), hf)
    case Con{_, Con{_, Con{_, _}}} Con{_, Con{_, Nil{}}} _ _ _ Tuple{_, Tuple{_, hf}} _ _ _ _:
      Empty.absurd(K.P2(InstrWordsOk(Ex.Out.xs(r), n), Step5(CellBudget(es), n, top, Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, vals), h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}), cs, bank, r, c, m, 4294967295, gs, xs, qs, most)), hf)
