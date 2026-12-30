import Base
import ../../../shared/outcome.bend as Oc
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32.bend as U321
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Names/proof.bend as Nmp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../shared/word.bend as Wo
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
import ../../../../Shared/proofs/linear.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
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

def ProgEnv(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +m: Mm.Buffers) -> Data:
  +bs = Ls.Source.bodies(c)
  +n : Re.Nums = Re.Nums{ps, ls}
  K.P2({Nt.Program.is_valid(Rp.Source.program(c), ds) == True{} : Bool},
    K.P2(Li.Le(8n, top),
      K.P2({N.fits(24n, top) == True{} : Bool},
        K.P2(Pk.BodiesLocalsLe(bs, top),
          K.P2(Ln.BodiesPlaces(bs, n),
            K.P2(Ln.LabelsOk(ls),
              K.P2(Ln.BodiesLabels(bs, n),
                K.P2(Ln.DistinctKeys(bs),
                  Ly.BodiesIn(bs, n, m)))))))))

def StateInv(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +most: U32) -> Data:
  K.P2(Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, max, Nil{}}, vs, cs, bank, m),
    K.P2(Ov.Reads(m, 0, 5, 0),
      K.P2(Ce.FlatZero(m, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
        K.P2(Gw.SizeBound(m, 1, most),
          K.P2(Gw.SizeBound(m, 2, most),
            K.P2(Li.Le(1n, pg), Li.Le(List.length(&2, Nt.Wd, gs_r), 8n)))))))

def AllTrue(bs: List<&2, Bool>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2({b == True{} : Bool}, AllTrue(rest))

def OpenAllTrue(+gs: List<&2, Maybe<&2, Nat>>, +oks: List<&2, Bool>) -> Data:
  Bool.pick(Data, Sv.Spirv.grants(gs), AllTrue(oks), Unit)

def CallMore(+nf: Nat, +body: Nt.Ins, +vs_args: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +fs: List<&2, Nt.Fun>, -c: Md.Cfg, +gs: List<&2, Maybe<&2, Nat>>, +most: U32, +oks: List<&2, Bool>) -> Data:
  K.P2(OpenAllTrue(gs, oks),
    K.P2({Nt.Ins.run(nf, body, vs_args, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs) == Nt.Res.more{} : Nt.Res},
      Sigma<&2, &2, Nat, k => Sigma<&2, &2, List<&2, U32>, vs_on => Sigma<&2, &2, Mm.Buffers, mb_on =>
        Sigma<&2, &2, Nat, b_on => Sigma<&2, &2, Md.Rest, r_on =>
          K.P2(L.Le(nf, k), {Md.Steps(k, c, most) == Md.Cfg.on{vs_on, mb_on, b_on, r_on} : Md.Cfg})>>>>>))

def Program.funs(c: Rp.Source) -> List<&2, Nt.Fun>:
  match c:
    case Rp.Source{rs, ss, ps}:
      List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps))

# Basic `two` equality and `StateInv` accessors / preservers
# ----------------------------------------------------------

def two.eq(+top: Nat, +hf: {N.fits(24n, top) == True{} : Bool}) ->
  {U32.mul(2, U32.from_nat(top)) == U32.from_nat(Nat.double(top)) : U32}:
  +e1 : {U32.mul(2, U32.from_nat(top)) == Gr.U(Nat.mul(2n, top)) : U32} =
    Wr.u32.mul.nat(2n, top, {==})
  +e2 : {Nat.mul(2n, top) == Nat.double(top) : Nat} =
    Equal.trans(Nat, Nat.add(top, Nat.add(top, 0n)), Nat.add(top, top), Nat.double(top),
      Equal.cong(Nat, Nat, z => Nat.add(top, z), Nat.add(top, 0n), top, K.add.zero(top)),
      Equal.sym(Nat, Nat.double(top), Nat.add(top, top), Fr.dbl.add(top)))
  Equal.trans(U32, U32.mul(2, U32.from_nat(top)), Gr.U(Nat.mul(2n, top)), U32.from_nat(Nat.double(top)),
    e1,
    Equal.trans(U32, Gr.U(Nat.mul(2n, top)), Gr.U(Nat.double(top)), U32.from_nat(Nat.double(top)),
      Equal.cong(Nat, U32, z => Gr.U(z), Nat.mul(2n, top), Nat.double(top), e2),
      Equal.sym(U32, U32.from_nat(Nat.double(top)), Gr.U(Nat.double(top)), N.u32.from(Nat.double(top)))))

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
  Ce.FlatZero(m, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))):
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

def state_inv.ws_fits31(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +most: U32,
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) ->
  {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool}:
  ((_, (_, ((_, (hws, ((+q, (_, (hlt_q, (hsz, _)))), _))), _))), _) = h
  Tu.words.len.fits31(ws, n, m, 1, q, Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q)), hsz, hws)

def state_inv.fws_fits31(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +most: U32,
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) ->
  {N.fits(31n, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))) == True{} : Bool}:
  ((_, (_, ((_, (_, (_, (hfws, (+q, (_, (hlt_q, (hsz, _)))))))), _))), _) = h
  Tu.words.len.fits31(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), n, m, 2, q,
    Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q)), hsz, hfws)

def size_bound.to_hq(+m: Mm.Buffers, +b: U32, +most: U32, sb: Gw.SizeBound(m, b, most)) ->
  @+q: Nat -> {W.Size(m, b) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>} ->
    {Nat.is_lt(q, 65536n) == True{} : Bool} -> Li.Le(q, U32.to_nat(most)):
  +q => hsz => hlt => Gw.size.bound.at(m, b, most, q, sb, hsz, hlt)

def same_buf.size(+m: Mm.Buffers, +m2: Mm.Buffers, +b: U32,
  e: {Mm.Buffers.at(m2, b) == Mm.Buffers.at(m, b) : Maybe<&2, Mm.Buffer>}) ->
  {W.Size(m2, b) == W.Size(m, b) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, mb => Maybe.map(&2, Mm.Buffer, U32, d => Mm.Buffer.size(d), mb),
    Mm.Buffers.at(m2, b), Mm.Buffers.at(m, b), e)

def flat_zero.same2(+m: Mm.Buffers, +m2: Mm.Buffers, +k: Nat,
  e: {Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>},
  fz: Ce.FlatZero(m, k)) -> Ce.FlatZero(m2, k):
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 2), Mm.Buffers.at(m, 2), e) : Ce.BufTreeZero(_, Nat.double(k))
  fz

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
      (flat_zero.same2(m, m2, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))), s2, fz),
        (Gw.size.bound.same(m, m2, 1, most, same_buf.size(m, m2, 1, s1), sb1),
          (Gw.size.bound.same(m, m2, 2, most, same_buf.size(m, m2, 2, s2), sb2),
            (pg1, gs8))))))

def same125.of_exp(+sp: Nat, +top: Nat, +bank: Bool, +m: Mm.Buffers, +m2: Mm.Buffers,
  sm: Ex.SameMem(sp, top, bank, m, m2)) -> Ct.Same125(m, m2):
  (s1, (s2, (r5, _))) = sm
  (s1, (s2, r5))

def state_inv.of_exp(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +m2: Mm.Buffers, +most: U32,
  sm: Ex.SameMem(List.length(&2, Fr.Saved, cs), top, bank, m, m2),
  hi2: Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, max, Nil{}}, vs2, cs, bank, m2),
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) ->
  StateInv(n, top, two, ws, gs_r, pg, max, vs2, cs, bank, m2, most):
  state_inv.of_same125(n, top, two, ws, gs_r, pg, max, vs, vs2, cs, cs, bank, bank, m, m2, most,
    same125.of_exp(List.length(&2, Fr.Saved, cs), top, bank, m, m2, sm), hi2, h)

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
        flat_zero.same2(m, m2, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))), s2, fz)),
        (Gw.size.bound.same(m, m2, 1, most, sz1, sb1),
          (Gw.size.bound.same(m, m2, 2, most, sz2, sb2),
            (pg1, hgs2))))))

def state_inv.of_flat(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +ws2: List<&2, Nt.Wd>,
  +gs_r: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +m2: Mm.Buffers, +most: U32,
  sf: Ce.SameFlat(m, m2),
  hi5: Ce.Inv5(n, top, two, Nt.State{ws2, gs_r, pg, max, Nil{}}, vs2, cs, bank, m2),
  fz2: Ce.FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws2, Nt.Flat.at())))),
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

# OpenAllTrue composition lemmas
# ------------------------------

def open_all_true.nil.go(g: Bool) -> Bool.pick(Data, g, Unit, Unit):
  match g:
    case True{}: Unit{}
    case False{}: Unit{}

def open_all_true.nil(+gs: List<&2, Maybe<&2, Nat>>) -> OpenAllTrue(gs, Nil{}):
  open_all_true.nil.go(Sv.Spirv.grants(gs))

def open_all_true.one.go(g: Bool, +gs: List<&2, Maybe<&2, Nat>>, +b: Bool,
  eg: {Sv.Spirv.grants(gs) == g : Bool},
  hb: {Sv.Spirv.grants(gs) == True{} : Bool} -> {b == True{} : Bool}) ->
  Bool.pick(Data, g, K.P2({b == True{} : Bool}, Unit), Unit):
  match g eg:
    case True{} et:
      (hb(et), Unit{})
    case False{} _:
      Unit{}

def open_all_true.one(+gs: List<&2, Maybe<&2, Nat>>, +b: Bool,
  hb: {Sv.Spirv.grants(gs) == True{} : Bool} -> {b == True{} : Bool}) ->
  OpenAllTrue(gs, [b]):
  open_all_true.one.go(Sv.Spirv.grants(gs), gs, b, {==}, hb)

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
      Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, zs => Con{Cd.Fun.body(f), zs},
        Ls.Funs.bodies(rest, r), List.append(&2, Cd.Body, FunsBodies(rest), r), funs_bodies.acc(rest, r))

def funs_bodies.app(a: List<&2, Nt.Fun>, +b: List<&2, Nt.Fun>) ->
  {FunsBodies(List.append(&2, Nt.Fun, a, b)) == List.append(&2, Cd.Body, FunsBodies(a), FunsBodies(b)) : List<&2, Cd.Body>}:
  match a:
    case Nil{}:
      {==}
    case Con{+f, rest}:
      Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, zs => Con{Cd.Fun.body(f), zs},
        FunsBodies(List.append(&2, Nt.Fun, rest, b)),
        List.append(&2, Cd.Body, FunsBodies(rest), FunsBodies(b)),
        funs_bodies.app(rest, b))

def parts_bodies.acc(ps: List<&2, Nt.Part>, +r: List<&2, Cd.Body>) ->
  {Ls.Parts.bodies(ps, r) == List.append(&2, Cd.Body, FunsBodies(Nt.Parts.funs(ps)), r) : List<&2, Cd.Body>}:
  match ps:
    case Nil{}:
      {==}
    case Con{Nt.Part{_, +fs}, +rest}:
      +p1 = funs_bodies.acc(fs, Ls.Parts.bodies(rest, r))
      +p2 = Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, zs => List.append(&2, Cd.Body, FunsBodies(fs), zs),
        Ls.Parts.bodies(rest, r), List.append(&2, Cd.Body, FunsBodies(Nt.Parts.funs(rest)), r), parts_bodies.acc(rest, r))
      +p3 = Equal.sym(List<&2, Cd.Body>,
        List.append(&2, Cd.Body, List.append(&2, Cd.Body, FunsBodies(fs), FunsBodies(Nt.Parts.funs(rest))), r),
        List.append(&2, Cd.Body, FunsBodies(fs), List.append(&2, Cd.Body, FunsBodies(Nt.Parts.funs(rest)), r)),
        K.app.assoc(Cd.Body, FunsBodies(fs), FunsBodies(Nt.Parts.funs(rest)), r))
      +p4 = Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, zs => List.append(&2, Cd.Body, zs, r),
        List.append(&2, Cd.Body, FunsBodies(fs), FunsBodies(Nt.Parts.funs(rest))),
        FunsBodies(List.append(&2, Nt.Fun, fs, Nt.Parts.funs(rest))),
        Equal.sym(List<&2, Cd.Body>, FunsBodies(List.append(&2, Nt.Fun, fs, Nt.Parts.funs(rest))),
          List.append(&2, Cd.Body, FunsBodies(fs), FunsBodies(Nt.Parts.funs(rest))), funs_bodies.app(fs, Nt.Parts.funs(rest))))
      Equal.trans(List<&2, Cd.Body>, Ls.Funs.bodies(fs, Ls.Parts.bodies(rest, r)),
        List.append(&2, Cd.Body, FunsBodies(fs), Ls.Parts.bodies(rest, r)),
        List.append(&2, Cd.Body, FunsBodies(List.append(&2, Nt.Fun, fs, Nt.Parts.funs(rest))), r),
        p1, Equal.trans(List<&2, Cd.Body>,
          List.append(&2, Cd.Body, FunsBodies(fs), Ls.Parts.bodies(rest, r)),
          List.append(&2, Cd.Body, FunsBodies(fs), List.append(&2, Cd.Body, FunsBodies(Nt.Parts.funs(rest)), r)),
          List.append(&2, Cd.Body, FunsBodies(List.append(&2, Nt.Fun, fs, Nt.Parts.funs(rest))), r),
          p2, Equal.trans(List<&2, Cd.Body>,
            List.append(&2, Cd.Body, FunsBodies(fs), List.append(&2, Cd.Body, FunsBodies(Nt.Parts.funs(rest)), r)),
            List.append(&2, Cd.Body, List.append(&2, Cd.Body, FunsBodies(fs), FunsBodies(Nt.Parts.funs(rest))), r),
            List.append(&2, Cd.Body, FunsBodies(List.append(&2, Nt.Fun, fs, Nt.Parts.funs(rest))), r), p3, p4)))

def source.bodies.split(c: Rp.Source) ->
  Sigma<&2, &2, List<&2, Cd.Body>, a => Sigma<&2, &2, List<&2, Cd.Body>, b =>
    K.P2({Ls.Source.bodies(c) == List.append(&2, Cd.Body, a, b) : List<&2, Cd.Body>},
      {FunsBodies(Program.funs(c)) == List.append(&2, Cd.Body, b, a) : List<&2, Cd.Body>})>>:
  match c:
    case Rp.Source{+rs, +ss, +ps}:
      +a = FunsBodies(Nt.Parts.funs(ps))
      +b = FunsBodies(List.append(&2, Nt.Fun, rs, ss))
      +e1 : {Ls.Funs.bodies(rs, Ls.Funs.bodies(ss, Nil{})) == b : List<&2, Cd.Body>} =
        Equal.trans(List<&2, Cd.Body>, Ls.Funs.bodies(rs, FunsBodies(ss)),
          List.append(&2, Cd.Body, FunsBodies(rs), FunsBodies(ss)), b,
          funs_bodies.acc(rs, FunsBodies(ss)),
          Equal.sym(List<&2, Cd.Body>, b, List.append(&2, Cd.Body, FunsBodies(rs), FunsBodies(ss)), funs_bodies.app(rs, ss)))
      +esrc : {Ls.Source.bodies(Rp.Source{rs, ss, ps}) == List.append(&2, Cd.Body, a, b) : List<&2, Cd.Body>} =
        Equal.trans(List<&2, Cd.Body>, Ls.Parts.bodies(ps, Ls.Funs.bodies(rs, FunsBodies(ss))),
          List.append(&2, Cd.Body, a, Ls.Funs.bodies(rs, FunsBodies(ss))),
          List.append(&2, Cd.Body, a, b),
          parts_bodies.acc(ps, Ls.Funs.bodies(rs, FunsBodies(ss))),
          Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, zs => List.append(&2, Cd.Body, a, zs),
            Ls.Funs.bodies(rs, FunsBodies(ss)), b, e1))
      (a, (b, (esrc, funs_bodies.app(List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps)))))

def locals.app.l(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +top: Nat,
  h: Pk.BodiesLocalsLe(List.append(&2, Cd.Body, xs, ys), top)) -> Pk.BodiesLocalsLe(xs, top):
  match xs h:
    case Nil{} _: Unit{}
    case Con{Cd.Body{_, _, _, _}, rest} Tuple{h0, hr}: (h0, locals.app.l(rest, ys, top, hr))

def locals.app.r(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +top: Nat,
  h: Pk.BodiesLocalsLe(List.append(&2, Cd.Body, xs, ys), top)) -> Pk.BodiesLocalsLe(ys, top):
  match xs h:
    case Nil{} h0: h0
    case Con{Cd.Body{_, _, _, _}, rest} Tuple{_, hr}: locals.app.r(rest, ys, top, hr)

def locals.app.i(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +top: Nat,
  hx: Pk.BodiesLocalsLe(xs, top), hy: Pk.BodiesLocalsLe(ys, top)) -> Pk.BodiesLocalsLe(List.append(&2, Cd.Body, xs, ys), top):
  match xs hx:
    case Nil{} _: hy
    case Con{Cd.Body{_, _, _, _}, rest} Tuple{h0, hr}: (h0, locals.app.i(rest, ys, top, hr, hy))

def places.app.l(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +n: Re.Nums,
  h: Ln.BodiesPlaces(List.append(&2, Cd.Body, xs, ys), n)) -> Ln.BodiesPlaces(xs, n):
  match xs h:
    case Nil{} _: Unit{}
    case Con{Cd.Body{_, _, _, _}, rest} Tuple{h0, hr}: (h0, places.app.l(rest, ys, n, hr))

def places.app.r(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +n: Re.Nums,
  h: Ln.BodiesPlaces(List.append(&2, Cd.Body, xs, ys), n)) -> Ln.BodiesPlaces(ys, n):
  match xs h:
    case Nil{} h0: h0
    case Con{Cd.Body{_, _, _, _}, rest} Tuple{_, hr}: places.app.r(rest, ys, n, hr)

def places.app.i(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +n: Re.Nums,
  hx: Ln.BodiesPlaces(xs, n), hy: Ln.BodiesPlaces(ys, n)) -> Ln.BodiesPlaces(List.append(&2, Cd.Body, xs, ys), n):
  match xs hx:
    case Nil{} _: hy
    case Con{Cd.Body{_, _, _, _}, rest} Tuple{h0, hr}: (h0, places.app.i(rest, ys, n, hr, hy))

def labels.app.l(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +n: Re.Nums,
  h: Ln.BodiesLabels(List.append(&2, Cd.Body, xs, ys), n)) -> Ln.BodiesLabels(xs, n):
  match xs h:
    case Nil{} _: Unit{}
    case Con{Cd.Body{_, _, _, _}, rest} Tuple{h0, hr}: (h0, labels.app.l(rest, ys, n, hr))

def labels.app.r(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +n: Re.Nums,
  h: Ln.BodiesLabels(List.append(&2, Cd.Body, xs, ys), n)) -> Ln.BodiesLabels(ys, n):
  match xs h:
    case Nil{} h0: h0
    case Con{Cd.Body{_, _, _, _}, rest} Tuple{_, hr}: labels.app.r(rest, ys, n, hr)

def labels.app.i(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +n: Re.Nums,
  hx: Ln.BodiesLabels(xs, n), hy: Ln.BodiesLabels(ys, n)) -> Ln.BodiesLabels(List.append(&2, Cd.Body, xs, ys), n):
  match xs hx:
    case Nil{} _: hy
    case Con{Cd.Body{_, _, _, _}, rest} Tuple{h0, hr}: (h0, labels.app.i(rest, ys, n, hr, hy))

def bin.app.l(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers,
  h: Ly.BodiesIn(List.append(&2, Cd.Body, xs, ys), n, m)) -> Ly.BodiesIn(xs, n, m):
  match xs h:
    case Nil{} _: Unit{}
    case Con{_, rest} Tuple{h0, hr}: (h0, bin.app.l(rest, ys, n, m, hr))

def bin.app.r(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers,
  h: Ly.BodiesIn(List.append(&2, Cd.Body, xs, ys), n, m)) -> Ly.BodiesIn(ys, n, m):
  match xs h:
    case Nil{} h0: h0
    case Con{_, rest} Tuple{_, hr}: bin.app.r(rest, ys, n, m, hr)

def bin.app.i(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers,
  hx: Ly.BodiesIn(xs, n, m), hy: Ly.BodiesIn(ys, n, m)) -> Ly.BodiesIn(List.append(&2, Cd.Body, xs, ys), n, m):
  match xs hx:
    case Nil{} _: hy
    case Con{_, rest} Tuple{h0, hr}: (h0, bin.app.i(rest, ys, n, m, hr, hy))

# Extracting function properties from Fun.find(fs, f) == Some{Nt.Fun{f0, arity, body}}
def side.eq.is(a: Nt.Side, b: Nt.Side, h: {Nt.Side.is_eq(a, b) == True{} : Bool}) -> {a == b : Nt.Side}:
  match a b h:
    case Nt.Side.call{} Nt.Side.call{} _: {==}
    case Nt.Side.value{} Nt.Side.value{} _: {==}
    case Nt.Side.tree{} Nt.Side.tree{} _: {==}
    case Nt.Side.call{} Nt.Side.value{} hf: K.ff({Nt.Side.call{} == Nt.Side.value{} : Nt.Side}, hf)
    case Nt.Side.call{} Nt.Side.tree{} hf: K.ff({Nt.Side.call{} == Nt.Side.tree{} : Nt.Side}, hf)
    case Nt.Side.value{} Nt.Side.call{} hf: K.ff({Nt.Side.value{} == Nt.Side.call{} : Nt.Side}, hf)
    case Nt.Side.value{} Nt.Side.tree{} hf: K.ff({Nt.Side.value{} == Nt.Side.tree{} : Nt.Side}, hf)
    case Nt.Side.tree{} Nt.Side.call{} hf: K.ff({Nt.Side.tree{} == Nt.Side.call{} : Nt.Side}, hf)
    case Nt.Side.tree{} Nt.Side.value{} hf: K.ff({Nt.Side.tree{} == Nt.Side.value{} : Nt.Side}, hf)

def nat.eq.is(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b h:
    case 0n 0n _: {==}
    case 0n 1n+q hf: K.ff({0n == 1n+q : Nat}, hf)
    case 1n+p 0n hf: K.ff({1n+p == 0n : Nat}, hf)
    case 1n+p 1n+q h0: Equal.cong(Nat, Nat, z => 1n+z, p, q, nat.eq.is(p, q, h0))

def fn.eq.is(a: Nt.Fn, b: Nt.Fn, h: {Nt.Fn.is_eq(a, b) == True{} : Bool}) -> {a == b : Nt.Fn}:
  match a b h:
    case Nt.Fn.def{+s1, +k1, +u1} Nt.Fn.def{+s2, +k2, +u2} +h0:
      +h1 = K.and.l(Nt.Side.is_eq(s1, s2) && Sd.Name.is_eq(k1, k2), Nat.is_eq(u1, u2), h0)
      +hu = K.and.r(Nt.Side.is_eq(s1, s2) && Sd.Name.is_eq(k1, k2), Nat.is_eq(u1, u2), h0)
      +hs = K.and.l(Nt.Side.is_eq(s1, s2), Sd.Name.is_eq(k1, k2), h1)
      +hk = K.and.r(Nt.Side.is_eq(s1, s2), Sd.Name.is_eq(k1, k2), h1)
      %side.eq.is(s1, s2, hs) : {Nt.Fn.def{s1, k1, u1} == Nt.Fn.def{_, k2, u2} : Nt.Fn}
      %Nmp.name.eq(k1, k2, hk) : {Nt.Fn.def{s1, k1, u1} == Nt.Fn.def{s1, _, u2} : Nt.Fn}
      %nat.eq.is(u1, u2, hu) : {Nt.Fn.def{s1, k1, u1} == Nt.Fn.def{s1, k1, _} : Nt.Fn}
      {==}
    case Nt.Fn.rt{+u1} Nt.Fn.rt{+u2} h0:
      Equal.cong(Nat, Nt.Fn, u => Nt.Fn.rt{u}, u1, u2, nat.eq.is(u1, u2, h0))
    case Nt.Fn.def{+s1, +k1, +u1} Nt.Fn.rt{+u2} hf:
      K.ff({Nt.Fn.def{s1, k1, u1} == Nt.Fn.rt{u2} : Nt.Fn}, hf)
    case Nt.Fn.rt{+u1} Nt.Fn.def{+s2, +k2, +u2} hf:
      K.ff({Nt.Fn.rt{u1} == Nt.Fn.def{s2, k2, u2} : Nt.Fn}, hf)

def FunProps(+all_fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +top: Nat, +n: Re.Nums, +m: Mm.Buffers, +f: Nt.Fn, +arity: Nat, +body: Nt.Ins) -> Data:
  +b = Cd.Fun.body(Nt.Fun{f, arity, body})
  +ws = Ly.Body.ws(b)
  K.P2({Nat.is_lt(arity, Nt.Fun.limit()) == True{} : Bool},
    K.P2({Nt.Ins.is_valid(body, arity, all_fs, ds, Nt.Fn.depth(f, ds)) == True{} : Bool},
      K.P2(Li.Le(Ex.Out.top(Cd.Ins.code(body, arity, Cd.Out{0, arity, Nil{}})), top),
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

def Fun.name(f: Nt.Fun) -> Nt.Fn:
  match f:
    case Nt.Fun{g, _, _}: g

def Fun.arity(f: Nt.Fun) -> Nat:
  match f:
    case Nt.Fun{_, n, _}: n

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

def bodies.places.head(b: Cd.Body, +rest: List<&2, Cd.Body>, +n: Re.Nums,
  h: Ln.BodiesPlaces(Con{b, rest}, n)) -> Ln.WordsPlaces(Ly.Body.ws(b), n):
  match b h:
    case Cd.Body{_, _, _, _} Tuple{h0, _}:
      h0

def bodies.places.tail(b: Cd.Body, +rest: List<&2, Cd.Body>, +n: Re.Nums,
  h: Ln.BodiesPlaces(Con{b, rest}, n)) -> Ln.BodiesPlaces(rest, n):
  match b h:
    case Cd.Body{_, _, _, _} Tuple{_, hr}:
      hr

def bodies.labels.head(b: Cd.Body, +rest: List<&2, Cd.Body>, +n: Re.Nums,
  h: Ln.BodiesLabels(Con{b, rest}, n)) -> Ln.WordsLabels(Ly.Body.ws(b), n):
  match b h:
    case Cd.Body{_, _, _, _} Tuple{h0, _}:
      h0

def bodies.labels.tail(b: Cd.Body, +rest: List<&2, Cd.Body>, +n: Re.Nums,
  h: Ln.BodiesLabels(Con{b, rest}, n)) -> Ln.BodiesLabels(rest, n):
  match b h:
    case Cd.Body{_, _, _, _} Tuple{_, hr}:
      hr

def fun.find.props.if(hit: Bool, +g: Nt.Fn, +m0: Nat, +c0: Nt.Ins, +rest: List<&2, Nt.Fun>,
  +all_fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +top: Nat, +n: Re.Nums, +m: Mm.Buffers,
  +f: Nt.Fn, +f0: Nt.Fn, +arity: Nat, +body: Nt.Ins,
  ehit: {Nt.Fn.is_eq(g, f) == hit : Bool},
  +hv0: {Nat.is_lt(m0, Nt.Fun.limit()) && Nt.Ins.is_valid(c0, m0, all_fs, ds, Nt.Fn.depth(g, ds)) == True{} : Bool},
  +hl0: Li.Le(Body.top(Cd.Fun.body(Nt.Fun{g, m0, c0})), top),
  +hp0: Ln.WordsPlaces(Ly.Body.ws(Cd.Fun.body(Nt.Fun{g, m0, c0})), n),
  +hlab0: Ln.WordsLabels(Ly.Body.ws(Cd.Fun.body(Nt.Fun{g, m0, c0})), n),
  +hbi0: Ly.BodyIn(n, m, Cd.Fun.body(Nt.Fun{g, m0, c0})),
  hfind: {Nt.Fun.find.if(hit, Nt.Fun{g, m0, c0}, u => Nt.Fun.find(rest, f)) == Some{Nt.Fun{f0, arity, body}} : Maybe<&2, Nt.Fun>},
  rec: {Nt.Fun.find(rest, f) == Some{Nt.Fun{f0, arity, body}} : Maybe<&2, Nt.Fun>} ->
    K.P2({f0 == f : Nt.Fn}, FunProps(all_fs, ds, top, n, m, f, arity, body))) ->
  K.P2({f0 == f : Nt.Fn}, FunProps(all_fs, ds, top, n, m, f, arity, body)):
  match hit ehit hfind:
    case True{} +et +es:
      +efun = K.some.inj(Nt.Fun, Nt.Fun{g, m0, c0}, Nt.Fun{f0, arity, body}, es)
      +egf = fn.eq.is(g, f, et)
      +ef0 = Equal.trans(Nt.Fn, f0, g, f,
        Equal.sym(Nt.Fn, g, f0, Equal.cong(Nt.Fun, Nt.Fn, x => Fun.name(x), Nt.Fun{g, m0, c0}, Nt.Fun{f0, arity, body}, efun)),
        egf)
      +em : {m0 == arity : Nat} =
        Equal.cong(Nt.Fun, Nat, x => Fun.arity(x), Nt.Fun{g, m0, c0}, Nt.Fun{f0, arity, body}, efun)
      +ec : {c0 == body : Nt.Ins} =
        Equal.cong(Nt.Fun, Nt.Ins, x => Fun.body(x), Nt.Fun{g, m0, c0}, Nt.Fun{f0, arity, body}, efun)
      +hlt = K.and.l(Nat.is_lt(m0, Nt.Fun.limit()), Nt.Ins.is_valid(c0, m0, all_fs, ds, Nt.Fn.depth(g, ds)), hv0)
      +hvi = K.and.r(Nat.is_lt(m0, Nt.Fun.limit()), Nt.Ins.is_valid(c0, m0, all_fs, ds, Nt.Fn.depth(g, ds)), hv0)
      +hl1 : Li.Le(Ex.Out.top(Cd.Ins.code(c0, m0, Cd.Out{0, m0, Nil{}})), top) =
        (%out.body.top(Cd.Ins.code(c0, m0, Cd.Out{0, m0, Nil{}}), g, m0) : Li.Le(_, top); hl0)
      (ef0,
        (%egf : FunProps(all_fs, ds, top, n, m, _, arity, body);
         %em : FunProps(all_fs, ds, top, n, m, g, _, body);
         %ec : FunProps(all_fs, ds, top, n, m, g, m0, _);
         (hlt, (hvi, (hl1, (hp0, (hlab0, hbi0)))))))
    case False{} _ hr:
      rec(hr)

def fun.find.props(gs: List<&2, Nt.Fun>, +all_fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +top: Nat, +n: Re.Nums, +m: Mm.Buffers,
  +f: Nt.Fn, +f0: Nt.Fn, +arity: Nat, +body: Nt.Ins,
  +hv: {Nt.Fun.all_valid(gs, all_fs, ds) == True{} : Bool},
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
      +b0 = Cd.Fun.body(Nt.Fun{g, m0, c0})
      +hv_head = K.and.l(Nat.is_lt(m0, Nt.Fun.limit()) && Nt.Ins.is_valid(c0, m0, all_fs, ds, Nt.Fn.depth(g, ds)), Nt.Fun.all_valid(rest, all_fs, ds), hv0)
      +hv_rest = K.and.r(Nat.is_lt(m0, Nt.Fun.limit()) && Nt.Ins.is_valid(c0, m0, all_fs, ds, Nt.Fn.depth(g, ds)), Nt.Fun.all_valid(rest, all_fs, ds), hv0)
      fun.find.props.if(Nt.Fn.is_eq(g, f), g, m0, c0, rest, all_fs, ds, top, n, m, f, f0, arity, body, {==},
        hv_head,
        bodies.locals.head(b0, FunsBodies(rest), top, hl0),
        bodies.places.head(b0, FunsBodies(rest), n, hp0),
        bodies.labels.head(b0, FunsBodies(rest), n, hlab0),
        hbi0, hf,
        hr => fun.find.props(rest, all_fs, ds, top, n, m, f, f0, arity, body, hv_rest,
          bodies.locals.tail(b0, FunsBodies(rest), top, hl0),
          bodies.places.tail(b0, FunsBodies(rest), n, hp0),
          bodies.labels.tail(b0, FunsBodies(rest), n, hlab0),
          hbi_r, hr))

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

def words_ok.rev.go.of(+w: Cd.Word32, +rest: List<&2, Cd.Word32>, +ys: List<&2, Cd.Word32>, +n: Re.Nums,
  h: K.P2(WordsOk(rest, n), WordsOk(Con{w, ys}, n))) -> K.P2(WordsOk(Con{w, rest}, n), WordsOk(ys, n)):
  (hr, (hw, hy)) = h
  ((hw, hr), hy)

def words_ok.rev.go(xs: List<&2, Cd.Word32>, +ys: List<&2, Cd.Word32>, +n: Re.Nums,
  h: WordsOk(List.reverse.go(&2, Cd.Word32, xs, ys), n)) -> K.P2(WordsOk(xs, n), WordsOk(ys, n)):
  match xs h:
    case Nil{} h0:
      (Unit{}, h0)
    case Con{+w, +rest} h0:
      words_ok.rev.go.of(w, rest, ys, n, words_ok.rev.go(rest, Con{w, ys}, n, h0))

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

def mode_words.ref_ok(r: Cd.Ref, +at: U32, +tl: List<&2, Cd.Word32>, +n: Re.Nums,
  h: WordsOk(Cd.Mode.words(Cd.Ref.mode(r, at), tl), n)) -> K.P2(RefWordsOk(r, n), WordsOk(tl, n)):
  match r h:
    case Cd.Ref.local{_} h0: (Unit{}, h0)
    case Cd.Ref.const{_, _} Tuple{hl, Tuple{hh, htl}}: ((hl, hh), htl)
    case Cd.Ref.cell{_, _} h0: (Unit{}, h0)
    case Cd.Ref.reg{_} h0: (Unit{}, h0)
    case Cd.Ref.any{} h0: (Unit{}, h0)

def modes_instr.d_ok(mx: Cd.Mode, my: Cd.Mode, +o: U32, +e: U32, +d: Cd.Word32, +r: List<&2, Cd.Word32>, +n: Re.Nums,
  h: WordsOk(Cd.Modes.instr(mx, my, o, e, d, r), n)) -> K.P2(Word32Ok(d, n), WordsOk(r, n)):
  match mx my h:
    case Cd.Mode{_, _, _, _} Cd.Mode{_, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{hd, hr}}}}:
      (hd, hr)

def instrs_words.ok.step(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +e: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +at: U32, +a2: U32, +ks: List<&2, Cd.Word32>, +n: Re.Nums,
  hd: Word32Ok(d, n),
  hins_r: InstrWordsOk(rest, n),
  hrev: K.P2(WordsOk(Cd.Mode.words(Cd.Ref.mode(x, at), Cd.Mode.words(Cd.Ref.mode(y, a2), Nil{})), n), WordsOk(ks, n))) ->
  K.P2(InstrWordsOk(Con{Cd.Instr{o, x, y, e, d}, rest}, n), WordsOk(ks, n)):
  (hmw, hks) = hrev
  +p1 = mode_words.ref_ok(x, at, Cd.Mode.words(Cd.Ref.mode(y, a2), Nil{}), n, hmw)
  +hx = K.p2.fst(RefWordsOk(x, n), WordsOk(Cd.Mode.words(Cd.Ref.mode(y, a2), Nil{}), n), p1)
  +hmy = K.p2.snd(RefWordsOk(x, n), WordsOk(Cd.Mode.words(Cd.Ref.mode(y, a2), Nil{}), n), p1)
  +hy = K.p2.fst(RefWordsOk(y, n), WordsOk(Nil{}, n), mode_words.ref_ok(y, a2, Nil{}, n, hmy))
  (((hx, (hy, hd)), hins_r), hks)

def instrs_words.ok(xs: List<&2, Cd.Instr>, +at: U32, +ks: List<&2, Cd.Word32>, +n: Re.Nums,
  h: WordsOk(Cd.Instrs.words(xs, at, ks), n)) -> K.P2(InstrWordsOk(xs, n), WordsOk(ks, n)):
  match xs h:
    case Nil{} h0:
      (Unit{}, K.p2.fst(WordsOk(ks, n), WordsOk(Nil{}, n), words_ok.rev.go(ks, Nil{}, n, h0)))
    case Con{Cd.Instr{+o, +x, +y, +e, +d}, +rest} h0:
      +mx = Cd.Ref.mode(x, at)
      +a2 = U32.add(at, Cd.Mode.size(mx))
      +my = Cd.Ref.mode(y, a2)
      +mw = Cd.Mode.words(mx, Cd.Mode.words(my, Nil{}))
      +at2 = U32.sub(U32.add(a2, Cd.Mode.size(my)), 4)
      +ks2 = List.reverse.go(&2, Cd.Word32, mw, ks)
      +p_d = modes_instr.d_ok(mx, my, Ma.Op.number(o), e, d, Cd.Instrs.words(rest, at2, ks2), n, h0)
      +hd = K.p2.fst(Word32Ok(d, n), WordsOk(Cd.Instrs.words(rest, at2, ks2), n), p_d)
      +hrest = K.p2.snd(Word32Ok(d, n), WordsOk(Cd.Instrs.words(rest, at2, ks2), n), p_d)
      +p_r = instrs_words.ok(rest, at2, ks2, n, hrest)
      +hins_r = K.p2.fst(InstrWordsOk(rest, n), WordsOk(ks2, n), p_r)
      +hks2 = K.p2.snd(InstrWordsOk(rest, n), WordsOk(ks2, n), p_r)
      instrs_words.ok.step(o, x, y, e, d, rest, at, a2, ks, n, hd, hins_r, words_ok.rev.go(mw, ks, n, hks2))

def body.instr_words_ok(+o: Cd.Out, +f: Nt.Fn, +arity: Nat, +n: Re.Nums,
  hp: Ln.WordsPlaces(Ly.Body.ws(Cd.Out.body(o, f, arity)), n),
  hl: Ln.WordsLabels(Ly.Body.ws(Cd.Out.body(o, f, arity)), n)) ->
  InstrWordsOk(Ex.Out.xs(o), n):
  match o hp hl:
    case Cd.Out{+cnt, _, +xs} hp0 hl0:
      +all_ws = words_ok.of(Con{Cd.Word32.k{U32.from_nat(arity)}, Cd.Instrs.words(xs, U32.shln(cnt, 2n), Nil{})}, n, hp0, hl0)
      +hws = K.p2.snd(Unit, WordsOk(Cd.Instrs.words(xs, U32.shln(cnt, 2n), Nil{}), n), all_ws)
      K.p2.fst(InstrWordsOk(xs, n), WordsOk(Nil{}, n), instrs_words.ok(xs, U32.shln(cnt, 2n), Nil{}, n, hws))

# Section 3: Unified `OutExt` (`Out.top`, `CountOk`, and `Peel`) for `Cd.Ins.code`
# --------------------------------------------------------------------------------

def CountOk(o: Cd.Out) -> Data:
  {Cd.Out.count(o) == U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(o))) : U32}

def count_ok.ins(r: Cd.Out, +i: Cd.Instr, hr: CountOk(r)) -> CountOk(Cd.Out.ins(r, i)):
  match r hr:
    case Cd.Out{+cnt, _, +xs} h0:
      +k = List.length(&2, Cd.Instr, xs)
      Equal.trans(U32, U32.inc(cnt), U32.inc(U32.from_nat(k)), U32.from_nat(1n+k),
        Equal.cong(U32, U32, x => U32.inc(x), cnt, U32.from_nat(k), h0),
        Equal.trans(U32, U32.inc(U32.from_nat(k)), U32.add(U32.from_nat(k), 1), U32.from_nat(1n+k),
          Ex.u32.inc.add(U32.from_nat(k)), Ct.u32.add1.succ(k)))

def count_ok.uses(r: Cd.Out, +d: Nat, hr: CountOk(r)) -> CountOk(Cd.Out.uses(r, d)):
  match r hr:
    case Cd.Out{_, _, _} h0: h0

def out.top.uses.ge(r: Cd.Out, +d: Nat) -> K.P2(Li.Le(1n+d, Ex.Out.top(Cd.Out.uses(r, d))), Li.Le(Ex.Out.top(r), Ex.Out.top(Cd.Out.uses(r, d)))):
  match r:
    case Cd.Out{_, +top, _}:
      (Pk.nat.le.max.l(1n+d, top), Pk.nat.le.max.r(1n+d, top))

def out.top.give.ge(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  K.P2(Li.Le(1n+d, Ex.Out.top(Cd.Give(o, x, y, d, r))), Li.Le(Ex.Out.top(r), Ex.Out.top(Cd.Give(o, x, y, d, r)))):
  +p = Cd.Put(o, x, y, d, r)
  +u = out.top.uses.ge(p, d)
  (K.p2.fst(Li.Le(1n+d, Ex.Out.top(Cd.Out.uses(p, d))), Li.Le(Ex.Out.top(p), Ex.Out.top(Cd.Out.uses(p, d))), u),
   (%Ex.out.top.ins(r, Cd.Instr{o, x, y, 0, Cd.Word32.k{U32.from_nat(d)}}) : Li.Le(_, Ex.Out.top(Cd.Give(o, x, y, d, r)));
    K.p2.snd(Li.Le(1n+d, Ex.Out.top(Cd.Out.uses(p, d))), Li.Le(Ex.Out.top(p), Ex.Out.top(Cd.Out.uses(p, d))), u)))

# OutExt(o, r) packs top monotonicity, CountOk preservation, and Ex.Peel in one pass
def OutExt(+o: Cd.Out, +r: Cd.Out) -> Type:
  Ce.P2T(Li.Le(Ex.Out.top(r), Ex.Out.top(o)), Sigma<&1, &1, CountOk(r) -> CountOk(o), _ => Ex.Peel(o, r)>)

def oe.top(+o: Cd.Out, +r: Cd.Out, h: OutExt(o, r)) -> Li.Le(Ex.Out.top(r), Ex.Out.top(o)):
  (ht, _) = h
  ht

def oe.cnt(+o: Cd.Out, +r: Cd.Out, h: OutExt(o, r), hr: CountOk(r)) -> CountOk(o):
  (_, (hc, _)) = h
  hc(hr)

def oe.peel(+o: Cd.Out, +r: Cd.Out, h: OutExt(o, r)) -> Ex.Peel(o, r):
  (_, (_, hp)) = h
  hp

def oe.refl(+r: Cd.Out) -> OutExt(r, r):
  (K.le.refl(Ex.Out.top(r)), (h => h, Ex.peel.refl(r)))

def oe.trans(+a: Cd.Out, +b: Cd.Out, +c: Cd.Out, hab: OutExt(a, b), hbc: OutExt(b, c)) -> OutExt(a, c):
  (ta, (ca, pa)) = hab
  (tb, (cb, pb)) = hbc
  (K.le.trans(Ex.Out.top(c), Ex.Out.top(b), Ex.Out.top(a), tb, ta), (h => ca(cb(h)), Ex.peel.trans(a, b, c, pa, pb)))

def oe.ins(+r: Cd.Out, +i: Cd.Instr) -> OutExt(Cd.Out.ins(r, i), r):
  ((%Ex.out.top.ins(r, i) : Li.Le(_, Ex.Out.top(Cd.Out.ins(r, i))); K.le.refl(Ex.Out.top(Cd.Out.ins(r, i)))),
   (h => count_ok.ins(r, i, h), Ex.peel.ins(r, i)))

def oe.uses(+r: Cd.Out, +d: Nat) -> OutExt(Cd.Out.uses(r, d), r):
  (K.p2.snd(Li.Le(1n+d, Ex.Out.top(Cd.Out.uses(r, d))), Li.Le(Ex.Out.top(r), Ex.Out.top(Cd.Out.uses(r, d))), out.top.uses.ge(r, d)),
   (h => count_ok.uses(r, d, h), Ex.peel.uses(r, d)))

def oe.put(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) -> OutExt(Cd.Put(o, x, y, d, r), r):
  oe.ins(r, Cd.Instr{o, x, y, 0, Cd.Word32.k{U32.from_nat(d)}})

def oe.give(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) -> OutExt(Cd.Give(o, x, y, d, r), r):
  oe.trans(Cd.Give(o, x, y, d, r), Cd.Put(o, x, y, d, r), r, oe.uses(Cd.Put(o, x, y, d, r), d), oe.put(o, x, y, d, r))

def oe.test(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +k: U32, +r: Cd.Out) -> OutExt(Cd.Test(o, x, y, k, r), r):
  oe.ins(r, Cd.Instr{o, x, y, 0, Cd.Far(k, r)})

def oe.go(+k: U32, +r: Cd.Out) -> OutExt(Cd.Go(k, r), r):
  oe.ins(r, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(k, r)})

def oe.last(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +i: Nat, +d: Cd.Word32, +r: Cd.Out) -> OutExt(Cd.Last(o, x, y, i, d, r), r):
  oe.ins(r, Cd.Instr{o, x, y, U32.from_nat(i), d})

def oe.pick(b: Bool, +a: Cd.Out, +c: Cd.Out, +r: Cd.Out, ha: OutExt(a, r), hc: OutExt(c, r)) -> OutExt(Bool.pick(Cd.Out, b, a, c), r):
  match b:
    case True{}: ha
    case False{}: hc

def oe.steps(ss: List<&2, Cd.Step>, +h: U32, +k: U32, +r: Cd.Out) -> OutExt(Cd.Steps.put(ss, h, k, r), r):
  match ss:
    case Nil{}: oe.refl(r)
    case Con{Cd.Step.need{+o, +x, +y}, +rest}:
      +r1 = Cd.Steps.put(rest, h, k, r)
      oe.trans(Cd.Test(o, x, y, k, r1), r1, r, oe.test(o, x, y, k, r1), oe.steps(rest, h, k, r))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest}:
      +r1 = Cd.Steps.put(rest, h, k, r)
      oe.trans(Cd.Test(Ma.Op.no{o}, x, y, h, r1), r1, r, oe.test(Ma.Op.no{o}, x, y, h, r1), oe.steps(rest, h, k, r))

def oe.calc(c: Cd.Calc, +d: Nat, +r: Cd.Out) -> OutExt(Cd.Calc.put(c, d, r), r):
  match c:
    case Cd.Calc{+o, +x, +y}: oe.give(o, x, y, d, r)
    case Cd.Calc.two{+o, +x, +y, +p, +z}:
      +r1 = Cd.Give(p, Cd.Ref.local{d}, z, d, r)
      oe.trans(Cd.Give(o, x, y, d, r1), r1, r, oe.give(o, x, y, d, r1), oe.give(p, Cd.Ref.local{d}, z, d, r))

def oe.field.sp(+s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  OutExt(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(Cd.Load.put(x, i, d, r)), Cd.Calc.put(Cd.Special.field(s, i, x), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(x, i, d, r)))), r):
  +cell = Cd.Load.put(x, i, d, r)
  +g0 = Cd.Go(Cd.Out.count(r), cell)
  +c0 = Cd.Calc.put(Cd.Special.field(s, i, x), d, g0)
  oe.trans(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), c0), c0, r,
    oe.test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), c0),
    oe.trans(c0, g0, r, oe.calc(Cd.Special.field(s, i, x), d, g0),
      oe.trans(g0, cell, r, oe.go(Cd.Out.count(r), cell), oe.give(Ma.Op.load{}, x, Cd.Num(i), d, r))))

def oe.field(s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) -> OutExt(Cd.Field.put(s, i, x, d, r), r):
  match s:
    case Nt.Special.none{}: oe.give(Ma.Op.load{}, x, Cd.Num(i), d, r)
    case Nt.Special.zero{}: oe.field.sp(Nt.Special.zero{}, i, x, d, r)
    case Nt.Special.succ{}: oe.field.sp(Nt.Special.succ{}, i, x, d, r)
    case Nt.Special.wnil{}: oe.field.sp(Nt.Special.wnil{}, i, x, d, r)
    case Nt.Special.wcon{}: oe.field.sp(Nt.Special.wcon{}, i, x, d, r)
    case Nt.Special.u32{}: oe.field.sp(Nt.Special.u32{}, i, x, d, r)

def oe.exp(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out) -> OutExt(Cd.Exp.put(e, d, t, r), r):
  match e:
    case Nt.Exp.loc{i}: oe.give(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r)
    case Nt.Exp.imm{w}: oe.give(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r)
    case Nt.Exp.reg{i}: oe.give(Ma.Op.move{}, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, Cd.Ref.any{}, d, r)
    case Nt.Exp.load{+x, +i}:
      +ld1 = Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r)
      +ld2 = Cd.Load.put(Cd.Ref.local{t}, i, d, r)
      oe.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{x, i}, True{})),
        Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r),
        Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), ld1, Cd.Exp.put(x, t, t, ld2)), r,
        oe.give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r),
        oe.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), ld1, Cd.Exp.put(x, t, t, ld2), r,
          oe.give(Ma.Op.load{}, Cd.Exp.ref(x, False{}, t), Cd.Num(i), d, r),
          oe.trans(Cd.Exp.put(x, t, t, ld2), ld2, r, oe.exp(x, t, t, ld2), oe.give(Ma.Op.load{}, Cd.Ref.local{t}, Cd.Num(i), d, r))))
    case Nt.Exp.field{+k, +x, +i}:
      +o = Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r)
      oe.trans(Cd.Exp.need(x, False{}, t, o), o, r,
        oe.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), o, Cd.Exp.put(x, t, t, o), o, oe.refl(o), oe.exp(x, t, t, o)),
        oe.field(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r))
    case Nt.Exp.byte{+x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +o = Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)
      +p = Cd.Exp.need(y, ok, u, o)
      oe.trans(Cd.Exp.need(x, True{}, t, p), p, r,
        oe.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), p, oe.refl(p), oe.exp(x, t, t, p)),
        oe.trans(p, o, r,
          oe.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), o, Cd.Exp.put(y, u, u, o), o, oe.refl(o), oe.exp(y, u, u, o)),
          oe.give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)))
    case Nt.Exp.op{+op, +x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +q = Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r)
      +p = Cd.Exp.need(y, ok, u, q)
      oe.trans(Cd.Exp.need(x, True{}, t, p), p, r,
        oe.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), p, oe.refl(p), oe.exp(x, t, t, p)),
        oe.trans(p, q, r,
          oe.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q), q, oe.refl(q), oe.exp(y, u, u, q)),
          oe.calc(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r)))
    case Nt.Exp.if{+op, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +m0 = Cd.Exp.put(b, d, t, r)
      +g0 = Cd.Go(Cd.Out.count(r), m0)
      +h0 = Cd.Exp.put(a, d, t, g0)
      +q = Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0)
      +p = Cd.Exp.need(y, ok, u, q)
      oe.trans(Cd.Exp.need(x, True{}, t, p), p, r,
        oe.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), p, oe.refl(p), oe.exp(x, t, t, p)),
        oe.trans(p, q, r,
          oe.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q), q, oe.refl(q), oe.exp(y, u, u, q)),
          oe.trans(q, h0, r, oe.steps(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0),
            oe.trans(h0, g0, r, oe.exp(a, d, t, g0), oe.trans(g0, m0, r, oe.go(Cd.Out.count(r), m0), oe.exp(b, d, t, r))))))

def oe.need(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out) -> OutExt(Cd.Exp.need(e, ok, t, r), r):
  oe.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, ok)), r, Cd.Exp.put(e, t, t, r), r, oe.refl(r), oe.exp(e, t, t, r))

def oe.need2(+a: Nt.Exp, +oka: Bool, +b: Nt.Exp, +okb: Bool, +t: Nat, +u: Nat, +r: Cd.Out) ->
  OutExt(Cd.Exp.need(a, oka, t, Cd.Exp.need(b, okb, u, r)), r):
  +nb = Cd.Exp.need(b, okb, u, r)
  oe.trans(Cd.Exp.need(a, oka, t, nb), nb, r, oe.need(a, oka, t, nb), oe.need(b, okb, u, r))

def oe.exps_need(es: List<&2, Nt.Exp>, +t: Nat, +r: Cd.Out) -> OutExt(Cd.Exps.need(es, t, r), r):
  match es:
    case Nil{}: oe.refl(r)
    case Con{+e, +rest}:
      +r1 = Cd.Exps.need(rest, Cd.Exp.next(e, False{}, t), r)
      oe.trans(Cd.Exps.need(Con{e, rest}, t, r), r1, r, oe.need(e, False{}, t, r1), oe.exps_need(rest, Cd.Exp.next(e, False{}, t), r))

def oe.fields_put(es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out) -> OutExt(Cd.Fields.put(es, i, t, r), r):
  match es:
    case Nil{}: oe.refl(r)
    case Con{+x, Nil{}}: oe.put(Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, r)
    case Con{+x, Con{+y, +rest}}:
      +u = Cd.Exp.next(x, False{}, t)
      +v = Cd.Exp.next(y, False{}, u)
      +r1 = Cd.Fields.put(rest, 2n+i, v, r)
      oe.trans(Cd.Fields.put(Con{x, Con{y, rest}}, i, t, r), r1, r,
        oe.put(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, r1),
        oe.fields_put(rest, 2n+i, v, r))

def CellFieldsQ0(+x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out) -> Cd.Out:
  +u = Cd.Exp.next(x, False{}, i)
  Cd.Exp.need(x, False{}, i, Cd.Exp.need(y, True{}, u, Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r))))

def CellFieldsTwo(+x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out) -> Cd.Out:
  +u = Cd.Exp.next(x, True{}, i)
  +ok = Cd.Exp.ok2(x, True{}, i)
  Cd.Exp.need(x, True{}, i, Cd.Exp.need(y, ok, u, Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r)))

def CellFieldsGen(+es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out) -> Cd.Out:
  Cd.Exps.need(es, i, Cd.Fields.put(es, 0n, i, r))

def cell_fields.eq.two(t: Nt.Cell, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out) ->
  Either<&2, &1,
    K.P2({t == Nt.Cell.pair{Bk.Quan.Q0{}} : Nt.Cell}, {Cd.Cell.fields(t, Con{x, Con{y, Nil{}}}, i, r) == CellFieldsQ0(x, y, i, r) : Cd.Out}),
    {Cd.Cell.fields(t, Con{x, Con{y, Nil{}}}, i, r) == CellFieldsTwo(x, y, i, r) : Cd.Out}>:
  match t:
    case Nt.Cell.ctor{_, _}: Inr{{==}}
    case Nt.Cell.pair{q}:
      match q:
        case Bk.Quan.Q0{}: Inl{({==}, {==})}
        case Bk.Quan.Q1{}: Inr{{==}}
        case Bk.Quan.Q2{}: Inr{{==}}
    case Nt.Cell.con{}: Inr{{==}}
    case Nt.Cell.fun{}: Inr{{==}}
    case Nt.Cell.exp{}: Inr{{==}}
    case Nt.Cell.frame{}: Inr{{==}}

def cell_fields.eq.gen(t: Nt.Cell, +es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out,
  h0: {Cd.Cell.fields(Nt.Cell.pair{Bk.Quan.Q0{}}, es, i, r) == CellFieldsGen(es, i, r) : Cd.Out},
  h1: {Cd.Cell.fields(Nt.Cell.pair{Bk.Quan.Q1{}}, es, i, r) == CellFieldsGen(es, i, r) : Cd.Out},
  h2: {Cd.Cell.fields(Nt.Cell.pair{Bk.Quan.Q2{}}, es, i, r) == CellFieldsGen(es, i, r) : Cd.Out},
  hc: @+k: List<&2, Word(8n)> -> @+m: Nat -> {Cd.Cell.fields(Nt.Cell.ctor{k, m}, es, i, r) == CellFieldsGen(es, i, r) : Cd.Out},
  hcon: {Cd.Cell.fields(Nt.Cell.con{}, es, i, r) == CellFieldsGen(es, i, r) : Cd.Out},
  hfun: {Cd.Cell.fields(Nt.Cell.fun{}, es, i, r) == CellFieldsGen(es, i, r) : Cd.Out},
  hexp: {Cd.Cell.fields(Nt.Cell.exp{}, es, i, r) == CellFieldsGen(es, i, r) : Cd.Out},
  hfr: {Cd.Cell.fields(Nt.Cell.frame{}, es, i, r) == CellFieldsGen(es, i, r) : Cd.Out}) ->
  {Cd.Cell.fields(t, es, i, r) == CellFieldsGen(es, i, r) : Cd.Out}:
  match t:
    case Nt.Cell.ctor{+k, +m}: hc(k, m)
    case Nt.Cell.pair{q}:
      match q:
        case Bk.Quan.Q0{}: h0
        case Bk.Quan.Q1{}: h1
        case Bk.Quan.Q2{}: h2
    case Nt.Cell.con{}: hcon
    case Nt.Cell.fun{}: hfun
    case Nt.Cell.exp{}: hexp
    case Nt.Cell.frame{}: hfr

def cell_fields.eq.nil(t: Nt.Cell, +i: Nat, +r: Cd.Out) -> {Cd.Cell.fields(t, Nil{}, i, r) == CellFieldsGen(Nil{}, i, r) : Cd.Out}:
  cell_fields.eq.gen(t, Nil{}, i, r, {==}, {==}, {==}, +k => +m => {==}, {==}, {==}, {==}, {==})

def cell_fields.eq.one(t: Nt.Cell, +x: Nt.Exp, +i: Nat, +r: Cd.Out) -> {Cd.Cell.fields(t, Con{x, Nil{}}, i, r) == CellFieldsGen(Con{x, Nil{}}, i, r) : Cd.Out}:
  cell_fields.eq.gen(t, Con{x, Nil{}}, i, r, {==}, {==}, {==}, +k => +m => {==}, {==}, {==}, {==}, {==})

def cell_fields.eq.many(t: Nt.Cell, +x: Nt.Exp, +y: Nt.Exp, +z: Nt.Exp, +rest: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out) ->
  {Cd.Cell.fields(t, Con{x, Con{y, Con{z, rest}}}, i, r) == CellFieldsGen(Con{x, Con{y, Con{z, rest}}}, i, r) : Cd.Out}:
  cell_fields.eq.gen(t, Con{x, Con{y, Con{z, rest}}}, i, r, {==}, {==}, {==}, +k => +m => {==}, {==}, {==}, {==}, {==})

def oe.cell_fields.two.of(+t: Nt.Cell, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out,
  hs: Either<&2, &1,
    K.P2({t == Nt.Cell.pair{Bk.Quan.Q0{}} : Nt.Cell}, {Cd.Cell.fields(t, Con{x, Con{y, Nil{}}}, i, r) == CellFieldsQ0(x, y, i, r) : Cd.Out}),
    {Cd.Cell.fields(t, Con{x, Con{y, Nil{}}}, i, r) == CellFieldsTwo(x, y, i, r) : Cd.Out}>) ->
  OutExt(Cd.Cell.fields(t, Con{x, Con{y, Nil{}}}, i, r), r):
  match hs:
    case Inl{Tuple{_, eq}}:
      %Equal.sym(Cd.Out, Cd.Cell.fields(t, Con{x, Con{y, Nil{}}}, i, r), CellFieldsQ0(x, y, i, r), eq) : OutExt(_, r)
      +u = Cd.Exp.next(x, False{}, i)
      +p1 = Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r)
      +p2 = Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, p1)
      oe.trans(CellFieldsQ0(x, y, i, r), p2, r, oe.need2(x, False{}, y, True{}, i, u, p2),
        oe.trans(p2, p1, r, oe.put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, p1),
          oe.put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r)))
    case Inr{eq}:
      %Equal.sym(Cd.Out, Cd.Cell.fields(t, Con{x, Con{y, Nil{}}}, i, r), CellFieldsTwo(x, y, i, r), eq) : OutExt(_, r)
      +u = Cd.Exp.next(x, True{}, i)
      +ok = Cd.Exp.ok2(x, True{}, i)
      +p1 = Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r)
      oe.trans(CellFieldsTwo(x, y, i, r), p1, r, oe.need2(x, True{}, y, ok, i, u, p1),
        oe.put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r))

def oe.cell_fields.gen(+t: Nt.Cell, +es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out,
  eq: {Cd.Cell.fields(t, es, i, r) == CellFieldsGen(es, i, r) : Cd.Out}) -> OutExt(Cd.Cell.fields(t, es, i, r), r):
  %Equal.sym(Cd.Out, Cd.Cell.fields(t, es, i, r), CellFieldsGen(es, i, r), eq) : OutExt(_, r)
  +fp = Cd.Fields.put(es, 0n, i, r)
  oe.trans(CellFieldsGen(es, i, r), fp, r, oe.exps_need(es, i, fp), oe.fields_put(es, 0n, i, r))

def oe.cell_fields(+t: Nt.Cell, es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out) -> OutExt(Cd.Cell.fields(t, es, i, r), r):
  match es:
    case Nil{}: oe.cell_fields.gen(t, Nil{}, i, r, cell_fields.eq.nil(t, i, r))
    case Con{+x, Nil{}}: oe.cell_fields.gen(t, Con{x, Nil{}}, i, r, cell_fields.eq.one(t, x, i, r))
    case Con{+x, Con{+y, Nil{}}}: oe.cell_fields.two.of(t, x, y, i, r, cell_fields.eq.two(t, x, y, i, r))
    case Con{+x, Con{+y, Con{+z, +rest}}}: oe.cell_fields.gen(t, Con{x, Con{y, Con{z, rest}}}, i, r, cell_fields.eq.many(t, x, y, z, rest, i, r))

def GrowNo(+d: Nat, +r: Cd.Out) -> Cd.Out:
  Cd.Give(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r)

def GrowSub(+b: U32, +d: Nat, +t: Nat, +r: Cd.Out) -> Cd.Out:
  +p = U32.add(14, U32.shln(b, 1n))
  +q = U32.inc(p)
  +l = Cd.Local(t)
  +no = GrowNo(d, r)
  +yes = Cd.Give(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, Cd.Reg.put(p, l, Cd.Go(Cd.Out.count(r), no)))
  +ask = Cd.Host.put(Cd.Status.pages(), Cd.Const(b, 0), Cd.Ref.local{1n+t}, Cd.Reg.put(q, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, Cd.Out.count(no), yes)))
  Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask)

def oe.grow.hi(+b: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +r: Cd.Out) -> OutExt(Cd.Grow.put(b, x, d, t, r), GrowSub(b, d, t, r)):
  +p = U32.add(14, U32.shln(b, 1n))
  +q = U32.inc(p)
  +l = Cd.Local(t)
  +no = GrowNo(d, r)
  +n0 = Cd.Out.count(no)
  +yes = Cd.Give(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, Cd.Reg.put(p, l, Cd.Go(Cd.Out.count(r), no)))
  +sub1 = GrowSub(b, d, t, r)
  +t2 = Cd.Test(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), sub1)
  +t3 = Cd.Test(Ma.Op.lt{}, l, Cd.Const(65536, 0), n0, t2)
  +add1 = Cd.Give(Ma.Op.add{}, Cd.Ref.reg{p}, x, t, t3)
  oe.trans(Cd.Grow.put(b, x, d, t, r), add1, sub1, oe.test(Ma.Op.lt{}, x, Cd.Const(65536, 0), n0, add1),
    oe.trans(add1, t3, sub1, oe.give(Ma.Op.add{}, Cd.Ref.reg{p}, x, t, t3),
      oe.trans(t3, t2, sub1, oe.test(Ma.Op.lt{}, l, Cd.Const(65536, 0), n0, t2),
        oe.test(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), sub1))))

def oe.grow.lo(+b: U32, +d: Nat, +t: Nat, +r: Cd.Out) -> OutExt(GrowSub(b, d, t, r), GrowNo(d, r)):
  +p = U32.add(14, U32.shln(b, 1n))
  +q = U32.inc(p)
  +l = Cd.Local(t)
  +no = GrowNo(d, r)
  +n0 = Cd.Out.count(no)
  +g0 = Cd.Go(Cd.Out.count(r), no)
  +r0 = Cd.Reg.put(p, l, g0)
  +yes = Cd.Give(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, r0)
  +t1 = Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n0, yes)
  +r2 = Cd.Reg.put(q, Cd.Ref.reg{2}, t1)
  +ask = Cd.Host.put(Cd.Status.pages(), Cd.Const(b, 0), Cd.Ref.local{1n+t}, r2)
  +sub1 = GrowSub(b, d, t, r)
  oe.trans(sub1, ask, no, oe.give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask),
    oe.trans(ask, r2, no, oe.ins(r2, Cd.Instr{Ma.Op.host{}, Cd.Const(b, 0), Cd.Ref.local{1n+t}, 0, Cd.Word32.k{Cd.Status.pages()}}),
      oe.trans(r2, t1, no, oe.ins(t1, Cd.Instr{Ma.Op.set{}, Cd.Ref.reg{2}, Cd.Ref.any{}, 0, Cd.Word32.k{q}}),
        oe.trans(t1, yes, no, oe.test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n0, yes),
          oe.trans(yes, r0, no, oe.give(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, r0),
            oe.trans(r0, g0, no, oe.ins(g0, Cd.Instr{Ma.Op.set{}, l, Cd.Ref.any{}, 0, Cd.Word32.k{p}}), oe.go(Cd.Out.count(r), no)))))))

def oe.grow(+b: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +r: Cd.Out) -> OutExt(Cd.Grow.put(b, x, d, t, r), r):
  oe.trans(Cd.Grow.put(b, x, d, t, r), GrowSub(b, d, t, r), r, oe.grow.hi(b, x, d, t, r),
    oe.trans(GrowSub(b, d, t, r), GrowNo(d, r), r, oe.grow.lo(b, d, t, r), oe.give(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r)))

def oe.args_one(+op: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out) -> OutExt(Cd.Args.one(op, x, i, t, r), r):
  +p = Cd.Put(op, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r)
  oe.trans(Cd.Args.one(op, x, i, t, r), p, r, oe.need(x, True{}, t, p), oe.put(op, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r))

def oe.args_two(+op: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out) -> OutExt(Cd.Args.two(op, x, y, i, t, r), r):
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +p = Cd.Put(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)
  oe.trans(Cd.Args.two(op, x, y, i, t, r), p, r, oe.need2(x, True{}, y, ok, t, u, p), oe.put(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r))

def oe.jump(es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out) -> OutExt(Cd.Jump.put(es, f, i, t, r), r):
  match es:
    case Nil{}: oe.last(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r)
    case Con{+x, Nil{}}:
      +l = Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r)
      oe.trans(Cd.Jump.put(Con{x, Nil{}}, f, i, t, r), l, r, oe.need(x, False{}, t, l), oe.last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r))
    case Con{+x, Con{+y, Nil{}}}:
      +u = Cd.Exp.next(x, False{}, t)
      +l = Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r)
      oe.trans(Cd.Jump.put(Con{x, Con{y, Nil{}}}, f, i, t, r), l, r, oe.need2(x, False{}, y, False{}, t, u, l), oe.last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +r2 = Cd.Jump.put(Con{z, rest}, f, 2n+i, t, r)
      oe.trans(Cd.Jump.put(Con{x, Con{y, Con{z, rest}}}, f, i, t, r), r2, r, oe.args_two(Ma.Op.arg_two{}, x, y, i, t, r2), oe.jump(Con{z, rest}, f, 2n+i, t, r))

def oe.goto(es: List<&2, Nt.Exp>, +g: Nt.Exp, +n0: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out) -> OutExt(Cd.Goto.put(es, g, n0, i, t, r), r):
  match es:
    case Nil{}:
      +l = Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n0, r)
      oe.trans(Cd.Goto.put(Nil{}, g, n0, i, t, r), l, r, oe.need(g, False{}, t, l), oe.last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n0, r))
    case Con{+y, Nil{}}:
      +u = Cd.Exp.next(g, False{}, t)
      +l = Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n0, r)
      oe.trans(Cd.Goto.put(Con{y, Nil{}}, g, n0, i, t, r), l, r, oe.need2(g, False{}, y, False{}, t, u, l), oe.last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n0, r))
    case Con{+x, Con{+y, Nil{}}}:
      +r2 = Cd.Goto.put(Con{y, Nil{}}, g, n0, 1n+i, t, r)
      oe.trans(Cd.Goto.put(Con{x, Con{y, Nil{}}}, g, n0, i, t, r), r2, r, oe.args_one(Ma.Op.arg{}, x, i, t, r2), oe.goto(Con{y, Nil{}}, g, n0, 1n+i, t, r))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +r2 = Cd.Goto.put(Con{z, rest}, g, n0, 2n+i, t, r)
      oe.trans(Cd.Goto.put(Con{x, Con{y, Con{z, rest}}}, g, n0, i, t, r), r2, r, oe.args_two(Ma.Op.arg_two{}, x, y, i, t, r2), oe.goto(Con{z, rest}, g, n0, 2n+i, t, r))

def oe.call(es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out) -> OutExt(Cd.Call.put(es, f, d, i, t, r), r):
  match es:
    case Nil{}:
      +l = Cd.Last(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r)
      oe.trans(Cd.Out.uses(l, d), l, r, oe.uses(l, d), oe.last(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r))
    case Con{+x, Nil{}}:
      +l = Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r)
      +u0 = Cd.Out.uses(l, d)
      oe.trans(Cd.Call.put(Con{x, Nil{}}, f, d, i, t, r), u0, r, oe.need(x, False{}, t, u0),
        oe.trans(u0, l, r, oe.uses(l, d), oe.last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r)))
    case Con{+x, Con{+y, Nil{}}}:
      +r2 = Cd.Call.put(Con{y, Nil{}}, f, d, 1n+i, t, r)
      oe.trans(Cd.Call.put(Con{x, Con{y, Nil{}}}, f, d, i, t, r), r2, r, oe.args_one(Ma.Op.call_arg{}, x, i, t, r2), oe.call(Con{y, Nil{}}, f, d, 1n+i, t, r))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +r2 = Cd.Call.put(Con{z, rest}, f, d, 2n+i, t, r)
      oe.trans(Cd.Call.put(Con{x, Con{y, Con{z, rest}}}, f, d, i, t, r), r2, r, oe.args_two(Ma.Op.call_arg_two{}, x, y, i, t, r2), oe.call(Con{z, rest}, f, d, 2n+i, t, r))

def oe.ins_code(c: Nt.Ins, +n: Nat, +r: Cd.Out) -> OutExt(Cd.Ins.code(c, n, r), r):
  match c:
    case Nt.Ins.let{+e, +d}:
      +d0 = Cd.Ins.code(d, 1n+n, r)
      oe.trans(Cd.Exp.put(e, n, n, d0), d0, r, oe.exp(e, n, n, d0), oe.ins_code(d, 1n+n, r))
    case Nt.Ins.if{+o, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +m0 = Cd.Ins.code(b, n, r)
      +h0 = Cd.Ins.code(a, n, m0)
      +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0)
      oe.trans(Cd.Exp.need(x, True{}, n, Cd.Exp.need(y, ok, u, st)), st, r, oe.need2(x, True{}, y, ok, n, u, st),
        oe.trans(st, h0, r, oe.steps(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0),
          oe.trans(h0, m0, r, oe.ins_code(a, n, m0), oe.ins_code(b, n, r))))
    case Nt.Ins.cell{+t, +es, +d}:
      +d0 = Cd.Ins.code(d, 1n+n, r)
      +g0 = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(t, False{}, True{})}, n, d0)
      oe.trans(Cd.Cell.put(t, es, n, d0), g0, r, oe.cell_fields(t, es, n, g0),
        oe.trans(g0, d0, r, oe.give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(t, False{}, True{})}, n, d0),
          oe.ins_code(d, 1n+n, r)))
    case Nt.Ins.call{+u, +es, +d}:
      +d0 = Cd.Ins.code(d, 1n+n, r)
      oe.trans(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, n, 0n, n, d0), d0, r,
        oe.call(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, n, 0n, n, d0), oe.ins_code(d, 1n+n, r))
    case Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +q0 = Cd.Ins.code(d, 1n+n, r)
      +p1 = Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0)
      +tr = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q0), p1)
      +m0 = Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, tr)
      +gm = Cd.Go(Cd.Out.count(q0), m0)
      +h0 = Cd.Exp.put(a, n, n, gm)
      +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0)
      oe.trans(Cd.Exp.need(x, True{}, n, Cd.Exp.need(y, ok, u, st)), st, r, oe.need2(x, True{}, y, ok, n, u, st),
        oe.trans(st, h0, r, oe.steps(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0),
          oe.trans(h0, gm, r, oe.exp(a, n, n, gm),
            oe.trans(gm, m0, r, oe.go(Cd.Out.count(q0), m0),
              oe.trans(m0, tr, r, oe.call(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, tr),
                oe.trans(tr, p1, r, oe.test(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q0), p1),
                  oe.trans(p1, q0, r, oe.put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0), oe.ins_code(d, 1n+n, r))))))))
    case Nt.Ins.store{+a, +i, +e, +d}:
      +u = Cd.Exp.next(a, False{}, n)
      +d0 = Cd.Ins.code(d, n, r)
      +p1 = Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), i, d0)
      oe.trans(Cd.Exp.need(a, False{}, n, Cd.Exp.need(e, True{}, u, p1)), p1, r, oe.need2(a, False{}, e, True{}, n, u, p1),
        oe.trans(p1, d0, r, oe.put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), i, d0), oe.ins_code(d, n, r)))
    case Nt.Ins.set{+i, +e, +d}:
      +d0 = Cd.Ins.code(d, n, r)
      +p1 = Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, n), d0)
      oe.trans(Cd.Exp.need(e, True{}, n, p1), p1, r, oe.need(e, True{}, n, p1),
        oe.trans(p1, d0, r, oe.ins(d0, Cd.Instr{Ma.Op.set{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0, Cd.Word32.k{U32.add(8, U32.from_nat(i))}}), oe.ins_code(d, n, r)))
    case Nt.Ins.put{+a, +x, +e, +d}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +d0 = Cd.Ins.code(d, n, r)
      +p2 = Cd.Put(Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0n, d0)
      +n2 = Cd.Exp.need(e, True{}, 1n+n, p2)
      +g1 = Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), n, n2)
      oe.trans(Cd.Exp.need(a, True{}, n, Cd.Exp.need(x, ok, u, g1)), g1, r, oe.need2(a, True{}, x, ok, n, u, g1),
        oe.trans(g1, n2, r, oe.give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), n, n2),
          oe.trans(n2, p2, r, oe.need(e, True{}, 1n+n, p2),
            oe.trans(p2, d0, r, oe.put(Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0n, d0), oe.ins_code(d, n, r)))))
    case Nt.Ins.grow{+e, +d}:
      +d0 = Cd.Ins.code(d, 1n+n, r)
      +g0 = Cd.Grow.put(1, Cd.Exp.ref(e, False{}, n), n, 1n+n, d0)
      oe.trans(Cd.Exp.need(e, False{}, n, g0), g0, r, oe.need(e, False{}, n, g0), oe.trans(g0, d0, r, oe.grow(1, Cd.Exp.ref(e, False{}, n), n, 1n+n, d0), oe.ins_code(d, 1n+n, r)))
    case Nt.Ins.flat_get{+e, +d}:
      +d0 = Cd.Ins.code(d, 1n+n, r)
      +g0 = Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, d0)
      oe.trans(Cd.Exp.need(e, True{}, n, g0), g0, r, oe.need(e, True{}, n, g0), oe.trans(g0, d0, r, oe.give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, d0), oe.ins_code(d, 1n+n, r)))
    case Nt.Ins.flat_set{+a, +e, +d}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +d0 = Cd.Ins.code(d, n, r)
      +p1 = Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), 0n, d0)
      oe.trans(Cd.Exp.need(a, True{}, n, Cd.Exp.need(e, ok, u, p1)), p1, r, oe.need2(a, True{}, e, ok, n, u, p1),
        oe.trans(p1, d0, r, oe.put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), 0n, d0), oe.ins_code(d, n, r)))
    case Nt.Ins.flat_grow{+e, +d}:
      +d0 = Cd.Ins.code(d, 1n+n, r)
      +g0 = Cd.Grow.put(2, Cd.Exp.ref(e, False{}, n), n, 1n+n, d0)
      oe.trans(Cd.Exp.need(e, False{}, n, g0), g0, r, oe.need(e, False{}, n, g0), oe.trans(g0, d0, r, oe.grow(2, Cd.Exp.ref(e, False{}, n), n, 1n+n, d0), oe.ins_code(d, 1n+n, r)))
    case Nt.Ins.jump{+f, +es}: oe.jump(es, Cd.Word32.fn{f}, 0n, n, r)
    case Nt.Ins.goto{+e, +es}: oe.goto(es, e, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, r)
    case Nt.Ins.ret{+e}:
      +p1 = Cd.Put(Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r)
      oe.trans(Cd.Exp.need(e, True{}, n, p1), p1, r, oe.need(e, True{}, n, p1), oe.put(Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r))
    case Nt.Ins.trap{}: oe.ins(r, Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}})

# Public projections from OutExt (preserving exact external signatures)
def count_ok.ins_code(+c: Nt.Ins, +n: Nat, +r: Cd.Out, hr: CountOk(r)) -> CountOk(Cd.Ins.code(c, n, r)):
  oe.cnt(Cd.Ins.code(c, n, r), r, oe.ins_code(c, n, r), hr)

def out.top.need.ge(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out) -> Li.Le(Ex.Out.top(r), Ex.Out.top(Cd.Exp.need(e, ok, t, r))):
  oe.top(Cd.Exp.need(e, ok, t, r), r, oe.need(e, ok, t, r))

def out.top.fields_put.eq(es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out) -> {Ex.Out.top(Cd.Fields.put(es, i, t, r)) == Ex.Out.top(r) : Nat}:
  match es:
    case Nil{}: {==}
    case Con{+x, Nil{}}: Ex.out.top.ins(r, Cd.Instr{Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}})
    case Con{+x, Con{+y, +rest}}:
      +u = Cd.Exp.next(x, False{}, t)
      +v = Cd.Exp.next(y, False{}, u)
      Equal.trans(Nat, Ex.Out.top(Cd.Fields.put(Con{x, Con{y, rest}}, i, t, r)), Ex.Out.top(Cd.Fields.put(rest, 2n+i, v, r)), Ex.Out.top(r),
        Ex.out.top.ins(Cd.Fields.put(rest, 2n+i, v, r), Cd.Instr{Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), 0, Cd.Word32.k{U32.from_nat(i)}}),
        out.top.fields_put.eq(rest, 2n+i, v, r))

def out.top.cell_fields.ge(+t: Nt.Cell, +es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out) -> Li.Le(Ex.Out.top(r), Ex.Out.top(Cd.Cell.fields(t, es, i, r))):
  oe.top(Cd.Cell.fields(t, es, i, r), r, oe.cell_fields(t, es, i, r))

def out.top.grow.ge(+b: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +r: Cd.Out) ->
  K.P2(Li.Le(2n+t, Ex.Out.top(Cd.Grow.put(b, x, d, t, r))),
    K.P2(Li.Le(1n+d, Ex.Out.top(Cd.Grow.put(b, x, d, t, r))), Li.Le(Ex.Out.top(r), Ex.Out.top(Cd.Grow.put(b, x, d, t, r))))):
  +p = U32.add(14, U32.shln(b, 1n))
  +q = U32.inc(p)
  +l = Cd.Local(t)
  +no = GrowNo(d, r)
  +yes = Cd.Give(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, Cd.Reg.put(p, l, Cd.Go(Cd.Out.count(r), no)))
  +ask = Cd.Host.put(Cd.Status.pages(), Cd.Const(b, 0), Cd.Ref.local{1n+t}, Cd.Reg.put(q, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, Cd.Out.count(no), yes)))
  +sub1 = GrowSub(b, d, t, r)
  +ht_gs = oe.top(Cd.Grow.put(b, x, d, t, r), sub1, oe.grow.hi(b, x, d, t, r))
  +ht_gn = K.le.trans(Ex.Out.top(no), Ex.Out.top(sub1), Ex.Out.top(Cd.Grow.put(b, x, d, t, r)), oe.top(sub1, no, oe.grow.lo(b, d, t, r)), ht_gs)
  +gno = out.top.give.ge(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r)
  +gsub = out.top.give.ge(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask)
  (K.le.trans(2n+t, Ex.Out.top(sub1), Ex.Out.top(Cd.Grow.put(b, x, d, t, r)), K.p2.fst(Li.Le(2n+t, Ex.Out.top(sub1)), Li.Le(Ex.Out.top(ask), Ex.Out.top(sub1)), gsub), ht_gs),
   (K.le.trans(1n+d, Ex.Out.top(no), Ex.Out.top(Cd.Grow.put(b, x, d, t, r)), K.p2.fst(Li.Le(1n+d, Ex.Out.top(no)), Li.Le(Ex.Out.top(r), Ex.Out.top(no)), gno), ht_gn),
    K.le.trans(Ex.Out.top(r), Ex.Out.top(no), Ex.Out.top(Cd.Grow.put(b, x, d, t, r)), K.p2.snd(Li.Le(1n+d, Ex.Out.top(no)), Li.Le(Ex.Out.top(r), Ex.Out.top(no)), gno), ht_gn)))

def out.top.args_one.ge(+op: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out) -> Li.Le(Ex.Out.top(r), Ex.Out.top(Cd.Args.one(op, x, i, t, r))):
  oe.top(Cd.Args.one(op, x, i, t, r), r, oe.args_one(op, x, i, t, r))

def out.top.args_two.ge(+op: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out) -> Li.Le(Ex.Out.top(r), Ex.Out.top(Cd.Args.two(op, x, y, i, t, r))):
  oe.top(Cd.Args.two(op, x, y, i, t, r), r, oe.args_two(op, x, y, i, t, r))

def out.top.call.ge(es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out) ->
  K.P2(Li.Le(1n+d, Ex.Out.top(Cd.Call.put(es, f, d, i, t, r))), Li.Le(Ex.Out.top(r), Ex.Out.top(Cd.Call.put(es, f, d, i, t, r)))):
  match es:
    case Nil{}:
      +l = Cd.Last(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r)
      (K.p2.fst(Li.Le(1n+d, Ex.Out.top(Cd.Out.uses(l, d))), Li.Le(Ex.Out.top(l), Ex.Out.top(Cd.Out.uses(l, d))), out.top.uses.ge(l, d)),
       oe.top(Cd.Call.put(Nil{}, f, d, i, t, r), r, oe.call(Nil{}, f, d, i, t, r)))
    case Con{+x, Nil{}}:
      +l = Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r)
      +u0 = Cd.Out.uses(l, d)
      (K.le.trans(1n+d, Ex.Out.top(u0), Ex.Out.top(Cd.Call.put(Con{x, Nil{}}, f, d, i, t, r)),
         K.p2.fst(Li.Le(1n+d, Ex.Out.top(u0)), Li.Le(Ex.Out.top(l), Ex.Out.top(u0)), out.top.uses.ge(l, d)),
         out.top.need.ge(x, False{}, t, u0)),
       oe.top(Cd.Call.put(Con{x, Nil{}}, f, d, i, t, r), r, oe.call(Con{x, Nil{}}, f, d, i, t, r)))
    case Con{+x, Con{+y, Nil{}}}:
      +c1 = Cd.Call.put(Con{y, Nil{}}, f, d, 1n+i, t, r)
      +rec = out.top.call.ge(Con{y, Nil{}}, f, d, 1n+i, t, r)
      +hd = K.p2.fst(Li.Le(1n+d, Ex.Out.top(c1)), Li.Le(Ex.Out.top(r), Ex.Out.top(c1)), rec)
      +hr = K.p2.snd(Li.Le(1n+d, Ex.Out.top(c1)), Li.Le(Ex.Out.top(r), Ex.Out.top(c1)), rec)
      +ha = out.top.args_one.ge(Ma.Op.call_arg{}, x, i, t, c1)
      (K.le.trans(1n+d, Ex.Out.top(c1), Ex.Out.top(Cd.Call.put(Con{x, Con{y, Nil{}}}, f, d, i, t, r)), hd, ha),
       K.le.trans(Ex.Out.top(r), Ex.Out.top(c1), Ex.Out.top(Cd.Call.put(Con{x, Con{y, Nil{}}}, f, d, i, t, r)), hr, ha))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +c1 = Cd.Call.put(Con{z, rest}, f, d, 2n+i, t, r)
      +rec = out.top.call.ge(Con{z, rest}, f, d, 2n+i, t, r)
      +hd = K.p2.fst(Li.Le(1n+d, Ex.Out.top(c1)), Li.Le(Ex.Out.top(r), Ex.Out.top(c1)), rec)
      +hr = K.p2.snd(Li.Le(1n+d, Ex.Out.top(c1)), Li.Le(Ex.Out.top(r), Ex.Out.top(c1)), rec)
      +ha = out.top.args_two.ge(Ma.Op.call_arg_two{}, x, y, i, t, c1)
      (K.le.trans(1n+d, Ex.Out.top(c1), Ex.Out.top(Cd.Call.put(Con{x, Con{y, Con{z, rest}}}, f, d, i, t, r)), hd, ha),
       K.le.trans(Ex.Out.top(r), Ex.Out.top(c1), Ex.Out.top(Cd.Call.put(Con{x, Con{y, Con{z, rest}}}, f, d, i, t, r)), hr, ha))

def out.top.ins_code.ge(+c: Nt.Ins, +n: Nat, +r: Cd.Out) -> Li.Le(Ex.Out.top(r), Ex.Out.top(Cd.Ins.code(c, n, r))):
  oe.top(Cd.Ins.code(c, n, r), r, oe.ins_code(c, n, r))

def peel.call(+es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out) -> Ex.Peel(Cd.Call.put(es, f, d, i, t, r), r):
  oe.peel(Cd.Call.put(es, f, d, i, t, r), r, oe.call(es, f, d, i, t, r))

def peel.grow(+b: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +r: Cd.Out) -> Ex.Peel(Cd.Grow.put(b, x, d, t, r), r):
  oe.peel(Cd.Grow.put(b, x, d, t, r), r, oe.grow(b, x, d, t, r))

def peel.ins_code(+c: Nt.Ins, +n: Nat, +r: Cd.Out) -> Ex.Peel(Cd.Ins.code(c, n, r), r):
  oe.peel(Cd.Ins.code(c, n, r), r, oe.ins_code(c, n, r))

# Suffix splitting for InstrWordsOk matching Peel
def instr_words_ok.ins(+r: Cd.Out, +i: Cd.Instr, +n: Re.Nums,
  h: InstrWordsOk(Ex.Out.xs(Cd.Out.ins(r, i)), n)) -> K.P2(InstrOk(i, n), InstrWordsOk(Ex.Out.xs(r), n)):
  (%Ex.out.xs.ins(r, i) : InstrWordsOk(_, n); h)

def instr_words_ok.uses(+r: Cd.Out, +d: Nat, +n: Re.Nums,
  h: InstrWordsOk(Ex.Out.xs(Cd.Out.uses(r, d)), n)) -> InstrWordsOk(Ex.Out.xs(r), n):
  (%Ex.out.xs.uses(r, d) : InstrWordsOk(_, n); h)

# Any function in fs taking >= k arguments bounds k < Fun.limit() and k <= top
def fun.any_takes.if(le: Bool, +g: Nt.Fn, +m0: Nat, +c0: Nt.Ins, +rest: List<&2, Nt.Fun>,
  +all_fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +top: Nat, +k: Nat,
  ele: {Nat.is_le(k, m0) == le : Bool},
  +hlt_m0: {Nat.is_lt(m0, Nt.Fun.limit()) == True{} : Bool},
  +hl0: Li.Le(Body.top(Cd.Fun.body(Nt.Fun{g, m0, c0})), top),
  ha: {Bool.or(le, Nt.Fun.any_takes(rest, k)) == True{} : Bool},
  rec: {Nt.Fun.any_takes(rest, k) == True{} : Bool} -> K.P2({Nat.is_lt(k, Nt.Fun.limit()) == True{} : Bool}, Li.Le(k, top))) ->
  K.P2({Nat.is_lt(k, Nt.Fun.limit()) == True{} : Bool}, Li.Le(k, top)):
  match le ele ha:
    case True{} +hle _:
      +hl1 : Li.Le(Ex.Out.top(Cd.Ins.code(c0, m0, Cd.Out{0, m0, Nil{}})), top) =
        (%out.body.top(Cd.Ins.code(c0, m0, Cd.Out{0, m0, Nil{}}), g, m0) : Li.Le(_, top); hl0)
      +hm_top = K.le.trans(m0, Ex.Out.top(Cd.Ins.code(c0, m0, Cd.Out{0, m0, Nil{}})), top,
        out.top.ins_code.ge(c0, m0, Cd.Out{0, m0, Nil{}}), hl1)
      (K.le.lt(k, Nt.Fun.limit(), K.le.trans(1n+k, 1n+m0, Nt.Fun.limit(), hle, K.lt.le(m0, Nt.Fun.limit(), hlt_m0))),
       K.le.trans(k, m0, top, hle, hm_top))
    case False{} _ hr:
      rec(hr)

def fun.any_takes.bound(gs: List<&2, Nt.Fun>, +all_fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +top: Nat, +k: Nat,
  +hv: {Nt.Fun.all_valid(gs, all_fs, ds) == True{} : Bool},
  +hl: Pk.BodiesLocalsLe(FunsBodies(gs), top),
  ha: {Nt.Fun.any_takes(gs, k) == True{} : Bool}) ->
  K.P2({Nat.is_lt(k, Nt.Fun.limit()) == True{} : Bool}, Li.Le(k, top)):
  match gs hv hl ha:
    case Nil{} _ _ hf:
      K.ff(K.P2({Nat.is_lt(k, Nt.Fun.limit()) == True{} : Bool}, Li.Le(k, top)), hf)
    case Con{Nt.Fun{+g, +m0, +c0}, +rest} +hv0 +hl0 +ha0:
      +b0 = Cd.Fun.body(Nt.Fun{g, m0, c0})
      +hv_head = K.and.l(Nat.is_lt(m0, Nt.Fun.limit()) && Nt.Ins.is_valid(c0, m0, all_fs, ds, Nt.Fn.depth(g, ds)), Nt.Fun.all_valid(rest, all_fs, ds), hv0)
      +hv_rest = K.and.r(Nat.is_lt(m0, Nt.Fun.limit()) && Nt.Ins.is_valid(c0, m0, all_fs, ds, Nt.Fn.depth(g, ds)), Nt.Fun.all_valid(rest, all_fs, ds), hv0)
      fun.any_takes.if(Nat.is_le(k, m0), g, m0, c0, rest, all_fs, ds, top, k, {==},
        K.and.l(Nat.is_lt(m0, Nt.Fun.limit()), Nt.Ins.is_valid(c0, m0, all_fs, ds, Nt.Fn.depth(g, ds)), hv_head),
        bodies.locals.head(b0, FunsBodies(rest), top, hl0),
        ha0,
        hr => fun.any_takes.bound(rest, all_fs, ds, top, k, hv_rest, bodies.locals.tail(b0, FunsBodies(rest), top, hl0), hr))

# Complete function lookup from ProgEnv
def ProgBody(+all_fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +top: Nat, +n: Re.Nums, +m: Mm.Buffers,
  +f: Nt.Fn, +arity: Nat, +body: Nt.Ins) -> Data:
  +out = Cd.Ins.code(body, arity, Cd.Out{0, arity, Nil{}})
  Sigma<&2, &2, U32, at_f =>
    K.P2(Re.Place.at(n, f, at_f),
      K.P2({Nat.is_lt(arity, Nt.Fun.limit()) == True{} : Bool},
        K.P2({Nt.Ins.is_valid(body, arity, all_fs, ds, Nt.Fn.depth(f, ds)) == True{} : Bool},
          K.P2(Li.Le(Ex.Out.top(out), top),
            K.P2(InstrWordsOk(Ex.Out.xs(out), n),
              K.P2(F.At(m, 3, at_f, U32.from_nat(arity)),
                Bl.Block(Ex.Out.xs(out), n, m, U32.add(at_f, 1), U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(out))), 2n)))))))))>

def prog.valid.funs(c: Rp.Source, +ds: List<&2, Nat>,
  h: {Nt.Program.is_valid(Rp.Source.program(c), ds) == True{} : Bool}) ->
  {Nt.Fun.all_valid(Program.funs(c), Program.funs(c), ds) == True{} : Bool}:
  match c h:
    case Rp.Source{+rs, +ss, +ps} +h0:
      +all_ps : List<&2, Nt.Part> = Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, rs, ss)}, ps}
      +fs = Program.funs(Rp.Source{rs, ss, ps})
      K.and.r((Nt.Parts.are_named(all_ps) && Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n)) && Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n),
        Nt.Fun.all_valid(fs, fs, ds), h0)

def body_in.unpack.of(+xs: List<&2, Cd.Instr>, +arity: Nat, +n: Re.Nums, +m: Mm.Buffers, +f: Nt.Fn, +at_f: U32,
  hpl: Re.Place.at(n, f, at_f),
  hb: K.P2(F.At(m, 3, at_f, U32.from_nat(arity)),
    Bl.Block(xs, n, m, U32.add(at_f, 1), U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n))))) ->
  Sigma<&2, &2, U32, at0 =>
    K.P2(Re.Place.at(n, f, at0),
      K.P2(F.At(m, 3, at0, U32.from_nat(arity)),
        Bl.Block(xs, n, m, U32.add(at0, 1), U32.add(U32.add(at0, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n)))))>:
  (hf_at, hbl) = hb
  (at_f, (hpl, (hf_at, hbl)))

def body_in.unpack(+o: Cd.Out, +f: Nt.Fn, +arity: Nat, +n: Re.Nums, +m: Mm.Buffers,
  hc: CountOk(o),
  hbi: Ly.BodyIn(n, m, Cd.Out.body(o, f, arity))) ->
  Sigma<&2, &2, U32, at_f =>
    K.P2(Re.Place.at(n, f, at_f),
      K.P2(F.At(m, 3, at_f, U32.from_nat(arity)),
        Bl.Block(Ex.Out.xs(o), n, m, U32.add(at_f, 1), U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(o))), 2n)))))>:
  match o hc hbi:
    case Cd.Out{+cnt, +top, +xs} +hc0 Tuple{+at_f, Tuple{hpl, hcode}}:
      body_in.unpack.of(xs, arity, n, m, f, at_f, hpl, Ly.out.body.block(cnt, top, xs, f, arity, n, m, at_f, hc0, hcode))

def prog_env.lookup.done(+all_fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +top: Nat, +n: Re.Nums, +m: Mm.Buffers,
  +f: Nt.Fn, +f0: Nt.Fn, +arity: Nat, +body: Nt.Ins,
  ef0: {f0 == f : Nt.Fn},
  hlt: {Nat.is_lt(arity, Nt.Fun.limit()) == True{} : Bool},
  hvi: {Nt.Ins.is_valid(body, arity, all_fs, ds, Nt.Fn.depth(f, ds)) == True{} : Bool},
  hl1: Li.Le(Ex.Out.top(Cd.Ins.code(body, arity, Cd.Out{0, arity, Nil{}})), top),
  hiw: InstrWordsOk(Ex.Out.xs(Cd.Ins.code(body, arity, Cd.Out{0, arity, Nil{}})), n),
  hu: Sigma<&2, &2, U32, at_f =>
    K.P2(Re.Place.at(n, f, at_f),
      K.P2(F.At(m, 3, at_f, U32.from_nat(arity)),
        Bl.Block(Ex.Out.xs(Cd.Ins.code(body, arity, Cd.Out{0, arity, Nil{}})), n, m, U32.add(at_f, 1),
          U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Ex.Out.xs(Cd.Ins.code(body, arity, Cd.Out{0, arity, Nil{}})))), 2n)))))>) ->
  K.P2({f0 == f : Nt.Fn}, ProgBody(all_fs, ds, top, n, m, f, arity, body)):
  (+at_f, (hplat, (hf_at, hbl))) = hu
  (ef0, (at_f, (hplat, (hlt, (hvi, (hl1, (hiw, (hf_at, hbl))))))))

def prog_env.lookup.of(+all_fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +top: Nat, +n: Re.Nums, +m: Mm.Buffers,
  +f: Nt.Fn, +f0: Nt.Fn, +arity: Nat, +body: Nt.Ins,
  hp: K.P2({f0 == f : Nt.Fn}, FunProps(all_fs, ds, top, n, m, f, arity, body))) ->
  K.P2({f0 == f : Nt.Fn}, ProgBody(all_fs, ds, top, n, m, f, arity, body)):
  (ef0, (hlt, (hvi, (hl1, (hwp, (hwl, hbi0)))))) = hp
  +out = Cd.Ins.code(body, arity, Cd.Out{0, arity, Nil{}})
  +hiw = body.instr_words_ok(out, f, arity, n, hwp, hwl)
  prog_env.lookup.done(all_fs, ds, top, n, m, f, f0, arity, body, ef0, hlt, hvi, hl1, hiw,
    body_in.unpack(out, f, arity, n, m, count_ok.ins_code(body, arity, Cd.Out{0, arity, Nil{}}, {==}), hbi0))

def prog_env.funs_props.of(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +n: Re.Nums, +m: Mm.Buffers,
  +hval: {Nt.Program.is_valid(Rp.Source.program(c), ds) == True{} : Bool},
  +hloc: Pk.BodiesLocalsLe(Ls.Source.bodies(c), top),
  +hpl: Ln.BodiesPlaces(Ls.Source.bodies(c), n),
  +hlab: Ln.BodiesLabels(Ls.Source.bodies(c), n),
  +hbi: Ly.BodiesIn(Ls.Source.bodies(c), n, m),
  sp: Sigma<&2, &2, List<&2, Cd.Body>, a => Sigma<&2, &2, List<&2, Cd.Body>, b =>
    K.P2({Ls.Source.bodies(c) == List.append(&2, Cd.Body, a, b) : List<&2, Cd.Body>},
      {FunsBodies(Program.funs(c)) == List.append(&2, Cd.Body, b, a) : List<&2, Cd.Body>})>>) ->
  K.P2({Nt.Fun.all_valid(Program.funs(c), Program.funs(c), ds) == True{} : Bool},
    K.P2(Pk.BodiesLocalsLe(FunsBodies(Program.funs(c)), top),
      K.P2(Ln.BodiesPlaces(FunsBodies(Program.funs(c)), n),
        K.P2(Ln.BodiesLabels(FunsBodies(Program.funs(c)), n),
          Ly.BodiesIn(FunsBodies(Program.funs(c)), n, m))))):
  (+a, (+b, (+esrc, +efun))) = sp
  +hloc_ab : Pk.BodiesLocalsLe(List.append(&2, Cd.Body, a, b), top) = (%esrc : Pk.BodiesLocalsLe(_, top); hloc)
  +hpl_ab : Ln.BodiesPlaces(List.append(&2, Cd.Body, a, b), n) = (%esrc : Ln.BodiesPlaces(_, n); hpl)
  +hlab_ab : Ln.BodiesLabels(List.append(&2, Cd.Body, a, b), n) = (%esrc : Ln.BodiesLabels(_, n); hlab)
  +hbi_ab : Ly.BodiesIn(List.append(&2, Cd.Body, a, b), n, m) = (%esrc : Ly.BodiesIn(_, n, m); hbi)
  +hval_f = prog.valid.funs(c, ds, hval)
  (hval_f,
    ((%Equal.sym(List<&2, Cd.Body>, FunsBodies(Program.funs(c)), List.append(&2, Cd.Body, b, a), efun) : Pk.BodiesLocalsLe(_, top);
      locals.app.i(b, a, top, locals.app.r(a, b, top, hloc_ab), locals.app.l(a, b, top, hloc_ab))),
     ((%Equal.sym(List<&2, Cd.Body>, FunsBodies(Program.funs(c)), List.append(&2, Cd.Body, b, a), efun) : Ln.BodiesPlaces(_, n);
       places.app.i(b, a, n, places.app.r(a, b, n, hpl_ab), places.app.l(a, b, n, hpl_ab))),
      ((%Equal.sym(List<&2, Cd.Body>, FunsBodies(Program.funs(c)), List.append(&2, Cd.Body, b, a), efun) : Ln.BodiesLabels(_, n);
        labels.app.i(b, a, n, labels.app.r(a, b, n, hlab_ab), labels.app.l(a, b, n, hlab_ab))),
       (%Equal.sym(List<&2, Cd.Body>, FunsBodies(Program.funs(c)), List.append(&2, Cd.Body, b, a), efun) : Ly.BodiesIn(_, n, m);
        bin.app.i(b, a, n, m, bin.app.r(a, b, n, m, hbi_ab), bin.app.l(a, b, n, m, hbi_ab)))))))

def prog_env.funs_props(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +m: Mm.Buffers,
  henv: ProgEnv(c, ds, top, ps, ls, m)) ->
  K.P2({Nt.Fun.all_valid(Program.funs(c), Program.funs(c), ds) == True{} : Bool},
    K.P2(Pk.BodiesLocalsLe(FunsBodies(Program.funs(c)), top),
      K.P2(Ln.BodiesPlaces(FunsBodies(Program.funs(c)), Re.Nums{ps, ls}),
        K.P2(Ln.BodiesLabels(FunsBodies(Program.funs(c)), Re.Nums{ps, ls}),
          Ly.BodiesIn(FunsBodies(Program.funs(c)), Re.Nums{ps, ls}, m))))):
  (hval, (_, (_, (hloc, (hpl, (_, (hlab, (_, hbi)))))))) = henv
  prog_env.funs_props.of(c, ds, top, Re.Nums{ps, ls}, m, hval, hloc, hpl, hlab, hbi, source.bodies.split(c))

def prog_env.lookup.run(+fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +top: Nat, +n: Re.Nums, +m: Mm.Buffers,
  +f: Nt.Fn, +f0: Nt.Fn, +arity: Nat, +body: Nt.Ins,
  hfind: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f0, arity, body}} : Maybe<&2, Nt.Fun>},
  hfp: K.P2({Nt.Fun.all_valid(fs, fs, ds) == True{} : Bool},
    K.P2(Pk.BodiesLocalsLe(FunsBodies(fs), top),
      K.P2(Ln.BodiesPlaces(FunsBodies(fs), n),
        K.P2(Ln.BodiesLabels(FunsBodies(fs), n),
          Ly.BodiesIn(FunsBodies(fs), n, m)))))) ->
  K.P2({f0 == f : Nt.Fn}, ProgBody(fs, ds, top, n, m, f, arity, body)):
  (hv, (hloc, (hpl, (hlab, hbi)))) = hfp
  prog_env.lookup.of(fs, ds, top, n, m, f, f0, arity, body,
    fun.find.props(fs, fs, ds, top, n, m, f, f0, arity, body, hv, hloc, hpl, hlab, hbi, hfind))

def prog_env.lookup(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +m: Mm.Buffers,
  +f: Nt.Fn, +f0: Nt.Fn, +arity: Nat, +body: Nt.Ins,
  henv: ProgEnv(c, ds, top, ps, ls, m),
  hfind: {Nt.Fun.find(Program.funs(c), f) == Some{Nt.Fun{f0, arity, body}} : Maybe<&2, Nt.Fun>}) ->
  K.P2({f0 == f : Nt.Fn}, ProgBody(Program.funs(c), ds, top, Re.Nums{ps, ls}, m, f, arity, body)):
  prog_env.lookup.run(Program.funs(c), ds, top, Re.Nums{ps, ls}, m, f, f0, arity, body, hfind,
    prog_env.funs_props(c, ds, top, ps, ls, m, henv))

def prog_env.any_takes.of(+fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +top: Nat, +n: Re.Nums, +m: Mm.Buffers, +k: Nat,
  ha: {Nt.Fun.any_takes(fs, k) == True{} : Bool},
  hfp: K.P2({Nt.Fun.all_valid(fs, fs, ds) == True{} : Bool},
    K.P2(Pk.BodiesLocalsLe(FunsBodies(fs), top),
      K.P2(Ln.BodiesPlaces(FunsBodies(fs), n),
        K.P2(Ln.BodiesLabels(FunsBodies(fs), n),
          Ly.BodiesIn(FunsBodies(fs), n, m)))))) ->
  K.P2({Nat.is_lt(k, Nt.Fun.limit()) == True{} : Bool}, Li.Le(k, top)):
  (hv, (hloc, _)) = hfp
  fun.any_takes.bound(fs, fs, ds, top, k, hv, hloc, ha)

def prog_env.any_takes(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +m: Mm.Buffers, +k: Nat,
  henv: ProgEnv(c, ds, top, ps, ls, m),
  ha: {Nt.Fun.any_takes(Program.funs(c), k) == True{} : Bool}) ->
  K.P2({Nat.is_lt(k, Nt.Fun.limit()) == True{} : Bool}, Li.Le(k, top)):
  prog_env.any_takes.of(Program.funs(c), ds, top, Re.Nums{ps, ls}, m, k, ha,
    prog_env.funs_props(c, ds, top, ps, ls, m, henv))

# Section 3b: Wd.is_const -> Re.Ok, Cell.fits -> Re.Held, and ScrubExp/ScrubTest -> ExpOk/TestOk
# ----------------------------------------------------------------------------------------------

def op.fit.some(ok: Bool, +w: Nt.Wd, h: {Maybe.is_some(&2, Nt.Wd, Nt.Op.fit(ok, w)) == True{} : Bool}) ->
  {Nt.Op.fit(ok, w) == Some{w} : Maybe<&2, Nt.Wd>}:
  match ok h:
    case True{} _: {==}
    case False{} hf: K.ff({Nt.Op.fit(False{}, w) == Some{w} : Maybe<&2, Nt.Wd>}, hf)

def wd.fit.is_some(w: Nt.Wd, h: {Maybe.is_some(&2, Nt.Wd, Nt.Wd.fit(w)) == True{} : Bool}) ->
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

def cell.limit.fits18(+m: Nat, h: {Nat.is_le(m, Nt.Cell.limit()) == True{} : Bool}) -> {N.fits(18n, m) == True{} : Bool}:
  N.fits.le(18n, m, Nt.Cell.limit(), h, {==})

def wd.is_const.ok.ptr(t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +n: Re.Nums,
  hconst: {Nt.Wd.is_const(Nt.Wd.ptr{t, d, a, u}) == True{} : Bool},
  href: RefWordsOk(Cd.Wd.ref(Nt.Wd.ptr{t, d, a, u}), n)) -> Re.Ok(n, Nt.Wd.ptr{t, d, a, u}):
  match t hconst href:
    case Nt.Cell.ctor{+k, +m} +hc Tuple{_, hlab}:
      +h1 = K.and.l(Nat.is_lt(0n, m) && Nat.is_lt(m, 16n), Nt.Nat.fits8(a), hc)
      +ha = K.and.r(Nat.is_lt(0n, m) && Nat.is_lt(m, 16n), Nt.Nat.fits8(a), hc)
      +h0 = K.and.l(Nat.is_lt(0n, m), Nat.is_lt(m, 16n), h1)
      +h16 = K.and.r(Nat.is_lt(0n, m), Nat.is_lt(m, 16n), h1)
      +hfit : {Nt.Wd.fit(Nt.Wd.ptr{Nt.Cell.ctor{k, m}, d, a, u}) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k, m}, d, a, u}} : Maybe<&2, Nt.Wd>} =
        (%Equal.sym(Bool, Nt.Nat.fits8(a), True{}, ha) : {Nt.Op.fit(_, Nt.Wd.ptr{Nt.Cell.ctor{k, m}, d, a, u}) == Some{Nt.Wd.ptr{Nt.Cell.ctor{k, m}, d, a, u}} : Maybe<&2, Nt.Wd>}; {==})
      (hfit, (hlab, (h0, h16)))
    case Nt.Cell.pair{+q} hc _:
      (wd.fit.is_some(Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}, hc), Unit{})
    case Nt.Cell.con{} hc _:
      (wd.fit.is_some(Nt.Wd.ptr{Nt.Cell.con{}, d, a, u}, hc), Unit{})
    case Nt.Cell.fun{} hc _:
      (wd.fit.is_some(Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u}, hc), Unit{})
    case Nt.Cell.exp{} hc _:
      (wd.fit.is_some(Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u}, hc), Unit{})
    case Nt.Cell.frame{} hc _:
      (wd.fit.is_some(Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}, hc), Unit{})

def wd.is_const.ok(w: Nt.Wd, +n: Re.Nums,
  hconst: {Nt.Wd.is_const(w) == True{} : Bool},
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
    case Nt.Wd.hdr{+m, _} hc Tuple{hpl, _}: ({==}, (cell.limit.fits18(m, hc), hpl))
    case Nt.Wd.fwd{+a} hc _: (wd.fit.is_some(Nt.Wd.fwd{a}, hc), Unit{})
    case Nt.Wd.adr{+a} hc _: (wd.fit.is_some(Nt.Wd.adr{a}, hc), Unit{})
    case Nt.Wd.num{+m} hc _: (wd.fit.is_some(Nt.Wd.num{m}, hc), Unit{})
    case Nt.Wd.arr{+a, +s, +k, +u} hf _: K.ff(Re.Ok(n, Nt.Wd.arr{a, s, k, u}), hf)
    case Nt.Wd.flat{+fws, +fpg} hf _: K.ff(Re.Ok(n, Nt.Wd.flat{fws, fpg}), hf)
    case Nt.Wd.slot{+a, +m} hf _: K.ff(Re.Ok(n, Nt.Wd.slot{a, m}), hf)
    case Nt.Wd.raw{+bs} hf _: K.ff(Re.Ok(n, Nt.Wd.raw{bs}), hf)

# WdCountOk: every word in a valid state has Wd.count(w) < 16n
def WdCountOk(w: Nt.Wd) -> Bool:
  Nat.is_lt(Nt.Wd.count(w), 16n)

def AllCountOk(ws: List<&2, Nt.Wd>) -> Data:
  match ws:
    case Nil{}: Unit
    case Con{w, rest}: K.P2({WdCountOk(w) == True{} : Bool}, AllCountOk(rest))

def held.count_ok(t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +n: Re.Nums, h: Re.Held(n, t)) ->
  {WdCountOk(Nt.Wd.ptr{t, d, a, u}) == True{} : Bool}:
  match t h:
    case Nt.Cell.ctor{_, _} Tuple{_, Tuple{_, h16}}: h16
    case Nt.Cell.pair{_} _: {==}
    case Nt.Cell.con{} _: {==}
    case Nt.Cell.fun{} _: {==}
    case Nt.Cell.exp{} _: {==}
    case Nt.Cell.frame{} _: {==}

def re_is.count_ok(w: Nt.Wd, +n: Re.Nums, +lo: U32, +hi: U32, h: Re.Is(n, w, lo, hi)) ->
  {WdCountOk(w) == True{} : Bool}:
  match w h:
    case Nt.Wd.ptr{t, +d, +a, +u} Tuple{Tuple{_, hh}, _}: held.count_ok(t, d, a, u, n, hh)
    case Nt.Wd.ctor{_} _: {==}
    case Nt.Wd.odd{_} _: {==}
    case Nt.Wd.lab{_} _: {==}
    case Nt.Wd.rfl{} _: {==}
    case Nt.Wd.opq{} _: {==}
    case Nt.Wd.nil{} _: {==}
    case Nt.Wd.nat{0n} _: {==}
    case Nt.Wd.nat{1n+_} _: {==}
    case Nt.Wd.word{0n, _} _: {==}
    case Nt.Wd.word{1n+_, _} _: {==}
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

def words.all_count_ok(ws: List<&2, Nt.Wd>, +n: Re.Nums, +m: Mm.Buffers, +b: U32, +k: Nat,
  h: St.Words(ws, n, m, b, k)) -> AllCountOk(ws):
  match ws h:
    case Nil{} _: Unit{}
    case Con{+w, +rest} Tuple{Tuple{+lo, Tuple{+hi, Tuple{his, _}}}, hrest}:
      (re_is.count_ok(w, n, lo, hi, his), words.all_count_ok(rest, n, m, b, 1n+k, hrest))

def all_count_ok.get(ws: List<&2, Nt.Wd>, i: Nat, +w: Nt.Wd,
  ha: AllCountOk(ws), hg: {Nt.Wds.get(ws, i) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {WdCountOk(w) == True{} : Bool}:
  match ws i ha hg:
    case Nil{} _ _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Con{+x, _} 0n Tuple{hx, _} h0:
      %K.some.inj(Nt.Wd, x, w, h0) : {WdCountOk(_) == True{} : Bool}
      hx
    case Con{_, +rest} 1n+p Tuple{_, hr} h0:
      all_count_ok.get(rest, p, w, hr, h0)

def all_count_ok.mem_get.of(mw: Maybe<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +i: Nat,
  ha: AllCountOk(ws), em: {Nt.Wds.get(ws, i) == mw : Maybe<&2, Nt.Wd>}) ->
  {WdCountOk(Maybe.default(&2, Nt.Wd, mw, Nt.Wd.raw{Nil{}})) == True{} : Bool}:
  match mw em:
    case Some{+w} e0: all_count_ok.get(ws, i, w, ha, e0)
    case None{} _: {==}

def all_count_ok.mem_get(+ws: List<&2, Nt.Wd>, +i: Nat, ha: AllCountOk(ws)) ->
  {WdCountOk(Nt.Mem.get(ws, i)) == True{} : Bool}:
  all_count_ok.mem_get.of(Nt.Wds.get(ws, i), ws, i, ha, {==})

def wd.is_const.count_ok.ptr(t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool,
  hc: {Nt.Wd.is_const(Nt.Wd.ptr{t, d, a, u}) == True{} : Bool}) ->
  {WdCountOk(Nt.Wd.ptr{t, d, a, u}) == True{} : Bool}:
  match t hc:
    case Nt.Cell.ctor{_, +m} +hc0:
      K.and.r(Nat.is_lt(0n, m), Nat.is_lt(m, 16n), K.and.l(Nat.is_lt(0n, m) && Nat.is_lt(m, 16n), Nt.Nat.fits8(a), hc0))
    case Nt.Cell.pair{_} _: {==}
    case Nt.Cell.con{} _: {==}
    case Nt.Cell.fun{} _: {==}
    case Nt.Cell.exp{} _: {==}
    case Nt.Cell.frame{} _: {==}

def wd.is_const.count_ok(w: Nt.Wd, hc: {Nt.Wd.is_const(w) == True{} : Bool}) -> {WdCountOk(w) == True{} : Bool}:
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

def wd.count_ok.with_u(w: Nt.Wd, +b: Bool, h: {WdCountOk(w) == True{} : Bool}) ->
  {WdCountOk(Nt.Wd.with_u(w, b)) == True{} : Bool}:
  match w h:
    case Nt.Wd.ptr{t, d, a, _} h0:
      match t h0:
        case Nt.Cell.ctor{_, _} h1: h1
        case Nt.Cell.pair{_} _: {==}
        case Nt.Cell.con{} _: {==}
        case Nt.Cell.fun{} _: {==}
        case Nt.Cell.exp{} _: {==}
        case Nt.Cell.frame{} _: {==}
    case Nt.Wd.arr{_, _, _, _} _: {==}
    case Nt.Wd.ctor{_} _: {==}
    case Nt.Wd.odd{_} _: {==}
    case Nt.Wd.lab{_} _: {==}
    case Nt.Wd.rfl{} _: {==}
    case Nt.Wd.opq{} _: {==}
    case Nt.Wd.nil{} _: {==}
    case Nt.Wd.nat{0n} _: {==}
    case Nt.Wd.nat{1n+_} _: {==}
    case Nt.Wd.word{0n, _} _: {==}
    case Nt.Wd.word{1n+_, _} _: {==}
    case Nt.Wd.u32{_} _: {==}
    case Nt.Wd.fun{_} _: {==}
    case Nt.Wd.exp{_} _: {==}
    case Nt.Wd.none{} _: {==}
    case Nt.Wd.hdr{_, _} _: {==}
    case Nt.Wd.fwd{_} _: {==}
    case Nt.Wd.adr{_} _: {==}
    case Nt.Wd.num{_} _: {==}
    case Nt.Wd.flat{_, _} _: {==}
    case Nt.Wd.slot{_, _} _: {==}
    case Nt.Wd.raw{_} _: {==}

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

def mem.load.if.count_ok(ok: Bool, +ws: List<&2, Nt.Wd>, +a: Nat, +w: Nt.Wd,
  ha: AllCountOk(ws), h: {Nt.Mem.load.if(ok, ws, a) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {WdCountOk(w) == True{} : Bool}:
  match ok h:
    case True{} h0:
      %K.some.inj(Nt.Wd, Nt.Mem.get(ws, a), w, h0) : {WdCountOk(_) == True{} : Bool}
      all_count_ok.mem_get(ws, a, ha)
    case False{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)

def mem.load.count_ok(+ws: List<&2, Nt.Wd>, +pg: Nat, xw: Nt.Wd, +i: Nat, +w: Nt.Wd,
  ha: AllCountOk(ws), h: {Nt.Mem.load(ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {WdCountOk(w) == True{} : Bool}:
  match xw h:
    case Nt.Wd.ptr{_, _, +a, _} h0: mem.load.if.count_ok(Nt.Mem.has(Nat.add(i, a), pg), ws, Nat.add(i, a), w, ha, h0)
    case Nt.Wd.adr{+a} h0: mem.load.if.count_ok(Nt.Mem.has(Nat.add(i, a), pg), ws, Nat.add(i, a), w, ha, h0)
    case Nt.Wd.ctor{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.odd{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.lab{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.rfl{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.opq{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.nil{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.nat{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.word{_, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.u32{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.fun{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.exp{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.none{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.hdr{_, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.fwd{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.num{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.arr{_, _, _, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.flat{_, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.slot{_, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.raw{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)

def nat.wd.count_ok(m: Nat) -> {WdCountOk(Nt.Wd.nat{m}) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+_: {==}

def word.wd.count_ok(m: Nat, +t: Word(m)) -> {WdCountOk(Nt.Wd.word{m, t}) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+_: {==}

def wd.part.count_ok(xw: Nt.Wd, i: Nat, +w: Nt.Wd, h: {Nt.Wd.part(xw, i) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {WdCountOk(w) == True{} : Bool}:
  match xw i h:
    case Nt.Wd.nat{1n++m} 0n h0:
      %K.some.inj(Nt.Wd, Nt.Wd.nat{m}, w, h0) : {WdCountOk(_) == True{} : Bool}
      nat.wd.count_ok(m)
    case Nt.Wd.word{1n+_, WCon{b, _}} 0n h0:
      %K.some.inj(Nt.Wd, Nt.Wd.ctor{Nt.Name.bool(b)}, w, h0) : {WdCountOk(_) == True{} : Bool}
      {==}
    case Nt.Wd.word{1n++m, WCon{_, +t}} 1n h0:
      %K.some.inj(Nt.Wd, Nt.Wd.word{m, t}, w, h0) : {WdCountOk(_) == True{} : Bool}
      word.wd.count_ok(m, t)
    case Nt.Wd.u32{x} 0n h0:
      %K.some.inj(Nt.Wd, Nt.Wd.word{32n, x}, w, h0) : {WdCountOk(_) == True{} : Bool}
      {==}
    case Nt.Wd.ptr{_, _, _, _} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.ctor{_} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.odd{_} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.lab{_} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.rfl{} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.opq{} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.nil{} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.nat{0n} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.nat{1n+_} 1n+_ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.word{0n, _} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.word{1n+_, WCon{_, _}} 2n+_ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.u32{_} 1n+_ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.fun{_} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.exp{_} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.none{} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.hdr{_, _} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.fwd{_} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.adr{_} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.num{_} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.arr{_, _, _, _} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.flat{_, _} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.slot{_, _} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.raw{_} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)

def exp.field.if.count_ok(ok: Bool, +ws: List<&2, Nt.Wd>, +pg: Nat, xw: Nt.Wd, +i: Nat, +w: Nt.Wd,
  ha: AllCountOk(ws), h: {Nt.Exp.field.if(ok, ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {WdCountOk(w) == True{} : Bool}:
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
    case False{} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)

def raw.get.count_ok.of(mb: Maybe<&2, Word(8n)>, +w: Nt.Wd,
  h: {Maybe.map(&2, Word(8n), Nt.Wd, b => Nt.Wd.word{8n, b}, mb) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {WdCountOk(w) == True{} : Bool}:
  match mb h:
    case Some{b} h0:
      %K.some.inj(Nt.Wd, Nt.Wd.word{8n, b}, w, h0) : {WdCountOk(_) == True{} : Bool}
      {==}
    case None{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)

def raw.get.count_ok(mw: Maybe<&2, Nt.Wd>, +i: Nat, +w: Nt.Wd,
  h: {Nt.Raw.get(mw, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> {WdCountOk(w) == True{} : Bool}:
  match mw h:
    case Some{Nt.Wd.raw{bs}} h0: raw.get.count_ok.of(List.get(&2, Word(8n), bs, i), w, h0)
    case Some{Nt.Wd.ptr{_, _, _, _}} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Some{Nt.Wd.ctor{_}} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Some{Nt.Wd.odd{_}} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Some{Nt.Wd.lab{_}} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Some{Nt.Wd.rfl{}} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Some{Nt.Wd.opq{}} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Some{Nt.Wd.nil{}} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Some{Nt.Wd.nat{_}} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Some{Nt.Wd.word{_, _}} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Some{Nt.Wd.u32{_}} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Some{Nt.Wd.fun{_}} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Some{Nt.Wd.exp{_}} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Some{Nt.Wd.none{}} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Some{Nt.Wd.hdr{_, _}} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Some{Nt.Wd.fwd{_}} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Some{Nt.Wd.adr{_}} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Some{Nt.Wd.num{_}} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Some{Nt.Wd.arr{_, _, _, _}} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Some{Nt.Wd.flat{_, _}} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Some{Nt.Wd.slot{_, _}} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case None{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)

def mem.byte.count_ok(+ws: List<&2, Nt.Wd>, +pg: Nat, p: Nt.Place, +w: Nt.Wd,
  h: {Nt.Mem.byte(ws, pg, p) == Some{w} : Maybe<&2, Nt.Wd>}) -> {WdCountOk(w) == True{} : Bool}:
  match p h:
    case Nt.Place{a, i} h0: raw.get.count_ok(Nt.Mem.load(ws, pg, Nt.Wd.adr{a}, 0n), i, w, h0)

def exp.byte.run.count_ok(+ws: List<&2, Nt.Wd>, +pg: Nat, xw: Nt.Wd, yw: Nt.Wd, +w: Nt.Wd,
  h: {Nt.Exp.byte.run(ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>}) -> {WdCountOk(w) == True{} : Bool}:
  match xw yw h:
    case Nt.Wd.adr{b} Nt.Wd.num{m} h0: mem.byte.count_ok(ws, pg, Nt.Place.of(m, b), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.ptr{_, _, _, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.adr{_} Nt.Wd.ctor{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.adr{_} Nt.Wd.odd{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.adr{_} Nt.Wd.lab{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.adr{_} Nt.Wd.rfl{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.adr{_} Nt.Wd.opq{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.adr{_} Nt.Wd.nil{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.adr{_} Nt.Wd.nat{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.adr{_} Nt.Wd.word{_, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.adr{_} Nt.Wd.u32{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.adr{_} Nt.Wd.fun{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.adr{_} Nt.Wd.exp{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.adr{_} Nt.Wd.none{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.adr{_} Nt.Wd.hdr{_, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.adr{_} Nt.Wd.fwd{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.adr{_} Nt.Wd.adr{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.adr{_} Nt.Wd.arr{_, _, _, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.adr{_} Nt.Wd.flat{_, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.adr{_} Nt.Wd.slot{_, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.adr{_} Nt.Wd.raw{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.ptr{_, _, _, _} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.ctor{_} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.odd{_} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.lab{_} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.rfl{} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.opq{} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.nil{} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.nat{_} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.word{_, _} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.u32{_} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.fun{_} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.exp{_} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.none{} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.hdr{_, _} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.fwd{_} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.num{_} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.arr{_, _, _, _} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.flat{_, _} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.slot{_, _} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.raw{_} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)

def wd.nat.if.count_ok(ok: Bool, +m: Nat) -> {WdCountOk(Nt.Wd.nat.if(ok, m)) == True{} : Bool}:
  match ok:
    case True{}: nat.wd.count_ok(m)
    case False{}: {==}

def number.wd.count_ok(num: Nt.Number) -> {WdCountOk(Nt.Number.wd(num)) == True{} : Bool}:
  match num:
    case Nt.Number.nat{+m}: wd.nat.if.count_ok(Nt.Nat.fits(m), m)
    case Nt.Number.u32{U32{_}}: {==}
    case Nt.Number.word{+m, +w0}: word.wd.count_ok(m, w0)

def number.wd.map.count_ok(mn: Maybe<&2, Nt.Number>, +w: Nt.Wd,
  h: {Maybe.map(&2, Nt.Number, Nt.Wd, Nt.Number.wd, mn) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {WdCountOk(w) == True{} : Bool}:
  match mn h:
    case Some{+num} h0:
      %K.some.inj(Nt.Wd, Nt.Number.wd(num), w, h0) : {WdCountOk(_) == True{} : Bool}
      number.wd.count_ok(num)
    case None{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)

def prim.maybe.count_ok.b(+p: Nt.Prim, +a: Nt.Number, mb: Maybe<&2, Nt.Number>, +w: Nt.Wd,
  h: {Maybe.bind(&2, Nt.Number, Nt.Wd, mb, b => Maybe.map(&2, Nt.Number, Nt.Wd, Nt.Number.wd, Nt.Prim.run(p, a, b))) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {WdCountOk(w) == True{} : Bool}:
  match mb h:
    case Some{b} h1: number.wd.map.count_ok(Nt.Prim.run(p, a, b), w, h1)
    case None{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)

def prim.maybe.count_ok(+p: Nt.Prim, mx: Maybe<&2, Nt.Number>, my: Maybe<&2, Nt.Number>, +w: Nt.Wd,
  h: {Nt.Prim.maybe(p, mx, my) == Some{w} : Maybe<&2, Nt.Wd>}) -> {WdCountOk(w) == True{} : Bool}:
  match mx h:
    case Some{+a} h0: prim.maybe.count_ok.b(p, a, Nt.Number.second(Nt.Prim.is_two(p), a, my), w, h0)
    case None{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)

def op.cons.of.count_ok(mb: Maybe<&2, Bool>, +m: Nat, +x0: Word(m), +w: Nt.Wd,
  h: {Nt.Op.cons.of(mb, m, x0) == Some{w} : Maybe<&2, Nt.Wd>}) -> {WdCountOk(w) == True{} : Bool}:
  match mb h:
    case Some{c} h0:
      %K.some.inj(Nt.Wd, Nt.Wd.word{1n+m, WCon{c, x0}}, w, h0) : {WdCountOk(_) == True{} : Bool}
      {==}
    case None{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)

def op.snoc.of.count_ok(mb: Maybe<&2, Bool>, +m: Nat, +x0: Word(m), +w: Nt.Wd,
  h: {Nt.Op.snoc.of(mb, m, x0) == Some{w} : Maybe<&2, Nt.Wd>}) -> {WdCountOk(w) == True{} : Bool}:
  match mb h:
    case Some{c} h0:
      %K.some.inj(Nt.Wd, Nt.Wd.word{1n+m, Nt.Word.snoc(m, x0, c)}, w, h0) : {WdCountOk(_) == True{} : Bool}
      {==}
    case None{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)

def op.to_u32.if.count_ok(ok: Bool, +x0: Word(32n), +w: Nt.Wd,
  h: {Nt.Op.to_u32.if(ok, x0) == Some{w} : Maybe<&2, Nt.Wd>}) -> {WdCountOk(w) == True{} : Bool}:
  match ok h:
    case True{} h0:
      %K.some.inj(Nt.Wd, Nt.Wd.u32{x0}, w, h0) : {WdCountOk(_) == True{} : Bool}
      {==}
    case False{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)

def op.u32.of.count_ok(ok: Bool, u: U32, +w: Nt.Wd,
  h: {Nt.Op.u32.of(ok, u) == Some{w} : Maybe<&2, Nt.Wd>}) -> {WdCountOk(w) == True{} : Bool}:
  match ok u h:
    case True{} U32{x0} h0:
      %K.some.inj(Nt.Wd, Nt.Wd.u32{x0}, w, h0) : {WdCountOk(_) == True{} : Bool}
      {==}
    case False{} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)

def op.build.of.count_ok(+k: Re.Bs(), m: Nat, +w: Nt.Wd,
  h: {Nt.Op.build.of(k, m) == Some{w} : Maybe<&2, Nt.Wd>}) -> {WdCountOk(w) == True{} : Bool}:
  match m h:
    case 0n h0:
      %K.some.inj(Nt.Wd, Nt.Wd.ctor{k}, w, h0) : {WdCountOk(_) == True{} : Bool}
      {==}
    case 1n++p h0:
      +out = op.fit.out(Nat.is_lt(p, 15n), Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, False{}, 0n, False{}}, w, h0)
      +hlt = K.p2.fst({Nat.is_lt(p, 15n) == True{} : Bool}, {Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, False{}, 0n, False{}} == w : Nt.Wd}, out)
      +ew = K.p2.snd({Nat.is_lt(p, 15n) == True{} : Bool}, {Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, False{}, 0n, False{}} == w : Nt.Wd}, out)
      %ew : {WdCountOk(_) == True{} : Bool}
      hlt

def op.size.of.count_ok.x(t: Nt.Cell, x: Nt.Wd, +w: Nt.Wd,
  h: {Nt.Op.size.of(t, x) == Some{w} : Maybe<&2, Nt.Wd>}) -> {WdCountOk(w) == True{} : Bool}:
  match t h:
    case Nt.Cell.ctor{_, m} h0: match x h0: case Nt.Wd.ptr{_, _, _, _} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{m}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.ctor{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{m}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.odd{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{m}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.lab{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{m}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.rfl{} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{m}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.opq{} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{m}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.nil{} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{m}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.nat{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{m}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.word{_, _} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{m}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.u32{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{m}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.fun{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{m}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.exp{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{m}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.none{} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{m}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.hdr{_, _} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{m}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.fwd{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{m}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.adr{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{m}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.num{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{m}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.arr{_, _, _, _} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{m}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.flat{_, _} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{m}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.slot{_, _} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{m}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.raw{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{m}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==}
    case Nt.Cell.pair{_} h0: match x h0: case Nt.Wd.ptr{_, _, _, _} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.ctor{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.odd{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.lab{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.rfl{} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.opq{} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.nil{} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.nat{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.word{_, _} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.u32{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.fun{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.exp{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.none{} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.hdr{_, _} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.fwd{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.adr{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.num{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.arr{_, _, _, _} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.flat{_, _} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.slot{_, _} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.raw{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==}
    case Nt.Cell.con{} h0: match x h0: case Nt.Wd.ptr{_, _, _, _} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.ctor{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.odd{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.lab{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.rfl{} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.opq{} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.nil{} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.nat{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.word{_, _} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.u32{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.fun{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.exp{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.none{} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.hdr{_, _} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.fwd{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.adr{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.num{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.arr{_, _, _, _} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.flat{_, _} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.slot{_, _} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.raw{_} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{2n}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==}
    case Nt.Cell.fun{} h0: match x h0: case Nt.Wd.hdr{m, _} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{m}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.ptr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.adr{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.num{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.arr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Cell.exp{} h0: match x h0: case Nt.Wd.hdr{m, _} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{m}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.ptr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.adr{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.num{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.arr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Cell.frame{} h0: match x h0: case Nt.Wd.hdr{m, _} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{m}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.ptr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.adr{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.num{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.arr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)

def op.size.of.count_ok(t: Nt.Cell, x: Nt.Wd, +w: Nt.Wd,
  h: {Nt.Op.size.of(t, x) == Some{w} : Maybe<&2, Nt.Wd>}) -> {WdCountOk(w) == True{} : Bool}:
  op.size.of.count_ok.x(t, x, w, h)

def flat.whole.count_ok.of(+a: Nat, ml: Maybe<&2, Nat>, +w: Nt.Wd,
  h: {Maybe.map(&2, Nat, Nt.Wd, k => Nt.Wd.arr{a, 0n, k, True{}}, ml) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {WdCountOk(w) == True{} : Bool}:
  match ml h:
    case Some{k} h0:
      %K.some.inj(Nt.Wd, Nt.Wd.arr{a, 0n, k, True{}}, w, h0) : {WdCountOk(_) == True{} : Bool}
      {==}
    case None{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)

def place.adr.count_ok(p: Nt.Place) -> {WdCountOk(Nt.Place.adr(p)) == True{} : Bool}:
  match p:
    case Nt.Place{_, _}: {==}

def op.calc.count_ok.cons(x: Nt.Wd, y: Nt.Wd, +w: Nt.Wd,
  h: {Nt.Op.calc(Nt.Op.cons{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}) -> {WdCountOk(w) == True{} : Bool}:
  match y h:
    case Nt.Wd.word{m, y0} h0: op.cons.of.count_ok(Nt.Wd.bit(x), m, y0, w, h0)
    case Nt.Wd.ptr{_, _, _, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.ctor{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.odd{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.lab{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.rfl{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.opq{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.nil{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.nat{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.u32{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.fun{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.exp{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.none{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.hdr{_, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.fwd{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.adr{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.num{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.arr{_, _, _, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.flat{_, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.slot{_, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.raw{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)

def op.calc.count_ok.snoc(x: Nt.Wd, y: Nt.Wd, +w: Nt.Wd,
  h: {Nt.Op.calc(Nt.Op.snoc{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}) -> {WdCountOk(w) == True{} : Bool}:
  match y h:
    case Nt.Wd.word{m, y0} h0: op.snoc.of.count_ok(Nt.Wd.bit(x), m, y0, w, h0)
    case Nt.Wd.ptr{_, _, _, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.ctor{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.odd{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.lab{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.rfl{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.opq{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.nil{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.nat{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.u32{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.fun{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.exp{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.none{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.hdr{_, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.fwd{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.adr{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.num{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.arr{_, _, _, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.flat{_, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.slot{_, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.raw{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)

def op.calc.count_ok.size(x: Nt.Wd, y: Nt.Wd, +w: Nt.Wd,
  h: {Nt.Op.calc(Nt.Op.size{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}) -> {WdCountOk(w) == True{} : Bool}:
  match y h:
    case Nt.Wd.ptr{t, _, _, _} h0: op.size.of.count_ok(t, x, w, h0)
    case Nt.Wd.ctor{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.odd{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.lab{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.rfl{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.opq{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.nil{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.nat{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.word{_, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.u32{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.fun{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.exp{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.none{} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.hdr{_, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.fwd{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.adr{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.num{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.arr{_, _, _, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.flat{_, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.slot{_, _} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)
    case Nt.Wd.raw{_} h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)

def wd.count_ok.ptr(t: Nt.Cell, +d1: Bool, +a1: Nat, +u1: Bool, +d2: Bool, +a2: Nat, +u2: Bool,
  h: {WdCountOk(Nt.Wd.ptr{t, d1, a1, u1}) == True{} : Bool}) -> {WdCountOk(Nt.Wd.ptr{t, d2, a2, u2}) == True{} : Bool}:
  match t h:
    case Nt.Cell.ctor{_, _} h0: h0
    case Nt.Cell.pair{_} _: {==}
    case Nt.Cell.con{} _: {==}
    case Nt.Cell.fun{} _: {==}
    case Nt.Cell.exp{} _: {==}
    case Nt.Cell.frame{} _: {==}

def op.calc.count_ok(o: Nt.Op, +x: Nt.Wd, +y: Nt.Wd, +w: Nt.Wd,
  +hx: {WdCountOk(x) == True{} : Bool},
  h: {Nt.Op.calc(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>}) -> {WdCountOk(w) == True{} : Bool}:
  match o h:
    case Nt.Op.q1{} h0: match x h0:
      case Nt.Wd.ptr{t, d, a, _} h1: match t h1: case Nt.Cell.pair{_} h2: %K.some.inj(Nt.Wd, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, a, False{}}, w, h2) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Cell.ctor{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Cell.con{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Cell.fun{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Cell.exp{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Cell.frame{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2)
      case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.adr{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.num{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.arr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.succ{} h0: match x h0:
      case Nt.Wd.nat{m} h1: %K.some.inj(Nt.Wd, Nt.Wd.nat{1n+m}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==}
      case Nt.Wd.ptr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.adr{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.num{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.arr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.cons{} h0: op.calc.count_ok.cons(x, y, w, h0)
    case Nt.Op.snoc{} h0: op.calc.count_ok.snoc(x, y, w, h0)
    case Nt.Op.to_u32{} h0: match x h0:
      case Nt.Wd.word{+m, x0} h1: op.to_u32.if.count_ok(Nat.is_eq(m, 32n), Sd.Word.resize(m, 32n, x0), w, h1)
      case Nt.Wd.ptr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.adr{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.num{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.arr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.label{} h0: match x h0:
      case Nt.Wd.ptr{t, _, _, _} h1: match t h1: case Nt.Cell.ctor{k, _} h2: %K.some.inj(Nt.Wd, Nt.Wd.lab{k}, w, h2) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Cell.pair{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Cell.con{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Cell.fun{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Cell.exp{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Cell.frame{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2)
      case Nt.Wd.ctor{k} h1: %K.some.inj(Nt.Wd, Nt.Wd.lab{k}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==}
      case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.adr{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.num{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.arr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.build{} h0: match x h0:
      case Nt.Wd.lab{k} h1: match y h1: case Nt.Wd.num{m} h2: op.build.of.count_ok(k, m, w, h2) case Nt.Wd.ptr{_, _, _, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.ctor{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.odd{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.lab{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.rfl{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.opq{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.nil{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.nat{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.word{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.u32{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.fun{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.exp{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.none{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.hdr{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.fwd{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.adr{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.arr{_, _, _, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.flat{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.slot{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.raw{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2)
      case Nt.Wd.ptr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.adr{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.num{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.arr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.odd{} h0: match x h0:
      case Nt.Wd.lab{k} h1: %K.some.inj(Nt.Wd, Nt.Wd.odd{k}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==}
      case Nt.Wd.ptr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.adr{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.num{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.arr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.data{} h0: match x h0 hx:
      case Nt.Wd.ptr{+t, +d, +a, +u} h1 hx1: %K.some.inj(Nt.Wd, Nt.Wd.ptr{t, True{}, a, u}, w, h1) : {WdCountOk(_) == True{} : Bool}; wd.count_ok.ptr(t, d, a, u, True{}, a, u, hx1)
      case Nt.Wd.ctor{_} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.adr{_} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.num{_} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.arr{_, _, _, _} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.prim{+p} h0: prim.maybe.count_ok(p, Nt.Wd.number(x), Nt.Wd.number(y), w, h0)
    case Nt.Op.move{} h0: match x h0 hx:
      case Nt.Wd.ptr{+t, +d, +a0, +u} h1 hx1: match y h1: case Nt.Wd.adr{+a} h2: %K.some.inj(Nt.Wd, Nt.Wd.ptr{t, d, a, u}, w, h2) : {WdCountOk(_) == True{} : Bool}; wd.count_ok.ptr(t, d, a0, u, d, a, u, hx1) case Nt.Wd.ptr{_, _, _, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.ctor{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.odd{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.lab{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.rfl{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.opq{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.nil{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.nat{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.word{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.u32{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.fun{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.exp{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.none{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.hdr{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.fwd{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.num{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.arr{_, _, _, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.flat{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.slot{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.raw{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2)
      case Nt.Wd.arr{_, s, k, u} h1 _: match y h1: case Nt.Wd.adr{a} h2: %K.some.inj(Nt.Wd, Nt.Wd.arr{a, s, k, u}, w, h2) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.ptr{_, _, _, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.ctor{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.odd{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.lab{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.rfl{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.opq{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.nil{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.nat{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.word{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.u32{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.fun{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.exp{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.none{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.hdr{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.fwd{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.num{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.arr{_, _, _, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.flat{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.slot{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.raw{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2)
      case Nt.Wd.ctor{_} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.adr{_} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.num{_} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1 _: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.adr{} h0: match x h0:
      case Nt.Wd.ptr{_, _, a, _} h1: %K.some.inj(Nt.Wd, Nt.Wd.adr{a}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==}
      case Nt.Wd.fwd{a} h1: %K.some.inj(Nt.Wd, Nt.Wd.adr{a}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==}
      case Nt.Wd.arr{a, _, _, _} h1: %K.some.inj(Nt.Wd, Nt.Wd.adr{a}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==}
      case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.adr{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.num{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.fwd{} h0: match x h0:
      case Nt.Wd.adr{a} h1: %K.some.inj(Nt.Wd, Nt.Wd.fwd{a}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==}
      case Nt.Wd.ptr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.num{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.arr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.size{} h0: op.calc.count_ok.size(x, y, w, h0)
    case Nt.Op.plus{} h0: match x h0:
      case Nt.Wd.adr{a} h1: match y h1: case Nt.Wd.num{m} h2: %K.some.inj(Nt.Wd, Nt.Wd.adr{Nat.add(m, a)}, w, h2) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.ptr{_, _, _, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.ctor{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.odd{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.lab{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.rfl{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.opq{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.nil{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.nat{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.word{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.u32{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.fun{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.exp{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.none{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.hdr{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.fwd{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.adr{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.arr{_, _, _, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.flat{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.slot{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.raw{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2)
      case Nt.Wd.ptr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.num{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.arr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.minus{} h0: match x h0:
      case Nt.Wd.adr{+a} h1: match y h1: case Nt.Wd.num{+m} h2: %K.p2.snd({Nat.is_le(m, a) == True{} : Bool}, {Nt.Wd.adr{Nat.sub(a, m)} == w : Nt.Wd}, op.fit.out(Nat.is_le(m, a), Nt.Wd.adr{Nat.sub(a, m)}, w, h2)) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.ptr{_, _, _, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.ctor{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.odd{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.lab{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.rfl{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.opq{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.nil{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.nat{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.word{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.u32{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.fun{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.exp{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.none{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.hdr{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.fwd{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.adr{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.arr{_, _, _, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.flat{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.slot{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.raw{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2)
      case Nt.Wd.ptr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.num{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.arr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.at{} h0: match x h0:
      case Nt.Wd.adr{+a} h1: match y h1: case Nt.Wd.num{+m} h2: %K.some.inj(Nt.Wd, Nt.Place.adr(Nt.Place.of(m, a)), w, h2) : {WdCountOk(_) == True{} : Bool}; place.adr.count_ok(Nt.Place.of(m, a)) case Nt.Wd.ptr{_, _, _, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.ctor{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.odd{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.lab{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.rfl{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.opq{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.nil{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.nat{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.word{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.u32{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.fun{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.exp{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.none{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.hdr{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.fwd{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.adr{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.arr{_, _, _, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.flat{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.slot{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.raw{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2)
      case Nt.Wd.ptr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.num{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.arr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.span{} h0: match x h0:
      case Nt.Wd.adr{+a} h1: match y h1: case Nt.Wd.adr{+b} h2: %K.p2.snd({Nat.is_le(b, a) == True{} : Bool}, {Nt.Wd.num{Nat.sub(a, b)} == w : Nt.Wd}, op.fit.out(Nat.is_le(b, a), Nt.Wd.num{Nat.sub(a, b)}, w, h2)) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.ptr{_, _, _, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.ctor{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.odd{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.lab{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.rfl{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.opq{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.nil{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.nat{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.word{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.u32{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.fun{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.exp{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.none{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.hdr{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.fwd{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.num{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.arr{_, _, _, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.flat{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.slot{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.raw{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2)
      case Nt.Wd.ptr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.num{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.arr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.add{} h0: match x h0:
      case Nt.Wd.num{a} h1: match y h1: case Nt.Wd.num{m} h2: %K.some.inj(Nt.Wd, Nt.Wd.num{Nat.add(m, a)}, w, h2) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.ptr{_, _, _, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.ctor{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.odd{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.lab{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.rfl{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.opq{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.nil{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.nat{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.word{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.u32{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.fun{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.exp{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.none{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.hdr{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.fwd{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.adr{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.arr{_, _, _, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.flat{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.slot{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.raw{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2)
      case Nt.Wd.ptr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.adr{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.arr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.mul{} h0: match x h0:
      case Nt.Wd.num{a} h1: match y h1: case Nt.Wd.num{m} h2: %K.some.inj(Nt.Wd, Nt.Wd.num{Nat.mul(m, a)}, w, h2) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.ptr{_, _, _, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.ctor{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.odd{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.lab{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.rfl{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.opq{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.nil{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.nat{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.word{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.u32{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.fun{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.exp{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.none{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.hdr{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.fwd{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.adr{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.arr{_, _, _, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.flat{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.slot{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.raw{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2)
      case Nt.Wd.ptr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.adr{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.arr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.sub{} h0: match x h0:
      case Nt.Wd.num{+a} h1: match y h1: case Nt.Wd.num{+m} h2: %K.p2.snd({Nat.is_le(m, a) == True{} : Bool}, {Nt.Wd.num{Nat.sub(a, m)} == w : Nt.Wd}, op.fit.out(Nat.is_le(m, a), Nt.Wd.num{Nat.sub(a, m)}, w, h2)) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.ptr{_, _, _, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.ctor{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.odd{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.lab{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.rfl{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.opq{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.nil{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.nat{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.word{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.u32{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.fun{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.exp{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.none{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.hdr{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.fwd{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.adr{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.arr{_, _, _, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.flat{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.slot{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.raw{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2)
      case Nt.Wd.ptr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.adr{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.arr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.half{} h0: match x h0:
      case Nt.Wd.num{a} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{Nt.Nat.half(a)}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==}
      case Nt.Wd.ptr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.adr{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.arr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.words{} h0: match x h0:
      case Nt.Wd.num{a} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{Nt.Byte.words(a)}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==}
      case Nt.Wd.ptr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.adr{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.arr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.slot{} h0: match x h0:
      case Nt.Wd.adr{a} h1: match y h1: case Nt.Wd.num{m} h2: %K.some.inj(Nt.Wd, Nt.Wd.slot{a, m}, w, h2) : {WdCountOk(_) == True{} : Bool}; {==} case Nt.Wd.ptr{_, _, _, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.ctor{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.odd{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.lab{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.rfl{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.opq{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.nil{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.nat{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.word{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.u32{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.fun{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.exp{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.none{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.hdr{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.fwd{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.adr{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.arr{_, _, _, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.flat{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.slot{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.raw{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2)
      case Nt.Wd.ptr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.num{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.arr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.left{} h0: match x h0:
      case Nt.Wd.arr{a, s, k, _} h1: match k h1: case 0n h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case 1n+k0 h2: %K.some.inj(Nt.Wd, Nt.Wd.arr{a, s, k0, False{}}, w, h2) : {WdCountOk(_) == True{} : Bool}; {==}
      case Nt.Wd.ptr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.adr{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.num{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.right{} h0: match x h0:
      case Nt.Wd.arr{a, s, k, _} h1: match k h1: case 0n h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case 1n++k0 h2: %K.some.inj(Nt.Wd, Nt.Wd.arr{a, Nat.add(Nt.Flat.size(k0), s), k0, False{}}, w, h2) : {WdCountOk(_) == True{} : Bool}; {==}
      case Nt.Wd.ptr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.adr{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.num{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.from{} h0: match x h0:
      case Nt.Wd.arr{_, s, _, _} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{s}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==}
      case Nt.Wd.ptr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.adr{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.num{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.count{} h0: match x h0:
      case Nt.Wd.arr{_, _, +k, _} h1: %K.some.inj(Nt.Wd, Nt.Number.wd(Nt.Number.u32{U32.from_nat(Nt.Flat.size(k))}), w, h1) : {WdCountOk(_) == True{} : Bool}; number.wd.count_ok(Nt.Number.u32{U32.from_nat(Nt.Flat.size(k))})
      case Nt.Wd.ptr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.adr{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.num{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.arr{} h0: match x h0:
      case Nt.Wd.adr{a} h1: match y h1: case Nt.Wd.num{m} h2: flat.whole.count_ok.of(a, Nt.Flat.log(1n+Nt.Flat.depth(), m), w, h2) case Nt.Wd.ptr{_, _, _, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.ctor{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.odd{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.lab{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.rfl{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.opq{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.nil{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.nat{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.word{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.u32{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.fun{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.exp{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.none{} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.hdr{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.fwd{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.adr{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.arr{_, _, _, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.flat{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.slot{_, _} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2) case Nt.Wd.raw{_} h2: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h2)
      case Nt.Wd.ptr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.num{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.arr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.num{} h0: match x h0:
      case Nt.Wd.u32{x0} h1: %K.some.inj(Nt.Wd, Nt.Wd.num{U32.to_nat(U32{x0})}, w, h1) : {WdCountOk(_) == True{} : Bool}; {==}
      case Nt.Wd.ptr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.adr{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.num{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.arr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.u32_of_num{} h0: match x h0:
      case Nt.Wd.num{+m} h1: op.u32.of.count_ok(Nat.is_eq(U32.to_nat(U32.from_nat(m)), m), U32.from_nat(m), w, h1)
      case Nt.Wd.ptr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.ctor{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.odd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.lab{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.rfl{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.opq{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nil{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.nat{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.word{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.u32{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fun{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.exp{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.none{} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.hdr{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.fwd{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.adr{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.arr{_, _, _, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.flat{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.slot{_, _} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1) case Nt.Wd.raw{_} h1: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h1)
    case Nt.Op.share{} h0:
      %K.p2.snd({Nt.Wd.is_value(x) == True{} : Bool}, {Nt.Wd.with_u(x, False{}) == w : Nt.Wd}, op.fit.out(Nt.Wd.is_value(x), Nt.Wd.with_u(x, False{}), w, h0)) : {WdCountOk(_) == True{} : Bool}
      wd.count_ok.with_u(x, False{}, hx)
    case Nt.Op.keep{} h0:
      %K.p2.snd({(Nt.Wd.is_value(x) && Nt.Wd.is_value(y)) == True{} : Bool}, {Nt.Wd.with_u(x, Nt.Wd.u(x) && Nt.Wd.u(y)) == w : Nt.Wd},
        op.fit.out(Nt.Wd.is_value(x) && Nt.Wd.is_value(y), Nt.Wd.with_u(x, Nt.Wd.u(x) && Nt.Wd.u(y)), w, h0)) : {WdCountOk(_) == True{} : Bool}
      wd.count_ok.with_u(x, Nt.Wd.u(x) && Nt.Wd.u(y), hx)
    case Nt.Op.own{} h0:
      %K.p2.snd({(Nt.Wd.has_room(x) && Nt.Wd.is_value(y)) == True{} : Bool}, {Nt.Wd.with_u(x, Nt.Wd.u(x) || Nt.Wd.u(y)) == w : Nt.Wd},
        op.fit.out(Nt.Wd.has_room(x) && Nt.Wd.is_value(y), Nt.Wd.with_u(x, Nt.Wd.u(x) || Nt.Wd.u(y)), w, h0)) : {WdCountOk(_) == True{} : Bool}
      wd.count_ok.with_u(x, Nt.Wd.u(x) || Nt.Wd.u(y), hx)
    case Nt.Op.fresh{} h0:
      %K.p2.snd({Nt.Wd.has_room(x) == True{} : Bool}, {Nt.Wd.with_u(x, True{}) == w : Nt.Wd}, op.fit.out(Nt.Wd.has_room(x), Nt.Wd.with_u(x, True{}), w, h0)) : {WdCountOk(_) == True{} : Bool}
      wd.count_ok.with_u(x, True{}, hx)

def op.run.count_ok.of(+o: Nt.Op, +x: Nt.Wd, +y: Nt.Wd, mc: Maybe<&2, Nt.Wd>, +w: Nt.Wd,
  +hx: {WdCountOk(x) == True{} : Bool},
  ec: {Nt.Op.calc(o, x, y) == mc : Maybe<&2, Nt.Wd>},
  h: {Maybe.bind(&2, Nt.Wd, Nt.Wd, mc, w0 => Nt.Wd.fit(w0)) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {WdCountOk(w) == True{} : Bool}:
  match mc ec h:
    case Some{+w0} ec0 h0:
      %wd.fit.eq(w0, w, h0) : {WdCountOk(_) == True{} : Bool}
      op.calc.count_ok(o, x, y, w0, hx, ec0)
    case None{} _ h0: K.none.some(Nt.Wd, {WdCountOk(w) == True{} : Bool}, w, h0)

def op.run.count_ok(+o: Nt.Op, +x: Nt.Wd, +y: Nt.Wd, +w: Nt.Wd,
  +hx: {WdCountOk(x) == True{} : Bool},
  h: {Nt.Op.run(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>}) -> {WdCountOk(w) == True{} : Bool}:
  op.run.count_ok.of(o, x, y, Nt.Op.calc(o, x, y), w, hx, {==}, h)

# Scrubbing unused immediate operands and impossible exact-count labels
def PrimCodeUsesY(p: Nt.Prim) -> Bool:
  match p:
    case Nt.Prim.nat_add{}: True{}
    case Nt.Prim.nat_sub{}: True{}
    case Nt.Prim.nat_mul{}: True{}
    case Nt.Prim.nat_div{}: True{}
    case Nt.Prim.nat_mod{}: True{}
    case Nt.Prim.u32_add{}: True{}
    case Nt.Prim.u32_sub{}: True{}
    case Nt.Prim.u32_mul{}: True{}
    case Nt.Prim.u32_div{}: True{}
    case Nt.Prim.u32_mod{}: True{}
    case Nt.Prim.u32_and{}: True{}
    case Nt.Prim.u32_or{}: True{}
    case Nt.Prim.u32_xor{}: True{}
    case Nt.Prim.u32_shln{}: True{}
    case Nt.Prim.u32_shrn{}: True{}
    case Nt.Prim.f32{_}: True{}
    case _: False{}

def OpCodeUsesY(o: Nt.Op) -> Bool:
  match o:
    case Nt.Op.cons{}: True{}
    case Nt.Op.snoc{}: True{}
    case Nt.Op.build{}: True{}
    case Nt.Op.prim{p}: PrimCodeUsesY(p)
    case Nt.Op.move{}: True{}
    case Nt.Op.size{}: True{}
    case Nt.Op.plus{}: True{}
    case Nt.Op.minus{}: True{}
    case Nt.Op.at{}: True{}
    case Nt.Op.span{}: True{}
    case Nt.Op.add{}: True{}
    case Nt.Op.sub{}: True{}
    case Nt.Op.slot{}: True{}
    case Nt.Op.arr{}: True{}
    case Nt.Op.mul{}: True{}
    case Nt.Op.keep{}: True{}
    case Nt.Op.own{}: True{}
    case _: False{}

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

def ScrubUnused(use: Bool, e: Nt.Exp) -> Nt.Exp:
  ScrubImm(use, ScrubExp(e))

def prim.calc.ignore_y(p: Nt.Prim, +xr: Cd.Ref, +y1: Cd.Ref, +y2: Cd.Ref,
  h: {PrimCodeUsesY(p) == False{} : Bool}) -> {Cd.Prim.calc(p, xr, y1) == Cd.Prim.calc(p, xr, y2) : Cd.Calc}:
  match p h:
    case Nt.Prim.nat_double{} _: {==}
    case Nt.Prim.nat_pred{} _: {==}
    case Nt.Prim.u32_not{} _: {==}
    case Nt.Prim.u32_inc{} _: {==}
    case Nt.Prim.u32_shl{} _: {==}
    case Nt.Prim.u32_shr{} _: {==}
    case Nt.Prim.u32_to_nat{} _: {==}
    case Nt.Prim.u32_count{_} _: {==}
    case Nt.Prim.u32_from_nat{} _: {==}
    case Nt.Prim.u32_fit{_} _: {==}
    case Nt.Prim.word_u32{_} _: {==}
    case Nt.Prim.word_nat{_} _: {==}
    case Nt.Prim.u32_word{} _: {==}
    case Nt.Prim.word_tail{_} _: {==}
    case Nt.Prim.nat_add{} hf: K.ft({Cd.Prim.calc(Nt.Prim.nat_add{}, xr, y1) == Cd.Prim.calc(Nt.Prim.nat_add{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Prim.nat_sub{} hf: K.ft({Cd.Prim.calc(Nt.Prim.nat_sub{}, xr, y1) == Cd.Prim.calc(Nt.Prim.nat_sub{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Prim.nat_mul{} hf: K.ft({Cd.Prim.calc(Nt.Prim.nat_mul{}, xr, y1) == Cd.Prim.calc(Nt.Prim.nat_mul{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Prim.nat_div{} hf: K.ft({Cd.Prim.calc(Nt.Prim.nat_div{}, xr, y1) == Cd.Prim.calc(Nt.Prim.nat_div{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Prim.nat_mod{} hf: K.ft({Cd.Prim.calc(Nt.Prim.nat_mod{}, xr, y1) == Cd.Prim.calc(Nt.Prim.nat_mod{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Prim.u32_add{} hf: K.ft({Cd.Prim.calc(Nt.Prim.u32_add{}, xr, y1) == Cd.Prim.calc(Nt.Prim.u32_add{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Prim.u32_sub{} hf: K.ft({Cd.Prim.calc(Nt.Prim.u32_sub{}, xr, y1) == Cd.Prim.calc(Nt.Prim.u32_sub{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Prim.u32_mul{} hf: K.ft({Cd.Prim.calc(Nt.Prim.u32_mul{}, xr, y1) == Cd.Prim.calc(Nt.Prim.u32_mul{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Prim.u32_div{} hf: K.ft({Cd.Prim.calc(Nt.Prim.u32_div{}, xr, y1) == Cd.Prim.calc(Nt.Prim.u32_div{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Prim.u32_mod{} hf: K.ft({Cd.Prim.calc(Nt.Prim.u32_mod{}, xr, y1) == Cd.Prim.calc(Nt.Prim.u32_mod{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Prim.u32_and{} hf: K.ft({Cd.Prim.calc(Nt.Prim.u32_and{}, xr, y1) == Cd.Prim.calc(Nt.Prim.u32_and{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Prim.u32_or{} hf: K.ft({Cd.Prim.calc(Nt.Prim.u32_or{}, xr, y1) == Cd.Prim.calc(Nt.Prim.u32_or{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Prim.u32_xor{} hf: K.ft({Cd.Prim.calc(Nt.Prim.u32_xor{}, xr, y1) == Cd.Prim.calc(Nt.Prim.u32_xor{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Prim.u32_shln{} hf: K.ft({Cd.Prim.calc(Nt.Prim.u32_shln{}, xr, y1) == Cd.Prim.calc(Nt.Prim.u32_shln{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Prim.u32_shrn{} hf: K.ft({Cd.Prim.calc(Nt.Prim.u32_shrn{}, xr, y1) == Cd.Prim.calc(Nt.Prim.u32_shrn{}, xr, y2) : Cd.Calc}, hf)
    case Nt.Prim.f32{f} hf: K.ft({Cd.Prim.calc(Nt.Prim.f32{f}, xr, y1) == Cd.Prim.calc(Nt.Prim.f32{f}, xr, y2) : Cd.Calc}, hf)

def op.calc.ignore_y(o: Nt.Op, +xr: Cd.Ref, +y1: Cd.Ref, +y2: Cd.Ref,
  h: {OpCodeUsesY(o) == False{} : Bool}) -> {Cd.Op.calc(o, xr, y1) == Cd.Op.calc(o, xr, y2) : Cd.Calc}:
  match o h:
    case Nt.Op.q1{} _: {==}
    case Nt.Op.succ{} _: {==}
    case Nt.Op.to_u32{} _: {==}
    case Nt.Op.label{} _: {==}
    case Nt.Op.odd{} _: {==}
    case Nt.Op.data{} _: {==}
    case Nt.Op.prim{+p} h0: prim.calc.ignore_y(p, xr, y1, y2, h0)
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

def prim.is_two.false(p: Nt.Prim, h: {PrimCodeUsesY(p) == False{} : Bool}) -> {Nt.Prim.is_two(p) == False{} : Bool}:
  match p h:
    case Nt.Prim.nat_double{} _: {==}
    case Nt.Prim.nat_pred{} _: {==}
    case Nt.Prim.u32_not{} _: {==}
    case Nt.Prim.u32_inc{} _: {==}
    case Nt.Prim.u32_shl{} _: {==}
    case Nt.Prim.u32_shr{} _: {==}
    case Nt.Prim.u32_to_nat{} _: {==}
    case Nt.Prim.u32_count{_} _: {==}
    case Nt.Prim.u32_from_nat{} _: {==}
    case Nt.Prim.u32_fit{_} _: {==}
    case Nt.Prim.word_u32{_} _: {==}
    case Nt.Prim.word_nat{_} _: {==}
    case Nt.Prim.u32_word{} _: {==}
    case Nt.Prim.word_tail{_} _: {==}
    case Nt.Prim.nat_add{} hf: K.ft({Nt.Prim.is_two(Nt.Prim.nat_add{}) == False{} : Bool}, hf)
    case Nt.Prim.nat_sub{} hf: K.ft({Nt.Prim.is_two(Nt.Prim.nat_sub{}) == False{} : Bool}, hf)
    case Nt.Prim.nat_mul{} hf: K.ft({Nt.Prim.is_two(Nt.Prim.nat_mul{}) == False{} : Bool}, hf)
    case Nt.Prim.nat_div{} hf: K.ft({Nt.Prim.is_two(Nt.Prim.nat_div{}) == False{} : Bool}, hf)
    case Nt.Prim.nat_mod{} hf: K.ft({Nt.Prim.is_two(Nt.Prim.nat_mod{}) == False{} : Bool}, hf)
    case Nt.Prim.u32_add{} hf: K.ft({Nt.Prim.is_two(Nt.Prim.u32_add{}) == False{} : Bool}, hf)
    case Nt.Prim.u32_sub{} hf: K.ft({Nt.Prim.is_two(Nt.Prim.u32_sub{}) == False{} : Bool}, hf)
    case Nt.Prim.u32_mul{} hf: K.ft({Nt.Prim.is_two(Nt.Prim.u32_mul{}) == False{} : Bool}, hf)
    case Nt.Prim.u32_div{} hf: K.ft({Nt.Prim.is_two(Nt.Prim.u32_div{}) == False{} : Bool}, hf)
    case Nt.Prim.u32_mod{} hf: K.ft({Nt.Prim.is_two(Nt.Prim.u32_mod{}) == False{} : Bool}, hf)
    case Nt.Prim.u32_and{} hf: K.ft({Nt.Prim.is_two(Nt.Prim.u32_and{}) == False{} : Bool}, hf)
    case Nt.Prim.u32_or{} hf: K.ft({Nt.Prim.is_two(Nt.Prim.u32_or{}) == False{} : Bool}, hf)
    case Nt.Prim.u32_xor{} hf: K.ft({Nt.Prim.is_two(Nt.Prim.u32_xor{}) == False{} : Bool}, hf)
    case Nt.Prim.u32_shln{} hf: K.ft({Nt.Prim.is_two(Nt.Prim.u32_shln{}) == False{} : Bool}, hf)
    case Nt.Prim.u32_shrn{} hf: K.ft({Nt.Prim.is_two(Nt.Prim.u32_shrn{}) == False{} : Bool}, hf)
    case Nt.Prim.f32{f} hf: K.ft({Nt.Prim.is_two(Nt.Prim.f32{f}) == False{} : Bool}, hf)

def prim.maybe.ignore_y(+p: Nt.Prim, mx: Maybe<&2, Nt.Number>, +my1: Maybe<&2, Nt.Number>, +my2: Maybe<&2, Nt.Number>,
  +h: {Nt.Prim.is_two(p) == False{} : Bool}) -> {Nt.Prim.maybe(p, mx, my1) == Nt.Prim.maybe(p, mx, my2) : Maybe<&2, Nt.Wd>}:
  match mx:
    case None{}: {==}
    case Some{+a}:
      %Equal.sym(Bool, Nt.Prim.is_two(p), False{}, h) :
        {Maybe.bind(&2, Nt.Number, Nt.Wd, Nt.Number.second(_, a, my1), b => Maybe.map(&2, Nt.Number, Nt.Wd, Nt.Number.wd, Nt.Prim.run(p, a, b))) ==
         Maybe.bind(&2, Nt.Number, Nt.Wd, Nt.Number.second(_, a, my2), b => Maybe.map(&2, Nt.Number, Nt.Wd, Nt.Number.wd, Nt.Prim.run(p, a, b))) : Maybe<&2, Nt.Wd>}
      {==}

def op.run.ignore_y(o: Nt.Op, x: Nt.Wd, +y1: Nt.Wd, +y2: Nt.Wd,
  h: {OpCodeUsesY(o) == False{} : Bool}) -> {Nt.Op.run(o, x, y1) == Nt.Op.run(o, x, y2) : Maybe<&2, Nt.Wd>}:
  match o h:
    case Nt.Op.q1{} _: match x:
      case Nt.Wd.ptr{t, _, _, _}: match t: case Nt.Cell.pair{_}: {==} case Nt.Cell.ctor{_, _}: {==} case Nt.Cell.con{}: {==} case Nt.Cell.fun{}: {==} case Nt.Cell.exp{}: {==} case Nt.Cell.frame{}: {==}
      case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Op.succ{} _: match x: case Nt.Wd.nat{_}: {==} case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Op.to_u32{} _: match x: case Nt.Wd.word{_, _}: {==} case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Op.label{} _: match x:
      case Nt.Wd.ptr{t, _, _, _}: match t: case Nt.Cell.ctor{_, _}: {==} case Nt.Cell.pair{_}: {==} case Nt.Cell.con{}: {==} case Nt.Cell.fun{}: {==} case Nt.Cell.exp{}: {==} case Nt.Cell.frame{}: {==}
      case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Op.odd{} _: match x: case Nt.Wd.lab{_}: {==} case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Op.data{} _: match x: case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Op.prim{+p} h0:
      Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, m => Maybe.bind(&2, Nt.Wd, Nt.Wd, m, w => Nt.Wd.fit(w)),
        Nt.Prim.maybe(p, Nt.Wd.number(x), Nt.Wd.number(y1)), Nt.Prim.maybe(p, Nt.Wd.number(x), Nt.Wd.number(y2)),
        prim.maybe.ignore_y(p, Nt.Wd.number(x), Nt.Wd.number(y1), Nt.Wd.number(y2), prim.is_two.false(p, h0)))
    case Nt.Op.adr{} _: match x: case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Op.fwd{} _: match x: case Nt.Wd.adr{_}: {==} case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Op.half{} _: match x: case Nt.Wd.num{_}: {==} case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Op.words{} _: match x: case Nt.Wd.num{_}: {==} case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Op.left{} _: match x:
      case Nt.Wd.arr{_, _, k, _}: match k: case 0n: {==} case 1n+_: {==}
      case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Op.right{} _: match x:
      case Nt.Wd.arr{_, _, k, _}: match k: case 0n: {==} case 1n+_: {==}
      case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Op.from{} _: match x: case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Op.count{} _: match x: case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Op.num{} _: match x: case Nt.Wd.u32{_}: {==} case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.num{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Op.u32_of_num{} _: match x: case Nt.Wd.num{_}: {==} case Nt.Wd.ptr{_, _, _, _}: {==} case Nt.Wd.ctor{_}: {==} case Nt.Wd.odd{_}: {==} case Nt.Wd.lab{_}: {==} case Nt.Wd.rfl{}: {==} case Nt.Wd.opq{}: {==} case Nt.Wd.nil{}: {==} case Nt.Wd.nat{_}: {==} case Nt.Wd.word{_, _}: {==} case Nt.Wd.u32{_}: {==} case Nt.Wd.fun{_}: {==} case Nt.Wd.exp{_}: {==} case Nt.Wd.none{}: {==} case Nt.Wd.hdr{_, _}: {==} case Nt.Wd.fwd{_}: {==} case Nt.Wd.adr{_}: {==} case Nt.Wd.arr{_, _, _, _}: {==} case Nt.Wd.flat{_, _}: {==} case Nt.Wd.slot{_, _}: {==} case Nt.Wd.raw{_}: {==}
    case Nt.Op.share{} _: {==}
    case Nt.Op.fresh{} _: {==}
    case Nt.Op.cons{} hf: K.ft({Nt.Op.run(Nt.Op.cons{}, x, y1) == Nt.Op.run(Nt.Op.cons{}, x, y2) : Maybe<&2, Nt.Wd>}, hf)
    case Nt.Op.snoc{} hf: K.ft({Nt.Op.run(Nt.Op.snoc{}, x, y1) == Nt.Op.run(Nt.Op.snoc{}, x, y2) : Maybe<&2, Nt.Wd>}, hf)
    case Nt.Op.build{} hf: K.ft({Nt.Op.run(Nt.Op.build{}, x, y1) == Nt.Op.run(Nt.Op.build{}, x, y2) : Maybe<&2, Nt.Wd>}, hf)
    case Nt.Op.move{} hf: K.ft({Nt.Op.run(Nt.Op.move{}, x, y1) == Nt.Op.run(Nt.Op.move{}, x, y2) : Maybe<&2, Nt.Wd>}, hf)
    case Nt.Op.size{} hf: K.ft({Nt.Op.run(Nt.Op.size{}, x, y1) == Nt.Op.run(Nt.Op.size{}, x, y2) : Maybe<&2, Nt.Wd>}, hf)
    case Nt.Op.plus{} hf: K.ft({Nt.Op.run(Nt.Op.plus{}, x, y1) == Nt.Op.run(Nt.Op.plus{}, x, y2) : Maybe<&2, Nt.Wd>}, hf)
    case Nt.Op.minus{} hf: K.ft({Nt.Op.run(Nt.Op.minus{}, x, y1) == Nt.Op.run(Nt.Op.minus{}, x, y2) : Maybe<&2, Nt.Wd>}, hf)
    case Nt.Op.at{} hf: K.ft({Nt.Op.run(Nt.Op.at{}, x, y1) == Nt.Op.run(Nt.Op.at{}, x, y2) : Maybe<&2, Nt.Wd>}, hf)
    case Nt.Op.span{} hf: K.ft({Nt.Op.run(Nt.Op.span{}, x, y1) == Nt.Op.run(Nt.Op.span{}, x, y2) : Maybe<&2, Nt.Wd>}, hf)
    case Nt.Op.add{} hf: K.ft({Nt.Op.run(Nt.Op.add{}, x, y1) == Nt.Op.run(Nt.Op.add{}, x, y2) : Maybe<&2, Nt.Wd>}, hf)
    case Nt.Op.sub{} hf: K.ft({Nt.Op.run(Nt.Op.sub{}, x, y1) == Nt.Op.run(Nt.Op.sub{}, x, y2) : Maybe<&2, Nt.Wd>}, hf)
    case Nt.Op.slot{} hf: K.ft({Nt.Op.run(Nt.Op.slot{}, x, y1) == Nt.Op.run(Nt.Op.slot{}, x, y2) : Maybe<&2, Nt.Wd>}, hf)
    case Nt.Op.arr{} hf: K.ft({Nt.Op.run(Nt.Op.arr{}, x, y1) == Nt.Op.run(Nt.Op.arr{}, x, y2) : Maybe<&2, Nt.Wd>}, hf)
    case Nt.Op.mul{} hf: K.ft({Nt.Op.run(Nt.Op.mul{}, x, y1) == Nt.Op.run(Nt.Op.mul{}, x, y2) : Maybe<&2, Nt.Wd>}, hf)
    case Nt.Op.keep{} hf: K.ft({Nt.Op.run(Nt.Op.keep{}, x, y1) == Nt.Op.run(Nt.Op.keep{}, x, y2) : Maybe<&2, Nt.Wd>}, hf)
    case Nt.Op.own{} hf: K.ft({Nt.Op.run(Nt.Op.own{}, x, y1) == Nt.Op.run(Nt.Op.own{}, x, y2) : Maybe<&2, Nt.Wd>}, hf)

def special.count.ne_big.s(s: Nt.Special, +q: Nat) -> {Nat.is_eq(Cd.Special.count(s), 3n+q) == False{} : Bool}:
  match s:
    case Nt.Special.zero{}: {==}
    case Nt.Special.succ{}: {==}
    case Nt.Special.wnil{}: {==}
    case Nt.Special.wcon{}: {==}
    case Nt.Special.u32{}: {==}
    case Nt.Special.none{}: {==}

def special.count.ne_big(+s: Nt.Special, p: Nat, h: {Nat.is_lt(p, 15n) == False{} : Bool}) ->
  {Nat.is_eq(Cd.Special.count(s), 1n+p) == False{} : Bool}:
  match p h:
    case 0n hf: K.ft({Nat.is_eq(Cd.Special.count(s), 1n) == False{} : Bool}, hf)
    case 1n hf: K.ft({Nat.is_eq(Cd.Special.count(s), 2n) == False{} : Bool}, hf)
    case 2n+q _: special.count.ne_big.s(s, q)

def not_lt.le(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == False{} : Bool}) -> Li.Le(b, a):
  match a b h:
    case _ 0n _: {==}
    case 0n 1n+q hf: K.ft(Li.Le(1n+q, 0n), hf)
    case 1n+p 1n+q h0: not_lt.le(p, q, h0)

def nat.lt.lt_false(a: Nat, b: Nat, h1: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_eq(b, a) == False{} : Bool}:
  match a b h1:
    case 0n 0n hf: K.ff({Nat.is_eq(0n, 0n) == False{} : Bool}, hf)
    case 0n 1n+_ _: {==}
    case 1n+p 0n hf: K.ff({Nat.is_eq(0n, 1n+p) == False{} : Bool}, hf)
    case 1n+p 1n+q h0: nat.lt.lt_false(p, q, h0)

def nat.lt16.ge16.ne(+a: Nat, +b: Nat, hlt: {Nat.is_lt(a, 16n) == True{} : Bool}, hge: {Nat.is_lt(b, 15n) == False{} : Bool}) ->
  {Nat.is_eq(1n+b, a) == False{} : Bool}:
  +h15 : Li.Le(15n, b) = not_lt.le(b, 15n, hge)
  +h16 : Li.Le(1n+a, 1n+b) = Li.le([a, b], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}, Li.Two{Li.E.k{15n}, Li.E.v{1n}}],
    Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, (K.lt.le(a, 16n, hlt), (h15, Unit{})), {==})
  nat.lt.lt_false(a, 1n+b, K.le.lt(a, 1n+b, h16))

def scrub.test.steps.exact(b: Bool, +k: Re.Bs(), +p: Nat, +xr: Cd.Ref, +yr: Cd.Ref, +eb: {Nat.is_lt(p, 15n) == b : Bool}) ->
  {Cd.Test.steps(Bool.pick(Nt.Test, b, Nt.Test.exact{k, 1n+p}, Nt.Test.exact{Nt.Name.bool(False{}), 1n+p}), xr, yr) ==
   Cd.Test.steps(Nt.Test.exact{k, 1n+p}, xr, yr) : List<&2, Cd.Step>}:
  match b eb:
    case True{} _: {==}
    case False{} +ef:
      +ek1 = special.count.ne_big(Nt.Special.of(k), p, ef)
      +ek2 = special.count.ne_big(Nt.Special.of(Nt.Name.bool(False{})), p, ef)
      %Equal.sym(Bool, Nat.is_lt(p, 15n), False{}, ef) :
        {Cd.Steps.join(Bool.pick(List<&2, Cd.Step>, Nat.is_eq(Cd.Special.count(Nt.Special.of(Nt.Name.bool(False{}))), 1n+p), Cd.Special.is(Nt.Special.of(Nt.Name.bool(False{})), xr), Nil{}),
           Bool.pick(List<&2, Cd.Step>, _, [Cd.Step.need{Ma.Op.high{}, xr, Cd.Ref.const{Cd.Word32.k{4294967215}, Cd.Word32.high{Nt.Name.bool(False{}), U32.or(32, U32.from_nat(1n+p))}}}], Cd.Never(xr))) ==
         Cd.Steps.join(Bool.pick(List<&2, Cd.Step>, Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), 1n+p), Cd.Special.is(Nt.Special.of(k), xr), Nil{}),
           Bool.pick(List<&2, Cd.Step>, _, [Cd.Step.need{Ma.Op.high{}, xr, Cd.Ref.const{Cd.Word32.k{4294967215}, Cd.Word32.high{k, U32.or(32, U32.from_nat(1n+p))}}}], Cd.Never(xr))) : List<&2, Cd.Step>}
      %Equal.sym(Bool, Nat.is_eq(Cd.Special.count(Nt.Special.of(Nt.Name.bool(False{}))), 1n+p), False{}, ek2) :
        {Cd.Steps.join(Bool.pick(List<&2, Cd.Step>, _, Cd.Special.is(Nt.Special.of(Nt.Name.bool(False{})), xr), Nil{}), Cd.Never(xr)) ==
         Cd.Steps.join(Bool.pick(List<&2, Cd.Step>, Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), 1n+p), Cd.Special.is(Nt.Special.of(k), xr), Nil{}), Cd.Never(xr)) : List<&2, Cd.Step>}
      %Equal.sym(Bool, Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), 1n+p), False{}, ek1) :
        {Cd.Never(xr) == Cd.Steps.join(Bool.pick(List<&2, Cd.Step>, _, Cd.Special.is(Nt.Special.of(k), xr), Nil{}), Cd.Never(xr)) : List<&2, Cd.Step>}
      {==}

def scrub.test.steps(o: Nt.Test, +xr: Cd.Ref, +yr: Cd.Ref) ->
  {Cd.Test.steps(ScrubTest(o), xr, yr) == Cd.Test.steps(o, xr, yr) : List<&2, Cd.Step>}:
  match o:
    case Nt.Test.exact{+k, 1n++p}: scrub.test.steps.exact(Nat.is_lt(p, 15n), k, p, xr, yr, {==})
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
  h: {TestCodeUsesY(o) == False{} : Bool}) ->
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

def scrub.test.valid.exact(b: Bool, +k: Re.Bs(), +p: Nat) ->
  {Nt.Test.is_valid(Bool.pick(Nt.Test, b, Nt.Test.exact{k, 1n+p}, Nt.Test.exact{Nt.Name.bool(False{}), 1n+p})) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def scrub.test.valid(o: Nt.Test) -> {Nt.Test.is_valid(ScrubTest(o)) == Nt.Test.is_valid(o) : Bool}:
  match o:
    case Nt.Test.exact{+k, 1n++p}: scrub.test.valid.exact(Nat.is_lt(p, 15n), k, p)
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

def bool.and.false_r(b: Bool) -> {(b && False{}) == False{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def test.calc.exact.big.go(+x0: Nt.Wd, +k1: Re.Bs(), +k2: Re.Bs(), +p: Nat,
  +hx0: {WdCountOk(x0) == True{} : Bool}, +hge: {Nat.is_lt(p, 15n) == False{} : Bool}) ->
  {Some{Nt.Label.is(Nt.Wd.label(x0), k1) && Nat.is_eq(1n+p, Nt.Wd.count(x0))} ==
   Some{Nt.Label.is(Nt.Wd.label(x0), k2) && Nat.is_eq(1n+p, Nt.Wd.count(x0))} : Maybe<&2, Bool>}:
  +ene = nat.lt16.ge16.ne(Nt.Wd.count(x0), p, hx0, hge)
  %Equal.sym(Bool, Nat.is_eq(1n+p, Nt.Wd.count(x0)), False{}, ene) :
    {Some{Nt.Label.is(Nt.Wd.label(x0), k1) && _} == Some{Nt.Label.is(Nt.Wd.label(x0), k2) && _} : Maybe<&2, Bool>}
  %Equal.sym(Bool, Nt.Label.is(Nt.Wd.label(x0), k1) && False{}, False{}, bool.and.false_r(Nt.Label.is(Nt.Wd.label(x0), k1))) :
    {Some{_} == Some{Nt.Label.is(Nt.Wd.label(x0), k2) && False{}} : Maybe<&2, Bool>}
  %Equal.sym(Bool, Nt.Label.is(Nt.Wd.label(x0), k2) && False{}, False{}, bool.and.false_r(Nt.Label.is(Nt.Wd.label(x0), k2))) :
    {Some{False{}} == Some{_} : Maybe<&2, Bool>}
  {==}

def test.calc.exact.big(xw: Nt.Wd, +k1: Re.Bs(), +k2: Re.Bs(), +p: Nat, +yw: Nt.Wd,
  +hx: {WdCountOk(xw) == True{} : Bool}, +hge: {Nat.is_lt(p, 15n) == False{} : Bool}) ->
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

def test.is_ok.exact(+k1: Re.Bs(), +k2: Re.Bs(), +m: Nat, s: Nt.Sort) ->
  {Nt.Test.is_ok(Nt.Test.exact{k1, m}, s) == Nt.Test.is_ok(Nt.Test.exact{k2, m}, s) : Bool}:
  match s:
    case Nt.Sort.value{}: {==}
    case Nt.Sort.none{}: {==}
    case Nt.Sort.head{}: {==}
    case Nt.Sort.other{}: {==}
    case Nt.Sort.raw{}: {==}

def scrub.test.run.exact(b: Bool, +k: Re.Bs(), +p: Nat, +xw: Nt.Wd, +yw: Nt.Wd,
  +hx: {WdCountOk(xw) == True{} : Bool}, eb: {Nat.is_lt(p, 15n) == b : Bool}) ->
  {Nt.Test.run(Bool.pick(Nt.Test, b, Nt.Test.exact{k, 1n+p}, Nt.Test.exact{Nt.Name.bool(False{}), 1n+p}), xw, yw) ==
   Nt.Test.run(Nt.Test.exact{k, 1n+p}, xw, yw) : Maybe<&2, Bool>}:
  match b eb:
    case True{} _: {==}
    case False{} ef:
      %Equal.sym(Bool, Nt.Test.is_ok(Nt.Test.exact{Nt.Name.bool(False{}), 1n+p}, Nt.Wd.sort(xw)),
        Nt.Test.is_ok(Nt.Test.exact{k, 1n+p}, Nt.Wd.sort(xw)), test.is_ok.exact(Nt.Name.bool(False{}), k, 1n+p, Nt.Wd.sort(xw))) :
        {Nt.Test.run.if(_, Nt.Test.calc(Nt.Test.exact{Nt.Name.bool(False{}), 1n+p}, xw, yw)) ==
         Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.exact{k, 1n+p}, Nt.Wd.sort(xw)), Nt.Test.calc(Nt.Test.exact{k, 1n+p}, xw, yw)) : Maybe<&2, Bool>}
      Equal.cong(Maybe<&2, Bool>, Maybe<&2, Bool>, r => Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.exact{k, 1n+p}, Nt.Wd.sort(xw)), r),
        Nt.Test.calc(Nt.Test.exact{Nt.Name.bool(False{}), 1n+p}, xw, yw),
        Nt.Test.calc(Nt.Test.exact{k, 1n+p}, xw, yw),
        test.calc.exact.big(xw, Nt.Name.bool(False{}), k, p, yw, hx, ef))

def scrub.test.run(o: Nt.Test, +xw: Nt.Wd, +yw: Nt.Wd, +hx: {WdCountOk(xw) == True{} : Bool}) ->
  {Nt.Test.run(ScrubTest(o), xw, yw) == Nt.Test.run(o, xw, yw) : Maybe<&2, Bool>}:
  match o:
    case Nt.Test.exact{+k, 1n++p}: scrub.test.run.exact(Nat.is_lt(p, 15n), k, p, xw, yw, hx, {==})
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

def rel.maybe.bit.ignore_y(mx: Maybe<&2, Nt.Number>, +my1: Maybe<&2, Nt.Number>, +my2: Maybe<&2, Nt.Number>) ->
  {Nt.Rel.maybe(Nt.Rel.bit{}, mx, my1) == Nt.Rel.maybe(Nt.Rel.bit{}, mx, my2) : Maybe<&2, Bool>}:
  match mx:
    case None{}: {==}
    case Some{_}: {==}

def test.calc.ignore_y.ptr_t(o: Nt.Test, t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +y1: Nt.Wd, +y2: Nt.Wd,
  h: {TestCodeUsesY(o) == False{} : Bool}) ->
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

def test.calc.ignore_y.step(o: Nt.Test, x: Nt.Wd, +y1: Nt.Wd, +y2: Nt.Wd,
  h: {TestCodeUsesY(o) == False{} : Bool}) ->
  {Nt.Test.calc(o, x, y1) == Nt.Test.calc(o, x, y2) : Maybe<&2, Bool>}:
  match o h:
    case Nt.Test.eq{} hf: K.ft({Nt.Test.calc(Nt.Test.eq{}, x, y1) == Nt.Test.calc(Nt.Test.eq{}, x, y2) : Maybe<&2, Bool>}, hf)
    case Nt.Test.lt{} hf: K.ft({Nt.Test.calc(Nt.Test.lt{}, x, y1) == Nt.Test.calc(Nt.Test.lt{}, x, y2) : Maybe<&2, Bool>}, hf)
    case Nt.Test.same{} hf: K.ft({Nt.Test.calc(Nt.Test.same{}, x, y1) == Nt.Test.calc(Nt.Test.same{}, x, y2) : Maybe<&2, Bool>}, hf)
    case Nt.Test.bits{} hf: K.ft({Nt.Test.calc(Nt.Test.bits{}, x, y1) == Nt.Test.calc(Nt.Test.bits{}, x, y2) : Maybe<&2, Bool>}, hf)
    case Nt.Test.rel{Nt.Rel.eq{}} hf: K.ft({Nt.Test.calc(Nt.Test.rel{Nt.Rel.eq{}}, x, y1) == Nt.Test.calc(Nt.Test.rel{Nt.Rel.eq{}}, x, y2) : Maybe<&2, Bool>}, hf)
    case Nt.Test.rel{Nt.Rel.lt{}} hf: K.ft({Nt.Test.calc(Nt.Test.rel{Nt.Rel.lt{}}, x, y1) == Nt.Test.calc(Nt.Test.rel{Nt.Rel.lt{}}, x, y2) : Maybe<&2, Bool>}, hf)
    case Nt.Test.rel{Nt.Rel.bit{}} _: rel.maybe.bit.ignore_y(Nt.Wd.number(x), Nt.Wd.number(y1), Nt.Wd.number(y2))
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

def test.calc.ignore_y(+o: Nt.Test, x: Nt.Wd, +y1: Nt.Wd, +y2: Nt.Wd,
  h: {TestCodeUsesY(o) == False{} : Bool}) ->
  {Nt.Test.calc(o, x, y1) == Nt.Test.calc(o, x, y2) : Maybe<&2, Bool>}:
  test.calc.ignore_y.step(o, x, y1, y2, h)

def test.run.ignore_y(+o: Nt.Test, +x: Nt.Wd, +y1: Nt.Wd, +y2: Nt.Wd,
  h: {TestCodeUsesY(o) == False{} : Bool}) ->
  {Nt.Test.run(o, x, y1) == Nt.Test.run(o, x, y2) : Maybe<&2, Bool>}:
  Equal.cong(Maybe<&2, Bool>, Maybe<&2, Bool>, r => Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Wd.sort(x)), r),
    Nt.Test.calc(o, x, y1), Nt.Test.calc(o, x, y2), test.calc.ignore_y(o, x, y1, y2, h))

# Properties of ScrubExp & ScrubUnused
def load.ref.eq(b: Bool, x: Nt.Exp, +i: Nat) -> {Cd.Load.ref(b, ScrubExp(x), i) == Cd.Load.ref(b, x, i) : Maybe<&2, Cd.Ref>}:
  match b x:
    case False{} _: {==}
    case True{} Nt.Exp.loc{_}: {==}
    case True{} Nt.Exp.imm{_}: {==}
    case True{} Nt.Exp.reg{_}: {==}
    case True{} Nt.Exp.load{_, _}: {==}
    case True{} Nt.Exp.field{_, _, _}: {==}
    case True{} Nt.Exp.byte{_, _}: {==}
    case True{} Nt.Exp.op{_, _, _}: {==}
    case True{} Nt.Exp.if{_, _, _, _, _}: {==}

def scrub.exp.place(e: Nt.Exp, +ok: Bool) -> {Cd.Exp.place(ScrubExp(e), ok) == Cd.Exp.place(e, ok) : Maybe<&2, Cd.Ref>}:
  match e:
    case Nt.Exp.loc{_}: {==}
    case Nt.Exp.imm{_}: {==}
    case Nt.Exp.reg{_}: {==}
    case Nt.Exp.load{x, +i}: load.ref.eq(ok && Nat.is_lt(i, 1000n), x, i)
    case Nt.Exp.field{_, _, _}: {==}
    case Nt.Exp.byte{_, _}: {==}
    case Nt.Exp.op{_, _, _}: {==}
    case Nt.Exp.if{_, _, _, _, _}: {==}

def scrub.exp.ref(+e: Nt.Exp, +ok: Bool, +t: Nat) -> {Cd.Exp.ref(ScrubExp(e), ok, t) == Cd.Exp.ref(e, ok, t) : Cd.Ref}:
  Equal.cong(Maybe<&2, Cd.Ref>, Cd.Ref, mp => Maybe.default(&2, Cd.Ref, mp, Cd.Ref.local{t}),
    Cd.Exp.place(ScrubExp(e), ok), Cd.Exp.place(e, ok), scrub.exp.place(e, ok))

def scrub.exp.next(+e: Nt.Exp, +ok: Bool, +t: Nat) -> {Cd.Exp.next(ScrubExp(e), ok, t) == Cd.Exp.next(e, ok, t) : Nat}:
  Equal.cong(Maybe<&2, Cd.Ref>, Nat, mp => Bool.pick(Nat, Maybe.is_some(&2, Cd.Ref, mp), t, 1n+t),
    Cd.Exp.place(ScrubExp(e), ok), Cd.Exp.place(e, ok), scrub.exp.place(e, ok))

def scrub.exp.ok2(+e: Nt.Exp, +ok: Bool, +t: Nat) -> {Cd.Exp.ok2(ScrubExp(e), ok, t) == Cd.Exp.ok2(e, ok, t) : Bool}:
  Equal.cong(Cd.Ref, Bool, rf => Cd.Ref.leaves(rf), Cd.Exp.ref(ScrubExp(e), ok, t), Cd.Exp.ref(e, ok, t), scrub.exp.ref(e, ok, t))

def scrub.unused.need(+use: Bool, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  fput: @+d: Nat -> @+t0: Nat -> @+r0: Cd.Out -> {Cd.Exp.put(ScrubExp(e), d, t0, r0) == Cd.Exp.put(e, d, t0, r0) : Cd.Out}) ->
  {Cd.Exp.need(ScrubUnused(use, e), ok, t, r) == Cd.Exp.need(e, ok, t, r) : Cd.Out}:
  match use e fput:
    case False{} Nt.Exp.imm{_} _: {==}
    case False{} Nt.Exp.loc{_} _: {==}
    case False{} Nt.Exp.reg{_} _: {==}
    case False{} Nt.Exp.load{+x, +i} fp:
      %Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(ScrubExp(Nt.Exp.load{x, i}), ok), Cd.Exp.place(Nt.Exp.load{x, i}, ok), scrub.exp.place(Nt.Exp.load{x, i}, ok)) :
        {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), r, Cd.Exp.put(ScrubExp(Nt.Exp.load{x, i}), t, t, r)) ==
         Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{x, i}, ok)), r, Cd.Exp.put(Nt.Exp.load{x, i}, t, t, r)) : Cd.Out}
      %Equal.sym(Cd.Out, Cd.Exp.put(ScrubExp(Nt.Exp.load{x, i}), t, t, r), Cd.Exp.put(Nt.Exp.load{x, i}, t, t, r), fp(t)(t)(r)) :
        {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{x, i}, ok)), r, _) ==
         Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{x, i}, ok)), r, Cd.Exp.put(Nt.Exp.load{x, i}, t, t, r)) : Cd.Out}
      {==}
    case False{} Nt.Exp.field{+k, +x, +i} fp: fp(t)(t)(r)
    case False{} Nt.Exp.byte{+x, +y} fp: fp(t)(t)(r)
    case False{} Nt.Exp.op{+o, +x, +y} fp: fp(t)(t)(r)
    case False{} Nt.Exp.if{+o, +x, +y, +a, +b} fp: fp(t)(t)(r)
    case True{} +e0 fp:
      %Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(ScrubExp(e0), ok), Cd.Exp.place(e0, ok), scrub.exp.place(e0, ok)) :
        {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), r, Cd.Exp.put(ScrubExp(e0), t, t, r)) ==
         Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e0, ok)), r, Cd.Exp.put(e0, t, t, r)) : Cd.Out}
      %Equal.sym(Cd.Out, Cd.Exp.put(ScrubExp(e0), t, t, r), Cd.Exp.put(e0, t, t, r), fp(t)(t)(r)) :
        {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e0, ok)), r, _) ==
         Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e0, ok)), r, Cd.Exp.put(e0, t, t, r)) : Cd.Out}
      {==}

def scrub.op.calc.eq(use: Bool, +o: Nt.Op, +xr: Cd.Ref, +y: Nt.Exp, +ok: Bool, +u: Nat,
  eu: {OpCodeUsesY(o) == use : Bool}) ->
  {Cd.Op.calc(o, xr, Cd.Exp.ref(ScrubUnused(use, y), ok, u)) == Cd.Op.calc(o, xr, Cd.Exp.ref(y, ok, u)) : Cd.Calc}:
  match use eu:
    case True{} _:
      Equal.cong(Cd.Ref, Cd.Calc, rf => Cd.Op.calc(o, xr, rf), Cd.Exp.ref(ScrubExp(y), ok, u), Cd.Exp.ref(y, ok, u), scrub.exp.ref(y, ok, u))
    case False{} ef:
      op.calc.ignore_y(o, xr, Cd.Exp.ref(ScrubUnused(False{}, y), ok, u), Cd.Exp.ref(y, ok, u), ef)

def scrub.test.steps.eq.y(use: Bool, +o: Nt.Test, +xr: Cd.Ref, +y: Nt.Exp, +ok: Bool, +u: Nat,
  eu: {TestCodeUsesY(o) == use : Bool}) ->
  {Cd.Test.steps(o, xr, Cd.Exp.ref(ScrubUnused(use, y), ok, u)) == Cd.Test.steps(o, xr, Cd.Exp.ref(y, ok, u)) : List<&2, Cd.Step>}:
  match use eu:
    case True{} _:
      Equal.cong(Cd.Ref, List<&2, Cd.Step>, rf => Cd.Test.steps(o, xr, rf),
        Cd.Exp.ref(ScrubExp(y), ok, u), Cd.Exp.ref(y, ok, u), scrub.exp.ref(y, ok, u))
    case False{} ef:
      test.steps.ignore_y(o, xr, Cd.Exp.ref(ScrubUnused(False{}, y), ok, u), Cd.Exp.ref(y, ok, u), ef)

def scrub.test.steps.eq(+use: Bool, +o: Nt.Test, +xr: Cd.Ref, +y: Nt.Exp, +ok: Bool, +u: Nat,
  eu: {TestCodeUsesY(o) == use : Bool}) ->
  {Cd.Test.steps(ScrubTest(o), xr, Cd.Exp.ref(ScrubUnused(use, y), ok, u)) == Cd.Test.steps(o, xr, Cd.Exp.ref(y, ok, u)) : List<&2, Cd.Step>}:
  Equal.trans(List<&2, Cd.Step>,
    Cd.Test.steps(ScrubTest(o), xr, Cd.Exp.ref(ScrubUnused(use, y), ok, u)),
    Cd.Test.steps(o, xr, Cd.Exp.ref(ScrubUnused(use, y), ok, u)),
    Cd.Test.steps(o, xr, Cd.Exp.ref(y, ok, u)),
    scrub.test.steps(o, xr, Cd.Exp.ref(ScrubUnused(use, y), ok, u)),
    scrub.test.steps.eq.y(use, o, xr, y, ok, u, eu))

def scrub.exp.put(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out) ->
  {Cd.Exp.put(ScrubExp(e), d, t, r) == Cd.Exp.put(e, d, t, r) : Cd.Out}:
  match e:
    case Nt.Exp.loc{_}: {==}
    case Nt.Exp.imm{_}: {==}
    case Nt.Exp.reg{_}: {==}
    case Nt.Exp.load{+x, +i}:
      %Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(Nt.Exp.load{ScrubExp(x), i}, True{}), Cd.Exp.place(Nt.Exp.load{x, i}, True{}), scrub.exp.place(Nt.Exp.load{x, i}, True{})) :
        {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _),
           Cd.Give(Ma.Op.move{}, Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}), Cd.Ref.any{}, d, r),
           Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(ScrubExp(x), False{})), Cd.Load.put(Cd.Exp.ref(ScrubExp(x), False{}, t), i, d, r),
             Cd.Exp.put(ScrubExp(x), t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r)))) ==
         Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{x, i}, True{})),
           Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r),
           Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r),
             Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r)))) : Cd.Out}
      %Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(ScrubExp(x), False{}), Cd.Exp.place(x, False{}), scrub.exp.place(x, False{})) :
        {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{x, i}, True{})),
           Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r),
           Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), Cd.Load.put(Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}), i, d, r),
             Cd.Exp.put(ScrubExp(x), t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r)))) ==
         Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{x, i}, True{})),
           Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r),
           Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r),
             Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r)))) : Cd.Out}
      %Equal.sym(Cd.Out, Cd.Exp.put(ScrubExp(x), t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r)), Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r)),
        scrub.exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r))) :
        {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{x, i}, True{})),
           Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r),
           Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r), _)) ==
         Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{x, i}, True{})),
           Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r),
           Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r),
             Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r)))) : Cd.Out}
      {==}
    case Nt.Exp.field{+k, +x, +i}:
      +o = Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r)
      %Equal.sym(Cd.Ref, Cd.Exp.ref(ScrubExp(x), False{}, t), Cd.Exp.ref(x, False{}, t), scrub.exp.ref(x, False{}, t)) :
        {Cd.Exp.need(ScrubExp(x), False{}, t, Cd.Field.put(Nt.Special.of(k), i, _, d, r)) == Cd.Exp.need(x, False{}, t, o) : Cd.Out}
      scrub.unused.need(True{}, x, False{}, t, o, +d0 => +t0 => +r0 => scrub.exp.put(x, d0, t0, r0))
    case Nt.Exp.byte{+x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +o = Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)
      +p = Cd.Exp.need(y, ok, u, o)
      %Equal.sym(Nat, Cd.Exp.next(ScrubExp(x), True{}, t), u, scrub.exp.next(x, True{}, t)) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(ScrubExp(y), Cd.Exp.ok2(ScrubExp(x), True{}, t), _,
           Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(ScrubExp(x), True{}, t), Cd.Exp.ref(ScrubExp(y), Cd.Exp.ok2(ScrubExp(x), True{}, t), _), d, r))) ==
         Cd.Exp.need(x, True{}, t, p) : Cd.Out}
      %Equal.sym(Bool, Cd.Exp.ok2(ScrubExp(x), True{}, t), ok, scrub.exp.ok2(x, True{}, t)) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(ScrubExp(y), _, u,
           Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(ScrubExp(x), True{}, t), Cd.Exp.ref(ScrubExp(y), _, u), d, r))) ==
         Cd.Exp.need(x, True{}, t, p) : Cd.Out}
      %Equal.sym(Cd.Ref, Cd.Exp.ref(ScrubExp(x), True{}, t), Cd.Exp.ref(x, True{}, t), scrub.exp.ref(x, True{}, t)) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(ScrubExp(y), ok, u,
           Cd.Give(Ma.Op.byte{}, _, Cd.Exp.ref(ScrubExp(y), ok, u), d, r))) ==
         Cd.Exp.need(x, True{}, t, p) : Cd.Out}
      %Equal.sym(Cd.Ref, Cd.Exp.ref(ScrubExp(y), ok, u), Cd.Exp.ref(y, ok, u), scrub.exp.ref(y, ok, u)) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(ScrubExp(y), ok, u,
           Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), _, d, r))) ==
         Cd.Exp.need(x, True{}, t, p) : Cd.Out}
      %Equal.sym(Cd.Out, Cd.Exp.need(ScrubExp(y), ok, u, o), p, scrub.unused.need(True{}, y, ok, u, o, +d0 => +t0 => +r0 => scrub.exp.put(y, d0, t0, r0))) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, _) == Cd.Exp.need(x, True{}, t, p) : Cd.Out}
      scrub.unused.need(True{}, x, True{}, t, p, +d0 => +t0 => +r0 => scrub.exp.put(x, d0, t0, r0))
    case Nt.Exp.op{+o, +x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +q = Cd.Calc.put(Cd.Op.calc(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r)
      +p = Cd.Exp.need(y, ok, u, q)
      +sy = ScrubUnused(OpCodeUsesY(o), y)
      %Equal.sym(Nat, Cd.Exp.next(ScrubExp(x), True{}, t), u, scrub.exp.next(x, True{}, t)) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(sy, Cd.Exp.ok2(ScrubExp(x), True{}, t), _,
           Cd.Calc.put(Cd.Op.calc(o, Cd.Exp.ref(ScrubExp(x), True{}, t), Cd.Exp.ref(sy, Cd.Exp.ok2(ScrubExp(x), True{}, t), _)), d, r))) ==
         Cd.Exp.need(x, True{}, t, p) : Cd.Out}
      %Equal.sym(Bool, Cd.Exp.ok2(ScrubExp(x), True{}, t), ok, scrub.exp.ok2(x, True{}, t)) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(sy, _, u,
           Cd.Calc.put(Cd.Op.calc(o, Cd.Exp.ref(ScrubExp(x), True{}, t), Cd.Exp.ref(sy, _, u)), d, r))) ==
         Cd.Exp.need(x, True{}, t, p) : Cd.Out}
      %Equal.sym(Cd.Ref, Cd.Exp.ref(ScrubExp(x), True{}, t), Cd.Exp.ref(x, True{}, t), scrub.exp.ref(x, True{}, t)) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(sy, ok, u,
           Cd.Calc.put(Cd.Op.calc(o, _, Cd.Exp.ref(sy, ok, u)), d, r))) ==
         Cd.Exp.need(x, True{}, t, p) : Cd.Out}
      %Equal.sym(Cd.Calc, Cd.Op.calc(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(sy, ok, u)), Cd.Op.calc(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)),
        scrub.op.calc.eq(OpCodeUsesY(o), o, Cd.Exp.ref(x, True{}, t), y, ok, u, {==})) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(sy, ok, u, Cd.Calc.put(_, d, r))) == Cd.Exp.need(x, True{}, t, p) : Cd.Out}
      %Equal.sym(Cd.Out, Cd.Exp.need(sy, ok, u, q), p, scrub.unused.need(OpCodeUsesY(o), y, ok, u, q, +d0 => +t0 => +r0 => scrub.exp.put(y, d0, t0, r0))) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, _) == Cd.Exp.need(x, True{}, t, p) : Cd.Out}
      scrub.unused.need(True{}, x, True{}, t, p, +d0 => +t0 => +r0 => scrub.exp.put(x, d0, t0, r0))
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +m0 = Cd.Exp.put(b, d, t, r)
      +h0 = Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), m0))
      +q = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0)
      +p = Cd.Exp.need(y, ok, u, q)
      +sy = ScrubUnused(TestCodeUsesY(o), y)
      %Equal.sym(Nat, Cd.Exp.next(ScrubExp(x), True{}, t), u, scrub.exp.next(x, True{}, t)) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(sy, Cd.Exp.ok2(ScrubExp(x), True{}, t), _,
           Cd.Steps.put(Cd.Test.steps(ScrubTest(o), Cd.Exp.ref(ScrubExp(x), True{}, t), Cd.Exp.ref(sy, Cd.Exp.ok2(ScrubExp(x), True{}, t), _)),
             Cd.Out.count(Cd.Exp.put(ScrubExp(a), d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(ScrubExp(b), d, t, r)))),
             Cd.Out.count(Cd.Exp.put(ScrubExp(b), d, t, r)),
             Cd.Exp.put(ScrubExp(a), d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(ScrubExp(b), d, t, r)))))) ==
         Cd.Exp.need(x, True{}, t, p) : Cd.Out}
      %Equal.sym(Bool, Cd.Exp.ok2(ScrubExp(x), True{}, t), ok, scrub.exp.ok2(x, True{}, t)) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(sy, _, u,
           Cd.Steps.put(Cd.Test.steps(ScrubTest(o), Cd.Exp.ref(ScrubExp(x), True{}, t), Cd.Exp.ref(sy, _, u)),
             Cd.Out.count(Cd.Exp.put(ScrubExp(a), d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(ScrubExp(b), d, t, r)))),
             Cd.Out.count(Cd.Exp.put(ScrubExp(b), d, t, r)),
             Cd.Exp.put(ScrubExp(a), d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(ScrubExp(b), d, t, r)))))) ==
         Cd.Exp.need(x, True{}, t, p) : Cd.Out}
      %Equal.sym(Cd.Ref, Cd.Exp.ref(ScrubExp(x), True{}, t), Cd.Exp.ref(x, True{}, t), scrub.exp.ref(x, True{}, t)) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(sy, ok, u,
           Cd.Steps.put(Cd.Test.steps(ScrubTest(o), _, Cd.Exp.ref(sy, ok, u)),
             Cd.Out.count(Cd.Exp.put(ScrubExp(a), d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(ScrubExp(b), d, t, r)))),
             Cd.Out.count(Cd.Exp.put(ScrubExp(b), d, t, r)),
             Cd.Exp.put(ScrubExp(a), d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(ScrubExp(b), d, t, r)))))) ==
         Cd.Exp.need(x, True{}, t, p) : Cd.Out}
      %Equal.sym(Cd.Out, Cd.Exp.put(ScrubExp(b), d, t, r), m0, scrub.exp.put(b, d, t, r)) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(sy, ok, u,
           Cd.Steps.put(Cd.Test.steps(ScrubTest(o), Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(sy, ok, u)),
             Cd.Out.count(Cd.Exp.put(ScrubExp(a), d, t, Cd.Go(Cd.Out.count(r), _))),
             Cd.Out.count(_),
             Cd.Exp.put(ScrubExp(a), d, t, Cd.Go(Cd.Out.count(r), _))))) ==
         Cd.Exp.need(x, True{}, t, p) : Cd.Out}
      %Equal.sym(Cd.Out, Cd.Exp.put(ScrubExp(a), d, t, Cd.Go(Cd.Out.count(r), m0)), h0, scrub.exp.put(a, d, t, Cd.Go(Cd.Out.count(r), m0))) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(sy, ok, u,
           Cd.Steps.put(Cd.Test.steps(ScrubTest(o), Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(sy, ok, u)),
             Cd.Out.count(_), Cd.Out.count(m0), _))) ==
         Cd.Exp.need(x, True{}, t, p) : Cd.Out}
      %Equal.sym(List<&2, Cd.Step>, Cd.Test.steps(ScrubTest(o), Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(sy, ok, u)),
        Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)),
        scrub.test.steps.eq(TestCodeUsesY(o), o, Cd.Exp.ref(x, True{}, t), y, ok, u, {==})) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, Cd.Exp.need(sy, ok, u, Cd.Steps.put(_, Cd.Out.count(h0), Cd.Out.count(m0), h0))) ==
         Cd.Exp.need(x, True{}, t, p) : Cd.Out}
      %Equal.sym(Cd.Out, Cd.Exp.need(sy, ok, u, q), p, scrub.unused.need(TestCodeUsesY(o), y, ok, u, q, +d0 => +t0 => +r0 => scrub.exp.put(y, d0, t0, r0))) :
        {Cd.Exp.need(ScrubExp(x), True{}, t, _) == Cd.Exp.need(x, True{}, t, p) : Cd.Out}
      scrub.unused.need(True{}, x, True{}, t, p, +d0 => +t0 => +r0 => scrub.exp.put(x, d0, t0, r0))

def scrub.exp.need(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out) ->
  {Cd.Exp.need(ScrubExp(e), ok, t, r) == Cd.Exp.need(e, ok, t, r) : Cd.Out}:
  scrub.unused.need(True{}, e, ok, t, r, +d0 => +t0 => +r0 => scrub.exp.put(e, d0, t0, r0))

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
      Equal.cong(Nat, Nat, m => Nat.add(m, 2n), Ex.Exp.budget(ScrubExp(x)), Ex.Exp.budget(x), scrub.exp.budget(x))
    case Nt.Exp.field{_, +x, _}:
      Equal.cong(Nat, Nat, m => Nat.add(m, 6n), Ex.Exp.budget(ScrubExp(x)), Ex.Exp.budget(x), scrub.exp.budget(x))
    case Nt.Exp.byte{+x, +y}:
      %Equal.sym(Nat, Ex.Exp.budget(ScrubExp(x)), Ex.Exp.budget(x), scrub.exp.budget(x)) :
        {Nat.add(_, Nat.add(Ex.Exp.budget(ScrubExp(y)), 2n)) == Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 2n)) : Nat}
      %Equal.sym(Nat, Ex.Exp.budget(ScrubExp(y)), Ex.Exp.budget(y), scrub.exp.budget(y)) :
        {Nat.add(Ex.Exp.budget(x), Nat.add(_, 2n)) == Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 2n)) : Nat}
      {==}
    case Nt.Exp.op{+o, +x, +y}:
      %Equal.sym(Nat, Ex.Exp.budget(ScrubExp(x)), Ex.Exp.budget(x), scrub.exp.budget(x)) :
        {Nat.add(_, Nat.add(Ex.Exp.budget(ScrubUnused(OpCodeUsesY(o), y)), 4n)) == Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)) : Nat}
      %Equal.sym(Nat, Ex.Exp.budget(ScrubUnused(OpCodeUsesY(o), y)), Ex.Exp.budget(y), scrub.unused.budget(OpCodeUsesY(o), y, scrub.exp.budget(y))) :
        {Nat.add(Ex.Exp.budget(x), Nat.add(_, 4n)) == Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)) : Nat}
      {==}
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      %Equal.sym(Nat, Ex.Exp.budget(ScrubExp(x)), Ex.Exp.budget(x), scrub.exp.budget(x)) :
        {Nat.add(_, Nat.add(Ex.Exp.budget(ScrubUnused(TestCodeUsesY(o), y)), Nat.add(6n, Nat.max(Ex.Exp.budget(ScrubExp(a)), Ex.Exp.budget(ScrubExp(b)))))) ==
         Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), Nat.add(6n, Nat.max(Ex.Exp.budget(a), Ex.Exp.budget(b))))) : Nat}
      %Equal.sym(Nat, Ex.Exp.budget(ScrubUnused(TestCodeUsesY(o), y)), Ex.Exp.budget(y), scrub.unused.budget(TestCodeUsesY(o), y, scrub.exp.budget(y))) :
        {Nat.add(Ex.Exp.budget(x), Nat.add(_, Nat.add(6n, Nat.max(Ex.Exp.budget(ScrubExp(a)), Ex.Exp.budget(ScrubExp(b)))))) ==
         Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), Nat.add(6n, Nat.max(Ex.Exp.budget(a), Ex.Exp.budget(b))))) : Nat}
      %Equal.sym(Nat, Ex.Exp.budget(ScrubExp(a)), Ex.Exp.budget(a), scrub.exp.budget(a)) :
        {Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), Nat.add(6n, Nat.max(_, Ex.Exp.budget(ScrubExp(b)))))) ==
         Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), Nat.add(6n, Nat.max(Ex.Exp.budget(a), Ex.Exp.budget(b))))) : Nat}
      %Equal.sym(Nat, Ex.Exp.budget(ScrubExp(b)), Ex.Exp.budget(b), scrub.exp.budget(b)) :
        {Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), Nat.add(6n, Nat.max(Ex.Exp.budget(a), _)))) ==
         Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), Nat.add(6n, Nat.max(Ex.Exp.budget(a), Ex.Exp.budget(b))))) : Nat}
      {==}

def scrub.unused.valid(use: Bool, e: Nt.Exp, +nv: Nat,
  h: {Nt.Exp.is_valid(ScrubExp(e), nv) == True{} : Bool}) ->
  {Nt.Exp.is_valid(ScrubUnused(use, e), nv) == True{} : Bool}:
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

def scrub.exp.valid(e: Nt.Exp, +nv: Nat, h: {Nt.Exp.is_valid(e, nv) == True{} : Bool}) ->
  {Nt.Exp.is_valid(ScrubExp(e), nv) == True{} : Bool}:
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
      +h1 = K.and.l(Nt.Op.is_valid(o) && Nt.Exp.is_valid(x, nv), Nt.Exp.is_valid(y, nv), h0)
      +hvy = K.and.r(Nt.Op.is_valid(o) && Nt.Exp.is_valid(x, nv), Nt.Exp.is_valid(y, nv), h0)
      +hvo = K.and.l(Nt.Op.is_valid(o), Nt.Exp.is_valid(x, nv), h1)
      +hvx = K.and.r(Nt.Op.is_valid(o), Nt.Exp.is_valid(x, nv), h1)
      K.and.i(Nt.Op.is_valid(o) && Nt.Exp.is_valid(ScrubExp(x), nv), Nt.Exp.is_valid(ScrubUnused(OpCodeUsesY(o), y), nv),
        K.and.i(Nt.Op.is_valid(o), Nt.Exp.is_valid(ScrubExp(x), nv), hvo, scrub.exp.valid(x, nv, hvx)),
        scrub.unused.valid(OpCodeUsesY(o), y, nv, scrub.exp.valid(y, nv, hvy)))
    case Nt.Exp.if{+o, +x, +y, +a, +b} +h0:
      +h1 = K.and.l(((Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, nv)) && Nt.Exp.is_valid(y, nv)) && Nt.Exp.is_valid(a, nv), Nt.Exp.is_valid(b, nv), h0)
      +hvb = K.and.r(((Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, nv)) && Nt.Exp.is_valid(y, nv)) && Nt.Exp.is_valid(a, nv), Nt.Exp.is_valid(b, nv), h0)
      +h2 = K.and.l((Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, nv)) && Nt.Exp.is_valid(y, nv), Nt.Exp.is_valid(a, nv), h1)
      +hva = K.and.r((Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, nv)) && Nt.Exp.is_valid(y, nv), Nt.Exp.is_valid(a, nv), h1)
      +h3 = K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, nv), Nt.Exp.is_valid(y, nv), h2)
      +hvy = K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, nv), Nt.Exp.is_valid(y, nv), h2)
      +hvo = K.and.l(Nt.Test.is_valid(o), Nt.Exp.is_valid(x, nv), h3)
      +hvx = K.and.r(Nt.Test.is_valid(o), Nt.Exp.is_valid(x, nv), h3)
      +hvo_s : {Nt.Test.is_valid(ScrubTest(o)) == True{} : Bool} = (%Equal.sym(Bool, Nt.Test.is_valid(ScrubTest(o)), Nt.Test.is_valid(o), scrub.test.valid(o)) : {_ == True{} : Bool}; hvo)
      K.and.i(((Nt.Test.is_valid(ScrubTest(o)) && Nt.Exp.is_valid(ScrubExp(x), nv)) && Nt.Exp.is_valid(ScrubUnused(TestCodeUsesY(o), y), nv)) && Nt.Exp.is_valid(ScrubExp(a), nv), Nt.Exp.is_valid(ScrubExp(b), nv),
        K.and.i((Nt.Test.is_valid(ScrubTest(o)) && Nt.Exp.is_valid(ScrubExp(x), nv)) && Nt.Exp.is_valid(ScrubUnused(TestCodeUsesY(o), y), nv), Nt.Exp.is_valid(ScrubExp(a), nv),
          K.and.i(Nt.Test.is_valid(ScrubTest(o)) && Nt.Exp.is_valid(ScrubExp(x), nv), Nt.Exp.is_valid(ScrubUnused(TestCodeUsesY(o), y), nv),
            K.and.i(Nt.Test.is_valid(ScrubTest(o)), Nt.Exp.is_valid(ScrubExp(x), nv), hvo_s, scrub.exp.valid(x, nv, hvx)),
            scrub.unused.valid(TestCodeUsesY(o), y, nv, scrub.exp.valid(y, nv, hvy))),
          scrub.exp.valid(a, nv, hva)),
        scrub.exp.valid(b, nv, hvb))

# Semantic preservation of ScrubExp + WdCountOk preservation
def scrub.unused.run(use: Bool, e: Nt.Exp, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +yw: Nt.Wd,
  h: {Nt.Exp.run(ScrubExp(e), vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}) ->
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

def scrub.op.run.eq(use: Bool, +o: Nt.Op, +xw: Nt.Wd, +yw: Nt.Wd, +yw2: Nt.Wd,
  eu: {OpCodeUsesY(o) == use : Bool},
  hu: Bool.pick(Data, use, {yw2 == yw : Nt.Wd}, Unit)) ->
  {Nt.Op.run(o, xw, yw2) == Nt.Op.run(o, xw, yw) : Maybe<&2, Nt.Wd>}:
  match use eu hu:
    case True{} _ ey: %Equal.sym(Nt.Wd, yw2, yw, ey) : {Nt.Op.run(o, xw, _) == Nt.Op.run(o, xw, yw) : Maybe<&2, Nt.Wd>}; {==}
    case False{} ef _: op.run.ignore_y(o, xw, yw2, yw, ef)

def scrub.test.run.eq.y(use: Bool, +o: Nt.Test, +xw: Nt.Wd, +yw: Nt.Wd, +yw2: Nt.Wd,
  eu: {TestCodeUsesY(o) == use : Bool},
  hu: Bool.pick(Data, use, {yw2 == yw : Nt.Wd}, Unit)) ->
  {Nt.Test.run(o, xw, yw2) == Nt.Test.run(o, xw, yw) : Maybe<&2, Bool>}:
  match use eu hu:
    case True{} _ ey: %Equal.sym(Nt.Wd, yw2, yw, ey) : {Nt.Test.run(o, xw, _) == Nt.Test.run(o, xw, yw) : Maybe<&2, Bool>}; {==}
    case False{} ef _: test.run.ignore_y(o, xw, yw2, yw, ef)

def scrub.test.run.eq(use: Bool, +o: Nt.Test, +xw: Nt.Wd, +yw: Nt.Wd, +yw2: Nt.Wd,
  +hx: {WdCountOk(xw) == True{} : Bool},
  eu: {TestCodeUsesY(o) == use : Bool},
  hu: Bool.pick(Data, use, {yw2 == yw : Nt.Wd}, Unit)) ->
  {Nt.Test.run(ScrubTest(o), xw, yw2) == Nt.Test.run(o, xw, yw) : Maybe<&2, Bool>}:
  Equal.trans(Maybe<&2, Bool>, Nt.Test.run(ScrubTest(o), xw, yw2), Nt.Test.run(o, xw, yw2), Nt.Test.run(o, xw, yw),
    scrub.test.run(o, xw, yw2, hx),
    scrub.test.run.eq.y(use, o, xw, yw, yw2, eu, hu))

def scrub.exp.run.load(+x: Nt.Exp, +i: Nat, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  +hws: AllCountOk(ws),
  fx: @+xw: Nt.Wd -> {Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    K.P2({Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {WdCountOk(xw) == True{} : Bool}),
  sx: Sigma<&2, &2, Nt.Wd, xw => K.P2({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Nt.Mem.load(ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>})>) ->
  K.P2({Nt.Exp.load.run(ws, pg, Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), i) == Some{w} : Maybe<&2, Nt.Wd>}, {WdCountOk(w) == True{} : Bool}):
  (+xw, (evx, +hl)) = sx
  +evx_s = K.p2.fst({Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {WdCountOk(xw) == True{} : Bool}, fx(xw)(evx))
  ((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Some{xw}, evx_s) : {Nt.Exp.load.run(ws, pg, _, i) == Some{w} : Maybe<&2, Nt.Wd>}; hl),
   mem.load.count_ok(ws, pg, xw, i, w, hws, hl))

def scrub.exp.run.field(+k: Re.Bs(), +x: Nt.Exp, +i: Nat, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  +hws: AllCountOk(ws),
  fx: @+xw: Nt.Wd -> {Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    K.P2({Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {WdCountOk(xw) == True{} : Bool}),
  sx: Sigma<&2, &2, Nt.Wd, xw => K.P2({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Nt.Exp.field.run(ws, pg, k, Some{xw}, i) == Some{w} : Maybe<&2, Nt.Wd>})>) ->
  K.P2({Nt.Exp.field.run(ws, pg, k, Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), i) == Some{w} : Maybe<&2, Nt.Wd>}, {WdCountOk(w) == True{} : Bool}):
  (+xw, (evx, +hf)) = sx
  +evx_s = K.p2.fst({Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {WdCountOk(xw) == True{} : Bool}, fx(xw)(evx))
  ((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Some{xw}, evx_s) : {Nt.Exp.field.run(ws, pg, k, _, i) == Some{w} : Maybe<&2, Nt.Wd>}; hf),
   exp.field.if.count_ok(Nt.Label.is(Nt.Wd.label(xw), k) && Nat.is_lt(i, Nt.Wd.count(xw)), ws, pg, xw, i, w, hws, hf))

def scrub.exp.run.byte.go(+x: Nt.Exp, +y: Nt.Exp, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  +xw: Nt.Wd, +yw: Nt.Wd,
  +evx_s: {Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
  +evy_s: {Nt.Exp.run(ScrubExp(y), vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>},
  +hb: {Nt.Exp.byte.run(ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  K.P2({Nt.Exp.byte.run(ws, pg, Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Nt.Exp.run(ScrubExp(y), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}, {WdCountOk(w) == True{} : Bool}):
  ((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Some{xw}, evx_s) : {Nt.Exp.byte.run(ws, pg, _, Nt.Exp.run(ScrubExp(y), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>};
    %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(ScrubExp(y), vs, ws, gs, pg), Some{yw}, evy_s) : {Nt.Exp.byte.run(ws, pg, Some{xw}, _) == Some{w} : Maybe<&2, Nt.Wd>}; hb),
   exp.byte.run.count_ok(ws, pg, xw, yw, w, hb))

def scrub.exp.run.byte(+x: Nt.Exp, +y: Nt.Exp, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  fx: @+xw: Nt.Wd -> {Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    K.P2({Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {WdCountOk(xw) == True{} : Bool}),
  fy: @+yw: Nt.Wd -> {Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>} ->
    K.P2({Nt.Exp.run(ScrubExp(y), vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {WdCountOk(yw) == True{} : Bool}),
  sxy: Sigma<&2, &2, Nt.Wd, xw => Sigma<&2, &2, Nt.Wd, yw =>
    K.P2({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
      K.P2({Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>},
        {Nt.Exp.byte.run(ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>}))>>) ->
  K.P2({Nt.Exp.byte.run(ws, pg, Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Nt.Exp.run(ScrubExp(y), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}, {WdCountOk(w) == True{} : Bool}):
  (+xw, (+yw, (evx, (evy, hb)))) = sxy
  +evx_s = K.p2.fst({Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {WdCountOk(xw) == True{} : Bool}, fx(xw)(evx))
  +evy_s = K.p2.fst({Nt.Exp.run(ScrubExp(y), vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {WdCountOk(yw) == True{} : Bool}, fy(yw)(evy))
  scrub.exp.run.byte.go(x, y, vs, ws, gs, pg, w, xw, yw, evx_s, evy_s, hb)

def scrub.exp.run.op.of(+o: Nt.Op, +x: Nt.Exp, +y: Nt.Exp, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  +xw: Nt.Wd, +yw: Nt.Wd, +hx: {WdCountOk(xw) == True{} : Bool},
  +evx_s: {Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
  +hop: {Nt.Op.run(o, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>},
  sy: Sigma<&2, &2, Nt.Wd, yw2 =>
    K.P2({Nt.Exp.run(ScrubUnused(OpCodeUsesY(o), y), vs, ws, gs, pg) == Some{yw2} : Maybe<&2, Nt.Wd>},
      Bool.pick(Data, OpCodeUsesY(o), {yw2 == yw : Nt.Wd}, Unit))>) ->
  K.P2({Nt.Exp.op.run(o, Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Nt.Exp.run(ScrubUnused(OpCodeUsesY(o), y), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}, {WdCountOk(w) == True{} : Bool}):
  (+yw2, (evy2, hy2)) = sy
  +eop : {Nt.Op.run(o, xw, yw2) == Some{w} : Maybe<&2, Nt.Wd>} =
    Equal.trans(Maybe<&2, Nt.Wd>, Nt.Op.run(o, xw, yw2), Nt.Op.run(o, xw, yw), Some{w},
      scrub.op.run.eq(OpCodeUsesY(o), o, xw, yw, yw2, {==}, hy2), hop)
  ((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Some{xw}, evx_s) : {Nt.Exp.op.run(o, _, Nt.Exp.run(ScrubUnused(OpCodeUsesY(o), y), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>};
    %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(ScrubUnused(OpCodeUsesY(o), y), vs, ws, gs, pg), Some{yw2}, evy2) : {Nt.Exp.op.run(o, Some{xw}, _) == Some{w} : Maybe<&2, Nt.Wd>}; eop),
   op.run.count_ok(o, xw, yw, w, hx, hop))

def scrub.exp.run.op(+o: Nt.Op, +x: Nt.Exp, +y: Nt.Exp, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  fx: @+xw: Nt.Wd -> {Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    K.P2({Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {WdCountOk(xw) == True{} : Bool}),
  fy: @+yw: Nt.Wd -> {Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>} ->
    K.P2({Nt.Exp.run(ScrubExp(y), vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {WdCountOk(yw) == True{} : Bool}),
  sxy: Sigma<&2, &2, Nt.Wd, xw => Sigma<&2, &2, Nt.Wd, yw =>
    K.P2({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
      K.P2({Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>},
        {Nt.Op.run(o, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>}))>>) ->
  K.P2({Nt.Exp.op.run(o, Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Nt.Exp.run(ScrubUnused(OpCodeUsesY(o), y), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}, {WdCountOk(w) == True{} : Bool}):
  (+xw, (+yw, (evx, (evy, hop)))) = sxy
  +rx = fx(xw)(evx)
  +evx_s = K.p2.fst({Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {WdCountOk(xw) == True{} : Bool}, rx)
  +hx = K.p2.snd({Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {WdCountOk(xw) == True{} : Bool}, rx)
  +evy_s = K.p2.fst({Nt.Exp.run(ScrubExp(y), vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {WdCountOk(yw) == True{} : Bool}, fy(yw)(evy))
  scrub.exp.run.op.of(o, x, y, vs, ws, gs, pg, w, xw, yw, hx, evx_s, hop,
    scrub.unused.run(OpCodeUsesY(o), y, vs, ws, gs, pg, yw, evy_s))

def scrub.exp.run.if.branch(res: Bool, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +b: Nt.Exp,
  +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  +et: {Nt.Exp.test.run(ScrubTest(o), Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Nt.Exp.run(ScrubUnused(TestCodeUsesY(o), y), vs, ws, gs, pg)) == Some{res} : Maybe<&2, Bool>},
  hb: {Bool.pick(Maybe<&2, Nt.Wd>, res, Nt.Exp.run(a, vs, ws, gs, pg), Nt.Exp.run(b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>},
  fa: {Nt.Exp.run(a, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} -> K.P2({Nt.Exp.run(ScrubExp(a), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {WdCountOk(w) == True{} : Bool}),
  fb: {Nt.Exp.run(b, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} -> K.P2({Nt.Exp.run(ScrubExp(b), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {WdCountOk(w) == True{} : Bool})) ->
  K.P2({Nt.Exp.if.run(Nt.Exp.test.run(ScrubTest(o), Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Nt.Exp.run(ScrubUnused(TestCodeUsesY(o), y), vs, ws, gs, pg)),
    Nt.Exp.run(ScrubExp(a), vs, ws, gs, pg), Nt.Exp.run(ScrubExp(b), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}, {WdCountOk(w) == True{} : Bool}):
  match res et hb:
    case True{} et0 hb0:
      +ra = fa(hb0)
      +eva_s = K.p2.fst({Nt.Exp.run(ScrubExp(a), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {WdCountOk(w) == True{} : Bool}, ra)
      +hw = K.p2.snd({Nt.Exp.run(ScrubExp(a), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {WdCountOk(w) == True{} : Bool}, ra)
      ((%Equal.sym(Maybe<&2, Bool>, Nt.Exp.test.run(ScrubTest(o), Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Nt.Exp.run(ScrubUnused(TestCodeUsesY(o), y), vs, ws, gs, pg)), Some{True{}}, et0) :
        {Nt.Exp.if.run(_, Nt.Exp.run(ScrubExp(a), vs, ws, gs, pg), Nt.Exp.run(ScrubExp(b), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}; eva_s), hw)
    case False{} et0 hb0:
      +rb = fb(hb0)
      +evb_s = K.p2.fst({Nt.Exp.run(ScrubExp(b), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {WdCountOk(w) == True{} : Bool}, rb)
      +hw = K.p2.snd({Nt.Exp.run(ScrubExp(b), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {WdCountOk(w) == True{} : Bool}, rb)
      ((%Equal.sym(Maybe<&2, Bool>, Nt.Exp.test.run(ScrubTest(o), Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Nt.Exp.run(ScrubUnused(TestCodeUsesY(o), y), vs, ws, gs, pg)), Some{False{}}, et0) :
        {Nt.Exp.if.run(_, Nt.Exp.run(ScrubExp(a), vs, ws, gs, pg), Nt.Exp.run(ScrubExp(b), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}; evb_s), hw)

def scrub.exp.run.if.of(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +b: Nt.Exp,
  +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  +xw: Nt.Wd, +yw: Nt.Wd, +res: Bool, +hx: {WdCountOk(xw) == True{} : Bool},
  +evx_s: {Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
  +ht: {Nt.Test.run(o, xw, yw) == Some{res} : Maybe<&2, Bool>},
  +hbr: {Bool.pick(Maybe<&2, Nt.Wd>, res, Nt.Exp.run(a, vs, ws, gs, pg), Nt.Exp.run(b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>},
  fa: {Nt.Exp.run(a, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} -> K.P2({Nt.Exp.run(ScrubExp(a), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {WdCountOk(w) == True{} : Bool}),
  fb: {Nt.Exp.run(b, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} -> K.P2({Nt.Exp.run(ScrubExp(b), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {WdCountOk(w) == True{} : Bool}),
  sy: Sigma<&2, &2, Nt.Wd, yw2 =>
    K.P2({Nt.Exp.run(ScrubUnused(TestCodeUsesY(o), y), vs, ws, gs, pg) == Some{yw2} : Maybe<&2, Nt.Wd>},
      Bool.pick(Data, TestCodeUsesY(o), {yw2 == yw : Nt.Wd}, Unit))>) ->
  K.P2({Nt.Exp.if.run(Nt.Exp.test.run(ScrubTest(o), Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Nt.Exp.run(ScrubUnused(TestCodeUsesY(o), y), vs, ws, gs, pg)),
    Nt.Exp.run(ScrubExp(a), vs, ws, gs, pg), Nt.Exp.run(ScrubExp(b), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}, {WdCountOk(w) == True{} : Bool}):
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
    K.P2({Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {WdCountOk(xw) == True{} : Bool}),
  fy: @+yw: Nt.Wd -> {Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>} ->
    K.P2({Nt.Exp.run(ScrubExp(y), vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {WdCountOk(yw) == True{} : Bool}),
  fa: {Nt.Exp.run(a, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} -> K.P2({Nt.Exp.run(ScrubExp(a), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {WdCountOk(w) == True{} : Bool}),
  fb: {Nt.Exp.run(b, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} -> K.P2({Nt.Exp.run(ScrubExp(b), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {WdCountOk(w) == True{} : Bool}),
  sif: Sigma<&2, &2, Nt.Wd, xw => Sigma<&2, &2, Nt.Wd, yw => Sigma<&2, &2, Bool, res =>
    K.P2({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
      K.P2({Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>},
        K.P2({Nt.Test.run(o, xw, yw) == Some{res} : Maybe<&2, Bool>},
          {Bool.pick(Maybe<&2, Nt.Wd>, res, Nt.Exp.run(a, vs, ws, gs, pg), Nt.Exp.run(b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>})))>>>) ->
  K.P2({Nt.Exp.if.run(Nt.Exp.test.run(ScrubTest(o), Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg), Nt.Exp.run(ScrubUnused(TestCodeUsesY(o), y), vs, ws, gs, pg)),
    Nt.Exp.run(ScrubExp(a), vs, ws, gs, pg), Nt.Exp.run(ScrubExp(b), vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}, {WdCountOk(w) == True{} : Bool}):
  (+xw, (+yw, (+res, (evx, (evy, (ht, hbr)))))) = sif
  +rx = fx(xw)(evx)
  +evx_s = K.p2.fst({Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {WdCountOk(xw) == True{} : Bool}, rx)
  +hx = K.p2.snd({Nt.Exp.run(ScrubExp(x), vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {WdCountOk(xw) == True{} : Bool}, rx)
  +evy_s = K.p2.fst({Nt.Exp.run(ScrubExp(y), vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {WdCountOk(yw) == True{} : Bool}, fy(yw)(evy))
  scrub.exp.run.if.of(o, x, y, a, b, vs, ws, gs, pg, w, xw, yw, res, hx, evx_s, ht, hbr, fa, fb,
    scrub.unused.run(TestCodeUsesY(o), y, vs, ws, gs, pg, yw, evy_s))

def scrub.exp.run(e: Nt.Exp, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +nv: Nat, +w: Nt.Wd,
  +hvs: AllCountOk(vs), +hws: AllCountOk(ws), +hgs: AllCountOk(gs),
  +hv: {Nt.Exp.is_valid(e, nv) == True{} : Bool},
  ev: {Nt.Exp.run(e, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  K.P2({Nt.Exp.run(ScrubExp(e), vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {WdCountOk(w) == True{} : Bool}):
  match e hv ev:
    case Nt.Exp.loc{+i} _ +ev0: (ev0, all_count_ok.get(vs, i, w, hvs, ev0))
    case Nt.Exp.imm{+w0} +hv0 +ev0:
      (ev0, (%K.some.inj(Nt.Wd, w0, w, ev0) : {WdCountOk(_) == True{} : Bool}; wd.is_const.count_ok(w0, hv0)))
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
      Equal.cong(Cd.Out, Cd.Out, q => Cd.Test(o, x, y, k, q),
        Cd.Steps.put(Cd.Steps.join(rest, ys), h, k, r), Cd.Steps.put(rest, h, k, Cd.Steps.put(ys, h, k, r)),
        instr_words_ok.steps.join(rest, ys, h, k, r, n))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest}:
      Equal.cong(Cd.Out, Cd.Out, q => Cd.Test(Ma.Op.no{o}, x, y, h, q),
        Cd.Steps.put(Cd.Steps.join(rest, ys), h, k, r), Cd.Steps.put(rest, h, k, Cd.Steps.put(ys, h, k, r)),
        instr_words_ok.steps.join(rest, ys, h, k, r, n))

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

def instr_words_ok.step_need.of(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +h: U32, +k: U32, +r: Cd.Out, +n: Re.Nums,
  p: K.P2(InstrOk(Cd.Instr{o, x, y, 0, Cd.Far(k, r)}, n), InstrWordsOk(Ex.Out.xs(r), n))) ->
  K.P2(RefWordsOk(x, n), K.P2(RefWordsOk(y, n), InstrWordsOk(Ex.Out.xs(r), n))):
  ((hx, (hy, _)), hr) = p
  (hx, (hy, hr))

def instr_words_ok.step_need(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +h: U32, +k: U32, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Steps.put([Cd.Step.need{o, x, y}], h, k, r)), n)) ->
  K.P2(RefWordsOk(x, n), K.P2(RefWordsOk(y, n), InstrWordsOk(Ex.Out.xs(r), n))):
  instr_words_ok.step_need.of(o, x, y, h, k, r, n, instr_words_ok.ins(r, Cd.Instr{o, x, y, 0, Cd.Far(k, r)}, n, hi))

def step_need.drop_y(+x: Cd.Ref, +y: Cd.Ref, +r: Cd.Out, +n: Re.Nums,
  p: K.P2(RefWordsOk(x, n), K.P2(RefWordsOk(y, n), InstrWordsOk(Ex.Out.xs(r), n)))) ->
  K.P2(RefWordsOk(x, n), InstrWordsOk(Ex.Out.xs(r), n)):
  (hx, (_, hr)) = p
  (hx, hr)

def step_need.no_y.of(+x: Cd.Ref, +r: Cd.Out, +n: Re.Nums,
  p: K.P2(RefWordsOk(x, n), InstrWordsOk(Ex.Out.xs(r), n))) ->
  K.P2(Unit, K.P2(RefWordsOk(x, n), K.P2(Unit, InstrWordsOk(Ex.Out.xs(r), n)))):
  (hx, hr) = p
  (Unit{}, (hx, (Unit{}, hr)))

def step_need.no_y(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +h: U32, +k: U32, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Steps.put([Cd.Step.need{o, x, y}], h, k, r)), n)) ->
  K.P2(Unit, K.P2(RefWordsOk(x, n), K.P2(Unit, InstrWordsOk(Ex.Out.xs(r), n)))):
  step_need.no_y.of(x, r, n, step_need.drop_y(x, y, r, n, instr_words_ok.step_need(o, x, y, h, k, r, n, hi)))

def instr_words_ok.count_is.succ(b: Bool, +p: Nat, +xr: Cd.Ref, +h: U32, +k: U32, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Steps.put(Bool.pick(List<&2, Cd.Step>, b, [Cd.Step.need{Ma.Op.high{}, xr, Cd.Const(47, U32.or(32, U32.from_nat(1n+p)))}], Cd.Never(xr)), h, k, r)), n)) ->
  K.P2(RefWordsOk(xr, n), InstrWordsOk(Ex.Out.xs(r), n)):
  match b hi:
    case True{} hi1:
      step_need.drop_y(xr, Cd.Const(47, U32.or(32, U32.from_nat(1n+p))), r, n,
        instr_words_ok.step_need(Ma.Op.high{}, xr, Cd.Const(47, U32.or(32, U32.from_nat(1n+p))), h, k, r, n, hi1))
    case False{} hi1:
      step_need.drop_y(xr, Cd.Zero(), r, n,
        instr_words_ok.step_need(Ma.Op.lt{}, xr, Cd.Zero(), h, k, r, n, hi1))

def instr_words_ok.count_is(m: Nat, +xr: Cd.Ref, +h: U32, +k: U32, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Steps.put(Cd.Count.is(m, xr), h, k, r)), n)) ->
  K.P2(RefWordsOk(xr, n), InstrWordsOk(Ex.Out.xs(r), n)):
  match m hi:
    case 0n hi0:
      step_need.drop_y(xr, Cd.Const(63, 16), r, n,
        instr_words_ok.step_need(Ma.Op.high{}, xr, Cd.Const(63, 16), h, k, r, n, hi0))
    case 1n++p hi0:
      instr_words_ok.count_is.succ(Nat.is_lt(p, 15n), p, xr, h, k, r, n, hi0)

def instr_words_ok.fields_is.pick(b: Bool, +m: Nat, +xr: Cd.Ref, +h: U32, +k: U32, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Steps.put(Con{Bool.pick(Cd.Step, b, Cd.Step.hit{Ma.Op.kind{}, xr, Cd.Packed()}, Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, xr, Cd.Packed()}), Cd.Count.is(m, xr)}, h, k, r)), n)) ->
  K.P2(RefWordsOk(xr, n), InstrWordsOk(Ex.Out.xs(r), n)):
  match b hi:
    case True{} hi1:
      +q = Cd.Steps.put(Cd.Count.is(m, xr), h, k, r)
      +hiq = K.p2.snd(InstrOk(Cd.Instr{Ma.Op.no{Ma.Op.kind{}}, xr, Cd.Packed(), 0, Cd.Far(h, q)}, n), InstrWordsOk(Ex.Out.xs(q), n),
        instr_words_ok.ins(q, Cd.Instr{Ma.Op.no{Ma.Op.kind{}}, xr, Cd.Packed(), 0, Cd.Far(h, q)}, n, hi1))
      instr_words_ok.count_is(m, xr, h, k, r, n, hiq)
    case False{} hi1:
      +q = Cd.Steps.put(Cd.Count.is(m, xr), h, k, r)
      +hiq = K.p2.snd(InstrOk(Cd.Instr{Ma.Op.no{Ma.Op.kind{}}, xr, Cd.Packed(), 0, Cd.Far(k, q)}, n), InstrWordsOk(Ex.Out.xs(q), n),
        instr_words_ok.ins(q, Cd.Instr{Ma.Op.no{Ma.Op.kind{}}, xr, Cd.Packed(), 0, Cd.Far(k, q)}, n, hi1))
      instr_words_ok.count_is(m, xr, h, k, r, n, hiq)

def instr_words_ok.fields_is(s: Nt.Special, +m: Nat, +xr: Cd.Ref, +h: U32, +k: U32, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Steps.put(Cd.Fields.is(s, m, xr), h, k, r)), n)) ->
  K.P2(RefWordsOk(xr, n), InstrWordsOk(Ex.Out.xs(r), n)):
  match s hi:
    case Nt.Special.none{} hi0: instr_words_ok.count_is(m, xr, h, k, r, n, hi0)
    case Nt.Special.zero{} hi0: instr_words_ok.fields_is.pick(Nat.is_eq(0n, m), m, xr, h, k, r, n, hi0)
    case Nt.Special.succ{} hi0: instr_words_ok.fields_is.pick(Nat.is_eq(1n, m), m, xr, h, k, r, n, hi0)
    case Nt.Special.wnil{} hi0: instr_words_ok.fields_is.pick(Nat.is_eq(0n, m), m, xr, h, k, r, n, hi0)
    case Nt.Special.wcon{} hi0: instr_words_ok.fields_is.pick(Nat.is_eq(2n, m), m, xr, h, k, r, n, hi0)
    case Nt.Special.u32{} hi0: instr_words_ok.fields_is.pick(Nat.is_eq(1n, m), m, xr, h, k, r, n, hi0)

def bool.label.false(n: Re.Nums, hb: Ln.Bools(Ex.Nums.ls(n))) -> Re.Label(n, Nt.Name.bool(False{})):
  match n hb:
    case Re.Nums{_, _} Tuple{hfalse, _}: (64, (hfalse, ({==}, {==})))

def step_need.hi_lab(+xr: Cd.Ref, +wl: Cd.Word32, +lab: Re.Bs(), +u: U32, +r: Cd.Out, +n: Re.Nums,
  p: K.P2(RefWordsOk(xr, n), K.P2(RefWordsOk(Cd.Ref.const{wl, Cd.Word32.high{lab, u}}, n), InstrWordsOk(Ex.Out.xs(r), n)))) ->
  K.P2(Re.Label(n, lab), K.P2(RefWordsOk(xr, n), InstrWordsOk(Ex.Out.xs(r), n))):
  (hx, ((_, hlab), hr)) = p
  (hlab, (hx, hr))

def step_need.lo_lab(+xr: Cd.Ref, +lab: Re.Bs(), +wh: Cd.Word32, +r: Cd.Out, +n: Re.Nums,
  p: K.P2(RefWordsOk(xr, n), K.P2(RefWordsOk(Cd.Ref.const{Cd.Word32.label{lab}, wh}, n), InstrWordsOk(Ex.Out.xs(r), n)))) ->
  K.P2(Re.Label(n, lab), K.P2(RefWordsOk(xr, n), K.P2(Unit, InstrWordsOk(Ex.Out.xs(r), n)))):
  (hx, ((hlab, _), hr)) = p
  (hlab, (hx, (Unit{}, hr)))

def cell_is.succ.t(+lab: Re.Bs(), +xr: Cd.Ref, +r: Cd.Out, +n: Re.Nums,
  p: K.P2(Re.Label(n, lab), K.P2(RefWordsOk(xr, n), InstrWordsOk(Ex.Out.xs(r), n)))) ->
  K.P2(Re.Label(n, lab), K.P2(RefWordsOk(xr, n), K.P2(Unit, InstrWordsOk(Ex.Out.xs(r), n)))):
  (hlab, (hx, hr)) = p
  (hlab, (hx, (Unit{}, hr)))

def cell_is.succ.f(+xr: Cd.Ref, +r: Cd.Out, +n: Re.Nums, hb: Ln.Bools(Ex.Nums.ls(n)),
  p: K.P2(RefWordsOk(xr, n), InstrWordsOk(Ex.Out.xs(r), n))) ->
  K.P2(Re.Label(n, Nt.Name.bool(False{})), K.P2(RefWordsOk(xr, n), K.P2(Unit, InstrWordsOk(Ex.Out.xs(r), n)))):
  (hx, hr) = p
  (bool.label.false(n, hb), (hx, (Unit{}, hr)))

def instr_words_ok.cell_is.succ(b: Bool, +lab: Re.Bs(), +p: Nat, +xr: Cd.Ref, +h: U32, +k: U32, +r: Cd.Out, +n: Re.Nums,
  +hb: Ln.Bools(Ex.Nums.ls(n)), eb: {Nat.is_lt(p, 15n) == b : Bool},
  hi: InstrWordsOk(Ex.Out.xs(Cd.Steps.put(Bool.pick(List<&2, Cd.Step>, b, [Cd.Step.need{Ma.Op.high{}, xr, Cd.Ref.const{Cd.Word32.k{4294967215}, Cd.Word32.high{lab, U32.or(32, U32.from_nat(1n+p))}}}], Cd.Never(xr)), h, k, r)), n)) ->
  K.P2(Ex.TestOk(Bool.pick(Nt.Test, b, Nt.Test.exact{lab, 1n+p}, Nt.Test.exact{Nt.Name.bool(False{}), 1n+p}), n),
    K.P2(RefWordsOk(xr, n), K.P2(Unit, InstrWordsOk(Ex.Out.xs(r), n)))):
  match b eb hi:
    case True{} _ hi0:
      cell_is.succ.t(lab, xr, r, n, step_need.hi_lab(xr, Cd.Word32.k{4294967215}, lab, U32.or(32, U32.from_nat(1n+p)), r, n,
        instr_words_ok.step_need(Ma.Op.high{}, xr, Cd.Ref.const{Cd.Word32.k{4294967215}, Cd.Word32.high{lab, U32.or(32, U32.from_nat(1n+p))}}, h, k, r, n, hi0)))
    case False{} _ hi0:
      cell_is.succ.f(xr, r, n, hb, step_need.drop_y(xr, Cd.Zero(), r, n, instr_words_ok.step_need(Ma.Op.lt{}, xr, Cd.Zero(), h, k, r, n, hi0)))

def scrub.test.ok.bits.of(+xr: Cd.Ref, +yr: Cd.Ref, +h: U32, +k: U32, +r: Cd.Out, +n: Re.Nums,
  p1: K.P2(InstrOk(Cd.Instr{Ma.Op.high{}, xr, Cd.Const(4294967167, Wo.Word.false()), 0, Cd.Far(k, Cd.Steps.put([Cd.Step.need{Ma.Op.kind{}, yr, Cd.Kinds(Wo.Kind.word(0n), 32)}], h, k, r))}, n),
           InstrWordsOk(Ex.Out.xs(Cd.Steps.put([Cd.Step.need{Ma.Op.kind{}, yr, Cd.Kinds(Wo.Kind.word(0n), 32)}], h, k, r)), n))) ->
  K.P2(Unit, K.P2(RefWordsOk(xr, n), K.P2(RefWordsOk(yr, n), InstrWordsOk(Ex.Out.xs(r), n)))):
  ((hx, _), hi1) = p1
  +p2 = step_need.drop_y(yr, Cd.Kinds(Wo.Kind.word(0n), 32), r, n,
    instr_words_ok.step_need(Ma.Op.kind{}, yr, Cd.Kinds(Wo.Kind.word(0n), 32), h, k, r, n, hi1))
  (Unit{}, (hx, p2))

def scrub.test.ok.exact0(+lab: Re.Bs(), +xr: Cd.Ref, +r: Cd.Out, +n: Re.Nums,
  p: K.P2(Re.Label(n, lab), K.P2(RefWordsOk(xr, n), InstrWordsOk(Ex.Out.xs(r), n)))) ->
  K.P2(Re.Label(n, lab), K.P2(RefWordsOk(xr, n), K.P2(Unit, InstrWordsOk(Ex.Out.xs(r), n)))):
  (hlab, (hx, hr)) = p
  (hlab, (hx, (Unit{}, hr)))

def scrub.test.ok.count(+xr: Cd.Ref, +r: Cd.Out, +n: Re.Nums,
  p: K.P2(RefWordsOk(xr, n), InstrWordsOk(Ex.Out.xs(r), n))) ->
  K.P2(Unit, K.P2(RefWordsOk(xr, n), K.P2(Unit, InstrWordsOk(Ex.Out.xs(r), n)))):
  (hx, hr) = p
  (Unit{}, (hx, (Unit{}, hr)))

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
      +sp = Cd.Special.is(Nt.Special.of(lab), xr)
      +c : List<&2, Cd.Step> = [Cd.Step.need{Ma.Op.kind{}, xr, Cd.Label(lab)}]
      +hi1 : InstrWordsOk(Ex.Out.xs(Cd.Steps.put(sp, h, k, Cd.Steps.put(c, h, k, r))), n) =
        (%instr_words_ok.steps.join(sp, c, h, k, r, n) : InstrWordsOk(Ex.Out.xs(_), n); hi0)
      +hi2 = instr_words_ok.steps.peel(sp, h, k, Cd.Steps.put(c, h, k, r), n, hi1)
      step_need.lo_lab(xr, lab, Cd.Word32.k{1}, r, n, instr_words_ok.step_need(Ma.Op.kind{}, xr, Cd.Label(lab), h, k, r, n, hi2))
    case Nt.Test.count{+lab, +m} hi0:
      scrub.test.ok.count(xr, r, n, instr_words_ok.fields_is(Nt.Special.of(lab), m, xr, h, k, r, n, hi0))
    case Nt.Test.exact{+lab, 0n} hi0:
      +sp = Bool.pick(List<&2, Cd.Step>, Nat.is_eq(Cd.Special.count(Nt.Special.of(lab)), 0n), Cd.Special.is(Nt.Special.of(lab), xr), Nil{})
      +c = Cd.Cell.is(0n, lab, xr)
      +hi1 : InstrWordsOk(Ex.Out.xs(Cd.Steps.put(sp, h, k, Cd.Steps.put(c, h, k, r))), n) =
        (%instr_words_ok.steps.join(sp, c, h, k, r, n) : InstrWordsOk(Ex.Out.xs(_), n); hi0)
      +hi2 = instr_words_ok.steps.peel(sp, h, k, Cd.Steps.put(c, h, k, r), n, hi1)
      scrub.test.ok.exact0(lab, xr, r, n, step_need.hi_lab(xr, Cd.Word32.k{0}, lab, 16, r, n,
        instr_words_ok.step_need(Ma.Op.eq{}, xr, Cd.Ref.const{Cd.Word32.k{0}, Cd.Word32.high{lab, 16}}, h, k, r, n, hi2)))
    case Nt.Test.exact{+lab, 1n++p} hi0:
      +sp = Bool.pick(List<&2, Cd.Step>, Nat.is_eq(Cd.Special.count(Nt.Special.of(lab)), 1n+p), Cd.Special.is(Nt.Special.of(lab), xr), Nil{})
      +c = Cd.Cell.is(1n+p, lab, xr)
      +hi1 : InstrWordsOk(Ex.Out.xs(Cd.Steps.put(sp, h, k, Cd.Steps.put(c, h, k, r))), n) =
        (%instr_words_ok.steps.join(sp, c, h, k, r, n) : InstrWordsOk(Ex.Out.xs(_), n); hi0)
      +hi2 = instr_words_ok.steps.peel(sp, h, k, Cd.Steps.put(c, h, k, r), n, hi1)
      instr_words_ok.cell_is.succ(Nat.is_lt(p, 15n), lab, p, xr, h, k, r, n, hb, {==}, hi2)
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
      +q = Cd.Steps.put([Cd.Step.need{Ma.Op.kind{}, yr, Cd.Kinds(Wo.Kind.word(0n), 32)}], h, k, r)
      scrub.test.ok.bits.of(xr, yr, h, k, r, n,
        instr_words_ok.ins(q, Cd.Instr{Ma.Op.high{}, xr, Cd.Const(4294967167, Wo.Word.false()), 0, Cd.Far(k, q)}, n, hi0))
    case Nt.Test.num{+t} hi0: step_need.no_y(Ma.Op.kind{}, xr, Cd.Kinds(Wo.Num.kind(t), 1), h, k, r, n, hi0)
    case Nt.Test.rel{Nt.Rel.eq{}} hi0: (Unit{}, instr_words_ok.step_need(Ma.Op.eq{}, xr, yr, h, k, r, n, hi0))
    case Nt.Test.rel{Nt.Rel.lt{}} hi0: (Unit{}, instr_words_ok.step_need(Ma.Op.lt{}, xr, yr, h, k, r, n, hi0))
    case Nt.Test.rel{Nt.Rel.bit{}} hi0: step_need.no_y(Ma.Op.low{}, xr, Cd.Const(1, 1), h, k, r, n, hi0)
    case Nt.Test.ptr{} hi0: step_need.no_y(Ma.Op.high{}, xr, Cd.Const(32, 32), h, k, r, n, hi0)
    case Nt.Test.data{} hi0: step_need.no_y(Ma.Op.high{}, xr, Cd.Const(16, 16), h, k, r, n, hi0)
    case Nt.Test.fwd{} hi0: step_need.no_y(Ma.Op.kind{}, xr, Cd.Kinds(Wo.Kind.fwd(), 1), h, k, r, n, hi0)
    case Nt.Test.arr{} hi0: step_need.no_y(Ma.Op.high{}, xr, Cd.Const(2147483648, 2147483648), h, k, r, n, hi0)
    case Nt.Test.unique{} hi0: step_need.no_y(Ma.Op.high{}, xr, Cd.Const(64, 64), h, k, r, n, hi0)

def instr_words_ok.give.of(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, +n: Re.Nums,
  p: K.P2(InstrOk(Cd.Instr{o, x, y, 0, Cd.Word32.k{U32.from_nat(d)}}, n), InstrWordsOk(Ex.Out.xs(r), n))) ->
  K.P2(RefWordsOk(x, n), K.P2(RefWordsOk(y, n), InstrWordsOk(Ex.Out.xs(r), n))):
  ((hx, (hy, _)), hr) = p
  (hx, (hy, hr))

def instr_words_ok.give(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Give(o, x, y, d, r)), n)) ->
  K.P2(RefWordsOk(x, n), K.P2(RefWordsOk(y, n), InstrWordsOk(Ex.Out.xs(r), n))):
  +hi1 = instr_words_ok.uses(Cd.Put(o, x, y, d, r), d, n, hi)
  instr_words_ok.give.of(o, x, y, d, r, n, instr_words_ok.ins(r, Cd.Instr{o, x, y, 0, Cd.Word32.k{U32.from_nat(d)}}, n, hi1))

def give.no_y.of(+x: Cd.Ref, +y: Cd.Ref, +r: Cd.Out, +n: Re.Nums,
  p: K.P2(RefWordsOk(x, n), K.P2(RefWordsOk(y, n), InstrWordsOk(Ex.Out.xs(r), n)))) ->
  K.P2(RefWordsOk(x, n), K.P2(Unit, InstrWordsOk(Ex.Out.xs(r), n))):
  (hx, (_, hr)) = p
  (hx, (Unit{}, hr))

def give.no_y(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Give(o, x, y, d, r)), n)) ->
  K.P2(RefWordsOk(x, n), K.P2(Unit, InstrWordsOk(Ex.Out.xs(r), n))):
  give.no_y.of(x, y, r, n, instr_words_ok.give(o, x, y, d, r, n, hi))

def give.drop_both.of(+x: Cd.Ref, +y: Cd.Ref, +r: Cd.Out, +n: Re.Nums,
  p: K.P2(RefWordsOk(x, n), K.P2(RefWordsOk(y, n), InstrWordsOk(Ex.Out.xs(r), n)))) ->
  InstrWordsOk(Ex.Out.xs(r), n):
  (_, (_, hr)) = p
  hr

def give.drop_both(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Give(o, x, y, d, r)), n)) ->
  InstrWordsOk(Ex.Out.xs(r), n):
  give.drop_both.of(x, y, r, n, instr_words_ok.give(o, x, y, d, r, n, hi))

def give.x_hr.of(+x: Cd.Ref, +y: Cd.Ref, +r: Cd.Out, +n: Re.Nums,
  p: K.P2(RefWordsOk(x, n), K.P2(RefWordsOk(y, n), InstrWordsOk(Ex.Out.xs(r), n)))) ->
  K.P2(RefWordsOk(x, n), InstrWordsOk(Ex.Out.xs(r), n)):
  (hx, (_, hr)) = p
  (hx, hr)

def give.x_hr(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Give(o, x, y, d, r)), n)) ->
  K.P2(RefWordsOk(x, n), InstrWordsOk(Ex.Out.xs(r), n)):
  give.x_hr.of(x, y, r, n, instr_words_ok.give(o, x, y, d, r, n, hi))

def instr_words_ok.calc(c: Cd.Calc, +d: Nat, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Calc.put(c, d, r)), n)) -> InstrWordsOk(Ex.Out.xs(r), n):
  match c hi:
    case Cd.Calc{+o, +x, +y} hi0: give.drop_both(o, x, y, d, r, n, hi0)
    case Cd.Calc.two{+o, +x, +y, +p, +z} hi0:
      give.drop_both(p, Cd.Ref.local{d}, z, d, r, n, give.drop_both(o, x, y, d, Cd.Give(p, Cd.Ref.local{d}, z, d, r), n, hi0))

def instr_words_ok.field_put.sp(+s0: Nt.Special, +i: Nat, +xr: Cd.Ref, +d: Nat, +r: Cd.Out, +n: Re.Nums,
  p1: K.P2(InstrOk(Cd.Instr{Ma.Op.kind{}, xr, Cd.Packed(), 0, Cd.Far(Cd.Out.count(Cd.Load.put(xr, i, d, r)), Cd.Calc.put(Cd.Special.field(s0, i, xr), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(xr, i, d, r))))}, n),
           InstrWordsOk(Ex.Out.xs(Cd.Calc.put(Cd.Special.field(s0, i, xr), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(xr, i, d, r)))), n))) ->
  K.P2(RefWordsOk(xr, n), InstrWordsOk(Ex.Out.xs(r), n)):
  ((hx, _), hi1) = p1
  +cell = Cd.Load.put(xr, i, d, r)
  +hi2 = instr_words_ok.calc(Cd.Special.field(s0, i, xr), d, Cd.Go(Cd.Out.count(r), cell), n, hi1)
  +hi3 = K.p2.snd(InstrOk(Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(r), cell)}, n), InstrWordsOk(Ex.Out.xs(cell), n),
    instr_words_ok.ins(cell, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(r), cell)}, n, hi2))
  (hx, give.drop_both(Ma.Op.load{}, xr, Cd.Num(i), d, r, n, hi3))

def instr_words_ok.field_put(s: Nt.Special, +i: Nat, +xr: Cd.Ref, +d: Nat, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Field.put(s, i, xr, d, r)), n)) ->
  K.P2(RefWordsOk(xr, n), InstrWordsOk(Ex.Out.xs(r), n)):
  match s hi:
    case Nt.Special.none{} hi0: give.x_hr(Ma.Op.load{}, xr, Cd.Num(i), d, r, n, hi0)
    case Nt.Special.zero{} hi0:
      +cell = Cd.Load.put(xr, i, d, r)
      +q = Cd.Calc.put(Cd.Special.field(Nt.Special.zero{}, i, xr), d, Cd.Go(Cd.Out.count(r), cell))
      instr_words_ok.field_put.sp(Nt.Special.zero{}, i, xr, d, r, n,
        instr_words_ok.ins(q, Cd.Instr{Ma.Op.kind{}, xr, Cd.Packed(), 0, Cd.Far(Cd.Out.count(cell), q)}, n, hi0))
    case Nt.Special.succ{} hi0:
      +cell = Cd.Load.put(xr, i, d, r)
      +q = Cd.Calc.put(Cd.Special.field(Nt.Special.succ{}, i, xr), d, Cd.Go(Cd.Out.count(r), cell))
      instr_words_ok.field_put.sp(Nt.Special.succ{}, i, xr, d, r, n,
        instr_words_ok.ins(q, Cd.Instr{Ma.Op.kind{}, xr, Cd.Packed(), 0, Cd.Far(Cd.Out.count(cell), q)}, n, hi0))
    case Nt.Special.wnil{} hi0:
      +cell = Cd.Load.put(xr, i, d, r)
      +q = Cd.Calc.put(Cd.Special.field(Nt.Special.wnil{}, i, xr), d, Cd.Go(Cd.Out.count(r), cell))
      instr_words_ok.field_put.sp(Nt.Special.wnil{}, i, xr, d, r, n,
        instr_words_ok.ins(q, Cd.Instr{Ma.Op.kind{}, xr, Cd.Packed(), 0, Cd.Far(Cd.Out.count(cell), q)}, n, hi0))
    case Nt.Special.wcon{} hi0:
      +cell = Cd.Load.put(xr, i, d, r)
      +q = Cd.Calc.put(Cd.Special.field(Nt.Special.wcon{}, i, xr), d, Cd.Go(Cd.Out.count(r), cell))
      instr_words_ok.field_put.sp(Nt.Special.wcon{}, i, xr, d, r, n,
        instr_words_ok.ins(q, Cd.Instr{Ma.Op.kind{}, xr, Cd.Packed(), 0, Cd.Far(Cd.Out.count(cell), q)}, n, hi0))
    case Nt.Special.u32{} hi0:
      +cell = Cd.Load.put(xr, i, d, r)
      +q = Cd.Calc.put(Cd.Special.field(Nt.Special.u32{}, i, xr), d, Cd.Go(Cd.Out.count(r), cell))
      instr_words_ok.field_put.sp(Nt.Special.u32{}, i, xr, d, r, n,
        instr_words_ok.ins(q, Cd.Instr{Ma.Op.kind{}, xr, Cd.Packed(), 0, Cd.Far(Cd.Out.count(cell), q)}, n, hi0))

def instr_words_ok.u32_fit.of(+m: Nat, +xr: Cd.Ref, +d: Nat, +r: Cd.Out, +n: Re.Nums,
  p1: K.P2(RefWordsOk(xr, n), InstrWordsOk(Ex.Out.xs(Cd.Give(Ma.Op.tag{}, Cd.Ref.local{d}, Cd.Const(0, Wo.High(Wo.Kind.word(m), 16)), d, r)), n))) ->
  K.P2(RefWordsOk(xr, n), K.P2(Unit, InstrWordsOk(Ex.Out.xs(r), n))):
  (hx, hi1) = p1
  (hx, (Unit{}, give.drop_both(Ma.Op.tag{}, Cd.Ref.local{d}, Cd.Const(0, Wo.High(Wo.Kind.word(m), 16)), d, r, n, hi1)))

def instr_words_ok.prim_calc(p: Nt.Prim, +xr: Cd.Ref, +yr: Cd.Ref, +d: Nat, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Calc.put(Cd.Prim.calc(p, xr, yr), d, r)), n)) ->
  K.P2(RefWordsOk(xr, n), K.P2(Bool.pick(Data, PrimCodeUsesY(p), RefWordsOk(yr, n), Unit), InstrWordsOk(Ex.Out.xs(r), n))):
  match p hi:
    case Nt.Prim.nat_add{} hi0: instr_words_ok.give(Ma.Op.nat_add{}, xr, yr, d, r, n, hi0)
    case Nt.Prim.nat_sub{} hi0: instr_words_ok.give(Ma.Op.nat_sub{}, xr, yr, d, r, n, hi0)
    case Nt.Prim.nat_mul{} hi0: instr_words_ok.give(Ma.Op.nat_mul{}, xr, yr, d, r, n, hi0)
    case Nt.Prim.nat_double{} hi0: give.no_y(Ma.Op.nat_add{}, xr, xr, d, r, n, hi0)
    case Nt.Prim.nat_pred{} hi0: give.no_y(Ma.Op.sub{}, xr, Cd.Const(1, 0), d, r, n, hi0)
    case Nt.Prim.nat_div{} hi0: instr_words_ok.give(Ma.Op.div{}, xr, yr, d, r, n, hi0)
    case Nt.Prim.nat_mod{} hi0: instr_words_ok.give(Ma.Op.mod{}, xr, yr, d, r, n, hi0)
    case Nt.Prim.u32_add{} hi0: instr_words_ok.give(Ma.Op.add{}, xr, yr, d, r, n, hi0)
    case Nt.Prim.u32_sub{} hi0: instr_words_ok.give(Ma.Op.sub{}, xr, yr, d, r, n, hi0)
    case Nt.Prim.u32_mul{} hi0: instr_words_ok.give(Ma.Op.mul{}, xr, yr, d, r, n, hi0)
    case Nt.Prim.u32_div{} hi0: instr_words_ok.give(Ma.Op.div{}, xr, yr, d, r, n, hi0)
    case Nt.Prim.u32_mod{} hi0: instr_words_ok.give(Ma.Op.mod{}, xr, yr, d, r, n, hi0)
    case Nt.Prim.u32_and{} hi0: instr_words_ok.give(Ma.Op.and{}, xr, yr, d, r, n, hi0)
    case Nt.Prim.u32_or{} hi0: instr_words_ok.give(Ma.Op.or{}, xr, yr, d, r, n, hi0)
    case Nt.Prim.u32_xor{} hi0: instr_words_ok.give(Ma.Op.xor{}, xr, yr, d, r, n, hi0)
    case Nt.Prim.u32_not{} hi0: give.no_y(Ma.Op.xor{}, xr, Cd.Const(4294967295, 0), d, r, n, hi0)
    case Nt.Prim.u32_inc{} hi0: give.no_y(Ma.Op.add{}, xr, Cd.Const(1, 0), d, r, n, hi0)
    case Nt.Prim.u32_shl{} hi0: give.no_y(Ma.Op.shl{}, xr, Cd.Const(1, 0), d, r, n, hi0)
    case Nt.Prim.u32_shr{} hi0: give.no_y(Ma.Op.shr{}, xr, Cd.Const(1, 0), d, r, n, hi0)
    case Nt.Prim.u32_shln{} hi0: instr_words_ok.give(Ma.Op.shl{}, xr, yr, d, r, n, hi0)
    case Nt.Prim.u32_shrn{} hi0: instr_words_ok.give(Ma.Op.shr{}, xr, yr, d, r, n, hi0)
    case Nt.Prim.u32_to_nat{} hi0: give.no_y(Ma.Op.tag{}, xr, Cd.Const(0, Wo.High(Wo.Kind.nat(), 16)), d, r, n, hi0)
    case Nt.Prim.u32_count{+c} hi0: give.no_y(Cd.Counts.op(c), xr, Cd.Const(0, Wo.High(Wo.Kind.nat(), 16)), d, r, n, hi0)
    case Nt.Prim.u32_from_nat{} hi0: give.no_y(Ma.Op.tag{}, xr, Cd.Const(0, Wo.High(Wo.Kind.u32(), 16)), d, r, n, hi0)
    case Nt.Prim.u32_fit{+m} hi0:
      +z = Cd.Const(0, Wo.High(Wo.Kind.word(m), 16))
      +mask = Cd.Const(U32{Sd.Word.resize(m, 32n, Sd.Word.fill(m, True{}))}, 0)
      instr_words_ok.u32_fit.of(m, xr, d, r, n, give.x_hr(Ma.Op.and{}, xr, mask, d, Cd.Give(Ma.Op.tag{}, Cd.Ref.local{d}, z, d, r), n, hi0))
    case Nt.Prim.word_u32{_} hi0: give.no_y(Ma.Op.tag{}, xr, Cd.Const(0, Wo.High(Wo.Kind.u32(), 16)), d, r, n, hi0)
    case Nt.Prim.word_nat{_} hi0: give.no_y(Ma.Op.tag{}, xr, Cd.Const(0, Wo.High(Wo.Kind.nat(), 16)), d, r, n, hi0)
    case Nt.Prim.u32_word{} hi0: give.no_y(Ma.Op.tag{}, xr, Cd.Const(0, Wo.High(Wo.Kind.word(32n), 16)), d, r, n, hi0)
    case Nt.Prim.word_tail{+m} hi0: give.no_y(Ma.Op.half{}, xr, Cd.Const(0, Wo.High(Wo.Kind.word(m), 16)), d, r, n, hi0)
    case Nt.Prim.f32{+f} hi0: instr_words_ok.give(Ma.Op.flo{f}, xr, yr, d, r, n, hi0)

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
    case Nt.Op.prim{p} hi0: instr_words_ok.prim_calc(p, xr, yr, d, r, n, hi0)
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

# CPS helper for Cd.Exp.need: peels Exp.put if no place, or derives ExpOk from RefWordsOk if place

def scrub.place.exp_ok.imm(use: Bool, +w: Nt.Wd, +n: Re.Nums,
  +hv0: {Nt.Wd.is_const(w) == True{} : Bool},
  hr0: Bool.pick(Data, use, RefWordsOk(Cd.Wd.ref(w), n), Unit)) -> Ex.ExpOk(ScrubUnused(use, Nt.Exp.imm{w}), n):
  match use hr0:
    case True{} href: wd.is_const.ok(w, n, hv0, href)
    case False{} _: ({==}, Unit{})

def scrub.place.exp_ok.loc(use: Bool, +i: Nat, +n: Re.Nums) -> Ex.ExpOk(ScrubUnused(use, Nt.Exp.loc{i}), n):
  match use:
    case True{}: Unit{}
    case False{}: Unit{}

def scrub.place.exp_ok.reg(use: Bool, +i: Nat, +n: Re.Nums) -> Ex.ExpOk(ScrubUnused(use, Nt.Exp.reg{i}), n):
  match use:
    case True{}: Unit{}
    case False{}: Unit{}

def scrub.place.exp_ok.load_loc(use: Bool, +j: Nat, +i: Nat, +n: Re.Nums) -> Ex.ExpOk(ScrubUnused(use, Nt.Exp.load{Nt.Exp.loc{j}, i}), n):
  match use:
    case True{}: Unit{}
    case False{}: Unit{}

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
  hv: {Nt.Exp.is_valid(e, nv) == True{} : Bool},
  hr: Bool.pick(Data, use, RefWordsOk(Cd.Exp.ref(e, ok, t), n), Unit)) -> Ex.ExpOk(ScrubUnused(use, e), n):
  match e ep hv hr:
    case Nt.Exp.loc{+i} _ _ _: scrub.place.exp_ok.loc(use, i, n)
    case Nt.Exp.reg{+i} _ _ _: scrub.place.exp_ok.reg(use, i, n)
    case Nt.Exp.imm{+w} _ +hv0 hr0: scrub.place.exp_ok.imm(use, w, n, hv0, hr0)
    case Nt.Exp.load{+x, +i} ep0 _ _:
      load.ref.non_loc(ok && Nat.is_lt(i, 1000n), x, i, rf, Ex.ExpOk(ScrubUnused(use, Nt.Exp.load{x, i}), n), ep0,
        +j => ex => (%Equal.sym(Nt.Exp, x, Nt.Exp.loc{j}, ex) : Ex.ExpOk(ScrubUnused(use, Nt.Exp.load{_, i}), n); scrub.place.exp_ok.load_loc(use, j, i, n)))
    case Nt.Exp.field{k0, x0, i0} e0 _ _: K.none.some(Cd.Ref, Ex.ExpOk(ScrubUnused(use, Nt.Exp.field{k0, x0, i0}), n), rf, e0)
    case Nt.Exp.byte{x0, y0} e0 _ _: K.none.some(Cd.Ref, Ex.ExpOk(ScrubUnused(use, Nt.Exp.byte{x0, y0}), n), rf, e0)
    case Nt.Exp.op{o0, x0, y0} e0 _ _: K.none.some(Cd.Ref, Ex.ExpOk(ScrubUnused(use, Nt.Exp.op{o0, x0, y0}), n), rf, e0)
    case Nt.Exp.if{o0, x0, y0, a0, b0} e0 _ _: K.none.some(Cd.Ref, Ex.ExpOk(ScrubUnused(use, Nt.Exp.if{o0, x0, y0, a0, b0}), n), rf, e0)

def scrub.unused.none_eq.other(use: Bool, +e: Nt.Exp, h: {ScrubUnused(False{}, e) == ScrubExp(e) : Nt.Exp}) ->
  {ScrubUnused(use, e) == ScrubExp(e) : Nt.Exp}:
  match use:
    case True{}: {==}
    case False{}: h

def scrub.unused.none_eq(+use: Bool, e: Nt.Exp, +ok: Bool,
  ep: {Cd.Exp.place(e, ok) == None{} : Maybe<&2, Cd.Ref>}) ->
  {ScrubUnused(use, e) == ScrubExp(e) : Nt.Exp}:
  match e ep:
    case Nt.Exp.imm{+w} e0:
      K.none.some(Cd.Ref, {ScrubUnused(use, Nt.Exp.imm{w}) == ScrubExp(Nt.Exp.imm{w}) : Nt.Exp}, Cd.Wd.ref(w),
        Equal.sym(Maybe<&2, Cd.Ref>, Some{Cd.Wd.ref(w)}, None{}, e0))
    case Nt.Exp.loc{+i} _: scrub.unused.none_eq.other(use, Nt.Exp.loc{i}, {==})
    case Nt.Exp.reg{+i} _: scrub.unused.none_eq.other(use, Nt.Exp.reg{i}, {==})
    case Nt.Exp.load{+x, +i} _: scrub.unused.none_eq.other(use, Nt.Exp.load{x, i}, {==})
    case Nt.Exp.field{+k, +x, +i} _: scrub.unused.none_eq.other(use, Nt.Exp.field{k, x, i}, {==})
    case Nt.Exp.byte{+x, +y} _: scrub.unused.none_eq.other(use, Nt.Exp.byte{x, y}, {==})
    case Nt.Exp.op{+o, +x, +y} _: scrub.unused.none_eq.other(use, Nt.Exp.op{o, x, y}, {==})
    case Nt.Exp.if{+o, +x, +y, +a, +b} _: scrub.unused.none_eq.other(use, Nt.Exp.if{o, x, y, a, b}, {==})

def scrub.need.cps(A: Data, mp: Maybe<&2, Cd.Ref>, +use: Bool, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, +n: Re.Nums, +nv: Nat,
  +ep: {Cd.Exp.place(e, ok) == mp : Maybe<&2, Cd.Ref>},
  +hv: {Nt.Exp.is_valid(e, nv) == True{} : Bool},
  hi: InstrWordsOk(Ex.Out.xs(Cd.Exp.need(e, ok, t, r)), n),
  fput: InstrWordsOk(Ex.Out.xs(Cd.Exp.put(e, t, t, r)), n) -> K.P2(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n)),
  fr: InstrWordsOk(Ex.Out.xs(r), n) -> K.P2(Bool.pick(Data, use, RefWordsOk(Cd.Exp.ref(e, ok, t), n), Unit), A)) ->
  K.P2(Ex.ExpOk(ScrubUnused(use, e), n), A):
  match mp ep:
    case Some{+rf} +ep0:
      +hi_r : InstrWordsOk(Ex.Out.xs(r), n) =
        (%ep0 : InstrWordsOk(Ex.Out.xs(Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), r, Cd.Exp.put(e, t, t, r))), n); hi)
      +p = fr(hi_r)
      +href = K.p2.fst(Bool.pick(Data, use, RefWordsOk(Cd.Exp.ref(e, ok, t), n), Unit), A, p)
      +a = K.p2.snd(Bool.pick(Data, use, RefWordsOk(Cd.Exp.ref(e, ok, t), n), Unit), A, p)
      (scrub.place.exp_ok(use, e, ok, t, n, nv, rf, ep0, hv, href), a)
    case None{} +ep0:
      +hi_p : InstrWordsOk(Ex.Out.xs(Cd.Exp.put(e, t, t, r)), n) =
        (%ep0 : InstrWordsOk(Ex.Out.xs(Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), r, Cd.Exp.put(e, t, t, r))), n); hi)
      +p1 = fput(hi_p)
      +he = K.p2.fst(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n), p1)
      +hi_r = K.p2.snd(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n), p1)
      +a = K.p2.snd(Bool.pick(Data, use, RefWordsOk(Cd.Exp.ref(e, ok, t), n), Unit), A, fr(hi_r))
      ((%Equal.sym(Nt.Exp, ScrubUnused(use, e), ScrubExp(e), scrub.unused.none_eq(use, e, ok, ep0)) : Ex.ExpOk(_, n); he), a)

def scrub.exp.ok.load(mp: Maybe<&2, Cd.Ref>, +x: Nt.Exp, +i: Nat, +d: Nat, +t: Nat, +r: Cd.Out, +n: Re.Nums, +nv: Nat,
  +ep: {Cd.Exp.place(Nt.Exp.load{x, i}, True{}) == mp : Maybe<&2, Cd.Ref>},
  +hv: {Nt.Exp.is_valid(x, nv) == True{} : Bool},
  hi: InstrWordsOk(Ex.Out.xs(Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r)), n),
  fx: @+d0: Nat -> @+t0: Nat -> @+r0: Cd.Out -> InstrWordsOk(Ex.Out.xs(Cd.Exp.put(x, d0, t0, r0)), n) ->
    K.P2(Ex.ExpOk(ScrubExp(x), n), InstrWordsOk(Ex.Out.xs(r0), n))) ->
  K.P2(Ex.ExpOk(ScrubExp(x), n), InstrWordsOk(Ex.Out.xs(r), n)):
  match mp ep:
    case Some{+rf} +ep0:
      +hi_m : InstrWordsOk(Ex.Out.xs(Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r)), n) =
        (%ep0 : InstrWordsOk(Ex.Out.xs(Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _),
          Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r),
          Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r),
            Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r))))), n); hi)
      +hr = give.drop_both(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r, n, hi_m)
      (scrub.place.exp_ok(True{}, Nt.Exp.load{x, i}, True{}, t, n, nv, rf, ep0, hv,
        K.p2.fst(RefWordsOk(Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), n), InstrWordsOk(Ex.Out.xs(r), n),
          give.x_hr(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r, n, hi_m))), hr)
    case None{} ep0:
      +hi_n : InstrWordsOk(Ex.Out.xs(Cd.Exp.need(x, False{}, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r))), n) =
        (%Ex.load.need.eq(Cd.Exp.place(x, False{}), x, i, d, t, r, {==}) : InstrWordsOk(Ex.Out.xs(_), n);
         %ep0 : InstrWordsOk(Ex.Out.xs(Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _),
           Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r),
           Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r),
             Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r))))), n); hi)
      scrub.need.cps(InstrWordsOk(Ex.Out.xs(r), n), Cd.Exp.place(x, False{}), True{}, x, False{}, t,
        Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r), n, nv, {==}, hv, hi_n,
        hi_p => fx(t)(t)(Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r))(hi_p),
        hi_l => give.x_hr(Ma.Op.load{}, Cd.Exp.ref(x, False{}, t), Cd.Num(i), d, r, n, hi_l))

def scrub.exp.ok.imm(+w: Nt.Wd, +r: Cd.Out, +n: Re.Nums, +hv0: {Nt.Wd.is_const(w) == True{} : Bool},
  p: K.P2(RefWordsOk(Cd.Wd.ref(w), n), InstrWordsOk(Ex.Out.xs(r), n))) ->
  K.P2(Re.Ok(n, w), InstrWordsOk(Ex.Out.xs(r), n)):
  (hx, hr) = p
  (wd.is_const.ok(w, n, hv0, hx), hr)

def swap_x_y(A: Data, B: Data, C: Data, p: K.P2(A, K.P2(B, C))) -> K.P2(B, K.P2(A, C)):
  (a, (b, c)) = p
  (b, (a, c))

def assoc_l_p2(A: Data, B: Data, C: Data, p: K.P2(A, K.P2(B, C))) -> K.P2(K.P2(A, B), C):
  (a, (b, c)) = p
  ((a, b), c)

def scrub.exp.ok.if.pack(A: Data, B: Data, C: Data, D: Data, E: Data, F: Data,
  p: K.P2(A, K.P2(B, K.P2(C, K.P2(D, K.P2(E, F)))))) ->
  K.P2(K.P2(C, K.P2(A, K.P2(B, K.P2(D, E)))), F):
  (a, (b, (c, (d, (e, f))))) = p
  ((c, (a, (b, (d, e)))), f)

def scrub.exp.ok.if.cont(+o: Nt.Test, +xr: Cd.Ref, +yr: Cd.Ref, +a: Nt.Exp, +b: Nt.Exp,
  +d: Nat, +t: Nat, +r: Cd.Out, +n: Re.Nums,
  pa: InstrWordsOk(Ex.Out.xs(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), n) ->
    K.P2(Ex.ExpOk(ScrubExp(a), n), InstrWordsOk(Ex.Out.xs(Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))), n)),
  pb: InstrWordsOk(Ex.Out.xs(Cd.Exp.put(b, d, t, r)), n) ->
    K.P2(Ex.ExpOk(ScrubExp(b), n), InstrWordsOk(Ex.Out.xs(r), n)),
  pt: K.P2(Ex.TestOk(ScrubTest(o), n), K.P2(RefWordsOk(xr, n), K.P2(Bool.pick(Data, TestCodeUsesY(o), RefWordsOk(yr, n), Unit),
    InstrWordsOk(Ex.Out.xs(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), n))))) ->
  K.P2(Bool.pick(Data, TestCodeUsesY(o), RefWordsOk(yr, n), Unit),
    K.P2(RefWordsOk(xr, n), K.P2(Ex.TestOk(ScrubTest(o), n), K.P2(Ex.ExpOk(ScrubExp(a), n), K.P2(Ex.ExpOk(ScrubExp(b), n), InstrWordsOk(Ex.Out.xs(r), n)))))):
  (ht0, (hx0, (hy0, hi_a))) = pt
  +m0 = Cd.Exp.put(b, d, t, r)
  +g0 = Cd.Go(Cd.Out.count(r), m0)
  +ra = pa(hi_a)
  +ha0 = K.p2.fst(Ex.ExpOk(ScrubExp(a), n), InstrWordsOk(Ex.Out.xs(g0), n), ra)
  +hi_g = K.p2.snd(Ex.ExpOk(ScrubExp(a), n), InstrWordsOk(Ex.Out.xs(g0), n), ra)
  +hi_b = K.p2.snd(InstrOk(Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(r), m0)}, n), InstrWordsOk(Ex.Out.xs(m0), n),
    instr_words_ok.ins(m0, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(r), m0)}, n, hi_g))
  +rb = pb(hi_b)
  (hy0, (hx0, (ht0, (ha0, rb))))

def scrub.exp.ok(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out, +n: Re.Nums, +nv: Nat,
  +hb: Ln.Bools(Ex.Nums.ls(n)),
  +hv: {Nt.Exp.is_valid(e, nv) == True{} : Bool},
  hi: InstrWordsOk(Ex.Out.xs(Cd.Exp.put(e, d, t, r)), n)) ->
  K.P2(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n)):
  match e hv hi:
    case Nt.Exp.loc{+i} _ hi0: (Unit{}, give.drop_both(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r, n, hi0))
    case Nt.Exp.imm{+w} +hv0 hi0: scrub.exp.ok.imm(w, r, n, hv0, give.x_hr(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r, n, hi0))
    case Nt.Exp.reg{+i} _ hi0: (Unit{}, give.drop_both(Ma.Op.move{}, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, Cd.Ref.any{}, d, r, n, hi0))
    case Nt.Exp.load{+x, +i} +hv0 hi0:
      scrub.exp.ok.load(Cd.Exp.place(Nt.Exp.load{x, i}, True{}), x, i, d, t, r, n, nv, {==}, hv0, hi0,
        +d0 => +t0 => +r0 => hi_p => scrub.exp.ok(x, d0, t0, r0, n, nv, hb, hv0, hi_p))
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
      scrub.exp.ok.if.pack(Ex.ExpOk(ScrubExp(x), n), Ex.ExpOk(ScrubUnused(TestCodeUsesY(o), y), n), Ex.TestOk(ScrubTest(o), n), Ex.ExpOk(ScrubExp(a), n), Ex.ExpOk(ScrubExp(b), n), InstrWordsOk(Ex.Out.xs(r), n),
        scrub.need.cps(K.P2(Ex.ExpOk(ScrubUnused(TestCodeUsesY(o), y), n), K.P2(Ex.TestOk(ScrubTest(o), n), K.P2(Ex.ExpOk(ScrubExp(a), n), K.P2(Ex.ExpOk(ScrubExp(b), n), InstrWordsOk(Ex.Out.xs(r), n))))),
          Cd.Exp.place(x, True{}), True{}, x, True{}, t, p, n, nv, {==}, hvx, hi0,
          hi_p => scrub.exp.ok(x, t, t, p, n, nv, hb, hvx, hi_p),
          hi_y =>
            swap_x_y(Ex.ExpOk(ScrubUnused(TestCodeUsesY(o), y), n), RefWordsOk(Cd.Exp.ref(x, True{}, t), n), K.P2(Ex.TestOk(ScrubTest(o), n), K.P2(Ex.ExpOk(ScrubExp(a), n), K.P2(Ex.ExpOk(ScrubExp(b), n), InstrWordsOk(Ex.Out.xs(r), n)))),
              scrub.need.cps(K.P2(RefWordsOk(Cd.Exp.ref(x, True{}, t), n), K.P2(Ex.TestOk(ScrubTest(o), n), K.P2(Ex.ExpOk(ScrubExp(a), n), K.P2(Ex.ExpOk(ScrubExp(b), n), InstrWordsOk(Ex.Out.xs(r), n))))),
                Cd.Exp.place(y, ok), TestCodeUsesY(o), y, ok, u, q, n, nv, {==}, hvy, hi_y,
                hi_yp => scrub.exp.ok(y, u, u, q, n, nv, hb, hvy, hi_yp),
                hi_st => scrub.exp.ok.if.cont(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), a, b, d, t, r, n,
                  hi_a => scrub.exp.ok(a, d, t, g0, n, nv, hb, hva, hi_a),
                  hi_b => scrub.exp.ok(b, d, t, r, n, nv, hb, hvb, hi_b),
                  scrub.test.ok(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), Cd.Out.count(h0), Cd.Out.count(m0), h0, n, hb, hi_st))))))

def scrub.need.ok(A: Data, +use: Bool, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, +n: Re.Nums, +nv: Nat,
  +hb: Ln.Bools(Ex.Nums.ls(n)),
  +hv: {Nt.Exp.is_valid(e, nv) == True{} : Bool},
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
  (words.all_count_ok(vs, n, m, 0, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), hvs),
   (words.all_count_ok(ws, n, m, 1, 0n, hws),
    words.all_count_ok(gs, n, m, 0, 8n, hgs)))

def exp.put.of_code(+e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +nv: Nat,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t),
  +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.put(e, d, t, r)), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)),
  +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Nt.Exp.is_valid(e, nv) == True{} : Bool},
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Exp.put(e, d, t, r)), n),
  +ev: {Nt.Exp.run(e, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.put(e, d, t, r)), n, m, pc, kc),
  +at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs)) ->
  Ex.PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(e, d, t, r), Ex.Exp.budget(e), c, m, pc, acc, mgs, mxs, mqs, most):
  +se = ScrubExp(e)
  +ep = scrub.exp.put(e, d, t, r)
  +eb = scrub.exp.budget(e)
  +ac = inv.all_count_ok(n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, m, hi)
  +ac_vs = K.p2.fst(AllCountOk(vs), K.P2(AllCountOk(ws), AllCountOk(gs)), ac)
  +ac_wg = K.p2.snd(AllCountOk(vs), K.P2(AllCountOk(ws), AllCountOk(gs)), ac)
  +ac_ws = K.p2.fst(AllCountOk(ws), AllCountOk(gs), ac_wg)
  +ac_gs = K.p2.snd(AllCountOk(ws), AllCountOk(gs), ac_wg)
  +sr = scrub.exp.run(e, vs, ws, gs, pg, nv, w, ac_vs, ac_ws, ac_gs, hv, ev)
  +ev_s = K.p2.fst({Nt.Exp.run(se, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {WdCountOk(w) == True{} : Bool}, sr)
  +hok = K.p2.fst(Ex.ExpOk(se, n), InstrWordsOk(Ex.Out.xs(r), n), scrub.exp.ok(e, d, t, r, n, nv, hbool, hv, hiw))
  +htop_s : Li.Le(Ex.Out.top(Cd.Exp.put(se, d, t, r)), top) = (%Equal.sym(Cd.Out, Cd.Exp.put(se, d, t, r), Cd.Exp.put(e, d, t, r), ep) : Li.Le(Ex.Out.top(_), top); htop_o)
  +hb_s : Bl.Block(Ex.Out.xs(Cd.Exp.put(se, d, t, r)), n, m, pc, kc) = (%Equal.sym(Cd.Out, Cd.Exp.put(se, d, t, r), Cd.Exp.put(e, d, t, r), ep) : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb)
  +res = Ew.exp.put.real(se, d, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, c, m, pc, kc, acc, mgs, mxs, mqs, most, nv,
    hgs, hvs_d, hvs_t, ht_top, htop_s, hsp, hbool, hu, scrub.exp.valid(e, nv, hv), hok, ev_s, hi, hb_s, at)
  %ep : Ex.PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, _, Ex.Exp.budget(e), c, m, pc, acc, mgs, mxs, mqs, most)
  %eb : Ex.PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(se, d, t, r), _, c, m, pc, acc, mgs, mxs, mqs, most)
  res

def exp.need.of_code.pack(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  res: Ex.NeedRes(ScrubExp(e), ok, t, r, n, top, two, s, vs, cs, bank, w, Ex.Exp.budget(ScrubExp(e)), c, m, pc, acc, mgs, mxs, mqs, most)) ->
  Ex.NeedRes(e, ok, t, r, n, top, two, s, vs, cs, bank, w, Ex.Exp.budget(e), c, m, pc, acc, mgs, mxs, mqs, most):
  (+k, (+m1, (+kc1, (+el, (+eh, (hk, (s3, (s1, (sr0, (kb, (hi1, (rew, (rm, (rb, (na, (hlv, (htu, (hut, (htr, (hbr, at1)))))))))))))))))))) = res
  +se = ScrubExp(e)
  +en = scrub.exp.need(e, ok, t, r)
  +er = scrub.exp.ref(e, ok, t)
  +eu = scrub.exp.next(e, ok, t)
  +eb = scrub.exp.budget(e)
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  (k, (m1, (kc1, (el, (eh,
    ((%eb : L.Le(k, _); hk),
     (s3, (s1, (sr0, (kb, (hi1, (rew,
       ((%er : Ex.RefMatch(_, n, m1, fp, el, eh); rm),
        ((%er : Ex.RefBound(_, Cd.Exp.next(e, ok, t)); %eu : Ex.RefBound(Cd.Exp.ref(se, ok, t), _); rb),
         ((%er : Ex.NotAny(_); na),
          ((%er : Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(_) == True{} : Bool}); hlv),
           ((%eu : Li.Le(t, _); htu),
            ((%eu : Li.Le(_, top); hut),
             (htr,
              ((%en : Bl.Block(Ex.Out.xs(r), n, m1, Ex.JumpTarget(pc, Cd.Out.count(_), Cd.Out.count(r)), kc1); hbr),
               (%en : Aw.At(Md.Steps(k, c, most), m1, Ex.JumpTarget(pc, Cd.Out.count(_), Cd.Out.count(r)),
                 U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, mgs, mxs, mqs); at1)))))))))))))))))))))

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
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)),
  +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Nt.Exp.is_valid(e, nv) == True{} : Bool},
  +hok: Ex.ExpOk(ScrubExp(e), n),
  +ev: {Nt.Exp.run(e, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(e, ok, t, r)), n, m, pc, kc),
  +at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs)) ->
  Ex.NeedRes(e, ok, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, Ex.Exp.budget(e), c, m, pc, acc, mgs, mxs, mqs, most):
  +se = ScrubExp(e)
  +en = scrub.exp.need(e, ok, t, r)
  +ac = inv.all_count_ok(n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, m, hi)
  +ac_vs = K.p2.fst(AllCountOk(vs), K.P2(AllCountOk(ws), AllCountOk(gs)), ac)
  +ac_wg = K.p2.snd(AllCountOk(vs), K.P2(AllCountOk(ws), AllCountOk(gs)), ac)
  +ac_ws = K.p2.fst(AllCountOk(ws), AllCountOk(gs), ac_wg)
  +ac_gs = K.p2.snd(AllCountOk(ws), AllCountOk(gs), ac_wg)
  +sr = scrub.exp.run(e, vs, ws, gs, pg, nv, w, ac_vs, ac_ws, ac_gs, hv, ev)
  +ev_s = K.p2.fst({Nt.Exp.run(se, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}, {WdCountOk(w) == True{} : Bool}, sr)
  +htop_s : Li.Le(Ex.Out.top(Cd.Exp.need(se, ok, t, r)), top) = (%Equal.sym(Cd.Out, Cd.Exp.need(se, ok, t, r), Cd.Exp.need(e, ok, t, r), en) : Li.Le(Ex.Out.top(_), top); htop_o)
  +hb_s : Bl.Block(Ex.Out.xs(Cd.Exp.need(se, ok, t, r)), n, m, pc, kc) = (%Equal.sym(Cd.Out, Cd.Exp.need(se, ok, t, r), Cd.Exp.need(e, ok, t, r), en) : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb)
  exp.need.of_code.pack(e, ok, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, c, m, pc, acc, mgs, mxs, mqs, most,
    Ew.exp.need.real(se, ok, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, c, m, pc, kc, acc, mgs, mxs, mqs, most, nv,
      hgs, hvs_t, ht_top, htop_s, hsp, hbool, hu, scrub.exp.valid(e, nv, hv), hok, ev_s, hi, hb_s, at))

# ======================================================================================
# Section 4: Bounded Same125 Control Primitives & End-to-End Jump / Goto / Call / Return
# ======================================================================================

# 4a. Bridges between Ex.RefMatch / Ex.SameMem / Ex.KeepBelow and Ct.RefVal / St.Words
# ------------------------------------------------------------------------------------

def nat.add8.to_nat(+k: Nat, +hk: Li.Le(1n+k, 8n)) -> {U32.to_nat(U32.add(8, U32.from_nat(k))) == Nat.add(k, 8n) : Nat}:
  +e1 : {U32.add(8, U32.from_nat(k)) == Gr.U(Nat.add(8n, k)) : U32} =
    (%Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.add(8, _) == Gr.U(Nat.add(8n, k)) : U32};
     Equal.sym(U32, Gr.U(Nat.add(8n, k)), U32.add(Gr.U(8n), Gr.U(k)), Gr.nat(8n, k)))
  +e2 : {U32.to_nat(U32.add(8, U32.from_nat(k))) == Nat.add(8n, k) : Nat} =
    (%Equal.sym(U32, U32.add(8, U32.from_nat(k)), U32.from_nat(Nat.add(8n, k)),
       Equal.trans(U32, U32.add(8, U32.from_nat(k)), Gr.U(Nat.add(8n, k)), U32.from_nat(Nat.add(8n, k)),
         e1, Equal.sym(U32, U32.from_nat(Nat.add(8n, k)), Gr.U(Nat.add(8n, k)), N.u32.from(Nat.add(8n, k))))) : {U32.to_nat(_) == Nat.add(8n, k) : Nat};
     U321.to.from(Nat.add(8n, k), N.fits.le(32n, Nat.add(8n, k), 16n,
       Li.le([k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.a{Li.E.k{8n}, Li.E.v{0n}}, Li.E.k{16n}, (hk, Unit{}), {==}), {==})))
  Equal.trans(Nat, U32.to_nat(U32.add(8, U32.from_nat(k))), Nat.add(8n, k), Nat.add(k, 8n), e2, K.add.comm(8n, k))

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
      +hge6 = Li.le([j, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
      (hf31, (hge6, hh))
    case Cd.Ref.const{_, _} _ hh _:
      hh
    case Cd.Ref.cell{+j, +k} +hj Tuple{+p, Tuple{+hlt1000, Tuple{hp, htwo}}} _:
      +fp = Fr.Fp(sp, top, bank)
      +hlt : Li.Le(1n+Nat.add(j, fp), Fr.Frame.end(top)) =
        (%K.add.comm(fp, j) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, j, hsp, hj))
      +hf31 = Fr.room.fits(m, top, Nat.add(j, fp), hr, hlt)
      +hge6 = Li.le([j, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
      +hfk = N.fits.le(20n, k, 1000n, Li.le([k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{1000n}}], Li.E.v{0n}, Li.E.k{1000n}, (K.lt.le(k, 1000n, hlt1000), Unit{}), {==}), {==})
      (p, (hf31, (hge6, (hfk, (hp, htwo)))))
    case Cd.Ref.reg{+ridx} _ Tuple{+k, Tuple{+eridx, Tuple{+hk, hh}}} _:
      +et : {U32.to_nat(ridx) == Nat.add(k, 8n) : Nat} =
        (%Equal.sym(U32, ridx, U32.add(8, U32.from_nat(k)), eridx) : {U32.to_nat(_) == Nat.add(k, 8n) : Nat}; nat.add8.to_nat(k, hk))
      +hf31 : {N.fits(31n, U32.to_nat(ridx)) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(ridx), Nat.add(k, 8n), et) : {N.fits(31n, _) == True{} : Bool};
         N.fits.le(31n, Nat.add(k, 8n), 16n, Li.le([k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.k{16n}, (hk, Unit{}), {==}), {==}))
      +hge6 : Li.Le(6n, U32.to_nat(ridx)) =
        (%Equal.sym(Nat, U32.to_nat(ridx), Nat.add(k, 8n), et) : Li.Le(6n, _);
         Li.le([k], [], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Unit{}, {==}))
      +hh2 : W.Holds(m, 0, St.At(U32.to_nat(ridx)), lo, hi) =
        (%Equal.sym(Nat, U32.to_nat(ridx), Nat.add(k, 8n), et) : W.Holds(m, 0, St.At(_), lo, hi); hh)
      (hf31, (hge6, hh2))
    case Cd.Ref.any{} _ _ e:
      Empty.absurd(Ct.RefVal(Cd.Ref.any{}, n, lo, hi, m, Fr.Fp(sp, top, bank)), e)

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

def noncell.of_leaves(r: Cd.Ref, h: {Cd.Ref.leaves(r) == True{} : Bool}) -> Ct.NonCell(r):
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
    case Con{+w, +rest} +hle0 Tuple{Tuple{+lo, Tuple{+hi, Tuple{rw, hh}}}, hrest}:
      +ho_lt = Li.le([off, List.length(&2, Nt.Wd, rest), lim],
        [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.v{2n}}],
        Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hle0, Unit{}), {==})
      +hh2 = Ex.holds.same_slot(m, m2, 0, Nat.add(off, base), lo, hi, Ex.keep.below.at(lim, off, m, m2, base, ho_lt, kb), hh)
      +hrest1 : St.Words(rest, n, m, 0, Nat.add(1n+off, base)) =
        (%Equal.sym(Nat, 1n+Nat.add(off, base), Nat.add(1n+off, base), {==}) : St.Words(rest, n, m, 0, _); hrest)
      +hle1 = Li.le([off, List.length(&2, Nt.Wd, rest), lim],
        [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.v{2n}}],
        Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.E.v{2n}, (hle0, Unit{}), {==})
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
  +hlt : {Nat.is_lt(1n+sp, 16n) == True{} : Bool} = K.le.lt(1n+sp, 16n, hsp)
  +kn : Ex.KeepBelow(top, m, m2, Fr.Base(1n+sp, top)) =
    (%hlt : Ex.KeepBelow(Bool.pick(Nat, _, top, 0n), m, m2, Fr.Base(1n+sp, top)); Ex.same_mem.next(sp, top, bank, m, m2, sm))
  words.keep_below(ws, n, m, m2, Fr.Base(1n+sp, top), top, hle, kn, hw)

def fits20.of_limit(+i: Nat, +hle: Li.Le(i, Nt.Fun.limit())) -> {N.fits(20n, i) == True{} : Bool}:
  N.fits.le(20n, i, 32768n, hle, {==})

def save.ge6(+sp: Nat) -> Li.Le(6n, Nat.add(32n, sp)):
  Li.le([sp], [], Li.E.k{6n}, Li.E.a{Li.E.k{32n}, Li.E.v{0n}}, Unit{}, {==})

def save.fits31(+sp: Nat, +hsp: Li.Le(1n+sp, 16n)) -> {N.fits(31n, Nat.add(32n, sp)) == True{} : Bool}:
  N.fits.le(31n, Nat.add(32n, sp), 48n,
    Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{32n}, Li.E.v{0n}}, Li.E.k{48n}, (hsp, Unit{}), {==}), {==})

# 4b. Bounded Same125 single-step control primitives
# --------------------------------------------------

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
  +sp_prev = List.length(&2, Fr.Saved, rest_cs)
  +two = U32.from_nat(Nat.double(top))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 =>
    K.P2(L.Le(k, 2n),
      K.P2(Bl.Same3(m, m3),
        K.P2(Ct.Same125(m, m3),
          K.P2(Sp.Inv(n, top, two, s, vs2_out, rest_cs, bank2, m3),
            Aw.At(Md.Steps(k, c, most), m3, U32.add(pc2, 4), U32.from_nat(Fr.Fp(sp_prev, top, bank2)), U32.from_nat(Fr.Alt(sp_prev, top, bank2)), U32.from_nat(sp_prev), two, acc, gs, xs, qs)))))>>

def r5.eq.low(+m: Mm.Buffers, +m2: Mm.Buffers, r5: Ov.Reads(m, 0, 5, 0), r5_2: Ov.Reads(m2, 0, 5, 0)) ->
  {Me.Read(m2, 0, 5) == Me.Read(m, 0, 5) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 5), Some{0}, Me.Read(m, 0, 5), r5_2, Equal.sym(Maybe<&2, U32>, Me.Read(m, 0, 5), Some{0}, r5))

# 4b.1 arg.step5 (51)
type ArgDest is Data:
  ArgDest.alt{two: U32}
  ArgDest.next{}

def ArgDest.two(d: ArgDest, top: Nat) -> U32:
  match d:
    case ArgDest.alt{two}: two
    case ArgDest.next{}: U32.from_nat(Nat.double(top))

def ArgDest.base(d: ArgDest, sp: Nat, top: Nat, bank: Bool) -> Nat:
  match d:
    case ArgDest.alt{_}: Fr.Alt(sp, top, bank)
    case ArgDest.next{}: Fr.Base(1n+sp, top)

def ArgDest.to_u32(d: ArgDest, sp: Nat, top: Nat, bank: Bool) -> U32:
  match d:
    case ArgDest.alt{_}: U32.from_nat(Fr.Alt(sp, top, bank))
    case ArgDest.next{}: U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), U32.from_nat(Nat.double(top))))

def ArgDest.op1(d: ArgDest) -> Ma.Op:
  match d:
    case ArgDest.alt{_}: Ma.Op.arg{}
    case ArgDest.next{}: Ma.Op.call_arg{}

def ArgDest.op2(d: ArgDest) -> Ma.Op:
  match d:
    case ArgDest.alt{_}: Ma.Op.arg_two{}
    case ArgDest.next{}: Ma.Op.call_arg_two{}

def ArgDest.code1(d: ArgDest) -> U32:
  match d:
    case ArgDest.alt{_}: 51
    case ArgDest.next{}: 53

def ArgDest.code2(d: ArgDest) -> U32:
  match d:
    case ArgDest.alt{_}: 52
    case ArgDest.next{}: 54

def ArgDest.SpOk(d: ArgDest, sp: Nat) -> Data:
  match d:
    case ArgDest.alt{_}: Li.Le(1n+sp, 16n)
    case ArgDest.next{}: Li.Le(2n+sp, 16n)

def arg_dest.sp1(d: ArgDest, +sp: Nat, hsp: ArgDest.SpOk(d, sp)) -> Li.Le(1n+sp, 16n):
  match d hsp:
    case ArgDest.alt{_} h: h
    case ArgDest.next{} h: Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (h, Unit{}), {==})

def arg_dest.ge6(d: ArgDest, +sp: Nat, +top: Nat, +bank: Bool) -> Li.Le(6n, ArgDest.base(d, sp, top, bank)):
  match d:
    case ArgDest.alt{_}: Ct.alt.ge6(sp, top, bank)
    case ArgDest.next{}: Ct.next.ge6(sp, top)

def arg_dest.lt_end(d: ArgDest, +sp: Nat, +top: Nat, +bank: Bool, +i: Nat, hsp: ArgDest.SpOk(d, sp), hi: Li.Le(1n+i, top)) ->
  Li.Le(1n+Nat.add(ArgDest.base(d, sp, top, bank), i), Fr.Frame.end(top)):
  match d hsp:
    case ArgDest.alt{_} h: Wr.alt.lt.end(sp, top, bank, i, h, hi)
    case ArgDest.next{} h: Fr.local.lt.end(1n+sp, top, False{}, i, h, hi)

def arg_dest.words_fits(d: ArgDest, +m: Mm.Buffers, +sp: Nat, +top: Nat, +bank: Bool, +acc_vs: List<&2, Nt.Wd>,
  hr: Fr.Room(m, top), hsp: ArgDest.SpOk(d, sp), hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top)) ->
  {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, acc_vs), ArgDest.base(d, sp, top, bank))) == True{} : Bool}:
  match d hsp:
    case ArgDest.alt{_} h: Ct.alt.fits(m, sp, top, bank, acc_vs, hr, h, hacc)
    case ArgDest.next{} h: Ct.next.fits(m, sp, top, acc_vs, hr, h, hacc)

def arg_dest.to_u32.eq(d: ArgDest, +sp: Nat, +top: Nat, +bank: Bool, hsp: ArgDest.SpOk(d, sp)) ->
  {ArgDest.to_u32(d, sp, top, bank) == U32.from_nat(ArgDest.base(d, sp, top, bank)) : U32}:
  match d hsp:
    case ArgDest.alt{_} _: {==}
    case ArgDest.next{} h: Ct.call.base.eq(sp, top, arg_dest.sp1(ArgDest.next{}, sp, h))

def arg_dest.inv_put(d: ArgDest, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m2: Mm.Buffers, +m3: Mm.Buffers, +i: Nat, +xl: U32, +xh: U32,
  +hp: W.Put(m2, 0, St.At(Nat.add(ArgDest.base(d, List.length(&2, Fr.Saved, cs), top, bank), i)), xl, xh, m3),
  hsp: ArgDest.SpOk(d, List.length(&2, Fr.Saved, cs)),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top), +hi: Li.Le(1n+i, top),
  +hi2: Sp.Inv(n, top, ArgDest.two(d, top), s, vs, cs, bank, m2)) ->
  Sp.Inv(n, top, ArgDest.two(d, top), s, vs, cs, bank, m3):
  match d hp hsp hi2:
    case ArgDest.alt{+two} hp0 h hi2a: Wr.inv.put.alt(n, top, two, s, vs, cs, bank, m2, m3, i, xl, xh, hp0, h, hgs, hvs, hi, hi2a)
    case ArgDest.next{} hp0 h hi2a: Wr.inv.put.next(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m2, m3, i, xl, xh, hp0, h, hgs, hvs, hi, hi2a)

def arg_dest.d_one(d: ArgDest, +top: Nat, +pc: U32, +sp: Nat, +bank: Bool, +acc: U32, +ee: U32, +i: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +m2: Mm.Buffers, +m3: Mm.Buffers,
  ins: S.Ins(m2, pc, U32.from_nat(Fr.Fp(sp, top, bank)), ArgDest.code1(d), ee, i, xl, xh, yl, yh),
  hp: {T.Puts(m2, 0, S.Place(ArgDest.to_u32(d, sp, top, bank), i), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}) ->
  S.Turns(ArgDest.two(d, top), pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m2, False{},
    U32.add(pc, 4), U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m3):
  match d ins hp:
    case ArgDest.alt{+two} ins0 hp0:
      D.one(51, two, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, ee, i, xl, xh, yl, yh, m2, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, i, xl, xh, U32.from_nat(Fr.Alt(sp, top, bank)), m2, m3,
        ins0, Ch.arg(two, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, ee, i, xl, xh, yl, yh, m2), ({==}, {==}), hp0)
    case ArgDest.next{} ins0 hp0:
      +two = U32.from_nat(Nat.double(top))
      D.one(53, two, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, ee, i, xl, xh, yl, yh, m2, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, i, xl, xh, U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), m2, m3,
        ins0, Ch.call_arg(two, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, ee, i, xl, xh, yl, yh, m2), ({==}, {==}), hp0)

def arg_dest.d_both(d: ArgDest, +top: Nat, +pc: U32, +sp: Nat, +bank: Bool, +acc: U32, +ee: U32, +i: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +m2: Mm.Buffers, +m3: Mm.Buffers, +m4: Mm.Buffers,
  ins: S.Ins(m2, pc, U32.from_nat(Fr.Fp(sp, top, bank)), ArgDest.code2(d), ee, i, xl, xh, yl, yh),
  hp1: {T.Puts(m2, 0, S.Place(ArgDest.to_u32(d, sp, top, bank), i), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>},
  hp2: {T.Puts(m3, 0, U32.add(S.Place(ArgDest.to_u32(d, sp, top, bank), i), 2), yl, yh) == Some{m4} : Maybe<&2, Mm.Buffers>}) ->
  S.Turns(ArgDest.two(d, top), pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m2, False{},
    U32.add(pc, 4), U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m4):
  match d ins hp1 hp2:
    case ArgDest.alt{+two} ins0 hp1a hp2a:
      +tu = U32.from_nat(Fr.Alt(sp, top, bank))
      D.both(52, two, pc, U32.from_nat(Fr.Fp(sp, top, bank)), tu, U32.from_nat(sp), acc, ee, i, xl, xh, yl, yh, m2, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(sp, top, bank)), tu, U32.from_nat(sp), acc, i, xl, xh, tu, m2, m3, m4,
        ins0, Ch.arg_two(two, pc, U32.from_nat(Fr.Fp(sp, top, bank)), tu, U32.from_nat(sp), acc, ee, i, xl, xh, yl, yh, m2), ({==}, {==}), hp1a, hp2a, Ct.add2.add1(S.Place(tu, i)))
    case ArgDest.next{} ins0 hp1a hp2a:
      +two = U32.from_nat(Nat.double(top))
      +tu = U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two))
      D.both(54, two, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, ee, i, xl, xh, yl, yh, m2, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, i, xl, xh, tu, m2, m3, m4,
        ins0, Ch.call_arg_two(two, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, ee, i, xl, xh, yl, yh, m2), ({==}, {==}), hp1a, hp2a, Ct.add2.add1(S.Place(tu, i)))

def arg_dest.op1_code(d: ArgDest) -> {Ma.Op.number(ArgDest.op1(d)) == ArgDest.code1(d) : U32}:
  match d:
    case ArgDest.alt{_}: {==}
    case ArgDest.next{}: {==}

def arg_dest.op2_code(d: ArgDest) -> {Ma.Op.number(ArgDest.op2(d)) == ArgDest.code2(d) : U32}:
  match d:
    case ArgDest.alt{_}: {==}
    case ArgDest.next{}: {==}

def ArgDestStep5(+d: ArgDest, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs2: List<&2, Nt.Wd>, -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  +two = ArgDest.two(d, top)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 =>
    K.P2(L.Le(k, 2n),
      K.P2(Bl.Same3(m, m3),
        K.P2(Ct.Same125(m, m3),
          K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m3),
            K.P2(St.Words(acc_vs2, n, m3, 0, ArgDest.base(d, sp, top, bank)),
              Aw.At(Md.Steps(k, c, most), m3, U32.add(pc, 4), U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs))))))>>

def arg_dest.step1.put(+d: ArgDest, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +wx: Nt.Wd, +xl: U32, +xh: U32, +ee: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s125: Ct.Same125(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: ArgDest.SpOk(d, List.length(&2, Fr.Saved, cs)), +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hi2: Sp.Inv(n, top, ArgDest.two(d, top), s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, ArgDest.base(d, List.length(&2, Fr.Saved, cs), top, bank)),
  rwx: Re.Is(n, wx, xl, xh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), ArgDest.two(d, top), acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), ArgDest.code1(d), ee, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), xl, xh, yl, yh)>>,
  can: W.Can.two(m2, 0, St.At(Nat.add(ArgDest.base(d, List.length(&2, Fr.Saved, cs), top, bank), List.length(&2, Nt.Wd, acc_vs))), xl, xh)) ->
  ArgDestStep5(d, n, top, s, vs, cs, bank, Nt.Wds.snoc(acc_vs, wx), c, m, pc, acc, gs, xs, qs, most):
  (+yl, (+yh, ins)) = hins
  (+m3, +hp) = can
  +sp = List.length(&2, Fr.Saved, cs)
  +two = ArgDest.two(d, top)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +bs = ArgDest.base(d, sp, top, bank)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +hr2 = Ct.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hp_pl : {T.Puts(m2, 0, S.Place(ArgDest.to_u32(d, sp, top, bank), U32.from_nat(i)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, ArgDest.to_u32(d, sp, top, bank), U32.from_nat(bs), arg_dest.to_u32.eq(d, sp, top, bank, hsp)) : {T.Puts(m2, 0, S.Place(_, U32.from_nat(i)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>};
     %St.at.place(bs, i) : {T.Puts(m2, 0, _, xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
  +hp_snoc : W.Put(m2, 0, St.At(Nat.add(i, bs)), xl, xh, m3) = (%K.add.comm(bs, i) : W.Put(m2, 0, St.At(_), xl, xh, m3); hp)
  +hf_k : {N.fits(31n, Nat.add(bs, i)) == True{} : Bool} = Fr.room.fits(m2, top, Nat.add(bs, i), hr2, arg_dest.lt_end(d, sp, top, bank, i, hsp, hacc))
  +hf_kc : {N.fits(31n, Nat.add(i, bs)) == True{} : Bool} = (%K.add.comm(bs, i) : {N.fits(31n, _) == True{} : Bool}; hf_k)
  +s125_3 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(bs, i), xl, xh, m3, hp, hf_k, Ct.ge6.add.r(bs, i, arg_dest.ge6(d, sp, top, bank))))
  +at3 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m3, b, ts, gs, xs, qs, most, up,
    arg_dest.d_one(d, top, pc, sp, bank, acc, ee, U32.from_nat(i), xl, xh, yl, yh, m2, m3, ins, hp_pl))
  (1n+k, (m3, (hk,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m2, 0, St.At(Nat.add(bs, i)), xl, xh, m3, hp, {==}), s3),
     (s125_3,
      (arg_dest.inv_put(d, n, top, s, vs, cs, bank, m2, m3, i, xl, xh, hp, hsp, hgs, hvs, hacc, hi2),
       (St.words.put.snoc(acc_vs, m2, 0, xl, xh, m3, n, wx, bs, hp_snoc, hf_kc, rwx, hwords2),
        %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
          Aw.At(_, m3, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, gs, xs, qs);
        at3)))))))

def arg_dest.step1.woke(+d: ArgDest, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +x: Cd.Ref, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: ArgDest.SpOk(d, List.length(&2, Fr.Saved, cs)), +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hi: Sp.Inv(n, top, ArgDest.two(d, top), s, vs, cs, bank, m), r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, ArgDest.base(d, List.length(&2, Fr.Saved, cs), top, bank)),
  hx: Ct.RefHolds(x, n, wx, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{ArgDest.op1(d), x, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}, rest}, n, m, pc, kc),
  wk: Hs.Woke5(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), ArgDest.two(d, top), acc, gs, xs, qs, most)) ->
  ArgDestStep5(d, n, top, s, vs, cs, bank, Nt.Wds.snoc(acc_vs, wx), c, m, pc, acc, gs, xs, qs, most):
  (+xl, (+xh, (rwx, hxv0))) = hx
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, (r5_2, up)))))))))) = wk
  +sp = List.length(&2, Fr.Saved, cs)
  +two = ArgDest.two(d, top)
  +fp = Fr.Fp(sp, top, bank)
  +bs = ArgDest.base(d, sp, top, bank)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +s125 = Ct.same125.low(ws, m, m2, lw, r5.eq.low(m, m2, r5, r5_2))
  +hsp1 = arg_dest.sp1(d, sp, hsp)
  +hacc_le = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr = Ct.inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp1, calm2, hi)
  +hr2 = Ct.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, bs, lw, arg_dest.ge6(d, sp, top, bank), arg_dest.words_fits(d, m, sp, top, bank, acc_vs, hr, hsp, hacc_le), hwords)
  +hxv = Ct.ref.val.low(x, ws, n, xl, xh, m, m2, fp, lw, hxv0)
  +hb2 = Bl.block.same3(Con{Cd.Instr{ArgDest.op1(d), x, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, n, m, m2, pc, kc, s3, hb)
  +at = U32.sub(kc, pc)
  +ee_eq = Ct.u32.zero.or(De.Mode.e(Cd.Ref.mode(x, at)))
  +he0 : {N.fits(20n, U32.to_nat(U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), De.Mode.e(Cd.Ref.mode(x, at)), ee_eq) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}; Ct.cell.fits20(x, at, n, xl, xh, m2, fp, hxv))
  +hins0 = Ct.block.ins.x(ArgDest.op1(d), x, 0, Cd.Word32.k{U32.from_nat(i)}, rest, n, m2, pc, kc, fp, xl, xh, he0,
    +j => +k0 => eq => Equal.trans(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), De.Mode.e(Cd.Ref.mode(x, at)), U32.from_nat(k0), ee_eq, Equal.cong(Cd.Ref, U32, r => De.Mode.e(Cd.Ref.mode(r, at)), x, Cd.Ref.cell{j, k0}, eq)),
    hxv, hb2)
  +hins : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), ArgDest.code1(d), U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), U32.from_nat(i), xl, xh, yl, yh)>> =
    (%arg_dest.op1_code(d) : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), _, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), U32.from_nat(i), xl, xh, yl, yh)>>;
     %Ct.number.k(n, U32.from_nat(i)) : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), Ma.Op.number(ArgDest.op1(d)), U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), _, xl, xh, yl, yh)>>; hins0)
  arg_dest.step1.put(d, n, top, s, vs, cs, bank, acc_vs, wx, xl, xh, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most,
    hk, s3, s125, hgs, hvs, hsp, hacc, hi2, hwords2, rwx, up, hins,
    Fr.room.can(m2, top, Nat.add(bs, i), xl, xh, hr2, arg_dest.lt_end(d, sp, top, bank, i, hsp, hacc)))

def arg_dest.step1(+d: ArgDest, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +x: Cd.Ref, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: ArgDest.SpOk(d, List.length(&2, Fr.Saved, cs)), +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hi: Sp.Inv(n, top, ArgDest.two(d, top), s, vs, cs, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, ArgDest.base(d, List.length(&2, Fr.Saved, cs), top, bank)),
  hx: Ct.RefHolds(x, n, wx, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{ArgDest.op1(d), x, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), ArgDest.two(d, top), acc, gs, xs, qs)) ->
  ArgDestStep5(d, n, top, s, vs, cs, bank, Nt.Wds.snoc(acc_vs, wx), c, m, pc, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +htop = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, arg_dest.sp1(d, sp, hsp), htop)
  arg_dest.step1.woke(d, n, top, s, vs, cs, bank, acc_vs, x, wx, rest, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hi, r5, hwords, hx, hb,
    Hs.wake5(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), ArgDest.two(d, top), acc, gs, xs, qs, most, calm, r5, nz, at))

def arg_dest.step2.put2(+d: ArgDest, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +ee: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +m3: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3_2: Bl.Same3(m, m3), +s125_2: Ct.Same125(m, m3),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: ArgDest.SpOk(d, List.length(&2, Fr.Saved, cs)), +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  +hi3: Sp.Inv(n, top, ArgDest.two(d, top), s, vs, cs, bank, m3),
  hwords3: St.Words(Nt.Wds.snoc(acc_vs, wx), n, m3, 0, ArgDest.base(d, List.length(&2, Fr.Saved, cs), top, bank)),
  rwy: Re.Is(n, wy, yl, yh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), ArgDest.two(d, top), acc, b, Md.Rest{ts, gs, xs, qs}),
  ins: S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), ArgDest.code2(d), ee, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), xl, xh, yl, yh),
  +hp1_pl: {T.Puts(m2, 0, S.Place(ArgDest.to_u32(d, List.length(&2, Fr.Saved, cs), top, bank), U32.from_nat(List.length(&2, Nt.Wd, acc_vs))), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>},
  can2: W.Can.two(m3, 0, St.At(Nat.add(ArgDest.base(d, List.length(&2, Fr.Saved, cs), top, bank), 1n+List.length(&2, Nt.Wd, acc_vs))), yl, yh)) ->
  ArgDestStep5(d, n, top, s, vs, cs, bank, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), c, m, pc, acc, gs, xs, qs, most):
  (+m4, +hp2) = can2
  +sp = List.length(&2, Fr.Saved, cs)
  +two = ArgDest.two(d, top)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +bs = ArgDest.base(d, sp, top, bank)
  +tu = ArgDest.to_u32(d, sp, top, bank)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +hr3 = Ct.inv.room(n, top, two, s, vs, cs, bank, m3, hi3)
  +eaddr2 : {U32.add(S.Place(tu, U32.from_nat(i)), 2) == St.At(Nat.add(bs, 1n+i)) : U32} =
    (%Equal.sym(U32, tu, U32.from_nat(bs), arg_dest.to_u32.eq(d, sp, top, bank, hsp)) : {U32.add(S.Place(_, U32.from_nat(i)), 2) == St.At(Nat.add(bs, 1n+i)) : U32};
     %St.at.place(bs, i) : {U32.add(_, 2) == St.At(Nat.add(bs, 1n+i)) : U32};
     %Equal.sym(Nat, Nat.add(bs, 1n+i), 1n+Nat.add(bs, i), K.add.succ(bs, i)) : {U32.add(St.At(Nat.add(bs, i)), 2) == St.At(_) : U32};
     Ct.at.add2(Nat.add(bs, i)))
  +hp2_pl : {T.Puts(m3, 0, U32.add(S.Place(tu, U32.from_nat(i)), 2), yl, yh) == Some{m4} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(S.Place(tu, U32.from_nat(i)), 2), St.At(Nat.add(bs, 1n+i)), eaddr2) : {T.Puts(m3, 0, _, yl, yh) == Some{m4} : Maybe<&2, Mm.Buffers>}; hp2)
  +elen1 : {Nat.add(List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), bs) == Nat.add(bs, 1n+i) : Nat} =
    (%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), 1n+i, Ct.snoc.len(acc_vs, wx)) : {Nat.add(_, bs) == Nat.add(bs, 1n+i) : Nat}; K.add.comm(1n+i, bs))
  +hp2_snoc : W.Put(m3, 0, St.At(Nat.add(List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), bs)), yl, yh, m4) =
    (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), bs), Nat.add(bs, 1n+i), elen1) : W.Put(m3, 0, St.At(_), yl, yh, m4); hp2)
  +hf_k2 : {N.fits(31n, Nat.add(bs, 1n+i)) == True{} : Bool} = Fr.room.fits(m3, top, Nat.add(bs, 1n+i), hr3, arg_dest.lt_end(d, sp, top, bank, 1n+i, hsp, hacc))
  +hf_k2c : {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), bs)) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), bs), Nat.add(bs, 1n+i), elen1) : {N.fits(31n, _) == True{} : Bool}; hf_k2)
  +s125_4 = Ct.same125.trans(m, m3, m4, s125_2, Ct.same125.put(m3, Nat.add(bs, 1n+i), yl, yh, m4, hp2, hf_k2, Ct.ge6.add.r(bs, 1n+i, arg_dest.ge6(d, sp, top, bank))))
  +at4 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m4, b, ts, gs, xs, qs, most, up,
    arg_dest.d_both(d, top, pc, sp, bank, acc, ee, U32.from_nat(i), xl, xh, yl, yh, m2, m3, m4, ins, hp1_pl, hp2_pl))
  (1n+k, (m4, (hk,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m4, 3), Mm.Buffers.at(m3, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m3, 0, St.At(Nat.add(bs, 1n+i)), yl, yh, m4, hp2, {==}), s3_2),
     (s125_4,
      (arg_dest.inv_put(d, n, top, s, vs, cs, bank, m3, m4, 1n+i, yl, yh, hp2, hsp, hgs, hvs, hacc, hi3),
       (St.words.put.snoc(Nt.Wds.snoc(acc_vs, wx), m3, 0, yl, yh, m4, n, wy, bs, hp2_snoc, hf_k2c, rwy, hwords3),
        %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
          Aw.At(_, m4, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, gs, xs, qs);
        at4)))))))

def arg_dest.step2.put1(+d: ArgDest, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s125: Ct.Same125(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: ArgDest.SpOk(d, List.length(&2, Fr.Saved, cs)), +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  +hi2: Sp.Inv(n, top, ArgDest.two(d, top), s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, ArgDest.base(d, List.length(&2, Fr.Saved, cs), top, bank)),
  rwx: Re.Is(n, wx, xl, xh), rwy: Re.Is(n, wy, yl, yh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), ArgDest.two(d, top), acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, ee => S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), ArgDest.code2(d), ee, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), xl, xh, yl, yh)>,
  can1: W.Can.two(m2, 0, St.At(Nat.add(ArgDest.base(d, List.length(&2, Fr.Saved, cs), top, bank), List.length(&2, Nt.Wd, acc_vs))), xl, xh)) ->
  ArgDestStep5(d, n, top, s, vs, cs, bank, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), c, m, pc, acc, gs, xs, qs, most):
  (+ee, ins) = hins
  (+m3, +hp1) = can1
  +sp = List.length(&2, Fr.Saved, cs)
  +two = ArgDest.two(d, top)
  +bs = ArgDest.base(d, sp, top, bank)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +hacc1 = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr2 = Ct.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hp1_pl : {T.Puts(m2, 0, S.Place(ArgDest.to_u32(d, sp, top, bank), U32.from_nat(i)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, ArgDest.to_u32(d, sp, top, bank), U32.from_nat(bs), arg_dest.to_u32.eq(d, sp, top, bank, hsp)) : {T.Puts(m2, 0, S.Place(_, U32.from_nat(i)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>};
     %St.at.place(bs, i) : {T.Puts(m2, 0, _, xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp1)
  +hp1_snoc : W.Put(m2, 0, St.At(Nat.add(i, bs)), xl, xh, m3) = (%K.add.comm(bs, i) : W.Put(m2, 0, St.At(_), xl, xh, m3); hp1)
  +hf_k1 : {N.fits(31n, Nat.add(bs, i)) == True{} : Bool} = Fr.room.fits(m2, top, Nat.add(bs, i), hr2, arg_dest.lt_end(d, sp, top, bank, i, hsp, hacc1))
  +hf_k1c : {N.fits(31n, Nat.add(i, bs)) == True{} : Bool} = (%K.add.comm(bs, i) : {N.fits(31n, _) == True{} : Bool}; hf_k1)
  +hi3 = arg_dest.inv_put(d, n, top, s, vs, cs, bank, m2, m3, i, xl, xh, hp1, hsp, hgs, hvs, hacc1, hi2)
  +hwords3 = St.words.put.snoc(acc_vs, m2, 0, xl, xh, m3, n, wx, bs, hp1_snoc, hf_k1c, rwx, hwords2)
  +s3_2 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m2, 0, St.At(Nat.add(bs, i)), xl, xh, m3, hp1, {==}), s3)
  +s125_2 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(bs, i), xl, xh, m3, hp1, hf_k1, Ct.ge6.add.r(bs, i, arg_dest.ge6(d, sp, top, bank))))
  +hr3 = Ct.inv.room(n, top, two, s, vs, cs, bank, m3, hi3)
  arg_dest.step2.put2(d, n, top, s, vs, cs, bank, acc_vs, wx, wy, xl, xh, yl, yh, ee, c, k, m, m2, m3, pc, acc, left, b, ts, gs, xs, qs, most,
    hk, s3_2, s125_2, hgs, hvs, hsp, hacc, hi3, hwords3, rwy, up, ins, hp1_pl,
    Fr.room.can(m3, top, Nat.add(bs, 1n+i), yl, yh, hr3, arg_dest.lt_end(d, sp, top, bank, 1n+i, hsp, hacc)))

def arg_dest.step2.woke(+d: ArgDest, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +x: Cd.Ref, +y: Cd.Ref, +wx: Nt.Wd, +wy: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: ArgDest.SpOk(d, List.length(&2, Fr.Saved, cs)), +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  hy_if: {Cd.Ref.leaves(x) == False{} : Bool} -> Ct.NonCell(y),
  +hi: Sp.Inv(n, top, ArgDest.two(d, top), s, vs, cs, bank, m), r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, ArgDest.base(d, List.length(&2, Fr.Saved, cs), top, bank)),
  hx: Ct.RefHolds(x, n, wx, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hy: Ct.RefHolds(y, n, wy, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{ArgDest.op2(d), x, y, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}, rest}, n, m, pc, kc),
  wk: Hs.Woke5(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), ArgDest.two(d, top), acc, gs, xs, qs, most)) ->
  ArgDestStep5(d, n, top, s, vs, cs, bank, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), c, m, pc, acc, gs, xs, qs, most):
  (+xl, (+xh, (rwx, hxv0))) = hx
  (+yl, (+yh, (rwy, hyv0))) = hy
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, (r5_2, up)))))))))) = wk
  +sp = List.length(&2, Fr.Saved, cs)
  +two = ArgDest.two(d, top)
  +fp = Fr.Fp(sp, top, bank)
  +bs = ArgDest.base(d, sp, top, bank)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +s125 = Ct.same125.low(ws, m, m2, lw, r5.eq.low(m, m2, r5, r5_2))
  +hsp1 = arg_dest.sp1(d, sp, hsp)
  +hacc_le = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hacc1 = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr = Ct.inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp1, calm2, hi)
  +hr2 = Ct.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, bs, lw, arg_dest.ge6(d, sp, top, bank), arg_dest.words_fits(d, m, sp, top, bank, acc_vs, hr, hsp, hacc_le), hwords)
  +hxv = Ct.ref.val.low(x, ws, n, xl, xh, m, m2, fp, lw, hxv0)
  +hyv = Ct.ref.val.low(y, ws, n, yl, yh, m, m2, fp, lw, hyv0)
  +hb2 = Bl.block.same3(Con{Cd.Instr{ArgDest.op2(d), x, y, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, n, m, m2, pc, kc, s3, hb)
  +hins0 = Ct.block.ins.xy.e0(ArgDest.op2(d), x, y, Cd.Word32.k{U32.from_nat(i)}, rest, n, m2, pc, kc, fp, xl, xh, yl, yh, hy_if, hxv, hyv, hb2)
  +hins : Sigma<&2, &2, U32, ee => S.Ins(m2, pc, U32.from_nat(fp), ArgDest.code2(d), ee, U32.from_nat(i), xl, xh, yl, yh)> =
    (%arg_dest.op2_code(d) : Sigma<&2, &2, U32, ee => S.Ins(m2, pc, U32.from_nat(fp), _, ee, U32.from_nat(i), xl, xh, yl, yh)>;
     %Ct.number.k(n, U32.from_nat(i)) : Sigma<&2, &2, U32, ee => S.Ins(m2, pc, U32.from_nat(fp), Ma.Op.number(ArgDest.op2(d)), ee, _, xl, xh, yl, yh)>; hins0)
  arg_dest.step2.put1(d, n, top, s, vs, cs, bank, acc_vs, wx, wy, xl, xh, yl, yh, c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most,
    hk, s3, s125, hgs, hvs, hsp, hacc, hi2, hwords2, rwx, rwy, up, hins,
    Fr.room.can(m2, top, Nat.add(bs, i), xl, xh, hr2, arg_dest.lt_end(d, sp, top, bank, i, hsp, hacc1)))

def arg_dest.step2(+d: ArgDest, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +acc_vs: List<&2, Nt.Wd>, +x: Cd.Ref, +y: Cd.Ref, +wx: Nt.Wd, +wy: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: ArgDest.SpOk(d, List.length(&2, Fr.Saved, cs)), +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  hy_if: {Cd.Ref.leaves(x) == False{} : Bool} -> Ct.NonCell(y),
  +hi: Sp.Inv(n, top, ArgDest.two(d, top), s, vs, cs, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, ArgDest.base(d, List.length(&2, Fr.Saved, cs), top, bank)),
  hx: Ct.RefHolds(x, n, wx, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hy: Ct.RefHolds(y, n, wy, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{ArgDest.op2(d), x, y, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), ArgDest.two(d, top), acc, gs, xs, qs)) ->
  ArgDestStep5(d, n, top, s, vs, cs, bank, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), c, m, pc, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +htop = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, arg_dest.sp1(d, sp, hsp), htop)
  arg_dest.step2.woke(d, n, top, s, vs, cs, bank, acc_vs, x, y, wx, wy, rest, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hy_if, hi, r5, hwords, hx, hy, hb,
    Hs.wake5(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), ArgDest.two(d, top), acc, gs, xs, qs, most, calm, r5, nz, at))

def jump.step5.exec(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s125: Ct.Same125(m, m2),
  hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 62, 0, Re.Number(n, f), xl, xh, yl, yh)>>>>) ->
  JumpStep5(n, top, two, s, acc_vs, cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+xl, (+xh, (+yl, (+yh, ins)))) = hins
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +place = Re.Number(n, f)
  +at2 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, m2, b, ts, gs, xs, qs, most, up,
    D.none(62, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, 0, place, xl, xh, yl, yh, m2, False{}, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, 0, xl, xh, U32.from_nat(alt), m2,
      ins, Ch.jump(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, 0, place, xl, xh, yl, yh, m2), ({==}, {==})))
  (1n+k, (m2, (Li.le([k], [], Li.E.k{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), (hk, (s3, (s125, (Ct.inv.swap(n, top, two, s, vs, acc_vs, cs, bank, m2, hi2, hwords2),
    %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
      Aw.At(_, m2, U32.add(place, 1), U32.from_nat(Fr.Fp(sp, top, Bool.not(bank))), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs);
    %Ct.fp.swap(sp, top, bank) :
      Aw.At(Md.Step(Md.Steps(k, c, most), most), m2, U32.add(place, 1), U32.from_nat(_), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs);
    %Ct.alt.swap(sp, top, bank) :
      Aw.At(Md.Step(Md.Steps(k, c, most), most), m2, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(_), U32.from_nat(sp), two, acc, gs, xs, qs);
    at2)))))))

def jump.step5.woke(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +rest: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, f}, rest}, n, m, pc, kc),
  wk: Hs.Woke5(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs, most)) ->
  JumpStep5(n, top, two, s, acc_vs, cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, (r5_2, up)))))))))) = wk
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +s125 = Ct.same125.low(ws, m, m2, lw, r5.eq.low(m, m2, r5, r5_2))
  +hr = Ct.inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, alt, lw, Ct.alt.ge6(sp, top, bank), Ct.alt.fits(m, sp, top, bank, acc_vs, hr, hsp, hacc), hwords)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, f}, rest}, n, m, m2, pc, kc, s3, hb)
  jump.step5.exec(n, top, two, s, vs, acc_vs, cs, bank, f, c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most, hk, s3, s125, hi2, hwords2, up,
    Ct.block.ins.none(Ma.Op.jump{}, 0, f, rest, n, m2, pc, kc, fp, {==}, hb2))

def jump.step5(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +rest: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, f}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  JumpStep5(n, top, two, s, acc_vs, cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  jump.step5.woke(n, top, two, s, vs, acc_vs, cs, bank, f, rest, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hacc, hsp, hi, r5, hwords, hb,
    Hs.wake5(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, r5, nz, at))

def jump_one.step5.put(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +wx: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s125: Ct.Same125(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  rwx: Re.Is(n, wx, xl, xh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 63, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Re.Number(n, f), xl, xh, yl, yh)>>,
  can: W.Can.two(m2, 0, St.At(Nat.add(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), List.length(&2, Nt.Wd, acc_vs))), xl, xh)) ->
  JumpStep5(n, top, two, s, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+yl, (+yh, ins)) = hins
  (+m3, +hp) = can
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +place = Re.Number(n, f)
  +hr2 = Ct.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hp_pl : {T.Puts(m2, 0, S.Place(U32.from_nat(alt), U32.from_nat(i)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%St.at.place(alt, i) : {T.Puts(m2, 0, _, xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
  +hp_snoc : W.Put(m2, 0, St.At(Nat.add(i, alt)), xl, xh, m3) = (%K.add.comm(alt, i) : W.Put(m2, 0, St.At(_), xl, xh, m3); hp)
  +hf_k : {N.fits(31n, Nat.add(alt, i)) == True{} : Bool} = Fr.room.fits(m2, top, Nat.add(alt, i), hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc))
  +hf_kc : {N.fits(31n, Nat.add(i, alt)) == True{} : Bool} = (%K.add.comm(alt, i) : {N.fits(31n, _) == True{} : Bool}; hf_k)
  +hi3 = Wr.inv.put.alt(n, top, two, s, vs, cs, bank, m2, m3, i, xl, xh, hp, hsp, hgs, hvs, hacc, hi2)
  +hwords3 = St.words.put.snoc(acc_vs, m2, 0, xl, xh, m3, n, wx, alt, hp_snoc, hf_kc, rwx, hwords2)
  +s125_3 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(alt, i), xl, xh, m3, hp, hf_k, Ct.ge6.add.r(alt, i, Ct.alt.ge6(sp, top, bank))))
  +at3 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, m3, b, ts, gs, xs, qs, most, up,
    D.one(63, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), place, xl, xh, yl, yh, m2, False{}, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, U32.from_nat(i), xl, xh, U32.from_nat(alt), m2, m3,
      ins, Ch.jump_one(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), place, xl, xh, yl, yh, m2), ({==}, {==}), hp_pl))
  (1n+k, (m3, (Li.le([k], [], Li.E.k{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), (hk,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m2, 0, St.At(Nat.add(alt, i)), xl, xh, m3, hp, {==}), s3),
     (s125_3,
      (Ct.inv.swap(n, top, two, s, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, m3, hi3, hwords3),
       %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
         Aw.At(_, m3, U32.add(place, 1), U32.from_nat(Fr.Fp(sp, top, Bool.not(bank))), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs);
       %Ct.fp.swap(sp, top, bank) :
         Aw.At(Md.Step(Md.Steps(k, c, most), most), m3, U32.add(place, 1), U32.from_nat(_), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs);
       %Ct.alt.swap(sp, top, bank) :
         Aw.At(Md.Step(Md.Steps(k, c, most), most), m3, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(_), U32.from_nat(sp), two, acc, gs, xs, qs);
       at3)))))))

def jump_one.step5.woke(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Cd.Ref, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  +hx_nc: Ct.NonCell(x),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hx: Ct.RefHolds(x, n, wx, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.jump_one{}, x, Cd.Ref.any{}, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), f}, rest}, n, m, pc, kc),
  wk: Hs.Woke5(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs, most)) ->
  JumpStep5(n, top, two, s, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+xl, (+xh, (rwx, hxv0))) = hx
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, (r5_2, up)))))))))) = wk
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +s125 = Ct.same125.low(ws, m, m2, lw, r5.eq.low(m, m2, r5, r5_2))
  +hacc_le = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr = Ct.inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +hr2 = Ct.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, alt, lw, Ct.alt.ge6(sp, top, bank), Ct.alt.fits(m, sp, top, bank, acc_vs, hr, hsp, hacc_le), hwords)
  +hxv = Ct.ref.val.low(x, ws, n, xl, xh, m, m2, fp, lw, hxv0)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.jump_one{}, x, Cd.Ref.any{}, U32.from_nat(i), f}, rest}, n, m, m2, pc, kc, s3, hb)
  +at = U32.sub(kc, pc)
  +ex = Ct.mode.e.noncell(x, at, hx_nc)
  +ee_eq : {U32.or(U32.from_nat(i), De.Mode.e(Cd.Ref.mode(x, at))) == U32.from_nat(i) : U32} =
    (%Equal.sym(U32, De.Mode.e(Cd.Ref.mode(x, at)), 0, ex) : {U32.or(U32.from_nat(i), _) == U32.from_nat(i) : U32}; Ct.u32.or.zero(U32.from_nat(i)))
  +he0 : {N.fits(20n, U32.to_nat(U32.or(U32.from_nat(i), De.Mode.e(Cd.Ref.mode(x, at))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(U32.from_nat(i), De.Mode.e(Cd.Ref.mode(x, at))), U32.from_nat(i), ee_eq) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}; Ct.fits20.from_nat(i, hfi))
  +hins0 = Ct.block.ins.x(Ma.Op.jump_one{}, x, U32.from_nat(i), f, rest, n, m2, pc, kc, fp, xl, xh, he0,
    +j => +k0 => eq => Ct.noncell.absurd({U32.or(U32.from_nat(i), De.Mode.e(Cd.Ref.mode(x, at))) == U32.from_nat(k0) : U32}, x, j, k0, hx_nc, eq), hxv, hb2)
  +hins : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 63, U32.from_nat(i), Re.Number(n, f), xl, xh, yl, yh)>> =
    (%ee_eq : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 63, _, Re.Number(n, f), xl, xh, yl, yh)>>; hins0)
  jump_one.step5.put(n, top, two, s, vs, acc_vs, cs, bank, f, wx, xl, xh, c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most,
    hk, s3, s125, hgs, hvs, hsp, hacc, hi2, hwords2, rwx, up, hins,
    Fr.room.can(m2, top, Nat.add(alt, i), xl, xh, hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc)))

def jump_one.step5(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Cd.Ref, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  +hx_nc: Ct.NonCell(x),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hx: Ct.RefHolds(x, n, wx, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.jump_one{}, x, Cd.Ref.any{}, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), f}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  JumpStep5(n, top, two, s, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +htop = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  jump_one.step5.woke(n, top, two, s, vs, acc_vs, cs, bank, f, x, wx, rest, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hfi, hx_nc, hi, r5, hwords, hx, hb,
    Hs.wake5(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, r5, nz, at))

def jump_two.step5.put2(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +m3: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3_2: Bl.Same3(m, m3), +s125_2: Ct.Same125(m, m3),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  +hi3: Sp.Inv(n, top, two, s, vs, cs, bank, m3),
  hwords3: St.Words(Nt.Wds.snoc(acc_vs, wx), n, m3, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  rwy: Re.Is(n, wy, yl, yh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  ins: S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 64, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Re.Number(n, f), xl, xh, yl, yh),
  +hp1_pl: {T.Puts(m2, 0, S.Place(U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Nt.Wd, acc_vs))), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>},
  can2: W.Can.two(m3, 0, St.At(Nat.add(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), 1n+List.length(&2, Nt.Wd, acc_vs))), yl, yh)) ->
  JumpStep5(n, top, two, s, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+m4, +hp2) = can2
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +place = Re.Number(n, f)
  +hr3 = Ct.inv.room(n, top, two, s, vs, cs, bank, m3, hi3)
  +eaddr2 : {U32.add(S.Place(U32.from_nat(alt), U32.from_nat(i)), 2) == St.At(Nat.add(alt, 1n+i)) : U32} =
    (%St.at.place(alt, i) : {U32.add(_, 2) == St.At(Nat.add(alt, 1n+i)) : U32};
     %Equal.sym(Nat, Nat.add(alt, 1n+i), 1n+Nat.add(alt, i), K.add.succ(alt, i)) : {U32.add(St.At(Nat.add(alt, i)), 2) == St.At(_) : U32};
     Ct.at.add2(Nat.add(alt, i)))
  +hp2_pl : {T.Puts(m3, 0, U32.add(S.Place(U32.from_nat(alt), U32.from_nat(i)), 2), yl, yh) == Some{m4} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(S.Place(U32.from_nat(alt), U32.from_nat(i)), 2), St.At(Nat.add(alt, 1n+i)), eaddr2) : {T.Puts(m3, 0, _, yl, yh) == Some{m4} : Maybe<&2, Mm.Buffers>}; hp2)
  +elen1 : {Nat.add(List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), alt) == Nat.add(alt, 1n+i) : Nat} =
    (%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), 1n+i, Ct.snoc.len(acc_vs, wx)) : {Nat.add(_, alt) == Nat.add(alt, 1n+i) : Nat}; K.add.comm(1n+i, alt))
  +hp2_snoc : W.Put(m3, 0, St.At(Nat.add(List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), alt)), yl, yh, m4) =
    (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), alt), Nat.add(alt, 1n+i), elen1) : W.Put(m3, 0, St.At(_), yl, yh, m4); hp2)
  +hf_k2 : {N.fits(31n, Nat.add(alt, 1n+i)) == True{} : Bool} = Fr.room.fits(m3, top, Nat.add(alt, 1n+i), hr3, Wr.alt.lt.end(sp, top, bank, 1n+i, hsp, hacc))
  +hf_k2c : {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), alt)) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), alt), Nat.add(alt, 1n+i), elen1) : {N.fits(31n, _) == True{} : Bool}; hf_k2)
  +hi4 = Wr.inv.put.alt(n, top, two, s, vs, cs, bank, m3, m4, 1n+i, yl, yh, hp2, hsp, hgs, hvs, hacc, hi3)
  +hwords4 = St.words.put.snoc(Nt.Wds.snoc(acc_vs, wx), m3, 0, yl, yh, m4, n, wy, alt, hp2_snoc, hf_k2c, rwy, hwords3)
  +s125_4 = Ct.same125.trans(m, m3, m4, s125_2, Ct.same125.put(m3, Nat.add(alt, 1n+i), yl, yh, m4, hp2, hf_k2, Ct.ge6.add.r(alt, 1n+i, Ct.alt.ge6(sp, top, bank))))
  +at4 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, m4, b, ts, gs, xs, qs, most, up,
    D.both(64, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), place, xl, xh, yl, yh, m2, False{}, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, U32.from_nat(i), xl, xh, U32.from_nat(alt), m2, m3, m4,
      ins, Ch.jump_two(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), place, xl, xh, yl, yh, m2), ({==}, {==}), hp1_pl, hp2_pl, Ct.add2.add1(S.Place(U32.from_nat(alt), U32.from_nat(i)))))
  (1n+k, (m4, (Li.le([k], [], Li.E.k{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), (hk,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m4, 3), Mm.Buffers.at(m3, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m3, 0, St.At(Nat.add(alt, 1n+i)), yl, yh, m4, hp2, {==}), s3_2),
     (s125_4,
      (Ct.inv.swap(n, top, two, s, vs, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, m4, hi4, hwords4),
       %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
         Aw.At(_, m4, U32.add(place, 1), U32.from_nat(Fr.Fp(sp, top, Bool.not(bank))), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs);
       %Ct.fp.swap(sp, top, bank) :
         Aw.At(Md.Step(Md.Steps(k, c, most), most), m4, U32.add(place, 1), U32.from_nat(_), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs);
       %Ct.alt.swap(sp, top, bank) :
         Aw.At(Md.Step(Md.Steps(k, c, most), most), m4, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(_), U32.from_nat(sp), two, acc, gs, xs, qs);
       at4)))))))

def jump_two.step5.put1(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s125: Ct.Same125(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  +hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  rwx: Re.Is(n, wx, xl, xh), rwy: Re.Is(n, wy, yl, yh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  ins: S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 64, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Re.Number(n, f), xl, xh, yl, yh),
  can1: W.Can.two(m2, 0, St.At(Nat.add(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), List.length(&2, Nt.Wd, acc_vs))), xl, xh)) ->
  JumpStep5(n, top, two, s, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+m3, +hp1) = can1
  +sp = List.length(&2, Fr.Saved, cs)
  +alt = Fr.Alt(sp, top, bank)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +hacc1 = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr2 = Ct.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hp1_pl : {T.Puts(m2, 0, S.Place(U32.from_nat(alt), U32.from_nat(i)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%St.at.place(alt, i) : {T.Puts(m2, 0, _, xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp1)
  +hp1_snoc : W.Put(m2, 0, St.At(Nat.add(i, alt)), xl, xh, m3) = (%K.add.comm(alt, i) : W.Put(m2, 0, St.At(_), xl, xh, m3); hp1)
  +hf_k1 : {N.fits(31n, Nat.add(alt, i)) == True{} : Bool} = Fr.room.fits(m2, top, Nat.add(alt, i), hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc1))
  +hf_k1c : {N.fits(31n, Nat.add(i, alt)) == True{} : Bool} = (%K.add.comm(alt, i) : {N.fits(31n, _) == True{} : Bool}; hf_k1)
  +hi3 = Wr.inv.put.alt(n, top, two, s, vs, cs, bank, m2, m3, i, xl, xh, hp1, hsp, hgs, hvs, hacc1, hi2)
  +hwords3 = St.words.put.snoc(acc_vs, m2, 0, xl, xh, m3, n, wx, alt, hp1_snoc, hf_k1c, rwx, hwords2)
  +s3_2 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m2, 0, St.At(Nat.add(alt, i)), xl, xh, m3, hp1, {==}), s3)
  +s125_2 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(alt, i), xl, xh, m3, hp1, hf_k1, Ct.ge6.add.r(alt, i, Ct.alt.ge6(sp, top, bank))))
  +hr3 = Ct.inv.room(n, top, two, s, vs, cs, bank, m3, hi3)
  jump_two.step5.put2(n, top, two, s, vs, acc_vs, cs, bank, f, wx, wy, xl, xh, yl, yh, c, k, m, m2, m3, pc, acc, left, b, ts, gs, xs, qs, most,
    hk, s3_2, s125_2, hgs, hvs, hsp, hacc, hi3, hwords3, rwy, up, ins, hp1_pl,
    Fr.room.can(m3, top, Nat.add(alt, 1n+i), yl, yh, hr3, Wr.alt.lt.end(sp, top, bank, 1n+i, hsp, hacc)))

def jump_two.step5.woke(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Cd.Ref, +y: Cd.Ref, +wx: Nt.Wd, +wy: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  +hx_nc: Ct.NonCell(x), +hy_nc: Ct.NonCell(y),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hx: Ct.RefHolds(x, n, wx, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hy: Ct.RefHolds(y, n, wy, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.jump_two{}, x, y, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), f}, rest}, n, m, pc, kc),
  wk: Hs.Woke5(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs, most)) ->
  JumpStep5(n, top, two, s, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+xl, (+xh, (rwx, hxv0))) = hx
  (+yl, (+yh, (rwy, hyv0))) = hy
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, (r5_2, up)))))))))) = wk
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +s125 = Ct.same125.low(ws, m, m2, lw, r5.eq.low(m, m2, r5, r5_2))
  +hacc_le = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hacc1 = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr = Ct.inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +hr2 = Ct.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, alt, lw, Ct.alt.ge6(sp, top, bank), Ct.alt.fits(m, sp, top, bank, acc_vs, hr, hsp, hacc_le), hwords)
  +hxv = Ct.ref.val.low(x, ws, n, xl, xh, m, m2, fp, lw, hxv0)
  +hyv = Ct.ref.val.low(y, ws, n, yl, yh, m, m2, fp, lw, hyv0)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.jump_two{}, x, y, U32.from_nat(i), f}, rest}, n, m, m2, pc, kc, s3, hb)
  +ins = Ct.block.ins.xy.nc(Ma.Op.jump_two{}, x, y, U32.from_nat(i), f, rest, n, m2, pc, kc, fp, xl, xh, yl, yh, hx_nc, hy_nc, Ct.fits20.from_nat(i, hfi), hxv, hyv, hb2)
  jump_two.step5.put1(n, top, two, s, vs, acc_vs, cs, bank, f, wx, wy, xl, xh, yl, yh, c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most,
    hk, s3, s125, hgs, hvs, hsp, hacc, hi2, hwords2, rwx, rwy, up, ins,
    Fr.room.can(m2, top, Nat.add(alt, i), xl, xh, hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc1)))

def jump_two.step5(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Cd.Ref, +y: Cd.Ref, +wx: Nt.Wd, +wy: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  +hx_nc: Ct.NonCell(x), +hy_nc: Ct.NonCell(y),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hx: Ct.RefHolds(x, n, wx, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hy: Ct.RefHolds(y, n, wy, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.jump_two{}, x, y, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), f}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  JumpStep5(n, top, two, s, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +htop = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  jump_two.step5.woke(n, top, two, s, vs, acc_vs, cs, bank, f, x, y, wx, wy, rest, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hfi, hx_nc, hy_nc, hi, r5, hwords, hx, hy, hb,
    Hs.wake5(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, r5, nz, at))

# 4b.4 goto.step5 (65) and goto_one.step5 (66)
def goto.step5.exec(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +gh: U32, +arity: U32, +ee: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s125: Ct.Same125(m, m2),
  hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hat2: F.At(m2, 3, place, arity),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 65, ee, arity, place, gh, yl, yh)>>) ->
  JumpStep5(n, top, two, s, acc_vs, cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+yl, (+yh, ins)) = hins
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +at2 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, m2, b, ts, gs, xs, qs, most, up,
    D.none(65, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, arity, place, gh, yl, yh, m2, False{}, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, ee, yl, yh, U32.from_nat(alt), m2,
      ins, Ch.goto(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, arity, place, gh, yl, yh, m2, hat2), ({==}, {==})))
  (1n+k, (m2, (Li.le([k], [], Li.E.k{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), (hk, (s3, (s125, (Ct.inv.swap(n, top, two, s, vs, acc_vs, cs, bank, m2, hi2, hwords2),
    %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
      Aw.At(_, m2, U32.add(place, 1), U32.from_nat(Fr.Fp(sp, top, Bool.not(bank))), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs);
    %Ct.fp.swap(sp, top, bank) :
      Aw.At(Md.Step(Md.Steps(k, c, most), most), m2, U32.add(place, 1), U32.from_nat(_), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs);
    %Ct.alt.swap(sp, top, bank) :
      Aw.At(Md.Step(Md.Steps(k, c, most), most), m2, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(_), U32.from_nat(sp), two, acc, gs, xs, qs);
    at2)))))))

def goto.step5.woke(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hg: Ct.RefVal(g, n, place, gh, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hat: F.At(m, 3, place, arity),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto{}, g, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  wk: Hs.Woke5(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs, most)) ->
  JumpStep5(n, top, two, s, acc_vs, cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, (r5_2, up)))))))))) = wk
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +s125 = Ct.same125.low(ws, m, m2, lw, r5.eq.low(m, m2, r5, r5_2))
  +hr = Ct.inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, alt, lw, Ct.alt.ge6(sp, top, bank), Ct.alt.fits(m, sp, top, bank, acc_vs, hr, hsp, hacc), hwords)
  +hg2 = Ct.ref.val.low(g, ws, n, place, gh, m, m2, fp, lw, hg)
  +hat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, place), Me.Read(m, 3, place), Some{arity}, Bl.same3.read(m, m2, place, s3), hat)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.goto{}, g, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, rest}, n, m, m2, pc, kc, s3, hb)
  +at = U32.sub(kc, pc)
  +ee_eq = Ct.u32.zero.or(De.Mode.e(Cd.Ref.mode(g, at)))
  +he0 : {N.fits(20n, U32.to_nat(U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), De.Mode.e(Cd.Ref.mode(g, at)), ee_eq) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}; Ct.cell.fits20(g, at, n, place, gh, m2, fp, hg2))
  +hins0 = Ct.block.ins.x(Ma.Op.goto{}, g, 0, Cd.Word32.k{arity}, rest, n, m2, pc, kc, fp, place, gh, he0,
    +j => +k0 => eq => Equal.trans(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), De.Mode.e(Cd.Ref.mode(g, at)), U32.from_nat(k0), ee_eq, Equal.cong(Cd.Ref, U32, r => De.Mode.e(Cd.Ref.mode(r, at)), g, Cd.Ref.cell{j, k0}, eq)),
    hg2, hb2)
  +en = Ct.number.k(n, arity)
  +hins : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 65, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), arity, place, gh, yl, yh)>> =
    (%en : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 65, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), _, place, gh, yl, yh)>>; hins0)
  goto.step5.exec(n, top, two, s, vs, acc_vs, cs, bank, place, gh, arity, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most, hk, s3, s125, hi2, hwords2, hat2, up, hins)

def goto.step5(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hg: Ct.RefVal(g, n, place, gh, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hat: F.At(m, 3, place, arity),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto{}, g, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  JumpStep5(n, top, two, s, acc_vs, cs, bank, place, c, m, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  goto.step5.woke(n, top, two, s, vs, acc_vs, cs, bank, g, place, gh, arity, rest, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hacc, hsp, hi, r5, hwords, hg, hat, hb,
    Hs.wake5(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, r5, nz, at))

def goto_one.step5.put(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +gh: U32, +arity: U32, +wy: Nt.Wd, +yl: U32, +yh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s125: Ct.Same125(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  rwy: Re.Is(n, wy, yl, yh),
  hat2: F.At(m2, 3, place, arity),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  ins: S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 66, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), arity, place, gh, yl, yh),
  can: W.Can.two(m2, 0, St.At(Nat.add(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), List.length(&2, Nt.Wd, acc_vs))), yl, yh)) ->
  JumpStep5(n, top, two, s, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+m3, +hp) = can
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +hr2 = Ct.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hp_pl : {T.Puts(m2, 0, S.Place(U32.from_nat(alt), U32.from_nat(i)), yl, yh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%St.at.place(alt, i) : {T.Puts(m2, 0, _, yl, yh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
  +hp_snoc : W.Put(m2, 0, St.At(Nat.add(i, alt)), yl, yh, m3) = (%K.add.comm(alt, i) : W.Put(m2, 0, St.At(_), yl, yh, m3); hp)
  +hf_k : {N.fits(31n, Nat.add(alt, i)) == True{} : Bool} = Fr.room.fits(m2, top, Nat.add(alt, i), hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc))
  +hf_kc : {N.fits(31n, Nat.add(i, alt)) == True{} : Bool} = (%K.add.comm(alt, i) : {N.fits(31n, _) == True{} : Bool}; hf_k)
  +hi3 = Wr.inv.put.alt(n, top, two, s, vs, cs, bank, m2, m3, i, yl, yh, hp, hsp, hgs, hvs, hacc, hi2)
  +hwords3 = St.words.put.snoc(acc_vs, m2, 0, yl, yh, m3, n, wy, alt, hp_snoc, hf_kc, rwy, hwords2)
  +s125_3 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(alt, i), yl, yh, m3, hp, hf_k, Ct.ge6.add.r(alt, i, Ct.alt.ge6(sp, top, bank))))
  +at3 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, m3, b, ts, gs, xs, qs, most, up,
    D.one(66, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), arity, place, gh, yl, yh, m2, False{}, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(fp), U32.from_nat(sp), acc, U32.from_nat(i), yl, yh, U32.from_nat(alt), m2, m3,
      ins, Ch.goto_one(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), arity, place, gh, yl, yh, m2, hat2), ({==}, {==}), hp_pl))
  (1n+k, (m3, (Li.le([k], [], Li.E.k{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), (hk,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m2, 0, St.At(Nat.add(alt, i)), yl, yh, m3, hp, {==}), s3),
     (s125_3,
      (Ct.inv.swap(n, top, two, s, vs, Nt.Wds.snoc(acc_vs, wy), cs, bank, m3, hi3, hwords3),
       %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
         Aw.At(_, m3, U32.add(place, 1), U32.from_nat(Fr.Fp(sp, top, Bool.not(bank))), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs);
       %Ct.fp.swap(sp, top, bank) :
         Aw.At(Md.Step(Md.Steps(k, c, most), most), m3, U32.add(place, 1), U32.from_nat(_), U32.from_nat(Fr.Alt(sp, top, Bool.not(bank))), U32.from_nat(sp), two, acc, gs, xs, qs);
       %Ct.alt.swap(sp, top, bank) :
         Aw.At(Md.Step(Md.Steps(k, c, most), most), m3, U32.add(place, 1), U32.from_nat(alt), U32.from_nat(_), U32.from_nat(sp), two, acc, gs, xs, qs);
       at3)))))))

def goto_one.step5.woke(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Cd.Ref, +y: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +wy: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  +hg_nc: Ct.NonCell(g), +hy_nc: Ct.NonCell(y),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hg: Ct.RefVal(g, n, place, gh, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hy: Ct.RefHolds(y, n, wy, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hat: F.At(m, 3, place, arity),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  wk: Hs.Woke5(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs, most)) ->
  JumpStep5(n, top, two, s, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+yl, (+yh, (rwy, hyv0))) = hy
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, (r5_2, up)))))))))) = wk
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +s125 = Ct.same125.low(ws, m, m2, lw, r5.eq.low(m, m2, r5, r5_2))
  +hacc_le = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr = Ct.inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +hr2 = Ct.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, alt, lw, Ct.alt.ge6(sp, top, bank), Ct.alt.fits(m, sp, top, bank, acc_vs, hr, hsp, hacc_le), hwords)
  +hg2 = Ct.ref.val.low(g, ws, n, place, gh, m, m2, fp, lw, hg)
  +hyv = Ct.ref.val.low(y, ws, n, yl, yh, m, m2, fp, lw, hyv0)
  +hat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, place), Me.Read(m, 3, place), Some{arity}, Bl.same3.read(m, m2, place, s3), hat)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}}, rest}, n, m, m2, pc, kc, s3, hb)
  +ins0 = Ct.block.ins.xy.nc(Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}, rest, n, m2, pc, kc, fp, place, gh, yl, yh, hg_nc, hy_nc, Ct.fits20.from_nat(i, hfi), hg2, hyv, hb2)
  +en = Ct.number.k(n, arity)
  +ins : S.Ins(m2, pc, U32.from_nat(fp), 66, U32.from_nat(i), arity, place, gh, yl, yh) =
    (%en : S.Ins(m2, pc, U32.from_nat(fp), 66, U32.from_nat(i), _, place, gh, yl, yh); ins0)
  goto_one.step5.put(n, top, two, s, vs, acc_vs, cs, bank, place, gh, arity, wy, yl, yh, c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most,
    hk, s3, s125, hgs, hvs, hsp, hacc, hi2, hwords2, rwy, hat2, up, ins,
    Fr.room.can(m2, top, Nat.add(alt, i), yl, yh, hr2, Wr.alt.lt.end(sp, top, bank, i, hsp, hacc)))

def goto_one.step5(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Cd.Ref, +y: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +wy: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  +hg_nc: Ct.NonCell(g), +hy_nc: Ct.NonCell(y),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hg: Ct.RefVal(g, n, place, gh, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hy: Ct.RefHolds(y, n, wy, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hat: F.At(m, 3, place, arity),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  JumpStep5(n, top, two, s, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, c, m, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +htop = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  goto_one.step5.woke(n, top, two, s, vs, acc_vs, cs, bank, g, y, place, gh, arity, wy, rest, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hsp, hacc, hfi, hg_nc, hy_nc, hi, r5, hwords, hg, hy, hat, hb,
    Hs.wake5(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, r5, nz, at))

# 4b.5 call_arg.step5 (53), call_arg_two.step5 (54), call.step5 (67), call_one.step5 (68)
def call.step5.exec(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +fh: U32, +d: Nat, +ee: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s125: Ct.Same125(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hi2: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  hdat2: F.At(m2, 3, U32.add(pc, 3), U32.from_nat(d)),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh =>
    S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 67, ee, U32.from_nat(d), xl, xh, place, fh)>>,
  can: W.Can.two(m2, 0, St.At(Nat.add(32n, List.length(&2, Fr.Saved, cs))), pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)))) ->
  CallStep5(n, top, s, vs, acc_vs, cs, bank, place, d, c, m, pc, acc, gs, xs, qs, most):
  (+xl, (+xh, ins)) = hins
  (+m3, +hp) = can
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hr2 = Ct.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +htopf = Ct.room.fits.top(m2, top, hr2)
  +ebase = Ct.call.base.eq(sp, top, hsp1)
  +ealt = Ct.call.alt.eq(sp, top, hsp1, htopf)
  +esp = Ct.u32.add1.succ(sp)
  +hp_save : {T.Puts(m2, 0, U32.add(O.Left(U32.from_nat(sp), 1n), 64), pc, U32.from_nat(fp)) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(O.Left(U32.from_nat(sp), 1n), 64), St.At(Nat.add(32n, sp)), Ct.call.save.addr(sp)) :
      {T.Puts(m2, 0, _, pc, U32.from_nat(fp)) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
  +s3_23 = Bl.same3.put(m2, 0, St.At(Nat.add(32n, sp)), pc, U32.from_nat(fp), m3, hp, {==})
  +s125_3 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(32n, sp), pc, U32.from_nat(fp), m3, hp, save.fits31(sp, hsp1), save.ge6(sp)))
  +at3 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2,
    U32.add(place, 1), U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), U32.add(U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), O.Right(two, 1n)), U32.add(U32.from_nat(sp), 1), acc, m3, b, ts, gs, xs, qs, most, up,
    D.none(67, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, U32.from_nat(d), xl, xh, place, fh, m2, False{},
      U32.add(place, 1), U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), U32.add(U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), O.Right(two, 1n)), U32.add(U32.from_nat(sp), 1), acc, ee, xl, xh, U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), m3,
      ins, Ch.call(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, U32.from_nat(d), xl, xh, place, fh, m2, m3, hp_save), ({==}, {==})))
  (1n+k, (m3, (Li.le([k], [], Li.E.k{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), (hk,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_23, s3),
     (s125_3,
      (Equal.trans(Maybe<&2, U32>, Me.Read(m3, 3, U32.add(pc, 3)), Me.Read(m2, 3, U32.add(pc, 3)), Some{U32.from_nat(d)}, Bl.same3.read(m2, m3, U32.add(pc, 3), s3_23), hdat2),
       (Ct.inv.enter.call(n, top, s, vs, acc_vs, cs, bank, pc, m2, m3, hp, hsp, hgs, hvs, hacc, hi2, hwords2),
        %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
          Aw.At(_, m3, U32.add(place, 1), U32.from_nat(Fr.Fp(1n+sp, top, False{})), U32.from_nat(Fr.Alt(1n+sp, top, False{})), U32.from_nat(1n+sp), two, acc, gs, xs, qs);
        %ebase : Aw.At(Md.Step(Md.Steps(k, c, most), most), m3, U32.add(place, 1), _, U32.from_nat(Fr.Alt(1n+sp, top, False{})), U32.from_nat(1n+sp), two, acc, gs, xs, qs);
        %ealt : Aw.At(Md.Step(Md.Steps(k, c, most), most), m3, U32.add(place, 1), U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), _, U32.from_nat(1n+sp), two, acc, gs, xs, qs);
        %esp : Aw.At(Md.Step(Md.Steps(k, c, most), most), m3, U32.add(place, 1), U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), U32.add(U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two)), O.Right(two, 1n)), _, two, acc, gs, xs, qs);
        at3))))))))

def call.step5.woke(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Ref, +place: U32, +fh: U32, +d: Nat, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hf_nc: Ct.NonCell(f),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m), r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  hf: Ct.RefVal(f, n, place, fh, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.call{}, Cd.Ref.any{}, f, 0, Cd.Word32.k{U32.from_nat(d)}}, rest}, n, m, pc, kc),
  wk: Hs.Woke5(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most)) ->
  CallStep5(n, top, s, vs, acc_vs, cs, bank, place, d, c, m, pc, acc, gs, xs, qs, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, (r5_2, up)))))))))) = wk
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +nb = Fr.Base(1n+sp, top)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +s125 = Ct.same125.low(ws, m, m2, lw, r5.eq.low(m, m2, r5, r5_2))
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hr = Ct.inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp1, calm2, hi)
  +hr2 = Ct.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, nb, lw, Ct.next.ge6(sp, top), Ct.next.fits(m, sp, top, acc_vs, hr, hsp, hacc), hwords)
  +hf2 = Ct.ref.val.low(f, ws, n, place, fh, m, m2, fp, lw, hf)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.call{}, Cd.Ref.any{}, f, 0, Cd.Word32.k{U32.from_nat(d)}}, rest}, n, m, m2, pc, kc, s3, hb)
  +en = Ct.number.k(n, U32.from_nat(d))
  +hdat2 : F.At(m2, 3, U32.add(pc, 3), U32.from_nat(d)) =
    (%en : F.At(m2, 3, U32.add(pc, 3), _); Ct.block.d.at(Ma.Op.call{}, Cd.Ref.any{}, f, 0, Cd.Word32.k{U32.from_nat(d)}, rest, n, m2, pc, kc, hb2))
  +hins0 = Ct.block.ins.y(Ma.Op.call{}, f, 0, Cd.Word32.k{U32.from_nat(d)}, rest, n, m2, pc, kc, fp, place, fh, hf_nc, {==}, hf2, hb2)
  +hins : Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => S.Ins(m2, pc, U32.from_nat(fp), 67, 0, U32.from_nat(d), xl, xh, place, fh)>> =
    (%en : Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => S.Ins(m2, pc, U32.from_nat(fp), 67, 0, _, xl, xh, place, fh)>>; hins0)
  call.step5.exec(n, top, s, vs, acc_vs, cs, bank, place, fh, d, 0, c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most,
    hk, s3, s125, hgs, hvs, hacc, hsp, hi2, hwords2, hdat2, up, hins,
    Fr.room.can(m2, top, Nat.add(32n, sp), pc, U32.from_nat(fp), hr2, Ct.save.lt.end(sp, top, hsp1)))

def call.step5(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Ref, +place: U32, +fh: U32, +d: Nat, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hf_nc: Ct.NonCell(f),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  hf: Ct.RefVal(f, n, place, fh, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.call{}, Cd.Ref.any{}, f, 0, Cd.Word32.k{U32.from_nat(d)}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  CallStep5(n, top, s, vs, acc_vs, cs, bank, place, d, c, m, pc, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp1, htop)
  call.step5.woke(n, top, s, vs, acc_vs, cs, bank, f, place, fh, d, rest, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hacc, hsp, hf_nc, hi, r5, hwords, hf, hb,
    Hs.wake5(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most, calm, r5, nz, at))

def call_one.step5.put2(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +fh: U32, +d: Nat, +wx: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +m3: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3_2: Bl.Same3(m, m3), +s125_2: Ct.Same125(m, m3),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hi3: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, acc_vs, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, m3),
  hdat3: F.At(m3, 3, U32.add(pc, 3), U32.from_nat(d)),
  rwx: Re.Is(n, wx, xl, xh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, b, Md.Rest{ts, gs, xs, qs}),
  ins: S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 68, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), U32.from_nat(d), xl, xh, place, fh),
  +hp_save: {T.Puts(m2, 0, U32.add(O.Left(U32.from_nat(List.length(&2, Fr.Saved, cs)), 1n), 64), pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))) == Some{m3} : Maybe<&2, Mm.Buffers>},
  can2: W.Can.two(m3, 0, St.At(Nat.add(Fr.Base(1n+List.length(&2, Fr.Saved, cs), top), List.length(&2, Nt.Wd, acc_vs))), xl, xh)) ->
  CallStep5(n, top, s, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, place, d, c, m, pc, acc, gs, xs, qs, most):
  (+m4, +hp2) = can2
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +nb = Fr.Base(1n+sp, top)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hr3 = Ct.inv.room(n, top, two, s, acc_vs, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, m3, hi3)
  +htopf = Ct.room.fits.top(m3, top, hr3)
  +ebase = Ct.call.base.eq(sp, top, hsp1)
  +ealt = Ct.call.alt.eq(sp, top, hsp1, htopf)
  +esp = Ct.u32.add1.succ(sp)
  +to_u32 = U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), two))
  +hp2_pl : {T.Puts(m3, 0, S.Place(to_u32, U32.from_nat(i)), xl, xh) == Some{m4} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, to_u32, U32.from_nat(nb), ebase) : {T.Puts(m3, 0, S.Place(_, U32.from_nat(i)), xl, xh) == Some{m4} : Maybe<&2, Mm.Buffers>};
     %St.at.place(nb, i) : {T.Puts(m3, 0, _, xl, xh) == Some{m4} : Maybe<&2, Mm.Buffers>}; hp2)
  +hp2_snoc : W.Put(m3, 0, St.At(Nat.add(i, nb)), xl, xh, m4) = (%K.add.comm(nb, i) : W.Put(m3, 0, St.At(_), xl, xh, m4); hp2)
  +hf_k2 : {N.fits(31n, Nat.add(nb, i)) == True{} : Bool} = Fr.room.fits(m3, top, Nat.add(nb, i), hr3, Fr.local.lt.end(1n+sp, top, False{}, i, hsp, hacc))
  +s3_34 = Bl.same3.put(m3, 0, St.At(Nat.add(nb, i)), xl, xh, m4, hp2, {==})
  +s125_4 = Ct.same125.trans(m, m3, m4, s125_2, Ct.same125.put(m3, Nat.add(nb, i), xl, xh, m4, hp2, hf_k2, Ct.ge6.add.r(nb, i, Ct.next.ge6(sp, top))))
  +at4 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2,
    U32.add(place, 1), to_u32, U32.add(to_u32, O.Right(two, 1n)), U32.add(U32.from_nat(sp), 1), acc, m4, b, ts, gs, xs, qs, most, up,
    D.one(68, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), U32.from_nat(d), xl, xh, place, fh, m2, False{},
      U32.add(place, 1), to_u32, U32.add(to_u32, O.Right(two, 1n)), U32.add(U32.from_nat(sp), 1), acc, U32.from_nat(i), xl, xh, to_u32, m3, m4,
      ins, Ch.call_one(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), U32.from_nat(d), xl, xh, place, fh, m2, m3, hp_save), ({==}, {==}), hp2_pl))
  (1n+k, (m4, (Li.le([k], [], Li.E.k{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), (hk,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m4, 3), Mm.Buffers.at(m3, 3), Mm.Buffers.at(m, 3), s3_34, s3_2),
     (s125_4,
      (Equal.trans(Maybe<&2, U32>, Me.Read(m4, 3, U32.add(pc, 3)), Me.Read(m3, 3, U32.add(pc, 3)), Some{U32.from_nat(d)}, Bl.same3.read(m3, m4, U32.add(pc, 3), s3_34), hdat3),
       (Sp.inv.put.snoc(n, top, two, s, acc_vs, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, wx, xl, xh, m3, m4, hgs, hacc, hsp, hp2_snoc, rwx, hi3),
        %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
          Aw.At(_, m4, U32.add(place, 1), U32.from_nat(Fr.Fp(1n+sp, top, False{})), U32.from_nat(Fr.Alt(1n+sp, top, False{})), U32.from_nat(1n+sp), two, acc, gs, xs, qs);
        %ebase : Aw.At(Md.Step(Md.Steps(k, c, most), most), m4, U32.add(place, 1), _, U32.from_nat(Fr.Alt(1n+sp, top, False{})), U32.from_nat(1n+sp), two, acc, gs, xs, qs);
        %ealt : Aw.At(Md.Step(Md.Steps(k, c, most), most), m4, U32.add(place, 1), to_u32, _, U32.from_nat(1n+sp), two, acc, gs, xs, qs);
        %esp : Aw.At(Md.Step(Md.Steps(k, c, most), most), m4, U32.add(place, 1), to_u32, U32.add(to_u32, O.Right(two, 1n)), _, two, acc, gs, xs, qs);
        at4))))))))

def call_one.step5.put1(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +fh: U32, +d: Nat, +wx: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s125: Ct.Same125(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hi2: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  hdat2: F.At(m2, 3, U32.add(pc, 3), U32.from_nat(d)),
  rwx: Re.Is(n, wx, xl, xh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, b, Md.Rest{ts, gs, xs, qs}),
  ins: S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 68, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), U32.from_nat(d), xl, xh, place, fh),
  can1: W.Can.two(m2, 0, St.At(Nat.add(32n, List.length(&2, Fr.Saved, cs))), pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)))) ->
  CallStep5(n, top, s, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, place, d, c, m, pc, acc, gs, xs, qs, most):
  (+m3, +hp1) = can1
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +nb = Fr.Base(1n+sp, top)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hacc_le = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hi3 = Ct.inv.enter.call(n, top, s, vs, acc_vs, cs, bank, pc, m2, m3, hp1, hsp, hgs, hvs, hacc_le, hi2, hwords2)
  +hr3 = Ct.inv.room(n, top, two, s, acc_vs, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, m3, hi3)
  +s3_23 = Bl.same3.put(m2, 0, St.At(Nat.add(32n, sp)), pc, U32.from_nat(fp), m3, hp1, {==})
  +s3_2 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_23, s3)
  +s125_2 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(32n, sp), pc, U32.from_nat(fp), m3, hp1, save.fits31(sp, hsp1), save.ge6(sp)))
  +hdat3 = Equal.trans(Maybe<&2, U32>, Me.Read(m3, 3, U32.add(pc, 3)), Me.Read(m2, 3, U32.add(pc, 3)), Some{U32.from_nat(d)}, Bl.same3.read(m2, m3, U32.add(pc, 3), s3_23), hdat2)
  +hp_save : {T.Puts(m2, 0, U32.add(O.Left(U32.from_nat(sp), 1n), 64), pc, U32.from_nat(fp)) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(O.Left(U32.from_nat(sp), 1n), 64), St.At(Nat.add(32n, sp)), Ct.call.save.addr(sp)) :
      {T.Puts(m2, 0, _, pc, U32.from_nat(fp)) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp1)
  call_one.step5.put2(n, top, s, vs, acc_vs, cs, bank, place, fh, d, wx, xl, xh, c, k, m, m2, m3, pc, acc, left, b, ts, gs, xs, qs, most,
    hk, s3_2, s125_2, hgs, hacc, hsp, hi3, hdat3, rwx, up, ins, hp_save,
    Fr.room.can(m3, top, Nat.add(nb, i), xl, xh, hr3, Fr.local.lt.end(1n+sp, top, False{}, i, hsp, hacc)))

def call_one.step5.woke(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +f: Cd.Ref, +place: U32, +fh: U32, +d: Nat, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  +hx_nc: Ct.NonCell(x), +hf_nc: Ct.NonCell(f),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m), r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  hx: Ct.RefHolds(x, n, wx, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hf: Ct.RefVal(f, n, place, fh, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.call_one{}, x, f, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Cd.Word32.k{U32.from_nat(d)}}, rest}, n, m, pc, kc),
  wk: Hs.Woke5(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most)) ->
  CallStep5(n, top, s, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, place, d, c, m, pc, acc, gs, xs, qs, most):
  (+xl, (+xh, (rwx, hxv0))) = hx
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, (r5_2, up)))))))))) = wk
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +nb = Fr.Base(1n+sp, top)
  +i = List.length(&2, Nt.Wd, acc_vs)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +s125 = Ct.same125.low(ws, m, m2, lw, r5.eq.low(m, m2, r5, r5_2))
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hacc_le = Li.le([i, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hr = Ct.inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp1, calm2, hi)
  +hr2 = Ct.inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +hwords2 = St.words.low.ctl(acc_vs, ws, n, m, m2, nb, lw, Ct.next.ge6(sp, top), Ct.next.fits(m, sp, top, acc_vs, hr, hsp, hacc_le), hwords)
  +hxv = Ct.ref.val.low(x, ws, n, xl, xh, m, m2, fp, lw, hxv0)
  +hf2 = Ct.ref.val.low(f, ws, n, place, fh, m, m2, fp, lw, hf)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.call_one{}, x, f, U32.from_nat(i), Cd.Word32.k{U32.from_nat(d)}}, rest}, n, m, m2, pc, kc, s3, hb)
  +en = Ct.number.k(n, U32.from_nat(d))
  +hdat2 : F.At(m2, 3, U32.add(pc, 3), U32.from_nat(d)) =
    (%en : F.At(m2, 3, U32.add(pc, 3), _); Ct.block.d.at(Ma.Op.call_one{}, x, f, U32.from_nat(i), Cd.Word32.k{U32.from_nat(d)}, rest, n, m2, pc, kc, hb2))
  +ins0 = Ct.block.ins.xy.nc(Ma.Op.call_one{}, x, f, U32.from_nat(i), Cd.Word32.k{U32.from_nat(d)}, rest, n, m2, pc, kc, fp, xl, xh, place, fh, hx_nc, hf_nc, Ct.fits20.from_nat(i, hfi), hxv, hf2, hb2)
  +ins : S.Ins(m2, pc, U32.from_nat(fp), 68, U32.from_nat(i), U32.from_nat(d), xl, xh, place, fh) =
    (%en : S.Ins(m2, pc, U32.from_nat(fp), 68, U32.from_nat(i), _, xl, xh, place, fh); ins0)
  call_one.step5.put1(n, top, s, vs, acc_vs, cs, bank, place, fh, d, wx, xl, xh, c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most,
    hk, s3, s125, hgs, hvs, hacc, hsp, hi2, hwords2, hdat2, rwx, up, ins,
    Fr.room.can(m2, top, Nat.add(32n, sp), pc, U32.from_nat(fp), hr2, Ct.save.lt.end(sp, top, hsp1)))

def call_one.step5(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +f: Cd.Ref, +place: U32, +fh: U32, +d: Nat, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  +hx_nc: Ct.NonCell(x), +hf_nc: Ct.NonCell(f),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  hx: Ct.RefHolds(x, n, wx, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hf: Ct.RefVal(f, n, place, fh, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.call_one{}, x, f, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Cd.Word32.k{U32.from_nat(d)}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  CallStep5(n, top, s, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, place, d, c, m, pc, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +htop = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp1, htop)
  call_one.step5.woke(n, top, s, vs, acc_vs, cs, bank, x, f, place, fh, d, wx, rest, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hacc, hsp, hfi, hx_nc, hf_nc, hi, r5, hwords, hx, hf, hb,
    Hs.wake5(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most, calm, r5, nz, at))

# 4b.6 return.step5 (69)
def return.step5.put(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +d2: Nat, +wx: Nt.Wd, +xl: U32, +xh: U32, +ee: U32, +d0: Cd.Word32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s125: Ct.Same125(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hd2: Li.Le(1n+d2, top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  hi2: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m2),
  hdat2: F.At(m2, 3, U32.add(pc2, 3), U32.from_nat(d2)),
  rwx: Re.Is(n, wx, xl, xh),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m2, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), 69, ee, Re.Number(n, d0), xl, xh, yl, yh)>>,
  can: W.Can.two(m2, 0, St.At(Nat.add(Fr.Fp(List.length(&2, Fr.Saved, rest_cs), top, bank2), d2)), xl, xh)) ->
  RetStep5(n, top, s, Nt.Wds.set(vs2, d2, wx), rest_cs, bank2, pc2, c, m, acc, gs, xs, qs, most):
  (calm2, (+hr2, (his2, (_, ((+hvs2_le, (+hh_save, hwords_vs2)), hcalls_rest))))) = hi2
  (+yl, (+yh, ins)) = hins
  (+m3, +hp) = can
  +sp_prev = List.length(&2, Fr.Saved, rest_cs)
  +sp : Nat = 1n+sp_prev
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +fp2 = Fr.Fp(sp_prev, top, bank2)
  +alt2 = Fr.Alt(sp_prev, top, bank2)
  +hg_at = K.p2.fst({Me.Read(m2, 0, St.At(Nat.add(32n, sp_prev))) == Some{pc2} : Maybe<&2, U32>}, {Me.Read(m2, 0, U32.add(St.At(Nat.add(32n, sp_prev)), 1)) == Some{U32.from_nat(fp2)} : Maybe<&2, U32>}, hh_save)
  +hq_at = K.p2.snd({Me.Read(m2, 0, St.At(Nat.add(32n, sp_prev))) == Some{pc2} : Maybe<&2, U32>}, {Me.Read(m2, 0, U32.add(St.At(Nat.add(32n, sp_prev)), 1)) == Some{U32.from_nat(fp2)} : Maybe<&2, U32>}, hh_save)
  +hsp1 = Li.le([sp_prev], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hspf = N.fits.le(32n, sp_prev, 16n, Li.le([sp_prev], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.v{0n}, Li.E.k{16n}, (hsp, Unit{}), {==}), {==})
  +htopf = Ct.room.fits.top(m2, top, hr2)
  +esub = Ct.u32.sub1.succ(sp_prev)
  +eaddr : {U32.add(O.Left(U32.sub(U32.from_nat(sp), 1), 1n), 64) == St.At(Nat.add(32n, sp_prev)) : U32} =
    (%Equal.sym(U32, U32.sub(U32.from_nat(sp), 1), U32.from_nat(sp_prev), esub) : {U32.add(O.Left(_, 1n), 64) == St.At(Nat.add(32n, sp_prev)) : U32}; Ct.call.save.addr(sp_prev))
  +hg_ret : F.At(m2, 0, U32.add(O.Left(U32.sub(U32.from_nat(sp), 1), 1n), 64), pc2) =
    (%Equal.sym(U32, U32.add(O.Left(U32.sub(U32.from_nat(sp), 1), 1n), 64), St.At(Nat.add(32n, sp_prev)), eaddr) : F.At(m2, 0, _, pc2); hg_at)
  +hq_ret : F.At(m2, 0, U32.add(U32.add(O.Left(U32.sub(U32.from_nat(sp), 1), 1n), 64), 1), U32.from_nat(fp2)) =
    (%Equal.sym(U32, U32.add(O.Left(U32.sub(U32.from_nat(sp), 1), 1n), 64), St.At(Nat.add(32n, sp_prev)), eaddr) : F.At(m2, 0, U32.add(_, 1), U32.from_nat(fp2)); hq_at)
  +ealt2 : {U32.sub(U32.add(O.Left(U32.add(64, U32.mul(U32.sub(U32.from_nat(sp), 1), two)), 1n), O.Right(two, 1n)), U32.from_nat(fp2)) == U32.from_nat(alt2) : U32} =
    (%Equal.sym(U32, U32.sub(U32.from_nat(sp), 1), U32.from_nat(sp_prev), esub) :
      {U32.sub(U32.add(O.Left(U32.add(64, U32.mul(_, two)), 1n), O.Right(two, 1n)), U32.from_nat(fp2)) == U32.from_nat(alt2) : U32};
     Wr.return.alt(sp_prev, top, bank2, hspf, htopf))
  +hp_pl : {T.Puts(m2, 0, S.Place(U32.from_nat(fp2), U32.from_nat(d2)), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%St.at.place(fp2, d2) : {T.Puts(m2, 0, _, xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
  +hp_comm : W.Put(m2, 0, St.At(Nat.add(d2, fp2)), xl, xh, m3) = (%K.add.comm(fp2, d2) : W.Put(m2, 0, St.At(_), xl, xh, m3); hp)
  +hf_k : {N.fits(31n, Nat.add(fp2, d2)) == True{} : Bool} = Fr.room.fits(m2, top, Nat.add(fp2, d2), hr2, Fr.local.lt.end(sp_prev, top, bank2, d2, hsp1, hd2))
  +hge6_k : Li.Le(6n, Nat.add(fp2, d2)) = Li.le([fp2, d2], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp_prev, top, bank2), Unit{}), {==})
  +s125_3 = Ct.same125.trans(m, m2, m3, s125, Ct.same125.put(m2, Nat.add(fp2, d2), xl, xh, m3, hp, hf_k, hge6_k))
  +hi_caller : Sp.Inv(n, top, two, s, vs2, rest_cs, bank2, m2) = (calm2, (hr2, (his2, (hwords_vs2, hcalls_rest))))
  +hi3 = Ct.inv.put.set(n, top, two, s, vs2, rest_cs, bank2, d2, wx, xl, xh, m2, m3, hgs, hvs2_le, hd2, hsp1, hp_comm, rwx, hi_caller)
  +at3 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2,
    U32.add(pc2, 4), U32.from_nat(fp2), U32.sub(U32.add(O.Left(U32.add(64, U32.mul(U32.sub(U32.from_nat(sp), 1), two)), 1n), O.Right(two, 1n)), U32.from_nat(fp2)), U32.sub(U32.from_nat(sp), 1), acc, m3, b, ts, gs, xs, qs, most, up,
    D.one(69, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, Re.Number(n, d0), xl, xh, yl, yh, m2, False{},
      U32.add(pc2, 4), U32.from_nat(fp2), U32.sub(U32.add(O.Left(U32.add(64, U32.mul(U32.sub(U32.from_nat(sp), 1), two)), 1n), O.Right(two, 1n)), U32.from_nat(fp2)), U32.sub(U32.from_nat(sp), 1), acc, U32.from_nat(d2), xl, xh, U32.from_nat(fp2), m2, m3,
      ins, Ch.returns(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, Re.Number(n, d0), xl, xh, yl, yh, m2, pc2, U32.from_nat(fp2), U32.from_nat(d2), hg_ret, hq_ret, hdat2), ({==}, {==}), hp_pl))
  (1n+k, (m3, (hk,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m2, 0, St.At(Nat.add(fp2, d2)), xl, xh, m3, hp, {==}), s3),
     (s125_3,
      (hi3,
       %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
         Aw.At(_, m3, U32.add(pc2, 4), U32.from_nat(fp2), U32.from_nat(alt2), U32.from_nat(sp_prev), two, acc, gs, xs, qs);
       %ealt2 : Aw.At(Md.Step(Md.Steps(k, c, most), most), m3, U32.add(pc2, 4), U32.from_nat(fp2), _, U32.from_nat(sp_prev), two, acc, gs, xs, qs);
       %esub : Aw.At(Md.Step(Md.Steps(k, c, most), most), m3, U32.add(pc2, 4), U32.from_nat(fp2), U32.sub(U32.add(O.Left(U32.add(64, U32.mul(U32.sub(U32.from_nat(sp), 1), two)), 1n), O.Right(two, 1n)), U32.from_nat(fp2)), _, two, acc, gs, xs, qs);
       at3))))))

def return.step5.woke(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +d0: Cd.Word32, +d2: Nat, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hd2: Li.Le(1n+d2, top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m), r5: Ov.Reads(m, 0, 5, 0),
  hx: Ct.RefHolds(x, n, wx, m, Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
  hdat: F.At(m, 3, U32.add(pc2, 3), U32.from_nat(d2)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.return{}, x, Cd.Ref.any{}, 0, d0}, rest}, n, m, pc, kc),
  wk: Hs.Woke5(c, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most)) ->
  RetStep5(n, top, s, Nt.Wds.set(vs2, d2, wx), rest_cs, bank2, pc2, c, m, acc, gs, xs, qs, most):
  (+xl, (+xh, (rwx, hxv0))) = hx
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, (r5_2, up)))))))))) = wk
  +sp_prev = List.length(&2, Fr.Saved, rest_cs)
  +sp : Nat = 1n+sp_prev
  +two = U32.from_nat(Nat.double(top))
  +fp = Fr.Fp(sp, top, bank)
  +fp2 = Fr.Fp(sp_prev, top, bank2)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +s125 = Ct.same125.low(ws, m, m2, lw, r5.eq.low(m, m2, r5, r5_2))
  +hsp1 = Li.le([sp_prev], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hi2 = Sp.inv.low(n, top, two, s, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +hr2 = Ct.inv.room(n, top, two, s, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m2, hi2)
  +hxv = Ct.ref.val.low(x, ws, n, xl, xh, m, m2, fp, lw, hxv0)
  +hdat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, U32.add(pc2, 3)), Me.Read(m, 3, U32.add(pc2, 3)), Some{U32.from_nat(d2)}, Bl.same3.read(m, m2, U32.add(pc2, 3), s3), hdat)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.return{}, x, Cd.Ref.any{}, 0, d0}, rest}, n, m, m2, pc, kc, s3, hb)
  +at = U32.sub(kc, pc)
  +ee_eq = Ct.u32.zero.or(De.Mode.e(Cd.Ref.mode(x, at)))
  +he0 : {N.fits(20n, U32.to_nat(U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), De.Mode.e(Cd.Ref.mode(x, at)), ee_eq) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}; Ct.cell.fits20(x, at, n, xl, xh, m2, fp, hxv))
  +hins = Ct.block.ins.x(Ma.Op.return{}, x, 0, d0, rest, n, m2, pc, kc, fp, xl, xh, he0,
    +j => +k0 => eq => Equal.trans(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), De.Mode.e(Cd.Ref.mode(x, at)), U32.from_nat(k0), ee_eq, Equal.cong(Cd.Ref, U32, r => De.Mode.e(Cd.Ref.mode(r, at)), x, Cd.Ref.cell{j, k0}, eq)),
    hxv, hb2)
  return.step5.put(n, top, s, vs, pc2, bank2, vs2, rest_cs, bank, d2, wx, xl, xh, U32.or(0, De.Mode.e(Cd.Ref.mode(x, at))), d0, c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most,
    hk, s3, s125, hgs, hd2, hsp, hi2, hdat2, rwx, up, hins,
    Fr.room.can(m2, top, Nat.add(fp2, d2), xl, xh, hr2, Fr.local.lt.end(sp_prev, top, bank2, d2, hsp1, hd2)))

def return.step5(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +d0: Cd.Word32, +wx: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hvs2: Li.Le(1n+List.length(&2, Nt.Wd, vs2), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m), +r5: Ov.Reads(m, 0, 5, 0),
  hx: Ct.RefHolds(x, n, wx, m, Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
  hdat: F.At(m, 3, U32.add(pc2, 3), U32.from_nat(List.length(&2, Nt.Wd, vs2))),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.return{}, x, Cd.Ref.any{}, 0, d0}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  RetStep5(n, top, s, Nt.Wds.snoc(vs2, wx), rest_cs, bank2, pc2, c, m, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp : Nat = 1n+List.length(&2, Fr.Saved, rest_cs)
  +htop = Li.le([List.length(&2, Nt.Wd, vs2), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs2, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  %Ct.wds.set.len(vs2, wx) : RetStep5(n, top, s, _, rest_cs, bank2, pc2, c, m, acc, gs, xs, qs, most)
  return.step5.woke(n, top, s, vs, pc2, bank2, vs2, rest_cs, bank, x, d0, List.length(&2, Nt.Wd, vs2), wx, rest, c, m, pc, kc, acc, gs, xs, qs, most,
    hgs, hvs, hvs2, hsp, hi, r5, hx, hdat, hb,
    Hs.wake5(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), U32.from_nat(Nat.double(top)), acc, gs, xs, qs, most, calm, r5, nz, at))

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
        K.P2({None{} == Some{w} : Maybe<&2, Nt.Wd>}, K.P2({mws == Some{rest} : Maybe<&2, List<&2, Nt.Wd>>}, {ws == Con{w, rest} : List<&2, Nt.Wd>}))>>, ws, hf)
    case Some{+w0} None{} hf:
      K.none.some(List<&2, Nt.Wd>, Sigma<&2, &2, Nt.Wd, w => Sigma<&2, &2, List<&2, Nt.Wd>, rest =>
        K.P2({Some{w0} == Some{w} : Maybe<&2, Nt.Wd>}, K.P2({None{} == Some{rest} : Maybe<&2, List<&2, Nt.Wd>>}, {ws == Con{w, rest} : List<&2, Nt.Wd>}))>>, ws, hf)

def exps.runs.eval.cons.of(+e: Nt.Exp, +er: List<&2, Nt.Exp>, +vs: List<&2, Nt.Wd>,
  +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +ws: List<&2, Nt.Wd>,
  +w: Nt.Wd, +wr: List<&2, Nt.Wd>,
  ew: {Nt.Exp.run(e, vs, ws_m, gs_r, pg) == Some{w} : Maybe<&2, Nt.Wd>},
  ews: {ws == Con{w, wr} : List<&2, Nt.Wd>},
  hr: K.P2({List.length(&2, Nt.Wd, wr) == List.length(&2, Nt.Exp, er) : Nat}, ExpsEval(er, wr, vs, ws_m, gs_r, pg))) ->
  K.P2({List.length(&2, Nt.Wd, ws) == 1n+List.length(&2, Nt.Exp, er) : Nat}, ExpsEval(Con{e, er}, ws, vs, ws_m, gs_r, pg)):
  (elen, hev) = hr
  %Equal.sym(List<&2, Nt.Wd>, ws, Con{w, wr}, ews) :
    K.P2({List.length(&2, Nt.Wd, _) == 1n+List.length(&2, Nt.Exp, er) : Nat}, ExpsEval(Con{e, er}, _, vs, ws_m, gs_r, pg))
  (Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, Nt.Wd, wr), List.length(&2, Nt.Exp, er), elen), (ew, hev))

def exps.runs.eval.cons(+e: Nt.Exp, +er: List<&2, Nt.Exp>, +vs: List<&2, Nt.Wd>,
  +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +ws: List<&2, Nt.Wd>,
  sp: Sigma<&2, &2, Nt.Wd, w => Sigma<&2, &2, List<&2, Nt.Wd>, wr =>
    K.P2({Nt.Exp.run(e, vs, ws_m, gs_r, pg) == Some{w} : Maybe<&2, Nt.Wd>},
      K.P2({Nt.Exp.runs(er, vs, ws_m, gs_r, pg) == Some{wr} : Maybe<&2, List<&2, Nt.Wd>>},
        {ws == Con{w, wr} : List<&2, Nt.Wd>}))>>,
  rec: @+wr: List<&2, Nt.Wd> -> {Nt.Exp.runs(er, vs, ws_m, gs_r, pg) == Some{wr} : Maybe<&2, List<&2, Nt.Wd>>} ->
    K.P2({List.length(&2, Nt.Wd, wr) == List.length(&2, Nt.Exp, er) : Nat}, ExpsEval(er, wr, vs, ws_m, gs_r, pg))) ->
  K.P2({List.length(&2, Nt.Wd, ws) == 1n+List.length(&2, Nt.Exp, er) : Nat}, ExpsEval(Con{e, er}, ws, vs, ws_m, gs_r, pg)):
  (+w, (+wr, (ew, (ewr, ews)))) = sp
  exps.runs.eval.cons.of(e, er, vs, ws_m, gs_r, pg, ws, w, wr, ew, ews, rec(wr)(ewr))

def exps.runs.eval(es: List<&2, Nt.Exp>, +vs: List<&2, Nt.Wd>,
  +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +ws: List<&2, Nt.Wd>,
  h: {Nt.Exp.runs(es, vs, ws_m, gs_r, pg) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}) ->
  K.P2({List.length(&2, Nt.Wd, ws) == List.length(&2, Nt.Exp, es) : Nat}, ExpsEval(es, ws, vs, ws_m, gs_r, pg)):
  match es h:
    case Nil{} h0:
      +ews = Equal.sym(List<&2, Nt.Wd>, Nil{}, ws, K.some.inj(List<&2, Nt.Wd>, Nil{}, ws, h0))
      %Equal.sym(List<&2, Nt.Wd>, ws, Nil{}, ews) :
        K.P2({List.length(&2, Nt.Wd, _) == 0n : Nat}, ExpsEval(Nil{}, _, vs, ws_m, gs_r, pg))
      ({==}, Unit{})
    case Con{+e, +er} h0:
      exps.runs.eval.cons(e, er, vs, ws_m, gs_r, pg, ws,
        wds.cons.some(Nt.Exp.run(e, vs, ws_m, gs_r, pg), Nt.Exp.runs(er, vs, ws_m, gs_r, pg), ws, h0),
        +wr => hwr => exps.runs.eval(er, vs, ws_m, gs_r, pg, wr, hwr))

def exp.ok2.noncell.go(+rx: Cd.Ref, +y: Nt.Exp, +u: Nat, b: Bool,
  eb: {Cd.Ref.leaves(rx) == b : Bool},
  hlv: Bool.pick(Data, b, Unit, {Cd.Ref.leaves(Cd.Exp.ref(y, b, u)) == True{} : Bool}),
  hf: {Cd.Ref.leaves(rx) == False{} : Bool}) ->
  Ct.NonCell(Cd.Exp.ref(y, b, u)):
  match b eb hlv:
    case True{} et _:
      K.ft(Ct.NonCell(Cd.Exp.ref(y, True{}, u)), Equal.trans(Bool, True{}, Cd.Ref.leaves(rx), False{}, Equal.sym(Bool, Cd.Ref.leaves(rx), True{}, et), hf))
    case False{} _ h0:
      noncell.of_leaves(Cd.Exp.ref(y, False{}, u), h0)

def exp.ok2.noncell(+x: Nt.Exp, +t: Nat, +y: Nt.Exp, +u: Nat,
  hlv: Bool.pick(Data, Cd.Exp.ok2(x, True{}, t), Unit, {Cd.Ref.leaves(Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), u)) == True{} : Bool}),
  hf: {Cd.Ref.leaves(Cd.Exp.ref(x, True{}, t)) == False{} : Bool}) ->
  Ct.NonCell(Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), u)):
  exp.ok2.noncell.go(Cd.Exp.ref(x, True{}, t), y, u, Cd.Ref.leaves(Cd.Exp.ref(x, True{}, t)), {==}, hlv, hf)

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
              Aw.At(Md.Steps(k, c, most), m2, pc2, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs))))))>>>>

def need.ok.one(+x: Nt.Exp, +ok: Bool, +t: Nat, +op: Ma.Op, +ry: Cd.Ref, +e: U32, +d: Cd.Word32, +r: Cd.Out, +n: Re.Nums, +nv: Nat,
  +hb: Ln.Bools(Ex.Nums.ls(n)), +hv: {Nt.Exp.is_valid(x, nv) == True{} : Bool},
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
  +hb: Ln.Bools(Ex.Nums.ls(n)), +hv: {Nt.Exp.is_valid(x, nv) == True{} : Bool},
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
  +hvx: {Nt.Exp.is_valid(x, nv) == True{} : Bool}, +hvy: {Nt.Exp.is_valid(y, nv) == True{} : Bool},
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
  Bl.Block(xs, n, m, U32.add(pc, 4), U32.add(kc, Bl.Mode.consts(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))):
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
          K.P2(Sp.Inv(n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m2),
            K.P2(St.Words(acc_out, n, m2, 0, dest),
              Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, U32.add(pc1, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs))))))>>) ->
  ArgsRes(n, top, two, ws_m, gs_r, pg, vs, acc_out, cs, bank, dest, r, Nat.add(b1, 2n), c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+hk2, (+s3_2, (+s125_2, (hi2, (hwords2, at2))))))) = hs
  +sp = List.length(&2, Fr.Saved, cs)
  (Nat.add(k1, k2), (m2, (U32.add(pc1, 4), (kc2,
    (Ct.le.add(k1, b1, k2, 2n, hk1, hk2),
     (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
      (state_inv.of_same125(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, cs, bank, bank, m1, m2, most, s125_2, hi2, hsi1),
       (hwords2,
        (Bl.block.same3(Ex.Out.xs(r), n, m1, m2, U32.add(pc1, 4), kc2, s3_2, hbr1),
         %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
           Aw.At(_, m2, U32.add(pc1, 4), U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs);
         at2)))))))))

def arg_dest.words_same_mem(d: ArgDest, +acc_vs: List<&2, Nt.Wd>, +n: Re.Nums, +sp: Nat, +top: Nat, +bank: Bool,
  +m: Mm.Buffers, +m1: Mm.Buffers, hsp: ArgDest.SpOk(d, sp), +hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top),
  sm: Ex.SameMem(sp, top, bank, m, m1), hwords: St.Words(acc_vs, n, m, 0, ArgDest.base(d, sp, top, bank))) ->
  St.Words(acc_vs, n, m1, 0, ArgDest.base(d, sp, top, bank)):
  match d hsp hwords:
    case ArgDest.alt{_} _ hw: words.same_mem.alt(acc_vs, n, sp, top, bank, m, m1, hacc, sm, hw)
    case ArgDest.next{} h hw: words.same_mem.next(acc_vs, n, sp, top, bank, m, m1, h, hacc, sm, hw)

def args_one.dest5.step(+d: ArgDest, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +wx: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top), +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: ArgDest.SpOk(d, List.length(&2, Fr.Saved, cs)),
  +hsi: StateInv(n, top, ArgDest.two(d, top), ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, ArgDest.base(d, List.length(&2, Fr.Saved, cs), top, bank)),
  hn: Ex.NeedRes(x, True{}, t, Cd.Put(ArgDest.op1(d), Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, List.length(&2, Nt.Wd, acc_vs), r),
    n, top, ArgDest.two(d, top), Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, wx, Ex.Exp.budget(x), c, m, pc, acc, gs, xs, qs, most)) ->
  ArgsRes(n, top, ArgDest.two(d, top), ws_m, gs_r, pg, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, ArgDest.base(d, List.length(&2, Fr.Saved, cs), top, bank), r, Nat.add(Ex.Exp.budget(x), 2n), c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rwx, (rmx, (rbx, (nax, (_, (_, (+hut, (_, (+hb1, at1)))))))))))))))))))) = hn
  +sp = List.length(&2, Fr.Saved, cs)
  +two = ArgDest.two(d, top)
  +hsp1 = arg_dest.sp1(d, sp, hsp)
  +r1 = Cd.Put(ArgDest.op1(d), Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, List.length(&2, Nt.Wd, acc_vs), r)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, True{}, t, r1)), Cd.Out.count(r1))
  +ins0 : Cd.Instr = Cd.Instr{ArgDest.op1(d), Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}
  +hb1a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m1, pc1, kc1) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +hsi1 = state_inv.of_exp(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +hacc_le = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hwords1 = arg_dest.words_same_mem(d, acc_vs, n, sp, top, bank, m, m1, hsp, hacc_le, sm1, hwords)
  +hx1 = ref_holds.of_match(Cd.Exp.ref(x, True{}, t), n, top, sp, bank, wx, xl, xh, m1, Ct.inv.room(n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m1, hi1), hsp1, ref_bound.mono(Cd.Exp.ref(x, True{}, t), Cd.Exp.next(x, True{}, t), top, hut, rbx), rwx, rmx, nax)
  +hbr1 = block.tail(ArgDest.op1(d), Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}, Ex.Out.xs(r), n, m1, pc1, kc1, hb1a)
  +kc2 = U32.add(kc1, Bl.Mode.consts(Cd.Ref.mode(Cd.Exp.ref(x, True{}, t), U32.sub(kc1, pc1)), Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc1, pc1), Cd.Mode.size(Cd.Ref.mode(Cd.Exp.ref(x, True{}, t), U32.sub(kc1, pc1)))))))
  args.step5.fin(Ex.Exp.budget(x), n, top, two, ws_m, gs_r, pg, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, ArgDest.base(d, sp, top, bank), r, c, k1, m, m1, pc1, kc2, acc, gs, xs, qs, most, hk1, s3_1, hsi1, hbr1,
    arg_dest.step1(d, n, top, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, acc_vs, Cd.Exp.ref(x, True{}, t), wx, Ex.Out.xs(r),
      Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most, state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hvs, hsp, hacc, hi1, state_inv.r5(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), hwords1, hx1, hb1a, at1))

def args_one.dest5(+d: ArgDest, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +wx: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Args.one(ArgDest.op1(d), x, List.length(&2, Nt.Wd, acc_vs), t, r)), top),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: ArgDest.SpOk(d, List.length(&2, Fr.Saved, cs)),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Nt.Exp.is_valid(x, nv) == True{} : Bool}, +ev: {Nt.Exp.run(x, vs, ws_m, gs_r, pg) == Some{wx} : Maybe<&2, Nt.Wd>},
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Args.one(ArgDest.op1(d), x, List.length(&2, Nt.Wd, acc_vs), t, r)), n),
  +hsi: StateInv(n, top, ArgDest.two(d, top), ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, ArgDest.base(d, List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Ex.Out.xs(Cd.Args.one(ArgDest.op1(d), x, List.length(&2, Nt.Wd, acc_vs), t, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), ArgDest.two(d, top), acc, gs, xs, qs)) ->
  ArgsRes(n, top, ArgDest.two(d, top), ws_m, gs_r, pg, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, ArgDest.base(d, List.length(&2, Fr.Saved, cs), top, bank), r, Nat.add(Ex.Exp.budget(x), 2n), c, m, acc, gs, xs, qs, most):
  +two = ArgDest.two(d, top)
  +hsp1 = arg_dest.sp1(d, List.length(&2, Fr.Saved, cs), hsp)
  +r1 = Cd.Put(ArgDest.op1(d), Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, List.length(&2, Nt.Wd, acc_vs), r)
  +hvs = K.le.trans(List.length(&2, Nt.Wd, vs), t, top, hvs_t, ht_top)
  +hok = K.p2.fst(Ex.ExpOk(ScrubExp(x), n), InstrWordsOk(Ex.Out.xs(r), n),
    need.ok.one(x, True{}, t, ArgDest.op1(d), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}, r, n, nv, hbool, hv, hiw))
  args_one.dest5.step(d, n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, x, wx, t, r, c, m, pc, acc, gs, xs, qs, most, hvs, hacc, hsp, hsi, hwords,
    exp.need.of_code(x, True{}, t, r1, n, top, two, ws_m, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wx, c, m, pc, kc, acc, gs, xs, qs, most, nv,
      state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hvs_t, ht_top, htop_o, hsp1, hbool, hu, hv, hok, ev,
      state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb, at))

def args_two.dest5.step2(+d: ArgDest, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32, +t: Nat, +r: Cd.Out,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(x)), +s3_1: Bl.Same3(m, m1),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top), +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: ArgDest.SpOk(d, List.length(&2, Fr.Saved, cs)),
  +rbx: Ex.RefBound(Cd.Exp.ref(x, True{}, t), Cd.Exp.next(x, True{}, t)), +nax: Ex.NotAny(Cd.Exp.ref(x, True{}, t)),
  rwx: Re.Is(n, wx, xl, xh), rmx1: Ex.RefMatch(Cd.Exp.ref(x, True{}, t), n, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh),
  +hsi1: StateInv(n, top, ArgDest.two(d, top), ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most),
  hwords1: St.Words(acc_vs, n, m1, 0, ArgDest.base(d, List.length(&2, Fr.Saved, cs), top, bank)),
  hn2: Ex.NeedRes(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t),
    Cd.Put(ArgDest.op2(d), Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), List.length(&2, Nt.Wd, acc_vs), r),
    n, top, ArgDest.two(d, top), Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, wy, Ex.Exp.budget(y), Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most)) ->
  ArgsRes(n, top, ArgDest.two(d, top), ws_m, gs_r, pg, vs, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, ArgDest.base(d, List.length(&2, Fr.Saved, cs), top, bank), r, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 2n)), c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+kc2, (+yl, (+yh, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (+hi2, (rwy, (rmy, (rby, (nay, (hlvy, (+huv, (+hvt, (_, (+hb2, at2)))))))))))))))))))) = hn2
  +sp = List.length(&2, Fr.Saved, cs)
  +two = ArgDest.two(d, top)
  +hsp1 = arg_dest.sp1(d, sp, hsp)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +rx = Cd.Exp.ref(x, True{}, t)
  +ry = Cd.Exp.ref(y, ok2, u)
  +r2 = Cd.Put(ArgDest.op2(d), rx, ry, List.length(&2, Nt.Wd, acc_vs), r)
  +pc2 = Ex.JumpTarget(pc1, Cd.Out.count(Cd.Exp.need(y, ok2, u, r2)), Cd.Out.count(r2))
  +ins0 : Cd.Instr = Cd.Instr{ArgDest.op2(d), rx, ry, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}}
  +hb2a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m2, pc2, kc2) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +hsi2 = state_inv.of_exp(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m1, m2, most, sm2, hi2, hsi1)
  +hacc_le = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hwords2 = arg_dest.words_same_mem(d, acc_vs, n, sp, top, bank, m1, m2, hsp, hacc_le, sm2, hwords1)
  +hu_top = K.le.trans(u, Cd.Exp.next(y, ok2, u), top, huv, hvt)
  +rmx2 = Ex.ref.match.keep_below(rx, n, m1, m2, Fr.Fp(sp, top, bank), u, xl, xh, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rbx, rmx1)
  +hr2 = Ct.inv.room(n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m2, hi2)
  +hx2 = ref_holds.of_match(rx, n, top, sp, bank, wx, xl, xh, m2, hr2, hsp1, ref_bound.mono(rx, u, top, hu_top, rbx), rwx, rmx2, nax)
  +hy2 = ref_holds.of_match(ry, n, top, sp, bank, wy, yl, yh, m2, hr2, hsp1, ref_bound.mono(ry, Cd.Exp.next(y, ok2, u), top, hvt, rby), rwy, rmy, nay)
  +hbr2 = block.tail(ArgDest.op2(d), rx, ry, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}, Ex.Out.xs(r), n, m2, pc2, kc2, hb2a)
  +kc3 = U32.add(kc2, Bl.Mode.consts(Cd.Ref.mode(rx, U32.sub(kc2, pc2)), Cd.Ref.mode(ry, U32.add(U32.sub(kc2, pc2), Cd.Mode.size(Cd.Ref.mode(rx, U32.sub(kc2, pc2)))))))
  %K.add.assoc(Ex.Exp.budget(x), Ex.Exp.budget(y), 2n) :
    ArgsRes(n, top, two, ws_m, gs_r, pg, vs, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, ArgDest.base(d, sp, top, bank), r, _, c, m, acc, gs, xs, qs, most)
  args.step5.fin(Nat.add(Ex.Exp.budget(x), Ex.Exp.budget(y)), n, top, two, ws_m, gs_r, pg, vs, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, ArgDest.base(d, sp, top, bank), r, c, Nat.add(k1, k2), m, m2, pc2, kc3, acc, gs, xs, qs, most,
    Ct.le.add(k1, Ex.Exp.budget(x), k2, Ex.Exp.budget(y), hk1, hk2),
    Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1), hsi2, hbr2,
    arg_dest.step2(d, n, top, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, acc_vs, rx, ry, wx, wy, Ex.Out.xs(r),
      Md.Steps(Nat.add(k1, k2), c, most), m2, pc2, kc2, acc, gs, xs, qs, most,
      state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), hvs, hsp, hacc,
      hf => exp.ok2.noncell(x, t, y, u, hlvy, hf), hi2, state_inv.r5(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), hwords2, hx2, hy2, hb2a,
      (%Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
        Aw.At(_, m2, pc2, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs); at2)))

def args_two.dest5.step1(+d: ArgDest, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_top: Li.Le(t, top),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top), +hsp: ArgDest.SpOk(d, List.length(&2, Fr.Saved, cs)),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvy: {Nt.Exp.is_valid(y, nv) == True{} : Bool}, +evy: {Nt.Exp.run(y, vs, ws_m, gs_r, pg) == Some{wy} : Maybe<&2, Nt.Wd>},
  +hoky: Ex.ExpOk(ScrubExp(y), n),
  +hsi: StateInv(n, top, ArgDest.two(d, top), ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, ArgDest.base(d, List.length(&2, Fr.Saved, cs), top, bank)),
  hn1: Ex.NeedRes(x, True{}, t,
    Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t),
      Cd.Put(ArgDest.op2(d), Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), List.length(&2, Nt.Wd, acc_vs), r)),
    n, top, ArgDest.two(d, top), Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, wx, Ex.Exp.budget(x), c, m, pc, acc, gs, xs, qs, most)) ->
  ArgsRes(n, top, ArgDest.two(d, top), ws_m, gs_r, pg, vs, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, ArgDest.base(d, List.length(&2, Fr.Saved, cs), top, bank), r, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 2n)), c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rwx, (rmx1, (rbx, (nax, (_, (+htu, (+hut, (+htr1, (hb1, at1)))))))))))))))))))) = hn1
  +sp = List.length(&2, Fr.Saved, cs)
  +two = ArgDest.two(d, top)
  +hsp1 = arg_dest.sp1(d, sp, hsp)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +r2 = Cd.Put(ArgDest.op2(d), Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok2, u), List.length(&2, Nt.Wd, acc_vs), r)
  +r1 = Cd.Exp.need(y, ok2, u, r2)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, True{}, t, r1)), Cd.Out.count(r1))
  +hvs = K.le.trans(List.length(&2, Nt.Wd, vs), t, top, hvs_t, ht_top)
  +hvs_u = K.le.trans(List.length(&2, Nt.Wd, vs), t, u, hvs_t, htu)
  +hsi1 = state_inv.of_exp(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +hacc_le = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hwords1 = arg_dest.words_same_mem(d, acc_vs, n, sp, top, bank, m, m1, hsp, hacc_le, sm1, hwords)
  args_two.dest5.step2(d, n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, x, y, wx, wy, xl, xh, t, r, c, k1, m, m1, pc1, acc, gs, xs, qs, most,
    hk1, s3_1, hvs, hacc, hsp, rbx, nax, rwx, rmx1, hsi1, hwords1,
    exp.need.of_code(y, ok2, u, r2, n, top, two, ws_m, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wy, Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most, nv,
      state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hvs_u, hut, htr1, hsp1, hbool, hu, hvy, hoky, evy, hi1, hb1, at1))

def args_two.dest5(+d: ArgDest, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Args.two(ArgDest.op2(d), x, y, List.length(&2, Nt.Wd, acc_vs), t, r)), top),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top), +hsp: ArgDest.SpOk(d, List.length(&2, Fr.Saved, cs)),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvx: {Nt.Exp.is_valid(x, nv) == True{} : Bool}, +hvy: {Nt.Exp.is_valid(y, nv) == True{} : Bool},
  +evx: {Nt.Exp.run(x, vs, ws_m, gs_r, pg) == Some{wx} : Maybe<&2, Nt.Wd>},
  +evy: {Nt.Exp.run(y, vs, ws_m, gs_r, pg) == Some{wy} : Maybe<&2, Nt.Wd>},
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Args.two(ArgDest.op2(d), x, y, List.length(&2, Nt.Wd, acc_vs), t, r)), n),
  +hsi: StateInv(n, top, ArgDest.two(d, top), ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, ArgDest.base(d, List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Ex.Out.xs(Cd.Args.two(ArgDest.op2(d), x, y, List.length(&2, Nt.Wd, acc_vs), t, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), ArgDest.two(d, top), acc, gs, xs, qs)) ->
  ArgsRes(n, top, ArgDest.two(d, top), ws_m, gs_r, pg, vs, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, ArgDest.base(d, List.length(&2, Fr.Saved, cs), top, bank), r, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 2n)), c, m, acc, gs, xs, qs, most):
  +two = ArgDest.two(d, top)
  +hsp1 = arg_dest.sp1(d, List.length(&2, Fr.Saved, cs), hsp)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +r2 = Cd.Put(ArgDest.op2(d), Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok2, u), List.length(&2, Nt.Wd, acc_vs), r)
  +r1 = Cd.Exp.need(y, ok2, u, r2)
  +sx = need.ok.two(x, True{}, t, y, ok2, u, ArgDest.op2(d), 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, acc_vs))}, r, n, nv, hbool, hvx, hvy, hiw)
  +hokx = K.p2.fst(Ex.ExpOk(ScrubExp(x), n), K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n)), sx)
  +hoky = K.p2.fst(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n), K.p2.snd(Ex.ExpOk(ScrubExp(x), n), K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n)), sx))
  args_two.dest5.step1(d, n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, x, y, wx, wy, t, r, c, m, pc, acc, gs, xs, qs, most, nv,
    hvs_t, ht_top, hacc, hsp, hbool, hu, hvy, evy, hoky, hsi, hwords,
    exp.need.of_code(x, True{}, t, r1, n, top, two, ws_m, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wx, c, m, pc, kc, acc, gs, xs, qs, most, nv,
      state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hvs_t, ht_top, htop_o, hsp1, hbool, hu, hvx, hokx, evx,
      state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb, at))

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
    (Li.le([k1, k2], [Li.Two{Li.E.k{1n}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (hge2, Unit{}), {==}),
     (K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bt, Ct.le.add(k1, b1, k2, b2, hk1, hk2), hle),
      (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
       (hsi2,
        %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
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
            K.P2(Sp.Inv(n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, ws_out, cs, Bool.not(bank), m2),
              Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, U32.add(place, 1), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, Bool.not(bank))), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, Bool.not(bank))), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs))))))>>) ->
  JumpOut5(bt, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+hge2, (+hk2, (+s3_2, (+s125_2, (hi2, at2))))))) = hs
  jump.out5.chain(b1, 2n, bt, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, c, k1, m, m1, acc, gs, xs, qs, most, hle, hk1, s3_1,
    (k2, (m2, (hge2, (hk2, (s3_2, (state_inv.of_same125(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, ws_out, cs, cs, bank, Bool.not(bank), m1, m2, most, s125_2, hi2, hsi1), at2)))))))

def jump.put5.one(+n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Nt.Exp, +wx: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hlim: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), 32768n),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hsi: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hn: Ex.NeedRes(x, False{}, t, Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, List.length(&2, Nt.Wd, acc_vs), f, r),
    n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, wx, Ex.Exp.budget(x), c, m, pc, acc, gs, xs, qs, most)) ->
  JumpOut5(Ct.Exps.budget([x]), n, top, two, ws_m, gs_r, pg, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rwx, (rmx, (rbx, (nax, (hlvx, (_, (+hut, (_, (+hb1, at1)))))))))))))))))))) = hn
  +sp = List.length(&2, Fr.Saved, cs)
  +r1 = Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, List.length(&2, Nt.Wd, acc_vs), f, r)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, False{}, t, r1)), Cd.Out.count(r1))
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), f}
  +hb1a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m1, pc1, kc1) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +hsi1 = state_inv.of_exp(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +hacc_le = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hwords1 = words.same_mem.alt(acc_vs, n, sp, top, bank, m, m1, hacc_le, sm1, hwords)
  +hx1 = ref_holds.of_match(Cd.Exp.ref(x, False{}, t), n, top, sp, bank, wx, xl, xh, m1, Ct.inv.room(n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m1, hi1), hsp, ref_bound.mono(Cd.Exp.ref(x, False{}, t), Cd.Exp.next(x, False{}, t), top, hut, rbx), rwx, rmx, nax)
  +hfi = fits20.of_limit(List.length(&2, Nt.Wd, acc_vs), Li.le([List.length(&2, Nt.Wd, acc_vs)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{32768n}}], Li.E.v{0n}, Li.E.k{32768n}, (hlim, Unit{}), {==}))
  jump.step5.fin(Ex.Exp.budget(x), Ct.Exps.budget([x]), n, top, two, ws_m, gs_r, pg, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, f), c, k1, m, m1, acc, gs, xs, qs, most,
    Li.le([Ex.Exp.budget(x)], [], Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.k{3n}}, Unit{}, {==}), hk1, s3_1, hsi1,
    jump_one.step5(n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, acc_vs, cs, bank, f, Cd.Exp.ref(x, False{}, t), wx, Ex.Out.xs(r),
      Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most, state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hvs, hsp, hacc, hfi, noncell.of_leaves(Cd.Exp.ref(x, False{}, t), hlvx), hi1, state_inv.r5(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), hwords1, hx1, hb1a, at1))

def jump.put5.two.step2(+n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32, +t: Nat, +r: Cd.Out,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(x)), +s3_1: Bl.Same3(m, m1),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  +hlim: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), 32768n),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +rbx: Ex.RefBound(Cd.Exp.ref(x, False{}, t), Cd.Exp.next(x, False{}, t)),
  +nax: Ex.NotAny(Cd.Exp.ref(x, False{}, t)),
  +hx_nc: Ct.NonCell(Cd.Exp.ref(x, False{}, t)),
  rwx: Re.Is(n, wx, xl, xh),
  rmx1: Ex.RefMatch(Cd.Exp.ref(x, False{}, t), n, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh),
  +hsi1: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most),
  hwords1: St.Words(acc_vs, n, m1, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hn2: Ex.NeedRes(y, False{}, Cd.Exp.next(x, False{}, t),
    Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, Cd.Exp.next(x, False{}, t)), List.length(&2, Nt.Wd, acc_vs), f, r),
    n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, wy, Ex.Exp.budget(y), Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most)) ->
  JumpOut5(Ct.Exps.budget([x, y]), n, top, two, ws_m, gs_r, pg, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+kc2, (+yl, (+yh, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (+hi2, (rwy, (rmy, (rby, (nay, (hlvy, (+huv, (+hvt, (_, (+hb2, at2)))))))))))))))))))) = hn2
  +sp = List.length(&2, Fr.Saved, cs)
  +u = Cd.Exp.next(x, False{}, t)
  +rx = Cd.Exp.ref(x, False{}, t)
  +ry = Cd.Exp.ref(y, False{}, u)
  +r2 = Cd.Last(Ma.Op.jump_two{}, rx, ry, List.length(&2, Nt.Wd, acc_vs), f, r)
  +pc2 = Ex.JumpTarget(pc1, Cd.Out.count(Cd.Exp.need(y, False{}, u, r2)), Cd.Out.count(r2))
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.jump_two{}, rx, ry, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), f}
  +hb2a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m2, pc2, kc2) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +hsi2 = state_inv.of_exp(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m1, m2, most, sm2, hi2, hsi1)
  +hacc_le = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hwords2 = words.same_mem.alt(acc_vs, n, sp, top, bank, m1, m2, hacc_le, sm2, hwords1)
  +hu_top = K.le.trans(u, Cd.Exp.next(y, False{}, u), top, huv, hvt)
  +rmx2 = Ex.ref.match.keep_below(rx, n, m1, m2, Fr.Fp(sp, top, bank), u, xl, xh, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rbx, rmx1)
  +hr2 = Ct.inv.room(n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m2, hi2)
  +hx2 = ref_holds.of_match(rx, n, top, sp, bank, wx, xl, xh, m2, hr2, hsp, ref_bound.mono(rx, u, top, hu_top, rbx), rwx, rmx2, nax)
  +hy2 = ref_holds.of_match(ry, n, top, sp, bank, wy, yl, yh, m2, hr2, hsp, ref_bound.mono(ry, Cd.Exp.next(y, False{}, u), top, hvt, rby), rwy, rmy, nay)
  +hfi = fits20.of_limit(List.length(&2, Nt.Wd, acc_vs), Li.le([List.length(&2, Nt.Wd, acc_vs)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{32768n}}], Li.E.v{0n}, Li.E.k{32768n}, (hlim, Unit{}), {==}))
  jump.step5.fin(Nat.add(Ex.Exp.budget(x), Ex.Exp.budget(y)), Ct.Exps.budget([x, y]), n, top, two, ws_m, gs_r, pg, vs, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Re.Number(n, f), c, Nat.add(k1, k2), m, m2, acc, gs, xs, qs, most,
    Li.le([Ex.Exp.budget(x), Ex.Exp.budget(y)], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{2n}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.k{2n}}, Li.E.k{3n}}}, Unit{}, {==}),
    Ct.le.add(k1, Ex.Exp.budget(x), k2, Ex.Exp.budget(y), hk1, hk2),
    Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1), hsi2,
    jump_two.step5(n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, acc_vs, cs, bank, f, rx, ry, wx, wy, Ex.Out.xs(r),
      Md.Steps(Nat.add(k1, k2), c, most), m2, pc2, kc2, acc, gs, xs, qs, most,
      state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), hvs, hsp, hacc, hfi, hx_nc, noncell.of_leaves(ry, hlvy), hi2, state_inv.r5(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), hwords2, hx2, hy2, hb2a,
      (%Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
        Aw.At(_, m2, pc2, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs); at2)))

def jump.put5.two.step1(+n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_top: Li.Le(t, top),
  +hacc: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top),
  +hlim: Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), 32768n),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvy: {Nt.Exp.is_valid(y, nv) == True{} : Bool},
  +evy: {Nt.Exp.run(y, vs, ws_m, gs_r, pg) == Some{wy} : Maybe<&2, Nt.Wd>},
  +hoky: Ex.ExpOk(ScrubExp(y), n),
  +hsi: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hn1: Ex.NeedRes(x, False{}, t,
    Cd.Exp.need(y, False{}, Cd.Exp.next(x, False{}, t),
      Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, Cd.Exp.next(x, False{}, t)), List.length(&2, Nt.Wd, acc_vs), f, r)),
    n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, wx, Ex.Exp.budget(x), c, m, pc, acc, gs, xs, qs, most)) ->
  JumpOut5(Ct.Exps.budget([x, y]), n, top, two, ws_m, gs_r, pg, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rwx, (rmx1, (rbx, (nax, (hlvx, (+htu, (+hut, (+htr1, (hb1, at1)))))))))))))))))))) = hn1
  +sp = List.length(&2, Fr.Saved, cs)
  +u = Cd.Exp.next(x, False{}, t)
  +r2 = Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), List.length(&2, Nt.Wd, acc_vs), f, r)
  +r1 = Cd.Exp.need(y, False{}, u, r2)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, False{}, t, r1)), Cd.Out.count(r1))
  +hvs = K.le.trans(List.length(&2, Nt.Wd, vs), t, top, hvs_t, ht_top)
  +hvs_u = K.le.trans(List.length(&2, Nt.Wd, vs), t, u, hvs_t, htu)
  +hsi1 = state_inv.of_exp(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +hacc_le = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hwords1 = words.same_mem.alt(acc_vs, n, sp, top, bank, m, m1, hacc_le, sm1, hwords)
  jump.put5.two.step2(n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, f, x, y, wx, wy, xl, xh, t, r, c, k1, m, m1, pc1, acc, gs, xs, qs, most,
    hk1, s3_1, hvs, hacc, hlim, hsp, rbx, nax, noncell.of_leaves(Cd.Exp.ref(x, False{}, t), hlvx), rwx, rmx1, hsi1, hwords1,
    exp.need.of_code(y, False{}, u, r2, n, top, two, ws_m, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wy, Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most, nv,
      state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hvs_u, hut, htr1, hsp, hbool, hu, hvy, hoky, evy, hi1, hb1, at1))

def jump.put5.cons(+n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +x: Nt.Exp, +y: Nt.Exp, +z: Nt.Exp, +erest: List<&2, Nt.Exp>,
  +wx: Nt.Wd, +wy: Nt.Wd, +wz: Nt.Wd, +wrest: List<&2, Nt.Wd>, +r2: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  h1: ArgsRes(n, top, two, ws_m, gs_r, pg, vs, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), r2, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 2n)), c, m, acc, gs, xs, qs, most),
  rec: @+c1: Md.Cfg -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most) ->
    St.Words(Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), n, m1, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)) ->
    Bl.Block(Ex.Out.xs(r2), n, m1, pc1, kc1) ->
    Aw.At(c1, m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs) ->
    JumpOut5(Ct.Exps.budget(Con{z, erest}), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}), cs, bank, place, c1, m1, acc, gs, xs, qs, most)) ->
  JumpOut5(Ct.Exps.budget(Con{x, Con{y, Con{z, erest}}}), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}}), cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+pc1, (+kc1, (+hk1, (+s3_1, (hsi1, (hwords1, (hb1, at1))))))))) = h1
  +evs : {List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}) == List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}}) : List<&2, Nt.Wd>} =
    Equal.trans(List<&2, Nt.Wd>,
      List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}),
      List.append(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx), Con{wy, Con{wz, wrest}}),
      List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}}),
      Ct.app.snoc.cons(Nt.Wds.snoc(acc_vs, wx), wy, Con{wz, wrest}),
      Ct.app.snoc.cons(acc_vs, wx, Con{wy, Con{wz, wrest}}))
  %evs : JumpOut5(Ct.Exps.budget(Con{x, Con{y, Con{z, erest}}}), n, top, two, ws_m, gs_r, pg, _, cs, bank, place, c, m, acc, gs, xs, qs, most)
  jump.out5.chain(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 2n)), Ct.Exps.budget(Con{z, erest}), Ct.Exps.budget(Con{x, Con{y, Con{z, erest}}}),
    n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}), cs, bank, place, c, k1, m, m1, acc, gs, xs, qs, most,
    Li.le([Ex.Exp.budget(x), Ex.Exp.budget(y), Ct.Exps.budget(Con{z, erest})], [],
      Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{2n}}}, Li.E.v{2n}},
      Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.k{2n}}, Li.E.v{2n}}}, Unit{}, {==}),
    hk1, s3_1, rec(Md.Steps(k1, c, most))(m1)(pc1)(kc1)(hsi1)(hwords1)(hb1)(at1))

# LAW: End-to-end Cd.Jump.put simulation preserving StateInv in 1 <= k <= Ct.Exps.budget(es) steps
def jump.put5(es: List<&2, Nt.Exp>, ws: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +f: Cd.Word32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top),
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Jump.put(es, f, List.length(&2, Nt.Wd, acc_vs), t, r)), top),
  +hlen: Li.Le(Nat.add(List.length(&2, Nt.Wd, acc_vs), List.length(&2, Nt.Wd, ws)), top),
  +hlim: Li.Le(Nat.add(List.length(&2, Nt.Wd, acc_vs), List.length(&2, Nt.Wd, ws)), 32768n),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Nt.Exp.all_valid(es, nv) == True{} : Bool},
  +hev: ExpsEval(es, ws, vs, ws_m, gs_r, pg),
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Jump.put(es, f, List.length(&2, Nt.Wd, acc_vs), t, r)), n),
  +hsi: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Ex.Out.xs(Cd.Jump.put(es, f, List.length(&2, Nt.Wd, acc_vs), t, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  JumpOut5(Ct.Exps.budget(es), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, ws), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most):
  match es ws htop_o hlen hlim hv hev hiw hb:
    case Nil{} Nil{} _ hle _ _ _ _ hb0:
      +ins0 : Cd.Instr = Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, f}
      +hb0a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m, pc, kc) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m, pc, kc); hb0)
      +hacc : Li.Le(List.length(&2, Nt.Wd, acc_vs), top) = (%K.add.zero(List.length(&2, Nt.Wd, acc_vs)) : Li.Le(_, top); hle)
      +hvs = K.le.trans(List.length(&2, Nt.Wd, vs), t, top, hvs_t, ht_top)
      %Equal.sym(List<&2, Nt.Wd>, List.append(&2, Nt.Wd, acc_vs, Nil{}), acc_vs, K.app.nil(Nt.Wd, acc_vs)) :
        JumpOut5(3n, n, top, two, ws_m, gs_r, pg, _, cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most)
      jump.step5.fin(0n, 3n, n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, Re.Number(n, f), c, 0n, m, m, acc, gs, xs, qs, most, {==}, {==}, {==}, hsi,
        jump.step5(n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, acc_vs, cs, bank, f, Ex.Out.xs(r),
          c, m, pc, kc, acc, gs, xs, qs, most, htop, state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hvs, hacc, hsp,
          state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), state_inv.r5(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hwords, hb0a, at))
    case Con{+x, Nil{}} Con{+wx, Nil{}} hto hle hli hv0 Tuple{evx, _} hiw0 hb0:
      +hvx = K.and.l(Nt.Exp.is_valid(x, nv), True{}, hv0)
      +hacc : Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top) = (%K.add.comm(List.length(&2, Nt.Wd, acc_vs), 1n) : Li.Le(_, top); hle)
      +hlim1 : Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), 32768n) = (%K.add.comm(List.length(&2, Nt.Wd, acc_vs), 1n) : Li.Le(_, 32768n); hli)
      +hvs = K.le.trans(List.length(&2, Nt.Wd, vs), t, top, hvs_t, ht_top)
      +r1 = Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, List.length(&2, Nt.Wd, acc_vs), f, r)
      +hokx = K.p2.fst(Ex.ExpOk(ScrubExp(x), n), InstrWordsOk(Ex.Out.xs(r), n),
        need.ok.one(x, False{}, t, Ma.Op.jump_one{}, Cd.Ref.any{}, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), f, r, n, nv, hbool, hvx, hiw0))
      %Ct.snoc.app(acc_vs, wx) :
        JumpOut5(Ct.Exps.budget([x]), n, top, two, ws_m, gs_r, pg, _, cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most)
      jump.put5.one(n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, f, x, wx, t, r, c, m, pc, acc, gs, xs, qs, most, hvs, hacc, hlim1, hsp, hsi, hwords,
        exp.need.of_code(x, False{}, t, r1, n, top, two, ws_m, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wx, c, m, pc, kc, acc, gs, xs, qs, most, nv,
          state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hvs_t, ht_top, hto, hsp, hbool, hu, hvx, hokx, evx,
          state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb0, at))
    case Con{+x, Con{+y, Nil{}}} Con{+wx, Con{+wy, Nil{}}} hto hle hli hv0 Tuple{evx, Tuple{evy, _}} hiw0 hb0:
      +hvx = K.and.l(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid([y], nv), hv0)
      +hvy = K.and.l(Nt.Exp.is_valid(y, nv), True{}, K.and.r(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid([y], nv), hv0))
      +hacc : Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), top) = (%K.add.comm(List.length(&2, Nt.Wd, acc_vs), 2n) : Li.Le(_, top); hle)
      +hlim2 : Li.Le(2n+List.length(&2, Nt.Wd, acc_vs), 32768n) = (%K.add.comm(List.length(&2, Nt.Wd, acc_vs), 2n) : Li.Le(_, 32768n); hli)
      +u = Cd.Exp.next(x, False{}, t)
      +r2 = Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), List.length(&2, Nt.Wd, acc_vs), f, r)
      +r1 = Cd.Exp.need(y, False{}, u, r2)
      +sx = need.ok.two(x, False{}, t, y, False{}, u, Ma.Op.jump_two{}, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), f, r, n, nv, hbool, hvx, hvy, hiw0)
      +hokx = K.p2.fst(Ex.ExpOk(ScrubExp(x), n), K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n)), sx)
      +hoky = K.p2.fst(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n), K.p2.snd(Ex.ExpOk(ScrubExp(x), n), K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n)), sx))
      +e2 : {List.append(&2, Nt.Wd, acc_vs, [wx, wy]) == Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy) : List<&2, Nt.Wd>} =
        Equal.trans(List<&2, Nt.Wd>, List.append(&2, Nt.Wd, acc_vs, [wx, wy]), List.append(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx), [wy]), Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy),
          Equal.sym(List<&2, Nt.Wd>, List.append(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx), [wy]), List.append(&2, Nt.Wd, acc_vs, [wx, wy]), Ct.app.snoc.cons(acc_vs, wx, [wy])),
          Equal.sym(List<&2, Nt.Wd>, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), List.append(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx), [wy]), Ct.snoc.app(Nt.Wds.snoc(acc_vs, wx), wy)))
      %Equal.sym(List<&2, Nt.Wd>, List.append(&2, Nt.Wd, acc_vs, [wx, wy]), Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), e2) :
        JumpOut5(Ct.Exps.budget([x, y]), n, top, two, ws_m, gs_r, pg, _, cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most)
      jump.put5.two.step1(n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, f, x, y, wx, wy, t, r, c, m, pc, acc, gs, xs, qs, most, nv,
        hvs_t, ht_top, hacc, hlim2, hsp, hbool, hu, hvy, evy, hoky, hsi, hwords,
        exp.need.of_code(x, False{}, t, r1, n, top, two, ws_m, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wx, c, m, pc, kc, acc, gs, xs, qs, most, nv,
          state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hvs_t, ht_top, hto, hsp, hbool, hu, hvx, hokx, evx,
          state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb0, at))
    case Con{+x, Con{+y, Con{+z, +erest}}} Con{+wx, Con{+wy, Con{+wz, +wrest}}} hto hle hli hv0 Tuple{evx, Tuple{evy, hevr}} hiw0 hb0:
      +i = List.length(&2, Nt.Wd, acc_vs)
      +hvx = K.and.l(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid(Con{y, Con{z, erest}}, nv), hv0)
      +hvyz = K.and.r(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid(Con{y, Con{z, erest}}, nv), hv0)
      +hvy = K.and.l(Nt.Exp.is_valid(y, nv), Nt.Exp.all_valid(Con{z, erest}, nv), hvyz)
      +hvzr = K.and.r(Nt.Exp.is_valid(y, nv), Nt.Exp.all_valid(Con{z, erest}, nv), hvyz)
      +hacc = Li.le([i, List.length(&2, Nt.Wd, wrest), top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{2n}, (hle, Unit{}), {==})
      +acc2 = Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy)
      +elen2 : {List.length(&2, Nt.Wd, acc2) == 2n+i : Nat} =
        Equal.trans(Nat, List.length(&2, Nt.Wd, acc2), 1n+List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), 2n+i,
          Ct.snoc.len(Nt.Wds.snoc(acc_vs, wx), wy), Equal.cong(Nat, Nat, k0 => 1n+k0, List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), 1n+i, Ct.snoc.len(acc_vs, wx)))
      +hlen2 : Li.Le(Nat.add(List.length(&2, Nt.Wd, acc2), 1n+List.length(&2, Nt.Wd, wrest)), top) =
        (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc2), 2n+i, elen2) : Li.Le(Nat.add(_, 1n+List.length(&2, Nt.Wd, wrest)), top);
         Li.le([i, List.length(&2, Nt.Wd, wrest), top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.v{2n}, (hle, Unit{}), {==}))
      +hlim2 : Li.Le(Nat.add(List.length(&2, Nt.Wd, acc2), 1n+List.length(&2, Nt.Wd, wrest)), 32768n) =
        (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc2), 2n+i, elen2) : Li.Le(Nat.add(_, 1n+List.length(&2, Nt.Wd, wrest)), 32768n);
         Li.le([i, List.length(&2, Nt.Wd, wrest)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.k{32768n}}], Li.E.a{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{32768n}, (hli, Unit{}), {==}))
      +r2 = Cd.Jump.put(Con{z, erest}, f, 2n+i, t, r)
      +htop2 = K.le.trans(Ex.Out.top(r2), Ex.Out.top(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, r2)), top, out.top.args_two.ge(Ma.Op.arg_two{}, x, y, i, t, r2), hto)
      +u = Cd.Exp.next(x, True{}, t)
      +ok2 = Cd.Exp.ok2(x, True{}, t)
      +hiw2 = K.p2.snd(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r2), n),
        K.p2.snd(Ex.ExpOk(ScrubExp(x), n), K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r2), n)),
          need.ok.two(x, True{}, t, y, ok2, u, Ma.Op.arg_two{}, 0, Cd.Word32.k{U32.from_nat(i)}, r2, n, nv, hbool, hvx, hvy, hiw0)))
      jump.put5.cons(n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, Re.Number(n, f), x, y, z, erest, wx, wy, wz, wrest, r2, c, m, acc, gs, xs, qs, most,
        args_two.dest5(ArgDest.alt{two}, n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, x, y, wx, wy, t, r2, c, m, pc, kc, acc, gs, xs, qs, most, nv, hvs_t, ht_top, hto, hacc, hsp, hbool, hu, hvx, hvy, evx, evy, hiw0, hsi, hwords, hb0, at),
        +c1 => +m1 => +pc1 => +kc1 => hsi1 => hwords1 => hb1 => at1 =>
          jump.put5(Con{z, erest}, Con{wz, wrest}, n, top, two, ws_m, gs_r, pg, vs, acc2, cs, bank, f, t, r, c1, m1, pc1, kc1, acc, gs, xs, qs, most, nv,
            htop, hvs_t, ht_top,
            (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc2), 2n+i, elen2) : Li.Le(Ex.Out.top(Cd.Jump.put(Con{z, erest}, f, _, t, r)), top); htop2),
            hlen2, hlim2, hsp, hbool, hu, hvzr, hevr,
            (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc2), 2n+i, elen2) : InstrWordsOk(Ex.Out.xs(Cd.Jump.put(Con{z, erest}, f, _, t, r)), n); hiw2),
            hsi1, hwords1,
            (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc2), 2n+i, elen2) : Bl.Block(Ex.Out.xs(Cd.Jump.put(Con{z, erest}, f, _, t, r)), n, m1, pc1, kc1); hb1), at1))
    case Nil{} Con{wa, wb} _ _ _ _ h0 _ _:
      Empty.absurd(JumpOut5(Ct.Exps.budget(Nil{}), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Con{wa, wb}), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most), h0)
    case Con{ea, eb} Nil{} _ _ _ _ h0 _ _:
      Empty.absurd(JumpOut5(Ct.Exps.budget(Con{ea, eb}), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Nil{}), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most), h0)
    case Con{ea, Nil{}} Con{wa, Con{wb, wc}} _ _ _ _ Tuple{_, h0} _ _:
      Empty.absurd(JumpOut5(Ct.Exps.budget(Con{ea, Nil{}}), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, wc}}), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most), h0)
    case Con{ea, Con{eb, ec}} Con{wa, Nil{}} _ _ _ _ Tuple{_, h0} _ _:
      Empty.absurd(JumpOut5(Ct.Exps.budget(Con{ea, Con{eb, ec}}), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Con{wa, Nil{}}), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most), h0)
    case Con{ea, Con{eb, Nil{}}} Con{wa, Con{wb, Con{wc, wd}}} _ _ _ _ Tuple{_, Tuple{_, h0}} _ _:
      Empty.absurd(JumpOut5(Ct.Exps.budget(Con{ea, Con{eb, Nil{}}}), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, Con{wc, wd}}}), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most), h0)
    case Con{ea, Con{eb, Con{ec, ed}}} Con{wa, Con{wb, Nil{}}} _ _ _ _ Tuple{_, Tuple{_, h0}} _ _:
      Empty.absurd(JumpOut5(Ct.Exps.budget(Con{ea, Con{eb, Con{ec, ed}}}), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, Nil{}}}), cs, bank, Re.Number(n, f), c, m, acc, gs, xs, qs, most), h0)

# 4c.4 End-to-end goto.put.ok5 and goto.put.wrong5 (unified via GotoMode)
def TrapOut5(+bound: Nat, -c: Md.Cfg, +most: U32) -> Data:
  Sigma<&2, &2, Nat, k =>
    K.P2(L.Le(k, bound), {Md.Steps(k, c, most) == Md.Cfg.end{Oc.Outcome.no_result{}} : Md.Cfg})>

def trap.out5.chain(+b1: Nat, +b2: Nat, +bt: Nat, +c: Md.Cfg, +k1: Nat, +most: U32,
  +hle: L.Le(Nat.add(b1, b2), bt), +hk1: L.Le(k1, b1),
  h2: TrapOut5(b2, Md.Steps(k1, c, most), most)) -> TrapOut5(bt, c, most):
  (+k2, (+hk2, hend)) = h2
  (Nat.add(k1, k2),
    (K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bt, Ct.le.add(k1, b1, k2, b2, hk1, hk2), hle),
     Equal.trans(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Md.Cfg.end{Oc.Outcome.no_result{}},
       Hs.steps.add(k1, k2, c, most), hend)))

type GotoMode is Data:
  GotoMode.ok{}
  GotoMode.wrong{f_arity: U32}

def GotoMode.farity(gm: GotoMode, arity: U32) -> U32:
  match gm:
    case GotoMode.ok{}: arity
    case GotoMode.wrong{fa}: fa

def GotoMode.Extra(gm: GotoMode, +arity: U32) -> Data:
  match gm:
    case GotoMode.ok{}: Unit
    case GotoMode.wrong{+fa}: {U32.is_eq(fa, arity) == False{} : Bool}

def GotoMode.Out(gm: GotoMode, +bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +place: U32, -c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  match gm:
    case GotoMode.ok{}: JumpOut5(bound, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, c, m, acc, gs, xs, qs, most)
    case GotoMode.wrong{_}: TrapOut5(bound, c, most)

def goto_mode.chain(gm: GotoMode, +b1: Nat, +b2: Nat, +bt: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +place: U32, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: L.Le(Nat.add(b1, b2), bt), +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1),
  h2: GotoMode.Out(gm, b2, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, Md.Steps(k1, c, most), m1, acc, gs, xs, qs, most)) ->
  GotoMode.Out(gm, bt, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, c, m, acc, gs, xs, qs, most):
  match gm h2:
    case GotoMode.ok{} h: jump.out5.chain(b1, b2, bt, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, c, k1, m, m1, acc, gs, xs, qs, most, hle, hk1, s3_1, h)
    case GotoMode.wrong{_} h: trap.out5.chain(b1, b2, bt, c, k1, most, hle, hk1, h)

def goto_mode.args(+gm: GotoMode, +b1: Nat, +b2: Nat, +bt: Nat, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_mid: List<&2, Nt.Wd>, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +place: U32, +r2: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: L.Le(Nat.add(b1, b2), bt),
  h1: ArgsRes(n, top, two, ws_m, gs_r, pg, vs, acc_mid, cs, bank, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank), r2, b1, c, m, acc, gs, xs, qs, most),
  rec: @+c1: Md.Cfg -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 -> Bl.Same3(m, m1) ->
    StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most) ->
    St.Words(acc_mid, n, m1, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)) ->
    Bl.Block(Ex.Out.xs(r2), n, m1, pc1, kc1) ->
    Aw.At(c1, m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs) ->
    GotoMode.Out(gm, b2, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, c1, m1, acc, gs, xs, qs, most)) ->
  GotoMode.Out(gm, bt, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+pc1, (+kc1, (+hk1, (+s3_1, (hsi1, (hwords1, (hb1, at1))))))))) = h1
  goto_mode.chain(gm, b1, b2, bt, n, top, two, ws_m, gs_r, pg, ws_out, cs, bank, place, c, k1, m, m1, acc, gs, xs, qs, most, hle, hk1, s3_1,
    rec(Md.Steps(k1, c, most))(m1)(pc1)(kc1)(s3_1)(hsi1)(hwords1)(hb1)(at1))

def goto_mode.nil_fin(gm: GotoMode, +g: Nt.Exp, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +rg: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +kc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(g)), +s3_1: Bl.Same3(m, m1),
  +htop: Li.Le(1n, top), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top), +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hsi1: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most),
  +hi1: Sp.Inv(n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m1),
  hwords1: St.Words(acc_vs, n, m1, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hg1: Ct.RefVal(rg, n, place, gh, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hat1: F.At(m1, 3, place, GotoMode.farity(gm, arity)),
  +hex: GotoMode.Extra(gm, arity),
  hb1a: Bl.Block(Con{Cd.Instr{Ma.Op.goto{}, rg, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, Ex.Out.xs(r)}, n, m1, pc1, kc1),
  at1: Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  GotoMode.Out(gm, Nat.add(Ex.Exp.budget(g), 3n), n, top, two, ws_m, gs_r, pg, acc_vs, cs, bank, place, c, m, acc, gs, xs, qs, most):
  match gm hat1 hex:
    case GotoMode.ok{} hat1a _:
      jump.step5.fin(Ex.Exp.budget(g), Nat.add(Ex.Exp.budget(g), 3n), n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, place, c, k1, m, m1, acc, gs, xs, qs, most,
        Li.le([Ex.Exp.budget(g)], [], Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.a{Li.E.v{0n}, Li.E.k{3n}}, Unit{}, {==}), hk1, s3_1, hsi1,
        goto.step5(n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, acc_vs, cs, bank, rg, place, gh, arity, Ex.Out.xs(r),
          Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most, htop, state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), hvs, hacc, hsp,
          hi1, state_inv.r5(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), hwords1, hg1, hat1a, hb1a, at1))
    case GotoMode.wrong{+fa} hat1a ne:
      trap.out5.chain(Ex.Exp.budget(g), 3n, Nat.add(Ex.Exp.budget(g), 3n), c, k1, most, K.le.refl(Nat.add(Ex.Exp.budget(g), 3n)), hk1,
        Ct.goto.wrong.step(n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, rg, place, gh, arity, fa, Ex.Out.xs(r),
          Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most, htop, hsp, hi1, hg1, hat1a, ne, hb1a, at1))

def goto_mode.one_fin(gm: GotoMode, +g: Nt.Exp, +y: Nt.Exp, +wy: Nt.Wd, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +rg: Cd.Ref, +ry: Cd.Ref, +place: U32, +gh: U32, +yl: U32, +yh: U32, +arity: U32, +r: Cd.Out,
  +c: Md.Cfg, +k1: Nat, +k2: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc2: U32, +kc2: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(g)), +hk2: L.Le(k2, Ex.Exp.budget(y)), +s3_12: Bl.Same3(m, m2),
  +htop: Li.Le(1n, top), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top), +hfi: {N.fits(20n, List.length(&2, Nt.Wd, acc_vs)) == True{} : Bool},
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hg_nc: Ct.NonCell(rg), +hy_nc: Ct.NonCell(ry),
  +hsi2: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most),
  +hi2: Sp.Inv(n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m2),
  hwords2: St.Words(acc_vs, n, m2, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hg2: Ct.RefVal(rg, n, place, gh, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  rwy: Re.Is(n, wy, yl, yh),
  hy2: Ct.RefVal(ry, n, yl, yh, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hat2: F.At(m2, 3, place, GotoMode.farity(gm, arity)),
  +hex: GotoMode.Extra(gm, arity),
  hb2a: Bl.Block(Con{Cd.Instr{Ma.Op.goto_one{}, rg, ry, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Cd.Word32.k{arity}}, Ex.Out.xs(r)}, n, m2, pc2, kc2),
  at2: Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc2, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  GotoMode.Out(gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([y])), n, top, two, ws_m, gs_r, pg, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, c, m, acc, gs, xs, qs, most):
  match gm hat2 hex:
    case GotoMode.ok{} hat2a _:
      +sp = List.length(&2, Fr.Saved, cs)
      jump.step5.fin(Nat.add(Ex.Exp.budget(g), Ex.Exp.budget(y)), Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([y])), n, top, two, ws_m, gs_r, pg, vs, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, c, Nat.add(k1, k2), m, m2, acc, gs, xs, qs, most,
        Li.le([Ex.Exp.budget(g), Ex.Exp.budget(y)], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{2n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.k{2n}}, Li.E.k{3n}}}, Unit{}, {==}),
        Ct.le.add(k1, Ex.Exp.budget(g), k2, Ex.Exp.budget(y), hk1, hk2), s3_12, hsi2,
        goto_one.step5(n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, acc_vs, cs, bank, rg, ry, place, gh, arity, wy, Ex.Out.xs(r),
          Md.Steps(Nat.add(k1, k2), c, most), m2, pc2, kc2, acc, gs, xs, qs, most,
          state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), hvs, hsp, hacc, hfi, hg_nc, hy_nc, hi2, state_inv.r5(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), hwords2, hg2, (yl, (yh, (rwy, hy2))), hat2a, hb2a,
          (%Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
            Aw.At(_, m2, pc2, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs); at2)))
    case GotoMode.wrong{+fa} hat2a ne:
      +h23 = trap.out5.chain(Ex.Exp.budget(y), 3n, Nat.add(Ex.Exp.budget(y), 3n), Md.Steps(k1, c, most), k2, most, K.le.refl(Nat.add(Ex.Exp.budget(y), 3n)), hk2,
        Ct.goto_one.wrong.step(n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, rg, ry, List.length(&2, Nt.Wd, acc_vs), place, gh, yl, yh, arity, fa, Ex.Out.xs(r),
          Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc2, kc2, acc, gs, xs, qs, most, htop, hsp, hfi, hg_nc, hy_nc, hi2, hg2, hy2, hat2a, ne, hb2a, at2))
      trap.out5.chain(Ex.Exp.budget(g), Nat.add(Ex.Exp.budget(y), 3n), Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([y])), c, k1, most,
        Li.le([Ex.Exp.budget(g), Ex.Exp.budget(y)], [], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{3n}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.k{2n}}, Li.E.k{3n}}}, Unit{}, {==}), hk1, h23)

def goto.put.mode5.nil(+gm: GotoMode, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +wg: Nt.Wd, +place: U32, +arity: U32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  elo: @+lo: U32 -> @+hi: U32 -> Re.Is(n, wg, lo, hi) -> {lo == place : U32},
  hat: F.At(m, 3, place, GotoMode.farity(gm, arity)), +hex: GotoMode.Extra(gm, arity),
  +hsi: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hn: Ex.NeedRes(g, False{}, t, Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, Cd.Word32.k{arity}, r),
    n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, wg, Ex.Exp.budget(g), c, m, pc, acc, gs, xs, qs, most)) ->
  GotoMode.Out(gm, Nat.add(Ex.Exp.budget(g), 3n), n, top, two, ws_m, gs_r, pg, acc_vs, cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+gl, (+gh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rwg, (rmg, (rbg, (nag, (_, (_, (+hut, (_, (+hb1, at1)))))))))))))))))))) = hn
  +sp = List.length(&2, Fr.Saved, cs)
  +rg = Cd.Exp.ref(g, False{}, t)
  +r1 = Cd.Last(Ma.Op.goto{}, rg, Cd.Ref.any{}, 0n, Cd.Word32.k{arity}, r)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(g, False{}, t, r1)), Cd.Out.count(r1))
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.goto{}, rg, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}
  +hb1a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m1, pc1, kc1) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +hsi1 = state_inv.of_exp(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +hwords1 = words.same_mem.alt(acc_vs, n, sp, top, bank, m, m1, hacc, sm1, hwords)
  +eg = elo(gl)(gh)(rwg)
  +hg1 : Ct.RefVal(rg, n, place, gh, m1, Fr.Fp(sp, top, bank)) =
    (%eg : Ct.RefVal(rg, n, _, gh, m1, Fr.Fp(sp, top, bank));
     ref_val.of_match(rg, n, top, sp, bank, gl, gh, m1, Ct.inv.room(n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m1, hi1), hsp, ref_bound.mono(rg, Cd.Exp.next(g, False{}, t), top, hut, rbg), rmg, nag))
  +hat1 = Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, place), Me.Read(m, 3, place), Some{GotoMode.farity(gm, arity)}, Bl.same3.read(m, m1, place, s3_1), hat)
  goto_mode.nil_fin(gm, g, n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, rg, place, gh, arity, r, c, k1, m, m1, pc1, kc1, acc, gs, xs, qs, most,
    hk1, s3_1, htop, hvs, hacc, hsp, hsi1, hi1, hwords1, hg1, hat1, hex, hb1a, at1)

def goto.put.mode5.one.step2(+gm: GotoMode, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +y: Nt.Exp, +wy: Nt.Wd, +place: U32, +gh: U32, +arity: U32, +t: Nat, +r: Cd.Out,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(g)), +s3_1: Bl.Same3(m, m1),
  +htop: Li.Le(1n, top), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hlim: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), 32768n),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +rbg: Ex.RefBound(Cd.Exp.ref(g, False{}, t), Cd.Exp.next(g, False{}, t)),
  +nag: Ex.NotAny(Cd.Exp.ref(g, False{}, t)),
  +hg_nc: Ct.NonCell(Cd.Exp.ref(g, False{}, t)),
  rmg1: Ex.RefMatch(Cd.Exp.ref(g, False{}, t), n, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), place, gh),
  hat1: F.At(m1, 3, place, GotoMode.farity(gm, arity)), +hex: GotoMode.Extra(gm, arity),
  +hsi1: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most),
  hwords1: St.Words(acc_vs, n, m1, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hn2: Ex.NeedRes(y, False{}, Cd.Exp.next(g, False{}, t),
    Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, Cd.Exp.next(g, False{}, t)), List.length(&2, Nt.Wd, acc_vs), Cd.Word32.k{arity}, r),
    n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, wy, Ex.Exp.budget(y), Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most)) ->
  GotoMode.Out(gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([y])), n, top, two, ws_m, gs_r, pg, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+kc2, (+yl, (+yh, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (+hi2, (rwy, (rmy, (rby, (nay, (hlvy, (+huv, (+hvt, (_, (+hb2, at2)))))))))))))))))))) = hn2
  +sp = List.length(&2, Fr.Saved, cs)
  +u = Cd.Exp.next(g, False{}, t)
  +rg = Cd.Exp.ref(g, False{}, t)
  +ry = Cd.Exp.ref(y, False{}, u)
  +r2 = Cd.Last(Ma.Op.goto_one{}, rg, ry, List.length(&2, Nt.Wd, acc_vs), Cd.Word32.k{arity}, r)
  +pc2 = Ex.JumpTarget(pc1, Cd.Out.count(Cd.Exp.need(y, False{}, u, r2)), Cd.Out.count(r2))
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.goto_one{}, rg, ry, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Cd.Word32.k{arity}}
  +hb2a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m2, pc2, kc2) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +hsi2 = state_inv.of_exp(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m1, m2, most, sm2, hi2, hsi1)
  +hacc_le = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hwords2 = words.same_mem.alt(acc_vs, n, sp, top, bank, m1, m2, hacc_le, sm2, hwords1)
  +hu_top = K.le.trans(u, Cd.Exp.next(y, False{}, u), top, huv, hvt)
  +rmg2 = Ex.ref.match.keep_below(rg, n, m1, m2, Fr.Fp(sp, top, bank), u, place, gh, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rbg, rmg1)
  +hr2 = Ct.inv.room(n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m2, hi2)
  +hg2 = ref_val.of_match(rg, n, top, sp, bank, place, gh, m2, hr2, hsp, ref_bound.mono(rg, u, top, hu_top, rbg), rmg2, nag)
  +hy2 = ref_val.of_match(ry, n, top, sp, bank, yl, yh, m2, hr2, hsp, ref_bound.mono(ry, Cd.Exp.next(y, False{}, u), top, hvt, rby), rmy, nay)
  +hat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, place), Me.Read(m1, 3, place), Some{GotoMode.farity(gm, arity)}, Bl.same3.read(m1, m2, place, s3_2), hat1)
  +hfi = fits20.of_limit(List.length(&2, Nt.Wd, acc_vs), Li.le([List.length(&2, Nt.Wd, acc_vs)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{32768n}}], Li.E.v{0n}, Li.E.k{32768n}, (hlim, Unit{}), {==}))
  goto_mode.one_fin(gm, g, y, wy, n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, rg, ry, place, gh, yl, yh, arity, r, c, k1, k2, m, m2, pc2, kc2, acc, gs, xs, qs, most,
    hk1, hk2, Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
    htop, hvs, hacc, hfi, hsp, hg_nc, noncell.of_leaves(ry, hlvy), hsi2, hi2, hwords2, hg2, rwy, hy2, hat2, hex, hb2a, at2)

def goto.put.mode5.one.step1(+gm: GotoMode, +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +y: Nt.Exp, +wg: Nt.Wd, +wy: Nt.Wd, +place: U32, +arity: U32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top), +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_top: Li.Le(t, top),
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hlim: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), 32768n),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvy: {Nt.Exp.is_valid(y, nv) == True{} : Bool},
  +evy: {Nt.Exp.run(y, vs, ws_m, gs_r, pg) == Some{wy} : Maybe<&2, Nt.Wd>},
  +hoky: Ex.ExpOk(ScrubExp(y), n),
  elo: @+lo: U32 -> @+hi: U32 -> Re.Is(n, wg, lo, hi) -> {lo == place : U32},
  hat: F.At(m, 3, place, GotoMode.farity(gm, arity)), +hex: GotoMode.Extra(gm, arity),
  +hsi: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hn1: Ex.NeedRes(g, False{}, t,
    Cd.Exp.need(y, False{}, Cd.Exp.next(g, False{}, t),
      Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, Cd.Exp.next(g, False{}, t)), List.length(&2, Nt.Wd, acc_vs), Cd.Word32.k{arity}, r)),
    n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, wg, Ex.Exp.budget(g), c, m, pc, acc, gs, xs, qs, most)) ->
  GotoMode.Out(gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([y])), n, top, two, ws_m, gs_r, pg, Nt.Wds.snoc(acc_vs, wy), cs, bank, place, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+gl, (+gh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rwg, (rmg1, (rbg, (nag, (hlvg, (+htu, (+hut, (+htr1, (hb1, at1)))))))))))))))))))) = hn1
  +sp = List.length(&2, Fr.Saved, cs)
  +u = Cd.Exp.next(g, False{}, t)
  +rg = Cd.Exp.ref(g, False{}, t)
  +r2 = Cd.Last(Ma.Op.goto_one{}, rg, Cd.Exp.ref(y, False{}, u), List.length(&2, Nt.Wd, acc_vs), Cd.Word32.k{arity}, r)
  +r1 = Cd.Exp.need(y, False{}, u, r2)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(g, False{}, t, r1)), Cd.Out.count(r1))
  +hvs = K.le.trans(List.length(&2, Nt.Wd, vs), t, top, hvs_t, ht_top)
  +hvs_u = K.le.trans(List.length(&2, Nt.Wd, vs), t, u, hvs_t, htu)
  +hsi1 = state_inv.of_exp(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +hacc_le = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hwords1 = words.same_mem.alt(acc_vs, n, sp, top, bank, m, m1, hacc_le, sm1, hwords)
  +eg = elo(gl)(gh)(rwg)
  +rmg1p : Ex.RefMatch(rg, n, m1, Fr.Fp(sp, top, bank), place, gh) = (%eg : Ex.RefMatch(rg, n, m1, Fr.Fp(sp, top, bank), _, gh); rmg1)
  +hat1 = Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, place), Me.Read(m, 3, place), Some{GotoMode.farity(gm, arity)}, Bl.same3.read(m, m1, place, s3_1), hat)
  goto.put.mode5.one.step2(gm, n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, g, y, wy, place, gh, arity, t, r, c, k1, m, m1, pc1, acc, gs, xs, qs, most,
    hk1, s3_1, htop, hvs, hacc, hlim, hsp, rbg, nag, noncell.of_leaves(rg, hlvg), rmg1p, hat1, hex, hsi1, hwords1,
    exp.need.of_code(y, False{}, u, r2, n, top, two, ws_m, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wy, Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most, nv,
      state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hvs_u, hut, htr1, hsp, hbool, hu, hvy, hoky, evy, hi1, hb1, at1))

def goto.put.mode5(+gm: GotoMode, es: List<&2, Nt.Exp>, ws: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +wg: Nt.Wd, +place: U32, +arity: U32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top),
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Goto.put(es, g, Cd.Word32.k{arity}, List.length(&2, Nt.Wd, acc_vs), t, r)), top),
  +hlen: Li.Le(Nat.add(List.length(&2, Nt.Wd, acc_vs), List.length(&2, Nt.Wd, ws)), top),
  +hlim: Li.Le(Nat.add(List.length(&2, Nt.Wd, acc_vs), List.length(&2, Nt.Wd, ws)), 32768n),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvg: {Nt.Exp.is_valid(g, nv) == True{} : Bool},
  +hv: {Nt.Exp.all_valid(es, nv) == True{} : Bool},
  +evg: {Nt.Exp.run(g, vs, ws_m, gs_r, pg) == Some{wg} : Maybe<&2, Nt.Wd>},
  +hev: ExpsEval(es, ws, vs, ws_m, gs_r, pg),
  elo: @+lo: U32 -> @+hi: U32 -> Re.Is(n, wg, lo, hi) -> {lo == place : U32},
  hat: F.At(m, 3, place, GotoMode.farity(gm, arity)), +hex: GotoMode.Extra(gm, arity),
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Goto.put(es, g, Cd.Word32.k{arity}, List.length(&2, Nt.Wd, acc_vs), t, r)), n),
  +hsi: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Ex.Out.xs(Cd.Goto.put(es, g, Cd.Word32.k{arity}, List.length(&2, Nt.Wd, acc_vs), t, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  GotoMode.Out(gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(es)), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, ws), cs, bank, place, c, m, acc, gs, xs, qs, most):
  match es ws htop_o hlen hlim hv hev hiw hb:
    case Nil{} Nil{} hto hle _ _ _ hiw0 hb0:
      +hacc : Li.Le(List.length(&2, Nt.Wd, acc_vs), top) = (%K.add.zero(List.length(&2, Nt.Wd, acc_vs)) : Li.Le(_, top); hle)
      +hvs = K.le.trans(List.length(&2, Nt.Wd, vs), t, top, hvs_t, ht_top)
      +r1 = Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, Cd.Word32.k{arity}, r)
      +hokg = K.p2.fst(Ex.ExpOk(ScrubExp(g), n), InstrWordsOk(Ex.Out.xs(r), n),
        need.ok.one(g, False{}, t, Ma.Op.goto{}, Cd.Ref.any{}, 0, Cd.Word32.k{arity}, r, n, nv, hbool, hvg, hiw0))
      %Equal.sym(List<&2, Nt.Wd>, List.append(&2, Nt.Wd, acc_vs, Nil{}), acc_vs, K.app.nil(Nt.Wd, acc_vs)) :
        GotoMode.Out(gm, Nat.add(Ex.Exp.budget(g), 3n), n, top, two, ws_m, gs_r, pg, _, cs, bank, place, c, m, acc, gs, xs, qs, most)
      goto.put.mode5.nil(gm, n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, g, wg, place, arity, t, r, c, m, pc, acc, gs, xs, qs, most,
        htop, hvs, hacc, hsp, elo, hat, hex, hsi, hwords,
        exp.need.of_code(g, False{}, t, r1, n, top, two, ws_m, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wg, c, m, pc, kc, acc, gs, xs, qs, most, nv,
          state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hvs_t, ht_top, hto, hsp, hbool, hu, hvg, hokg, evg,
          state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb0, at))
    case Con{+y, Nil{}} Con{+wy, Nil{}} hto hle hli hv0 Tuple{evy, _} hiw0 hb0:
      +hvy = K.and.l(Nt.Exp.is_valid(y, nv), True{}, hv0)
      +hacc : Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top) = (%K.add.comm(List.length(&2, Nt.Wd, acc_vs), 1n) : Li.Le(_, top); hle)
      +hlim1 : Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), 32768n) = (%K.add.comm(List.length(&2, Nt.Wd, acc_vs), 1n) : Li.Le(_, 32768n); hli)
      +u = Cd.Exp.next(g, False{}, t)
      +r2 = Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), List.length(&2, Nt.Wd, acc_vs), Cd.Word32.k{arity}, r)
      +r1 = Cd.Exp.need(y, False{}, u, r2)
      +sg = need.ok.two(g, False{}, t, y, False{}, u, Ma.Op.goto_one{}, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Cd.Word32.k{arity}, r, n, nv, hbool, hvg, hvy, hiw0)
      +hokg = K.p2.fst(Ex.ExpOk(ScrubExp(g), n), K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n)), sg)
      +hoky = K.p2.fst(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n), K.p2.snd(Ex.ExpOk(ScrubExp(g), n), K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n)), sg))
      %Ct.snoc.app(acc_vs, wy) :
        GotoMode.Out(gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([y])), n, top, two, ws_m, gs_r, pg, _, cs, bank, place, c, m, acc, gs, xs, qs, most)
      goto.put.mode5.one.step1(gm, n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, g, y, wg, wy, place, arity, t, r, c, m, pc, acc, gs, xs, qs, most, nv,
        htop, hvs_t, ht_top, hacc, hlim1, hsp, hbool, hu, hvy, evy, hoky, elo, hat, hex, hsi, hwords,
        exp.need.of_code(g, False{}, t, r1, n, top, two, ws_m, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wg, c, m, pc, kc, acc, gs, xs, qs, most, nv,
          state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hvs_t, ht_top, hto, hsp, hbool, hu, hvg, hokg, evg,
          state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb0, at))
    case Con{+x, Con{+y, Nil{}}} Con{+wx, Con{+wy, Nil{}}} hto hle hli hv0 Tuple{evx, Tuple{evy, _}} hiw0 hb0:
      +i = List.length(&2, Nt.Wd, acc_vs)
      +hvx = K.and.l(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid([y], nv), hv0)
      +hvy_all = K.and.r(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid([y], nv), hv0)
      +hacc = Li.le([i, top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hle, Unit{}), {==})
      +acc1 = Nt.Wds.snoc(acc_vs, wx)
      +elen1 = Ct.snoc.len(acc_vs, wx)
      +hlen1 : Li.Le(Nat.add(List.length(&2, Nt.Wd, acc1), 1n), top) =
        (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc1), 1n+i, elen1) : Li.Le(Nat.add(_, 1n), top);
         Li.le([i, top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.v{1n}}], Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{1n}}, Li.E.v{1n}, (hle, Unit{}), {==}))
      +hlim1 : Li.Le(Nat.add(List.length(&2, Nt.Wd, acc1), 1n), 32768n) =
        (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc1), 1n+i, elen1) : Li.Le(Nat.add(_, 1n), 32768n);
         Li.le([i], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.k{32768n}}], Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{1n}}, Li.E.k{32768n}, (hli, Unit{}), {==}))
      +r2 = Cd.Goto.put([y], g, Cd.Word32.k{arity}, 1n+i, t, r)
      +htop2 = K.le.trans(Ex.Out.top(r2), Ex.Out.top(Cd.Args.one(Ma.Op.arg{}, x, i, t, r2)), top, out.top.args_one.ge(Ma.Op.arg{}, x, i, t, r2), hto)
      +hiw2 = K.p2.snd(Ex.ExpOk(ScrubExp(x), n), InstrWordsOk(Ex.Out.xs(r2), n),
        need.ok.one(x, True{}, t, Ma.Op.arg{}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}, r2, n, nv, hbool, hvx, hiw0))
      %Ct.app.snoc.cons(acc_vs, wx, [wy]) : GotoMode.Out(gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([x, y])), n, top, two, ws_m, gs_r, pg, _, cs, bank, place, c, m, acc, gs, xs, qs, most)
      goto_mode.args(gm, Nat.add(Ex.Exp.budget(x), 2n), Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([y])), Nat.add(Ex.Exp.budget(g), Ct.Exps.budget([x, y])),
        n, top, two, ws_m, gs_r, pg, vs, acc1, List.append(&2, Nt.Wd, acc1, [wy]), cs, bank, place, r2, c, m, acc, gs, xs, qs, most,
        Li.le([Ex.Exp.budget(g), Ex.Exp.budget(x), Ct.Exps.budget([y])], [],
          Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.k{2n}}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}},
          Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.k{2n}}, Li.E.v{2n}}}, Unit{}, {==}),
        args_one.dest5(ArgDest.alt{two}, n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, x, wx, t, r2, c, m, pc, kc, acc, gs, xs, qs, most, nv, hvs_t, ht_top, hto, hacc, hsp, hbool, hu, hvx, evx, hiw0, hsi, hwords, hb0, at),
        +c1 => +m1 => +pc1 => +kc1 => s3_1 => hsi1 => hwords1 => hb1 => at1 =>
          goto.put.mode5(gm, [y], [wy], n, top, two, ws_m, gs_r, pg, vs, acc1, cs, bank, g, wg, place, arity, t, r, c1, m1, pc1, kc1, acc, gs, xs, qs, most, nv,
            htop, hvs_t, ht_top,
            (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc1), 1n+i, elen1) : Li.Le(Ex.Out.top(Cd.Goto.put([y], g, Cd.Word32.k{arity}, _, t, r)), top); htop2),
            hlen1, hlim1, hsp, hbool, hu, hvg, hvy_all, evg, (evy, Unit{}), elo,
            Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, place), Me.Read(m, 3, place), Some{GotoMode.farity(gm, arity)}, Bl.same3.read(m, m1, place, s3_1), hat), hex,
            (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc1), 1n+i, elen1) : InstrWordsOk(Ex.Out.xs(Cd.Goto.put([y], g, Cd.Word32.k{arity}, _, t, r)), n); hiw2),
            hsi1, hwords1,
            (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc1), 1n+i, elen1) : Bl.Block(Ex.Out.xs(Cd.Goto.put([y], g, Cd.Word32.k{arity}, _, t, r)), n, m1, pc1, kc1); hb1), at1))
    case Con{+x, Con{+y, Con{+z, +erest}}} Con{+wx, Con{+wy, Con{+wz, +wrest}}} hto hle hli hv0 Tuple{evx, Tuple{evy, hevr}} hiw0 hb0:
      +i = List.length(&2, Nt.Wd, acc_vs)
      +hvx = K.and.l(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid(Con{y, Con{z, erest}}, nv), hv0)
      +hvyz = K.and.r(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid(Con{y, Con{z, erest}}, nv), hv0)
      +hvy = K.and.l(Nt.Exp.is_valid(y, nv), Nt.Exp.all_valid(Con{z, erest}, nv), hvyz)
      +hvzr = K.and.r(Nt.Exp.is_valid(y, nv), Nt.Exp.all_valid(Con{z, erest}, nv), hvyz)
      +hacc = Li.le([i, List.length(&2, Nt.Wd, wrest), top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{2n}, (hle, Unit{}), {==})
      +acc2 = Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy)
      +elen2 : {List.length(&2, Nt.Wd, acc2) == 2n+i : Nat} =
        Equal.trans(Nat, List.length(&2, Nt.Wd, acc2), 1n+List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), 2n+i,
          Ct.snoc.len(Nt.Wds.snoc(acc_vs, wx), wy), Equal.cong(Nat, Nat, k0 => 1n+k0, List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), 1n+i, Ct.snoc.len(acc_vs, wx)))
      +hlen2 : Li.Le(Nat.add(List.length(&2, Nt.Wd, acc2), 1n+List.length(&2, Nt.Wd, wrest)), top) =
        (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc2), 2n+i, elen2) : Li.Le(Nat.add(_, 1n+List.length(&2, Nt.Wd, wrest)), top);
         Li.le([i, List.length(&2, Nt.Wd, wrest), top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.v{2n}, (hle, Unit{}), {==}))
      +hlim2 : Li.Le(Nat.add(List.length(&2, Nt.Wd, acc2), 1n+List.length(&2, Nt.Wd, wrest)), 32768n) =
        (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc2), 2n+i, elen2) : Li.Le(Nat.add(_, 1n+List.length(&2, Nt.Wd, wrest)), 32768n);
         Li.le([i, List.length(&2, Nt.Wd, wrest)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.k{32768n}}], Li.E.a{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{32768n}, (hli, Unit{}), {==}))
      +r2 = Cd.Goto.put(Con{z, erest}, g, Cd.Word32.k{arity}, 2n+i, t, r)
      +htop2 = K.le.trans(Ex.Out.top(r2), Ex.Out.top(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, r2)), top, out.top.args_two.ge(Ma.Op.arg_two{}, x, y, i, t, r2), hto)
      +u = Cd.Exp.next(x, True{}, t)
      +ok2 = Cd.Exp.ok2(x, True{}, t)
      +hiw2 = K.p2.snd(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r2), n),
        K.p2.snd(Ex.ExpOk(ScrubExp(x), n), K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r2), n)),
          need.ok.two(x, True{}, t, y, ok2, u, Ma.Op.arg_two{}, 0, Cd.Word32.k{U32.from_nat(i)}, r2, n, nv, hbool, hvx, hvy, hiw0)))
      +evs : {List.append(&2, Nt.Wd, acc2, Con{wz, wrest}) == List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}}) : List<&2, Nt.Wd>} =
        Equal.trans(List<&2, Nt.Wd>,
          List.append(&2, Nt.Wd, acc2, Con{wz, wrest}),
          List.append(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx), Con{wy, Con{wz, wrest}}),
          List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}}),
          Ct.app.snoc.cons(Nt.Wds.snoc(acc_vs, wx), wy, Con{wz, wrest}),
          Ct.app.snoc.cons(acc_vs, wx, Con{wy, Con{wz, wrest}}))
      %evs : GotoMode.Out(gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(Con{x, Con{y, Con{z, erest}}})), n, top, two, ws_m, gs_r, pg, _, cs, bank, place, c, m, acc, gs, xs, qs, most)
      goto_mode.args(gm, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 2n)), Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(Con{z, erest})), Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(Con{x, Con{y, Con{z, erest}}})),
        n, top, two, ws_m, gs_r, pg, vs, acc2, List.append(&2, Nt.Wd, acc2, Con{wz, wrest}), cs, bank, place, r2, c, m, acc, gs, xs, qs, most,
        Li.le([Ex.Exp.budget(g), Ex.Exp.budget(x), Ex.Exp.budget(y), Ct.Exps.budget(Con{z, erest})], [],
          Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.k{2n}}}, Li.E.a{Li.E.v{0n}, Li.E.v{3n}}},
          Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.k{2n}}, Li.E.a{Li.E.a{Li.E.v{2n}, Li.E.k{2n}}, Li.E.v{3n}}}}, Unit{}, {==}),
        args_two.dest5(ArgDest.alt{two}, n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, x, y, wx, wy, t, r2, c, m, pc, kc, acc, gs, xs, qs, most, nv, hvs_t, ht_top, hto, hacc, hsp, hbool, hu, hvx, hvy, evx, evy, hiw0, hsi, hwords, hb0, at),
        +c1 => +m1 => +pc1 => +kc1 => s3_1 => hsi1 => hwords1 => hb1 => at1 =>
          goto.put.mode5(gm, Con{z, erest}, Con{wz, wrest}, n, top, two, ws_m, gs_r, pg, vs, acc2, cs, bank, g, wg, place, arity, t, r, c1, m1, pc1, kc1, acc, gs, xs, qs, most, nv,
            htop, hvs_t, ht_top,
            (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc2), 2n+i, elen2) : Li.Le(Ex.Out.top(Cd.Goto.put(Con{z, erest}, g, Cd.Word32.k{arity}, _, t, r)), top); htop2),
            hlen2, hlim2, hsp, hbool, hu, hvg, hvzr, evg, hevr, elo,
            Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, place), Me.Read(m, 3, place), Some{GotoMode.farity(gm, arity)}, Bl.same3.read(m, m1, place, s3_1), hat), hex,
            (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc2), 2n+i, elen2) : InstrWordsOk(Ex.Out.xs(Cd.Goto.put(Con{z, erest}, g, Cd.Word32.k{arity}, _, t, r)), n); hiw2),
            hsi1, hwords1,
            (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc2), 2n+i, elen2) : Bl.Block(Ex.Out.xs(Cd.Goto.put(Con{z, erest}, g, Cd.Word32.k{arity}, _, t, r)), n, m1, pc1, kc1); hb1), at1))
    case Nil{} Con{wa, wb} _ _ _ _ h0 _ _:
      Empty.absurd(GotoMode.Out(gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(Nil{})), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Con{wa, wb}), cs, bank, place, c, m, acc, gs, xs, qs, most), h0)
    case Con{ea, eb} Nil{} _ _ _ _ h0 _ _:
      Empty.absurd(GotoMode.Out(gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(Con{ea, eb})), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Nil{}), cs, bank, place, c, m, acc, gs, xs, qs, most), h0)
    case Con{ea, Nil{}} Con{wa, Con{wb, wc}} _ _ _ _ Tuple{_, h0} _ _:
      Empty.absurd(GotoMode.Out(gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(Con{ea, Nil{}})), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, wc}}), cs, bank, place, c, m, acc, gs, xs, qs, most), h0)
    case Con{ea, Con{eb, ec}} Con{wa, Nil{}} _ _ _ _ Tuple{_, h0} _ _:
      Empty.absurd(GotoMode.Out(gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(Con{ea, Con{eb, ec}})), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Con{wa, Nil{}}), cs, bank, place, c, m, acc, gs, xs, qs, most), h0)
    case Con{ea, Con{eb, Nil{}}} Con{wa, Con{wb, Con{wc, wd}}} _ _ _ _ Tuple{_, Tuple{_, h0}} _ _:
      Empty.absurd(GotoMode.Out(gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(Con{ea, Con{eb, Nil{}}})), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, Con{wc, wd}}}), cs, bank, place, c, m, acc, gs, xs, qs, most), h0)
    case Con{ea, Con{eb, Con{ec, ed}}} Con{wa, Con{wb, Nil{}}} _ _ _ _ Tuple{_, Tuple{_, h0}} _ _:
      Empty.absurd(GotoMode.Out(gm, Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(Con{ea, Con{eb, Con{ec, ed}}})), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, Nil{}}}), cs, bank, place, c, m, acc, gs, xs, qs, most), h0)

# LAW: End-to-end Cd.Goto.put (arity match) preserving StateInv in 1 <= k <= budget(g) + Exps.budget(es) steps
def goto.put.ok5(es: List<&2, Nt.Exp>, ws: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +wg: Nt.Wd, +place: U32, +arity: U32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top),
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Goto.put(es, g, Cd.Word32.k{arity}, List.length(&2, Nt.Wd, acc_vs), t, r)), top),
  +hlen: Li.Le(Nat.add(List.length(&2, Nt.Wd, acc_vs), List.length(&2, Nt.Wd, ws)), top),
  +hlim: Li.Le(Nat.add(List.length(&2, Nt.Wd, acc_vs), List.length(&2, Nt.Wd, ws)), 32768n),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvg: {Nt.Exp.is_valid(g, nv) == True{} : Bool},
  +hv: {Nt.Exp.all_valid(es, nv) == True{} : Bool},
  +evg: {Nt.Exp.run(g, vs, ws_m, gs_r, pg) == Some{wg} : Maybe<&2, Nt.Wd>},
  +hev: ExpsEval(es, ws, vs, ws_m, gs_r, pg),
  elo: @+lo: U32 -> @+hi: U32 -> Re.Is(n, wg, lo, hi) -> {lo == place : U32},
  hat: F.At(m, 3, place, arity),
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Goto.put(es, g, Cd.Word32.k{arity}, List.length(&2, Nt.Wd, acc_vs), t, r)), n),
  +hsi: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Ex.Out.xs(Cd.Goto.put(es, g, Cd.Word32.k{arity}, List.length(&2, Nt.Wd, acc_vs), t, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  JumpOut5(Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(es)), n, top, two, ws_m, gs_r, pg, List.append(&2, Nt.Wd, acc_vs, ws), cs, bank, place, c, m, acc, gs, xs, qs, most):
  goto.put.mode5(GotoMode.ok{}, es, ws, n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, g, wg, place, arity, t, r, c, m, pc, kc, acc, gs, xs, qs, most, nv,
    htop, hvs_t, ht_top, htop_o, hlen, hlim, hsp, hbool, hu, hvg, hv, evg, hev, elo, hat, Unit{}, hiw, hsi, hwords, hb, at)

# LAW: End-to-end Cd.Goto.put (arity mismatch) traps with Outcome.no_result in <= budget(g) + Exps.budget(es) steps
def goto.put.wrong5(es: List<&2, Nt.Exp>, ws: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Nt.Exp, +wg: Nt.Wd, +place: U32, +arity: U32, +f_arity: U32, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top),
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Goto.put(es, g, Cd.Word32.k{arity}, List.length(&2, Nt.Wd, acc_vs), t, r)), top),
  +hlen: Li.Le(Nat.add(List.length(&2, Nt.Wd, acc_vs), List.length(&2, Nt.Wd, ws)), top),
  +hlim: Li.Le(Nat.add(List.length(&2, Nt.Wd, acc_vs), List.length(&2, Nt.Wd, ws)), 32768n),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvg: {Nt.Exp.is_valid(g, nv) == True{} : Bool},
  +hv: {Nt.Exp.all_valid(es, nv) == True{} : Bool},
  +evg: {Nt.Exp.run(g, vs, ws_m, gs_r, pg) == Some{wg} : Maybe<&2, Nt.Wd>},
  +hev: ExpsEval(es, ws, vs, ws_m, gs_r, pg),
  elo: @+lo: U32 -> @+hi: U32 -> Re.Is(n, wg, lo, hi) -> {lo == place : U32},
  hat: F.At(m, 3, place, f_arity), +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Goto.put(es, g, Cd.Word32.k{arity}, List.length(&2, Nt.Wd, acc_vs), t, r)), n),
  +hsi: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
  hb: Bl.Block(Ex.Out.xs(Cd.Goto.put(es, g, Cd.Word32.k{arity}, List.length(&2, Nt.Wd, acc_vs), t, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  TrapOut5(Nat.add(Ex.Exp.budget(g), Ct.Exps.budget(es)), c, most):
  goto.put.mode5(GotoMode.wrong{f_arity}, es, ws, n, top, two, ws_m, gs_r, pg, vs, acc_vs, cs, bank, g, wg, place, arity, t, r, c, m, pc, kc, acc, gs, xs, qs, most, nv,
    htop, hvs_t, ht_top, htop_o, hlen, hlim, hsp, hbool, hu, hvg, hv, evg, hev, elo, hat, ne, hiw, hsi, hwords, hb, at)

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
    (Li.le([k1, k2], [Li.Two{Li.E.k{1n}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (hge2, Unit{}), {==}),
     (K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bt, Ct.le.add(k1, b1, k2, b2, hk1, hk2), hle),
      (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
       (hdat, (hbr, (hsi2,
        %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
          Aw.At(_, m2, U32.add(place, 1), U32.from_nat(Fr.Fp(1n+sp, top, False{})), U32.from_nat(Fr.Alt(1n+sp, top, False{})), U32.from_nat(1n+sp), two, acc, gs, xs, qs);
        at2))))))))))

def call.step5.fin(+b1: Nat, +bt: Nat, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +ws_out: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +d: Nat, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +kc2: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: L.Le(Nat.add(b1, 2n), bt), +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1),
  +hsi1: StateInv(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most),
  hbr1: Bl.Block(Ex.Out.xs(r), n, m1, U32.add(pc1, 4), kc2),
  hs: Sigma<&2, &2, Nat, k2 => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(1n, k2),
      K.P2(L.Le(k2, 2n),
        K.P2(Bl.Same3(m1, m2),
          K.P2(Ct.Same125(m1, m2),
            K.P2(F.At(m2, 3, U32.add(pc1, 3), U32.from_nat(d)),
              K.P2(Sp.Inv(n, top, U32.from_nat(Nat.double(top)), Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, ws_out, Con{Fr.Saved{pc1, bank, vs}, cs}, False{}, m2),
                Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, U32.add(place, 1), U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, cs), top, False{})), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, cs), top, False{})), U32.from_nat(1n+List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)))))))>>) ->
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
  +hacc: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top),
  +hlim: Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), 32768n),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  hn: Ex.NeedRes(x, False{}, t, Cd.Out.uses(Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.const{wl, wh}, List.length(&2, Nt.Wd, acc_vs), Cd.Word32.k{U32.from_nat(d)}, r), d),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, wx, Ex.Exp.budget(x), c, m, pc, acc, gs, xs, qs, most)) ->
  CallOut5(Ct.Exps.budget([x]), n, top, ws_m, gs_r, pg, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rwx, (rmx, (rbx, (nax, (hlvx, (_, (+hut, (_, (+hb1, at1)))))))))))))))))))) = hn
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +rx = Cd.Exp.ref(x, False{}, t)
  +r1 = Cd.Out.uses(Cd.Last(Ma.Op.call_one{}, rx, Cd.Ref.const{wl, wh}, List.length(&2, Nt.Wd, acc_vs), Cd.Word32.k{U32.from_nat(d)}, r), d)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, False{}, t, r1)), Cd.Out.count(r1))
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.call_one{}, rx, Cd.Ref.const{wl, wh}, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Cd.Word32.k{U32.from_nat(d)}}
  +e1 = Equal.trans(List<&2, Cd.Instr>, Ex.Out.xs(r1), Ex.Out.xs(Cd.Out.ins(r, ins0)), Con{ins0, Ex.Out.xs(r)}, Ex.out.xs.uses(Cd.Out.ins(r, ins0), d), Ex.out.xs.ins(r, ins0))
  +hb1a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m1, pc1, kc1) = (%e1 : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +hsi1 = state_inv.of_exp(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +hacc_le = Li.le([List.length(&2, Nt.Wd, acc_vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hacc, Unit{}), {==})
  +hwords1 = words.same_mem.next(acc_vs, n, sp, top, bank, m, m1, hsp, hacc_le, sm1, hwords)
  +hx1 = ref_holds.of_match(rx, n, top, sp, bank, wx, xl, xh, m1, Ct.inv.room(n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m1, hi1), hsp1, ref_bound.mono(rx, Cd.Exp.next(x, False{}, t), top, hut, rbx), rwx, rmx, nax)
  +hfi = fits20.of_limit(List.length(&2, Nt.Wd, acc_vs), Li.le([List.length(&2, Nt.Wd, acc_vs)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{32768n}}], Li.E.v{0n}, Li.E.k{32768n}, (hlim, Unit{}), {==}))
  +hbr1 = block.tail(Ma.Op.call_one{}, rx, Cd.Ref.const{wl, wh}, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Cd.Word32.k{U32.from_nat(d)}, Ex.Out.xs(r), n, m1, pc1, kc1, hb1a)
  +kc2 = U32.add(kc1, Bl.Mode.consts(Cd.Ref.mode(rx, U32.sub(kc1, pc1)), Cd.Ref.mode(Cd.Ref.const{wl, wh}, U32.add(U32.sub(kc1, pc1), Cd.Mode.size(Cd.Ref.mode(rx, U32.sub(kc1, pc1)))))))
  call.step5.fin(Ex.Exp.budget(x), Ct.Exps.budget([x]), n, top, ws_m, gs_r, pg, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, Re.Number(n, wl), d, r, c, k1, m, m1, pc1, kc2, acc, gs, xs, qs, most,
    Li.le([Ex.Exp.budget(x)], [], Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.k{3n}}, Unit{}, {==}), hk1, s3_1, hsi1, hbr1,
    call_one.step5(n, top, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, acc_vs, cs, bank, rx, Cd.Ref.const{wl, wh}, Re.Number(n, wl), Re.Number(n, wh), d, wx, Ex.Out.xs(r),
      Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most, state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hvs, hacc, hsp, hfi, noncell.of_leaves(rx, hlvx), Unit{}, hi1, state_inv.r5(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), hwords1, hx1, ({==}, {==}), hb1a, at1))

def call.put5.two(+n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +d: Nat, +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +r: Cd.Out, +r2: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  h1: ArgsRes(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, vs, Nt.Wds.snoc(acc_vs, wx), cs, bank, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top), r2, Nat.add(Ex.Exp.budget(x), 2n), c, m, acc, gs, xs, qs, most),
  rec: @+c1: Md.Cfg -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    StateInv(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most) ->
    St.Words(Nt.Wds.snoc(acc_vs, wx), n, m1, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)) ->
    Bl.Block(Ex.Out.xs(r2), n, m1, pc1, kc1) ->
    Aw.At(c1, m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs) ->
    CallOut5(Ct.Exps.budget([y]), n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx), [wy]), cs, bank, place, d, r, c1, m1, acc, gs, xs, qs, most)) ->
  CallOut5(Ct.Exps.budget([x, y]), n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, acc_vs, [wx, wy]), cs, bank, place, d, r, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+pc1, (+kc1, (+hk1, (+s3_1, (hsi1, (hwords1, (hb1, at1))))))))) = h1
  %Ct.app.snoc.cons(acc_vs, wx, [wy]) : CallOut5(Ct.Exps.budget([x, y]), n, top, ws_m, gs_r, pg, vs, _, cs, bank, place, d, r, c, m, acc, gs, xs, qs, most)
  call.out5.chain(Nat.add(Ex.Exp.budget(x), 2n), Ct.Exps.budget([y]), Ct.Exps.budget([x, y]),
    n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx), [wy]), cs, bank, place, d, r, c, k1, m, m1, acc, gs, xs, qs, most,
    K.le.refl(Ct.Exps.budget([x, y])), hk1, s3_1, rec(Md.Steps(k1, c, most))(m1)(pc1)(kc1)(hsi1)(hwords1)(hb1)(at1))

def call.put5.cons(+n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +place: U32, +d: Nat, +x: Nt.Exp, +y: Nt.Exp, +z: Nt.Exp, +erest: List<&2, Nt.Exp>,
  +wx: Nt.Wd, +wy: Nt.Wd, +wz: Nt.Wd, +wrest: List<&2, Nt.Wd>, +r: Cd.Out, +r2: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  h1: ArgsRes(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, vs, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), cs, bank, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top), r2, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 2n)), c, m, acc, gs, xs, qs, most),
  rec: @+c1: Md.Cfg -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    StateInv(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most) ->
    St.Words(Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), n, m1, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)) ->
    Bl.Block(Ex.Out.xs(r2), n, m1, pc1, kc1) ->
    Aw.At(c1, m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs) ->
    CallOut5(Ct.Exps.budget(Con{z, erest}), n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}), cs, bank, place, d, r, c1, m1, acc, gs, xs, qs, most)) ->
  CallOut5(Ct.Exps.budget(Con{x, Con{y, Con{z, erest}}}), n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}}), cs, bank, place, d, r, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+pc1, (+kc1, (+hk1, (+s3_1, (hsi1, (hwords1, (hb1, at1))))))))) = h1
  +evs : {List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}) == List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}}) : List<&2, Nt.Wd>} =
    Equal.trans(List<&2, Nt.Wd>,
      List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}),
      List.append(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx), Con{wy, Con{wz, wrest}}),
      List.append(&2, Nt.Wd, acc_vs, Con{wx, Con{wy, Con{wz, wrest}}}),
      Ct.app.snoc.cons(Nt.Wds.snoc(acc_vs, wx), wy, Con{wz, wrest}),
      Ct.app.snoc.cons(acc_vs, wx, Con{wy, Con{wz, wrest}}))
  %evs : CallOut5(Ct.Exps.budget(Con{x, Con{y, Con{z, erest}}}), n, top, ws_m, gs_r, pg, vs, _, cs, bank, place, d, r, c, m, acc, gs, xs, qs, most)
  call.out5.chain(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 2n)), Ct.Exps.budget(Con{z, erest}), Ct.Exps.budget(Con{x, Con{y, Con{z, erest}}}),
    n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy), Con{wz, wrest}), cs, bank, place, d, r, c, k1, m, m1, acc, gs, xs, qs, most,
    Li.le([Ex.Exp.budget(x), Ex.Exp.budget(y), Ct.Exps.budget(Con{z, erest})], [],
      Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{2n}}}, Li.E.v{2n}},
      Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.k{2n}}, Li.E.v{2n}}}, Unit{}, {==}),
    hk1, s3_1, rec(Md.Steps(k1, c, most))(m1)(pc1)(kc1)(hsi1)(hwords1)(hb1)(at1))

# LAW: End-to-end Cd.Call.put simulation preserving StateInv in 1 <= k <= Ct.Exps.budget(es) steps
def call.put5(es: List<&2, Nt.Exp>, ws: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +wl: Cd.Word32, +wh: Cd.Word32, +d: Nat, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top),
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Call.put(es, Cd.Ref.const{wl, wh}, d, List.length(&2, Nt.Wd, acc_vs), t, r)), top),
  +hlen: Li.Le(Nat.add(List.length(&2, Nt.Wd, acc_vs), List.length(&2, Nt.Wd, ws)), top),
  +hlim: Li.Le(Nat.add(List.length(&2, Nt.Wd, acc_vs), List.length(&2, Nt.Wd, ws)), 32768n),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Nt.Exp.all_valid(es, nv) == True{} : Bool},
  +hev: ExpsEval(es, ws, vs, ws_m, gs_r, pg),
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Call.put(es, Cd.Ref.const{wl, wh}, d, List.length(&2, Nt.Wd, acc_vs), t, r)), n),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  hb: Bl.Block(Ex.Out.xs(Cd.Call.put(es, Cd.Ref.const{wl, wh}, d, List.length(&2, Nt.Wd, acc_vs), t, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  CallOut5(Ct.Exps.budget(es), n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, acc_vs, ws), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most):
  match es ws htop_o hlen hlim hv hev hiw hb:
    case Nil{} Nil{} _ hle _ _ _ _ hb0:
      +two = U32.from_nat(Nat.double(top))
      +ins0 : Cd.Instr = Cd.Instr{Ma.Op.call{}, Cd.Ref.any{}, Cd.Ref.const{wl, wh}, 0, Cd.Word32.k{U32.from_nat(d)}}
      +e0 = Equal.trans(List<&2, Cd.Instr>, Ex.Out.xs(Cd.Out.uses(Cd.Out.ins(r, ins0), d)), Ex.Out.xs(Cd.Out.ins(r, ins0)), Con{ins0, Ex.Out.xs(r)}, Ex.out.xs.uses(Cd.Out.ins(r, ins0), d), Ex.out.xs.ins(r, ins0))
      +hb0a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m, pc, kc) = (%e0 : Bl.Block(_, n, m, pc, kc); hb0)
      +hacc : Li.Le(List.length(&2, Nt.Wd, acc_vs), top) = (%K.add.zero(List.length(&2, Nt.Wd, acc_vs)) : Li.Le(_, top); hle)
      +hvs = K.le.trans(List.length(&2, Nt.Wd, vs), t, top, hvs_t, ht_top)
      %Equal.sym(List<&2, Nt.Wd>, List.append(&2, Nt.Wd, acc_vs, Nil{}), acc_vs, K.app.nil(Nt.Wd, acc_vs)) :
        CallOut5(3n, n, top, ws_m, gs_r, pg, vs, _, cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most)
      +hbr0 = block.tail(Ma.Op.call{}, Cd.Ref.any{}, Cd.Ref.const{wl, wh}, 0, Cd.Word32.k{U32.from_nat(d)}, Ex.Out.xs(r), n, m, pc, kc, hb0a)
      +kc_after = U32.add(kc, Bl.Mode.consts(Cd.Ref.mode(Cd.Ref.any{}, U32.sub(kc, pc)), Cd.Ref.mode(Cd.Ref.const{wl, wh}, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(Cd.Ref.any{}, U32.sub(kc, pc)))))))
      call.step5.fin(0n, 3n, n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, Re.Number(n, wl), d, r, c, 0n, m, m, pc, kc_after, acc, gs, xs, qs, most, {==}, {==}, {==}, hsi, hbr0,
        call.step5(n, top, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, acc_vs, cs, bank, Cd.Ref.const{wl, wh}, Re.Number(n, wl), Re.Number(n, wh), d, Ex.Out.xs(r),
          c, m, pc, kc, acc, gs, xs, qs, most, htop, state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hvs, hacc, hsp, Unit{},
          state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), state_inv.r5(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hwords, ({==}, {==}), hb0a, at))
    case Con{+x, Nil{}} Con{+wx, Nil{}} hto hle hli hv0 Tuple{evx, _} hiw0 hb0:
      +two = U32.from_nat(Nat.double(top))
      +hsp1 = Li.le([List.length(&2, Fr.Saved, cs)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
      +hvx = K.and.l(Nt.Exp.is_valid(x, nv), True{}, hv0)
      +hacc : Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), top) = (%K.add.comm(List.length(&2, Nt.Wd, acc_vs), 1n) : Li.Le(_, top); hle)
      +hlim1 : Li.Le(1n+List.length(&2, Nt.Wd, acc_vs), 32768n) = (%K.add.comm(List.length(&2, Nt.Wd, acc_vs), 1n) : Li.Le(_, 32768n); hli)
      +hvs = K.le.trans(List.length(&2, Nt.Wd, vs), t, top, hvs_t, ht_top)
      +r1 = Cd.Out.uses(Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.const{wl, wh}, List.length(&2, Nt.Wd, acc_vs), Cd.Word32.k{U32.from_nat(d)}, r), d)
      +hokx = K.p2.fst(Ex.ExpOk(ScrubExp(x), n), InstrWordsOk(Ex.Out.xs(r), n),
        need.ok.one.uses(x, False{}, t, Ma.Op.call_one{}, Cd.Ref.const{wl, wh}, U32.from_nat(List.length(&2, Nt.Wd, acc_vs)), Cd.Word32.k{U32.from_nat(d)}, d, r, n, nv, hbool, hvx, hiw0))
      %Ct.snoc.app(acc_vs, wx) :
        CallOut5(Ct.Exps.budget([x]), n, top, ws_m, gs_r, pg, vs, _, cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most)
      call.put5.one(n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, wl, wh, d, x, wx, t, r, c, m, pc, acc, gs, xs, qs, most, hvs, hacc, hlim1, hsp, hsi, hwords,
        exp.need.of_code(x, False{}, t, r1, n, top, two, ws_m, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wx, c, m, pc, kc, acc, gs, xs, qs, most, nv,
          state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hvs_t, ht_top, hto, hsp1, hbool, hu, hvx, hokx, evx,
          state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb0, at))
    case Con{+x, Con{+y, Nil{}}} Con{+wx, Con{+wy, Nil{}}} hto hle hli hv0 Tuple{evx, Tuple{evy, _}} hiw0 hb0:
      +i = List.length(&2, Nt.Wd, acc_vs)
      +hvx = K.and.l(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid([y], nv), hv0)
      +hvy_all = K.and.r(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid([y], nv), hv0)
      +hacc = Li.le([i, top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hle, Unit{}), {==})
      +acc1 = Nt.Wds.snoc(acc_vs, wx)
      +elen1 = Ct.snoc.len(acc_vs, wx)
      +hlen1 : Li.Le(Nat.add(List.length(&2, Nt.Wd, acc1), 1n), top) =
        (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc1), 1n+i, elen1) : Li.Le(Nat.add(_, 1n), top);
         Li.le([i, top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.v{1n}}], Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{1n}}, Li.E.v{1n}, (hle, Unit{}), {==}))
      +hlim1 : Li.Le(Nat.add(List.length(&2, Nt.Wd, acc1), 1n), 32768n) =
        (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc1), 1n+i, elen1) : Li.Le(Nat.add(_, 1n), 32768n);
         Li.le([i], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.k{32768n}}], Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{1n}}, Li.E.k{32768n}, (hli, Unit{}), {==}))
      +r2 = Cd.Call.put([y], Cd.Ref.const{wl, wh}, d, 1n+i, t, r)
      +htop2 = K.le.trans(Ex.Out.top(r2), Ex.Out.top(Cd.Args.one(Ma.Op.call_arg{}, x, i, t, r2)), top, out.top.args_one.ge(Ma.Op.call_arg{}, x, i, t, r2), hto)
      +hiw2 = K.p2.snd(Ex.ExpOk(ScrubExp(x), n), InstrWordsOk(Ex.Out.xs(r2), n),
        need.ok.one(x, True{}, t, Ma.Op.call_arg{}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}, r2, n, nv, hbool, hvx, hiw0))
      call.put5.two(n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, Re.Number(n, wl), d, x, y, wx, wy, r, r2, c, m, acc, gs, xs, qs, most,
        args_one.dest5(ArgDest.next{}, n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, x, wx, t, r2, c, m, pc, kc, acc, gs, xs, qs, most, nv, hvs_t, ht_top, hto, hacc, hsp, hbool, hu, hvx, evx, hiw0, hsi, hwords, hb0, at),
        +c1 => +m1 => +pc1 => +kc1 => hsi1 => hwords1 => hb1 => at1 =>
          call.put5([y], [wy], n, top, ws_m, gs_r, pg, vs, acc1, cs, bank, wl, wh, d, t, r, c1, m1, pc1, kc1, acc, gs, xs, qs, most, nv,
            htop, hvs_t, ht_top,
            (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc1), 1n+i, elen1) : Li.Le(Ex.Out.top(Cd.Call.put([y], Cd.Ref.const{wl, wh}, d, _, t, r)), top); htop2),
            hlen1, hlim1, hsp, hbool, hu, hvy_all, (evy, Unit{}),
            (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc1), 1n+i, elen1) : InstrWordsOk(Ex.Out.xs(Cd.Call.put([y], Cd.Ref.const{wl, wh}, d, _, t, r)), n); hiw2),
            hsi1, hwords1,
            (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc1), 1n+i, elen1) : Bl.Block(Ex.Out.xs(Cd.Call.put([y], Cd.Ref.const{wl, wh}, d, _, t, r)), n, m1, pc1, kc1); hb1), at1))
    case Con{+x, Con{+y, Con{+z, +erest}}} Con{+wx, Con{+wy, Con{+wz, +wrest}}} hto hle hli hv0 Tuple{evx, Tuple{evy, hevr}} hiw0 hb0:
      +i = List.length(&2, Nt.Wd, acc_vs)
      +hvx = K.and.l(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid(Con{y, Con{z, erest}}, nv), hv0)
      +hvyz = K.and.r(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid(Con{y, Con{z, erest}}, nv), hv0)
      +hvy = K.and.l(Nt.Exp.is_valid(y, nv), Nt.Exp.all_valid(Con{z, erest}, nv), hvyz)
      +hvzr = K.and.r(Nt.Exp.is_valid(y, nv), Nt.Exp.all_valid(Con{z, erest}, nv), hvyz)
      +hacc = Li.le([i, List.length(&2, Nt.Wd, wrest), top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{2n}, (hle, Unit{}), {==})
      +acc2 = Nt.Wds.snoc(Nt.Wds.snoc(acc_vs, wx), wy)
      +elen2 : {List.length(&2, Nt.Wd, acc2) == 2n+i : Nat} =
        Equal.trans(Nat, List.length(&2, Nt.Wd, acc2), 1n+List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), 2n+i,
          Ct.snoc.len(Nt.Wds.snoc(acc_vs, wx), wy), Equal.cong(Nat, Nat, k0 => 1n+k0, List.length(&2, Nt.Wd, Nt.Wds.snoc(acc_vs, wx)), 1n+i, Ct.snoc.len(acc_vs, wx)))
      +hlen2 : Li.Le(Nat.add(List.length(&2, Nt.Wd, acc2), 1n+List.length(&2, Nt.Wd, wrest)), top) =
        (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc2), 2n+i, elen2) : Li.Le(Nat.add(_, 1n+List.length(&2, Nt.Wd, wrest)), top);
         Li.le([i, List.length(&2, Nt.Wd, wrest), top], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.v{2n}, (hle, Unit{}), {==}))
      +hlim2 : Li.Le(Nat.add(List.length(&2, Nt.Wd, acc2), 1n+List.length(&2, Nt.Wd, wrest)), 32768n) =
        (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc2), 2n+i, elen2) : Li.Le(Nat.add(_, 1n+List.length(&2, Nt.Wd, wrest)), 32768n);
         Li.le([i, List.length(&2, Nt.Wd, wrest)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}, Li.E.k{32768n}}], Li.E.a{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{32768n}, (hli, Unit{}), {==}))
      +r2 = Cd.Call.put(Con{z, erest}, Cd.Ref.const{wl, wh}, d, 2n+i, t, r)
      +htop2 = K.le.trans(Ex.Out.top(r2), Ex.Out.top(Cd.Args.two(Ma.Op.call_arg_two{}, x, y, i, t, r2)), top, out.top.args_two.ge(Ma.Op.call_arg_two{}, x, y, i, t, r2), hto)
      +u = Cd.Exp.next(x, True{}, t)
      +ok2 = Cd.Exp.ok2(x, True{}, t)
      +hiw2 = K.p2.snd(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r2), n),
        K.p2.snd(Ex.ExpOk(ScrubExp(x), n), K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r2), n)),
          need.ok.two(x, True{}, t, y, ok2, u, Ma.Op.call_arg_two{}, 0, Cd.Word32.k{U32.from_nat(i)}, r2, n, nv, hbool, hvx, hvy, hiw0)))
      call.put5.cons(n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, Re.Number(n, wl), d, x, y, z, erest, wx, wy, wz, wrest, r, r2, c, m, acc, gs, xs, qs, most,
        args_two.dest5(ArgDest.next{}, n, top, ws_m, gs_r, pg, vs, acc_vs, cs, bank, x, y, wx, wy, t, r2, c, m, pc, kc, acc, gs, xs, qs, most, nv, hvs_t, ht_top, hto, hacc, hsp, hbool, hu, hvx, hvy, evx, evy, hiw0, hsi, hwords, hb0, at),
        +c1 => +m1 => +pc1 => +kc1 => hsi1 => hwords1 => hb1 => at1 =>
          call.put5(Con{z, erest}, Con{wz, wrest}, n, top, ws_m, gs_r, pg, vs, acc2, cs, bank, wl, wh, d, t, r, c1, m1, pc1, kc1, acc, gs, xs, qs, most, nv,
            htop, hvs_t, ht_top,
            (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc2), 2n+i, elen2) : Li.Le(Ex.Out.top(Cd.Call.put(Con{z, erest}, Cd.Ref.const{wl, wh}, d, _, t, r)), top); htop2),
            hlen2, hlim2, hsp, hbool, hu, hvzr, hevr,
            (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc2), 2n+i, elen2) : InstrWordsOk(Ex.Out.xs(Cd.Call.put(Con{z, erest}, Cd.Ref.const{wl, wh}, d, _, t, r)), n); hiw2),
            hsi1, hwords1,
            (%Equal.sym(Nat, List.length(&2, Nt.Wd, acc2), 2n+i, elen2) : Bl.Block(Ex.Out.xs(Cd.Call.put(Con{z, erest}, Cd.Ref.const{wl, wh}, d, _, t, r)), n, m1, pc1, kc1); hb1), at1))
    case Nil{} Con{wa, wb} _ _ _ _ h0 _ _:
      Empty.absurd(CallOut5(Ct.Exps.budget(Nil{}), n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, acc_vs, Con{wa, wb}), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most), h0)
    case Con{ea, eb} Nil{} _ _ _ _ h0 _ _:
      Empty.absurd(CallOut5(Ct.Exps.budget(Con{ea, eb}), n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, acc_vs, Nil{}), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most), h0)
    case Con{ea, Nil{}} Con{wa, Con{wb, wc}} _ _ _ _ Tuple{_, h0} _ _:
      Empty.absurd(CallOut5(Ct.Exps.budget(Con{ea, Nil{}}), n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, wc}}), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most), h0)
    case Con{ea, Con{eb, ec}} Con{wa, Nil{}} _ _ _ _ Tuple{_, h0} _ _:
      Empty.absurd(CallOut5(Ct.Exps.budget(Con{ea, Con{eb, ec}}), n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, acc_vs, Con{wa, Nil{}}), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most), h0)
    case Con{ea, Con{eb, Nil{}}} Con{wa, Con{wb, Con{wc, wd}}} _ _ _ _ Tuple{_, Tuple{_, h0}} _ _:
      Empty.absurd(CallOut5(Ct.Exps.budget(Con{ea, Con{eb, Nil{}}}), n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, Con{wc, wd}}}), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most), h0)
    case Con{ea, Con{eb, Con{ec, ed}}} Con{wa, Con{wb, Nil{}}} _ _ _ _ Tuple{_, Tuple{_, h0}} _ _:
      Empty.absurd(CallOut5(Ct.Exps.budget(Con{ea, Con{eb, Con{ec, ed}}}), n, top, ws_m, gs_r, pg, vs, List.append(&2, Nt.Wd, acc_vs, Con{wa, Con{wb, Nil{}}}), cs, bank, Re.Number(n, wl), d, r, c, m, acc, gs, xs, qs, most), h0)

# 4c.6 End-to-end ret.code5 and go.far5
def RetOut5(+bound: Nat, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs2_out: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank2: Bool, +pc2: U32,
  -c: Md.Cfg, +m: Mm.Buffers, +acc: U32, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  +sp_prev = List.length(&2, Fr.Saved, rest_cs)
  +two = U32.from_nat(Nat.double(top))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, bound),
      K.P2(Bl.Same3(m, m2),
        K.P2(StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs2_out, rest_cs, bank2, m2, most),
          Aw.At(Md.Steps(k, c, most), m2, U32.add(pc2, 4), U32.from_nat(Fr.Fp(sp_prev, top, bank2)), U32.from_nat(Fr.Alt(sp_prev, top, bank2)), U32.from_nat(sp_prev), two, acc, gs, xs, qs))))>>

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
          K.P2(Sp.Inv(n, top, U32.from_nat(Nat.double(top)), Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, Nt.Wds.snoc(vs2, we), rest_cs, bank2, m2),
            Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, U32.add(pc2, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, rest_cs), top, bank2)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, rest_cs), top, bank2)), U32.from_nat(List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)))))>>) ->
  RetOut5(Nat.add(b1, 2n), n, top, ws_m, gs_r, pg, Nt.Wds.snoc(vs2, we), rest_cs, bank2, pc2, c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+hk2, (+s3_2, (+s125_2, (hi2, at2)))))) = hs
  +sp_prev = List.length(&2, Fr.Saved, rest_cs)
  +two = U32.from_nat(Nat.double(top))
  (Nat.add(k1, k2), (m2,
    (Ct.le.add(k1, b1, k2, 2n, hk1, hk2),
     (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
      (state_inv.of_same125(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, Nt.Wds.snoc(vs2, we), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, rest_cs, bank, bank2, m1, m2, most, s125_2, hi2, hsi1),
       %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
         Aw.At(_, m2, U32.add(pc2, 4), U32.from_nat(Fr.Fp(sp_prev, top, bank2)), U32.from_nat(Fr.Alt(sp_prev, top, bank2)), U32.from_nat(sp_prev), two, acc, gs, xs, qs);
       at2)))))

def ret.code5.step(+n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +e: Nt.Exp, +we: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hvs2: Li.Le(1n+List.length(&2, Nt.Wd, vs2), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  hdat: F.At(m, 3, U32.add(pc2, 3), U32.from_nat(List.length(&2, Nt.Wd, vs2))),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m, most),
  hn: Ex.NeedRes(e, True{}, t, Cd.Put(Ma.Op.return{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, 0n, r),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, we, Ex.Exp.budget(e), c, m, pc, acc, gs, xs, qs, most)) ->
  RetOut5(Nat.add(Ex.Exp.budget(e), 2n), n, top, ws_m, gs_r, pg, Nt.Wds.snoc(vs2, we), rest_cs, bank2, pc2, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+el, (+eh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rwe, (rme, (rbe, (nae, (_, (_, (+hut, (_, (+hb1, at1)))))))))))))))))))) = hn
  +sp_prev = List.length(&2, Fr.Saved, rest_cs)
  +sp : Nat = 1n+sp_prev
  +two = U32.from_nat(Nat.double(top))
  +re = Cd.Exp.ref(e, True{}, t)
  +r1 = Cd.Put(Ma.Op.return{}, re, Cd.Ref.any{}, 0n, r)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, True{}, t, r1)), Cd.Out.count(r1))
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.return{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{0}}
  +hb1a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m1, pc1, kc1) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +hsi1 = state_inv.of_exp(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m, m1, most, sm1, hi1, hsi)
  +he1 = ref_holds.of_match(re, n, top, sp, bank, we, el, eh, m1, Ct.inv.room(n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m1, hi1), hsp, ref_bound.mono(re, Cd.Exp.next(e, True{}, t), top, hut, rbe), rwe, rme, nae)
  +hdat1 = Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, U32.add(pc2, 3)), Me.Read(m, 3, U32.add(pc2, 3)), Some{U32.from_nat(List.length(&2, Nt.Wd, vs2))}, Bl.same3.read(m, m1, U32.add(pc2, 3), s3_1), hdat)
  ret.step5.fin(Ex.Exp.budget(e), n, top, ws_m, gs_r, pg, vs, pc2, bank2, vs2, we, rest_cs, bank, c, k1, m, m1, acc, gs, xs, qs, most, hk1, s3_1, hsi1,
    return.step5(n, top, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, pc2, bank2, vs2, rest_cs, bank, re, Cd.Word32.k{0}, we, Ex.Out.xs(r),
      Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most, state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m, most, hsi), hvs, hvs2, hsp,
      hi1, state_inv.r5(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m1, most, hsi1), he1, hdat1, hb1a, at1))

# LAW: End-to-end Cd.Ins.code(Nt.Ins.ret{e}, t, r) simulation preserving StateInv in <= Ex.Exp.budget(e) + 2 steps
def ret.code5(+n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +e: Nt.Exp, +we: Nt.Wd, +t: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Ins.code(Nt.Ins.ret{e}, t, r)), top),
  +hvs2: Li.Le(1n+List.length(&2, Nt.Wd, vs2), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Nt.Exp.is_valid(e, nv) == True{} : Bool},
  +ev: {Nt.Exp.run(e, vs, ws_m, gs_r, pg) == Some{we} : Maybe<&2, Nt.Wd>},
  hdat: F.At(m, 3, U32.add(pc2, 3), U32.from_nat(List.length(&2, Nt.Wd, vs2))),
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Ins.code(Nt.Ins.ret{e}, t, r)), n),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Ins.code(Nt.Ins.ret{e}, t, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  RetOut5(Nat.add(Ex.Exp.budget(e), 2n), n, top, ws_m, gs_r, pg, Nt.Wds.snoc(vs2, we), rest_cs, bank2, pc2, c, m, acc, gs, xs, qs, most):
  +two = U32.from_nat(Nat.double(top))
  +r1 = Cd.Put(Ma.Op.return{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, 0n, r)
  +hvs = K.le.trans(List.length(&2, Nt.Wd, vs), t, top, hvs_t, ht_top)
  +hoke = K.p2.fst(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n),
    need.ok.one(e, True{}, t, Ma.Op.return{}, Cd.Ref.any{}, 0, Cd.Word32.k{0}, r, n, nv, hbool, hv, hiw))
  ret.code5.step(n, top, ws_m, gs_r, pg, vs, pc2, bank2, vs2, rest_cs, bank, e, we, t, r, c, m, pc, acc, gs, xs, qs, most, hvs, hvs2, hsp, hdat, hsi,
    exp.need.of_code(e, True{}, t, r1, n, top, two, ws_m, gs_r, pg, U32.to_nat(most), Nil{}, vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, we, c, m, pc, kc, acc, gs, xs, qs, most, nv,
      state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m, most, hsi), hvs_t, ht_top, htop_o, hsp, hbool, hu, hv, hoke, ev,
      state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m, most, hsi), hb, at))

def go.far5.of(+n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +kn: Nat, +rxs: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hsi: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hs: Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m0 => Sigma<&2, &2, U32, kc2 =>
    K.P2(L.Le(k0, 2n),
      K.P2(Bl.Same3(m, m0),
        K.P2(Ct.Same125(m, m0),
          K.P2(Bl.Block(List.drop(&2, Cd.Instr, rxs, Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), 2n)), kc2),
            K.P2(Sp.Inv(n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m0),
              Aw.At(Md.Steps(k0, c, most), m0, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), 2n)), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs))))))>>>) ->
  Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m0 => Sigma<&2, &2, U32, kc2 =>
    K.P2(L.Le(k0, 2n),
      K.P2(Bl.Same3(m, m0),
        K.P2(Bl.Block(List.drop(&2, Cd.Instr, rxs, Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), 2n)), kc2),
          K.P2(StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m0, most),
            Aw.At(Md.Steps(k0, c, most), m0, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), 2n)), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)))))>>>:
  (+k0, (+m0, (+kc2, (hk0, (s3, (s125, (hb2, (hi2, at2)))))))) = hs
  (k0, (m0, (kc2, (hk0, (s3, (hb2, (state_inv.of_same125(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, vs, cs, cs, bank, bank, m, m0, most, s125, hi2, hsi), at2)))))))

def go.far5(+n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +kn: Nat, +cnt: U32, +top_r: Nat, +rxs: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +ecnt: {cnt == U32.from_nat(List.length(&2, Cd.Instr, rxs)) : U32},
  +hle: Li.Le(kn, List.length(&2, Cd.Instr, rxs)),
  +htop: Li.Le(1n, top), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hsi: StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Go(U32.from_nat(kn), Cd.Out{cnt, top_r, rxs})), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m0 => Sigma<&2, &2, U32, kc2 =>
    K.P2(L.Le(k0, 2n),
      K.P2(Bl.Same3(m, m0),
        K.P2(Bl.Block(List.drop(&2, Cd.Instr, rxs, Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), 2n)), kc2),
          K.P2(StateInv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m0, most),
            Aw.At(Md.Steps(k0, c, most), m0, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), 2n)), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)))))>>>:
  go.far5.of(n, top, two, ws_m, gs_r, pg, vs, cs, bank, kn, rxs, c, m, pc, acc, gs, xs, qs, most, hsi,
    Ct.go.far(n, top, two, Nt.State{ws_m, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, kn, cnt, top_r, rxs, c, m, pc, kc, acc, gs, xs, qs, most,
      ecnt, hle, htop, state_inv.gs8(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hvs, hsp,
      state_inv.inv(n, top, two, ws_m, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb, at))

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
            Aw.At(Md.Steps(k, c, most), m2, pc2, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs)))))>>>>

def words.snoc.of_has(vs: List<&2, Nt.Wd>, +n: Re.Nums, +m: Mm.Buffers, +b: U32, +base: Nat, +w: Nt.Wd,
  hvs: St.Words(vs, n, m, b, base), hhas: St.Has(n, w, m, b, Nat.add(List.length(&2, Nt.Wd, vs), base))) ->
  St.Words(Nt.Wds.snoc(vs, w), n, m, b, base):
  match vs hvs hhas:
    case Nil{} _ hh0:
      (hh0, Unit{})
    case Con{+v, +rest} Tuple{hv, hrest} hh0:
      +hh1 : St.Has(n, w, m, b, Nat.add(List.length(&2, Nt.Wd, rest), 1n+base)) =
        (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, rest), 1n+base), 1n+Nat.add(List.length(&2, Nt.Wd, rest), base), K.add.succ(List.length(&2, Nt.Wd, rest), base)) : St.Has(n, w, m, b, _); hh0)
      (hv, words.snoc.of_has(rest, n, m, b, 1n+base, w, hrest, hh1))

def inv.snoc.of_has(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +w: Nt.Wd, +m: Mm.Buffers,
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hhas: St.Has(n, w, m, 0, Nat.add(List.length(&2, Nt.Wd, vs), Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)))) ->
  Sp.Inv(n, top, two, s, Nt.Wds.snoc(vs, w), cs, bank, m):
  (calm, (room, (his, (hvs, hcalls)))) = hi
  (calm, (room, (his, (words.snoc.of_has(vs, n, m, 0, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), w, hvs, hhas), hcalls))))

def step.let.of(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +e: Nt.Exp, +w: Nt.Wd, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  res: Ex.PutRes(n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, w,
    List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs), r, Cd.Exp.put(e, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs), r),
    Ex.Exp.budget(e), c, m, pc, acc, gs, xs, qs, most)) ->
  Step5(Ex.Exp.budget(e), n, top, ws, gs_r, pg, Nt.Wds.snoc(vs, w), cs, bank, r, c, m, acc, gs, xs, qs, most):
  (+k, (+m1, (+kc1, (hk, (s3, (sm, (_, (_, (hi1, (hhas, (hbr, at1))))))))))) = res
  +two = U32.from_nat(Nat.double(top))
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.put(e, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs), r)), Cd.Out.count(r))
  +hi2 = inv.snoc.of_has(n, top, two, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, w, m1, hi1, hhas)
  (k, (m1, (pc1, (kc1, (hk, (s3, (hbr, (state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, Nt.Wds.snoc(vs, w), cs, bank, m, m1, most, sm, hi2, hsi), at1))))))))

# LAW: Execute Nt.Ins.let's expression Cd.Exp.put(e, len(vs), len(vs), r) preserving StateInv in <= Ex.Exp.budget(e) steps
def step.let(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +e: Nt.Exp, +w: Nt.Wd, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.put(e, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Nt.Exp.is_valid(e, nv) == True{} : Bool},
  +ev: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{w} : Maybe<&2, Nt.Wd>},
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Exp.put(e, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.put(e, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  K.P2(InstrWordsOk(Ex.Out.xs(r), n),
    Step5(Ex.Exp.budget(e), n, top, ws, gs_r, pg, Nt.Wds.snoc(vs, w), cs, bank, r, c, m, acc, gs, xs, qs, most)):
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +hiw_r = K.p2.snd(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n), scrub.exp.ok(e, t, t, r, n, nv, hbool, hv, hiw))
  (hiw_r,
   step.let.of(n, top, ws, gs_r, pg, vs, cs, bank, e, w, r, c, m, pc, acc, gs, xs, qs, most, hsi,
     exp.put.of_code(e, t, t, r, n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, w, c, m, pc, kc, acc, gs, xs, qs, most, nv,
       state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi),
       K.le.refl(t), K.le.refl(t), hvs_top, htop_o, hsp, hbool, hu, hv, hiw, ev,
       state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb, at)))

def out.xs.ex_ct(o: Cd.Out) -> {Ex.Out.xs(o) == Ct.Out.xs(o) : List<&2, Cd.Instr>}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

# LAW: Execute Nt.Ins.trap -> Outcome.no_result in <= 3 steps
def step.trap(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top), +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Host.put(6, Cd.Ref.any{}, Cd.Ref.any{}, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  TrapOut5(3n, c, most):
  +two = U32.from_nat(Nat.double(top))
  +hb_ct : Bl.Block(Ct.Out.xs(Cd.Host.put(6, Cd.Ref.any{}, Cd.Ref.any{}, r)), n, m, pc, kc) =
    (%out.xs.ex_ct(Cd.Host.put(6, Cd.Ref.any{}, Cd.Ref.any{}, r)) : Bl.Block(_, n, m, pc, kc); hb)
  Ct.trap.step(n, top, two, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, r, c, m, pc, kc, acc, gs, xs, qs, most,
    htop, hsp, state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb_ct, at)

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
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Nt.Exp.is_valid(e, nv) == True{} : Bool},
  +hok: Ex.ExpOk(ScrubUnused(use, e), n),
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(e, ok, t, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs),
  sr: Sigma<&2, &2, Nt.Wd, yw2 =>
    K.P2({Nt.Exp.run(ScrubUnused(use, e), vs, ws, gs, pg) == Some{yw2} : Maybe<&2, Nt.Wd>},
      Bool.pick(Data, use, {yw2 == yw : Nt.Wd}, Unit))>) ->
  Sigma<&2, &2, Nt.Wd, yw2 =>
    K.P2(Bool.pick(Data, use, {yw2 == yw : Nt.Wd}, Unit),
      Ex.NeedRes(ScrubUnused(use, e), ok, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, yw2, Ex.Exp.budget(e), c, m, pc, acc, mgs, mxs, mqs, most))>:
  (+yw2, (ev2, hy2)) = sr
  +sy = ScrubUnused(use, e)
  +en = scrub.unused.need(use, e, ok, t, r, +d0 => +t0 => +r0 => scrub.exp.put(e, d0, t0, r0))
  +eb = scrub.unused.budget(use, e, scrub.exp.budget(e))
  +htop_s : Li.Le(Ex.Out.top(Cd.Exp.need(sy, ok, t, r)), top) = (%Equal.sym(Cd.Out, Cd.Exp.need(sy, ok, t, r), Cd.Exp.need(e, ok, t, r), en) : Li.Le(Ex.Out.top(_), top); htop_o)
  +hb_s : Bl.Block(Ex.Out.xs(Cd.Exp.need(sy, ok, t, r)), n, m, pc, kc) = (%Equal.sym(Cd.Out, Cd.Exp.need(sy, ok, t, r), Cd.Exp.need(e, ok, t, r), en) : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb)
  +res = Ew.exp.need.real(sy, ok, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, yw2, c, m, pc, kc, acc, mgs, mxs, mqs, most, nv,
    hgs, hvs_t, ht_top, htop_s, hsp, hbool, hu, scrub.unused.valid(use, e, nv, scrub.exp.valid(e, nv, hv)), hok, ev2, hi, hb_s, at)
  (yw2, (hy2, (%eb : Ex.NeedRes(sy, ok, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, yw2, _, c, m, pc, acc, mgs, mxs, mqs, most); res)))

def exp.need.unused(+use: Bool, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +yw: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32, +nv: Nat,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(e, ok, t, r)), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Nt.Exp.is_valid(e, nv) == True{} : Bool},
  +hok: Ex.ExpOk(ScrubUnused(use, e), n),
  +ev: {Nt.Exp.run(e, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(e, ok, t, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs)) ->
  Sigma<&2, &2, Nt.Wd, yw2 =>
    K.P2(Bool.pick(Data, use, {yw2 == yw : Nt.Wd}, Unit),
      Ex.NeedRes(ScrubUnused(use, e), ok, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, yw2, Ex.Exp.budget(e), c, m, pc, acc, mgs, mxs, mqs, most))>:
  +ac = inv.all_count_ok(n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, m, hi)
  +ac_vs = K.p2.fst(AllCountOk(vs), K.P2(AllCountOk(ws), AllCountOk(gs)), ac)
  +ac_wg = K.p2.snd(AllCountOk(vs), K.P2(AllCountOk(ws), AllCountOk(gs)), ac)
  +ac_ws = K.p2.fst(AllCountOk(ws), AllCountOk(gs), ac_wg)
  +ac_gs = K.p2.snd(AllCountOk(ws), AllCountOk(gs), ac_wg)
  +ev_s = K.p2.fst({Nt.Exp.run(ScrubExp(e), vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {WdCountOk(yw) == True{} : Bool},
    scrub.exp.run(e, vs, ws, gs, pg, nv, yw, ac_vs, ac_ws, ac_gs, hv, ev))
  exp.need.unused.of(use, e, ok, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, yw, c, m, pc, kc, acc, mgs, mxs, mqs, most, nv,
    hgs, hvs_t, ht_top, htop_o, hsp, hbool, hu, hv, hok, hi, hb, at, scrub.unused.run(use, e, vs, ws, gs, pg, yw, ev_s))

def peel.branch(res: Bool, +st: Cd.Out, +h0: Cd.Out, +m0: Cd.Out,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  psh: Ex.Peel(st, h0), phm: Ex.Peel(h0, m0),
  hb: Bl.Block(Ex.Out.xs(st), n, m, pc, kc)) ->
  Sigma<&2, &2, U32, kc2 =>
    Bl.Block(Ex.Out.xs(Bool.pick(Cd.Out, res, h0, m0)), n, m, Ex.JumpTarget(pc, Cd.Out.count(st), Bool.pick(U32, res, Cd.Out.count(h0), Cd.Out.count(m0))), kc2)>:
  match res:
    case True{}:
      psh(n)(m)(pc)(kc)(hb)
    case False{}:
      Ex.peel.trans(st, h0, m0, psh, phm)(n)(m)(pc)(kc)(hb)

def step.test.pack(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h0: Cd.Out, +m0: Cd.Out, +res: Bool,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +k1: Nat, +k2: Nat, +k3: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +m3: Mm.Buffers,
  +pc2: U32, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(x)), +hk2: L.Le(k2, Ex.Exp.budget(y)), +hk3: L.Le(k3, 4n),
  +s3_1: Bl.Same3(m, m1), +s3_2: Bl.Same3(m1, m2), +s3_3: Bl.Same3(m2, m3),
  +sm3: Ex.SameMem(List.length(&2, Fr.Saved, cs), top, bank, m2, m3),
  +hsi2: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most),
  hi3: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m3),
  at3: Aw.At(Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), m3,
    Ex.JumpTarget(pc2, Cd.Out.count(Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs)))), Cd.Out.count(h0), Cd.Out.count(m0), h0)),
      Bool.pick(U32, res, Cd.Out.count(h0), Cd.Out.count(m0))),
    U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)),
    U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs),
  peeled: Sigma<&2, &2, U32, kc3 =>
    Bl.Block(Ex.Out.xs(Bool.pick(Cd.Out, res, h0, m0)), n, m3,
      Ex.JumpTarget(pc2, Cd.Out.count(Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs)))), Cd.Out.count(h0), Cd.Out.count(m0), h0)),
        Bool.pick(U32, res, Cd.Out.count(h0), Cd.Out.count(m0))), kc3)>) ->
  Step5(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), n, top, ws, gs_r, pg, vs, cs, bank, Bool.pick(Cd.Out, res, h0, m0), c, m, acc, gs, xs, qs, most):
  (+kc3, hbr3) = peeled
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), Cd.Out.count(h0), Cd.Out.count(m0), h0)
  +pc_out = Ex.JumpTarget(pc2, Cd.Out.count(st), Bool.pick(U32, res, Cd.Out.count(h0), Cd.Out.count(m0)))
  +s3_12 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
  +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_3, s3_12)
  +ecfg : {Md.Steps(Nat.add(k1, Nat.add(k2, k3)), c, most) == Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most) : Md.Cfg} =
    Equal.trans(Md.Cfg, Md.Steps(Nat.add(k1, Nat.add(k2, k3)), c, most), Md.Steps(Nat.add(k2, k3), Md.Steps(k1, c, most), most), Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most),
      Hs.steps.add(k1, Nat.add(k2, k3), c, most), Hs.steps.add(k2, k3, Md.Steps(k1, c, most), most))
  (Nat.add(k1, Nat.add(k2, k3)), (m3, (pc_out, (kc3,
    (Li.le([k1, Ex.Exp.budget(x), k2, Ex.Exp.budget(y), k3],
       [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}, Li.Two{Li.E.v{4n}, Li.E.k{4n}}],
       Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.v{4n}}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{3n}, Li.E.k{4n}}},
       (hk1, (hk2, (hk3, Unit{}))), {==}),
     (s3_all, (hbr3,
      (state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m2, m3, most, sm3, hi3, hsi2),
       %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, Nat.add(k2, k3)), c, most), Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), ecfg) :
         Aw.At(_, m3, pc_out, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs);
       at3))))))))

def step.test.step3(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h0: Cd.Out, +m0: Cd.Out, +res: Bool,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +k1: Nat, +k2: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +pc2: U32, +kc2: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(x)), +hk2: L.Le(k2, Ex.Exp.budget(y)),
  +s3_1: Bl.Same3(m, m1), +s3_2: Bl.Same3(m1, m2),
  +hsi2: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most),
  hb2: Bl.Block(Ex.Out.xs(Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs)))), Cd.Out.count(h0), Cd.Out.count(m0), h0)), n, m2, pc2, kc2),
  phm: Ex.Peel(h0, m0),
  jr: Ex.JumpRes(n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank,
    Ex.JumpTarget(pc2, Cd.Out.count(Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs)))), Cd.Out.count(h0), Cd.Out.count(m0), h0)),
      Bool.pick(U32, res, Cd.Out.count(h0), Cd.Out.count(m0))),
    Nat.double(List.length(&2, Cd.Step, Cd.Test.steps(o, Cd.Exp.ref(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs)))))),
    Md.Steps(k2, Md.Steps(k1, c, most), most), m2, acc, gs, xs, qs, most)) ->
  Step5(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), n, top, ws, gs_r, pg, vs, cs, bank, Bool.pick(Cd.Out, res, h0, m0), c, m, acc, gs, xs, qs, most):
  (+k3, (+m3, (+hk3, (+s3_3, (sm3, (_, (_, (hi3, at3)))))))) = jr
  +t = List.length(&2, Nt.Wd, vs)
  +ss = Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)))
  +st = Cd.Steps.put(ss, Cd.Out.count(h0), Cd.Out.count(m0), h0)
  +hk3_4 = K.le.trans(k3, Nat.double(List.length(&2, Cd.Step, ss)), 4n, hk3, Ex.test.steps.budget(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))))
  step.test.pack(o, x, y, h0, m0, res, n, top, ws, gs_r, pg, vs, cs, bank, c, k1, k2, k3, m, m1, m2, m3, pc2, acc, gs, xs, qs, most,
    hk1, hk2, hk3_4, s3_1, s3_2, s3_3, sm3, hsi2, hi3, at3,
    peel.branch(res, st, h0, m0, n, m3, pc2, kc2, Ex.peel.steps(ss, Cd.Out.count(h0), Cd.Out.count(m0), h0), phm,
      Bl.block.same3(Ex.Out.xs(st), n, m2, m3, pc2, kc2, s3_3, hb2)))

def step.test.step2(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h0: Cd.Out, +m0: Cd.Out,
  +xw: Nt.Wd, +yw: Nt.Wd, +res: Bool, +xl: U32, +xh: U32,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(x)), +s3_1: Bl.Same3(m, m1),
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvo: {Nt.Test.is_valid(o) == True{} : Bool},
  +htok: Ex.TestOk(ScrubTest(o), n),
  +hcx: {WdCountOk(xw) == True{} : Bool},
  +hev: {Nt.Test.run(o, xw, yw) == Some{res} : Maybe<&2, Bool>},
  +hut_x: Li.Le(Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs)), top),
  rwx: Re.Is(n, xw, xl, xh),
  +rmx1: Ex.RefMatch(Cd.Exp.ref(x, True{}, List.length(&2, Nt.Wd, vs)), n, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh),
  +rbx: Ex.RefBound(Cd.Exp.ref(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs))),
  +nax: Ex.NotAny(Cd.Exp.ref(x, True{}, List.length(&2, Nt.Wd, vs))),
  +hsi1: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most),
  phm: Ex.Peel(h0, m0),
  ny: Sigma<&2, &2, Nt.Wd, yw2 =>
    K.P2(Bool.pick(Data, TestCodeUsesY(o), {yw2 == yw : Nt.Wd}, Unit),
      Ex.NeedRes(ScrubUnused(TestCodeUsesY(o), y), Cd.Exp.ok2(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs)),
        Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs)))), Cd.Out.count(h0), Cd.Out.count(m0), h0),
        n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, yw2, Ex.Exp.budget(y), Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most))>) ->
  Step5(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), n, top, ws, gs_r, pg, vs, cs, bank, Bool.pick(Cd.Out, res, h0, m0), c, m, acc, gs, xs, qs, most):
  (+yw2, (hy2, (+k2, (+m2, (+kc2, (+yl, (+yh, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (+hi2, (rwy2, (+rmy2, (+rby2, (+nay2, (+hlvy2, (_, (+hut_y, (_, (+hb2, at2)))))))))))))))))))))) = ny
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +rx = Cd.Exp.ref(x, True{}, t)
  +sy = ScrubUnused(TestCodeUsesY(o), y)
  +rsy = Cd.Exp.ref(sy, ok2, u)
  +ry = Cd.Exp.ref(y, ok2, u)
  +st = Cd.Steps.put(Cd.Test.steps(o, rx, ry), Cd.Out.count(h0), Cd.Out.count(m0), h0)
  +pc2 = Ex.JumpTarget(pc1, Cd.Out.count(Cd.Exp.need(sy, ok2, u, st)), Cd.Out.count(st))
  +rmx2 = Ex.ref.match.keep_below(rx, n, m1, m2, fp, u, xl, xh, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rbx, rmx1)
  +hcomp = Ex.compat.ok2(ok2, rx, rsy, n, m2, fp, xl, xh, yl, yh, {==}, hlvy2, rmx2, rmy2)
  +hvo_s : {Nt.Test.is_valid(ScrubTest(o)) == True{} : Bool} = (%Equal.sym(Bool, Nt.Test.is_valid(ScrubTest(o)), Nt.Test.is_valid(o), scrub.test.valid(o)) : {_ == True{} : Bool}; hvo)
  +hev_s : {Nt.Test.run(ScrubTest(o), xw, yw2) == Some{res} : Maybe<&2, Bool>} =
    Equal.trans(Maybe<&2, Bool>, Nt.Test.run(ScrubTest(o), xw, yw2), Nt.Test.run(o, xw, yw), Some{res},
      scrub.test.run.eq(TestCodeUsesY(o), o, xw, yw, yw2, hcx, {==}, hy2), hev)
  +hse_s = Ew.test.val1(ScrubTest(o), n, Ew.labels.inj(n, hu), hvo_s)(rx)(rsy)(xw)(yw2)(res)(xl)(xh)(yl)(yh)(m2)(fp)(top)(hbool)(htok)(nax)(nay2)(hcomp)(ref_bound.mono(rx, u, top, hut_x, rbx))(ref_bound.mono(rsy, Cd.Exp.next(sy, ok2, u), top, hut_y, rby2))(rmx2)(rmy2)(rwx)(rwy2)(hev_s)
  +hse : Ex.StepsEval(Cd.Test.steps(o, rx, ry), n, m2, fp, top, res) =
    (%scrub.test.steps.eq(TestCodeUsesY(o), o, rx, y, ok2, u, {==}) : Ex.StepsEval(_, n, m2, fp, top, res); hse_s)
  +hsi2 = state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m1, m2, most, sm2, hi2, hsi1)
  step.test.step3(o, x, y, h0, m0, res, n, top, ws, gs_r, pg, vs, cs, bank, c, k1, k2, m, m1, m2, pc2, kc2, acc, gs, xs, qs, most,
    hk1, hk2, s3_1, s3_2, hsi2, hb2, phm,
    Ex.steps.put(Cd.Test.steps(o, rx, ry), Cd.Out.count(h0), Cd.Out.count(m0), h0, res, n, top, two, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank,
      Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc2, kc2, acc, gs, xs, qs, most,
      state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), hvs_top, htop, hsp, {==}, hse, hi2, hb2, at2))

def step.test.step1(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h0: Cd.Out, +m0: Cd.Out,
  +xw: Nt.Wd, +yw: Nt.Wd, +res: Bool,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvo: {Nt.Test.is_valid(o) == True{} : Bool}, +hvy: {Nt.Exp.is_valid(y, nv) == True{} : Bool},
  +htok: Ex.TestOk(ScrubTest(o), n), +hoky: Ex.ExpOk(ScrubUnused(TestCodeUsesY(o), y), n),
  +hcx: {WdCountOk(xw) == True{} : Bool},
  +evy: {Nt.Exp.run(y, vs, ws, gs_r, pg) == Some{yw} : Maybe<&2, Nt.Wd>},
  +hev: {Nt.Test.run(o, xw, yw) == Some{res} : Maybe<&2, Bool>},
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  phm: Ex.Peel(h0, m0),
  nx: Ex.NeedRes(x, True{}, List.length(&2, Nt.Wd, vs),
    Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs)),
      Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs)))), Cd.Out.count(h0), Cd.Out.count(m0), h0)),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, xw, Ex.Exp.budget(x), c, m, pc, acc, gs, xs, qs, most)) ->
  Step5(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 4n)), n, top, ws, gs_r, pg, vs, cs, bank, Bool.pick(Cd.Out, res, h0, m0), c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rwx, (rmx1, (+rbx, (+nax, (_, (+htu, (+hut_x, (+htr1, (+hb1, at1)))))))))))))))))))) = nx
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok2, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0)
  +r1 = Cd.Exp.need(y, ok2, u, st)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, True{}, t, r1)), Cd.Out.count(r1))
  +hsi1 = state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  step.test.step2(o, x, y, h0, m0, xw, yw, res, xl, xh, n, top, ws, gs_r, pg, vs, cs, bank, c, k1, m, m1, pc1, acc, gs, xs, qs, most,
    hk1, s3_1, htop, hvs_top, hsp, hbool, hu, hvo, htok, hcx, hev, hut_x, rwx, rmx1, rbx, nax, hsi1, phm,
    exp.need.unused(TestCodeUsesY(o), y, ok2, u, st, n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, yw,
      Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most, nv,
      state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), htu, hut_x, htr1, hsp, hbool, hu, hvy, hoky, evy, hi1, hb1, at1))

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
  +hvo: {Nt.Test.is_valid(o) == True{} : Bool},
  +hvx: {Nt.Exp.is_valid(x, nv) == True{} : Bool}, +hvy: {Nt.Exp.is_valid(y, nv) == True{} : Bool},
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
  +hcx = K.p2.snd({Nt.Exp.run(ScrubExp(x), vs, ws, gs_r, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {WdCountOk(xw) == True{} : Bool},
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
  +hvs1: Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), top),
  +hvs2: Li.Le(1n+List.length(&2, Nt.Wd, vs2), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  hdat1: F.At(m1, 3, U32.add(pc2, 3), U32.from_nat(List.length(&2, Nt.Wd, vs2))),
  peeled: Sigma<&2, &2, U32, kc1 => Bl.Block(Ex.Out.xs(Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0)), n, m1, pc1, kc1)>,
  at1: Aw.At(Md.Steps(k1, c, most), m1, pc1,
    U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
    U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
    U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  RetOut5(4n, n, top, ws, gs_r, pg, Nt.Wds.snoc(vs2, Nt.Status.none()), rest_cs, bank2, pc2, c, m, acc, gs, xs, qs, most):
  (+kc1, hbp1) = peeled
  +two = U32.from_nat(Nat.double(top))
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0, Cd.Word32.k{0}}
  +hbp1a : Bl.Block(Con{ins0, Ex.Out.xs(q0)}, n, m1, pc1, kc1) = (%Ex.out.xs.ins(q0, ins0) : Bl.Block(_, n, m1, pc1, kc1); hbp1)
  +rnone : Re.Is(n, Nt.Status.none(), 2, 0) = (({==}, Unit{}), (Equal.sym(U32, Re.Number(n, Cd.Word32.k{2}), 2, Ex.number.k(n, 2)), Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, Ex.number.k(n, 0))))
  +he_none : Ct.RefHolds(Cd.Wd.ref(Nt.Status.none()), n, Nt.Status.none(), m1, Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)) =
    (2, (0, (rnone, (Equal.sym(U32, Re.Number(n, Cd.Word32.k{2}), 2, Ex.number.k(n, 2)), Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, Ex.number.k(n, 0))))))
  ret.step5.fin(2n, n, top, ws, gs_r, pg, Nt.Wds.snoc(vs, w), pc2, bank2, vs2, Nt.Status.none(), rest_cs, bank, c, k1, m, m1, acc, gs, xs, qs, most, hk1, s3_1, hsi1,
    return.step5(n, top, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, Nt.Wds.snoc(vs, w), pc2, bank2, vs2, rest_cs, bank,
      Cd.Wd.ref(Nt.Status.none()), Cd.Word32.k{0}, Nt.Status.none(), Ex.Out.xs(q0),
      Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most,
      state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m1, most, hsi1),
      hvs1, hvs2, hsp,
      state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m1, most, hsi1),
      state_inv.r5(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m1, most, hsi1),
      he_none, hdat1, hbp1a, at1))

def step.fix.none_check.cont(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +w: Nt.Wd, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +q0: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, 2n), +s3_1: Bl.Same3(m, m1),
  +hsi1: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m1, most),
  peeled: Sigma<&2, &2, U32, kc1 => Bl.Block(Ex.Out.xs(q0), n, m1, pc1, kc1)>,
  at1: Aw.At(Md.Steps(k1, c, most), m1, pc1,
    U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
    U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
    U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  Step5(2n, n, top, ws, gs_r, pg, Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, q0, c, m, acc, gs, xs, qs, most):
  (+kc1, hbq1) = peeled
  (k1, (m1, (pc1, (kc1, (hk1, (s3_1, (hbq1, (hsi1, at1))))))))

def step.fix.none_check.split(b: Bool, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +w: Nt.Wd, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +q0: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hvs1: Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), top),
  +hvs2: Li.Le(1n+List.length(&2, Nt.Wd, vs2), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  hdat: F.At(m, 3, U32.add(pc2, 3), U32.from_nat(List.length(&2, Nt.Wd, vs2))),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(q0), Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0))), n, m, pc, kc),
  jr: Ex.JumpRes(n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank,
    Ex.JumpTarget(pc, Cd.Out.count(Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(q0), Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0))),
      Bool.pick(U32, b, Cd.Out.count(Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0)), Cd.Out.count(q0))),
    2n, c, m, acc, gs, xs, qs, most)) ->
  FixNoneRes(n, top, ws, gs_r, pg, vs, w, pc2, bank2, vs2, rest_cs, bank, q0, b, c, m, acc, gs, xs, qs, most):
  match b jr:
    case True{} Tuple{+k1, Tuple{+m1, Tuple{+hk1, Tuple{+s3_1, Tuple{sm1, Tuple{_, Tuple{_, Tuple{hi1, at1t}}}}}}}}:
      +two = U32.from_nat(Nat.double(top))
      +t = List.length(&2, Nt.Wd, vs)
      +p1 = Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0)
      +tr = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), Cd.Out.count(q0), p1)
      +hsi1 = state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, w), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m, m1, most, sm1, hi1, hsi)
      +hb1 = Bl.block.same3(Ex.Out.xs(tr), n, m, m1, pc, kc, s3_1, hb)
      ptr_p1 = Ex.peel.test(Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), Cd.Out.count(q0), p1)
      +hdat1 = Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, U32.add(pc2, 3)), Me.Read(m, 3, U32.add(pc2, 3)), Some{U32.from_nat(List.length(&2, Nt.Wd, vs2))}, Bl.same3.read(m, m1, U32.add(pc2, 3), s3_1), hdat)
      step.fix.none_check.ret(n, top, ws, gs_r, pg, vs, w, pc2, bank2, vs2, rest_cs, bank, q0, c, k1, m, m1, Ex.JumpTarget(pc, Cd.Out.count(tr), Cd.Out.count(p1)), acc, gs, xs, qs, most,
        hk1, s3_1, hsi1, hvs1, hvs2, hsp, hdat1, ptr_p1(n)(m1)(pc)(kc)(hb1), at1t)
    case False{} Tuple{+k1, Tuple{+m1, Tuple{+hk1, Tuple{+s3_1, Tuple{sm1, Tuple{_, Tuple{_, Tuple{hi1, at1f}}}}}}}}:
      +two = U32.from_nat(Nat.double(top))
      +t = List.length(&2, Nt.Wd, vs)
      +p1 = Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0)
      +tr = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), Cd.Out.count(q0), p1)
      +hsi1 = state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, w), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m, m1, most, sm1, hi1, hsi)
      +hb1 = Bl.block.same3(Ex.Out.xs(tr), n, m, m1, pc, kc, s3_1, hb)
      ptr_p1 = Ex.peel.test(Ma.Op.eq{}, Cd.Ref.local{t}, Cd.None64(), Cd.Out.count(q0), p1)
      ptr_q0 = Ex.peel.trans(tr, p1, q0, ptr_p1, Ex.peel.put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0))
      step.fix.none_check.cont(n, top, ws, gs_r, pg, vs, w, pc2, bank2, vs2, rest_cs, bank, q0, c, k1, m, m1, Ex.JumpTarget(pc, Cd.Out.count(tr), Cd.Out.count(q0)), acc, gs, xs, qs, most,
        hk1, s3_1, hsi1, ptr_q0(n)(m1)(pc)(kc)(hb1), at1f)

def words.snoc.last(vs: List<&2, Nt.Wd>, +n: Re.Nums, +m: Mm.Buffers, +b: U32, +base: Nat, +w: Nt.Wd,
  hw: St.Words(Nt.Wds.snoc(vs, w), n, m, b, base)) -> St.Has(n, w, m, b, Nat.add(List.length(&2, Nt.Wd, vs), base)):
  match vs hw:
    case Nil{} Tuple{hh, _}:
      hh
    case Con{_, +rest} Tuple{_, hrest}:
      %K.add.succ(List.length(&2, Nt.Wd, rest), base) : St.Has(n, w, m, b, _)
      words.snoc.last(rest, n, m, b, 1n+base, w, hrest)

def step.fix.none_check.has(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +w: Nt.Wd, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +q0: Cd.Out, +b: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hvs_top: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hvs2: Li.Le(1n+List.length(&2, Nt.Wd, vs2), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hev: {Nt.Test.run(Nt.Test.none{}, w, w) == Some{b} : Maybe<&2, Bool>},
  hdat: F.At(m, 3, U32.add(pc2, 3), U32.from_nat(List.length(&2, Nt.Wd, vs2))),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m, most),
  +hb: Bl.Block(Ex.Out.xs(Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(q0), Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0))), n, m, pc, kc),
  at: Aw.At(c, m, pc,
    U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
    U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
    U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs),
  hhas: St.Has(n, w, m, 0, Nat.add(List.length(&2, Nt.Wd, vs), Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)))) ->
  FixNoneRes(n, top, ws, gs_r, pg, vs, w, pc2, bank2, vs2, rest_cs, bank, q0, b, c, m, acc, gs, xs, qs, most):
  (+wl, (+wh, (+rw, +hh))) = hhas
  +sp : Nat = 1n+List.length(&2, Fr.Saved, rest_cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +p1 = Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0)
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs_top, Unit{}), {==})
  +hvs1 : Li.Le(List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), top) =
    (%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, w)), 1n+t, Ct.snoc.len(vs, w)) : Li.Le(_, top); hvs_top)
  +hse = Ew.test.val1(Nt.Test.none{}, n, Ew.labels.inj(n, hu), {==})(Cd.Ref.local{t})(Cd.Ref.local{t})(w)(w)(b)(wl)(wh)(wl)(wh)(m)(fp)(top)(hbool)(Unit{})(Unit{})(Unit{})(Unit{})(hvs_top)(hvs_top)(hh)(hh)(rw)(rw)(hev)
  step.fix.none_check.split(b, n, top, ws, gs_r, pg, vs, w, pc2, bank2, vs2, rest_cs, bank, q0, c, m, pc, kc, acc, gs, xs, qs, most, hvs1, hvs2, hsp, hdat, hsi, hb,
    Ex.steps.put(Cd.Test.steps(Nt.Test.none{}, Cd.Ref.local{t}, Cd.Ref.local{t}), Cd.Out.count(p1), Cd.Out.count(q0), p1, b,
      n, top, two, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank,
      c, m, pc, kc, acc, gs, xs, qs, most,
      state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m, most, hsi),
      hvs1, htop, hsp, {==}, hse,
      state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m, most, hsi), hb, at))

# LAW: Execute fix's none-check after recursive call: returns Status.none in <= 4 steps if none, else jumps to q0 in <= 2 steps
def step.fix.none_check(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +w: Nt.Wd, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +rest_cs: List<&2, Fr.Saved>, +bank: Bool,
  +q0: Cd.Out, +b: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hvs_top: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hvs2: Li.Le(1n+List.length(&2, Nt.Wd, vs2), top),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, rest_cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hev: {Nt.Test.run(Nt.Test.none{}, w, w) == Some{b} : Maybe<&2, Bool>},
  hdat: F.At(m, 3, U32.add(pc2, 3), U32.from_nat(List.length(&2, Nt.Wd, vs2))),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), Nt.Wds.snoc(vs, w), Con{Fr.Saved{pc2, bank2, vs2}, rest_cs}, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Test(Ma.Op.eq{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.None64(), Cd.Out.count(q0), Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0))), n, m, pc, kc),
  at: Aw.At(c, m, pc,
    U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
    U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, rest_cs), top, bank)),
    U32.from_nat(1n+List.length(&2, Fr.Saved, rest_cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  FixNoneRes(n, top, ws, gs_r, pg, vs, w, pc2, bank2, vs2, rest_cs, bank, q0, b, c, m, acc, gs, xs, qs, most):
  ((_, (_, (_, (hvs_w, _)))), _) = hsi
  step.fix.none_check.has(n, top, ws, gs_r, pg, vs, w, pc2, bank2, vs2, rest_cs, bank, q0, b, c, m, pc, kc, acc, gs, xs, qs, most,
    hvs_top, hvs2, hsp, hbool, hu, hev, hdat, hsi, hb, at,
    words.snoc.last(vs, n, m, 0, Fr.Fp(1n+List.length(&2, Fr.Saved, rest_cs), top, bank), w, hvs_w))

# 5b. Exact `S.Ins` Decoders & `step.set`, `step.store`, `step.put`, `step.flat_get`, `step.flat_set`
# ---------------------------------------------------------------------------------------------------

def InsE(+x: Cd.Ref, +y: Cd.Ref, +pc: U32, +kc: U32) -> U32:
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(mx)))
  U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my)))

def decode.ins.two.of(+op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Cd.Word32,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +nax: Ex.NotAny(x), +nay: Ex.NotAny(y),
  dec: Sigma<&2, &2, U32, x1 => Sigma<&2, &2, U32, x2 => Sigma<&2, &2, U32, y1 => Sigma<&2, &2, U32, y2 =>
    K.P2(Ex.IsVal(x, xl, xh, x1, x2), K.P2(Ex.IsVal(y, yl, yh, y1, y2),
      S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(op), InsE(x, y, pc, kc), Re.Number(n, d), x1, x2, y1, y2)))>>>>) ->
  S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(op), InsE(x, y, pc, kc), Re.Number(n, d), xl, xh, yl, yh):
  (+x1, (+x2, (+y1, (+y2, (vx, (vy, ins)))))) = dec
  +qx = Ex.isval.eq(x, xl, xh, x1, x2, nax, vx)
  +ex1 = K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, qx)
  +ex2 = K.p2.snd({x1 == xl : U32}, {x2 == xh : U32}, qx)
  +qy = Ex.isval.eq(y, yl, yh, y1, y2, nay, vy)
  +ey1 = K.p2.fst({y1 == yl : U32}, {y2 == yh : U32}, qy)
  +ey2 = K.p2.snd({y1 == yl : U32}, {y2 == yh : U32}, qy)
  %ex1 : S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(op), InsE(x, y, pc, kc), Re.Number(n, d), _, xh, yl, yh)
  %ex2 : S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(op), InsE(x, y, pc, kc), Re.Number(n, d), x1, _, yl, yh)
  %ey1 : S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(op), InsE(x, y, pc, kc), Re.Number(n, d), x1, x2, _, yh)
  %ey2 : S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(op), InsE(x, y, pc, kc), Re.Number(n, d), x1, x2, y1, _)
  ins

def decode.ins.two(+op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +nax: Ex.NotAny(x), +nay: Ex.NotAny(y), +hcomp: Ex.Compat(x, y),
  rmx: Ex.RefMatch(x, n, m, fp, xl, xh), rmy: Ex.RefMatch(y, n, m, fp, yl, yh),
  hb: Bl.Block(Con{Cd.Instr{op, x, y, 0, d}, rest}, n, m, pc, kc)) ->
  S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(op), InsE(x, y, pc, kc), Re.Number(n, d), xl, xh, yl, yh):
  decode.ins.two.of(op, x, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, nax, nay,
    Ex.decode.ins(op, x, y, d, rest, n, m, pc, kc, fp, xl, xh, yl, yh, hcomp, rmx, rmy, hb))

def InsW0(+op: Ma.Op, +x: Cd.Ref, +pc: U32, +kc: U32) -> U32:
  +mx = Cd.Ref.mode(x, U32.sub(kc, pc))
  +ee = InsE(x, Cd.Ref.any{}, pc, kc)
  U32.or(U32.or(Ma.Op.number(op), U32.shln(De.Mode.m(mx), 8n)), U32.or(U32.shln(1, 10n), U32.shln(ee, 12n)))

def InsW1(+x: Cd.Ref, +pc: U32, +kc: U32) -> U32:
  De.Mode.a(Cd.Ref.mode(x, U32.sub(kc, pc)))

def any.arg.of_mode(mx: Cd.Mode, n: Re.Nums, +op: Ma.Op, +d: Cd.Word32, +m: Mm.Buffers, +pc: U32, +fp: Nat,
  hc: De.Code(De.Link.words(Cd.Modes.instr(mx, Cd.Mode{1, 0, 0, Nil{}}, Ma.Op.number(op), 0, d, Nil{}), n, Nil{}), m, pc)) ->
  O.Arg(O.Mode.const{}, 0, U32.or(0, U32.or(De.Mode.e(mx), 0)), pc, U32.from_nat(fp), m,
    U32.or(U32.or(Ma.Op.number(op), U32.shln(De.Mode.m(mx), 8n)), U32.or(U32.shln(1, 10n), U32.shln(U32.or(0, U32.or(De.Mode.e(mx), 0)), 12n))),
    De.Mode.a(mx)):
  match mx n hc:
    case Cd.Mode{+m0, +a0, +i0, _} Re.Nums{+ps0, +ls0} hc0:
      +ee = U32.or(0, U32.or(i0, 0))
      +w0 = U32.or(U32.or(Ma.Op.number(op), U32.shln(m0, 8n)), U32.or(U32.shln(1, 10n), U32.shln(ee, 12n)))
      Bl.any.arg(w0, a0, 0, Re.Number(Re.Nums{ps0, ls0}, d), m, ee, pc, U32.from_nat(fp), hc0)

def any.arg.of_hc(+n: Re.Nums, +op: Ma.Op, +x: Cd.Ref, +d: Cd.Word32, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat,
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))), Ma.Op.number(op), 0, d, Nil{}), n, Nil{}), m, pc)) ->
  O.Arg(O.Mode.const{}, 0, InsE(x, Cd.Ref.any{}, pc, kc), pc, U32.from_nat(fp), m, InsW0(op, x, pc, kc), InsW1(x, pc, kc)):
  any.arg.of_mode(Cd.Ref.mode(x, U32.sub(kc, pc)), n, op, d, m, pc, fp, hc)

def decode.ins.one.of(+op: Ma.Op, +x: Cd.Ref, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat,
  +xl: U32, +xh: U32, +nax: Ex.NotAny(x),
  +he: {N.fits(20n, U32.to_nat(InsE(x, Cd.Ref.any{}, pc, kc))) == True{} : Bool},
  +hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))), Ma.Op.number(op), 0, d, Nil{}), n, Nil{}), m, pc),
  rx: Sigma<&2, &2, O.Mode, mo => Sigma<&2, &2, U32, x1 => Sigma<&2, &2, U32, x2 =>
    K.P2(Ex.IsVal(x, xl, xh, x1, x2), K.P2({De.Mode.m(Cd.Ref.mode(x, U32.sub(kc, pc))) == O.Mode.number(mo) : U32},
      O.Arg(mo, De.Mode.a(Cd.Ref.mode(x, U32.sub(kc, pc))), InsE(x, Cd.Ref.any{}, pc, kc), pc, U32.from_nat(fp), m, x1, x2)))>>>) ->
  S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(op), InsE(x, Cd.Ref.any{}, pc, kc), Re.Number(n, d), xl, xh, InsW0(op, x, pc, kc), InsW1(x, pc, kc)):
  (+px, (+x1, (+x2, (vx, (hm, hx))))) = rx
  +qx = Ex.isval.eq(x, xl, xh, x1, x2, nax, vx)
  +ex1 = K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, qx)
  +ex2 = K.p2.snd({x1 == xl : U32}, {x2 == xh : U32}, qx)
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, Cd.Mode.size(mx)))
  %ex1 : S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(op), InsE(x, Cd.Ref.any{}, pc, kc), Re.Number(n, d), _, xh, InsW0(op, x, pc, kc), InsW1(x, pc, kc))
  %ex2 : S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(op), InsE(x, Cd.Ref.any{}, pc, kc), Re.Number(n, d), x1, _, InsW0(op, x, pc, kc), InsW1(x, pc, kc))
  De.instr(m, pc, U32.from_nat(fp), op, mx, my, 0, d, Nil{}, n, px, O.Mode.const{}, x1, x2, InsW0(op, x, pc, kc), InsW1(x, pc, kc),
    hm, {==}, he, hc, hx, any.arg.of_hc(n, op, x, d, m, pc, kc, fp, hc))

def decode.ins.one(+op: Ma.Op, +x: Cd.Ref, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32,
  +nax: Ex.NotAny(x), +hcomp: Ex.Compat(x, Cd.Ref.any{}),
  rmx: Ex.RefMatch(x, n, m, fp, xl, xh),
  hb: Bl.Block(Con{Cd.Instr{op, x, Cd.Ref.any{}, 0, d}, rest}, n, m, pc, kc)) ->
  S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(op), InsE(x, Cd.Ref.any{}, pc, kc), Re.Number(n, d), xl, xh, InsW0(op, x, pc, kc), InsW1(x, pc, kc)):
  (+hc, (+hk, _)) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +a2 = U32.add(at, Cd.Mode.size(mx))
  +my = Cd.Ref.mode(Cd.Ref.any{}, a2)
  +ee = InsE(x, Cd.Ref.any{}, pc, kc)
  +ins_ws = De.Link.words(Cd.Modes.instr(mx, my, Ma.Op.number(op), 0, d, Nil{}), n, Nil{})
  +hlen : {List.length(&2, U32, ins_ws) == 4n : Nat} =
    Equal.trans(Nat, List.length(&2, U32, ins_ws), List.length(&2, Cd.Word32, Cd.Modes.instr(mx, my, Ma.Op.number(op), 0, d, Nil{})), 4n,
      Ly.link.len.nil(Cd.Modes.instr(mx, my, Ma.Op.number(op), 0, d, Nil{}), n),
      Ly.modes.instr.len(mx, my, Ma.Op.number(op), 0, d))
  +sp_k = Ex.link.mode.split(x, Cd.Ref.any{}, at, n, m, kc, hk)
  +hkx = K.p2.fst(De.Code(De.Link.words(Cd.Mode.words(mx, Nil{}), n, De.Link.words(Cd.Mode.words(my, Nil{}), n, Nil{})), m, kc),
    De.Code(De.Link.words(Cd.Mode.words(my, Nil{}), n, Nil{}), m, U32.add(kc, Cd.Mode.size(mx))), sp_k)
  decode.ins.one.of(op, x, d, n, m, pc, kc, fp, xl, xh, nax, Ex.compat.e(x, Cd.Ref.any{}, at, a2, hcomp), hc,
    Ex.ref.to.arg(x, at, ee, pc, fp, kc, n, m, xl, xh, De.Link.words(Cd.Mode.words(my, Nil{}), n, Nil{}), ins_ws,
      Bl.u32.sub.cancel(pc, kc), Ex.compat.ex(x, Cd.Ref.any{}, at, a2, hcomp), hc, hlen, hkx, rmx))

# Word representation helpers
def mem.get.set.at1(ws: List<&2, Nt.Wd>, +w: Nt.Wd) ->
  {Nt.Mem.get(Nt.Wds.set(ws, Nt.Flat.at(), w), Nt.Flat.at()) == w : Nt.Wd}:
  match ws:
    case Nil{}: {==}
    case Con{_, Nil{}}: {==}
    case Con{_, Con{_, _}}: {==}

def wd.adr.lo(+n: Re.Nums, +a: Nat, +lo: U32, +hi: U32, hr: Re.Is(n, Nt.Wd.adr{a}, lo, hi)) -> {lo == Cd.Low8(a) : U32}:
  (_, (elo, _)) = hr
  Equal.trans(U32, lo, Re.Number(n, Cd.Word32.k{Cd.Low8(a)}), Cd.Low8(a), elo, Ex.number.k(n, Cd.Low8(a)))

def wd.num.lo(+n: Re.Nums, +k: Nat, +lo: U32, +hi: U32, hr: Re.Is(n, Nt.Wd.num{k}, lo, hi)) -> {lo == U32.from_nat(k) : U32}:
  (_, (elo, _)) = hr
  Equal.trans(U32, lo, Re.Number(n, Cd.Word32.k{U32.from_nat(k)}), U32.from_nat(k), elo, Ex.number.k(n, U32.from_nat(k)))

def wd.byte.lo(+n: Re.Nums, +b: Word(8n), +lo: U32, +hi: U32, hr: Re.Is(n, Nt.Wd.word{8n, b}, lo, hi)) ->
  {lo == U32{Sd.Word.resize(8n, 32n, b)} : U32}:
  (_, (elo, _)) = hr
  Equal.trans(U32, lo, Re.Number(n, Cd.Word32.k{U32{Sd.Word.resize(8n, 32n, b)}}), U32{Sd.Word.resize(8n, 32n, b)},
    elo, Ex.number.k(n, U32{Sd.Word.resize(8n, 32n, b)}))

# Common StepTo -> Step5 packer (cells.bend operations)
def step5.of_cells(+b1: Nat, +b2: Nat, +bt: Nat, +n: Re.Nums, +top: Nat,
  +ws: List<&2, Nt.Wd>, +ws2: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +gs_r2: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc2: U32, +kc2: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: L.Le(Nat.add(b1, b2), bt), +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1),
  +eflat: {Nt.Mem.get(ws2, Nt.Flat.at()) == Nt.Mem.get(ws, Nt.Flat.at()) : Nt.Wd},
  +hgs2: Li.Le(List.length(&2, Nt.Wd, gs_r2), 8n),
  +hsi1: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most),
  hbr1: Bl.Block(Ex.Out.xs(r), n, m1, pc2, kc2),
  st2: Ce.StepTo(b2, n, top, U32.from_nat(Nat.double(top)), Nt.State{ws2, gs_r2, pg, U32.to_nat(most), Nil{}}, vs2, cs, bank, Md.Steps(k1, c, most), m1, pc2, acc, gs, xs, qs, most)) ->
  Step5(bt, n, top, ws2, gs_r2, pg, vs2, cs, bank, r, c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+hk2, (+s3_2, (sm2, (hi5_2, at2)))))) = st2
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  (Nat.add(k1, k2), (m2, (pc2, (kc2,
    (K.le.trans(Nat.add(k1, k2), Nat.add(b1, b2), bt, Ct.le.add(k1, b1, k2, b2, hk1, hk2), hle),
     (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
      (Bl.block.same3(Ex.Out.xs(r), n, m1, m2, pc2, kc2, s3_2, hbr1),
       (state_inv.of_cells(n, top, two, ws, ws2, gs_r, gs_r2, pg, U32.to_nat(most), vs, vs2, cs, bank, m1, m2, most, eflat, hgs2, sm2, hi5_2, hsi1),
        %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
          Aw.At(_, m2, pc2, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs);
        at2))))))))

# 5b.1 step.set
def step.set.of(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +e: Nt.Exp, +w: Nt.Wd, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hi8: Li.Le(1n+i, 8n), +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  ne: Ex.NeedRes(e, True{}, List.length(&2, Nt.Wd, vs), Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, List.length(&2, Nt.Wd, vs)), r),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, w, Ex.Exp.budget(e), c, m, pc, acc, gs, xs, qs, most)) ->
  Step5(Nat.add(Ex.Exp.budget(e), 2n), n, top, ws, Nt.Wds.set(gs_r, i, w), pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (rw, (+rmx1, (+rbx, (+nax, (_, (_, (+hut, (_, (+hb1, at1)))))))))))))))))))) = ne
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +re = Cd.Exp.ref(e, True{}, t)
  +r1 = Cd.Reg.put(U32.add(8, U32.from_nat(i)), re, r)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, True{}, t, r1)), Cd.Out.count(r1))
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.set{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{U32.add(8, U32.from_nat(i))}}
  +hb1a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m1, pc1, kc1) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +hbr1 = block.tail(Ma.Op.set{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{U32.add(8, U32.from_nat(i))}, Ex.Out.xs(r), n, m1, pc1, kc1, hb1a)
  +kc2 = U32.add(kc1, Bl.Mode.consts(Cd.Ref.mode(re, U32.sub(kc1, pc1)), Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc1, pc1), Cd.Mode.size(Cd.Ref.mode(re, U32.sub(kc1, pc1)))))))
  +hsi1 = state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +hgs8 = state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)
  +hgs2 = Ce.wds.set.len.le(gs_r, i, w, 8n, hgs8, hi8)
  +hr1 = Ct.inv.room(n, top, two, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m1, hi1)
  +rbx_top = ref_bound.mono(re, Cd.Exp.next(e, True{}, t), top, hut, rbx)
  +hcomp = Ex.compat.any.r(re, n, m1, fp, xl, xh, rmx1)
  step5.of_cells(Ex.Exp.budget(e), 2n, Nat.add(Ex.Exp.budget(e), 2n), n, top, ws, ws, gs_r, Nt.Wds.set(gs_r, i, w), pg, vs, vs, cs, bank, r, c, k1, m, m1, U32.add(pc1, 4), kc2, acc, gs, xs, qs, most,
    K.le.refl(Nat.add(Ex.Exp.budget(e), 2n)), hk1, s3_1, {==}, hgs2, hsi1, hbr1,
    Ce.ins.set(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, i, w, InsE(re, Cd.Ref.any{}, pc1, kc1), xl, xh, InsW0(Ma.Op.set{}, re, pc1, kc1), InsW1(re, pc1, kc1),
      Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most, hi8, hgs8, hvs_top, hsp, htop, rw,
      state_inv.inv5(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), at1,
      +m2 => +ws2 => +lw =>
        (%Ex.number.k(n, U32.add(8, U32.from_nat(i))) : S.Ins(m2, pc1, U32.from_nat(fp), 58, InsE(re, Cd.Ref.any{}, pc1, kc1), _, xl, xh, InsW0(Ma.Op.set{}, re, pc1, kc1), InsW1(re, pc1, kc1));
         decode.ins.one(Ma.Op.set{}, re, Cd.Word32.k{U32.add(8, U32.from_nat(i))}, Ex.Out.xs(r), n, m2, pc1, kc1, fp, xl, xh, nax, hcomp,
           Ex.ref.match.low(re, n, ws2, m1, m2, sp, top, bank, xl, xh, lw, hr1, hsp, rbx_top, rmx1),
           Bl.block.same3(Con{ins0, Ex.Out.xs(r)}, n, m1, m2, pc1, kc1, Bl.same3.low(ws2, m1, m2, lw), hb1a)))))

# LAW: Execute Nt.Ins.set (Reg.put) preserving StateInv in <= Ex.Exp.budget(e) + 2 steps
def step.set(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +e: Nt.Exp, +w: Nt.Wd, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hi8: Li.Le(1n+i, 8n), +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(e, True{}, List.length(&2, Nt.Wd, vs), Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, List.length(&2, Nt.Wd, vs)), r))), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Nt.Exp.is_valid(e, nv) == True{} : Bool},
  +ev: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{w} : Maybe<&2, Nt.Wd>},
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Exp.need(e, True{}, List.length(&2, Nt.Wd, vs), Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, List.length(&2, Nt.Wd, vs)), r))), n),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(e, True{}, List.length(&2, Nt.Wd, vs), Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, List.length(&2, Nt.Wd, vs)), r))), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  K.P2(InstrWordsOk(Ex.Out.xs(r), n),
    Step5(Nat.add(Ex.Exp.budget(e), 2n), n, top, ws, Nt.Wds.set(gs_r, i, w), pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most)):
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +r1 = Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, t), r)
  +sc = need.ok.one(e, True{}, t, Ma.Op.set{}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.add(8, U32.from_nat(i))}, r, n, nv, hbool, hv, hiw)
  +hoke = K.p2.fst(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n), sc)
  +hiw_r = K.p2.snd(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n), sc)
  (hiw_r,
   step.set.of(n, top, ws, gs_r, pg, vs, cs, bank, i, e, w, r, c, m, pc, acc, gs, xs, qs, most, hi8, htop, hvs_top, hsp, hsi,
     exp.need.of_code(e, True{}, t, r1, n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, w, c, m, pc, kc, acc, gs, xs, qs, most, nv,
       state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi),
       K.le.refl(t), hvs_top, htop_o, hsp, hbool, hu, hv, hoke, ev,
       state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb, at)))

# 5b.2 step.store
def step.store.step2(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +aw: Nt.Wd, +b: Nat, +ew: Nt.Wd, +al: U32, +ah: U32,
  +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(a)), +s3_1: Bl.Same3(m, m1),
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hplus: {Nt.Wd.plus(Some{aw}, i) == Some{b} : Maybe<&2, Nat>},
  +hhas: {Nt.Mem.has(b, pg) == True{} : Bool}, +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hut_a: Li.Le(Cd.Exp.next(a, False{}, List.length(&2, Nt.Wd, vs)), top),
  raw: Re.Is(n, aw, al, ah),
  +rma1: Ex.RefMatch(Cd.Exp.ref(a, False{}, List.length(&2, Nt.Wd, vs)), n, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), al, ah),
  +rba: Ex.RefBound(Cd.Exp.ref(a, False{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(a, False{}, List.length(&2, Nt.Wd, vs))),
  +naa: Ex.NotAny(Cd.Exp.ref(a, False{}, List.length(&2, Nt.Wd, vs))),
  +hlva: {Cd.Ref.leaves(Cd.Exp.ref(a, False{}, List.length(&2, Nt.Wd, vs))) == True{} : Bool},
  +hsi1: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most),
  ne: Ex.NeedRes(e, True{}, Cd.Exp.next(a, False{}, List.length(&2, Nt.Wd, vs)),
    Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(e, True{}, Cd.Exp.next(a, False{}, List.length(&2, Nt.Wd, vs))), i, r),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, ew, Ex.Exp.budget(e), Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most)) ->
  Step5(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), n, top, Nt.Wds.set(ws, b, ew), gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+kc2, (+el, (+eh, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (+hi2, (rew, (+rme2, (+rbe, (+nae, (_, (_, (+hut_e, (_, (+hb2, at2)))))))))))))))))))) = ne
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +u = Cd.Exp.next(a, False{}, t)
  +ra = Cd.Exp.ref(a, False{}, t)
  +re = Cd.Exp.ref(e, True{}, u)
  +r2 = Cd.Put(Ma.Op.store{}, ra, re, i, r)
  +pc2 = Ex.JumpTarget(pc1, Cd.Out.count(Cd.Exp.need(e, True{}, u, r2)), Cd.Out.count(r2))
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.store{}, ra, re, 0, Cd.Word32.k{U32.from_nat(i)}}
  +hb2a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m2, pc2, kc2) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +hbr2 = block.tail(Ma.Op.store{}, ra, re, 0, Cd.Word32.k{U32.from_nat(i)}, Ex.Out.xs(r), n, m2, pc2, kc2, hb2a)
  +kc3 = U32.add(kc2, Bl.Mode.consts(Cd.Ref.mode(ra, U32.sub(kc2, pc2)), Cd.Ref.mode(re, U32.add(U32.sub(kc2, pc2), Cd.Mode.size(Cd.Ref.mode(ra, U32.sub(kc2, pc2)))))))
  +hsi2 = state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m1, m2, most, sm2, hi2, hsi1)
  +hr2 = Ct.inv.room(n, top, two, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m2, hi2)
  +rma2 = Ex.ref.match.keep_below(ra, n, m1, m2, fp, u, al, ah, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rba, rma1)
  +rba_top = ref_bound.mono(ra, u, top, hut_a, rba)
  +rbe_top = ref_bound.mono(re, Cd.Exp.next(e, True{}, u), top, hut_e, rbe)
  +hcomp = Ex.compat.leaves.l(ra, re, n, m2, fp, el, eh, hlva, rme2)
  +k12 = Nat.add(k1, k2)
  +s3_12 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
  +at2p : Aw.At(Md.Steps(k12, c, most), m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs) =
    (%Equal.sym(Md.Cfg, Md.Steps(k12, c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) : Aw.At(_, m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs); at2)
  step5.of_cells(Nat.add(Ex.Exp.budget(a), Ex.Exp.budget(e)), 2n, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)),
    n, top, ws, Nt.Wds.set(ws, b, ew), gs_r, gs_r, pg, vs, vs, cs, bank, r, c, k12, m, m2, U32.add(pc2, 4), kc3, acc, gs, xs, qs, most,
    Li.le([Ex.Exp.budget(a), Ex.Exp.budget(e)], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{2n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{2n}}}, Unit{}, {==}),
    Ct.le.add(k1, Ex.Exp.budget(a), k2, Ex.Exp.budget(e), hk1, hk2), s3_12, Ce.mem.get.set.ne1(ws, b, ew, hne1),
    state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), hsi2, hbr2,
    Ce.ins.store(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, aw, i, b, ew, InsE(ra, re, pc2, kc2), al, ah, el, eh,
      Md.Steps(k12, c, most), m2, pc2, acc, gs, xs, qs, most,
      state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), hvs_top, hsp, htop,
      hplus, hhas, hne1, state_inv.ws_fits31(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2),
      raw, rew, state_inv.inv5(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), at2p,
      +m3 => +ws3 => +lw =>
        (%Ex.number.k(n, U32.from_nat(i)) : S.Ins(m3, pc2, U32.from_nat(fp), 55, InsE(ra, re, pc2, kc2), _, al, ah, el, eh);
         decode.ins.two(Ma.Op.store{}, ra, re, Cd.Word32.k{U32.from_nat(i)}, Ex.Out.xs(r), n, m3, pc2, kc2, fp, al, ah, el, eh, naa, nae, hcomp,
           Ex.ref.match.low(ra, n, ws3, m2, m3, sp, top, bank, al, ah, lw, hr2, hsp, rba_top, rma2),
           Ex.ref.match.low(re, n, ws3, m2, m3, sp, top, bank, el, eh, lw, hr2, hsp, rbe_top, rme2),
           Bl.block.same3(Con{ins0, Ex.Out.xs(r)}, n, m2, m3, pc2, kc2, Bl.same3.low(ws3, m2, m3, lw), hb2a)))))

def step.store.step1(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +aw: Nt.Wd, +b: Nat, +ew: Nt.Wd, +r: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hve: {Nt.Exp.is_valid(e, nv) == True{} : Bool}, +hoke: Ex.ExpOk(ScrubExp(e), n),
  +eve: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{ew} : Maybe<&2, Nt.Wd>},
  +hplus: {Nt.Wd.plus(Some{aw}, i) == Some{b} : Maybe<&2, Nat>},
  +hhas: {Nt.Mem.has(b, pg) == True{} : Bool}, +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  na: Ex.NeedRes(a, False{}, List.length(&2, Nt.Wd, vs),
    Cd.Exp.need(e, True{}, Cd.Exp.next(a, False{}, List.length(&2, Nt.Wd, vs)),
      Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(e, True{}, Cd.Exp.next(a, False{}, List.length(&2, Nt.Wd, vs))), i, r)),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, aw, Ex.Exp.budget(a), c, m, pc, acc, gs, xs, qs, most)) ->
  Step5(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), n, top, Nt.Wds.set(ws, b, ew), gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+al, (+ah, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (raw, (rma1, (+rba, (+naa, (+hlva, (+htu, (+hut_a, (+htr1, (+hb1, at1)))))))))))))))))))) = na
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +u = Cd.Exp.next(a, False{}, t)
  +r2 = Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, t), Cd.Exp.ref(e, True{}, u), i, r)
  +r1 = Cd.Exp.need(e, True{}, u, r2)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(a, False{}, t, r1)), Cd.Out.count(r1))
  +hsi1 = state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  step.store.step2(n, top, ws, gs_r, pg, vs, cs, bank, a, i, e, aw, b, ew, al, ah, r, c, k1, m, m1, pc1, acc, gs, xs, qs, most,
    hk1, s3_1, htop, hvs_top, hsp, hplus, hhas, hne1, hut_a, raw, rma1, rba, naa, hlva, hsi1,
    exp.need.of_code(e, True{}, u, r2, n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, ew,
      Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most, nv,
      state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), htu, hut_a, htr1, hsp, hbool, hu, hve, hoke, eve, hi1, hb1, at1))

# LAW: Execute Nt.Ins.store preserving StateInv in <= budget(a) + budget(e) + 2 steps
def step.store(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +aw: Nt.Wd, +b: Nat, +ew: Nt.Wd, +r: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(a, False{}, List.length(&2, Nt.Wd, vs),
    Cd.Exp.need(e, True{}, Cd.Exp.next(a, False{}, List.length(&2, Nt.Wd, vs)),
      Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(e, True{}, Cd.Exp.next(a, False{}, List.length(&2, Nt.Wd, vs))), i, r)))), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hva: {Nt.Exp.is_valid(a, nv) == True{} : Bool}, +hve: {Nt.Exp.is_valid(e, nv) == True{} : Bool},
  +eva: {Nt.Exp.run(a, vs, ws, gs_r, pg) == Some{aw} : Maybe<&2, Nt.Wd>},
  +eve: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{ew} : Maybe<&2, Nt.Wd>},
  +hplus: {Nt.Wd.plus(Some{aw}, i) == Some{b} : Maybe<&2, Nat>},
  +hhas: {Nt.Mem.has(b, pg) == True{} : Bool}, +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Exp.need(a, False{}, List.length(&2, Nt.Wd, vs),
    Cd.Exp.need(e, True{}, Cd.Exp.next(a, False{}, List.length(&2, Nt.Wd, vs)),
      Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(e, True{}, Cd.Exp.next(a, False{}, List.length(&2, Nt.Wd, vs))), i, r)))), n),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(a, False{}, List.length(&2, Nt.Wd, vs),
    Cd.Exp.need(e, True{}, Cd.Exp.next(a, False{}, List.length(&2, Nt.Wd, vs)),
      Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(e, True{}, Cd.Exp.next(a, False{}, List.length(&2, Nt.Wd, vs))), i, r)))), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  K.P2(InstrWordsOk(Ex.Out.xs(r), n),
    Step5(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), n, top, Nt.Wds.set(ws, b, ew), gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most)):
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +u = Cd.Exp.next(a, False{}, t)
  +r2 = Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, t), Cd.Exp.ref(e, True{}, u), i, r)
  +r1 = Cd.Exp.need(e, True{}, u, r2)
  +sc = need.ok.two(a, False{}, t, e, True{}, u, Ma.Op.store{}, 0, Cd.Word32.k{U32.from_nat(i)}, r, n, nv, hbool, hva, hve, hiw)
  +hoka = K.p2.fst(Ex.ExpOk(ScrubExp(a), n), K.P2(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n)), sc)
  +sc1 = K.p2.snd(Ex.ExpOk(ScrubExp(a), n), K.P2(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n)), sc)
  +hoke = K.p2.fst(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n), sc1)
  +hiw_r = K.p2.snd(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n), sc1)
  (hiw_r,
   step.store.step1(n, top, ws, gs_r, pg, vs, cs, bank, a, i, e, aw, b, ew, r, c, m, pc, acc, gs, xs, qs, most, nv,
     htop, hvs_top, hsp, hbool, hu, hve, hoke, eve, hplus, hhas, hne1, hsi,
     exp.need.of_code(a, False{}, t, r1, n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, aw, c, m, pc, kc, acc, gs, xs, qs, most, nv,
       state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi),
       K.le.refl(t), hvs_top, htop_o, hsp, hbool, hu, hva, hoka, eva,
       state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb, at)))

# 5b.3 step.put (add + need e + put byte)
def step.put.step4(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +a0: Nat, +off: Nat, +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd, +ah: U32,
  +r: Cd.Out, +c: Md.Cfg, +k123: Nat, +m: Mm.Buffers, +m3: Mm.Buffers, +pc3: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk123: L.Le(k123, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), 2n))), +s3_123: Bl.Same3(m, m3),
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +epl: {Nt.Place.of(off, a0) == Nt.Place{b, j} : Nt.Place},
  +hhas: {Nt.Mem.has(b, pg) == True{} : Bool}, +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hput: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  hhold3: W.Holds(m3, 0, St.At(Nat.add(List.length(&2, Nt.Wd, vs), Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), U32.add(Cd.Low8(a0), U32.from_nat(off)), ah),
  +hsi3: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m3, most),
  ne: Ex.NeedRes(e, True{}, 1n+List.length(&2, Nt.Wd, vs),
    Cd.Put(Ma.Op.put{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.Exp.ref(e, True{}, 1n+List.length(&2, Nt.Wd, vs)), 0n, r),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, Nt.Wd.word{8n, byte}, Ex.Exp.budget(e), Md.Steps(k123, c, most), m3, pc3, acc, gs, xs, qs, most)) ->
  Step5(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(e), 4n))), n, top, Nt.Wds.set(ws, b, w_new), gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most):
  (+k4, (+m4, (+kc4, (+el, (+eh, (+hk4, (+s3_4, (+sm4, (_, (+kb4, (+hi4, (rew, (+rme4, (+rbe, (+nae, (_, (_, (+hut_e, (_, (+hb4, at4)))))))))))))))))))) = ne
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +re = Cd.Exp.ref(e, True{}, 1n+t)
  +r4 = Cd.Put(Ma.Op.put{}, Cd.Ref.local{t}, re, 0n, r)
  +pc4 = Ex.JumpTarget(pc3, Cd.Out.count(Cd.Exp.need(e, True{}, 1n+t, r4)), Cd.Out.count(r4))
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.put{}, Cd.Ref.local{t}, re, 0, Cd.Word32.k{0}}
  +hb4a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m4, pc4, kc4) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m4, pc4, kc4); hb4)
  +hbr4 = block.tail(Ma.Op.put{}, Cd.Ref.local{t}, re, 0, Cd.Word32.k{0}, Ex.Out.xs(r), n, m4, pc4, kc4, hb4a)
  +kc5 = U32.add(kc4, Bl.Mode.consts(Cd.Ref.mode(Cd.Ref.local{t}, U32.sub(kc4, pc4)), Cd.Ref.mode(re, U32.add(U32.sub(kc4, pc4), Cd.Mode.size(Cd.Ref.mode(Cd.Ref.local{t}, U32.sub(kc4, pc4)))))))
  +hsi4 = state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m3, m4, most, sm4, hi4, hsi3)
  +hr4 = Ct.inv.room(n, top, two, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m4, hi4)
  +hhold4 = Ex.holds.same_slot(m3, m4, 0, Nat.add(t, fp), U32.add(Cd.Low8(a0), U32.from_nat(off)), ah, Ex.keep.below.at(1n+t, t, m3, m4, fp, K.le.refl(1n+t), kb4), hhold3)
  +eel = wd.byte.lo(n, byte, el, eh, rew)
  +rbe_top = ref_bound.mono(re, Cd.Exp.next(e, True{}, 1n+t), top, hut_e, rbe)
  +hcomp = Ex.compat.leaves.l(Cd.Ref.local{t}, re, n, m4, fp, el, eh, {==}, rme4)
  +hvs_le = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs_top, Unit{}), {==})
  +k1234 = Nat.add(k123, k4)
  +s3_1234 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m4, 3), Mm.Buffers.at(m3, 3), Mm.Buffers.at(m, 3), s3_4, s3_123)
  +at4p : Aw.At(Md.Steps(k1234, c, most), m4, pc4, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs) =
    (%Equal.sym(Md.Cfg, Md.Steps(k1234, c, most), Md.Steps(k4, Md.Steps(k123, c, most), most), Hs.steps.add(k123, k4, c, most)) : Aw.At(_, m4, pc4, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs); at4)
  step5.of_cells(Nat.add(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), 2n)), Ex.Exp.budget(e)), 2n,
    Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(e), 4n))),
    n, top, ws, Nt.Wds.set(ws, b, w_new), gs_r, gs_r, pg, vs, vs, cs, bank, r, c, k1234, m, m4, U32.add(pc4, 4), kc5, acc, gs, xs, qs, most,
    Li.le([Ex.Exp.budget(a), Ex.Exp.budget(x), Ex.Exp.budget(e)], [],
      Li.E.a{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{2n}}}, Li.E.v{2n}}, Li.E.k{2n}},
      Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.k{4n}}}}, Unit{}, {==}),
    Ct.le.add(k123, Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), 2n)), k4, Ex.Exp.budget(e), hk123, hk4), s3_1234,
    Ce.mem.get.set.ne1(ws, b, w_new, hne1),
    state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m4, most, hsi4), hsi4, hbr4,
    Ce.ins.put.byte(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, a0, off, b, j, byte, w_new, InsE(Cd.Ref.local{t}, re, pc4, kc4), ah, eh,
      Md.Steps(k1234, c, most), m4, pc4, acc, gs, xs, qs, most,
      state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m4, most, hsi4), hvs_le, hsp, htop,
      epl, hhas, hne1, state_inv.ws_fits31(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m4, most, hsi4),
      hput, state_inv.inv5(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m4, most, hsi4), at4p,
      +m5 => +ws5 => +lw =>
        (%eel : S.Ins(m5, pc4, U32.from_nat(fp), 56, InsE(Cd.Ref.local{t}, re, pc4, kc4), 0, U32.add(Cd.Low8(a0), U32.from_nat(off)), ah, _, eh);
         %Ex.number.k(n, 0) : S.Ins(m5, pc4, U32.from_nat(fp), 56, InsE(Cd.Ref.local{t}, re, pc4, kc4), _, U32.add(Cd.Low8(a0), U32.from_nat(off)), ah, el, eh);
         decode.ins.two(Ma.Op.put{}, Cd.Ref.local{t}, re, Cd.Word32.k{0}, Ex.Out.xs(r), n, m5, pc4, kc4, fp, U32.add(Cd.Low8(a0), U32.from_nat(off)), ah, el, eh, Unit{}, nae, hcomp,
           Ex.ref.match.low(Cd.Ref.local{t}, n, ws5, m4, m5, sp, top, bank, U32.add(Cd.Low8(a0), U32.from_nat(off)), ah, lw, hr4, hsp, hvs_top, hhold4),
           Ex.ref.match.low(re, n, ws5, m4, m5, sp, top, bank, el, eh, lw, hr4, hsp, rbe_top, rme4),
           Bl.block.same3(Con{ins0, Ex.Out.xs(r)}, n, m4, m5, pc4, kc4, Bl.same3.low(ws5, m4, m5, lw), hb4a)))))

def step.put.step3(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +a0: Nat, +off: Nat, +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd, +ah: U32,
  +r: Cd.Out, +c: Md.Cfg, +k12: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc2: U32, +kc3: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hk12: L.Le(k12, Nat.add(Ex.Exp.budget(a), Ex.Exp.budget(x))), +s3_12: Bl.Same3(m, m2),
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +htop_n2: Li.Le(Ex.Out.top(Cd.Exp.need(e, True{}, 1n+List.length(&2, Nt.Wd, vs), Cd.Put(Ma.Op.put{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.Exp.ref(e, True{}, 1n+List.length(&2, Nt.Wd, vs)), 0n, r))), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hve: {Nt.Exp.is_valid(e, nv) == True{} : Bool}, +hoke: Ex.ExpOk(ScrubExp(e), n),
  +eve: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.word{8n, byte}} : Maybe<&2, Nt.Wd>},
  +epl: {Nt.Place.of(off, a0) == Nt.Place{b, j} : Nt.Place},
  +hhas: {Nt.Mem.has(b, pg) == True{} : Bool}, +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hput: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  +hsi2: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most),
  hb_n2: Bl.Block(Ex.Out.xs(Cd.Exp.need(e, True{}, 1n+List.length(&2, Nt.Wd, vs), Cd.Put(Ma.Op.put{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.Exp.ref(e, True{}, 1n+List.length(&2, Nt.Wd, vs)), 0n, r))), n, m2, U32.add(pc2, 4), kc3),
  padd: Sigma<&2, &2, Nat, k3 => Sigma<&2, &2, Mm.Buffers, m3 =>
    K.P2(L.Le(k3, 2n), K.P2(Bl.Same3(m2, m3), K.P2(Ce.SameMem(m2, m3),
      K.P2({Mm.Buffers.at(m3, 1) == Mm.Buffers.at(m2, 1) : Maybe<&2, Mm.Buffer>},
        K.P2(Ce.Inv5(n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m3),
          K.P2(W.Holds(m3, 0, St.At(Nat.add(List.length(&2, Nt.Wd, vs), Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), U32.add(Cd.Low8(a0), U32.from_nat(off)), ah),
            Aw.At(Md.Steps(k3, Md.Steps(k12, c, most), most), m3, U32.add(pc2, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)))))))>>) ->
  Step5(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(e), 4n))), n, top, Nt.Wds.set(ws, b, w_new), gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most):
  (+k3, (+m3, (+hk3, (+s3_3, (sm3, (_, (+hi5_3, (hhold3, at3)))))))) = padd
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +r4 = Cd.Put(Ma.Op.put{}, Cd.Ref.local{t}, Cd.Exp.ref(e, True{}, 1n+t), 0n, r)
  +n2 = Cd.Exp.need(e, True{}, 1n+t, r4)
  +hsi3 = state_inv.of_cells(n, top, two, ws, ws, gs_r, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m2, m3, most, {==},
    state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), sm3, hi5_3, hsi2)
  +k123 = Nat.add(k12, k3)
  +s3_123 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_3, s3_12)
  +hk123 = K.le.trans(k123, Nat.add(Nat.add(Ex.Exp.budget(a), Ex.Exp.budget(x)), 2n), Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), 2n)),
    Ct.le.add(k12, Nat.add(Ex.Exp.budget(a), Ex.Exp.budget(x)), k3, 2n, hk12, hk3),
    Li.le([Ex.Exp.budget(a), Ex.Exp.budget(x)], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{2n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{2n}}}, Unit{}, {==}))
  +at3p : Aw.At(Md.Steps(k123, c, most), m3, U32.add(pc2, 4), U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs) =
    (%Equal.sym(Md.Cfg, Md.Steps(k123, c, most), Md.Steps(k3, Md.Steps(k12, c, most), most), Hs.steps.add(k12, k3, c, most)) : Aw.At(_, m3, U32.add(pc2, 4), U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs); at3)
  step.put.step4(n, top, ws, gs_r, pg, vs, cs, bank, a, x, e, a0, off, b, j, byte, w_new, ah, r, c, k123, m, m3, U32.add(pc2, 4), acc, gs, xs, qs, most,
    hk123, s3_123, htop, hvs_top, hsp, epl, hhas, hne1, hput, hhold3, hsi3,
    exp.need.of_code(e, True{}, 1n+t, r4, n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, Nt.Wd.word{8n, byte},
      Md.Steps(k123, c, most), m3, U32.add(pc2, 4), kc3, acc, gs, xs, qs, most, nv,
      state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m3, most, hsi3),
      Li.le([t], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), hvs_top, htop_n2, hsp, hbool, hu, hve, hoke, eve,
      state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m3, most, hsi3),
      Bl.block.same3(Ex.Out.xs(n2), n, m2, m3, U32.add(pc2, 4), kc3, s3_3, hb_n2), at3p))

def step.put.step2(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +a0: Nat, +off: Nat, +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd, +al: U32, +ah: U32,
  +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hk1: L.Le(k1, Ex.Exp.budget(a)), +s3_1: Bl.Same3(m, m1),
  +htop: Li.Le(1n, top), +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hve: {Nt.Exp.is_valid(e, nv) == True{} : Bool}, +hoke: Ex.ExpOk(ScrubExp(e), n),
  +eve: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.word{8n, byte}} : Maybe<&2, Nt.Wd>},
  +epl: {Nt.Place.of(off, a0) == Nt.Place{b, j} : Nt.Place},
  +hhas: {Nt.Mem.has(b, pg) == True{} : Bool}, +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hput: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  +hut_a: Li.Le(Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs)), top),
  +eal: {al == Cd.Low8(a0) : U32},
  +rma1: Ex.RefMatch(Cd.Exp.ref(a, True{}, List.length(&2, Nt.Wd, vs)), n, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), al, ah),
  +rba: Ex.RefBound(Cd.Exp.ref(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs))),
  +naa: Ex.NotAny(Cd.Exp.ref(a, True{}, List.length(&2, Nt.Wd, vs))),
  +hsi1: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most),
  nx: Ex.NeedRes(x, Cd.Exp.ok2(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs)),
    Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(x, Cd.Exp.ok2(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs))),
      List.length(&2, Nt.Wd, vs), Cd.Exp.need(e, True{}, 1n+List.length(&2, Nt.Wd, vs), Cd.Put(Ma.Op.put{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.Exp.ref(e, True{}, 1n+List.length(&2, Nt.Wd, vs)), 0n, r))),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, Nt.Wd.num{off}, Ex.Exp.budget(x), Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most)) ->
  Step5(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(e), 4n))), n, top, Nt.Wds.set(ws, b, w_new), gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+kc2, (+xl, (+xh, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (+hi2, (rwx, (+rmx2, (+rbx, (+nax, (+hlvx, (_, (+hut_x, (+htr_g1, (+hb2, at2)))))))))))))))))))) = nx
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +u = Cd.Exp.next(a, True{}, t)
  +ok2 = Cd.Exp.ok2(a, True{}, t)
  +ra = Cd.Exp.ref(a, True{}, t)
  +rx = Cd.Exp.ref(x, ok2, u)
  +r4 = Cd.Put(Ma.Op.put{}, Cd.Ref.local{t}, Cd.Exp.ref(e, True{}, 1n+t), 0n, r)
  +n2 = Cd.Exp.need(e, True{}, 1n+t, r4)
  +g1 = Cd.Give(Ma.Op.add{}, ra, rx, t, n2)
  +pc2 = Ex.JumpTarget(pc1, Cd.Out.count(Cd.Exp.need(x, ok2, u, g1)), Cd.Out.count(g1))
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.add{}, ra, rx, 0, Cd.Word32.k{U32.from_nat(t)}}
  +e_g1 = Equal.trans(List<&2, Cd.Instr>, Ex.Out.xs(g1), Ex.Out.xs(Cd.Put(Ma.Op.add{}, ra, rx, t, n2)), Con{ins0, Ex.Out.xs(n2)},
    Ex.out.xs.uses(Cd.Put(Ma.Op.add{}, ra, rx, t, n2), t), Ex.out.xs.ins(n2, ins0))
  +hb2a : Bl.Block(Con{ins0, Ex.Out.xs(n2)}, n, m2, pc2, kc2) = (%e_g1 : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +hb_n2 = block.tail(Ma.Op.add{}, ra, rx, 0, Cd.Word32.k{U32.from_nat(t)}, Ex.Out.xs(n2), n, m2, pc2, kc2, hb2a)
  +kc3 = U32.add(kc2, Bl.Mode.consts(Cd.Ref.mode(ra, U32.sub(kc2, pc2)), Cd.Ref.mode(rx, U32.add(U32.sub(kc2, pc2), Cd.Mode.size(Cd.Ref.mode(ra, U32.sub(kc2, pc2)))))))
  +gg1 = out.top.give.ge(Ma.Op.add{}, ra, rx, t, n2)
  +hvs_top = K.le.trans(1n+t, Ex.Out.top(g1), top, K.p2.fst(Li.Le(1n+t, Ex.Out.top(g1)), Li.Le(Ex.Out.top(n2), Ex.Out.top(g1)), gg1), htr_g1)
  +htop_n2 = K.le.trans(Ex.Out.top(n2), Ex.Out.top(g1), top, K.p2.snd(Li.Le(1n+t, Ex.Out.top(g1)), Li.Le(Ex.Out.top(n2), Ex.Out.top(g1)), gg1), htr_g1)
  +hsi2 = state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m1, m2, most, sm2, hi2, hsi1)
  +hr2 = Ct.inv.room(n, top, two, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m2, hi2)
  +rma2 = Ex.ref.match.keep_below(ra, n, m1, m2, fp, u, al, ah, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rba, rma1)
  +rba_top = ref_bound.mono(ra, u, top, hut_a, rba)
  +rbx_top = ref_bound.mono(rx, Cd.Exp.next(x, ok2, u), top, hut_x, rbx)
  +hcomp = Ex.compat.ok2(ok2, ra, rx, n, m2, fp, al, ah, xl, xh, {==}, hlvx, rma2, rmx2)
  +exl = wd.num.lo(n, off, xl, xh, rwx)
  +k12 = Nat.add(k1, k2)
  +s3_12 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
  +at2p : Aw.At(Md.Steps(k12, c, most), m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs) =
    (%Equal.sym(Md.Cfg, Md.Steps(k12, c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) : Aw.At(_, m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs); at2)
  step.put.step3(n, top, ws, gs_r, pg, vs, cs, bank, a, x, e, a0, off, b, j, byte, w_new, ah, r, c, k12, m, m2, pc2, kc3, acc, gs, xs, qs, most, nv,
    Ct.le.add(k1, Ex.Exp.budget(a), k2, Ex.Exp.budget(x), hk1, hk2), s3_12, htop, hvs_top, htop_n2, hsp, hbool, hu, hve, hoke, eve, epl, hhas, hne1, hput, hsi2, hb_n2,
    Ce.put.add(n, top, two, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, t, InsE(ra, rx, pc2, kc2), Cd.Low8(a0), ah, U32.from_nat(off), xh,
      Md.Steps(k12, c, most), m2, pc2, acc, gs, xs, qs, most,
      state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), K.le.refl(t), hvs_top, hsp,
      state_inv.inv5(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), at2p,
      +m3 => +ws3 => +lw =>
        (%eal : S.Ins(m3, pc2, U32.from_nat(fp), 7, InsE(ra, rx, pc2, kc2), U32.from_nat(t), _, ah, U32.from_nat(off), xh);
         %exl : S.Ins(m3, pc2, U32.from_nat(fp), 7, InsE(ra, rx, pc2, kc2), U32.from_nat(t), al, ah, _, xh);
         %Ex.number.k(n, U32.from_nat(t)) : S.Ins(m3, pc2, U32.from_nat(fp), 7, InsE(ra, rx, pc2, kc2), _, al, ah, xl, xh);
         decode.ins.two(Ma.Op.add{}, ra, rx, Cd.Word32.k{U32.from_nat(t)}, Ex.Out.xs(n2), n, m3, pc2, kc2, fp, al, ah, xl, xh, naa, nax, hcomp,
           Ex.ref.match.low(ra, n, ws3, m2, m3, sp, top, bank, al, ah, lw, hr2, hsp, rba_top, rma2),
           Ex.ref.match.low(rx, n, ws3, m2, m3, sp, top, bank, xl, xh, lw, hr2, hsp, rbx_top, rmx2),
           Bl.block.same3(Con{ins0, Ex.Out.xs(n2)}, n, m2, m3, pc2, kc2, Bl.same3.low(ws3, m2, m3, lw), hb2a)))))

def step.put.step1(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +a0: Nat, +off: Nat, +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top), +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvx: {Nt.Exp.is_valid(x, nv) == True{} : Bool}, +hve: {Nt.Exp.is_valid(e, nv) == True{} : Bool},
  +hokx: Ex.ExpOk(ScrubExp(x), n), +hoke: Ex.ExpOk(ScrubExp(e), n),
  +evx: {Nt.Exp.run(x, vs, ws, gs_r, pg) == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>},
  +eve: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.word{8n, byte}} : Maybe<&2, Nt.Wd>},
  +epl: {Nt.Place.of(off, a0) == Nt.Place{b, j} : Nt.Place},
  +hhas: {Nt.Mem.has(b, pg) == True{} : Bool}, +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hput: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  na: Ex.NeedRes(a, True{}, List.length(&2, Nt.Wd, vs),
    Cd.Exp.need(x, Cd.Exp.ok2(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs)),
      Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(x, Cd.Exp.ok2(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs))),
        List.length(&2, Nt.Wd, vs), Cd.Exp.need(e, True{}, 1n+List.length(&2, Nt.Wd, vs), Cd.Put(Ma.Op.put{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.Exp.ref(e, True{}, 1n+List.length(&2, Nt.Wd, vs)), 0n, r)))),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, Nt.Wd.adr{a0}, Ex.Exp.budget(a), c, m, pc, acc, gs, xs, qs, most)) ->
  Step5(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(e), 4n))), n, top, Nt.Wds.set(ws, b, w_new), gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+al, (+ah, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (raw, (rma1, (+rba, (+naa, (_, (+htu, (+hut_a, (+htr1, (+hb1, at1)))))))))))))))))))) = na
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +u = Cd.Exp.next(a, True{}, t)
  +ok2 = Cd.Exp.ok2(a, True{}, t)
  +n2 = Cd.Exp.need(e, True{}, 1n+t, Cd.Put(Ma.Op.put{}, Cd.Ref.local{t}, Cd.Exp.ref(e, True{}, 1n+t), 0n, r))
  +g1 = Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(x, ok2, u), t, n2)
  +r1 = Cd.Exp.need(x, ok2, u, g1)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(a, True{}, t, r1)), Cd.Out.count(r1))
  +hsi1 = state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  step.put.step2(n, top, ws, gs_r, pg, vs, cs, bank, a, x, e, a0, off, b, j, byte, w_new, al, ah, r, c, k1, m, m1, pc1, acc, gs, xs, qs, most, nv,
    hk1, s3_1, htop, hsp, hbool, hu, hve, hoke, eve, epl, hhas, hne1, hput, hut_a, wd.adr.lo(n, a0, al, ah, raw), rma1, rba, naa, hsi1,
    exp.need.of_code(x, ok2, u, g1, n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, Nt.Wd.num{off},
      Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most, nv,
      state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), htu, hut_a, htr1, hsp, hbool, hu, hvx, hokx, evx, hi1, hb1, at1))

def need.ok.two.uses(+x: Nt.Exp, +ok1: Bool, +t: Nat, +y: Nt.Exp, +ok2: Bool, +u: Nat,
  +op: Ma.Op, +e: U32, +d: Cd.Word32, +ud: Nat, +r: Cd.Out, +n: Re.Nums, +nv: Nat,
  +hb: Ln.Bools(Ex.Nums.ls(n)),
  +hvx: {Nt.Exp.is_valid(x, nv) == True{} : Bool}, +hvy: {Nt.Exp.is_valid(y, nv) == True{} : Bool},
  hi: InstrWordsOk(Ex.Out.xs(Cd.Exp.need(x, ok1, t, Cd.Exp.need(y, ok2, u, Cd.Out.uses(Cd.Out.ins(r, Cd.Instr{op, Cd.Exp.ref(x, ok1, t), Cd.Exp.ref(y, ok2, u), e, d}), ud)))), n)) ->
  K.P2(Ex.ExpOk(ScrubExp(x), n), K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n))):
  +rx = Cd.Exp.ref(x, ok1, t)
  +ry = Cd.Exp.ref(y, ok2, u)
  +ins0 : Cd.Instr = Cd.Instr{op, rx, ry, e, d}
  +r2 = Cd.Out.uses(Cd.Out.ins(r, ins0), ud)
  +r1 = Cd.Exp.need(y, ok2, u, r2)
  scrub.need.ok(K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n)), True{}, x, ok1, t, r1, n, nv, hb, hvx, hi,
    hi1 =>
      +sy = scrub.need.ok(K.P2(RefWordsOk(rx, n), InstrWordsOk(Ex.Out.xs(r), n)), True{}, y, ok2, u, r2, n, nv, hb, hvy, hi1,
        hi2 =>
          +p = instr_words_ok.ins(r, ins0, n, instr_words_ok.uses(Cd.Out.ins(r, ins0), ud, n, hi2))
          +hio = K.p2.fst(InstrOk(ins0, n), InstrWordsOk(Ex.Out.xs(r), n), p)
          +hr = K.p2.snd(InstrOk(ins0, n), InstrWordsOk(Ex.Out.xs(r), n), p)
          +hxr = K.p2.fst(RefWordsOk(rx, n), K.P2(RefWordsOk(ry, n), Word32Ok(d, n)), hio)
          +hyr = K.p2.fst(RefWordsOk(ry, n), Word32Ok(d, n), K.p2.snd(RefWordsOk(rx, n), K.P2(RefWordsOk(ry, n), Word32Ok(d, n)), hio))
          (hyr, (hxr, hr)))
      +hoky = K.p2.fst(Ex.ExpOk(ScrubExp(y), n), K.P2(RefWordsOk(rx, n), InstrWordsOk(Ex.Out.xs(r), n)), sy)
      +rest = K.p2.snd(Ex.ExpOk(ScrubExp(y), n), K.P2(RefWordsOk(rx, n), InstrWordsOk(Ex.Out.xs(r), n)), sy)
      (K.p2.fst(RefWordsOk(rx, n), InstrWordsOk(Ex.Out.xs(r), n), rest), (hoky, K.p2.snd(RefWordsOk(rx, n), InstrWordsOk(Ex.Out.xs(r), n), rest))))

def need.ok.one.y(+y: Nt.Exp, +ok: Bool, +t: Nat, +op: Ma.Op, +rx: Cd.Ref, +e: U32, +d: Cd.Word32, +r: Cd.Out, +n: Re.Nums, +nv: Nat,
  +hb: Ln.Bools(Ex.Nums.ls(n)), +hv: {Nt.Exp.is_valid(y, nv) == True{} : Bool},
  hi: InstrWordsOk(Ex.Out.xs(Cd.Exp.need(y, ok, t, Cd.Out.ins(r, Cd.Instr{op, rx, Cd.Exp.ref(y, ok, t), e, d}))), n)) ->
  K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n)):
  +ry = Cd.Exp.ref(y, ok, t)
  +ins0 : Cd.Instr = Cd.Instr{op, rx, ry, e, d}
  scrub.need.ok(InstrWordsOk(Ex.Out.xs(r), n), True{}, y, ok, t, Cd.Out.ins(r, ins0), n, nv, hb, hv, hi,
    hi1 =>
      +p = instr_words_ok.ins(r, ins0, n, hi1)
      +hio = K.p2.fst(InstrOk(ins0, n), InstrWordsOk(Ex.Out.xs(r), n), p)
      +hr = K.p2.snd(InstrOk(ins0, n), InstrWordsOk(Ex.Out.xs(r), n), p)
      (K.p2.fst(RefWordsOk(ry, n), Word32Ok(d, n), K.p2.snd(RefWordsOk(rx, n), K.P2(RefWordsOk(ry, n), Word32Ok(d, n)), hio)), hr))

# LAW: Execute Nt.Ins.put (add + put byte) preserving StateInv in <= budget(a) + budget(x) + budget(e) + 4 steps
def step.put(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +a0: Nat, +off: Nat, +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(a, True{}, List.length(&2, Nt.Wd, vs),
    Cd.Exp.need(x, Cd.Exp.ok2(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs)),
      Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(x, Cd.Exp.ok2(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs))),
        List.length(&2, Nt.Wd, vs), Cd.Exp.need(e, True{}, 1n+List.length(&2, Nt.Wd, vs), Cd.Put(Ma.Op.put{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.Exp.ref(e, True{}, 1n+List.length(&2, Nt.Wd, vs)), 0n, r)))))), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hva: {Nt.Exp.is_valid(a, nv) == True{} : Bool}, +hvx: {Nt.Exp.is_valid(x, nv) == True{} : Bool}, +hve: {Nt.Exp.is_valid(e, nv) == True{} : Bool},
  +eva: {Nt.Exp.run(a, vs, ws, gs_r, pg) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  +evx: {Nt.Exp.run(x, vs, ws, gs_r, pg) == Some{Nt.Wd.num{off}} : Maybe<&2, Nt.Wd>},
  +eve: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.word{8n, byte}} : Maybe<&2, Nt.Wd>},
  +epl: {Nt.Place.of(off, a0) == Nt.Place{b, j} : Nt.Place},
  +hhas: {Nt.Mem.has(b, pg) == True{} : Bool}, +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hput: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Exp.need(a, True{}, List.length(&2, Nt.Wd, vs),
    Cd.Exp.need(x, Cd.Exp.ok2(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs)),
      Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(x, Cd.Exp.ok2(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs))),
        List.length(&2, Nt.Wd, vs), Cd.Exp.need(e, True{}, 1n+List.length(&2, Nt.Wd, vs), Cd.Put(Ma.Op.put{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.Exp.ref(e, True{}, 1n+List.length(&2, Nt.Wd, vs)), 0n, r)))))), n),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(a, True{}, List.length(&2, Nt.Wd, vs),
    Cd.Exp.need(x, Cd.Exp.ok2(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs)),
      Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(x, Cd.Exp.ok2(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs))),
        List.length(&2, Nt.Wd, vs), Cd.Exp.need(e, True{}, 1n+List.length(&2, Nt.Wd, vs), Cd.Put(Ma.Op.put{}, Cd.Ref.local{List.length(&2, Nt.Wd, vs)}, Cd.Exp.ref(e, True{}, 1n+List.length(&2, Nt.Wd, vs)), 0n, r)))))), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  K.P2(InstrWordsOk(Ex.Out.xs(r), n),
    Step5(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(e), 4n))), n, top, Nt.Wds.set(ws, b, w_new), gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most)):
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +u = Cd.Exp.next(a, True{}, t)
  +ok2 = Cd.Exp.ok2(a, True{}, t)
  +ra = Cd.Exp.ref(a, True{}, t)
  +rx = Cd.Exp.ref(x, ok2, u)
  +r4 = Cd.Put(Ma.Op.put{}, Cd.Ref.local{t}, Cd.Exp.ref(e, True{}, 1n+t), 0n, r)
  +n2 = Cd.Exp.need(e, True{}, 1n+t, r4)
  +g1 = Cd.Give(Ma.Op.add{}, ra, rx, t, n2)
  +r1 = Cd.Exp.need(x, ok2, u, g1)
  +sc1 = need.ok.two.uses(a, True{}, t, x, ok2, u, Ma.Op.add{}, 0, Cd.Word32.k{U32.from_nat(t)}, t, n2, n, nv, hbool, hva, hvx, hiw)
  +hoka = K.p2.fst(Ex.ExpOk(ScrubExp(a), n), K.P2(Ex.ExpOk(ScrubExp(x), n), InstrWordsOk(Ex.Out.xs(n2), n)), sc1)
  +sc1_r = K.p2.snd(Ex.ExpOk(ScrubExp(a), n), K.P2(Ex.ExpOk(ScrubExp(x), n), InstrWordsOk(Ex.Out.xs(n2), n)), sc1)
  +hokx = K.p2.fst(Ex.ExpOk(ScrubExp(x), n), InstrWordsOk(Ex.Out.xs(n2), n), sc1_r)
  +hiw_n2 = K.p2.snd(Ex.ExpOk(ScrubExp(x), n), InstrWordsOk(Ex.Out.xs(n2), n), sc1_r)
  +sc2 = need.ok.one.y(e, True{}, 1n+t, Ma.Op.put{}, Cd.Ref.local{t}, 0, Cd.Word32.k{0}, r, n, nv, hbool, hve, hiw_n2)
  +hoke = K.p2.fst(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n), sc2)
  +hiw_r = K.p2.snd(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n), sc2)
  (hiw_r,
   step.put.step1(n, top, ws, gs_r, pg, vs, cs, bank, a, x, e, a0, off, b, j, byte, w_new, r, c, m, pc, acc, gs, xs, qs, most, nv,
     htop, hsp, hbool, hu, hvx, hve, hokx, hoke, evx, eve, epl, hhas, hne1, hput, hsi,
     exp.need.of_code(a, True{}, t, r1, n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, Nt.Wd.adr{a0}, c, m, pc, kc, acc, gs, xs, qs, most, nv,
       state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi),
       K.le.refl(t), hvs_top, htop_o, hsp, hbool, hu, hva, hoka, eva,
       state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb, at)))

# 5b.4 step.flat_get
def step.flat_get.fin(+b1: Nat, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +w: Nt.Wd, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +kc2: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1),
  +hsi1: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most),
  hbr1: Bl.Block(Ex.Out.xs(r), n, m1, U32.add(pc1, 4), kc2),
  fg: Sigma<&2, &2, Nat, k2 => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k2, 2n), K.P2(Bl.Same3(m1, m2), K.P2(Ce.SameFlat(m1, m2), K.P2(Ce.Inv5(n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, Nt.Wds.snoc(vs, w), cs, bank, m2),
      K.P2(Ce.FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
        Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, U32.add(pc1, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs))))))>>) ->
  Step5(Nat.add(b1, 2n), n, top, ws, gs_r, pg, Nt.Wds.snoc(vs, w), cs, bank, r, c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+hk2, (+s3_2, (sf2, (hi5_2, (fz2, at2))))))) = fg
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  (Nat.add(k1, k2), (m2, (U32.add(pc1, 4), (kc2,
    (Ct.le.add(k1, b1, k2, 2n, hk1, hk2),
     (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
      (Bl.block.same3(Ex.Out.xs(r), n, m1, m2, U32.add(pc1, 4), kc2, s3_2, hbr1),
       (state_inv.of_flat(n, top, two, ws, ws, gs_r, pg, U32.to_nat(most), vs, Nt.Wds.snoc(vs, w), cs, bank, m1, m2, most, sf2, hi5_2, fz2, hsi1),
        %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
          Aw.At(_, m2, U32.add(pc1, 4), U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs);
        at2))))))))

def step.flat_get.of(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +e: Nt.Exp, +a: Nat, +w: Nt.Wd, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hhas: {Nt.Mem.has(a, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))) == True{} : Bool},
  +ew: {Maybe.default(&2, Nt.Wd, Nt.Wds.get(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a), Nt.Flat.word()) == w : Nt.Wd},
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  ne: Ex.NeedRes(e, True{}, List.length(&2, Nt.Wd, vs), Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, List.length(&2, Nt.Wd, vs)), Cd.Ref.any{}, List.length(&2, Nt.Wd, vs), r),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, Nt.Wd.adr{a}, Ex.Exp.budget(e), c, m, pc, acc, gs, xs, qs, most)) ->
  Step5(Nat.add(Ex.Exp.budget(e), 2n), n, top, ws, gs_r, pg, Nt.Wds.snoc(vs, w), cs, bank, r, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+al, (+ah, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (raw, (+rma1, (+rba, (+naa, (_, (_, (+hut, (+htr1, (+hb1, at1)))))))))))))))))))) = ne
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +re = Cd.Exp.ref(e, True{}, t)
  +g0 = Cd.Give(Ma.Op.flat_get{}, re, Cd.Ref.any{}, t, r)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, True{}, t, g0)), Cd.Out.count(g0))
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.flat_get{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(t)}}
  +e_g0 = Equal.trans(List<&2, Cd.Instr>, Ex.Out.xs(g0), Ex.Out.xs(Cd.Put(Ma.Op.flat_get{}, re, Cd.Ref.any{}, t, r)), Con{ins0, Ex.Out.xs(r)},
    Ex.out.xs.uses(Cd.Put(Ma.Op.flat_get{}, re, Cd.Ref.any{}, t, r), t), Ex.out.xs.ins(r, ins0))
  +hb1a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m1, pc1, kc1) = (%e_g0 : Bl.Block(_, n, m1, pc1, kc1); hb1)
  +hbr1 = block.tail(Ma.Op.flat_get{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(t)}, Ex.Out.xs(r), n, m1, pc1, kc1, hb1a)
  +kc2 = U32.add(kc1, Bl.Mode.consts(Cd.Ref.mode(re, U32.sub(kc1, pc1)), Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc1, pc1), Cd.Mode.size(Cd.Ref.mode(re, U32.sub(kc1, pc1)))))))
  +hvs_top = K.le.trans(1n+t, Ex.Out.top(g0), top, K.p2.fst(Li.Le(1n+t, Ex.Out.top(g0)), Li.Le(Ex.Out.top(r), Ex.Out.top(g0)), out.top.give.ge(Ma.Op.flat_get{}, re, Cd.Ref.any{}, t, r)), htr1)
  +hsi1 = state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +hr1 = Ct.inv.room(n, top, two, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m1, hi1)
  +rba_top = ref_bound.mono(re, Cd.Exp.next(e, True{}, t), top, hut, rba)
  +hcomp = Ex.compat.any.r(re, n, m1, fp, al, ah, rma1)
  +eal = wd.adr.lo(n, a, al, ah, raw)
  step.flat_get.fin(Ex.Exp.budget(e), n, top, ws, gs_r, pg, vs, w, cs, bank, r, c, k1, m, m1, pc1, kc2, acc, gs, xs, qs, most, hk1, s3_1, hsi1, hbr1,
    Ce.ins.flat_get(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, a, w, InsE(re, Cd.Ref.any{}, pc1, kc1), ah, InsW0(Ma.Op.flat_get{}, re, pc1, kc1), InsW1(re, pc1, kc1),
      Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most,
      state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), hvs_top, hsp, hhas, ew,
      state_inv.fz(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1),
      state_inv.inv5(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), at1,
      +m2 => +ws2 => +lw =>
        (%eal : S.Ins(m2, pc1, U32.from_nat(fp), 43, InsE(re, Cd.Ref.any{}, pc1, kc1), U32.from_nat(t), _, ah, InsW0(Ma.Op.flat_get{}, re, pc1, kc1), InsW1(re, pc1, kc1));
         %Ex.number.k(n, U32.from_nat(t)) : S.Ins(m2, pc1, U32.from_nat(fp), 43, InsE(re, Cd.Ref.any{}, pc1, kc1), _, al, ah, InsW0(Ma.Op.flat_get{}, re, pc1, kc1), InsW1(re, pc1, kc1));
         decode.ins.one(Ma.Op.flat_get{}, re, Cd.Word32.k{U32.from_nat(t)}, Ex.Out.xs(r), n, m2, pc1, kc1, fp, al, ah, naa, hcomp,
           Ex.ref.match.low(re, n, ws2, m1, m2, sp, top, bank, al, ah, lw, hr1, hsp, rba_top, rma1),
           Bl.block.same3(Con{ins0, Ex.Out.xs(r)}, n, m1, m2, pc1, kc1, Bl.same3.low(ws2, m1, m2, lw), hb1a)))))

# LAW: Execute Nt.Ins.flat_get preserving StateInv in <= Ex.Exp.budget(e) + 2 steps
def step.flat_get(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +e: Nt.Exp, +a: Nat, +w: Nt.Wd, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(e, True{}, List.length(&2, Nt.Wd, vs), Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, List.length(&2, Nt.Wd, vs)), Cd.Ref.any{}, List.length(&2, Nt.Wd, vs), r))), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Nt.Exp.is_valid(e, nv) == True{} : Bool},
  +ev: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>},
  +hhas: {Nt.Mem.has(a, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))) == True{} : Bool},
  +ew: {Maybe.default(&2, Nt.Wd, Nt.Wds.get(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a), Nt.Flat.word()) == w : Nt.Wd},
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Exp.need(e, True{}, List.length(&2, Nt.Wd, vs), Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, List.length(&2, Nt.Wd, vs)), Cd.Ref.any{}, List.length(&2, Nt.Wd, vs), r))), n),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(e, True{}, List.length(&2, Nt.Wd, vs), Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, List.length(&2, Nt.Wd, vs)), Cd.Ref.any{}, List.length(&2, Nt.Wd, vs), r))), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  K.P2(InstrWordsOk(Ex.Out.xs(r), n),
    Step5(Nat.add(Ex.Exp.budget(e), 2n), n, top, ws, gs_r, pg, Nt.Wds.snoc(vs, w), cs, bank, r, c, m, acc, gs, xs, qs, most)):
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +g0 = Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, t, r)
  +sc = need.ok.one.uses(e, True{}, t, Ma.Op.flat_get{}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(t)}, t, r, n, nv, hbool, hv, hiw)
  +hoke = K.p2.fst(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n), sc)
  +hiw_r = K.p2.snd(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n), sc)
  (hiw_r,
   step.flat_get.of(n, top, ws, gs_r, pg, vs, cs, bank, e, a, w, r, c, m, pc, acc, gs, xs, qs, most, hsp, hhas, ew, hsi,
     exp.need.of_code(e, True{}, t, g0, n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, Nt.Wd.adr{a}, c, m, pc, kc, acc, gs, xs, qs, most, nv,
       state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi),
       K.le.refl(t), hvs_top, htop_o, hsp, hbool, hu, hv, hoke, ev,
       state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb, at)))

# 5b.5 step.flat_set
def step.flat_set.fin(+b1: Nat, +bt: Nat, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +a: Nat, +w: Nt.Wd, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc2: U32, +kc3: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: L.Le(Nat.add(b1, 2n), bt), +hk1: L.Le(k1, b1), +s3_12: Bl.Same3(m, m2),
  +hsi2: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most),
  hbr2: Bl.Block(Ex.Out.xs(r), n, m2, U32.add(pc2, 4), kc3),
  fs: Sigma<&2, &2, Nat, k3 => Sigma<&2, &2, Mm.Buffers, m3 =>
    K.P2(L.Le(k3, 2n), K.P2(Bl.Same3(m2, m3), K.P2(Ce.SameFlat(m2, m3),
      K.P2(Ce.Inv5(n, top, U32.from_nat(Nat.double(top)), Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}), gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m3),
        K.P2(Ce.FlatZero(m3, List.length(&2, Nt.Wd, Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w))),
          Aw.At(Md.Steps(k3, Md.Steps(k1, c, most), most), m3, U32.add(pc2, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs))))))>>) ->
  Step5(bt, n, top, Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}), gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most):
  (+k3, (+m3, (+hk3, (+s3_3, (sf3, (hi5_3, (fz3, at3))))))) = fs
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +fws2 = Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w)
  +ws2 = Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws2, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))})
  +fz3p : Ce.FlatZero(m3, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws2, Nt.Flat.at())))) =
    (%Equal.sym(Nt.Wd, Nt.Mem.get(ws2, Nt.Flat.at()), Nt.Wd.flat{fws2, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))},
       mem.get.set.at1(ws, Nt.Wd.flat{fws2, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))})) : Ce.FlatZero(m3, List.length(&2, Nt.Wd, Nt.Flat.ws(_))); fz3)
  (Nat.add(k1, k3), (m3, (U32.add(pc2, 4), (kc3,
    (K.le.trans(Nat.add(k1, k3), Nat.add(b1, 2n), bt, Ct.le.add(k1, b1, k3, 2n, hk1, hk3), hle),
     (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_3, s3_12),
      (Bl.block.same3(Ex.Out.xs(r), n, m2, m3, U32.add(pc2, 4), kc3, s3_3, hbr2),
       (state_inv.of_flat(n, top, two, ws, ws2, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m2, m3, most, sf3, hi5_3, fz3p, hsi2),
        %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k3), c, most), Md.Steps(k3, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k3, c, most)) :
          Aw.At(_, m3, U32.add(pc2, 4), U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs);
        at3))))))))

def step.flat_set.step2(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nt.Exp, +e: Nt.Exp, +a0: Nat, +ew: Nt.Wd, +al: U32, +ah: U32,
  +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(a)), +s3_1: Bl.Same3(m, m1),
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hhas: {Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))) == True{} : Bool},
  +hut_a: Li.Le(Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs)), top),
  +eal: {al == Cd.Low8(a0) : U32},
  +rma1: Ex.RefMatch(Cd.Exp.ref(a, True{}, List.length(&2, Nt.Wd, vs)), n, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), al, ah),
  +rba: Ex.RefBound(Cd.Exp.ref(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs))),
  +naa: Ex.NotAny(Cd.Exp.ref(a, True{}, List.length(&2, Nt.Wd, vs))),
  +hsi1: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most),
  ne: Ex.NeedRes(e, Cd.Exp.ok2(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs)),
    Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(e, Cd.Exp.ok2(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs))), 0n, r),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, ew, Ex.Exp.budget(e), Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most)) ->
  Step5(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), n, top,
    Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a0, ew), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}),
    gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most):
  (+k2, (+m2, (+kc2, (+el, (+eh, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (+hi2, (rew, (+rme2, (+rbe, (+nae, (+hlve, (_, (+hut_e, (_, (+hb2, at2)))))))))))))))))))) = ne
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +u = Cd.Exp.next(a, True{}, t)
  +ok2 = Cd.Exp.ok2(a, True{}, t)
  +ra = Cd.Exp.ref(a, True{}, t)
  +re = Cd.Exp.ref(e, ok2, u)
  +r2 = Cd.Put(Ma.Op.flat_set{}, ra, re, 0n, r)
  +pc2 = Ex.JumpTarget(pc1, Cd.Out.count(Cd.Exp.need(e, ok2, u, r2)), Cd.Out.count(r2))
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.flat_set{}, ra, re, 0, Cd.Word32.k{0}}
  +hb2a : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m2, pc2, kc2) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +hbr2 = block.tail(Ma.Op.flat_set{}, ra, re, 0, Cd.Word32.k{0}, Ex.Out.xs(r), n, m2, pc2, kc2, hb2a)
  +kc3 = U32.add(kc2, Bl.Mode.consts(Cd.Ref.mode(ra, U32.sub(kc2, pc2)), Cd.Ref.mode(re, U32.add(U32.sub(kc2, pc2), Cd.Mode.size(Cd.Ref.mode(ra, U32.sub(kc2, pc2)))))))
  +hsi2 = state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m1, m2, most, sm2, hi2, hsi1)
  +hr2 = Ct.inv.room(n, top, two, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m2, hi2)
  +rma2 = Ex.ref.match.keep_below(ra, n, m1, m2, fp, u, al, ah, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rba, rma1)
  +rba_top = ref_bound.mono(ra, u, top, hut_a, rba)
  +rbe_top = ref_bound.mono(re, Cd.Exp.next(e, ok2, u), top, hut_e, rbe)
  +hcomp = Ex.compat.ok2(ok2, ra, re, n, m2, fp, al, ah, el, eh, {==}, hlve, rma2, rme2)
  +k12 = Nat.add(k1, k2)
  +s3_12 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
  +at2p : Aw.At(Md.Steps(k12, c, most), m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs) =
    (%Equal.sym(Md.Cfg, Md.Steps(k12, c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) : Aw.At(_, m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs); at2)
  step.flat_set.fin(Nat.add(Ex.Exp.budget(a), Ex.Exp.budget(e)), Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)),
    n, top, ws, gs_r, pg, vs, a0, ew, cs, bank, r, c, k12, m, m2, pc2, kc3, acc, gs, xs, qs, most,
    Li.le([Ex.Exp.budget(a), Ex.Exp.budget(e)], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{2n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{2n}}}, Unit{}, {==}),
    Ct.le.add(k1, Ex.Exp.budget(a), k2, Ex.Exp.budget(e), hk1, hk2), s3_12, hsi2, hbr2,
    Ce.ins.flat_set(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, a0, ew, InsE(ra, re, pc2, kc2), ah, el, eh,
      Md.Steps(k12, c, most), m2, pc2, acc, gs, xs, qs, most,
      state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), hvs_top, hsp, htop,
      state_inv.pg1(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), hhas,
      state_inv.fws_fits31(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), rew,
      state_inv.fz(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2),
      state_inv.inv5(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), at2p,
      +m3 => +ws3 => +lw =>
        (%eal : S.Ins(m3, pc2, U32.from_nat(fp), 57, InsE(ra, re, pc2, kc2), 0, _, ah, el, eh);
         %Ex.number.k(n, 0) : S.Ins(m3, pc2, U32.from_nat(fp), 57, InsE(ra, re, pc2, kc2), _, al, ah, el, eh);
         decode.ins.two(Ma.Op.flat_set{}, ra, re, Cd.Word32.k{0}, Ex.Out.xs(r), n, m3, pc2, kc2, fp, al, ah, el, eh, naa, nae, hcomp,
           Ex.ref.match.low(ra, n, ws3, m2, m3, sp, top, bank, al, ah, lw, hr2, hsp, rba_top, rma2),
           Ex.ref.match.low(re, n, ws3, m2, m3, sp, top, bank, el, eh, lw, hr2, hsp, rbe_top, rme2),
           Bl.block.same3(Con{ins0, Ex.Out.xs(r)}, n, m2, m3, pc2, kc2, Bl.same3.low(ws3, m2, m3, lw), hb2a)))))

def step.flat_set.step1(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nt.Exp, +e: Nt.Exp, +a0: Nat, +ew: Nt.Wd, +r: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hve: {Nt.Exp.is_valid(e, nv) == True{} : Bool}, +hoke: Ex.ExpOk(ScrubExp(e), n),
  +eve: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{ew} : Maybe<&2, Nt.Wd>},
  +hhas: {Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))) == True{} : Bool},
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  na: Ex.NeedRes(a, True{}, List.length(&2, Nt.Wd, vs),
    Cd.Exp.need(e, Cd.Exp.ok2(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs)),
      Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(e, Cd.Exp.ok2(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs))), 0n, r)),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, Nt.Wd.adr{a0}, Ex.Exp.budget(a), c, m, pc, acc, gs, xs, qs, most)) ->
  Step5(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), n, top,
    Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a0, ew), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}),
    gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+al, (+ah, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (raw, (rma1, (+rba, (+naa, (_, (+htu, (+hut_a, (+htr1, (+hb1, at1)))))))))))))))))))) = na
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +u = Cd.Exp.next(a, True{}, t)
  +ok2 = Cd.Exp.ok2(a, True{}, t)
  +r2 = Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(e, ok2, u), 0n, r)
  +r1 = Cd.Exp.need(e, ok2, u, r2)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(a, True{}, t, r1)), Cd.Out.count(r1))
  +hsi1 = state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  step.flat_set.step2(n, top, ws, gs_r, pg, vs, cs, bank, a, e, a0, ew, al, ah, r, c, k1, m, m1, pc1, acc, gs, xs, qs, most,
    hk1, s3_1, htop, hvs_top, hsp, hhas, hut_a, wd.adr.lo(n, a0, al, ah, raw), rma1, rba, naa, hsi1,
    exp.need.of_code(e, ok2, u, r2, n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, ew,
      Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most, nv,
      state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), htu, hut_a, htr1, hsp, hbool, hu, hve, hoke, eve, hi1, hb1, at1))

# LAW: Execute Nt.Ins.flat_set preserving StateInv in <= budget(a) + budget(e) + 2 steps
def step.flat_set(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nt.Exp, +e: Nt.Exp, +a0: Nat, +ew: Nt.Wd, +r: Cd.Out,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +htop: Li.Le(1n, top), +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(a, True{}, List.length(&2, Nt.Wd, vs),
    Cd.Exp.need(e, Cd.Exp.ok2(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs)),
      Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(e, Cd.Exp.ok2(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs))), 0n, r)))), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hva: {Nt.Exp.is_valid(a, nv) == True{} : Bool}, +hve: {Nt.Exp.is_valid(e, nv) == True{} : Bool},
  +eva: {Nt.Exp.run(a, vs, ws, gs_r, pg) == Some{Nt.Wd.adr{a0}} : Maybe<&2, Nt.Wd>},
  +eve: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{ew} : Maybe<&2, Nt.Wd>},
  +hhas: {Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))) == True{} : Bool},
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Exp.need(a, True{}, List.length(&2, Nt.Wd, vs),
    Cd.Exp.need(e, Cd.Exp.ok2(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs)),
      Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(e, Cd.Exp.ok2(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs))), 0n, r)))), n),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(a, True{}, List.length(&2, Nt.Wd, vs),
    Cd.Exp.need(e, Cd.Exp.ok2(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs)),
      Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(e, Cd.Exp.ok2(a, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(a, True{}, List.length(&2, Nt.Wd, vs))), 0n, r)))), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  K.P2(InstrWordsOk(Ex.Out.xs(r), n),
    Step5(Nat.add(Ex.Exp.budget(a), Nat.add(Ex.Exp.budget(e), 2n)), n, top,
      Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a0, ew), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}),
      gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most)):
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +u = Cd.Exp.next(a, True{}, t)
  +ok2 = Cd.Exp.ok2(a, True{}, t)
  +r2 = Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, t), Cd.Exp.ref(e, ok2, u), 0n, r)
  +r1 = Cd.Exp.need(e, ok2, u, r2)
  +sc = need.ok.two(a, True{}, t, e, ok2, u, Ma.Op.flat_set{}, 0, Cd.Word32.k{0}, r, n, nv, hbool, hva, hve, hiw)
  +hoka = K.p2.fst(Ex.ExpOk(ScrubExp(a), n), K.P2(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n)), sc)
  +sc1 = K.p2.snd(Ex.ExpOk(ScrubExp(a), n), K.P2(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n)), sc)
  +hoke = K.p2.fst(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n), sc1)
  +hiw_r = K.p2.snd(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n), sc1)
  (hiw_r,
   step.flat_set.step1(n, top, ws, gs_r, pg, vs, cs, bank, a, e, a0, ew, r, c, m, pc, acc, gs, xs, qs, most, nv,
     htop, hvs_top, hsp, hbool, hu, hve, hoke, eve, hhas, hsi,
     exp.need.of_code(a, True{}, t, r1, n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, Nt.Wd.adr{a0}, c, m, pc, kc, acc, gs, xs, qs, most, nv,
       state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi),
       K.le.refl(t), hvs_top, htop_o, hsp, hbool, hu, hva, hoka, eva,
       state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb, at)))

# 5c. `step.grow` and `step.flat_grow`
# ------------------------------------

def wd.num.hi(+n: Re.Nums, +k: Nat, +lo: U32, +hi: U32, hr: Re.Is(n, Nt.Wd.num{k}, lo, hi)) -> {hi == 0 : U32}:
  (_, (_, ehi)) = hr
  Equal.trans(U32, hi, Re.Number(n, Cd.Word32.k{0}), 0, ehi, Ex.number.k(n, 0))

def wd.num.fits32(+n: Re.Nums, +k: Nat, +lo: U32, +hi: U32, hr: Re.Is(n, Nt.Wd.num{k}, lo, hi)) ->
  {N.fits(32n, k) == True{} : Bool}:
  ((hfit, _), _) = hr
  Equal.trans(Bool, N.fits(32n, k), Nt.Nat.fits(k), True{},
    Equal.sym(Bool, Nt.Nat.fits(k), N.fits(32n, k), Rf.fits.u32.nat(k)),
    Rf.op.fit.true(Nt.Nat.fits(k), Nt.Wd.num{k}, Nt.Wd.num{k}, hfit))

def flat_zero.of_same_buf2.go(mb1: Maybe<&2, Mm.Buffer>, mb2: Maybe<&2, Mm.Buffer>, +k: Nat,
  eq: {Maybe.map(&2, Mm.Buffer, Tr.Tree<Word(32n)>, buf => Gw.Buf.words(buf), mb2) == Maybe.map(&2, Mm.Buffer, Tr.Tree<Word(32n)>, buf => Gw.Buf.words(buf), mb1) : Maybe<&2, Tr.Tree<Word(32n)>>},
  fz1: Ce.BufTreeZero(mb1, k)) -> Ce.BufTreeZero(mb2, k):
  match mb1 mb2 eq fz1:
    case None{} None{} _ _:
      Unit{}
    case None{} Some{Mm.Buffer{_, +ws2, _}} e _:
      K.none.some(Tr.Tree<Word(32n)>, Ce.TreeZero(ws2, 32n, 0n, 1n, k), ws2,
        Equal.sym(Maybe<&2, Tr.Tree<Word(32n)>>, Some{ws2}, None{}, e))
    case Some{Mm.Buffer{_, +ws1, _}} None{} e _:
      K.none.some(Tr.Tree<Word(32n)>, Unit, ws1, e)
    case Some{Mm.Buffer{_, +ws1, _}} Some{Mm.Buffer{_, +ws2, _}} e h1:
      %Equal.sym(Tr.Tree<Word(32n)>, ws2, ws1, K.some.inj(Tr.Tree<Word(32n)>, ws2, ws1, e)) : Ce.TreeZero(_, 32n, 0n, 1n, k)
      h1

def flat_zero.of_same_buf2(+m1: Mm.Buffers, +m2: Mm.Buffers, +k: Nat,
  sb2: Gw.SameBuf2(m1, m2), fz1: Ce.FlatZero(m1, k)) -> Ce.FlatZero(m2, k):
  flat_zero.of_same_buf2.go(Mm.Buffers.at(m1, 2), Mm.Buffers.at(m2, 2), Nat.double(k), sb2, fz1)

def u32.lt.max_pages(+most: U32, h: {U32.is_lt(most, 65536) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(most), 65536n) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(most), 65536n), U32.is_lt(most, 65536), True{},
    Equal.sym(Bool, U32.is_lt(most, 65536), Nat.is_lt(U32.to_nat(most), 65536n), Na.lt.to(most, 65536)), h)

def out.xs.ex_gw(o: Cd.Out) -> {Ex.Out.xs(o) == Gw.Out.xs(o) : List<&2, Cd.Instr>}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def jump_target.grow(+pc: U32, +b: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>) ->
  {Ex.JumpTarget(pc, Cd.Out.count(Cd.Grow.put(b, x, d, t, Cd.Out{rc, rtop, rxs})), rc) == U32.add(pc, 48) : U32}:
  Equal.cong(U32, U32, u => U32.add(pc, U32.shln(u, 2n)), U32.sub(Gw.inc.n(12n, rc), rc), 12, Gw.far.diff(12n, 0n, rc))

def jump_target.grow.out(+pc: U32, +b: U32, +x: Cd.Ref, +d: Nat, +t: Nat, r: Cd.Out) ->
  {Ex.JumpTarget(pc, Cd.Out.count(Cd.Grow.put(b, x, d, t, r)), Cd.Out.count(r)) == U32.add(pc, 48) : U32}:
  match r:
    case Cd.Out{+rc, +rtop, +rxs}:
      jump_target.grow(pc, b, x, d, t, rc, rtop, rxs)

def block.norm.pc(+xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc1: U32, +pc2: U32, +kc: U32,
  e: {pc1 == pc2 : U32}, h: Bl.Block(xs, n, m, pc1, kc)) -> Bl.Block(xs, n, m, pc2, kc):
  %e : Bl.Block(xs, n, m, _, kc)
  h

def block.cast.out(+o1: Cd.Out, +o2: Cd.Out, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  eo: {o1 == o2 : Cd.Out}, hb: Bl.Block(Ex.Out.xs(o1), n, m, pc, kc)) -> Bl.Block(Ex.Out.xs(o2), n, m, pc, kc):
  %eo : Bl.Block(Ex.Out.xs(_), n, m, pc, kc)
  hb

def block.cast.out.gw(+o1: Cd.Out, +o2: Cd.Out, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  eo: {o1 == o2 : Cd.Out}, hb: Bl.Block(Ex.Out.xs(o1), n, m, pc, kc)) -> Bl.Block(Gw.Out.xs(o2), n, m, pc, kc):
  %out.xs.ex_gw(o2) : Bl.Block(_, n, m, pc, kc)
  %eo : Bl.Block(Ex.Out.xs(_), n, m, pc, kc)
  hb

def out.top.le.cast(+o1: Cd.Out, +o2: Cd.Out, +top: Nat,
  eo: {o1 == o2 : Cd.Out}, h: Li.Le(Ex.Out.top(o1), top)) -> Li.Le(Ex.Out.top(o2), top):
  %eo : Li.Le(Ex.Out.top(_), top)
  h

def open_grew.get(+gs_h: List<&2, Maybe<&2, Nat>>, +pg: Nat, +xv: Nat, +most: U32, +grew: Bool,
  og: Gw.OpenGrew(gs_h, pg, xv, most, grew),
  +hgr: {Sv.Spirv.grants(gs_h) == True{} : Bool},
  +hin: {Nat.is_le(Nat.add(xv, pg), U32.to_nat(most)) == True{} : Bool}) -> {grew == True{} : Bool}:
  %hin : Bool.pick(Data, _, {grew == True{} : Bool}, Unit)
  %hgr : Bool.pick(Data, _, Bool.pick(Data, Nat.is_le(Nat.add(xv, pg), U32.to_nat(most)), {grew == True{} : Bool}, Unit), Unit)
  og

def refval.local.of(+n: Re.Nums, +j: Nat, +xv: Nat, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc_i: U32, +at_i: U32, +m1: Mm.Buffers,
  hh: St.Has(n, Nt.Wd.num{xv}, m1, 0, Nat.add(j, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)))) ->
  Gw.RefVal(Cd.Ref.local{j}, xv, top, cs, bank, pc_i, at_i, m1):
  (+lo, (+hi, (+hr, h0))) = hh
  +elo = wd.num.lo(n, xv, lo, hi, hr)
  +ehi = wd.num.hi(n, xv, lo, hi, hr)
  +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
  +h1 : W.Holds(m1, 0, St.At(Nat.add(j, fp)), U32.from_nat(xv), 0) =
    (%elo : W.Holds(m1, 0, St.At(Nat.add(j, fp)), _, 0); %ehi : W.Holds(m1, 0, St.At(Nat.add(j, fp)), lo, _); h0)
  (O.Mode.local{}, ({==}, ({==},
    (%St.at.place(j, fp) : O.Two(m1, 0, _, U32.from_nat(xv), 0); h1))))

def refval.reg.of(+n: Re.Nums, +i: Nat, +xv: Nat, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc_i: U32, +at_i: U32, +m1: Mm.Buffers,
  hh: St.Has(n, Nt.Wd.num{xv}, m1, 0, Nat.add(i, 8n))) ->
  Gw.RefVal(Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, xv, top, cs, bank, pc_i, at_i, m1):
  (+lo, (+hi, (+hr, h0))) = hh
  +elo = wd.num.lo(n, xv, lo, hi, hr)
  +ehi = wd.num.hi(n, xv, lo, hi, hr)
  +h1 : W.Holds(m1, 0, St.At(Nat.add(i, 8n)), U32.from_nat(xv), 0) =
    (%elo : W.Holds(m1, 0, St.At(Nat.add(i, 8n)), _, 0); %ehi : W.Holds(m1, 0, St.At(Nat.add(i, 8n)), lo, _); h0)
  (O.Mode.reg{}, ({==}, ({==},
    (%Equal.sym(U32, U32.add(U32.add(8, U32.from_nat(i)), 0), U32.add(8, U32.from_nat(i)), Bl.u32.add.zero(U32.add(8, U32.from_nat(i)))) : O.Two(m1, 0, O.Left(_, 1n), U32.from_nat(xv), 0);
     %St.at.place(8n, i) : O.Two(m1, 0, _, U32.from_nat(xv), 0);
     %K.add.comm(i, 8n) : O.Two(m1, 0, St.At(_), U32.from_nat(xv), 0); h1))))

def refval.const.of(n: Re.Nums, +xv: Nat, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc_i: U32, +kc_i: U32, +at_i: U32, +extra: List<&2, Cd.Word32>, +m1: Mm.Buffers,
  +eat: {U32.add(pc_i, at_i) == kc_i : U32},
  hk: De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(Cd.Const(U32.from_nat(xv), 0), at_i), extra), n, Nil{}), m1, kc_i)) ->
  Gw.RefVal(Cd.Const(U32.from_nat(xv), 0), xv, top, cs, bank, pc_i, at_i, m1):
  match n hk:
    case Re.Nums{_, _} Tuple{hlo, Tuple{hhi, _}}:
      (O.Mode.const{}, ({==}, ({==},
        (%Equal.sym(U32, U32.add(pc_i, at_i), kc_i, eat) : O.Two(m1, 3, _, U32.from_nat(xv), 0); (hlo, hhi)))))

def refval.same_at(+t: Nat, +xv: Nat, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc_i: U32, +at_i: U32, +m: Mm.Buffers, +m1: Mm.Buffers,
  h0: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), U32.from_nat(xv), 0),
  hsa: Gw.SameAt(m, m1, Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)))) ->
  Gw.RefVal(Cd.Ref.local{t}, xv, top, cs, bank, pc_i, at_i, m1):
  (hlo0, hhi0) = h0
  (eq_lo, eq_hi) = hsa
  +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
  +h1 : W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(xv), 0) =
    (Equal.trans(Maybe<&2, U32>, Me.Read(m1, 0, St.At(Nat.add(t, fp))), Me.Read(m, 0, St.At(Nat.add(t, fp))), Some{U32.from_nat(xv)}, eq_lo, hlo0),
     Equal.trans(Maybe<&2, U32>, Me.Read(m1, 0, U32.add(St.At(Nat.add(t, fp)), 1)), Me.Read(m, 0, U32.add(St.At(Nat.add(t, fp)), 1)), Some{0}, eq_hi, hhi0))
  (O.Mode.local{}, ({==}, ({==},
    (%St.at.place(t, fp) : O.Two(m1, 0, _, U32.from_nat(xv), 0); h1))))

def refval.of_exp(e: Nt.Exp, +xv: Nat, +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +m1: Mm.Buffers, +pc_i: U32, +kc_i: U32, +at_i: U32, +extra: List<&2, Cd.Word32>,
  +eat: {U32.add(pc_i, at_i) == kc_i : U32},
  +ev: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>},
  rmx: Ex.RefMatch(Cd.Exp.ref(e, False{}, List.length(&2, Nt.Wd, vs)), n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), U32.from_nat(xv), 0),
  hk: De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(Cd.Exp.ref(e, False{}, List.length(&2, Nt.Wd, vs)), at_i), extra), n, Nil{}), m1, kc_i),
  hi1: Gw.Inv5(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m1),
  hsa: Gw.SameAt(m, m1, Nat.add(List.length(&2, Nt.Wd, vs), Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)))) ->
  Gw.RefVal(Cd.Exp.ref(e, False{}, List.length(&2, Nt.Wd, vs)), xv, top, cs, bank, pc_i, at_i, m1):
  match e ev rmx hk:
    case Nt.Exp.loc{+j} ev0 _ _:
      ((_, (_, (_, (hloc1, _)))), _) = hi1
      +eget = Equal.trans(Maybe<&2, Nt.Wd>, List.get(&2, Nt.Wd, vs, j), Nt.Wds.get(vs, j), Some{Nt.Wd.num{xv}},
        Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(vs, j), List.get(&2, Nt.Wd, vs, j), Rf.wds.get.eq(vs, j)), ev0)
      refval.local.of(n, j, xv, top, cs, bank, pc_i, at_i, m1,
        St.word.get(vs, j, n, m1, 0, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), Nt.Wd.num{xv}, hloc1, eget))
    case Nt.Exp.reg{+i} ev0 _ _:
      ((_, (_, ((hregs1, _), _))), _) = hi1
      +eget = Equal.trans(Maybe<&2, Nt.Wd>, List.get(&2, Nt.Wd, gs_r, i), Nt.Wds.get(gs_r, i), Some{Nt.Wd.num{xv}},
        Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(gs_r, i), List.get(&2, Nt.Wd, gs_r, i), Rf.wds.get.eq(gs_r, i)), ev0)
      refval.reg.of(n, i, xv, top, cs, bank, pc_i, at_i, m1,
        St.word.get(gs_r, i, n, m1, 0, 8n, Nt.Wd.num{xv}, hregs1, eget))
    case Nt.Exp.imm{+w} ev0 _ hk0:
      +ew : {w == Nt.Wd.num{xv} : Nt.Wd} = K.some.inj(Nt.Wd, w, Nt.Wd.num{xv}, ev0)
      %Equal.sym(Nt.Wd, w, Nt.Wd.num{xv}, ew) : Gw.RefVal(Cd.Wd.ref(_), xv, top, cs, bank, pc_i, at_i, m1)
      refval.const.of(n, xv, top, cs, bank, pc_i, kc_i, at_i, extra, m1, eat,
        (%ew : De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(Cd.Wd.ref(_), at_i), extra), n, Nil{}), m1, kc_i); hk0))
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
  +rmx: Ex.RefMatch(Cd.Exp.ref(e, False{}, List.length(&2, Nt.Wd, vs)), n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), U32.from_nat(xv), 0)) ->
  Gw.XArg0(Cd.Exp.ref(e, False{}, List.length(&2, Nt.Wd, vs)), xv, n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m, pc, kc):
  +m1 => hk => hi1 => hsa =>
    refval.of_exp(e, xv, n, top, two, ws, gs_r, pg, cap, ok, vs, cs, bank, m, m1, pc, kc, U32.sub(kc, pc), [Cd.Word32.k{65536}, Cd.Word32.k{0}],
      Bl.u32.sub.cancel(pc, kc), ev, rmx, hk, hi1, hsa)

def xarg1.of_exp(+e: Nt.Exp, +xv: Nat, +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +ev: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>},
  +rmx: Ex.RefMatch(Cd.Exp.ref(e, False{}, List.length(&2, Nt.Wd, vs)), n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), U32.from_nat(xv), 0)) ->
  Gw.XArg1(Cd.Exp.ref(e, False{}, List.length(&2, Nt.Wd, vs)), xv, n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m, pc, kc):
  +pc1 = Gw.pc.step(1n, pc)
  +kc1 = Gw.Kc1(Cd.Exp.ref(e, False{}, List.length(&2, Nt.Wd, vs)), pc, kc)
  +at1 = U32.add(U32.sub(kc1, pc1), 0)
  +eat : {U32.add(pc1, at1) == kc1 : U32} =
    Equal.trans(U32, U32.add(pc1, at1), U32.add(pc1, U32.sub(kc1, pc1)), kc1,
      Equal.cong(U32, U32, u => U32.add(pc1, u), at1, U32.sub(kc1, pc1), Bl.u32.add.zero(U32.sub(kc1, pc1))),
      Bl.u32.sub.cancel(pc1, kc1))
  +m1 => hk => hi1 => hsa =>
    refval.of_exp(e, xv, n, top, two, ws, gs_r, pg, cap, ok, vs, cs, bank, m, m1, pc1, kc1, at1, Nil{}, eat, ev, rmx, hk, hi1, hsa)

def need.ok.grow(+b: U32, +e: Nt.Exp, +t: Nat, +r: Cd.Out, +n: Re.Nums, +nv: Nat,
  +hb: Ln.Bools(Ex.Nums.ls(n)), +hv: {Nt.Exp.is_valid(e, nv) == True{} : Bool},
  hi: InstrWordsOk(Ex.Out.xs(Cd.Exp.need(e, False{}, t, Cd.Grow.put(b, Cd.Exp.ref(e, False{}, t), t, 1n+t, r))), n)) ->
  K.P2(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n)):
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
  +t3 = Cd.Test(Ma.Op.lt{}, l, Cd.Const(65536, 0), n0, t2)
  +add1 = Cd.Give(Ma.Op.add{}, Cd.Ref.reg{p}, rx, 1n+t, t3)
  scrub.need.ok(InstrWordsOk(Ex.Out.xs(r), n), True{}, e, False{}, t, Cd.Grow.put(b, rx, t, 1n+t, r), n, nv, hb, hv, hi,
    hi0 =>
      +i0 : Cd.Instr = Cd.Instr{Ma.Op.lt{}, rx, Cd.Const(65536, 0), 0, Cd.Far(n0, add1)}
      +p0 = instr_words_ok.ins(add1, i0, n, hi0)
      +hrx = K.p2.fst(RefWordsOk(rx, n), K.P2(RefWordsOk(Cd.Const(65536, 0), n), Word32Ok(Cd.Far(n0, add1), n)),
        K.p2.fst(InstrOk(i0, n), InstrWordsOk(Ex.Out.xs(add1), n), p0))
      +hi1 = K.p2.snd(InstrOk(i0, n), InstrWordsOk(Ex.Out.xs(add1), n), p0)
      +i1 : Cd.Instr = Cd.Instr{Ma.Op.add{}, Cd.Ref.reg{p}, rx, 0, Cd.Word32.k{U32.from_nat(1n+t)}}
      +hi2 = K.p2.snd(InstrOk(i1, n), InstrWordsOk(Ex.Out.xs(t3), n), instr_words_ok.ins(t3, i1, n, instr_words_ok.uses(Cd.Out.ins(t3, i1), 1n+t, n, hi1)))
      +i2 : Cd.Instr = Cd.Instr{Ma.Op.lt{}, l, Cd.Const(65536, 0), 0, Cd.Far(n0, t2)}
      +hi3 = K.p2.snd(InstrOk(i2, n), InstrWordsOk(Ex.Out.xs(t2), n), instr_words_ok.ins(t2, i2, n, hi2))
      +i3 : Cd.Instr = Cd.Instr{Ma.Op.lt{}, Cd.Ref.reg{q}, l, 0, Cd.Far(Cd.Out.count(yes), sub1)}
      +hi4 = K.p2.snd(InstrOk(i3, n), InstrWordsOk(Ex.Out.xs(sub1), n), instr_words_ok.ins(sub1, i3, n, hi3))
      +i4 : Cd.Instr = Cd.Instr{Ma.Op.sub{}, l, Cd.Ref.reg{q}, 0, Cd.Word32.k{U32.from_nat(2n+t)}}
      +hi5 = K.p2.snd(InstrOk(i4, n), InstrWordsOk(Ex.Out.xs(ask), n), instr_words_ok.ins(ask, i4, n, instr_words_ok.uses(Cd.Out.ins(ask, i4), 2n+t, n, hi4)))
      +i5 : Cd.Instr = Cd.Instr{Ma.Op.host{}, Cd.Const(b, 0), Cd.Ref.local{2n+t}, 0, Cd.Word32.k{Cd.Status.pages()}}
      +hi6 = K.p2.snd(InstrOk(i5, n), InstrWordsOk(Ex.Out.xs(r2), n), instr_words_ok.ins(r2, i5, n, hi5))
      +i6 : Cd.Instr = Cd.Instr{Ma.Op.set{}, Cd.Ref.reg{2}, Cd.Ref.any{}, 0, Cd.Word32.k{q}}
      +hi7 = K.p2.snd(InstrOk(i6, n), InstrWordsOk(Ex.Out.xs(t1), n), instr_words_ok.ins(t1, i6, n, hi6))
      +i7 : Cd.Instr = Cd.Instr{Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, 0, Cd.Far(n0, yes)}
      +hi8 = K.p2.snd(InstrOk(i7, n), InstrWordsOk(Ex.Out.xs(yes), n), instr_words_ok.ins(yes, i7, n, hi7))
      +i8 : Cd.Instr = Cd.Instr{Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(t)}}
      +hi9 = K.p2.snd(InstrOk(i8, n), InstrWordsOk(Ex.Out.xs(reg0), n), instr_words_ok.ins(reg0, i8, n, instr_words_ok.uses(Cd.Out.ins(reg0, i8), t, n, hi8)))
      +i9 : Cd.Instr = Cd.Instr{Ma.Op.set{}, l, Cd.Ref.any{}, 0, Cd.Word32.k{p}}
      +hi10 = K.p2.snd(InstrOk(i9, n), InstrWordsOk(Ex.Out.xs(g0), n), instr_words_ok.ins(g0, i9, n, hi9))
      +i10 : Cd.Instr = Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(r), no)}
      +hi11 = K.p2.snd(InstrOk(i10, n), InstrWordsOk(Ex.Out.xs(no), n), instr_words_ok.ins(no, i10, n, hi10))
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
                {mk(List.append(&2, Bool, oks1, tail)) == Nt.Made{w_out, Nt.State{ws2, gs_r, pg2, U32.to_nat(most), tail}} : Nt.Made})>>>>>

def Grow.made(b: Bool, ws: List<&2, Nt.Wd>, gs_r: List<&2, Nt.Wd>, pg: Nat, cap: Nat, oks: List<&2, Bool>, xv: Nat) -> Nt.Made:
  match b:
    case False{}: Nt.State.grow(Nt.State{ws, gs_r, pg, cap, oks}, xv)
    case True{}: Nt.State.flat.grow(Nt.State{ws, gs_r, pg, cap, oks}, xv)

def Grow.ws_next(b: Bool, +ws: List<&2, Nt.Wd>, xv: Nat) -> List<&2, Nt.Wd>:
  match b:
    case False{}: ws
    case True{}:
      +f = Nt.Mem.get(ws, Nt.Flat.at())
      Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(f), Nat.add(xv, Nt.Flat.pages(f))})

def Grow.pg_next(b: Bool, pg: Nat, xv: Nat) -> Nat:
  match b:
    case False{}: Nat.add(xv, pg)
    case True{}: pg

def Grow.Res(b: Bool, n: Re.Nums, top: Nat, two: U32, ws: List<&2, Nt.Wd>, gs: List<&2, Nt.Wd>, pg: Nat, cap: Nat, ok: List<&2, Bool>,
  vs: List<&2, Nt.Wd>, cs: List<&2, Fr.Saved>, bank: Bool, xv: Nat, c: Md.Cfg, m: Mm.Buffers, pc: U32, acc: U32,
  gs_h: List<&2, Maybe<&2, Nat>>, xs: Md.Bytes(), qs: Md.Bytes(), most: U32) -> Type:
  match b:
    case False{}: Gw.GrowMemResult(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most)
    case True{}: Gw.GrowFlatResult(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most)

def grow.state_inv(b: Bool, grew: Bool, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +xv: Nat, +m1: Mm.Buffers, +m2: Mm.Buffers, +most: U32,
  +hsi1: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most),
  +sb2_2: Gw.SameBuf2(m1, m2),
  +hi2: Sp.Inv(n, top, U32.from_nat(Nat.double(top)),
    Bool.pick(Nt.State, grew, Gw.Gb.st(b, ws, gs_r, pg, U32.to_nat(most), Nil{}, Nat.add(xv, Gw.Gb.pg(b, ws, pg))), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}),
    Nt.Wds.snoc(vs, Bool.pick(Nt.Wd, grew, Nt.Wd.num{Gw.Gb.pg(b, ws, pg)}, Nt.Wd.none{})), cs, bank, m2),
  +r5_2: Ov.Reads(m2, 0, 5, 0),
  +ex: K.P2(Gw.SizeBound(m2, Gw.Gb.buf(b), most), {W.Size(m2, Gw.Gb.obuf(b)) == W.Size(m1, Gw.Gb.obuf(b)) : Maybe<&2, U32>})) ->
  StateInv(n, top, U32.from_nat(Nat.double(top)),
    Bool.pick(List<&2, Nt.Wd>, grew, Grow.ws_next(b, ws, xv), ws), gs_r, Bool.pick(Nat, grew, Grow.pg_next(b, pg, xv), pg),
    U32.to_nat(most), Nt.Wds.snoc(vs, Bool.pick(Nt.Wd, grew, Nt.Wd.num{Gw.Gb.pg(b, ws, pg)}, Nt.Wd.none{})), cs, bank, m2, most):
  match b grew hi2 ex:
    case False{} True{} hi2a Tuple{szb1_2, esz2}:
      +two = U32.from_nat(Nat.double(top))
      +hpg1 = state_inv.pg1(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)
      (hi2a, (r5_2, (flat_zero.of_same_buf2(m1, m2, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))), sb2_2, state_inv.fz(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)),
        (szb1_2, (Gw.size.bound.same(m1, m2, 2, most, esz2, state_inv.sb2(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)),
          (Li.le([xv, pg], [Li.Two{Li.E.k{1n}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (hpg1, Unit{}), {==}),
           state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)))))))
    case False{} False{} hi2a Tuple{szb1_2, esz2}:
      +two = U32.from_nat(Nat.double(top))
      (hi2a, (r5_2, (flat_zero.of_same_buf2(m1, m2, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))), sb2_2, state_inv.fz(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)),
        (szb1_2, (Gw.size.bound.same(m1, m2, 2, most, esz2, state_inv.sb2(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)),
          (state_inv.pg1(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1),
           state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)))))))
    case True{} True{} hi2a Tuple{szb2_2, esz1}:
      +two = U32.from_nat(Nat.double(top))
      +f = Nt.Mem.get(ws, Nt.Flat.at())
      +ws2 = Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(f), Nat.add(xv, Nt.Flat.pages(f))})
      +fz0 = flat_zero.of_same_buf2(m1, m2, List.length(&2, Nt.Wd, Nt.Flat.ws(f)), sb2_2, state_inv.fz(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1))
      +fz2 : Ce.FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws2, Nt.Flat.at())))) =
        (%Equal.sym(Nt.Wd, Nt.Mem.get(ws2, Nt.Flat.at()), Nt.Wd.flat{Nt.Flat.ws(f), Nat.add(xv, Nt.Flat.pages(f))}, mem.get.set.at1(ws, Nt.Wd.flat{Nt.Flat.ws(f), Nat.add(xv, Nt.Flat.pages(f))})) :
          Ce.FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.ws(_))); fz0)
      (hi2a, (r5_2, (fz2, (Gw.size.bound.same(m1, m2, 1, most, esz1, state_inv.sb1(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)),
        (szb2_2, (state_inv.pg1(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1),
          state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)))))))
    case True{} False{} hi2a Tuple{szb2_2, esz1}:
      +two = U32.from_nat(Nat.double(top))
      (hi2a, (r5_2, (flat_zero.of_same_buf2(m1, m2, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))), sb2_2, state_inv.fz(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)),
        (Gw.size.bound.same(m1, m2, 1, most, esz1, state_inv.sb1(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)),
          (szb2_2, (state_inv.pg1(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1),
            state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1)))))))

def grow.made.eq(b: Bool, in_lim: Bool, grew: Bool, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +xv: Nat, +tail: List<&2, Bool>,
  +ein: {Nat.is_le(Nat.add(xv, Gw.Gb.pg(b, ws, pg)), cap) == in_lim : Bool},
  +hng: Bool.pick(Data, in_lim, Unit, {grew == False{} : Bool})) ->
  {Grow.made(b, ws, gs_r, pg, cap, List.append(&2, Bool, Bool.pick(List<&2, Bool>, in_lim, [grew], Nil{}), tail), xv) ==
   Nt.Made{Bool.pick(Nt.Wd, grew, Nt.Wd.num{Gw.Gb.pg(b, ws, pg)}, Nt.Wd.none{}),
     Nt.State{Bool.pick(List<&2, Nt.Wd>, grew, Grow.ws_next(b, ws, xv), ws), gs_r, Bool.pick(Nat, grew, Grow.pg_next(b, pg, xv), pg), cap, tail}} : Nt.Made}:
  match b in_lim grew ein hng:
    case False{} True{} True{} hin _:
      %Equal.sym(Bool, Nat.is_le(Nat.add(xv, pg), cap), True{}, hin) : {Nt.State.grow.if(_, xv, ws, gs_r, pg, cap, Con{True{}, tail}) == Nt.Made{Nt.Wd.num{pg}, Nt.State{ws, gs_r, Nat.add(xv, pg), cap, tail}} : Nt.Made}
      {==}
    case False{} True{} False{} hin _:
      %Equal.sym(Bool, Nat.is_le(Nat.add(xv, pg), cap), True{}, hin) : {Nt.State.grow.if(_, xv, ws, gs_r, pg, cap, Con{False{}, tail}) == Nt.Made{Nt.Wd.none{}, Nt.State{ws, gs_r, pg, cap, tail}} : Nt.Made}
      {==}
    case False{} False{} True{} _ hf:
      K.ff({Nt.State.grow.if(Nat.is_le(Nat.add(xv, pg), cap), xv, ws, gs_r, pg, cap, tail) == Nt.Made{Nt.Wd.num{pg}, Nt.State{ws, gs_r, Nat.add(xv, pg), cap, tail}} : Nt.Made}, Equal.sym(Bool, True{}, False{}, hf))
    case False{} False{} False{} hno _:
      %Equal.sym(Bool, Nat.is_le(Nat.add(xv, pg), cap), False{}, hno) : {Nt.State.grow.if(_, xv, ws, gs_r, pg, cap, tail) == Nt.Made{Nt.Wd.none{}, Nt.State{ws, gs_r, pg, cap, tail}} : Nt.Made}
      {==}
    case True{} True{} True{} hin _:
      +f = Nt.Mem.get(ws, Nt.Flat.at())
      +ws2 = Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(f), Nat.add(xv, Nt.Flat.pages(f))})
      %Equal.sym(Bool, Nat.is_le(Nat.add(xv, Nt.Flat.pages(f)), cap), True{}, hin) : {Nt.State.flat.grow.if(_, xv, f, ws, gs_r, pg, cap, Con{True{}, tail}) == Nt.Made{Nt.Wd.num{Nt.Flat.pages(f)}, Nt.State{ws2, gs_r, pg, cap, tail}} : Nt.Made}
      {==}
    case True{} True{} False{} hin _:
      +f = Nt.Mem.get(ws, Nt.Flat.at())
      %Equal.sym(Bool, Nat.is_le(Nat.add(xv, Nt.Flat.pages(f)), cap), True{}, hin) : {Nt.State.flat.grow.if(_, xv, f, ws, gs_r, pg, cap, Con{False{}, tail}) == Nt.Made{Nt.Wd.none{}, Nt.State{ws, gs_r, pg, cap, tail}} : Nt.Made}
      {==}
    case True{} False{} True{} _ hf:
      +f = Nt.Mem.get(ws, Nt.Flat.at())
      +ws2 = Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(f), Nat.add(xv, Nt.Flat.pages(f))})
      K.ff({Nt.State.flat.grow.if(Nat.is_le(Nat.add(xv, Nt.Flat.pages(f)), cap), xv, f, ws, gs_r, pg, cap, tail) == Nt.Made{Nt.Wd.num{Nt.Flat.pages(f)}, Nt.State{ws2, gs_r, pg, cap, tail}} : Nt.Made}, Equal.sym(Bool, True{}, False{}, hf))
    case True{} False{} False{} hno _:
      +f = Nt.Mem.get(ws, Nt.Flat.at())
      %Equal.sym(Bool, Nat.is_le(Nat.add(xv, Nt.Flat.pages(f)), cap), False{}, hno) : {Nt.State.flat.grow.if(_, xv, f, ws, gs_r, pg, cap, tail) == Nt.Made{Nt.Wd.none{}, Nt.State{ws, gs_r, pg, cap, tail}} : Nt.Made}
      {==}

def grow.open_true(in_b: Bool, gr_b: Bool, +gs: List<&2, Maybe<&2, Nat>>, +pg0: Nat, +xv: Nat, +most: U32,
  +ein: {Nat.is_le(Nat.add(xv, pg0), U32.to_nat(most)) == in_b : Bool}, og: Gw.OpenGrew(gs, pg0, xv, most, gr_b)) ->
  OpenAllTrue(gs, Bool.pick(List<&2, Bool>, in_b, [gr_b], Nil{})):
  match in_b gr_b ein og:
    case True{} True{} _ _: open_all_true.one(gs, True{}, _ => {==})
    case True{} False{} hin og0: open_all_true.one(gs, False{}, hgr => open_grew.get(gs, pg0, xv, most, False{}, og0, hgr, hin))
    case False{} _ _ _: open_all_true.nil(gs)

def grow.in_split(+b: Bool, in_lim: Bool, grew: Bool, +b1: Nat, +n: Re.Nums, +top: Nat,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xv: Nat, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +kc2: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +gs_out: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +ein: {Nat.is_le(Nat.add(xv, Gw.Gb.pg(b, ws, pg)), U32.to_nat(most)) == in_lim : Bool},
  +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1),
  +hle_most: Bool.pick(Data, grew, Li.Le(Nat.add(xv, Gw.Gb.pg(b, ws, pg)), U32.to_nat(most)), Unit),
  hk_gr: Gw.GrantsKept(gs, gs_out),
  og: Gw.OpenGrew(gs, Gw.Gb.pg(b, ws, pg), xv, most, grew),
  +hsi1: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most),
  hbr1: Bl.Block(Ex.Out.xs(r), n, m1, U32.add(pc1, 48), kc2),
  st2: Gw.StepP(23n, n, top, U32.from_nat(Nat.double(top)),
    Bool.pick(Nt.State, grew, Gw.Gb.st(b, ws, gs_r, pg, U32.to_nat(most), Nil{}, Nat.add(xv, Gw.Gb.pg(b, ws, pg))), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}),
    Nt.Wds.snoc(vs, Bool.pick(Nt.Wd, grew, Nt.Wd.num{Gw.Gb.pg(b, ws, pg)}, Nt.Wd.none{})),
    cs, bank, Md.Steps(k1, c, most), m1, U32.add(pc1, 48), acc, gs_out, xs, qs, most,
    m2 => K.P2(Gw.SizeBound(m2, Gw.Gb.buf(b), most), {W.Size(m2, Gw.Gb.obuf(b)) == W.Size(m1, Gw.Gb.obuf(b)) : Maybe<&2, U32>}))) ->
  GrowStep5(Nat.add(b1, 23n), n, top, ws, gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most,
    oks => Grow.made(b, ws, gs_r, pg, U32.to_nat(most), oks, xv)):
  match in_lim grew ein hle_most og st2:
    case False{} True{} hno hle _ _:
      K.ff(GrowStep5(Nat.add(b1, 23n), n, top, ws, gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most,
        oks => Grow.made(b, ws, gs_r, pg, U32.to_nat(most), oks, xv)),
        Equal.trans(Bool, False{}, Nat.is_le(Nat.add(xv, Gw.Gb.pg(b, ws, pg)), U32.to_nat(most)), True{},
          Equal.sym(Bool, Nat.is_le(Nat.add(xv, Gw.Gb.pg(b, ws, pg)), U32.to_nat(most)), False{}, hno), hle))
    case True{} +gr_b ein_b _ og_b Tuple{+k2, Tuple{+m2, Tuple{+hk2, Tuple{+s3_2, Tuple{sb2_2, Tuple{Tuple{hi2, r5_2}, Tuple{ex, at2}}}}}}}:
      +sp = List.length(&2, Fr.Saved, cs)
      +two = U32.from_nat(Nat.double(top))
      +hsi2 = grow.state_inv(b, gr_b, n, top, ws, gs_r, pg, vs, cs, bank, xv, m1, m2, most, hsi1, sb2_2, hi2, r5_2, ex)
      ([gr_b], (Bool.pick(Nt.Wd, gr_b, Nt.Wd.num{Gw.Gb.pg(b, ws, pg)}, Nt.Wd.none{}),
        (Bool.pick(List<&2, Nt.Wd>, gr_b, Grow.ws_next(b, ws, xv), ws),
         (Bool.pick(Nat, gr_b, Grow.pg_next(b, pg, xv), pg),
          (gs_out,
           ((hk_gr, (grow.open_true(True{}, gr_b, gs, Gw.Gb.pg(b, ws, pg), xv, most, ein_b, og_b),
             (Nat.add(k1, k2), (m2, (U32.add(pc1, 48), (kc2,
               (Ct.le.add(k1, b1, k2, 23n, hk1, hk2),
                (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
                 (Bl.block.same3(Ex.Out.xs(r), n, m1, m2, U32.add(pc1, 48), kc2, s3_2, hbr1),
                  (hsi2,
                   %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
                     Aw.At(_, m2, U32.add(pc1, 48), U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs_out, xs, qs);
                   at2)))))))))),
            +tail => grow.made.eq(b, True{}, gr_b, ws, gs_r, pg, U32.to_nat(most), xv, tail, ein_b, Unit{})))))))
    case False{} False{} hno _ _ Tuple{+k2, Tuple{+m2, Tuple{+hk2, Tuple{+s3_2, Tuple{sb2_2, Tuple{Tuple{hi2, r5_2}, Tuple{ex, at2}}}}}}}:
      +sp = List.length(&2, Fr.Saved, cs)
      +two = U32.from_nat(Nat.double(top))
      +hsi2 = grow.state_inv(b, False{}, n, top, ws, gs_r, pg, vs, cs, bank, xv, m1, m2, most, hsi1, sb2_2, hi2, r5_2, ex)
      (Nil{}, (Nt.Wd.none{}, (ws, (pg, (gs_out,
        ((hk_gr, (open_all_true.nil(gs),
          (Nat.add(k1, k2), (m2, (U32.add(pc1, 48), (kc2,
            (Ct.le.add(k1, b1, k2, 23n, hk1, hk2),
             (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
              (Bl.block.same3(Ex.Out.xs(r), n, m1, m2, U32.add(pc1, 48), kc2, s3_2, hbr1),
               (hsi2,
                %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
                  Aw.At(_, m2, U32.add(pc1, 48), U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs_out, xs, qs);
                at2)))))))))),
         +tail => grow.made.eq(b, False{}, False{}, ws, gs_r, pg, U32.to_nat(most), xv, tail, hno, {==})))))))

def grow.on_out(b: Bool, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +x: Cd.Ref, +xv: Nat, +t: Nat,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hfx: {N.fits(32n, xv) == True{} : Bool}, +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n), +hmost: {Nat.is_lt(U32.to_nat(most), 65536n) == True{} : Bool},
  +hsi1: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs_h, xs, qs),
  hx0: Gw.XArg0(x, xv, n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m, pc, kc),
  hx1: Gw.XArg1(x, xv, n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m, pc, kc),
  r: Cd.Out, hb: Bl.Block(Gw.Out.xs(Cd.Grow.put(Gw.Gb.buf(b), x, List.length(&2, Nt.Wd, vs), t, r)), n, m, pc, kc)) ->
  Grow.Res(b, n, top, U32.from_nat(Nat.double(top)), ws, gs, pg, U32.to_nat(most), Nil{}, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most):
  match b r hb:
    case False{} Cd.Out{+rc, +rtop, +rxs} hb0:
      +two = U32.from_nat(Nat.double(top))
      Gw.grow.mem(n, top, two, ws, gs, pg, U32.to_nat(most), Nil{}, vs, cs, bank, x, xv, t, rc, rtop, rxs,
        c, m, pc, kc, acc, gs_h, xs, qs, most, hfx,
        state_inv.gs8(n, top, two, ws, gs, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi1), hdt, ht_hi, hsp, hmost,
        size_bound.to_hq(m, 1, most, state_inv.sb1(n, top, two, ws, gs, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi1)),
        state_inv.inv5(n, top, two, ws, gs, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi1), hb0, hat, hx0, hx1)
    case True{} Cd.Out{+rc, +rtop, +rxs} hb0:
      +two = U32.from_nat(Nat.double(top))
      Gw.grow.flat(n, top, two, ws, gs, pg, U32.to_nat(most), Nil{}, vs, cs, bank, x, xv, t, rc, rtop, rxs,
        c, m, pc, kc, acc, gs_h, xs, qs, most,
        state_inv.pg1(n, top, two, ws, gs, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi1), hfx,
        state_inv.gs8(n, top, two, ws, gs, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi1), hdt, ht_hi, hsp, hmost,
        size_bound.to_hq(m, 2, most, state_inv.sb2(n, top, two, ws, gs, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi1)),
        state_inv.inv5(n, top, two, ws, gs, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi1), hb0, hat, hx0, hx1)

def step.grow.pack(b: Bool, +b1: Nat, +n: Re.Nums, +top: Nat,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xv: Nat, +rx: Cd.Ref, +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1),
  +hsi1: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most),
  pbr: Sigma<&2, &2, U32, kc2 => Bl.Block(Ex.Out.xs(r), n, m1, Ex.JumpTarget(pc1, Cd.Out.count(Cd.Grow.put(Gw.Gb.buf(b), rx, List.length(&2, Nt.Wd, vs), 1n+List.length(&2, Nt.Wd, vs), r)), Cd.Out.count(r)), kc2)>,
  gr: Grow.Res(b, n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, xv,
    Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most)) ->
  GrowStep5(Nat.add(b1, 23n), n, top, ws, gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most,
    oks => Grow.made(b, ws, gs_r, pg, U32.to_nat(most), oks, xv)):
  match b pbr gr:
    case False{} Tuple{+kc2, hbr_jt} Tuple{+grew, Tuple{+asked, Tuple{hle_most, Tuple{hk_gr, Tuple{og, st2}}}}}:
      +t = List.length(&2, Nt.Wd, vs)
      +gs_out = Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs), gs)
      grow.in_split(False{}, Nat.is_le(Nat.add(xv, pg), U32.to_nat(most)), grew, b1, n, top, ws, gs_r, pg, vs, cs, bank, xv, r, c, k1, m, m1, pc1, kc2, acc, gs, gs_out, xs, qs, most,
        {==}, hk1, s3_1, hle_most, hk_gr, og, hsi1,
        block.norm.pc(Ex.Out.xs(r), n, m1, Ex.JumpTarget(pc1, Cd.Out.count(Cd.Grow.put(1, rx, t, 1n+t, r)), Cd.Out.count(r)), U32.add(pc1, 48), kc2,
          jump_target.grow.out(pc1, 1, rx, t, 1n+t, r), hbr_jt), st2)
    case True{} Tuple{+kc2, hbr_jt} Tuple{+grew, Tuple{+asked, Tuple{hle_most, Tuple{hk_gr, Tuple{og, st2}}}}}:
      +t = List.length(&2, Nt.Wd, vs)
      +gs_out = Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs), gs)
      grow.in_split(True{}, Nat.is_le(Nat.add(xv, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))), U32.to_nat(most)), grew, b1, n, top, ws, gs_r, pg, vs, cs, bank, xv, r, c, k1, m, m1, pc1, kc2, acc, gs, gs_out, xs, qs, most,
        {==}, hk1, s3_1, hle_most, hk_gr, og, hsi1,
        block.norm.pc(Ex.Out.xs(r), n, m1, Ex.JumpTarget(pc1, Cd.Out.count(Cd.Grow.put(2, rx, t, 1n+t, r)), Cd.Out.count(r)), U32.add(pc1, 48), kc2,
          jump_target.grow.out(pc1, 2, rx, t, 1n+t, r), hbr_jt), st2)

def step.grow.of(+b: Bool, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +e: Nt.Exp, +xv: Nat, +r: Cd.Out, +o: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hmost: {U32.is_lt(most, 65536) == True{} : Bool}, +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +ev: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>},
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  +eo: {o == Cd.Grow.put(Gw.Gb.buf(b), Cd.Exp.ref(e, False{}, List.length(&2, Nt.Wd, vs)), List.length(&2, Nt.Wd, vs), 1n+List.length(&2, Nt.Wd, vs), r) : Cd.Out},
  ne: Ex.NeedRes(e, False{}, List.length(&2, Nt.Wd, vs), o,
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, Nt.Wd.num{xv}, Ex.Exp.budget(e), c, m, pc, acc, gs, xs, qs, most)) ->
  GrowStep5(Nat.add(Ex.Exp.budget(e), 23n), n, top, ws, gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most,
    oks => Grow.made(b, ws, gs_r, pg, U32.to_nat(most), oks, xv)):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (+rw, (rmx1, (_, (_, (_, (_, (_, (+htr1, (+hb1, at1)))))))))))))))))))) = ne
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +rx = Cd.Exp.ref(e, False{}, t)
  +g0 = Cd.Grow.put(Gw.Gb.buf(b), rx, t, 1n+t, r)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, False{}, t, o)), Cd.Out.count(o))
  +hsi1 = state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  +rmx_u : Ex.RefMatch(rx, n, m1, fp, U32.from_nat(xv), 0) =
    (%wd.num.lo(n, xv, xl, xh, rw) : Ex.RefMatch(rx, n, m1, fp, _, 0);
     %wd.num.hi(n, xv, xl, xh, rw) : Ex.RefMatch(rx, n, m1, fp, xl, _); rmx1)
  +ht_hi = K.le.trans(2n+1n+t, Ex.Out.top(g0), top,
    K.p2.fst(Li.Le(2n+1n+t, Ex.Out.top(g0)), K.P2(Li.Le(1n+t, Ex.Out.top(g0)), Li.Le(Ex.Out.top(r), Ex.Out.top(g0))), out.top.grow.ge(Gw.Gb.buf(b), rx, t, 1n+t, r)),
    out.top.le.cast(o, g0, top, eo, htr1))
  step.grow.pack(b, Ex.Exp.budget(e), n, top, ws, gs_r, pg, vs, cs, bank, xv, rx, r, c, k1, m, m1, pc1, acc, gs, xs, qs, most, hk1, s3_1, hsi1,
    peel.grow(Gw.Gb.buf(b), rx, t, 1n+t, r)(n)(m1)(pc1)(kc1)(block.cast.out(o, g0, n, m1, pc1, kc1, eo, hb1)),
    grow.on_out(b, n, top, ws, gs_r, pg, vs, cs, bank, rx, xv, 1n+t,
      Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most,
      wd.num.fits32(n, xv, xl, xh, rw), K.le.refl(1n+t), ht_hi, hsp, u32.lt.max_pages(most, hmost), hsi1, at1,
      xarg0.of_exp(e, xv, n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, m1, pc1, kc1, ev, rmx_u),
      xarg1.of_exp(e, xv, n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, m1, pc1, kc1, ev, rmx_u),
      r, block.cast.out.gw(o, g0, n, m1, pc1, kc1, eo, hb1)))

def step.grow.any(+b: Bool, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +e: Nt.Exp, +xv: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hmost: {U32.is_lt(most, 65536) == True{} : Bool}, +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(e, False{}, List.length(&2, Nt.Wd, vs), Cd.Grow.put(Gw.Gb.buf(b), Cd.Exp.ref(e, False{}, List.length(&2, Nt.Wd, vs)), List.length(&2, Nt.Wd, vs), 1n+List.length(&2, Nt.Wd, vs), r))), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n), +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Nt.Exp.is_valid(e, nv) == True{} : Bool}, +ev: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>},
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Exp.need(e, False{}, List.length(&2, Nt.Wd, vs), Cd.Grow.put(Gw.Gb.buf(b), Cd.Exp.ref(e, False{}, List.length(&2, Nt.Wd, vs)), List.length(&2, Nt.Wd, vs), 1n+List.length(&2, Nt.Wd, vs), r))), n),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(e, False{}, List.length(&2, Nt.Wd, vs), Cd.Grow.put(Gw.Gb.buf(b), Cd.Exp.ref(e, False{}, List.length(&2, Nt.Wd, vs)), List.length(&2, Nt.Wd, vs), 1n+List.length(&2, Nt.Wd, vs), r))), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  Ce.P2T(InstrWordsOk(Ex.Out.xs(r), n),
    GrowStep5(Nat.add(Ex.Exp.budget(e), 23n), n, top, ws, gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most,
      oks => Grow.made(b, ws, gs_r, pg, U32.to_nat(most), oks, xv))):
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +g0 = Cd.Grow.put(Gw.Gb.buf(b), Cd.Exp.ref(e, False{}, t), t, 1n+t, r)
  +sc = need.ok.grow(Gw.Gb.buf(b), e, t, r, n, nv, hbool, hv, hiw)
  (K.p2.snd(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n), sc),
   step.grow.of(b, n, top, ws, gs_r, pg, vs, cs, bank, e, xv, r, g0, c, m, pc, acc, gs, xs, qs, most, hmost, hsp, ev, hsi, {==},
     exp.need.of_code(e, False{}, t, g0, n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, Nt.Wd.num{xv}, c, m, pc, kc, acc, gs, xs, qs, most, nv,
       state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi),
       K.le.refl(t), hvs_top, htop_o, hsp, hbool, hu, hv, K.p2.fst(Ex.ExpOk(ScrubExp(e), n), InstrWordsOk(Ex.Out.xs(r), n), sc), ev,
       state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb, at)))

# LAW: Execute Nt.Ins.grow preserving StateInv in <= Ex.Exp.budget(e) + 23 steps
def step.grow(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +e: Nt.Exp, +xv: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hmost: {U32.is_lt(most, 65536) == True{} : Bool}, +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(e, False{}, List.length(&2, Nt.Wd, vs), Cd.Grow.put(1, Cd.Exp.ref(e, False{}, List.length(&2, Nt.Wd, vs)), List.length(&2, Nt.Wd, vs), 1n+List.length(&2, Nt.Wd, vs), r))), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n), +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Nt.Exp.is_valid(e, nv) == True{} : Bool}, +ev: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>},
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Exp.need(e, False{}, List.length(&2, Nt.Wd, vs), Cd.Grow.put(1, Cd.Exp.ref(e, False{}, List.length(&2, Nt.Wd, vs)), List.length(&2, Nt.Wd, vs), 1n+List.length(&2, Nt.Wd, vs), r))), n),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(e, False{}, List.length(&2, Nt.Wd, vs), Cd.Grow.put(1, Cd.Exp.ref(e, False{}, List.length(&2, Nt.Wd, vs)), List.length(&2, Nt.Wd, vs), 1n+List.length(&2, Nt.Wd, vs), r))), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  Ce.P2T(InstrWordsOk(Ex.Out.xs(r), n),
    GrowStep5(Nat.add(Ex.Exp.budget(e), 23n), n, top, ws, gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most,
      oks => Nt.State.grow(Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, xv))):
  step.grow.any(False{}, n, top, ws, gs_r, pg, vs, cs, bank, e, xv, r, c, m, pc, kc, acc, gs, xs, qs, most, nv, hmost, hvs_top, htop_o, hsp, hbool, hu, hv, ev, hiw, hsi, hb, at)

# LAW: Execute Nt.Ins.flat_grow preserving StateInv in <= Ex.Exp.budget(e) + 23 steps
def step.flat_grow(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +e: Nt.Exp, +xv: Nat, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hmost: {U32.is_lt(most, 65536) == True{} : Bool}, +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(e, False{}, List.length(&2, Nt.Wd, vs), Cd.Grow.put(2, Cd.Exp.ref(e, False{}, List.length(&2, Nt.Wd, vs)), List.length(&2, Nt.Wd, vs), 1n+List.length(&2, Nt.Wd, vs), r))), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n), +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Nt.Exp.is_valid(e, nv) == True{} : Bool}, +ev: {Nt.Exp.run(e, vs, ws, gs_r, pg) == Some{Nt.Wd.num{xv}} : Maybe<&2, Nt.Wd>},
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Exp.need(e, False{}, List.length(&2, Nt.Wd, vs), Cd.Grow.put(2, Cd.Exp.ref(e, False{}, List.length(&2, Nt.Wd, vs)), List.length(&2, Nt.Wd, vs), 1n+List.length(&2, Nt.Wd, vs), r))), n),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(e, False{}, List.length(&2, Nt.Wd, vs), Cd.Grow.put(2, Cd.Exp.ref(e, False{}, List.length(&2, Nt.Wd, vs)), List.length(&2, Nt.Wd, vs), 1n+List.length(&2, Nt.Wd, vs), r))), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  Ce.P2T(InstrWordsOk(Ex.Out.xs(r), n),
    GrowStep5(Nat.add(Ex.Exp.budget(e), 23n), n, top, ws, gs_r, pg, vs, cs, bank, r, c, m, acc, gs, xs, qs, most,
      oks => Nt.State.flat.grow(Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, xv))):
  step.grow.any(True{}, n, top, ws, gs_r, pg, vs, cs, bank, e, xv, r, c, m, pc, kc, acc, gs, xs, qs, most, nv, hmost, hvs_top, htop_o, hsp, hbool, hu, hv, ev, hiw, hsi, hb, at)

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

def CellBudget(es: List<&2, Nt.Exp>) -> Nat:
  match es:
    case Nil{}:
      2n
    case Con{x, Nil{}}:
      Nat.add(Ex.Exp.budget(x), 4n)
    case Con{x, Con{y, Nil{}}}:
      Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      Nat.add(ExpsNeedBudget(Con{x, Con{y, Con{z, rest}}}),
        Nat.add(Nat.double(FieldsStepsExp(Con{x, Con{y, Con{z, rest}}})), 2n))

def fields_steps.eq(es: List<&2, Nt.Exp>, vals: List<&2, Nt.Wd>, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  hev: ExpsEval(es, vals, vs, ws, gs_r, pg)) -> {Ce.FieldsSteps(vals) == FieldsStepsExp(es) : Nat}:
  match es vals hev:
    case Nil{} Nil{} _:
      {==}
    case Con{_, Nil{}} Con{_, Nil{}} _:
      {==}
    case Con{_, Con{_, er}} Con{_, Con{_, vr}} Tuple{_, Tuple{_, hr}}:
      Equal.cong(Nat, Nat, k => 1n+k, Ce.FieldsSteps(vr), FieldsStepsExp(er), fields_steps.eq(er, vr, vs, ws, gs_r, pg, hr))
    case Nil{} Con{_, _} hf:
      Empty.absurd({Ce.FieldsSteps(vals) == FieldsStepsExp(es) : Nat}, hf)
    case Con{_, _} Nil{} hf:
      Empty.absurd({Ce.FieldsSteps(vals) == FieldsStepsExp(es) : Nat}, hf)
    case Con{_, Nil{}} Con{_, Con{_, _}} Tuple{_, hf}:
      Empty.absurd({Ce.FieldsSteps(vals) == FieldsStepsExp(es) : Nat}, hf)
    case Con{_, Con{_, _}} Con{_, Nil{}} Tuple{_, hf}:
      Empty.absurd({Ce.FieldsSteps(vals) == FieldsStepsExp(es) : Nat}, hf)

def mem.get.put.gt1(vals: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +h: Nat, +hgt1: {Nat.is_lt(1n, h) == True{} : Bool}) ->
  {Nt.Mem.get(Nt.Mem.put(vals, ws, h), Nt.Flat.at()) == Nt.Mem.get(ws, Nt.Flat.at()) : Nt.Wd}:
  match vals:
    case Nil{}:
      {==}
    case Con{+w, rest}:
      +hge2 = K.lt.le(1n, h, hgt1)
      +hne1 = Ce.ge2.ne1(h, hge2)
      +hgt1_s : {Nat.is_lt(1n, 1n+h) == True{} : Bool} =
        K.le.lt(1n, 1n+h, Li.le([h], [Li.Two{Li.E.k{2n}, Li.E.v{0n}}], Li.E.k{2n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, (hge2, Unit{}), {==}))
      Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Mem.put(rest, Nt.Wds.set(ws, h, w), 1n+h), Nt.Flat.at()),
        Nt.Mem.get(Nt.Wds.set(ws, h, w), Nt.Flat.at()), Nt.Mem.get(ws, Nt.Flat.at()),
        mem.get.put.gt1(rest, Nt.Wds.set(ws, h, w), 1n+h, hgt1_s),
        Ce.mem.get.set.ne1(ws, h, w, hne1))

def cell.fits.q0.con(+n: Nat, w0: Nt.Wd, +rest: List<&2, Nt.Wd>) ->
  {Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q0{}}, n, Con{w0, rest}) == Bool.and(Nat.is_eq(n, 2n), Nt.Wd.all_flagged(rest)) : Bool}:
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

def cell.fits.ctor.con(+k: Re.Bs(), +m: Nat, +n: Nat, w0: Nt.Wd, +rest: List<&2, Nt.Wd>) ->
  {Nt.Cell.fits(Nt.Cell.ctor{k, m}, n, Con{w0, rest}) == Bool.and(Bool.and(Bool.and(Nat.is_eq(m, n), Nat.is_lt(0n, n)), Nat.is_lt(n, 16n)), Nt.Wd.all_flagged(Con{w0, rest})) : Bool}:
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
  {Nt.Cell.fits(Nt.Cell.ctor{k, m}, n, ws) == Bool.and(Bool.and(Bool.and(Nat.is_eq(m, n), Nat.is_lt(0n, n)), Nat.is_lt(n, 16n)), Nt.Wd.all_flagged(ws)) : Bool}:
  match ws:
    case Nil{}: {==}
    case Con{w0, rest}: cell.fits.ctor.con(k, m, n, w0, rest)

def cell.fits.pair.q1.con(+n: Nat, w0: Nt.Wd, +rest: List<&2, Nt.Wd>) ->
  {Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q1{}}, n, Con{w0, rest}) == Bool.and(Nat.is_eq(n, 2n), Nt.Wd.all_flagged(Con{w0, rest})) : Bool}:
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

def cell.fits.pair.q2.con(+n: Nat, w0: Nt.Wd, +rest: List<&2, Nt.Wd>) ->
  {Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q2{}}, n, Con{w0, rest}) == Bool.and(Nat.is_eq(n, 2n), Nt.Wd.all_flagged(Con{w0, rest})) : Bool}:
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
  {Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q1{}}, n, ws) == Bool.and(Nat.is_eq(n, 2n), Nt.Wd.all_flagged(ws)) : Bool}:
  match ws:
    case Nil{}: {==}
    case Con{w0, rest}: cell.fits.pair.q1.con(n, w0, rest)

def cell.fits.pair.q2.eq(+n: Nat, ws: List<&2, Nt.Wd>) ->
  {Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q2{}}, n, ws) == Bool.and(Nat.is_eq(n, 2n), Nt.Wd.all_flagged(ws)) : Bool}:
  match ws:
    case Nil{}: {==}
    case Con{w0, rest}: cell.fits.pair.q2.con(n, w0, rest)

def cell.fits.q0.flagged(wx: Nt.Wd, +wy: Nt.Wd,
  hfits: {Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q0{}}, 2n, [wx, wy]) == True{} : Bool}) ->
  {Nt.Wd.is_flagged(wy) == True{} : Bool}:
  +hf1 : {Bool.and(Nt.Wd.is_flagged(wy), True{}) == True{} : Bool} =
    Equal.trans(Bool, Bool.and(Nt.Wd.is_flagged(wy), True{}), Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q0{}}, 2n, [wx, wy]), True{},
      Equal.sym(Bool, Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q0{}}, 2n, [wx, wy]), Bool.and(Nt.Wd.is_flagged(wy), True{}), cell.fits.q0.con(2n, wx, [wy])), hfits)
  K.and.l(Nt.Wd.is_flagged(wy), True{}, hf1)

def cell.fits.not_q0(t: Nt.Cell, vals: List<&2, Nt.Wd>,
  hne2: {Nat.is_eq(List.length(&2, Nt.Wd, vals), 2n) == False{} : Bool},
  hfits: {Nt.Cell.fits(t, List.length(&2, Nt.Wd, vals), vals) == True{} : Bool}) ->
  {Ce.Cell.not_q0(t) == True{} : Bool}:
  match t vals hne2 hfits:
    case Nt.Cell.pair{Bk.Quan.Q0{}} Nil{} _ hf:
      K.ff({False{} == True{} : Bool}, hf)
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{w0, +rest} hne hf:
      +len : Nat = 1n+List.length(&2, Nt.Wd, rest)
      +hf1 : {Bool.and(Nat.is_eq(len, 2n), Nt.Wd.all_flagged(rest)) == True{} : Bool} =
        Equal.trans(Bool, Bool.and(Nat.is_eq(len, 2n), Nt.Wd.all_flagged(rest)), Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q0{}}, len, Con{w0, rest}), True{},
          Equal.sym(Bool, Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q0{}}, len, Con{w0, rest}), Bool.and(Nat.is_eq(len, 2n), Nt.Wd.all_flagged(rest)), cell.fits.q0.con(len, w0, rest)), hf)
      +heq2 = K.and.l(Nat.is_eq(len, 2n), Nt.Wd.all_flagged(rest), hf1)
      K.ff({False{} == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_eq(len, 2n), True{},
        Equal.sym(Bool, Nat.is_eq(len, 2n), False{}, hne), heq2))
    case Nt.Cell.pair{Bk.Quan.Q1{}} _ _ _: {==}
    case Nt.Cell.pair{Bk.Quan.Q2{}} _ _ _: {==}
    case Nt.Cell.ctor{_, _} _ _ _: {==}
    case Nt.Cell.con{} _ _ _: {==}
    case Nt.Cell.fun{} _ _ _: {==}
    case Nt.Cell.exp{} _ _ _: {==}
    case Nt.Cell.frame{} _ _ _: {==}

def cell.fits.flagged(t: Nt.Cell, +vals: List<&2, Nt.Wd>,
  hnot_q0: {Ce.Cell.not_q0(t) == True{} : Bool},
  hfits: {Nt.Cell.fits(t, List.length(&2, Nt.Wd, vals), vals) == True{} : Bool}) ->
  Ce.FieldsFlagged(Cd.Cell.asks(t), vals):
  match t hnot_q0 hfits:
    case Nt.Cell.ctor{+k, +m} _ hf:
      +len = List.length(&2, Nt.Wd, vals)
      +hf1 = Equal.trans(Bool, Bool.and(Bool.and(Bool.and(Nat.is_eq(m, len), Nat.is_lt(0n, len)), Nat.is_lt(len, 16n)), Nt.Wd.all_flagged(vals)),
        Nt.Cell.fits(Nt.Cell.ctor{k, m}, len, vals), True{},
        Equal.sym(Bool, Nt.Cell.fits(Nt.Cell.ctor{k, m}, len, vals), Bool.and(Bool.and(Bool.and(Nat.is_eq(m, len), Nat.is_lt(0n, len)), Nat.is_lt(len, 16n)), Nt.Wd.all_flagged(vals)), cell.fits.ctor.eq(k, m, len, vals)), hf)
      K.and.r(Bool.and(Bool.and(Nat.is_eq(m, len), Nat.is_lt(0n, len)), Nat.is_lt(len, 16n)), Nt.Wd.all_flagged(vals), hf1)
    case Nt.Cell.pair{Bk.Quan.Q0{}} hnq _:
      K.ff({Nt.Wd.all_flagged(vals) == True{} : Bool}, hnq)
    case Nt.Cell.pair{Bk.Quan.Q1{}} _ hf:
      +len = List.length(&2, Nt.Wd, vals)
      +hf1 = Equal.trans(Bool, Bool.and(Nat.is_eq(len, 2n), Nt.Wd.all_flagged(vals)), Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q1{}}, len, vals), True{},
        Equal.sym(Bool, Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q1{}}, len, vals), Bool.and(Nat.is_eq(len, 2n), Nt.Wd.all_flagged(vals)), cell.fits.pair.q1.eq(len, vals)), hf)
      K.and.r(Nat.is_eq(len, 2n), Nt.Wd.all_flagged(vals), hf1)
    case Nt.Cell.pair{Bk.Quan.Q2{}} _ hf:
      +len = List.length(&2, Nt.Wd, vals)
      +hf1 = Equal.trans(Bool, Bool.and(Nat.is_eq(len, 2n), Nt.Wd.all_flagged(vals)), Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q2{}}, len, vals), True{},
        Equal.sym(Bool, Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q2{}}, len, vals), Bool.and(Nat.is_eq(len, 2n), Nt.Wd.all_flagged(vals)), cell.fits.pair.q2.eq(len, vals)), hf)
      K.and.r(Nat.is_eq(len, 2n), Nt.Wd.all_flagged(vals), hf1)
    case Nt.Cell.con{} _ _: Unit{}
    case Nt.Cell.fun{} _ _: Unit{}
    case Nt.Cell.exp{} _ _: Unit{}
    case Nt.Cell.frame{} _ _: Unit{}

def cell.fits.held(t: Nt.Cell, +vals: List<&2, Nt.Wd>, +n: Re.Nums,
  hwk: Word32Ok(Cd.Ptr.high(t, False{}, True{}), n),
  hfits: {Nt.Cell.fits(t, List.length(&2, Nt.Wd, vals), vals) == True{} : Bool}) ->
  Re.Held(n, t):
  match t hwk hfits:
    case Nt.Cell.ctor{+k, +m} hlab hf:
      +len = List.length(&2, Nt.Wd, vals)
      +hf1 = Equal.trans(Bool, Bool.and(Bool.and(Bool.and(Nat.is_eq(m, len), Nat.is_lt(0n, len)), Nat.is_lt(len, 16n)), Nt.Wd.all_flagged(vals)),
        Nt.Cell.fits(Nt.Cell.ctor{k, m}, len, vals), True{},
        Equal.sym(Bool, Nt.Cell.fits(Nt.Cell.ctor{k, m}, len, vals), Bool.and(Bool.and(Bool.and(Nat.is_eq(m, len), Nat.is_lt(0n, len)), Nat.is_lt(len, 16n)), Nt.Wd.all_flagged(vals)), cell.fits.ctor.eq(k, m, len, vals)), hf)
      +l1 = K.and.l(Bool.and(Bool.and(Nat.is_eq(m, len), Nat.is_lt(0n, len)), Nat.is_lt(len, 16n)), Nt.Wd.all_flagged(vals), hf1)
      +h16 = K.and.r(Bool.and(Nat.is_eq(m, len), Nat.is_lt(0n, len)), Nat.is_lt(len, 16n), l1)
      +l2 = K.and.l(Bool.and(Nat.is_eq(m, len), Nat.is_lt(0n, len)), Nat.is_lt(len, 16n), l1)
      +h0 = K.and.r(Nat.is_eq(m, len), Nat.is_lt(0n, len), l2)
      +hm = K.eq.nat(m, len, K.and.l(Nat.is_eq(m, len), Nat.is_lt(0n, len), l2))
      (hlab,
       ((%Equal.sym(Nat, m, len, hm) : {Nat.is_lt(0n, _) == True{} : Bool}; h0),
        (%Equal.sym(Nat, m, len, hm) : {Nat.is_lt(_, 16n) == True{} : Bool}; h16)))
    case Nt.Cell.pair{_} _ _: Unit{}
    case Nt.Cell.con{} _ _: Unit{}
    case Nt.Cell.fun{} _ _: Unit{}
    case Nt.Cell.exp{} _ _: Unit{}
    case Nt.Cell.frame{} _ _: Unit{}

def mode.e.leaves(r: Cd.Ref, +at: U32, hlv: {Cd.Ref.leaves(r) == True{} : Bool}) ->
  {De.Mode.e(Cd.Ref.mode(r, at)) == 0 : U32}:
  match r hlv:
    case Cd.Ref.local{_} _: {==}
    case Cd.Ref.const{_, _} _: {==}
    case Cd.Ref.cell{_, +i} hf: K.ff({U32.from_nat(i) == 0 : U32}, hf)
    case Cd.Ref.reg{_} _: {==}
    case Cd.Ref.any{} _: {==}

def ins_e.reg_leaves(+ridx: U32, +rx: Cd.Ref, +pc: U32, +kc: U32, hlv: {Cd.Ref.leaves(rx) == True{} : Bool}) ->
  {InsE(Cd.Ref.reg{ridx}, rx, pc, kc) == 0 : U32}:
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Cd.Ref.reg{ridx}, at)
  +a2 = U32.add(at, Cd.Mode.size(mx))
  %Equal.sym(U32, De.Mode.e(Cd.Ref.mode(rx, a2)), 0, mode.e.leaves(rx, a2, hlv)) : {U32.or(0, U32.or(0, _)) == 0 : U32}
  {==}

def ref.match.same_above6(r: Cd.Ref, +n: Re.Nums, +m0: Mm.Buffers, +m1: Mm.Buffers, +sp: Nat, +top: Nat, +bank: Bool,
  +xl: U32, +xh: U32, +hlv: {Cd.Ref.leaves(r) == True{} : Bool},
  hr0: Fr.Room(m0, top), +hsp: Li.Le(1n+sp, 16n), rbr: Ex.RefBound(r, top),
  sa6: Ce.SameAbove6(m0, m1), rm: Ex.RefMatch(r, n, m0, Fr.Fp(sp, top, bank), xl, xh)) ->
  Ex.RefMatch(r, n, m1, Fr.Fp(sp, top, bank), xl, xh):
  match r hlv rbr rm:
    case Cd.Ref.local{+i} _ hlt Tuple{hlo, hhi}:
      +fp = Fr.Fp(sp, top, bank)
      +k = Nat.add(i, fp)
      +hlt_end : Li.Le(1n+k, Fr.Frame.end(top)) =
        (%K.add.comm(fp, i) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, i, hsp, hlt))
      +hfk = Fr.room.fits(m0, top, k, hr0, hlt_end)
      +hge6 = Li.le([i, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
      +pr = Ce.same_above6.read(m0, m1, k, hfk, hge6, sa6)
      (Equal.trans(Maybe<&2, U32>, Me.Read(m1, 0, St.At(k)), Me.Read(m0, 0, St.At(k)), Some{xl},
         K.p2.fst({Me.Read(m1, 0, St.At(k)) == Me.Read(m0, 0, St.At(k)) : Maybe<&2, U32>}, {Me.Read(m1, 0, U32.add(St.At(k), 1)) == Me.Read(m0, 0, U32.add(St.At(k), 1)) : Maybe<&2, U32>}, pr), hlo),
       Equal.trans(Maybe<&2, U32>, Me.Read(m1, 0, U32.add(St.At(k), 1)), Me.Read(m0, 0, U32.add(St.At(k), 1)), Some{xh},
         K.p2.snd({Me.Read(m1, 0, St.At(k)) == Me.Read(m0, 0, St.At(k)) : Maybe<&2, U32>}, {Me.Read(m1, 0, U32.add(St.At(k), 1)) == Me.Read(m0, 0, U32.add(St.At(k), 1)) : Maybe<&2, U32>}, pr), hhi))
    case Cd.Ref.const{_, _} _ _ rm0:
      rm0
    case Cd.Ref.cell{+j, +i} hf _ _:
      K.ff(Ex.RefMatch(Cd.Ref.cell{j, i}, n, m1, Fr.Fp(sp, top, bank), xl, xh), hf)
    case Cd.Ref.reg{_} _ _ Tuple{+k, Tuple{er, Tuple{+hk8, Tuple{hlo, hhi}}}}:
      +slot = Nat.add(k, 8n)
      +hfk = N.fits.le(31n, slot, 15n, Li.le([k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.k{15n}, (hk8, Unit{}), {==}), {==})
      +hge6 = Li.le([k], [], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Unit{}, {==})
      +pr = Ce.same_above6.read(m0, m1, slot, hfk, hge6, sa6)
      (k, (er, (hk8,
        (Equal.trans(Maybe<&2, U32>, Me.Read(m1, 0, St.At(slot)), Me.Read(m0, 0, St.At(slot)), Some{xl},
           K.p2.fst({Me.Read(m1, 0, St.At(slot)) == Me.Read(m0, 0, St.At(slot)) : Maybe<&2, U32>}, {Me.Read(m1, 0, U32.add(St.At(slot), 1)) == Me.Read(m0, 0, U32.add(St.At(slot), 1)) : Maybe<&2, U32>}, pr), hlo),
         Equal.trans(Maybe<&2, U32>, Me.Read(m1, 0, U32.add(St.At(slot), 1)), Me.Read(m0, 0, U32.add(St.At(slot), 1)), Some{xh},
           K.p2.snd({Me.Read(m1, 0, St.At(slot)) == Me.Read(m0, 0, St.At(slot)) : Maybe<&2, U32>}, {Me.Read(m1, 0, U32.add(St.At(slot), 1)) == Me.Read(m0, 0, U32.add(St.At(slot), 1)) : Maybe<&2, U32>}, pr), hhi)))))
    case Cd.Ref.any{} _ _ _:
      Unit{}

def decode.new(+t: Nt.Cell, +len_es: Nat, +len_vals: Nat, +d_loc: Nat, +r: Cd.Out,
  +n: Re.Nums, +m0: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +ws1: List<&2, Lo.Low>, +pc: U32, +kc: U32, +fp: Nat,
  +elen: {len_vals == len_es : Nat},
  +s3: Bl.Same3(m0, m1), +lw: Lo.Lows(ws1, m1, m2),
  +hb: Bl.Block(Ex.Out.xs(Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(t, False{}, True{})}, d_loc, r)), n, m0, pc, kc)) ->
  S.Ins(m2, pc, U32.from_nat(fp), 49, 0, U32.from_nat(d_loc), Cd.Cell.asks(t), 0, Cd.Low8(len_vals), Re.Number(n, Cd.Ptr.high(t, False{}, True{}))):
  +rx = Cd.Const(Cd.Cell.asks(t), 0)
  +ry : Cd.Ref = Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(t, False{}, True{})}
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.new{}, rx, ry, 0, Cd.Word32.k{U32.from_nat(d_loc)}}
  +e_g = Equal.trans(List<&2, Cd.Instr>, Ex.Out.xs(Cd.Give(Ma.Op.new{}, rx, ry, d_loc, r)),
    Ex.Out.xs(Cd.Put(Ma.Op.new{}, rx, ry, d_loc, r)), Con{ins0, Ex.Out.xs(r)},
    Ex.out.xs.uses(Cd.Put(Ma.Op.new{}, rx, ry, d_loc, r), d_loc), Ex.out.xs.ins(r, ins0))
  +hb0 : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m0, pc, kc) = (%e_g : Bl.Block(_, n, m0, pc, kc); hb)
  +s3_02 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m0, 3), Bl.same3.low(ws1, m1, m2, lw), s3)
  +rmx : Ex.RefMatch(rx, n, m2, fp, Cd.Cell.asks(t), 0) =
    (Equal.sym(U32, Re.Number(n, Cd.Word32.k{Cd.Cell.asks(t)}), Cd.Cell.asks(t), Ex.number.k(n, Cd.Cell.asks(t))),
     Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, Ex.number.k(n, 0)))
  +rmy : Ex.RefMatch(ry, n, m2, fp, Cd.Low8(len_es), Re.Number(n, Cd.Ptr.high(t, False{}, True{}))) =
    (Equal.sym(U32, Re.Number(n, Cd.Word32.k{Cd.Low8(len_es)}), Cd.Low8(len_es), Ex.number.k(n, Cd.Low8(len_es))), {==})
  %Equal.sym(Nat, len_vals, len_es, elen) : S.Ins(m2, pc, U32.from_nat(fp), 49, 0, U32.from_nat(d_loc), Cd.Cell.asks(t), 0, Cd.Low8(_), Re.Number(n, Cd.Ptr.high(t, False{}, True{})))
  %Ex.number.k(n, U32.from_nat(d_loc)) : S.Ins(m2, pc, U32.from_nat(fp), 49, 0, _, Cd.Cell.asks(t), 0, Cd.Low8(len_es), Re.Number(n, Cd.Ptr.high(t, False{}, True{})))
  decode.ins.two(Ma.Op.new{}, rx, ry, Cd.Word32.k{U32.from_nat(d_loc)}, Ex.Out.xs(r), n, m2, pc, kc, fp,
    Cd.Cell.asks(t), 0, Cd.Low8(len_es), Re.Number(n, Cd.Ptr.high(t, False{}, True{})), Unit{}, Unit{}, Unit{}, rmx, rmy,
    Bl.block.same3(Con{ins0, Ex.Out.xs(r)}, n, m0, m2, pc, kc, s3_02, hb0))

def gnew.ok(+t: Nt.Cell, +len_es: Nat, +d_loc: Nat, +r: Cd.Out, +n: Re.Nums,
  hi: InstrWordsOk(Ex.Out.xs(Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(t, False{}, True{})}, d_loc, r)), n)) ->
  K.P2(Word32Ok(Cd.Ptr.high(t, False{}, True{}), n), InstrWordsOk(Ex.Out.xs(r), n)):
  +rx = Cd.Const(Cd.Cell.asks(t), 0)
  +ry : Cd.Ref = Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(t, False{}, True{})}
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.new{}, rx, ry, 0, Cd.Word32.k{U32.from_nat(d_loc)}}
  +p = instr_words_ok.ins(r, ins0, n, instr_words_ok.uses(Cd.Out.ins(r, ins0), d_loc, n, hi))
  +hio = K.p2.fst(InstrOk(ins0, n), InstrWordsOk(Ex.Out.xs(r), n), p)
  +hr = K.p2.snd(InstrOk(ins0, n), InstrWordsOk(Ex.Out.xs(r), n), p)
  +hry = K.p2.fst(RefWordsOk(ry, n), Word32Ok(Cd.Word32.k{U32.from_nat(d_loc)}, n), K.p2.snd(RefWordsOk(rx, n), K.P2(RefWordsOk(ry, n), Word32Ok(Cd.Word32.k{U32.from_nat(d_loc)}, n)), hio))
  (K.p2.snd(Word32Ok(Cd.Word32.k{Cd.Low8(len_es)}, n), Word32Ok(Cd.Ptr.high(t, False{}, True{}), n), hry), hr)

# 5d.1 Case 1: Q0 pair ([x, y])
def need.ok.cell.q0(+x: Nt.Exp, +y: Nt.Exp, +d_loc: Nat, +r: Cd.Out, +n: Re.Nums, +nv: Nat,
  +hb: Ln.Bools(Ex.Nums.ls(n)), +hvx: {Nt.Exp.is_valid(x, nv) == True{} : Bool}, +hvy: {Nt.Exp.is_valid(y, nv) == True{} : Bool},
  hi: InstrWordsOk(Ex.Out.xs(CellFieldsQ0(x, y, d_loc, Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, d_loc, r))), n)) ->
  K.P2(Ex.ExpOk(ScrubExp(x), n), K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n))):
  +u = Cd.Exp.next(x, False{}, d_loc)
  +rx = Cd.Exp.ref(x, False{}, d_loc)
  +ry = Cd.Exp.ref(y, True{}, u)
  +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, d_loc, r)
  +i_st : Cd.Instr = Cd.Instr{Ma.Op.store{}, Cd.Ref.reg{8}, rx, 0, Cd.Word32.k{0}}
  +r_st = Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, rx, 0n, gnew)
  +i_ce : Cd.Instr = Cd.Instr{Ma.Op.cell{}, ry, Cd.Ref.any{}, 0, Cd.Word32.k{1}}
  +r_ce = Cd.Put(Ma.Op.cell{}, ry, Cd.Ref.any{}, 1n, r_st)
  +r1 = Cd.Exp.need(y, True{}, u, r_ce)
  scrub.need.ok(K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n)), True{}, x, False{}, d_loc, r1, n, nv, hb, hvx, hi,
    hi1 =>
      +sy = scrub.need.ok(K.P2(RefWordsOk(rx, n), InstrWordsOk(Ex.Out.xs(r), n)), True{}, y, True{}, u, r_ce, n, nv, hb, hvy, hi1,
        hi2 =>
          +p_ce = instr_words_ok.ins(r_st, i_ce, n, hi2)
          +hry = K.p2.fst(RefWordsOk(ry, n), K.P2(RefWordsOk(Cd.Ref.any{}, n), Word32Ok(Cd.Word32.k{1}, n)), K.p2.fst(InstrOk(i_ce, n), InstrWordsOk(Ex.Out.xs(r_st), n), p_ce))
          +p_st = instr_words_ok.ins(gnew, i_st, n, K.p2.snd(InstrOk(i_ce, n), InstrWordsOk(Ex.Out.xs(r_st), n), p_ce))
          +hio_st = K.p2.fst(InstrOk(i_st, n), InstrWordsOk(Ex.Out.xs(gnew), n), p_st)
          +hrx = K.p2.fst(RefWordsOk(rx, n), Word32Ok(Cd.Word32.k{0}, n), K.p2.snd(RefWordsOk(Cd.Ref.reg{8}, n), K.P2(RefWordsOk(rx, n), Word32Ok(Cd.Word32.k{0}, n)), hio_st))
          +hi_r = K.p2.snd(Word32Ok(Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{}), n), InstrWordsOk(Ex.Out.xs(r), n),
            gnew.ok(Nt.Cell.pair{Bk.Quan.Q0{}}, 2n, d_loc, r, n, K.p2.snd(InstrOk(i_st, n), InstrWordsOk(Ex.Out.xs(gnew), n), p_st)))
          (hry, (hrx, hi_r)))
      +hoky = K.p2.fst(Ex.ExpOk(ScrubExp(y), n), K.P2(RefWordsOk(rx, n), InstrWordsOk(Ex.Out.xs(r), n)), sy)
      +rest = K.p2.snd(Ex.ExpOk(ScrubExp(y), n), K.P2(RefWordsOk(rx, n), InstrWordsOk(Ex.Out.xs(r), n)), sy)
      (K.p2.fst(RefWordsOk(rx, n), InstrWordsOk(Ex.Out.xs(r), n), rest), (hoky, K.p2.snd(RefWordsOk(rx, n), InstrWordsOk(Ex.Out.xs(r), n), rest))))

def reg8.ref_match(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>,
  +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  hi: Sp.Inv(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m)) ->
  Ex.RefMatch(Cd.Ref.reg{8}, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), Cd.Low8(h), U32.shrn(U32.from_nat(h), 29n)):
  (_, (_, ((((+lo8, (+hi8, (+hr8, h8))), _), _), _))) = hi
  +elo8 = wd.adr.lo(n, h, lo8, hi8, hr8)
  +ehi8 = Equal.trans(U32, hi8, Re.Number(n, Cd.Word32.k{U32.shrn(U32.from_nat(h), 29n)}), U32.shrn(U32.from_nat(h), 29n),
    K.p2.snd({lo8 == Re.Number(n, Cd.Word32.k{Cd.Low8(h)}) : U32}, {hi8 == Re.Number(n, Cd.Word32.k{U32.shrn(U32.from_nat(h), 29n)}) : U32},
      K.p2.snd(Re.Ok(n, Nt.Wd.adr{h}), K.P2({lo8 == Re.Number(n, Cd.Word32.k{Cd.Low8(h)}) : U32}, {hi8 == Re.Number(n, Cd.Word32.k{U32.shrn(U32.from_nat(h), 29n)}) : U32}), hr8)),
    Ex.number.k(n, U32.shrn(U32.from_nat(h), 29n)))
  +hh0 : W.Holds(m, 0, St.At(8n), Cd.Low8(h), U32.shrn(U32.from_nat(h), 29n)) =
    (%elo8 : W.Holds(m, 0, St.At(8n), _, U32.shrn(U32.from_nat(h), 29n)); %ehi8 : W.Holds(m, 0, St.At(8n), lo8, _); h8)
  (0n, ({==}, ({==}, hh0)))

def step.cell.q0.step2(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32,
  +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(x)), +s3_1: Bl.Same3(m, m1),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(2n, h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  +hfy: {Nt.Wd.is_flagged(wy) == True{} : Bool},
  +hut_x: Li.Le(Cd.Exp.next(x, False{}, List.length(&2, Nt.Wd, vs)), top),
  hrx: Re.Is(n, wx, xl, xh),
  +rmx1: Ex.RefMatch(Cd.Exp.ref(x, False{}, List.length(&2, Nt.Wd, vs)), n, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh),
  +rbx: Ex.RefBound(Cd.Exp.ref(x, False{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(x, False{}, List.length(&2, Nt.Wd, vs))),
  +nax: Ex.NotAny(Cd.Exp.ref(x, False{}, List.length(&2, Nt.Wd, vs))),
  +hlvx: {Cd.Ref.leaves(Cd.Exp.ref(x, False{}, List.length(&2, Nt.Wd, vs))) == True{} : Bool},
  +hsi1: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m1, most),
  ne: Ex.NeedRes(y, True{}, Cd.Exp.next(x, False{}, List.length(&2, Nt.Wd, vs)),
    Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, Cd.Exp.next(x, False{}, List.length(&2, Nt.Wd, vs))), Cd.Ref.any{}, 1n,
      Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, List.length(&2, Nt.Wd, vs)), 0n,
        Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, List.length(&2, Nt.Wd, vs), r))),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, wy, Ex.Exp.budget(y), Md.Steps(k1, c, most), m1, pc1, 4294967295, gs, xs, qs, most)) ->
  Step5(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top,
    Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
    Nt.Wds.snoc(vs, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, [wx, wy]), h, True{}}),
    cs, bank, r, c, m, 4294967295, gs, xs, qs, most):
  (+k2, (+m2, (+kc2, (+yl, (+yh, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (+hi2, (+hry, (+rmy2, (+rby, (+nay, (_, (_, (+hut_y, (+htr2, (+hb2, at2)))))))))))))))))))) = ne
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +u = Cd.Exp.next(x, False{}, t)
  +rx = Cd.Exp.ref(x, False{}, t)
  +ry = Cd.Exp.ref(y, True{}, u)
  +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, t, r)
  +r_st = Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, rx, 0n, gnew)
  +r_ce = Cd.Put(Ma.Op.cell{}, ry, Cd.Ref.any{}, 1n, r_st)
  +pc2 = Ex.JumpTarget(pc1, Cd.Out.count(Cd.Exp.need(y, True{}, u, r_ce)), Cd.Out.count(r_ce))
  +i_ce : Cd.Instr = Cd.Instr{Ma.Op.cell{}, ry, Cd.Ref.any{}, 0, Cd.Word32.k{1}}
  +i_st : Cd.Instr = Cd.Instr{Ma.Op.store{}, Cd.Ref.reg{8}, rx, 0, Cd.Word32.k{0}}
  +i_nw : Cd.Instr = Cd.Instr{Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, 0, Cd.Word32.k{U32.from_nat(t)}}
  +hb_ce : Bl.Block(Con{i_ce, Ex.Out.xs(r_st)}, n, m2, pc2, kc2) = (%Ex.out.xs.ins(r_st, i_ce) : Bl.Block(_, n, m2, pc2, kc2); hb2)
  +kc_st = U32.add(kc2, Bl.Mode.consts(Cd.Ref.mode(ry, U32.sub(kc2, pc2)), Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc2, pc2), Cd.Mode.size(Cd.Ref.mode(ry, U32.sub(kc2, pc2)))))))
  +hb_st0 = block.tail(Ma.Op.cell{}, ry, Cd.Ref.any{}, 0, Cd.Word32.k{1}, Ex.Out.xs(r_st), n, m2, pc2, kc2, hb_ce)
  +hb_st : Bl.Block(Con{i_st, Ex.Out.xs(gnew)}, n, m2, U32.add(pc2, 4), kc_st) = (%Ex.out.xs.ins(gnew, i_st) : Bl.Block(_, n, m2, U32.add(pc2, 4), kc_st); hb_st0)
  +kc_nw = U32.add(kc_st, Bl.Mode.consts(Cd.Ref.mode(Cd.Ref.reg{8}, U32.sub(kc_st, U32.add(pc2, 4))), Cd.Ref.mode(rx, U32.add(U32.sub(kc_st, U32.add(pc2, 4)), Cd.Mode.size(Cd.Ref.mode(Cd.Ref.reg{8}, U32.sub(kc_st, U32.add(pc2, 4))))))))
  +hb_nw0 = block.tail(Ma.Op.store{}, Cd.Ref.reg{8}, rx, 0, Cd.Word32.k{0}, Ex.Out.xs(gnew), n, m2, U32.add(pc2, 4), kc_st, hb_st)
  +e_nw = Equal.trans(List<&2, Cd.Instr>, Ex.Out.xs(gnew), Ex.Out.xs(Cd.Put(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, t, r)),
    Con{i_nw, Ex.Out.xs(r)}, Ex.out.xs.uses(Cd.Put(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, t, r), t), Ex.out.xs.ins(r, i_nw))
  +hb_nw1 : Bl.Block(Con{i_nw, Ex.Out.xs(r)}, n, m2, U32.add(U32.add(pc2, 4), 4), kc_nw) = (%e_nw : Bl.Block(_, n, m2, U32.add(U32.add(pc2, 4), 4), kc_nw); hb_nw0)
  +epc8 : {U32.add(U32.add(pc2, 4), 4) == U32.add(pc2, 8) : U32} =
    Gr.eq([], [pc2], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.k{4n}}}, Gr.G.n{Li.E.k{4n}}}, Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.k{8n}}}, {==})
  +epc12 : {U32.add(U32.add(pc2, 8), 4) == U32.add(pc2, 12) : U32} =
    Gr.eq([], [pc2], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.k{8n}}}, Gr.G.n{Li.E.k{4n}}}, Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.k{12n}}}, {==})
  +hb_nw : Bl.Block(Ex.Out.xs(gnew), n, m2, U32.add(pc2, 8), kc_nw) = (%epc8 : Bl.Block(Ex.Out.xs(gnew), n, m2, _, kc_nw); hb_nw0)
  +kc_r = U32.add(kc_nw, Bl.Mode.consts(Cd.Ref.mode(Cd.Const(16, 0), U32.sub(kc_nw, U32.add(pc2, 8))), Cd.Ref.mode(Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, U32.add(U32.sub(kc_nw, U32.add(pc2, 8)), Cd.Mode.size(Cd.Ref.mode(Cd.Const(16, 0), U32.sub(kc_nw, U32.add(pc2, 8))))))))
  +hb_r0 = block.tail(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, 0, Cd.Word32.k{U32.from_nat(t)}, Ex.Out.xs(r), n, m2, U32.add(pc2, 8), kc_nw, (%epc8 : Bl.Block(Con{i_nw, Ex.Out.xs(r)}, n, m2, _, kc_nw); hb_nw1))
  +hbr2 : Bl.Block(Ex.Out.xs(r), n, m2, U32.add(pc2, 12), kc_r) = (%epc12 : Bl.Block(Ex.Out.xs(r), n, m2, _, kc_r); hb_r0)
  +hsi2 = state_inv.of_exp(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, vs, cs, bank, m1, m2, most, sm2, hi2, hsi1)
  +hr2 = Ct.inv.room(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m2, hi2)
  +ht_gnew = K.p2.fst(Li.Le(1n+t, Ex.Out.top(gnew)), Li.Le(Ex.Out.top(r), Ex.Out.top(gnew)), out.top.give.ge(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, t, r))
  +er_top = Equal.trans(Nat, Ex.Out.top(r_ce), Ex.Out.top(r_st), Ex.Out.top(gnew), Ex.out.top.ins(r_st, i_ce), Ex.out.top.ins(gnew, i_st))
  +hvs_top : Li.Le(1n+t, top) = K.le.trans(1n+t, Ex.Out.top(gnew), top, ht_gnew, (%er_top : Li.Le(_, top); htr2))
  +rmx2 = Ex.ref.match.keep_below(rx, n, m1, m2, fp, u, xl, xh, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rbx, rmx1)
  +rbx_top = ref_bound.mono(rx, u, top, hut_x, rbx)
  +rby_top = ref_bound.mono(ry, Cd.Exp.next(y, True{}, u), top, hut_y, rby)
  +hcomp_y = Ex.compat.any.r(ry, n, m2, fp, yl, yh, rmy2)
  +hcomp_x = Ex.compat.leaves.l(Cd.Ref.reg{8}, rx, n, m2, fp, xl, xh, {==}, rmx2)
  +hreg8_2 = reg8.ref_match(n, top, two, ws, h, gs_rest, pg, U32.to_nat(most), Nil{}, vs, cs, bank, m2, hi2)
  +k12 = Nat.add(k1, k2)
  +s3_12 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
  +at2p : Aw.At(Md.Steps(k12, c, most), m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, 4294967295, gs, xs, qs) =
    (%Equal.sym(Md.Cfg, Md.Steps(k12, c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) : Aw.At(_, m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, 4294967295, gs, xs, qs); at2)
  step5.of_cells(Nat.add(Ex.Exp.budget(x), Ex.Exp.budget(y)), 6n, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)),
    n, top, ws, Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{h}, gs_rest}, Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
    vs, Nt.Wds.snoc(vs, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, [wx, wy]), h, True{}}),
    cs, bank, r, c, k12, m, m2, U32.add(pc2, 12), kc_r, 4294967295, gs, xs, qs, most,
    Li.le([Ex.Exp.budget(x), Ex.Exp.budget(y)], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{6n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{6n}}}, Unit{}, {==}),
    Ct.le.add(k1, Ex.Exp.budget(x), k2, Ex.Exp.budget(y), hk1, hk2), s3_12, mem.get.put.gt1([wx, wy], ws, h, hgt1),
    state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), hsi2, hbr2,
    Ce.cell.q0.step(n, top, two, ws, h, gs_rest, pg, U32.to_nat(most), Nil{}, vs, cs, bank,
      wx, xl, xh, wy, InsE(ry, Cd.Ref.any{}, pc2, kc2), yl, yh, InsW0(Ma.Op.cell{}, ry, pc2, kc2), InsW1(ry, pc2, kc2), 0,
      Md.Steps(k12, c, most), m2, pc2, gs, xs, qs, most,
      state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2),
      hvs_top, hsp, hgt1, hlen, state_inv.ws_fits31(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2),
      hfy, hrx, hry, state_inv.inv5(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), at2p,
      +m3 => +ws3 => +lw =>
        (%Ex.number.k(n, 1) : S.Ins(m3, pc2, U32.from_nat(fp), 59, InsE(ry, Cd.Ref.any{}, pc2, kc2), _, yl, yh, InsW0(Ma.Op.cell{}, ry, pc2, kc2), InsW1(ry, pc2, kc2));
         decode.ins.one(Ma.Op.cell{}, ry, Cd.Word32.k{1}, Ex.Out.xs(r_st), n, m3, pc2, kc2, fp, yl, yh, nay, hcomp_y,
           Ex.ref.match.low(ry, n, ws3, m2, m3, sp, top, bank, yl, yh, lw, hr2, hsp, rby_top, rmy2),
           Bl.block.same3(Con{i_ce, Ex.Out.xs(r_st)}, n, m2, m3, pc2, kc2, Bl.same3.low(ws3, m2, m3, lw), hb_ce))),
      +m3 => +s3_23 => +sa6_23 => +ws3 => +m4 => +lw =>
        +sa6_24 = Ce.same_above6.trans(m2, m3, m4, sa6_23, Ce.same_above6.low(ws3, m3, m4, lw))
        +s3_24 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m4, 3), Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Bl.same3.low(ws3, m3, m4, lw), s3_23)
        (%ins_e.reg_leaves(8, rx, U32.add(pc2, 4), kc_st, hlvx) : S.Ins(m4, U32.add(pc2, 4), U32.from_nat(fp), 55, _, 0, Cd.Low8(h), U32.shrn(U32.from_nat(h), 29n), xl, xh);
         %Ex.number.k(n, 0) : S.Ins(m4, U32.add(pc2, 4), U32.from_nat(fp), 55, InsE(Cd.Ref.reg{8}, rx, U32.add(pc2, 4), kc_st), _, Cd.Low8(h), U32.shrn(U32.from_nat(h), 29n), xl, xh);
         decode.ins.two(Ma.Op.store{}, Cd.Ref.reg{8}, rx, Cd.Word32.k{0}, Ex.Out.xs(gnew), n, m4, U32.add(pc2, 4), kc_st, fp,
           Cd.Low8(h), U32.shrn(U32.from_nat(h), 29n), xl, xh, Unit{}, nax, hcomp_x,
           ref.match.same_above6(Cd.Ref.reg{8}, n, m2, m4, sp, top, bank, Cd.Low8(h), U32.shrn(U32.from_nat(h), 29n), {==}, hr2, hsp, Unit{}, sa6_24, hreg8_2),
           ref.match.same_above6(rx, n, m2, m4, sp, top, bank, xl, xh, hlvx, hr2, hsp, rbx_top, sa6_24, rmx2),
           Bl.block.same3(Con{i_st, Ex.Out.xs(gnew)}, n, m2, m4, U32.add(pc2, 4), kc_st, s3_24, hb_st))),
      +m3 => +s3_23 => +ws3 => +m4 => +lw =>
        decode.new(Nt.Cell.pair{Bk.Quan.Q0{}}, 2n, 2n, t, r, n, m2, m3, m4, ws3, U32.add(pc2, 8), kc_nw, fp, {==}, s3_23, lw, hb_nw)))

def step.cell.q0.step1(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvy: {Nt.Exp.is_valid(y, nv) == True{} : Bool}, +hoky: Ex.ExpOk(ScrubExp(y), n),
  +evy: {Nt.Exp.run(y, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg) == Some{wy} : Maybe<&2, Nt.Wd>},
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(2n, h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  +hfy: {Nt.Wd.is_flagged(wy) == True{} : Bool},
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m, most),
  nx: Ex.NeedRes(x, False{}, List.length(&2, Nt.Wd, vs),
    Cd.Exp.need(y, True{}, Cd.Exp.next(x, False{}, List.length(&2, Nt.Wd, vs)),
      Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, Cd.Exp.next(x, False{}, List.length(&2, Nt.Wd, vs))), Cd.Ref.any{}, 1n,
        Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, List.length(&2, Nt.Wd, vs)), 0n,
          Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, List.length(&2, Nt.Wd, vs), r)))),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, wx, Ex.Exp.budget(x), c, m, pc, 4294967295, gs, xs, qs, most)) ->
  Step5(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top,
    Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
    Nt.Wds.snoc(vs, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, [wx, wy]), h, True{}}),
    cs, bank, r, c, m, 4294967295, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (hrx, (rmx1, (+rbx, (+nax, (+hlvx, (+htu, (+hut_x, (+htr1, (+hb1, at1)))))))))))))))))))) = nx
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +u = Cd.Exp.next(x, False{}, t)
  +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, t, r)
  +r_ce = Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, t), 0n, gnew))
  +r1 = Cd.Exp.need(y, True{}, u, r_ce)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, False{}, t, r1)), Cd.Out.count(r1))
  +hsi1 = state_inv.of_exp(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  step.cell.q0.step2(n, top, ws, h, gs_rest, pg, vs, cs, bank, x, y, wx, wy, xl, xh, r, c, k1, m, m1, pc1, gs, xs, qs, most,
    hk1, s3_1, hsp, hgt1, hlen, hfy, hut_x, hrx, rmx1, rbx, nax, hlvx, hsi1,
    exp.need.of_code(y, True{}, u, r_ce, n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wy,
      Md.Steps(k1, c, most), m1, pc1, kc1, 4294967295, gs, xs, qs, most, nv,
      state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1),
      htu, hut_x, htr1, hsp, hbool, hu, hvy, hoky, evy, hi1, hb1, at1))

def step.cell.q0(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(CellFieldsQ0(x, y, List.length(&2, Nt.Wd, vs), Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, List.length(&2, Nt.Wd, vs), r))), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvx: {Nt.Exp.is_valid(x, nv) == True{} : Bool}, +hvy: {Nt.Exp.is_valid(y, nv) == True{} : Bool},
  +evx: {Nt.Exp.run(x, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg) == Some{wx} : Maybe<&2, Nt.Wd>},
  +evy: {Nt.Exp.run(y, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg) == Some{wy} : Maybe<&2, Nt.Wd>},
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(2n, h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  +hfy: {Nt.Wd.is_flagged(wy) == True{} : Bool},
  +hiw: InstrWordsOk(Ex.Out.xs(CellFieldsQ0(x, y, List.length(&2, Nt.Wd, vs), Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, List.length(&2, Nt.Wd, vs), r))), n),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(CellFieldsQ0(x, y, List.length(&2, Nt.Wd, vs), Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, List.length(&2, Nt.Wd, vs), r))), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs)) ->
  K.P2(InstrWordsOk(Ex.Out.xs(r), n),
    Step5(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top,
      Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
      Nt.Wds.snoc(vs, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, [wx, wy]), h, True{}}),
      cs, bank, r, c, m, 4294967295, gs, xs, qs, most)):
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +u = Cd.Exp.next(x, False{}, t)
  +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, t, r)
  +r1 = Cd.Exp.need(y, True{}, u, Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, t), 0n, gnew)))
  +sc = need.ok.cell.q0(x, y, t, r, n, nv, hbool, hvx, hvy, hiw)
  +hokx = K.p2.fst(Ex.ExpOk(ScrubExp(x), n), K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n)), sc)
  +sc1 = K.p2.snd(Ex.ExpOk(ScrubExp(x), n), K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n)), sc)
  +hoky = K.p2.fst(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n), sc1)
  +hiw_r = K.p2.snd(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(r), n), sc1)
  (hiw_r,
   step.cell.q0.step1(n, top, ws, h, gs_rest, pg, vs, cs, bank, x, y, wx, wy, r, c, m, pc, gs, xs, qs, most, nv,
     hsp, hbool, hu, hvy, hoky, evy, hgt1, hlen, hfy, hsi,
     exp.need.of_code(x, False{}, t, r1, n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wx, c, m, pc, kc, 4294967295, gs, xs, qs, most, nv,
       state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi),
       K.le.refl(t), hvs_top, htop_o, hsp, hbool, hu, hvx, hokx, evx,
       state_inv.inv(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb, at)))

# 5d.2 Case 2: non-Q0 2-field ([x, y])
def step.cell.two.step2(+ct: Nt.Cell, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +xl: U32, +xh: U32,
  +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, Ex.Exp.budget(x)), +s3_1: Bl.Same3(m, m1),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(2n, h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  hheld: Re.Held(n, ct), +hnot_q0: {Ce.Cell.not_q0(ct) == True{} : Bool},
  +hfl: Ce.FieldsFlagged(Cd.Cell.asks(ct), [wx, wy]),
  +hut_x: Li.Le(Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs)), top),
  +hrx : Re.Is(n, wx, xl, xh),
  +rmx1: Ex.RefMatch(Cd.Exp.ref(x, True{}, List.length(&2, Nt.Wd, vs)), n, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh),
  +rbx: Ex.RefBound(Cd.Exp.ref(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs))),
  +nax: Ex.NotAny(Cd.Exp.ref(x, True{}, List.length(&2, Nt.Wd, vs))),
  +hsi1: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m1, most),
  ne: Ex.NeedRes(y, Cd.Exp.ok2(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs)),
    Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs))), 0n,
      Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, List.length(&2, Nt.Wd, vs), r)),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, wy, Ex.Exp.budget(y), Md.Steps(k1, c, most), m1, pc1, 4294967295, gs, xs, qs, most)) ->
  Step5(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top,
    Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
    Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, [wx, wy]), h, True{}}),
    cs, bank, r, c, m, 4294967295, gs, xs, qs, most):
  (+k2, (+m2, (+kc2, (+yl, (+yh, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (+hi2, (+hry, (+rmy2, (+rby, (+nay, (+hlvy, (_, (+hut_y, (+htr2, (+hb2, at2)))))))))))))))))))) = ne
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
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
  +hb_nw = block.tail(Ma.Op.cell_two{}, rx, ry, 0, Cd.Word32.k{0}, Ex.Out.xs(gnew), n, m2, pc2, kc2, hb_c2)
  +e_nw = Equal.trans(List<&2, Cd.Instr>, Ex.Out.xs(gnew), Ex.Out.xs(Cd.Put(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)),
    Con{i_nw, Ex.Out.xs(r)}, Ex.out.xs.uses(Cd.Put(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r), t), Ex.out.xs.ins(r, i_nw))
  +kc_r = U32.add(kc_nw, Bl.Mode.consts(Cd.Ref.mode(Cd.Const(Cd.Cell.asks(ct), 0), U32.sub(kc_nw, U32.add(pc2, 4))), Cd.Ref.mode(Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, U32.add(U32.sub(kc_nw, U32.add(pc2, 4)), Cd.Mode.size(Cd.Ref.mode(Cd.Const(Cd.Cell.asks(ct), 0), U32.sub(kc_nw, U32.add(pc2, 4))))))))
  +hbr2 = block.tail(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, 0, Cd.Word32.k{U32.from_nat(t)}, Ex.Out.xs(r), n, m2, U32.add(pc2, 4), kc_nw, (%e_nw : Bl.Block(_, n, m2, U32.add(pc2, 4), kc_nw); hb_nw))
  +hsi2 = state_inv.of_exp(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, vs, cs, bank, m1, m2, most, sm2, hi2, hsi1)
  +hr2 = Ct.inv.room(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m2, hi2)
  +ht_gnew = K.p2.fst(Li.Le(1n+t, Ex.Out.top(gnew)), Li.Le(Ex.Out.top(r), Ex.Out.top(gnew)), out.top.give.ge(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r))
  +hvs_top : Li.Le(1n+t, top) = K.le.trans(1n+t, Ex.Out.top(gnew), top, ht_gnew, (%Ex.out.top.ins(gnew, i_c2) : Li.Le(_, top); htr2))
  +rmx2 = Ex.ref.match.keep_below(rx, n, m1, m2, fp, u, xl, xh, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rbx, rmx1)
  +rbx_top = ref_bound.mono(rx, u, top, hut_x, rbx)
  +rby_top = ref_bound.mono(ry, Cd.Exp.next(y, ok2, u), top, hut_y, rby)
  +hcomp = Ex.compat.ok2(ok2, rx, ry, n, m2, fp, xl, xh, yl, yh, {==}, hlvy, rmx2, rmy2)
  +k12 = Nat.add(k1, k2)
  +s3_12 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
  +at2p : Aw.At(Md.Steps(k12, c, most), m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, 4294967295, gs, xs, qs) =
    (%Equal.sym(Md.Cfg, Md.Steps(k12, c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) : Aw.At(_, m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, 4294967295, gs, xs, qs); at2)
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
  +st_c2 = Ce.cell.step.drop(n, top, two, Nt.State{Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}}, vs, cs, bank,
    Md.Steps(k12, c, most), m2, U32.add(pc2, 4), U32.and(4294967295, U32.and(xh, yh)), gs, xs, qs, most,
    {N.fits(31n, List.length(&2, Nt.Wd, Nt.Mem.put([wx, wy], ws, h))) == True{} : Bool},
    Ce.cell_two.step(n, top, two, ws, h, gs_rest, pg, U32.to_nat(most), Nil{}, vs, cs, bank, 0n, wx, InsE(rx, ry, pc2, kc2), xl, xh, wy, yl, yh,
      Md.Steps(k12, c, most), m2, pc2, 4294967295, gs, xs, qs, most,
      state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2),
      hvs_le, hsp, htop, hge2, hlen_q, state_inv.ws_fits31(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2),
      hrx, hry, state_inv.inv5(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), at2p,
      +m3 => +ws3 => +lw =>
        (%Ex.number.k(n, 0) : S.Ins(m3, pc2, U32.from_nat(fp), 60, InsE(rx, ry, pc2, kc2), _, xl, xh, yl, yh);
         decode.ins.two(Ma.Op.cell_two{}, rx, ry, Cd.Word32.k{0}, Ex.Out.xs(gnew), n, m3, pc2, kc2, fp, xl, xh, yl, yh, nax, nay, hcomp,
           Ex.ref.match.low(rx, n, ws3, m2, m3, sp, top, bank, xl, xh, lw, hr2, hsp, rbx_top, rmx2),
           Ex.ref.match.low(ry, n, ws3, m2, m3, sp, top, bank, yl, yh, lw, hr2, hsp, rby_top, rmy2),
           Bl.block.same3(Con{i_c2, Ex.Out.xs(gnew)}, n, m2, m3, pc2, kc2, Bl.same3.low(ws3, m2, m3, lw), hb_c2)))))
  step5.of_cells(Nat.add(Ex.Exp.budget(x), Ex.Exp.budget(y)), 4n, Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)),
    n, top, ws, Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{h}, gs_rest}, Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
    vs, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, [wx, wy]), h, True{}}),
    cs, bank, r, c, k12, m, m2, U32.add(U32.add(pc2, 4), 4), kc_r, 4294967295, gs, xs, qs, most,
    Li.le([Ex.Exp.budget(x), Ex.Exp.budget(y)], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{4n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{6n}}}, Unit{}, {==}),
    Ct.le.add(k1, Ex.Exp.budget(x), k2, Ex.Exp.budget(y), hk1, hk2), s3_12, mem.get.put.gt1([wx, wy], ws, h, hgt1),
    state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2), hsi2, hbr2,
    Ce.cell.general.step.of(ct, [wx, wy], n, top, two, ws, h, gs_rest, pg, U32.to_nat(most), Nil{}, vs, cs, bank, 0,
      Md.Steps(k12, c, most), m2, pc2, gs, xs, qs, most,
      state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m2, most, hsi2),
      hvs_top, hsp, hlen_q, hheld, hnot_q0, (U32.and(4294967295, U32.and(xh, yh)), (hacc12, st_c2)),
      +m3 => +s3_23 => +ws3 => +m4 => +lw =>
        decode.new(ct, 2n, 2n, t, r, n, m2, m3, m4, ws3, U32.add(pc2, 4), kc_nw, fp, {==}, s3_23, lw, hb_nw)))

def step.cell.two.step1(+ct: Nt.Cell, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvy: {Nt.Exp.is_valid(y, nv) == True{} : Bool}, +hoky: Ex.ExpOk(ScrubExp(y), n),
  +evy: {Nt.Exp.run(y, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg) == Some{wy} : Maybe<&2, Nt.Wd>},
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(2n, h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  hheld: Re.Held(n, ct), +hnot_q0: {Ce.Cell.not_q0(ct) == True{} : Bool},
  +hfl: Ce.FieldsFlagged(Cd.Cell.asks(ct), [wx, wy]),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m, most),
  nx: Ex.NeedRes(x, True{}, List.length(&2, Nt.Wd, vs),
    Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs)),
      Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, List.length(&2, Nt.Wd, vs)), Cd.Exp.next(x, True{}, List.length(&2, Nt.Wd, vs))), 0n,
        Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, List.length(&2, Nt.Wd, vs), r))),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, wx, Ex.Exp.budget(x), c, m, pc, 4294967295, gs, xs, qs, most)) ->
  Step5(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top,
    Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
    Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, [wx, wy]), h, True{}}),
    cs, bank, r, c, m, 4294967295, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (_, (_, (+hi1, (hrx, (rmx1, (+rbx, (+nax, (_, (+htu, (+hut_x, (+htr1, (+hb1, at1)))))))))))))))))))) = nx
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
  +r_c2 = Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok2, u), 0n, gnew)
  +r1 = Cd.Exp.need(y, ok2, u, r_c2)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, True{}, t, r1)), Cd.Out.count(r1))
  +hsi1 = state_inv.of_exp(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  step.cell.two.step2(ct, n, top, ws, h, gs_rest, pg, vs, cs, bank, x, y, wx, wy, xl, xh, r, c, k1, m, m1, pc1, gs, xs, qs, most,
    hk1, s3_1, hsp, hgt1, hlen, hheld, hnot_q0, hfl, hut_x, hrx, rmx1, rbx, nax, hsi1,
    exp.need.of_code(y, ok2, u, r_c2, n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wy,
      Md.Steps(k1, c, most), m1, pc1, kc1, 4294967295, gs, xs, qs, most, nv,
      state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1),
      htu, hut_x, htr1, hsp, hbool, hu, hvy, hoky, evy, hi1, hb1, at1))

def step.cell.two(+ct: Nt.Cell, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd, +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(CellFieldsTwo(x, y, List.length(&2, Nt.Wd, vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, List.length(&2, Nt.Wd, vs), r))), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvx: {Nt.Exp.is_valid(x, nv) == True{} : Bool}, +hvy: {Nt.Exp.is_valid(y, nv) == True{} : Bool},
  +evx: {Nt.Exp.run(x, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg) == Some{wx} : Maybe<&2, Nt.Wd>},
  +evy: {Nt.Exp.run(y, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg) == Some{wy} : Maybe<&2, Nt.Wd>},
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(2n, h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  +hnot_q0: {Ce.Cell.not_q0(ct) == True{} : Bool},
  +hfits: {Nt.Cell.fits(ct, 2n, [wx, wy]) == True{} : Bool},
  +hiw: InstrWordsOk(Ex.Out.xs(CellFieldsTwo(x, y, List.length(&2, Nt.Wd, vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, List.length(&2, Nt.Wd, vs), r))), n),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(CellFieldsTwo(x, y, List.length(&2, Nt.Wd, vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, List.length(&2, Nt.Wd, vs), r))), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs)) ->
  K.P2(InstrWordsOk(Ex.Out.xs(r), n),
    Step5(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top,
      Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
      Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, [wx, wy]), h, True{}}),
      cs, bank, r, c, m, 4294967295, gs, xs, qs, most)):
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +u = Cd.Exp.next(x, True{}, t)
  +ok2 = Cd.Exp.ok2(x, True{}, t)
  +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
  +r1 = Cd.Exp.need(y, ok2, u, Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok2, u), 0n, gnew))
  +sc = need.ok.two(x, True{}, t, y, ok2, u, Ma.Op.cell_two{}, 0, Cd.Word32.k{0}, gnew, n, nv, hbool, hvx, hvy, hiw)
  +hokx = K.p2.fst(Ex.ExpOk(ScrubExp(x), n), K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(gnew), n)), sc)
  +sc1 = K.p2.snd(Ex.ExpOk(ScrubExp(x), n), K.P2(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(gnew), n)), sc)
  +hoky = K.p2.fst(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(gnew), n), sc1)
  +hiw_gn = K.p2.snd(Ex.ExpOk(ScrubExp(y), n), InstrWordsOk(Ex.Out.xs(gnew), n), sc1)
  +gn_ok = gnew.ok(ct, 2n, t, r, n, hiw_gn)
  +hwk = K.p2.fst(Word32Ok(Cd.Ptr.high(ct, False{}, True{}), n), InstrWordsOk(Ex.Out.xs(r), n), gn_ok)
  +hiw_r = K.p2.snd(Word32Ok(Cd.Ptr.high(ct, False{}, True{}), n), InstrWordsOk(Ex.Out.xs(r), n), gn_ok)
  +hheld = cell.fits.held(ct, [wx, wy], n, hwk, hfits)
  +hfl = cell.fits.flagged(ct, [wx, wy], hnot_q0, hfits)
  (hiw_r,
   step.cell.two.step1(ct, n, top, ws, h, gs_rest, pg, vs, cs, bank, x, y, wx, wy, r, c, m, pc, gs, xs, qs, most, nv,
     hsp, hbool, hu, hvy, hoky, evy, hgt1, hlen, hheld, hnot_q0, hfl, hsi,
     exp.need.of_code(x, True{}, t, r1, n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}, vs, cs, bank, wx, c, m, pc, kc, 4294967295, gs, xs, qs, most, nv,
       state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi),
       K.le.refl(t), hvs_top, htop_o, hsp, hbool, hu, hvx, hokx, evx,
       state_inv.inv(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb, at)))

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
                  K.P2({Cd.Ref.leaves(re) == True{} : Bool},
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
      +u = Cd.Exp.next(x, False{}, t_loc)
      +v = Cd.Exp.next(y, False{}, u)
      +rx = Cd.Exp.ref(x, False{}, t_loc)
      +ry = Cd.Exp.ref(y, False{}, u)
      +rf = Cd.Fields.put(rest, 2n+i, v, r)
      +ins0 : Cd.Instr = Cd.Instr{Ma.Op.cell_two{}, rx, ry, 0, Cd.Word32.k{U32.from_nat(i)}}
      +p = instr_words_ok.ins(rf, ins0, n, h0)
      +hio = K.p2.fst(InstrOk(ins0, n), InstrWordsOk(Ex.Out.xs(rf), n), p)
      +hrx = K.p2.fst(RefWordsOk(rx, n), K.P2(RefWordsOk(ry, n), Word32Ok(Cd.Word32.k{U32.from_nat(i)}, n)), hio)
      +hry = K.p2.fst(RefWordsOk(ry, n), Word32Ok(Cd.Word32.k{U32.from_nat(i)}, n), K.p2.snd(RefWordsOk(rx, n), K.P2(RefWordsOk(ry, n), Word32Ok(Cd.Word32.k{U32.from_nat(i)}, n)), hio))
      +pr = fields.put.ok(rest, 2n+i, v, r, n, K.p2.snd(InstrOk(ins0, n), InstrWordsOk(Ex.Out.xs(rf), n), p))
      ((hrx, (hry, K.p2.fst(FieldsRefsOk(rest, v, n), InstrWordsOk(Ex.Out.xs(r), n), pr))),
       K.p2.snd(FieldsRefsOk(rest, v, n), InstrWordsOk(Ex.Out.xs(r), n), pr))

def exps.need.ok(es: List<&2, Nt.Exp>, +t_loc: Nat, +r: Cd.Out, +n: Re.Nums, +nv: Nat,
  +hb: Ln.Bools(Ex.Nums.ls(n)), +hv: {Nt.Exp.all_valid(es, nv) == True{} : Bool},
  hi: InstrWordsOk(Ex.Out.xs(Cd.Exps.need(es, t_loc, r)), n),
  -R: Data,
  f: InstrWordsOk(Ex.Out.xs(r), n) -> K.P2(FieldsRefsOk(es, t_loc, n), R)) ->
  K.P2(ExpsOk(es, n), R):
  match es hv hi f:
    case Nil{} _ h0 f0:
      (Unit{}, K.p2.snd(Unit, R, f0(h0)))
    case Con{+e, +rest} hv0 h0 f0:
      +hve = K.and.l(Nt.Exp.is_valid(e, nv), Nt.Exp.all_valid(rest, nv), hv0)
      +hvr = K.and.r(Nt.Exp.is_valid(e, nv), Nt.Exp.all_valid(rest, nv), hv0)
      +u = Cd.Exp.next(e, False{}, t_loc)
      +re = Cd.Exp.ref(e, False{}, t_loc)
      +r1 = Cd.Exps.need(rest, u, r)
      +sc = scrub.need.ok(K.P2(ExpsOk(rest, n), R), True{}, e, False{}, t_loc, r1, n, nv, hb, hve, h0,
        hi1 =>
          +sr = exps.need.ok(rest, u, r, n, nv, hb, hvr, hi1, K.P2(RefWordsOk(re, n), R),
            hi2 =>
              +pf = f0(hi2)
              +hfr = K.p2.fst(FieldsRefsOk(Con{e, rest}, t_loc, n), R, pf)
              (K.p2.snd(RefWordsOk(re, n), FieldsRefsOk(rest, u, n), hfr),
               (K.p2.fst(RefWordsOk(re, n), FieldsRefsOk(rest, u, n), hfr), K.p2.snd(FieldsRefsOk(Con{e, rest}, t_loc, n), R, pf))))
          +hrest = K.p2.fst(ExpsOk(rest, n), K.P2(RefWordsOk(re, n), R), sr)
          +rpair = K.p2.snd(ExpsOk(rest, n), K.P2(RefWordsOk(re, n), R), sr)
          (K.p2.fst(RefWordsOk(re, n), R, rpair), (hrest, K.p2.snd(RefWordsOk(re, n), R, rpair))))
      +hoke = K.p2.fst(Ex.ExpOk(ScrubExp(e), n), K.P2(ExpsOk(rest, n), R), sc)
      +rr = K.p2.snd(Ex.ExpOk(ScrubExp(e), n), K.P2(ExpsOk(rest, n), R), sc)
      ((hoke, K.p2.fst(ExpsOk(rest, n), R, rr)), K.p2.snd(ExpsOk(rest, n), R, rr))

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
                      Aw.At(Md.Steps(k, c, most), m2, pc_end, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs))))))))))>>>

def exps.need.all.join(+e: Nt.Exp, +er: List<&2, Nt.Exp>, +w: Nt.Wd, +wr: List<&2, Nt.Wd>,
  +t_loc: Nat, +r: Cd.Out, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +pc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +xl: U32, +xh: U32, +hk1: L.Le(k1, Ex.Exp.budget(e)), +s3_1: Bl.Same3(m, m1),
  +sm1: Ex.SameMem(List.length(&2, Fr.Saved, cs), top, bank, m, m1), +sr1: Ex.SameRegs(m, m1),
  +kb1: Ex.KeepBelow(t_loc, m, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  +htu: Li.Le(t_loc, Cd.Exp.next(e, False{}, t_loc)), +hut: Li.Le(Cd.Exp.next(e, False{}, t_loc), top),
  +epc1: {pc1 == Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, False{}, t_loc, Cd.Exps.need(er, Cd.Exp.next(e, False{}, t_loc), r))), Cd.Out.count(Cd.Exps.need(er, Cd.Exp.next(e, False{}, t_loc), r))) : U32},
  rw: Re.Is(n, w, xl, xh),
  rmx1: Ex.RefMatch(Cd.Exp.ref(e, False{}, t_loc), n, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh),
  +rbx: Ex.RefBound(Cd.Exp.ref(e, False{}, t_loc), Cd.Exp.next(e, False{}, t_loc)),
  +nax: Ex.NotAny(Cd.Exp.ref(e, False{}, t_loc)), +hlvx: {Cd.Ref.leaves(Cd.Exp.ref(e, False{}, t_loc)) == True{} : Bool},
  res2: ExpsNeedRes(er, wr, Cd.Exp.next(e, False{}, t_loc), r, n, top, ws, gs_r, pg, vs, cs, bank, Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most)) ->
  ExpsNeedRes(Con{e, er}, Con{w, wr}, t_loc, r, n, top, ws, gs_r, pg, vs, cs, bank, c, m, pc, acc, gs, xs, qs, most):
  (+k2, (+m2, (+kc2, (+hk2, (+s3_2, (+sm2, (+sr2, (+kb2, (hsi2, (htr2, (hro2, (hb2, at2)))))))))))) = res2
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +u = Cd.Exp.next(e, False{}, t_loc)
  +r1 = Cd.Exps.need(er, u, r)
  +pc_end = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, False{}, t_loc, r1)), Cd.Out.count(r))
  +epc_end : {Ex.JumpTarget(pc1, Cd.Out.count(r1), Cd.Out.count(r)) == pc_end : U32} =
    Equal.trans(U32, Ex.JumpTarget(pc1, Cd.Out.count(r1), Cd.Out.count(r)),
      Ex.JumpTarget(Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, False{}, t_loc, r1)), Cd.Out.count(r1)), Cd.Out.count(r1), Cd.Out.count(r)),
      pc_end,
      Equal.cong(U32, U32, p0 => Ex.JumpTarget(p0, Cd.Out.count(r1), Cd.Out.count(r)), pc1, Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, False{}, t_loc, r1)), Cd.Out.count(r1)), epc1),
      Ex.jump.trans(pc, Cd.Out.count(Cd.Exp.need(e, False{}, t_loc, r1)), Cd.Out.count(r1), Cd.Out.count(r)))
  +rmx2 = Ex.ref.match.keep_below(Cd.Exp.ref(e, False{}, t_loc), n, m1, m2, fp, u, xl, xh, Ex.same_mem.s1(sp, top, bank, m1, m2, sm2), sr2, kb2, rbx, rmx1)
  (Nat.add(k1, k2), (m2, (kc2,
    (Ct.le.add(k1, Ex.Exp.budget(e), k2, ExpsNeedBudget(er), hk1, hk2),
     (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
      (Ex.same_mem.trans(sp, top, bank, m, m1, m2, sm1, sm2),
       (Ex.same_regs.trans(m, m1, m2, sr1, sr2),
        (Ex.keep.below.trans(t_loc, m, m1, m2, fp, kb1, Ex.keep.below.mono(t_loc, u, m1, m2, fp, htu, kb2)),
         (hsi2,
          (htr2,
           ((xl, (xh, (rw, (rmx2, (rbx, (hut, (nax, (hlvx, hro2)))))))),
            ((%epc_end : Bl.Block(Ex.Out.xs(r), n, m2, _, kc2); hb2),
             (%epc_end : Aw.At(Md.Steps(Nat.add(k1, k2), c, most), m2, _, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs);
              %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
                Aw.At(_, m2, Ex.JumpTarget(pc1, Cd.Out.count(r1), Cd.Out.count(r)), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs);
              at2)))))))))))))

def exps.need.all.step(+e: Nt.Exp, +er: List<&2, Nt.Exp>, +w: Nt.Wd, +wr: List<&2, Nt.Wd>,
  +t_loc: Nat, +r: Cd.Out, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  ne: Ex.NeedRes(e, False{}, t_loc, Cd.Exps.need(er, Cd.Exp.next(e, False{}, t_loc), r),
    n, top, U32.from_nat(Nat.double(top)), Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, w, Ex.Exp.budget(e), c, m, pc, acc, gs, xs, qs, most),
  go: @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    Li.Le(t_loc, Cd.Exp.next(e, False{}, t_loc)) -> Li.Le(Cd.Exp.next(e, False{}, t_loc), top) ->
    Li.Le(Ex.Out.top(Cd.Exps.need(er, Cd.Exp.next(e, False{}, t_loc), r)), top) ->
    StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m1, most) ->
    Bl.Block(Ex.Out.xs(Cd.Exps.need(er, Cd.Exp.next(e, False{}, t_loc), r)), n, m1, pc1, kc1) ->
    Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs) ->
    ExpsNeedRes(er, wr, Cd.Exp.next(e, False{}, t_loc), r, n, top, ws, gs_r, pg, vs, cs, bank, Md.Steps(k1, c, most), m1, pc1, acc, gs, xs, qs, most)) ->
  ExpsNeedRes(Con{e, er}, Con{w, wr}, t_loc, r, n, top, ws, gs_r, pg, vs, cs, bank, c, m, pc, acc, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+xl, (+xh, (+hk1, (+s3_1, (+sm1, (+sr1, (+kb1, (+hi1, (rw, (rmx1, (+rbx, (+nax, (+hlvx, (+htu, (+hut, (+htr1, (+hb1, at1)))))))))))))))))))) = ne
  +two = U32.from_nat(Nat.double(top))
  +u = Cd.Exp.next(e, False{}, t_loc)
  +r1 = Cd.Exps.need(er, u, r)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, False{}, t_loc, r1)), Cd.Out.count(r1))
  +hsi1 = state_inv.of_exp(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, vs, cs, bank, m, m1, most, sm1, hi1, hsi)
  exps.need.all.join(e, er, w, wr, t_loc, r, n, top, ws, gs_r, pg, vs, cs, bank, c, k1, m, m1, pc, pc1, acc, gs, xs, qs, most,
    xl, xh, hk1, s3_1, sm1, sr1, kb1, htu, hut, {==}, rw, rmx1, rbx, nax, hlvx,
    go(k1)(m1)(pc1)(kc1)(htu)(hut)(htr1)(hsi1)(hb1)(at1))

def exps.need.all(es: List<&2, Nt.Exp>, vals: List<&2, Nt.Wd>, +t_loc: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t_loc), +ht_top: Li.Le(t_loc, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exps.need(es, t_loc, r)), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Nt.Exp.all_valid(es, nv) == True{} : Bool},
  +hok: ExpsOk(es, n),
  +hev: ExpsEval(es, vals, vs, ws, gs_r, pg),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Exps.need(es, t_loc, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, gs, xs, qs)) ->
  ExpsNeedRes(es, vals, t_loc, r, n, top, ws, gs_r, pg, vs, cs, bank, c, m, pc, acc, gs, xs, qs, most):
  match es vals htop_o hv hok hev hb:
    case Nil{} Nil{} hto _ _ _ hb0:
      +sp = List.length(&2, Fr.Saved, cs)
      +fp = Fr.Fp(sp, top, bank)
      +two = U32.from_nat(Nat.double(top))
      (0n, (m, (kc, ({==}, ({==}, (Ex.same_mem.refl(sp, top, bank, m), (Ex.same_regs.refl(m), (Ex.keep.refl(t_loc, m, fp),
        (hsi, (hto, (Unit{},
          ((%Equal.sym(U32, Ex.JumpTarget(pc, Cd.Out.count(r), Cd.Out.count(r)), pc, Ex.jump.refl(pc, Cd.Out.count(r))) : Bl.Block(Ex.Out.xs(r), n, m, _, kc); hb0),
           (%Equal.sym(U32, Ex.JumpTarget(pc, Cd.Out.count(r), Cd.Out.count(r)), pc, Ex.jump.refl(pc, Cd.Out.count(r))) : Aw.At(c, m, _, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs); at)))))))))))))
    case Con{+e, +er} Con{+w, +wr} hto hv0 Tuple{hoke, hokr} Tuple{ev, hevr} hb0:
      +two = U32.from_nat(Nat.double(top))
      +u = Cd.Exp.next(e, False{}, t_loc)
      +hve = K.and.l(Nt.Exp.is_valid(e, nv), Nt.Exp.all_valid(er, nv), hv0)
      +hvr = K.and.r(Nt.Exp.is_valid(e, nv), Nt.Exp.all_valid(er, nv), hv0)
      exps.need.all.step(e, er, w, wr, t_loc, r, n, top, ws, gs_r, pg, vs, cs, bank, c, m, pc, acc, gs, xs, qs, most, hsi,
        exp.need.of_code(e, False{}, t_loc, Cd.Exps.need(er, u, r), n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, vs, cs, bank, w, c, m, pc, kc, acc, gs, xs, qs, most, nv,
          state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi),
          hvs_t, ht_top, hto, hsp, hbool, hu, hve, hoke, ev,
          state_inv.inv(n, top, two, ws, gs_r, pg, U32.to_nat(most), vs, cs, bank, m, most, hsi), hb0, at),
        +k1 => +m1 => +pc1 => +kc1 => htu => hut => htr1 => hsi1 => hb1 => at1 =>
          exps.need.all(er, wr, u, r, n, top, ws, gs_r, pg, vs, cs, bank, Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, xs, qs, most, nv,
            K.le.trans(List.length(&2, Nt.Wd, vs), t_loc, u, hvs_t, htu), hut, htr1, hsp, hbool, hu, hvr, hokr, hevr, hsi1, hb1, at1))
    case Nil{} Con{_, _} _ _ _ hf _:
      Empty.absurd(ExpsNeedRes(es, vals, t_loc, r, n, top, ws, gs_r, pg, vs, cs, bank, c, m, pc, acc, gs, xs, qs, most), hf)
    case Con{_, _} Nil{} _ _ _ hf _:
      Empty.absurd(ExpsNeedRes(es, vals, t_loc, r, n, top, ws, gs_r, pg, vs, cs, bank, c, m, pc, acc, gs, xs, qs, most), hf)

def fields.ins.build.cons2(+e1: Nt.Exp, +e2: Nt.Exp, +er: List<&2, Nt.Exp>, +w1: Nt.Wd, +w2: Nt.Wd, +wr: List<&2, Nt.Wd>,
  +i: Nat, +t_loc: Nat, +r: Cd.Out, +n: Re.Nums, +m0: Mm.Buffers, +pc: U32, +kc: U32, +sp: Nat, +top: Nat, +bank: Bool,
  +l1: U32, +h1: U32, +l2: U32, +h2: U32,
  +hr0: Fr.Room(m0, top), +hsp: Li.Le(1n+sp, 16n),
  hr1: Re.Is(n, w1, l1, h1), hr2: Re.Is(n, w2, l2, h2),
  +rm1: Ex.RefMatch(Cd.Exp.ref(e1, False{}, t_loc), n, m0, Fr.Fp(sp, top, bank), l1, h1),
  +rm2: Ex.RefMatch(Cd.Exp.ref(e2, False{}, Cd.Exp.next(e1, False{}, t_loc)), n, m0, Fr.Fp(sp, top, bank), l2, h2),
  +rb1: Ex.RefBound(Cd.Exp.ref(e1, False{}, t_loc), top), +rb2: Ex.RefBound(Cd.Exp.ref(e2, False{}, Cd.Exp.next(e1, False{}, t_loc)), top),
  +na1: Ex.NotAny(Cd.Exp.ref(e1, False{}, t_loc)), +na2: Ex.NotAny(Cd.Exp.ref(e2, False{}, Cd.Exp.next(e1, False{}, t_loc))),
  +hlv1: {Cd.Ref.leaves(Cd.Exp.ref(e1, False{}, t_loc)) == True{} : Bool},
  +hlv2: {Cd.Ref.leaves(Cd.Exp.ref(e2, False{}, Cd.Exp.next(e1, False{}, t_loc))) == True{} : Bool},
  +hb0: Bl.Block(Con{Cd.Instr{Ma.Op.cell_two{}, Cd.Exp.ref(e1, False{}, t_loc), Cd.Exp.ref(e2, False{}, Cd.Exp.next(e1, False{}, t_loc)), 0, Cd.Word32.k{U32.from_nat(i)}}, Ex.Out.xs(Cd.Fields.put(er, 2n+i, Cd.Exp.next(e2, False{}, Cd.Exp.next(e1, False{}, t_loc)), r))}, n, m0, pc, kc),
  rec: Sigma<&2, &1, U32, kc_end =>
    Ce.P2T(Bl.Block(Ex.Out.xs(r), n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Ce.FieldsSteps(wr)), 2n)), kc_end),
      Ce.FieldsIns(wr, n, m0, U32.add(pc, 4), U32.from_nat(Fr.Fp(sp, top, bank)), 2n+i))>) ->
  Sigma<&2, &1, U32, kc_end =>
    Ce.P2T(Bl.Block(Ex.Out.xs(r), n, m0, U32.add(pc, U32.shln(U32.from_nat(1n+Ce.FieldsSteps(wr)), 2n)), kc_end),
      Ce.FieldsIns(Con{w1, Con{w2, wr}}, n, m0, pc, U32.from_nat(Fr.Fp(sp, top, bank)), i))>:
  (+kc_end, (hbr_end, fi_rest)) = rec
  +fp = Fr.Fp(sp, top, bank)
  +u = Cd.Exp.next(e1, False{}, t_loc)
  +v = Cd.Exp.next(e2, False{}, u)
  +r1 = Cd.Exp.ref(e1, False{}, t_loc)
  +r2 = Cd.Exp.ref(e2, False{}, u)
  +rf = Cd.Fields.put(er, 2n+i, v, r)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.cell_two{}, r1, r2, 0, Cd.Word32.k{U32.from_nat(i)}}
  +hcomp = Ex.compat.leaves.l(r1, r2, n, m0, fp, l2, h2, hlv1, rm2)
  (kc_end,
    ((%Ce.u32.add.mul4(pc, Ce.FieldsSteps(wr)) : Bl.Block(Ex.Out.xs(r), n, m0, _, kc_end); hbr_end),
     (InsE(r1, r2, pc, kc), (l1, (h1, (l2, (h2, (hr1, (hr2,
       (+m1 => +s3_01 => +sa6_01 => +ws1 => +m2 => +lw =>
          +s3_02 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m0, 3), Bl.same3.low(ws1, m1, m2, lw), s3_01)
          +sa6_02 = Ce.same_above6.trans(m0, m1, m2, sa6_01, Ce.same_above6.low(ws1, m1, m2, lw))
          (%Ex.number.k(n, U32.from_nat(i)) : S.Ins(m2, pc, U32.from_nat(fp), 60, InsE(r1, r2, pc, kc), _, l1, h1, l2, h2);
           decode.ins.two(Ma.Op.cell_two{}, r1, r2, Cd.Word32.k{U32.from_nat(i)}, Ex.Out.xs(rf), n, m2, pc, kc, fp, l1, h1, l2, h2, na1, na2, hcomp,
             ref.match.same_above6(r1, n, m0, m2, sp, top, bank, l1, h1, hlv1, hr0, hsp, rb1, sa6_02, rm1),
             ref.match.same_above6(r2, n, m0, m2, sp, top, bank, l2, h2, hlv2, hr0, hsp, rb2, sa6_02, rm2),
             Bl.block.same3(Con{ins0, Ex.Out.xs(rf)}, n, m0, m2, pc, kc, s3_02, hb0))),
        fi_rest))))))))))

def fields.ins.build(es: List<&2, Nt.Exp>, vals: List<&2, Nt.Wd>, +i: Nat, +t_loc: Nat, +r: Cd.Out,
  +n: Re.Nums, +m0: Mm.Buffers, +pc: U32, +kc: U32, +sp: Nat, +top: Nat, +bank: Bool,
  +hr0: Fr.Room(m0, top), +hsp: Li.Le(1n+sp, 16n),
  hro: RefsOk(es, vals, n, m0, Fr.Fp(sp, top, bank), t_loc, top),
  hb: Bl.Block(Ex.Out.xs(Cd.Fields.put(es, i, t_loc, r)), n, m0, pc, kc)) ->
  Sigma<&2, &1, U32, kc_end =>
    Ce.P2T(Bl.Block(Ex.Out.xs(r), n, m0, U32.add(pc, U32.shln(U32.from_nat(Ce.FieldsSteps(vals)), 2n)), kc_end),
      Ce.FieldsIns(vals, n, m0, pc, U32.from_nat(Fr.Fp(sp, top, bank)), i))>:
  match es vals hro hb:
    case Nil{} Nil{} _ hb0:
      (kc, ((%Equal.sym(U32, U32.add(pc, 0), pc, Ce.u32.add.zero(pc)) : Bl.Block(Ex.Out.xs(r), n, m0, _, kc); hb0), Unit{}))
    case Con{+e, Nil{}} Con{+w, Nil{}} Tuple{+xl, Tuple{+xh, Tuple{hr, Tuple{+rm, Tuple{+rb, Tuple{+hut, Tuple{+na, Tuple{+hlv, _}}}}}}}} hb0:
      +fp = Fr.Fp(sp, top, bank)
      +re = Cd.Exp.ref(e, False{}, t_loc)
      +ins0 : Cd.Instr = Cd.Instr{Ma.Op.cell{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}
      +hb1 : Bl.Block(Con{ins0, Ex.Out.xs(r)}, n, m0, pc, kc) = (%Ex.out.xs.ins(r, ins0) : Bl.Block(_, n, m0, pc, kc); hb0)
      +kc2 = U32.add(kc, Bl.Mode.consts(Cd.Ref.mode(re, U32.sub(kc, pc)), Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(re, U32.sub(kc, pc)))))))
      +hbr = block.tail(Ma.Op.cell{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}, Ex.Out.xs(r), n, m0, pc, kc, hb1)
      +rb_top = ref_bound.mono(re, Cd.Exp.next(e, False{}, t_loc), top, hut, rb)
      +hcomp = Ex.compat.any.r(re, n, m0, fp, xl, xh, rm)
      (kc2,
        (hbr,
         (InsE(re, Cd.Ref.any{}, pc, kc), (xl, (xh, (InsW0(Ma.Op.cell{}, re, pc, kc), (InsW1(re, pc, kc), (hr,
           +m1 => +s3_01 => +sa6_01 => +ws1 => +m2 => +lw =>
             +s3_02 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m0, 3), Bl.same3.low(ws1, m1, m2, lw), s3_01)
             +sa6_02 = Ce.same_above6.trans(m0, m1, m2, sa6_01, Ce.same_above6.low(ws1, m1, m2, lw))
             (%Ex.number.k(n, U32.from_nat(i)) : S.Ins(m2, pc, U32.from_nat(fp), 59, InsE(re, Cd.Ref.any{}, pc, kc), _, xl, xh, InsW0(Ma.Op.cell{}, re, pc, kc), InsW1(re, pc, kc));
              decode.ins.one(Ma.Op.cell{}, re, Cd.Word32.k{U32.from_nat(i)}, Ex.Out.xs(r), n, m2, pc, kc, fp, xl, xh, na, hcomp,
                ref.match.same_above6(re, n, m0, m2, sp, top, bank, xl, xh, hlv, hr0, hsp, rb_top, sa6_02, rm),
                Bl.block.same3(Con{ins0, Ex.Out.xs(r)}, n, m0, m2, pc, kc, s3_02, hb1)))))))))))
    case Con{+e1, Con{+e2, +er}} Con{+w1, Con{+w2, +wr}} Tuple{+l1, Tuple{+h1, Tuple{hr1, Tuple{+rm1, Tuple{+rb1, Tuple{+hut1, Tuple{+na1, Tuple{+hlv1, Tuple{+l2, Tuple{+h2, Tuple{hr2, Tuple{+rm2, Tuple{+rb2, Tuple{+hut2, Tuple{+na2, Tuple{+hlv2, hro_r}}}}}}}}}}}}}}}} hb0:
      +u = Cd.Exp.next(e1, False{}, t_loc)
      +v = Cd.Exp.next(e2, False{}, u)
      +r1 = Cd.Exp.ref(e1, False{}, t_loc)
      +r2 = Cd.Exp.ref(e2, False{}, u)
      +rf = Cd.Fields.put(er, 2n+i, v, r)
      +ins0 : Cd.Instr = Cd.Instr{Ma.Op.cell_two{}, r1, r2, 0, Cd.Word32.k{U32.from_nat(i)}}
      +hb1 : Bl.Block(Con{ins0, Ex.Out.xs(rf)}, n, m0, pc, kc) = (%Ex.out.xs.ins(rf, ins0) : Bl.Block(_, n, m0, pc, kc); hb0)
      +kc2 = U32.add(kc, Bl.Mode.consts(Cd.Ref.mode(r1, U32.sub(kc, pc)), Cd.Ref.mode(r2, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(r1, U32.sub(kc, pc)))))))
      +hbr = block.tail(Ma.Op.cell_two{}, r1, r2, 0, Cd.Word32.k{U32.from_nat(i)}, Ex.Out.xs(rf), n, m0, pc, kc, hb1)
      fields.ins.build.cons2(e1, e2, er, w1, w2, wr, i, t_loc, r, n, m0, pc, kc, sp, top, bank, l1, h1, l2, h2, hr0, hsp,
        hr1, hr2, rm1, rm2, ref_bound.mono(r1, u, top, hut1, rb1), ref_bound.mono(r2, v, top, hut2, rb2), na1, na2, hlv1, hlv2, hb1,
        fields.ins.build(er, wr, 2n+i, v, r, n, m0, U32.add(pc, 4), kc2, sp, top, bank, hr0, hsp, hro_r, hbr))
    case Nil{} Con{_, _} hf _:
      Empty.absurd(Sigma<&2, &1, U32, kc_end => Ce.P2T(Bl.Block(Ex.Out.xs(r), n, m0, U32.add(pc, U32.shln(U32.from_nat(Ce.FieldsSteps(vals)), 2n)), kc_end), Ce.FieldsIns(vals, n, m0, pc, U32.from_nat(Fr.Fp(sp, top, bank)), i))>, hf)
    case Con{_, _} Nil{} hf _:
      Empty.absurd(Sigma<&2, &1, U32, kc_end => Ce.P2T(Bl.Block(Ex.Out.xs(r), n, m0, U32.add(pc, U32.shln(U32.from_nat(Ce.FieldsSteps(vals)), 2n)), kc_end), Ce.FieldsIns(vals, n, m0, pc, U32.from_nat(Fr.Fp(sp, top, bank)), i))>, hf)
    case Con{_, Nil{}} Con{_, Con{_, _}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, hf}}}}}}}} _:
      Empty.absurd(Sigma<&2, &1, U32, kc_end => Ce.P2T(Bl.Block(Ex.Out.xs(r), n, m0, U32.add(pc, U32.shln(U32.from_nat(Ce.FieldsSteps(vals)), 2n)), kc_end), Ce.FieldsIns(vals, n, m0, pc, U32.from_nat(Fr.Fp(sp, top, bank)), i))>, hf)
    case Con{_, Con{_, _}} Con{_, Nil{}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, hf}}}}}}}} _:
      Empty.absurd(Sigma<&2, &1, U32, kc_end => Ce.P2T(Bl.Block(Ex.Out.xs(r), n, m0, U32.add(pc, U32.shln(U32.from_nat(Ce.FieldsSteps(vals)), 2n)), kc_end), Ce.FieldsIns(vals, n, m0, pc, U32.from_nat(Fr.Fp(sp, top, bank)), i))>, hf)

def step.cell.gen.fin(+ct: Nt.Cell, +es: List<&2, Nt.Exp>, +vals: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc1: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, ExpsNeedBudget(es)), +s3_1: Bl.Same3(m, m1),
  +elen: {List.length(&2, Nt.Wd, vals) == List.length(&2, Nt.Exp, es) : Nat},
  +efs: {Ce.FieldsSteps(vals) == FieldsStepsExp(es) : Nat},
  +hvs_top: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(List.length(&2, Nt.Wd, vals), h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  hheld: Re.Held(n, ct), +hnot_q0: {Ce.Cell.not_q0(ct) == True{} : Bool},
  +hfl: Ce.FieldsFlagged(Cd.Cell.asks(ct), vals),
  +hsi1: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m1, most),
  at1: Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  fb: Sigma<&2, &1, U32, kc_nw =>
    Ce.P2T(Bl.Block(Ex.Out.xs(Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ct, False{}, True{})}, List.length(&2, Nt.Wd, vs), r)), n, m1, U32.add(pc1, U32.shln(U32.from_nat(Ce.FieldsSteps(vals)), 2n)), kc_nw),
      Ce.FieldsIns(vals, n, m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 0n))>) ->
  Step5(Nat.add(ExpsNeedBudget(es), Nat.add(Nat.double(FieldsStepsExp(es)), 2n)), n, top,
    Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, vals), h)}, gs_rest}, pg,
    Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}),
    cs, bank, r, c, m, 4294967295, gs, xs, qs, most):
  (+kc_nw, (+hb_nw, fi)) = fb
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +len_es = List.length(&2, Nt.Exp, es)
  +pc_nw = U32.add(pc1, U32.shln(U32.from_nat(Ce.FieldsSteps(vals)), 2n))
  +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
  +i_nw : Cd.Instr = Cd.Instr{Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, 0, Cd.Word32.k{U32.from_nat(t)}}
  +e_nw = Equal.trans(List<&2, Cd.Instr>, Ex.Out.xs(gnew), Ex.Out.xs(Cd.Put(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)),
    Con{i_nw, Ex.Out.xs(r)}, Ex.out.xs.uses(Cd.Put(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, t, r), t), Ex.out.xs.ins(r, i_nw))
  +kc_r = U32.add(kc_nw, Bl.Mode.consts(Cd.Ref.mode(Cd.Const(Cd.Cell.asks(ct), 0), U32.sub(kc_nw, pc_nw)), Cd.Ref.mode(Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, U32.add(U32.sub(kc_nw, pc_nw), Cd.Mode.size(Cd.Ref.mode(Cd.Const(Cd.Cell.asks(ct), 0), U32.sub(kc_nw, pc_nw)))))))
  +hbr1 = block.tail(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, 0, Cd.Word32.k{U32.from_nat(t)}, Ex.Out.xs(r), n, m1, pc_nw, kc_nw, (%e_nw : Bl.Block(_, n, m1, pc_nw, kc_nw); hb_nw))
  step5.of_cells(ExpsNeedBudget(es), Nat.add(Nat.double(Ce.FieldsSteps(vals)), 2n),
    Nat.add(ExpsNeedBudget(es), Nat.add(Nat.double(FieldsStepsExp(es)), 2n)),
    n, top, ws, Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{h}, gs_rest}, Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, vals), h)}, gs_rest}, pg,
    vs, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}),
    cs, bank, r, c, k1, m, m1, U32.add(pc_nw, 4), kc_r, 4294967295, gs, xs, qs, most,
    (%Equal.sym(Nat, Ce.FieldsSteps(vals), FieldsStepsExp(es), efs) : L.Le(Nat.add(ExpsNeedBudget(es), Nat.add(Nat.double(_), 2n)), Nat.add(ExpsNeedBudget(es), Nat.add(Nat.double(FieldsStepsExp(es)), 2n))); K.le.refl(Nat.add(ExpsNeedBudget(es), Nat.add(Nat.double(FieldsStepsExp(es)), 2n)))),
    hk1, s3_1, mem.get.put.gt1(vals, ws, h, hgt1),
    state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), hsi1, hbr1,
    Ce.cell.general.step(ct, vals, n, top, two, ws, h, gs_rest, pg, U32.to_nat(most), Nil{}, vs, cs, bank, 0,
      Md.Steps(k1, c, most), m1, pc1, gs, xs, qs, most,
      state_inv.gs8(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1),
      hvs_top, hsp, hgt1, hlen, state_inv.ws_fits31(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1),
      hheld, hnot_q0, hfl, state_inv.inv5(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1), at1, fi,
      +m2 => +s3_12 => +ws2 => +m3 => +lw =>
        decode.new(ct, len_es, List.length(&2, Nt.Wd, vals), t, r, n, m1, m2, m3, ws2, pc_nw, kc_nw, fp, elen, s3_12, lw, hb_nw)))

def step.cell.gen.of(+ct: Nt.Cell, +es: List<&2, Nt.Exp>, +vals: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +elen: {List.length(&2, Nt.Wd, vals) == List.length(&2, Nt.Exp, es) : Nat},
  +efs: {Ce.FieldsSteps(vals) == FieldsStepsExp(es) : Nat},
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(List.length(&2, Nt.Wd, vals), h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  hheld: Re.Held(n, ct), +hnot_q0: {Ce.Cell.not_q0(ct) == True{} : Bool},
  +hfl: Ce.FieldsFlagged(Cd.Cell.asks(ct), vals),
  en: ExpsNeedRes(es, vals, List.length(&2, Nt.Wd, vs),
    Cd.Fields.put(es, 0n, List.length(&2, Nt.Wd, vs),
      Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ct, False{}, True{})}, List.length(&2, Nt.Wd, vs), r)),
    n, top, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, vs, cs, bank, c, m, pc, 4294967295, gs, xs, qs, most)) ->
  Step5(Nat.add(ExpsNeedBudget(es), Nat.add(Nat.double(FieldsStepsExp(es)), 2n)), n, top,
    Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, vals), h)}, gs_rest}, pg,
    Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}),
    cs, bank, r, c, m, 4294967295, gs, xs, qs, most):
  (+k1, (+m1, (+kc1, (+hk1, (+s3_1, (_, (_, (_, (+hsi1, (+ht_fp, (hro, (hb1, at1)))))))))))) = en
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +t = List.length(&2, Nt.Wd, vs)
  +len_es = List.length(&2, Nt.Exp, es)
  +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
  +rf = Cd.Fields.put(es, 0n, t, gnew)
  +pc1 = Ex.JumpTarget(pc, Cd.Out.count(Cd.Exps.need(es, t, rf)), Cd.Out.count(rf))
  +hr1 = Ct.inv.room(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), Nil{}}, vs, cs, bank, m1,
    state_inv.inv(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m1, most, hsi1))
  +ht_gnew = K.p2.fst(Li.Le(1n+t, Ex.Out.top(gnew)), Li.Le(Ex.Out.top(r), Ex.Out.top(gnew)),
    out.top.give.ge(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, t, r))
  +hvs_top : Li.Le(1n+t, top) = K.le.trans(1n+t, Ex.Out.top(gnew), top, ht_gnew, (%out.top.fields_put.eq(es, 0n, t, gnew) : Li.Le(_, top); ht_fp))
  step.cell.gen.fin(ct, es, vals, n, top, ws, h, gs_rest, pg, vs, cs, bank, r, c, k1, m, m1, pc1, gs, xs, qs, most,
    hk1, s3_1, elen, efs, hvs_top, hsp, hgt1, hlen, hheld, hnot_q0, hfl, hsi1, at1,
    fields.ins.build(es, vals, 0n, t, gnew, n, m1, pc1, kc1, sp, top, bank, hr1, hsp, hro, hb1))

def step.cell.gen(+ct: Nt.Cell, +es: List<&2, Nt.Exp>, +vals: List<&2, Nt.Wd>,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(CellFieldsGen(es, List.length(&2, Nt.Wd, vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ct, False{}, True{})}, List.length(&2, Nt.Wd, vs), r))), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Nt.Exp.all_valid(es, nv) == True{} : Bool},
  +elen: {List.length(&2, Nt.Wd, vals) == List.length(&2, Nt.Exp, es) : Nat},
  +hev: ExpsEval(es, vals, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg),
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(List.length(&2, Nt.Wd, vals), h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  +hnot_q0: {Ce.Cell.not_q0(ct) == True{} : Bool},
  +hfits: {Nt.Cell.fits(ct, List.length(&2, Nt.Wd, vals), vals) == True{} : Bool},
  +hiw: InstrWordsOk(Ex.Out.xs(CellFieldsGen(es, List.length(&2, Nt.Wd, vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ct, False{}, True{})}, List.length(&2, Nt.Wd, vs), r))), n),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(CellFieldsGen(es, List.length(&2, Nt.Wd, vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ct, False{}, True{})}, List.length(&2, Nt.Wd, vs), r))), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs)) ->
  K.P2(InstrWordsOk(Ex.Out.xs(r), n),
    Step5(Nat.add(ExpsNeedBudget(es), Nat.add(Nat.double(FieldsStepsExp(es)), 2n)), n, top,
      Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, vals), h)}, gs_rest}, pg,
      Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, vals), h, True{}}),
      cs, bank, r, c, m, 4294967295, gs, xs, qs, most)):
  +t = List.length(&2, Nt.Wd, vs)
  +len_es = List.length(&2, Nt.Exp, es)
  +gnew = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(len_es)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
  +rf = Cd.Fields.put(es, 0n, t, gnew)
  +sc = exps.need.ok(es, t, rf, n, nv, hbool, hv, hiw, InstrWordsOk(Ex.Out.xs(gnew), n),
    hi_rf => fields.put.ok(es, 0n, t, gnew, n, hi_rf))
  +hoks = K.p2.fst(ExpsOk(es, n), InstrWordsOk(Ex.Out.xs(gnew), n), sc)
  +hiw_gn = K.p2.snd(ExpsOk(es, n), InstrWordsOk(Ex.Out.xs(gnew), n), sc)
  +gn_ok = gnew.ok(ct, len_es, t, r, n, hiw_gn)
  +hwk = K.p2.fst(Word32Ok(Cd.Ptr.high(ct, False{}, True{}), n), InstrWordsOk(Ex.Out.xs(r), n), gn_ok)
  +hiw_r = K.p2.snd(Word32Ok(Cd.Ptr.high(ct, False{}, True{}), n), InstrWordsOk(Ex.Out.xs(r), n), gn_ok)
  +hheld = cell.fits.held(ct, vals, n, hwk, hfits)
  +hfl = cell.fits.flagged(ct, vals, hnot_q0, hfits)
  +efs = fields_steps.eq(es, vals, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, hev)
  (hiw_r,
   step.cell.gen.of(ct, es, vals, n, top, ws, h, gs_rest, pg, vs, cs, bank, r, c, m, pc, gs, xs, qs, most,
     elen, efs, hsp, hgt1, hlen, hheld, hnot_q0, hfl,
     exps.need.all(es, vals, t, rf, n, top, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, vs, cs, bank, c, m, pc, kc, 4294967295, gs, xs, qs, most, nv,
       K.le.refl(t), hvs_top, htop_o, hsp, hbool, hu, hv, hoks, hev, hsi, hb, at)))

def cell_fields.eq.two.not_q0(ct: Nt.Cell, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out) ->
  Either<&2, &1,
    K.P2({ct == Nt.Cell.pair{Bk.Quan.Q0{}} : Nt.Cell}, {Cd.Cell.fields(ct, [x, y], i, r) == CellFieldsQ0(x, y, i, r) : Cd.Out}),
    K.P2({Ce.Cell.not_q0(ct) == True{} : Bool}, {Cd.Cell.fields(ct, [x, y], i, r) == CellFieldsTwo(x, y, i, r) : Cd.Out})>:
  match ct:
    case Nt.Cell.ctor{_, _}: Inr{({==}, {==})}
    case Nt.Cell.pair{q}:
      match q:
        case Bk.Quan.Q0{}: Inl{({==}, {==})}
        case Bk.Quan.Q1{}: Inr{({==}, {==})}
        case Bk.Quan.Q2{}: Inr{({==}, {==})}
    case Nt.Cell.con{}: Inr{({==}, {==})}
    case Nt.Cell.fun{}: Inr{({==}, {==})}
    case Nt.Cell.exp{}: Inr{({==}, {==})}
    case Nt.Cell.frame{}: Inr{({==}, {==})}

def step.cell.two.dispatch(+ct: Nt.Cell, +x: Nt.Exp, +y: Nt.Exp, +wx: Nt.Wd, +wy: Nt.Wd,
  +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +nv: Nat,
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Cell.put(ct, [x, y], List.length(&2, Nt.Wd, vs), r)), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)), +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hvx: {Nt.Exp.is_valid(x, nv) == True{} : Bool}, +hvy: {Nt.Exp.is_valid(y, nv) == True{} : Bool},
  +evx: {Nt.Exp.run(x, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg) == Some{wx} : Maybe<&2, Nt.Wd>},
  +evy: {Nt.Exp.run(y, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg) == Some{wy} : Maybe<&2, Nt.Wd>},
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(2n, h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  +hfits: {Nt.Cell.fits(ct, 2n, [wx, wy]) == True{} : Bool},
  +hiw: InstrWordsOk(Ex.Out.xs(Cd.Cell.put(ct, [x, y], List.length(&2, Nt.Wd, vs), r)), n),
  +hsi: StateInv(n, top, U32.from_nat(Nat.double(top)), ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, U32.to_nat(most), vs, cs, bank, m, most),
  hb: Bl.Block(Ex.Out.xs(Cd.Cell.put(ct, [x, y], List.length(&2, Nt.Wd, vs), r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), 4294967295, gs, xs, qs),
  sw: Either<&2, &1,
    K.P2({ct == Nt.Cell.pair{Bk.Quan.Q0{}} : Nt.Cell}, {Cd.Cell.fields(ct, [x, y], List.length(&2, Nt.Wd, vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, List.length(&2, Nt.Wd, vs), r)) == CellFieldsQ0(x, y, List.length(&2, Nt.Wd, vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, List.length(&2, Nt.Wd, vs), r)) : Cd.Out}),
    K.P2({Ce.Cell.not_q0(ct) == True{} : Bool}, {Cd.Cell.fields(ct, [x, y], List.length(&2, Nt.Wd, vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, List.length(&2, Nt.Wd, vs), r)) == CellFieldsTwo(x, y, List.length(&2, Nt.Wd, vs), Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, List.length(&2, Nt.Wd, vs), r)) : Cd.Out})>) ->
  K.P2(InstrWordsOk(Ex.Out.xs(r), n),
    Step5(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top,
      Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg,
      Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, [wx, wy]), h, True{}}),
      cs, bank, r, c, m, 4294967295, gs, xs, qs, most)):
  match sw:
    case Inl{Tuple{+ect, +ecf}}:
      +t = List.length(&2, Nt.Wd, vs)
      +gn_q0 = Cd.Give(Ma.Op.new{}, Cd.Const(16, 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})}, t, r)
      +hfits_q0 : {Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q0{}}, 2n, [wx, wy]) == True{} : Bool} = (%ect : {Nt.Cell.fits(_, 2n, [wx, wy]) == True{} : Bool}; hfits)
      +htop_q0 : Li.Le(Ex.Out.top(CellFieldsQ0(x, y, t, gn_q0)), top) =
        (%ect : Li.Le(Ex.Out.top(CellFieldsQ0(x, y, t, Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(_), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(_, False{}, True{})}, t, r))), top);
         %ecf : Li.Le(Ex.Out.top(_), top); htop_o)
      +hiw_q0 : InstrWordsOk(Ex.Out.xs(CellFieldsQ0(x, y, t, gn_q0)), n) =
        (%ect : InstrWordsOk(Ex.Out.xs(CellFieldsQ0(x, y, t, Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(_), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(_, False{}, True{})}, t, r))), n);
         %ecf : InstrWordsOk(Ex.Out.xs(_), n); hiw)
      +hb_q0 : Bl.Block(Ex.Out.xs(CellFieldsQ0(x, y, t, gn_q0)), n, m, pc, kc) =
        (%ect : Bl.Block(Ex.Out.xs(CellFieldsQ0(x, y, t, Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(_), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(_, False{}, True{})}, t, r))), n, m, pc, kc);
         %ecf : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb)
      %Equal.sym(Nt.Cell, ct, Nt.Cell.pair{Bk.Quan.Q0{}}, ect) :
        K.P2(InstrWordsOk(Ex.Out.xs(r), n), Step5(Nat.add(Ex.Exp.budget(x), Nat.add(Ex.Exp.budget(y), 6n)), n, top, Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{_, Nt.Cell.is_data(_, [wx, wy]), h, True{}}), cs, bank, r, c, m, 4294967295, gs, xs, qs, most))
      step.cell.q0(n, top, ws, h, gs_rest, pg, vs, cs, bank, x, y, wx, wy, r, c, m, pc, kc, gs, xs, qs, most, nv,
        hvs_top, htop_q0, hsp, hbool, hu, hvx, hvy, evx, evy, hgt1, hlen, cell.fits.q0.flagged(wx, wy, hfits_q0), hiw_q0, hsi, hb_q0, at)
    case Inr{Tuple{+hnot_q0, +ecf}}:
      +t = List.length(&2, Nt.Wd, vs)
      +gn = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
      step.cell.two(ct, n, top, ws, h, gs_rest, pg, vs, cs, bank, x, y, wx, wy, r, c, m, pc, kc, gs, xs, qs, most, nv,
        hvs_top, (%ecf : Li.Le(Ex.Out.top(_), top); htop_o), hsp, hbool, hu, hvx, hvy, evx, evy, hgt1, hlen, hnot_q0, hfits,
        (%ecf : InstrWordsOk(Ex.Out.xs(_), n); hiw), hsi, (%ecf : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb), at)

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
  +hv: {Nt.Exp.all_valid(es, nv) == True{} : Bool},
  +elen: {List.length(&2, Nt.Wd, vals) == List.length(&2, Nt.Exp, es) : Nat},
  +hev: ExpsEval(es, vals, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg),
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(List.length(&2, Nt.Wd, vals), h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  +hfits: {Nt.Cell.fits(ct, List.length(&2, Nt.Wd, vals), vals) == True{} : Bool},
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
      +eq = cell_fields.eq.nil(ct, t, gn)
      step.cell.gen(ct, Nil{}, Nil{}, n, top, ws, h, gs_rest, pg, vs, cs, bank, r, c, m, pc, kc, gs, xs, qs, most, nv,
        hvs_top, (%eq : Li.Le(Ex.Out.top(_), top); hto), hsp, hbool, hu, hv0, el0, hev0, hgt1, hl0,
        cell.fits.not_q0(ct, Nil{}, {==}, hf0), hf0, (%eq : InstrWordsOk(Ex.Out.xs(_), n); hiw0), hsi, (%eq : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb0), at)
    case Con{+x, Nil{}} Con{+wx, Nil{}} hto hv0 el0 hev0 hl0 hf0 hiw0 hb0:
      +t = List.length(&2, Nt.Wd, vs)
      +gn = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(1n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
      +eq = cell_fields.eq.one(ct, x, t, gn)
      +ez : {Nat.add(Ex.Exp.budget(x), 0n) == Ex.Exp.budget(x) : Nat} = K.add.zero(Ex.Exp.budget(x))
      %ez :
        K.P2(InstrWordsOk(Ex.Out.xs(r), n), Step5(Nat.add(_, 4n), n, top, Nt.Mem.put([wx], ws, h), Con{Nt.Wd.adr{Nat.add(1n, h)}, gs_rest}, pg, Nt.Wds.snoc(vs, Nt.Wd.ptr{ct, Nt.Cell.is_data(ct, [wx]), h, True{}}), cs, bank, r, c, m, 4294967295, gs, xs, qs, most))
      step.cell.gen(ct, [x], [wx], n, top, ws, h, gs_rest, pg, vs, cs, bank, r, c, m, pc, kc, gs, xs, qs, most, nv,
        hvs_top, (%eq : Li.Le(Ex.Out.top(_), top); hto), hsp, hbool, hu, hv0, el0, hev0, hgt1, hl0,
        cell.fits.not_q0(ct, [wx], {==}, hf0), hf0, (%eq : InstrWordsOk(Ex.Out.xs(_), n); hiw0), hsi, (%eq : Bl.Block(Ex.Out.xs(_), n, m, pc, kc); hb0), at)
    case Con{+x, Con{+y, Nil{}}} Con{+wx, Con{+wy, Nil{}}} hto hv0 _ Tuple{evx, Tuple{evy, _}} hl0 hf0 hiw0 hb0:
      +t = List.length(&2, Nt.Wd, vs)
      +gn = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(2n)}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
      +hvx = K.and.l(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid([y], nv), hv0)
      +hvy = K.and.l(Nt.Exp.is_valid(y, nv), True{}, K.and.r(Nt.Exp.is_valid(x, nv), Nt.Exp.all_valid([y], nv), hv0))
      step.cell.two.dispatch(ct, x, y, wx, wy, n, top, ws, h, gs_rest, pg, vs, cs, bank, r, c, m, pc, kc, gs, xs, qs, most, nv,
        hvs_top, hto, hsp, hbool, hu, hvx, hvy, evx, evy, hgt1, hl0, hf0, hiw0, hsi, hb0, at, cell_fields.eq.two.not_q0(ct, x, y, t, gn))
    case Con{+x, Con{+y, Con{+z, +er}}} Con{+wx, Con{+wy, Con{+wz, +vr}}} hto hv0 el0 hev0 hl0 hf0 hiw0 hb0:
      +t = List.length(&2, Nt.Wd, vs)
      +es0 : List<&2, Nt.Exp> = Con{x, Con{y, Con{z, er}}}
      +vs0 : List<&2, Nt.Wd> = Con{wx, Con{wy, Con{wz, vr}}}
      +gn = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ct), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es0))}, Cd.Ptr.high(ct, False{}, True{})}, t, r)
      +eq = cell_fields.eq.many(ct, x, y, z, er, t, gn)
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
