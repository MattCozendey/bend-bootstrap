import Base
import ./valid.bend as Va
import ./state.bend as St
import ../../tuning.bend as Tune
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../Shader/proofs/lane.bend as L
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Sure
import ../../Machine/proofs/host/over.bend as Ov
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../spec.bend as Ls
import ./rel.bend as Re
import ./frames.bend as Fr
import ./step.bend as Sp
import ./nums.bend as Ln
import ./layout.bend as Ly
import ./cells.bend as Ce
import ./grow.bend as Gw
import ./prog_ok.bend as Pk
import ../../../../Shared/proofs/nums.bend as Nu

# Instruction and session contracts
# =================================
#
# Both simulations use the same source functions, heap bounds and grant
# condition. Keeping these projections here avoids converting witnesses
# each time a simulated call returns to the driver.

def ProgEnv(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m: Mm.Buffers) -> Data:
  +bs = Ls.Source.bodies(c)
  +n : Re.Nums = Re.Nums{ps, ls, ms}
  K.P2({Va.Program.is_valid(Re.Nums.has_host(n), Rp.Source.program(~Tune.layout(), c), ds) == True{} : Bool},
    K.P2(Li.Le(8n, top),
      K.P2({N.fits(Nu.n24(), top) == True{} : Bool},
        K.P2(Pk.BodiesLocalsLe(bs, top),
            K.P2(Ln.LabelsOk(ls),
              K.P2(Ln.BodiesLabels(bs, n),
                K.P2(Ln.DistinctKeys(bs),
                  Ly.BodiesIn(Ly.Source.here(n, c), n, m))))))))

def StateInv(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +most: U32) -> Data:
  K.P2(Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, max, Nil{}}, vs, cs, bank, m),
    K.P2(Ov.Reads(m, 0, 5, 0),
      K.P2(Ce.FlatZero(m, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
        K.P2(Gw.SizeBound(m, 1, most),
          K.P2(Gw.SizeBound(m, 2, most),
            K.P2(Li.Le(1n, pg), St.Regs(gs_r)))))))

def AllTrue(bs: List<&2, Bool>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2({b == True{} : Bool}, AllTrue(rest))

def AllFalse(bs: List<&2, Bool>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2({b == False{} : Bool}, AllFalse(rest))

# What the host says to the requests for pages: yes to all, when it grants all. A lane without a host gets a no each time. w: Md.Says of the host
def OpenAllTrue(w: Maybe<&2, Bool>, +gs: List<&2, Maybe<&2, Nat>>, +oks: List<&2, Bool>) -> Data:
  match w:
    case None{}:
      Unit
    case Some{h}:
      Bool.pick(Data, h, Bool.pick(Data, Sv.Spirv.grants(gs), AllTrue(oks), Unit), AllFalse(oks))

# a call that takes more steps made no request so far: the host still has those of qs
# w: Md.Says of the host; max: the most pages of the state
def CallMore(+w: Maybe<&2, Bool>, +max: Nat, +nf: Nat, +body: Nt.Ins, +vs_args: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +fs: List<&2, Nt.Fun>, -c: Md.Cfg, +gs: List<&2, Maybe<&2, Nat>>, -qs: Md.Bytes(), +most: U32, +oks: List<&2, Bool>) -> Data:
  K.P2(OpenAllTrue(w, gs, oks),
    K.P2({Nt.Ins.run(nf, body, vs_args, Nt.State{ws, gs_r, pg, max, oks}, fs) == Nt.Res.more{} : Nt.Res},
      Sigma<&2, &2, Nat, k => Sigma<&2, &2, List<&2, U32>, vs_on => Sigma<&2, &2, Mm.Buffers, mb_on =>
        Sigma<&2, &2, Nat, b_on => Sigma<&2, &2, Md.Rest, r_on =>
          K.P2(L.Le(nf, k), K.P2({Md.Rest.reqs(r_on) == qs : Md.Bytes()}, {Sure.Steps(k, c, most) == Md.Cfg.on{vs_on, mb_on, b_on, r_on} : Md.Cfg}))>>>>>))

def Program.funs(c: Rp.Source) -> List<&2, Nt.Fun>:
  match c:
    case Rp.Source{rs, ss, ps}:
      List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps))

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

def state_inv.fz(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +most: U32,
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) ->
  Ce.FlatZero(m, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))):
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
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) -> St.Regs(gs_r):
  (_, (_, (_, (_, (_, (_, gs8)))))) = h
  gs8
