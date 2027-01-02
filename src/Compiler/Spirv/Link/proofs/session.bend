import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Spirv/impl.bend as Sv
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../Names/impl.bend as Nm
import ../../../Names/proof.bend as Nmp
import ../../../Native/impl.bend as Nt
import ../../../Native/proofs/granted.bend as Gd
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/program.bend as Rp
import ../../Shader/proofs/lane.bend as L
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/writes.bend as W
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/law.bend as Lw
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../spec.bend as Ls
import ./rel.bend as Re
import ./decode.bend as De
import ./frames.bend as Fr
import ./block.bend as Bl
import ./step.bend as Sp
import ./layout.bend as Ly
import ./nums.bend as Ln
import ./prog_ok.bend as Pk
import ./decode_prog.bend as Dp
import ./host_step.bend as Hs
import ./cells.bend as Ce
import ./grow.bend as Gr
import ./boot.bend as Bt
import ./turn.bend as Tu
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/u32.bend as U3
import ../../../../Shared/proofs/limits.bend as Zlimits
import ../../../../Shared/proofs/double.bend as Dou
import ../../Machine/proofs/host/turns.bend as Sturns
import ./ins_step.bend as Sins_st
import ../../Machine/proofs/tests.bend as Tes
import ./state.bend as Sta
import ../../Shader/proofs/meaning.bend as Mea
import ../../Machine/proofs/host/low.bend as Low
import ../../Machine/proofs/floats/group.bend as Gro
import ../../Machine/proofs/step.bend as Ste
import ./ops_prim.bend as Ops
import ./exp.bend as Exp
import ./terms.bend as Te
import ../../Build/proofs/terms.bend as Te2
import ../../../Select/proofs/terms.bend as Te3

# End-to-end session simulation bridging decode_prog + boot + turn to all 4 Link/spec.bend laws
# =============================================================================================
#
# Parameterized over one abstract `ExecFn` contract (to be instantiated by `ins.bend`):
#   1. `run.ends_only_as_program`   -> `Ls.a_run_ends_only_as_its_program_does`
#   2. `run.ends_when_program_does` -> `Ls.a_run_ends_when_its_program_does`
#   3. `run.ends_with_enough_memory`-> `Ls.a_run_ends_with_enough_memory`
#   4. `run.in_subset`              -> `Ls.a_run_is_in_the_subset`

# Section 1: Pure arithmetic, Md.Steps absorption/prefix, and Lw.Bound monotonicity
# ---------------------------------------------------------------------------------

def call.run(nf: Nat, a: Nat, x: List<&2, Word(8n)>, t2: Nt.State, fs: List<&2, Nt.Fun>) -> Nt.Turn:
  Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Te.num.of2(x)], t2, fs, st => t3 => Nt.Turn.status(st, t3))

def state.write(t4: Nt.State, +a2: Nat, +x: List<&2, Word(8n)>, nf: Nat, fs2: List<&2, Nt.Fun>) -> Nt.Turn:
  Nt.Turn.state(Nt.State.write(t4, a2, x), t22 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a2}, Te.num.of2(x)], t22, fs2, st2 => t32 => Nt.Turn.status(st2, t32)))

def bytes.words(top: Nat, linked: List<&2, U32>) -> List<&2, Word(8n)>:
  Ls.Code.bytes(Ma.Machine.words(), Bt.EntryCode.of2(top, linked))

def Block.xs(ps: Nm.Trie<U32>, ls: Lk.Labels, m3: Mm.Buffers, +at_turn: U32) -> Data:
  Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums.trie(ps, ls), m3, U32.add(at_turn, 1), Te.add.of8(at_turn))

def turn.of3(nf: Nat, prog: Nt.Program, x: List<&2, Word(8n)>, ws: List<&2, Nt.Wd>, gs_r: List<&2, Nt.Wd>, pg: Nat, most: U32, oks: List<&2, Bool>) -> Nt.Turn:
  Nt.Program.turn(nf, prog, x, Te.State.of3(ws, gs_r, pg, most, oks))

def turns.of3(rs: List<&2, List<&2, Word(8n)>>, +nf: Nat, +prog: Nt.Program, x: List<&2, Word(8n)>, ws: List<&2, Nt.Wd>, gs_r: List<&2, Nt.Wd>, pg: Nat, most: U32, oks: List<&2, Bool>) -> Nt.End:
  Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Te.State.of3(ws, gs_r, pg, most, oks)), nf, prog)

def Fun.rt(body_run: Nt.Ins) -> Nt.Fun:
  Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run}

def top.bodies(c_src: Rp.Source) -> Nat:
  Lk.Bodies.top(Ls.Source.bodies(c_src), 8n)

def run.Pages2(f0: Nat, prog: Nt.Program, i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>, m: Word(64n), oks: List<&2, Bool>) -> Nt.End:
  Nt.Program.run(f0, prog, i, rs, Ls.Pages(m), oks)

def run.Pages(nf: Nat, prog: Nt.Program, i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>, m: Word(64n)) -> Nt.End:
  Nt.Program.run(nf, prog, i, rs, Ls.Pages(m), Nil{})

def turns.turn(rs: List<&2, List<&2, Word(8n)>>, +f0: Nat, +prog: Nt.Program, i: List<&2, Word(8n)>, regs: List<&2, Nt.Wd>, most: U32, oks: List<&2, Bool>) -> Nt.End:
  Nt.Program.turns(rs, Nt.Program.turn(f0, prog, i, Nt.State{Nil{}, regs, Rt.Start.pages(), U32.to_nat(most), oks}), f0, prog)

def Program.funs(c: Rp.Source) -> List<&2, Nt.Fun>:
  match c:
    case Rp.Source{rs, ss, ps}:
      List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps))

def find.funs(c_src: Rp.Source) -> Maybe<&2, Nt.Fun>:
  Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.run()})


def le.add.r(+a: Nat, +b: Nat, +c: Nat, h: L.Le(a, b)) -> L.Le(a, Nat.add(b, c)):
  K.le.trans(a, b, Nat.add(b, c), h, K.le.add(b, c))

def le.add.l(+a: Nat, +b: Nat, +c: Nat, h: L.Le(a, c)) -> L.Le(a, Nat.add(b, c)):
  K.le.trans(a, c, Nat.add(b, c), h, (%K.add.comm(c, b) : L.Le(c, _); K.le.add(c, b)))

def lw.bound.mono(+k1: Nat, +k2: Nat, +groups: U32, hle: L.Le(k1, k2)) ->
  L.Le(Lw.Bound(k1, groups), Lw.Bound(k2, groups)):
  Li.le.mul(k1, k2, 1n+Nat.add(Lw.Single(), Nat.mul(U32.to_nat(groups), 71n)), hle)

def cfg.is_on(c: Md.Cfg) -> Bool:
  match c:
    case Md.Cfg.on{_, _, _, _}:
      True{}
    case _:
      False{}

def steps.prefix.on.go(c1: Md.Cfg, +d: Nat, +most: U32, +vs: List<&2, U32>, +mb: Mm.Buffers, +b: Nat, +r: Md.Rest,
  h: {Md.Steps(d, c1, most) == Md.Cfg.on{vs, mb, b, r} : Md.Cfg}) ->
  Sigma<&2, &2, List<&2, U32>, vs2 => Sigma<&2, &2, Mm.Buffers, mb2 => Sigma<&2, &2, Nat, b2 => Sigma<&2, &2, Md.Rest, r2 =>
    {c1 == Md.Cfg.on{vs2, mb2, b2, r2} : Md.Cfg}>>>>:
  match c1 h:
    case Md.Cfg.on{+vs2, +mb2, +b2, +r2} _:
      (vs2, (mb2, (b2, (r2, {==}))))
    case Md.Cfg.end{+o} h0:
      +ebad : {c1 == Md.Cfg.on{vs, mb, b, r} : Md.Cfg} =
        %Sturns.ended(d, o, most) : {_ == Md.Cfg.on{vs, mb, b, r} : Md.Cfg}
        h0
      +ef : K.Yes(False{}) = Equal.cong(Md.Cfg, Bool, x => cfg.is_on(x), c1, Md.Cfg.on{vs, mb, b, r}, ebad)
      K.ff(Sigma<&2, &2, List<&2, U32>, vs2 => Sigma<&2, &2, Mm.Buffers, mb2 => Sigma<&2, &2, Nat, b2 => Sigma<&2, &2, Md.Rest, r2 =>
        {c1 == Md.Cfg.on{vs2, mb2, b2, r2} : Md.Cfg}>>>>, ef)
    case Md.Cfg.bad{} h0:
      +ebad : {c1 == Md.Cfg.on{vs, mb, b, r} : Md.Cfg} =
        %Sturns.stuck(d, most) : {_ == Md.Cfg.on{vs, mb, b, r} : Md.Cfg}
        h0
      +ef : K.Yes(False{}) = Equal.cong(Md.Cfg, Bool, x => cfg.is_on(x), c1, Md.Cfg.on{vs, mb, b, r}, ebad)
      K.ff(Sigma<&2, &2, List<&2, U32>, vs2 => Sigma<&2, &2, Mm.Buffers, mb2 => Sigma<&2, &2, Nat, b2 => Sigma<&2, &2, Md.Rest, r2 =>
        {c1 == Md.Cfg.on{vs2, mb2, b2, r2} : Md.Cfg}>>>>, ef)

# Section 2: the answers of the host
# ----------------------------------

def OpenAllTrue(+gs: List<&2, Maybe<&2, Nat>>, +oks: List<&2, Bool>) -> Data:
  Bool.pick(Data, Sv.Spirv.grants(gs), Gd.AllTrue(oks), Unit)

def open_all_true.get(+gs: List<&2, Maybe<&2, Nat>>, +oks: List<&2, Bool>,
  ho: OpenAllTrue(gs, oks), +hgr: K.Yes(Sv.Spirv.grants(gs))) -> Gd.AllTrue(oks):
  %hgr : Bool.pick(Data, _, Gd.AllTrue(oks), Unit)
  ho

def open_all_true.app(+gs1: List<&2, Maybe<&2, Nat>>, +gs2: List<&2, Maybe<&2, Nat>>,
  +oks1: List<&2, Bool>, +oks2: List<&2, Bool>,
  hk: Gr.GrantsKept(gs1, gs2), h1: OpenAllTrue(gs1, oks1), h2: OpenAllTrue(gs2, oks2)) ->
  OpenAllTrue(gs1, List.append(&2, Bool, oks1, oks2)):
  {\{True: +e1 => Gd.all_true.app(oks1, oks2, open_all_true.get(gs1, oks1, h1, e1), open_all_true.get(gs2, oks2, h2, Gr.grants.kept(gs1, gs2, hk, e1))); \{False: _ => Unit{}; \{}}} : @b2: Bool -> @eb2: {Sv.Spirv.grants(gs1) == b2 : Bool} -> Bool.pick(Data, b2, Gd.AllTrue(List.append(&2, Bool, oks1, oks2)), Unit)}(Sv.Spirv.grants(gs1), {==})

def grants.kept.trans(+gs1: List<&2, Maybe<&2, Nat>>, +gs2: List<&2, Maybe<&2, Nat>>, +gs3: List<&2, Maybe<&2, Nat>>,
  h12: Gr.GrantsKept(gs1, gs2), h23: Gr.GrantsKept(gs2, gs3)) -> Gr.GrantsKept(gs1, gs3):
  {\{True: e1 => Gr.grants.kept(gs2, gs3, h23, Gr.grants.kept(gs1, gs2, h12, e1)); \{False: _ => Unit{}; \{}}} : @b2: Bool -> @eb2: {Sv.Spirv.grants(gs1) == b2 : Bool} -> Bool.pick(Data, b2, K.Yes(Sv.Spirv.grants(gs3)), Unit)}(Sv.Spirv.grants(gs1), {==})

# Section 3: ExecFn contract and ProgEnv / StateInv definitions
# -------------------------------------------------------------

# Program-level certificate (constant across the whole session, preserved by Bl.Same3)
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

# Per-state machine invariant (bundles Sp.Inv, word 5 == 0, FlatZero, SizeBound 1 & 2, pg >= 1, len(gs) <= 8)
def StateInv(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +max: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +most: U32) -> Data:
  K.P2(Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, max, Nil{}}, vs, cs, bank, m),
    K.P2(Ov.Reads(m, 0, 5, 0),
      K.P2(Ce.FlatZero(m, Te.length.of6(ws)),
        K.P2(Gr.SizeBound(m, 1, most),
          K.P2(Gr.SizeBound(m, 2, most),
            K.P2(Li.Le(1n, pg), Li.Le(List.length(&2, Nt.Wd, gs_r), 8n)))))))

def CallWrong(+nf: Nat, +body: Nt.Ins, +vs_args: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +fs: List<&2, Nt.Fun>, +gs: List<&2, Maybe<&2, Nat>>, +most: U32, +oks: List<&2, Bool>) -> Data:
  K.P2(OpenAllTrue(gs, oks),
    {Te.run.of2(nf, body, vs_args, ws, gs_r, pg, most, oks, fs) == Nt.Res.wrong{} : Nt.Res})

def CallMore(+nf: Nat, +body: Nt.Ins, +vs_args: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +fs: List<&2, Nt.Fun>, -c: Md.Cfg, +gs: List<&2, Maybe<&2, Nat>>, +most: U32, +oks: List<&2, Bool>) -> Data:
  K.P2(OpenAllTrue(gs, oks),
    K.P2({Te.run.of2(nf, body, vs_args, ws, gs_r, pg, most, oks, fs) == Nt.Res.more{} : Nt.Res},
      Sigma<&2, &2, Nat, k => Sigma<&2, &2, List<&2, U32>, vs_on => Sigma<&2, &2, Mm.Buffers, mb_on =>
        Sigma<&2, &2, Nat, b_on => Sigma<&2, &2, Md.Rest, r_on =>
          K.P2(L.Le(nf, k), {Md.Steps(k, c, most) == Md.Cfg.on{vs_on, mb_on, b_on, r_on} : Md.Cfg})>>>>>))

def CallTrap(+bound: Nat, +nf: Nat, +body: Nt.Ins, +vs_args: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat,
  +fs: List<&2, Nt.Fun>, -c: Md.Cfg, +gs: List<&2, Maybe<&2, Nat>>, +most: U32, +oks: List<&2, Bool>) -> Data:
  K.P2(OpenAllTrue(gs, oks),
    K.P2({Te.run.of2(nf, body, vs_args, ws, gs_r, pg, most, oks, fs) == Nt.Res.trap{} : Nt.Res},
      Sigma<&2, &2, Nat, k => K.P2(L.Le(k, bound), {Md.Steps(k, c, most) == Md.end.no_result() : Md.Cfg})>))

def CallOut(+bound: Nat, +nf: Nat, +n: Re.Nums, +top: Nat, +two: U32, +bank: Bool, +pc_call: U32,
  +body: Nt.Ins, +vs_args: List<&2, Nt.Wd>, +vs_caller: List<&2, Nt.Wd>,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +fs: List<&2, Nt.Fun>,
  -c: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Type:
  Sigma<&2, &1, List<&2, Bool>, oks =>
    Either<&2, &1, CallWrong(nf, body, vs_args, ws, gs_r, pg, fs, gs, most, oks),
      Either<&2, &1, CallMore(nf, body, vs_args, ws, gs_r, pg, fs, c, gs, most, oks),
        Either<&2, &1, CallTrap(bound, nf, body, vs_args, ws, gs_r, pg, fs, c, gs, most, oks),
          (Sigma<&2, &1, Nt.Wd, w_out => Sigma<&2, &1, List<&2, Nt.Wd>, ws2 => Sigma<&2, &1, List<&2, Nt.Wd>, gs_r2 => Sigma<&2, &1, Nat, pg2 => Sigma<&2, &1, Nat, k => Sigma<&2, &1, Mm.Buffers, m2 => Sigma<&2, &1, List<&2, Maybe<&2, Nat>>, gs2 => Ce.P2T( K.P2(L.Le(k, bound), K.P2(Gr.GrantsKept(gs, gs2), K.P2(OpenAllTrue(gs, oks), K.P2(Bl.Same3(m, m2), K.P2(StateInv(n, top, two, ws2, gs_r2, pg2, U32.to_nat(most), Nt.Wds.snoc(vs_caller, w_out), Nil{}, bank, m2, most), Aw.At(Md.Steps(k, c, most), m2, U32.add(pc_call, 4), Fr.from_nat.of7(top, bank), Fr.from_nat.of5(top, bank), 0, two, 4294967295, gs2, xs, qs)))))), @+tail: List<&2, Bool> -> {Nt.Ins.run(nf, body, vs_args, Te.State.of4(ws, gs_r, pg, most, oks, tail), fs) == Nt.Res.ret{w_out, Te.of3.of2(ws2, gs_r2, pg2, most, tail)} : Nt.Res})>>>>>>>)>>>>

# Abstract function-execution contract to be instantiated by `ins.bend`
def ExecFn(+c_src: Rp.Source, +nf: Nat, +fb: Nat) -> Type:
  @+ds: List<&2, Nat> -> @+top: Nat -> @+ps: Nm.Trie<U32> -> @+ls: Lk.Labels ->
  @+u: Nat -> @+at_f: U32 -> @+body: Nt.Ins ->
  @+vs_args: List<&2, Nt.Wd> -> @+vs_caller: List<&2, Nt.Wd> -> @+bank: Bool -> @+pc_call: U32 ->
  @+ws: List<&2, Nt.Wd> -> @+gs_r: List<&2, Nt.Wd> -> @+pg: Nat ->
  @+cfg: Md.Cfg -> @+m: Mm.Buffers -> @+gs: List<&2, Maybe<&2, Nat>> -> @+xs: Md.Bytes() -> @+qs: Md.Bytes() -> @+most: U32 ->
  K.Yes(U32.is_lt(most, 65536)) ->
  ProgEnv(c_src, ds, top, ps, ls, m) ->
  Re.Place.at(Re.Nums.trie(ps, ls), Nt.Fn.rt{u}, at_f) ->
  {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, Te.length.of2(vs_args), body}} : Maybe<&2, Nt.Fun>} ->
  F.At(m, 3, U32.add(pc_call, 3), Te.from_nat.of6(vs_caller)) ->
  Li.Le(1n+Te.length.of2(vs_caller), top) ->
  StateInv(Re.Nums.trie(ps, ls), top, U32.mul(2, U32.from_nat(top)), ws, gs_r, pg, U32.to_nat(most),
    vs_args, [Fr.Saved{pc_call, bank, vs_caller}], False{}, m, most) ->
  Aw.At(cfg, m, U32.add(at_f, 1), U32.from_nat(Fr.Fp(1n, top, False{})), U32.from_nat(Fr.Alt(1n, top, False{})),
    1, U32.mul(2, U32.from_nat(top)), 4294967295, gs, xs, qs) ->
  CallOut(fb, nf, Re.Nums.trie(ps, ls), top, U32.mul(2, U32.from_nat(top)),
    bank, pc_call, body, vs_args, vs_caller, ws, gs_r, pg, Program.funs(c_src), cfg, m, gs, xs, qs, most)

# Affine-safe pool of 2*(1+len(rs)) ExecFn handles (one pair per turn)
def ExecPair(+c_src: Rp.Source, +nf: Nat, +fb: Nat) -> Type:
  Sigma<&1, &1, ExecFn(c_src, nf, fb), _ => ExecFn(c_src, nf, fb)>

def ExecPool(rs: Md.Bytes(), +c_src: Rp.Source, +nf: Nat, +fb: Nat) -> Type:
  match rs:
    case Nil{}:
      ExecPair(c_src, nf, fb)
    case Con{_, rest}:
      Sigma<&1, &1, ExecPair(c_src, nf, fb), _ => ExecPool(rest, c_src, nf, fb)>

# Section 4: Unpacking Source.bytes + Program.is_valid -> ProgEnv, boot, and turn setup
# -------------------------------------------------------------------------------------

def bodies.len.out(o: Cd.Out, +f: Nt.Fn, +k: Nat, +rest: List<&2, Cd.Body>, hr: Ly.BodiesLen(rest)) ->
  Ly.BodiesLen(Con{Cd.Out.body(o, f, k), rest}):
  match o:
    case Cd.Out{_, _, _}:
      ({==}, hr)

def bodies.len.funs(fs: List<&2, Nt.Fun>, +r: List<&2, Cd.Body>, hr: Ly.BodiesLen(r)) ->
  Ly.BodiesLen(Ls.Funs.bodies(fs, r)):
  match fs:
    case Nil{}:
      hr
    case Con{+f, +rest}:
      match f:
        case Nt.Fun{+g, +n, +c}:
          bodies.len.out(Te.code.Out(c, n), g, n, Ls.Funs.bodies(rest, r), bodies.len.funs(rest, r, hr))

def bodies.len.parts(ps: List<&2, Nt.Part>, +r: List<&2, Cd.Body>, hr: Ly.BodiesLen(r)) ->
  Ly.BodiesLen(Ls.Parts.bodies(ps, r)):
  match ps:
    case Nil{}:
      hr
    case Con{Nt.Part{_, +fs}, +rest}:
      bodies.len.funs(fs, Ls.Parts.bodies(rest, r), bodies.len.parts(rest, r, hr))

def bodies.in.same3(bs: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +s3: Bl.Same3(m, m2), h: Ly.BodiesIn(bs, n, m)) ->
  Ly.BodiesIn(bs, n, m2):
  match bs h:
    case Nil{} _:
      Unit{}
    case Con{+b, +rest} Tuple{h0, hr}:
      ({\{Cd.Body: _ => _ => _ => ws => \{Tuple: +at => \{Tuple: hpl => hcd => (at, (hpl, Bl.code.same3(De.Link.words(ws, n, Nil{}), m, m2, at, s3, hcd))); \{}}; \{}}; \{}} : @b2: Cd.Body -> @h2: Ly.BodyIn(n, m, b2) -> Ly.BodyIn(n, m2, b2)}(b, h0), bodies.in.same3(rest, n, m, m2, s3, hr))

def prog_env.same3(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +m: Mm.Buffers, +m2: Mm.Buffers, +s3: Bl.Same3(m, m2), henv: ProgEnv(c, ds, top, ps, ls, m)) ->
  ProgEnv(c, ds, top, ps, ls, m2):
  (hv, (ht8, (ht24, (hloc, (hbp, (hlok, (hbl, (hdist, hin)))))))) = henv
  (hv, (ht8, (ht24, (hloc, (hbp, (hlok, (hbl, (hdist, bodies.in.same3(Ls.Source.bodies(c), Re.Nums.trie(ps, ls), m, m2, s3, hin)))))))))

def bodies.link.len(bs: List<&2, Cd.Body>, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>) ->
  {List.length(&2, U32, Lk.Bodies.link(bs, ps, ls)) == Ln.Bodies.words_len(bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      %bodies.link.len(rest, ps, ls) : {List.length(&2, U32, Lk.Words.link(ws, ps, ls, Lk.Bodies.link(rest, ps, ls))) == Nat.add(Te.length.of4(ws), _) : Nat}
      Bl.link.len(ws, Re.Nums{ps, ls}, Lk.Bodies.link(rest, ps, ls))

def inc.by(k: Nat, a: U32) -> U32:
  match k:
    case 0n:
      a
    case 1n+p:
      inc.by(p, U32.inc(a))

def inc.by.lt(k: Nat, +a: U32, +b: U32) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+p:
      U32.is_lt(a, b) && inc.by.lt(p, U32.inc(a), b)

def inc.by.to_nat(k: Nat, +a: U32, +b: U32, +h: K.Yes(inc.by.lt(k, a, b))) ->
  {U32.to_nat(inc.by(k, a)) == Nat.add(k, U32.to_nat(a)) : Nat}:
  match k h:
    case 0n _:
      {==}
    case 1n++p +h0:
      +hlt = K.and.l(U32.is_lt(a, b), inc.by.lt(p, U32.inc(a), b), h0)
      +hr = K.and.r(U32.is_lt(a, b), inc.by.lt(p, U32.inc(a), b), h0)
      Equal.trans(Nat, U32.to_nat(inc.by(p, U32.inc(a))), Nat.add(p, U32.to_nat(U32.inc(a))), 1n+Nat.add(p, U32.to_nat(a)),
        inc.by.to_nat(p, U32.inc(a), b, hr),
        (%Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), Na.inc.to(a, b, hlt)) : {Nat.add(p, _) == 1n+Nat.add(p, U32.to_nat(a)) : Nat};
         K.add.succ(p, U32.to_nat(a))))

def FunMem(x: Nt.Fun, fs: List<&2, Nt.Fun>) -> Data:
  match fs:
    case Nil{}:
      Empty
    case Con{d, rest}:
      Either<&2, &2, {d == x : Nt.Fun}, FunMem(x, rest)>

def fun.find.mem(fs: List<&2, Nt.Fun>, +f: Nt.Fn, +x: Nt.Fun,
  h: {Nt.Fun.find(fs, f) == Some{x} : Maybe<&2, Nt.Fun>}) ->
  K.P2(FunMem(x, fs), K.Yes(Nt.Fun.is_at(x, f))):
  match fs h:
    case Nil{} hf:
      K.none.some(Nt.Fun, K.P2(Empty, K.Yes(Nt.Fun.is_at(x, f))), x, hf)
    case Con{+d, +rest} h0:
      -t2 = K.Yes(Nt.Fun.is_at(x, f))
      -t1 = K.P2({d == x : Nt.Fun}, K.Yes(Nt.Fun.is_at(d, f)))
      {\{Inl: \{Tuple: +edx => hat => (Inl{edx}, (%edx : K.Yes(Nt.Fun.is_at(_, f)); hat)); \{}}; \{Inr: hr2 => (+p = fun.find.mem(rest, f, x, hr2); (Inr{K.p2.fst(FunMem(x, rest), t2, p)}, K.p2.snd(FunMem(x, rest), t2, p))); \{}}} : @sp2: Either<&2, &2, t1, {Nt.Fun.find(rest, f) == Some{x} : Maybe<&2, Nt.Fun>}> -> K.P2(FunMem(x, Con{d, rest}), t2)}({\{True: et => h02 => Inl{(K.some.inj(Nt.Fun, d, x, h02), et)}; \{False: _ => h02 => Inr{h02}; \{}}} : @hit2: Bool -> @ehit2: {Nt.Fun.is_at(d, f) == hit2 : Bool} -> @h2: {Nt.Fun.find.if(hit2, d, u => Nt.Fun.find(rest, f)) == Some{x} : Maybe<&2, Nt.Fun>} -> Either<&2, &2, t1, {Nt.Fun.find(rest, f) == Some{x} : Maybe<&2, Nt.Fun>}>}(Nt.Fun.is_at(d, f), {==}, h0))

def fun.mem.app.split(xs: List<&2, Nt.Fun>, +ys: List<&2, Nt.Fun>, +x: Nt.Fun, hm: FunMem(x, List.append(&2, Nt.Fun, xs, ys))) ->
  Either<&2, &2, FunMem(x, xs), FunMem(x, ys)>:
  match xs hm:
    case Nil{} hy:
      Inr{hy}
    case Con{_, _} Inl{_}:
      Inl{hm}
    case Con{+d, +rest} Inr{hr}:
      {\{Inl: hx => Inl{Inr{hx}}; \{Inr: w2298 => Inr{w2298}; \{}}} : @sp2: Either<&2, &2, FunMem(x, rest), FunMem(x, ys)> -> Either<&2, &2, FunMem(x, Con{d, rest}), FunMem(x, ys)>}(fun.mem.app.split(rest, ys, x, hr))

def body.in.of.funs(fs: List<&2, Nt.Fun>, +r: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers, +x: Nt.Fun,
  hm: FunMem(x, fs), hin: Ly.BodiesIn(Ls.Funs.bodies(fs, r), n, m)) -> Ly.BodyIn(n, m, Cd.Fun.body(x)):
  match fs hm hin:
    case Nil{} e _:
      Empty.absurd(Ly.BodyIn(n, m, Cd.Fun.body(x)), e)
    case Con{_, _} Inl{eq} Tuple{hb, _}:
      %eq : Ly.BodyIn(n, m, Cd.Fun.body(_))
      hb
    case Con{_, +rest} Inr{hr} Tuple{_, hin_r}:
      body.in.of.funs(rest, r, n, m, x, hr, hin_r)

def bodies.in.drop.funs(fs: List<&2, Nt.Fun>, +r: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers,
  hin: Ly.BodiesIn(Ls.Funs.bodies(fs, r), n, m)) -> Ly.BodiesIn(r, n, m):
  match fs hin:
    case Nil{} hr:
      hr
    case Con{_, +rest} Tuple{_, hr}:
      bodies.in.drop.funs(rest, r, n, m, hr)

def body.in.of.parts(ps: List<&2, Nt.Part>, +r: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers, +x: Nt.Fun,
  hm: FunMem(x, Nt.Parts.funs(ps)), hin: Ly.BodiesIn(Ls.Parts.bodies(ps, r), n, m)) -> Ly.BodyIn(n, m, Cd.Fun.body(x)):
  match ps hm hin:
    case Nil{} e _:
      Empty.absurd(Ly.BodyIn(n, m, Cd.Fun.body(x)), e)
    case Con{Nt.Part{_, +fs}, +rest} hm0 hin0:
      {\{Inl: hfs => body.in.of.funs(fs, Ls.Parts.bodies(rest, r), n, m, x, hfs, hin0); \{Inr: hrest => body.in.of.parts(rest, r, n, m, x, hrest, bodies.in.drop.funs(fs, Ls.Parts.bodies(rest, r), n, m, hin0)); \{}}} : @sp2: Either<&2, &2, FunMem(x, fs), FunMem(x, Nt.Parts.funs(rest))> -> Ly.BodyIn(n, m, Cd.Fun.body(x))}(fun.mem.app.split(fs, Nt.Parts.funs(rest), x, hm0))

def bodies.in.drop.parts(ps: List<&2, Nt.Part>, +r: List<&2, Cd.Body>, +n: Re.Nums, +m: Mm.Buffers,
  hin: Ly.BodiesIn(Ls.Parts.bodies(ps, r), n, m)) -> Ly.BodiesIn(r, n, m):
  match ps hin:
    case Nil{} hr:
      hr
    case Con{Nt.Part{_, +fs}, +rest} hin0:
      bodies.in.drop.parts(rest, r, n, m, bodies.in.drop.funs(fs, Ls.Parts.bodies(rest, r), n, m, hin0))

def body.in.of.source(c: Rp.Source, +n: Re.Nums, +m: Mm.Buffers, +x: Nt.Fun,
  hm: FunMem(x, Program.funs(c)), hin: Ly.BodiesIn(Ls.Source.bodies(c), n, m)) -> Ly.BodyIn(n, m, Cd.Fun.body(x)):
  match c hm hin:
    case Rp.Source{+rs, +ss, +ps} hm0 hin0:
      +t1 = Te2.bodies.bodies(rs, ss)
      {\{Inl: hrss => {\{Inl: hrs => body.in.of.funs(rs, Ls.Funs.bodies(ss, Nil{}), n, m, x, hrs, bodies.in.drop.parts(ps, t1, n, m, hin0)); \{Inr: hss => body.in.of.funs(ss, Nil{}, n, m, x, hss, bodies.in.drop.funs(rs, Ls.Funs.bodies(ss, Nil{}), n, m, bodies.in.drop.parts(ps, t1, n, m, hin0))); \{}}} : @sp2: Either<&2, &2, FunMem(x, rs), FunMem(x, ss)> -> Ly.BodyIn(n, m, Cd.Fun.body(x))}(fun.mem.app.split(rs, ss, x, hrss)); \{Inr: hps => body.in.of.parts(ps, t1, n, m, x, hps, hin0); \{}}} : @sp3: Either<&2, &2, FunMem(x, List.append(&2, Nt.Fun, rs, ss)), FunMem(x, Nt.Parts.funs(ps))> -> Ly.BodyIn(n, m, Cd.Fun.body(x))}(fun.mem.app.split(List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps), x, hm0))

def body.in.place(+f: Nt.Fn, +ar: Nat, +bd: Nt.Ins, +n: Re.Nums, +m: Mm.Buffers,
  hb: Ly.BodyIn(n, m, Cd.Fun.body(Nt.Fun{f, ar, bd}))) -> Sigma<&2, &2, U32, at => Re.Place.at(n, f, at)>:
  {\{Cd.Out: _ => _ => _ => \{Tuple: at2 => \{Tuple: hpl => _ => (at2, hpl); \{}}; \{}}; \{}} : @o2: Cd.Out -> @hb2: Ly.BodyIn(n, m, Cd.Out.body(o2, f, ar)) -> Sigma<&2, &2, U32, at3 => Re.Place.at(n, f, at3)>}(Te.code.Out(bd, ar), hb)

def fun.is_in.find.go(d: Maybe<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +ar: Nat,
  ed: {Nt.Fun.find(fs, f) == d : Maybe<&2, Nt.Fun>},
  h: K.Yes(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(d, ar)))) ->
  Sigma<&2, &2, Nt.Ins, bd => {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, ar, bd}} : Maybe<&2, Nt.Fun>}>:
  match d ed h:
    case None{} _ hf:
      K.ff(Sigma<&2, &2, Nt.Ins, bd => {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, ar, bd}} : Maybe<&2, Nt.Fun>}>, hf)
    case Some{+fun} +ed0 h0:
      +hmem = fun.find.mem(fs, f, fun, ed0)
      {\{Tuple: +ar0 => \{Tuple: +bd0 => +efun => (+h1 : K.Yes(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code.if(Nat.is_eq(ar0, ar), bd0))) = (%efun : K.Yes(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Some{_}, ar))); h0); +ear = {\{True: et => _ => K.eq.nat(ar0, ar, et); \{False: _ => hf2 => K.ff({ar0 == ar : Nat}, hf2); \{}}} : @ok2: Bool -> @eok2: {Nat.is_eq(ar0, ar) == ok2 : Bool} -> @h22: K.Yes(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code.if(ok2, bd0))) -> {ar0 == ar : Nat}}(Nat.is_eq(ar0, ar), {==}, h1); (bd0, (%Equal.cong(Nt.Fun, Maybe<&2, Nt.Fun>, z => Some{z}, fun, Nt.Fun{f, ar, bd0}, (%ear : {fun == Nt.Fun{f, _, bd0} : Nt.Fun}; efun)) : {Nt.Fun.find(fs, f) == _ : Maybe<&2, Nt.Fun>}; ed0))); \{}}; \{}} : @hat2: Sigma<&2, &2, Nat, ar02 => Sigma<&2, &2, Nt.Ins, bd02 => {fun == Nt.Fun{f, ar02, bd02} : Nt.Fun}>> -> Sigma<&2, &2, Nt.Ins, bd5 => {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, ar, bd5}} : Maybe<&2, Nt.Fun>}>}({\{Nt.Fun: +g => +ar2 => +bd2 => h02 => (ar2, (bd2, Equal.cong(Nt.Fn, Nt.Fun, fn => Nt.Fun{fn, ar2, bd2}, g, f, Sins_st.fn.eq.is(g, f, h02)))); \{}} : @d2: Nt.Fun -> @h2: K.Yes(Nt.Fun.is_at(d2, f)) -> Sigma<&2, &2, Nat, ar3 => Sigma<&2, &2, Nt.Ins, bd3 => {d2 == Nt.Fun{f, ar3, bd3} : Nt.Fun}>>}(fun, K.p2.snd(FunMem(fun, fs), K.Yes(Nt.Fun.is_at(fun, f)), hmem)))

# StateInv preservation helpers
def size_most.to.bound(+m: Mm.Buffers, +b: U32, +most: U32,
  +hmost_lt: K.Yes(U32.is_lt(most, 65536)),
  hsm: Bt.SizeMost(m, b, most)) -> Gr.SizeBound(m, b, most):
  (+qu, (+hsz, +hle_u)) = hsm
  +q = U32.to_nat(qu)
  +hsz_n : {W.Size(m, b) == Some{Te.mul.of2(q)} : Maybe<&2, U32>} =
    (%Equal.sym(U32, U32.from_nat(q), qu, U3.back(qu)) : {W.Size(m, b) == Some{U32.mul(_, 16384)} : Maybe<&2, U32>}; hsz)
  +hle_n : Li.Le(q, U32.to_nat(most)) = (%Na.le.to(qu, most) : K.Yes(_); hle_u)
  +hmost_n : K.Yes.of3(most) = (%Na.lt.to(most, 65536) : K.Yes(_); hmost_lt)
  +hq_lt : K.Yes(Nat.is_lt(q, 65536n)) = K.le.lt(q, 65536n, K.le.trans(1n+q, 1n+U32.to_nat(most), 65536n, hle_n, K.lt.le(U32.to_nat(most), 65536n, hmost_n)))
  (q, (hsz_n, (hq_lt, hle_n)))

def flat_zero.of.none(+m: Mm.Buffers, mb: Maybe<&2, Mm.Buffer>, +eb: {Mm.Buffers.at(m, 2) == mb : Maybe<&2, Mm.Buffer>},
  e2: {Bt.BufWords(m, 2) == Some{Tr.Tree.none{}} : Maybe<&2, Tr.Tree<Word(32n)>>}) -> Ce.FlatZero(m, 0n):
  match mb eb e2:
    case None{} eb0 e20:
      +ebad : {mb == Some{Tr.Tree.none{}} : Maybe<&2, Tr.Tree<Word(32n)>>} =
        (%eb0 : {Maybe.map(&2, Mm.Buffer, Tr.Tree<Word(32n)>, buf => Bt.Buf.words(buf), _) == Some{Tr.Tree.none{}} : Maybe<&2, Tr.Tree<Word(32n)>>}; e20)
      K.none.some(Tr.Tree<Word(32n)>, Ce.FlatZero(m, 0n), Tr.Tree.none{}, ebad)
    case Some{Mm.Buffer{+sz, +ws, +cs}} +eb0 e20:
      +ews : {ws == Tr.Tree.none{} : Tr.Tree<Word(32n)>} =
        K.some.inj(Tr.Tree<Word(32n)>, ws, Tr.Tree.none{},
          (%eb0 : {Maybe.map(&2, Mm.Buffer, Tr.Tree<Word(32n)>, buf => Bt.Buf.words(buf), _) == Some{Tr.Tree.none{}} : Maybe<&2, Tr.Tree<Word(32n)>>}; e20))
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, 2), mb, eb0) : Ce.BufTreeZero(_, 0n)
      %Equal.sym(Tr.Tree<Word(32n)>, ws, Tr.Tree.none{}, ews) : Ce.TreeZero(_, 32n, 0n, 1n, 0n)
      Unit{}

def state_inv.same_mem(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +max: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +m2: Mm.Buffers, +most: U32,
  +sm: Tu.SameMem(m, m2),
  +fz: Ce.FlatZero(m, Te.length.of6(ws)),
  +sb1: Gr.SizeBound(m, 1, most), +sb2: Gr.SizeBound(m, 2, most),
  +hpg1: Li.Le(1n, pg), +hgs: Li.Le(List.length(&2, Nt.Wd, gs_r), 8n),
  +hinv2: Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, max, Nil{}}, vs, cs, bank, m2),
  +r5_2: Ov.Reads(m2, 0, 5, 0)) ->
  StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m2, most):
  (+e2, es1) = sm
  +es2 : {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>} =
    Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, mb => Maybe.map(&2, Mm.Buffer, U32, b => Mm.Buffer.size(b), mb), Mm.Buffers.at(m2, 2), Mm.Buffers.at(m, 2), e2)
  (hinv2, (r5_2, (Ce.flat.zero.move(m, m2, Te.length.of6(ws), e2, fz),
    (Gr.size.bound.same(m, m2, 1, most, es1, sb1), (Gr.size.bound.same(m, m2, 2, most, es2, sb2), (hpg1, hgs))))))

def state_inv.gs(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>,
  +pg: Nat, +max: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +most: U32,
  h: StateInv(n, top, two, ws, gs_r, pg, max, vs, cs, bank, m, most)) -> Li.Le(List.length(&2, Nt.Wd, gs_r), 8n):
  (_, (_, (_, (_, (_, (_, hgs)))))) = h
  hgs

def boot.pages.le(+regs: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +max: Nat, +m: Mm.Buffers, +most: U32,
  hinv: Sp.Inv(n, top, two, Bt.Boot.state.of(regs, max, Nil{}), Nil{}, Nil{}, True{}, m),
  sb1: Gr.SizeBound(m, 1, most)) -> Li.Le(Rt.Start.pages(), U32.to_nat(most)):
  (_, (_, ((_, (_, ((+q, (hle, (hlt, (hsz, _)))), _))), _))) = hinv
  K.le.trans(Rt.Start.pages(), q, U32.to_nat(most), hle, Gr.size.bound.at(m, 1, most, q, sb1, hsz, hlt))

def TurnStepBound(+fb: Nat) -> Nat:
  Nat.add(35n, Nat.add(fb, fb))

def TurnsBound(rs: Md.Bytes(), +fb: Nat) -> Nat:
  match rs:
    case Nil{}:
      Nat.add(TurnStepBound(fb), 3n)
    case Con{_, rest}:
      Nat.add(TurnStepBound(fb), TurnsBound(rest, fb))

def tb.le.turns(rs: Md.Bytes(), +fb: Nat) -> L.Le(TurnStepBound(fb), TurnsBound(rs, fb)):
  match rs:
    case Nil{}:
      le.add.r(TurnStepBound(fb), TurnStepBound(fb), 3n, K.le.refl(TurnStepBound(fb)))
    case Con{_, rest}:
      le.add.r(TurnStepBound(fb), TurnStepBound(fb), TurnsBound(rest, fb), K.le.refl(TurnStepBound(fb)))

def with.oom(-R: Type, +b: Nat, -c: Md.Cfg, -most: U32,
  h: Tu.TurnOom.at(b, c, most),
  go: @+k: Nat -> L.Le(k, b) -> {Md.Steps(k, c, most) == Md.end.of2() : Md.Cfg} -> R) -> R:
  (+k, (hk, eo)) = h
  go(k)(hk)(eo)

def with.ask(-R: Type, +b: Nat, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +bank: Bool, +s_out: Nt.State, +q: Re.Bs(),
  -c: Md.Cfg, +m: Mm.Buffers, +acc: U32, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32,
  h: Tu.TurnAsk.at(b, n, top, two, at_turn, bank, s_out, q, c, m, acc, gs, xs, qs, most),
  go: @+k: Nat -> @+m2: Mm.Buffers -> L.Le(k, b) -> @+s3: Bl.Same3(m, m2) -> @+sm: Tu.SameMem(m, m2) ->
    @+r5: Ov.Reads(m2, 0, 5, 0) -> @+hinv: Sp.Inv(n, top, two, s_out, Nil{}, Nil{}, Bool.not(bank), m2) ->
    Aw.At(Md.Steps(k, c, most), m2, U32.add(at_turn, 1),
      U32.from_nat(Fr.Fp(0n, top, Bool.not(bank))), Fr.from_nat.of8(top, bank), 0, two, acc, gs, xs, Con{q, qs}) -> R) -> R:
  (+k, (+m2, (hk, (+s3, (+sm, (+r5, (+hinv, hat))))))) = h
  go(k)(m2)(hk)(s3)(sm)(r5)(hinv)(hat)

def with.gt1(-R: Type, +a: Nat, h: Sigma<&2, &2, Nat, a0 => {a == 2n+a0 : Nat}>,
  go: @+a0: Nat -> @+ea: {a == 2n+a0 : Nat} -> R) -> R:
  (+a0, ea) = h
  go(a0)(ea)

def End.prepend(qs: Md.Bytes(), e: Nt.End) -> Nt.End:
  match e:
    case Nt.End.halt{reqs, out}:
      Nt.End.halt{List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), reqs), out}
    case Nt.End.yield{reqs}:
      Nt.End.yield{List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), reqs)}
    case e0:
      e0

def end.prepend.nil(e: Nt.End) -> {End.prepend(Nil{}, e) == e : Nt.End}:
  match e:
    case Nt.End.halt{_, _}:
      {==}
    case Nt.End.yield{_}:
      {==}
    case Nt.End.memory{}:
      {==}
    case Nt.End.none{}:
      {==}
    case Nt.End.trap{}:
      {==}
    case Nt.End.wrong{}:
      {==}
    case Nt.End.more{}:
      {==}

def rev.con.app(+q: Re.Bs(), +qs: Md.Bytes(), +reqs: Md.Bytes()) ->
  {List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), Con{q, reqs}) ==
   List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), Con{q, qs}), reqs) : Md.Bytes()}:
  -t2 = List.reverse.go(&2, Re.Bs(), qs, [q])
  -t1 = List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), [q])
  +e1 : {t2 == t1 : Md.Bytes()} =
    Equal.sym(Md.Bytes(), t1, t2,
      K.rev.app(Re.Bs(), qs, Nil{}, [q]))
  %K.app.assoc(Re.Bs(), List.reverse(&2, Re.Bs(), qs), [q], reqs) : {_ == List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), Con{q, qs}), reqs) : Md.Bytes()}
  %Equal.sym(Md.Bytes(), t2, t1, e1) : {List.append(&2, Re.Bs(), t1, reqs) == List.append(&2, Re.Bs(), _, reqs) : Md.Bytes()}
  {==}

def SessionOut(+bound: Nat, +nf: Nat, +prog: Nt.Program, +x: Re.Bs(), +rs: Md.Bytes(),
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, -cfg: Md.Cfg, +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32) -> Data:
  Sigma<&2, &2, List<&2, Bool>, oks =>
    K.P2(OpenAllTrue(gs, oks),
      Either<&2, &2,
        {Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}), nf, prog) == Nt.End.wrong{} : Nt.End},
        Either<&2, &2,
          K.P2({Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}), nf, prog) == Nt.End.more{} : Nt.End},
            Sigma<&2, &2, Nat, k => Sigma<&2, &2, List<&2, U32>, vs_on => Sigma<&2, &2, Mm.Buffers, mb_on =>
              Sigma<&2, &2, Nat, b_on => Sigma<&2, &2, Md.Rest, r_on =>
                K.P2(L.Le(nf, k), {Md.Steps(k, cfg, most) == Md.Cfg.on{vs_on, mb_on, b_on, r_on} : Md.Cfg})>>>>>),
          Sigma<&2, &2, Nat, k =>
            K.P2(L.Le(k, bound),
              {Md.Steps(k, cfg, most) == Md.Cfg.end{Ls.End.outcome(End.prepend(qs, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}), nf, prog)))} : Md.Cfg})>>>)>

def with.session(-R: Type, +bound: Nat, +nf: Nat, +prog: Nt.Program, +x: Re.Bs(), +rs: Md.Bytes(),
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, -cfg: Md.Cfg, +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  h: SessionOut(bound, nf, prog, x, rs, ws, gs_r, pg, cfg, gs, qs, most),
  on_wrong: @+oks: List<&2, Bool> -> OpenAllTrue(gs, oks) ->
    {turns.of3(rs, nf, prog, x, ws, gs_r, pg, most, oks) == Nt.End.wrong{} : Nt.End} -> R,
  on_more: @+oks: List<&2, Bool> -> OpenAllTrue(gs, oks) ->
    {turns.of3(rs, nf, prog, x, ws, gs_r, pg, most, oks) == Nt.End.more{} : Nt.End} ->
    @+k: Nat -> @+vs_on: List<&2, U32> -> @+mb_on: Mm.Buffers -> @+b_on: Nat -> @+r_on: Md.Rest ->
    L.Le(nf, k) -> {Md.Steps(k, cfg, most) == Md.Cfg.on{vs_on, mb_on, b_on, r_on} : Md.Cfg} -> R,
  on_done: @+oks: List<&2, Bool> -> OpenAllTrue(gs, oks) -> @+k: Nat ->
    L.Le(k, bound) ->
    {Md.Steps(k, cfg, most) == Md.Cfg.end{Ls.End.outcome(End.prepend(qs, turns.of3(rs, nf, prog, x, ws, gs_r, pg, most, oks)))} : Md.Cfg} -> R) -> R:
  match h:
    case Tuple{+oks, Tuple{hoat, Inl{ew}}}:
      on_wrong(oks)(hoat)(ew)
    case Tuple{+oks, Tuple{hoat, Inr{Inl{Tuple{em, Tuple{+k, Tuple{+vs_on, Tuple{+mb_on, Tuple{+b_on, Tuple{+r_on, Tuple{hge, eon}}}}}}}}}}}:
      on_more(oks)(hoat)(em)(k)(vs_on)(mb_on)(b_on)(r_on)(hge)(eon)
    case Tuple{+oks, Tuple{hoat, Inr{Inr{Tuple{+k, Tuple{hk, edone}}}}}}:
      on_done(oks)(hoat)(k)(hk)(edone)

# Helpers to reduce Program.turn for Rp.Source.program(c_src)
def prog.turn.eq(c_src: Rp.Source, +nf: Nat, +x: Re.Bs(), +s: Nt.State) ->
  {Nt.Program.turn(nf, Rp.Source.program(c_src), x, s) ==
   Nt.Turn.sized(Te.fits.of2(x), u =>
     Nt.Turn.call(nf, Rt.Rt.alloc(), [Te.num.of2(x)], s, Program.funs(c_src), w => t =>
       Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 =>
         Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Te.num.of2(x)], t2, Program.funs(c_src), st => t3 => Nt.Turn.status(st, t3)))))) : Nt.Turn}:
  match c_src:
    case Rp.Source{_, _, _}:
      {==}

def turn.call.step(+nf: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +body: Nt.Ins,
  -f: Nt.Wd -> Nt.State -> Nt.Turn,
  +hfind: {Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, List.length(&2, Nt.Wd, ws), body}} : Maybe<&2, Nt.Fun>}) ->
  {Nt.Turn.call(nf, u, ws, s, fs, f) == Nt.Turn.then(Nt.Ins.run(nf, body, ws, s, fs), f) : Nt.Turn}:
  -t1 = Nt.Turn.then(Nt.Ins.run(nf, body, ws, s, fs), f)
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, Nt.Fn.rt{u}), Some{Nt.Fun{Nt.Fn.rt{u}, List.length(&2, Nt.Wd, ws), body}}, hfind) :
    {Nt.Turn.then(Nt.Res.code(Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)), c => Nt.Ins.run(nf, c, ws, s, fs)), f) == t1 : Nt.Turn}
  %Equal.sym(Bool, Nat.is_eq(List.length(&2, Nt.Wd, ws), List.length(&2, Nt.Wd, ws)), True{}, K.eq.refl(List.length(&2, Nt.Wd, ws))) :
    {Nt.Turn.then(Nt.Res.code(Nt.Fun.code.if(_, body), c => Nt.Ins.run(nf, c, ws, s, fs)), f) == t1 : Nt.Turn}
  {==}

def turns.of.turn(+rs: Md.Bytes(), +t1: Nt.Turn, +t2: Nt.Turn, +nf: Nat, +prog: Nt.Program, e: {t1 == t2 : Nt.Turn}) ->
  {Nt.Program.turns(rs, t1, nf, prog) == Nt.Program.turns(rs, t2, nf, prog) : Nt.End}:
  Equal.cong(Nt.Turn, Nt.End, t => Nt.Program.turns(rs, t, nf, prog), t1, t2, e)

def turns.wrong(rs: Md.Bytes(), +nf: Nat, +prog: Nt.Program) -> {Nt.Program.turns(rs, Nt.Turn.wrong{}, nf, prog) == Nt.End.wrong{} : Nt.End}:
  match rs:
    case Nil{}: {==}
    case Con{_, _}: {==}

def turns.more(rs: Md.Bytes(), +nf: Nat, +prog: Nt.Program) -> {Nt.Program.turns(rs, Nt.Turn.more{}, nf, prog) == Nt.End.more{} : Nt.End}:
  match rs:
    case Nil{}: {==}
    case Con{_, _}: {==}

def turns.trap(rs: Md.Bytes(), +nf: Nat, +prog: Nt.Program) -> {Nt.Program.turns(rs, Nt.Turn.trap{}, nf, prog) == Nt.End.trap{} : Nt.End}:
  match rs:
    case Nil{}: {==}
    case Con{_, _}: {==}

def turns.memory(rs: Md.Bytes(), +nf: Nat, +prog: Nt.Program) -> {Nt.Program.turns(rs, Nt.Turn.memory{}, nf, prog) == Nt.End.memory{} : Nt.End}:
  match rs:
    case Nil{}: {==}
    case Con{_, _}: {==}

# Helper: status == Wd.num{2n} satisfies the 3 != premises of turn.after.run.none
def num2.ne(+n: Re.Nums, +c: U32, +hne: K.No(U32.is_eq(2, c)),
  +xl: U32, +xh: U32, +hrw: Re.Is(n, Nt.Wd.num{2n}, xl, xh)) ->
  K.No(U32.is_eq(xl, c) && U32.is_eq(xh, 0)):
  +exl = Tu.num.re.lo(n, 2n, xl, xh, hrw)
  +exh = Tu.num.re.hi(n, 2n, xl, xh, hrw)
  %Equal.sym(U32, xl, 2, exl) : K.No(U32.is_eq(_, c) && U32.is_eq(xh, 0))
  %Equal.sym(U32, xh, 0, exh) : K.No(U32.is_eq(2, c) && U32.is_eq(_, 0))
  %Equal.sym(Bool, U32.is_eq(2, c), False{}, hne) : K.No(_ && True{})
  {==}

def with.dup.block(-R: Type, +xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  p: K.P2(Bl.Block(xs, n, m, pc, kc), Bl.Block(xs, n, m, pc, kc)),
  k: Bl.Block(xs, n, m, pc, kc) -> Bl.Block(xs, n, m, pc, kc) -> R) -> R:
  (b1, b2) = p
  k(b1, b2)

def block.cast(+xs: List<&2, Cd.Instr>, +n1: Re.Nums, +n2: Re.Nums, +m1: Mm.Buffers, +m2: Mm.Buffers,
  +pc1: U32, +pc2: U32, +kc1: U32, +kc2: U32,
  en: {n1 == n2 : Re.Nums}, em: {m1 == m2 : Mm.Buffers}, epc: {pc1 == pc2 : U32}, ekc: {kc1 == kc2 : U32},
  h: Bl.Block(xs, n1, m1, pc1, kc1)) -> Bl.Block(xs, n2, m2, pc2, kc2):
  %en : Bl.Block(xs, _, m2, pc2, kc2)
  %em : Bl.Block(xs, n1, _, pc2, kc2)
  %epc : Bl.Block(xs, n1, m1, _, kc2)
  %ekc : Bl.Block(xs, n1, m1, pc1, _)
  h

# Dispatch on status word w_st returned by Rt.run
def turn.after.run.read0(rd: Maybe<&2, Re.Bs()>, +bound: Nat, +nf: Nat, +c_src: Rp.Source,
  +n: Re.Nums, +top: Nat, +two: U32, +ws2: List<&2, Nt.Wd>, +gs2: List<&2, Nt.Wd>, +pg2: Nat,
  +w_len: Nt.Wd, +w_adr: Nt.Wd, +bank: Bool, +x: Re.Bs(), +rs: Md.Bytes(),
  +cfg0: Md.Cfg, +cfg2: Md.Cfg, +m2: Mm.Buffers, +pc9: U32, +kc9: U32,
  +gs_0: List<&2, Maybe<&2, Nat>>, +gs_2: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +k_pre: Nat, +b_pre: Nat, +oks_pre: List<&2, Bool>,
  +ws_0: List<&2, Nt.Wd>, +gs_0_r: List<&2, Nt.Wd>, +pg_0: Nat,
  +htop5: Li.Le(5n, top), +hgs2: Li.Le(List.length(&2, Nt.Wd, gs2), 8n), +hpg2: Li.Le(1n, pg2),
  +hk_pre: L.Le(k_pre, b_pre), +hb_le: L.Le(Nat.add(b_pre, 9n), bound),
  +ecfg: {Md.Steps(k_pre, cfg0, most) == cfg2 : Md.Cfg},
  +hoat: OpenAllTrue(gs_0, oks_pre),
  +eturn: {Nt.Program.turn(nf, Rp.Source.program(c_src), x, Te.of3.of2(ws_0, gs_0_r, pg_0, most, oks_pre)) == Nt.Turn.read(rd, bs => Nt.Turn.halt{bs}) : Nt.Turn},
  erd: {Nt.Mem.read(ws2, pg2, Nt.Mem.get(ws2, 0n)) == rd : Maybe<&2, Re.Bs()>},
  r5_2: Ov.Reads(m2, 0, 5, 0),
  +hinv2: Sp.Inv(n, top, two, Te.of2.of2(ws2, gs2, pg2, most), [w_len, w_adr, Nt.Wd.num{0n}], Nil{}, bank, m2),
  hbl9: Bl.Block(Tu.Turn.tail(), n, m2, pc9, kc9),
  hat2: Aw.At(cfg2, m2, pc9, Fr.from_nat.of7(top, bank), Fr.from_nat.of5(top, bank), 0, two, 4294967295, gs_2, rs, qs)) ->
  SessionOut(bound, nf, Rp.Source.program(c_src), x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most):
  match rd erd eturn:
    case None{} _ et0:
      +prog = Rp.Source.program(c_src)
      (oks_pre, (hoat, Inl{Equal.trans(Nt.End,
        turns.of3(rs, nf, prog, x, ws_0, gs_0_r, pg_0, most, oks_pre),
        Nt.Program.turns(rs, Nt.Turn.wrong{}, nf, prog), Nt.End.wrong{},
        turns.of.turn(rs, turn.of3(nf, prog, x, ws_0, gs_0_r, pg_0, most, oks_pre), Nt.Turn.wrong{}, nf, prog, et0),
        turns.wrong(rs, nf, prog))}))
    case Some{+out} erd0 et0:
      +t12 = Fr.local.lt.end(0n, top, bank, 4n, {==}, htop5)
      +t11 = Fr.from_nat.of5(top, bank)
      +t9: Li.Hy = Li.F{Li.C{64n}, Li.V{0n}}
      -t8: Nt.End = Nt.End.halt{List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), Nil{}), out}
      +t6 = Fr.fp.ge64(0n, top, bank)
      +t5 = Li.le([top], [Li.F{Li.C{5n}, Li.V{0n}}], Li.C{4n}, Li.V{0n}, (htop5, {==}))
      -t4: Nt.End = Nt.End.halt{List.reverse(&2, Re.Bs(), qs), out}
      +t3: Cd.Instr = Cd.Instr{Ma.Op.host{}, Cd.Local(3n), Cd.Local(4n), 0, Cd.Word32.k{2}}
      -t2 = Tu.TurnHalt.at(9n, cfg2, qs, out, most)
      +prog = Rp.Source.program(c_src)
      -t1 = turns.of3(rs, nf, prog, x, ws_0, gs_0_r, pg_0, most, oks_pre)
      -t10 = End.prepend(qs, t1)
      {\{Tuple: +k => (-t7 = Md.Steps.of2(k_pre, k, cfg0, most); \{Tuple: hk => eh2 => (+e_end : {t1 == Nt.End.halt{Nil{}, out} : Nt.End} = Equal.trans(Nt.End, t1, Nt.Program.turns(rs, Nt.Turn.halt{out}, nf, prog), Nt.End.halt{Nil{}, out}, turns.of.turn(rs, turn.of3(nf, prog, x, ws_0, gs_0_r, pg_0, most, oks_pre), Nt.Turn.halt{out}, nf, prog, et0), {\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @rs2: Md.Bytes() -> {Nt.Program.turns(rs2, Nt.Turn.halt{out}, nf, prog) == Nt.End.halt{Nil{}, out} : Nt.End}}(rs)); +e_pre : {t10 == t4 : Nt.End} = Equal.trans(Nt.End, t10, t8, t4, (%e_end : {t10 == End.prepend(qs, _) : Nt.End}; {==}), (%K.app.nil(Re.Bs(), List.reverse(&2, Re.Bs(), qs)) : {t8 == Nt.End.halt{_, out} : Nt.End}; {==})); (oks_pre, (hoat, Inr{Inr{(Nat.add(k_pre, k), (K.le.trans(Nat.add(k_pre, k), Nat.add(b_pre, 9n), bound, Li.le.sum(k_pre, b_pre, k, 9n, hk_pre, hk), hb_le), (%Equal.sym(Nt.End, t10, t4, e_pre) : {t7 == Md.Cfg.end{Ls.End.outcome(_)} : Md.Cfg}; %eh2 : {t7 == _ : Md.Cfg}; %ecfg : {t7 == Md.Steps(k, _, most) : Md.Cfg}; Hs.steps.add(k_pre, k, cfg0, most))))}}))); \{}}); \{}} : @h2: t2 -> SessionOut(bound, nf, prog, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most)}((+pc10 = U32.add(pc9, 4); +kc10 = U32.add(kc9, 4); +pc11 = U32.add(pc10, 4); +kc11 = U32.add(kc10, 4); +pc12 = U32.add(pc11, 4); +kc12 = U32.add(kc11, 2); +pc16 = Te.add.of6(pc12); +kc16 = U32.add(U32.add(U32.add(U32.add(kc12, 2), 2), 0), 0); +s : Nt.State = Te.of2.of2(ws2, gs2, pg2, most); +vs : List<&2, Nt.Wd> = [w_len, w_adr, Nt.Wd.num{0n}]; +fp = Fr.Fp(0n, top, bank); +h3_top = Li.le([top], [Li.F{Li.C{5n}, Li.V{0n}}], Li.C{3n}, Li.V{0n}, (htop5, {==})); +h4_top = t5; Tu.with.split1(t2, Ma.Op.load{}, Cd.Zero(), Cd.Zero(), 0, Cd.Word32.k{3}, Tu.Turn.xs10(), n, m2, pc9, kc9, 4, {==}, hbl9, hbl92 => h10 => Tu.with.split1(t2, Ma.Op.load{}, Cd.Const(4, 0), Cd.Zero(), 0, Cd.Word32.k{4}, Tu.Turn.xs11(), n, m2, pc10, kc10, 4, {==}, h10, hbl10 => h11 => Tu.with.split1(t2, Ma.Op.no{Ma.Op.eq{}}, Cd.Local(2n), Cd.Const(0, 0), 0, Cd.Word32.k{20}, Tu.Turn.xs12(), n, m2, pc11, kc11, 2, {==}, h11, hbl11 => h12 => Tu.with.split1(t2, Ma.Op.host{}, Cd.Local(3n), Cd.Local(4n), 0, Cd.Word32.k{2}, Tu.Turn.xs17(), n, m2, pc16, kc16, 0, {==}, (+pc13 = U32.add(pc12, 4); +kc13 = U32.add(kc12, 2); +pc14 = U32.add(pc13, 4); +kc14 = U32.add(kc13, 2); +pc15 = U32.add(pc14, 4); +kc15 = U32.add(kc14, 0); Tu.turn.bl.s15to16(n, m2, pc15, kc15, Tu.turn.bl.s14to15(n, m2, pc14, kc14, Tu.turn.bl.s13to14(n, m2, pc13, kc13, Tu.turn.bl.s12to13(n, m2, pc12, kc12, h12))))), hbl16 => _ => Tu.turn.load.out.cps(t2, n, top, two, ws2, gs2, pg2, U32.to_nat(most), Nil{}, vs, bank, cfg2, m2, pc9, kc9, 4294967295, gs_2, rs, qs, most, htop5, hgs2, {==}, hpg2, r5_2, hinv2, hbl92, hbl10, hat2, +k1 => +m1 => +w0 => +w1 => +w2 => hk1 => r0_1 => r1_1 => +s3_1 => _ => r5_1 => +hinv1 => hloc3_1 => hloc4_1 => hat1 => Tu.turn.test.eq.cps(t2, True{}, n, top, two, s, vs, bank, 2n, Nt.Wd.num{0n}, 0, 0, 20, Nil{}, Md.Steps(k1, cfg2, most), m1, pc11, kc11, 4294967295, gs_2, rs, qs, most, hgs2, h3_top, {==}, r5_1, hinv1, Bl.block.same3([Te.Instr.no()], n, m2, m1, pc11, kc11, s3_1, hbl11), hat1, k2 => m22 => xl => xh => ws22 => hk2 => lw2 => hrw => s3_2 => r5_22 => hinv22 => hat22 => +exl = Tu.num.re.lo(n, 0n, xl, xh, hrw); +exh = Tu.num.re.hi(n, 0n, xl, xh, hrw); +hat2_j : Aw.At(Md.Steps.of3(k2, k1, cfg2, most), m22, U32.add(pc11, 20), U32.from_nat(fp), t11, 0, two, 4294967295, gs_2, rs, qs) = (%exl : Aw.At(Md.Steps.of3(k2, k1, cfg2, most), m22, Tes.Next(True{}, U32.is_eq(_, 0) && U32.is_eq(0, 0), pc11, 20), U32.from_nat(fp), t11, 0, two, 4294967295, gs_2, rs, qs); %exh : Aw.At(Md.Steps.of3(k2, k1, cfg2, most), m22, Tes.Next(True{}, U32.is_eq(xl, 0) && U32.is_eq(_, 0), pc11, 20), U32.from_nat(fp), t11, 0, two, 4294967295, gs_2, rs, qs); hat22); +hroom1 = Ce.inv.room(n, top, two, s, vs, Nil{}, bank, m1, hinv1); +hfit3 = Fr.room.fits(m1, top, Nat.add(fp, 3n), hroom1, Fr.local.lt.end(0n, top, bank, 3n, {==}, h4_top)); +hfit4 = Fr.room.fits(m1, top, Nat.add(fp, 4n), hroom1, t12); +hge6_3 = Li.le([fp], [t9], Li.C{6n}, Li.P{Li.V{0n}, Li.C{3n}}, (t6, {==})); +hge6_4 = Li.le([fp], [t9], Li.C{6n}, Li.P{Li.V{0n}, Li.C{4n}}, (t6, {==})); +hloc3_2 = Sta.holds.low(ws22, m1, m22, 0, Sta.At(Nat.add(fp, 3n)), w0, w1, lw2, Sta.at.far.lo(Nat.add(fp, 3n), hfit3, hge6_3), Sta.at.far.hi(Nat.add(fp, 3n), hfit3, hge6_3), hloc3_1); +hloc4_2 = Sta.holds.low(ws22, m1, m22, 0, Sta.At(Nat.add(fp, 4n)), w1, w2, lw2, Sta.at.far.lo(Nat.add(fp, 4n), hfit4, hge6_4), Sta.at.far.hi(Nat.add(fp, 4n), hfit4, hge6_4), hloc4_1); +r0_2 = Equal.trans(Maybe<&2, U32>, Mea.Read(m22, 1, 0), Mea.Read(m1, 1, 0), Some{w0}, Low.other(ws22, m1, m22, 1, 0, lw2, {==}), r0_1); +r1_2 = Equal.trans(Maybe<&2, U32>, Mea.Read(m22, 1, 1), Mea.Read(m1, 1, 1), Some{w1}, Low.other(ws22, m1, m22, 1, 1, lw2, {==}), r1_1); +hmem2 = Tu.inv.mem(n, top, two, ws2, gs2, pg2, U32.to_nat(most), Nil{}, vs, Nil{}, bank, m22, hinv22); +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m22, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m2, 3), s3_2, s3_1); +epc16 : {pc16 == U32.add(pc11, 20) : U32} = Gro.eq([], [pc11], Gro.G.a{Gro.G.a{Gro.G.a{Gro.G.a{Gro.G.a{Gro.G.v{0n}, Gro.G.k{4}}, Gro.G.k{4}}, Gro.G.k{4}}, Gro.G.k{4}}, Gro.G.k{4}}, Gro.G.a{Gro.G.v{0n}, Gro.G.k{20}}, {==}); Tu.mem.read.split(t2, ws2, pg2, Nt.Mem.get(ws2, 0n), out, erd0, out_a => out_len => eg0 => hhb => hmb => +ew0 = Tu.mem0.slot.lo(ws2, n, m22, out_a, out_len, w0, w1, hmem2, r0_2, r1_2, eg0); +ew1 = Tu.mem0.slot.hi(ws2, n, m22, out_a, out_len, w0, w1, hmem2, r0_2, r1_2, eg0); Tu.halt.pre(4n, 5n, cfg2, k1, qs, out, most, hk1, Tu.halt.pre(2n, 3n, Md.Steps(k1, cfg2, most), k2, qs, out, most, hk2, {\{Tuple: hcalm => \{Tuple: +hroom => \{Tuple: \{Tuple: _ => \{Tuple: hmem => \{Tuple: hcnt1 => _ => _ => (+fp2 = Fr.Fp(0n, top, bank); +alt = Fr.Alt(0n, top, bank); +h4_top2 = t5; +hfit32 = Fr.room.fits(m22, top, Nat.add(fp2, 3n), hroom, Fr.local.lt.end(0n, top, bank, 3n, {==}, h4_top2)); +hfit42 = Fr.room.fits(m22, top, Nat.add(fp2, 4n), hroom, t12); +hge6_32 = Li.le([fp2], [t9], Li.C{6n}, Li.P{Li.V{0n}, Li.C{3n}}, (t6, {==})); +hge6_42 = Li.le([fp2], [t9], Li.C{6n}, Li.P{Li.V{0n}, Li.C{4n}}, (t6, {==})); hsrv = Hs.host.serve(Md.Steps.of3(k2, k1, cfg2, most), m22, U32.add(pc11, 20), U32.from_nat(fp2), U32.from_nat(alt), 0, two, 4294967295, 2, Cd.Low8(out_a), w1, U32.from_nat(out_len), w2, gs_2, rs, qs, most, hcalm, r5_22, Tu.fp0.nz(m22, top, bank, hroom), hat2_j, +m12 => +ws0 => l0 => Tu.with.lows(Ste.Ins(m12, U32.add(pc11, 20), U32.from_nat(fp2), 70, 0, 2, Cd.Low8(out_a), w1, U32.from_nat(out_len), w2), ws0, m22, m12, l0, +l => (+h3_1 = Sta.holds.low(ws0, m22, m12, 0, Sta.At(Nat.add(fp2, 3n)), Cd.Low8(out_a), w1, l, Sta.at.far.lo(Nat.add(fp2, 3n), hfit32, hge6_32), Sta.at.far.hi(Nat.add(fp2, 3n), hfit32, hge6_32), (%ew0 : W.Holds(m22, 0, Sta.At(Nat.add(fp, 3n)), _, w1); hloc3_2)); +h4_1 = Sta.holds.low(ws0, m22, m12, 0, Sta.At(Nat.add(fp2, 4n)), U32.from_nat(out_len), w2, l, Sta.at.far.lo(Nat.add(fp2, 4n), hfit42, hge6_42), Sta.at.far.hi(Nat.add(fp2, 4n), hfit42, hge6_42), (%ew1 : W.Holds(m22, 0, Sta.At(Nat.add(fp, 4n)), _, w2); hloc4_2)); +hx = Tu.holds.local.arg(3n, fp2, 0, U32.add(pc11, 20), m12, Cd.Low8(out_a), w1, h3_1); +hy = Tu.holds.local.arg(4n, fp2, 0, U32.add(pc11, 20), m12, U32.from_nat(out_len), w2, h4_1); Tu.host.locs.ins(2, 3n, 4n, Nil{}, n, m12, U32.add(pc11, 20), kc16, U32.from_nat(fp2), Cd.Low8(out_a), w1, U32.from_nat(out_len), w2, hx, hy, Bl.block.same3(Con{t3, Nil{}}, n, m22, m12, U32.add(pc11, 20), kc16, Bl.same3.low(ws0, m22, m12, l), Bl.block.same3([t3], n, m2, m22, U32.add(pc11, 20), kc16, s3_all, Tu.block.norm.pc([t3], n, m2, pc16, U32.add(pc11, 20), kc16, epc16, hbl16))))))); Hs.serve.halt(Md.Steps.of3(k2, k1, cfg2, most), m22, U32.add(pc11, 20), U32.from_nat(fp2), U32.from_nat(alt), 0, two, 4294967295, Cd.Low8(out_a), U32.from_nat(out_len), out, gs_2, rs, qs, most, hsrv, +m5 => +ws5 => l5 => Tu.with.lows({Sv.Spirv.said(m5, Cd.Low8(out_a), U32.from_nat(out_len)) == Some{out} : Maybe<&2, Re.Bs()>}, ws5, m22, m5, l5, +l => Tu.output.said(ws2, pg2, out_a, out_len, out, n, m5, Tu.words.same.buf(ws2, n, m22, m5, 1, 0n, Ce.same.buf.low(ws5, m22, m5, 1, {==}, l), hmem), Sta.counts.low(ws5, m22, m5, 1, 16n, pg2, l, {==}, {==}, hcnt1), hhb, hmb)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+hinv3: Sp.Inv(n, top, two, Te.of2.of2(ws2, gs2, pg2, most), vs, Nil{}, bank, m22) -> Tu.TurnHalt.at(3n, Md.Steps.of3(k2, k1, cfg2, most), qs, out, most)}(hinv22))))))))))))

def turn.after.run.read3.cont(rs: Md.Bytes(), +fb: Nat,
  +nf: Nat, +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels, +at_turn: U32,
  +ws2: List<&2, Nt.Wd>, +gs2: List<&2, Nt.Wd>, +pg2: Nat,
  +bank: Bool, +x: Re.Bs(), +q_out: Re.Bs(),
  +cfg0: Md.Cfg, +cfg3: Md.Cfg, +m3: Mm.Buffers,
  +gs_0: List<&2, Maybe<&2, Nat>>, +gs_2: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +k03: Nat, +oks_pre: List<&2, Bool>,
  +ws_0: List<&2, Nt.Wd>, +gs_0_r: List<&2, Nt.Wd>, +pg_0: Nat,
  +hk03: L.Le(k03, TurnStepBound(fb)),
  +ec03: {Md.Steps(k03, cfg0, most) == cfg3 : Md.Cfg},
  +hgk02: Gr.GrantsKept(gs_0, gs_2), +hoat: OpenAllTrue(gs_0, oks_pre),
  +henv3: ProgEnv(c_src, ds, top, ps, ls, m3),
  hbl_turn3: Block.xs(ps, ls, m3, at_turn),
  +hsi3: StateInv(Re.Nums.trie(ps, ls), top, U32.mul(2, U32.from_nat(top)), ws2, gs2, pg2, U32.to_nat(most), Nil{}, Nil{}, Bool.not(bank), m3, most),
  r5_3: Ov.Reads(m3, 0, 5, 0),
  +hinv3: Sp.Inv(Re.Nums.trie(ps, ls), top, U32.mul(2, U32.from_nat(top)), Te.of2.of2(ws2, gs2, pg2, most), Nil{}, Nil{}, Bool.not(bank), m3),
  et0: @+tail: List<&2, Bool> ->
    {Nt.Program.turn(nf, Rp.Source.program(c_src), x, Te.State.of4(ws_0, gs_0_r, pg_0, most, oks_pre, tail)) ==
     Nt.Turn.ask{q_out, Te.of3.of2(ws2, gs2, pg2, most, tail)} : Nt.Turn},
  hat3: Aw.At(cfg3, m3, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, Bool.not(bank))), Fr.from_nat.of8(top, bank), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, rs, Con{q_out, qs}),
  next_turn: @+r: Re.Bs() -> @+rest: Md.Bytes() -> @+q_out2: Re.Bs() -> @+m_n: Mm.Buffers -> @+cfg_n: Md.Cfg ->
    @+ers: {rs == Con{r, rest} : Md.Bytes()} ->
    ProgEnv(c_src, ds, top, ps, ls, m_n) ->
    Block.xs(ps, ls, m_n, at_turn) ->
    StateInv(Re.Nums.trie(ps, ls), top, U32.mul(2, U32.from_nat(top)), ws2, gs2, pg2, U32.to_nat(most), Nil{}, Nil{}, Bool.not(bank), m_n, most) ->
    Aw.At(cfg_n, m_n, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, Bool.not(bank))), Fr.from_nat.of8(top, bank), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, Con{r, rest}, Con{q_out2, qs}) ->
    SessionOut(TurnsBound(rest, fb), nf, Rp.Source.program(c_src), r, rest, ws2, gs2, pg2, cfg_n, gs_2, Con{q_out2, qs}, most)) ->
  SessionOut(TurnsBound(rs, fb), nf, Rp.Source.program(c_src), x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most):
  match rs et0 hat3 next_turn:
    case Nil{} et0_0 hat3_0 _:
      -t3: Nt.End = Nt.End.yield{List.reverse(&2, Re.Bs(), Con{q_out, qs})}
      -t2: Nt.End = Nt.End.yield{List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), [q_out])}
      +prog = Rp.Source.program(c_src)
      +t5 = turn.of3(nf, prog, x, ws_0, gs_0_r, pg_0, most, oks_pre)
      -t1 = turns.of3(rs, nf, prog, x, ws_0, gs_0_r, pg_0, most, oks_pre)
      -t6 = End.prepend(qs, t1)
      +n : Re.Nums = Re.Nums.trie(ps, ls)
      +two = U32.mul(2, U32.from_nat(top))
      +tb = TurnStepBound(fb)
      {\{Tuple: +k => (-t4 = Md.Steps.of2(k03, k, cfg0, most); \{Tuple: hk => ey2 => (+et_nil : {t5 == Nt.Turn.ask{q_out, Te.of3.of2(ws2, gs2, pg2, most, rs)} : Nt.Turn} = (%K.app.nil(Bool, oks_pre) : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), _}) == Nt.Turn.ask{q_out, Te.of3.of2(ws2, gs2, pg2, most, rs)} : Nt.Turn}; et0_0(rs)); +e_end : {t1 == Nt.End.yield{[q_out]} : Nt.End} = turns.of.turn(rs, t5, Nt.Turn.ask{q_out, Te.of3.of2(ws2, gs2, pg2, most, rs)}, nf, prog, et_nil); +e_pre : {t6 == t3 : Nt.End} = Equal.trans(Nt.End, t6, t2, t3, (%e_end : {t6 == End.prepend(qs, _) : Nt.End}; {==}), (%K.app.nil(Re.Bs(), List.reverse(&2, Re.Bs(), Con{q_out, qs})) : {t2 == Nt.End.yield{_} : Nt.End}; %rev.con.app(q_out, qs, rs) : {t2 == Nt.End.yield{_} : Nt.End}; {==})); (oks_pre, (hoat, Inr{Inr{(Nat.add(k03, k), (Li.le.sum(k03, tb, k, 3n, hk03, hk), (%Equal.sym(Nt.End, t6, t3, e_pre) : {t4 == Md.Cfg.end{Ls.End.outcome(_)} : Md.Cfg}; %ey2 : {t4 == _ : Md.Cfg}; %ec03 : {t4 == Md.Steps(k, _, most) : Md.Cfg}; Hs.steps.add(k03, k, cfg0, most))))}}))); \{}}); \{}} : @h2: Tu.TurnYield.at(3n, cfg3, Con{q_out, qs}, most) -> SessionOut(TurnsBound(rs, fb), nf, prog, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most)}(Tu.turn.yield(Re.Nums.trie(ps, ls), top, two, Te.of3.of2(ws2, gs2, pg2, most, rs), Bool.not(bank), cfg3, m3, U32.add(at_turn, 1), Te.add.of8(at_turn), 4294967295, gs_2, Con{q_out, qs}, most, r5_3, hinv3, hbl_turn3, hat3_0))
    case Con{+r, +rest} et0_1 hat3_1 nt1:
      +t14 = Rp.Source.program(c_src)
      {\{Tuple: +oks_r => (+t13: Nt.Turn = Nt.Turn.ask{q_out, Te.of3.of2(ws2, gs2, pg2, most, oks_r)}; \{Tuple: hoat_r => \{Inl: ew => (+prog2 = t14; -t9 = Nt.End.after(q_out, turns.of3(rest, nf, prog2, r, ws2, gs2, pg2, most, oks_r)); +oks_all = List.append(&2, Bool, oks_pre, oks_r); +t11 = turn.of3(nf, prog2, x, ws_0, gs_0_r, pg_0, most, oks_all); -t19 = Nt.Program.turns(Con{r, rest}, t11, nf, prog2); +hoat_all = open_all_true.app(gs_0, gs_2, oks_pre, oks_r, hgk02, hoat, hoat_r); +et_step : {t19 == t9 : Nt.End} = turns.of.turn(Con{r, rest}, t11, t13, nf, prog2, et0_1(oks_r)); (oks_all, (hoat_all, Inl{Equal.trans(Nt.End, t19, t9, Nt.End.wrong{}, et_step, (%ew : {t9 == Nt.End.after(q_out, _) : Nt.End}; {==}))}))); \{Inr: \{Inl: \{Tuple: em => \{Tuple: +k_r => \{Tuple: vs_on => \{Tuple: mb_on => \{Tuple: b_on => \{Tuple: r_on => \{Tuple: hge_r => eon => (+prog2 = t14; -t10 = Nt.End.after(q_out, turns.of3(rest, nf, prog2, r, ws2, gs2, pg2, most, oks_r)); +oks_all = List.append(&2, Bool, oks_pre, oks_r); +t12 = turn.of3(nf, prog2, x, ws_0, gs_0_r, pg_0, most, oks_all); -t20 = Nt.Program.turns(Con{r, rest}, t12, nf, prog2); +hoat_all = open_all_true.app(gs_0, gs_2, oks_pre, oks_r, hgk02, hoat, hoat_r); +et_step : {t20 == t10 : Nt.End} = turns.of.turn(Con{r, rest}, t12, t13, nf, prog2, et0_1(oks_r)); (oks_all, (hoat_all, Inr{Inl{( Equal.trans(Nt.End, t20, t10, Nt.End.more{}, et_step, (%em : {t10 == Nt.End.after(q_out, _) : Nt.End}; {==})), (Nat.add(k03, k_r), (vs_on, (mb_on, (b_on, (r_on, (le.add.l(nf, k03, k_r, hge_r), (%eon : {Md.Steps.of2(k03, k_r, cfg0, most) == _ : Md.Cfg}; %ec03 : {Md.Steps.of2(k03, k_r, cfg0, most) == Md.Steps(k_r, _, most) : Md.Cfg}; Hs.steps.add(k03, k_r, cfg0, most)))))))))}}))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{Inr: \{Tuple: +k_r => (-t15 = Md.Steps.of2(k03, k_r, cfg0, most); \{Tuple: hk_r => edone => (+prog2 = t14; +t8 = turns.of3(rest, nf, prog2, r, ws2, gs2, pg2, most, oks_r); -t16 = End.prepend(Con{q_out, qs}, t8); +tb2 = TurnStepBound(fb); +oks_all = List.append(&2, Bool, oks_pre, oks_r); +t17 = turn.of3(nf, prog2, x, ws_0, gs_0_r, pg_0, most, oks_all); -t7 = Nt.Program.turns(Con{r, rest}, t17, nf, prog2); -t18 = End.prepend(qs, t7); +hoat_all = open_all_true.app(gs_0, gs_2, oks_pre, oks_r, hgk02, hoat, hoat_r); +et_step : {t7 == Nt.End.after(q_out, t8) : Nt.End} = turns.of.turn(Con{r, rest}, t17, t13, nf, prog2, et0_1(oks_r)); +e_pre2 : {t18 == t16 : Nt.End} = Equal.trans(Nt.End, t18, End.prepend(qs, Nt.End.after(q_out, t8)), t16, (%et_step : {t18 == End.prepend(qs, _) : Nt.End}; {==}), {\{Nt.End.halt: +reqs => out => (%rev.con.app(q_out, qs, reqs) : {Nt.End.halt{List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), Con{q_out, reqs}), out} == Nt.End.halt{_, out} : Nt.End}; {==}); \{Nt.End.yield: +reqs => (%rev.con.app(q_out, qs, reqs) : {Nt.End.yield{List.append(&2, Re.Bs(), List.reverse(&2, Re.Bs(), qs), Con{q_out, reqs})} == Nt.End.yield{_} : Nt.End}; {==}); \{Nt.End.memory: {==}; \{Nt.End.none: {==}; \{Nt.End.trap: {==}; \{Nt.End.wrong: {==}; \{Nt.End.more: {==}; \{}}}}}}}} : @e2: Nt.End -> {End.prepend(qs, Nt.End.after(q_out, e2)) == End.prepend(Con{q_out, qs}, e2) : Nt.End}}(t8)); (oks_all, (hoat_all, Inr{Inr{(Nat.add(k03, k_r), (Li.le.sum(k03, tb2, k_r, TurnsBound(rest, fb), hk03, hk_r), (%Equal.sym(Nt.End, t18, t16, e_pre2) : {t15 == Md.Cfg.end{Ls.End.outcome(_)} : Md.Cfg}; %edone : {t15 == _ : Md.Cfg}; %ec03 : {t15 == Md.Steps(k_r, _, most) : Md.Cfg}; Hs.steps.add(k03, k_r, cfg0, most))))}}))); \{}}); \{}}; \{}}}; \{}}}; \{}}); \{}} : @res2: SessionOut(TurnsBound(rest, fb), nf, t14, r, rest, ws2, gs2, pg2, cfg3, gs_2, Con{q_out, qs}, most) -> SessionOut(TurnsBound(Con{r, rest}, fb), nf, t14, x, Con{r, rest}, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most)}(nt1(r)(rest)(q_out)(m3)(cfg3)({==})(henv3)(hbl_turn3)(hsi3)(hat3_1))

def turn.after.run.wrong(+fb: Nat, +nf: Nat, +c_src: Rp.Source, +x: Re.Bs(), +rs: Md.Bytes(),
  +ws_0: List<&2, Nt.Wd>, +gs_0_r: List<&2, Nt.Wd>, +pg_0: Nat,
  +cfg0: Md.Cfg, +gs_0: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +oks_pre: List<&2, Bool>, +hoat: OpenAllTrue(gs_0, oks_pre),
  et0: @+tail: List<&2, Bool> ->
    {Nt.Program.turn(nf, Rp.Source.program(c_src), x, Te.State.of4(ws_0, gs_0_r, pg_0, most, oks_pre, tail)) == Nt.Turn.wrong{} : Nt.Turn}) ->
  SessionOut(TurnsBound(rs, fb), nf, Rp.Source.program(c_src), x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most):
  +prog = Rp.Source.program(c_src)
  +t1 = turn.of3(nf, prog, x, ws_0, gs_0_r, pg_0, most, oks_pre)
  +et_nil : {t1 == Nt.Turn.wrong{} : Nt.Turn} =
    (%K.app.nil(Bool, oks_pre) : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), _}) == Nt.Turn.wrong{} : Nt.Turn}; et0(Nil{}))
  (oks_pre, (hoat, Inl{Equal.trans(Nt.End,
    turns.of3(rs, nf, prog, x, ws_0, gs_0_r, pg_0, most, oks_pre),
    Nt.Program.turns(rs, Nt.Turn.wrong{}, nf, prog), Nt.End.wrong{},
    turns.of.turn(rs, t1, Nt.Turn.wrong{}, nf, prog, et_nil),
    turns.wrong(rs, nf, prog))}))

def turn.after.run.dispatch(w_st: Nt.Wd, +fb: Nat,
  +nf: Nat, +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels, +at_turn: U32,
  +ws2: List<&2, Nt.Wd>, +gs2: List<&2, Nt.Wd>, +pg2: Nat,
  +w_len: Nt.Wd, +w_adr: Nt.Wd, +bank: Bool, +x: Re.Bs(), +rs: Md.Bytes(),
  +cfg0: Md.Cfg, +cfg2: Md.Cfg, +m2: Mm.Buffers, +pc9: U32, +kc9: U32,
  +gs_0: List<&2, Maybe<&2, Nat>>, +gs_2: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +k_pre: Nat, +b_pre: Nat, +oks_pre: List<&2, Bool>,
  +ws_0: List<&2, Nt.Wd>, +gs_0_r: List<&2, Nt.Wd>, +pg_0: Nat,
  +htop5: Li.Le(5n, top), +hgs2: Li.Le(List.length(&2, Nt.Wd, gs2), 8n), +hpg2: Li.Le(1n, pg2),
  +hpl_turn: Re.Place.at(Re.Nums.trie(ps, ls), Lk.Fn.turn(), at_turn),
  hbl_turn: Block.xs(ps, ls, m2, at_turn),
  +hk_pre: L.Le(k_pre, b_pre), +hbp_le: L.Le(Nat.add(b_pre, 15n), TurnStepBound(fb)),
  +ecfg: {Md.Steps(k_pre, cfg0, most) == cfg2 : Md.Cfg},
  +hgk02: Gr.GrantsKept(gs_0, gs_2), +hoat: OpenAllTrue(gs_0, oks_pre),
  +fz2: Ce.FlatZero(m2, Te.length.of6(ws2)),
  +sb1_2: Gr.SizeBound(m2, 1, most), +sb2_2: Gr.SizeBound(m2, 2, most),
  +henv2: ProgEnv(c_src, ds, top, ps, ls, m2),
  eturn: @+tail: List<&2, Bool> ->
    {Nt.Program.turn(nf, Rp.Source.program(c_src), x, Te.State.of4(ws_0, gs_0_r, pg_0, most, oks_pre, tail)) ==
     Nt.Turn.status(w_st, Te.of3.of2(ws2, gs2, pg2, most, tail)) : Nt.Turn},
  r5_2: Ov.Reads(m2, 0, 5, 0),
  hinv2: Sp.Inv(Re.Nums.trie(ps, ls), top, U32.mul(2, U32.from_nat(top)), Te.of2.of2(ws2, gs2, pg2, most), [w_len, w_adr, w_st], Nil{}, bank, m2),
  hbl9: Bl.Block(Tu.Turn.tail(), Re.Nums.trie(ps, ls), m2, pc9, kc9),
  hat2: Aw.At(cfg2, m2, pc9, Fr.from_nat.of7(top, bank), Fr.from_nat.of5(top, bank), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, rs, qs),
  next_turn: @+r: Re.Bs() -> @+rest: Md.Bytes() -> @+q_out: Re.Bs() -> @+m3: Mm.Buffers -> @+cfg3: Md.Cfg ->
    @+ers: {rs == Con{r, rest} : Md.Bytes()} ->
    ProgEnv(c_src, ds, top, ps, ls, m3) ->
    Block.xs(ps, ls, m3, at_turn) ->
    StateInv(Re.Nums.trie(ps, ls), top, U32.mul(2, U32.from_nat(top)), ws2, gs2, pg2, U32.to_nat(most), Nil{}, Nil{}, Bool.not(bank), m3, most) ->
    Aw.At(cfg3, m3, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, Bool.not(bank))), Fr.from_nat.of8(top, bank), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, Con{r, rest}, Con{q_out, qs}) ->
    SessionOut(TurnsBound(rest, fb), nf, Rp.Source.program(c_src), r, rest, ws2, gs2, pg2, cfg3, gs_2, Con{q_out, qs}, most)) ->
  SessionOut(TurnsBound(rs, fb), nf, Rp.Source.program(c_src), x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most):
  match w_st eturn hinv2:
    case Nt.Wd.num{0n} et0 hi0:
      +t1 = Nt.Mem.read(ws2, pg2, Nt.Mem.get(ws2, 0n))
      -t2 = Nt.Turn.read(t1, bs => Nt.Turn.halt{bs})
      +prog = Rp.Source.program(c_src)
      +n : Re.Nums = Re.Nums.trie(ps, ls)
      +two = U32.mul(2, U32.from_nat(top))
      +tb = TurnStepBound(fb)
      +htb_le = tb.le.turns(rs, fb)
      +et_nil : {turn.of3(nf, prog, x, ws_0, gs_0_r, pg_0, most, oks_pre) == t2 : Nt.Turn} =
        (%K.app.nil(Bool, oks_pre) : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), _}) == t2 : Nt.Turn}; et0(Nil{}))
      +hb9 : L.Le(Nat.add(b_pre, 9n), TurnsBound(rs, fb)) =
        K.le.trans(Nat.add(b_pre, 9n), tb, TurnsBound(rs, fb),
          K.le.trans(Nat.add(b_pre, 9n), Nat.add(b_pre, 15n), tb, Li.le.sum(b_pre, b_pre, 9n, 15n, K.le.refl(b_pre), {==}), hbp_le), htb_le)
      turn.after.run.read0(t1, TurnsBound(rs, fb), nf, c_src,
        Re.Nums.trie(ps, ls), top, two, ws2, gs2, pg2, w_len, w_adr, bank, x, rs, cfg0, cfg2, m2, pc9, kc9, gs_0, gs_2, qs, most,
        k_pre, b_pre, oks_pre, ws_0, gs_0_r, pg_0, htop5, hgs2, hpg2, hk_pre, hb9, ecfg, hoat, et_nil, {==}, r5_2, hi0, hbl9, hat2)
    case Nt.Wd.num{1n} et0 hi0:
      +t5 = Fr.from_nat.of5(top, bank)
      -t4 = Tu.TurnOom.at(11n, cfg2, most)
      +t3 = Re.Nums.trie(ps, ls)
      +prog = Rp.Source.program(c_src)
      +t8 = turn.of3(nf, prog, x, ws_0, gs_0_r, pg_0, most, oks_pre)
      -t7 = turns.of3(rs, nf, prog, x, ws_0, gs_0_r, pg_0, most, oks_pre)
      +n : Re.Nums = t3
      +two = U32.mul(2, U32.from_nat(top))
      +tb = TurnStepBound(fb)
      +htb_le = tb.le.turns(rs, fb)
      with.oom(SessionOut(TurnsBound(rs, fb), nf, prog, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most),
        11n, cfg2, most,
        (+pc10 = U32.add(pc9, 4); +kc10 = U32.add(kc9, 4); +pc11 = U32.add(pc10, 4); +kc11 = U32.add(kc10, 4); +pc12 = U32.add(pc11, 4); +kc12 = U32.add(kc11, 2); +pc13 = U32.add(pc12, 4); +kc13 = U32.add(kc12, 2); +pc17 = Te.add.of6(pc13); +kc17 = U32.add(U32.add(U32.add(U32.add(kc13, 2), 0), 0), 0); +pc18 = U32.add(pc17, 4); +kc18 = U32.add(kc17, 0); +s : Nt.State = Te.of2.of2(ws2, gs2, pg2, most); +vs : List<&2, Nt.Wd> = [w_len, w_adr, Nt.Wd.num{1n}]; +fp = Fr.Fp(0n, top, bank); +h3_top = Li.le([top], [Li.F{Li.C{5n}, Li.V{0n}}], Li.C{3n}, Li.V{0n}, (htop5, {==})); Tu.with.split1(t4, Ma.Op.load{}, Cd.Zero(), Cd.Zero(), 0, Cd.Word32.k{3}, Tu.Turn.xs10(), t3, m2, pc9, kc9, 4, {==}, hbl9, hbl92 => h10 => Tu.with.split1(t4, Ma.Op.load{}, Cd.Const(4, 0), Cd.Zero(), 0, Cd.Word32.k{4}, Tu.Turn.xs11(), t3, m2, pc10, kc10, 4, {==}, h10, hbl10 => h11 => Tu.with.split1(t4, Ma.Op.no{Ma.Op.eq{}}, Cd.Local(2n), Cd.Const(0, 0), 0, Cd.Word32.k{20}, Tu.Turn.xs12(), t3, m2, pc11, kc11, 2, {==}, h11, hbl11 => h12 => Tu.with.split1(t4, Ma.Op.no{Ma.Op.eq{}}, Cd.Local(2n), Cd.Const(1, 0), 0, Cd.Word32.k{24}, Tu.Turn.xs13(), t3, m2, pc12, kc12, 2, {==}, h12, hbl12 => h13 => Tu.turn.load.out.cps(t4, t3, top, two, ws2, gs2, pg2, U32.to_nat(most), Nil{}, vs, bank, cfg2, m2, pc9, kc9, 4294967295, gs_2, rs, qs, most, htop5, hgs2, {==}, hpg2, r5_2, hi0, hbl92, hbl10, hat2, +k1 => +m1 => w0 => w1 => w2 => hk1 => _ => _ => +s3_1 => _ => r5_1 => hinv1 => _ => _ => hat1 => Tu.turn.test.eq.cps(t4, True{}, t3, top, two, s, vs, bank, 2n, Nt.Wd.num{1n}, 0, 0, 20, Nil{}, Md.Steps(k1, cfg2, most), m1, pc11, kc11, 4294967295, gs_2, rs, qs, most, hgs2, h3_top, {==}, r5_1, hinv1, Bl.block.same3([Te.Instr.no()], t3, m2, m1, pc11, kc11, s3_1, hbl11), hat1, k2 => m22 => xl1 => xh1 => _ => hk2 => _ => hrw1 => s3_2 => r5_22 => hinv2 => hat22 => +exl1 = Tu.num.re.lo(t3, 1n, xl1, xh1, hrw1); +exh1 = Tu.num.re.hi(t3, 1n, xl1, xh1, hrw1); +hat2_n : Aw.At(Md.Steps.of3(k2, k1, cfg2, most), m22, pc12, U32.from_nat(fp), t5, 0, two, 4294967295, gs_2, rs, qs) = (%exl1 : Aw.At(Md.Steps.of3(k2, k1, cfg2, most), m22, Tes.Next(True{}, U32.is_eq(_, 0) && U32.is_eq(0, 0), pc11, 20), U32.from_nat(fp), t5, 0, two, 4294967295, gs_2, rs, qs); %exh1 : Aw.At(Md.Steps.of3(k2, k1, cfg2, most), m22, Tes.Next(True{}, U32.is_eq(xl1, 0) && U32.is_eq(_, 0), pc11, 20), U32.from_nat(fp), t5, 0, two, 4294967295, gs_2, rs, qs); hat22); +s3_12 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m22, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m2, 3), s3_2, s3_1); Tu.turn.test.eq.cps(t4, True{}, t3, top, two, s, vs, bank, 2n, Nt.Wd.num{1n}, 1, 0, 24, Nil{}, Md.Steps.of3(k2, k1, cfg2, most), m22, pc12, kc12, 4294967295, gs_2, rs, qs, most, hgs2, h3_top, {==}, r5_22, hinv2, Bl.block.same3([Cd.Instr{Ma.Op.no{Ma.Op.eq{}}, Cd.Local(2n), Cd.Const(1, 0), 0, Cd.Word32.k{24}}], t3, m2, m22, pc12, kc12, s3_12, hbl12), hat2_n, k3 => m3 => xl2 => xh2 => _ => hk3 => _ => hrw2 => s3_3 => r5_3 => hinv3 => hat3 => +exl2 = Tu.num.re.lo(t3, 1n, xl2, xh2, hrw2); +exh2 = Tu.num.re.hi(t3, 1n, xl2, xh2, hrw2); +hat3_j : Aw.At(Md.Steps.Steps2(k3, k2, k1, cfg2, most), m3, U32.add(pc12, 24), U32.from_nat(fp), t5, 0, two, 4294967295, gs_2, rs, qs) = (%exl2 : Aw.At(Md.Steps.Steps2(k3, k2, k1, cfg2, most), m3, Tes.Next(True{}, U32.is_eq(_, 1) && U32.is_eq(0, 0), pc12, 24), U32.from_nat(fp), t5, 0, two, 4294967295, gs_2, rs, qs); %exh2 : Aw.At(Md.Steps.Steps2(k3, k2, k1, cfg2, most), m3, Tes.Next(True{}, U32.is_eq(xl2, 1) && U32.is_eq(_, 0), pc12, 24), U32.from_nat(fp), t5, 0, two, 4294967295, gs_2, rs, qs); hat3); +hcalm3 = Tu.inv.calm(t3, top, two, s, vs, Nil{}, bank, m3, hinv3); +hroom3 = Ce.inv.room(t3, top, two, s, vs, Nil{}, bank, m3, hinv3); +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m22, 3), Mm.Buffers.at(m2, 3), s3_3, s3_12); +epc18 : {pc18 == U32.add(pc12, 24) : U32} = Gro.eq([], [pc12], Gro.G.a{Gro.G.a{Gro.G.a{Gro.G.a{Gro.G.a{Gro.G.a{Gro.G.v{0n}, Gro.G.k{4}}, Gro.G.k{4}}, Gro.G.k{4}}, Gro.G.k{4}}, Gro.G.k{4}}, Gro.G.k{4}}, Gro.G.a{Gro.G.v{0n}, Gro.G.k{24}}, {==}); Tu.oom.pre(4n, 7n, cfg2, k1, most, hk1, Tu.oom.pre(2n, 5n, Md.Steps(k1, cfg2, most), k2, most, hk2, Tu.oom.pre(2n, 3n, Md.Steps.of3(k2, k1, cfg2, most), k3, most, hk3, Tu.turn.stop5(Md.Steps.Steps2(k3, k2, k1, cfg2, most), t3, m3, U32.add(pc12, 24), kc18, U32.from_nat(fp), t5, 0, two, 4294967295, Nil{}, gs_2, rs, qs, most, hcalm3, r5_3, Tu.fp0.nz(m3, top, bank, hroom3), Bl.block.same3(Tu.Turn.xs18(), t3, m2, m3, U32.add(pc12, 24), kc18, s3_all, Tu.block.norm.pc(Tu.Turn.xs18(), t3, m2, pc18, U32.add(pc12, 24), kc18, epc18, Tu.turn.bl.s17to18(t3, m2, pc17, kc17, Tu.turn.bl.s13to17(t3, m2, pc13, kc13, h13)))), hat3_j)))))))))))),
        +k_o => hk_o => eo =>
          (-t6 = Md.Steps.of2(k_pre, k_o, cfg0, most); +et_nil : {t8 == Nt.Turn.memory{} : Nt.Turn} =
            (%K.app.nil(Bool, oks_pre) : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), _}) == Nt.Turn.memory{} : Nt.Turn}; et0(Nil{}))
          +e_end = Equal.trans(Nt.End,
            t7,
            Nt.Program.turns(rs, Nt.Turn.memory{}, nf, prog), Nt.End.memory{},
            turns.of.turn(rs, t8, Nt.Turn.memory{}, nf, prog, et_nil),
            turns.memory(rs, nf, prog))
          +hb11 : L.Le(Nat.add(b_pre, 11n), TurnsBound(rs, fb)) =
            K.le.trans(Nat.add(b_pre, 11n), tb, TurnsBound(rs, fb),
              K.le.trans(Nat.add(b_pre, 11n), Nat.add(b_pre, 15n), tb, Li.le.sum(b_pre, b_pre, 11n, 15n, K.le.refl(b_pre), {==}), hbp_le), htb_le)
          (oks_pre, (hoat, Inr{Inr{(Nat.add(k_pre, k_o),
            (K.le.trans(Nat.add(k_pre, k_o), Nat.add(b_pre, 11n), TurnsBound(rs, fb), Li.le.sum(k_pre, b_pre, k_o, 11n, hk_pre, hk_o), hb11),
             (%Equal.sym(Nt.End, t7, Nt.End.memory{}, e_end) : {t6 == Md.Cfg.end{Ls.End.outcome(End.prepend(qs, _))} : Md.Cfg}; %eo : {t6 == _ : Md.Cfg}; %ecfg : {t6 == Md.Steps(k_o, _, most) : Md.Cfg}; Hs.steps.add(k_pre, k_o, cfg0, most))))}}))))
    case Nt.Wd.num{2n} et0 hi0:
      +t9 = Re.Nums.trie(ps, ls)
      +prog = Rp.Source.program(c_src)
      +t12 = turn.of3(nf, prog, x, ws_0, gs_0_r, pg_0, most, oks_pre)
      -t11 = turns.of3(rs, nf, prog, x, ws_0, gs_0_r, pg_0, most, oks_pre)
      +n : Re.Nums = t9
      +two = U32.mul(2, U32.from_nat(top))
      +tb = TurnStepBound(fb)
      +htb_le = tb.le.turns(rs, fb)
      {\{Tuple: +k => (-t10 = Md.Steps.of2(k_pre, k, cfg0, most); \{Tuple: hk => en2 => (+et_nil : {t12 == Nt.Turn.none{} : Nt.Turn} = (%K.app.nil(Bool, oks_pre) : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), _}) == Nt.Turn.none{} : Nt.Turn}; et0(Nil{})); +e_end = Equal.trans(Nt.End, t11, Nt.Program.turns(rs, Nt.Turn.none{}, nf, prog), Nt.End.none{}, turns.of.turn(rs, t12, Nt.Turn.none{}, nf, prog, et_nil), {\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @rs2: Md.Bytes() -> {Nt.Program.turns(rs2, Nt.Turn.none{}, nf, prog) == Nt.End.none{} : Nt.End}}(rs)); +hb13 : L.Le(Nat.add(b_pre, 13n), TurnsBound(rs, fb)) = K.le.trans(Nat.add(b_pre, 13n), tb, TurnsBound(rs, fb), K.le.trans(Nat.add(b_pre, 13n), Nat.add(b_pre, 15n), tb, Li.le.sum(b_pre, b_pre, 13n, 15n, K.le.refl(b_pre), {==}), hbp_le), htb_le); (oks_pre, (hoat, Inr{Inr{(Nat.add(k_pre, k), (K.le.trans(Nat.add(k_pre, k), Nat.add(b_pre, 13n), TurnsBound(rs, fb), Li.le.sum(k_pre, b_pre, k, 13n, hk_pre, hk), hb13), (%Equal.sym(Nt.End, t11, Nt.End.none{}, e_end) : {t10 == Md.Cfg.end{Ls.End.outcome(End.prepend(qs, _))} : Md.Cfg}; %en2 : {t10 == _ : Md.Cfg}; %ecfg : {t10 == Md.Steps(k, _, most) : Md.Cfg}; Hs.steps.add(k_pre, k, cfg0, most))))}}))); \{}}); \{}} : @h2: Tu.TurnTrap.at(13n, cfg2, most) -> SessionOut(TurnsBound(rs, fb), nf, prog, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most)}(Tu.turn.after.run.none(t9, top, two, ws2, gs2, pg2, U32.to_nat(most), Nil{}, w_len, w_adr, w_st, bank, cfg2, m2, pc9, kc9, 4294967295, gs_2, rs, qs, most, htop5, hgs2, hpg2, +xl => +xh => +hrw => num2.ne(t9, 0, {==}, xl, xh, hrw), +xl => +xh => +hrw => num2.ne(t9, 1, {==}, xl, xh, hrw), xl => xh => hrw => num2.ne(t9, 3, {==}, xl, xh, hrw), r5_2, hi0, hbl9, hat2))
    case Nt.Wd.num{3n} et0 hi0:
      +t16 = Rp.Source.program(c_src)
      +t15 = Fr.from_nat.of5(top, bank)
      +t14 = Re.Nums.trie(ps, ls)
      {\{None: et02 => _ => (+prog2 = t16; +t17 = turn.of3(nf, prog2, x, ws_0, gs_0_r, pg_0, most, oks_pre); +et_nil2 : {t17 == Nt.Turn.wrong{} : Nt.Turn} = (%K.app.nil(Bool, oks_pre) : {Nt.Program.turn(nf, prog2, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), _}) == Nt.Turn.wrong{} : Nt.Turn}; et02(Nil{})); (oks_pre, (hoat, Inl{Equal.trans(Nt.End, turns.of3(rs, nf, prog2, x, ws_0, gs_0_r, pg_0, most, oks_pre), Nt.Program.turns(rs, Nt.Turn.wrong{}, nf, prog2), Nt.End.wrong{}, turns.of.turn(rs, t17, Nt.Turn.wrong{}, nf, prog2, et_nil2), turns.wrong(rs, nf, prog2))}))); \{Some: +q_out2 => et02 => erd0 => (+prog2 = t16; +n2 : Re.Nums = t14; +two2 = U32.mul(2, U32.from_nat(top)); +tb2 = TurnStepBound(fb); with.ask(SessionOut(TurnsBound(rs, fb), nf, prog2, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most), 15n, n2, top, two2, at_turn, bank, Te.of2.of2(ws2, gs2, pg2, most), q_out2, cfg2, m2, 4294967295, gs_2, rs, qs, most, (+pc10 = U32.add(pc9, 4); +kc10 = U32.add(kc9, 4); +pc11 = U32.add(pc10, 4); +kc11 = U32.add(kc10, 4); +pc12 = U32.add(pc11, 4); +kc12 = U32.add(kc11, 2); +pc13 = U32.add(pc12, 4); +kc13 = U32.add(kc12, 2); +pc14 = U32.add(pc13, 4); +kc14 = U32.add(kc13, 2); +pc15 = U32.add(pc14, 4); +kc15 = U32.add(kc14, 0); +s : Nt.State = Te.of2.of2(ws2, gs2, pg2, most); -t13 = Tu.TurnAsk.at(15n, t14, top, two2, at_turn, bank, s, q_out2, cfg2, m2, 4294967295, gs_2, rs, qs, most); +vs : List<&2, Nt.Wd> = [w_len, w_adr, Nt.Wd.num{3n}]; +fp = Fr.Fp(0n, top, bank); +h3_top = Li.le([top], [Li.F{Li.C{5n}, Li.V{0n}}], Li.C{3n}, Li.V{0n}, (htop5, {==})); +h4_top = Li.le([top], [Li.F{Li.C{5n}, Li.V{0n}}], Li.C{4n}, Li.V{0n}, (htop5, {==})); Tu.with.split1(t13, Ma.Op.load{}, Cd.Zero(), Cd.Zero(), 0, Cd.Word32.k{3}, Tu.Turn.xs10(), t14, m2, pc9, kc9, 4, {==}, hbl9, hbl92 => h10 => Tu.with.split1(t13, Ma.Op.load{}, Cd.Const(4, 0), Cd.Zero(), 0, Cd.Word32.k{4}, Tu.Turn.xs11(), t14, m2, pc10, kc10, 4, {==}, h10, hbl10 => h11 => Tu.with.split1(t13, Ma.Op.no{Ma.Op.eq{}}, Cd.Local(2n), Cd.Const(0, 0), 0, Cd.Word32.k{20}, Tu.Turn.xs12(), t14, m2, pc11, kc11, 2, {==}, h11, hbl11 => h12 => Tu.with.split1(t13, Ma.Op.no{Ma.Op.eq{}}, Cd.Local(2n), Cd.Const(1, 0), 0, Cd.Word32.k{24}, Tu.Turn.xs13(), t14, m2, pc12, kc12, 2, {==}, h12, hbl12 => h13 => Tu.with.split1(t13, Ma.Op.eq{}, Cd.Local(2n), Cd.Const(3, 0), 0, Cd.Word32.k{16}, Tu.Turn.xs14(), t14, m2, pc13, kc13, 2, {==}, h13, hbl13 => h14 => Tu.with.split1(t13, Ma.Op.host{}, Cd.Local(3n), Cd.Local(4n), 0, Cd.Word32.k{3}, Tu.Turn.xs15(), t14, m2, pc14, kc14, 0, {==}, h14, hbl14 => h15 => Tu.with.split1(t13, Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.fn{Lk.Fn.turn()}, Tu.Turn.xs16(), t14, m2, pc15, kc15, 0, {==}, h15, hbl15 => _ => Tu.turn.load.out.cps(t13, t14, top, two2, ws2, gs2, pg2, U32.to_nat(most), Nil{}, vs, bank, cfg2, m2, pc9, kc9, 4294967295, gs_2, rs, qs, most, htop5, hgs2, {==}, hpg2, r5_2, hi0, hbl92, hbl10, hat2, +k1 => +m1 => +w0 => +w1 => +w2 => hk1 => r0_1 => r1_1 => +s3_1 => sm1 => r5_1 => +hinv1 => hloc3_1 => hloc4_1 => hat1 => Tu.turn.test.eq.cps(t13, True{}, t14, top, two2, s, vs, bank, 2n, Nt.Wd.num{3n}, 0, 0, 20, Nil{}, Md.Steps(k1, cfg2, most), m1, pc11, kc11, 4294967295, gs_2, rs, qs, most, hgs2, h3_top, {==}, r5_1, hinv1, Bl.block.same3([Te.Instr.no()], t14, m2, m1, pc11, kc11, s3_1, hbl11), hat1, k2 => m22 => xl1 => xh1 => ws22 => hk2 => lw2 => hrw1 => s3_2 => r5_22 => hinv2 => hat22 => +exl1 = Tu.num.re.lo(t14, 3n, xl1, xh1, hrw1); +exh1 = Tu.num.re.hi(t14, 3n, xl1, xh1, hrw1); +hat2_n : Aw.At(Md.Steps.of3(k2, k1, cfg2, most), m22, pc12, U32.from_nat(fp), t15, 0, two2, 4294967295, gs_2, rs, qs) = (%exl1 : Aw.At(Md.Steps.of3(k2, k1, cfg2, most), m22, Tes.Next(True{}, U32.is_eq(_, 0) && U32.is_eq(0, 0), pc11, 20), U32.from_nat(fp), t15, 0, two2, 4294967295, gs_2, rs, qs); %exh1 : Aw.At(Md.Steps.of3(k2, k1, cfg2, most), m22, Tes.Next(True{}, U32.is_eq(xl1, 0) && U32.is_eq(_, 0), pc11, 20), U32.from_nat(fp), t15, 0, two2, 4294967295, gs_2, rs, qs); hat22); +s3_12 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m22, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m2, 3), s3_2, s3_1); Tu.turn.test.eq.cps(t13, True{}, t14, top, two2, s, vs, bank, 2n, Nt.Wd.num{3n}, 1, 0, 24, Nil{}, Md.Steps.of3(k2, k1, cfg2, most), m22, pc12, kc12, 4294967295, gs_2, rs, qs, most, hgs2, h3_top, {==}, r5_22, hinv2, Bl.block.same3([Cd.Instr{Ma.Op.no{Ma.Op.eq{}}, Cd.Local(2n), Cd.Const(1, 0), 0, Cd.Word32.k{24}}], t14, m2, m22, pc12, kc12, s3_12, hbl12), hat2_n, k3 => m3 => xl2 => xh2 => ws3 => hk3 => lw3 => hrw2 => s3_3 => r5_3 => hinv3 => hat3 => +exl2 = Tu.num.re.lo(t14, 3n, xl2, xh2, hrw2); +exh2 = Tu.num.re.hi(t14, 3n, xl2, xh2, hrw2); +hat3_n : Aw.At(Md.Steps.Steps2(k3, k2, k1, cfg2, most), m3, pc13, U32.from_nat(fp), t15, 0, two2, 4294967295, gs_2, rs, qs) = (%exl2 : Aw.At(Md.Steps.Steps2(k3, k2, k1, cfg2, most), m3, Tes.Next(True{}, U32.is_eq(_, 1) && U32.is_eq(0, 0), pc12, 24), U32.from_nat(fp), t15, 0, two2, 4294967295, gs_2, rs, qs); %exh2 : Aw.At(Md.Steps.Steps2(k3, k2, k1, cfg2, most), m3, Tes.Next(True{}, U32.is_eq(xl2, 1) && U32.is_eq(_, 0), pc12, 24), U32.from_nat(fp), t15, 0, two2, 4294967295, gs_2, rs, qs); hat3); +s3_13 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m22, 3), Mm.Buffers.at(m2, 3), s3_3, s3_12); Tu.turn.test.eq.cps(t13, False{}, t14, top, two2, s, vs, bank, 2n, Nt.Wd.num{3n}, 3, 0, 16, Nil{}, Md.Steps.Steps2(k3, k2, k1, cfg2, most), m3, pc13, kc13, 4294967295, gs_2, rs, qs, most, hgs2, h3_top, {==}, r5_3, hinv3, Bl.block.same3([Cd.Instr{Ma.Op.eq{}, Cd.Local(2n), Cd.Const(3, 0), 0, Cd.Word32.k{16}}], t14, m2, m3, pc13, kc13, s3_13, hbl13), hat3_n, k4 => m4 => xl3 => xh3 => ws4 => hk4 => lw4 => hrw3 => s3_4 => r5_4 => hinv4 => hat4 => +exl3 = Tu.num.re.lo(t14, 3n, xl3, xh3, hrw3); +exh3 = Tu.num.re.hi(t14, 3n, xl3, xh3, hrw3); +hat4_n : Aw.At(Md.Steps.Steps22(k4, k3, k2, k1, cfg2, most), m4, pc14, U32.from_nat(fp), t15, 0, two2, 4294967295, gs_2, rs, qs) = (%exl3 : Aw.At(Md.Steps.Steps22(k4, k3, k2, k1, cfg2, most), m4, Tes.Next(False{}, U32.is_eq(_, 3) && U32.is_eq(0, 0), pc13, 16), U32.from_nat(fp), t15, 0, two2, 4294967295, gs_2, rs, qs); %exh3 : Aw.At(Md.Steps.Steps22(k4, k3, k2, k1, cfg2, most), m4, Tes.Next(False{}, U32.is_eq(xl3, 3) && U32.is_eq(_, 0), pc13, 16), U32.from_nat(fp), t15, 0, two2, 4294967295, gs_2, rs, qs); hat4); +lw14 = Low.join(ws22, List.append(&2, Low.Low, ws3, ws4), m1, m22, m4, lw2, Low.join(ws3, ws4, m22, m3, m4, lw3, lw4)); +ws14 = List.append(&2, Low.Low, ws22, List.append(&2, Low.Low, ws3, ws4)); +hroom1 = Ce.inv.room(t14, top, two2, s, vs, Nil{}, bank, m1, hinv1); +hfit3 = Fr.room.fits(m1, top, Nat.add(fp, 3n), hroom1, Fr.local.lt.end(0n, top, bank, 3n, {==}, h4_top)); +hfit4 = Fr.room.fits(m1, top, Nat.add(fp, 4n), hroom1, Fr.local.lt.end(0n, top, bank, 4n, {==}, htop5)); +hge6_3 = Li.le([fp], [Li.F{Li.C{64n}, Li.V{0n}}], Li.C{6n}, Li.P{Li.V{0n}, Li.C{3n}}, (Fr.fp.ge64(0n, top, bank), {==})); +hge6_4 = Li.le([fp], [Li.F{Li.C{64n}, Li.V{0n}}], Li.C{6n}, Li.P{Li.V{0n}, Li.C{4n}}, (Fr.fp.ge64(0n, top, bank), {==})); +hloc3_4 = Sta.holds.low(ws14, m1, m4, 0, Sta.At(Nat.add(fp, 3n)), w0, w1, lw14, Sta.at.far.lo(Nat.add(fp, 3n), hfit3, hge6_3), Sta.at.far.hi(Nat.add(fp, 3n), hfit3, hge6_3), hloc3_1); +hloc4_4 = Sta.holds.low(ws14, m1, m4, 0, Sta.At(Nat.add(fp, 4n)), w1, w2, lw14, Sta.at.far.lo(Nat.add(fp, 4n), hfit4, hge6_4), Sta.at.far.hi(Nat.add(fp, 4n), hfit4, hge6_4), hloc4_1); +r0_4 = Equal.trans(Maybe<&2, U32>, Mea.Read(m4, 1, 0), Mea.Read(m1, 1, 0), Some{w0}, Low.other(ws14, m1, m4, 1, 0, lw14, {==}), r0_1); +r1_4 = Equal.trans(Maybe<&2, U32>, Mea.Read(m4, 1, 1), Mea.Read(m1, 1, 1), Some{w1}, Low.other(ws14, m1, m4, 1, 1, lw14, {==}), r1_1); +hmem4 = Tu.inv.mem(t14, top, two2, ws2, gs2, pg2, U32.to_nat(most), Nil{}, vs, Nil{}, bank, m4, hinv4); +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m4, 3), Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), s3_4, s3_13); Tu.mem.read.split(t13, ws2, pg2, Nt.Mem.get(ws2, 0n), q_out2, erd0, out_a => out_len => eg0 => hhb => hmb => +ew0 = Tu.mem0.slot.lo(ws2, t14, m4, out_a, out_len, w0, w1, hmem4, r0_4, r1_4, eg0); +ew1 = Tu.mem0.slot.hi(ws2, t14, m4, out_a, out_len, w0, w1, hmem4, r0_4, r1_4, eg0); Tu.ask.pre(4n, 11n, t14, top, two2, at_turn, bank, s, q_out2, cfg2, k1, m2, m1, 4294967295, gs_2, rs, qs, most, hk1, s3_1, sm1, Tu.ask.pre(2n, 9n, t14, top, two2, at_turn, bank, s, q_out2, Md.Steps(k1, cfg2, most), k2, m1, m22, 4294967295, gs_2, rs, qs, most, hk2, s3_2, Tu.same_mem.low(ws22, m1, m22, lw2), Tu.ask.pre(2n, 7n, t14, top, two2, at_turn, bank, s, q_out2, Md.Steps.of3(k2, k1, cfg2, most), k3, m22, m3, 4294967295, gs_2, rs, qs, most, hk3, s3_3, Tu.same_mem.low(ws3, m22, m3, lw3), Tu.ask.pre(2n, 5n, t14, top, two2, at_turn, bank, s, q_out2, Md.Steps.Steps2(k3, k2, k1, cfg2, most), k4, m3, m4, 4294967295, gs_2, rs, qs, most, hk4, s3_4, Tu.same_mem.low(ws4, m3, m4, lw4), Tu.turn.host.ask.jump(t14, top, two2, at_turn, ws2, gs2, pg2, U32.to_nat(most), Nil{}, vs, bank, out_a, out_len, w1, w2, q_out2, Md.Steps.Steps22(k4, k3, k2, k1, cfg2, most), m4, pc14, kc14, 4294967295, gs_2, rs, qs, most, htop5, hgs2, h3_top, hpl_turn, hhb, hmb, r5_4, hinv4, (%ew0 : W.Holds(m4, 0, Sta.At(Nat.add(fp, 3n)), _, w1); hloc3_4), (%ew1 : W.Holds(m4, 0, Sta.At(Nat.add(fp, 4n)), _, w2); hloc4_4), Bl.block.same3([Cd.Instr{Ma.Op.host{}, Cd.Local(3n), Cd.Local(4n), 0, Cd.Word32.k{3}}], t14, m2, m4, pc14, kc14, s3_all, hbl14), Bl.block.same3([Te.Instr.jump()], t14, m2, m4, pc15, kc15, s3_all, hbl15), hat4_n)))))))))))))))))), +k_a => +m32 => hk_a => +s3_a => sm_a => +r5_3 => +hinv3 => hat3 => (+t18 = Md.Steps(k_a, cfg2, most); (+k03 = Nat.add(k_pre, k_a); +hk03 : L.Le(k03, tb2) = K.le.trans(k03, Nat.add(b_pre, 15n), tb2, Li.le.sum(k_pre, b_pre, k_a, 15n, hk_pre, hk_a), hbp_le); +ec03 : {Md.Steps(k03, cfg0, most) == t18 : Md.Cfg} = Equal.trans(Md.Cfg, Md.Steps(k03, cfg0, most), Md.Steps.of3(k_a, k_pre, cfg0, most), t18, Hs.steps.add(k_pre, k_a, cfg0, most), Equal.cong(Md.Cfg, Md.Cfg, c2 => Md.Steps(k_a, c2, most), Md.Steps(k_pre, cfg0, most), cfg2, ecfg)); hbl_turn3 = Bl.block.same3(Tu.Out.xs(Lk.Turn.out()), t14, m2, m32, U32.add(at_turn, 1), Te.add.of8(at_turn), s3_a, hbl_turn); +hsi3 = state_inv.same_mem(n2, top, two2, ws2, gs2, pg2, U32.to_nat(most), Nil{}, Nil{}, Bool.not(bank), m2, m32, most, sm_a, fz2, sb1_2, sb2_2, hpg2, hgs2, hinv3, r5_3); turn.after.run.read3.cont(rs, fb, nf, c_src, ds, top, ps, ls, at_turn, ws2, gs2, pg2, bank, x, q_out2, cfg0, t18, m32, gs_0, gs_2, qs, most, k03, oks_pre, ws_0, gs_0_r, pg_0, hk03, ec03, hgk02, hoat, prog_env.same3(c_src, ds, top, ps, ls, m2, m32, s3_a, henv2), hbl_turn3, hsi3, r5_3, hinv3, et02, hat3, next_turn))))); \{}}} : @rd2: Maybe<&2, Re.Bs()> -> @eturn2: (@+tail2: List<&2, Bool> -> {Nt.Program.turn(nf, t16, x, Te.State.of4(ws_0, gs_0_r, pg_0, most, oks_pre, tail2)) == Nt.Turn.read(rd2, bs2 => Nt.Turn.ask{bs2, Te.of3.of2(ws2, gs2, pg2, most, tail2)}) : Nt.Turn}) -> @erd2: {Nt.Mem.read(ws2, pg2, Nt.Mem.get(ws2, 0n)) == rd2 : Maybe<&2, Re.Bs()>} -> SessionOut(TurnsBound(rs, fb), nf, t16, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most)}(Nt.Mem.read(ws2, pg2, Nt.Mem.get(ws2, 0n)), et0, {==})
    case Nt.Wd.num{4n+_} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.ptr{_, _, _, _} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.ctor{_} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.odd{_} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.lab{_} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.rfl{} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.opq{} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.nil{} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.nat{_} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.word{_, _} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.u32{_} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.fun{_} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.exp{_} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.none{} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.hdr{_, _} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.fwd{_} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.adr{_} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.arr{_, _, _, _} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.flat{_, _} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.slot{_, _} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)
    case Nt.Wd.raw{_} et0 _:
      turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_pre, hoat, et0)

# Handling Rt.run's CallOut
def turn.after.run.call(+fb: Nat,
  +nf: Nat, +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels, +at_turn: U32,
  +body_run: Nt.Ins, +ws1: List<&2, Nt.Wd>, +gs1: List<&2, Nt.Wd>, +pg1: Nat,
  +a0: Nat, +bank: Bool, +x: Re.Bs(), +rs: Md.Bytes(),
  +cfg0: Md.Cfg, +cfg_r: Md.Cfg, +m_r: Mm.Buffers, +pc8: U32, +pc9: U32, +kc9: U32,
  +gs_0: List<&2, Maybe<&2, Nat>>, +gs_1: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +k_pre: Nat, +b_pre: Nat, +oks_1: List<&2, Bool>,
  +ws_0: List<&2, Nt.Wd>, +gs_0_r: List<&2, Nt.Wd>, +pg_0: Nat,
  +htop5: Li.Le(5n, top),
  +hpl_turn: Re.Place.at(Re.Nums{ps, Lk.Labels.trie(ls)}, Lk.Fn.turn(), at_turn),
  hbl_turn_r: Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m_r, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)),
  hbl9_r: Bl.Block(Tu.Turn.tail(), Re.Nums{ps, Lk.Labels.trie(ls)}, m_r, pc9, kc9),
  +epc9: {U32.add(pc8, 4) == pc9 : U32},
  +hk_pre: L.Le(k_pre, b_pre), +hbp_le: L.Le(Nat.add(Nat.add(b_pre, fb), 15n), TurnStepBound(fb)),
  +ecfg: {Md.Steps(k_pre, cfg0, most) == cfg_r : Md.Cfg},
  +hgk01: Gr.GrantsKept(gs_0, gs_1), +hoat1: OpenAllTrue(gs_0, oks_1),
  +henv_r: ProgEnv(c_src, ds, top, ps, ls, m_r),
  eturn: @+tail: List<&2, Bool> ->
    {Nt.Program.turn(nf, Rp.Source.program(c_src), x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_1, tail)}) ==
     Nt.Turn.then(Nt.Ins.run(nf, body_run, [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
       Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, U32.to_nat(most), tail}, Program.funs(c_src)), st => t3 => Nt.Turn.status(st, t3)) : Nt.Turn},
  hcall: CallOut(fb, nf, Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)),
    bank, pc8, body_run, [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}], [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}],
    Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, Program.funs(c_src), cfg_r, m_r, gs_1, rs, qs, most),
  next_turn: @+r: Re.Bs() -> @+rest: Md.Bytes() -> @+q_out: Re.Bs() -> @+ws2: List<&2, Nt.Wd> -> @+gs2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+m3: Mm.Buffers -> @+gs_2: List<&2, Maybe<&2, Nat>> -> @+cfg3: Md.Cfg ->
    @+ers: {rs == Con{r, rest} : Md.Bytes()} ->
    ProgEnv(c_src, ds, top, ps, ls, m3) ->
    Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m3, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)) ->
    StateInv(Re.Nums{ps, Lk.Labels.trie(ls)}, top, U32.mul(2, U32.from_nat(top)), ws2, gs2, pg2, U32.to_nat(most), Nil{}, Nil{}, Bool.not(bank), m3, most) ->
    Aw.At(cfg3, m3, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, Bool.not(bank))), U32.from_nat(Fr.Alt(0n, top, Bool.not(bank))), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, Con{r, rest}, Con{q_out, qs}) ->
    SessionOut(TurnsBound(rest, fb), nf, Rp.Source.program(c_src), r, rest, ws2, gs2, pg2, cfg3, gs_2, Con{q_out, qs}, most)) ->
  SessionOut(TurnsBound(rs, fb), nf, Rp.Source.program(c_src), x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most):
  match hcall:
    case Tuple{+oks_2, Inl{Tuple{hoat2, ew}}}:
      +prog = Rp.Source.program(c_src)
      +fs = Program.funs(c_src)
      +oks_12 = List.append(&2, Bool, oks_1, oks_2)
      +et_w : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}) == Nt.Turn.wrong{} : Nt.Turn} =
        %ew : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}) == Nt.Turn.then(_, st => t3 => Nt.Turn.status(st, t3)) : Nt.Turn}
        eturn(oks_2)
      (oks_12, (open_all_true.app(gs_0, gs_1, oks_1, oks_2, hgk01, hoat1, hoat2),
        Inl{Equal.trans(Nt.End,
          Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}), nf, prog),
          Nt.Program.turns(rs, Nt.Turn.wrong{}, nf, prog), Nt.End.wrong{},
          turns.of.turn(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}), Nt.Turn.wrong{}, nf, prog, et_w),
          turns.wrong(rs, nf, prog))}))
    case Tuple{+oks_2, Inr{Inl{Tuple{hoat2, Tuple{em, Tuple{+k_m, Tuple{+vs_on, Tuple{+mb_on, Tuple{+b_on, Tuple{+r_on, Tuple{hge_m, eon}}}}}}}}}}}:
      +prog = Rp.Source.program(c_src)
      +fs = Program.funs(c_src)
      +oks_12 = List.append(&2, Bool, oks_1, oks_2)
      +et_m : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}) == Nt.Turn.more{} : Nt.Turn} =
        %em : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}) == Nt.Turn.then(_, st => t3 => Nt.Turn.status(st, t3)) : Nt.Turn}
        eturn(oks_2)
      (oks_12, (open_all_true.app(gs_0, gs_1, oks_1, oks_2, hgk01, hoat1, hoat2),
        Inr{Inl{(
          Equal.trans(Nt.End,
            Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}), nf, prog),
            Nt.Program.turns(rs, Nt.Turn.more{}, nf, prog), Nt.End.more{},
            turns.of.turn(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}), Nt.Turn.more{}, nf, prog, et_m),
            turns.more(rs, nf, prog)),
          (Nat.add(k_pre, k_m), (vs_on, (mb_on, (b_on, (r_on, (le.add.l(nf, k_pre, k_m, hge_m),
            (%eon : {Md.Steps(Nat.add(k_pre, k_m), cfg0, most) == _ : Md.Cfg}; %ecfg : {Md.Steps(Nat.add(k_pre, k_m), cfg0, most) == Md.Steps(k_m, _, most) : Md.Cfg}; Hs.steps.add(k_pre, k_m, cfg0, most)))))))))}}))
    case Tuple{+oks_2, Inr{Inr{Inl{Tuple{hoat2, Tuple{etrap, Tuple{+k_t, Tuple{hk_t, et_cfg}}}}}}}}:
      +prog = Rp.Source.program(c_src)
      +fs = Program.funs(c_src)
      +tb = TurnStepBound(fb)
      +htb_le = tb.le.turns(rs, fb)
      +oks_12 = List.append(&2, Bool, oks_1, oks_2)
      +et_tr : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}) == Nt.Turn.trap{} : Nt.Turn} =
        %etrap : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}) == Nt.Turn.then(_, st => t3 => Nt.Turn.status(st, t3)) : Nt.Turn}
        eturn(oks_2)
      +e_end = Equal.trans(Nt.End,
        Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}), nf, prog),
        Nt.Program.turns(rs, Nt.Turn.trap{}, nf, prog), Nt.End.trap{},
        turns.of.turn(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}), Nt.Turn.trap{}, nf, prog, et_tr),
        turns.trap(rs, nf, prog))
      +hb_tr : L.Le(Nat.add(b_pre, fb), TurnsBound(rs, fb)) =
        K.le.trans(Nat.add(b_pre, fb), tb, TurnsBound(rs, fb),
          K.le.trans(Nat.add(b_pre, fb), Nat.add(Nat.add(b_pre, fb), 15n), tb,
            le.add.r(Nat.add(b_pre, fb), Nat.add(b_pre, fb), 15n, K.le.refl(Nat.add(b_pre, fb))), hbp_le), htb_le)
      (oks_12, (open_all_true.app(gs_0, gs_1, oks_1, oks_2, hgk01, hoat1, hoat2),
        Inr{Inr{(Nat.add(k_pre, k_t),
          (K.le.trans(Nat.add(k_pre, k_t), Nat.add(b_pre, fb), TurnsBound(rs, fb),
             Li.le.sum(k_pre, b_pre, k_t, fb, hk_pre, hk_t), hb_tr),
           (%Equal.sym(Nt.End, Nt.Program.turns(rs, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}), nf, prog), Nt.End.trap{}, e_end) : {Md.Steps(Nat.add(k_pre, k_t), cfg0, most) == Md.Cfg.end{Ls.End.outcome(End.prepend(qs, _))} : Md.Cfg}; %et_cfg : {Md.Steps(Nat.add(k_pre, k_t), cfg0, most) == _ : Md.Cfg}; %ecfg : {Md.Steps(Nat.add(k_pre, k_t), cfg0, most) == Md.Steps(k_t, _, most) : Md.Cfg}; Hs.steps.add(k_pre, k_t, cfg0, most))))}}))
    case Tuple{+oks_2, Inr{Inr{Inr{Tuple{+w_st, Tuple{+ws2, Tuple{+gs2, Tuple{+pg2, Tuple{+k_r, Tuple{+m2, Tuple{+gs_2,
      Tuple{Tuple{hk_r, Tuple{hgk12, Tuple{hoat2, Tuple{+s3_r, Tuple{+hsi2, hat2_0}}}}}, f_run_eq}}}}}}}}}}}}:
      +prog = Rp.Source.program(c_src)
      +fs = Program.funs(c_src)
      +n : Re.Nums = Re.Nums{ps, Lk.Labels.trie(ls)}
      +two = U32.mul(2, U32.from_nat(top))
      +vs2 = Nt.Wds.snoc([Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}], w_st)
      +hinv2 = Sins_st.state_inv.inv(n, top, two, ws2, gs2, pg2, U32.to_nat(most), vs2, Nil{}, bank, m2, most, hsi2)
      +r5_2 = Sins_st.state_inv.r5(n, top, two, ws2, gs2, pg2, U32.to_nat(most), vs2, Nil{}, bank, m2, most, hsi2)
      +fz2 = {\{Tuple: _ => \{Tuple: _ => \{Tuple: fz => _ => fz; \{}}; \{}}; \{}} : @h2: StateInv(n, top, two, ws2, gs2, pg2, U32.to_nat(most), vs2, Nil{}, bank, m2, most) -> Ce.FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws2, Nt.Flat.at()))))}(hsi2)
      +sb1_2 = {\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: sb1 => _ => sb1; \{}}; \{}}; \{}}; \{}} : @h3: StateInv(n, top, two, ws2, gs2, pg2, U32.to_nat(most), vs2, Nil{}, bank, m2, most) -> Gr.SizeBound(m2, 1, most)}(hsi2)
      +sb2_2 = {\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: sb2 => _ => sb2; \{}}; \{}}; \{}}; \{}}; \{}} : @h4: StateInv(n, top, two, ws2, gs2, pg2, U32.to_nat(most), vs2, Nil{}, bank, m2, most) -> Gr.SizeBound(m2, 2, most)}(hsi2)
      +hpg2 = {\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: hpg1 => _ => hpg1; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h5: StateInv(n, top, two, ws2, gs2, pg2, U32.to_nat(most), vs2, Nil{}, bank, m2, most) -> Li.Le(1n, pg2)}(hsi2)
      +hgs2 = state_inv.gs(n, top, two, ws2, gs2, pg2, U32.to_nat(most), vs2, Nil{}, bank, m2, most, hsi2)
      +oks_12 = List.append(&2, Bool, oks_1, oks_2)
      +k_all = Nat.add(k_pre, k_r)
      +b_all = Nat.add(b_pre, fb)
      +ec_all : {Md.Steps(k_all, cfg0, most) == Md.Steps(k_r, cfg_r, most) : Md.Cfg} =
        %ecfg : {Md.Steps(k_all, cfg0, most) == Md.Steps(k_r, _, most) : Md.Cfg}
        Hs.steps.add(k_pre, k_r, cfg0, most)
      +hat2 : Aw.At(Md.Steps(k_r, cfg_r, most), m2, pc9, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, 4294967295, gs_2, rs, qs) =
        (%epc9 : Aw.At(Md.Steps(k_r, cfg_r, most), m2, _, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, 4294967295, gs_2, rs, qs); hat2_0)
      turn.after.run.dispatch(w_st, fb, nf, c_src, ds, top, ps, ls, at_turn, ws2, gs2, pg2,
        Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}, bank, x, rs,
        cfg0, Md.Steps(k_r, cfg_r, most), m2, pc9, kc9, gs_0, gs_2, qs, most,
        k_all, b_all, oks_12, ws_0, gs_0_r, pg_0, htop5, hgs2, hpg2, hpl_turn,
        Bl.block.same3(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, Lk.Labels.trie(ls)}, m_r, m2, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76), s3_r, hbl_turn_r),
        Li.le.sum(k_pre, b_pre, k_r, fb, hk_pre, hk_r), hbp_le, ec_all,
        grants.kept.trans(gs_0, gs_1, gs_2, hgk01, hgk12), open_all_true.app(gs_0, gs_1, oks_1, oks_2, hgk01, hoat1, hoat2),
        fz2, sb1_2, sb2_2, prog_env.same3(c_src, ds, top, ps, ls, m_r, m2, s3_r, henv_r),
        +tail => (%f_run_eq(tail) : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_12, tail)}) == Nt.Turn.then(_, st => t3 => Nt.Turn.status(st, t3)) : Nt.Turn}; %eturn(List.append(&2, Bool, oks_2, tail)) : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_12, tail)}) == _ : Nt.Turn}; %K.app.assoc(Bool, oks_1, oks_2, tail) : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_12, tail)}) == Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), _}) : Nt.Turn}; {==}),
        r5_2, hinv2, Bl.block.same3(Tu.Turn.tail(), Re.Nums{ps, Lk.Labels.trie(ls)}, m_r, m2, pc9, kc9, s3_r, hbl9_r), hat2,
        r => rest => q_out => m3 => cfg3 => ers => he3 => hb3 => hs3 => ha3 =>
          next_turn(r)(rest)(q_out)(ws2)(gs2)(pg2)(m3)(gs_2)(cfg3)(ers)(he3)(hb3)(hs3)(ha3))

# Helper: splitting `Nat.is_lt(1n, a) && Mem.has_bytes(a, len, pg1)` after Rt.alloc returns Wd.adr{a}
def gt1.split(a: Nat, h: K.Yes(Nat.is_lt(1n, a))) -> Sigma<&2, &2, Nat, a0 => {a == 2n+a0 : Nat}>:
  match a h:
    case 0n hf:
      K.ff(Sigma<&2, &2, Nat, a0 => {0n == 2n+a0 : Nat}>, hf)
    case 1n hf:
      K.ff(Sigma<&2, &2, Nat, a0 => {1n == 2n+a0 : Nat}>, hf)
    case 2n+(+a0) _:
      (a0, {==})

def turn.after.alloc.write(ok: Bool, +fb: Nat, +nf: Nat, +c_src: Rp.Source, exec_run: ExecFn(c_src, nf, fb),
  +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +at_turn: U32, +at_run: U32, +body_run: Nt.Ins,
  +ws1: List<&2, Nt.Wd>, +gs1: List<&2, Nt.Wd>, +pg1: Nat, +a: Nat, +bank: Bool, +x: Re.Bs(), +rs: Md.Bytes(),
  +cfg0: Md.Cfg, +cfg1: Md.Cfg, +m1: Mm.Buffers, +pc3: U32, +kc3: U32,
  +gs_0: List<&2, Maybe<&2, Nat>>, +gs_1: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +k_pre: Nat, +b_pre: Nat, +oks_1: List<&2, Bool>,
  +ws_0: List<&2, Nt.Wd>, +gs_0_r: List<&2, Nt.Wd>, +pg_0: Nat,
  +hmost_lt: K.Yes(U32.is_lt(most, 65536)),
  +htop24: K.Yes(N.fits(24n, top)), +htop5: Li.Le(5n, top),
  +hlen_fit: K.Yes(N.fits.of2(x)),
  +hpl_turn: Re.Place.at(Re.Nums.trie(ps, ls), Lk.Fn.turn(), at_turn),
  +hpl_run: Re.Place.at(Re.Nums.trie(ps, ls), Nt.Fn.rt{Rt.Rt.run()}, at_run),
  +hfind_run: {find.funs(c_src) == Some{Fun.rt(body_run)} : Maybe<&2, Nt.Fun>},
  hbl_turn1: Block.xs(ps, ls, m1, at_turn),
  hbl3_1: Bl.Block(Tu.Turn.xs3(), Re.Nums.trie(ps, ls), m1, pc3, kc3),
  +hk_pre: L.Le(k_pre, b_pre), +hbp_le: L.Le(Nat.add(b_pre, Nat.add(13n, Nat.add(fb, 15n))), TurnStepBound(fb)),
  +ecfg: {Md.Steps(k_pre, cfg0, most) == cfg1 : Md.Cfg},
  +hgk01: Gr.GrantsKept(gs_0, gs_1), +hoat1: OpenAllTrue(gs_0, oks_1),
  +henv1: ProgEnv(c_src, ds, top, ps, ls, m1),
  eok: {Nat.is_lt(1n, a) && Nt.Mem.has_bytes(a, List.length(&2, Word(8n), x), pg1) == ok : Bool},
  eturn: @+tail: List<&2, Bool> ->
    {Nt.Program.turn(nf, Rp.Source.program(c_src), x, Te.State.of4(ws_0, gs_0_r, pg_0, most, oks_1, tail)) ==
     Nt.Turn.state(Nt.State.write.if(ok, Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, a), gs1, pg1, U32.to_nat(most), tail}),
       t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Te.num.of2(x)], t2, Program.funs(c_src), st => t3 => Nt.Turn.status(st, t3))) : Nt.Turn},
  +hsi1: StateInv(Re.Nums.trie(ps, ls), top, U32.mul(2, U32.from_nat(top)), ws1, gs1, pg1, U32.to_nat(most), [Te.num.of2(x), Nt.Wd.adr{a}], Nil{}, bank, m1, most),
  hat1: Aw.At(cfg1, m1, pc3, Fr.from_nat.of7(top, bank), Fr.from_nat.of5(top, bank), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_1,
    Bool.pick(Md.Bytes(), Te.is_eq.of3(x), rs, Con{x, rs}), qs),
  next_turn: @+r: Re.Bs() -> @+rest: Md.Bytes() -> @+q_out: Re.Bs() -> @+ws2: List<&2, Nt.Wd> -> @+gs2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+m3: Mm.Buffers -> @+gs_2: List<&2, Maybe<&2, Nat>> -> @+cfg3: Md.Cfg ->
    @+ers: {rs == Con{r, rest} : Md.Bytes()} ->
    ProgEnv(c_src, ds, top, ps, ls, m3) ->
    Block.xs(ps, ls, m3, at_turn) ->
    StateInv(Re.Nums.trie(ps, ls), top, U32.mul(2, U32.from_nat(top)), ws2, gs2, pg2, U32.to_nat(most), Nil{}, Nil{}, Bool.not(bank), m3, most) ->
    Aw.At(cfg3, m3, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, Bool.not(bank))), Fr.from_nat.of8(top, bank), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, Con{r, rest}, Con{q_out, qs}) ->
    SessionOut(TurnsBound(rest, fb), nf, Rp.Source.program(c_src), r, rest, ws2, gs2, pg2, cfg3, gs_2, Con{q_out, qs}, most)) ->
  SessionOut(TurnsBound(rs, fb), nf, Rp.Source.program(c_src), x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most):
  match ok eok eturn:
    case False{} _ et0:
      +prog = Rp.Source.program(c_src)
      +t1 = turn.of3(nf, prog, x, ws_0, gs_0_r, pg_0, most, oks_1)
      +et_nil : {t1 == Nt.Turn.wrong{} : Nt.Turn} =
        (%K.app.nil(Bool, oks_1) : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), _}) == Nt.Turn.wrong{} : Nt.Turn}; et0(Nil{}))
      (oks_1, (hoat1, Inl{Equal.trans(Nt.End,
        turns.of3(rs, nf, prog, x, ws_0, gs_0_r, pg_0, most, oks_1),
        Nt.Program.turns(rs, Nt.Turn.wrong{}, nf, prog), Nt.End.wrong{},
        turns.of.turn(rs, t1, Nt.Turn.wrong{}, nf, prog, et_nil),
        turns.wrong(rs, nf, prog))}))
    case True{} +eok_t et0:
      (+hinv1_0, (r5_1, (+fz1, (+sb1_1, (+sb2_1, (+hpg1, _)))))) = hsi1
      +t8 = Re.Nums.trie(ps, ls)
      -t7 = List.length(&2, Word(8n), x)
      +prog = Rp.Source.program(c_src)
      -t4 = SessionOut(TurnsBound(rs, fb), nf, prog, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most)
      +fs = Program.funs(c_src)
      +n : Re.Nums = t8
      +two = U32.mul(2, U32.from_nat(top))
      +hgs1 = state_inv.gs(n, top, two, ws1, gs1, pg1, U32.to_nat(most), [Te.num.of2(x), Nt.Wd.adr{a}], Nil{}, bank, m1, most, hsi1)
      +hgt1 = K.and.l(Nat.is_lt(1n, a), Nt.Mem.has_bytes(a, t7, pg1), eok_t)
      +hhb0 = K.and.r(Nat.is_lt(1n, a), Nt.Mem.has_bytes(a, t7, pg1), eok_t)
      with.gt1(t4,
        a, gt1.split(a, hgt1),
        +a0 => +ea =>
          (+t9: Nt.Wd = Nt.Wd.adr{2n+a0}; (+t5 = Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0); +hhb : {Nt.Mem.has_bytes(2n+a0, t7, pg1) == ok : Bool} = (%ea : {Nt.Mem.has_bytes(_, t7, pg1) == ok : Bool}; hhb0)
          +hinv1 : Sp.Inv(n, top, two, Te.of2.of2(ws1, gs1, pg1, most), [Te.num.of2(x), t9], Nil{}, bank, m1) =
            (%ea : Sp.Inv(n, top, two, Te.of2.of2(ws1, gs1, pg1, most), [Te.num.of2(x), Nt.Wd.adr{_}], Nil{}, bank, m1); hinv1_0)
          +pc8 = U32.add(Te.add.of6(pc3), 4)
          +kc8 = U32.add(U32.add(U32.add(U32.add(U32.add(kc3, 2), 2), 2), 0), 0)
          +pc9 = U32.add(pc8, 4)
          +kc9 = U32.add(kc8, 2)
          hbl3_1n = block.cast(Tu.Turn.xs3(), t8, n, m1, m1, pc3, pc3, kc3, kc3, {==}, {==}, {==}, {==}, hbl3_1)
          with.dup.block(t4,
            Tu.Turn.xs3(), n, m1, pc3, kc3, Bt.dup.block(Tu.Turn.xs3(), n, m1, pc3, kc3, hbl3_1n),
            hbl3_a1 => hbl3_bc =>
              with.dup.block(t4,
                Tu.Turn.xs3(), n, m1, pc3, kc3, Bt.dup.block(Tu.Turn.xs3(), n, m1, pc3, kc3, hbl3_bc),
                hbl3_b1 => hbl3_c1 =>
                  hbl8_1 = block.cast(Tu.Turn.xs8(), n, n, m1, m1,
                    U32.add(Te.add.of6(pc3), 4), pc8,
                    U32.add(U32.add(U32.add(U32.add(U32.add(kc3, 2), 2), 2), 0), 0), kc8,
                    {==}, {==}, {==}, {==}, Tu.turn.bl.s3to8(n, m1, pc3, kc3, hbl3_a1))
                  hbl9_1 = block.cast(Tu.Turn.tail(), n, t8, m1, m1,
                    U32.add(U32.add(Te.add.of6(pc3), 4), 4), pc9,
                    U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(kc3, 2), 2), 2), 0), 0), 2), kc9,
                    {==}, {==}, {==}, {==}, (+pc8 = U32.add(Te.add.of6(pc3), 4); +kc8 = U32.add(U32.add(U32.add(U32.add(U32.add(kc3, 2), 2), 2), 0), 0); Tu.turn.bl.s8to9(n, m1, pc8, kc8, Tu.turn.bl.s3to8(n, m1, pc3, kc3, hbl3_b1))))
                  +hvc_run = Li.le([top], [Li.F{Li.C{5n}, Li.V{0n}}], Li.C{3n}, Li.V{0n}, (htop5, {==}))
                  Tu.turn.to.run.cps(t4,
                    n, top, ws1, gs1, pg1, U32.to_nat(most), Nil{}, a0, bank, x, rs, at_run, cfg1, m1, pc3, kc3, 4294967295, gs_1, qs, most,
                    htop24, htop5, hgs1, hhb, hlen_fit, hpl_run, r5_1, hinv1, hbl3_c1, hat1,
                    +k_tr => +m_r => hk_tr => +s3_tr => sm_tr => r5_r => hinv_r => hat_r =>
                      (+t10 = Md.Steps(k_tr, cfg1, most); +henv_r = prog_env.same3(c_src, ds, top, ps, ls, m1, m_r, s3_tr, henv1)
                      +hd2_run = Tu.block.head.d(Ma.Op.call_one{}, Cd.Local(0n), Lk.Runtime.ref(Rt.Rt.run()), 1, 2, Tu.Turn.tail(), n, m_r, pc8, kc8, Bl.block.same3(Tu.Turn.xs8(), n, m1, m_r, pc8, kc8, s3_tr, hbl8_1))
                      +hsi_r = {\{Tuple: +e2 => es1 => (+es2 : {W.Size(m_r, 2) == W.Size(m1, 2) : Maybe<&2, U32>} = Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, mb => Maybe.map(&2, Mm.Buffer, U32, b => Mm.Buffer.size(b), mb), Mm.Buffers.at(m_r, 2), Mm.Buffers.at(m1, 2), e2); +efl = Tu.mem.get.put.gt1(Nt.Bytes.words(x), ws1, a0); +fz2 : Ce.FlatZero(m_r, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(t5, Nt.Flat.at())))) = (%Equal.sym(Nt.Wd, Nt.Mem.get(t5, Nt.Flat.at()), Nt.Mem.get(ws1, Nt.Flat.at()), efl) : Ce.FlatZero(m_r, List.length(&2, Nt.Wd, Nt.Flat.ws(_))); Ce.flat.zero.move(m1, m_r, Te.length.of6(ws1), e2, fz1)); (hinv_r, (r5_r, (fz2, (Gr.size.bound.same(m1, m_r, 1, most, es1, sb1_1), (Gr.size.bound.same(m1, m_r, 2, most, es2, sb2_1), (hpg1, hgs1))))))); \{}} : @+sm2: Tu.SameMem(m1, m_r) -> StateInv(n, top, two, t5, gs1, pg1, U32.to_nat(most), [t9, Te.num.of2(x)], [Fr.Saved{pc8, bank, [Te.num.of2(x), t9]}], False{}, m_r, most)}(sm_tr)
                      hcall_run = (exec_run(ds)(top)(ps)(ls)(Rt.Rt.run())(at_run)(body_run)([t9, Te.num.of2(x)])([Te.num.of2(x), t9])(bank)(pc8)(t5)(gs1)(pg1)(t10)(m_r)(gs_1)(rs)(qs)(most)(hmost_lt)(henv_r)(hpl_run)(hfind_run)(hd2_run)(hvc_run)(hsi_r)(hat_r))
                      +ec_tr : {Md.Steps.of2(k_pre, k_tr, cfg0, most) == t10 : Md.Cfg} =
                        %ecfg : {Md.Steps.of2(k_pre, k_tr, cfg0, most) == Md.Steps(k_tr, _, most) : Md.Cfg}
                        Hs.steps.add(k_pre, k_tr, cfg0, most)
                      +hbp_next : L.Le(Nat.add(Nat.add(Nat.add(b_pre, 13n), fb), 15n), TurnStepBound(fb)) =
                        Li.le([b_pre, fb], [Li.F{Li.P{Li.V{0n}, Li.P{Li.C{13n}, Li.P{Li.V{1n}, Li.C{15n}}}}, Li.P{Li.C{35n}, Li.P{Li.V{1n}, Li.V{1n}}}}], Li.P{Li.P{Li.P{Li.V{0n}, Li.C{13n}}, Li.V{1n}}, Li.C{15n}}, Li.P{Li.C{35n}, Li.P{Li.V{1n}, Li.V{1n}}}, (hbp_le, {==}))
                      turn.after.run.call(fb, nf, c_src, ds, top, ps, ls, at_turn, body_run, ws1, gs1, pg1, a0, bank, x, rs,
                        cfg0, t10, m_r, pc8, pc9, kc9, gs_0, gs_1, qs, most,
                        Nat.add(k_pre, k_tr), Nat.add(b_pre, 13n), oks_1, ws_0, gs_0_r, pg_0, htop5, hpl_turn,
                        Bl.block.same3(Tu.Out.xs(Lk.Turn.out()), t8, m1, m_r, U32.add(at_turn, 1), Te.add.of8(at_turn), s3_tr, hbl_turn1),
                        Bl.block.same3(Tu.Turn.tail(), t8, m1, m_r, pc9, kc9, s3_tr, hbl9_1),
                        {==}, Li.le.sum(k_pre, b_pre, k_tr, 13n, hk_pre, hk_tr), hbp_next, ec_tr, hgk01, hoat1, henv_r,
                        +tail => (-t6 = Nt.Program.turn(nf, prog, x, Te.State.of4(ws_0, gs_0_r, pg_0, most, oks_1, tail)); (%turn.call.step(nf, Rt.Rt.run(), [t9, Te.num.of2(x)],
                            Nt.State{t5, gs1, pg1, U32.to_nat(most), tail}, fs, body_run, st => t3 => Nt.Turn.status(st, t3), hfind_run) : {t6 == _ : Nt.Turn}; (%ea : {t6 ==
                            Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{_}, Te.num.of2(x)],
                              Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, _), gs1, pg1, U32.to_nat(most), tail}, fs, st => t3 => Nt.Turn.status(st, t3)) : Nt.Turn}; et0(tail)))),
                        hcall_run, next_turn))))))))

# Handling Rt.alloc's CallOut
def turn.after.alloc.call(+fb: Nat, +nf: Nat, +c_src: Rp.Source, exec_run: ExecFn(c_src, nf, fb),
  +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +at_turn: U32, +at_run: U32, +body_alloc: Nt.Ins, +body_run: Nt.Ins,
  +ws_0: List<&2, Nt.Wd>, +gs_0_r: List<&2, Nt.Wd>, +pg_0: Nat, +bank: Bool, +x: Re.Bs(), +rs: Md.Bytes(),
  +cfg0: Md.Cfg, +cfg_a: Md.Cfg, +m_a: Mm.Buffers, +pc2: U32, +pc3: U32, +kc3: U32,
  +gs_0: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +k_ta: Nat,
  +hmost_lt: K.Yes(U32.is_lt(most, 65536)),
  +htop24: K.Yes(N.fits(24n, top)), +htop5: Li.Le(5n, top),
  +hlen_fit: K.Yes(N.fits.of2(x)),
  +hpl_turn: Re.Place.at(Re.Nums.trie(ps, ls), Lk.Fn.turn(), at_turn),
  +hpl_run: Re.Place.at(Re.Nums.trie(ps, ls), Nt.Fn.rt{Rt.Rt.run()}, at_run),
  +hfind_run: {find.funs(c_src) == Some{Fun.rt(body_run)} : Maybe<&2, Nt.Fun>},
  hbl_turn_a: Block.xs(ps, ls, m_a, at_turn),
  hbl3_a: Bl.Block(Tu.Turn.xs3(), Re.Nums.trie(ps, ls), m_a, pc3, kc3),
  +epc3: {U32.add(pc2, 4) == pc3 : U32},
  +hk_ta: L.Le(k_ta, 7n),
  +ecfg: {Md.Steps(k_ta, cfg0, most) == cfg_a : Md.Cfg},
  +henv_a: ProgEnv(c_src, ds, top, ps, ls, m_a),
  eturn: @+oks: List<&2, Bool> ->
    {Nt.Program.turn(nf, Rp.Source.program(c_src), x, Te.of3.of2(ws_0, gs_0_r, pg_0, most, oks)) ==
     Nt.Turn.then(Nt.Ins.run(nf, body_alloc, [Te.num.of2(x)],
       Te.of3.of2(ws_0, gs_0_r, pg_0, most, oks), Program.funs(c_src)), w => t =>
         Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 =>
           Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Te.num.of2(x)], t2, Program.funs(c_src), st => t3 => Nt.Turn.status(st, t3))))) : Nt.Turn},
  hcall: CallOut(fb, nf, Re.Nums.trie(ps, ls), top, U32.mul(2, U32.from_nat(top)),
    bank, pc2, body_alloc, [Te.num.of2(x)], [Te.num.of2(x)],
    ws_0, gs_0_r, pg_0, Program.funs(c_src), cfg_a, m_a, gs_0,
    Bool.pick(Md.Bytes(), Te.is_eq.of3(x), rs, Con{x, rs}), qs, most),
  next_turn: @+r: Re.Bs() -> @+rest: Md.Bytes() -> @+q_out: Re.Bs() -> @+ws2: List<&2, Nt.Wd> -> @+gs2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+m3: Mm.Buffers -> @+gs_2: List<&2, Maybe<&2, Nat>> -> @+cfg3: Md.Cfg ->
    @+ers: {rs == Con{r, rest} : Md.Bytes()} ->
    ProgEnv(c_src, ds, top, ps, ls, m3) ->
    Block.xs(ps, ls, m3, at_turn) ->
    StateInv(Re.Nums.trie(ps, ls), top, U32.mul(2, U32.from_nat(top)), ws2, gs2, pg2, U32.to_nat(most), Nil{}, Nil{}, Bool.not(bank), m3, most) ->
    Aw.At(cfg3, m3, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, Bool.not(bank))), Fr.from_nat.of8(top, bank), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, Con{r, rest}, Con{q_out, qs}) ->
    SessionOut(TurnsBound(rest, fb), nf, Rp.Source.program(c_src), r, rest, ws2, gs2, pg2, cfg3, gs_2, Con{q_out, qs}, most)) ->
  SessionOut(TurnsBound(rs, fb), nf, Rp.Source.program(c_src), x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most):
  match hcall:
    case Tuple{+oks_1, Inl{Tuple{hoat1, ew}}}:
      +prog = Rp.Source.program(c_src)
      +t1 = turn.of3(nf, prog, x, ws_0, gs_0_r, pg_0, most, oks_1)
      +fs = Program.funs(c_src)
      +et_w : {t1 == Nt.Turn.wrong{} : Nt.Turn} =
        %ew : {t1 == Nt.Turn.then(_, w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => call.run(nf, a, x, t2, fs)))) : Nt.Turn}
        eturn(oks_1)
      (oks_1, (hoat1, Inl{Equal.trans(Nt.End,
        turns.of3(rs, nf, prog, x, ws_0, gs_0_r, pg_0, most, oks_1),
        Nt.Program.turns(rs, Nt.Turn.wrong{}, nf, prog), Nt.End.wrong{},
        turns.of.turn(rs, t1, Nt.Turn.wrong{}, nf, prog, et_w),
        turns.wrong(rs, nf, prog))}))
    case Tuple{+oks_1, Inr{Inl{Tuple{hoat1, Tuple{em, Tuple{+k_m, Tuple{+vs_on, Tuple{+mb_on, Tuple{+b_on, Tuple{+r_on, Tuple{hge_m, eon}}}}}}}}}}}:
      +prog = Rp.Source.program(c_src)
      +t4 = turn.of3(nf, prog, x, ws_0, gs_0_r, pg_0, most, oks_1)
      +fs = Program.funs(c_src)
      +et_m : {t4 == Nt.Turn.more{} : Nt.Turn} =
        %em : {t4 == Nt.Turn.then(_, w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => call.run(nf, a, x, t2, fs)))) : Nt.Turn}
        eturn(oks_1)
      (oks_1, (hoat1, Inr{Inl{(
        Equal.trans(Nt.End,
          turns.of3(rs, nf, prog, x, ws_0, gs_0_r, pg_0, most, oks_1),
          Nt.Program.turns(rs, Nt.Turn.more{}, nf, prog), Nt.End.more{},
          turns.of.turn(rs, t4, Nt.Turn.more{}, nf, prog, et_m),
          turns.more(rs, nf, prog)),
        (Nat.add(k_ta, k_m), (vs_on, (mb_on, (b_on, (r_on, (le.add.l(nf, k_ta, k_m, hge_m),
          (%eon : {Md.Steps.of2(k_ta, k_m, cfg0, most) == _ : Md.Cfg}; %ecfg : {Md.Steps.of2(k_ta, k_m, cfg0, most) == Md.Steps(k_m, _, most) : Md.Cfg}; Hs.steps.add(k_ta, k_m, cfg0, most)))))))))}}))
    case Tuple{+oks_1, Inr{Inr{Inl{Tuple{hoat1, Tuple{etrap, Tuple{+k_t, Tuple{hk_t, et_cfg}}}}}}}}:
      -t6 = Md.Steps.of2(k_ta, k_t, cfg0, most)
      +prog = Rp.Source.program(c_src)
      -t7 = turns.of3(rs, nf, prog, x, ws_0, gs_0_r, pg_0, most, oks_1)
      +t5 = turn.of3(nf, prog, x, ws_0, gs_0_r, pg_0, most, oks_1)
      +fs = Program.funs(c_src)
      +tb = TurnStepBound(fb)
      +htb_le = tb.le.turns(rs, fb)
      +et_tr : {t5 == Nt.Turn.trap{} : Nt.Turn} =
        %etrap : {t5 == Nt.Turn.then(_, w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => call.run(nf, a, x, t2, fs)))) : Nt.Turn}
        eturn(oks_1)
      +e_end = Equal.trans(Nt.End,
        t7,
        Nt.Program.turns(rs, Nt.Turn.trap{}, nf, prog), Nt.End.trap{},
        turns.of.turn(rs, t5, Nt.Turn.trap{}, nf, prog, et_tr),
        turns.trap(rs, nf, prog))
      +hb_tr : L.Le(Nat.add(7n, fb), TurnsBound(rs, fb)) =
        K.le.trans(Nat.add(7n, fb), tb, TurnsBound(rs, fb),
          Li.le.sum(7n, 35n, fb, Nat.add(fb, fb), {==}, le.add.r(fb, fb, fb, K.le.refl(fb))), htb_le)
      (oks_1, (hoat1, Inr{Inr{(Nat.add(k_ta, k_t),
        (K.le.trans(Nat.add(k_ta, k_t), Nat.add(7n, fb), TurnsBound(rs, fb),
           Li.le.sum(k_ta, 7n, k_t, fb, hk_ta, hk_t), hb_tr),
         (%Equal.sym(Nt.End, t7, Nt.End.trap{}, e_end) : {t6 == Md.Cfg.end{Ls.End.outcome(End.prepend(qs, _))} : Md.Cfg}; %et_cfg : {t6 == _ : Md.Cfg}; %ecfg : {t6 == Md.Steps(k_t, _, most) : Md.Cfg}; Hs.steps.add(k_ta, k_t, cfg0, most))))}}))
    case Tuple{+oks_1, Inr{Inr{Inr{Tuple{+w_al, Tuple{+ws1, Tuple{+gs1, Tuple{+pg1, Tuple{+k_al, Tuple{+m1, Tuple{+gs_1,
      Tuple{Tuple{hk_al, Tuple{hgk01, Tuple{hoat1, Tuple{+s3_al, Tuple{hsi1, hat1_0}}}}}, f_al_eq}}}}}}}}}}}}:
      +prog = Rp.Source.program(c_src)
      +fs = Program.funs(c_src)
      +n : Re.Nums = Re.Nums.trie(ps, ls)
      +two = U32.mul(2, U32.from_nat(top))
      +tb = TurnStepBound(fb)
      +k_pre = Nat.add(k_ta, k_al)
      +b_pre = Nat.add(7n, fb)
      +ec_pre : {Md.Steps(k_pre, cfg0, most) == Md.Steps(k_al, cfg_a, most) : Md.Cfg} =
        %ecfg : {Md.Steps(k_pre, cfg0, most) == Md.Steps(k_al, _, most) : Md.Cfg}
        Hs.steps.add(k_ta, k_al, cfg0, most)
      +hat1 : Aw.At(Md.Steps(k_al, cfg_a, most), m1, pc3, Fr.from_nat.of7(top, bank), Fr.from_nat.of5(top, bank), 0, two, 4294967295, gs_1,
        Bool.pick(Md.Bytes(), Te.is_eq.of3(x), rs, Con{x, rs}), qs) =
        (%epc3 : Aw.At(Md.Steps(k_al, cfg_a, most), m1, _, Fr.from_nat.of7(top, bank), Fr.from_nat.of5(top, bank), 0, two, 4294967295, gs_1,
          Bool.pick(Md.Bytes(), Te.is_eq.of3(x), rs, Con{x, rs}), qs); hat1_0)
      +hbp_le : L.Le(Nat.add(b_pre, Nat.add(13n, Nat.add(fb, 15n))), tb) =
        Li.le([fb], [], Li.P{Li.P{Li.C{7n}, Li.V{0n}}, Li.P{Li.C{13n}, Li.P{Li.V{0n}, Li.C{15n}}}}, Li.P{Li.C{35n}, Li.P{Li.V{0n}, Li.V{0n}}}, {==})
      {\{Nt.Wd.none: +hsi1_0 => et0 => (+prog2 = Rp.Source.program(c_src); +n2 : Re.Nums = Re.Nums.trie(ps, ls); +two2 = U32.mul(2, U32.from_nat(top)); +vs1 : List<&2, Nt.Wd> = [Te.num.of2(x), Nt.Wd.none{}]; +hinv1 = Sins_st.state_inv.inv(n2, top, two2, ws1, gs1, pg1, U32.to_nat(most), vs1, Nil{}, bank, m1, most, hsi1_0); +r5_1 = Sins_st.state_inv.r5(n2, top, two2, ws1, gs1, pg1, U32.to_nat(most), vs1, Nil{}, bank, m1, most, hsi1_0); +hgs1 = state_inv.gs(n2, top, two2, ws1, gs1, pg1, U32.to_nat(most), vs1, Nil{}, bank, m1, most, hsi1_0); +tb2 = TurnStepBound(fb); +htb_le2 = tb.le.turns(rs, fb); with.oom(SessionOut(TurnsBound(rs, fb), nf, prog2, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most), 5n, Md.Steps(k_al, cfg_a, most), most, Tu.turn.after.alloc.oom(Re.Nums.trie(ps, ls), top, two2, Te.of2.of2(ws1, gs1, pg1, most), List.length(&2, Word(8n), x), bank, Md.Steps(k_al, cfg_a, most), m1, pc3, kc3, 4294967295, gs_1, Bool.pick(Md.Bytes(), Te.is_eq.of3(x), rs, Con{x, rs}), qs, most, htop5, hgs1, r5_1, hinv1, Bl.block.same3(Tu.Turn.xs3(), Re.Nums.trie(ps, ls), m_a, m1, pc3, kc3, s3_al, hbl3_a), hat1), +k_o => hk_o => eo => (+et_nil : {turn.of3(nf, prog2, x, ws_0, gs_0_r, pg_0, most, oks_1) == Nt.Turn.memory{} : Nt.Turn} = (%K.app.nil(Bool, oks_1) : {Nt.Program.turn(nf, prog2, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), _}) == Nt.Turn.memory{} : Nt.Turn}; et0(Nil{})); +e_end2 = Equal.trans(Nt.End, turns.of3(rs, nf, prog2, x, ws_0, gs_0_r, pg_0, most, oks_1), Nt.Program.turns(rs, Nt.Turn.memory{}, nf, prog2), Nt.End.memory{}, turns.of.turn(rs, turn.of3(nf, prog2, x, ws_0, gs_0_r, pg_0, most, oks_1), Nt.Turn.memory{}, nf, prog2, et_nil), turns.memory(rs, nf, prog2)); +hb5 : L.Le(Nat.add(b_pre, 5n), TurnsBound(rs, fb)) = K.le.trans(Nat.add(b_pre, 5n), tb2, TurnsBound(rs, fb), K.le.trans(Nat.add(b_pre, 5n), Nat.add(b_pre, Nat.add(13n, Nat.add(fb, 15n))), tb2, Li.le.sum(b_pre, b_pre, 5n, Nat.add(13n, Nat.add(fb, 15n)), K.le.refl(b_pre), le.add.r(5n, 13n, Nat.add(fb, 15n), {==})), hbp_le), htb_le2); (oks_1, (hoat1, Inr{Inr{(Nat.add(k_pre, k_o), (K.le.trans(Nat.add(k_pre, k_o), Nat.add(b_pre, 5n), TurnsBound(rs, fb), Li.le.sum(k_pre, b_pre, k_o, 5n, Li.le.sum(k_ta, 7n, k_al, fb, hk_ta, hk_al), hk_o), hb5), (%Equal.sym(Nt.End, turns.of3(rs, nf, prog2, x, ws_0, gs_0_r, pg_0, most, oks_1), Nt.End.memory{}, e_end2) : {Md.Steps.of2(k_pre, k_o, cfg0, most) == Md.Cfg.end{Ls.End.outcome(End.prepend(qs, _))} : Md.Cfg}; %eo : {Md.Steps.of2(k_pre, k_o, cfg0, most) == _ : Md.Cfg}; %ec_pre : {Md.Steps.of2(k_pre, k_o, cfg0, most) == Md.Steps(k_o, _, most) : Md.Cfg}; Hs.steps.add(k_pre, k_o, cfg0, most))))}}))))); \{Nt.Wd.adr: +a2 => hsi1_a => et0 => turn.after.alloc.write(Nat.is_lt(1n, a2) && Nt.Mem.has_bytes(a2, List.length(&2, Word(8n), x), pg1), fb, nf, c_src, exec_run, ds, top, ps, ls, at_turn, at_run, body_run, ws1, gs1, pg1, a2, bank, x, rs, cfg0, Md.Steps(k_al, cfg_a, most), m1, pc3, kc3, gs_0, gs_1, qs, most, k_pre, b_pre, oks_1, ws_0, gs_0_r, pg_0, hmost_lt, htop24, htop5, hlen_fit, hpl_turn, hpl_run, hfind_run, Bl.block.same3(Tu.Out.xs(Lk.Turn.out()), Re.Nums.trie(ps, ls), m_a, m1, U32.add(at_turn, 1), Te.add.of8(at_turn), s3_al, hbl_turn_a), Bl.block.same3(Tu.Turn.xs3(), Re.Nums.trie(ps, ls), m_a, m1, pc3, kc3, s3_al, hbl3_a), Li.le.sum(k_ta, 7n, k_al, fb, hk_ta, hk_al), hbp_le, ec_pre, hgk01, hoat1, prog_env.same3(c_src, ds, top, ps, ls, m_a, m1, s3_al, henv_a), {==}, et0, hsi1_a, hat1, next_turn); \{Nt.Wd.ptr: _ => _ => _ => _ => _ => et0 => turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0); \{Nt.Wd.ctor: _ => _ => et0 => turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0); \{Nt.Wd.odd: _ => _ => et0 => turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0); \{Nt.Wd.lab: _ => _ => et0 => turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0); \{Nt.Wd.rfl: _ => et0 => turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0); \{Nt.Wd.opq: _ => et0 => turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0); \{Nt.Wd.nil: _ => et0 => turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0); \{Nt.Wd.nat: _ => _ => et0 => turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0); \{Nt.Wd.word: _ => _ => _ => et0 => turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0); \{Nt.Wd.u32: _ => _ => et0 => turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0); \{Nt.Wd.fun: _ => _ => et0 => turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0); \{Nt.Wd.exp: _ => _ => et0 => turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0); \{Nt.Wd.hdr: _ => _ => _ => et0 => turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0); \{Nt.Wd.fwd: _ => _ => et0 => turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0); \{Nt.Wd.num: _ => _ => et0 => turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0); \{Nt.Wd.arr: _ => _ => _ => _ => _ => et0 => turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0); \{Nt.Wd.flat: _ => _ => _ => et0 => turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0); \{Nt.Wd.slot: _ => _ => _ => et0 => turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0); \{Nt.Wd.raw: _ => _ => et0 => turn.after.run.wrong(fb, nf, c_src, x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most, oks_1, hoat1, et0); \{}}}}}}}}}}}}}}}}}}}}}} : @w_al2: Nt.Wd -> @hsi12: StateInv(Re.Nums.trie(ps, ls), top, U32.mul(2, U32.from_nat(top)), ws1, gs1, pg1, U32.to_nat(most), [Te.num.of2(x), w_al2], Nil{}, bank, m1, most) -> @eturn2: (@+tail2: List<&2, Bool> -> {Nt.Program.turn(nf, Rp.Source.program(c_src), x, Te.State.of4(ws_0, gs_0_r, pg_0, most, oks_1, tail2)) == Nt.Turn.alloced(w_al2, +a3 => Nt.Turn.state(Nt.State.write(Te.of3.of2(ws1, gs1, pg1, most, tail2), a3, x), t22 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a3}, Te.num.of2(x)], t22, Program.funs(c_src), st2 => t32 => Nt.Turn.status(st2, t32)))) : Nt.Turn}) -> SessionOut(TurnsBound(rs, fb), nf, Rp.Source.program(c_src), x, rs, ws_0, gs_0_r, pg_0, cfg0, gs_0, qs, most)}(w_al, hsi1, +tail => (%f_al_eq(tail) : {Nt.Program.turn(nf, prog, x, Te.State.of4(ws_0, gs_0_r, pg_0, most, oks_1, tail)) == Nt.Turn.then(_, w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => call.run(nf, a, x, t2, fs)))) : Nt.Turn}; eturn(List.append(&2, Bool, oks_1, tail))))

# Single-turn entry: checks Nat.fits(len(x)) -> either turn.input.oom or turn.to.alloc.cps -> ExecFn(alloc) -> ...
def run.turn.sized(fits: Bool, +fb: Nat, +nf: Nat, +c_src: Rp.Source, exec_pair: ExecPair(c_src, nf, fb),
  +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +at_turn: U32, +at_alloc: U32, +at_run: U32, +body_alloc: Nt.Ins, +body_run: Nt.Ins,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +bank: Bool, +x: Re.Bs(), +rs: Md.Bytes(),
  +cfg: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +hmost_lt: K.Yes(U32.is_lt(most, 65536)),
  +htop24: K.Yes(N.fits(24n, top)), +htop5: Li.Le(5n, top),
  +hpl_turn: Re.Place.at(Re.Nums.trie(ps, ls), Lk.Fn.turn(), at_turn),
  +hpl_alloc: Re.Place.at(Re.Nums.trie(ps, ls), Nt.Fn.rt{Rt.Rt.alloc()}, at_alloc),
  +hpl_run: Re.Place.at(Re.Nums.trie(ps, ls), Nt.Fn.rt{Rt.Rt.run()}, at_run),
  +hfind_alloc: {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, body_alloc}} : Maybe<&2, Nt.Fun>},
  +hfind_run: {find.funs(c_src) == Some{Fun.rt(body_run)} : Maybe<&2, Nt.Fun>},
  +henv: ProgEnv(c_src, ds, top, ps, ls, m),
  hbl_turn: Block.xs(ps, ls, m, at_turn),
  efits: {Te.fits.of2(x) == fits : Bool},
  +hsi: StateInv(Re.Nums.trie(ps, ls), top, U32.mul(2, U32.from_nat(top)), ws, gs_r, pg, U32.to_nat(most), Nil{}, Nil{}, bank, m, most),
  hat: Aw.At(cfg, m, U32.add(at_turn, 1), Fr.from_nat.of7(top, bank), Fr.from_nat.of5(top, bank), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs, Con{x, rs}, qs),
  next_turn: @+r: Re.Bs() -> @+rest: Md.Bytes() -> @+q_out: Re.Bs() -> @+ws2: List<&2, Nt.Wd> -> @+gs2: List<&2, Nt.Wd> -> @+pg2: Nat ->
    @+m3: Mm.Buffers -> @+gs_2: List<&2, Maybe<&2, Nat>> -> @+cfg3: Md.Cfg ->
    @+ers: {rs == Con{r, rest} : Md.Bytes()} ->
    ProgEnv(c_src, ds, top, ps, ls, m3) ->
    Block.xs(ps, ls, m3, at_turn) ->
    StateInv(Re.Nums.trie(ps, ls), top, U32.mul(2, U32.from_nat(top)), ws2, gs2, pg2, U32.to_nat(most), Nil{}, Nil{}, Bool.not(bank), m3, most) ->
    Aw.At(cfg3, m3, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, Bool.not(bank))), Fr.from_nat.of8(top, bank), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, Con{r, rest}, Con{q_out, qs}) ->
    SessionOut(TurnsBound(rest, fb), nf, Rp.Source.program(c_src), r, rest, ws2, gs2, pg2, cfg3, gs_2, Con{q_out, qs}, most)) ->
  SessionOut(TurnsBound(rs, fb), nf, Rp.Source.program(c_src), x, rs, ws, gs_r, pg, cfg, gs, qs, most):
  match fits efits:
    case False{} +hno:
      (+hinv, (r5, _)) = hsi
      +t6: Nt.Turn = Nt.Turn.memory{}
      +t5 = Te.of2.of2(ws, gs_r, pg, most)
      +prog = Rp.Source.program(c_src)
      +t1 = Nt.Program.turn(nf, prog, x, t5)
      +fs = Program.funs(c_src)
      -t3 = Nt.Turn.call(nf, Rt.Rt.alloc(), [Te.num.of2(x)], t5, fs, w => t =>
                  Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 =>
                    call.run(nf, a, x, t2, fs))))
      +n : Re.Nums = Re.Nums.trie(ps, ls)
      +two = U32.mul(2, U32.from_nat(top))
      +pc = U32.add(at_turn, 1)
      +kc = U32.add(pc, 76)
      +tb = TurnStepBound(fb)
      +htb_le = tb.le.turns(rs, fb)
      with.oom(SessionOut(TurnsBound(rs, fb), nf, prog, x, rs, ws, gs_r, pg, cfg, gs, qs, most),
        3n, cfg, most,
        Tu.turn.input.oom(Re.Nums.trie(ps, ls), top, two, t5, bank, x, rs,
          cfg, m, U32.add(at_turn, 1), Te.add.of8(at_turn), 4294967295, gs, qs, most, hno, r5, hinv, hbl_turn, hat),
        +k_o => hk_o => eo =>
          +et_m : {t1 == t6 : Nt.Turn} =
            Equal.trans(Nt.Turn, t1,
              Nt.Turn.sized(Te.fits.of2(x), u =>
                t3),
              t6,
              prog.turn.eq(c_src, nf, x, t5),
              (%Equal.sym(Bool, Te.fits.of2(x), fits, hno) :
                {Nt.Turn.sized(_, u => t3) == t6 : Nt.Turn}; {==}))
          +e_end = Equal.trans(Nt.End,
            Nt.Program.turns(rs, t1, nf, prog),
            Nt.Program.turns(rs, t6, nf, prog), Nt.End.memory{},
            turns.of.turn(rs, t1, t6, nf, prog, et_m),
            turns.memory(rs, nf, prog))
          +hb3 : L.Le(3n, TurnsBound(rs, fb)) =
            K.le.trans(3n, tb, TurnsBound(rs, fb), le.add.r(3n, 35n, Nat.add(fb, fb), {==}), htb_le)
          (Nil{}, (Sins_st.open_all_true.nil(gs), Inr{Inr{(k_o, (K.le.trans(k_o, 3n, TurnsBound(rs, fb), hk_o, hb3),
            (%Equal.sym(Nt.End, Nt.Program.turns(rs, t1, nf, prog), Nt.End.memory{}, e_end) : {Md.Steps(k_o, cfg, most) == Md.Cfg.end{Ls.End.outcome(End.prepend(qs, _))} : Md.Cfg}; eo)))}})))
    case True{} +hyes:
      +t10 = Re.Nums.trie(ps, ls)
      +t9 = Tu.Out.xs(Lk.Turn.out())
      {\{Tuple: exec_alloc => exec_run => \{Tuple: +hinv2 => \{Tuple: +r52 => \{Tuple: +fz => \{Tuple: +sb1 => \{Tuple: +sb2 => \{Tuple: +hpg1 => w2299 => (+prog2 = Rp.Source.program(c_src); -t8 = SessionOut(TurnsBound(rs, fb), nf, prog2, x, rs, ws, gs_r, pg, cfg, gs, qs, most); +fs2 = Program.funs(c_src); +n2 : Re.Nums = t10; +two2 = U32.mul(2, U32.from_nat(top)); +hgs = state_inv.gs(n2, top, two2, ws, gs_r, pg, U32.to_nat(most), Nil{}, Nil{}, bank, m, most, (hinv2, (r52, (fz, (sb1, (sb2, (hpg1, w2299))))))); +pc4 = U32.add(at_turn, 1); +kc4 = U32.add(pc4, 76); +hlen_fit : K.Yes(N.fits.of2(x)) = Equal.trans(Bool, N.fits.of2(x), Te.fits.of2(x), True{}, Equal.sym(Bool, Te.fits.of2(x), N.fits.of2(x), Zlimits.fits.eq(List.length(&2, Word(8n), x))), hyes); +pc2 = U32.add(U32.add(pc4, 4), 4); +kc2 = U32.add(U32.add(kc4, 4), 0); +pc3 = U32.add(pc2, 4); +kc3 = U32.add(kc2, 2); hbl_turn_n = block.cast(t9, t10, n2, m, m, U32.add(at_turn, 1), pc4, Te.add.of8(at_turn), kc4, {==}, {==}, {==}, {==}, hbl_turn); with.dup.block(t8, t9, n2, m, pc4, kc4, Bt.dup.block(t9, n2, m, pc4, kc4, hbl_turn_n), hbl_t1 => hbl_t234 => with.dup.block(t8, t9, n2, m, pc4, kc4, Bt.dup.block(t9, n2, m, pc4, kc4, hbl_t234), hbl_t2 => hbl_t34 => with.dup.block(t8, t9, n2, m, pc4, kc4, Bt.dup.block(t9, n2, m, pc4, kc4, hbl_t34), hbl_t3 => hbl_t4 => (hbl2 = block.cast(Tu.Turn.xs2(), n2, n2, m, m, U32.add(U32.add(pc4, 4), 4), pc2, U32.add(U32.add(kc4, 4), 0), kc2, {==}, {==}, {==}, {==}, Tu.turn.bl.s0to2(n2, m, pc4, kc4, hbl_t1)); hbl3 = block.cast(Tu.Turn.xs3(), n2, t10, m, m, U32.add(U32.add(U32.add(pc4, 4), 4), 4), pc3, U32.add(U32.add(U32.add(kc4, 4), 0), 2), kc3, {==}, {==}, {==}, {==}, Tu.block.tail(Ma.Op.call_one{}, Cd.Local(0n), Lk.Runtime.ref(Rt.Rt.alloc()), 0, Cd.Word32.k{1}, Tu.Turn.xs3(), n2, m, U32.add(U32.add(pc4, 4), 4), U32.add(U32.add(kc4, 4), 0), 2, {==}, Tu.turn.bl.s0to2(n2, m, pc4, kc4, hbl_t2))); +hvc_alloc = Li.le([top], [Li.F{Li.C{5n}, Li.V{0n}}], Li.C{2n}, Li.V{0n}, (htop5, {==})); Tu.turn.to.alloc.cps(t8, n2, top, ws, gs_r, pg, U32.to_nat(most), Nil{}, bank, x, rs, at_alloc, cfg, m, pc4, kc4, 4294967295, gs, qs, most, htop24, htop5, hgs, hlen_fit, hpl_alloc, r52, hinv2, hbl_t3, hat, +k_ta => +m_a => hk_ta => +s3_ta => sm_ta => r5_a => hinv_a => hat_a => (+henv_a = prog_env.same3(c_src, ds, top, ps, ls, m, m_a, s3_ta, henv); +hd2_alloc = Tu.block.head.d(Ma.Op.call_one{}, Cd.Local(0n), Lk.Runtime.ref(Rt.Rt.alloc()), 0, 1, Tu.Turn.xs3(), n2, m_a, pc2, kc2, Bl.block.same3(Tu.Turn.xs2(), n2, m, m_a, pc2, kc2, s3_ta, hbl2)); +hsi_a = state_inv.same_mem(n2, top, two2, ws, gs_r, pg, U32.to_nat(most), [Te.num.of2(x)], [Fr.Saved{pc2, bank, [Te.num.of2(x)]}], False{}, m, m_a, most, sm_ta, fz, sb1, sb2, hpg1, hgs, hinv_a, r5_a); hcall_alloc = (exec_alloc(ds)(top)(ps)(ls)(Rt.Rt.alloc())(at_alloc)(body_alloc)([Te.num.of2(x)])([Te.num.of2(x)])(bank)(pc2)(ws)(gs_r)(pg)(Md.Steps(k_ta, cfg, most))(m_a)(gs)(Bool.pick(Md.Bytes(), Te.is_eq.of3(x), rs, Con{x, rs}))(qs)(most)(hmost_lt)(henv_a)(hpl_alloc)(hfind_alloc)(hd2_alloc)(hvc_alloc)(hsi_a)(hat_a)); turn.after.alloc.call(fb, nf, c_src, exec_run, ds, top, ps, ls, at_turn, at_run, body_alloc, body_run, ws, gs_r, pg, bank, x, rs, cfg, Md.Steps(k_ta, cfg, most), m_a, pc2, pc3, kc3, gs, qs, most, k_ta, hmost_lt, htop24, htop5, hlen_fit, hpl_turn, hpl_run, hfind_run, block.cast(t9, n2, t10, m_a, m_a, pc4, U32.add(at_turn, 1), kc4, Te.add.of8(at_turn), {==}, {==}, {==}, {==}, Bl.block.same3(t9, n2, m, m_a, pc4, kc4, s3_ta, hbl_t4)), Bl.block.same3(Tu.Turn.xs3(), t10, m, m_a, pc3, kc3, s3_ta, hbl3), {==}, hk_ta, {==}, henv_a, +oks => (-t12 = turn.of3(nf, prog2, x, ws, gs_r, pg, most, oks); (+t11 = Te.of3.of2(ws, gs_r, pg, most, oks); (-t7 = Nt.Turn.call(nf, Rt.Rt.alloc(), [Te.num.of2(x)], t11, fs2, w2 => t4 => Nt.Turn.alloced(w2, a2 => state.write(t4, a2, x, nf, fs2))); (%turn.call.step(nf, Rt.Rt.alloc(), [Te.num.of2(x)], t11, fs2, body_alloc, w2 => t4 => Nt.Turn.alloced(w2, a2 => state.write(t4, a2, x, nf, fs2)), hfind_alloc) : {t12 == _ : Nt.Turn}; Equal.trans(Nt.Turn, t12, Nt.Turn.sized(Te.fits.of2(x), u2 => t7), t7, prog.turn.eq(c_src, nf, x, t11), (%Equal.sym(Bool, Te.fits.of2(x), True{}, hyes) : {Nt.Turn.sized(_, u2 => t7) == t7 : Nt.Turn}; {==})))))), hcall_alloc, next_turn)))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @exec_pair2: ExecPair(c_src, nf, fb) -> @+hsi2: StateInv(t10, top, U32.mul(2, U32.from_nat(top)), ws, gs_r, pg, U32.to_nat(most), Nil{}, Nil{}, bank, m, most) -> SessionOut(TurnsBound(rs, fb), nf, Rp.Source.program(c_src), x, rs, ws, gs_r, pg, cfg, gs, qs, most)}(exec_pair, hsi)

# LAW: Full recursive turn-loop simulation over response list rs
def run.turns(rs: Md.Bytes(), +fb: Nat,
  +nf: Nat, +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +at_turn: U32, +at_alloc: U32, +at_run: U32, +body_alloc: Nt.Ins, +body_run: Nt.Ins,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +bank: Bool, +x: Re.Bs(),
  +cfg: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +hmost_lt: K.Yes(U32.is_lt(most, 65536)),
  +htop24: K.Yes(N.fits(24n, top)), +htop5: Li.Le(5n, top),
  +hpl_turn: Re.Place.at(Re.Nums.trie(ps, ls), Lk.Fn.turn(), at_turn),
  +hpl_alloc: Re.Place.at(Re.Nums.trie(ps, ls), Nt.Fn.rt{Rt.Rt.alloc()}, at_alloc),
  +hpl_run: Re.Place.at(Re.Nums.trie(ps, ls), Nt.Fn.rt{Rt.Rt.run()}, at_run),
  +hfind_alloc: {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, body_alloc}} : Maybe<&2, Nt.Fun>},
  +hfind_run: {find.funs(c_src) == Some{Fun.rt(body_run)} : Maybe<&2, Nt.Fun>},
  +henv: ProgEnv(c_src, ds, top, ps, ls, m),
  hbl_turn: Block.xs(ps, ls, m, at_turn),
  +hsi: StateInv(Re.Nums.trie(ps, ls), top, U32.mul(2, U32.from_nat(top)), ws, gs_r, pg, U32.to_nat(most), Nil{}, Nil{}, bank, m, most),
  hat: Aw.At(cfg, m, U32.add(at_turn, 1), Fr.from_nat.of7(top, bank), Fr.from_nat.of5(top, bank), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs, Con{x, rs}, qs),
  pool: ExecPool(rs, c_src, nf, fb)) ->
  SessionOut(TurnsBound(rs, fb), nf, Rp.Source.program(c_src), x, rs, ws, gs_r, pg, cfg, gs, qs, most):
  match rs hat pool:
    case Nil{} hat0 pair0:
      run.turn.sized(Te.fits.of2(x), fb, nf, c_src, pair0, ds, top, ps, ls,
        at_turn, at_alloc, at_run, body_alloc, body_run, ws, gs_r, pg, bank, x, rs, cfg, m, gs, qs, most,
        hmost_lt, htop24, htop5, hpl_turn, hpl_alloc, hpl_run, hfind_alloc, hfind_run, henv, hbl_turn, {==}, hsi, hat0,
        +r => +rest => q_out => ws2 => gs2 => pg2 => m3 => gs_2 => cfg3 => ebad => _ => _ => _ => _ =>
          K.ft(SessionOut(TurnsBound(rest, fb), nf, Rp.Source.program(c_src), r, rest, ws2, gs2, pg2, cfg3, gs_2, Con{q_out, qs}, most), Equal.cong(List<&2, Re.Bs()>, Bool, l => {\{Nil: True{}; \{Con: _ => _ => False{}; \{}}} : @xs2: List<&2, Re.Bs()> -> Bool}(l), Nil{}, Con{r, rest}, ebad)))
    case Con{+r0, +rest0} hat1 Tuple{pair0, pool_rest}:
      -t1 = U32.from_nat(Fr.Fp(0n, top, Bool.not(bank)))
      run.turn.sized(Te.fits.of2(x), fb, nf, c_src, pair0, ds, top, ps, ls,
        at_turn, at_alloc, at_run, body_alloc, body_run, ws, gs_r, pg, bank, x, rs, cfg, m, gs, qs, most,
        hmost_lt, htop24, htop5, hpl_turn, hpl_alloc, hpl_run, hfind_alloc, hfind_run, henv, hbl_turn, {==}, hsi, hat1,
        +r => +rest => +q_out => +ws2 => +gs2 => +pg2 => +m3 => +gs_2 => +cfg3 => +ers => he3 => hb3 => hs3 => ha3 =>
          +er : {r0 == r : Re.Bs()} = Equal.cong(List<&2, Re.Bs()>, Re.Bs(), l2 => {\{Nil: r0; \{Con: x2 => _ => x2; \{}}} : @xs22: List<&2, Re.Bs()> -> Re.Bs()}(l2), Con{r0, rest0}, Con{r, rest}, ers)
          +erest : {rest0 == rest : Md.Bytes()} = Equal.cong(List<&2, Re.Bs()>, List<&2, Re.Bs()>, l3 => {\{Nil: Nil{}; \{Con: _ => rest2 => rest2; \{}}} : @xs23: List<&2, Re.Bs()> -> List<&2, Re.Bs()>}(l3), Con{r0, rest0}, Con{r, rest}, ers)
          %er : SessionOut(TurnsBound(rest, fb), nf, Rp.Source.program(c_src), _, rest, ws2, gs2, pg2, cfg3, gs_2, Con{q_out, qs}, most)
          %erest : SessionOut(TurnsBound(_, fb), nf, Rp.Source.program(c_src), r0, _, ws2, gs2, pg2, cfg3, gs_2, Con{q_out, qs}, most)
          run.turns(rest0, fb, nf, c_src, ds, top, ps, ls, at_turn, at_alloc, at_run, body_alloc, body_run,
            ws2, gs2, pg2, Bool.not(bank), r0, cfg3, m3, gs_2, Con{q_out, qs}, most,
            hmost_lt, htop24, htop5, hpl_turn, hpl_alloc, hpl_run, hfind_alloc, hfind_run, he3, hb3, hs3,
            (%Equal.sym(Re.Bs(), r0, r, er) : Aw.At(cfg3, m3, U32.add(at_turn, 1), t1, Fr.from_nat.of8(top, bank), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, Con{_, rest0}, Con{q_out, qs});
             %Equal.sym(Md.Bytes(), rest0, rest, erest) : Aw.At(cfg3, m3, U32.add(at_turn, 1), t1, Fr.from_nat.of8(top, bank), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, Con{r, _}, Con{q_out, qs}); ha3),
            pool_rest))

def bodies.len.at(+regs: List<&2, Nt.Wd>, +top: Nat, +c: Rp.Source) ->
  Ly.BodiesLen(Con{Te.body.of(regs, top),
                   Con{Te2.body.out(), Ls.Source.bodies(c)}}):
  bodies.len.out(Lk.Boot.out.of(regs, Te.pages.of2(top)), Lk.Fn.boot(), 0n,
    Con{Te2.body.out(), Ls.Source.bodies(c)},
    bodies.len.out(Lk.Turn.out(), Lk.Fn.turn(), 0n, Ls.Source.bodies(c), {\{Rp.Source: +rs => +ss => ps => bodies.len.parts(ps, Te2.bodies.bodies(rs, ss), bodies.len.funs(rs, Ls.Funs.bodies(ss, Nil{}), bodies.len.funs(ss, Nil{}, Unit{}))); \{}} : @c2: Rp.Source -> Ly.BodiesLen(Ls.Source.bodies(c2))}(c)))

def CompiledProgOf(+c_src: Rp.Source, +ds: List<&2, Nat>, +w: List<&2, Word(8n)>,
  +regs: List<&2, Nt.Wd>, +top: Nat, +ps: Nm.Trie<U32>, +ls: Lk.Labels, +linked: List<&2, U32>) -> Data:
  -t1 = Re.Nums.trie(ps, ls)
  Sigma<&2, &2, U32, at_turn => Sigma<&2, &2, U32, at_alloc => Sigma<&2, &2, U32, at_run =>
    Sigma<&2, &2, Nt.Ins, body_alloc => Sigma<&2, &2, Nt.Ins, body_run =>
      K.P2({w == bytes.words(top, linked) : List<&2, Word(8n)>},
        K.P2(Dp.CodeFits(Bt.EntryCode.of2(top, linked)),
          K.P2(Li.Le(8n, top),
            K.P2(K.Yes(N.fits(24n, top)),
              K.P2(Re.Place.at(t1, Lk.Fn.turn(), at_turn),
                K.P2(Re.Place.at(t1, Nt.Fn.rt{Rt.Rt.alloc()}, at_alloc),
                  K.P2(Re.Place.at(t1, Nt.Fn.rt{Rt.Rt.run()}, at_run),
                    K.P2({Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, body_alloc}} : Maybe<&2, Nt.Fun>},
                      K.P2({find.funs(c_src) == Some{Fun.rt(body_run)} : Maybe<&2, Nt.Fun>},
                        K.P2(ProgEnv(c_src, ds, top, ps, ls, Bt.first.of2(top, linked)),
                          Bl.Block(Tu.Out.xs(Lk.Turn.out()), t1, Bt.first.of2(top, linked), U32.add(at_turn, 1), Te.add.of8(at_turn))))))))))))>>>>>

def CompiledProg(+c_src: Rp.Source, +ds: List<&2, Nat>, +w: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, List<&2, Nt.Wd>, regs =>
    Sigma<&2, &2, Nat, top =>
      Sigma<&2, &2, Nm.Trie<U32>, ps =>
        Sigma<&2, &2, Lk.Labels, ls =>
          Sigma<&2, &2, List<&2, U32>, linked =>
            K.P2({regs == Rp.Start.regs() : List<&2, Nt.Wd>},
              K.P2({top == top.bodies(c_src) : Nat},
                K.P2({linked == Lk.Bodies.link(
                  Con{Te.body.of(regs, top),
                      Con{Te2.body.out(), Ls.Source.bodies(c_src)}},
                  ps, Lk.Labels.trie(ls)) : List<&2, U32>},
                  CompiledProgOf(c_src, ds, w, regs, top, ps, ls, linked))))>>>>>

def with.compiled(A: Type, +c_src: Rp.Source, +ds: List<&2, Nat>, +w: List<&2, Word(8n)>,
  h: CompiledProg(c_src, ds, w),
  k: @+regs: List<&2, Nt.Wd> -> @+top: Nat -> @+ps: Nm.Trie<U32> -> @+ls: Lk.Labels -> @+linked: List<&2, U32> ->
    {regs == Rp.Start.regs() : List<&2, Nt.Wd>} ->
    {top == top.bodies(c_src) : Nat} ->
    {linked == Lk.Bodies.link(
      Con{Te.body.of(regs, top),
          Con{Te2.body.out(), Ls.Source.bodies(c_src)}},
      ps, Lk.Labels.trie(ls)) : List<&2, U32>} ->
    @+at_turn: U32 -> @+at_alloc: U32 -> @+at_run: U32 -> @+body_alloc: Nt.Ins -> @+body_run: Nt.Ins ->
    {w == bytes.words(top, linked) : List<&2, Word(8n)>} ->
    Dp.CodeFits(Bt.EntryCode.of2(top, linked)) ->
    Li.Le(8n, top) ->
    K.Yes(N.fits(24n, top)) ->
    Re.Place.at(Re.Nums.trie(ps, ls), Lk.Fn.turn(), at_turn) ->
    Re.Place.at(Re.Nums.trie(ps, ls), Nt.Fn.rt{Rt.Rt.alloc()}, at_alloc) ->
    Re.Place.at(Re.Nums.trie(ps, ls), Nt.Fn.rt{Rt.Rt.run()}, at_run) ->
    {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, body_alloc}} : Maybe<&2, Nt.Fun>} ->
    {find.funs(c_src) == Some{Fun.rt(body_run)} : Maybe<&2, Nt.Fun>} ->
    ProgEnv(c_src, ds, top, ps, ls, Bt.first.of2(top, linked)) ->
    Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums.trie(ps, ls), Bt.first.of2(top, linked), U32.add(at_turn, 1), Te.add.of8(at_turn)) -> A) -> A:
  (+regs, (+top, (+ps, (+ls, (+linked, (eregs, (etop, (elinked, hof)))))))) = h
  (+at_turn2, (+at_alloc2, (+at_run2, (+body_alloc2, (+body_run2, (ew, (hlim, (ht8, (ht24, (hpl_turn, (hpl_alloc, (hpl_run, (hfind_alloc, (hfind_run, (henv0, hbl_turn0))))))))))))))) = hof
  k(regs)(top)(ps)(ls)(linked)(eregs)(etop)(elinked)(at_turn2)(at_alloc2)(at_run2)(body_alloc2)(body_run2)(ew)(hlim)(ht8)(ht24)(hpl_turn)(hpl_alloc)(hpl_run)(hfind_alloc)(hfind_run)(henv0)(hbl_turn0)

def with.code.fits(A: Type, +code: List<&2, U32>, h: Dp.CodeFits(code),
  k: @+lim: U32 -> {lim == 1073725440 : U32} -> K.Yes(Nat.is_le(List.length(&2, U32, code), U32.to_nat(lim))) -> A) -> A:
  (+lim, (elim, hlen)) = h
  k(lim)(elim)(hlen)

def with.valid.funs(A: Type, +c_src: Rp.Source,
  h: K.P2(Sigma<&2, &2, Nt.Ins, ba => {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, ba}} : Maybe<&2, Nt.Fun>}>,
          Sigma<&2, &2, Nt.Ins, br => {find.funs(c_src) == Some{Fun.rt(br)} : Maybe<&2, Nt.Fun>}>),
  k: @+ba: Nt.Ins -> {Nt.Fun.find(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, ba}} : Maybe<&2, Nt.Fun>} ->
     @+br: Nt.Ins -> {find.funs(c_src) == Some{Fun.rt(br)} : Maybe<&2, Nt.Fun>} -> A) -> A:
  (p1, p2) = h
  (+ba2, hfa) = p1
  (+br2, hfr) = p2
  k(ba2)(hfa)(br2)(hfr)

def with.place(A: Type, +n: Re.Nums, +fn: Nt.Fn,
  h: Sigma<&2, &2, U32, at => Re.Place.at(n, fn, at)>,
  k: @+at: U32 -> Re.Place.at(n, fn, at) -> A) -> A:
  (+at, hpl) = h
  k(at)(hpl)

def code.drop5(+two: U32, +linked: List<&2, U32>, +m: Mm.Buffers,
  h: De.Code(Bt.EntryCode(two, linked), m, 0)) -> De.Code(linked, m, 5):
  (_, (_, (_, (_, (_, hlink))))) = h
  hlink

def with.out.body.in(A: Type, o: Cd.Out, +f: Nt.Fn, +ar: Nat, +n: Re.Nums, +m: Mm.Buffers,
  h: Ly.BodyIn(n, m, Cd.Out.body(o, f, ar)),
  k: @+at_f: U32 -> Re.Place.at(n, f, at_f) -> De.Code(De.Link.words(Ly.Body.ws(Cd.Out.body(o, f, ar)), n, Nil{}), m, at_f) -> A) -> A:
  match o h k:
    case Cd.Out{_, _, _} h0 k0:
      (+at_f, (hpl, hcd)) = h0
      k0(at_f)(hpl)(hcd)

def with.boot.run(A: Type, +regs: List<&2, Nt.Wd>, +top: Nat, +n: Re.Nums, +at_turn: U32, +max: Nat, +oks: List<&2, Bool>,
  +linked: List<&2, U32>, +turns: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +ins: Md.Bytes(), +most: U32,
  h: Bt.BootEither.of(regs, n, top, U32.mul(2, U32.from_nat(top)), at_turn, max, oks,
    Md.Start(Bt.EntryCode.of2(top, linked), turns, gs, ins),
    Bt.first.of2(top, linked), ins, Nil{}, most),
  on_oom: @+kb: Nat -> L.Le(kb, 48n) ->
    {Md.Steps(kb, Md.Start(Bt.EntryCode.of2(top, linked), turns, gs, ins), most) == Md.end.of2() : Md.Cfg} -> A,
  on_ok: @+gs_b: List<&2, Maybe<&2, Nat>> -> @+kb: Nat -> @+mb: Mm.Buffers -> L.Le(kb, 48n) ->
    Bl.Same3(Bt.first.of2(top, linked), mb) ->
    Bt.SameBuf2(Bt.first.of2(top, linked), mb) ->
    Bt.SizeMost(mb, 1, most) -> Bt.SizeMost(mb, 2, most) -> Ov.Reads(mb, 0, 5, 0) ->
    Sp.Inv(n, top, U32.mul(2, U32.from_nat(top)), Bt.Boot.state.of(regs, max, oks), Nil{}, Nil{}, True{}, mb) ->
    Aw.At(Md.Steps(kb, Md.Start(Bt.EntryCode.of2(top, linked), turns, gs, ins), most), mb,
      U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, True{})), U32.from_nat(Fr.Alt(0n, top, True{})),
      0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_b, ins, Nil{}) -> A) -> A:
  match h:
    case Inl{Tuple{+kb, Tuple{hkb, eoom}}}:
      on_oom(kb)(hkb)(eoom)
    case Inr{Tuple{+gs_b, Tuple{+kb, Tuple{+mb, Tuple{hkb, Tuple{s3_b, Tuple{s2_b, Tuple{sm1_b, Tuple{sm2_b, Tuple{r5_b, Tuple{hinv_b, hat_b}}}}}}}}}}}:
      on_ok(gs_b)(kb)(mb)(hkb)(s3_b)(s2_b)(sm1_b)(sm2_b)(r5_b)(hinv_b)(hat_b)

def with.early(A: Type, +f: Nat, +code: List<&2, U32>, +i: Re.Bs(), +rs: Md.Bytes(),
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +turns: List<&2, Nat>, +k: Word(16n), +order: List<&2, Nat>,
  +o: Sv.Spirv.Outcome,
  h: {Sv.Spirv.run(f, Te.bytes.words(code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == o : Sv.Spirv.Outcome} |
     {Sv.Spirv.run(f, Te.bytes.words(code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome},
  on_done: {Sv.Spirv.run(f, Te.bytes.words(code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == o : Sv.Spirv.Outcome} -> A,
  on_nd: {Sv.Spirv.run(f, Te.bytes.words(code), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome} -> A) -> A:
  match h:
    case Inl{eo}:
      on_done(eo)
    case Inr{end0}:
      on_nd(end0)

def compiled.prog.mk(+c_src: Rp.Source, +ds: List<&2, Nat>, +w: List<&2, Word(8n)>,
  +regs: List<&2, Nt.Wd>, +top: Nat, +b_boot: Cd.Body, +b_turn: Cd.Body,
  +ps: Nm.Trie<U32>, +ls: Lk.Labels, +linked: List<&2, U32>, +code: List<&2, U32>,
  +valid: K.Yes(Nt.Program.is_valid(Rp.Source.program(c_src), ds)),
  eregs: {regs == Rp.Start.regs() : List<&2, Nt.Wd>},
  etop: {top == Lk.Bodies.top(Ls.Source.bodies(c_src), 8n) : Nat},
  +eb_boot: {b_boot == Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n) : Cd.Body},
  +eb_turn: {b_turn == Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n) : Cd.Body},
  +eps: {ps == Lk.Places.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, 5, Nm.Trie.empty{}) : Nm.Trie<U32>},
  +els: {ls == Lk.Labels.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, Lk.Labels.new()) : Lk.Labels},
  +elinked: {linked == Lk.Bodies.link(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, ps, Lk.Labels.trie(ls)) : List<&2, U32>},
  ew0: {w == Ls.Code.bytes(Ma.Machine.words(), code) : List<&2, Word(8n)>},
  +hlim0: Dp.CodeFits(code),
  +ecode: {code == Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked) : List<&2, U32>},
  +ht8: Li.Le(8n, top),
  hlocs: Pk.BodiesLocalsLe(Ls.Source.bodies(c_src), top),
  +ht24: K.Yes(N.fits(24n, top)),
  hlfit: K.Yes(Lk.Labels.fit(ls)),
  +hdist: Ln.DistinctKeys(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}})) ->
  CompiledProg(c_src, ds, w):
  (regs, (top, (ps, (ls, (linked, (eregs, (etop,
    ((%eb_boot : {linked == Lk.Bodies.link(Con{_, Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Ls.Source.bodies(c_src)}}, ps, Lk.Labels.trie(ls)) : List<&2, U32>};
      %eb_turn : {linked == Lk.Bodies.link(Con{b_boot, Con{_, Ls.Source.bodies(c_src)}}, ps, Lk.Labels.trie(ls)) : List<&2, U32>};
      elinked),
     {\{Tuple: _ => \{Tuple: hb2 => hbs_c => (+hbs = {hbs_c : Ly.BodiesIn(Ls.Source.bodies(c_src), Re.Nums{ps, Lk.Labels.trie(ls)}, Mm.Buffers{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.leaf{Mm.Buffer{16384, Tr.Tree.none{}, Tr.Tree.none{}}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.leaf{Mm.Buffer{0, Tr.Tree.none{}, Tr.Tree.none{}}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}}, Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.leaf{Mm.Buffer{0, Tr.Tree.none{}, Tr.Tree.none{}}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.leaf{Mm.Buffer{U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.from_nat(List.length(&2, U32, linked))))))), Sv.Spirv.tree(U32.mul(2, U32.from_nat(top)) <> linked, 4, Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.leaf{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.leaf{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}}, Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.leaf{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.node{Tr.Tree.leaf{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}}}), Tr.Tree.none{}}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}, Tr.Tree.none{}}}}})}; with.out.body.in(CompiledProgOf(c_src, ds, w, regs, top, ps, ls, linked), Lk.Turn.out(), Lk.Fn.turn(), 0n, Re.Nums{ps, Lk.Labels.trie(ls)}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), (%eb_turn : Ly.BodyIn(Re.Nums{ps, Lk.Labels.trie(ls)}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), _); hb2), +at_turn => hpl_turn => hcd_turn => with.valid.funs(CompiledProgOf(c_src, ds, w, regs, top, ps, ls, linked), c_src, {\{Rp.Source: +rs => +ss => +ps2 => hv0 => (+fs = Program.funs(Rp.Source{rs, ss, ps2}); +b1 = Nt.Parts.are_named(Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, rs, ss)}, ps2}); +b2 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n); +b3 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n); +b4 = Nt.Fun.all_valid(fs, fs, ds); +h123 = K.and.l(b1 && b2 && b3, b4, hv0); +h12 = K.and.l(b1 && b2, b3, h123); +ha = K.and.r(b1, b2, h12); +hr = K.and.r(b1 && b2, b3, h123); (fun.is_in.find.go(Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.alloc()}), fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n, {==}, ha), fun.is_in.find.go(Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.run()}), fs, Nt.Fn.rt{Rt.Rt.run()}, 2n, {==}, hr))); \{}} : @c2: Rp.Source -> @hv2: K.Yes(Nt.Program.is_valid(Rp.Source.program(c2), ds)) -> K.P2(Sigma<&2, &2, Nt.Ins, ba => {Nt.Fun.find(Program.funs(c2), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, ba}} : Maybe<&2, Nt.Fun>}>, Sigma<&2, &2, Nt.Ins, br => {Nt.Fun.find(Program.funs(c2), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, br}} : Maybe<&2, Nt.Fun>}>)}(c_src, valid), +body_alloc => +hfind_alloc => +body_run => +hfind_run => with.place(CompiledProgOf(c_src, ds, w, regs, top, ps, ls, linked), Re.Nums{ps, Lk.Labels.trie(ls)}, Nt.Fn.rt{Rt.Rt.alloc()}, body.in.place(Nt.Fn.rt{Rt.Rt.alloc()}, 1n, body_alloc, Re.Nums{ps, Lk.Labels.trie(ls)}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), body.in.of.source(c_src, Re.Nums{ps, Lk.Labels.trie(ls)}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, body_alloc}, K.p2.fst(FunMem(Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, body_alloc}, Program.funs(c_src)), K.Yes(Nt.Fun.is_at(Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, body_alloc}, Nt.Fn.rt{Rt.Rt.alloc()})), fun.find.mem(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.alloc()}, Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, body_alloc}, hfind_alloc)), hbs)), at_alloc => hpl_alloc => with.place(CompiledProgOf(c_src, ds, w, regs, top, ps, ls, linked), Re.Nums{ps, Lk.Labels.trie(ls)}, Nt.Fn.rt{Rt.Rt.run()}, body.in.place(Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run, Re.Nums{ps, Lk.Labels.trie(ls)}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), body.in.of.source(c_src, Re.Nums{ps, Lk.Labels.trie(ls)}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run}, K.p2.fst(FunMem(Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run}, Program.funs(c_src)), K.Yes(Nt.Fun.is_at(Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run}, Nt.Fn.rt{Rt.Rt.run()})), fun.find.mem(Program.funs(c_src), Nt.Fn.rt{Rt.Rt.run()}, Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run}, hfind_run)), hbs)), at_run => hpl_run => {\{Cd.Body: _ => _ => _ => _ => \{Cd.Body: _ => _ => _ => _ => \{Tuple: hlok2 => \{Tuple: _ => \{Tuple: _ => hbl_bs2 => k0 => k0(hlok2)(hbl_bs2); \{}}; \{}}; \{}}; \{}}; \{}} : @b122: Cd.Body -> @b222: Cd.Body -> @h22: K.P2(Ln.LabelsOk(Lk.Labels.trie(Lk.Labels.of(Con{b122, Con{b222, Ls.Source.bodies(c_src)}}, Lk.Labels.new())), Ln.Labels.n(Lk.Labels.of(Con{b122, Con{b222, Ls.Source.bodies(c_src)}}, Lk.Labels.new()))), Ln.BodiesLabels(Con{b122, Con{b222, Ls.Source.bodies(c_src)}}, Re.Nums{ps, Lk.Labels.trie(Lk.Labels.of(Con{b122, Con{b222, Ls.Source.bodies(c_src)}}, Lk.Labels.new()))})) -> @k2: (Ln.LabelsOk(Lk.Labels.trie(Lk.Labels.of(Con{b122, Con{b222, Ls.Source.bodies(c_src)}}, Lk.Labels.new())), Ln.Labels.n(Lk.Labels.of(Con{b122, Con{b222, Ls.Source.bodies(c_src)}}, Lk.Labels.new()))) -> Ln.BodiesLabels(Ls.Source.bodies(c_src), Re.Nums{ps, Lk.Labels.trie(Lk.Labels.of(Con{b122, Con{b222, Ls.Source.bodies(c_src)}}, Lk.Labels.new()))}) -> CompiledProgOf(c_src, ds, w, regs, top, ps, ls, linked)) -> CompiledProgOf(c_src, ds, w, regs, top, ps, ls, linked)}(b_boot, b_turn, Ln.labels.program(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, ps, {\{Tuple: +lim => \{Tuple: elim => hle0 => (+elen = bodies.link.len(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, ps, Lk.Labels.trie(ls)); +hle5 : Li.Le(5n+Ln.Bodies.words_len(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}), U32.to_nat(lim)) = (%elen : Li.Le(5n+_, U32.to_nat(lim)); hle0); +hle66 : Li.Le(Nat.add(66n, Ln.Bodies.words_len(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}})), Nat.add(61n, U32.to_nat(lim))) = Li.le.sum(61n, 61n, 5n+Ln.Bodies.words_len(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}), U32.to_nat(lim), {==}, hle5); N.fits.le(32n, Nat.add(66n, Ln.Bodies.words_len(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}})), Nat.add(61n, U32.to_nat(lim)), hle66, (+hlt : K.Yes(inc.by.lt(61n, lim, 4294967295)) = (%Equal.sym(U32, lim, 1073725440, elim) : K.Yes(inc.by.lt(61n, _, 4294967295)); {==}); %inc.by.to_nat(61n, lim, 4294967295, hlt) : K.Yes(N.fits(32n, _)); Dou.fits.u32(inc.by(61n, lim))))); \{}}; \{}} : @hlim2: Dp.CodeFits(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), Lk.Bodies.link(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, ps, Lk.Labels.trie(ls)))) -> K.Yes(N.fits(32n, Nat.add(66n, Ln.Bodies.words_len(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}))))}((%elinked : Dp.CodeFits(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), _)); (%ecode : Dp.CodeFits(_); hlim0))), (%els : K.Yes(Lk.Labels.fit(_)); hlfit)), hlok3 => hbl_bs3 => (at_turn, (at_alloc, (at_run, (body_alloc, (body_run, ((%ecode : {w == Ls.Code.bytes(Ma.Machine.words(), _) : List<&2, Word(8n)>}; ew0), ((%ecode : Dp.CodeFits(_); hlim0), (ht8, (ht24, (hpl_turn, (hpl_alloc, (hpl_run, (hfind_alloc, (hfind_run, ((valid, (ht8, (ht24, (hlocs, (Ln.bodies.places(Ls.Source.bodies(c_src), Re.Nums{ps, Lk.Labels.trie(ls)}), ((%Equal.sym(Lk.Labels, ls, Lk.Labels.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, Lk.Labels.new()), els) : Ln.LabelsOk(Lk.Labels.trie(_), Ln.Labels.n(_)); hlok3), ((%Equal.sym(Lk.Labels, ls, Lk.Labels.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, Lk.Labels.new()), els) : Ln.BodiesLabels(Ls.Source.bodies(c_src), Re.Nums{ps, Lk.Labels.trie(_)}); hbl_bs3), ({\{Cd.Body: _ => _ => _ => _ => \{Cd.Body: _ => _ => _ => _ => \{Tuple: _ => \{Tuple: _ => hbs2 => hbs2; \{}}; \{}}; \{}}; \{}} : @b12: Cd.Body -> @b22: Cd.Body -> @h3: Ln.DistinctKeys(Con{b12, Con{b22, Ls.Source.bodies(c_src)}}) -> Ln.DistinctKeys(Ls.Source.bodies(c_src))}(b_boot, b_turn, hdist), hbs)))))))), Tu.turn.out.block(Re.Nums{ps, Lk.Labels.trie(ls)}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), at_turn, hcd_turn)))))))))))))))))))))); \{}}; \{}} : @h2: Ly.BodiesIn(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, Re.Nums{ps, Lk.Labels.trie(ls)}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked))) -> CompiledProgOf(c_src, ds, w, regs, top, ps, ls, linked)}((%Equal.sym(Nm.Trie<U32>, ps, Lk.Places.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, 5, Nm.Trie.empty{}), eps) : Ly.BodiesIn(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, Re.Nums{_, Lk.Labels.trie(ls)}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked))); (+ps = Lk.Places.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, 5, Nm.Trie.empty{}); Ly.bodies.places.code(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, Re.Nums{ps, Lk.Labels.trie(ls)}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), 5, Ln.places.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, 5, Nm.Trie.empty{}, Lk.Labels.trie(ls), hdist), Ly.bodies.link.at(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, ps, Lk.Labels.trie(ls), Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), 5, (%Equal.sym(Cd.Body, b_boot, Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n), eb_boot) : Ly.BodiesLen(Con{_, Con{b_turn, Ls.Source.bodies(c_src)}}); %Equal.sym(Cd.Body, b_turn, Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), eb_turn) : Ly.BodiesLen(Con{Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n), Con{_, Ls.Source.bodies(c_src)}}); bodies.len.at(regs, top, c_src)), (%eps : De.Code(Lk.Bodies.link(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, _, Lk.Labels.trie(ls)), Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), 5); (%elinked : De.Code(_, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), 5); code.drop5(U32.mul(2, U32.from_nat(top)), linked, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), Dp.first.code(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), (%ecode : Dp.CodeFits(_); hlim0))))))))))))))))))

def compiled.prog.bodies(+c_src: Rp.Source, +ds: List<&2, Nat>, +most_c: U32, +w: List<&2, Word(8n)>,
  +regs: List<&2, Nt.Wd>, +lim: U32, +code: List<&2, U32>, +top: Nat, +b_boot: Cd.Body, +b_turn: Cd.Body,
  +valid: K.Yes(Te.is_valid.program(c_src, ds)),
  eregs: {regs == Rp.Start.regs() : List<&2, Nt.Wd>},
  +etop: {top == top.bodies(c_src) : Nat},
  +eb_boot: {b_boot == Te.body.of(regs, top) : Cd.Body},
  +eb_turn: {b_turn == Te2.body.out() : Cd.Body},
  ew0: {w == Te.bytes.words(code) : List<&2, Word(8n)>},
  hlim0: Dp.CodeFits(code),
  hpok: Pk.ProgOkOf(Ls.Source.bodies(c_src), Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, most_c, lim, code)) ->
  CompiledProg(c_src, ds, w):
  (ht82, (hlocs2, (ht242, (_, (hlfit, (hdist2, (ecode, _))))))) = hpok
  +t4 = Ls.Source.bodies(c_src)
  +t2 = Lk.Places.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, 5, Nm.Trie.empty{})
  +t1 = Lk.Labels.of(Con{b_boot, Con{b_turn, Ls.Source.bodies(c_src)}}, Lk.Labels.new())
  +t3 = Lk.Bodies.link(Con{b_boot, Con{b_turn, t4}}, t2, Lk.Labels.trie(t1))
  compiled.prog.mk(c_src, ds, w, regs, top, b_boot, b_turn, t2, t1, t3, code, valid, eregs, etop, eb_boot, eb_turn, {==}, {==}, {==}, ew0, hlim0, (%Equal.sym(Nm.Trie<U32>, t2, t2, {==}) : {code == Bt.EntryCode(U32.mul(2, U32.from_nat(top)), Lk.Bodies.link(Con{b_boot, Con{b_turn, t4}}, _, Lk.Labels.trie(t1))) : List<&2, U32>}; %Equal.sym(Lk.Labels, t1, t1, {==}) : {code == Bt.EntryCode(U32.mul(2, U32.from_nat(top)), Lk.Bodies.link(Con{b_boot, Con{b_turn, t4}}, t2, Lk.Labels.trie(_))) : List<&2, U32>}; (%Equal.sym(Nat, top, top.bodies(c_src), etop) : {code == Bt.EntryCode(U32.mul(2, U32.from_nat(_)), t3) : List<&2, U32>}; ecode)), (%Equal.sym(Nat, top, top.bodies(c_src), etop) : Li.Le(8n, _); ht82), (%Equal.sym(Nat, top, top.bodies(c_src), etop) : Pk.BodiesLocalsLe(t4, _); hlocs2), (%Equal.sym(Nat, top, top.bodies(c_src), etop) : K.Yes(N.fits(24n, _)); ht242), (%Equal.sym(Lk.Labels, t1, t1, {==}) : K.Yes(Lk.Labels.fit(_)); hlfit), hdist2)

def compiled.prog.of(+c_src: Rp.Source, +ds: List<&2, Nat>, +most_c: U32, +w: List<&2, Word(8n)>,
  valid: K.Yes(Nt.Program.is_valid(Rp.Source.program(c_src), ds)),
  made: {Ls.Source.bytes(c_src, most_c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  CompiledProg(c_src, ds, w):
  f : (@+h1: K.Yes(Nt.Program.is_valid(Rp.Source.program(c_src), ds)) -> CompiledProg(c_src, ds, w)) -> CompiledProg(c_src, ds, w) = (%valid : (@+h1: {Nt.Program.is_valid(Rp.Source.program(c_src), ds) == _ : Bool} -> CompiledProg(c_src, ds, w)) -> CompiledProg(c_src, ds, w); k0 => k0({==}))
  f(valid0 => {\{Tuple: +code2 => \{Tuple: hc2 => \{Tuple: ew02 => hlim02 => {\{Tuple: +regs2 => \{Tuple: +lim2 => \{Tuple: eregs2 => \{Tuple: _ => hpok0 => compiled.prog.bodies(c_src, ds, most_c, w, regs2, lim2, code2, Lk.Bodies.top(Ls.Source.bodies(c_src), 8n), Cd.Out.body(Lk.Boot.out.of(regs2, Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(c_src), 8n)))), Lk.Fn.boot(), 0n), Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), valid0, eregs2, {==}, {==}, {==}, ew02, hlim02, (%Equal.sym(Nat, Lk.Bodies.top(Ls.Source.bodies(c_src), 8n), Lk.Bodies.top(Ls.Source.bodies(c_src), 8n), {==}) : Pk.ProgOkOf(Ls.Source.bodies(c_src), Con{Cd.Out.body(Lk.Boot.out.of(regs2, Lk.Frames.pages(U32.from_nat(_))), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Ls.Source.bodies(c_src)}}, most_c, lim2, code2); hpok0)); \{}}; \{}}; \{}}; \{}} : @h3: Pk.ProgOkClosed(Ls.Source.bodies(c_src), most_c, code2) -> CompiledProg(c_src, ds, w)}(Pk.program.code.ok(Ls.Source.bodies(c_src), most_c, code2, hc2)); \{}}; \{}}; \{}} : @h2: Sigma<&2, &2, List<&2, U32>, code3 => K.P2({Lk.Program.code(Ls.Source.bodies(c_src), most_c) == Some{code3} : Maybe<&2, List<&2, U32>>}, K.P2({w == Ls.Code.bytes(Ma.Machine.words(), code3) : List<&2, Word(8n)>}, Dp.CodeFits(code3)))> -> CompiledProg(c_src, ds, w)}({\{Tuple: +code4 => +p1 => (+hc = K.p2.fst({Lk.Program.code.box(Lk.Box{}, Ls.Source.bodies(c_src), most_c) == Some{code4} : Maybe<&2, List<&2, U32>>}, {w == Ls.Code.bytes.box(Lk.Box{}, code4) : List<&2, Word(8n)>}, p1); +ew0 = K.p2.snd({Lk.Program.code.box(Lk.Box{}, Ls.Source.bodies(c_src), most_c) == Some{code4} : Maybe<&2, List<&2, U32>>}, {w == Ls.Code.bytes.box(Lk.Box{}, code4) : List<&2, Word(8n)>}, p1); +ew = Equal.trans(List<&2, Word(8n)>, w, Ls.Code.bytes.box(Lk.Box{}, code4), Ls.Code.bytes(Lk.Box.words(Lk.Box{}), code4), ew0, {\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @code22: List<&2, U32> -> {Ls.Code.bytes.box(Lk.Box{}, code22) == Ls.Code.bytes(Lk.Box.words(Lk.Box{}), code22) : List<&2, Word(8n)>}}(code4)); (code4, (hc, (ew, {\{Lk.Box: h05 => (+top = Lk.Bodies.top(Ls.Source.bodies(c_src), 8n); +cap = Bool.pick(U32, U32.is_lt(most_c, 16777216), most_c, 16777215); (Lk.Box.limit(Lk.Box{}), ({==}, {\{False: h04 => K.none.some(List<&2, U32>, K.Yes(Nat.is_le(List.length(&2, U32, code4), U32.to_nat(Lk.Box.limit(Lk.Box{})))), code4, h04); \{True: h04 => (+b0 = Lk.Bodies.code(Con{Cd.Out.body(Lk.Boot.out.of(Lk.Box.regs(Lk.Box{}), Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), Ls.Source.bodies(c_src)}}, U32.from_nat(top)); K.p2.snd({b0 == Some{code4} : Maybe<&2, List<&2, U32>>}, K.Yes(Nat.is_le(List.length(&2, U32, code4), U32.to_nat(Lk.Box.limit(Lk.Box{})))), {\{None: h03 => K.none.some(List<&2, U32>, K.P2({None{} == Some{code4} : Maybe<&2, List<&2, U32>>}, K.Yes(Nat.is_le(List.length(&2, U32, code4), U32.to_nat(Lk.Box.limit(Lk.Box{}))))), code4, h03); \{Some: +ws3 => h03 => (+p2 = {\{True: h02 => ({==}, K.some.inj(List<&2, U32>, ws3, code4, h02)); \{False: h02 => K.none.some(List<&2, U32>, K.P2(K.Yes(False{}), {ws3 == code4 : List<&2, U32>}), code4, h02); \{}}} : @b2: Bool -> @h22: {Bool.pick(Maybe<&2, List<&2, U32>>, b2, Some{ws3}, None{}) == Some{code4} : Maybe<&2, List<&2, U32>>} -> K.P2(K.Yes(b2), {ws3 == code4 : List<&2, U32>})}(Nat.is_le(List.length(&2, U32, ws3), U32.to_nat(Lk.Box.limit(Lk.Box{}))), h03); +hle = K.p2.fst(K.Yes(Nat.is_le(List.length(&2, U32, ws3), U32.to_nat(Lk.Box.limit(Lk.Box{})))), {ws3 == code4 : List<&2, U32>}, p2); +ew2 = K.p2.snd(K.Yes(Nat.is_le(List.length(&2, U32, ws3), U32.to_nat(Lk.Box.limit(Lk.Box{})))), {ws3 == code4 : List<&2, U32>}, p2); (Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, zs => Some{zs}, ws3, code4, ew2), (%ew2 : K.Yes(Nat.is_le(List.length(&2, U32, _), U32.to_nat(Lk.Box.limit(Lk.Box{})))); hle))); \{}}} : @m22: Maybe<&2, List<&2, U32>> -> @h3: {Maybe.bind(&2, List<&2, U32>, List<&2, U32>, m22, ws2 => Lk.Code.fit.in(ws2, Lk.Box.limit(Lk.Box{}))) == Some{code4} : Maybe<&2, List<&2, U32>>} -> K.P2({m22 == Some{code4} : Maybe<&2, List<&2, U32>>}, K.Yes(Nat.is_le(List.length(&2, U32, code4), U32.to_nat(Lk.Box.limit(Lk.Box{})))))}(b0, h04))); \{}}} : @ok2: Bool -> @h4: {Lk.Program.code.go(ok2, Lk.Box.regs(Lk.Box{}), Ls.Source.bodies(c_src), U32.from_nat(top), Lk.Box.limit(Lk.Box{})) == Some{code4} : Maybe<&2, List<&2, U32>>} -> K.Yes(Nat.is_le(List.length(&2, U32, code4), U32.to_nat(Lk.Box.limit(Lk.Box{}))))}(Nat.is_le(top, U32.to_nat(cap)), h05)))); \{}} : @b3: Lk.Box -> @h5: {Lk.Program.code.in(b3, Lk.Box.regs(Lk.Box{}), Ls.Source.bodies(c_src), most_c, Lk.Box.limit(Lk.Box{})) == Some{code4} : Maybe<&2, List<&2, U32>>} -> Dp.CodeFits(code4)}(Lk.Box{}, hc))))); \{}} : @p3: Sigma<&2, &2, List<&2, U32>, code5 => K.P2({Lk.Program.code.box(Lk.Box{}, Ls.Source.bodies(c_src), most_c) == Some{code5} : Maybe<&2, List<&2, U32>>}, {w == Ls.Code.bytes.box(Lk.Box{}, code5) : List<&2, Word(8n)>})> -> Sigma<&2, &2, List<&2, U32>, code5 => K.P2({Lk.Program.code.box(Lk.Box{}, Ls.Source.bodies(c_src), most_c) == Some{code5} : Maybe<&2, List<&2, U32>>}, K.P2({w == Ls.Code.bytes(Lk.Box.words(Lk.Box{}), code5) : List<&2, Word(8n)>}, Dp.CodeFits(code5)))>}({\{None: h0 => K.none.some(List<&2, Word(8n)>, Sigma<&2, &2, List<&2, U32>, code2 => K.P2({None{} == Some{code2} : Maybe<&2, List<&2, U32>>}, {w == Ls.Code.bytes.box(Lk.Box{}, code2) : List<&2, Word(8n)>})>, w, h0); \{Some: +code2 => h0 => (code2, ({==}, Equal.sym(List<&2, Word(8n)>, Ls.Code.bytes.box(Lk.Box{}, code2), w, K.some.inj(List<&2, Word(8n)>, Ls.Code.bytes.box(Lk.Box{}, code2), w, h0)))); \{}}} : @m2: Maybe<&2, List<&2, U32>> -> @h2: {Maybe.map(&2, List<&2, U32>, List<&2, Word(8n)>, ws => Ls.Code.bytes.box(Lk.Box{}, ws), m2) == Some{w} : Maybe<&2, List<&2, Word(8n)>>} -> Sigma<&2, &2, List<&2, U32>, code3 => K.P2({m2 == Some{code3} : Maybe<&2, List<&2, U32>>}, {w == Ls.Code.bytes.box(Lk.Box{}, code3) : List<&2, Word(8n)>})>}(Lk.Program.code.box(Lk.Box{}, Ls.Source.bodies(c_src), most_c), made))))

def boot.code.extract.go(+b_boot: Cd.Body, +b_turn: Cd.Body, +bs: List<&2, Cd.Body>,
  +ps: Nm.Trie<U32>, +lt: Nm.Trie<U32>, +linked: List<&2, U32>, +m: Mm.Buffers,
  elinked: {linked == Lk.Bodies.link(Con{b_boot, Con{b_turn, bs}}, ps, lt) : List<&2, U32>},
  hlen: Ly.BodiesLen(Con{b_boot, Con{b_turn, bs}}),
  hc: De.Code(linked, m, 5)) ->
  De.Code(De.Link.words(Ly.Body.ws(b_boot), Re.Nums{ps, lt}, Nil{}), m, 5):
  {\{Cd.Body: _ => _ => _ => _ => \{Tuple: hw => _ => hw; \{}}; \{}} : @b12: Cd.Body -> @h2: Ly.BodiesCode(Con{b12, Con{b_turn, bs}}, Re.Nums{ps, lt}, m, 5) -> De.Code(De.Link.words(Ly.Body.ws(b12), Re.Nums{ps, lt}, Nil{}), m, 5)}(b_boot, Ly.bodies.link.at(Con{b_boot, Con{b_turn, bs}}, ps, lt, m, 5, hlen, (%elinked : De.Code(_, m, 5); hc)))

def source.parts(c_src: Rp.Source) -> List<&2, Nt.Part>:
  match c_src:
    case Rp.Source{rs_f, ss_f, ps_f}:
      Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, rs_f, ss_f)}, ps_f}

def source.program.eq(c_src: Rp.Source) ->
  {Rp.Source.program(c_src) == Nt.Program{source.parts(c_src), Rt.Rt.alloc(), Rt.Rt.run(), Rp.Start.regs(), Rt.Start.pages()} : Nt.Program}:
  match c_src:
    case Rp.Source{_, _, _}:
      {==}

def prog.run.of.turns(+c_src: Rp.Source, +nf: Nat, +i: Re.Bs(), +rs: Md.Bytes(), +max: Nat, +oks: List<&2, Bool>,
  +regs: List<&2, Nt.Wd>, +eregs: {regs == Rp.Start.regs() : List<&2, Nt.Wd>},
  +hle: Li.Le(Rt.Start.pages(), max)) ->
  {Nt.Program.run(nf, Rp.Source.program(c_src), i, rs, max, oks) ==
   Nt.Program.turns(rs, Nt.Program.turn(nf, Rp.Source.program(c_src), i, Nt.State{Nil{}, regs, Rt.Start.pages(), max, oks}), nf, Rp.Source.program(c_src)) : Nt.End}:
  -t2 = Rp.Source.program(c_src)
  %Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(), eregs) :
    {Nt.Program.run(nf, t2, i, rs, max, oks) ==
     Nt.Program.turns(rs, Nt.Program.turn(nf, t2, i, Nt.State{Nil{}, _, Rt.Start.pages(), max, oks}), nf, t2) : Nt.End}
  (%Equal.sym(Nt.Program, t2, Nt.Program{source.parts(c_src), Rt.Rt.alloc(), Rt.Rt.run(), Rp.Start.regs(), Rt.Start.pages()}, source.program.eq(c_src)) : {Nt.Program.run(nf, _, i, rs, max, oks) == Nt.Program.turns(rs, Nt.Program.turn(nf, _, i, Te3.State.regs(max, oks)), nf, _) : Nt.End}; (+pr : Nt.Program = Nt.Program{source.parts(c_src), Rt.Rt.alloc(), Rt.Rt.run(), Rp.Start.regs(), Rt.Start.pages()}; -t1 = Nt.Program.turns(rs, Nt.Program.turn(nf, pr, i, Te3.State.regs(max, oks)), nf, pr); %Equal.sym(Bool, Te3.is_le.of3(max), True{}, hle) : {Nt.Program.run.if(_, u => t1) == t1 : Nt.End}; {==}))

# LAW 1: a_run_ends_only_as_its_program_does (parameterized by ExecPool)
def EndsOnlyGoal(+c: Rp.Source, +w: List<&2, Word(8n)>, +f: Nat, +i: Re.Bs(), +rs: Md.Bytes(),
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +ok: Bool, +turns: List<&2, Nat>, +k: Word(16n), +order: List<&2, Nat>) -> Type:
  -t1 = Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, turns, k, order})
  Sigma<&2, &1, Nat, f0 => Sigma<&2, &1, List<&2, Bool>, oks =>
    {Te.run.program(f0, c, i, rs, m, oks) == Nt.End.wrong{} : Nt.End} |
      {t1 == Ls.End.outcome(Te.run.program(f0, c, i, rs, m, oks)) : Sv.Spirv.Outcome} |
      {t1 == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome} |
      {t1 == Te.out_of_memory.of2() : Sv.Spirv.Outcome} |
      {t1 == Sv.Spirv.Outcome.refused{} : Sv.Spirv.Outcome}>>

def run.ends_only_as_program(+fb: Nat,
  +c: Rp.Source, +ds: List<&2, Nat>, +most_c: U32, +w: List<&2, Word(8n)>,
  +valid: K.Yes(Te.is_valid.program(c, ds)),
  +made: {Ls.Source.bytes(c, most_c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>},
  +f: Nat, +i: Re.Bs(), +rs: Md.Bytes(), +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>,
  ok: Bool, +turns: List<&2, Nat>, +k: Word(16n), +order: List<&2, Nat>,
  pool: ExecPool(rs, c, Lw.Long(f, turns), fb)) ->
  EndsOnlyGoal(c, w, f, i, rs, m, grows, ok, turns, k, order):
  By.bool(ok, ok2 => EndsOnlyGoal(c, w, f, i, rs, m, grows, ok2, turns, k, order), with.compiled(EndsOnlyGoal(c, w, f, i, rs, m, grows, True{}, turns, k, order), c, ds, w, compiled.prog.of(c, ds, most_c, w, valid, made), +regs => +top => +ps => +ls => +linked => +eregs => _ => elinked => +at_turn => at_alloc => at_run => body_alloc => body_run => +ew => +hlim => ht8 => +ht24 => +hpl_turn => hpl_alloc => hpl_run => hfind_alloc => hfind_run => henv0 => hbl_turn0 => (+prog = Rp.Source.program(c); +most = Sv.Spirv.most(m); +hmost_lt = Dp.most.lt65536(m); +emost = Dp.most.to_nat(m); +elen_regs : {List.length(&2, Nt.Wd, regs) == 8n : Nat} = (%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(), eregs) : {List.length(&2, Nt.Wd, _) == 8n : Nat}; {==}); +hgs_regs : Li.Le(List.length(&2, Nt.Wd, regs), 8n) = (%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(), eregs) : Li.Le(List.length(&2, Nt.Wd, _), 8n); {==}); +hrok : Bt.AllOk(regs, Re.Nums.trie(ps, ls)) = (%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(), eregs) : Bt.AllOk(_, Re.Nums.trie(ps, ls)); Bt.start.regs.ok(Re.Nums.trie(ps, ls))); with.code.fits(EndsOnlyGoal(c, w, f, i, rs, m, grows, True{}, turns, k, order), Bt.EntryCode.of2(top, linked), hlim, +lim => elim => hlen0 => with.boot.run(EndsOnlyGoal(c, w, f, i, rs, m, grows, True{}, turns, k, order), regs, top, Re.Nums.trie(ps, ls), at_turn, U32.to_nat(most), Nil{}, linked, turns, grows, Con{i, rs}, most, Bt.start.boot.run(regs, top, Re.Nums.trie(ps, ls), at_turn, U32.to_nat(most), Nil{}, linked, turns, grows, Con{i, rs}, most, hpl_turn, elen_regs, hrok, ht24, hmost_lt, lim, (%Equal.sym(U32, lim, 1073725440, elim) : {Bt.u32.hi30(_) == Word.zero(2n) : Word(2n)}; {==}), hlen0, mb => hcd => boot.code.extract.go( Te.body.of(regs, top), Te2.body.out(), Ls.Source.bodies(c), ps, Lk.Labels.trie(ls), linked, mb, elinked, bodies.len.at(regs, top, c), hcd)), +kb => _ => eoom => with.early(EndsOnlyGoal(c, w, f, i, rs, m, grows, True{}, turns, k, order), f, Bt.EntryCode.of2(top, linked), i, rs, m, grows, turns, k, order, Te.out_of_memory.of2(), Dp.run.early(f, kb, Bt.EntryCode.of2(top, linked), i, rs, m, grows, turns, k, order, Te.out_of_memory.of2(), hlim, eoom), eo => (0n, (Nil{}, Inr{Inr{Inr{Inl{ %Equal.sym(List<&2, Word(8n)>, w, bytes.words(top, linked), ew) : {Sv.Spirv.run(f, _, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Te.out_of_memory.of2() : Sv.Spirv.Outcome}; eo}}}})), end0 => (0n, (Nil{}, Inr{Inr{Inl{ %Equal.sym(List<&2, Word(8n)>, w, bytes.words(top, linked), ew) : {Sv.Spirv.run(f, _, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}; end0}}}))), +gs_b => +kb => +mb => _ => +s3_b => s2_b => sm1_b => sm2_b => r5_b => +hinv_b => hat_b => (+sb1_b = size_most.to.bound(mb, 1, most, hmost_lt, sm1_b); +hpg_le = boot.pages.le(regs, Re.Nums.trie(ps, ls), top, U32.mul(2, U32.from_nat(top)), U32.to_nat(most), mb, most, hinv_b, sb1_b); +htop5 = Li.le([top], [Li.F{Li.C{8n}, Li.V{0n}}], Li.C{5n}, Li.V{0n}, (ht8, {==})); +f0 = Lw.Long(f, turns); with.session(EndsOnlyGoal(c, w, f, i, rs, m, grows, True{}, turns, k, order), TurnsBound(rs, fb), f0, prog, i, rs, Nil{}, regs, Rt.Start.pages(), Md.Steps(kb, Md.Start(Bt.EntryCode.of2(top, linked), turns, grows, Con{i, rs}), most), gs_b, Nil{}, most, run.turns(rs, fb, f0, c, ds, top, ps, ls, at_turn, at_alloc, at_run, body_alloc, body_run, Nil{}, regs, Rt.Start.pages(), True{}, i, Md.Steps(kb, Md.Start(Bt.EntryCode.of2(top, linked), turns, grows, Con{i, rs}), most), mb, gs_b, Nil{}, most, hmost_lt, ht24, htop5, hpl_turn, hpl_alloc, hpl_run, hfind_alloc, hfind_run, prog_env.same3(c, ds, top, ps, ls, Bt.first.of2(top, linked), mb, s3_b, henv0), Bl.block.same3(Tu.Out.xs(Lk.Turn.out()), Re.Nums.trie(ps, ls), Bt.first.of2(top, linked), mb, U32.add(at_turn, 1), Te.add.of8(at_turn), s3_b, hbl_turn0), (hinv_b, (r5_b, (flat_zero.of.none(mb, Mm.Buffers.at(mb, 2), {==}, s2_b), (sb1_b, (size_most.to.bound(mb, 2, most, hmost_lt, sm2_b), ({==}, hgs_regs)))))), hat_b, pool), +oks => _ => ewr => (+erun_eq : {run.Pages2(f0, prog, i, rs, m, oks) == turns.turn(rs, f0, prog, i, regs, most, oks) : Nt.End} = (%emost : {Nt.Program.run(f0, prog, i, rs, _, oks) == turns.turn(rs, f0, prog, i, regs, most, oks) : Nt.End}; prog.run.of.turns(c, f0, i, rs, U32.to_nat(most), oks, regs, eregs, hpg_le)); (f0, (oks, Inl{Equal.trans(Nt.End, run.Pages2(f0, prog, i, rs, m, oks), turns.turn(rs, f0, prog, i, regs, most, oks), Nt.End.wrong{}, erun_eq, ewr)}))), +oks => _ => _ => +kt => +vs_on => +mb_on => +b_on => +r_on => hge_t => eon => (+eon_all : {Md.Steps(Nat.add(kb, kt), Md.Start(Bt.EntryCode.of2(top, linked), turns, grows, Con{i, rs}), most) == Md.Cfg.on{vs_on, mb_on, b_on, r_on} : Md.Cfg} = Equal.trans(Md.Cfg, Md.Steps(Nat.add(kb, kt), Md.Start(Bt.EntryCode.of2(top, linked), turns, grows, Con{i, rs}), most), Md.Steps(kt, Md.Steps(kb, Md.Start(Bt.EntryCode.of2(top, linked), turns, grows, Con{i, rs}), most), most), Md.Cfg.on{vs_on, mb_on, b_on, r_on}, Hs.steps.add(kb, kt, Md.Start(Bt.EntryCode.of2(top, linked), turns, grows, Con{i, rs}), most), eon); {\{Tuple: vs22 => \{Tuple: m2 => \{Tuple: b22 => \{Tuple: r22 => eon2 => (+ego = {(%Lw.goes_on(Te.length.of5(), U32.inc(U32{Sd.Word.pad(16n, 16n, k)}), Sv.Spirv.most(m), Bt.EntryCode.of2(top, linked), order, turns, grows, Con{i, rs}, f, vs22, m2, b22, r22, Dp.machine.single.le(), Dp.groups.pos(k), eon2) : {Sv.Spirv.run(f, bytes.words(top, linked), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == _ : Sv.Spirv.Outcome}; Dp.run.eq.host(f, Bt.EntryCode.of2(top, linked), i, rs, m, grows, turns, k, order, hlim)) : {Sv.Spirv.run(f, bytes.words(top, linked), i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}}; (f0, (oks, Inr{Inr{Inl{ %Equal.sym(List<&2, Word(8n)>, w, bytes.words(top, linked), ew) : {Sv.Spirv.run(f, _, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}; ego}}}))); \{}}; \{}}; \{}}; \{}} : @h2: Sigma<&2, &2, List<&2, U32>, vs23 => Sigma<&2, &2, Mm.Buffers, m22 => Sigma<&2, &2, Nat, b23 => Sigma<&2, &2, Md.Rest, r23 => {Md.Steps(f0, Md.Start(Bt.EntryCode.of2(top, linked), turns, grows, Con{i, rs}), most) == Md.Cfg.on{vs23, m22, b23, r23} : Md.Cfg}>>>> -> EndsOnlyGoal(c, w, f, i, rs, m, grows, True{}, turns, k, order)}((+esum : {Nat.add(f0, Nat.sub(Nat.add(kb, kt), f0)) == Nat.add(kb, kt) : Nat} = K.le.sub(f0, Nat.add(kb, kt), le.add.l(f0, kb, kt, hge_t)); +h1 : {Md.Steps(Nat.sub(Nat.add(kb, kt), f0), Md.Steps(f0, Md.Start(Bt.EntryCode.of2(top, linked), turns, grows, Con{i, rs}), most), most) == Md.Cfg.on{vs_on, mb_on, b_on, r_on} : Md.Cfg} = %Hs.steps.add(f0, Nat.sub(Nat.add(kb, kt), f0), Md.Start(Bt.EntryCode.of2(top, linked), turns, grows, Con{i, rs}), most) : {_ == Md.Cfg.on{vs_on, mb_on, b_on, r_on} : Md.Cfg}; (%Equal.sym(Nat, Nat.add(f0, Nat.sub(Nat.add(kb, kt), f0)), Nat.add(kb, kt), esum) : {Md.Steps(_, Md.Start(Bt.EntryCode.of2(top, linked), turns, grows, Con{i, rs}), most) == Md.Cfg.on{vs_on, mb_on, b_on, r_on} : Md.Cfg}; eon_all); steps.prefix.on.go(Md.Steps(f0, Md.Start(Bt.EntryCode.of2(top, linked), turns, grows, Con{i, rs}), most), Nat.sub(Nat.add(kb, kt), f0), most, vs_on, mb_on, b_on, r_on, h1)))), +oks => _ => +kt => _ => edone => (+erun_eq : {run.Pages2(f0, prog, i, rs, m, oks) == turns.turn(rs, f0, prog, i, regs, most, oks) : Nt.End} = (%emost : {Nt.Program.run(f0, prog, i, rs, _, oks) == turns.turn(rs, f0, prog, i, regs, most, oks) : Nt.End}; prog.run.of.turns(c, f0, i, rs, U32.to_nat(most), oks, regs, eregs, hpg_le)); +eout : {Ls.End.outcome(End.prepend(Nil{}, turns.turn(rs, f0, prog, i, regs, most, oks))) == Ls.End.outcome(run.Pages2(f0, prog, i, rs, m, oks)) : Sv.Spirv.Outcome} = Equal.cong(Nt.End, Sv.Spirv.Outcome, e => Ls.End.outcome(e), End.prepend(Nil{}, turns.turn(rs, f0, prog, i, regs, most, oks)), run.Pages2(f0, prog, i, rs, m, oks), (%Equal.sym(Nt.End, run.Pages2(f0, prog, i, rs, m, oks), turns.turn(rs, f0, prog, i, regs, most, oks), erun_eq) : {End.prepend(Nil{}, turns.turn(rs, f0, prog, i, regs, most, oks)) == _ : Nt.End}; end.prepend.nil(turns.turn(rs, f0, prog, i, regs, most, oks)))); +ed_all : {Md.Steps(Nat.add(kb, kt), Md.Start(Bt.EntryCode.of2(top, linked), turns, grows, Con{i, rs}), most) == Md.Cfg.end{Ls.End.outcome(run.Pages2(f0, prog, i, rs, m, oks))} : Md.Cfg} = Equal.trans(Md.Cfg, Md.Steps(Nat.add(kb, kt), Md.Start(Bt.EntryCode.of2(top, linked), turns, grows, Con{i, rs}), most), Md.Steps(kt, Md.Steps(kb, Md.Start(Bt.EntryCode.of2(top, linked), turns, grows, Con{i, rs}), most), most), Md.Cfg.end{Ls.End.outcome(run.Pages2(f0, prog, i, rs, m, oks))}, Hs.steps.add(kb, kt, Md.Start(Bt.EntryCode.of2(top, linked), turns, grows, Con{i, rs}), most), (%eout : {Md.Steps(kt, Md.Steps(kb, Md.Start(Bt.EntryCode.of2(top, linked), turns, grows, Con{i, rs}), most), most) == Md.Cfg.end{_} : Md.Cfg}; edone)); with.early(EndsOnlyGoal(c, w, f, i, rs, m, grows, True{}, turns, k, order), f, Bt.EntryCode.of2(top, linked), i, rs, m, grows, turns, k, order, Ls.End.outcome(run.Pages2(f0, prog, i, rs, m, oks)), Dp.run.early(f, Nat.add(kb, kt), Bt.EntryCode.of2(top, linked), i, rs, m, grows, turns, k, order, Ls.End.outcome(run.Pages2(f0, prog, i, rs, m, oks)), hlim, ed_all), eo => (f0, (oks, Inr{Inl{ %Equal.sym(List<&2, Word(8n)>, w, bytes.words(top, linked), ew) : {Sv.Spirv.run(f, _, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Ls.End.outcome(run.Pages2(f0, prog, i, rs, m, oks)) : Sv.Spirv.Outcome}; eo}})), end0 => (f0, (oks, Inr{Inr{Inl{ %Equal.sym(List<&2, Word(8n)>, w, bytes.words(top, linked), ew) : {Sv.Spirv.run(f, _, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}; end0}}})))))))))), with.compiled(EndsOnlyGoal(c, w, f, i, rs, m, grows, False{}, turns, k, order), c, ds, w, compiled.prog.of(c, ds, most_c, w, valid, made), regs => +top => ps => ls => +linked => _ => _ => _ => _ => _ => _ => _ => _ => ew => hlim => _ => _ => _ => _ => _ => _ => _ => _ => _ => (0n, (Nil{}, Inr{Inr{Inr{Inr{ %Equal.sym(List<&2, Word(8n)>, w, bytes.words(top, linked), ew) : {Sv.Spirv.run(f, _, i, rs, Sv.Spirv.Driver{m, grows, False{}, turns, k, order}) == Sv.Spirv.Outcome.refused{} : Sv.Spirv.Outcome} Dp.run.refused(f, Bt.EntryCode.of2(top, linked), i, rs, m, grows, turns, k, order, hlim)}}}}))))

# LAW 2: a_run_ends_when_its_program_does (parameterized by ExecPool)
def EndsWhenInner(+f: Nat, +nf: Nat, +c: Rp.Source, +w: List<&2, Word(8n)>, +i: Re.Bs(), +rs: Md.Bytes(),
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +ok: Bool, +turns: List<&2, Nat>, +k: Word(16n), +order: List<&2, Nat>) -> Type:
  Sigma<&2, &1, List<&2, Bool>, oks =>
    @known: K.Yes(Ls.End.is_known(Te.run.program(nf, c, i, rs, m, oks))) ->
    {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, turns, k, order}) == Ls.End.outcome(Te.run.program(nf, c, i, rs, m, oks)) : Sv.Spirv.Outcome} |
      {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, turns, k, order}) == Te.out_of_memory.of2() : Sv.Spirv.Outcome} |
      {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, turns, k, order}) == Sv.Spirv.Outcome.refused{} : Sv.Spirv.Outcome}>

def run.ends_when_program_does(+fb: Nat,
  +c: Rp.Source, +ds: List<&2, Nat>, +most_c: U32, +w: List<&2, Word(8n)>,
  +valid: K.Yes(Te.is_valid.program(c, ds)),
  +made: {Ls.Source.bytes(c, most_c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>},
  +nf: Nat, +i: Re.Bs(), +rs: Md.Bytes(), +m: Word(64n), +k: Word(16n),
  pool: ExecPool(rs, c, nf, fb)) ->
  Sigma<&2, &1, Nat, f =>
    @+grows: List<&2, Maybe<&2, Nat>> -> @+ok: Bool -> @+turns: List<&2, Nat> -> @+order: List<&2, Nat> ->
    EndsWhenInner(f, nf, c, w, i, rs, m, grows, ok, turns, k, order)>:
  +t13 = compiled.prog.of(c, ds, most_c, w, valid, made)
  +t11 = Te.out_of_memory.of2()
  +t7 = Sd.Word.pad(16n, 16n, k)
  +f = Lw.Bound(Nat.add(48n, TurnsBound(rs, fb)), U32.inc(U32{t7}))
  (f, +grows => ok => +turns => +order =>
    By.bool(ok, ok2 => EndsWhenInner(Lw.Bound(Nat.add(48n, TurnsBound(rs, fb)), U32.inc(U32{t7})), nf, c, w, i, rs, m, grows, ok2, turns, k, order), with.compiled(EndsWhenInner(Lw.Bound(Nat.add(48n, TurnsBound(rs, fb)), U32.inc(U32{t7})), nf, c, w, i, rs, m, grows, True{}, turns, k, order), c, ds, w, t13, +regs => +top => +ps => +ls => +linked => +eregs => _ => elinked => +at_turn => at_alloc => at_run => body_alloc => body_run => +ew => +hlim => ht8 => +ht24 => +hpl_turn => hpl_alloc => hpl_run => hfind_alloc => hfind_run => henv0 => hbl_turn0 => (+t9 = Bt.EntryCode.of2(top, linked); (+t8 = Re.Nums.trie(ps, ls); (+t2 = Md.Start(t9, turns, grows, Con{i, rs}); (+prog = Rp.Source.program(c); +most = Sv.Spirv.most(m); +hmost_lt = Dp.most.lt65536(m); +emost = Dp.most.to_nat(m); +groups = U32.inc(U32{t7}); +k_max = Nat.add(48n, TurnsBound(rs, fb)); +f2 = Lw.Bound(k_max, groups); -t1 = Sv.Spirv.run(f2, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}); +elen_regs : {List.length(&2, Nt.Wd, regs) == 8n : Nat} = (%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(), eregs) : {List.length(&2, Nt.Wd, _) == 8n : Nat}; {==}); +hgs_regs : Li.Le(List.length(&2, Nt.Wd, regs), 8n) = (%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(), eregs) : Li.Le(List.length(&2, Nt.Wd, _), 8n); {==}); +hrok : Bt.AllOk(regs, t8) = (%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(), eregs) : Bt.AllOk(_, t8); Bt.start.regs.ok(t8)); with.code.fits(EndsWhenInner(f2, nf, c, w, i, rs, m, grows, True{}, turns, k, order), t9, hlim, +lim => elim => hlen0 => with.boot.run(EndsWhenInner(f2, nf, c, w, i, rs, m, grows, True{}, turns, k, order), regs, top, t8, at_turn, U32.to_nat(most), Nil{}, linked, turns, grows, Con{i, rs}, most, Bt.start.boot.run(regs, top, t8, at_turn, U32.to_nat(most), Nil{}, linked, turns, grows, Con{i, rs}, most, hpl_turn, elen_regs, hrok, ht24, hmost_lt, lim, (%Equal.sym(U32, lim, 1073725440, elim) : {Bt.u32.hi30(_) == Word.zero(2n) : Word(2n)}; {==}), hlen0, mb => hcd => boot.code.extract.go( Te.body.of(regs, top), Te2.body.out(), Ls.Source.bodies(c), ps, Lk.Labels.trie(ls), linked, mb, elinked, bodies.len.at(regs, top, c), hcd)), +kb => hkb => eoom => (Nil{}, known => Inr{Inl{ %Equal.sym(List<&2, Word(8n)>, w, bytes.words(top, linked), ew) : {Sv.Spirv.run(f2, _, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == t11 : Sv.Spirv.Outcome}; Dp.run.ends(f2, kb, t9, i, rs, m, grows, turns, k, order, t11, hlim, eoom, lw.bound.mono(kb, k_max, groups, le.add.r(kb, 48n, TurnsBound(rs, fb), hkb)))}}), +gs_b => +kb => +mb => hkb => +s3_b => s2_b => sm1_b => sm2_b => r5_b => +hinv_b => hat_b => (+t12 = Md.Steps(kb, t2, most); (+sb1_b = size_most.to.bound(mb, 1, most, hmost_lt, sm1_b); +hpg_le = boot.pages.le(regs, t8, top, U32.mul(2, U32.from_nat(top)), U32.to_nat(most), mb, most, hinv_b, sb1_b); +htop5 = Li.le([top], [Li.F{Li.C{8n}, Li.V{0n}}], Li.C{5n}, Li.V{0n}, (ht8, {==})); with.session(EndsWhenInner(f2, nf, c, w, i, rs, m, grows, True{}, turns, k, order), TurnsBound(rs, fb), nf, prog, i, rs, Nil{}, regs, Rt.Start.pages(), t12, gs_b, Nil{}, most, run.turns(rs, fb, nf, c, ds, top, ps, ls, at_turn, at_alloc, at_run, body_alloc, body_run, Nil{}, regs, Rt.Start.pages(), True{}, i, t12, mb, gs_b, Nil{}, most, hmost_lt, ht24, htop5, hpl_turn, hpl_alloc, hpl_run, hfind_alloc, hfind_run, prog_env.same3(c, ds, top, ps, ls, Bt.first.of2(top, linked), mb, s3_b, henv0), Bl.block.same3(Tu.Out.xs(Lk.Turn.out()), t8, Bt.first.of2(top, linked), mb, U32.add(at_turn, 1), Te.add.of8(at_turn), s3_b, hbl_turn0), (hinv_b, (r5_b, (flat_zero.of.none(mb, Mm.Buffers.at(mb, 2), {==}, s2_b), (sb1_b, (size_most.to.bound(mb, 2, most, hmost_lt, sm2_b), ({==}, hgs_regs)))))), hat_b, pool), +oks => _ => ewr => (-t14 = turns.turn(rs, nf, prog, i, regs, most, oks); (-t5 = run.Pages2(nf, prog, i, rs, m, oks); (+erun_eq : {t5 == t14 : Nt.End} = (%emost : {Nt.Program.run(nf, prog, i, rs, _, oks) == t14 : Nt.End}; prog.run.of.turns(c, nf, i, rs, U32.to_nat(most), oks, regs, eregs, hpg_le)); (oks, known => (+ef : K.Yes(False{}) = Equal.trans(Bool, False{}, Ls.End.is_known(t5), True{}, (%Equal.sym(Nt.End, t5, Nt.End.wrong{}, (%ewr : {t5 == _ : Nt.End}; erun_eq)) : {Ls.End.is_known(Nt.End.wrong{}) == Ls.End.is_known(_) : Bool}; {==}), known); K.ff({t1 == Ls.End.outcome(t5) : Sv.Spirv.Outcome} | {t1 == t11 : Sv.Spirv.Outcome} | {t1 == Sv.Spirv.Outcome.refused{} : Sv.Spirv.Outcome}, ef)))))), +oks => _ => emo => _ => _ => _ => _ => _ => _ => _ => (-t15 = turns.turn(rs, nf, prog, i, regs, most, oks); (-t6 = run.Pages2(nf, prog, i, rs, m, oks); (+erun_eq : {t6 == t15 : Nt.End} = (%emost : {Nt.Program.run(nf, prog, i, rs, _, oks) == t15 : Nt.End}; prog.run.of.turns(c, nf, i, rs, U32.to_nat(most), oks, regs, eregs, hpg_le)); (oks, known => (+ef : K.Yes(False{}) = Equal.trans(Bool, False{}, Ls.End.is_known(t6), True{}, (%Equal.sym(Nt.End, t6, Nt.End.more{}, (%emo : {t6 == _ : Nt.End}; erun_eq)) : {Ls.End.is_known(Nt.End.more{}) == Ls.End.is_known(_) : Bool}; {==}), known); K.ff({t1 == Ls.End.outcome(t6) : Sv.Spirv.Outcome} | {t1 == t11 : Sv.Spirv.Outcome} | {t1 == Sv.Spirv.Outcome.refused{} : Sv.Spirv.Outcome}, ef)))))), +oks => _ => +kt => hkt => edone => (+t4 = run.Pages2(nf, prog, i, rs, m, oks); +t10 = Ls.End.outcome(t4); (+t3 = turns.turn(rs, nf, prog, i, regs, most, oks); -t16 = End.prepend(Nil{}, t3); (+erun_eq : {t4 == t3 : Nt.End} = (%emost : {Nt.Program.run(nf, prog, i, rs, _, oks) == t3 : Nt.End}; prog.run.of.turns(c, nf, i, rs, U32.to_nat(most), oks, regs, eregs, hpg_le)); +eout : {Ls.End.outcome(t16) == t10 : Sv.Spirv.Outcome} = Equal.cong(Nt.End, Sv.Spirv.Outcome, e => Ls.End.outcome(e), t16, t4, (%Equal.sym(Nt.End, t4, t3, erun_eq) : {t16 == _ : Nt.End}; end.prepend.nil(t3))); +ed_all : {Md.Steps(Nat.add(kb, kt), t2, most) == Md.Cfg.end{t10} : Md.Cfg} = Equal.trans(Md.Cfg, Md.Steps(Nat.add(kb, kt), t2, most), Md.Steps(kt, t12, most), Md.Cfg.end{t10}, Hs.steps.add(kb, kt, t2, most), (%eout : {Md.Steps(kt, t12, most) == Md.Cfg.end{_} : Md.Cfg}; edone)); (oks, known => Inl{%Equal.sym(List<&2, Word(8n)>, w, bytes.words(top, linked), ew) : {Sv.Spirv.run(f2, _, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == t10 : Sv.Spirv.Outcome}; Dp.run.ends(f2, Nat.add(kb, kt), t9, i, rs, m, grows, turns, k, order, t10, hlim, ed_all, lw.bound.mono(Nat.add(kb, kt), k_max, groups, Li.le.sum(kb, 48n, kt, TurnsBound(rs, fb), hkb, hkt)))})))))))))))))), with.compiled(EndsWhenInner(Lw.Bound(Nat.add(48n, TurnsBound(rs, fb)), U32.inc(U32{t7})), nf, c, w, i, rs, m, grows, False{}, turns, k, order), c, ds, w, t13, regs => +top => ps => ls => +linked => _ => _ => _ => _ => _ => _ => _ => _ => ew => hlim => _ => _ => _ => _ => _ => _ => _ => _ => _ => (+f2 = Lw.Bound(Nat.add(48n, TurnsBound(rs, fb)), U32.inc(U32{t7})); (Nil{}, known => Inr{Inr{ %Equal.sym(List<&2, Word(8n)>, w, bytes.words(top, linked), ew) : {Sv.Spirv.run(f2, _, i, rs, Sv.Spirv.Driver{m, grows, False{}, turns, k, order}) == Sv.Spirv.Outcome.refused{} : Sv.Spirv.Outcome}; Dp.run.refused(f2, Bt.EntryCode.of2(top, linked), i, rs, m, grows, turns, k, order, hlim)}})))))

def run.enough.branch(+has33: Bool, +fb: Nat,
  +c: Rp.Source, +ds: List<&2, Nat>, +w: List<&2, Word(8n)>,
  +nf: Nat, +i: Re.Bs(), +rs: Md.Bytes(), +m: Word(64n), +k: Word(16n),
  +grows: List<&2, Maybe<&2, Nat>>, +turns: List<&2, Nat>, +order: List<&2, Nat>,
  hcomp: CompiledProg(c, ds, w),
  frames_fit: K.Yes(Nat.is_le(U32.to_nat(Lk.Frames.pages(U32.from_nat(top.bodies(c)))), Ls.Pages(m))),
  known: K.Yes(Ls.End.is_known(Nt.Program.run(nf, Rp.Source.program(c), i, rs, Ls.Pages(m), Nil{}))),
  grants: K.Yes(Sv.Spirv.grants(grows)),
  ehas: {Nat.is_le(Rt.Start.pages(), Ls.Pages(m)) == has33 : Bool},
  pool: ExecPool(rs, c, nf, fb)) ->
  {Sv.Spirv.run(Lw.Bound(Nat.add(48n, TurnsBound(rs, fb)), U32.inc(U32{Sd.Word.pad(16n, 16n, k)})),
    w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) ==
   Ls.End.outcome(Nt.Program.run(nf, Rp.Source.program(c), i, rs, Ls.Pages(m), Nil{})) : Sv.Spirv.Outcome}:
  match has33 ehas:
    case False{} +hno:
      with.compiled(
        {Sv.Spirv.run(Lw.Bound(Nat.add(48n, TurnsBound(rs, fb)), U32.inc(U32{Sd.Word.pad(16n, 16n, k)})),
          w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) ==
         Ls.End.outcome(Nt.Program.run(nf, Rp.Source.program(c), i, rs, Ls.Pages(m), Nil{})) : Sv.Spirv.Outcome},
        c, ds, w, hcomp,
        +regs => +top => +ps => +ls => +linked => +eregs => _ => elinked => +at_turn => _ => _ => _ => _ => ew => +hlim => _ => ht24 => hpl_turn => _ => _ => _ => _ => _ => _ =>
          +prog = Rp.Source.program(c)
          +most = Sv.Spirv.most(m)
          +hmost_lt = Dp.most.lt65536(m)
          +emost = Dp.most.to_nat(m)
          +groups = U32.inc(U32{Sd.Word.pad(16n, 16n, k)})
          +k_max = Nat.add(48n, TurnsBound(rs, fb))
          +f = Lw.Bound(k_max, groups)
          +elen_regs : {List.length(&2, Nt.Wd, regs) == 8n : Nat} =
            (%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(), eregs) : {List.length(&2, Nt.Wd, _) == 8n : Nat}; {==})
          +hrok : Bt.AllOk(regs, Re.Nums.trie(ps, ls)) =
            (%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(), eregs) : Bt.AllOk(_, Re.Nums.trie(ps, ls)); Bt.start.regs.ok(Re.Nums.trie(ps, ls)))
          +eshort : {run.Pages(nf, prog, i, rs, m) == Nt.End.memory{} : Nt.End} =
            {(%Equal.sym(Nt.Program, Rp.Source.program(c), Nt.Program{source.parts(c), Rt.Rt.alloc(), Rt.Rt.run(), Rp.Start.regs(), Rt.Start.pages()}, source.program.eq(c)) : {Nt.Program.run(nf, _, i, rs, Ls.Pages(m), Nil{}) == Nt.End.memory{} : Nt.End}; (+pr : Nt.Program = Nt.Program{source.parts(c), Rt.Rt.alloc(), Rt.Rt.run(), Rp.Start.regs(), Rt.Start.pages()}; %Equal.sym(Bool, Nat.is_le(Rt.Start.pages(), Ls.Pages(m)), False{}, hno) : {Nt.Program.run.if(_, u => Nt.Program.turns(rs, Nt.Program.turn(nf, pr, i, Nt.State{Nil{}, Rp.Start.regs(), Rt.Start.pages(), Ls.Pages(m), Nil{}}), nf, pr)) == Nt.End.memory{} : Nt.End}; {==})) : {Nt.Program.run(nf, Rp.Source.program(c), i, rs, Ls.Pages(m), Nil{}) == Nt.End.memory{} : Nt.End}}
          +eout_m : {Ls.End.outcome(run.Pages(nf, prog, i, rs, m)) == Te.out_of_memory.of2() : Sv.Spirv.Outcome} =
            %eshort : {Ls.End.outcome(run.Pages(nf, prog, i, rs, m)) == Ls.End.outcome(_) : Sv.Spirv.Outcome}
            {==}
          with.code.fits({Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Ls.End.outcome(run.Pages(nf, prog, i, rs, m)) : Sv.Spirv.Outcome},
            Bt.EntryCode.of2(top, linked), hlim,
            +lim => elim => hlen0 =>
              with.boot.run({Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Ls.End.outcome(run.Pages(nf, prog, i, rs, m)) : Sv.Spirv.Outcome},
                regs, top, Re.Nums.trie(ps, ls), at_turn, U32.to_nat(most), Nil{}, linked, turns, grows, Con{i, rs}, most,
                Bt.start.boot.run(regs, top, Re.Nums.trie(ps, ls), at_turn, U32.to_nat(most), Nil{}, linked, turns, grows, Con{i, rs}, most,
                  hpl_turn, elen_regs, hrok, ht24, hmost_lt, lim, (%Equal.sym(U32, lim, 1073725440, elim) : {Bt.u32.hi30(_) == Word.zero(2n) : Word(2n)}; {==}), hlen0,
                  mb => hcd => boot.code.extract.go(
                    Te.body.of(regs, top),
                    Te2.body.out(), Ls.Source.bodies(c), ps, Lk.Labels.trie(ls), linked, mb, elinked, bodies.len.at(regs, top, c), hcd)),
                +kb => hkb => eoom =>
                  %Equal.sym(Sv.Spirv.Outcome, Ls.End.outcome(run.Pages(nf, prog, i, rs, m)), Te.out_of_memory.of2(), eout_m) :
                    {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == _ : Sv.Spirv.Outcome}
                  %Equal.sym(List<&2, Word(8n)>, w, bytes.words(top, linked), ew) :
                    {Sv.Spirv.run(f, _, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Te.out_of_memory.of2() : Sv.Spirv.Outcome}
                  Dp.run.ends(f, kb, Bt.EntryCode.of2(top, linked), i, rs, m, grows, turns, k, order, Te.out_of_memory.of2(), hlim, eoom,
                    lw.bound.mono(kb, k_max, groups, le.add.r(kb, 48n, TurnsBound(rs, fb), hkb))),
                _ => _ => +mb => _ => _ => _ => sm1_b => _ => _ => hinv_b => _ =>
                  +hpg_le = boot.pages.le(regs, Re.Nums.trie(ps, ls), top, U32.mul(2, U32.from_nat(top)), U32.to_nat(most), mb, most, hinv_b, size_most.to.bound(mb, 1, most, hmost_lt, sm1_b))
                  +ef : {True{} == has33 : Bool} =
                    %hno : {True{} == _ : Bool}
                    Equal.sym(Bool, Nat.is_le(Rt.Start.pages(), Ls.Pages(m)), True{},
                        (%emost : K.Yes(Nat.is_le(Rt.Start.pages(), _)); hpg_le))
                  K.ft({Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Ls.End.outcome(run.Pages(nf, prog, i, rs, m)) : Sv.Spirv.Outcome}, ef))))
    case True{} +h33_pg:
      with.compiled(
        {Sv.Spirv.run(Lw.Bound(Nat.add(48n, TurnsBound(rs, fb)), U32.inc(U32{Sd.Word.pad(16n, 16n, k)})),
          w, i, rs, Sv.Spirv.Driver{m, grows, has33, turns, k, order}) ==
         Ls.End.outcome(Nt.Program.run(nf, Rp.Source.program(c), i, rs, Ls.Pages(m), Nil{})) : Sv.Spirv.Outcome},
        c, ds, w, hcomp,
        +regs => +top => +ps => +ls => +linked => +eregs => etop => elinked => +at_turn => at_alloc => at_run => body_alloc => body_run => ew => +hlim => ht8 => +ht24 => +hpl_turn => hpl_alloc => hpl_run => hfind_alloc => hfind_run => henv0 => hbl_turn0 =>
          +prog = Rp.Source.program(c)
          +most = Sv.Spirv.most(m)
          +hmost_lt = Dp.most.lt65536(m)
          +emost = Dp.most.to_nat(m)
          +groups = U32.inc(U32{Sd.Word.pad(16n, 16n, k)})
          +k_max = Nat.add(48n, TurnsBound(rs, fb))
          +f = Lw.Bound(k_max, groups)
          +elen_regs : {List.length(&2, Nt.Wd, regs) == 8n : Nat} =
            (%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(), eregs) : {List.length(&2, Nt.Wd, _) == 8n : Nat}; {==})
          +hgs_regs : Li.Le(List.length(&2, Nt.Wd, regs), 8n) =
            (%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(), eregs) : Li.Le(List.length(&2, Nt.Wd, _), 8n); {==})
          +hrok : Bt.AllOk(regs, Re.Nums.trie(ps, ls)) =
            (%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(), eregs) : Bt.AllOk(_, Re.Nums.trie(ps, ls)); Bt.start.regs.ok(Re.Nums.trie(ps, ls)))
          +h33_most : Li.Le(Rt.Start.pages(), U32.to_nat(most)) = (%Equal.sym(Nat, U32.to_nat(most), Ls.Pages(m), emost) : Li.Le(Rt.Start.pages(), _); h33_pg)
          +hfp_most : Li.Le(U32.to_nat(Te.pages.of2(top)), U32.to_nat(most)) =
            (%Equal.sym(Nat, U32.to_nat(most), Ls.Pages(m), emost) : Li.Le(U32.to_nat(Te.pages.of2(top)), _);
             %Equal.sym(Nat, top, top.bodies(c), etop) : Li.Le(U32.to_nat(Lk.Frames.pages(U32.from_nat(_))), Ls.Pages(m));
             frames_fit)
          +hmost_fp : {U32.is_le(Te.pages.of2(top), most) == has33 : Bool} = Bt.u32.le.of.nat(Te.pages.of2(top), most, hfp_most)
          +hmost_33 : {U32.is_le(Te.from_nat.of3(), most) == has33 : Bool} = Bt.u32.le.of.nat(Te.from_nat.of3(), most, h33_most)
          +hmost_1 : {U32.is_le(1, most) == has33 : Bool} = Bt.u32.le.of.nat(1, most, K.le.trans(1n, Rt.Start.pages(), U32.to_nat(most), {==}, h33_most))
          with.code.fits({Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, has33, turns, k, order}) == Ls.End.outcome(run.Pages(nf, prog, i, rs, m)) : Sv.Spirv.Outcome},
            Bt.EntryCode.of2(top, linked), hlim,
            +lim => elim => hlen0 =>
              {\{Tuple: +gs_b2 => \{Tuple: +hgr_b2 => \{Tuple: +kb2 => \{Tuple: +mb2 => \{Tuple: hkb2 => \{Tuple: +s3_b2 => \{Tuple: s2_b2 => \{Tuple: sm1_b2 => \{Tuple: sm2_b2 => \{Tuple: r5_b2 => \{Tuple: hinv_b2 => hat_b2 => (+htop5 = Li.le([top], [Li.F{Li.C{8n}, Li.V{0n}}], Li.C{5n}, Li.V{0n}, (ht8, {==})); {\{Tuple: +oks => \{Tuple: hoat => \{Inl: ewr => (+most2 = Sv.Spirv.most(m); +prog2 = Rp.Source.program(c); +groups2 = U32.inc(U32{Sd.Word.pad(16n, 16n, k)}); +k_max2 = Nat.add(48n, TurnsBound(rs, fb)); +f2 = Lw.Bound(k_max2, groups2); +hall_t = open_all_true.get(gs_b2, oks, hoat, hgr_b2); +e_oks_nil : {run.Pages2(nf, prog2, i, rs, m, oks) == run.Pages(nf, prog2, i, rs, m) : Nt.End} = Gd.program.run.all_true(nf, prog2, i, rs, Ls.Pages(m), oks, hall_t); +erun_eq : {run.Pages(nf, prog2, i, rs, m) == turns.turn(rs, nf, prog2, i, regs, most2, oks) : Nt.End} = Equal.trans(Nt.End, run.Pages(nf, prog2, i, rs, m), run.Pages2(nf, prog2, i, rs, m, oks), turns.turn(rs, nf, prog2, i, regs, most2, oks), Equal.sym(Nt.End, run.Pages2(nf, prog2, i, rs, m, oks), run.Pages(nf, prog2, i, rs, m), e_oks_nil), (%emost : {Nt.Program.run(nf, prog2, i, rs, _, oks) == turns.turn(rs, nf, prog2, i, regs, most2, oks) : Nt.End}; prog.run.of.turns(c, nf, i, rs, U32.to_nat(most2), oks, regs, eregs, h33_most))); +ef2 : K.Yes(False{}) = Equal.trans(Bool, False{}, Ls.End.is_known(run.Pages(nf, prog2, i, rs, m)), True{}, (%Equal.sym(Nt.End, run.Pages(nf, prog2, i, rs, m), Nt.End.wrong{}, (%ewr : {run.Pages(nf, prog2, i, rs, m) == _ : Nt.End}; erun_eq)) : {Ls.End.is_known(Nt.End.wrong{}) == Ls.End.is_known(_) : Bool}; {==}), known); K.ff({Sv.Spirv.run(f2, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Ls.End.outcome(run.Pages(nf, prog2, i, rs, m)) : Sv.Spirv.Outcome}, ef2)); \{Inr: \{Inl: \{Tuple: emo => _ => (+most2 = Sv.Spirv.most(m); +prog2 = Rp.Source.program(c); +groups2 = U32.inc(U32{Sd.Word.pad(16n, 16n, k)}); +k_max2 = Nat.add(48n, TurnsBound(rs, fb)); +f2 = Lw.Bound(k_max2, groups2); +hall_t = open_all_true.get(gs_b2, oks, hoat, hgr_b2); +e_oks_nil : {run.Pages2(nf, prog2, i, rs, m, oks) == run.Pages(nf, prog2, i, rs, m) : Nt.End} = Gd.program.run.all_true(nf, prog2, i, rs, Ls.Pages(m), oks, hall_t); +erun_eq : {run.Pages(nf, prog2, i, rs, m) == turns.turn(rs, nf, prog2, i, regs, most2, oks) : Nt.End} = Equal.trans(Nt.End, run.Pages(nf, prog2, i, rs, m), run.Pages2(nf, prog2, i, rs, m, oks), turns.turn(rs, nf, prog2, i, regs, most2, oks), Equal.sym(Nt.End, run.Pages2(nf, prog2, i, rs, m, oks), run.Pages(nf, prog2, i, rs, m), e_oks_nil), (%emost : {Nt.Program.run(nf, prog2, i, rs, _, oks) == turns.turn(rs, nf, prog2, i, regs, most2, oks) : Nt.End}; prog.run.of.turns(c, nf, i, rs, U32.to_nat(most2), oks, regs, eregs, h33_most))); +ef2 : K.Yes(False{}) = Equal.trans(Bool, False{}, Ls.End.is_known(run.Pages(nf, prog2, i, rs, m)), True{}, (%Equal.sym(Nt.End, run.Pages(nf, prog2, i, rs, m), Nt.End.more{}, (%emo : {run.Pages(nf, prog2, i, rs, m) == _ : Nt.End}; erun_eq)) : {Ls.End.is_known(Nt.End.more{}) == Ls.End.is_known(_) : Bool}; {==}), known); K.ff({Sv.Spirv.run(f2, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Ls.End.outcome(run.Pages(nf, prog2, i, rs, m)) : Sv.Spirv.Outcome}, ef2)); \{}}; \{Inr: \{Tuple: +kt => \{Tuple: hkt => edone => (+most2 = Sv.Spirv.most(m); +prog2 = Rp.Source.program(c); +groups2 = U32.inc(U32{Sd.Word.pad(16n, 16n, k)}); +k_max2 = Nat.add(48n, TurnsBound(rs, fb)); +f2 = Lw.Bound(k_max2, groups2); +hall_t = open_all_true.get(gs_b2, oks, hoat, hgr_b2); +e_oks_nil : {run.Pages2(nf, prog2, i, rs, m, oks) == run.Pages(nf, prog2, i, rs, m) : Nt.End} = Gd.program.run.all_true(nf, prog2, i, rs, Ls.Pages(m), oks, hall_t); +erun_eq : {run.Pages(nf, prog2, i, rs, m) == turns.turn(rs, nf, prog2, i, regs, most2, oks) : Nt.End} = Equal.trans(Nt.End, run.Pages(nf, prog2, i, rs, m), run.Pages2(nf, prog2, i, rs, m, oks), turns.turn(rs, nf, prog2, i, regs, most2, oks), Equal.sym(Nt.End, run.Pages2(nf, prog2, i, rs, m, oks), run.Pages(nf, prog2, i, rs, m), e_oks_nil), (%emost : {Nt.Program.run(nf, prog2, i, rs, _, oks) == turns.turn(rs, nf, prog2, i, regs, most2, oks) : Nt.End}; prog.run.of.turns(c, nf, i, rs, U32.to_nat(most2), oks, regs, eregs, h33_most))); +eout : {Ls.End.outcome(End.prepend(Nil{}, turns.turn(rs, nf, prog2, i, regs, most2, oks))) == Ls.End.outcome(run.Pages(nf, prog2, i, rs, m)) : Sv.Spirv.Outcome} = Equal.cong(Nt.End, Sv.Spirv.Outcome, e2 => Ls.End.outcome(e2), End.prepend(Nil{}, turns.turn(rs, nf, prog2, i, regs, most2, oks)), run.Pages(nf, prog2, i, rs, m), (%Equal.sym(Nt.End, run.Pages(nf, prog2, i, rs, m), turns.turn(rs, nf, prog2, i, regs, most2, oks), erun_eq) : {End.prepend(Nil{}, turns.turn(rs, nf, prog2, i, regs, most2, oks)) == _ : Nt.End}; end.prepend.nil(turns.turn(rs, nf, prog2, i, regs, most2, oks)))); +ed_all : {Md.Steps(Nat.add(kb2, kt), Md.Start(Bt.EntryCode.of2(top, linked), turns, grows, Con{i, rs}), most2) == Md.Cfg.end{Ls.End.outcome(run.Pages(nf, prog2, i, rs, m))} : Md.Cfg} = Equal.trans(Md.Cfg, Md.Steps(Nat.add(kb2, kt), Md.Start(Bt.EntryCode.of2(top, linked), turns, grows, Con{i, rs}), most2), Md.Steps(kt, Md.Steps(kb2, Md.Start(Bt.EntryCode.of2(top, linked), turns, grows, Con{i, rs}), most2), most2), Md.Cfg.end{Ls.End.outcome(run.Pages(nf, prog2, i, rs, m))}, Hs.steps.add(kb2, kt, Md.Start(Bt.EntryCode.of2(top, linked), turns, grows, Con{i, rs}), most2), (%eout : {Md.Steps(kt, Md.Steps(kb2, Md.Start(Bt.EntryCode.of2(top, linked), turns, grows, Con{i, rs}), most2), most2) == Md.Cfg.end{_} : Md.Cfg}; edone)); %Equal.sym(List<&2, Word(8n)>, w, bytes.words(top, linked), ew) : {Sv.Spirv.run(f2, _, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Ls.End.outcome(run.Pages(nf, prog2, i, rs, m)) : Sv.Spirv.Outcome}; Dp.run.ends(f2, Nat.add(kb2, kt), Bt.EntryCode.of2(top, linked), i, rs, m, grows, turns, k, order, Ls.End.outcome(run.Pages(nf, prog2, i, rs, m)), hlim, ed_all, lw.bound.mono(Nat.add(kb2, kt), k_max2, groups2, Li.le.sum(kb2, 48n, kt, TurnsBound(rs, fb), hkb2, hkt)))); \{}}; \{}}; \{}}}; \{}}}; \{}}; \{}} : @res2: SessionOut(TurnsBound(rs, fb), nf, Rp.Source.program(c), i, rs, Nil{}, regs, Rt.Start.pages(), Md.Steps(kb2, Md.Start(Bt.EntryCode.of2(top, linked), turns, grows, Con{i, rs}), Sv.Spirv.most(m)), gs_b2, Nil{}, Sv.Spirv.most(m)) -> {Sv.Spirv.run(Lw.Bound(Nat.add(48n, TurnsBound(rs, fb)), U32.inc(U32{Sd.Word.pad(16n, 16n, k)})), w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Ls.End.outcome(Nt.Program.run(nf, Rp.Source.program(c), i, rs, Ls.Pages(m), Nil{})) : Sv.Spirv.Outcome}}(run.turns(rs, fb, nf, c, ds, top, ps, ls, at_turn, at_alloc, at_run, body_alloc, body_run, Nil{}, regs, Rt.Start.pages(), has33, i, Md.Steps(kb2, Md.Start(Bt.EntryCode.of2(top, linked), turns, grows, Con{i, rs}), most), mb2, gs_b2, Nil{}, most, hmost_lt, ht24, htop5, hpl_turn, hpl_alloc, hpl_run, hfind_alloc, hfind_run, prog_env.same3(c, ds, top, ps, ls, Bt.first.of2(top, linked), mb2, s3_b2, henv0), Bl.block.same3(Tu.Out.xs(Lk.Turn.out()), Re.Nums.trie(ps, ls), Bt.first.of2(top, linked), mb2, U32.add(at_turn, 1), Te.add.of8(at_turn), s3_b2, hbl_turn0), (hinv_b2, (r5_b2, (flat_zero.of.none(mb2, Mm.Buffers.at(mb2, 2), {==}, s2_b2), (size_most.to.bound(mb2, 1, most, hmost_lt, sm1_b2), (size_most.to.bound(mb2, 2, most, hmost_lt, sm2_b2), ({==}, hgs_regs)))))), hat_b2, pool))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h2: Bt.BootGranted.of(regs, Re.Nums.trie(ps, ls), top, U32.mul(2, U32.from_nat(top)), at_turn, U32.to_nat(most), Nil{}, Md.Start(Bt.EntryCode.of2(top, linked), turns, grows, Con{i, rs}), Bt.first.of2(top, linked), Con{i, rs}, Nil{}, most) -> {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, has33, turns, k, order}) == Ls.End.outcome(run.Pages(nf, prog, i, rs, m)) : Sv.Spirv.Outcome}}(Bt.start.boot.ok(regs, top, Re.Nums.trie(ps, ls), at_turn, U32.to_nat(most), Nil{}, linked, turns, grows, Con{i, rs}, most, hpl_turn, elen_regs, hrok, ht24, grants, hmost_fp, hmost_33, hmost_1, hmost_lt, lim, (%Equal.sym(U32, lim, 1073725440, elim) : {Bt.u32.hi30(_) == Word.zero(2n) : Word(2n)}; {==}), hlen0, mb => hcd => boot.code.extract.go( Te.body.of(regs, top), Te2.body.out(), Ls.Source.bodies(c), ps, Lk.Labels.trie(ls), linked, mb, elinked, bodies.len.at(regs, top, c), hcd)))))

def run.ends_with_enough_memory(+fb: Nat,
  +c: Rp.Source, +ds: List<&2, Nat>, +most_c: U32, +w: List<&2, Word(8n)>,
  valid: K.Yes(Te.is_valid.program(c, ds)),
  made: {Ls.Source.bytes(c, most_c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>},
  +nf: Nat, +i: Re.Bs(), +rs: Md.Bytes(), +m: Word(64n), +k: Word(16n),
  frames_fit: K.Yes(Nat.is_le(U32.to_nat(Lk.Frames.pages(U32.from_nat(top.bodies(c)))), Ls.Pages(m))),
  known: K.Yes(Ls.End.is_known(Nt.Program.run(nf, Rp.Source.program(c), i, rs, Ls.Pages(m), Nil{}))),
  pool: ExecPool(rs, c, nf, fb)) ->
  Sigma<&2, &1, Nat, f =>
    @+grows: List<&2, Maybe<&2, Nat>> -> @+turns: List<&2, Nat> -> @+order: List<&2, Nat> ->
    @grants: K.Yes(Sv.Spirv.grants(grows)) ->
    {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Ls.End.outcome(Nt.Program.run(nf, Rp.Source.program(c), i, rs, Ls.Pages(m), Nil{})) : Sv.Spirv.Outcome}>:
  +f = Lw.Bound(Nat.add(48n, TurnsBound(rs, fb)), U32.inc(U32{Sd.Word.pad(16n, 16n, k)}))
  (f, grows => turns => order => grants =>
    run.enough.branch(Nat.is_le(Rt.Start.pages(), Ls.Pages(m)), fb, c, ds, w, nf, i, rs, m, k, grows, turns, order,
      compiled.prog.of(c, ds, most_c, w, valid, made), frames_fit, known, grants, {==}, pool))

# LAW 4: a_run_is_in_the_subset (corollary of Law 1 + safe)
def outcome.is_unsupported(o: Sv.Spirv.Outcome) -> Bool:
  match o:
    case Sv.Spirv.Outcome.unsupported{}:
      True{}
    case _:
      False{}

def run.in_subset.of(+c: Rp.Source, +w: List<&2, Word(8n)>, +f: Nat, +i: Re.Bs(), +rs: Md.Bytes(),
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +ok: Bool, +turns: List<&2, Nat>, +k: Word(16n), +order: List<&2, Nat>,
  safe0: @+f0: Nat -> @+oks: List<&2, Bool> -> {Te.run.program(f0, c, i, rs, m, oks) != Nt.End.wrong{} : Nt.End},
  h: EndsOnlyGoal(c, w, f, i, rs, m, grows, ok, turns, k, order)) ->
  {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, turns, k, order}) != Sv.Spirv.Outcome.unsupported{} : Sv.Spirv.Outcome}:
  match h:
    case Tuple{+f0, Tuple{+oks, Inl{ewr}}}:
      eu => safe0(f0)(oks)(ewr)
    case Tuple{+f0, Tuple{+oks, Inr{Inl{eout}}}}:
      -t2 = outcome.is_unsupported(Sv.Spirv.Outcome.not_done{})
      -t1 = outcome.is_unsupported(Sv.Spirv.Outcome.no_result{})
      eu => {\{Nt.End.halt: reqs => out => h0 => K.ff(Empty, (%h0 : {outcome.is_unsupported(Sv.Spirv.Outcome.halt{reqs, out}) == outcome.is_unsupported(_) : Bool}; {==})); \{Nt.End.yield: reqs => h0 => K.ff(Empty, (%h0 : {outcome.is_unsupported(Sv.Spirv.Outcome.yield{reqs}) == outcome.is_unsupported(_) : Bool}; {==})); \{Nt.End.memory: h0 => K.ff(Empty, (%h0 : {outcome.is_unsupported(Te.out_of_memory.of2()) == outcome.is_unsupported(_) : Bool}; {==})); \{Nt.End.none: h0 => K.ff(Empty, (%h0 : {t1 == outcome.is_unsupported(_) : Bool}; {==})); \{Nt.End.trap: h0 => K.ff(Empty, (%h0 : {t1 == outcome.is_unsupported(_) : Bool}; {==})); \{Nt.End.wrong: h0 => K.ff(Empty, (%h0 : {t2 == outcome.is_unsupported(_) : Bool}; {==})); \{Nt.End.more: h0 => K.ff(Empty, (%h0 : {t2 == outcome.is_unsupported(_) : Bool}; {==})); \{}}}}}}}} : @e2: Nt.End -> @h2: {Ls.End.outcome(e2) == Sv.Spirv.Outcome.unsupported{} : Sv.Spirv.Outcome} -> Empty}(Te.run.program(f0, c, i, rs, m, oks), (%eout : {_ == Sv.Spirv.Outcome.unsupported{} : Sv.Spirv.Outcome}; eu))
    case Tuple{_, Tuple{_, Inr{Inr{Inl{end0}}}}}:
      -t3 = outcome.is_unsupported(Sv.Spirv.Outcome.not_done{})
      eu => K.ff(Empty, (%eu : {t3 == outcome.is_unsupported(_) : Bool}; %Equal.sym(Sv.Spirv.Outcome, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, turns, k, order}), Sv.Spirv.Outcome.not_done{}, end0) : {t3 == outcome.is_unsupported(_) : Bool}; {==}))
    case Tuple{_, Tuple{_, Inr{Inr{Inr{Inl{eoom}}}}}}:
      -t4 = outcome.is_unsupported(Te.out_of_memory.of2())
      eu => K.ff(Empty, (%eu : {t4 == outcome.is_unsupported(_) : Bool}; %Equal.sym(Sv.Spirv.Outcome, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, turns, k, order}), Te.out_of_memory.of2(), eoom) : {t4 == outcome.is_unsupported(_) : Bool}; {==}))
    case Tuple{_, Tuple{_, Inr{Inr{Inr{Inr{eref}}}}}}:
      -t5 = outcome.is_unsupported(Sv.Spirv.Outcome.refused{})
      eu => K.ff(Empty, (%eu : {t5 == outcome.is_unsupported(_) : Bool}; %Equal.sym(Sv.Spirv.Outcome, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, turns, k, order}), Sv.Spirv.Outcome.refused{}, eref) : {t5 == outcome.is_unsupported(_) : Bool}; {==}))

def driver.turns(d: Sv.Spirv.Driver) -> List<&2, Nat>:
  match d:
    case Sv.Spirv.Driver{_, _, _, turns, _, _}:
      turns

def run.in_subset(+fb: Nat,
  +c: Rp.Source, +ds: List<&2, Nat>, +most_c: U32, +w: List<&2, Word(8n)>,
  valid: K.Yes(Te.is_valid.program(c, ds)),
  made: {Ls.Source.bytes(c, most_c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>},
  +f: Nat, +i: Re.Bs(), +rs: Md.Bytes(), d: Sv.Spirv.Driver,
  safe: @+f0: Nat -> @+oks: List<&2, Bool> ->
    {Nt.Program.run(f0, Rp.Source.program(c), i, rs, Ls.Pages(Sv.Spirv.Driver.pages(d)), oks) != Nt.End.wrong{} : Nt.End},
  pool: ExecPool(rs, c, Lw.Long(f, driver.turns(d)), fb)) ->
  {Sv.Spirv.run(f, w, i, rs, d) != Sv.Spirv.Outcome.unsupported{} : Sv.Spirv.Outcome}:
  match d safe pool:
    case Sv.Spirv.Driver{+m, +grows, +ok, +turns, +k, +order} safe0 pool0:
      run.in_subset.of(c, w, f, i, rs, m, grows, ok, turns, k, order, safe0,
        run.ends_only_as_program(fb, c, ds, most_c, w, valid, made, f, i, rs, m, grows, ok, turns, k, order, pool0))
