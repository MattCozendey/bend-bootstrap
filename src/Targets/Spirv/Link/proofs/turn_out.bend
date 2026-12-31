import Base
import ./state.bend as St
import ../../tuning.bend as Tune
import ../../../shared/proofs/word.bend as Wp
import ../../../shared/outcome.bend as Oc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../Shader/proofs/lane.bend as L
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Sure
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/awake.bend as Aw
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../impl.bend as Lk
import ./contracts.bend as Ic
import ./rel.bend as Re
import ./frames.bend as Fr
import ./block.bend as Bl
import ./step.bend as Sp
import ./host_step.bend as Hs
import ./cells.bend as Ce
import ./grow.bend as Gr
import ./turn.bend as Tu
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/tail.bend as T
import ./session.bend as Ss

# One turn of a SPIR-V program, from the start of Turn.out
# =======================================================
#
# session.bend says how a whole run ends. This says for one turn what the resident host needs: how it ends, or which request it makes and
# in which state the machine waits for the answer. The proofs go as in session.bend, without the turns that follow.

# Statement
# ---------

# how the host ends when the turn ends in t, after the requests qs
def Turn.outcome(t: Nt.Turn, qs: Md.Bytes()) -> Maybe<&2, Oc.Outcome>:
  match t:
    case Nt.Turn.halt{out}:
      Some{Oc.Outcome.halt{List.reverse(&2, Re.Bs(), qs), out}}
    case Nt.Turn.memory{}:
      Some{Oc.Outcome.out_of_memory{}}
    case Nt.Turn.none{}:
      Some{Oc.Outcome.no_result{}}
    case Nt.Turn.trap{}:
      Some{Oc.Outcome.no_result{}}
    case _:
      None{}

# the machine is at the start of a turn, with the words ws, the registers gs_r and pg pages
def Stand(+c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +at_turn: U32, +bank: Bool, +most: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +m: Mm.Buffers) -> Data:
  K.P2(Ss.ProgEnv(c_src, ds, top, ps, ls, Nil{}, m),
    K.P2(Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, ls, Nil{}}, m, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)),
      Ss.StateInv(Re.Nums{ps, ls, Nil{}}, top, U32.mul(2, U32.from_nat(top)), ws, gs_r, pg, U32.to_nat(most), Nil{}, Nil{}, bank, m, most)))

def Starts(+top: Nat, +at_turn: U32, +bank: Bool, -cfg: Md.Cfg, +m: Mm.Buffers, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes()) -> Data:
  Aw.At(cfg, m, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs, xs, qs)

# the machine runs, and the host still has xs and qs
def Quiet(-c: Md.Cfg, +xs: Md.Bytes(), +qs: Md.Bytes()) -> Data:
  Sigma<&2, &2, List<&2, U32>, vs => Sigma<&2, &2, Mm.Buffers, mb => Sigma<&2, &2, Nat, b => Sigma<&2, &2, Md.Rest, r =>
    K.P2({Md.Rest.ins(r) == xs : Md.Bytes()}, K.P2({Md.Rest.reqs(r) == qs : Md.Bytes()}, {c == Md.Cfg.on{vs, mb, b, r} : Md.Cfg}))>>>>

# the turn asks q, k1 + k2 steps after cfg0. At k1 the input is gone and the request is not made yet
def Asks(ctx: Ss.TurnContext, -t: Nt.Turn, -cfg0: Md.Cfg) -> Data:
  match ctx:
    case Ss.TurnContext{+fb, +nf, +c_src, +ds, +top, +ps, +ls, _, +at_turn, +bank, +rs, +qs, +most}:
      Sigma<&2, &2, Re.Bs(), q => Sigma<&2, &2, List<&2, Nt.Wd>, ws2 => Sigma<&2, &2, List<&2, Nt.Wd>, gs2 => Sigma<&2, &2, Nat, pg2 => Sigma<&2, &2, Mm.Buffers, m3 =>
        Sigma<&2, &2, List<&2, Maybe<&2, Nat>>, gs3 => Sigma<&2, &2, Nat, k1 => Sigma<&2, &2, Nat, k2 =>
          K.P2({t == Nt.Turn.ask{q, Nt.State{ws2, gs2, pg2, U32.to_nat(most), Nil{}}} : Nt.Turn},
            K.P2(K.P2(L.Le(Nat.add(k1, k2), Ss.TurnStepBound(fb)), L.Le(k2, 15n)),
              K.P2(Quiet(Sure.Steps(k1, cfg0, most), rs, qs),
                K.P2(Stand(c_src, ds, top, ps, ls, at_turn, Bool.not(bank), most, ws2, gs2, pg2, m3),
                  K.P2(Starts(top, at_turn, Bool.not(bank), Sure.Steps(k2, Sure.Steps(k1, cfg0, most), most), m3, gs3, rs, Con{q, qs}),
                    Hs.Posed(Sure.Steps(k1, cfg0, most), k2, m3, q, Sp.Streams{gs3, rs, qs}, most))))))>>>>>>>>

def Goes(ctx: Ss.TurnContext, -cfg0: Md.Cfg) -> Data:
  match ctx:
    case Ss.TurnContext{_, +nf, _, _, _, _, _, _, _, _, _, +qs, +most}:
      Sigma<&2, &2, Nat, k => Sigma<&2, &2, List<&2, U32>, vs => Sigma<&2, &2, Mm.Buffers, mb => Sigma<&2, &2, Nat, b => Sigma<&2, &2, Md.Rest, r =>
        K.P2(L.Le(nf, k), K.P2({Md.Rest.reqs(r) == qs : Md.Bytes()}, {Sure.Steps(k, cfg0, most) == Md.Cfg.on{vs, mb, b, r} : Md.Cfg}))>>>>>

def Ends(ctx: Ss.TurnContext, -t: Nt.Turn, -cfg0: Md.Cfg) -> Data:
  match ctx:
    case Ss.TurnContext{+fb, _, _, _, _, _, _, _, _, _, _, +qs, +most}:
      Sigma<&2, &2, Nat, k => Sigma<&2, &2, Oc.Outcome, o =>
        K.P2({Turn.outcome(t, qs) == Some{o} : Maybe<&2, Oc.Outcome>}, K.P2(L.Le(k, Ss.TurnStepBound(fb)), Hs.Stop(cfg0, k, o, qs, most)))>>

# what the machine does from cfg0 on when the turn is t
def Does(+ctx: Ss.TurnContext, -t: Nt.Turn, -cfg0: Md.Cfg) -> Data:
  Either<&2, &2, {t == Nt.Turn.wrong{} : Nt.Turn}, Either<&2, &2, K.P2({t == Nt.Turn.more{} : Nt.Turn}, Goes(ctx, cfg0)), Either<&2, &2, Ends(ctx, t, cfg0), Asks(ctx, t, cfg0)>>>

def Turn.on(ctx: Ss.TurnContext, x: Re.Bs(), ws: List<&2, Nt.Wd>, gs_r: List<&2, Nt.Wd>, pg: Nat, oks: List<&2, Bool>) -> Nt.Turn:
  match ctx:
    case Ss.TurnContext{_, nf, c_src, _, _, _, _, _, _, _, _, _, most}:
      Nt.Program.turn(nf, Rp.Source.program(~Tune.layout(), c_src), x, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks})

# so for some answers oks to the requests for pages
def Out(+ctx: Ss.TurnContext, +x: Re.Bs(), +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, -cfg0: Md.Cfg) -> Data:
  Sigma<&2, &2, List<&2, Bool>, oks => Does(ctx, Turn.on(ctx, x, ws, gs_r, pg, oks), cfg0)>

# Leaves
# ------

def Ctx.most(ctx: Ss.TurnContext) -> U32:
  match ctx:
    case Ss.TurnContext{_, _, _, _, _, _, _, _, _, _, _, _, most}:
      most

def Ctx.nf(ctx: Ss.TurnContext) -> Nat:
  match ctx:
    case Ss.TurnContext{_, nf, _, _, _, _, _, _, _, _, _, _, _}:
      nf

def Ctx.fb(ctx: Ss.TurnContext) -> Nat:
  match ctx:
    case Ss.TurnContext{fb, _, _, _, _, _, _, _, _, _, _, _, _}:
      fb

def Ctx.qs(ctx: Ss.TurnContext) -> Md.Bytes():
  match ctx:
    case Ss.TurnContext{_, _, _, _, _, _, _, _, _, _, _, qs, _}:
      qs

def steps.then(+k1: Nat, +k2: Nat, +cfg0: Md.Cfg, +cfg1: Md.Cfg, +most: U32, e: {Sure.Steps(k1, cfg0, most) == cfg1 : Md.Cfg}) -> {Sure.Steps(Nat.add(k1, k2), cfg0, most) == Sure.Steps(k2, cfg1, most) : Md.Cfg}:
  Equal.trans(Md.Cfg, Sure.Steps(Nat.add(k1, k2), cfg0, most), Sure.Steps(k2, Sure.Steps(k1, cfg0, most), most), Sure.Steps(k2, cfg1, most),
    Hs.steps.add(k1, k2, cfg0, most), Equal.cong(Md.Cfg, Md.Cfg, c => Sure.Steps(k2, c, most), Sure.Steps(k1, cfg0, most), cfg1, e))

def out.wrong(+ctx: Ss.TurnContext, +t: Nt.Turn, +cfg0: Md.Cfg, e: {t == Nt.Turn.wrong{} : Nt.Turn}) -> Does(ctx, t, cfg0):
  Inl{e}

def out.more(ctx: Ss.TurnContext, +t: Nt.Turn, +cfg0: Md.Cfg, +cfg1: Md.Cfg, +k1: Nat, +k2: Nat, +vs: List<&2, U32>, +mb: Mm.Buffers, +b: Nat, +r: Md.Rest, e: {t == Nt.Turn.more{} : Nt.Turn},
  e1: {Sure.Steps(k1, cfg0, Ctx.most(ctx)) == cfg1 : Md.Cfg}, hge: L.Le(Ctx.nf(ctx), k2), hq: {Md.Rest.reqs(r) == Ctx.qs(ctx) : Md.Bytes()}, on: {Sure.Steps(k2, cfg1, Ctx.most(ctx)) == Md.Cfg.on{vs, mb, b, r} : Md.Cfg}) -> Does(ctx, t, cfg0):
  match ctx e1 hge hq on:
    case Ss.TurnContext{+fb, +nf, +c_src, +ds, +top, +ps, +ls, _, +at_turn, +bank, +rs, +qs, +most} e1 hge hq on:
      Inr{Inl{(e, (Nat.add(k1, k2), (vs, (mb, (b, (r, (Ss.le.add.l(nf, k1, k2, hge), (hq,
        Equal.trans(Md.Cfg, Sure.Steps(Nat.add(k1, k2), cfg0, most), Sure.Steps(k2, cfg1, most), Md.Cfg.on{vs, mb, b, r}, steps.then(k1, k2, cfg0, cfg1, most, e1), on)))))))))}}

def out.end(ctx: Ss.TurnContext, +t: Nt.Turn, +u: Nt.Turn, +cfg0: Md.Cfg, +cfg1: Md.Cfg, +k1: Nat, +k2: Nat, +o: Oc.Outcome, e: {t == u : Nt.Turn}, eo: {Turn.outcome(u, Ctx.qs(ctx)) == Some{o} : Maybe<&2, Oc.Outcome>},
  e1: {Sure.Steps(k1, cfg0, Ctx.most(ctx)) == cfg1 : Md.Cfg}, e2: Hs.Stop(cfg1, k2, o, Ctx.qs(ctx), Ctx.most(ctx)), hk: L.Le(Nat.add(k1, k2), Ss.TurnStepBound(Ctx.fb(ctx)))) -> Does(ctx, t, cfg0):
  match ctx eo e1 e2 hk:
    case Ss.TurnContext{+fb, +nf, +c_src, +ds, +top, +ps, +ls, _, +at_turn, +bank, +rs, +qs, +most} eo e1 e2 hk:
      Inr{Inr{Inl{(Nat.add(k1, k2), (o, ((%Equal.sym(Nt.Turn, t, u, e) : {Turn.outcome(_, qs) == Some{o} : Maybe<&2, Oc.Outcome>}; eo), (hk,
        Hs.stop.after(k1, k2, cfg0, o, qs, most, (%Equal.sym(Md.Cfg, Sure.Steps(k1, cfg0, most), cfg1, e1) : Hs.Stop(_, k2, o, qs, most); e2))))))}}}

def quiet.of(+c: Md.Cfg, +d: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(),
  e: {c == d : Md.Cfg}, hat: Aw.At(d, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) -> Quiet(c, xs, qs):
  (+up, (+left, (+b, (+ts, ((+o, ec), _))))) = hat
  (Lv.Vars(T.Kept{Bool.pick(U32, up, 1, 0), left, pc, fp, alt, sp, two, acc, m}, o), (m, (b, (Md.Rest{ts, gs, xs, qs}, ({==}, ({==}, Equal.trans(Md.Cfg, c, d, Md.Cfg.on{Lv.Vars(T.Kept{Bool.pick(U32, up, 1, 0), left, pc, fp, alt, sp, two, acc, m}, o), m, b, Md.Rest{ts, gs, xs, qs}}, e, ec)))))))

# the end that a lemma of turn.bend gives
def with.stop(-R: Type, +b: Nat, -c: Md.Cfg, -o: Oc.Outcome, -qs: Md.Bytes(), -most: U32, h: Sigma<&2, &2, Nat, k => K.P2(L.Le(k, b), Hs.Stop(c, k, o, qs, most))>,
  go: @+k: Nat -> L.Le(k, b) -> Hs.Stop(c, k, o, qs, most) -> R) -> R:
  (+k, (hk, e)) = h
  go(k)(hk)(e)

def bound.trap(+fb: Nat, +k1: Nat, +b1: Nat, +k2: Nat, +h1: L.Le(k1, b1), +h2: L.Le(k2, fb), +h: L.Le(Nat.add(Nat.add(b1, fb), 15n), Ss.TurnStepBound(fb))) -> L.Le(Nat.add(k1, k2), Ss.TurnStepBound(fb)):
  K.le.trans(Nat.add(k1, k2), Nat.add(b1, fb), Ss.TurnStepBound(fb), Ss.le.add(k1, b1, k2, fb, h1, h2),
    K.le.trans(Nat.add(b1, fb), Nat.add(Nat.add(b1, fb), 15n), Ss.TurnStepBound(fb), Ss.le.add.r(Nat.add(b1, fb), Nat.add(b1, fb), 15n, K.le.refl(Nat.add(b1, fb))), h))

# n steps at most after the call of run
def bound.end(+fb: Nat, +n: Nat, +k1: Nat, +b1: Nat, +k2: Nat, +h1: L.Le(k1, b1), +h2: L.Le(k2, n), +few: L.Le(n, 15n), +h: L.Le(Nat.add(b1, 15n), Ss.TurnStepBound(fb))) -> L.Le(Nat.add(k1, k2), Ss.TurnStepBound(fb)):
  K.le.trans(Nat.add(k1, k2), Nat.add(b1, 15n), Ss.TurnStepBound(fb), Ss.le.add(k1, b1, k2, 15n, h1, K.le.trans(k2, n, 15n, h2, few)), h)

# After run
# ---------

def turn.after.run.wrong(+fb: Nat, +nf: Nat, +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +at_turn: U32, +bank: Bool, +x: Re.Bs(), +rs: Md.Bytes(),
  +ws_0: List<&2, Nt.Wd>, +gs_0_r: List<&2, Nt.Wd>, +pg_0: Nat, +cfg0: Md.Cfg, +qs: Md.Bytes(), +most: U32, +oks_pre: List<&2, Bool>,
  et0: @+tail: List<&2, Bool> ->
    {Nt.Program.turn(nf, Rp.Source.program(~Tune.layout(), c_src), x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_pre, tail)}) == Nt.Turn.wrong{} : Nt.Turn}) ->
  Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws_0, gs_0_r, pg_0, cfg0):
  (oks_pre, out.wrong(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, Nt.Program.turn(nf, Rp.Source.program(~Tune.layout(), c_src), x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), cfg0,
    (%K.app.nil(Bool, oks_pre) : {Nt.Program.turn(nf, Rp.Source.program(~Tune.layout(), c_src), x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), _}) == Nt.Turn.wrong{} : Nt.Turn}; et0(Nil{}))))

def turn.after.run.read0(rd: Maybe<&2, Re.Bs()>, +fb: Nat, +nf: Nat, +c_src: Rp.Source,
  +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +at_turn: U32, +ws2: List<&2, Nt.Wd>, +gs2: List<&2, Nt.Wd>, +pg2: Nat,
  +w_len: Nt.Wd, +w_adr: Nt.Wd, +bank: Bool, +x: Re.Bs(), +rs: Md.Bytes(),
  +cfg0: Md.Cfg, +cfg2: Md.Cfg, +m2: Mm.Buffers, +pc9: U32, +kc9: U32,
  +gs_0: List<&2, Maybe<&2, Nat>>, +gs_2: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +k_pre: Nat, +b_pre: Nat, +oks_pre: List<&2, Bool>,
  +ws_0: List<&2, Nt.Wd>, +gs_0_r: List<&2, Nt.Wd>, +pg_0: Nat,
  +htop5: Li.Le(5n, top), +hgs2: St.Regs(gs2), +hpg2: Li.Le(1n, pg2),
  +hk_pre: L.Le(k_pre, b_pre), +hbp_le: L.Le(Nat.add(b_pre, 15n), Ss.TurnStepBound(fb)),
  +ecfg: {Sure.Steps(k_pre, cfg0, most) == cfg2 : Md.Cfg},
  +hoat: Ss.OpenAllTrue(gs_0, oks_pre),
  +eturn: {Nt.Program.turn(nf, Rp.Source.program(~Tune.layout(), c_src), x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}) == Nt.Turn.read(rd, bs => Nt.Turn.halt{bs}) : Nt.Turn},
  erd: {Nt.Mem.read(ws2, pg2, Nt.Mem.get(ws2, 0n)) == rd : Maybe<&2, Re.Bs()>},
  r5_2: Ov.Reads(m2, 0, 5, 0),
  +hinv2: Sp.Inv(Re.Nums{ps, ls, Nil{}}, top, U32.mul(2, U32.from_nat(top)), Nt.State{ws2, gs2, pg2, U32.to_nat(most), Nil{}}, [w_len, w_adr, Nt.Wd.num{0n}], Nil{}, bank, m2),
  hbl9: Bl.Block(Tu.Turn.tail(), Re.Nums{ps, ls, Nil{}}, m2, pc9, kc9),
  hat2: Aw.At(cfg2, m2, pc9, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, rs, qs)) ->
  Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws_0, gs_0_r, pg_0, cfg0):
  match rd erd eturn:
    case None{} _ et0:
      +prog = Rp.Source.program(~Tune.layout(), c_src)
      (oks_pre, out.wrong(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), cfg0, et0))
    case Some{+out} erd0 et0:
      +prog = Rp.Source.program(~Tune.layout(), c_src)
      with.stop(Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws_0, gs_0_r, pg_0, cfg0), 9n, cfg2, Oc.Outcome.halt{List.reverse(&2, Re.Bs(), qs), out}, qs, most,
        Tu.turn.after.run.halt(Re.Nums{ps, ls, Nil{}}, top, U32.mul(2, U32.from_nat(top)), ws2, gs2, pg2, U32.to_nat(most), Nil{}, w_len, w_adr, bank, out,
          cfg2, m2, pc9, kc9, 4294967295, gs_2, rs, qs, most, htop5, hgs2, hpg2, erd0, r5_2, hinv2, hbl9, hat2),
        +k_h => hk_h => eh => (oks_pre, out.end(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), Nt.Turn.halt{out}, cfg0, cfg2, k_pre, k_h, Oc.Outcome.halt{List.reverse(&2, Re.Bs(), qs), out}, et0, {==}, ecfg, eh,
          bound.end(fb, 9n, k_pre, b_pre, k_h, hk_pre, hk_h, {==}, hbp_le))))

def turn.after.run.read3(rd: Maybe<&2, Re.Bs()>, +fb: Nat,
  +nf: Nat, +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +at_turn: U32,
  +ws2: List<&2, Nt.Wd>, +gs2: List<&2, Nt.Wd>, +pg2: Nat,
  +w_len: Nt.Wd, +w_adr: Nt.Wd, +bank: Bool, +x: Re.Bs(), +rs: Md.Bytes(),
  +cfg0: Md.Cfg, +cfg2: Md.Cfg, +m2: Mm.Buffers, +pc9: U32, +kc9: U32,
  +gs_0: List<&2, Maybe<&2, Nat>>, +gs_2: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +k_pre: Nat, +b_pre: Nat, +oks_pre: List<&2, Bool>,
  +ws_0: List<&2, Nt.Wd>, +gs_0_r: List<&2, Nt.Wd>, +pg_0: Nat,
  +htop5: Li.Le(5n, top), +hgs2: St.Regs(gs2), +hpg2: Li.Le(1n, pg2),
  +hpl_turn: Re.Place.at(Re.Nums{ps, ls, Nil{}}, Lk.Fn.turn(), at_turn),
  hbl_turn: Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, ls, Nil{}}, m2, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)),
  +hk_pre: L.Le(k_pre, b_pre), +hbp_le: L.Le(Nat.add(b_pre, 15n), Ss.TurnStepBound(fb)),
  +ecfg: {Sure.Steps(k_pre, cfg0, most) == cfg2 : Md.Cfg},
  +hgk02: Gr.GrantsKept(gs_0, gs_2), +hoat: Ss.OpenAllTrue(gs_0, oks_pre),
  +fz2: Ce.FlatZero(m2, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws2, Nt.Flat.at())))),
  +sb1_2: Gr.SizeBound(m2, 1, most), +sb2_2: Gr.SizeBound(m2, 2, most),
  +henv2: Ss.ProgEnv(c_src, ds, top, ps, ls, Nil{}, m2),
  eturn: @+tail: List<&2, Bool> ->
    {Nt.Program.turn(nf, Rp.Source.program(~Tune.layout(), c_src), x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_pre, tail)}) ==
     Nt.Turn.read(rd, bs => Nt.Turn.ask{bs, Nt.State{ws2, gs2, pg2, U32.to_nat(most), tail}}) : Nt.Turn},
  erd: {Nt.Mem.read(ws2, pg2, Nt.Mem.get(ws2, 0n)) == rd : Maybe<&2, Re.Bs()>},
  r5_2: Ov.Reads(m2, 0, 5, 0),
  +hinv2: Sp.Inv(Re.Nums{ps, ls, Nil{}}, top, U32.mul(2, U32.from_nat(top)), Nt.State{ws2, gs2, pg2, U32.to_nat(most), Nil{}}, [w_len, w_adr, Nt.Wd.num{3n}], Nil{}, bank, m2),
  hbl9: Bl.Block(Tu.Turn.tail(), Re.Nums{ps, ls, Nil{}}, m2, pc9, kc9),
  +hat2: Aw.At(cfg2, m2, pc9, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, rs, qs)) ->
  Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws_0, gs_0_r, pg_0, cfg0):
  match rd erd eturn:
    case None{} _ et0:
      turn.after.run.wrong(fb, nf, c_src, ds, top, ps, ls, at_turn, bank, x, rs, ws_0, gs_0_r, pg_0, cfg0, qs, most, oks_pre, et0)
    case Some{+q_out} erd0 et0:
      +prog = Rp.Source.program(~Tune.layout(), c_src)
      +n : Re.Nums = Re.Nums{ps, ls, Nil{}}
      +two = U32.mul(2, U32.from_nat(top))
      +hat2k = hat2
      Ss.with.ask(Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws_0, gs_0_r, pg_0, cfg0),
        15n, n, top, two, at_turn, bank, Nt.State{ws2, gs2, pg2, U32.to_nat(most), Nil{}}, q_out, cfg2, m2, 4294967295, Sp.Streams{gs_2, rs, qs}, most,
        Tu.turn.after.run.ask(Re.Nums{ps, ls, Nil{}}, top, two, at_turn, ws2, gs2, pg2, U32.to_nat(most), Nil{}, w_len, w_adr, bank, q_out,
          cfg2, m2, pc9, kc9, 4294967295, gs_2, rs, qs, most, htop5, hgs2, hpg2, hpl_turn, erd0, r5_2, hinv2, hbl9, hat2k),
        +k_a => +m3 => +hk_a => +s3_a => +sm_a => +r5_3 => +hinv3 => hp3 => hat3 =>
          (oks_pre, Inr{Inr{Inr{(q_out, (ws2, (gs2, (pg2, (m3, (gs_2, (k_pre, (k_a, (
            (%K.app.nil(Bool, oks_pre) : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), _}) == Nt.Turn.ask{q_out, Nt.State{ws2, gs2, pg2, U32.to_nat(most), Nil{}}} : Nt.Turn}; et0(Nil{})),
            ((bound.end(fb, 15n, k_pre, b_pre, k_a, hk_pre, hk_a, {==}, hbp_le), hk_a),
              (quiet.of(Sure.Steps(k_pre, cfg0, most), cfg2, m2, pc9, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, 4294967295, gs_2, rs, qs, ecfg, hat2k),
                ((Ss.prog_env.same3(c_src, ds, top, ps, ls, Nil{}, m2, m3, s3_a, henv2),
                  (Bl.block.same3(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, ls, Nil{}}, m2, m3, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76), s3_a, hbl_turn),
                    Ss.state_inv.same_mem(n, top, two, ws2, gs2, pg2, U32.to_nat(most), Nil{}, Nil{}, Bool.not(bank), m2, m3, most, sm_a, fz2, sb1_2, sb2_2, hpg2, hgs2, hinv3, r5_3))),
                  ((%Equal.sym(Md.Cfg, Sure.Steps(k_pre, cfg0, most), cfg2, ecfg) : Starts(top, at_turn, Bool.not(bank), Sure.Steps(k_a, _, most), m3, gs_2, rs, Con{q_out, qs}); hat3),
                    (%Equal.sym(Md.Cfg, Sure.Steps(k_pre, cfg0, most), cfg2, ecfg) : Hs.Posed(_, k_a, m3, q_out, Sp.Streams{gs_2, rs, qs}, most); hp3))))))))))))))}}}))

def turn.after.run.code(status: Nat, +fb: Nat,
  +nf: Nat, +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +at_turn: U32,
  +ws2: List<&2, Nt.Wd>, +gs2: List<&2, Nt.Wd>, +pg2: Nat,
  +w_len: Nt.Wd, +w_adr: Nt.Wd, +bank: Bool, +x: Re.Bs(), +rs: Md.Bytes(),
  +cfg0: Md.Cfg, +cfg2: Md.Cfg, +m2: Mm.Buffers, +pc9: U32, +kc9: U32,
  +gs_0: List<&2, Maybe<&2, Nat>>, +gs_2: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +k_pre: Nat, +b_pre: Nat, +oks_pre: List<&2, Bool>,
  +ws_0: List<&2, Nt.Wd>, +gs_0_r: List<&2, Nt.Wd>, +pg_0: Nat,
  +htop5: Li.Le(5n, top), +hgs2: St.Regs(gs2), +hpg2: Li.Le(1n, pg2),
  +hpl_turn: Re.Place.at(Re.Nums{ps, ls, Nil{}}, Lk.Fn.turn(), at_turn),
  hbl_turn: Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, ls, Nil{}}, m2, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)),
  +hk_pre: L.Le(k_pre, b_pre), +hbp_le: L.Le(Nat.add(b_pre, 15n), Ss.TurnStepBound(fb)),
  +ecfg: {Sure.Steps(k_pre, cfg0, most) == cfg2 : Md.Cfg},
  +hgk02: Gr.GrantsKept(gs_0, gs_2), +hoat: Ss.OpenAllTrue(gs_0, oks_pre),
  +fz2: Ce.FlatZero(m2, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws2, Nt.Flat.at())))),
  +sb1_2: Gr.SizeBound(m2, 1, most), +sb2_2: Gr.SizeBound(m2, 2, most),
  +henv2: Ss.ProgEnv(c_src, ds, top, ps, ls, Nil{}, m2),
  eturn: @+tail: List<&2, Bool> ->
    {Nt.Program.turn(nf, Rp.Source.program(~Tune.layout(), c_src), x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_pre, tail)}) ==
     Nt.Turn.status(Nt.Wd.num{status}, Nt.State{ws2, gs2, pg2, U32.to_nat(most), tail}) : Nt.Turn},
  r5_2: Ov.Reads(m2, 0, 5, 0),
  hinv2: Sp.Inv(Re.Nums{ps, ls, Nil{}}, top, U32.mul(2, U32.from_nat(top)), Nt.State{ws2, gs2, pg2, U32.to_nat(most), Nil{}}, [w_len, w_adr, Nt.Wd.num{status}], Nil{}, bank, m2),
  hbl9: Bl.Block(Tu.Turn.tail(), Re.Nums{ps, ls, Nil{}}, m2, pc9, kc9),
  hat2: Aw.At(cfg2, m2, pc9, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_2, rs, qs)) ->
  Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws_0, gs_0_r, pg_0, cfg0):
  match status eturn hinv2:
    case 0n et0 hi0:
      +prog = Rp.Source.program(~Tune.layout(), c_src)
      turn.after.run.read0(Nt.Mem.read(ws2, pg2, Nt.Mem.get(ws2, 0n)), fb, nf, c_src, ds, top, ps, ls, at_turn, ws2, gs2, pg2, w_len, w_adr, bank, x, rs, cfg0, cfg2, m2, pc9, kc9, gs_0, gs_2, qs, most,
        k_pre, b_pre, oks_pre, ws_0, gs_0_r, pg_0, htop5, hgs2, hpg2, hk_pre, hbp_le, ecfg, hoat,
        (%K.app.nil(Bool, oks_pre) : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), _}) == Nt.Turn.read(Nt.Mem.read(ws2, pg2, Nt.Mem.get(ws2, 0n)), bs => Nt.Turn.halt{bs}) : Nt.Turn}; et0(Nil{})),
        {==}, r5_2, hi0, hbl9, hat2)
    case 1n et0 hi0:
      +prog = Rp.Source.program(~Tune.layout(), c_src)
      with.stop(Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws_0, gs_0_r, pg_0, cfg0), 11n, cfg2, Oc.Outcome.out_of_memory{}, qs, most,
        Tu.turn.after.run.oom(Re.Nums{ps, ls, Nil{}}, top, U32.mul(2, U32.from_nat(top)), ws2, gs2, pg2, U32.to_nat(most), Nil{}, w_len, w_adr, bank,
          cfg2, m2, pc9, kc9, 4294967295, gs_2, rs, qs, most, htop5, hgs2, hpg2, r5_2, hi0, hbl9, hat2),
        +k_o => hk_o => eo => (oks_pre, out.end(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), Nt.Turn.memory{}, cfg0, cfg2, k_pre, k_o, Oc.Outcome.out_of_memory{},
          (%K.app.nil(Bool, oks_pre) : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), _}) == Nt.Turn.memory{} : Nt.Turn}; et0(Nil{})), {==}, ecfg, eo,
          bound.end(fb, 11n, k_pre, b_pre, k_o, hk_pre, hk_o, {==}, hbp_le))))
    case 2n et0 hi0:
      +prog = Rp.Source.program(~Tune.layout(), c_src)
      with.stop(Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws_0, gs_0_r, pg_0, cfg0), 13n, cfg2, Oc.Outcome.no_result{}, qs, most,
        Tu.turn.after.run.none(Re.Nums{ps, ls, Nil{}}, top, U32.mul(2, U32.from_nat(top)), ws2, gs2, pg2, U32.to_nat(most), Nil{}, w_len, w_adr, Nt.Wd.num{2n}, bank,
          cfg2, m2, pc9, kc9, 4294967295, gs_2, rs, qs, most, htop5, hgs2, hpg2,
          +xl => +xh => +hrw => Ss.num2.ne(Re.Nums{ps, ls, Nil{}}, 0, {==}, xl, xh, hrw),
          +xl => +xh => +hrw => Ss.num2.ne(Re.Nums{ps, ls, Nil{}}, 1, {==}, xl, xh, hrw),
          +xl => +xh => +hrw => Ss.num2.ne(Re.Nums{ps, ls, Nil{}}, 3, {==}, xl, xh, hrw),
          r5_2, hi0, hbl9, hat2),
        +k_o => hk_o => eo => (oks_pre, out.end(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_pre}), Nt.Turn.none{}, cfg0, cfg2, k_pre, k_o, Oc.Outcome.no_result{},
          (%K.app.nil(Bool, oks_pre) : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), _}) == Nt.Turn.none{} : Nt.Turn}; et0(Nil{})), {==}, ecfg, eo,
          bound.end(fb, 13n, k_pre, b_pre, k_o, hk_pre, hk_o, {==}, hbp_le))))
    case 3n et0 hi0:
      turn.after.run.read3(Nt.Mem.read(ws2, pg2, Nt.Mem.get(ws2, 0n)), fb, nf, c_src, ds, top, ps, ls, at_turn,
        ws2, gs2, pg2, w_len, w_adr, bank, x, rs, cfg0, cfg2, m2, pc9, kc9, gs_0, gs_2, qs, most,
        k_pre, b_pre, oks_pre, ws_0, gs_0_r, pg_0, htop5, hgs2, hpg2, hpl_turn, hbl_turn, hk_pre, hbp_le, ecfg,
        hgk02, hoat, fz2, sb1_2, sb2_2, henv2, et0, {==}, r5_2, hi0, hbl9, hat2)
    case 4n+_ et0 _:
      turn.after.run.wrong(fb, nf, c_src, ds, top, ps, ls, at_turn, bank, x, rs, ws_0, gs_0_r, pg_0, cfg0, qs, most, oks_pre, et0)

def turn.after.run.call(+fb: Nat,
  +nf: Nat, +c_src: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +at_turn: U32,
  +body_run: Nt.Ins, +ws1: List<&2, Nt.Wd>, +gs1: List<&2, Nt.Wd>, +pg1: Nat,
  +a0: Nat, +bank: Bool, +x: Re.Bs(), +rs: Md.Bytes(),
  +cfg0: Md.Cfg, +cfg_r: Md.Cfg, +m_r: Mm.Buffers, +pc8: U32, +pc9: U32, +kc9: U32,
  +gs_0: List<&2, Maybe<&2, Nat>>, +gs_1: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +k_pre: Nat, +b_pre: Nat, +oks_1: List<&2, Bool>,
  +ws_0: List<&2, Nt.Wd>, +gs_0_r: List<&2, Nt.Wd>, +pg_0: Nat,
  +htop5: Li.Le(5n, top),
  +hpl_turn: Re.Place.at(Re.Nums{ps, ls, Nil{}}, Lk.Fn.turn(), at_turn),
  hbl_turn_r: Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, ls, Nil{}}, m_r, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)),
  hbl9_r: Bl.Block(Tu.Turn.tail(), Re.Nums{ps, ls, Nil{}}, m_r, pc9, kc9),
  +epc9: {U32.add(pc8, 4) == pc9 : U32},
  +hk_pre: L.Le(k_pre, b_pre), +hbp_le: L.Le(Nat.add(Nat.add(b_pre, fb), 15n), Ss.TurnStepBound(fb)),
  +ecfg: {Sure.Steps(k_pre, cfg0, most) == cfg_r : Md.Cfg},
  +hgk01: Gr.GrantsKept(gs_0, gs_1), +hoat1: Ss.OpenAllTrue(gs_0, oks_1),
  +henv_r: Ss.ProgEnv(c_src, ds, top, ps, ls, Nil{}, m_r),
  eturn: @+tail: List<&2, Bool> ->
    {Nt.Program.turn(nf, Rp.Source.program(~Tune.layout(), c_src), x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_1, tail)}) ==
     Nt.Turn.then(Nt.Ins.run(nf, body_run, [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
       Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, U32.to_nat(most), tail}, Ss.Program.funs(c_src)), st => t3 => Nt.Turn.status(st, t3)) : Nt.Turn},
  hcall: Ss.CallOut(True{}, U32.to_nat(most), fb, nf, Re.Nums{ps, ls, Nil{}}, top, U32.mul(2, U32.from_nat(top)),
    bank, pc8, body_run, [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}], [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}],
    Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, Ss.Program.funs(c_src), cfg_r, m_r, gs_1, rs, qs, most)) ->
  Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws_0, gs_0_r, pg_0, cfg0):
  match hcall:
    case Tuple{+oks_2, Inl{Tuple{hoat2, ew}}}:
      +prog = Rp.Source.program(~Tune.layout(), c_src)
      +fs = Ss.Program.funs(c_src)
      +oks_12 = List.append(&2, Bool, oks_1, oks_2)
      +et_w : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}) == Nt.Turn.wrong{} : Nt.Turn} =
        Equal.trans(Nt.Turn, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}),
          Nt.Turn.then(Nt.Ins.run(nf, body_run, [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
            Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, U32.to_nat(most), oks_2}, fs), st => t3 => Nt.Turn.status(st, t3)),
          Nt.Turn.wrong{}, eturn(oks_2),
          Equal.cong(Nt.Res, Nt.Turn, r => Nt.Turn.then(r, st => t3 => Nt.Turn.status(st, t3)),
            Nt.Ins.run(nf, body_run, [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
              Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, U32.to_nat(most), oks_2}, fs), Nt.Res.wrong{}, ew))
      (oks_12, out.wrong(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}), cfg0, et_w))
    case Tuple{+oks_2, Inr{Inl{Tuple{hoat2, Tuple{em, Tuple{+k_m, Tuple{+vs_on, Tuple{+mb_on, Tuple{+b_on, Tuple{+r_on, Tuple{hge_m, Tuple{hq, eon}}}}}}}}}}}}:
      +prog = Rp.Source.program(~Tune.layout(), c_src)
      +fs = Ss.Program.funs(c_src)
      +oks_12 = List.append(&2, Bool, oks_1, oks_2)
      +et_m : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}) == Nt.Turn.more{} : Nt.Turn} =
        Equal.trans(Nt.Turn, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}),
          Nt.Turn.then(Nt.Ins.run(nf, body_run, [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
            Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, U32.to_nat(most), oks_2}, fs), st => t3 => Nt.Turn.status(st, t3)),
          Nt.Turn.more{}, eturn(oks_2),
          Equal.cong(Nt.Res, Nt.Turn, r => Nt.Turn.then(r, st => t3 => Nt.Turn.status(st, t3)),
            Nt.Ins.run(nf, body_run, [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
              Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, U32.to_nat(most), oks_2}, fs), Nt.Res.more{}, em))
      (oks_12, out.more(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}), cfg0, cfg_r, k_pre, k_m, vs_on, mb_on, b_on, r_on, et_m, ecfg, hge_m, hq, eon))
    case Tuple{+oks_2, Inr{Inr{Inl{Tuple{hoat2, Tuple{etrap, Tuple{+k_t, Tuple{hk_t, et_cfg}}}}}}}}:
      +prog = Rp.Source.program(~Tune.layout(), c_src)
      +fs = Ss.Program.funs(c_src)
      +oks_12 = List.append(&2, Bool, oks_1, oks_2)
      +et_tr : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}) == Nt.Turn.trap{} : Nt.Turn} =
        Equal.trans(Nt.Turn, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}),
          Nt.Turn.then(Nt.Ins.run(nf, body_run, [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
            Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, U32.to_nat(most), oks_2}, fs), st => t3 => Nt.Turn.status(st, t3)),
          Nt.Turn.trap{}, eturn(oks_2),
          Equal.cong(Nt.Res, Nt.Turn, r => Nt.Turn.then(r, st => t3 => Nt.Turn.status(st, t3)),
            Nt.Ins.run(nf, body_run, [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
              Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, U32.to_nat(most), oks_2}, fs), Nt.Res.trap{}, etrap))
      (oks_12, out.end(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_12}), Nt.Turn.trap{}, cfg0, cfg_r, k_pre, k_t, Oc.Outcome.no_result{}, et_tr, {==}, ecfg, et_cfg,
        bound.trap(fb, k_pre, b_pre, k_t, hk_pre, hk_t, hbp_le)))
    case Tuple{+oks_2, Inr{Inr{Inr{Tuple{+w_st, Tuple{+ws2, Tuple{+gs2, Tuple{+pg2, Tuple{+k_r, Tuple{+m2, Tuple{+gs_2,
      Tuple{Tuple{hk_r, Tuple{hgk12, Tuple{hoat2, Tuple{+s3_r, Tuple{+hsi2, hat2_0}}}}}, f_run_eq}}}}}}}}}}}}:
      +prog = Rp.Source.program(~Tune.layout(), c_src)
      +fs = Ss.Program.funs(c_src)
      +n : Re.Nums = Re.Nums{ps, ls, Nil{}}
      +two = U32.mul(2, U32.from_nat(top))
      +vs2 = Nt.Wds.snoc([Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}], w_st)
      +hinv2 = Ic.state_inv.inv(n, top, two, ws2, gs2, pg2, U32.to_nat(most), vs2, Nil{}, bank, m2, most, hsi2)
      +r5_2 = Ic.state_inv.r5(n, top, two, ws2, gs2, pg2, U32.to_nat(most), vs2, Nil{}, bank, m2, most, hsi2)
      +fz2 = Ic.state_inv.fz(n, top, two, ws2, gs2, pg2, U32.to_nat(most), vs2, Nil{}, bank, m2, most, hsi2)
      +sb1_2 = Ic.state_inv.sb1(n, top, two, ws2, gs2, pg2, U32.to_nat(most), vs2, Nil{}, bank, m2, most, hsi2)
      +sb2_2 = Ic.state_inv.sb2(n, top, two, ws2, gs2, pg2, U32.to_nat(most), vs2, Nil{}, bank, m2, most, hsi2)
      +hpg2 = Ic.state_inv.pg1(n, top, two, ws2, gs2, pg2, U32.to_nat(most), vs2, Nil{}, bank, m2, most, hsi2)
      +hgs2 = Ic.state_inv.gs8(n, top, two, ws2, gs2, pg2, U32.to_nat(most), vs2, Nil{}, bank, m2, most, hsi2)
      +oks_12 = List.append(&2, Bool, oks_1, oks_2)
      +k_all = Nat.add(k_pre, k_r)
      +b_all = Nat.add(b_pre, fb)
      +ec_all : {Sure.Steps(k_all, cfg0, most) == Sure.Steps(k_r, cfg_r, most) : Md.Cfg} =
        Equal.trans(Md.Cfg, Sure.Steps(k_all, cfg0, most), Sure.Steps(k_r, Sure.Steps(k_pre, cfg0, most), most), Sure.Steps(k_r, cfg_r, most),
          Hs.steps.add(k_pre, k_r, cfg0, most), Equal.cong(Md.Cfg, Md.Cfg, c => Sure.Steps(k_r, c, most), Sure.Steps(k_pre, cfg0, most), cfg_r, ecfg))
      +hat2 : Aw.At(Sure.Steps(k_r, cfg_r, most), m2, pc9, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, 4294967295, gs_2, rs, qs) =
        (%epc9 : Aw.At(Sure.Steps(k_r, cfg_r, most), m2, _, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, 4294967295, gs_2, rs, qs); hat2_0)
      +hoat12 = Ss.open_all_true.app(gs_0, gs_1, oks_1, oks_2, hgk01, hoat1, hoat2)
      Nv.wd.at.f(Nu.n16(), Nt.State -> Nt.Turn, w_st, w => t => Nt.Turn.status(w, t), _ => _ => Nt.Turn.wrong{},
        w => f =>
          (@+tail: List<&2, Bool> ->
            {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_12, tail)}) ==
             f(Nt.State{ws2, gs2, pg2, U32.to_nat(most), tail}) : Nt.Turn}) ->
          Sp.Inv(n, top, two, Nt.State{ws2, gs2, pg2, U32.to_nat(most), Nil{}},
            [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}, w], Nil{}, bank, m2) ->
          Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws_0, gs_0_r, pg_0, cfg0),
        _ => et => _ => turn.after.run.wrong(fb, nf, c_src, ds, top, ps, ls, at_turn, bank, x, rs, ws_0, gs_0_r, pg_0, cfg0, qs, most, oks_12, et), {==},
        +status => et => inv =>
          turn.after.run.code(status, fb, nf, c_src, ds, top, ps, ls, at_turn, ws2, gs2, pg2,
            Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}, bank, x, rs,
            cfg0, Sure.Steps(k_r, cfg_r, most), m2, pc9, kc9, gs_0, gs_2, qs, most,
            k_all, b_all, oks_12, ws_0, gs_0_r, pg_0, htop5, hgs2, hpg2, hpl_turn,
            Bl.block.same3(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, ls, Nil{}}, m_r, m2, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76), s3_r, hbl_turn_r),
            Ss.le.add(k_pre, b_pre, k_r, fb, hk_pre, hk_r), hbp_le, ec_all,
            Ss.grants.kept.trans(gs_0, gs_1, gs_2, hgk01, hgk12), hoat12,
            fz2, sb1_2, sb2_2, Ss.prog_env.same3(c_src, ds, top, ps, ls, Nil{}, m_r, m2, s3_r, henv_r),
            et, r5_2, inv, Bl.block.same3(Tu.Turn.tail(), Re.Nums{ps, ls, Nil{}}, m_r, m2, pc9, kc9, s3_r, hbl9_r), hat2))(
        +tail => Equal.trans(Nt.Turn,
          Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_12, tail)}),
          Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_1, List.append(&2, Bool, oks_2, tail))}),
          Nt.Turn.status(w_st, Nt.State{ws2, gs2, pg2, U32.to_nat(most), tail}),
          Equal.cong(List<&2, Bool>, Nt.Turn, o => Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), o}),
            List.append(&2, Bool, oks_12, tail), List.append(&2, Bool, oks_1, List.append(&2, Bool, oks_2, tail)), K.app.assoc(Bool, oks_1, oks_2, tail)),
          Equal.trans(Nt.Turn,
            Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_1, List.append(&2, Bool, oks_2, tail))}),
            Nt.Turn.then(Nt.Ins.run(nf, body_run, [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
              Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, U32.to_nat(most), List.append(&2, Bool, oks_2, tail)}, fs), st => t3 => Nt.Turn.status(st, t3)),
            Nt.Turn.status(w_st, Nt.State{ws2, gs2, pg2, U32.to_nat(most), tail}),
            eturn(List.append(&2, Bool, oks_2, tail)),
            Equal.cong(Nt.Res, Nt.Turn, r => Nt.Turn.then(r, st => t3 => Nt.Turn.status(st, t3)),
              Nt.Ins.run(nf, body_run, [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
                Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, U32.to_nat(most), List.append(&2, Bool, oks_2, tail)}, fs),
              Nt.Res.ret{w_st, Nt.State{ws2, gs2, pg2, U32.to_nat(most), tail}}, f_run_eq(tail)))))(hinv2)

def turn.after.alloc.write(ok: Bool, +fb: Nat, +nf: Nat, +c_src: Rp.Source, exec_run: Ss.ExecFn(c_src, nf, fb),
  +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels,
  +at_turn: U32, +at_run: U32, +body_run: Nt.Ins,
  +ws1: List<&2, Nt.Wd>, +gs1: List<&2, Nt.Wd>, +pg1: Nat, +a: Nat, +bank: Bool, +x: Re.Bs(), +rs: Md.Bytes(),
  +cfg0: Md.Cfg, +cfg1: Md.Cfg, +m1: Mm.Buffers, +pc3: U32, +kc3: U32,
  +gs_0: List<&2, Maybe<&2, Nat>>, +gs_1: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +k_pre: Nat, +b_pre: Nat, +oks_1: List<&2, Bool>,
  +ws_0: List<&2, Nt.Wd>, +gs_0_r: List<&2, Nt.Wd>, +pg_0: Nat,
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +htop24: {N.fits(Nu.n24(), top) == True{} : Bool}, +htop5: Li.Le(5n, top),
  +hlen_fit: {N.fits(Nu.n32(), List.length(&2, Word(8n), x)) == True{} : Bool},
  +hpl_turn: Re.Place.at(Re.Nums{ps, ls, Nil{}}, Lk.Fn.turn(), at_turn),
  +hpl_run: Re.Place.at(Re.Nums{ps, ls, Nil{}}, Nt.Fn.rt{Rt.Rt.run()}, at_run),
  +hfind_run: {Nt.Fun.find(Ss.Program.funs(c_src), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run}} : Maybe<&2, Nt.Fun>},
  hbl_turn1: Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, ls, Nil{}}, m1, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)),
  hbl3_1: Bl.Block(Tu.Turn.xs3(), Re.Nums{ps, ls, Nil{}}, m1, pc3, kc3),
  +hk_pre: L.Le(k_pre, b_pre), +hbp_le: L.Le(Nat.add(b_pre, Nat.add(13n, Nat.add(fb, 15n))), Ss.TurnStepBound(fb)),
  +ecfg: {Sure.Steps(k_pre, cfg0, most) == cfg1 : Md.Cfg},
  +hgk01: Gr.GrantsKept(gs_0, gs_1), +hoat1: Ss.OpenAllTrue(gs_0, oks_1),
  +henv1: Ss.ProgEnv(c_src, ds, top, ps, ls, Nil{}, m1),
  eok: {Nat.is_lt(1n, a) && Nt.Mem.has_bytes(a, List.length(&2, Word(8n), x), pg1) == ok : Bool},
  eturn: @+tail: List<&2, Bool> ->
    {Nt.Program.turn(nf, Rp.Source.program(~Tune.layout(), c_src), x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_1, tail)}) ==
     Nt.Turn.state(Nt.State.write.if(ok, Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, a), gs1, pg1, U32.to_nat(most), tail}),
       t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, Ss.Program.funs(c_src), st => t3 => Nt.Turn.status(st, t3))) : Nt.Turn},
  +hsi1: Ss.StateInv(Re.Nums{ps, ls, Nil{}}, top, U32.mul(2, U32.from_nat(top)), ws1, gs1, pg1, U32.to_nat(most), [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{a}], Nil{}, bank, m1, most),
  hat1: Aw.At(cfg1, m1, pc3, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_1,
    Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rs, Con{x, rs}), qs)) ->
  Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws_0, gs_0_r, pg_0, cfg0):
  match ok eok eturn:
    case False{} _ et0:
      +prog = Rp.Source.program(~Tune.layout(), c_src)
      +et_nil : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}) == Nt.Turn.wrong{} : Nt.Turn} =
        (%K.app.nil(Bool, oks_1) : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), _}) == Nt.Turn.wrong{} : Nt.Turn}; et0(Nil{}))
      (oks_1, out.wrong(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}), cfg0, et_nil))
    case True{} +eok_t et0:
      (+hinv1_0, (r5_1, (+fz1, (+sb1_1, (+sb2_1, (+hpg1, _)))))) = hsi1
      +prog = Rp.Source.program(~Tune.layout(), c_src)
      +fs = Ss.Program.funs(c_src)
      +n : Re.Nums = Re.Nums{ps, ls, Nil{}}
      +two = U32.mul(2, U32.from_nat(top))
      +hgs1 = Ic.state_inv.gs8(n, top, two, ws1, gs1, pg1, U32.to_nat(most), [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{a}], Nil{}, bank, m1, most, hsi1)
      +hgt1 = K.and.l(Nat.is_lt(1n, a), Nt.Mem.has_bytes(a, List.length(&2, Word(8n), x), pg1), eok_t)
      +hhb0 = K.and.r(Nat.is_lt(1n, a), Nt.Mem.has_bytes(a, List.length(&2, Word(8n), x), pg1), eok_t)
      Ss.with.gt1(Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws_0, gs_0_r, pg_0, cfg0),
        a, Ss.gt1.split(a, hgt1),
        +a0 => +ea =>
          +hhb : {Nt.Mem.has_bytes(2n+a0, List.length(&2, Word(8n), x), pg1) == True{} : Bool} = (%ea : {Nt.Mem.has_bytes(_, List.length(&2, Word(8n), x), pg1) == True{} : Bool}; hhb0)
          +hinv1 : Sp.Inv(n, top, two, Nt.State{ws1, gs1, pg1, U32.to_nat(most), Nil{}}, [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}], Nil{}, bank, m1) =
            (%ea : Sp.Inv(n, top, two, Nt.State{ws1, gs1, pg1, U32.to_nat(most), Nil{}}, [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{_}], Nil{}, bank, m1); hinv1_0)
          +pc8 = U32.add(U32.add(U32.add(U32.add(U32.add(pc3, 4), 4), 4), 4), 4)
          +kc8 = U32.add(U32.add(U32.add(U32.add(U32.add(kc3, 2), 2), 2), 0), 0)
          +pc9 = U32.add(pc8, 4)
          +kc9 = U32.add(kc8, 2)
          hbl3_1n = Ss.block.cast(Tu.Turn.xs3(), Re.Nums{ps, ls, Nil{}}, n, m1, m1, pc3, pc3, kc3, kc3, {==}, {==}, {==}, {==}, hbl3_1)
          Ss.with.dup.block(Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws_0, gs_0_r, pg_0, cfg0),
            Tu.Turn.xs3(), n, m1, pc3, kc3, Ss.dup.block(Tu.Turn.xs3(), n, m1, pc3, kc3, hbl3_1n),
            hbl3_a1 => hbl3_bc =>
              Ss.with.dup.block(Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws_0, gs_0_r, pg_0, cfg0),
                Tu.Turn.xs3(), n, m1, pc3, kc3, Ss.dup.block(Tu.Turn.xs3(), n, m1, pc3, kc3, hbl3_bc),
                hbl3_b1 => hbl3_c1 =>
                  hbl8_1 = Ss.block.cast(Tu.Turn.xs8(), n, n, m1, m1,
                    U32.add(U32.add(U32.add(U32.add(U32.add(pc3, 4), 4), 4), 4), 4), pc8,
                    U32.add(U32.add(U32.add(U32.add(U32.add(kc3, 2), 2), 2), 0), 0), kc8,
                    {==}, {==}, {==}, {==}, Tu.turn.bl.s3to8(n, m1, pc3, kc3, hbl3_a1))
                  hbl9_1 = Ss.block.cast(Tu.Turn.tail(), n, Re.Nums{ps, ls, Nil{}}, m1, m1,
                    U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(pc3, 4), 4), 4), 4), 4), 4), pc9,
                    U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(kc3, 2), 2), 2), 0), 0), 2), kc9,
                    {==}, {==}, {==}, {==}, Tu.turn.bl.s3to9(n, m1, pc3, kc3, hbl3_b1))
                  +hvc_run = Li.le([top], [Li.Two{Li.E.k{5n}, Li.E.v{0n}}], Li.E.k{3n}, Li.E.v{0n}, (htop5, Unit{}), {==})
                  Tu.turn.to.run.cps(Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws_0, gs_0_r, pg_0, cfg0),
                    n, top, ws1, gs1, pg1, U32.to_nat(most), Nil{}, a0, bank, x, rs, at_run, cfg1, m1, pc3, kc3, 4294967295, gs_1, qs, most,
                    htop24, htop5, hgs1, hhb, hlen_fit, hpl_run, r5_1, hinv1, hbl3_c1, hat1,
                    +k_tr => +m_r => hk_tr => +s3_tr => +sm_tr => r5_r => +hinv_r => hat_r =>
                      +henv_r = Ss.prog_env.same3(c_src, ds, top, ps, ls, Nil{}, m1, m_r, s3_tr, henv1)
                      +hd2_run = Tu.turn.run.d(n, m_r, pc8, kc8, Bl.block.same3(Tu.Turn.xs8(), n, m1, m_r, pc8, kc8, s3_tr, hbl8_1))
                      +hsi_r = Ss.state_inv.put_bytes(n, top, two, ws1, gs1, pg1, U32.to_nat(most), a0, x,
                        [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
                        [Fr.Saved{pc8, bank, [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}]}],
                        False{}, m1, m_r, most, sm_tr, fz1, sb1_1, sb2_1, hpg1, hgs1, hinv_r, r5_r)
                      hcall_run = (exec_run(ds)(top)(ps)(ls)(Nil{})(Rt.Rt.run())(at_run)(body_run)([Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}])([Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}])(bank)(pc8)(Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0))(gs1)(pg1)(Sure.Steps(k_tr, cfg1, most))(m_r)(gs_1)(rs)(qs)(most)({==})({==})(hmost_lt)(henv_r)(hpl_run)(hfind_run)(hd2_run)(hvc_run)(hsi_r)(hat_r))
                      +ec_tr : {Sure.Steps(Nat.add(k_pre, k_tr), cfg0, most) == Sure.Steps(k_tr, cfg1, most) : Md.Cfg} =
                        Equal.trans(Md.Cfg, Sure.Steps(Nat.add(k_pre, k_tr), cfg0, most), Sure.Steps(k_tr, Sure.Steps(k_pre, cfg0, most), most), Sure.Steps(k_tr, cfg1, most),
                          Hs.steps.add(k_pre, k_tr, cfg0, most), Equal.cong(Md.Cfg, Md.Cfg, c => Sure.Steps(k_tr, c, most), Sure.Steps(k_pre, cfg0, most), cfg1, ecfg))
                      +hbp_next : L.Le(Nat.add(Nat.add(Nat.add(b_pre, 13n), fb), 15n), Ss.TurnStepBound(fb)) =
                        Li.le([b_pre, fb], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{13n}, Li.E.a{Li.E.v{1n}, Li.E.k{15n}}}}, Li.E.a{Li.E.k{Nu.n35()}, Li.E.a{Li.E.v{1n}, Li.E.v{1n}}}}],
                          Li.E.a{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{13n}}, Li.E.v{1n}}, Li.E.k{15n}},
                          Li.E.a{Li.E.k{Nu.n35()}, Li.E.a{Li.E.v{1n}, Li.E.v{1n}}}, (hbp_le, Unit{}), {==})
                      turn.after.run.call(fb, nf, c_src, ds, top, ps, ls, at_turn, body_run, ws1, gs1, pg1, a0, bank, x, rs,
                        cfg0, Sure.Steps(k_tr, cfg1, most), m_r, pc8, pc9, kc9, gs_0, gs_1, qs, most,
                        Nat.add(k_pre, k_tr), Nat.add(b_pre, 13n), oks_1, ws_0, gs_0_r, pg_0, htop5, hpl_turn,
                        Bl.block.same3(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, ls, Nil{}}, m1, m_r, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76), s3_tr, hbl_turn1),
                        Bl.block.same3(Tu.Turn.tail(), Re.Nums{ps, ls, Nil{}}, m1, m_r, pc9, kc9, s3_tr, hbl9_1),
                        {==}, Ss.le.add(k_pre, b_pre, k_tr, 13n, hk_pre, hk_tr), hbp_next, ec_tr, hgk01, hoat1, henv_r,
                        +tail => Equal.trans(Nt.Turn,
                          Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_1, tail)}),
                          Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
                            Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, U32.to_nat(most), tail}, fs, st => t3 => Nt.Turn.status(st, t3)),
                          Nt.Turn.then(Nt.Ins.run(nf, body_run, [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
                            Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, U32.to_nat(most), tail}, fs), st => t3 => Nt.Turn.status(st, t3)),
                          (%ea : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_1, tail)}) ==
                            Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{_}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
                              Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, _), gs1, pg1, U32.to_nat(most), tail}, fs, st => t3 => Nt.Turn.status(st, t3)) : Nt.Turn}; et0(tail)),
                          Ss.turn.call.step(nf, Rt.Rt.run(), [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
                            Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, U32.to_nat(most), tail}, fs, body_run, st => t3 => Nt.Turn.status(st, t3), hfind_run)),
                        hcall_run)))))

def turn.after.alloc.wd(w_al: Nt.Wd, +fb: Nat, +nf: Nat, +c_src: Rp.Source, exec_run: Ss.ExecFn(c_src, nf, fb),
  +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels,
  +at_turn: U32, +at_run: U32, +body_run: Nt.Ins,
  +ws1: List<&2, Nt.Wd>, +gs1: List<&2, Nt.Wd>, +pg1: Nat, +bank: Bool, +x: Re.Bs(), +rs: Md.Bytes(),
  +cfg0: Md.Cfg, +cfg1: Md.Cfg, +m1: Mm.Buffers, +pc3: U32, +kc3: U32,
  +gs_0: List<&2, Maybe<&2, Nat>>, +gs_1: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +k_pre: Nat, +b_pre: Nat, +oks_1: List<&2, Bool>,
  +ws_0: List<&2, Nt.Wd>, +gs_0_r: List<&2, Nt.Wd>, +pg_0: Nat,
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +htop24: {N.fits(Nu.n24(), top) == True{} : Bool}, +htop5: Li.Le(5n, top),
  +hlen_fit: {N.fits(Nu.n32(), List.length(&2, Word(8n), x)) == True{} : Bool},
  +hpl_turn: Re.Place.at(Re.Nums{ps, ls, Nil{}}, Lk.Fn.turn(), at_turn),
  +hpl_run: Re.Place.at(Re.Nums{ps, ls, Nil{}}, Nt.Fn.rt{Rt.Rt.run()}, at_run),
  +hfind_run: {Nt.Fun.find(Ss.Program.funs(c_src), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run}} : Maybe<&2, Nt.Fun>},
  hbl_turn1: Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, ls, Nil{}}, m1, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)),
  hbl3_1: Bl.Block(Tu.Turn.xs3(), Re.Nums{ps, ls, Nil{}}, m1, pc3, kc3),
  +hk_pre: L.Le(k_pre, b_pre), +hbp_le: L.Le(Nat.add(b_pre, Nat.add(13n, Nat.add(fb, 15n))), Ss.TurnStepBound(fb)),
  +ecfg: {Sure.Steps(k_pre, cfg0, most) == cfg1 : Md.Cfg},
  +hgk01: Gr.GrantsKept(gs_0, gs_1), +hoat1: Ss.OpenAllTrue(gs_0, oks_1),
  +henv1: Ss.ProgEnv(c_src, ds, top, ps, ls, Nil{}, m1),
  hsi1: Ss.StateInv(Re.Nums{ps, ls, Nil{}}, top, U32.mul(2, U32.from_nat(top)), ws1, gs1, pg1, U32.to_nat(most), [Nt.Wd.num{List.length(&2, Word(8n), x)}, w_al], Nil{}, bank, m1, most),
  eturn: @+tail: List<&2, Bool> ->
    {Nt.Program.turn(nf, Rp.Source.program(~Tune.layout(), c_src), x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_1, tail)}) ==
     Nt.Turn.alloced(w_al, +a => Nt.Turn.state(Nt.State.write(Nt.State{ws1, gs1, pg1, U32.to_nat(most), tail}, a, x),
       t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, Ss.Program.funs(c_src), st => t3 => Nt.Turn.status(st, t3)))) : Nt.Turn},
  hat1: Aw.At(cfg1, m1, pc3, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs_1,
    Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rs, Con{x, rs}), qs)) ->
  Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws_0, gs_0_r, pg_0, cfg0):
  Nv.wd.at.f2(12n, 15n, (Nat -> Nt.Turn) -> Nt.Turn, w_al, w => f => Nt.Turn.alloced(w, f), _ => _ => Nt.Turn.wrong{},
    w => out =>
      Ss.StateInv(Re.Nums{ps, ls, Nil{}}, top, U32.mul(2, U32.from_nat(top)), ws1, gs1, pg1, U32.to_nat(most),
        [Nt.Wd.num{List.length(&2, Word(8n), x)}, w], Nil{}, bank, m1, most) ->
      (@+tail: List<&2, Bool> ->
        {Nt.Program.turn(nf, Rp.Source.program(~Tune.layout(), c_src), x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_1, tail)}) ==
         out(+a => Nt.Turn.state(Nt.State.write(Nt.State{ws1, gs1, pg1, U32.to_nat(most), tail}, a, x),
           t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, Ss.Program.funs(c_src), st => t3 => Nt.Turn.status(st, t3)))) : Nt.Turn}) ->
      Bl.Block(Tu.Turn.xs3(), Re.Nums{ps, ls, Nil{}}, m1, pc3, kc3) ->
      Aw.At(cfg1, m1, pc3, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0,
        U32.mul(2, U32.from_nat(top)), 4294967295, gs_1, Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rs, Con{x, rs}), qs) ->
      Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws_0, gs_0_r, pg_0, cfg0),
    _ => _ => et => _ => _ => turn.after.run.wrong(fb, nf, c_src, ds, top, ps, ls, at_turn, bank, x, rs, ws_0, gs_0_r, pg_0, cfg0, qs, most, oks_1, et), {==},
    +hsi1_0 => et0 => block => at =>
      +prog = Rp.Source.program(~Tune.layout(), c_src)
      +n : Re.Nums = Re.Nums{ps, ls, Nil{}}
      +two = U32.mul(2, U32.from_nat(top))
      +vs1 : List<&2, Nt.Wd> = [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.none{}]
      +hinv1 = Ic.state_inv.inv(n, top, two, ws1, gs1, pg1, U32.to_nat(most), vs1, Nil{}, bank, m1, most, hsi1_0)
      +r5_1 = Ic.state_inv.r5(n, top, two, ws1, gs1, pg1, U32.to_nat(most), vs1, Nil{}, bank, m1, most, hsi1_0)
      +hgs1 = Ic.state_inv.gs8(n, top, two, ws1, gs1, pg1, U32.to_nat(most), vs1, Nil{}, bank, m1, most, hsi1_0)
      +tb = Ss.TurnStepBound(fb)
      with.stop(Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws_0, gs_0_r, pg_0, cfg0),
        5n, cfg1, Oc.Outcome.out_of_memory{}, qs, most,
        Tu.turn.after.alloc.oom(Re.Nums{ps, ls, Nil{}}, top, two, Nt.State{ws1, gs1, pg1, U32.to_nat(most), Nil{}}, List.length(&2, Word(8n), x), bank,
          cfg1, m1, pc3, kc3, 4294967295, gs_1, Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rs, Con{x, rs}), qs, most,
          htop5, hgs1, r5_1, hinv1, block, at),
        +k_o => hk_o => eo =>
          +et_nil : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}) == Nt.Turn.memory{} : Nt.Turn} =
            (%K.app.nil(Bool, oks_1) : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), _}) == Nt.Turn.memory{} : Nt.Turn}; et0(Nil{}))
          (oks_1, out.end(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}), Nt.Turn.memory{}, cfg0, cfg1, k_pre, k_o, Oc.Outcome.out_of_memory{}, et_nil, {==}, ecfg, eo,
            K.le.trans(Nat.add(k_pre, k_o), Nat.add(b_pre, 5n), tb, Ss.le.add(k_pre, b_pre, k_o, 5n, hk_pre, hk_o),
              K.le.trans(Nat.add(b_pre, 5n), Nat.add(b_pre, Nat.add(13n, Nat.add(fb, 15n))), tb,
                Ss.le.add(b_pre, b_pre, 5n, Nat.add(13n, Nat.add(fb, 15n)), K.le.refl(b_pre), Ss.le.add.r(5n, 13n, Nat.add(fb, 15n), {==})), hbp_le))))),
    +a => +hsi1_a => et0 => block => at =>
      turn.after.alloc.write(Nat.is_lt(1n, a) && Nt.Mem.has_bytes(a, List.length(&2, Word(8n), x), pg1),
        fb, nf, c_src, exec_run, ds, top, ps, ls, at_turn, at_run, body_run, ws1, gs1, pg1, a, bank, x, rs,
        cfg0, cfg1, m1, pc3, kc3, gs_0, gs_1, qs, most, k_pre, b_pre, oks_1, ws_0, gs_0_r, pg_0,
        hmost_lt, htop24, htop5, hlen_fit, hpl_turn, hpl_run, hfind_run, hbl_turn1, block, hk_pre, hbp_le, ecfg,
        hgk01, hoat1, henv1, {==}, et0, hsi1_a, at))(hsi1)(eturn)(hbl3_1)(hat1)

def turn.after.alloc.call(+fb: Nat, +nf: Nat, +c_src: Rp.Source, exec_run: Ss.ExecFn(c_src, nf, fb),
  +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels,
  +at_turn: U32, +at_run: U32, +body_alloc: Nt.Ins, +body_run: Nt.Ins,
  +ws_0: List<&2, Nt.Wd>, +gs_0_r: List<&2, Nt.Wd>, +pg_0: Nat, +bank: Bool, +x: Re.Bs(), +rs: Md.Bytes(),
  +cfg0: Md.Cfg, +cfg_a: Md.Cfg, +m_a: Mm.Buffers, +pc2: U32, +pc3: U32, +kc3: U32,
  +gs_0: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +k_ta: Nat,
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +htop24: {N.fits(Nu.n24(), top) == True{} : Bool}, +htop5: Li.Le(5n, top),
  +hlen_fit: {N.fits(Nu.n32(), List.length(&2, Word(8n), x)) == True{} : Bool},
  +hpl_turn: Re.Place.at(Re.Nums{ps, ls, Nil{}}, Lk.Fn.turn(), at_turn),
  +hpl_run: Re.Place.at(Re.Nums{ps, ls, Nil{}}, Nt.Fn.rt{Rt.Rt.run()}, at_run),
  +hfind_run: {Nt.Fun.find(Ss.Program.funs(c_src), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run}} : Maybe<&2, Nt.Fun>},
  hbl_turn_a: Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, ls, Nil{}}, m_a, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)),
  hbl3_a: Bl.Block(Tu.Turn.xs3(), Re.Nums{ps, ls, Nil{}}, m_a, pc3, kc3),
  +epc3: {U32.add(pc2, 4) == pc3 : U32},
  +hk_ta: L.Le(k_ta, 7n),
  +ecfg: {Sure.Steps(k_ta, cfg0, most) == cfg_a : Md.Cfg},
  +henv_a: Ss.ProgEnv(c_src, ds, top, ps, ls, Nil{}, m_a),
  eturn: @+oks: List<&2, Bool> ->
    {Nt.Program.turn(nf, Rp.Source.program(~Tune.layout(), c_src), x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks}) ==
     Nt.Turn.then(Nt.Ins.run(nf, body_alloc, [Nt.Wd.num{List.length(&2, Word(8n), x)}],
       Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks}, Ss.Program.funs(c_src)), w => t =>
         Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 =>
           Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, Ss.Program.funs(c_src), st => t3 => Nt.Turn.status(st, t3))))) : Nt.Turn},
  hcall: Ss.CallOut(True{}, U32.to_nat(most), fb, nf, Re.Nums{ps, ls, Nil{}}, top, U32.mul(2, U32.from_nat(top)),
    bank, pc2, body_alloc, [Nt.Wd.num{List.length(&2, Word(8n), x)}], [Nt.Wd.num{List.length(&2, Word(8n), x)}],
    ws_0, gs_0_r, pg_0, Ss.Program.funs(c_src), cfg_a, m_a, gs_0,
    Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rs, Con{x, rs}), qs, most)) ->
  Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws_0, gs_0_r, pg_0, cfg0):
  match hcall:
    case Tuple{+oks_1, Inl{Tuple{hoat1, ew}}}:
      +prog = Rp.Source.program(~Tune.layout(), c_src)
      +fs = Ss.Program.funs(c_src)
      +et_w : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}) == Nt.Turn.wrong{} : Nt.Turn} =
        Equal.trans(Nt.Turn, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}),
          Nt.Turn.then(Nt.Ins.run(nf, body_alloc, [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}, fs),
            w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))),
          Nt.Turn.wrong{}, eturn(oks_1),
          Equal.cong(Nt.Res, Nt.Turn, r => Nt.Turn.then(r, w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))),
            Nt.Ins.run(nf, body_alloc, [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}, fs), Nt.Res.wrong{}, ew))
      (oks_1, out.wrong(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}), cfg0, et_w))
    case Tuple{+oks_1, Inr{Inl{Tuple{hoat1, Tuple{em, Tuple{+k_m, Tuple{+vs_on, Tuple{+mb_on, Tuple{+b_on, Tuple{+r_on, Tuple{hge_m, Tuple{hq, eon}}}}}}}}}}}}:
      +prog = Rp.Source.program(~Tune.layout(), c_src)
      +fs = Ss.Program.funs(c_src)
      +et_m : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}) == Nt.Turn.more{} : Nt.Turn} =
        Equal.trans(Nt.Turn, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}),
          Nt.Turn.then(Nt.Ins.run(nf, body_alloc, [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}, fs),
            w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))),
          Nt.Turn.more{}, eturn(oks_1),
          Equal.cong(Nt.Res, Nt.Turn, r => Nt.Turn.then(r, w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))),
            Nt.Ins.run(nf, body_alloc, [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}, fs), Nt.Res.more{}, em))
      (oks_1, out.more(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}), cfg0, cfg_a, k_ta, k_m, vs_on, mb_on, b_on, r_on, et_m, ecfg, hge_m, hq, eon))
    case Tuple{+oks_1, Inr{Inr{Inl{Tuple{hoat1, Tuple{etrap, Tuple{+k_t, Tuple{hk_t, et_cfg}}}}}}}}:
      +prog = Rp.Source.program(~Tune.layout(), c_src)
      +fs = Ss.Program.funs(c_src)
      +et_tr : {Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}) == Nt.Turn.trap{} : Nt.Turn} =
        Equal.trans(Nt.Turn, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}),
          Nt.Turn.then(Nt.Ins.run(nf, body_alloc, [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}, fs),
            w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))),
          Nt.Turn.trap{}, eturn(oks_1),
          Equal.cong(Nt.Res, Nt.Turn, r => Nt.Turn.then(r, w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))),
            Nt.Ins.run(nf, body_alloc, [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}, fs), Nt.Res.trap{}, etrap))
      (oks_1, out.end(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), oks_1}), Nt.Turn.trap{}, cfg0, cfg_a, k_ta, k_t, Oc.Outcome.no_result{}, et_tr, {==}, ecfg, et_cfg,
        K.le.trans(Nat.add(k_ta, k_t), Nat.add(7n, fb), Ss.TurnStepBound(fb), Ss.le.add(k_ta, 7n, k_t, fb, hk_ta, hk_t), Ss.le.add(7n, Nu.n35(), fb, Nat.add(fb, fb), {==}, Ss.le.add.r(fb, fb, fb, K.le.refl(fb))))))
    case Tuple{+oks_1, Inr{Inr{Inr{Tuple{+w_al, Tuple{+ws1, Tuple{+gs1, Tuple{+pg1, Tuple{+k_al, Tuple{+m1, Tuple{+gs_1,
      Tuple{Tuple{hk_al, Tuple{hgk01, Tuple{hoat1, Tuple{+s3_al, Tuple{hsi1, hat1_0}}}}}, f_al_eq}}}}}}}}}}}}:
      +prog = Rp.Source.program(~Tune.layout(), c_src)
      +fs = Ss.Program.funs(c_src)
      +n : Re.Nums = Re.Nums{ps, ls, Nil{}}
      +two = U32.mul(2, U32.from_nat(top))
      +tb = Ss.TurnStepBound(fb)
      +k_pre = Nat.add(k_ta, k_al)
      +b_pre = Nat.add(7n, fb)
      +ec_pre : {Sure.Steps(k_pre, cfg0, most) == Sure.Steps(k_al, cfg_a, most) : Md.Cfg} =
        Equal.trans(Md.Cfg, Sure.Steps(k_pre, cfg0, most), Sure.Steps(k_al, Sure.Steps(k_ta, cfg0, most), most), Sure.Steps(k_al, cfg_a, most),
          Hs.steps.add(k_ta, k_al, cfg0, most), Equal.cong(Md.Cfg, Md.Cfg, c => Sure.Steps(k_al, c, most), Sure.Steps(k_ta, cfg0, most), cfg_a, ecfg))
      +hat1 : Aw.At(Sure.Steps(k_al, cfg_a, most), m1, pc3, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, 4294967295, gs_1,
        Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rs, Con{x, rs}), qs) =
        (%epc3 : Aw.At(Sure.Steps(k_al, cfg_a, most), m1, _, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, 4294967295, gs_1,
          Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rs, Con{x, rs}), qs); hat1_0)
      +hbp_le : L.Le(Nat.add(b_pre, Nat.add(13n, Nat.add(fb, 15n))), tb) =
        Li.le([fb], [],
          Li.E.a{Li.E.a{Li.E.k{7n}, Li.E.v{0n}}, Li.E.a{Li.E.k{13n}, Li.E.a{Li.E.v{0n}, Li.E.k{15n}}}},
          Li.E.a{Li.E.k{Nu.n35()}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Unit{}, {==})
      turn.after.alloc.wd(w_al, fb, nf, c_src, exec_run, ds, top, ps, ls, at_turn, at_run, body_run, ws1, gs1, pg1, bank, x, rs,
        cfg0, Sure.Steps(k_al, cfg_a, most), m1, pc3, kc3, gs_0, gs_1, qs, most,
        k_pre, b_pre, oks_1, ws_0, gs_0_r, pg_0, hmost_lt, htop24, htop5, hlen_fit, hpl_turn, hpl_run, hfind_run,
        Bl.block.same3(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, ls, Nil{}}, m_a, m1, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76), s3_al, hbl_turn_a),
        Bl.block.same3(Tu.Turn.xs3(), Re.Nums{ps, ls, Nil{}}, m_a, m1, pc3, kc3, s3_al, hbl3_a),
        Ss.le.add(k_ta, 7n, k_al, fb, hk_ta, hk_al), hbp_le, ec_pre, hgk01, hoat1,
        Ss.prog_env.same3(c_src, ds, top, ps, ls, Nil{}, m_a, m1, s3_al, henv_a), hsi1,
        +tail => Equal.trans(Nt.Turn,
          Nt.Program.turn(nf, prog, x, Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_1, tail)}),
          Nt.Turn.then(Nt.Ins.run(nf, body_alloc, [Nt.Wd.num{List.length(&2, Word(8n), x)}],
            Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_1, tail)}, fs),
            w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))),
          Nt.Turn.alloced(w_al, +a => Nt.Turn.state(Nt.State.write(Nt.State{ws1, gs1, pg1, U32.to_nat(most), tail}, a, x),
            t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3)))),
          eturn(List.append(&2, Bool, oks_1, tail)),
          Equal.cong(Nt.Res, Nt.Turn, r => Nt.Turn.then(r, w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))),
            Nt.Ins.run(nf, body_alloc, [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws_0, gs_0_r, pg_0, U32.to_nat(most), List.append(&2, Bool, oks_1, tail)}, fs),
            Nt.Res.ret{w_al, Nt.State{ws1, gs1, pg1, U32.to_nat(most), tail}}, f_al_eq(tail))),
        hat1)

def run.turn.alloc(+fb: Nat, +nf: Nat, +c_src: Rp.Source, exec_pair: Ss.ExecPair(c_src, nf, fb),
  +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels,
  +at_turn: U32, +at_alloc: U32, +at_run: U32, +body_alloc: Nt.Ins, +body_run: Nt.Ins,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +bank: Bool, +x: Re.Bs(), +rs: Md.Bytes(),
  +cfg: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +htop24: {N.fits(Nu.n24(), top) == True{} : Bool}, +htop5: Li.Le(5n, top),
  +hpl_turn: Re.Place.at(Re.Nums{ps, ls, Nil{}}, Lk.Fn.turn(), at_turn),
  +hpl_alloc: Re.Place.at(Re.Nums{ps, ls, Nil{}}, Nt.Fn.rt{Rt.Rt.alloc()}, at_alloc),
  +hpl_run: Re.Place.at(Re.Nums{ps, ls, Nil{}}, Nt.Fn.rt{Rt.Rt.run()}, at_run),
  +hfind_alloc: {Nt.Fun.find(Ss.Program.funs(c_src), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, body_alloc}} : Maybe<&2, Nt.Fun>},
  +hfind_run: {Nt.Fun.find(Ss.Program.funs(c_src), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run}} : Maybe<&2, Nt.Fun>},
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, Nil{}, m),
  hbl_turn: Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, ls, Nil{}}, m, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)),
  +hsi: Ss.StateInv(Re.Nums{ps, ls, Nil{}}, top, U32.mul(2, U32.from_nat(top)), ws, gs_r, pg, U32.to_nat(most), Nil{}, Nil{}, bank, m, most),
  +hyes: {Nt.Nat.fits(List.length(&2, Word(8n), x)) == True{} : Bool},
  hat: Aw.At(cfg, m, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs, Con{x, rs}, qs)) ->
  Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws, gs_r, pg, cfg):
  match exec_pair:
    case Tuple{exec_alloc, exec_run}:
      (+hinv, (r5, (+fz, (+sb1, (+sb2, (+hpg1, _)))))) = hsi
      +prog = Rp.Source.program(~Tune.layout(), c_src)
      +fs = Ss.Program.funs(c_src)
      +n : Re.Nums = Re.Nums{ps, ls, Nil{}}
      +two = U32.mul(2, U32.from_nat(top))
      +hgs = Ic.state_inv.gs8(n, top, two, ws, gs_r, pg, U32.to_nat(most), Nil{}, Nil{}, bank, m, most, hsi)
      +pc = U32.add(at_turn, 1)
      +kc = U32.add(pc, 76)
      +hlen_fit : {N.fits(Nu.n32(), List.length(&2, Word(8n), x)) == True{} : Bool} =
        Equal.trans(Bool, N.fits(Nu.n32(), List.length(&2, Word(8n), x)), Nt.Nat.fits(List.length(&2, Word(8n), x)), True{},
          Equal.sym(Bool, Nt.Nat.fits(List.length(&2, Word(8n), x)), N.fits(Nu.n32(), List.length(&2, Word(8n), x)), Wp.nat.fits.eq(List.length(&2, Word(8n), x))), hyes)
      +pc2 = U32.add(U32.add(pc, 4), 4)
      +kc2 = U32.add(U32.add(kc, 4), 0)
      +pc3 = U32.add(pc2, 4)
      +kc3 = U32.add(kc2, 2)
      hbl_turn_n = Ss.block.cast(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, ls, Nil{}}, n, m, m, U32.add(at_turn, 1), pc, U32.add(U32.add(at_turn, 1), 76), kc, {==}, {==}, {==}, {==}, hbl_turn)
      Ss.with.dup.block(Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws, gs_r, pg, cfg),
        Tu.Out.xs(Lk.Turn.out()), n, m, pc, kc, Ss.dup.block(Tu.Out.xs(Lk.Turn.out()), n, m, pc, kc, hbl_turn_n),
        hbl_t1 => hbl_t234 =>
          Ss.with.dup.block(Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws, gs_r, pg, cfg),
            Tu.Out.xs(Lk.Turn.out()), n, m, pc, kc, Ss.dup.block(Tu.Out.xs(Lk.Turn.out()), n, m, pc, kc, hbl_t234),
            hbl_t2 => hbl_t34 =>
              Ss.with.dup.block(Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws, gs_r, pg, cfg),
                Tu.Out.xs(Lk.Turn.out()), n, m, pc, kc, Ss.dup.block(Tu.Out.xs(Lk.Turn.out()), n, m, pc, kc, hbl_t34),
                hbl_t3 => hbl_t4 =>
                  hbl2 = Ss.block.cast(Tu.Turn.xs2(), n, n, m, m, U32.add(U32.add(pc, 4), 4), pc2, U32.add(U32.add(kc, 4), 0), kc2, {==}, {==}, {==}, {==}, Tu.turn.bl.s0to2(n, m, pc, kc, hbl_t1))
                  hbl3 = Ss.block.cast(Tu.Turn.xs3(), n, Re.Nums{ps, ls, Nil{}}, m, m, U32.add(U32.add(U32.add(pc, 4), 4), 4), pc3, U32.add(U32.add(U32.add(kc, 4), 0), 2), kc3, {==}, {==}, {==}, {==}, Tu.turn.bl.s0to3(n, m, pc, kc, hbl_t2))
                  +hvc_alloc = Li.le([top], [Li.Two{Li.E.k{5n}, Li.E.v{0n}}], Li.E.k{2n}, Li.E.v{0n}, (htop5, Unit{}), {==})
                  Tu.turn.to.alloc.cps(Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws, gs_r, pg, cfg),
                    n, top, ws, gs_r, pg, U32.to_nat(most), Nil{}, bank, x, rs, at_alloc, cfg, m, pc, kc, 4294967295, gs, qs, most,
                    htop24, htop5, hgs, hlen_fit, hpl_alloc, r5, hinv, hbl_t3, hat,
                    +k_ta => +m_a => hk_ta => +s3_ta => +sm_ta => r5_a => +hinv_a => hat_a =>
                      +henv_a = Ss.prog_env.same3(c_src, ds, top, ps, ls, Nil{}, m, m_a, s3_ta, henv)
                      +hd2_alloc = Tu.turn.alloc.d(n, m_a, pc2, kc2, Bl.block.same3(Tu.Turn.xs2(), n, m, m_a, pc2, kc2, s3_ta, hbl2))
                      +hsi_a = Ss.state_inv.same_mem(n, top, two, ws, gs_r, pg, U32.to_nat(most),
                        [Nt.Wd.num{List.length(&2, Word(8n), x)}], [Fr.Saved{pc2, bank, [Nt.Wd.num{List.length(&2, Word(8n), x)}]}],
                        False{}, m, m_a, most, sm_ta, fz, sb1, sb2, hpg1, hgs, hinv_a, r5_a)
                      hcall_alloc = (exec_alloc(ds)(top)(ps)(ls)(Nil{})(Rt.Rt.alloc())(at_alloc)(body_alloc)([Nt.Wd.num{List.length(&2, Word(8n), x)}])([Nt.Wd.num{List.length(&2, Word(8n), x)}])(bank)(pc2)(ws)(gs_r)(pg)(Sure.Steps(k_ta, cfg, most))(m_a)(gs)(Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rs, Con{x, rs}))(qs)(most)({==})({==})(hmost_lt)(henv_a)(hpl_alloc)(hfind_alloc)(hd2_alloc)(hvc_alloc)(hsi_a)(hat_a))
                      turn.after.alloc.call(fb, nf, c_src, exec_run, ds, top, ps, ls, at_turn, at_run, body_alloc, body_run,
                        ws, gs_r, pg, bank, x, rs, cfg, Sure.Steps(k_ta, cfg, most), m_a, pc2, pc3, kc3, gs, qs, most,
                        k_ta, hmost_lt, htop24, htop5, hlen_fit, hpl_turn, hpl_run, hfind_run,
                        Ss.block.cast(Tu.Out.xs(Lk.Turn.out()), n, Re.Nums{ps, ls, Nil{}}, m_a, m_a, pc, U32.add(at_turn, 1), kc, U32.add(U32.add(at_turn, 1), 76), {==}, {==}, {==}, {==},
                          Bl.block.same3(Tu.Out.xs(Lk.Turn.out()), n, m, m_a, pc, kc, s3_ta, hbl_t4)),
                        Bl.block.same3(Tu.Turn.xs3(), Re.Nums{ps, ls, Nil{}}, m, m_a, pc3, kc3, s3_ta, hbl3),
                        {==}, hk_ta, {==}, henv_a,
                        +oks => Equal.trans(Nt.Turn,
                          Nt.Program.turn(nf, prog, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}),
                          Nt.Turn.call(nf, Rt.Rt.alloc(), [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs,
                            w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))),
                          Nt.Turn.then(Nt.Ins.run(nf, body_alloc, [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs),
                            w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))),
                          Equal.trans(Nt.Turn,
                            Nt.Program.turn(nf, prog, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}),
                            Nt.Turn.sized(Nt.Nat.fits(List.length(&2, Word(8n), x)), u =>
                              Nt.Turn.call(nf, Rt.Rt.alloc(), [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs,
                                w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3)))))),
                            Nt.Turn.call(nf, Rt.Rt.alloc(), [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs,
                              w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))),
                            Ss.prog.turn.eq(c_src, nf, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}),
                            (%Equal.sym(Bool, Nt.Nat.fits(List.length(&2, Word(8n), x)), True{}, hyes) :
                              {Nt.Turn.sized(_, u => Nt.Turn.call(nf, Rt.Rt.alloc(), [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs,
                                w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3)))))) ==
                               Nt.Turn.call(nf, Rt.Rt.alloc(), [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs,
                                w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))) : Nt.Turn}; {==})),
                          Ss.turn.call.step(nf, Rt.Rt.alloc(), [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws, gs_r, pg, U32.to_nat(most), oks}, fs, body_alloc,
                            w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 => Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3)))), hfind_alloc)),
                        hcall_alloc)))))

def run.turn.sized(fits: Bool, +fb: Nat, +nf: Nat, +c_src: Rp.Source, exec_pair: Ss.ExecPair(c_src, nf, fb),
  +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels,
  +at_turn: U32, +at_alloc: U32, +at_run: U32, +body_alloc: Nt.Ins, +body_run: Nt.Ins,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +bank: Bool, +x: Re.Bs(), +rs: Md.Bytes(),
  +cfg: Md.Cfg, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +hmost_lt: {U32.is_lt(most, 65536) == True{} : Bool},
  +htop24: {N.fits(Nu.n24(), top) == True{} : Bool}, +htop5: Li.Le(5n, top),
  +hpl_turn: Re.Place.at(Re.Nums{ps, ls, Nil{}}, Lk.Fn.turn(), at_turn),
  +hpl_alloc: Re.Place.at(Re.Nums{ps, ls, Nil{}}, Nt.Fn.rt{Rt.Rt.alloc()}, at_alloc),
  +hpl_run: Re.Place.at(Re.Nums{ps, ls, Nil{}}, Nt.Fn.rt{Rt.Rt.run()}, at_run),
  +hfind_alloc: {Nt.Fun.find(Ss.Program.funs(c_src), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, body_alloc}} : Maybe<&2, Nt.Fun>},
  +hfind_run: {Nt.Fun.find(Ss.Program.funs(c_src), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, body_run}} : Maybe<&2, Nt.Fun>},
  +henv: Ss.ProgEnv(c_src, ds, top, ps, ls, Nil{}, m),
  hbl_turn: Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, ls, Nil{}}, m, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)),
  efits: {Nt.Nat.fits(List.length(&2, Word(8n), x)) == fits : Bool},
  +hsi: Ss.StateInv(Re.Nums{ps, ls, Nil{}}, top, U32.mul(2, U32.from_nat(top)), ws, gs_r, pg, U32.to_nat(most), Nil{}, Nil{}, bank, m, most),
  hat: Aw.At(cfg, m, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), 4294967295, gs, Con{x, rs}, qs)) ->
  Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws, gs_r, pg, cfg):
  match fits efits:
    case False{} +hno:
      (+hinv, (r5, _)) = hsi
      +prog = Rp.Source.program(~Tune.layout(), c_src)
      +fs = Ss.Program.funs(c_src)
      +n : Re.Nums = Re.Nums{ps, ls, Nil{}}
      +two = U32.mul(2, U32.from_nat(top))
      +pc = U32.add(at_turn, 1)
      +kc = U32.add(pc, 76)
      +tb = Ss.TurnStepBound(fb)
      with.stop(Out(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, x, ws, gs_r, pg, cfg),
        3n, cfg, Oc.Outcome.out_of_memory{}, qs, most,
        Tu.turn.input.oom(Re.Nums{ps, ls, Nil{}}, top, two, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, bank, x, rs,
          cfg, m, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76), 4294967295, gs, qs, most, hno, r5, hinv, hbl_turn, hat),
        +k_o => hk_o => eo =>
          +et_m : {Nt.Program.turn(nf, prog, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}) == Nt.Turn.memory{} : Nt.Turn} =
            Equal.trans(Nt.Turn, Nt.Program.turn(nf, prog, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}),
              Nt.Turn.sized(Nt.Nat.fits(List.length(&2, Word(8n), x)), u =>
                Nt.Turn.call(nf, Rt.Rt.alloc(), [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs, w => t =>
                  Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 =>
                    Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3)))))),
              Nt.Turn.memory{},
              Ss.prog.turn.eq(c_src, nf, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}),
              (%Equal.sym(Bool, Nt.Nat.fits(List.length(&2, Word(8n), x)), False{}, hno) :
                {Nt.Turn.sized(_, u => Nt.Turn.call(nf, Rt.Rt.alloc(), [Nt.Wd.num{List.length(&2, Word(8n), x)}], Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}, fs, w => t =>
                  Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, x), t2 =>
                    Nt.Turn.call(nf, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{List.length(&2, Word(8n), x)}], t2, fs, st => t3 => Nt.Turn.status(st, t3)))))) == Nt.Turn.memory{} : Nt.Turn}; {==}))
          (Nil{}, out.end(Ss.TurnContext{fb, nf, c_src, ds, top, ps, ls, Nil{}, at_turn, bank, rs, qs, most}, Nt.Program.turn(nf, prog, x, Nt.State{ws, gs_r, pg, U32.to_nat(most), Nil{}}), Nt.Turn.memory{}, cfg, cfg, 0n, k_o, Oc.Outcome.out_of_memory{}, et_m, {==}, {==}, eo,
            K.le.trans(k_o, 3n, tb, hk_o, Ss.le.add.r(3n, Nu.n35(), Nat.add(fb, fb), {==})))))
    case True{} +hyes:
      run.turn.alloc(fb, nf, c_src, exec_pair, ds, top, ps, ls, at_turn, at_alloc, at_run, body_alloc, body_run,
        ws, gs_r, pg, bank, x, rs, cfg, m, gs, qs, most, hmost_lt, htop24, htop5,
        hpl_turn, hpl_alloc, hpl_run, hfind_alloc, hfind_run, henv, hbl_turn, hsi, hyes, hat)
