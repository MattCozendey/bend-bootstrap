import Base
import ../../../shared/outcome.bend as Oc
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Shader/proofs/lane.bend as L
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Sure
import ../../Code/impl.bend as Cd
import ./ruled_step.bend as Spq
import ./contracts.bend as Ic
import ./rel.bend as Re
import ./frames.bend as Fr
import ./block.bend as Bl
import ./cells.bend as Ce
import ./ruled_control.bend as Ctq
import ./ins.bend as I
import ./ruled_ins.bend as Iq
import ./ins_hop.bend as H
import ./ruled_ins_hop.bend as Hq
import ../../../../Compiler/Native/proofs/passes.bend as P
import ./ins_walk.bend as Wk
import ./ruled_ins_walk.bend as Wkq
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/may.bend as May
import ../../Machine/proofs/host/walk.bend as Hw
import ../../Machine/proofs/host/sure.bend as Sl0
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Machine/proofs/host/kept.bend as Kt
import ./ins_turns.bend as Own
import ./ruled_keep.bend as Kq

# Generated from ins_turns.bend by handover/tools/ruled/gen.py: the same lemmas for steps that keep the rule ru (../../Machine/proofs/host/rule.bend)

def Way(+nr: Ck.Rule, +k: Nat, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Own.Rounds(), +gs: Own.Grants(), +ev: I.Env, +ws: Hw.Vs(), +w: Mm.Buffers) -> Data:
  K.P2(Sigma<&2, &2, Nat, b2 => Sigma<&2, &2, Own.Rounds(), ts2 => Sigma<&2, &2, Own.Grants(), gs2 => {Sure.Steps(Iq.Host(nr), k, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev)) == Hw.Start(ws, w, b2, ts2, gs2, I.Env.qs(ev)) : Md.Cfg}>>>,
    Own.Asked.only(I.Env.most(ev), K.P2(Hw.Walk(k, vs, v, I.Env.most(ev), ws, w), K.P2({May.Steps.may(k, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev)) == True{} : Bool}, {Kt.Steps.kept(Iq.Host(nr), k, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev)) == True{} : Bool}))))

def Comes(+nr: Ck.Rule, +k: Nat, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Own.Rounds(), +gs: Own.Grants(), +f: Nt.Fn, +us: List<&2, Nt.Wd>, +ev: I.Env, +st: I.St) -> Data:
  Sigma<&2, &2, Mm.Buffers, m => Sigma<&2, &2, Bool, up => Sigma<&2, &2, U32, left => Sigma<&2, &2, Lv.Other, o => Sigma<&2, &2, Bool, bank => Sigma<&2, &2, U32, at_f =>
    K.P2(Way(nr, k, vs, v, b, ts, gs, ev, Lv.Vars(T.Kept{Bool.pick(U32, up, 1, 0), left, U32.add(at_f, 1), U32.from_nat(Fr.Fp(1n, I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n, I.Env.top(ev), bank)), 1, I.Env.two(ev), 4294967295, m}, o), m),
      K.P2(Kq.Same3(v, m), K.P2(Re.Place.at(I.Env.n(ev), f, at_f), H.SI(ev, H.Low(), bank, us, st, m))))>>>>>>

def Returns(+nr: Ck.Rule, +k: Nat, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Own.Rounds(), +gs: Own.Grants(), +w: Nt.Wd, +ev: I.Env, +st: I.St) -> Data:
  Sigma<&2, &2, Mm.Buffers, m => Sigma<&2, &2, Bool, up => Sigma<&2, &2, U32, left => Sigma<&2, &2, Lv.Other, o => Sigma<&2, &2, Bool, bank => Sigma<&2, &2, U32, pc => Sigma<&2, &2, Nt.Fn, f => Sigma<&2, &2, List<&2, Nt.Wd>, us => Sigma<&2, &2, U32, kc => Sigma<&2, &2, Cd.Ref, re => Sigma<&2, &2, List<&2, Cd.Instr>, xs =>
    K.P2(Way(nr, k, vs, v, b, ts, gs, ev, Lv.Vars(T.Kept{Bool.pick(U32, up, 1, 0), left, pc, U32.from_nat(Fr.Fp(1n, I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n, I.Env.top(ev), bank)), 1, I.Env.two(ev), 4294967295, m}, o), m),
      K.P2(Kq.Same3(v, m), K.P2(H.SI(I.Env.at(ev, f), H.Low(), bank, us, st, m), K.P2(Bl.Block(Con{Cd.Instr{Ma.Op.return{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{0}}, xs}, I.Env.n(I.Env.at(ev, f)), m, pc, kc),
        Ctq.RefHolds(Iq.Host(nr), I.Env.two(ev), re, I.Env.n(I.Env.at(ev, f)), w, m, Fr.Fp(1n, I.Env.top(ev), bank))))))>>>>>>>>>>>

def Lost(+nr: Ck.Rule, +k: Nat, +vs: Hw.Vs(), +v: Mm.Buffers, +b0: Nat, +ts: Own.Rounds(), +gs: Own.Grants(), +ev: I.Env, +ws: Hw.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest) -> Data:
  +most = I.Env.most(ev)
  +stop : Md.Cfg = Md.Cfg.end{Oc.Outcome.no_result{}}
  K.P2(K.P2({Sure.Steps(Iq.Host(nr), k, Hw.Start(vs, v, b0, ts, gs, I.Env.qs(ev)), most) == Md.Cfg.on{ws, m, b, r} : Md.Cfg}, {Sure.Step(Iq.Host(nr), Md.Cfg.on{ws, m, b, r}, most) == stop : Md.Cfg}),
    Own.Asked.only(most, K.P2(Hw.Walk(k, vs, v, most, ws, m), K.P2({Md.Step(Md.Cfg.on{ws, m, b, r}, most) == stop : Md.Cfg}, {Kt.Steps.kept(Iq.Host(nr), k, Hw.Start(vs, v, b0, ts, gs, I.Env.qs(ev)), most) == True{} : Bool}))))

def Fails(+nr: Ck.Rule, +k: Nat, +vs: Hw.Vs(), +v: Mm.Buffers, +b0: Nat, +ts: Own.Rounds(), +gs: Own.Grants(), +ev: I.Env) -> Data:
  Sigma<&2, &2, Hw.Vs(), ws => Sigma<&2, &2, Mm.Buffers, m => Sigma<&2, &2, Nat, b => Sigma<&2, &2, Md.Rest, r => Lost(nr, k, vs, v, b0, ts, gs, ev, ws, m, b, r)>>>>

def Ends(+nr: Ck.Rule, a: Wk.Aim, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Own.Rounds(), +gs: Own.Grants(), +ev: I.Env) -> Data:
  match a:
    case Wk.Aim.stop{P.Stop{_, +f, +us, Nt.State{+w2, +g2, +p2, _, _}}}:
      Sigma<&2, &2, Nat, k => K.P2(L.Le(1n, k), Comes(nr, k, vs, v, b, ts, gs, f, us, ev, I.St{w2, g2, p2}))>
    case Wk.Aim.last{+w, Nt.State{+w2, +g2, +p2, _, _}}:
      Sigma<&2, &2, Nat, k => Returns(nr, k, vs, v, b, ts, gs, w, ev, I.St{w2, g2, p2})>
    case Wk.Aim.trap{}:
      Sigma<&2, &2, Nat, k => Fails(nr, k, vs, v, b, ts, gs, ev)>

def steps(+nr: Ck.Rule, +k: Nat, +ev: I.Env, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Own.Rounds(), +gs: Own.Grants(), +ws: Hw.Vs(), +w: Mm.Buffers, +b2: Nat, +ts2: Own.Rounds(), +gs2: Own.Grants(), +hx: {I.Env.xs(ev) == Nil{} : Md.Bytes()},
  +h: {Sure.Steps(Iq.Host(nr), k, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev)) == Md.Cfg.on{ws, w, b2, Md.Rest{ts2, gs2, I.Env.xs(ev), I.Env.qs(ev)}} : Md.Cfg}) -> Way(nr, k, vs, v, b, ts, gs, ev, ws, w):
  +e = {(%hx : {Sure.Steps(Iq.Host(nr), k, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev)) == Md.Cfg.on{ws, w, b2, Md.Rest{ts2, gs2, _, I.Env.qs(ev)}} : Md.Cfg}; h) :
    {Sure.Steps(Iq.Host(nr), k, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev)) == Hw.Start(ws, w, b2, ts2, gs2, I.Env.qs(ev)) : Md.Cfg}}
  ((b2, (ts2, (gs2, e))), Own.asked.only(I.Env.most(ev), K.P2(Hw.Walk(k, vs, v, I.Env.most(ev), ws, w), K.P2({May.Steps.may(k, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev)) == True{} : Bool}, {Kt.Steps.kept(Iq.Host(nr), k, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev)) == True{} : Bool})),
    +pl => (Hw.walk(k, I.Env.most(ev), vs, v, b, ts, gs, I.Env.qs(ev), ws, w, b2, ts2, gs2, May.free(k, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev), pl, Hw.Start(ws, w, b2, ts2, gs2, I.Env.qs(ev)), {==}, Kt.sure(Iq.Host(nr), k, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev), Hw.Start(ws, w, b2, ts2, gs2, I.Env.qs(ev)), {==}, e))),
      (May.sure.may(k, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev), pl, (%Equal.sym(Md.Cfg, Sl0.Steps(k, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev)), Hw.Start(ws, w, b2, ts2, gs2, I.Env.qs(ev)), Kt.sure(Iq.Host(nr), k, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev), Hw.Start(ws, w, b2, ts2, gs2, I.Env.qs(ev)), {==}, e)) : May.Sound(_); {==})),
        Kt.kept(Iq.Host(nr), k, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev), (%Equal.sym(Md.Cfg, Sure.Steps(Iq.Host(nr), k, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev)), Hw.Start(ws, w, b2, ts2, gs2, I.Env.qs(ev)), e) : May.Sound(_); {==}))))))

def ends.stop(+nr: Ck.Rule, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Own.Rounds(), +gs: Own.Grants(), +hx: {I.Env.xs(ev) == Nil{} : Md.Bytes()}, h: Wkq.Reached(nr, f, us, ev, st, Own.Begin(ev, vs, v, b, ts, gs))) ->
  Sigma<&2, &2, Nat, k => K.P2(L.Le(1n, k), Comes(nr, k, vs, v, b, ts, gs, f, us, ev, st))>:
  (+k, (+m, (+gs2, (hk, (s3, (_, (+bank, (+at_f, (pl, (si, (+up, (+left, (+b2, (+ts2, ((+o, ec), _))))))))))))))) = h
  (k, (hk, (m, (up, (left, (o, (bank, (at_f, (steps(nr, k, ev, vs, v, b, ts, gs, Lv.Vars(T.Kept{Bool.pick(U32, up, 1, 0), left, U32.add(at_f, 1), U32.from_nat(Fr.Fp(1n, I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n, I.Env.top(ev), bank)), 1, I.Env.two(ev), 4294967295, m}, o), m, b2, ts2, gs2, hx, ec), (s3, (pl, si)))))))))))

def ends.last(+nr: Ck.Rule, +w: Nt.Wd, +st: I.St, +ev: I.Env, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Own.Rounds(), +gs: Own.Grants(), +hx: {I.Env.xs(ev) == Nil{} : Md.Bytes()}, h: Wkq.Finished(nr, w, ev, st, Own.Begin(ev, vs, v, b, ts, gs))) ->
  Sigma<&2, &2, Nat, k => Returns(nr, k, vs, v, b, ts, gs, w, ev, st)>:
  (+k, (+m, (+gs2, (+f, (s3, (_, (+bank, (+us, (+pc, (+kc, (+re, (+xs, (si, (bl, (rh, (+up, (+left, (+b2, (+ts2, ((+o, ec), _)))))))))))))))))))) = h
  (k, (m, (up, (left, (o, (bank, (pc, (f, (us, (kc, (re, (xs, (steps(nr, k, ev, vs, v, b, ts, gs, Lv.Vars(T.Kept{Bool.pick(U32, up, 1, 0), left, pc, U32.from_nat(Fr.Fp(1n, I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n, I.Env.top(ev), bank)), 1, I.Env.two(ev), 4294967295, m}, o), m, b2, ts2, gs2, hx, ec), (s3, (si, (bl, rh))))))))))))))))

def trap.walk(+nr: Ck.Rule, r: Md.Rest, +j: Nat, +ev: I.Env, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Own.Rounds(), +gs: Own.Grants(), +ws: Hw.Vs(), +w: Mm.Buffers, +b2: Nat, +pl: {Md.Shared(I.Env.most(ev)) == False{} : Bool}, hq: {Md.Rest.reqs(r) == I.Env.qs(ev) : Md.Bytes()},
  on: {Sure.Steps(Iq.Host(nr), j, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev)) == Md.Cfg.on{ws, w, b2, r} : Md.Cfg}) -> Hw.Walk(j, vs, v, I.Env.most(ev), ws, w):
  match r:
    case Md.Rest{+t2, +g2, +x2, +q2}:
      +c : Md.Cfg = Md.Cfg.on{ws, w, b2, Md.Rest{t2, g2, x2, q2}}
      Hw.walk.to(j, I.Env.most(ev), c, {==}, ws, w, {==}, {==}, vs, v, b, ts, gs, I.Env.qs(ev), May.free(j, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev), pl, c, {==}, Kt.sure(Iq.Host(nr), j, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev), c, {==}, on)), hq)

def ends.trap(+nr: Ck.Rule, +ev: I.Env, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Own.Rounds(), +gs: Own.Grants(), +hx: {I.Env.xs(ev) == Nil{} : Md.Bytes()}, h: Wkq.Failed(nr, ev, Own.Begin(ev, vs, v, b, ts, gs))) -> Sigma<&2, &2, Nat, k => Fails(nr, k, vs, v, b, ts, gs, ev)>:
  (+k, ((+j, (+ws, (+w, (+b2, (+r, (+ek, (+hq, +on))))))), +fin)) = h
  +c0 = Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev))
  +most = I.Env.most(ev)
  +stop : Md.Cfg = Md.Cfg.end{Oc.Outcome.no_result{}}
  +last = {(%on : {Sure.Step(Iq.Host(nr), _, most) == stop : Md.Cfg}; (%Spq.steps.succ(Iq.Host(nr), j, c0, most) : {_ == stop : Md.Cfg}; (%ek : {Sure.Steps(Iq.Host(nr), _, c0, most) == stop : Md.Cfg}; fin))) : {Sure.Step(Iq.Host(nr), Md.Cfg.on{ws, w, b2, r}, most) == stop : Md.Cfg}}
  (j, (ws, (w, (b2, (r, ((on, last), Own.asked.only(most, K.P2(Hw.Walk(j, vs, v, most, ws, w), K.P2({Md.Step(Md.Cfg.on{ws, w, b2, r}, most) == stop : Md.Cfg}, {Kt.Steps.kept(Iq.Host(nr), j, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), most) == True{} : Bool})),
    +pl => (trap.walk(nr, r, j, ev, vs, v, b, ts, gs, ws, w, b2, pl, hq, on), (May.free(1n, Md.Cfg.on{ws, w, b2, r}, most, pl, stop, {==}, Kt.sure(Iq.Host(nr), 1n, Md.Cfg.on{ws, w, b2, r}, most, stop, {==}, last)), Kt.kept(Iq.Host(nr), j, c0, most, (%Equal.sym(Md.Cfg, Sure.Steps(Iq.Host(nr), j, c0, most), Md.Cfg.on{ws, w, b2, r}, on) : May.Sound(_); {==})))))))))))

def ends(+nr: Ck.Rule, a: Wk.Aim, +ev: I.Env, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Own.Rounds(), +gs: Own.Grants(), +hx: {I.Env.xs(ev) == Nil{} : Md.Bytes()}, h: Wkq.Got(nr, a, ev, Own.Begin(ev, vs, v, b, ts, gs))) -> Ends(nr, a, vs, v, b, ts, gs, ev):
  match a:
    case Wk.Aim.stop{P.Stop{_, +f, +us, Nt.State{+w2, +g2, +p2, _, _}}}:
      ends.stop(nr, f, us, I.St{w2, g2, p2}, ev, vs, v, b, ts, gs, hx, h)
    case Wk.Aim.last{+w, Nt.State{+w2, +g2, +p2, _, _}}:
      ends.last(nr, w, I.St{w2, g2, p2}, ev, vs, v, b, ts, gs, hx, h)
    case Wk.Aim.trap{}:
      ends.trap(nr, ev, vs, v, b, ts, gs, hx, h)

def follows.of(+nr: Ck.Rule, +nf: Nat, +ev: I.Env, +hx: {I.Env.xs(ev) == Nil{} : Md.Bytes()}, +us: List<&2, Nt.Wd>, +c: Nt.Ins, +st: I.St, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Own.Rounds(), +gs: Own.Grants(), h: Wkq.Walks(nr, nf, c, us, st, ev, Own.Begin(ev, vs, v, b, ts, gs))) ->
  Sigma<&2, &1, List<&2, Bool>, oks => Ce.P2T(Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), gs, oks), @+a: Wk.Aim -> Wkq.To(nr, a, Hq.HopRun(nr, nf, c, us, st, ev, oks), I.Env.fs(ev)) -> Ends(nr, a, vs, v, b, ts, gs, ev))>:
  (+oks, (ho, go)) = h
  (oks, (ho, +a => t => ends(nr, a, ev, vs, v, b, ts, gs, hx, go(a)(t))))

def follows(+nr: Ck.Rule, +nf: Nat, +ev: I.Env, +hm: {Md.Has.host(I.Env.most(ev)) == Re.Nums.has_host(I.Env.n(ev)) : Bool}, +hx: {I.Env.xs(ev) == Nil{} : Md.Bytes()}, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +c: Nt.Ins, +st: I.St, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Own.Rounds(), +gs: Own.Grants(),
  +pe: I.Env.pe(ev, v), +e: {Wkq.Code(nr, f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>}, h: H.Comes(f, us, ev, H.Low(), st, v, gs, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)))) ->
  Sigma<&2, &1, List<&2, Bool>, oks => Ce.P2T(Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), gs, oks), @+a: Wk.Aim -> Wkq.To(nr, a, Hq.HopRun(nr, nf, c, us, st, ev, oks), I.Env.fs(ev)) -> Ends(nr, a, vs, v, b, ts, gs, ev))>:
  follows.of(nr, nf, ev, hx, us, c, st, vs, v, b, ts, gs, Wkq.walk(nr, nf, ev, hm)(f)(us)(c)(st)(Own.Begin(ev, vs, v, b, ts, gs))(pe)(e)(h))
