# From a call of a lane to any later function, in turns
# =====================================================
#
# FACT follows: ./ins_walk.bend, for a machine that is anywhere between two turns, with the variables vs and the buffers v. ts: how many turns each of the next dispatches gives, gs: the answers of the host; both are any. Then each step is a
# turn of the machine, or the end of a dispatch with the answer of the host (Walk of ../../Machine/proofs/host/walk.bend).

import Base
import ./valid.bend as Va
import ../../../../Shared/proofs/max.bend as Mx
import ../../../shared/outcome.bend as Oc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../tuning.bend as Tune
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Sure
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../impl.bend as Lk
import ../spec.bend as Ls
import ./step.bend as Sp
import ./contracts.bend as Ic
import ./buffers.bend as Bf
import ./rel.bend as Re
import ./alike.bend as Al
import ./frames.bend as Fr
import ./block.bend as Bl
import ./nums.bend as Ln
import ./host_step.bend as Hs
import ./exp.bend as Ex
import ./cells.bend as Ce
import ./grow.bend as Gw
import ./control.bend as Ct
import ./session.bend as Ss
import ./ins_step.bend as Is
import ./lead.bend as Ld
import ./layout.bend as Ly
import ../../../../Shared/proofs/nums.bend as Nu
import ./ins.bend as I
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ./ins_hop.bend as H
import ../../Model/impl.bend as Sv
import ../../../../Compiler/Native/proofs/passes.bend as P
import ./ins_walk.bend as Wk
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/may.bend as May
import ../../Machine/proofs/host/walk.bend as Hw

def Rounds() -> Data:
  List<&2, Sv.Spirv.Round>

def Grants() -> Data:
  List<&2, Maybe<&2, Nat>>

# when the host gives only the pages that the program asks for
def Asked.only(+most: U32, A: Data) -> Data:
  Bool.pick(Data, Md.Shared(most), Unit, A)

def asked.only.if(b: Bool, +most: U32, +e: {Md.Shared(most) == b : Bool}, -A: Data, h: {Md.Shared(most) == False{} : Bool} -> A) -> Bool.pick(Data, b, Unit, A):
  match b e:
    case True{} _:
      Unit{}
    case False{} e0:
      h(e0)

def asked.only(+most: U32, -A: Data, h: {Md.Shared(most) == False{} : Bool} -> A) -> Asked.only(most, A):
  asked.only.if(Md.Shared(most), most, {==}, A, h)

# k steps from vs and v to ws and w. Each word that a turn of them touches is one that Touch.may of ../../Machine/proofs/may.bend allows
def Way(+k: Nat, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Rounds(), +gs: Grants(), +ev: I.Env, +ws: Hw.Vs(), +w: Mm.Buffers) -> Data:
  K.P2(Sigma<&2, &2, Nat, b2 => Sigma<&2, &2, Rounds(), ts2 => Sigma<&2, &2, Grants(), gs2 => {Sure.Steps(k, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev)) == Hw.Start(ws, w, b2, ts2, gs2, I.Env.qs(ev)) : Md.Cfg}>>>,
    Asked.only(I.Env.most(ev), K.P2(Hw.Walk(k, vs, v, I.Env.most(ev), ws, w), {May.Steps.may(k, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev)) == True{} : Bool})))

# k steps from vs and v bring the machine before the first instruction of the function f, with its words and the memory st. gs2: the answers that are left
def Comes(+k: Nat, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Rounds(), +gs: Grants(), +f: Nt.Fn, +us: List<&2, Nt.Wd>, +ev: I.Env, +st: I.St) -> Data:
  Sigma<&2, &2, Mm.Buffers, m => Sigma<&2, &2, Bool, up => Sigma<&2, &2, U32, left => Sigma<&2, &2, Lv.Other, o => Sigma<&2, &2, Bool, bank => Sigma<&2, &2, U32, at_f =>
    K.P2(Way(k, vs, v, b, ts, gs, ev, Lv.Vars(T.Kept{Bool.pick(U32, up, 1, 0), left, U32.add(at_f, 1), U32.from_nat(Fr.Fp(1n, I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n, I.Env.top(ev), bank)), 1, I.Env.two(ev), 4294967295, m}, o), m),
      K.P2(Bl.Same3(v, m), K.P2(Re.Place.at(I.Env.n(ev), f, at_f), H.SI(ev, H.Low(), bank, us, st, m))))>>>>>>

# they bring it before the return of the word w, in the function f
def Returns(+k: Nat, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Rounds(), +gs: Grants(), +w: Nt.Wd, +ev: I.Env, +st: I.St) -> Data:
  Sigma<&2, &2, Mm.Buffers, m => Sigma<&2, &2, Bool, up => Sigma<&2, &2, U32, left => Sigma<&2, &2, Lv.Other, o => Sigma<&2, &2, Bool, bank => Sigma<&2, &2, U32, pc => Sigma<&2, &2, Nt.Fn, f => Sigma<&2, &2, List<&2, Nt.Wd>, us => Sigma<&2, &2, U32, kc => Sigma<&2, &2, Cd.Ref, re => Sigma<&2, &2, List<&2, Cd.Instr>, xs =>
    K.P2(Way(k, vs, v, b, ts, gs, ev, Lv.Vars(T.Kept{Bool.pick(U32, up, 1, 0), left, pc, U32.from_nat(Fr.Fp(1n, I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n, I.Env.top(ev), bank)), 1, I.Env.two(ev), 4294967295, m}, o), m),
      K.P2(Bl.Same3(v, m), K.P2(H.SI(I.Env.at(ev, f), H.Low(), bank, us, st, m), K.P2(Bl.Block(Con{Cd.Instr{Ma.Op.return{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{0}}, xs}, I.Env.n(I.Env.at(ev, f)), m, pc, kc),
        Ct.RefHolds(I.Env.two(ev), re, I.Env.n(I.Env.at(ev, f)), w, m, Fr.Fp(1n, I.Env.top(ev), bank))))))>>>>>>>>>>>

def Lost(+k: Nat, +vs: Hw.Vs(), +v: Mm.Buffers, +b0: Nat, +ts: Rounds(), +gs: Grants(), +ev: I.Env, +ws: Hw.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest) -> Data:
  +most = I.Env.most(ev)
  +stop : Md.Cfg = Md.Cfg.end{Oc.Outcome.no_result{}}
  K.P2(K.P2({Sure.Steps(k, Hw.Start(vs, v, b0, ts, gs, I.Env.qs(ev)), most) == Md.Cfg.on{ws, m, b, r} : Md.Cfg}, {Sure.Step(Md.Cfg.on{ws, m, b, r}, most) == stop : Md.Cfg}),
    Asked.only(most, K.P2(Hw.Walk(k, vs, v, most, ws, m), {Md.Step(Md.Cfg.on{ws, m, b, r}, most) == stop : Md.Cfg})))

# after them the host ends the run with no result
def Fails(+k: Nat, +vs: Hw.Vs(), +v: Mm.Buffers, +b0: Nat, +ts: Rounds(), +gs: Grants(), +ev: I.Env) -> Data:
  Sigma<&2, &2, Hw.Vs(), ws => Sigma<&2, &2, Mm.Buffers, m => Sigma<&2, &2, Nat, b => Sigma<&2, &2, Md.Rest, r => Lost(k, vs, v, b0, ts, gs, ev, ws, m, b, r)>>>>

def Ends(a: Wk.Aim, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Rounds(), +gs: Grants(), +ev: I.Env) -> Data:
  match a:
    case Wk.Aim.stop{P.Stop{_, +f, +us, Nt.State{+w2, +g2, +p2, _, _}}}:
      Sigma<&2, &2, Nat, k => K.P2(L.Le(1n, k), Comes(k, vs, v, b, ts, gs, f, us, ev, I.St{w2, g2, p2}))>
    case Wk.Aim.last{+w, Nt.State{+w2, +g2, +p2, _, _}}:
      Sigma<&2, &2, Nat, k => Returns(k, vs, v, b, ts, gs, w, ev, I.St{w2, g2, p2})>
    case Wk.Aim.trap{}:
      Sigma<&2, &2, Nat, k => Fails(k, vs, v, b, ts, gs, ev)>

# the machine that starts, with nothing to read
def Begin(+ev: I.Env, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Rounds(), +gs: Grants()) -> I.Mch:
  I.Mch{Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), v, gs}

def steps(+k: Nat, +ev: I.Env, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Rounds(), +gs: Grants(), +ws: Hw.Vs(), +w: Mm.Buffers, +b2: Nat, +ts2: Rounds(), +gs2: Grants(), +hx: {I.Env.xs(ev) == Nil{} : Md.Bytes()},
  +h: {Sure.Steps(k, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev)) == Md.Cfg.on{ws, w, b2, Md.Rest{ts2, gs2, I.Env.xs(ev), I.Env.qs(ev)}} : Md.Cfg}) -> Way(k, vs, v, b, ts, gs, ev, ws, w):
  +e = {(%hx : {Sure.Steps(k, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev)) == Md.Cfg.on{ws, w, b2, Md.Rest{ts2, gs2, _, I.Env.qs(ev)}} : Md.Cfg}; h) :
    {Sure.Steps(k, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev)) == Hw.Start(ws, w, b2, ts2, gs2, I.Env.qs(ev)) : Md.Cfg}}
  ((b2, (ts2, (gs2, e))), asked.only(I.Env.most(ev), K.P2(Hw.Walk(k, vs, v, I.Env.most(ev), ws, w), {May.Steps.may(k, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev)) == True{} : Bool}),
    +pl => (Hw.walk(k, I.Env.most(ev), vs, v, b, ts, gs, I.Env.qs(ev), ws, w, b2, ts2, gs2, May.free(k, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev), pl, Hw.Start(ws, w, b2, ts2, gs2, I.Env.qs(ev)), {==}, e)),
      May.sure.may(k, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev), pl, (%Equal.sym(Md.Cfg, Sure.Steps(k, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev)), Hw.Start(ws, w, b2, ts2, gs2, I.Env.qs(ev)), e) : May.Sound(_); {==})))))

def ends.stop(+f: Nt.Fn, +us: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Rounds(), +gs: Grants(), +hx: {I.Env.xs(ev) == Nil{} : Md.Bytes()}, h: Wk.Reached(f, us, ev, st, Begin(ev, vs, v, b, ts, gs))) ->
  Sigma<&2, &2, Nat, k => K.P2(L.Le(1n, k), Comes(k, vs, v, b, ts, gs, f, us, ev, st))>:
  (+k, (+m, (+gs2, (hk, (s3, (_, (+bank, (+at_f, (pl, (si, (+up, (+left, (+b2, (+ts2, ((+o, ec), _))))))))))))))) = h
  (k, (hk, (m, (up, (left, (o, (bank, (at_f, (steps(k, ev, vs, v, b, ts, gs, Lv.Vars(T.Kept{Bool.pick(U32, up, 1, 0), left, U32.add(at_f, 1), U32.from_nat(Fr.Fp(1n, I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n, I.Env.top(ev), bank)), 1, I.Env.two(ev), 4294967295, m}, o), m, b2, ts2, gs2, hx, ec), (s3, (pl, si)))))))))))

def ends.last(+w: Nt.Wd, +st: I.St, +ev: I.Env, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Rounds(), +gs: Grants(), +hx: {I.Env.xs(ev) == Nil{} : Md.Bytes()}, h: Wk.Finished(w, ev, st, Begin(ev, vs, v, b, ts, gs))) ->
  Sigma<&2, &2, Nat, k => Returns(k, vs, v, b, ts, gs, w, ev, st)>:
  (+k, (+m, (+gs2, (+f, (s3, (_, (+bank, (+us, (+pc, (+kc, (+re, (+xs, (si, (bl, (rh, (+up, (+left, (+b2, (+ts2, ((+o, ec), _)))))))))))))))))))) = h
  (k, (m, (up, (left, (o, (bank, (pc, (f, (us, (kc, (re, (xs, (steps(k, ev, vs, v, b, ts, gs, Lv.Vars(T.Kept{Bool.pick(U32, up, 1, 0), left, pc, U32.from_nat(Fr.Fp(1n, I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n, I.Env.top(ev), bank)), 1, I.Env.two(ev), 4294967295, m}, o), m, b2, ts2, gs2, hx, ec), (s3, (si, (bl, rh))))))))))))))))

def trap.walk(r: Md.Rest, +j: Nat, +ev: I.Env, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Rounds(), +gs: Grants(), +ws: Hw.Vs(), +w: Mm.Buffers, +b2: Nat, +pl: {Md.Shared(I.Env.most(ev)) == False{} : Bool}, hq: {Md.Rest.reqs(r) == I.Env.qs(ev) : Md.Bytes()},
  on: {Sure.Steps(j, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev)) == Md.Cfg.on{ws, w, b2, r} : Md.Cfg}) -> Hw.Walk(j, vs, v, I.Env.most(ev), ws, w):
  match r:
    case Md.Rest{+t2, +g2, +x2, +q2}:
      +c : Md.Cfg = Md.Cfg.on{ws, w, b2, Md.Rest{t2, g2, x2, q2}}
      Hw.walk.to(j, I.Env.most(ev), c, {==}, ws, w, {==}, {==}, vs, v, b, ts, gs, I.Env.qs(ev), May.free(j, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)), I.Env.most(ev), pl, c, {==}, on), hq)

def ends.trap(+ev: I.Env, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Rounds(), +gs: Grants(), +hx: {I.Env.xs(ev) == Nil{} : Md.Bytes()}, h: Wk.Failed(ev, Begin(ev, vs, v, b, ts, gs))) -> Sigma<&2, &2, Nat, k => Fails(k, vs, v, b, ts, gs, ev)>:
  (+k, ((+j, (+ws, (+w, (+b2, (+r, (+ek, (+hq, +on))))))), +fin)) = h
  +c0 = Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev))
  +most = I.Env.most(ev)
  +stop : Md.Cfg = Md.Cfg.end{Oc.Outcome.no_result{}}
  +last = {(%on : {Sure.Step(_, most) == stop : Md.Cfg}; (%Sp.steps.succ(j, c0, most) : {_ == stop : Md.Cfg}; (%ek : {Sure.Steps(_, c0, most) == stop : Md.Cfg}; fin))) : {Sure.Step(Md.Cfg.on{ws, w, b2, r}, most) == stop : Md.Cfg}}
  (j, (ws, (w, (b2, (r, ((on, last), asked.only(most, K.P2(Hw.Walk(j, vs, v, most, ws, w), {Md.Step(Md.Cfg.on{ws, w, b2, r}, most) == stop : Md.Cfg}),
    +pl => (trap.walk(r, j, ev, vs, v, b, ts, gs, ws, w, b2, pl, hq, on), May.free(1n, Md.Cfg.on{ws, w, b2, r}, most, pl, stop, {==}, last)))))))))

def ends(a: Wk.Aim, +ev: I.Env, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Rounds(), +gs: Grants(), +hx: {I.Env.xs(ev) == Nil{} : Md.Bytes()}, h: Wk.Got(a, ev, Begin(ev, vs, v, b, ts, gs))) -> Ends(a, vs, v, b, ts, gs, ev):
  match a:
    case Wk.Aim.stop{P.Stop{_, +f, +us, Nt.State{+w2, +g2, +p2, _, _}}}:
      ends.stop(f, us, I.St{w2, g2, p2}, ev, vs, v, b, ts, gs, hx, h)
    case Wk.Aim.last{+w, Nt.State{+w2, +g2, +p2, _, _}}:
      ends.last(w, I.St{w2, g2, p2}, ev, vs, v, b, ts, gs, hx, h)
    case Wk.Aim.trap{}:
      ends.trap(ev, vs, v, b, ts, gs, hx, h)

def follows.of(+nf: Nat, +ev: I.Env, +hx: {I.Env.xs(ev) == Nil{} : Md.Bytes()}, +us: List<&2, Nt.Wd>, +c: Nt.Ins, +st: I.St, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Rounds(), +gs: Grants(), h: Wk.Walks(nf, c, us, st, ev, Begin(ev, vs, v, b, ts, gs))) ->
  Sigma<&2, &1, List<&2, Bool>, oks => Ce.P2T(Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), gs, oks), @+a: Wk.Aim -> Wk.To(a, H.HopRun(nf, c, us, st, ev, oks), I.Env.fs(ev)) -> Ends(a, vs, v, b, ts, gs, ev))>:
  (+oks, (ho, go)) = h
  (oks, (ho, +a => t => ends(a, ev, vs, v, b, ts, gs, hx, go(a)(t))))

# FACT follows: see the top of the file
def follows(+nf: Nat, +ev: I.Env, +hm: {Md.Has.host(I.Env.most(ev)) == Re.Nums.has_host(I.Env.n(ev)) : Bool}, +hx: {I.Env.xs(ev) == Nil{} : Md.Bytes()}, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +c: Nt.Ins, +st: I.St, +vs: Hw.Vs(), +v: Mm.Buffers, +b: Nat, +ts: Rounds(), +gs: Grants(),
  +pe: I.Env.pe(ev, v), +e: {Wk.Code(f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>}, h: H.Comes(f, us, ev, H.Low(), st, v, gs, Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev)))) ->
  Sigma<&2, &1, List<&2, Bool>, oks => Ce.P2T(Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), gs, oks), @+a: Wk.Aim -> Wk.To(a, H.HopRun(nf, c, us, st, ev, oks), I.Env.fs(ev)) -> Ends(a, vs, v, b, ts, gs, ev))>:
  follows.of(nf, ev, hx, us, c, st, vs, v, b, ts, gs, Wk.walk(nf, ev, hm)(f)(us)(c)(st)(Begin(ev, vs, v, b, ts, gs))(pe)(e)(h))
