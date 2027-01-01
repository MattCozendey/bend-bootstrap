import Base
import ./valid.bend as Va
import ../../../shared/outcome.bend as Oc
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Shader/proofs/lane.bend as L
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Sure
import ../../Code/impl.bend as Cd
import ./step.bend as Sp
import ./contracts.bend as Ic
import ./rel.bend as Re
import ./block.bend as Bl
import ./ruled_host_step.bend as Hsq
import ./cells.bend as Ce
import ./grow.bend as Gw
import ./ruled_control.bend as Ctq
import ./session.bend as Ss
import ./ins_step.bend as Is
import ./lead.bend as Ld
import ./ruled_lead.bend as Ldq
import ./layout.bend as Ly
import ../../../../Shared/proofs/nums.bend as Nu
import ./ins.bend as I
import ./ruled_ins.bend as Iq
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hoc
import ./ins_hop.bend as H
import ./ruled_ins_hop.bend as Hq
import ./ruled_mark.bend as Mkq
import ../../Build/proofs/lanes_mark_bound.bend as Bd
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ../../../../Compiler/Native/proofs/checked_at.bend as Cat
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ./ins_walk.bend as Own
import ./ruled_keep.bend as Kq

# The lemmas of ./ins_walk.bend for steps that keep the rule ru (../../Machine/proofs/host/rule.bend). Marked calls may be among the steps.

# the program is in the memory, no cell of it is half moved, and the rule asks about the marks
def Fit(+nr: Ck.Rule, +ev: I.Env, +m: Mm.Buffers) -> Data:
  K.P2(I.Env.pe(ev, m), K.P2(Kq.Done(m), Iq.Ask(nr, I.Env.fs(ev))))

def fit.pe(+nr: Ck.Rule, +ev: I.Env, +m: Mm.Buffers, h: Fit(nr, ev, m)) -> I.Env.pe(ev, m):
  (a, _) = h
  a

def fit.done(+nr: Ck.Rule, +ev: I.Env, +m: Mm.Buffers, h: Fit(nr, ev, m)) -> Kq.Done(m):
  (_, (a, _)) = h
  a

def fit.ask(+nr: Ck.Rule, +ev: I.Env, +m: Mm.Buffers, h: Fit(nr, ev, m)) -> Iq.Ask(nr, I.Env.fs(ev)):
  (_, (_, a)) = h
  a

def fit.on(+nr: Ck.Rule, +ev: I.Env, +m: Mm.Buffers, +m2: Mm.Buffers, +s3: Kq.Same3(m, m2), h: Fit(nr, ev, m)) -> Fit(nr, ev, m2):
  (pe, (dn, as)) = h
  (Ss.prog_env.same3(I.Env.c(ev), I.Env.ds(ev), I.Env.top(ev), I.Env.ps(ev), I.Env.ls(ev), I.Env.ms(ev), m, m2, Kq.code(m, m2, s3), pe), (Kq.done(m, m2, s3, dn), as))

# a function that the walk finds has no mark
def plain.at(+nr: Ck.Rule, b: Bool, +fs: P.Fs(), +f: Nt.Fn, +d: Nt.Fun, e: {Ck.Marked(nr, f) == b : Bool}, h: {Bool.pick(Maybe<&2, Nt.Fun>, b, None{}, Nt.Fun.find(fs, f)) == Some{d} : Maybe<&2, Nt.Fun>}) -> {Ck.Marked(nr, f) == False{} : Bool}:
  match b:
    case True{}:
      K.none.some(Nt.Fun, {Ck.Marked(nr, f) == False{} : Bool}, d, h)
    case False{}:
      e

def plain(+nr: Ck.Rule, +fs: P.Fs(), +f: Nt.Fn, +d: Nt.Fun, as: Iq.Ask(nr, fs), h: {Ck.Plain.find(nr, fs, f) == Some{d} : Maybe<&2, Nt.Fun>}) -> {Ly.Fn.is_bulk(f) == False{} : Bool}:
  Equal.trans(Bool, Ly.Fn.is_bulk(f), Ck.Marked(nr, f), False{}, Equal.sym(Bool, Ck.Marked(nr, f), Ly.Fn.is_bulk(f), Iq.marked.is(nr, f, Iq.ask.mark(nr, fs, as))), plain.at(nr, Ck.Marked(nr, f), fs, f, d, {==}, h))

def Reached(+nr: Ck.Rule, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +ev: I.Env, +st: I.St, +mc: I.Mch) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Maybe<&2, Nat>>, gs2 =>
    K.P2(L.Le(1n, k), K.P2(Kq.Same3(I.Mch.m(mc), m2), K.P2(Gw.GrantsKept(I.Mch.gs(mc), gs2), H.Comes(f, us, ev, H.Low(), st, m2, gs2, Sure.Steps(Iq.Host(nr), k, I.Mch.cfg(mc), I.Env.most(ev))))))>>>

def Finished(+nr: Ck.Rule, +w: Nt.Wd, +ev: I.Env, +st: I.St, +mc: I.Mch) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Maybe<&2, Nat>>, gs2 => Sigma<&2, &2, Nt.Fn, f =>
    K.P2(Kq.Same3(I.Mch.m(mc), m2), K.P2(Gw.GrantsKept(I.Mch.gs(mc), gs2), Hq.Before(nr, w, I.Env.at(ev, f), H.Low(), st, m2, gs2, Sure.Steps(Iq.Host(nr), k, I.Mch.cfg(mc), I.Env.most(ev)))))>>>>

def Failed(+nr: Ck.Rule, +ev: I.Env, +mc: I.Mch) -> Data:
  Sigma<&2, &2, Nat, k => Hsq.Stop(Iq.Host(nr), I.Mch.cfg(mc), k, Oc.Outcome.no_result{}, I.Env.qs(ev), I.Env.most(ev))>

def To(+nr: Ck.Rule, a: Own.Aim, +r: Nt.Res, +fs: P.Fs()) -> Data:
  match a:
    case Own.Aim.stop{+g}:
      Hoc.Goes(nr, r, fs, g)
    case Own.Aim.last{+w, +s}:
      {Hoc.Last(nr, r, fs) == Nt.Res.ret{w, s} : Nt.Res}
    case Own.Aim.trap{}:
      {Hoc.Last(nr, r, fs) == Nt.Res.trap{} : Nt.Res}

def Got(+nr: Ck.Rule, a: Own.Aim, +ev: I.Env, +mc: I.Mch) -> Data:
  match a:
    case Own.Aim.stop{P.Stop{_, +f, +us, Nt.State{+w2, +g2, +p2, _, _}}}:
      Reached(nr, f, us, ev, I.St{w2, g2, p2}, mc)
    case Own.Aim.last{+w, Nt.State{+w2, +g2, +p2, _, _}}:
      Finished(nr, w, ev, I.St{w2, g2, p2}, mc)
    case Own.Aim.trap{}:
      Failed(nr, ev, mc)

def Walks(+nr: Ck.Rule, +nf: Nat, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +mc: I.Mch) -> Type:
  Sigma<&2, &1, List<&2, Bool>, oks => Ce.P2T(Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), I.Mch.gs(mc), oks), @+a: Own.Aim -> To(nr, a, Hq.HopRun(nr, nf, b, us, st, ev, oks), I.Env.fs(ev)) -> Got(nr, a, ev, mc))>

def to.wrong(+nr: Ck.Rule, a: Own.Aim, +fs: P.Fs(), -G: Type, h: To(nr, a, Nt.Res.wrong{}, fs)) -> G:
  match a:
    case Own.Aim.stop{+g}:
      Empty.absurd(G, h)
    case Own.Aim.last{+w, +s}:
      Own.ends.not(G, Nt.Res.wrong{}, Nt.Res.ret{w, s}, h, {==}, {==})
    case Own.Aim.trap{}:
      Own.ends.not(G, Nt.Res.wrong{}, Nt.Res.trap{}, h, {==}, {==})

def to.more(+nr: Ck.Rule, a: Own.Aim, +fs: P.Fs(), -G: Type, h: To(nr, a, Nt.Res.more{}, fs)) -> G:
  match a:
    case Own.Aim.stop{+g}:
      Empty.absurd(G, h)
    case Own.Aim.last{+w, +s}:
      Own.ends.not(G, Nt.Res.more{}, Nt.Res.ret{w, s}, h, {==}, {==})
    case Own.Aim.trap{}:
      Own.ends.not(G, Nt.Res.more{}, Nt.Res.trap{}, h, {==}, {==})

def to.trap(+nr: Ck.Rule, a: Own.Aim, +fs: P.Fs(), +ev: I.Env, +mc: I.Mch, h: To(nr, a, Nt.Res.trap{}, fs), f: Failed(nr, ev, mc)) -> Got(nr, a, ev, mc):
  match a:
    case Own.Aim.stop{+g}:
      Empty.absurd(Got(nr, Own.Aim.stop{g}, ev, mc), h)
    case Own.Aim.last{+w, +s}:
      K.ft(Got(nr, Own.Aim.last{w, s}, ev, mc), Equal.cong(Nt.Res, Bool, x => Own.Res.is_ret(x), Nt.Res.ret{w, s}, Nt.Res.trap{}, Equal.sym(Nt.Res, Nt.Res.trap{}, Nt.Res.ret{w, s}, h)))
    case Own.Aim.trap{}:
      f

def to.done(+nr: Ck.Rule, a: Own.Aim, +fs: P.Fs(), +w: Nt.Wd, +st: I.St, +ev: I.Env, +mc: I.Mch, +oks: List<&2, Bool>, +us: List<&2, Nt.Wd>, h: To(nr, a, Nt.Res.ret{Nt.Wd.flat{Con{w, us}, 0n}, I.St.nt(st, ev, oks)}, fs), f: Finished(nr, w, ev, I.St{I.St.ws(st), I.St.gs_r(st), I.St.pg(st)}, mc)) -> Got(nr, a, ev, mc):
  match a:
    case Own.Aim.stop{+g}:
      Empty.absurd(Got(nr, Own.Aim.stop{g}, ev, mc), h)
    case Own.Aim.last{+v, +s}:
      +e = {h : {Nt.Res.ret{w, I.St.nt(st, ev, oks)} == Nt.Res.ret{v, s} : Nt.Res}}
      %Equal.cong(Nt.Res, Nt.Wd, x => Own.Res.word(x), Nt.Res.ret{w, I.St.nt(st, ev, oks)}, Nt.Res.ret{v, s}, e) : Got(nr, Own.Aim.last{_, s}, ev, mc)
      %Equal.cong(Nt.Res, Nt.State, x => Own.Res.state(x), Nt.Res.ret{w, I.St.nt(st, ev, oks)}, Nt.Res.ret{v, s}, e) : Got(nr, Own.Aim.last{w, _}, ev, mc)
      f
    case Own.Aim.trap{}:
      K.ft(Failed(nr, ev, mc), Equal.cong(Nt.Res, Bool, x => Own.Res.is_ret(x), Nt.Res.ret{w, I.St.nt(st, ev, oks)}, Nt.Res.trap{}, h))

def add(+nr: Ck.Rule, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +k2: Nat) -> {Sure.Steps(Iq.Host(nr), Nat.add(k, k2), I.Mch.cfg(mc), I.Env.most(ev)) == Sure.Steps(Iq.Host(nr), k2, I.Mch.cfg(Iq.Mch.step(nr, mc, ev, k, m2, gs2)), I.Env.most(ev)) : Md.Cfg}:
  Hsq.steps.add(Iq.Host(nr), k, k2, I.Mch.cfg(mc), I.Env.most(ev))

def reached.after(+nr: Ck.Rule, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +ev: I.Env, +st: I.St, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +s3: Kq.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2), h: Reached(nr, f, us, ev, st, Iq.Mch.step(nr, mc, ev, k, m2, gs2))) -> Reached(nr, f, us, ev, st, mc):
  (+k2, (+m3, (+gs3, (+hk, (+s4, (+hg2, c)))))) = h
  (Nat.add(k, k2), (m3, (gs3, (Li.le([k, k2], [Li.Two{Li.E.k{1n}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (hk, Unit{}), {==}), (Kq.then(I.Mch.m(mc), m2, m3, s4, s3), (Ss.grants.kept.trans(I.Mch.gs(mc), gs2, gs3, hg, hg2),
    (%Equal.sym(Md.Cfg, Sure.Steps(Iq.Host(nr), Nat.add(k, k2), I.Mch.cfg(mc), I.Env.most(ev)), Sure.Steps(Iq.Host(nr), k2, I.Mch.cfg(Iq.Mch.step(nr, mc, ev, k, m2, gs2)), I.Env.most(ev)), add(nr, ev, mc, k, m2, gs2, k2)) : H.Comes(f, us, ev, H.Low(), st, m3, gs3, _); c)))))))

def finished.after(+nr: Ck.Rule, +w: Nt.Wd, +ev: I.Env, +st: I.St, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +s3: Kq.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2), h: Finished(nr, w, ev, st, Iq.Mch.step(nr, mc, ev, k, m2, gs2))) -> Finished(nr, w, ev, st, mc):
  (+k2, (+m3, (+gs3, (+f, (+s4, (+hg2, c)))))) = h
  (Nat.add(k, k2), (m3, (gs3, (f, (Kq.then(I.Mch.m(mc), m2, m3, s4, s3), (Ss.grants.kept.trans(I.Mch.gs(mc), gs2, gs3, hg, hg2),
    (%Equal.sym(Md.Cfg, Sure.Steps(Iq.Host(nr), Nat.add(k, k2), I.Mch.cfg(mc), I.Env.most(ev)), Sure.Steps(Iq.Host(nr), k2, I.Mch.cfg(Iq.Mch.step(nr, mc, ev, k, m2, gs2)), I.Env.most(ev)), add(nr, ev, mc, k, m2, gs2, k2)) : Hq.Before(nr, w, I.Env.at(ev, f), H.Low(), st, m3, gs3, _); c)))))))

def failed.after(+nr: Ck.Rule, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, h: Failed(nr, ev, Iq.Mch.step(nr, mc, ev, k, m2, gs2))) -> Failed(nr, ev, mc):
  (+k2, s) = h
  (Nat.add(k, k2), Hsq.stop.after(Iq.Host(nr), k, k2, I.Mch.cfg(mc), Oc.Outcome.no_result{}, I.Env.qs(ev), I.Env.most(ev), s))

def got.after(+nr: Ck.Rule, a: Own.Aim, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +s3: Kq.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2), h: Got(nr, a, ev, Iq.Mch.step(nr, mc, ev, k, m2, gs2))) -> Got(nr, a, ev, mc):
  match a:
    case Own.Aim.stop{P.Stop{_, +f, +us, Nt.State{+w2, +g2, +p2, _, _}}}:
      reached.after(nr, f, us, ev, I.St{w2, g2, p2}, mc, k, m2, gs2, s3, hg, h)
    case Own.Aim.last{+w, Nt.State{+w2, +g2, +p2, _, _}}:
      finished.after(nr, w, ev, I.St{w2, g2, p2}, mc, k, m2, gs2, s3, hg, h)
    case Own.Aim.trap{}:
      failed.after(nr, ev, mc, k, m2, gs2, h)

def Done(+nr: Ck.Rule, w: Nt.Wd, +ev: I.Env, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg) -> Data:
  Sigma<&2, &2, Nt.Wd, v => Sigma<&2, &2, List<&2, Nt.Wd>, us => K.P2({Nt.Wd.flat{Con{v, us}, 0n} == w : Nt.Wd}, Hq.Before(nr, v, ev, H.Low(), st, m, gs, c))>>

def Where(+nr: Ck.Rule, w: Nt.Wd, +ev: I.Env, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg) -> Data:
  Either<&2, &2, Done(nr, w, ev, st, m, gs, c), Own.Next(w, ev, st, m, gs, c)>

def ends.word(+nr: Ck.Rule, +us: List<&2, Nt.Wd>, +ev: I.Env, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg, h: Hq.There.word(nr, us, ev, H.Low(), st, m, gs, c)) -> Where(nr, Nt.Wd.flat{us, 0n}, ev, st, m, gs, c):
  match us h:
    case Con{+v, +vs} b:
      Inl{(v, (vs, ({==}, b)))}
    case Nil{} e:
      Empty.absurd(Where(nr, Nt.Wd.flat{Nil{}, 0n}, ev, st, m, gs, c), e)

def ends.fun(+nr: Ck.Rule, v: Nt.Wd, +vs: List<&2, Nt.Wd>, +p: Nat, +ev: I.Env, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg, h: H.There.fun(Con{v, vs}, ev, H.Low(), st, m, gs, c)) -> Where(nr, Nt.Wd.flat{Con{v, vs}, 1n+p}, ev, st, m, gs, c):
  match v h:
    case Nt.Wd.fun{+f} b:
      Inr{(f, (vs, (p, ({==}, b))))}
    case Nt.Wd.ptr{+a0, +a1, +a2, +a3} e:
      Empty.absurd(Where(nr, Nt.Wd.flat{Con{Nt.Wd.ptr{a0, a1, a2, a3}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.ctor{+a0} e:
      Empty.absurd(Where(nr, Nt.Wd.flat{Con{Nt.Wd.ctor{a0}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.odd{+a0} e:
      Empty.absurd(Where(nr, Nt.Wd.flat{Con{Nt.Wd.odd{a0}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.lab{+a0} e:
      Empty.absurd(Where(nr, Nt.Wd.flat{Con{Nt.Wd.lab{a0}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.rfl{} e:
      Empty.absurd(Where(nr, Nt.Wd.flat{Con{Nt.Wd.rfl{}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.opq{} e:
      Empty.absurd(Where(nr, Nt.Wd.flat{Con{Nt.Wd.opq{}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.nil{} e:
      Empty.absurd(Where(nr, Nt.Wd.flat{Con{Nt.Wd.nil{}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.nat{+a0} e:
      Empty.absurd(Where(nr, Nt.Wd.flat{Con{Nt.Wd.nat{a0}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.word{+a0, +a1} e:
      Empty.absurd(Where(nr, Nt.Wd.flat{Con{Nt.Wd.word{a0, a1}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.u32{+a0} e:
      Empty.absurd(Where(nr, Nt.Wd.flat{Con{Nt.Wd.u32{a0}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.exp{+a0} e:
      Empty.absurd(Where(nr, Nt.Wd.flat{Con{Nt.Wd.exp{a0}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.none{} e:
      Empty.absurd(Where(nr, Nt.Wd.flat{Con{Nt.Wd.none{}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.hdr{+a0, +a1} e:
      Empty.absurd(Where(nr, Nt.Wd.flat{Con{Nt.Wd.hdr{a0, a1}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.fwd{+a0} e:
      Empty.absurd(Where(nr, Nt.Wd.flat{Con{Nt.Wd.fwd{a0}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.adr{+a0} e:
      Empty.absurd(Where(nr, Nt.Wd.flat{Con{Nt.Wd.adr{a0}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.num{+a0} e:
      Empty.absurd(Where(nr, Nt.Wd.flat{Con{Nt.Wd.num{a0}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.arr{+a0, +a1, +a2, +a3} e:
      Empty.absurd(Where(nr, Nt.Wd.flat{Con{Nt.Wd.arr{a0, a1, a2, a3}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.flat{+a0, +a1} e:
      Empty.absurd(Where(nr, Nt.Wd.flat{Con{Nt.Wd.flat{a0, a1}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.slot{+a0, +a1} e:
      Empty.absurd(Where(nr, Nt.Wd.flat{Con{Nt.Wd.slot{a0, a1}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.raw{+a0} e:
      Empty.absurd(Where(nr, Nt.Wd.flat{Con{Nt.Wd.raw{a0}, vs}, 1n+p}, ev, st, m, gs, c), e)

def ends.funs(+nr: Ck.Rule, +us: List<&2, Nt.Wd>, +p: Nat, +ev: I.Env, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg, h: H.There.fun(us, ev, H.Low(), st, m, gs, c)) -> Where(nr, Nt.Wd.flat{us, 1n+p}, ev, st, m, gs, c):
  match us h:
    case Con{+v, +vs} b:
      ends.fun(nr, v, vs, p, ev, st, m, gs, c, b)
    case Nil{} e:
      Empty.absurd(Where(nr, Nt.Wd.flat{Nil{}, 1n+p}, ev, st, m, gs, c), e)

def ends.at(+nr: Ck.Rule, n: Nat, +us: List<&2, Nt.Wd>, +ev: I.Env, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg, h: Hq.There.at(nr, n, us, ev, H.Low(), st, m, gs, c)) -> Where(nr, Nt.Wd.flat{us, n}, ev, st, m, gs, c):
  match n:
    case 0n:
      ends.word(nr, us, ev, st, m, gs, c, h)
    case 1n+(+p):
      ends.funs(nr, us, p, ev, st, m, gs, c, h)

def ends.of(+nr: Ck.Rule, w: Nt.Wd, +ev: I.Env, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg, h: Hq.There(nr, w, ev, H.Low(), st, m, gs, c)) -> Where(nr, w, ev, st, m, gs, c):
  match w h:
    case Nt.Wd.flat{+us, +n} b:
      ends.at(nr, n, us, ev, st, m, gs, c, b)
    case Nt.Wd.ptr{+a0, +a1, +a2, +a3} e:
      Empty.absurd(Where(nr, Nt.Wd.ptr{a0, a1, a2, a3}, ev, st, m, gs, c), e)
    case Nt.Wd.ctor{+a0} e:
      Empty.absurd(Where(nr, Nt.Wd.ctor{a0}, ev, st, m, gs, c), e)
    case Nt.Wd.odd{+a0} e:
      Empty.absurd(Where(nr, Nt.Wd.odd{a0}, ev, st, m, gs, c), e)
    case Nt.Wd.lab{+a0} e:
      Empty.absurd(Where(nr, Nt.Wd.lab{a0}, ev, st, m, gs, c), e)
    case Nt.Wd.rfl{} e:
      Empty.absurd(Where(nr, Nt.Wd.rfl{}, ev, st, m, gs, c), e)
    case Nt.Wd.opq{} e:
      Empty.absurd(Where(nr, Nt.Wd.opq{}, ev, st, m, gs, c), e)
    case Nt.Wd.nil{} e:
      Empty.absurd(Where(nr, Nt.Wd.nil{}, ev, st, m, gs, c), e)
    case Nt.Wd.nat{+a0} e:
      Empty.absurd(Where(nr, Nt.Wd.nat{a0}, ev, st, m, gs, c), e)
    case Nt.Wd.word{+a0, +a1} e:
      Empty.absurd(Where(nr, Nt.Wd.word{a0, a1}, ev, st, m, gs, c), e)
    case Nt.Wd.u32{+a0} e:
      Empty.absurd(Where(nr, Nt.Wd.u32{a0}, ev, st, m, gs, c), e)
    case Nt.Wd.fun{+a0} e:
      Empty.absurd(Where(nr, Nt.Wd.fun{a0}, ev, st, m, gs, c), e)
    case Nt.Wd.exp{+a0} e:
      Empty.absurd(Where(nr, Nt.Wd.exp{a0}, ev, st, m, gs, c), e)
    case Nt.Wd.none{} e:
      Empty.absurd(Where(nr, Nt.Wd.none{}, ev, st, m, gs, c), e)
    case Nt.Wd.hdr{+a0, +a1} e:
      Empty.absurd(Where(nr, Nt.Wd.hdr{a0, a1}, ev, st, m, gs, c), e)
    case Nt.Wd.fwd{+a0} e:
      Empty.absurd(Where(nr, Nt.Wd.fwd{a0}, ev, st, m, gs, c), e)
    case Nt.Wd.adr{+a0} e:
      Empty.absurd(Where(nr, Nt.Wd.adr{a0}, ev, st, m, gs, c), e)
    case Nt.Wd.num{+a0} e:
      Empty.absurd(Where(nr, Nt.Wd.num{a0}, ev, st, m, gs, c), e)
    case Nt.Wd.arr{+a0, +a1, +a2, +a3} e:
      Empty.absurd(Where(nr, Nt.Wd.arr{a0, a1, a2, a3}, ev, st, m, gs, c), e)
    case Nt.Wd.slot{+a0, +a1} e:
      Empty.absurd(Where(nr, Nt.Wd.slot{a0, a1}, ev, st, m, gs, c), e)
    case Nt.Wd.raw{+a0} e:
      Empty.absurd(Where(nr, Nt.Wd.raw{a0}, ev, st, m, gs, c), e)

def Code(+nr: Ck.Rule, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +fs: P.Fs()) -> Maybe<&2, Nt.Ins>:
  Nt.Fun.code(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, us))

def Goes(+nr: Ck.Rule, +p: Nat, +ev: I.Env) -> Type:
  @+f: Nt.Fn -> @+us: List<&2, Nt.Wd> -> @+b: Nt.Ins -> @+st: I.St -> @+mc: I.Mch -> Fit(nr, ev, I.Mch.m(mc)) -> {Code(nr, f, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>} ->
    H.Comes(f, us, ev, H.Low(), st, I.Mch.m(mc), I.Mch.gs(mc), I.Mch.cfg(mc)) -> Walks(nr, p, b, us, st, ev, mc)

def Later(+nr: Ck.Rule, +nf: Nat, +ev: I.Env) -> Type:
  @+p: Nat -> {nf == 1n+p : Nat} -> Goes(nr, p, ev)

def tail.stop(+nr: Ck.Rule, hit: Bool, +g: P.Stop, +p: Nat, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st: I.St, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +oks: List<&2, Bool>,
  +s3: Kq.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2), +r: Reached(nr, f, us, ev, I.St{I.St.ws(st), I.St.gs_r(st), I.St.pg(st)}, mc),
  z: P.Pick(hit, {P.Stop{p, f, us, I.St.nt(st, ev, oks)} == g : P.Stop}, Pc.Passes(nr, p, b, us, I.St.nt(st, ev, oks), I.Env.fs(ev), g)),
  sub: To(nr, Own.Aim.stop{g}, Hq.HopRun(nr, p, b, us, st, ev, oks), I.Env.fs(ev)) -> Got(nr, Own.Aim.stop{g}, ev, Iq.Mch.step(nr, mc, ev, k, m2, gs2))) -> Got(nr, Own.Aim.stop{g}, ev, mc):
  match hit:
    case True{}:
      %z : Got(nr, Own.Aim.stop{_}, ev, mc)
      r
    case False{}:
      got.after(nr, Own.Aim.stop{g}, ev, mc, k, m2, gs2, s3, hg, sub(Hoc.comes(nr, p, b, us, I.St.nt(st, ev, oks), I.Env.fs(ev), g, z)))

def tail.in(+nr: Ck.Rule, +g: P.Stop, +p: Nat, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st: I.St, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +oks: List<&2, Bool>,
  +e: {Code(nr, f, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>}, +s3: Kq.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2), +r: Reached(nr, f, us, ev, I.St{I.St.ws(st), I.St.gs_r(st), I.St.pg(st)}, mc),
  h: Hoc.Enter(nr, p, f, us, I.St.nt(st, ev, oks), I.Env.fs(ev), g), sub: To(nr, Own.Aim.stop{g}, Hq.HopRun(nr, p, b, us, st, ev, oks), I.Env.fs(ev)) -> Got(nr, Own.Aim.stop{g}, ev, Iq.Mch.step(nr, mc, ev, k, m2, gs2))) -> Got(nr, Own.Aim.stop{g}, ev, mc):
  (+b2, (e2, (+hit, z))) = h
  +eb = K.some.inj(Nt.Ins, b2, b, Equal.trans(Maybe<&2, Nt.Ins>, Some{b2}, Code(nr, f, us, I.Env.fs(ev)), Some{b}, Equal.sym(Maybe<&2, Nt.Ins>, Code(nr, f, us, I.Env.fs(ev)), Some{b2}, e2), e))
  tail.stop(nr, hit, g, p, f, us, b, st, ev, mc, k, m2, gs2, oks, s3, hg, r, (%eb : P.Pick(hit, {P.Stop{p, f, us, I.St.nt(st, ev, oks)} == g : P.Stop}, Pc.Passes(nr, p, _, us, I.St.nt(st, ev, oks), I.Env.fs(ev), g)); z), sub)

def whole(+nr: Ck.Rule, +p: Nat, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +s: Nt.State, +fs: P.Fs(), +x: Nt.Res, +e: {Code(nr, f, us, fs) == Some{b} : Maybe<&2, Nt.Ins>}, h: {Pc.Fn.run(nr, p, f, us, s, fs) == x : Nt.Res}) -> {Hoc.Last(nr, Hoc.run(nr, p, b, us, s, fs), fs) == x : Nt.Res}:
  Equal.trans(Nt.Res, Hoc.Last(nr, Hoc.run(nr, p, b, us, s, fs), fs), Ck.Ins.run(nr, p, b, us, s, fs), x, Equal.sym(Nt.Res, Ck.Ins.run(nr, p, b, us, s, fs), Hoc.Last(nr, Hoc.run(nr, p, b, us, s, fs), fs), Hoc.last(nr, p, b, us, s, fs)),
    (%e : {Nt.Res.code(_, c => Ck.Ins.run(nr, p, c, us, s, fs)) == x : Nt.Res}; h))

def tail(+nr: Ck.Rule, a: Own.Aim, +p: Nat, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st: I.St, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +oks: List<&2, Bool>,
  +e: {Code(nr, f, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>}, +s3: Kq.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2), +r: Reached(nr, f, us, ev, I.St{I.St.ws(st), I.St.gs_r(st), I.St.pg(st)}, mc),
  h: To(nr, a, Ho.tail(p, f, us, I.St.nt(st, ev, oks)), I.Env.fs(ev)), sub: To(nr, a, Hq.HopRun(nr, p, b, us, st, ev, oks), I.Env.fs(ev)) -> Got(nr, a, ev, Iq.Mch.step(nr, mc, ev, k, m2, gs2))) -> Got(nr, a, ev, mc):
  match a:
    case Own.Aim.stop{+g}:
      tail.in(nr, g, p, f, us, b, st, ev, mc, k, m2, gs2, oks, e, s3, hg, r, h, sub)
    case Own.Aim.last{+w, +s}:
      got.after(nr, Own.Aim.last{w, s}, ev, mc, k, m2, gs2, s3, hg, sub(whole(nr, p, f, us, b, I.St.nt(st, ev, oks), I.Env.fs(ev), Nt.Res.ret{w, s}, e, h)))
    case Own.Aim.trap{}:
      got.after(nr, Own.Aim.trap{}, ev, mc, k, m2, gs2, s3, hg, sub(whole(nr, p, f, us, b, I.St.nt(st, ev, oks), I.Env.fs(ev), Nt.Res.trap{}, e, h)))

def tail.none(+nr: Ck.Rule, a: Own.Aim, +p: Nat, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +s: Nt.State, +fs: P.Fs(), +e: {Code(nr, f, us, fs) == None{} : Maybe<&2, Nt.Ins>}, -G: Type, h: To(nr, a, Ho.tail(p, f, us, s), fs)) -> G:
  match a:
    case Own.Aim.stop{+g}:
      (+b, (e2, _)) = h
      K.none.some(Nt.Ins, G, b, Equal.trans(Maybe<&2, Nt.Ins>, None{}, Code(nr, f, us, fs), Some{b}, Equal.sym(Maybe<&2, Nt.Ins>, Code(nr, f, us, fs), None{}, e), e2))
    case Own.Aim.last{+w, +x}:
      Own.ends.not(G, Nt.Res.wrong{}, Nt.Res.ret{w, x}, (%e : {Nt.Res.code(_, c => Ck.Ins.run(nr, p, c, us, s, fs)) == Nt.Res.ret{w, x} : Nt.Res}; h), {==}, {==})
    case Own.Aim.trap{}:
      Own.ends.not(G, Nt.Res.wrong{}, Nt.Res.trap{}, (%e : {Nt.Res.code(_, c => Ck.Ins.run(nr, p, c, us, s, fs)) == Nt.Res.trap{} : Nt.Res}; h), {==}, {==})

def To.cong(+nr: Ck.Rule, +a: Own.Aim, +fs: P.Fs(), -x: Nt.Res, -y: Nt.Res, e: {x == y : Nt.Res}, h: To(nr, a, x, fs)) -> To(nr, a, y, fs):
  %e : To(nr, a, _, fs)
  h

def reached.eta(+nr: Ck.Rule, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +ev: I.Env, +st: I.St, +mc: I.Mch, r: Reached(nr, f, us, ev, st, mc)) -> Reached(nr, f, us, ev, I.St{I.St.ws(st), I.St.gs_r(st), I.St.pg(st)}, mc):
  %I.st.eta(st) : Reached(nr, f, us, ev, _, mc)
  r

def walk.join(+nr: Ck.Rule, +nf: Nat, +p: Nat, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st2: I.St, +b0: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +oks1: List<&2, Bool>,
  +e: {Code(nr, f, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>}, +ho: Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), I.Mch.gs(mc), oks1), +s3: Kq.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2),
  +r: Reached(nr, f, us, ev, st2, mc),
  er: @+tl: List<&2, Bool> -> {Hq.HopRun(nr, nf, b0, vs, st, ev, List.append(&2, Bool, oks1, tl)) == Ho.tail(p, f, us, I.St.nt(st2, ev, tl)) : Nt.Res}, sub: Walks(nr, p, b, us, st2, ev, Iq.Mch.step(nr, mc, ev, k, m2, gs2))) -> Walks(nr, nf, b0, vs, st, ev, mc):
  (+oks2, (ho2, go)) = sub
  (List.append(&2, Bool, oks1, oks2), (I.open_all.app(I.Env.most(ev), I.Mch.gs(mc), gs2, oks1, oks2, hg, ho, ho2), +a => h =>
    tail(nr, a, p, f, us, b, st2, ev, mc, k, m2, gs2, oks2, e, s3, hg, reached.eta(nr, f, us, ev, st2, mc, r),
      To.cong(nr, a, I.Env.fs(ev), Hq.HopRun(nr, nf, b0, vs, st, ev, List.append(&2, Bool, oks1, oks2)), Ho.tail(p, f, us, I.St.nt(st2, ev, oks2)), er(oks2), h), go(a))))

def walk.next(+nr: Ck.Rule, co: Maybe<&2, Nt.Ins>, +nf: Nat, +p: Nat, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +st2: I.St, +b0: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +oks1: List<&2, Bool>,
  +e: {Code(nr, f, us, I.Env.fs(ev)) == co : Maybe<&2, Nt.Ins>}, +en: {nf == 1n+p : Nat}, +pe: Fit(nr, ev, I.Mch.m(mc)), +ho: Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), I.Mch.gs(mc), oks1), +s3: Kq.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2), +sp: L.Le(nf, Nat.add(k, p)),
  +c: H.Comes(f, us, ev, H.Low(), st2, m2, gs2, Sure.Steps(Iq.Host(nr), k, I.Mch.cfg(mc), I.Env.most(ev))),
  er: @+tl: List<&2, Bool> -> {Hq.HopRun(nr, nf, b0, vs, st, ev, List.append(&2, Bool, oks1, tl)) == Ho.tail(p, f, us, I.St.nt(st2, ev, tl)) : Nt.Res}, ih: Later(nr, nf, ev)) -> Walks(nr, nf, b0, vs, st, ev, mc):
  match co:
    case None{}:
      (oks1, (ho, +a => h => tail.none(nr, a, p, f, us, I.St.nt(st2, ev, Nil{}), I.Env.fs(ev), e, Got(nr, a, ev, mc),
        To.cong(nr, a, I.Env.fs(ev), Hq.HopRun(nr, nf, b0, vs, st, ev, List.append(&2, Bool, oks1, Nil{})), Ho.tail(p, f, us, I.St.nt(st2, ev, Nil{})), er(Nil{}),
          (%Equal.sym(List<&2, Bool>, List.append(&2, Bool, oks1, Nil{}), oks1, K.app.nil(Bool, oks1)) : To(nr, a, Hq.HopRun(nr, nf, b0, vs, st, ev, _), I.Env.fs(ev)); h)))))
    case Some{+b}:
      walk.join(nr, nf, p, f, us, b, st2, b0, vs, st, ev, mc, k, m2, gs2, oks1, e, ho, s3, hg,
        (k, (m2, (gs2, (Own.steps.one(nf, k, p, en, sp), (s3, (hg, c)))))), er,
        ih(p)(en)(f)(us)(b)(st2)(Iq.Mch.step(nr, mc, ev, k, m2, gs2))(fit.on(nr, ev, I.Mch.m(mc), m2, s3, pe))(e)(c))

def walk.tail(+nr: Ck.Rule, +nf: Nat, +p: Nat, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +st2: I.St, +b0: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +oks1: List<&2, Bool>,
  sp: K.P2({nf == 1n+p : Nat}, L.Le(nf, Nat.add(k, p))), +pe: Fit(nr, ev, I.Mch.m(mc)), +ho: Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), I.Mch.gs(mc), oks1), +s3: Kq.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2),
  +c: H.Comes(f, us, ev, H.Low(), st2, m2, gs2, Sure.Steps(Iq.Host(nr), k, I.Mch.cfg(mc), I.Env.most(ev))),
  er: @+tl: List<&2, Bool> -> {Hq.HopRun(nr, nf, b0, vs, st, ev, List.append(&2, Bool, oks1, tl)) == Ho.tail(p, f, us, I.St.nt(st2, ev, tl)) : Nt.Res}, ih: Later(nr, nf, ev)) -> Walks(nr, nf, b0, vs, st, ev, mc):
  (+en, +le) = sp
  walk.next(nr, Code(nr, f, us, I.Env.fs(ev)), nf, p, f, us, st2, b0, vs, st, ev, mc, k, m2, gs2, oks1, {==}, en, pe, ho, s3, hg, le, c, er, ih)

def walk.end(+nr: Ck.Rule, +nf: Nat, +f0: Nt.Fn, +b0: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +mc: I.Mch, +ws2: List<&2, Nt.Wd>, +gs_r2: List<&2, Nt.Wd>, +pg2: Nat, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +oks: List<&2, Bool>, +w: Nt.Wd,
  +pe: Fit(nr, ev, I.Mch.m(mc)), +ho: Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), I.Mch.gs(mc), oks), +s3: Kq.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2), sp: H.Spent(w, nf, k), wh: Where(nr, w, I.Env.at(ev, f0), I.St{ws2, gs_r2, pg2}, m2, gs2, Sure.Steps(Iq.Host(nr), k, I.Mch.cfg(mc), I.Env.most(ev))),
  er: @+tl: List<&2, Bool> -> {Hq.HopRun(nr, nf, b0, vs, st, ev, List.append(&2, Bool, oks, tl)) == Nt.Res.ret{w, Nt.State{ws2, gs_r2, pg2, Md.Max(I.Env.most(ev)), tl}} : Nt.Res}, ih: Later(nr, nf, ev)) -> Walks(nr, nf, b0, vs, st, ev, mc):
  match wh:
    case Inl{Tuple{+v, Tuple{+us, Tuple{+ew, bf}}}}:
      (oks, (ho, +a => h => to.done(nr, a, I.Env.fs(ev), v, I.St{ws2, gs_r2, pg2}, ev, mc, Nil{}, us,
        To.cong(nr, a, I.Env.fs(ev), Hq.HopRun(nr, nf, b0, vs, st, ev, List.append(&2, Bool, oks, Nil{})), Nt.Res.ret{Nt.Wd.flat{Con{v, us}, 0n}, Nt.State{ws2, gs_r2, pg2, Md.Max(I.Env.most(ev)), Nil{}}},
          (%Equal.sym(Nt.Wd, Nt.Wd.flat{Con{v, us}, 0n}, w, ew) : {Hq.HopRun(nr, nf, b0, vs, st, ev, List.append(&2, Bool, oks, Nil{})) == Nt.Res.ret{_, Nt.State{ws2, gs_r2, pg2, Md.Max(I.Env.most(ev)), Nil{}}} : Nt.Res}; er(Nil{})),
          (%Equal.sym(List<&2, Bool>, List.append(&2, Bool, oks, Nil{}), oks, K.app.nil(Bool, oks)) : To(nr, a, Hq.HopRun(nr, nf, b0, vs, st, ev, _), I.Env.fs(ev)); h)),
        (k, (m2, (gs2, (f0, (s3, (hg, bf)))))))))
    case Inr{Tuple{+f, Tuple{+us, Tuple{+p, Tuple{+ew, +cm}}}}}:
      walk.tail(nr, nf, p, f, us, I.St{ws2, gs_r2, pg2}, b0, vs, st, ev, mc, k, m2, gs2, oks, (%Equal.sym(Nt.Wd, Nt.Wd.flat{Con{Nt.Wd.fun{f}, us}, 1n+p}, w, ew) : H.Spent(_, nf, k); sp), pe, ho, s3, hg,
        Own.comes.back(f, us, ev, f0, I.St{ws2, gs_r2, pg2}, m2, gs2, Sure.Steps(Iq.Host(nr), k, I.Mch.cfg(mc), I.Env.most(ev)), cm),
        +tl => (%Equal.sym(Nt.Wd, Nt.Wd.flat{Con{Nt.Wd.fun{f}, us}, 1n+p}, w, ew) : {Hq.HopRun(nr, nf, b0, vs, st, ev, List.append(&2, Bool, oks, tl)) == Nt.Res.ret{_, Nt.State{ws2, gs_r2, pg2, Md.Max(I.Env.most(ev)), tl}} : Nt.Res}; er(tl)), ih)

def walk.done(+nr: Ck.Rule, +bound: Nat, +nf: Nat, +f0: Nt.Fn, +b0: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +mc: I.Mch, +pe: Fit(nr, ev, I.Mch.m(mc)), res: Hq.ExecOut(nr, bound, nf, I.Env.at(ev, f0), H.Low(), b0, vs, st, mc), ih: Later(nr, nf, ev)) -> Walks(nr, nf, b0, vs, st, ev, mc):
  match res:
    case Tuple{+oks, Inl{Tuple{+ho, +ew}}}:
      (oks, (ho, +a => h => to.wrong(nr, a, I.Env.fs(ev), Got(nr, a, ev, mc), To.cong(nr, a, I.Env.fs(ev), Hq.HopRun(nr, nf, b0, vs, st, ev, oks), Nt.Res.wrong{}, ew, h))))
    case Tuple{+oks, Inr{Inl{Tuple{+ho, +em}}}}:
      (oks, (ho, +a => h => to.more(nr, a, I.Env.fs(ev), Got(nr, a, ev, mc), To.cong(nr, a, I.Env.fs(ev), Hq.HopRun(nr, nf, b0, vs, st, ev, oks), Nt.Res.more{}, em, h))))
    case Tuple{+oks, Inr{Inr{Inl{Tuple{+ho, Tuple{+et, Tuple{+k, Tuple{_, +stop}}}}}}}}:
      (oks, (ho, +a => h => to.trap(nr, a, I.Env.fs(ev), ev, mc, To.cong(nr, a, I.Env.fs(ev), Hq.HopRun(nr, nf, b0, vs, st, ev, oks), Nt.Res.trap{}, et, h), (k, stop))))
    case Tuple{+oks, Inr{Inr{Inr{Tuple{+w, Tuple{+ws2, Tuple{+gs_r2, Tuple{+pg2, Tuple{+k, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{_, Tuple{+hg, Tuple{+ho, Tuple{+s3, Tuple{sp, th}}}}}, er}}}}}}}}}}}}:
      walk.end(nr, nf, f0, b0, vs, st, ev, mc, ws2, gs_r2, pg2, k, m2, gs2, oks, w, pe, ho, s3, hg, sp, ends.of(nr, w, I.Env.at(ev, f0), I.St{ws2, gs_r2, pg2}, m2, gs2, Sure.Steps(Iq.Host(nr), k, I.Mch.cfg(mc), I.Env.most(ev)), th), er, ih)

def Led(+nr: Ck.Rule, +us: List<&2, Nt.Wd>, +bank: Bool, +st: I.St, +ev: I.Env, +mc: I.Mch, +to: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => K.P2(Kq.Same3(I.Mch.m(mc), m2), K.P2(H.SI(ev, H.Low(), bank, us, st, m2), H.AtF(ev, H.Low(), bank, Iq.Mch.step(nr, mc, ev, k, m2, I.Mch.gs(mc)), U32.add(to, 1))))>>

def led.go(+nr: Ck.Rule, +d: U32, +us: List<&2, Nt.Wd>, +bank: Bool, +st: I.St, +ev: I.Env, +mc: I.Mch, +at0: U32, +si: H.SI(ev, H.Low(), bank, us, st, I.Mch.m(mc)),
  h: Ldq.GoKeep(Iq.Host(nr), I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), Nt.State{I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), Nil{}}, us, H.Cal.saved(H.Low()), bank, U32.add(U32.add(at0, 1), d), I.Mch.cfg(mc), I.Mch.m(mc), 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev))) -> Led(nr, us, bank, st, ev, mc, U32.add(at0, d)):
  (+k, (+m2, (_, (_, (+s3, (s125, (hi2, at2))))))) = h
  (k, (m2, (s3, (Is.state_inv.of_same125(I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), us, us, H.Cal.saved(H.Low()), H.Cal.saved(H.Low()), bank, bank, I.Mch.m(mc), m2, I.Env.most(ev), s125, hi2, si),
    (%Ld.swap(at0, d) : H.AtF(ev, H.Low(), bank, Iq.Mch.step(nr, mc, ev, k, m2, I.Mch.gs(mc)), _); at2)))))

def led.on(+nr: Ck.Rule, +d: U32, +us: List<&2, Nt.Wd>, +bank: Bool, +st: I.St, +ev: I.Env, +mc: I.Mch, +at0: U32, +dn: Kq.Done(I.Mch.m(mc)), +hi4: Li.Le(4n, I.Env.top(ev)), +hvs: Li.Le(Nv.Wds.length(us), I.Env.top(ev)), +hf: Ly.Skip(3n, d, I.Mch.m(mc), U32.add(at0, 1)),
  +si: H.SI(ev, H.Low(), bank, us, st, I.Mch.m(mc)), at: H.AtF(ev, H.Low(), bank, mc, U32.add(at0, 1))) -> Led(nr, us, bank, st, ev, mc, U32.add(at0, d)):
  +hi = Ic.state_inv.inv(I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), us, H.Cal.saved(H.Low()), bank, I.Mch.m(mc), I.Env.most(ev), si)
  led.go(nr, d, us, bank, st, ev, mc, at0, si,
    Ldq.step(Iq.Host(nr), 3n, d, I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), Nt.State{I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), Nil{}}, us, H.Cal.saved(H.Low()), bank, I.Mch.cfg(mc), I.Mch.m(mc), U32.add(at0, 1), 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev), hi4,
      Ic.state_inv.gs8(I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), us, H.Cal.saved(H.Low()), bank, I.Mch.m(mc), I.Env.most(ev), si), hvs, {==},
      hi, hf, Ldq.free.front(I.Mch.m(mc), I.Env.two(ev), U32.add(at0, 1), d, hf, Ldq.done.of(I.Env.two(ev), I.Mch.m(mc), I.Env.top(ev), Sp.inv.r4(I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), Nt.State{I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), Nil{}}, us, H.Cal.saved(H.Low()), bank, I.Mch.m(mc), hi), Sp.inv.room(I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), Nt.State{I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), Nil{}}, us, H.Cal.saved(H.Low()), bank, I.Mch.m(mc), hi), dn)), at))

def led(+nr: Ck.Rule, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +bank: Bool, +st: I.St, +ev: I.Env, +mc: I.Mch, +at0: U32, +to: U32, +nb: {Ly.Fn.is_bulk(f) == False{} : Bool}, +dn: Kq.Done(I.Mch.m(mc)), +h4: Li.Le(4n, I.Env.top(ev)), +hvs: Li.Le(Nv.Wds.length(us), I.Env.top(ev)), hl: Ly.Lead(f, I.Mch.m(mc), at0, to),
  +si: H.SI(ev, H.Low(), bank, us, st, I.Mch.m(mc)), +at: H.AtF(ev, H.Low(), bank, mc, U32.add(at0, 1))) -> Led(nr, us, bank, st, ev, mc, to):
  match hl:
    case Inl{e}:
      %Equal.sym(U32, to, at0, e) : Led(nr, us, bank, st, ev, mc, _)
      (0n, (I.Mch.m(mc), (Kq.refl(I.Mch.m(mc)), (si, at))))
    case Inr{Inl{Tuple{_, Tuple{hf, e}}}}:
      %Equal.sym(U32, to, U32.add(at0, 8), e) : Led(nr, us, bank, st, ev, mc, _)
      led.on(nr, 8, us, bank, st, ev, mc, at0, dn, h4, hvs, Ld.front.skip(I.Mch.m(mc), U32.add(at0, 1), hf), si, at)
    case Inr{Inr{Tuple{_, Tuple{_, Tuple{eb, _}}}}}:
      K.ft(Led(nr, us, bank, st, ev, mc, to), Equal.trans(Bool, True{}, Ly.Fn.is_bulk(f), False{}, Equal.sym(Bool, Ly.Fn.is_bulk(f), True{}, eb), nb))

def walks.after(+nr: Ck.Rule, +nf: Nat, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +s3: Kq.Same3(I.Mch.m(mc), m2), h: Walks(nr, nf, b, us, st, ev, Iq.Mch.step(nr, mc, ev, k, m2, I.Mch.gs(mc)))) -> Walks(nr, nf, b, us, st, ev, mc):
  (+oks, (ho, go)) = h
  (oks, (ho, +a => x => got.after(nr, a, ev, mc, k, m2, I.Mch.gs(mc), s3, Own.kept(I.Mch.gs(mc)), go(a)(x))))

def walk.body(+nr: Ck.Rule, +nf: Nat, +ev: I.Env, +hm: {Md.Has.host(I.Env.most(ev)) == Re.Nums.has_host(I.Env.n(ev)) : Bool}, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st: I.St, +mc: I.Mch, +pe: Fit(nr, ev, I.Mch.m(mc)), +ar: Nat, +bank: Bool, +to: U32, +ear: {ar == Nv.Wds.length(us) : Nat},
  +hvi: {Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(I.Env.at(ev, f))), b, ar, I.Env.fs(ev), I.Env.ds(ev), Nt.Fn.depth(f, I.Env.ds(ev))) == True{} : Bool}, +htop: I.BTop(ev, Cd.Ins.code(b, ar, Cd.Out{0, ar, Nil{}})), +hiw: I.Iwo(I.Env.at(ev, f), Cd.Ins.code(b, ar, Cd.Out{0, ar, Nil{}})),
  +hb: I.Blk(I.Env.at(ev, f), Cd.Ins.code(b, ar, Cd.Out{0, ar, Nil{}}), I.Mch.m(mc), U32.add(to, 1), I.ProgBodyKc(b, ar, to)), h: Led(nr, us, bank, st, ev, mc, to), ih: Later(nr, nf, ev)) -> Walks(nr, nf, b, us, st, ev, mc):
  (+k, (+m2, (+s3, (+si, +at)))) = h
  +m = I.Mch.m(mc)
  +mc2 = Iq.Mch.step(nr, mc, ev, k, m2, I.Mch.gs(mc))
  +d = Nt.Fn.depth(f, I.Env.ds(ev))
  +pe2 = fit.on(nr, ev, m, m2, s3, pe)
  +hd : Li.Le(Nat.add(d, 1n), 15n) = Li.le([d], [Li.Two{Li.E.v{0n}, Li.E.k{14n}}], Li.E.a{Li.E.v{0n}, Li.E.k{1n}}, Li.E.k{15n}, (I.fn.depth.le14(f, I.Env.ds(ev)), Unit{}), {==})
  walks.after(nr, nf, b, us, st, ev, mc, k, m2, s3,
    walk.done(nr, Iq.InsBound(Bd.Most(I.Env.fs(ev)), nf, b, I.Env.fs(ev)), nf, f, b, us, st, ev, mc2, pe2,
      Mkq.hop.ins(nr, Bd.Most(I.Env.fs(ev)), nf, b, Cd.Out{0, Nv.Wds.length(us), Nil{}}, I.Env.at(ev, f), K.le.refl(Bd.Most(I.Env.fs(ev))), H.Low(), bank, us, st, mc2, U32.add(to, 1), I.ProgBodyKc(b, Nv.Wds.length(us), to), d,
        (((%Re.host.at(I.Env.ms(ev), f) : {Md.Has.host(I.Env.most(ev)) == _ : Bool}; hm), (Own.pe.in(ev, f, m2, fit.pe(nr, ev, m2, pe2)), hd)), (fit.done(nr, ev, m2, pe2), fit.ask(nr, ev, m2, pe2))), I.prog_body.code_ok(I.Env.at(ev, f), m, m2, f, ar, b, to, us, Kq.code(m, m2, s3), ear, hvi, htop, hiw, hb), Own.si.in(ev, f, bank, us, st, m2, si), at), ih))

def walk.code(+nr: Ck.Rule, +nf: Nat, +ev: I.Env, +hm: {Md.Has.host(I.Env.most(ev)) == Re.Nums.has_host(I.Env.n(ev)) : Bool}, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st: I.St, +mc: I.Mch, +pe: Fit(nr, ev, I.Mch.m(mc)), +f0: Nt.Fn, +ar: Nat,
  +hfind: {Ck.Plain.find(nr, I.Env.fs(ev), f) == Some{Nt.Fun{f0, ar, b}} : Maybe<&2, Nt.Fun>}, +ear: {ar == Nv.Wds.length(us) : Nat}, h: H.Comes(f, us, ev, H.Low(), st, I.Mch.m(mc), I.Mch.gs(mc), I.Mch.cfg(mc)), ih: Later(nr, nf, ev)) -> Walks(nr, nf, b, us, st, ev, mc):
  (+bank, (+at0, (+pl, (+si, +at)))) = h
  +m = I.Mch.m(mc)
  I.with.prog_lead(ev, m, f, f0, ar, b, Walks(nr, nf, b, us, st, ev, mc), I.lookup.prog_env(ev, m, f, f0, ar, b, fit.pe(nr, ev, m, pe), Cat.found(nr, I.Env.fs(ev), f, Nt.Fun{f0, ar, b}, hfind)),
    +at_f => +hpl => +hlt => +hvi => +htop => +hiw => _ => +to => hl => +hb =>
      +eat = I.place.at.unique(I.Env.n(ev), f, at0, at_f, pl, hpl)
      +hvs = I.le2.fst(Nv.Wds.length(us), I.Env.top(ev), Nv.Wds.length(us), Nu.n32768(), I.args.bounds(ev, ar, b, us, ear, hlt, htop))
      walk.body(nr, nf, ev, hm, f, us, b, st, mc, pe, ar, bank, to, ear, hvi, htop, hiw, hb,
        led(nr, f, us, bank, st, ev, mc, at_f, to, plain(nr, I.Env.fs(ev), f, Nt.Fun{f0, ar, b}, fit.ask(nr, ev, m, pe), hfind), fit.done(nr, ev, m, pe), I.prog_env.top4(ev, m, fit.pe(nr, ev, m, pe)), hvs, hl, si, (%eat : H.AtF(ev, H.Low(), bank, mc, U32.add(_, 1)); at)), ih))

def walk.arity(+nr: Ck.Rule, ok: Bool, +nf: Nat, +ev: I.Env, +hm: {Md.Has.host(I.Env.most(ev)) == Re.Nums.has_host(I.Env.n(ev)) : Bool}, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st: I.St, +mc: I.Mch, +pe: Fit(nr, ev, I.Mch.m(mc)), +f0: Nt.Fn, +ar: Nat, +body: Nt.Ins,
  +eok: {Nat.is_eq(ar, Nv.Wds.length(us)) == ok : Bool}, +hfind: {Ck.Plain.find(nr, I.Env.fs(ev), f) == Some{Nt.Fun{f0, ar, body}} : Maybe<&2, Nt.Fun>}, +e: {Nt.Fun.code.if(ok, body) == Some{b} : Maybe<&2, Nt.Ins>},
  h: H.Comes(f, us, ev, H.Low(), st, I.Mch.m(mc), I.Mch.gs(mc), I.Mch.cfg(mc)), ih: Later(nr, nf, ev)) -> Walks(nr, nf, b, us, st, ev, mc):
  match ok:
    case True{}:
      walk.code(nr, nf, ev, hm, f, us, b, st, mc, pe, f0, ar, (%K.some.inj(Nt.Ins, body, b, e) : {Ck.Plain.find(nr, I.Env.fs(ev), f) == Some{Nt.Fun{f0, ar, _}} : Maybe<&2, Nt.Fun>}; hfind), K.eq.nat(ar, Nv.Wds.length(us), eok), h, ih)
    case False{}:
      K.none.some(Nt.Ins, Walks(nr, nf, b, us, st, ev, mc), b, e)

def walk.find(+nr: Ck.Rule, d: Maybe<&2, Nt.Fun>, +nf: Nat, +ev: I.Env, +hm: {Md.Has.host(I.Env.most(ev)) == Re.Nums.has_host(I.Env.n(ev)) : Bool}, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st: I.St, +mc: I.Mch, +pe: Fit(nr, ev, I.Mch.m(mc)),
  +ed: {Ck.Plain.find(nr, I.Env.fs(ev), f) == d : Maybe<&2, Nt.Fun>}, +e: {Nt.Fun.code(d, Nv.Wds.length(us)) == Some{b} : Maybe<&2, Nt.Ins>},
  h: H.Comes(f, us, ev, H.Low(), st, I.Mch.m(mc), I.Mch.gs(mc), I.Mch.cfg(mc)), ih: Later(nr, nf, ev)) -> Walks(nr, nf, b, us, st, ev, mc):
  match d:
    case Some{Nt.Fun{+f0, +ar, +body}}:
      walk.arity(nr, Nat.is_eq(ar, Nv.Wds.length(us)), nf, ev, hm, f, us, b, st, mc, pe, f0, ar, body, {==}, ed, e, h, ih)
    case None{}:
      K.none.some(Nt.Ins, Walks(nr, nf, b, us, st, ev, mc), b, e)

def walk(+nr: Ck.Rule, nf: Nat, +ev: I.Env, +hm: {Md.Has.host(I.Env.most(ev)) == Re.Nums.has_host(I.Env.n(ev)) : Bool}) -> Goes(nr, nf, ev):
  match nf:
    case 0n:
      +f => +us => +b => +st => +mc => +pe => +e => h => walk.find(nr, Ck.Plain.find(nr, I.Env.fs(ev), f), 0n, ev, hm, f, us, b, st, mc, pe, {==}, e, h, +p => en => K.zero.succ(Goes(nr, p, ev), p, en))
    case 1n+(+q):
      +f => +us => +b => +st => +mc => +pe => +e => h => walk.find(nr, Ck.Plain.find(nr, I.Env.fs(ev), f), 1n+q, ev, hm, f, us, b, st, mc, pe, {==}, e, h, +p => en => (%K.succ.inj(q, p, en) : Goes(nr, _, ev); walk(nr, q, ev, hm)))
