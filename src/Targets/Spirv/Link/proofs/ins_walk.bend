# From a call of a lane to any later function
# ===========================================
#
# ./ins_hop.bend goes from a function to the one that it goes on with. FACT walk goes over all of them. A lane is before the first instruction of the function f, with its words (Comes). For the answers of the host there is a list oks, so
# that for the run of Native with oks: when it comes to a function with some words and a memory (Passes of ../../../../Compiler/Native/proofs/passes.bend), then so does the machine, in one step or more (Reached); when it ends with a
# word, then the machine is before the return with this word (Finished); when it is a trap, then the machine says so to the host (Failed). oks is the same for all of these ends, so what the machine did so far stays true of the run.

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

# Ends of a walk
# --------------

type Aim is Data:
  Aim.stop{g: P.Stop}
  Aim.last{w: Nt.Wd, s: Nt.State}
  Aim.trap{}

def Reached(+f: Nt.Fn, +us: List<&2, Nt.Wd>, +ev: I.Env, +st: I.St, +mc: I.Mch) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Maybe<&2, Nat>>, gs2 =>
    K.P2(L.Le(1n, k), K.P2(Bl.Same3(I.Mch.m(mc), m2), K.P2(Gw.GrantsKept(I.Mch.gs(mc), gs2), H.Comes(f, us, ev, H.Low(), st, m2, gs2, Sure.Steps(k, I.Mch.cfg(mc), I.Env.most(ev))))))>>>

# f: the function that returns
def Finished(+w: Nt.Wd, +ev: I.Env, +st: I.St, +mc: I.Mch) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Maybe<&2, Nat>>, gs2 => Sigma<&2, &2, Nt.Fn, f =>
    K.P2(Bl.Same3(I.Mch.m(mc), m2), K.P2(Gw.GrantsKept(I.Mch.gs(mc), gs2), H.Before(w, I.Env.at(ev, f), H.Low(), st, m2, gs2, Sure.Steps(k, I.Mch.cfg(mc), I.Env.most(ev)))))>>>>

def Failed(+ev: I.Env, +mc: I.Mch) -> Data:
  Sigma<&2, &2, Nat, k => Hs.Stop(I.Mch.cfg(mc), k, Oc.Outcome.no_result{}, I.Env.qs(ev), I.Env.most(ev))>

# the run up to the next function has the result r: it goes to the end a
def To(a: Aim, +r: Nt.Res, +fs: P.Fs()) -> Data:
  match a:
    case Aim.stop{+g}:
      Ho.Goes(r, fs, g)
    case Aim.last{+w, +s}:
      {Ho.Last(r, fs) == Nt.Res.ret{w, s} : Nt.Res}
    case Aim.trap{}:
      {Ho.Last(r, fs) == Nt.Res.trap{} : Nt.Res}

def Got(a: Aim, +ev: I.Env, +mc: I.Mch) -> Data:
  match a:
    case Aim.stop{P.Stop{_, +f, +us, Nt.State{+w2, +g2, +p2, _, _}}}:
      Reached(f, us, ev, I.St{w2, g2, p2}, mc)
    case Aim.last{+w, Nt.State{+w2, +g2, +p2, _, _}}:
      Finished(w, ev, I.St{w2, g2, p2}, mc)
    case Aim.trap{}:
      Failed(ev, mc)

def Walks(+nf: Nat, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +mc: I.Mch) -> Type:
  Sigma<&2, &1, List<&2, Bool>, oks => Ce.P2T(Ic.OpenAllTrue(Md.Has.host(I.Env.most(ev)), I.Mch.gs(mc), oks), @+a: Aim -> To(a, H.HopRun(nf, b, us, st, ev, oks), I.Env.fs(ev)) -> Got(a, ev, mc))>

# Runs with no end
# ----------------

def Res.is_end(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{_, _}:
      True{}
    case Nt.Res.trap{}:
      True{}
    case _:
      False{}

def Res.is_ret(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{_, _}:
      True{}
    case _:
      False{}

def ends.not(-G: Type, -a: Nt.Res, -r: Nt.Res, e: {a == r : Nt.Res}, x: {Res.is_end(a) == False{} : Bool}, y: {Res.is_end(r) == True{} : Bool}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Res.is_end(r), False{}, Equal.sym(Bool, Res.is_end(r), True{}, y), (%e : {Res.is_end(_) == False{} : Bool}; x)))

def to.wrong(a: Aim, +fs: P.Fs(), -G: Type, h: To(a, Nt.Res.wrong{}, fs)) -> G:
  match a:
    case Aim.stop{+g}:
      Empty.absurd(G, h)
    case Aim.last{+w, +s}:
      ends.not(G, Nt.Res.wrong{}, Nt.Res.ret{w, s}, h, {==}, {==})
    case Aim.trap{}:
      ends.not(G, Nt.Res.wrong{}, Nt.Res.trap{}, h, {==}, {==})

def to.more(a: Aim, +fs: P.Fs(), -G: Type, h: To(a, Nt.Res.more{}, fs)) -> G:
  match a:
    case Aim.stop{+g}:
      Empty.absurd(G, h)
    case Aim.last{+w, +s}:
      ends.not(G, Nt.Res.more{}, Nt.Res.ret{w, s}, h, {==}, {==})
    case Aim.trap{}:
      ends.not(G, Nt.Res.more{}, Nt.Res.trap{}, h, {==}, {==})

def to.trap(a: Aim, +fs: P.Fs(), +ev: I.Env, +mc: I.Mch, h: To(a, Nt.Res.trap{}, fs), f: Failed(ev, mc)) -> Got(a, ev, mc):
  match a:
    case Aim.stop{+g}:
      Empty.absurd(Got(Aim.stop{g}, ev, mc), h)
    case Aim.last{+w, +s}:
      K.ft(Got(Aim.last{w, s}, ev, mc), Equal.cong(Nt.Res, Bool, x => Res.is_ret(x), Nt.Res.ret{w, s}, Nt.Res.trap{}, Equal.sym(Nt.Res, Nt.Res.trap{}, Nt.Res.ret{w, s}, h)))
    case Aim.trap{}:
      f

# the word and the state of the last function
def Res.word(r: Nt.Res) -> Nt.Wd:
  match r:
    case Nt.Res.ret{w, _}:
      w
    case _:
      Nt.Wd.none{}

def Res.state(r: Nt.Res) -> Nt.State:
  match r:
    case Nt.Res.ret{_, s}:
      s
    case _:
      Nt.State{Nil{}, Nil{}, 0n, 0n, Nil{}}

def to.done(a: Aim, +fs: P.Fs(), +w: Nt.Wd, +st: I.St, +ev: I.Env, +mc: I.Mch, +oks: List<&2, Bool>, +us: List<&2, Nt.Wd>, h: To(a, Nt.Res.ret{Nt.Wd.flat{Con{w, us}, 0n}, I.St.nt(st, ev, oks)}, fs), f: Finished(w, ev, I.St{I.St.ws(st), I.St.gs_r(st), I.St.pg(st)}, mc)) -> Got(a, ev, mc):
  match a:
    case Aim.stop{+g}:
      Empty.absurd(Got(Aim.stop{g}, ev, mc), h)
    case Aim.last{+v, +s}:
      +e = {h : {Nt.Res.ret{w, I.St.nt(st, ev, oks)} == Nt.Res.ret{v, s} : Nt.Res}}
      %Equal.cong(Nt.Res, Nt.Wd, x => Res.word(x), Nt.Res.ret{w, I.St.nt(st, ev, oks)}, Nt.Res.ret{v, s}, e) : Got(Aim.last{_, s}, ev, mc)
      %Equal.cong(Nt.Res, Nt.State, x => Res.state(x), Nt.Res.ret{w, I.St.nt(st, ev, oks)}, Nt.Res.ret{v, s}, e) : Got(Aim.last{w, _}, ev, mc)
      f
    case Aim.trap{}:
      K.ft(Failed(ev, mc), Equal.cong(Nt.Res, Bool, x => Res.is_ret(x), Nt.Res.ret{w, I.St.nt(st, ev, oks)}, Nt.Res.trap{}, h))

# Two walks, one after the other
# ------------------------------

def add(+ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +k2: Nat) -> {Sure.Steps(Nat.add(k, k2), I.Mch.cfg(mc), I.Env.most(ev)) == Sure.Steps(k2, I.Mch.cfg(I.Mch.step(mc, ev, k, m2, gs2)), I.Env.most(ev)) : Md.Cfg}:
  Hs.steps.add(k, k2, I.Mch.cfg(mc), I.Env.most(ev))

def reached.after(+f: Nt.Fn, +us: List<&2, Nt.Wd>, +ev: I.Env, +st: I.St, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +s3: Bl.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2), h: Reached(f, us, ev, st, I.Mch.step(mc, ev, k, m2, gs2))) -> Reached(f, us, ev, st, mc):
  (+k2, (+m3, (+gs3, (+hk, (+s4, (+hg2, c)))))) = h
  (Nat.add(k, k2), (m3, (gs3, (Li.le([k, k2], [Li.Two{Li.E.k{1n}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (hk, Unit{}), {==}), (I.same3.trans(I.Mch.m(mc), m2, m3, s4, s3), (Ss.grants.kept.trans(I.Mch.gs(mc), gs2, gs3, hg, hg2),
    (%Equal.sym(Md.Cfg, Sure.Steps(Nat.add(k, k2), I.Mch.cfg(mc), I.Env.most(ev)), Sure.Steps(k2, I.Mch.cfg(I.Mch.step(mc, ev, k, m2, gs2)), I.Env.most(ev)), add(ev, mc, k, m2, gs2, k2)) : H.Comes(f, us, ev, H.Low(), st, m3, gs3, _); c)))))))

def finished.after(+w: Nt.Wd, +ev: I.Env, +st: I.St, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +s3: Bl.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2), h: Finished(w, ev, st, I.Mch.step(mc, ev, k, m2, gs2))) -> Finished(w, ev, st, mc):
  (+k2, (+m3, (+gs3, (+f, (+s4, (+hg2, c)))))) = h
  (Nat.add(k, k2), (m3, (gs3, (f, (I.same3.trans(I.Mch.m(mc), m2, m3, s4, s3), (Ss.grants.kept.trans(I.Mch.gs(mc), gs2, gs3, hg, hg2),
    (%Equal.sym(Md.Cfg, Sure.Steps(Nat.add(k, k2), I.Mch.cfg(mc), I.Env.most(ev)), Sure.Steps(k2, I.Mch.cfg(I.Mch.step(mc, ev, k, m2, gs2)), I.Env.most(ev)), add(ev, mc, k, m2, gs2, k2)) : H.Before(w, I.Env.at(ev, f), H.Low(), st, m3, gs3, _); c)))))))

def failed.after(+ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, h: Failed(ev, I.Mch.step(mc, ev, k, m2, gs2))) -> Failed(ev, mc):
  (+k2, s) = h
  (Nat.add(k, k2), Hs.stop.after(k, k2, I.Mch.cfg(mc), Oc.Outcome.no_result{}, I.Env.qs(ev), I.Env.most(ev), s))

def got.after(a: Aim, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +s3: Bl.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2), h: Got(a, ev, I.Mch.step(mc, ev, k, m2, gs2))) -> Got(a, ev, mc):
  match a:
    case Aim.stop{P.Stop{_, +f, +us, Nt.State{+w2, +g2, +p2, _, _}}}:
      reached.after(f, us, ev, I.St{w2, g2, p2}, mc, k, m2, gs2, s3, hg, h)
    case Aim.last{+w, Nt.State{+w2, +g2, +p2, _, _}}:
      finished.after(w, ev, I.St{w2, g2, p2}, mc, k, m2, gs2, s3, hg, h)
    case Aim.trap{}:
      failed.after(ev, mc, k, m2, gs2, h)

# Where the run up to the next function ends
# ------------------------------------------

def Done(w: Nt.Wd, +ev: I.Env, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg) -> Data:
  Sigma<&2, &2, Nt.Wd, v => Sigma<&2, &2, List<&2, Nt.Wd>, us => K.P2({Nt.Wd.flat{Con{v, us}, 0n} == w : Nt.Wd}, H.Before(v, ev, H.Low(), st, m, gs, c))>>

def Next(w: Nt.Wd, +ev: I.Env, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg) -> Data:
  Sigma<&2, &2, Nt.Fn, f => Sigma<&2, &2, List<&2, Nt.Wd>, us => Sigma<&2, &2, Nat, p => K.P2({Nt.Wd.flat{Con{Nt.Wd.fun{f}, us}, 1n+p} == w : Nt.Wd}, H.Comes(f, us, ev, H.Low(), st, m, gs, c))>>>

def Where(w: Nt.Wd, +ev: I.Env, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg) -> Data:
  Either<&2, &2, Done(w, ev, st, m, gs, c), Next(w, ev, st, m, gs, c)>

def ends.word(+us: List<&2, Nt.Wd>, +ev: I.Env, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg, h: H.There.word(us, ev, H.Low(), st, m, gs, c)) -> Where(Nt.Wd.flat{us, 0n}, ev, st, m, gs, c):
  match us h:
    case Con{+v, +vs} b:
      Inl{(v, (vs, ({==}, b)))}
    case Nil{} e:
      Empty.absurd(Where(Nt.Wd.flat{Nil{}, 0n}, ev, st, m, gs, c), e)

def ends.fun(v: Nt.Wd, +vs: List<&2, Nt.Wd>, +p: Nat, +ev: I.Env, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg, h: H.There.fun(Con{v, vs}, ev, H.Low(), st, m, gs, c)) -> Where(Nt.Wd.flat{Con{v, vs}, 1n+p}, ev, st, m, gs, c):
  match v h:
    case Nt.Wd.fun{+f} b:
      Inr{(f, (vs, (p, ({==}, b))))}
    case Nt.Wd.ptr{+a0, +a1, +a2, +a3} e:
      Empty.absurd(Where(Nt.Wd.flat{Con{Nt.Wd.ptr{a0, a1, a2, a3}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.ctor{+a0} e:
      Empty.absurd(Where(Nt.Wd.flat{Con{Nt.Wd.ctor{a0}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.odd{+a0} e:
      Empty.absurd(Where(Nt.Wd.flat{Con{Nt.Wd.odd{a0}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.lab{+a0} e:
      Empty.absurd(Where(Nt.Wd.flat{Con{Nt.Wd.lab{a0}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.rfl{} e:
      Empty.absurd(Where(Nt.Wd.flat{Con{Nt.Wd.rfl{}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.opq{} e:
      Empty.absurd(Where(Nt.Wd.flat{Con{Nt.Wd.opq{}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.nil{} e:
      Empty.absurd(Where(Nt.Wd.flat{Con{Nt.Wd.nil{}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.nat{+a0} e:
      Empty.absurd(Where(Nt.Wd.flat{Con{Nt.Wd.nat{a0}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.word{+a0, +a1} e:
      Empty.absurd(Where(Nt.Wd.flat{Con{Nt.Wd.word{a0, a1}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.u32{+a0} e:
      Empty.absurd(Where(Nt.Wd.flat{Con{Nt.Wd.u32{a0}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.exp{+a0} e:
      Empty.absurd(Where(Nt.Wd.flat{Con{Nt.Wd.exp{a0}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.none{} e:
      Empty.absurd(Where(Nt.Wd.flat{Con{Nt.Wd.none{}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.hdr{+a0, +a1} e:
      Empty.absurd(Where(Nt.Wd.flat{Con{Nt.Wd.hdr{a0, a1}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.fwd{+a0} e:
      Empty.absurd(Where(Nt.Wd.flat{Con{Nt.Wd.fwd{a0}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.adr{+a0} e:
      Empty.absurd(Where(Nt.Wd.flat{Con{Nt.Wd.adr{a0}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.num{+a0} e:
      Empty.absurd(Where(Nt.Wd.flat{Con{Nt.Wd.num{a0}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.arr{+a0, +a1, +a2, +a3} e:
      Empty.absurd(Where(Nt.Wd.flat{Con{Nt.Wd.arr{a0, a1, a2, a3}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.flat{+a0, +a1} e:
      Empty.absurd(Where(Nt.Wd.flat{Con{Nt.Wd.flat{a0, a1}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.slot{+a0, +a1} e:
      Empty.absurd(Where(Nt.Wd.flat{Con{Nt.Wd.slot{a0, a1}, vs}, 1n+p}, ev, st, m, gs, c), e)
    case Nt.Wd.raw{+a0} e:
      Empty.absurd(Where(Nt.Wd.flat{Con{Nt.Wd.raw{a0}, vs}, 1n+p}, ev, st, m, gs, c), e)

def ends.funs(+us: List<&2, Nt.Wd>, +p: Nat, +ev: I.Env, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg, h: H.There.fun(us, ev, H.Low(), st, m, gs, c)) -> Where(Nt.Wd.flat{us, 1n+p}, ev, st, m, gs, c):
  match us h:
    case Con{+v, +vs} b:
      ends.fun(v, vs, p, ev, st, m, gs, c, b)
    case Nil{} e:
      Empty.absurd(Where(Nt.Wd.flat{Nil{}, 1n+p}, ev, st, m, gs, c), e)

def ends.at(n: Nat, +us: List<&2, Nt.Wd>, +ev: I.Env, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg, h: H.There.at(n, us, ev, H.Low(), st, m, gs, c)) -> Where(Nt.Wd.flat{us, n}, ev, st, m, gs, c):
  match n:
    case 0n:
      ends.word(us, ev, st, m, gs, c, h)
    case 1n+(+p):
      ends.funs(us, p, ev, st, m, gs, c, h)

def ends.of(w: Nt.Wd, +ev: I.Env, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg, h: H.There(w, ev, H.Low(), st, m, gs, c)) -> Where(w, ev, st, m, gs, c):
  match w h:
    case Nt.Wd.flat{+us, +n} b:
      ends.at(n, us, ev, st, m, gs, c, b)
    case Nt.Wd.ptr{+a0, +a1, +a2, +a3} e:
      Empty.absurd(Where(Nt.Wd.ptr{a0, a1, a2, a3}, ev, st, m, gs, c), e)
    case Nt.Wd.ctor{+a0} e:
      Empty.absurd(Where(Nt.Wd.ctor{a0}, ev, st, m, gs, c), e)
    case Nt.Wd.odd{+a0} e:
      Empty.absurd(Where(Nt.Wd.odd{a0}, ev, st, m, gs, c), e)
    case Nt.Wd.lab{+a0} e:
      Empty.absurd(Where(Nt.Wd.lab{a0}, ev, st, m, gs, c), e)
    case Nt.Wd.rfl{} e:
      Empty.absurd(Where(Nt.Wd.rfl{}, ev, st, m, gs, c), e)
    case Nt.Wd.opq{} e:
      Empty.absurd(Where(Nt.Wd.opq{}, ev, st, m, gs, c), e)
    case Nt.Wd.nil{} e:
      Empty.absurd(Where(Nt.Wd.nil{}, ev, st, m, gs, c), e)
    case Nt.Wd.nat{+a0} e:
      Empty.absurd(Where(Nt.Wd.nat{a0}, ev, st, m, gs, c), e)
    case Nt.Wd.word{+a0, +a1} e:
      Empty.absurd(Where(Nt.Wd.word{a0, a1}, ev, st, m, gs, c), e)
    case Nt.Wd.u32{+a0} e:
      Empty.absurd(Where(Nt.Wd.u32{a0}, ev, st, m, gs, c), e)
    case Nt.Wd.fun{+a0} e:
      Empty.absurd(Where(Nt.Wd.fun{a0}, ev, st, m, gs, c), e)
    case Nt.Wd.exp{+a0} e:
      Empty.absurd(Where(Nt.Wd.exp{a0}, ev, st, m, gs, c), e)
    case Nt.Wd.none{} e:
      Empty.absurd(Where(Nt.Wd.none{}, ev, st, m, gs, c), e)
    case Nt.Wd.hdr{+a0, +a1} e:
      Empty.absurd(Where(Nt.Wd.hdr{a0, a1}, ev, st, m, gs, c), e)
    case Nt.Wd.fwd{+a0} e:
      Empty.absurd(Where(Nt.Wd.fwd{a0}, ev, st, m, gs, c), e)
    case Nt.Wd.adr{+a0} e:
      Empty.absurd(Where(Nt.Wd.adr{a0}, ev, st, m, gs, c), e)
    case Nt.Wd.num{+a0} e:
      Empty.absurd(Where(Nt.Wd.num{a0}, ev, st, m, gs, c), e)
    case Nt.Wd.arr{+a0, +a1, +a2, +a3} e:
      Empty.absurd(Where(Nt.Wd.arr{a0, a1, a2, a3}, ev, st, m, gs, c), e)
    case Nt.Wd.slot{+a0, +a1} e:
      Empty.absurd(Where(Nt.Wd.slot{a0, a1}, ev, st, m, gs, c), e)
    case Nt.Wd.raw{+a0} e:
      Empty.absurd(Where(Nt.Wd.raw{a0}, ev, st, m, gs, c), e)

# Into the code of a function and back: as si.like and out.back of ./ins.bend
# ---------------------------------------------------------------------------

def si.in(+ev: I.Env, +f: Nt.Fn, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +m: Mm.Buffers, h: H.SI(ev, H.Low(), bank, vs, st, m)) -> H.SI(I.Env.at(ev, f), H.Low(), bank, vs, st, m):
  (hi, rest) = h
  (Al.inv.like(I.Env.top(ev), I.Env.two(ev), Nt.State{I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), Nil{}}, vs, H.Cal.saved(H.Low()), bank,
    I.Env.ps(ev), I.Env.ls(ev), I.Env.ms(ev), Re.Marks.at(I.Env.ms(ev), f), Al.like.at(I.Env.ms(ev), f), m, hi), rest)

def si.back(+ev: I.Env, +f: Nt.Fn, +bank: Bool, +vs: List<&2, Nt.Wd>, +st: I.St, +m: Mm.Buffers, h: H.SI(I.Env.at(ev, f), H.Low(), bank, vs, st, m)) -> H.SI(ev, H.Low(), bank, vs, st, m):
  (hi, rest) = h
  (Al.inv.like(I.Env.top(ev), I.Env.two(ev), Nt.State{I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), Nil{}}, vs, H.Cal.saved(H.Low()), bank,
    I.Env.ps(ev), I.Env.ls(ev), Re.Marks.at(I.Env.ms(ev), f), I.Env.ms(ev), Al.like.back(I.Env.ms(ev), f), m, hi), rest)

def pe.in(+ev: I.Env, +f: Nt.Fn, +m: Mm.Buffers, h: I.Env.pe(ev, m)) -> I.Env.pe(I.Env.at(ev, f), m):
  (hv, (h8, (h24, (hl, (hk, (hb, (hd, hin))))))) = h
  +bs = Ls.Source.bodies(I.Env.c(ev))
  +eh = Re.host.at(I.Env.ms(ev), f)
  ((%eh : {Va.Program.is_valid(_, Rp.Source.program(~Tune.layout(), I.Env.c(ev)), I.Env.ds(ev)) == True{} : Bool}; hv), (h8, (h24, (hl, (hk, (Al.bodies.labels.like(bs, I.Env.ps(ev), I.Env.ls(ev), I.Env.ms(ev), Re.Marks.at(I.Env.ms(ev), f), hb),
    (hd, Al.source.like(I.Env.c(ev), f, I.Env.ps(ev), I.Env.ls(ev), I.Env.ms(ev), m, hin))))))))

def place.back(g: Nt.Fn, +ev: I.Env, +f: Nt.Fn, +a: U32, h: Re.Place.at(I.Env.n(I.Env.at(ev, f)), g, a)) -> Re.Place.at(I.Env.n(ev), g, a):
  h

def comes.back(+g: Nt.Fn, +us: List<&2, Nt.Wd>, +ev: I.Env, +f: Nt.Fn, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg, h: H.Comes(g, us, I.Env.at(ev, f), H.Low(), st, m, gs, c)) -> H.Comes(g, us, ev, H.Low(), st, m, gs, c):
  (+bank, (+at_g, (pl, (si, at)))) = h
  (bank, (at_g, (place.back(g, ev, f, at_g, pl), (si.back(ev, f, bank, us, st, m, si), at))))

# The walk
# --------

def Code(+f: Nt.Fn, +us: List<&2, Nt.Wd>, +fs: P.Fs()) -> Maybe<&2, Nt.Ins>:
  Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, us))

# from the function f, with p steps left
def Goes(+p: Nat, +ev: I.Env) -> Type:
  @+f: Nt.Fn -> @+us: List<&2, Nt.Wd> -> @+b: Nt.Ins -> @+st: I.St -> @+mc: I.Mch -> I.Env.pe(ev, I.Mch.m(mc)) -> {Code(f, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>} ->
    H.Comes(f, us, ev, H.Low(), st, I.Mch.m(mc), I.Mch.gs(mc), I.Mch.cfg(mc)) -> Walks(p, b, us, st, ev, mc)

def Later(+nf: Nat, +ev: I.Env) -> Type:
  @+p: Nat -> {nf == 1n+p : Nat} -> Goes(p, ev)

# the function that comes is the end itself, or the end comes after it
def tail.stop(hit: Bool, +g: P.Stop, +p: Nat, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st: I.St, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +oks: List<&2, Bool>,
  +s3: Bl.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2), +r: Reached(f, us, ev, I.St{I.St.ws(st), I.St.gs_r(st), I.St.pg(st)}, mc),
  z: P.Pick(hit, {P.Stop{p, f, us, I.St.nt(st, ev, oks)} == g : P.Stop}, P.Passes(p, b, us, I.St.nt(st, ev, oks), I.Env.fs(ev), g)),
  sub: To(Aim.stop{g}, H.HopRun(p, b, us, st, ev, oks), I.Env.fs(ev)) -> Got(Aim.stop{g}, ev, I.Mch.step(mc, ev, k, m2, gs2))) -> Got(Aim.stop{g}, ev, mc):
  match hit:
    case True{}:
      %z : Got(Aim.stop{_}, ev, mc)
      r
    case False{}:
      got.after(Aim.stop{g}, ev, mc, k, m2, gs2, s3, hg, sub(Ho.comes(p, b, us, I.St.nt(st, ev, oks), I.Env.fs(ev), g, z)))

def tail.in(+g: P.Stop, +p: Nat, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st: I.St, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +oks: List<&2, Bool>,
  +e: {Code(f, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>}, +s3: Bl.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2), +r: Reached(f, us, ev, I.St{I.St.ws(st), I.St.gs_r(st), I.St.pg(st)}, mc),
  h: Ho.Enter(p, f, us, I.St.nt(st, ev, oks), I.Env.fs(ev), g), sub: To(Aim.stop{g}, H.HopRun(p, b, us, st, ev, oks), I.Env.fs(ev)) -> Got(Aim.stop{g}, ev, I.Mch.step(mc, ev, k, m2, gs2))) -> Got(Aim.stop{g}, ev, mc):
  (+b2, (e2, (+hit, z))) = h
  +eb = K.some.inj(Nt.Ins, b2, b, Equal.trans(Maybe<&2, Nt.Ins>, Some{b2}, Code(f, us, I.Env.fs(ev)), Some{b}, Equal.sym(Maybe<&2, Nt.Ins>, Code(f, us, I.Env.fs(ev)), Some{b2}, e2), e))
  tail.stop(hit, g, p, f, us, b, st, ev, mc, k, m2, gs2, oks, s3, hg, r, (%eb : P.Pick(hit, {P.Stop{p, f, us, I.St.nt(st, ev, oks)} == g : P.Stop}, P.Passes(p, _, us, I.St.nt(st, ev, oks), I.Env.fs(ev), g)); z), sub)

# what the function that comes gives, by its code
def whole(+p: Nat, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +s: Nt.State, +fs: P.Fs(), +x: Nt.Res, +e: {Code(f, us, fs) == Some{b} : Maybe<&2, Nt.Ins>}, h: {P.Fn.run(p, f, us, s, fs) == x : Nt.Res}) -> {Ho.Last(Ho.run(p, b, us, s, fs), fs) == x : Nt.Res}:
  Equal.trans(Nt.Res, Ho.Last(Ho.run(p, b, us, s, fs), fs), Nt.Ins.run(p, b, us, s, fs), x, Equal.sym(Nt.Res, Nt.Ins.run(p, b, us, s, fs), Ho.Last(Ho.run(p, b, us, s, fs), fs), Ho.last(p, b, us, s, fs)),
    (%e : {Nt.Res.code(_, c => Nt.Ins.run(p, c, us, s, fs)) == x : Nt.Res}; h))

def tail(a: Aim, +p: Nat, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st: I.St, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +oks: List<&2, Bool>,
  +e: {Code(f, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>}, +s3: Bl.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2), +r: Reached(f, us, ev, I.St{I.St.ws(st), I.St.gs_r(st), I.St.pg(st)}, mc),
  h: To(a, Ho.tail(p, f, us, I.St.nt(st, ev, oks)), I.Env.fs(ev)), sub: To(a, H.HopRun(p, b, us, st, ev, oks), I.Env.fs(ev)) -> Got(a, ev, I.Mch.step(mc, ev, k, m2, gs2))) -> Got(a, ev, mc):
  match a:
    case Aim.stop{+g}:
      tail.in(g, p, f, us, b, st, ev, mc, k, m2, gs2, oks, e, s3, hg, r, h, sub)
    case Aim.last{+w, +s}:
      got.after(Aim.last{w, s}, ev, mc, k, m2, gs2, s3, hg, sub(whole(p, f, us, b, I.St.nt(st, ev, oks), I.Env.fs(ev), Nt.Res.ret{w, s}, e, h)))
    case Aim.trap{}:
      got.after(Aim.trap{}, ev, mc, k, m2, gs2, s3, hg, sub(whole(p, f, us, b, I.St.nt(st, ev, oks), I.Env.fs(ev), Nt.Res.trap{}, e, h)))

# no code for these words: Native says that this is wrong
def tail.none(a: Aim, +p: Nat, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +s: Nt.State, +fs: P.Fs(), +e: {Code(f, us, fs) == None{} : Maybe<&2, Nt.Ins>}, -G: Type, h: To(a, Ho.tail(p, f, us, s), fs)) -> G:
  match a:
    case Aim.stop{+g}:
      (+b, (e2, _)) = h
      K.none.some(Nt.Ins, G, b, Equal.trans(Maybe<&2, Nt.Ins>, None{}, Code(f, us, fs), Some{b}, Equal.sym(Maybe<&2, Nt.Ins>, Code(f, us, fs), None{}, e), e2))
    case Aim.last{+w, +x}:
      ends.not(G, Nt.Res.wrong{}, Nt.Res.ret{w, x}, (%e : {Nt.Res.code(_, c => Nt.Ins.run(p, c, us, s, fs)) == Nt.Res.ret{w, x} : Nt.Res}; h), {==}, {==})
    case Aim.trap{}:
      ends.not(G, Nt.Res.wrong{}, Nt.Res.trap{}, (%e : {Nt.Res.code(_, c => Nt.Ins.run(p, c, us, s, fs)) == Nt.Res.trap{} : Nt.Res}; h), {==}, {==})

# from oks1 on, the run is r
def To.cong(+a: Aim, +fs: P.Fs(), -x: Nt.Res, -y: Nt.Res, e: {x == y : Nt.Res}, h: To(a, x, fs)) -> To(a, y, fs):
  %e : To(a, _, fs)
  h

def steps.one(+nf: Nat, +k: Nat, +p: Nat, +en: {nf == 1n+p : Nat}, +sp: L.Le(nf, Nat.add(k, p))) -> L.Le(1n, k):
  +h = {(%en : L.Le(_, Nat.add(k, p)); sp) : L.Le(1n+p, Nat.add(k, p))}
  Li.le([k, p], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}], Li.E.k{1n}, Li.E.v{0n}, (h, Unit{}), {==})

def reached.eta(+f: Nt.Fn, +us: List<&2, Nt.Wd>, +ev: I.Env, +st: I.St, +mc: I.Mch, r: Reached(f, us, ev, st, mc)) -> Reached(f, us, ev, I.St{I.St.ws(st), I.St.gs_r(st), I.St.pg(st)}, mc):
  %I.st.eta(st) : Reached(f, us, ev, _, mc)
  r

def walk.join(+nf: Nat, +p: Nat, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st2: I.St, +b0: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +oks1: List<&2, Bool>,
  +e: {Code(f, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>}, +ho: Ic.OpenAllTrue(Md.Has.host(I.Env.most(ev)), I.Mch.gs(mc), oks1), +s3: Bl.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2),
  +r: Reached(f, us, ev, st2, mc),
  er: @+tl: List<&2, Bool> -> {H.HopRun(nf, b0, vs, st, ev, List.append(&2, Bool, oks1, tl)) == Ho.tail(p, f, us, I.St.nt(st2, ev, tl)) : Nt.Res}, sub: Walks(p, b, us, st2, ev, I.Mch.step(mc, ev, k, m2, gs2))) -> Walks(nf, b0, vs, st, ev, mc):
  (+oks2, (ho2, go)) = sub
  (List.append(&2, Bool, oks1, oks2), (I.open_all.app(I.Env.most(ev), I.Mch.gs(mc), gs2, oks1, oks2, hg, ho, ho2), +a => h =>
    tail(a, p, f, us, b, st2, ev, mc, k, m2, gs2, oks2, e, s3, hg, reached.eta(f, us, ev, st2, mc, r),
      To.cong(a, I.Env.fs(ev), H.HopRun(nf, b0, vs, st, ev, List.append(&2, Bool, oks1, oks2)), Ho.tail(p, f, us, I.St.nt(st2, ev, oks2)), er(oks2), h), go(a))))

def walk.next(co: Maybe<&2, Nt.Ins>, +nf: Nat, +p: Nat, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +st2: I.St, +b0: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +oks1: List<&2, Bool>,
  +e: {Code(f, us, I.Env.fs(ev)) == co : Maybe<&2, Nt.Ins>}, +en: {nf == 1n+p : Nat}, +pe: I.Env.pe(ev, I.Mch.m(mc)), +ho: Ic.OpenAllTrue(Md.Has.host(I.Env.most(ev)), I.Mch.gs(mc), oks1), +s3: Bl.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2), +sp: L.Le(nf, Nat.add(k, p)),
  +c: H.Comes(f, us, ev, H.Low(), st2, m2, gs2, Sure.Steps(k, I.Mch.cfg(mc), I.Env.most(ev))),
  er: @+tl: List<&2, Bool> -> {H.HopRun(nf, b0, vs, st, ev, List.append(&2, Bool, oks1, tl)) == Ho.tail(p, f, us, I.St.nt(st2, ev, tl)) : Nt.Res}, ih: Later(nf, ev)) -> Walks(nf, b0, vs, st, ev, mc):
  match co:
    case None{}:
      (oks1, (ho, +a => h => tail.none(a, p, f, us, I.St.nt(st2, ev, Nil{}), I.Env.fs(ev), e, Got(a, ev, mc),
        To.cong(a, I.Env.fs(ev), H.HopRun(nf, b0, vs, st, ev, List.append(&2, Bool, oks1, Nil{})), Ho.tail(p, f, us, I.St.nt(st2, ev, Nil{})), er(Nil{}),
          (%Equal.sym(List<&2, Bool>, List.append(&2, Bool, oks1, Nil{}), oks1, K.app.nil(Bool, oks1)) : To(a, H.HopRun(nf, b0, vs, st, ev, _), I.Env.fs(ev)); h)))))
    case Some{+b}:
      walk.join(nf, p, f, us, b, st2, b0, vs, st, ev, mc, k, m2, gs2, oks1, e, ho, s3, hg,
        (k, (m2, (gs2, (steps.one(nf, k, p, en, sp), (s3, (hg, c)))))), er,
        ih(p)(en)(f)(us)(b)(st2)(I.Mch.step(mc, ev, k, m2, gs2))(Ss.prog_env.same3(I.Env.c(ev), I.Env.ds(ev), I.Env.top(ev), I.Env.ps(ev), I.Env.ls(ev), I.Env.ms(ev), I.Mch.m(mc), m2, s3, pe))(e)(c))

def walk.tail(+nf: Nat, +p: Nat, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +st2: I.St, +b0: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +oks1: List<&2, Bool>,
  sp: K.P2({nf == 1n+p : Nat}, L.Le(nf, Nat.add(k, p))), +pe: I.Env.pe(ev, I.Mch.m(mc)), +ho: Ic.OpenAllTrue(Md.Has.host(I.Env.most(ev)), I.Mch.gs(mc), oks1), +s3: Bl.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2),
  +c: H.Comes(f, us, ev, H.Low(), st2, m2, gs2, Sure.Steps(k, I.Mch.cfg(mc), I.Env.most(ev))),
  er: @+tl: List<&2, Bool> -> {H.HopRun(nf, b0, vs, st, ev, List.append(&2, Bool, oks1, tl)) == Ho.tail(p, f, us, I.St.nt(st2, ev, tl)) : Nt.Res}, ih: Later(nf, ev)) -> Walks(nf, b0, vs, st, ev, mc):
  (+en, +le) = sp
  walk.next(Code(f, us, I.Env.fs(ev)), nf, p, f, us, st2, b0, vs, st, ev, mc, k, m2, gs2, oks1, {==}, en, pe, ho, s3, hg, le, c, er, ih)

# the run up to the next function is over. f0: the function that ran
def walk.end(+nf: Nat, +f0: Nt.Fn, +b0: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +mc: I.Mch, +ws2: List<&2, Nt.Wd>, +gs_r2: List<&2, Nt.Wd>, +pg2: Nat, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +oks: List<&2, Bool>, +w: Nt.Wd,
  +pe: I.Env.pe(ev, I.Mch.m(mc)), +ho: Ic.OpenAllTrue(Md.Has.host(I.Env.most(ev)), I.Mch.gs(mc), oks), +s3: Bl.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2), sp: H.Spent(w, nf, k), wh: Where(w, I.Env.at(ev, f0), I.St{ws2, gs_r2, pg2}, m2, gs2, Sure.Steps(k, I.Mch.cfg(mc), I.Env.most(ev))),
  er: @+tl: List<&2, Bool> -> {H.HopRun(nf, b0, vs, st, ev, List.append(&2, Bool, oks, tl)) == Nt.Res.ret{w, Nt.State{ws2, gs_r2, pg2, Md.Max(I.Env.most(ev)), tl}} : Nt.Res}, ih: Later(nf, ev)) -> Walks(nf, b0, vs, st, ev, mc):
  match wh:
    case Inl{Tuple{+v, Tuple{+us, Tuple{+ew, bf}}}}:
      (oks, (ho, +a => h => to.done(a, I.Env.fs(ev), v, I.St{ws2, gs_r2, pg2}, ev, mc, Nil{}, us,
        To.cong(a, I.Env.fs(ev), H.HopRun(nf, b0, vs, st, ev, List.append(&2, Bool, oks, Nil{})), Nt.Res.ret{Nt.Wd.flat{Con{v, us}, 0n}, Nt.State{ws2, gs_r2, pg2, Md.Max(I.Env.most(ev)), Nil{}}},
          (%Equal.sym(Nt.Wd, Nt.Wd.flat{Con{v, us}, 0n}, w, ew) : {H.HopRun(nf, b0, vs, st, ev, List.append(&2, Bool, oks, Nil{})) == Nt.Res.ret{_, Nt.State{ws2, gs_r2, pg2, Md.Max(I.Env.most(ev)), Nil{}}} : Nt.Res}; er(Nil{})),
          (%Equal.sym(List<&2, Bool>, List.append(&2, Bool, oks, Nil{}), oks, K.app.nil(Bool, oks)) : To(a, H.HopRun(nf, b0, vs, st, ev, _), I.Env.fs(ev)); h)),
        (k, (m2, (gs2, (f0, (s3, (hg, bf)))))))))
    case Inr{Tuple{+f, Tuple{+us, Tuple{+p, Tuple{+ew, +cm}}}}}:
      walk.tail(nf, p, f, us, I.St{ws2, gs_r2, pg2}, b0, vs, st, ev, mc, k, m2, gs2, oks, (%Equal.sym(Nt.Wd, Nt.Wd.flat{Con{Nt.Wd.fun{f}, us}, 1n+p}, w, ew) : H.Spent(_, nf, k); sp), pe, ho, s3, hg,
        comes.back(f, us, ev, f0, I.St{ws2, gs_r2, pg2}, m2, gs2, Sure.Steps(k, I.Mch.cfg(mc), I.Env.most(ev)), cm),
        +tl => (%Equal.sym(Nt.Wd, Nt.Wd.flat{Con{Nt.Wd.fun{f}, us}, 1n+p}, w, ew) : {H.HopRun(nf, b0, vs, st, ev, List.append(&2, Bool, oks, tl)) == Nt.Res.ret{_, Nt.State{ws2, gs_r2, pg2, Md.Max(I.Env.most(ev)), tl}} : Nt.Res}; er(tl)), ih)

def walk.done(+bound: Nat, +nf: Nat, +f0: Nt.Fn, +b0: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +mc: I.Mch, +pe: I.Env.pe(ev, I.Mch.m(mc)), res: H.ExecOut(bound, nf, I.Env.at(ev, f0), H.Low(), b0, vs, st, mc), ih: Later(nf, ev)) -> Walks(nf, b0, vs, st, ev, mc):
  match res:
    case Tuple{+oks, Inl{Tuple{+ho, +ew}}}:
      (oks, (ho, +a => h => to.wrong(a, I.Env.fs(ev), Got(a, ev, mc), To.cong(a, I.Env.fs(ev), H.HopRun(nf, b0, vs, st, ev, oks), Nt.Res.wrong{}, ew, h))))
    case Tuple{+oks, Inr{Inl{Tuple{+ho, Tuple{+em, _}}}}}:
      (oks, (ho, +a => h => to.more(a, I.Env.fs(ev), Got(a, ev, mc), To.cong(a, I.Env.fs(ev), H.HopRun(nf, b0, vs, st, ev, oks), Nt.Res.more{}, em, h))))
    case Tuple{+oks, Inr{Inr{Inl{Tuple{+ho, Tuple{+et, Tuple{+k, Tuple{_, +stop}}}}}}}}:
      (oks, (ho, +a => h => to.trap(a, I.Env.fs(ev), ev, mc, To.cong(a, I.Env.fs(ev), H.HopRun(nf, b0, vs, st, ev, oks), Nt.Res.trap{}, et, h), (k, stop))))
    case Tuple{+oks, Inr{Inr{Inr{Tuple{+w, Tuple{+ws2, Tuple{+gs_r2, Tuple{+pg2, Tuple{+k, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{_, Tuple{+hg, Tuple{+ho, Tuple{+s3, Tuple{sp, th}}}}}, er}}}}}}}}}}}}:
      walk.end(nf, f0, b0, vs, st, ev, mc, ws2, gs_r2, pg2, k, m2, gs2, oks, w, pe, ho, s3, hg, sp, ends.of(w, I.Env.at(ev, f0), I.St{ws2, gs_r2, pg2}, m2, gs2, Sure.Steps(k, I.Mch.cfg(mc), I.Env.most(ev)), th), er, ih)

# the machine is at the word at + 1 of the code of f: it comes to the word to + 1, where the code of its body starts, in two steps at most
def Led(+us: List<&2, Nt.Wd>, +bank: Bool, +st: I.St, +ev: I.Env, +mc: I.Mch, +to: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => K.P2(Bl.Same3(I.Mch.m(mc), m2), K.P2(H.SI(ev, H.Low(), bank, us, st, m2), H.AtF(ev, H.Low(), bank, I.Mch.step(mc, ev, k, m2, I.Mch.gs(mc)), U32.add(to, 1))))>>

def led.go(+d: U32, +us: List<&2, Nt.Wd>, +bank: Bool, +st: I.St, +ev: I.Env, +mc: I.Mch, +at0: U32, +si: H.SI(ev, H.Low(), bank, us, st, I.Mch.m(mc)),
  h: Ct.GoStep(I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), Nt.State{I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), Nil{}}, us, H.Cal.saved(H.Low()), bank, U32.add(U32.add(at0, 1), d), I.Mch.cfg(mc), I.Mch.m(mc), 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev))) -> Led(us, bank, st, ev, mc, U32.add(at0, d)):
  (+k, (+m2, (_, (+s3, (s125, (hi2, at2)))))) = h
  (k, (m2, (s3, (Is.state_inv.of_same125(I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), us, us, H.Cal.saved(H.Low()), H.Cal.saved(H.Low()), bank, bank, I.Mch.m(mc), m2, I.Env.most(ev), s125, hi2, si),
    (%Ld.swap(at0, d) : H.AtF(ev, H.Low(), bank, I.Mch.step(mc, ev, k, m2, I.Mch.gs(mc)), _); at2)))))

def led.on(+i: Nat, +d: U32, +us: List<&2, Nt.Wd>, +bank: Bool, +st: I.St, +ev: I.Env, +mc: I.Mch, +at0: U32, +hi4: Li.Le(1n+i, I.Env.top(ev)), +hvs: Li.Le(Nv.Wds.length(us), I.Env.top(ev)), hf: Ly.Skip(i, d, I.Mch.m(mc), U32.add(at0, 1)),
  +si: H.SI(ev, H.Low(), bank, us, st, I.Mch.m(mc)), at: H.AtF(ev, H.Low(), bank, mc, U32.add(at0, 1))) -> Led(us, bank, st, ev, mc, U32.add(at0, d)):
  led.go(d, us, bank, st, ev, mc, at0, si,
    Ld.step(i, d, I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), Nt.State{I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), Nil{}}, us, H.Cal.saved(H.Low()), bank, I.Mch.cfg(mc), I.Mch.m(mc), U32.add(at0, 1), 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev), hi4,
      Ic.state_inv.gs8(I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), us, H.Cal.saved(H.Low()), bank, I.Mch.m(mc), I.Env.most(ev), si), hvs, {==},
      Ic.state_inv.inv(I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), us, H.Cal.saved(H.Low()), bank, I.Mch.m(mc), I.Env.most(ev), si), hf, at))

def led(+f: Nt.Fn, +us: List<&2, Nt.Wd>, +bank: Bool, +st: I.St, +ev: I.Env, +mc: I.Mch, +at0: U32, +to: U32, +h4: Li.Le(4n, I.Env.top(ev)), +hvs: Li.Le(Nv.Wds.length(us), I.Env.top(ev)), hl: Ly.Lead(f, I.Mch.m(mc), at0, to),
  +si: H.SI(ev, H.Low(), bank, us, st, I.Mch.m(mc)), +at: H.AtF(ev, H.Low(), bank, mc, U32.add(at0, 1))) -> Led(us, bank, st, ev, mc, to):
  match hl:
    case Inl{e}:
      %Equal.sym(U32, to, at0, e) : Led(us, bank, st, ev, mc, _)
      (0n, (I.Mch.m(mc), ({==}, (si, at))))
    case Inr{Inl{Tuple{_, Tuple{hf, e}}}}:
      %Equal.sym(U32, to, U32.add(at0, 8), e) : Led(us, bank, st, ev, mc, _)
      led.on(3n, 8, us, bank, st, ev, mc, at0, h4, hvs, Ld.front.skip(I.Mch.m(mc), U32.add(at0, 1), hf), si, at)
    case Inr{Inr{Tuple{+i, Tuple{l, Tuple{_, Tuple{hf, e}}}}}}:
      %Equal.sym(U32, to, U32.add(at0, 4), e) : Led(us, bank, st, ev, mc, _)
      led.on(i, 4, us, bank, st, ev, mc, at0, K.le.trans(1n+i, 4n, I.Env.top(ev), l, h4), hvs, hf, si, at)

def kept.if(b: Bool, +gs: List<&2, Maybe<&2, Nat>>, e: {Sv.Spirv.grants(gs) == b : Bool}) -> Bool.pick(Data, b, {Sv.Spirv.grants(gs) == True{} : Bool}, Unit):
  match b:
    case True{}:
      e
    case False{}:
      Unit{}

def kept(+gs: List<&2, Maybe<&2, Nat>>) -> Gw.GrantsKept(gs, gs):
  kept.if(Sv.Spirv.grants(gs), gs, {==})

def walks.after(+nf: Nat, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +s3: Bl.Same3(I.Mch.m(mc), m2), h: Walks(nf, b, us, st, ev, I.Mch.step(mc, ev, k, m2, I.Mch.gs(mc)))) -> Walks(nf, b, us, st, ev, mc):
  (+oks, (ho, go)) = h
  (oks, (ho, +a => x => got.after(a, ev, mc, k, m2, I.Mch.gs(mc), s3, kept(I.Mch.gs(mc)), go(a)(x))))

# the code of f is there
def walk.body(+nf: Nat, +ev: I.Env, +hm: {Md.Has.host(I.Env.most(ev)) == Re.Nums.has_host(I.Env.n(ev)) : Bool}, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st: I.St, +mc: I.Mch, +pe: I.Env.pe(ev, I.Mch.m(mc)), +ar: Nat, +bank: Bool, +to: U32, +ear: {ar == Nv.Wds.length(us) : Nat},
  +hvi: {Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(I.Env.at(ev, f))), b, ar, I.Env.fs(ev), I.Env.ds(ev), Nt.Fn.depth(f, I.Env.ds(ev))) == True{} : Bool}, +htop: I.BTop(ev, Cd.Ins.code(b, ar, Cd.Out{0, ar, Nil{}})), +hiw: I.Iwo(I.Env.at(ev, f), Cd.Ins.code(b, ar, Cd.Out{0, ar, Nil{}})),
  +hb: I.Blk(I.Env.at(ev, f), Cd.Ins.code(b, ar, Cd.Out{0, ar, Nil{}}), I.Mch.m(mc), U32.add(to, 1), I.ProgBodyKc(b, ar, to)), h: Led(us, bank, st, ev, mc, to), ih: Later(nf, ev)) -> Walks(nf, b, us, st, ev, mc):
  (+k, (+m2, (+s3, (+si, +at)))) = h
  +m = I.Mch.m(mc)
  +mc2 = I.Mch.step(mc, ev, k, m2, I.Mch.gs(mc))
  +d = Nt.Fn.depth(f, I.Env.ds(ev))
  +pe2 = Ss.prog_env.same3(I.Env.c(ev), I.Env.ds(ev), I.Env.top(ev), I.Env.ps(ev), I.Env.ls(ev), I.Env.ms(ev), m, m2, s3, pe)
  +hd : Li.Le(Nat.add(d, 1n), 15n) = Li.le([d], [Li.Two{Li.E.v{0n}, Li.E.k{14n}}], Li.E.a{Li.E.v{0n}, Li.E.k{1n}}, Li.E.k{15n}, (I.fn.depth.le14(f, I.Env.ds(ev)), Unit{}), {==})
  walks.after(nf, b, us, st, ev, mc, k, m2, s3,
    walk.done(I.InsBound(nf, b, I.Env.fs(ev)), nf, f, b, us, st, ev, mc2, pe2,
      H.exec.ins(nf, b, Cd.Out{0, Nv.Wds.length(us), Nil{}}, I.Env.at(ev, f), H.Low(), bank, us, st, mc2, U32.add(to, 1), I.ProgBodyKc(b, Nv.Wds.length(us), to), d,
        ((%Re.host.at(I.Env.ms(ev), f) : {Md.Has.host(I.Env.most(ev)) == _ : Bool}; hm), (pe.in(ev, f, m2, pe2), hd)), I.prog_body.code_ok(I.Env.at(ev, f), m, m2, f, ar, b, to, us, s3, ear, hvi, htop, hiw, hb), si.in(ev, f, bank, us, st, m2, si), at), ih))

def walk.code(+nf: Nat, +ev: I.Env, +hm: {Md.Has.host(I.Env.most(ev)) == Re.Nums.has_host(I.Env.n(ev)) : Bool}, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st: I.St, +mc: I.Mch, +pe: I.Env.pe(ev, I.Mch.m(mc)), +f0: Nt.Fn, +ar: Nat,
  +hfind: {Nt.Fun.find(I.Env.fs(ev), f) == Some{Nt.Fun{f0, ar, b}} : Maybe<&2, Nt.Fun>}, +ear: {ar == Nv.Wds.length(us) : Nat}, h: H.Comes(f, us, ev, H.Low(), st, I.Mch.m(mc), I.Mch.gs(mc), I.Mch.cfg(mc)), ih: Later(nf, ev)) -> Walks(nf, b, us, st, ev, mc):
  (+bank, (+at0, (+pl, (+si, +at)))) = h
  +m = I.Mch.m(mc)
  I.with.prog_lead(ev, m, f, f0, ar, b, Walks(nf, b, us, st, ev, mc), I.lookup.prog_env(ev, m, f, f0, ar, b, pe, hfind),
    +at_f => +hpl => +hlt => +hvi => +htop => +hiw => _ => +to => hl => +hb =>
      +eat = I.place.at.unique(I.Env.n(ev), f, at0, at_f, pl, hpl)
      +hvs = I.le2.fst(Nv.Wds.length(us), I.Env.top(ev), Nv.Wds.length(us), Nu.n32768(), I.args.bounds(ev, ar, b, us, ear, hlt, htop))
      walk.body(nf, ev, hm, f, us, b, st, mc, pe, ar, bank, to, ear, hvi, htop, hiw, hb,
        led(f, us, bank, st, ev, mc, at_f, to, I.prog_env.top4(ev, m, pe), hvs, hl, si, (%eat : H.AtF(ev, H.Low(), bank, mc, U32.add(_, 1)); at)), ih))

def walk.arity(ok: Bool, +nf: Nat, +ev: I.Env, +hm: {Md.Has.host(I.Env.most(ev)) == Re.Nums.has_host(I.Env.n(ev)) : Bool}, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st: I.St, +mc: I.Mch, +pe: I.Env.pe(ev, I.Mch.m(mc)), +f0: Nt.Fn, +ar: Nat, +body: Nt.Ins,
  +eok: {Nat.is_eq(ar, Nv.Wds.length(us)) == ok : Bool}, +hfind: {Nt.Fun.find(I.Env.fs(ev), f) == Some{Nt.Fun{f0, ar, body}} : Maybe<&2, Nt.Fun>}, +e: {Nt.Fun.code.if(ok, body) == Some{b} : Maybe<&2, Nt.Ins>},
  h: H.Comes(f, us, ev, H.Low(), st, I.Mch.m(mc), I.Mch.gs(mc), I.Mch.cfg(mc)), ih: Later(nf, ev)) -> Walks(nf, b, us, st, ev, mc):
  match ok:
    case True{}:
      walk.code(nf, ev, hm, f, us, b, st, mc, pe, f0, ar, (%K.some.inj(Nt.Ins, body, b, e) : {Nt.Fun.find(I.Env.fs(ev), f) == Some{Nt.Fun{f0, ar, _}} : Maybe<&2, Nt.Fun>}; hfind), K.eq.nat(ar, Nv.Wds.length(us), eok), h, ih)
    case False{}:
      K.none.some(Nt.Ins, Walks(nf, b, us, st, ev, mc), b, e)

def walk.find(d: Maybe<&2, Nt.Fun>, +nf: Nat, +ev: I.Env, +hm: {Md.Has.host(I.Env.most(ev)) == Re.Nums.has_host(I.Env.n(ev)) : Bool}, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st: I.St, +mc: I.Mch, +pe: I.Env.pe(ev, I.Mch.m(mc)),
  +ed: {Nt.Fun.find(I.Env.fs(ev), f) == d : Maybe<&2, Nt.Fun>}, +e: {Nt.Fun.code(d, Nv.Wds.length(us)) == Some{b} : Maybe<&2, Nt.Ins>},
  h: H.Comes(f, us, ev, H.Low(), st, I.Mch.m(mc), I.Mch.gs(mc), I.Mch.cfg(mc)), ih: Later(nf, ev)) -> Walks(nf, b, us, st, ev, mc):
  match d:
    case Some{Nt.Fun{+f0, +ar, +body}}:
      walk.arity(Nat.is_eq(ar, Nv.Wds.length(us)), nf, ev, hm, f, us, b, st, mc, pe, f0, ar, body, {==}, ed, e, h, ih)
    case None{}:
      K.none.some(Nt.Ins, Walks(nf, b, us, st, ev, mc), b, e)

# FACT walk: see the top of the file. nf: the steps that Native has. The machine is before the first instruction of f, its code is there, and the host gives fewer than 65536 pages
def walk(nf: Nat, +ev: I.Env, +hm: {Md.Has.host(I.Env.most(ev)) == Re.Nums.has_host(I.Env.n(ev)) : Bool}) -> Goes(nf, ev):
  match nf:
    case 0n:
      +f => +us => +b => +st => +mc => +pe => +e => h => walk.find(Nt.Fun.find(I.Env.fs(ev), f), 0n, ev, hm, f, us, b, st, mc, pe, {==}, e, h, +p => en => K.zero.succ(Goes(p, ev), p, en))
    case 1n+(+q):
      +f => +us => +b => +st => +mc => +pe => +e => h => walk.find(Nt.Fun.find(I.Env.fs(ev), f), 1n+q, ev, hm, f, us, b, st, mc, pe, {==}, e, h, +p => en => (%K.succ.inj(q, p, en) : Goes(_, ev); walk(q, ev, hm)))
