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
import ./control.bend as Ct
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
import ../../../../Compiler/Native/proofs/tagged_hop.bend as Tg
import ./ruled_ins_step.bend as Isq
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

def Code(+nr: Ck.Rule, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +fs: P.Fs()) -> Maybe<&2, Nt.Ins>:
  Nt.Fun.code(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, us))

# The ways
# --------
#
# A way goes from function to function, and the turn that goes to the next one is the only one of a hop that may be a jump (Sure.Last).

# how many steps a hop takes at most when nf steps of Native are left behind it: two in front of the function, and its body
def Hop.most(+fs: P.Fs(), +nf: Nat) -> Nat:
  2n+Iq.BoundPrev(Bd.Most(fs), 1n+nf, fs)

# the machine behind a hop of k steps
def Hop.mch(+nr: Ck.Rule, +mc: I.Mch, +ev: I.Env, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>) -> I.Mch:
  I.Mch{Sure.Last(Iq.Host(nr), True{}, k, I.Mch.cfg(mc), I.Env.most(ev)), m2, gs2}

def Finished(+nr: Ck.Rule, +bd: Nat, +w: Nt.Wd, +ev: I.Env, +st: I.St, +mc: I.Mch) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Maybe<&2, Nat>>, gs2 => Sigma<&2, &2, Nt.Fn, f =>
    K.P2(L.Le(k, bd), K.P2(Kq.Same3(I.Mch.m(mc), m2), K.P2(Gw.GrantsKept(I.Mch.gs(mc), gs2), Hq.Before(nr, w, I.Env.at(ev, f), H.Low(), st, m2, gs2, Sure.Steps(Iq.Host(nr), k, I.Mch.cfg(mc), I.Env.most(ev))))))>>>>

def Failed(+nr: Ck.Rule, +bd: Nat, +ev: I.Env, +mc: I.Mch) -> Data:
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, bd), Hsq.Stop(Iq.Host(nr), I.Mch.cfg(mc), k, Oc.Outcome.no_result{}, I.Env.qs(ev), I.Env.most(ev)))>

def To(+nr: Ck.Rule, a: Own.Aim, +r: Nt.Res, +fs: P.Fs()) -> Data:
  match a:
    case Own.Aim.stop{+g}:
      Hoc.Goes(nr, r, fs, g)
    case Own.Aim.last{+w, +s}:
      {Hoc.Last(nr, r, fs) == Nt.Res.ret{w, s} : Nt.Res}
    case Own.Aim.trap{}:
      {Hoc.Last(nr, r, fs) == Nt.Res.trap{} : Nt.Res}

# the last hop comes to the end a
def Got(+nr: Ck.Rule, +bd: Nat, a: Own.Aim, +ev: I.Env, +mc: I.Mch) -> Data:
  match a:
    case Own.Aim.stop{_}:
      Empty
    case Own.Aim.last{+w, Nt.State{+w2, +g2, +p2, _, _}}:
      Finished(nr, bd, w, ev, I.St{w2, g2, p2}, mc)
    case Own.Aim.trap{}:
      Failed(nr, bd, ev, mc)

# what the run of a hop leaves: p steps are left, and it goes to the function g with the words vs
def Tail(+how: Isq.How, +p: Nat, +g: Nt.Fn, +vs: List<&2, Nt.Wd>, +s: Nt.State) -> Nt.Res:
  Nt.Res.ret{Nt.Wd.flat{Con{Hq.Hop.word(Hq.Hop{how, g}), vs}, 1n+p}, s}

def tail.bare(+how: Isq.How, +p: Nat, +g: Nt.Fn, +vs: List<&2, Nt.Wd>, +s: Nt.State) -> {Tg.Plain(Tail(how, p, g, vs, s)) == Ho.tail(p, g, vs, s) : Nt.Res}:
  Equal.cong(Nt.Wd, Nt.Res, w => Nt.Res.ret{Nt.Wd.flat{Con{w, vs}, 1n+p}, s}, Tg.Plain.word(Hq.Hop.word(Hq.Hop{how, g})), Nt.Wd.fun{g}, Hq.bare.hop(Hq.Hop{how, g}))

# k steps in the function f0, at most bd, and with them one of the nf steps of Native, go to the function g with the words vs. how: by which turn, and that is the last one. p steps of Native are left. oks2: what the collector answers from there
def Arrives(+nr: Ck.Rule, +bd: Nat, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +p: Nat, +how: Isq.How, +g: Nt.Fn, +vs: List<&2, Nt.Wd>, +t: I.St, +oks2: List<&2, Bool>) -> Data:
  K.P2(K.P2({nf == 1n+p : Nat}, K.P2(L.Le(1n, k), L.Le(k, bd))), K.P2(K.P2(Kq.Same3(I.Mch.m(mc), m2), Gw.GrantsKept(I.Mch.gs(mc), gs2)),
    K.P2(K.P2({Hq.TagRun(nr, nf, b, us, st, ev, oks) == Tail(how, p, g, vs, I.St.nt(t, ev, oks2)) : Nt.Res}, Hq.Jumped(nr, how, g, vs, I.Env.at(ev, f0), H.Low(), I.Mch.cfg(mc), k)), H.Comes(g, vs, ev, H.Low(), t, m2, gs2, Sure.Last(Iq.Host(nr), True{}, k, I.Mch.cfg(mc), I.Env.most(ev))))))

# the way ends at the start of g
def Here(a: Own.Aim, +p: Nat, +g: Nt.Fn, +vs: List<&2, Nt.Wd>, +t: I.St, +ev: I.Env, +oks2: List<&2, Bool>) -> Data:
  match a:
    case Own.Aim.stop{+x}:
      {P.Stop{p, g, vs, I.St.nt(t, ev, oks2)} == x : P.Stop}
    case _:
      Empty

# The way to a has n jumps. The first hop takes at most bd steps
def Way(n: Nat, +nr: Ck.Rule, +bd: Nat, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +a: Own.Aim, +ev: I.Env, +mc: I.Mch) -> Data:
  match n:
    case 0n:
      K.P2(To(nr, a, Tg.Plain(Hq.TagRun(nr, nf, b, us, st, ev, oks)), I.Env.fs(ev)), Got(nr, bd, a, ev, mc))
    case 1n+m:
      Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Maybe<&2, Nat>>, gs2 => Sigma<&2, &2, Nat, p => Sigma<&2, &2, Isq.How, how => Sigma<&2, &2, Nt.Fn, g => Sigma<&2, &2, List<&2, Nt.Wd>, vs => Sigma<&2, &2, I.St, t => Sigma<&2, &2, List<&2, Bool>, oks2 =>
        K.P2(Arrives(nr, bd, nf, f0, b, us, st, oks, ev, mc, k, m2, gs2, p, how, g, vs, t, oks2), Sigma<&2, &2, Nt.Ins, c => K.P2({Code(nr, g, vs, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>},
          Either<&2, &2, Here(a, p, g, vs, t, ev, oks2), Way(m, nr, Hop.most(I.Env.fs(ev), p), p, g, c, vs, t, oks2, a, ev, Hop.mch(nr, mc, ev, k, m2, gs2))>)>)>>>>>>>>>

def Ways(+nr: Ck.Rule, +bd: Nat, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +a: Own.Aim, +ev: I.Env, +mc: I.Mch) -> Data:
  Sigma<&2, &2, Nat, n => Way(n, nr, bd, nf, f0, b, us, st, oks, a, ev, mc)>

def Walks(+nr: Ck.Rule, +bd: Nat, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +mc: I.Mch) -> Type:
  Sigma<&2, &1, List<&2, Bool>, oks => Ce.P2T(Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), I.Mch.gs(mc), oks), @+a: Own.Aim -> To(nr, a, Tg.Plain(Hq.TagRun(nr, nf, b, us, st, ev, oks)), I.Env.fs(ev)) -> Ways(nr, bd, nf, f0, b, us, st, oks, a, ev, mc))>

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

def to.trap(+nr: Ck.Rule, +bd: Nat, a: Own.Aim, +fs: P.Fs(), +ev: I.Env, +mc: I.Mch, h: To(nr, a, Nt.Res.trap{}, fs), f: Failed(nr, bd, ev, mc)) -> Got(nr, bd, a, ev, mc):
  match a:
    case Own.Aim.stop{+g}:
      h
    case Own.Aim.last{+w, +s}:
      K.ft(Got(nr, bd, Own.Aim.last{w, s}, ev, mc), Equal.cong(Nt.Res, Bool, x => Own.Res.is_ret(x), Nt.Res.ret{w, s}, Nt.Res.trap{}, Equal.sym(Nt.Res, Nt.Res.trap{}, Nt.Res.ret{w, s}, h)))
    case Own.Aim.trap{}:
      f

def to.done(+nr: Ck.Rule, +bd: Nat, a: Own.Aim, +fs: P.Fs(), +w: Nt.Wd, +st: I.St, +ev: I.Env, +mc: I.Mch, +oks: List<&2, Bool>, +us: List<&2, Nt.Wd>, h: To(nr, a, Nt.Res.ret{Nt.Wd.flat{Con{w, us}, 0n}, I.St.nt(st, ev, oks)}, fs), f: Finished(nr, bd, w, ev, I.St{I.St.ws(st), I.St.gs_r(st), I.St.pg(st)}, mc)) -> Got(nr, bd, a, ev, mc):
  match a:
    case Own.Aim.stop{+g}:
      h
    case Own.Aim.last{+v, +s}:
      +e = {h : {Nt.Res.ret{w, I.St.nt(st, ev, oks)} == Nt.Res.ret{v, s} : Nt.Res}}
      %Equal.cong(Nt.Res, Nt.Wd, x => Own.Res.word(x), Nt.Res.ret{w, I.St.nt(st, ev, oks)}, Nt.Res.ret{v, s}, e) : Got(nr, bd, Own.Aim.last{_, s}, ev, mc)
      %Equal.cong(Nt.Res, Nt.State, x => Own.Res.state(x), Nt.Res.ret{w, I.St.nt(st, ev, oks)}, Nt.Res.ret{v, s}, e) : Got(nr, bd, Own.Aim.last{w, _}, ev, mc)
      f
    case Own.Aim.trap{}:
      K.ft(Failed(nr, bd, ev, mc), Equal.cong(Nt.Res, Bool, x => Own.Res.is_ret(x), Nt.Res.ret{w, I.St.nt(st, ev, oks)}, Nt.Res.trap{}, h))

def add(+nr: Ck.Rule, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +k2: Nat) -> {Sure.Steps(Iq.Host(nr), Nat.add(k, k2), I.Mch.cfg(mc), I.Env.most(ev)) == Sure.Steps(Iq.Host(nr), k2, I.Mch.cfg(Iq.Mch.step(nr, mc, ev, k, m2, gs2)), I.Env.most(ev)) : Md.Cfg}:
  Hsq.steps.add(Iq.Host(nr), k, k2, I.Mch.cfg(mc), I.Env.most(ev))

def finished.after(+nr: Ck.Rule, +bd: Nat, +a0: Nat, +w: Nt.Wd, +ev: I.Env, +st: I.St, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +hk: L.Le(k, a0), +s3: Kq.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2), h: Finished(nr, bd, w, ev, st, Iq.Mch.step(nr, mc, ev, k, m2, gs2))) -> Finished(nr, Nat.add(a0, bd), w, ev, st, mc):
  (+k2, (+m3, (+gs3, (+f, (+hk2, (+s4, (+hg2, c))))))) = h
  (Nat.add(k, k2), (m3, (gs3, (f, (Ct.le.add(k, a0, k2, bd, hk, hk2), (Kq.then(I.Mch.m(mc), m2, m3, s4, s3), (Ss.grants.kept.trans(I.Mch.gs(mc), gs2, gs3, hg, hg2),
    (%Equal.sym(Md.Cfg, Sure.Steps(Iq.Host(nr), Nat.add(k, k2), I.Mch.cfg(mc), I.Env.most(ev)), Sure.Steps(Iq.Host(nr), k2, I.Mch.cfg(Iq.Mch.step(nr, mc, ev, k, m2, gs2)), I.Env.most(ev)), add(nr, ev, mc, k, m2, gs2, k2)) : Hq.Before(nr, w, I.Env.at(ev, f), H.Low(), st, m3, gs3, _); c))))))))

def failed.after(+nr: Ck.Rule, +bd: Nat, +a0: Nat, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +hk: L.Le(k, a0), h: Failed(nr, bd, ev, Iq.Mch.step(nr, mc, ev, k, m2, gs2))) -> Failed(nr, Nat.add(a0, bd), ev, mc):
  (+k2, (+hk2, s)) = h
  (Nat.add(k, k2), (Ct.le.add(k, a0, k2, bd, hk, hk2), Hsq.stop.after(Iq.Host(nr), k, k2, I.Mch.cfg(mc), Oc.Outcome.no_result{}, I.Env.qs(ev), I.Env.most(ev), s)))

def got.after(+nr: Ck.Rule, +bd: Nat, +a0: Nat, a: Own.Aim, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +hk: L.Le(k, a0), +s3: Kq.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2), h: Got(nr, bd, a, ev, Iq.Mch.step(nr, mc, ev, k, m2, gs2))) -> Got(nr, Nat.add(a0, bd), a, ev, mc):
  match a:
    case Own.Aim.stop{_}:
      h
    case Own.Aim.last{+w, Nt.State{+w2, +g2, +p2, _, _}}:
      finished.after(nr, bd, a0, w, ev, I.St{w2, g2, p2}, mc, k, m2, gs2, hk, s3, hg, h)
    case Own.Aim.trap{}:
      failed.after(nr, bd, a0, ev, mc, k, m2, gs2, hk, h)

# a way behind k steps of the same hop
def way.after(n: Nat, +nr: Ck.Rule, +bd: Nat, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +a: Own.Aim, +ev: I.Env, +mc: I.Mch, +a0: Nat, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +hk: L.Le(k, a0), +s3: Kq.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2),
  h: Way(n, nr, bd, nf, f0, b, us, st, oks, a, ev, Iq.Mch.step(nr, mc, ev, k, m2, gs2))) -> Way(n, nr, Nat.add(a0, bd), nf, f0, b, us, st, oks, a, ev, mc):
  match n:
    case 0n:
      (t, g) = h
      (t, got.after(nr, bd, a0, a, ev, mc, k, m2, gs2, hk, s3, hg, g))
    case 1n+(+m):
      (+k2, (+m3, (+gs3, (+p, (+how, (+g, (+vs, (+t, (+oks2, (((+en, (+h1, +h2)), ((+s4, +hg2), ((+er, (+ft, (+bk, (+g0, +bf)))), +c))), (+c0, (+ec, +rest)))))))))))) = h
      +e = Sure.last.add(Iq.Host(nr), True{}, k, k2, I.Mch.cfg(mc), I.Env.most(ev), h1)
      (Nat.add(k, k2), (m3, (gs3, (p, (how, (g, (vs, (t, (oks2, (((en, (K.le.trans(1n, k2, Nat.add(k, k2), h1, K.le.right(k, k2)), Ct.le.add(k, a0, k2, bd, hk, h2))), ((Kq.then(I.Mch.m(mc), m2, m3, s4, s3), Ss.grants.kept.trans(I.Mch.gs(mc), gs2, gs3, hg, hg2)), ((er, (ft, (bk, (g0, Isq.before.add(Iq.Host(nr), how, I.Env.n(I.Env.at(ev, f0)), I.Env.two(ev), I.Env.top(ev), 1n, bk, I.Mch.cfg(mc), k, k2, 4294967295, Sp.Streams{g0, I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev), bf))))),
        (%Equal.sym(Md.Cfg, Sure.Last(Iq.Host(nr), True{}, Nat.add(k, k2), I.Mch.cfg(mc), I.Env.most(ev)), Sure.Last(Iq.Host(nr), True{}, k2, Sure.Steps(Iq.Host(nr), k, I.Mch.cfg(mc), I.Env.most(ev)), I.Env.most(ev)), e) : H.Comes(g, vs, ev, H.Low(), t, m3, gs3, _); c)))),
        (c0, (ec, (%Equal.sym(Md.Cfg, Sure.Last(Iq.Host(nr), True{}, Nat.add(k, k2), I.Mch.cfg(mc), I.Env.most(ev)), Sure.Last(Iq.Host(nr), True{}, k2, Sure.Steps(Iq.Host(nr), k, I.Mch.cfg(mc), I.Env.most(ev)), I.Env.most(ev)), e) :
          Either<&2, &2, Here(a, p, g, vs, t, ev, oks2), Way(m, nr, Hop.most(I.Env.fs(ev), p), p, g, c0, vs, t, oks2, a, ev, I.Mch{_, m3, gs3})>; rest)))))))))))))

# the word w of the run, k steps behind c
def Done(+nr: Ck.Rule, +w: Nt.Wd, +ev: I.Env, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +k: Nat, +c: Md.Cfg) -> Data:
  Sigma<&2, &2, Nt.Wd, v => Sigma<&2, &2, List<&2, Nt.Wd>, us => K.P2({Nt.Wd.flat{Con{v, us}, 0n} == w : Nt.Wd}, Hq.Before(nr, v, ev, H.Low(), st, m, gs, Sure.Steps(Iq.Host(nr), k, c, I.Env.most(ev))))>>

def Next(+nr: Ck.Rule, +w: Nt.Wd, +ev: I.Env, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +k: Nat, +c: Md.Cfg) -> Data:
  Sigma<&2, &2, Isq.How, how => Sigma<&2, &2, Nt.Fn, f => Sigma<&2, &2, List<&2, Nt.Wd>, us => Sigma<&2, &2, Nat, p => K.P2({Nt.Wd.flat{Con{Hq.Hop.word(Hq.Hop{how, f}), us}, 1n+p} == w : Nt.Wd},
    K.P2(Hq.Jumped(nr, how, f, us, ev, H.Low(), c, k), H.Comes(f, us, ev, H.Low(), st, m, gs, Sure.Last(Iq.Host(nr), True{}, k, c, I.Env.most(ev)))))>>>>

def Where(+nr: Ck.Rule, +w: Nt.Wd, +ev: I.Env, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +k: Nat, +c: Md.Cfg) -> Data:
  Either<&2, &2, Done(nr, w, ev, st, m, gs, k, c), Next(nr, w, ev, st, m, gs, k, c)>

def word.with(how: Isq.How, +f: Nt.Fn, +some: Bool) -> {Hq.Hop.word(Hq.Hop{Isq.How.with(how, some), f}) == Hq.Hop.word(Hq.Hop{how, f}) : Nt.Wd}:
  match how:
    case Isq.How.jump{_, _}:
      {==}
    case Isq.How.goto{_, _}:
      {==}

def ends.hop(+nr: Ck.Rule, x: Maybe<&2, Hq.Hop>, +v: Nt.Wd, +e: {Hq.Hop.of(v) == x : Maybe<&2, Hq.Hop>}, +vs: List<&2, Nt.Wd>, +p: Nat, +ev: I.Env, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +k: Nat, +c: Md.Cfg,
  h: Hq.There.hop(nr, x, vs, ev, H.Low(), st, m, gs, k, c)) -> Where(nr, Nt.Wd.flat{Con{v, vs}, 1n+p}, ev, st, m, gs, k, c):
  match x:
    case Some{Hq.Hop{+how, +f}}:
      Inr{(Isq.How.with(how, Isq.How.any(vs)), (f, (vs, (p, (Equal.cong(Nt.Wd, Nt.Wd, z => Nt.Wd.flat{Con{z, vs}, 1n+p}, Hq.Hop.word(Hq.Hop{Isq.How.with(how, Isq.How.any(vs)), f}), v, Equal.trans(Nt.Wd, Hq.Hop.word(Hq.Hop{Isq.How.with(how, Isq.How.any(vs)), f}), Hq.Hop.word(Hq.Hop{how, f}), v, word.with(how, f, Isq.How.any(vs)), Hq.hop.is(v, Hq.Hop{how, f}, e))), h)))))}
    case None{}:
      Empty.absurd(Where(nr, Nt.Wd.flat{Con{v, vs}, 1n+p}, ev, st, m, gs, k, c), h)

def ends.at(+nr: Ck.Rule, n: Nat, us: List<&2, Nt.Wd>, +ev: I.Env, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +k: Nat, +c: Md.Cfg, h: Hq.There.at(nr, n, us, ev, H.Low(), st, m, gs, k, c)) -> Where(nr, Nt.Wd.flat{us, n}, ev, st, m, gs, k, c):
  match n us:
    case 0n Con{+v, +vs}:
      Inl{(v, (vs, ({==}, h)))}
    case 0n Nil{}:
      Empty.absurd(Where(nr, Nt.Wd.flat{Nil{}, 0n}, ev, st, m, gs, k, c), h)
    case 1n+(+p) Con{+v, +vs}:
      ends.hop(nr, Hq.Hop.of(v), v, {==}, vs, p, ev, st, m, gs, k, c, h)
    case 1n+(+p) Nil{}:
      Empty.absurd(Where(nr, Nt.Wd.flat{Nil{}, 1n+p}, ev, st, m, gs, k, c), h)

def ends.of(+nr: Ck.Rule, w: Nt.Wd, +ev: I.Env, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +k: Nat, +c: Md.Cfg, h: Hq.There(nr, w, ev, H.Low(), st, m, gs, k, c)) -> Where(nr, w, ev, st, m, gs, k, c):
  match w:
    case Nt.Wd.flat{+us, +n}:
      ends.at(nr, n, us, ev, st, m, gs, k, c, h)
    case Nt.Wd.ptr{+a1, +a2, +a3, +a4}:
      Empty.absurd(Where(nr, Nt.Wd.ptr{a1, a2, a3, a4}, ev, st, m, gs, k, c), h)
    case Nt.Wd.ctor{+a1}:
      Empty.absurd(Where(nr, Nt.Wd.ctor{a1}, ev, st, m, gs, k, c), h)
    case Nt.Wd.odd{+a1}:
      Empty.absurd(Where(nr, Nt.Wd.odd{a1}, ev, st, m, gs, k, c), h)
    case Nt.Wd.lab{+a1}:
      Empty.absurd(Where(nr, Nt.Wd.lab{a1}, ev, st, m, gs, k, c), h)
    case Nt.Wd.rfl{}:
      Empty.absurd(Where(nr, Nt.Wd.rfl{}, ev, st, m, gs, k, c), h)
    case Nt.Wd.opq{}:
      Empty.absurd(Where(nr, Nt.Wd.opq{}, ev, st, m, gs, k, c), h)
    case Nt.Wd.nil{}:
      Empty.absurd(Where(nr, Nt.Wd.nil{}, ev, st, m, gs, k, c), h)
    case Nt.Wd.nat{+a1}:
      Empty.absurd(Where(nr, Nt.Wd.nat{a1}, ev, st, m, gs, k, c), h)
    case Nt.Wd.word{+a1, +a2}:
      Empty.absurd(Where(nr, Nt.Wd.word{a1, a2}, ev, st, m, gs, k, c), h)
    case Nt.Wd.u32{+a1}:
      Empty.absurd(Where(nr, Nt.Wd.u32{a1}, ev, st, m, gs, k, c), h)
    case Nt.Wd.fun{+a1}:
      Empty.absurd(Where(nr, Nt.Wd.fun{a1}, ev, st, m, gs, k, c), h)
    case Nt.Wd.exp{+a1}:
      Empty.absurd(Where(nr, Nt.Wd.exp{a1}, ev, st, m, gs, k, c), h)
    case Nt.Wd.none{}:
      Empty.absurd(Where(nr, Nt.Wd.none{}, ev, st, m, gs, k, c), h)
    case Nt.Wd.hdr{+a1, +a2}:
      Empty.absurd(Where(nr, Nt.Wd.hdr{a1, a2}, ev, st, m, gs, k, c), h)
    case Nt.Wd.fwd{+a1}:
      Empty.absurd(Where(nr, Nt.Wd.fwd{a1}, ev, st, m, gs, k, c), h)
    case Nt.Wd.adr{+a1}:
      Empty.absurd(Where(nr, Nt.Wd.adr{a1}, ev, st, m, gs, k, c), h)
    case Nt.Wd.num{+a1}:
      Empty.absurd(Where(nr, Nt.Wd.num{a1}, ev, st, m, gs, k, c), h)
    case Nt.Wd.arr{+a1, +a2, +a3, +a4}:
      Empty.absurd(Where(nr, Nt.Wd.arr{a1, a2, a3, a4}, ev, st, m, gs, k, c), h)
    case Nt.Wd.slot{+a1, +a2}:
      Empty.absurd(Where(nr, Nt.Wd.slot{a1, a2}, ev, st, m, gs, k, c), h)
    case Nt.Wd.raw{+a1}:
      Empty.absurd(Where(nr, Nt.Wd.raw{a1}, ev, st, m, gs, k, c), h)

def Goes(+nr: Ck.Rule, +p: Nat, +ev: I.Env) -> Type:
  @+f: Nt.Fn -> @+us: List<&2, Nt.Wd> -> @+b: Nt.Ins -> @+st: I.St -> @+mc: I.Mch -> Fit(nr, ev, I.Mch.m(mc)) -> {Code(nr, f, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>} ->
    H.Comes(f, us, ev, H.Low(), st, I.Mch.m(mc), I.Mch.gs(mc), I.Mch.cfg(mc)) -> Walks(nr, Hop.most(I.Env.fs(ev), p), p, f, b, us, st, ev, mc)

def Later(+nr: Ck.Rule, +nf: Nat, +ev: I.Env) -> Type:
  @+p: Nat -> {nf == 1n+p : Nat} -> Goes(nr, p, ev)

def To.cong(+nr: Ck.Rule, +a: Own.Aim, +fs: P.Fs(), -x: Nt.Res, -y: Nt.Res, e: {x == y : Nt.Res}, h: To(nr, a, x, fs)) -> To(nr, a, y, fs):
  %e : To(nr, a, _, fs)
  h

# what holds of the run of ../../../../Compiler/Native/proofs/checked_hop.bend
def bare(+nr: Ck.Rule, +a: Own.Aim, +p: Nat, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +oks: List<&2, Bool>, h: To(nr, a, Hoc.run(nr, p, b, us, I.St.nt(st, ev, oks), I.Env.fs(ev)), I.Env.fs(ev))) -> To(nr, a, Tg.Plain(Hq.TagRun(nr, p, b, us, st, ev, oks)), I.Env.fs(ev)):
  To.cong(nr, a, I.Env.fs(ev), Hoc.run(nr, p, b, us, I.St.nt(st, ev, oks), I.Env.fs(ev)), Tg.Plain(Hq.TagRun(nr, p, b, us, st, ev, oks)), Tg.plain(nr, p, b, us, I.St.nt(st, ev, oks), I.Env.fs(ev)), h)

# one hop more in front of the way
def tail.on(+nr: Ck.Rule, +bd: Nat, +a: Own.Aim, +nf: Nat, +f0: Nt.Fn, +b0: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +p: Nat, +how: Isq.How, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st2: I.St, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +oks2: List<&2, Bool>,
  +e: {Code(nr, f, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>}, +r: Arrives(nr, bd, nf, f0, b0, vs, st, oks, ev, mc, k, m2, gs2, p, how, f, us, st2, oks2),
  h: Ways(nr, Hop.most(I.Env.fs(ev), p), p, f, b, us, st2, oks2, a, ev, Hop.mch(nr, mc, ev, k, m2, gs2))) -> Ways(nr, bd, nf, f0, b0, vs, st, oks, a, ev, mc):
  (+n, w) = h
  (1n+n, (k, (m2, (gs2, (p, (how, (f, (us, (st2, (oks2, (r, (b, (e, Inr{w})))))))))))))

def tail.stop(+hit: Bool, +g: P.Stop, +nr: Ck.Rule, +bd: Nat, +nf: Nat, +f0: Nt.Fn, +b0: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +p: Nat, +how: Isq.How, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st2: I.St, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +oks2: List<&2, Bool>,
  +e: {Code(nr, f, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>}, +r: Arrives(nr, bd, nf, f0, b0, vs, st, oks, ev, mc, k, m2, gs2, p, how, f, us, st2, oks2),
  z: P.Pick(hit, {P.Stop{p, f, us, I.St.nt(st2, ev, oks2)} == g : P.Stop}, Pc.Passes(nr, p, b, us, I.St.nt(st2, ev, oks2), I.Env.fs(ev), g)),
  sub: To(nr, Own.Aim.stop{g}, Tg.Plain(Hq.TagRun(nr, p, b, us, st2, ev, oks2)), I.Env.fs(ev)) -> Ways(nr, Hop.most(I.Env.fs(ev), p), p, f, b, us, st2, oks2, Own.Aim.stop{g}, ev, Hop.mch(nr, mc, ev, k, m2, gs2))) -> Ways(nr, bd, nf, f0, b0, vs, st, oks, Own.Aim.stop{g}, ev, mc):
  match hit:
    case True{}:
      (1n, (k, (m2, (gs2, (p, (how, (f, (us, (st2, (oks2, (r, (b, (e, Inl{z})))))))))))))
    case False{}:
      tail.on(nr, bd, Own.Aim.stop{g}, nf, f0, b0, vs, st, oks, p, how, f, us, b, st2, ev, mc, k, m2, gs2, oks2, e, r, sub(bare(nr, Own.Aim.stop{g}, p, b, us, st2, ev, oks2, Hoc.comes(nr, p, b, us, I.St.nt(st2, ev, oks2), I.Env.fs(ev), g, z))))

def tail.in(+g: P.Stop, +nr: Ck.Rule, +bd: Nat, +nf: Nat, +f0: Nt.Fn, +b0: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +p: Nat, +how: Isq.How, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st2: I.St, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +oks2: List<&2, Bool>,
  +e: {Code(nr, f, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>}, +r: Arrives(nr, bd, nf, f0, b0, vs, st, oks, ev, mc, k, m2, gs2, p, how, f, us, st2, oks2),
  h: Hoc.Enter(nr, p, f, us, I.St.nt(st2, ev, oks2), I.Env.fs(ev), g), sub: To(nr, Own.Aim.stop{g}, Tg.Plain(Hq.TagRun(nr, p, b, us, st2, ev, oks2)), I.Env.fs(ev)) -> Ways(nr, Hop.most(I.Env.fs(ev), p), p, f, b, us, st2, oks2, Own.Aim.stop{g}, ev, Hop.mch(nr, mc, ev, k, m2, gs2))) -> Ways(nr, bd, nf, f0, b0, vs, st, oks, Own.Aim.stop{g}, ev, mc):
  (+b2, (e2, (+hit, z))) = h
  +eb = K.some.inj(Nt.Ins, b2, b, Equal.trans(Maybe<&2, Nt.Ins>, Some{b2}, Code(nr, f, us, I.Env.fs(ev)), Some{b}, Equal.sym(Maybe<&2, Nt.Ins>, Code(nr, f, us, I.Env.fs(ev)), Some{b2}, e2), e))
  tail.stop(hit, g, nr, bd, nf, f0, b0, vs, st, oks, p, how, f, us, b, st2, ev, mc, k, m2, gs2, oks2, e, r, (%eb : P.Pick(hit, {P.Stop{p, f, us, I.St.nt(st2, ev, oks2)} == g : P.Stop}, Pc.Passes(nr, p, _, us, I.St.nt(st2, ev, oks2), I.Env.fs(ev), g)); z), sub)

def whole(+nr: Ck.Rule, +p: Nat, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +s: Nt.State, +fs: P.Fs(), +x: Nt.Res, +e: {Code(nr, f, us, fs) == Some{b} : Maybe<&2, Nt.Ins>}, h: {Pc.Fn.run(nr, p, f, us, s, fs) == x : Nt.Res}) -> {Hoc.Last(nr, Hoc.run(nr, p, b, us, s, fs), fs) == x : Nt.Res}:
  Equal.trans(Nt.Res, Hoc.Last(nr, Hoc.run(nr, p, b, us, s, fs), fs), Ck.Ins.run(nr, p, b, us, s, fs), x, Equal.sym(Nt.Res, Ck.Ins.run(nr, p, b, us, s, fs), Hoc.Last(nr, Hoc.run(nr, p, b, us, s, fs), fs), Hoc.last(nr, p, b, us, s, fs)),
    (%e : {Nt.Res.code(_, c => Ck.Ins.run(nr, p, c, us, s, fs)) == x : Nt.Res}; h))

def tail(+nr: Ck.Rule, +bd: Nat, a: Own.Aim, +nf: Nat, +f0: Nt.Fn, +b0: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +p: Nat, +how: Isq.How, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st2: I.St, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +oks2: List<&2, Bool>,
  +e: {Code(nr, f, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>}, +r: Arrives(nr, bd, nf, f0, b0, vs, st, oks, ev, mc, k, m2, gs2, p, how, f, us, st2, oks2),
  h: To(nr, a, Ho.tail(p, f, us, I.St.nt(st2, ev, oks2)), I.Env.fs(ev)), sub: To(nr, a, Tg.Plain(Hq.TagRun(nr, p, b, us, st2, ev, oks2)), I.Env.fs(ev)) -> Ways(nr, Hop.most(I.Env.fs(ev), p), p, f, b, us, st2, oks2, a, ev, Hop.mch(nr, mc, ev, k, m2, gs2))) -> Ways(nr, bd, nf, f0, b0, vs, st, oks, a, ev, mc):
  match a:
    case Own.Aim.stop{+g}:
      tail.in(g, nr, bd, nf, f0, b0, vs, st, oks, p, how, f, us, b, st2, ev, mc, k, m2, gs2, oks2, e, r, h, sub)
    case Own.Aim.last{+w, +s}:
      tail.on(nr, bd, Own.Aim.last{w, s}, nf, f0, b0, vs, st, oks, p, how, f, us, b, st2, ev, mc, k, m2, gs2, oks2, e, r, sub(bare(nr, Own.Aim.last{w, s}, p, b, us, st2, ev, oks2, whole(nr, p, f, us, b, I.St.nt(st2, ev, oks2), I.Env.fs(ev), Nt.Res.ret{w, s}, e, h))))
    case Own.Aim.trap{}:
      tail.on(nr, bd, Own.Aim.trap{}, nf, f0, b0, vs, st, oks, p, how, f, us, b, st2, ev, mc, k, m2, gs2, oks2, e, r, sub(bare(nr, Own.Aim.trap{}, p, b, us, st2, ev, oks2, whole(nr, p, f, us, b, I.St.nt(st2, ev, oks2), I.Env.fs(ev), Nt.Res.trap{}, e, h))))

def tail.none(+nr: Ck.Rule, a: Own.Aim, +p: Nat, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +s: Nt.State, +fs: P.Fs(), +e: {Code(nr, f, us, fs) == None{} : Maybe<&2, Nt.Ins>}, -G: Type, h: To(nr, a, Ho.tail(p, f, us, s), fs)) -> G:
  match a:
    case Own.Aim.stop{+g}:
      (+b, (e2, _)) = h
      K.none.some(Nt.Ins, G, b, Equal.trans(Maybe<&2, Nt.Ins>, None{}, Code(nr, f, us, fs), Some{b}, Equal.sym(Maybe<&2, Nt.Ins>, Code(nr, f, us, fs), None{}, e), e2))
    case Own.Aim.last{+w, +x}:
      Own.ends.not(G, Nt.Res.wrong{}, Nt.Res.ret{w, x}, (%e : {Nt.Res.code(_, c => Ck.Ins.run(nr, p, c, us, s, fs)) == Nt.Res.ret{w, x} : Nt.Res}; h), {==}, {==})
    case Own.Aim.trap{}:
      Own.ends.not(G, Nt.Res.wrong{}, Nt.Res.trap{}, (%e : {Nt.Res.code(_, c => Ck.Ins.run(nr, p, c, us, s, fs)) == Nt.Res.trap{} : Nt.Res}; h), {==}, {==})

def to.tail(+nr: Ck.Rule, +a: Own.Aim, +nf: Nat, +b0: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +oks: List<&2, Bool>, +how: Isq.How, +p: Nat, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +st2: I.St, +oks2: List<&2, Bool>,
  e: {Hq.TagRun(nr, nf, b0, vs, st, ev, oks) == Tail(how, p, f, us, I.St.nt(st2, ev, oks2)) : Nt.Res}, h: To(nr, a, Tg.Plain(Hq.TagRun(nr, nf, b0, vs, st, ev, oks)), I.Env.fs(ev))) -> To(nr, a, Ho.tail(p, f, us, I.St.nt(st2, ev, oks2)), I.Env.fs(ev)):
  To.cong(nr, a, I.Env.fs(ev), Tg.Plain(Hq.TagRun(nr, nf, b0, vs, st, ev, oks)), Ho.tail(p, f, us, I.St.nt(st2, ev, oks2)),
    Equal.trans(Nt.Res, Tg.Plain(Hq.TagRun(nr, nf, b0, vs, st, ev, oks)), Tg.Plain(Tail(how, p, f, us, I.St.nt(st2, ev, oks2))), Ho.tail(p, f, us, I.St.nt(st2, ev, oks2)),
      Equal.cong(Nt.Res, Nt.Res, r => Tg.Plain(r), Hq.TagRun(nr, nf, b0, vs, st, ev, oks), Tail(how, p, f, us, I.St.nt(st2, ev, oks2)), e), tail.bare(how, p, f, us, I.St.nt(st2, ev, oks2))), h)

def walk.join(+nr: Ck.Rule, +bd: Nat, +nf: Nat, +p: Nat, +how: Isq.How, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +st2: I.St, +f0: Nt.Fn, +b0: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +oks1: List<&2, Bool>, +b: Nt.Ins,
  +e: {Code(nr, f, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>}, +en: {nf == 1n+p : Nat}, +ho: Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), I.Mch.gs(mc), oks1), +s3: Kq.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2), +h1: L.Le(1n, k), +h2: L.Le(k, bd),
  +c: H.Comes(f, us, ev, H.Low(), st2, m2, gs2, Sure.Last(Iq.Host(nr), True{}, k, I.Mch.cfg(mc), I.Env.most(ev))),
  er: @+tl: List<&2, Bool> -> {Hq.TagRun(nr, nf, b0, vs, st, ev, List.append(&2, Bool, oks1, tl)) == Tail(how, p, f, us, I.St.nt(st2, ev, tl)) : Nt.Res}, +bf: Hq.Jumped(nr, how, f, us, I.Env.at(ev, f0), H.Low(), I.Mch.cfg(mc), k), sub: Walks(nr, Hop.most(I.Env.fs(ev), p), p, f, b, us, st2, ev, Hop.mch(nr, mc, ev, k, m2, gs2))) -> Walks(nr, bd, nf, f0, b0, vs, st, ev, mc):
  (+oks2, (ho2, go)) = sub
  +er2 = er(oks2)
  (List.append(&2, Bool, oks1, oks2), (I.open_all.app(I.Env.most(ev), I.Mch.gs(mc), gs2, oks1, oks2, hg, ho, ho2), +a => h =>
    tail(nr, bd, a, nf, f0, b0, vs, st, List.append(&2, Bool, oks1, oks2), p, how, f, us, b, st2, ev, mc, k, m2, gs2, oks2, e, ((en, (h1, h2)), ((s3, hg), ((er2, bf), c))),
      to.tail(nr, a, nf, b0, vs, st, ev, List.append(&2, Bool, oks1, oks2), how, p, f, us, st2, oks2, er2, h), go(a))))

def walk.next(+nr: Ck.Rule, co: Maybe<&2, Nt.Ins>, +bd: Nat, +nf: Nat, +p: Nat, +how: Isq.How, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +st2: I.St, +f0: Nt.Fn, +b0: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +oks1: List<&2, Bool>,
  +e: {Code(nr, f, us, I.Env.fs(ev)) == co : Maybe<&2, Nt.Ins>}, +en: {nf == 1n+p : Nat}, +pe: Fit(nr, ev, I.Mch.m(mc)), +ho: Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), I.Mch.gs(mc), oks1), +s3: Kq.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2), +sp: L.Le(nf, Nat.add(k, p)), +h2: L.Le(k, bd),
  +c: H.Comes(f, us, ev, H.Low(), st2, m2, gs2, Sure.Last(Iq.Host(nr), True{}, k, I.Mch.cfg(mc), I.Env.most(ev))),
  er: @+tl: List<&2, Bool> -> {Hq.TagRun(nr, nf, b0, vs, st, ev, List.append(&2, Bool, oks1, tl)) == Tail(how, p, f, us, I.St.nt(st2, ev, tl)) : Nt.Res}, +bf: Hq.Jumped(nr, how, f, us, I.Env.at(ev, f0), H.Low(), I.Mch.cfg(mc), k), ih: Later(nr, nf, ev)) -> Walks(nr, bd, nf, f0, b0, vs, st, ev, mc):
  match co:
    case None{}:
      (oks1, (ho, +a => h => tail.none(nr, a, p, f, us, I.St.nt(st2, ev, Nil{}), I.Env.fs(ev), e, Ways(nr, bd, nf, f0, b0, vs, st, oks1, a, ev, mc),
        to.tail(nr, a, nf, b0, vs, st, ev, List.append(&2, Bool, oks1, Nil{}), how, p, f, us, st2, Nil{}, er(Nil{}),
          (%Equal.sym(List<&2, Bool>, List.append(&2, Bool, oks1, Nil{}), oks1, K.app.nil(Bool, oks1)) : To(nr, a, Tg.Plain(Hq.TagRun(nr, nf, b0, vs, st, ev, _)), I.Env.fs(ev)); h)))))
    case Some{+b}:
      walk.join(nr, bd, nf, p, how, f, us, st2, f0, b0, vs, st, ev, mc, k, m2, gs2, oks1, b, e, en, ho, s3, hg, Own.steps.one(nf, k, p, en, sp), h2, c, er, bf,
        ih(p)(en)(f)(us)(b)(st2)(Hop.mch(nr, mc, ev, k, m2, gs2))(fit.on(nr, ev, I.Mch.m(mc), m2, s3, pe))(e)(c))

def walk.tail(+nr: Ck.Rule, +bd: Nat, +nf: Nat, +p: Nat, +how: Isq.How, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +st2: I.St, +f0: Nt.Fn, +b0: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +oks1: List<&2, Bool>,
  sp: K.P2({nf == 1n+p : Nat}, L.Le(nf, Nat.add(k, p))), +pe: Fit(nr, ev, I.Mch.m(mc)), +ho: Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), I.Mch.gs(mc), oks1), +s3: Kq.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2), +h2: L.Le(k, bd),
  +c: H.Comes(f, us, ev, H.Low(), st2, m2, gs2, Sure.Last(Iq.Host(nr), True{}, k, I.Mch.cfg(mc), I.Env.most(ev))),
  er: @+tl: List<&2, Bool> -> {Hq.TagRun(nr, nf, b0, vs, st, ev, List.append(&2, Bool, oks1, tl)) == Tail(how, p, f, us, I.St.nt(st2, ev, tl)) : Nt.Res}, +bf: Hq.Jumped(nr, how, f, us, I.Env.at(ev, f0), H.Low(), I.Mch.cfg(mc), k), ih: Later(nr, nf, ev)) -> Walks(nr, bd, nf, f0, b0, vs, st, ev, mc):
  (+en, +le) = sp
  walk.next(nr, Code(nr, f, us, I.Env.fs(ev)), bd, nf, p, how, f, us, st2, f0, b0, vs, st, ev, mc, k, m2, gs2, oks1, {==}, en, pe, ho, s3, hg, le, h2, c, er, bf, ih)

def walk.end(+nr: Ck.Rule, +bd: Nat, +nf: Nat, +f0: Nt.Fn, +b0: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +mc: I.Mch, +ws2: List<&2, Nt.Wd>, +gs_r2: List<&2, Nt.Wd>, +pg2: Nat, +k: Nat, +m2: Mm.Buffers, +gs2: List<&2, Maybe<&2, Nat>>, +oks: List<&2, Bool>, +w: Nt.Wd,
  +pe: Fit(nr, ev, I.Mch.m(mc)), +ho: Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), I.Mch.gs(mc), oks), +s3: Kq.Same3(I.Mch.m(mc), m2), +hg: Gw.GrantsKept(I.Mch.gs(mc), gs2), +h2: L.Le(k, bd), sp: H.Spent(w, nf, k), wh: Where(nr, w, I.Env.at(ev, f0), I.St{ws2, gs_r2, pg2}, m2, gs2, k, I.Mch.cfg(mc)),
  er: @+tl: List<&2, Bool> -> {Hq.TagRun(nr, nf, b0, vs, st, ev, List.append(&2, Bool, oks, tl)) == Nt.Res.ret{w, Nt.State{ws2, gs_r2, pg2, Md.Max(I.Env.most(ev)), tl}} : Nt.Res}, ih: Later(nr, nf, ev)) -> Walks(nr, bd, nf, f0, b0, vs, st, ev, mc):
  match wh:
    case Inl{Tuple{+v, Tuple{+us, Tuple{+ew, bf}}}}:
      +er2 = er(Nil{})
      (oks, (ho, +a => +h => (0n, (h, to.done(nr, bd, a, I.Env.fs(ev), v, I.St{ws2, gs_r2, pg2}, ev, mc, Nil{}, us,
        To.cong(nr, a, I.Env.fs(ev), Tg.Plain(Hq.TagRun(nr, nf, b0, vs, st, ev, List.append(&2, Bool, oks, Nil{}))), Nt.Res.ret{Nt.Wd.flat{Con{v, us}, 0n}, Nt.State{ws2, gs_r2, pg2, Md.Max(I.Env.most(ev)), Nil{}}},
          Equal.cong(Nt.Res, Nt.Res, r => Tg.Plain(r), Hq.TagRun(nr, nf, b0, vs, st, ev, List.append(&2, Bool, oks, Nil{})), Nt.Res.ret{Nt.Wd.flat{Con{v, us}, 0n}, Nt.State{ws2, gs_r2, pg2, Md.Max(I.Env.most(ev)), Nil{}}}, %Equal.sym(Nt.Wd, Nt.Wd.flat{Con{v, us}, 0n}, w, ew) : {Hq.TagRun(nr, nf, b0, vs, st, ev, List.append(&2, Bool, oks, Nil{})) == Nt.Res.ret{_, Nt.State{ws2, gs_r2, pg2, Md.Max(I.Env.most(ev)), Nil{}}} : Nt.Res}; er2),
          (%Equal.sym(List<&2, Bool>, List.append(&2, Bool, oks, Nil{}), oks, K.app.nil(Bool, oks)) : To(nr, a, Tg.Plain(Hq.TagRun(nr, nf, b0, vs, st, ev, _)), I.Env.fs(ev)); h)),
        (k, (m2, (gs2, (f0, (h2, (s3, (hg, bf))))))))))))
    case Inr{Tuple{+how, Tuple{+f, Tuple{+us, Tuple{+p, Tuple{+ew, Tuple{+bf, +cm2}}}}}}}:
      walk.tail(nr, bd, nf, p, how, f, us, I.St{ws2, gs_r2, pg2}, f0, b0, vs, st, ev, mc, k, m2, gs2, oks, (%Equal.sym(Nt.Wd, Nt.Wd.flat{Con{Hq.Hop.word(Hq.Hop{how, f}), us}, 1n+p}, w, ew) : H.Spent(_, nf, k); sp), pe, ho, s3, hg, h2,
        Own.comes.back(f, us, ev, f0, I.St{ws2, gs_r2, pg2}, m2, gs2, Sure.Last(Iq.Host(nr), True{}, k, I.Mch.cfg(mc), I.Env.most(ev)), cm2),
        +tl => (%Equal.sym(Nt.Wd, Nt.Wd.flat{Con{Hq.Hop.word(Hq.Hop{how, f}), us}, 1n+p}, w, ew) : {Hq.TagRun(nr, nf, b0, vs, st, ev, List.append(&2, Bool, oks, tl)) == Nt.Res.ret{_, Nt.State{ws2, gs_r2, pg2, Md.Max(I.Env.most(ev)), tl}} : Nt.Res}; er(tl)), bf, ih)

def walk.done(+nr: Ck.Rule, +bound: Nat, +nf: Nat, +f0: Nt.Fn, +b0: Nt.Ins, +vs: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +mc: I.Mch, +pe: Fit(nr, ev, I.Mch.m(mc)), res: Hq.ExecOut(nr, bound, nf, I.Env.at(ev, f0), H.Low(), b0, vs, st, mc), ih: Later(nr, nf, ev)) -> Walks(nr, bound, nf, f0, b0, vs, st, ev, mc):
  match res:
    case Tuple{+oks, Inl{Tuple{+ho, +ew}}}:
      (oks, (ho, +a => h => to.wrong(nr, a, I.Env.fs(ev), Ways(nr, bound, nf, f0, b0, vs, st, oks, a, ev, mc), To.cong(nr, a, I.Env.fs(ev), Tg.Plain(Hq.TagRun(nr, nf, b0, vs, st, ev, oks)), Nt.Res.wrong{}, Equal.cong(Nt.Res, Nt.Res, r => Tg.Plain(r), Hq.TagRun(nr, nf, b0, vs, st, ev, oks), Nt.Res.wrong{}, ew), h))))
    case Tuple{+oks, Inr{Inl{Tuple{+ho, +em}}}}:
      (oks, (ho, +a => h => to.more(nr, a, I.Env.fs(ev), Ways(nr, bound, nf, f0, b0, vs, st, oks, a, ev, mc), To.cong(nr, a, I.Env.fs(ev), Tg.Plain(Hq.TagRun(nr, nf, b0, vs, st, ev, oks)), Nt.Res.more{}, Equal.cong(Nt.Res, Nt.Res, r => Tg.Plain(r), Hq.TagRun(nr, nf, b0, vs, st, ev, oks), Nt.Res.more{}, em), h))))
    case Tuple{+oks, Inr{Inr{Inl{Tuple{+ho, Tuple{+et, Tuple{+k, Tuple{+hk, +stop}}}}}}}}:
      (oks, (ho, +a => +h => (0n, (h, to.trap(nr, bound, a, I.Env.fs(ev), ev, mc, To.cong(nr, a, I.Env.fs(ev), Tg.Plain(Hq.TagRun(nr, nf, b0, vs, st, ev, oks)), Nt.Res.trap{}, Equal.cong(Nt.Res, Nt.Res, r => Tg.Plain(r), Hq.TagRun(nr, nf, b0, vs, st, ev, oks), Nt.Res.trap{}, et), h), (k, (hk, stop)))))))
    case Tuple{+oks, Inr{Inr{Inr{Tuple{+w, Tuple{+ws2, Tuple{+gs_r2, Tuple{+pg2, Tuple{+k, Tuple{+m2, Tuple{+gs2, Tuple{Tuple{+hk, Tuple{+hg, Tuple{+ho, Tuple{+s3, Tuple{sp, th}}}}}, er}}}}}}}}}}}}:
      walk.end(nr, bound, nf, f0, b0, vs, st, ev, mc, ws2, gs_r2, pg2, k, m2, gs2, oks, w, pe, ho, s3, hg, hk, sp, ends.of(nr, w, I.Env.at(ev, f0), I.St{ws2, gs_r2, pg2}, m2, gs2, k, I.Mch.cfg(mc), th), er, ih)

def Led(+nr: Ck.Rule, +us: List<&2, Nt.Wd>, +bank: Bool, +st: I.St, +ev: I.Env, +mc: I.Mch, +to: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => K.P2(L.Le(k, 2n), K.P2(Kq.Same3(I.Mch.m(mc), m2), K.P2(H.SI(ev, H.Low(), bank, us, st, m2), H.AtF(ev, H.Low(), bank, Iq.Mch.step(nr, mc, ev, k, m2, I.Mch.gs(mc)), U32.add(to, 1)))))>>

def led.go(+nr: Ck.Rule, +d: U32, +us: List<&2, Nt.Wd>, +bank: Bool, +st: I.St, +ev: I.Env, +mc: I.Mch, +at0: U32, +si: H.SI(ev, H.Low(), bank, us, st, I.Mch.m(mc)),
  h: Ldq.GoKeep(Iq.Host(nr), I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), Nt.State{I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), Nil{}}, us, H.Cal.saved(H.Low()), bank, U32.add(U32.add(at0, 1), d), I.Mch.cfg(mc), I.Mch.m(mc), 4294967295, Sp.Streams{I.Mch.gs(mc), I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev))) -> Led(nr, us, bank, st, ev, mc, U32.add(at0, d)):
  (+k, (+m2, (_, (hk, (+s3, (s125, (hi2, at2))))))) = h
  (k, (m2, (hk, (s3, (Is.state_inv.of_same125(I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), us, us, H.Cal.saved(H.Low()), H.Cal.saved(H.Low()), bank, bank, I.Mch.m(mc), m2, I.Env.most(ev), s125, hi2, si),
    (%Ld.swap(at0, d) : H.AtF(ev, H.Low(), bank, Iq.Mch.step(nr, mc, ev, k, m2, I.Mch.gs(mc)), _); at2))))))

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
      (0n, (I.Mch.m(mc), ({==}, (Kq.refl(I.Mch.m(mc)), (si, at)))))
    case Inr{Inl{Tuple{_, Tuple{hf, e}}}}:
      %Equal.sym(U32, to, U32.add(at0, 8), e) : Led(nr, us, bank, st, ev, mc, _)
      led.on(nr, 8, us, bank, st, ev, mc, at0, dn, h4, hvs, Ld.front.skip(I.Mch.m(mc), U32.add(at0, 1), hf), si, at)
    case Inr{Inr{Tuple{_, Tuple{_, Tuple{eb, _}}}}}:
      K.ft(Led(nr, us, bank, st, ev, mc, to), Equal.trans(Bool, True{}, Ly.Fn.is_bulk(f), False{}, Equal.sym(Bool, Ly.Fn.is_bulk(f), True{}, eb), nb))

def finished.more(+nr: Ck.Rule, +bd: Nat, +bd2: Nat, +hb: L.Le(bd, bd2), +w: Nt.Wd, +ev: I.Env, +st: I.St, +mc: I.Mch, h: Finished(nr, bd, w, ev, st, mc)) -> Finished(nr, bd2, w, ev, st, mc):
  (+k, (+m3, (+gs3, (+f, (+hk, r))))) = h
  (k, (m3, (gs3, (f, (K.le.trans(k, bd, bd2, hk, hb), r)))))

def failed.more(+nr: Ck.Rule, +bd: Nat, +bd2: Nat, +hb: L.Le(bd, bd2), +ev: I.Env, +mc: I.Mch, h: Failed(nr, bd, ev, mc)) -> Failed(nr, bd2, ev, mc):
  (+k, (+hk, r)) = h
  (k, (K.le.trans(k, bd, bd2, hk, hb), r))

def got.more(+nr: Ck.Rule, +bd: Nat, +bd2: Nat, +hb: L.Le(bd, bd2), a: Own.Aim, +ev: I.Env, +mc: I.Mch, h: Got(nr, bd, a, ev, mc)) -> Got(nr, bd2, a, ev, mc):
  match a:
    case Own.Aim.stop{_}:
      h
    case Own.Aim.last{+w, Nt.State{+w2, +g2, +p2, _, _}}:
      finished.more(nr, bd, bd2, hb, w, ev, I.St{w2, g2, p2}, mc, h)
    case Own.Aim.trap{}:
      failed.more(nr, bd, bd2, hb, ev, mc, h)

# a larger bound of the first hop
def way.more(n: Nat, +nr: Ck.Rule, +bd: Nat, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +a: Own.Aim, +ev: I.Env, +mc: I.Mch, +bd2: Nat, +hb: L.Le(bd, bd2), h: Way(n, nr, bd, nf, f0, b, us, st, oks, a, ev, mc)) -> Way(n, nr, bd2, nf, f0, b, us, st, oks, a, ev, mc):
  match n:
    case 0n:
      (t, g) = h
      (t, got.more(nr, bd, bd2, hb, a, ev, mc, g))
    case 1n+(+m):
      (+k2, (+m3, (+gs3, (+p, (+how, (+g, (+vs, (+t, (+oks2, (((+en, (+h1, +h2)), r1), r2)))))))))) = h
      (k2, (m3, (gs3, (p, (how, (g, (vs, (t, (oks2, (((en, (h1, K.le.trans(k2, bd, bd2, h2, hb))), r1), r2))))))))))

def ways.after(+nr: Ck.Rule, +bd: Nat, +bd2: Nat, +hb: L.Le(bd, bd2), +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +a: Own.Aim, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +hk: L.Le(k, 2n), +s3: Kq.Same3(I.Mch.m(mc), m2), h: Ways(nr, bd, nf, f0, b, us, st, oks, a, ev, Iq.Mch.step(nr, mc, ev, k, m2, I.Mch.gs(mc)))) -> Ways(nr, 2n+bd2, nf, f0, b, us, st, oks, a, ev, mc):
  (+n, w) = h
  (n, way.after(n, nr, bd2, nf, f0, b, us, st, oks, a, ev, mc, 2n, k, m2, I.Mch.gs(mc), hk, s3, Own.kept(I.Mch.gs(mc)), way.more(n, nr, bd, nf, f0, b, us, st, oks, a, ev, Iq.Mch.step(nr, mc, ev, k, m2, I.Mch.gs(mc)), bd2, hb, w)))

def walks.after(+nr: Ck.Rule, +nf: Nat, +f0: Nt.Fn, +bd: Nat, +bd2: Nat, +hb: L.Le(bd, bd2), +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +mc: I.Mch, +k: Nat, +m2: Mm.Buffers, +hk: L.Le(k, 2n), +s3: Kq.Same3(I.Mch.m(mc), m2), h: Walks(nr, bd, nf, f0, b, us, st, ev, Iq.Mch.step(nr, mc, ev, k, m2, I.Mch.gs(mc)))) -> Walks(nr, 2n+bd2, nf, f0, b, us, st, ev, mc):
  (+oks, (ho, go)) = h
  (oks, (ho, +a => x => ways.after(nr, bd, bd2, hb, nf, f0, b, us, st, oks, a, ev, mc, k, m2, hk, s3, go(a)(x))))

def walk.body(+nr: Ck.Rule, +nf: Nat, +ev: I.Env, +hm: {Md.Has.host(I.Env.most(ev)) == Re.Nums.has_host(I.Env.n(ev)) : Bool}, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st: I.St, +mc: I.Mch, +pe: Fit(nr, ev, I.Mch.m(mc)), +ar: Nat, +bank: Bool, +to: U32, +ear: {ar == Nv.Wds.length(us) : Nat},
  +hvi: {Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(I.Env.at(ev, f))), b, ar, I.Env.fs(ev), I.Env.ds(ev), Nt.Fn.depth(f, I.Env.ds(ev))) == True{} : Bool}, +htop: I.BTop(ev, Cd.Ins.code(b, ar, Cd.Out{0, ar, Nil{}})), +hiw: I.Iwo(I.Env.at(ev, f), Cd.Ins.code(b, ar, Cd.Out{0, ar, Nil{}})),
  +hb: I.Blk(I.Env.at(ev, f), Cd.Ins.code(b, ar, Cd.Out{0, ar, Nil{}}), I.Mch.m(mc), U32.add(to, 1), I.ProgBodyKc(b, ar, to)), +hib: L.Le(Iq.InsBound(Bd.Most(I.Env.fs(ev)), nf, b, I.Env.fs(ev)), Iq.BoundPrev(Bd.Most(I.Env.fs(ev)), 1n+nf, I.Env.fs(ev))), h: Led(nr, us, bank, st, ev, mc, to), ih: Later(nr, nf, ev)) -> Walks(nr, Hop.most(I.Env.fs(ev), nf), nf, f, b, us, st, ev, mc):
  (+k, (+m2, (+hk, (+s3, (+si, +at))))) = h
  +m = I.Mch.m(mc)
  +mc2 = Iq.Mch.step(nr, mc, ev, k, m2, I.Mch.gs(mc))
  +d = Nt.Fn.depth(f, I.Env.ds(ev))
  +pe2 = fit.on(nr, ev, m, m2, s3, pe)
  +hd : Li.Le(Nat.add(d, 1n), 15n) = Li.le([d], [Li.Two{Li.E.v{0n}, Li.E.k{14n}}], Li.E.a{Li.E.v{0n}, Li.E.k{1n}}, Li.E.k{15n}, (I.fn.depth.le14(f, I.Env.ds(ev)), Unit{}), {==})
  walks.after(nr, nf, f, Iq.InsBound(Bd.Most(I.Env.fs(ev)), nf, b, I.Env.fs(ev)), Iq.BoundPrev(Bd.Most(I.Env.fs(ev)), 1n+nf, I.Env.fs(ev)), hib, b, us, st, ev, mc, k, m2, hk, s3,
    walk.done(nr, Iq.InsBound(Bd.Most(I.Env.fs(ev)), nf, b, I.Env.fs(ev)), nf, f, b, us, st, ev, mc2, pe2,
      Mkq.hop.ins(nr, Bd.Most(I.Env.fs(ev)), nf, b, Cd.Out{0, Nv.Wds.length(us), Nil{}}, I.Env.at(ev, f), K.le.refl(Bd.Most(I.Env.fs(ev))), H.Low(), bank, us, st, mc2, U32.add(to, 1), I.ProgBodyKc(b, Nv.Wds.length(us), to), d,
        (((%Re.host.at(I.Env.ms(ev), f) : {Md.Has.host(I.Env.most(ev)) == _ : Bool}; hm), (Own.pe.in(ev, f, m2, fit.pe(nr, ev, m2, pe2)), hd)), (fit.done(nr, ev, m2, pe2), fit.ask(nr, ev, m2, pe2))), I.prog_body.code_ok(I.Env.at(ev, f), m, m2, f, ar, b, to, us, Kq.code(m, m2, s3), ear, hvi, htop, hiw, hb), Own.si.in(ev, f, bank, us, st, m2, si), at), ih))

def walk.code(+nr: Ck.Rule, +nf: Nat, +ev: I.Env, +hm: {Md.Has.host(I.Env.most(ev)) == Re.Nums.has_host(I.Env.n(ev)) : Bool}, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st: I.St, +mc: I.Mch, +pe: Fit(nr, ev, I.Mch.m(mc)), +f0: Nt.Fn, +ar: Nat,
  +hfind: {Ck.Plain.find(nr, I.Env.fs(ev), f) == Some{Nt.Fun{f0, ar, b}} : Maybe<&2, Nt.Fun>}, +ear: {ar == Nv.Wds.length(us) : Nat}, h: H.Comes(f, us, ev, H.Low(), st, I.Mch.m(mc), I.Mch.gs(mc), I.Mch.cfg(mc)), ih: Later(nr, nf, ev)) -> Walks(nr, Hop.most(I.Env.fs(ev), nf), nf, f, b, us, st, ev, mc):
  (+bank, (+at0, (+pl, (+si, +at)))) = h
  +m = I.Mch.m(mc)
  I.with.prog_lead(ev, m, f, f0, ar, b, Walks(nr, Hop.most(I.Env.fs(ev), nf), nf, f, b, us, st, ev, mc), I.lookup.prog_env(ev, m, f, f0, ar, b, fit.pe(nr, ev, m, pe), Cat.found(nr, I.Env.fs(ev), f, Nt.Fun{f0, ar, b}, hfind)),
    +at_f => +hpl => +hlt => +hvi => +htop => +hiw => _ => +to => hl => +hb =>
      +hib = Iq.fn.bound.find(Bd.Most(I.Env.fs(ev)), nf, I.Env.fs(ev), f, f0, ar, b, Cat.found(nr, I.Env.fs(ev), f, Nt.Fun{f0, ar, b}, hfind))
      +eat = I.place.at.unique(I.Env.n(ev), f, at0, at_f, pl, hpl)
      +hvs = I.le2.fst(Nv.Wds.length(us), I.Env.top(ev), Nv.Wds.length(us), Nu.n32768(), I.args.bounds(ev, ar, b, us, ear, hlt, htop))
      walk.body(nr, nf, ev, hm, f, us, b, st, mc, pe, ar, bank, to, ear, hvi, htop, hiw, hb, hib,
        led(nr, f, us, bank, st, ev, mc, at_f, to, plain(nr, I.Env.fs(ev), f, Nt.Fun{f0, ar, b}, fit.ask(nr, ev, m, pe), hfind), fit.done(nr, ev, m, pe), I.prog_env.top4(ev, m, fit.pe(nr, ev, m, pe)), hvs, hl, si, (%eat : H.AtF(ev, H.Low(), bank, mc, U32.add(_, 1)); at)), ih))

def walk.arity(+nr: Ck.Rule, ok: Bool, +nf: Nat, +ev: I.Env, +hm: {Md.Has.host(I.Env.most(ev)) == Re.Nums.has_host(I.Env.n(ev)) : Bool}, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st: I.St, +mc: I.Mch, +pe: Fit(nr, ev, I.Mch.m(mc)), +f0: Nt.Fn, +ar: Nat, +body: Nt.Ins,
  +eok: {Nat.is_eq(ar, Nv.Wds.length(us)) == ok : Bool}, +hfind: {Ck.Plain.find(nr, I.Env.fs(ev), f) == Some{Nt.Fun{f0, ar, body}} : Maybe<&2, Nt.Fun>}, +e: {Nt.Fun.code.if(ok, body) == Some{b} : Maybe<&2, Nt.Ins>},
  h: H.Comes(f, us, ev, H.Low(), st, I.Mch.m(mc), I.Mch.gs(mc), I.Mch.cfg(mc)), ih: Later(nr, nf, ev)) -> Walks(nr, Hop.most(I.Env.fs(ev), nf), nf, f, b, us, st, ev, mc):
  match ok:
    case True{}:
      walk.code(nr, nf, ev, hm, f, us, b, st, mc, pe, f0, ar, (%K.some.inj(Nt.Ins, body, b, e) : {Ck.Plain.find(nr, I.Env.fs(ev), f) == Some{Nt.Fun{f0, ar, _}} : Maybe<&2, Nt.Fun>}; hfind), K.eq.nat(ar, Nv.Wds.length(us), eok), h, ih)
    case False{}:
      K.none.some(Nt.Ins, Walks(nr, Hop.most(I.Env.fs(ev), nf), nf, f, b, us, st, ev, mc), b, e)

def walk.find(+nr: Ck.Rule, d: Maybe<&2, Nt.Fun>, +nf: Nat, +ev: I.Env, +hm: {Md.Has.host(I.Env.most(ev)) == Re.Nums.has_host(I.Env.n(ev)) : Bool}, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st: I.St, +mc: I.Mch, +pe: Fit(nr, ev, I.Mch.m(mc)),
  +ed: {Ck.Plain.find(nr, I.Env.fs(ev), f) == d : Maybe<&2, Nt.Fun>}, +e: {Nt.Fun.code(d, Nv.Wds.length(us)) == Some{b} : Maybe<&2, Nt.Ins>},
  h: H.Comes(f, us, ev, H.Low(), st, I.Mch.m(mc), I.Mch.gs(mc), I.Mch.cfg(mc)), ih: Later(nr, nf, ev)) -> Walks(nr, Hop.most(I.Env.fs(ev), nf), nf, f, b, us, st, ev, mc):
  match d:
    case Some{Nt.Fun{+f0, +ar, +body}}:
      walk.arity(nr, Nat.is_eq(ar, Nv.Wds.length(us)), nf, ev, hm, f, us, b, st, mc, pe, f0, ar, body, {==}, ed, e, h, ih)
    case None{}:
      K.none.some(Nt.Ins, Walks(nr, Hop.most(I.Env.fs(ev), nf), nf, f, b, us, st, ev, mc), b, e)

def walk(+nr: Ck.Rule, nf: Nat, +ev: I.Env, +hm: {Md.Has.host(I.Env.most(ev)) == Re.Nums.has_host(I.Env.n(ev)) : Bool}) -> Goes(nr, nf, ev):
  match nf:
    case 0n:
      +f => +us => +b => +st => +mc => +pe => +e => h => walk.find(nr, Ck.Plain.find(nr, I.Env.fs(ev), f), 0n, ev, hm, f, us, b, st, mc, pe, {==}, e, h, +p => en => K.zero.succ(Goes(nr, p, ev), p, en))
    case 1n+(+q):
      +f => +us => +b => +st => +mc => +pe => +e => h => walk.find(nr, Ck.Plain.find(nr, I.Env.fs(ev), f), 1n+q, ev, hm, f, us, b, st, mc, pe, {==}, e, h, +p => en => (%K.succ.inj(q, p, en) : Goes(nr, _, ev); walk(nr, q, ev, hm)))
