import Base
import ../../../shared/outcome.bend as Oc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Sure
import ../../Machine/proofs/host/awake.bend as Aw
import ./contracts.bend as Ic
import ./cells.bend as Ce
import ./rel.bend as Re
import ./ins.bend as I
import ./ruled_ins.bend as Iq
import ./ins_hop.bend as H
import ./ruled_ins_hop.bend as Hq
import ./control.bend as Ct
import ./ruled_ins_step.bend as Isq
import ./frames.bend as Fr
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/tagged_hop.bend as Tg
import ./ins_walk.bend as Wk
import ./ruled_ins_walk.bend as Wkq
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/may.bend as May
import ../../Machine/proofs/host/mark.bend as Mk
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Machine/proofs/host/kept.bend as Kt
import ../../Build/proofs/lanes_mark_bound.bend as Bd

# A way of ./ruled_ins_walk.bend, step by step of the model
# =========================================================
#
# Way says where each hop ends. Here is what each step of ../../Machine/proofs/host/mark.bend on the way is (Path): it is inside the function, or it is the jump that ends the hop. Who goes beside these steps (the lane of ../../Build/proofs/lanes_follow.bend) takes them one by one.

# the instruction at c is the jump how, from the function f0
def Ins.at(+how: Isq.How, +nr: Ck.Rule, +ev: I.Env, +c: Md.Cfg) -> Data:
  Sigma<&2, &2, Bool, bank => Sigma<&2, &2, Mm.Buffers, m => Sigma<&2, &2, U32, pc => Sigma<&2, &2, U32, left => Sigma<&2, &2, Nat, b => Sigma<&2, &2, Md.Rest, r =>
    K.P2(Aw.Up(c, m, left, pc, U32.from_nat(Fr.Fp(1n, I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n, I.Env.top(ev), bank)), 1, I.Env.two(ev), 4294967295, b, r),
      Isq.How.ins(how, I.Env.n(ev), I.Env.two(ev), nr, m, pc, U32.from_nat(Fr.Fp(1n, I.Env.top(ev), bank))))>>>>>>

# the model at c is before the first instruction of f, and its buffers have the program
def At.start(+nr: Ck.Rule, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +ev: I.Env, +st: I.St, +c: Md.Cfg) -> Data:
  Sigma<&2, &2, Mm.Buffers, m => Sigma<&2, &2, List<&2, Maybe<&2, Nat>>, gs => K.P2(Wkq.Fit(nr, ev, m), H.Comes(f, us, ev, H.Low(), st, m, gs, c))>>

# the step from c is the jump how to g with the words vs. Before it nf steps of Native are left in f0, and p behind it
def Jumps(+nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg, +p: Nat, +how: Isq.How, +g: Nt.Fn, +vs: List<&2, Nt.Wd>, +t: I.St, +oks2: List<&2, Bool>, +b2: Nt.Ins) -> Data:
  K.P2(K.P2({nf == 1n+p : Nat}, K.P2({Hq.TagRun(nr, nf, b, us, st, ev, oks) == Wkq.Tail(how, p, g, vs, I.St.nt(t, ev, oks2)) : Nt.Res}, Hq.Fits(how, g, vs))),
    K.P2(K.P2(Ins.at(how, nr, I.Env.at(ev, f0), c), {Kt.Step.kept(Iq.Hop(nr), c, I.Env.most(ev)) == True{} : Bool}), K.P2(At.start(nr, g, vs, ev, t, Mk.Step(c, I.Env.most(ev))), {Wkq.Code(nr, g, vs, I.Env.fs(ev)) == Some{b2} : Maybe<&2, Nt.Ins>})))

def St.of(s: Nt.State) -> I.St:
  match s:
    case Nt.State{w, g, p, _, _}:
      I.St{w, g, p}

# the model is before the return of the word w
def Lands(+nr: Ck.Rule, +w: Nt.Wd, +s: Nt.State, +ev: I.Env, +c: Md.Cfg) -> Data:
  Sigma<&2, &2, Nt.Fn, f => Sigma<&2, &2, Mm.Buffers, m => Sigma<&2, &2, List<&2, Maybe<&2, Nat>>, gs => Hq.Before(nr, w, I.Env.at(ev, f), H.Low(), St.of(s), m, gs, c)>>>

# the next step of the model is the trap
def Falls(+nr: Ck.Rule, +ev: I.Env, +c: Md.Cfg) -> Data:
  K.P2({Kt.Step.kept(Iq.Host(nr), c, I.Env.most(ev)) == True{} : Bool}, K.P2(Sigma<&2, &2, List<&2, U32>, ws => Sigma<&2, &2, Mm.Buffers, m => Sigma<&2, &2, Nat, b => Sigma<&2, &2, Md.Rest, r => {c == Md.Cfg.on{ws, m, b, r} : Md.Cfg}>>>>,
    {Mk.Step(c, I.Env.most(ev)) == Md.Cfg.end{Oc.Outcome.no_result{}} : Md.Cfg}))

# the model is where the way ends
def End(+nr: Ck.Rule, a: Wk.Aim, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg) -> Data:
  match a:
    case Wk.Aim.stop{+g}:
      K.P2({P.Stop{nf, f0, us, I.St.nt(st, ev, oks)} == g : P.Stop}, At.start(nr, f0, us, ev, st, c))
    case Wk.Aim.last{+w, +s}:
      K.P2(Wkq.To(nr, Wk.Aim.last{w, s}, Tg.Plain(Hq.TagRun(nr, nf, b, us, st, ev, oks)), I.Env.fs(ev)), Lands(nr, w, s, ev, c))
    case Wk.Aim.trap{}:
      K.P2(Wkq.To(nr, Wk.Aim.trap{}, Tg.Plain(Hq.TagRun(nr, nf, b, us, st, ev, oks)), I.Env.fs(ev)), Falls(nr, ev, c))

# the n steps of the model from c go to a. nf steps of Native are left, and the run is in f0
def Path(n: Nat, +nr: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg) -> Data:
  match n:
    case 0n:
      End(nr, a, ev, nf, f0, b, us, st, oks, c)
    case 1n+m:
      Either<&2, &2, K.P2({Kt.Step.kept(Iq.Host(nr), c, I.Env.most(ev)) == True{} : Bool}, Path(m, nr, a, ev, nf, f0, b, us, st, oks, Mk.Step(c, I.Env.most(ev)))),
        Sigma<&2, &2, Nat, p => Sigma<&2, &2, Isq.How, how => Sigma<&2, &2, Nt.Fn, g => Sigma<&2, &2, List<&2, Nt.Wd>, vs => Sigma<&2, &2, I.St, t => Sigma<&2, &2, List<&2, Bool>, oks2 => Sigma<&2, &2, Nt.Ins, b2 =>
          K.P2(Jumps(nr, ev, nf, f0, b, us, st, oks, c, p, how, g, vs, t, oks2, b2), Path(m, nr, a, ev, p, g, b2, vs, t, oks2, Mk.Step(c, I.Env.most(ev))))>>>>>>>>

# The steps of a hop
# ------------------

# k0 steps inside the function in front of a path
def front(k0: Nat, +m: Nat, +nr: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg, +hk: {Kt.Steps.kept(Iq.Host(nr), k0, c, I.Env.most(ev)) == True{} : Bool},
  h: Path(m, nr, a, ev, nf, f0, b, us, st, oks, Mk.Steps(k0, c, I.Env.most(ev)))) -> Path(Nat.add(k0, m), nr, a, ev, nf, f0, b, us, st, oks, c):
  match k0:
    case 0n:
      h
    case 1n+(+p):
      +d = Mk.Step(c, I.Env.most(ev))
      +x = Kt.Step.kept(Iq.Host(nr), c, I.Env.most(ev))
      +y = Kt.Steps.kept(Iq.Host(nr), p, d, I.Env.most(ev))
      Inl{(K.and.l(x, y, hk), front(p, m, nr, a, ev, nf, f0, b, us, st, oks, d, K.and.r(x, y, hk), h))}

def sound(+c: Md.Cfg, +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, e: {c == Md.Cfg.on{vs, m, b, r} : Md.Cfg}) -> May.Sound(c):
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{vs, m, b, r}, e) : May.Sound(_)
  {==}

def sound.up(+c: Md.Cfg, +m: Mm.Buffers, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +b: Nat, +r: Md.Rest, h: Aw.Up(c, m, left, pc, fp, alt, sp, two, acc, b, r)) -> May.Sound(c):
  ((+o, e), _) = h
  sound(c, Lv.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, b, r, e)

def sound.at(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), h: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) -> May.Sound(c):
  (+up, (+left, (+b, (+ts, ((+o, e), _))))) = h
  sound(c, Lv.Vars(T.Kept{Bool.pick(U32, up, 1, 0), left, pc, fp, alt, sp, two, acc, m}, o), m, b, Md.Rest{ts, gs, xs, qs}, e)

def sound.comes(+f: Nt.Fn, +us: List<&2, Nt.Wd>, +ev: I.Env, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +c: Md.Cfg, h: H.Comes(f, us, ev, H.Low(), st, m, gs, c)) -> May.Sound(c):
  (+bank, (+at_f, (_, (_, x)))) = h
  sound.at(c, m, U32.add(at_f, 1), U32.from_nat(Fr.Fp(1n, I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n, I.Env.top(ev), bank)), 1, I.Env.two(ev), 4294967295, gs, I.Env.xs(ev), I.Env.qs(ev), x)

def sound.before(+nr: Ck.Rule, +w: Nt.Wd, +ev: I.Env, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +c: Md.Cfg, h: Hq.Before(nr, w, ev, H.Low(), st, m, gs, c)) -> May.Sound(c):
  (+bank, (_, (+pc, (_, (_, (_, (_, (_, (_, x))))))))) = h
  sound.at(c, m, pc, U32.from_nat(Fr.Fp(1n, I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n, I.Env.top(ev), bank)), 1, I.Env.two(ev), 4294967295, gs, I.Env.xs(ev), I.Env.qs(ev), x)

# the steps of the rule to d are those of the model, and each one keeps the rule
def both(+q: Sure.Rule, +k: Nat, +c: Md.Cfg, +most: U32, h: May.Sound(Sure.Steps(q, k, c, most))) -> K.P2({Sure.Steps(q, k, c, most) == Mk.Steps(k, c, most) : Md.Cfg}, {Kt.Steps.kept(q, k, c, most) == True{} : Bool}):
  Kt.both(k, q, c, most, h)

# a hop of 1 + k0 steps: k0 inside, and the jump
def Hop(+nr: Ck.Rule, +ev: I.Env, +f0: Nt.Fn, +how: Isq.How, +g: Nt.Fn, +vs: List<&2, Nt.Wd>, +c: Md.Cfg, +k: Nat) -> Data:
  Sigma<&2, &2, Nat, k0 => K.P2(K.P2({k == 1n+k0 : Nat}, {Kt.Steps.kept(Iq.Host(nr), k0, c, I.Env.most(ev)) == True{} : Bool}), K.P2(K.P2(Hq.Fits(how, g, vs), Ins.at(how, nr, I.Env.at(ev, f0), Mk.Steps(k0, c, I.Env.most(ev)))),
    K.P2({Kt.Step.kept(Iq.Hop(nr), Mk.Steps(k0, c, I.Env.most(ev)), I.Env.most(ev)) == True{} : Bool}, {Sure.Last(Iq.Host(nr), True{}, k, c, I.Env.most(ev)) == Mk.Step(Mk.Steps(k0, c, I.Env.most(ev)), I.Env.most(ev)) : Md.Cfg})))>

def hop.one(+nr: Ck.Rule, +s: Md.Cfg, +most: U32, h: K.P2({Sure.Step(Iq.Hop(nr), s, most) == Mk.Step(s, most) : Md.Cfg}, {(Kt.Step.kept(Iq.Hop(nr), s, most) && True{}) == True{} : Bool})) ->
  K.P2({Kt.Step.kept(Iq.Hop(nr), s, most) == True{} : Bool}, {Sure.Step(Iq.Hop(nr), s, most) == Mk.Step(s, most) : Md.Cfg}):
  (e1, k1) = h
  (K.and.l(Kt.Step.kept(Iq.Hop(nr), s, most), True{}, k1), e1)

def hop.step(+nr: Ck.Rule, +c: Md.Cfg, +k0: Nat, +most: U32, +d: Md.Cfg, +e: {Sure.Steps(Iq.Host(nr), k0, c, most) == d : Md.Cfg}, h: May.Sound(Sure.Last(Iq.Host(nr), True{}, 1n+k0, c, most))) ->
  K.P2({Kt.Step.kept(Iq.Hop(nr), d, most) == True{} : Bool}, {Sure.Last(Iq.Host(nr), True{}, 1n+k0, c, most) == Mk.Step(d, most) : Md.Cfg}):
  %e : K.P2({Kt.Step.kept(Iq.Hop(nr), _, most) == True{} : Bool}, {Sure.Last(Iq.Host(nr), True{}, 1n+k0, c, most) == Mk.Step(_, most) : Md.Cfg})
  hop.one(nr, Sure.Steps(Iq.Host(nr), k0, c, most), most, Kt.both(1n, Iq.Hop(nr), Sure.Steps(Iq.Host(nr), k0, c, most), most, h))

def hop.of(+nr: Ck.Rule, +ev: I.Env, +f0: Nt.Fn, +how: Isq.How, +g: Nt.Fn, +vs: List<&2, Nt.Wd>, +c: Md.Cfg, +k: Nat, j: Hq.Jumped(nr, how, g, vs, I.Env.at(ev, f0), H.Low(), c, k), h: May.Sound(Sure.Last(Iq.Host(nr), True{}, k, c, I.Env.most(ev)))) -> Hop(nr, ev, f0, how, g, vs, c, k):
  (+ft, (+bank, (+gs, (+k0, (+m1, (+pc1, (+left, (+b, (+ts, (+e, (+up, +i))))))))))) = j
  +most = I.Env.most(ev)
  +s = Sure.Steps(Iq.Host(nr), k0, c, most)
  +r = {Md.Rest{ts, gs, I.Env.xs(ev), I.Env.qs(ev)} : Md.Rest}
  +fp = U32.from_nat(Fr.Fp(1n, I.Env.top(ev), bank))
  +alt = U32.from_nat(Fr.Alt(1n, I.Env.top(ev), bank))
  +bo = {Kt.both(k0, Iq.Host(nr), c, most, sound.up(s, m1, left, pc1, fp, alt, 1, I.Env.two(ev), 4294967295, b, r, up)) : K.P2({s == Mk.Steps(k0, c, most) : Md.Cfg}, {Kt.Steps.kept(Iq.Host(nr), k0, c, most) == True{} : Bool})}
  +es = {K.p2.fst({s == Mk.Steps(k0, c, most) : Md.Cfg}, {Kt.Steps.kept(Iq.Host(nr), k0, c, most) == True{} : Bool}, bo) : {s == Mk.Steps(k0, c, most) : Md.Cfg}}
  (k0, ((e, K.p2.snd({s == Mk.Steps(k0, c, most) : Md.Cfg}, {Kt.Steps.kept(Iq.Host(nr), k0, c, most) == True{} : Bool}, bo)), ((ft, (bank, (m1, (pc1, (left, (b, (r, ((%es : Aw.Up(_, m1, left, pc1, fp, alt, 1, I.Env.two(ev), 4294967295, b, r); up), i)))))))),
    (%Equal.sym(Nat, k, 1n+k0, e) : K.P2({Kt.Step.kept(Iq.Hop(nr), Mk.Steps(k0, c, most), most) == True{} : Bool}, {Sure.Last(Iq.Host(nr), True{}, _, c, most) == Mk.Step(Mk.Steps(k0, c, most), most) : Md.Cfg});
      hop.step(nr, c, k0, most, Mk.Steps(k0, c, most), es, (%e : May.Sound(Sure.Last(Iq.Host(nr), True{}, _, c, most)); h))))))

# The end of the way
# ------------------

# a path of at most k steps
def Runs(+k: Nat, +nr: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg) -> Data:
  Sigma<&2, &2, Nat, n => K.P2(Li.Le(n, k), Path(n, nr, a, ev, nf, f0, b, us, st, oks, c))>

def done(+nr: Ck.Rule, +bd: Nat, +w: Nt.Wd, +s: Nt.State, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +mc: I.Mch, +t: Wkq.To(nr, Wk.Aim.last{w, s}, Tg.Plain(Hq.TagRun(nr, nf, b, us, st, ev, oks)), I.Env.fs(ev)),
  h: Wkq.Finished(nr, bd, w, ev, St.of(s), mc)) -> Runs(bd, nr, Wk.Aim.last{w, s}, ev, nf, f0, b, us, st, oks, I.Mch.cfg(mc)):
  (+k, (+m2, (+gs2, (+f, (hk, (_, (_, +h))))))) = h
  +c = I.Mch.cfg(mc)
  +most = I.Env.most(ev)
  +bo = {Kt.both(k, Iq.Host(nr), c, most, sound.before(nr, w, I.Env.at(ev, f), St.of(s), m2, gs2, Sure.Steps(Iq.Host(nr), k, c, most), h)) : K.P2({Sure.Steps(Iq.Host(nr), k, c, most) == Mk.Steps(k, c, most) : Md.Cfg}, {Kt.Steps.kept(Iq.Host(nr), k, c, most) == True{} : Bool})}
  +e = {K.p2.fst({Sure.Steps(Iq.Host(nr), k, c, most) == Mk.Steps(k, c, most) : Md.Cfg}, {Kt.Steps.kept(Iq.Host(nr), k, c, most) == True{} : Bool}, bo) : {Sure.Steps(Iq.Host(nr), k, c, most) == Mk.Steps(k, c, most) : Md.Cfg}}
  (Nat.add(k, 0n), ((%Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k)) : Li.Le(_, bd); hk), front(k, 0n, nr, Wk.Aim.last{w, s}, ev, nf, f0, b, us, st, oks, c, K.p2.snd({Sure.Steps(Iq.Host(nr), k, c, most) == Mk.Steps(k, c, most) : Md.Cfg}, {Kt.Steps.kept(Iq.Host(nr), k, c, most) == True{} : Bool}, bo),
    (t, (f, (m2, (gs2, (%e : Hq.Before(nr, w, I.Env.at(ev, f), H.Low(), St.of(s), m2, gs2, _); h))))))))

def falls(+nr: Ck.Rule, +bd: Nat, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +mc: I.Mch, +t: Wkq.To(nr, Wk.Aim.trap{}, Tg.Plain(Hq.TagRun(nr, nf, b, us, st, ev, oks)), I.Env.fs(ev)),
  h: Wkq.Failed(nr, bd, ev, mc)) -> Runs(bd, nr, Wk.Aim.trap{}, ev, nf, f0, b, us, st, oks, I.Mch.cfg(mc)):
  (+k, (+hk, ((+j, (+ws, (+m, (+b2, (+r, (+ek, (_, +on))))))), +fin))) = h
  +q = {Iq.Host(nr) : Sure.Rule}
  +c = I.Mch.cfg(mc)
  +most = I.Env.most(ev)
  +bo = {Kt.both(j, q, c, most, sound(Sure.Steps(q, j, c, most), ws, m, b2, r, on)) : K.P2({Sure.Steps(q, j, c, most) == Mk.Steps(j, c, most) : Md.Cfg}, {Kt.Steps.kept(q, j, c, most) == True{} : Bool})}
  +e = {K.p2.fst({Sure.Steps(q, j, c, most) == Mk.Steps(j, c, most) : Md.Cfg}, {Kt.Steps.kept(q, j, c, most) == True{} : Bool}, bo) : {Sure.Steps(q, j, c, most) == Mk.Steps(j, c, most) : Md.Cfg}}
  +stop : Md.Cfg = Md.Cfg.end{Oc.Outcome.no_result{}}
  +last = {(%e : {Sure.Step(q, _, most) == stop : Md.Cfg}; (%Sure.steps.succ(q, j, c, most) : {_ == stop : Md.Cfg}; (%ek : {Sure.Steps(q, _, c, most) == stop : Md.Cfg}; fin))) : {Sure.Step(q, Mk.Steps(j, c, most), most) == stop : Md.Cfg}}
  +b1 = {Kt.both(1n, q, Mk.Steps(j, c, most), most, (%Equal.sym(Md.Cfg, Sure.Step(q, Mk.Steps(j, c, most), most), stop, last) : May.Sound(_); {==})) : K.P2({Sure.Step(q, Mk.Steps(j, c, most), most) == Mk.Step(Mk.Steps(j, c, most), most) : Md.Cfg}, {(Kt.Step.kept(q, Mk.Steps(j, c, most), most) && True{}) == True{} : Bool})}
  +ca = {(ws, (m, (b2, (r, Equal.trans(Md.Cfg, Mk.Steps(j, c, most), Sure.Steps(q, j, c, most), Md.Cfg.on{ws, m, b2, r}, Equal.sym(Md.Cfg, Sure.Steps(q, j, c, most), Mk.Steps(j, c, most), e), on))))) :
    Sigma<&2, &2, List<&2, U32>, vs => Sigma<&2, &2, Mm.Buffers, mb => Sigma<&2, &2, Nat, b3 => Sigma<&2, &2, Md.Rest, r3 => {Mk.Steps(j, c, most) == Md.Cfg.on{vs, mb, b3, r3} : Md.Cfg}>>>>}
  +cb = {K.and.l(Kt.Step.kept(q, Mk.Steps(j, c, most), most), True{}, K.p2.snd({Sure.Step(q, Mk.Steps(j, c, most), most) == Mk.Step(Mk.Steps(j, c, most), most) : Md.Cfg}, {(Kt.Step.kept(q, Mk.Steps(j, c, most), most) && True{}) == True{} : Bool}, b1)) : {Kt.Step.kept(q, Mk.Steps(j, c, most), most) == True{} : Bool}}
  +cd = {Equal.trans(Md.Cfg, Mk.Step(Mk.Steps(j, c, most), most), Sure.Step(q, Mk.Steps(j, c, most), most), stop, Equal.sym(Md.Cfg, Sure.Step(q, Mk.Steps(j, c, most), most), Mk.Step(Mk.Steps(j, c, most), most),
    K.p2.fst({Sure.Step(q, Mk.Steps(j, c, most), most) == Mk.Step(Mk.Steps(j, c, most), most) : Md.Cfg}, {(Kt.Step.kept(q, Mk.Steps(j, c, most), most) && True{}) == True{} : Bool}, b1)), last) : {Mk.Step(Mk.Steps(j, c, most), most) == stop : Md.Cfg}}
  +le = {(%Equal.sym(Nat, Nat.add(j, 0n), j, K.add.zero(j)) : Li.Le(_, bd); K.le.trans(j, 1n+j, bd, K.le.succ(j, j, K.le.refl(j)), (%ek : Li.Le(_, bd); hk))) : Li.Le(Nat.add(j, 0n), bd)}
  (Nat.add(j, 0n), (le, front(j, 0n, nr, Wk.Aim.trap{}, ev, nf, f0, b, us, st, oks, c, K.p2.snd({Sure.Steps(q, j, c, most) == Mk.Steps(j, c, most) : Md.Cfg}, {Kt.Steps.kept(q, j, c, most) == True{} : Bool}, bo), (t, (cb, (ca, cd))))))

def got(+nr: Ck.Rule, +bd: Nat, a: Wk.Aim, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +mc: I.Mch, t: Wkq.To(nr, a, Tg.Plain(Hq.TagRun(nr, nf, b, us, st, ev, oks)), I.Env.fs(ev)), h: Wkq.Got(nr, bd, a, ev, mc)) -> Runs(bd, nr, a, ev, nf, f0, b, us, st, oks, I.Mch.cfg(mc)):
  match a:
    case Wk.Aim.stop{+g}:
      Empty.absurd(Runs(bd, nr, Wk.Aim.stop{g}, ev, nf, f0, b, us, st, oks, I.Mch.cfg(mc)), h)
    case Wk.Aim.last{+w, Nt.State{+w2, +g2, +p2, +x, +y}}:
      done(nr, bd, w, Nt.State{w2, g2, p2, x, y}, ev, nf, f0, b, us, st, oks, mc, t, h)
    case Wk.Aim.trap{}:
      falls(nr, bd, ev, nf, f0, b, us, st, oks, mc, t, h)

# The number of the steps
# -----------------------

def Most(+nf: Nat, +bd: Nat, +fs: P.Fs()) -> Nat:
  Nat.add(bd, Nat.mul(nf, Wkq.Hop.most(fs, nf)))

def mul.up(a: Nat, +x: Nat, +y: Nat, +h: Li.Le(x, y)) -> Li.Le(Nat.mul(a, x), Nat.mul(a, y)):
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Ct.le.add(x, y, Nat.mul(p, x), Nat.mul(p, y), h, mul.up(p, x, y, h))

def hop.up(+p: Nat, +fs: P.Fs()) -> Li.Le(Wkq.Hop.most(fs, p), Wkq.Hop.most(fs, 1n+p)):
  Ct.le.add(2n, 2n, Iq.BoundPrev(Bd.Most(fs), 1n+p, fs), Iq.BoundPrev(Bd.Most(fs), 2n+p, fs), {==}, Bd.prev.up(1n+p, 2n+p, Bd.Most(fs), fs, K.le.succ(1n+p, 1n+p, K.le.refl(1n+p))))

# a hop of 1 + k0 steps, and the rest
def most.hop(+k0: Nat, +n: Nat, +bd: Nat, +nf: Nat, +p: Nat, +fs: P.Fs(), +e: {nf == 1n+p : Nat}, +hk: Li.Le(1n+k0, bd), +hn: Li.Le(n, Most(p, Wkq.Hop.most(fs, p), fs))) -> Li.Le(Nat.add(k0, 1n+n), Most(nf, bd, fs)):
  %Equal.sym(Nat, nf, 1n+p, e) : Li.Le(Nat.add(k0, 1n+n), Most(_, bd, fs))
  %Equal.sym(Nat, Nat.add(k0, 1n+n), 1n+Nat.add(k0, n), K.add.succ(k0, n)) : Li.Le(_, Most(1n+p, bd, fs))
  Ct.le.add(1n+k0, bd, n, Nat.mul(1n+p, Wkq.Hop.most(fs, 1n+p)), hk, K.le.trans(n, Nat.mul(1n+p, Wkq.Hop.most(fs, p)), Nat.mul(1n+p, Wkq.Hop.most(fs, 1n+p)), hn, mul.up(1n+p, Wkq.Hop.most(fs, p), Wkq.Hop.most(fs, 1n+p), hop.up(p, fs))))

# The law
# -------

def here(a: Wk.Aim, +nr: Ck.Rule, +p: Nat, +g: Nt.Fn, +vs: List<&2, Nt.Wd>, +t: I.St, +ev: I.Env, +oks2: List<&2, Bool>, +b2: Nt.Ins, +c: Md.Cfg, h: Wkq.Here(a, p, g, vs, t, ev, oks2), s: At.start(nr, g, vs, ev, t, c)) -> Path(0n, nr, a, ev, p, g, b2, vs, t, oks2, c):
  match a:
    case Wk.Aim.stop{+x}:
      (h, s)
    case Wk.Aim.last{+w, +x}:
      Empty.absurd(Path(0n, nr, Wk.Aim.last{w, x}, ev, p, g, b2, vs, t, oks2, c), h)
    case Wk.Aim.trap{}:
      Empty.absurd(Path(0n, nr, Wk.Aim.trap{}, ev, p, g, b2, vs, t, oks2, c), h)

def rest(+nr: Ck.Rule, +bd: Nat, +a: Wk.Aim, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg, +d: Md.Cfg, +k: Nat, +k0: Nat, +p: Nat, +how: Isq.How, +g: Nt.Fn, +vs: List<&2, Nt.Wd>, +t: I.St, +oks2: List<&2, Bool>, +b2: Nt.Ins,
  +en: {nf == 1n+p : Nat}, +ek: {k == 1n+k0 : Nat}, +hk: Li.Le(k, bd), +kp: {Kt.Steps.kept(Iq.Host(nr), k0, c, I.Env.most(ev)) == True{} : Bool}, +ed: {d == Mk.Step(Mk.Steps(k0, c, I.Env.most(ev)), I.Env.most(ev)) : Md.Cfg},
  +j: Jumps(nr, ev, nf, f0, b, us, st, oks, Mk.Steps(k0, c, I.Env.most(ev)), p, how, g, vs, t, oks2, b2), h: Runs(Most(p, Wkq.Hop.most(I.Env.fs(ev), p), I.Env.fs(ev)), nr, a, ev, p, g, b2, vs, t, oks2, d)) -> Runs(Most(nf, bd, I.Env.fs(ev)), nr, a, ev, nf, f0, b, us, st, oks, c):
  (+n, (+hn, x)) = h
  (Nat.add(k0, 1n+n), (most.hop(k0, n, bd, nf, p, I.Env.fs(ev), en, (%ek : Li.Le(_, bd); hk), hn), front(k0, 1n+n, nr, a, ev, nf, f0, b, us, st, oks, c, kp, Inr{(p, (how, (g, (vs, (t, (oks2, (b2, (j, (%ed : Path(n, nr, a, ev, p, g, b2, vs, t, oks2, _); x)))))))))})))

def longer(+k: Nat, +k2: Nat, +nr: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg, +l: Li.Le(k, k2), h: Runs(k, nr, a, ev, nf, f0, b, us, st, oks, c)) -> Runs(k2, nr, a, ev, nf, f0, b, us, st, oks, c):
  (+n, (hn, x)) = h
  (n, (K.le.trans(n, k, k2, hn, l), x))

def next(+nr: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +p: Nat, +g: Nt.Fn, +b2: Nt.Ins, +vs: List<&2, Nt.Wd>, +t: I.St, +oks2: List<&2, Bool>, +d: Md.Cfg, +s: At.start(nr, g, vs, ev, t, d), -W: Data, x: Either<&2, &2, Wkq.Here(a, p, g, vs, t, ev, oks2), W>,
  ih: W -> Runs(Most(p, Wkq.Hop.most(I.Env.fs(ev), p), I.Env.fs(ev)), nr, a, ev, p, g, b2, vs, t, oks2, d)) -> Runs(Most(p, Wkq.Hop.most(I.Env.fs(ev), p), I.Env.fs(ev)), nr, a, ev, p, g, b2, vs, t, oks2, d):
  match x:
    case Inl{h}:
      (0n, (K.le.of_zero(Most(p, Wkq.Hop.most(I.Env.fs(ev), p), I.Env.fs(ev))), here(a, nr, p, g, vs, t, ev, oks2, b2, d, h, s)))
    case Inr{w}:
      ih(w)

def hop(+nr: Ck.Rule, +bd: Nat, +a: Wk.Aim, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg, +k: Nat, +p: Nat, +how: Isq.How, +g: Nt.Fn, +vs: List<&2, Nt.Wd>, +t: I.St, +oks2: List<&2, Bool>, +b2: Nt.Ins,
  +en: {nf == 1n+p : Nat}, +hk: Li.Le(k, bd), +er: {Hq.TagRun(nr, nf, b, us, st, ev, oks) == Wkq.Tail(how, p, g, vs, I.St.nt(t, ev, oks2)) : Nt.Res}, +ec: {Wkq.Code(nr, g, vs, I.Env.fs(ev)) == Some{b2} : Maybe<&2, Nt.Ins>}, +co: At.start(nr, g, vs, ev, t, Sure.Last(Iq.Host(nr), True{}, k, c, I.Env.most(ev))),
  j: Hop(nr, ev, f0, how, g, vs, c, k), +h: Runs(Most(p, Wkq.Hop.most(I.Env.fs(ev), p), I.Env.fs(ev)), nr, a, ev, p, g, b2, vs, t, oks2, Sure.Last(Iq.Host(nr), True{}, k, c, I.Env.most(ev)))) -> Runs(Most(nf, bd, I.Env.fs(ev)), nr, a, ev, nf, f0, b, us, st, oks, c):
  (+k0, ((+ek, +kp), ((+ft, +i), (+hs, +ed)))) = j
  rest(nr, bd, a, ev, nf, f0, b, us, st, oks, c, Sure.Last(Iq.Host(nr), True{}, k, c, I.Env.most(ev)), k, k0, p, how, g, vs, t, oks2, b2, en, ek, hk, kp, ed, ((en, (er, ft)), ((i, hs), ((%ed : At.start(nr, g, vs, ev, t, _); co), ec))), h)

# LEMMA: the steps of a way
def steps(n: Nat, +nr: Ck.Rule, +bd: Nat, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +a: Wk.Aim, +ev: I.Env, +mc: I.Mch, +fit: Wkq.Fit(nr, ev, I.Mch.m(mc)), h: Wkq.Way(n, nr, bd, nf, f0, b, us, st, oks, a, ev, mc)) ->
  Runs(Most(nf, bd, I.Env.fs(ev)), nr, a, ev, nf, f0, b, us, st, oks, I.Mch.cfg(mc)):
  match n:
    case 0n:
      (t, g) = h
      longer(bd, Most(nf, bd, I.Env.fs(ev)), nr, a, ev, nf, f0, b, us, st, oks, I.Mch.cfg(mc), K.le.add(bd, Nat.mul(nf, Wkq.Hop.most(I.Env.fs(ev), nf))), got(nr, bd, a, ev, nf, f0, b, us, st, oks, mc, t, g))
    case 1n+(+m):
      (+k, (+m2, (+gs2, (+p, (+how, (+g, (+vs, (+t, (+oks2, (((+en, (_, +hk)), ((+s3, _), ((+er, +ju), +co))), (+b2, (+ec, +x)))))))))))) = h
      +most = I.Env.most(ev)
      +c = I.Mch.cfg(mc)
      +d = Sure.Last(Iq.Host(nr), True{}, k, c, most)
      +f2 = {Wkq.fit.on(nr, ev, I.Mch.m(mc), m2, s3, fit) : Wkq.Fit(nr, ev, m2)}
      hop(nr, bd, a, ev, nf, f0, b, us, st, oks, c, k, p, how, g, vs, t, oks2, b2, en, hk, er, ec, (m2, (gs2, (f2, co))), hop.of(nr, ev, f0, how, g, vs, c, k, ju, sound.comes(g, vs, ev, t, m2, gs2, d, co)),
        next(nr, a, ev, p, g, b2, vs, t, oks2, d, (m2, (gs2, (f2, co))), Wkq.Way(m, nr, Wkq.Hop.most(I.Env.fs(ev), p), p, g, b2, vs, t, oks2, a, ev, Wkq.Hop.mch(nr, mc, ev, k, m2, gs2)), x, w => steps(m, nr, Wkq.Hop.most(I.Env.fs(ev), p), p, g, b2, vs, t, oks2, a, ev, Wkq.Hop.mch(nr, mc, ev, k, m2, gs2), f2, w)))

def Follows(+nr: Ck.Rule, +nf: Nat, +ev: I.Env, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st: I.St, +mc: I.Mch) -> Type:
  Sigma<&2, &1, List<&2, Bool>, oks => Ce.P2T(Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), I.Mch.gs(mc), oks), @+a: Wk.Aim -> Wkq.To(nr, a, Tg.Plain(Hq.TagRun(nr, nf, b, us, st, ev, oks)), I.Env.fs(ev)) ->
    Runs(Most(nf, Wkq.Hop.most(I.Env.fs(ev), nf), I.Env.fs(ev)), nr, a, ev, nf, f, b, us, st, oks, I.Mch.cfg(mc)))>

def some(+nr: Ck.Rule, +bd: Nat, +nf: Nat, +f: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +a: Wk.Aim, +ev: I.Env, +mc: I.Mch, +fit: Wkq.Fit(nr, ev, I.Mch.m(mc)), h: Wkq.Ways(nr, bd, nf, f, b, us, st, oks, a, ev, mc)) -> Runs(Most(nf, bd, I.Env.fs(ev)), nr, a, ev, nf, f, b, us, st, oks, I.Mch.cfg(mc)):
  (+n, w) = h
  steps(n, nr, bd, nf, f, b, us, st, oks, a, ev, mc, fit, w)

def follows.of(+nr: Ck.Rule, +nf: Nat, +ev: I.Env, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st: I.St, +mc: I.Mch, +fit: Wkq.Fit(nr, ev, I.Mch.m(mc)), h: Wkq.Walks(nr, Wkq.Hop.most(I.Env.fs(ev), nf), nf, f, b, us, st, ev, mc)) -> Follows(nr, nf, ev, f, us, b, st, mc):
  (+oks, (ho, go)) = h
  (oks, (ho, +a => t => some(nr, Wkq.Hop.most(I.Env.fs(ev), nf), nf, f, b, us, st, oks, a, ev, mc, fit, go(a)(t))))

# LEMMA: nf steps of Native from the start of f, for all aims with the same answers of the collector
def follows(+nr: Ck.Rule, +nf: Nat, +ev: I.Env, +hm: {Md.Has.host(I.Env.most(ev)) == Re.Nums.has_host(I.Env.n(ev)) : Bool}, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +b: Nt.Ins, +st: I.St, +mc: I.Mch, +fit: Wkq.Fit(nr, ev, I.Mch.m(mc)), +e: {Wkq.Code(nr, f, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>},
  h: H.Comes(f, us, ev, H.Low(), st, I.Mch.m(mc), I.Mch.gs(mc), I.Mch.cfg(mc))) -> Follows(nr, nf, ev, f, us, b, st, mc):
  follows.of(nr, nf, ev, f, us, b, st, mc, fit, Wkq.walk(nr, nf, ev, hm)(f)(us)(b)(st)(mc)(fit)(e)(h))
