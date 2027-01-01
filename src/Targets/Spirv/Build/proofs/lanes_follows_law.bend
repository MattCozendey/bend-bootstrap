# The steps of a walk from the steps of one hop
# =============================================
#
# For Follows.law of ./lanes_hops_more.bend. A hop is the run of one function up to its jump to the next one. Hop.law says all that Follows.law says, but of one hop: it ends there (Last), or it goes on with the next function (Jump). LEMMA follows: with it, Follows.law holds for the whole run, by induction on the steps of Native.
#
# Hop.law is OPEN. Its parts can be proven one by one, by the instruction of Native (`hop.ins` of ../../Link/proofs/ruled_ins_hop.bend goes the same way).

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_grows.bend as Cg
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hoc
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/tagged_hop.bend as Tg
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../Link/proofs/asked.bend as Ad
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_hop.bend as H
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ruled_ins_hop.bend as Hq
import ../../Link/proofs/ruled_ins_step.bend as Isq
import ../../Link/proofs/ruled_ins_turns.bend as Itq
import ../../Link/proofs/ruled_ins_walk.bend as Wkq
import ../../Link/proofs/ruled_keep.bend as Kq
import ../../Machine/proofs/host/kept.bend as Kt
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/more.bend as Mo
import ../../Model/shared/memory.bend as Mm
import ./lanes_asked_next.bend as An
import ./lanes_follows_given.bend as Gv
import ./lanes_follows_hops.bend as Fh
import ./lanes_framed.bend as Fd
import ./lanes_hops_ends_jump.bend as Ej
import ./lanes_hops_less.bend as Le
import ./lanes_hops_more.bend as Hm
import ./lanes_now.bend as N
import ./lanes_pushes.bend as Pu
import ./lanes_sent.bend as Sn
import ./lanes_ways.bend as Wy

# What is pushed
# --------------

# what a lane pushes in k steps from c, and its type. Only these two name them
def Hs() -> Data:
  N.Halfs()

def Fo(+k: Nat, +c: Md.Cfg, +most: U32) -> Hs():
  Sn.Frames(k, c, most)

def Frs() -> Data:
  Maybe<&2, List<&2, Nat>>

# nothing is pushed, where something is asked of it
def Free(as0: Frs(), +n: Lr.Nums, +hs: Hs()) -> Data:
  match as0:
    case None{}:
      Unit
    case Some{_}:
      Fd.Ordered(Some{Nil{}}, n, hs)

# One hop
# -------

def Ws() -> Data:
  List<&2, Nt.Wd>

def Bs() -> Data:
  List<&2, Bool>

def Gs() -> Data:
  List<&2, Maybe<&2, Nat>>

# the turns of k steps inside a function do what ak asks
def Mores(k: Nat, +ak: Mo.Asks, +c: Md.Cfg, +most: U32) -> Data:
  match k:
    case 0n:
      Unit
    case 1n+p:
      Gc.And(Hm.More.at(True{}, ak, c, most), Mores(p, ak, Mk.Step(c, most), most))

# without a host: the cell of the arrays is as it was, or one of the n steps writes in them (Arrays of ./lanes_hops_more.bend)
def Cells(+ev: I.Env, +st: I.St, +t: I.St, +n: Nat, +c: Md.Cfg) -> Data:
  Gc.Alt({Lr.Nums.has_host(I.Env.n(ev)) == True{} : Bool}, Gc.Alt({Nt.Mem.get(I.St.ws(t), Nt.Flat.at()) == Nt.Mem.get(I.St.ws(st), Nt.Flat.at()) : Nt.Wd}, Hp.Ex(Nat, i => Gc.And(Gc.Lt(i, n), Hm.Sets(Mk.Steps(i, c, I.Env.most(ev)))))))

# where the hop ends: k0 steps inside, and the jump
def Behind(+ev: I.Env, +mc: I.Mch, +k0: Nat) -> Md.Cfg:
  Mk.Step(Mk.Steps(k0, I.Mch.cfg(mc), I.Env.most(ev)), I.Env.most(ev))

# k0 steps inside the function f0 and the jump how go to the function g with the words vs. p steps of Native are left. oks1: the answers of this hop
def Facts(+nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch, +oks1: Bs(), +k0: Nat, +m2: Mm.Buffers, +gs2: Gs(), +p: Nat, +how: Isq.How, +g: Nt.Fn, +vs: Ws(), +t: I.St) -> Data:
  Gc.And(Gc.And({nf == 1n+p : Nat}, Gc.Le(1n+k0, Wkq.Hop.most(I.Env.fs(ev), nf))), Gc.And(Gc.And(Kq.Same3(I.Mch.m(mc), m2), Gw.GrantsKept(I.Mch.gs(mc), gs2)), Gc.And(Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), I.Mch.gs(mc), oks1),
    Gc.And(Gc.And({Kt.Steps.kept(Iq.Host(nr), k0, I.Mch.cfg(mc), I.Env.most(ev)) == True{} : Bool}, {Kt.Step.kept(Iq.Hop(nr), Mk.Steps(k0, I.Mch.cfg(mc), I.Env.most(ev)), I.Env.most(ev)) == True{} : Bool}),
      Gc.And(Gc.And(Hq.Fits(how, g, vs), Itq.Ins.at(how, nr, I.Env.at(ev, f0), Mk.Steps(k0, I.Mch.cfg(mc), I.Env.most(ev)))), Gc.And(H.Comes(g, vs, ev, H.Low(), t, m2, gs2, Behind(ev, mc, k0)),
        Gc.And({Gv.Quiet(1n+k0, I.Mch.cfg(mc), I.Env.most(ev)) == True{} : Bool}, Cells(ev, st, t, 1n+k0, I.Mch.cfg(mc)))))))))

# the run of Native, whatever the answers tl behind the hop are
def Runs.to(+nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch, +oks1: Bs(), +k0: Nat, +m2: Mm.Buffers, +gs2: Gs(), +p: Nat, +how: Isq.How, +g: Nt.Fn, +vs: Ws(), +t: I.St) -> Type:
  @+tl: Bs() -> {Hq.TagRun(nr, nf, b, us, st, ev, List.append(&2, Bool, oks1, tl)) == Wkq.Tail(how, p, g, vs, I.St.nt(t, ev, tl)) : Nt.Res}

# the turns do what ak asks, where the run of Native has the right words
def Does(+ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch, +oks1: Bs(), +k0: Nat, +m2: Mm.Buffers, +gs2: Gs(), +p: Nat, +how: Isq.How, +g: Nt.Fn, +vs: Ws(), +t: I.St) -> Type:
  @+tl: Bs() -> @+j: Maybe<&2, Nat> -> {(Bool.not(Mo.Asks.words(ak)) || Ad.Run.asked(ak, nr, nf, b, j, us, I.St.nt(st, ev, List.append(&2, Bool, oks1, tl)), I.Env.fs(ev))) == True{} : Bool} ->
    Gc.And(Mores(k0, ak, I.Mch.cfg(mc), I.Env.most(ev)), Hm.More.at(False{}, ak, Mk.Steps(k0, I.Mch.cfg(mc), I.Env.most(ev)), I.Env.most(ev)))

# the answers are fair, when those behind the hop are
def Fairs(+nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch, +oks1: Bs(), +k0: Nat, +m2: Mm.Buffers, +gs2: Gs(), +p: Nat, +how: Isq.How, +g: Nt.Fn, +vs: Ws(), +t: I.St) -> Type:
  @+tl: Bs() -> @+room: U32 -> {U32.is_lt(room, 65536) == True{} : Bool} -> Gv.Given(1n+k0, nr, room, I.Env.most(ev), I.Mch.cfg(mc)) ->
    Cg.Each(Nt.Ins, Wkq.Code(nr, g, vs, I.Env.fs(ev)), b2 => Cg.Fair(nr, U32.to_nat(room), p, b2, vs, I.St.nt(t, ev, tl), I.Env.fs(ev))) -> Cg.Fair(nr, U32.to_nat(room), nf, b, us, I.St.nt(st, ev, List.append(&2, Bool, oks1, tl)), I.Env.fs(ev))

# the frames ls that Native makes on the way to x are those of this hop, and x is behind it. Or this hop pushes none, and they are asked of what comes behind it
def Frames(+nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch, +oks1: Bs(), +k0: Nat, +m2: Mm.Buffers, +gs2: Gs(), +p: Nat, +how: Isq.How, +g: Nt.Fn, +vs: Ws(), +t: I.St) -> Type:
  @+tl: Bs() -> @+ls: List<&2, Nat> -> @+x: P.Stop -> Fd.Asked(Some{ls}, Wk.Aim.stop{x}, P.Stop{nf, f0, us, I.St.nt(st, ev, List.append(&2, Bool, oks1, tl))}, I.Env.fs(ev)) ->
    Gc.Alt(Gc.And({P.Stop{p, g, vs, I.St.nt(t, ev, tl)} == x : P.Stop}, Fd.Ordered(Some{ls}, I.Env.n(ev), Fo(1n+k0, I.Mch.cfg(mc), I.Env.most(ev)))),
      Gc.And(Free(Some{ls}, I.Env.n(ev), Fo(1n+k0, I.Mch.cfg(mc), I.Env.most(ev))), Fd.Asked(Some{ls}, Wk.Aim.stop{x}, P.Stop{p, g, vs, I.St.nt(t, ev, tl)}, I.Env.fs(ev))))

def Jump.at(+ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch, +oks1: Bs(), +k0: Nat, +m2: Mm.Buffers, +gs2: Gs(), +p: Nat, +how: Isq.How, +g: Nt.Fn, +vs: Ws(), +t: I.St) -> Type:
  Ce.P2T(Facts(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t), Ce.P2TT(Runs.to(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t), Ce.P2TT(Does(ak, nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t), Ce.P2TT(Fairs(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t), Frames(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t)))))

def Jump(+ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch) -> Type:
  Sigma<&2, &1, Bs(), oks1 => Sigma<&2, &1, Nat, k0 => Sigma<&2, &1, Mm.Buffers, m2 => Sigma<&2, &1, Gs(), gs2 => Sigma<&2, &1, Nat, p => Sigma<&2, &1, Isq.How, how => Sigma<&2, &1, Nt.Fn, g => Sigma<&2, &1, Ws(), vs => Sigma<&2, &1, I.St, t =>
    Jump.at(ak, nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t)>>>>>>>>>

# Answers of ./lanes_hops_more.bend with at most k steps, and with the gifts of the host as data
def Answers(+k: Nat, +ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch, +oks: Bs()) -> Type:
  Ce.P2T(Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), I.Mch.gs(mc), oks), (@+room: U32 -> {U32.is_lt(room, 65536) == True{} : Bool} -> Gv.Given(k, nr, room, I.Env.most(ev), I.Mch.cfg(mc)) -> Cg.Fair(nr, U32.to_nat(room), nf, b, us, I.St.nt(st, ev, oks), I.Env.fs(ev)))) &
    (@+a: Wk.Aim -> @+as0: Frs() -> Fd.Asked(as0, a, P.Stop{nf, f0, us, I.St.nt(st, ev, oks)}, I.Env.fs(ev)) -> Wkq.To(nr, a, Tg.Plain(Hq.TagRun(nr, nf, b, us, st, ev, oks)), I.Env.fs(ev)) -> Ad.Asked(ak, nr, Ad.Aim.left(a), nf, b, us, I.St.nt(st, ev, oks), I.Env.fs(ev)) ->
      Hm.Runs(k, as0, ak, nr, a, ev, nf, f0, b, us, st, oks, I.Mch.cfg(mc)))

def Some.answers(+k: Nat, +ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch) -> Type:
  Sigma<&2, &1, Bs(), oks => Answers(k, ak, nr, ev, nf, f0, b, us, st, mc, oks)>

# the hop is the last one, or it goes on
def Hops(+ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env) -> Type:
  @+nf: Nat -> @+f0: Nt.Fn -> @+b: Nt.Ins -> @+us: Ws() -> @+st: I.St -> @+mc: I.Mch -> Wkq.Fit(nr, ev, I.Mch.m(mc)) -> {Wkq.Code(nr, f0, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>} -> H.Comes(f0, us, ev, H.Low(), st, I.Mch.m(mc), I.Mch.gs(mc), I.Mch.cfg(mc)) ->
    Either<&1, &1, Some.answers(Wkq.Hop.most(I.Env.fs(ev), nf), ak, nr, ev, nf, f0, b, us, st, mc), Jump(ak, nr, ev, nf, f0, b, us, st, mc)>

# LAW, open: one hop, with the premises of Follows.law
def Hop.law() -> Type:
  @+ev: I.Env -> @+q: Ck.Rule -> @+helper: Bool -> @+count: Maybe<&2, Nat> -> @+ss: Mo.Vs() -> @+words: Bool -> {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool} -> Wy.Marked(q) -> Iq.Runs(I.Env.fs(ev)) -> Hm.Apart(ev, ss) -> {Mo.Then(helper, Bool.not(Md.Has.host(I.Env.most(ev)))) == True{} : Bool} ->
    @+xs: Md.Bytes() -> @+qs: Md.Bytes() -> Hops(Mo.Asks{q, helper, count, ss, words}, q, Hm.Env.streams(ev, xs, qs))

# a premise is used one time, so that the induction takes one copy for each hop. A def `hop` of Hop.law gives them: 0n => Unit{}, 1n+p => (hop(), many(p))
def Copies(n: Nat, -A: Type) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      A & Copies(p, A)

# The steps in front
# ------------------

def path.front(k: Nat, +m: Nat, +ak: Mo.Asks, +nr: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +oks: Bs(), +c: Md.Cfg, +hk: {Kt.Steps.kept(Iq.Host(nr), k, c, I.Env.most(ev)) == True{} : Bool}, +mo: Mores(k, ak, c, I.Env.most(ev)),
  h: Hm.Path(m, ak, nr, a, ev, nf, f0, b, us, st, oks, Mk.Steps(k, c, I.Env.most(ev)))) -> Hm.Path(Nat.add(k, m), ak, nr, a, ev, nf, f0, b, us, st, oks, c):
  match k mo:
    case 0n _:
      h
    case 1n+(+p) Tuple{+m1, +mr}:
      +d = Mk.Step(c, I.Env.most(ev))
      +x = Kt.Step.kept(Iq.Host(nr), c, I.Env.most(ev))
      +y = Kt.Steps.kept(Iq.Host(nr), p, d, I.Env.most(ev))
      Inl{((K.and.l(x, y, hk), m1), path.front(p, m, ak, nr, a, ev, nf, f0, b, us, st, oks, d, K.and.r(x, y, hk), mr, h))}

def jumped.front(k: Nat, +n: Nat, +ev: I.Env, +nr: Ck.Rule, +c: Md.Cfg, h: Hm.Jumped(ev, nr, n, Mk.Steps(k, c, I.Env.most(ev)))) -> Hm.Jumped(ev, nr, Nat.add(k, n), c):
  match k:
    case 0n:
      h
    case 1n+(+p):
      Ej.jumped.up(ev, nr, Nat.add(p, n), c, jumped.front(p, n, ev, nr, Mk.Step(c, I.Env.most(ev)), h))

def steps.add(k: Nat, +i: Nat, +c: Md.Cfg, +most: U32) -> {Mk.Steps(Nat.add(k, i), c, most) == Mk.Steps(i, Mk.Steps(k, c, most), most) : Md.Cfg}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      steps.add(p, i, Mk.Step(c, most), most)

# The forks
# ---------

def pushed.none(hs: Hs(), +ls: List<&2, Nat>, +n: Lr.Nums, h: Fd.Ordered(Some{Nil{}}, n, hs)) -> Fd.Ordered(Some{ls}, n, hs):
  match hs h:
    case Nil{} _:
      Ej.pushed.nil(ls, n)
    case Con{+x, +r} e:
      Empty.absurd(Fd.Ordered(Some{ls}, n, Con{x, r}), e)

def pushed.behind(hs: Hs(), +ls: List<&2, Nat>, +n: Lr.Nums, +ts: Hs(), h: Fd.Ordered(Some{Nil{}}, n, hs), o: Fd.Ordered(Some{ls}, n, ts)) -> Fd.Ordered(Some{ls}, n, List.append(&2, N.Half, hs, ts)):
  match hs h:
    case Nil{} _:
      o
    case Con{+x, +r} e:
      Empty.absurd(Fd.Ordered(Some{ls}, n, List.append(&2, N.Half, Con{x, r}, ts)), e)

def ordered.behind(as0: Frs(), +n: Lr.Nums, +hs: Hs(), +ts: Hs(), f: Free(as0, n, hs), o: Fd.Ordered(as0, n, ts)) -> Fd.Ordered(as0, n, List.append(&2, N.Half, hs, ts)):
  match as0 f o:
    case None{} _ _:
      Unit{}
    case Some{+ls} f1 o1:
      pushed.behind(hs, ls, n, ts, f1, o1)

# Behind the hop
# --------------

# the rest of the way, from d. hs: what the hop pushed
def After(+as0: Frs(), +hs: Hs(), +ak: Mo.Asks, +nr: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +p: Nat, +g: Nt.Fn, +b2: Nt.Ins, +vs: Ws(), +t: I.St, +oks2: Bs(), +d: Md.Cfg) -> Data:
  Hp.Ex(Nat, n => Gc.And(Gc.Le(n, Itq.Most(p, Wkq.Hop.most(I.Env.fs(ev), p), I.Env.fs(ev))), Gc.And(Hm.Path(n, ak, nr, a, ev, p, g, b2, vs, t, oks2, d), Gc.And(Fd.Ordered(as0, I.Env.n(ev), List.append(&2, N.Half, hs, Fo(n, d, I.Env.most(ev)))), Gc.And(Gc.Alt({n == 0n : Nat}, Hm.Ends(a, ev, nr, n, d)), Hm.Arrays(a, ev, t, n, d))))))

def after.runs(+as0: Frs(), +hs: Hs(), +ak: Mo.Asks, +nr: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +p: Nat, +g: Nt.Fn, +b2: Nt.Ins, +vs: Ws(), +t: I.St, +oks2: Bs(), +d: Md.Cfg, +f: Free(as0, I.Env.n(ev), hs),
  h: Hm.Runs(Itq.Most(p, Wkq.Hop.most(I.Env.fs(ev), p), I.Env.fs(ev)), as0, ak, nr, a, ev, p, g, b2, vs, t, oks2, d)) -> After(as0, hs, ak, nr, a, ev, p, g, b2, vs, t, oks2, d):
  (+n, (+l, (+q, (+o, (+e, +r))))) = h
  (n, (l, (q, (ordered.behind(as0, I.Env.n(ev), hs, Fo(n, d, I.Env.most(ev)), f, o), (Inr{e}, r)))))

def arrays.zero(x: P.Stop, +ev: I.Env, +p: Nat, +g: Nt.Fn, +vs: Ws(), +t: I.St, +oks2: Bs(), +d: Md.Cfg, e: {P.Stop{p, g, vs, I.St.nt(t, ev, oks2)} == x : P.Stop}) -> Hm.Arrays(Wk.Aim.stop{x}, ev, t, 0n, d):
  %e : Hm.Arrays(Wk.Aim.stop{_}, ev, t, 0n, d)
  Inr{Inl{{==}}}

def after.stop(+as0: Frs(), +hs: Hs(), +ak: Mo.Asks, +nr: Ck.Rule, +x: P.Stop, +ev: I.Env, +p: Nat, +g: Nt.Fn, +b2: Nt.Ins, +vs: Ws(), +t: I.St, +oks2: Bs(), +d: Md.Cfg, +s: Itq.At.start(nr, g, vs, ev, t, d), +e: {P.Stop{p, g, vs, I.St.nt(t, ev, oks2)} == x : P.Stop}, +o: Fd.Ordered(as0, I.Env.n(ev), hs)) ->
  After(as0, hs, ak, nr, Wk.Aim.stop{x}, ev, p, g, b2, vs, t, oks2, d):
  (0n, (K.le.of_zero(Itq.Most(p, Wkq.Hop.most(I.Env.fs(ev), p), I.Env.fs(ev))), ((e, s), ((%Equal.sym(Hs(), List.append(&2, N.Half, hs, Nil{}), hs, K.app.nil(N.Half, hs)) : Fd.Ordered(as0, I.Env.n(ev), _); o), (Inl{{==}}, arrays.zero(x, ev, p, g, vs, t, oks2, d, e))))))

# the next function is the stop x, or the run goes on in it
def Turn(+as0: Frs(), +hs: Hs(), +nr: Ck.Rule, +x: P.Stop, +ev: I.Env, +p: Nat, +g: Nt.Fn, +b2: Nt.Ins, +vs: Ws(), +t: I.St, +oks2: Bs()) -> Data:
  Gc.Alt(Gc.And({P.Stop{p, g, vs, I.St.nt(t, ev, oks2)} == x : P.Stop}, Fd.Ordered(as0, I.Env.n(ev), hs)),
    Gc.And(Gc.And(Free(as0, I.Env.n(ev), hs), Fd.Asked(as0, Wk.Aim.stop{x}, P.Stop{p, g, vs, I.St.nt(t, ev, oks2)}, I.Env.fs(ev))), Pc.Passes(nr, p, b2, vs, I.St.nt(t, ev, oks2), I.Env.fs(ev), x)))

def Hit(hit: Bool, +nr: Ck.Rule, +x: P.Stop, +ev: I.Env, +p: Nat, +g: Nt.Fn, +b2: Nt.Ins, +vs: Ws(), +t: I.St, +oks2: Bs()) -> Data:
  P.Pick(hit, {P.Stop{p, g, vs, I.St.nt(t, ev, oks2)} == x : P.Stop}, Pc.Passes(nr, p, b2, vs, I.St.nt(t, ev, oks2), I.Env.fs(ev), x))

def turn.none(hit: Bool, +hs: Hs(), +nr: Ck.Rule, +x: P.Stop, +ev: I.Env, +p: Nat, +g: Nt.Fn, +b2: Nt.Ins, +vs: Ws(), +t: I.St, +oks2: Bs(), z: Hit(hit, nr, x, ev, p, g, b2, vs, t, oks2)) -> Turn(None{}, hs, nr, x, ev, p, g, b2, vs, t, oks2):
  match hit:
    case True{}:
      Inl{(z, Unit{})}
    case False{}:
      Inr{((Unit{}, Unit{}), z)}

def turn.some(hit: Bool, +ls: List<&2, Nat>, +hs: Hs(), +nr: Ck.Rule, +x: P.Stop, +ev: I.Env, +p: Nat, +g: Nt.Fn, +b2: Nt.Ins, +vs: Ws(), +t: I.St, +oks2: Bs(), z: Hit(hit, nr, x, ev, p, g, b2, vs, t, oks2),
  o: Gc.Alt(Gc.And({P.Stop{p, g, vs, I.St.nt(t, ev, oks2)} == x : P.Stop}, Fd.Ordered(Some{ls}, I.Env.n(ev), hs)), Gc.And(Free(Some{ls}, I.Env.n(ev), hs), Fd.Asked(Some{ls}, Wk.Aim.stop{x}, P.Stop{p, g, vs, I.St.nt(t, ev, oks2)}, I.Env.fs(ev))))) -> Turn(Some{ls}, hs, nr, x, ev, p, g, b2, vs, t, oks2):
  match hit z o:
    case _ _ Inl{q}:
      Inl{q}
    case True{} e Inr{Tuple{f, _}}:
      Inl{(e, pushed.none(hs, ls, I.Env.n(ev), f))}
    case False{} w Inr{q}:
      Inr{(q, w)}

def Goes(+ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env, +p: Nat, +g: Nt.Fn, +b2: Nt.Ins, +vs: Ws(), +t: I.St, +oks2: Bs(), +d: Md.Cfg) -> Type:
  @+a: Wk.Aim -> @+as0: Frs() -> Fd.Asked(as0, a, P.Stop{p, g, vs, I.St.nt(t, ev, oks2)}, I.Env.fs(ev)) -> Wkq.To(nr, a, Tg.Plain(Hq.TagRun(nr, p, b2, vs, t, ev, oks2)), I.Env.fs(ev)) -> Ad.Asked(ak, nr, Ad.Aim.left(a), p, b2, vs, I.St.nt(t, ev, oks2), I.Env.fs(ev)) ->
    Hm.Runs(Itq.Most(p, Wkq.Hop.most(I.Env.fs(ev), p), I.Env.fs(ev)), as0, ak, nr, a, ev, p, g, b2, vs, t, oks2, d)

def after.turn(+as0: Frs(), +hs: Hs(), +ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env, +x: P.Stop, +p: Nat, +g: Nt.Fn, +b2: Nt.Ins, +vs: Ws(), +t: I.St, +oks2: Bs(), +d: Md.Cfg, +s: Itq.At.start(nr, g, vs, ev, t, d), +w: Ad.Asked(ak, nr, Ad.Aim.left(Wk.Aim.stop{x}), p, b2, vs, I.St.nt(t, ev, oks2), I.Env.fs(ev)),
  tu: Turn(as0, hs, nr, x, ev, p, g, b2, vs, t, oks2), go: Goes(ak, nr, ev, p, g, b2, vs, t, oks2, d)) -> After(as0, hs, ak, nr, Wk.Aim.stop{x}, ev, p, g, b2, vs, t, oks2, d):
  match tu:
    case Inl{Tuple{+e, +o}}:
      after.stop(as0, hs, ak, nr, x, ev, p, g, b2, vs, t, oks2, d, s, e, o)
    case Inr{Tuple{Tuple{+f, +q}, +z}}:
      after.runs(as0, hs, ak, nr, Wk.Aim.stop{x}, ev, p, g, b2, vs, t, oks2, d, f, go(Wk.Aim.stop{x})(as0)(q)(Wkq.bare(nr, Wk.Aim.stop{x}, p, b2, vs, t, ev, oks2, Hoc.comes(nr, p, b2, vs, I.St.nt(t, ev, oks2), I.Env.fs(ev), x, z)))(w))

def Enters(+nr: Ck.Rule, +x: P.Stop, +ev: I.Env, +p: Nat, +g: Nt.Fn, +b2: Nt.Ins, +vs: Ws(), +t: I.St, +oks2: Bs()) -> Data:
  Hp.Ex(Bool, hit => Hit(hit, nr, x, ev, p, g, b2, vs, t, oks2))

def enters(+nr: Ck.Rule, +x: P.Stop, +ev: I.Env, +p: Nat, +g: Nt.Fn, +b2: Nt.Ins, +vs: Ws(), +t: I.St, +oks2: Bs(), +e: {Wkq.Code(nr, g, vs, I.Env.fs(ev)) == Some{b2} : Maybe<&2, Nt.Ins>}, h: Hoc.Enter(nr, p, g, vs, I.St.nt(t, ev, oks2), I.Env.fs(ev), x)) -> Enters(nr, x, ev, p, g, b2, vs, t, oks2):
  (+b3, (e3, (+hit, z))) = h
  +eb = K.some.inj(Nt.Ins, b3, b2, Equal.trans(Maybe<&2, Nt.Ins>, Some{b3}, Wkq.Code(nr, g, vs, I.Env.fs(ev)), Some{b2}, Equal.sym(Maybe<&2, Nt.Ins>, Wkq.Code(nr, g, vs, I.Env.fs(ev)), Some{b3}, e3), e))
  (hit, (%eb : Hit(hit, nr, x, ev, p, g, _, vs, t, oks2); z))

def turn.of(as0: Frs(), +ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch, +oks1: Bs(), +k0: Nat, +m2: Mm.Buffers, +gs2: Gs(), +p: Nat, +how: Isq.How, +g: Nt.Fn, +vs: Ws(), +t: I.St, +x: P.Stop, +b2: Nt.Ins, +oks2: Bs(), h: Enters(nr, x, ev, p, g, b2, vs, t, oks2), q: Fd.Asked(as0, Wk.Aim.stop{x}, P.Stop{nf, f0, us, I.St.nt(st, ev, List.append(&2, Bool, oks1, oks2))}, I.Env.fs(ev)), o: Frames(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t)) ->
  Turn(as0, Fo(1n+k0, I.Mch.cfg(mc), I.Env.most(ev)), nr, x, ev, p, g, b2, vs, t, oks2):
  match as0 h q:
    case None{} Tuple{+hit, +z} _:
      turn.none(hit, Fo(1n+k0, I.Mch.cfg(mc), I.Env.most(ev)), nr, x, ev, p, g, b2, vs, t, oks2, z)
    case Some{+ls} Tuple{+hit, +z} q1:
      turn.some(hit, ls, Fo(1n+k0, I.Mch.cfg(mc), I.Env.most(ev)), nr, x, ev, p, g, b2, vs, t, oks2, z, o(oks2)(ls)(x)(q1))

def whole(+nr: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +p: Nat, +g: Nt.Fn, +b2: Nt.Ins, +vs: Ws(), +t: I.St, +oks2: Bs(), +x: Nt.Res, +e: {Wkq.Code(nr, g, vs, I.Env.fs(ev)) == Some{b2} : Maybe<&2, Nt.Ins>}, h: {Pc.Fn.run(nr, p, g, vs, I.St.nt(t, ev, oks2), I.Env.fs(ev)) == x : Nt.Res}) ->
  {Hoc.Last(nr, Hoc.run(nr, p, b2, vs, I.St.nt(t, ev, oks2), I.Env.fs(ev)), I.Env.fs(ev)) == x : Nt.Res}:
  Wkq.whole(nr, p, g, vs, b2, I.St.nt(t, ev, oks2), I.Env.fs(ev), x, e, h)

def after.of(a: Wk.Aim, as0: Frs(), +ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch, +oks1: Bs(), +k0: Nat, +m2: Mm.Buffers, +gs2: Gs(), +p: Nat, +how: Isq.How, +g: Nt.Fn, +vs: Ws(), +t: I.St, +b2: Nt.Ins, +oks2: Bs(), +s: Itq.At.start(nr, g, vs, ev, t, Behind(ev, mc, k0)), +ec: {Wkq.Code(nr, g, vs, I.Env.fs(ev)) == Some{b2} : Maybe<&2, Nt.Ins>}, q: Fd.Asked(as0, a, P.Stop{nf, f0, us, I.St.nt(st, ev, List.append(&2, Bool, oks1, oks2))}, I.Env.fs(ev)),
  h: Wkq.To(nr, a, Ho.tail(p, g, vs, I.St.nt(t, ev, oks2)), I.Env.fs(ev)), w: Ad.Asked(ak, nr, Ad.Aim.left(a), p, b2, vs, I.St.nt(t, ev, oks2), I.Env.fs(ev)), o: Frames(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t), go: Goes(ak, nr, ev, p, g, b2, vs, t, oks2, Behind(ev, mc, k0))) ->
  After(as0, Fo(1n+k0, I.Mch.cfg(mc), I.Env.most(ev)), ak, nr, a, ev, p, g, b2, vs, t, oks2, Behind(ev, mc, k0)):
  match a as0 q h:
    case Wk.Aim.stop{+x} +as1 q1 h1:
      after.turn(as1, Fo(1n+k0, I.Mch.cfg(mc), I.Env.most(ev)), ak, nr, ev, x, p, g, b2, vs, t, oks2, Behind(ev, mc, k0), s, w, turn.of(as1, ak, nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t, x, b2, oks2, enters(nr, x, ev, p, g, b2, vs, t, oks2, ec, h1), q1, o), go)
    case Wk.Aim.last{+v, +z} None{} _ h1:
      after.runs(None{}, Fo(1n+k0, I.Mch.cfg(mc), I.Env.most(ev)), ak, nr, Wk.Aim.last{v, z}, ev, p, g, b2, vs, t, oks2, Behind(ev, mc, k0), Unit{}, go(Wk.Aim.last{v, z})(None{})(Unit{})(Wkq.bare(nr, Wk.Aim.last{v, z}, p, b2, vs, t, ev, oks2, whole(nr, Wk.Aim.last{v, z}, ev, p, g, b2, vs, t, oks2, Nt.Res.ret{v, z}, ec, h1)))(w))
    case Wk.Aim.trap{} None{} _ h1:
      after.runs(None{}, Fo(1n+k0, I.Mch.cfg(mc), I.Env.most(ev)), ak, nr, Wk.Aim.trap{}, ev, p, g, b2, vs, t, oks2, Behind(ev, mc, k0), Unit{}, go(Wk.Aim.trap{})(None{})(Unit{})(Wkq.bare(nr, Wk.Aim.trap{}, p, b2, vs, t, ev, oks2, whole(nr, Wk.Aim.trap{}, ev, p, g, b2, vs, t, oks2, Nt.Res.trap{}, ec, h1)))(w))
    case Wk.Aim.last{+v, +z} Some{+ls} q1 _:
      Empty.absurd(After(Some{ls}, Fo(1n+k0, I.Mch.cfg(mc), I.Env.most(ev)), ak, nr, Wk.Aim.last{v, z}, ev, p, g, b2, vs, t, oks2, Behind(ev, mc, k0)), q1)
    case Wk.Aim.trap{} Some{+ls} q1 _:
      Empty.absurd(After(Some{ls}, Fo(1n+k0, I.Mch.cfg(mc), I.Env.most(ev)), ak, nr, Wk.Aim.trap{}, ev, p, g, b2, vs, t, oks2, Behind(ev, mc, k0)), q1)

# The hop in front
# ----------------

def ends.front(a: Wk.Aim, +n: Nat, +ev: I.Env, +nr: Ck.Rule, +f0: Nt.Fn, +how: Isq.How, +k0: Nat, +mc: I.Mch, +ia: Itq.Ins.at(how, nr, I.Env.at(ev, f0), Mk.Steps(k0, I.Mch.cfg(mc), I.Env.most(ev))), h: Gc.Alt({n == 0n : Nat}, Hm.Ends(a, ev, nr, n, Behind(ev, mc, k0)))) -> Hm.Ends(a, ev, nr, Nat.add(k0, 1n+n), I.Mch.cfg(mc)):
  match a h:
    case Wk.Aim.stop{_} Inl{e}:
      jumped.front(k0, 1n+n, ev, nr, I.Mch.cfg(mc), (0n, (how, (f0, (Equal.cong(Nat, Nat, x => 1n+x, n, 0n, e), ia)))))
    case Wk.Aim.stop{_} Inr{j}:
      jumped.front(k0, 1n+n, ev, nr, I.Mch.cfg(mc), Ej.jumped.up(ev, nr, n, Mk.Steps(k0, I.Mch.cfg(mc), I.Env.most(ev)), j))
    case Wk.Aim.last{_, _} _:
      Unit{}
    case Wk.Aim.trap{} _:
      Unit{}

def lt.le(a: Nat, b: Nat, h: Gc.Lt(a, b)) -> Gc.Le(1n+a, b):
  match a b h:
    case 0n 0n e:
      K.ff(Gc.Le(1n, 0n), e)
    case 0n 1n+(+q) _:
      K.le.both(0n, q, K.le.of_zero(q))
    case 1n+p 0n e:
      K.ff(Gc.Le(2n+p, 0n), e)
    case 1n+p 1n+q e:
      lt.le(p, q, e)

# the step i behind the hop is one of the whole way
def lt.behind(+k0: Nat, +i: Nat, +n: Nat, +h: Gc.Lt(i, n)) -> Gc.Lt(Nat.add(k0, 1n+i), Nat.add(k0, 1n+n)):
  K.le.lt(Nat.add(k0, 1n+i), Nat.add(k0, 1n+n), (%K.add.succ(k0, 1n+i) : Gc.Le(_, Nat.add(k0, 1n+n)); K.le.mono(k0, 2n+i, 1n+n, K.le.both(1n+i, n, lt.le(i, n, h)))))

# and one of the hop is too
def lt.front(+k0: Nat, +i: Nat, +n: Nat, +h: Gc.Lt(i, 1n+k0)) -> Gc.Lt(i, Nat.add(k0, 1n+n)):
  K.le.lt(i, Nat.add(k0, 1n+n), (%Equal.sym(Nat, Nat.add(k0, 1n+n), 1n+Nat.add(k0, n), K.add.succ(k0, n)) : Gc.Le(1n+i, _); K.le.trans(1n+i, 1n+k0, 1n+Nat.add(k0, n), lt.le(i, 1n+k0, h), K.le.both(k0, Nat.add(k0, n), K.le.add(k0, n)))))

def sets.behind(+k0: Nat, +i: Nat, +ev: I.Env, +mc: I.Mch, h: Hm.Sets(Mk.Steps(i, Behind(ev, mc, k0), I.Env.most(ev)))) -> Hm.Sets(Mk.Steps(Nat.add(k0, 1n+i), I.Mch.cfg(mc), I.Env.most(ev))):
  %Equal.sym(Md.Cfg, Mk.Steps(Nat.add(k0, 1n+i), I.Mch.cfg(mc), I.Env.most(ev)), Mk.Steps(1n+i, Mk.Steps(k0, I.Mch.cfg(mc), I.Env.most(ev)), I.Env.most(ev)), steps.add(k0, 1n+i, I.Mch.cfg(mc), I.Env.most(ev))) : Hm.Sets(_)
  h

def cells.join(+k0: Nat, +n: Nat, +ev: I.Env, +st: I.St, +t: I.St, +mc: I.Mch, +m: Ws(), ce: Cells(ev, st, t, 1n+k0, I.Mch.cfg(mc)),
  h: Gc.Alt({Lr.Nums.has_host(I.Env.n(ev)) == True{} : Bool}, Gc.Alt({Nt.Mem.get(m, Nt.Flat.at()) == Nt.Mem.get(I.St.ws(t), Nt.Flat.at()) : Nt.Wd}, Hp.Ex(Nat, i => Gc.And(Gc.Lt(i, n), Hm.Sets(Mk.Steps(i, Behind(ev, mc, k0), I.Env.most(ev)))))))) ->
  Gc.Alt({Lr.Nums.has_host(I.Env.n(ev)) == True{} : Bool}, Gc.Alt({Nt.Mem.get(m, Nt.Flat.at()) == Nt.Mem.get(I.St.ws(st), Nt.Flat.at()) : Nt.Wd}, Hp.Ex(Nat, i => Gc.And(Gc.Lt(i, Nat.add(k0, 1n+n)), Hm.Sets(Mk.Steps(i, I.Mch.cfg(mc), I.Env.most(ev))))))):
  match ce h:
    case _ Inl{e}:
      Inl{e}
    case _ Inr{Inr{Tuple{+i, Tuple{+l, +s}}}}:
      Inr{Inr{(Nat.add(k0, 1n+i), (lt.behind(k0, i, n, l), sets.behind(k0, i, ev, mc, s)))}}
    case Inl{e} Inr{Inl{_}}:
      Inl{e}
    case Inr{Inl{e2}} Inr{Inl{e}}:
      Inr{Inl{Equal.trans(Nt.Wd, Nt.Mem.get(m, Nt.Flat.at()), Nt.Mem.get(I.St.ws(t), Nt.Flat.at()), Nt.Mem.get(I.St.ws(st), Nt.Flat.at()), e, e2)}}
    case Inr{Inr{Tuple{+i, Tuple{+l, +s}}}} Inr{Inl{_}}:
      Inr{Inr{(i, (lt.front(k0, i, n, l), s))}}

def arrays.front(a: Wk.Aim, +k0: Nat, +n: Nat, +ev: I.Env, +st: I.St, +t: I.St, +mc: I.Mch, ce: Cells(ev, st, t, 1n+k0, I.Mch.cfg(mc)), h: Hm.Arrays(a, ev, t, n, Behind(ev, mc, k0))) -> Hm.Arrays(a, ev, st, Nat.add(k0, 1n+n), I.Mch.cfg(mc)):
  match a h:
    case Wk.Aim.stop{P.Stop{_, _, _, Nt.State{+m, _, _, _, _}}} h1:
      cells.join(k0, n, ev, st, t, mc, m, ce, h1)
    case Wk.Aim.last{_, _} _:
      Unit{}
    case Wk.Aim.trap{} _:
      Unit{}

def forks.front(+k0: Nat, +n: Nat, +c: Md.Cfg, +most: U32) -> {List.append(&2, N.Half, Fo(1n+k0, c, most), Fo(n, Mk.Step(Mk.Steps(k0, c, most), most), most)) == Fo(Nat.add(k0, 1n+n), c, most) : Hs()}:
  %Equal.sym(Nat, Nat.add(k0, 1n+n), 1n+Nat.add(k0, n), K.add.succ(k0, n)) : {List.append(&2, N.Half, Fo(1n+k0, c, most), Fo(n, Mk.Step(Mk.Steps(k0, c, most), most), most)) == Fo(_, c, most) : Hs()}
  %Fh.succ(k0, c, most) : {List.append(&2, N.Half, Fo(1n+k0, c, most), Fo(n, _, most)) == Fo(Nat.add(1n+k0, n), c, most) : Hs()}
  Equal.sym(Hs(), Fo(Nat.add(1n+k0, n), c, most), List.append(&2, N.Half, Fo(1n+k0, c, most), Fo(n, Mk.Steps(1n+k0, c, most), most)), Ej.forks.add(1n+k0, n, c, most))

# the hop, and the rest of the way
def runs.on(+as0: Frs(), +a: Wk.Aim, +ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch, +oks1: Bs(), +k0: Nat, +m2: Mm.Buffers, +gs2: Gs(), +p: Nat, +how: Isq.How, +g: Nt.Fn, +vs: Ws(), +t: I.St, +b2: Nt.Ins, +oks2: Bs(), +fa: Facts(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t), +fit: Wkq.Fit(nr, ev, m2), +ec: {Wkq.Code(nr, g, vs, I.Env.fs(ev)) == Some{b2} : Maybe<&2, Nt.Ins>}, +er: {Hq.TagRun(nr, nf, b, us, st, ev, List.append(&2, Bool, oks1, oks2)) == Wkq.Tail(how, p, g, vs, I.St.nt(t, ev, oks2)) : Nt.Res},
  w: Gc.And(Mores(k0, ak, I.Mch.cfg(mc), I.Env.most(ev)), Hm.More.at(False{}, ak, Mk.Steps(k0, I.Mch.cfg(mc), I.Env.most(ev)), I.Env.most(ev))), h: After(as0, Fo(1n+k0, I.Mch.cfg(mc), I.Env.most(ev)), ak, nr, a, ev, p, g, b2, vs, t, oks2, Behind(ev, mc, k0))) ->
  Hm.Runs(Itq.Most(nf, Wkq.Hop.most(I.Env.fs(ev), nf), I.Env.fs(ev)), as0, ak, nr, a, ev, nf, f0, b, us, st, List.append(&2, Bool, oks1, oks2), I.Mch.cfg(mc)):
  ((+en, +hk), (_, (_, ((+kp, +kh), ((+ft, +ia), (+co, (_, +ce))))))) = fa
  (+mo, +mj) = w
  (+n, (+l, (+q, (+o, (+e, +r))))) = h
  +c = {I.Mch.cfg(mc) : Md.Cfg}
  (Nat.add(k0, 1n+n), (Itq.most.hop(k0, n, Wkq.Hop.most(I.Env.fs(ev), nf), nf, p, I.Env.fs(ev), en, hk, l),
    (path.front(k0, 1n+n, ak, nr, a, ev, nf, f0, b, us, st, List.append(&2, Bool, oks1, oks2), c, kp, mo, Inr{(p, (how, (g, (vs, (t, (oks2, (b2, ((((en, (er, ft)), ((ia, kh), ((m2, (gs2, (fit, co))), ec))), mj), q))))))))}),
      ((%forks.front(k0, n, c, I.Env.most(ev)) : Fd.Ordered(as0, I.Env.n(ev), _); o), (ends.front(a, n, ev, nr, f0, how, k0, mc, ia, e), arrays.front(a, k0, n, ev, st, t, mc, ce, r))))))

# The words
# ---------

def here.at(b0: Bool, +q: Bool, h: {b0 == False{} : Bool}, g: {(b0 || q) == True{} : Bool}) -> {q == True{} : Bool}:
  match b0 h:
    case True{} e:
      K.ft({q == True{} : Bool}, e)
    case False{} _:
      g

def here.words(w: Bool, +b0: Bool, +q: Bool, +h: {b0 == False{} : Bool}, g: {(Bool.not(w) || (b0 || q)) == True{} : Bool}) -> {(Bool.not(w) || q) == True{} : Bool}:
  match w:
    case True{}:
      here.at(b0, q, h, g)
    case False{}:
      {==}

def le.not(a: Nat, b: Nat, h: Gc.Le(1n+a, b)) -> {Nat.is_le(b, a) == False{} : Bool}:
  match a b h:
    case _ 0n e:
      K.ff({Nat.is_le(0n, a) == False{} : Bool}, e)
    case 0n 1n+_ _:
      {==}
    case 1n+p 1n+q e:
      le.not(p, q, e)

# the stop is behind the start
def here.not(a: Wk.Aim, +nr: Ck.Rule, +ev: I.Env, +nf: Nat, +b: Nt.Ins, +us: Ws(), +st: I.St, +oks: Bs(), h: Wkq.To(nr, a, Tg.Plain(Hq.TagRun(nr, nf, b, us, st, ev, oks)), I.Env.fs(ev))) -> {Ad.Here(Ad.Aim.left(a), nf) == False{} : Bool}:
  match a h:
    case Wk.Aim.stop{P.Stop{+j, +f, +ws, +s}} h1:
      le.not(j, nf, Le.less(nr, nf, b, us, I.St.nt(st, ev, oks), I.Env.fs(ev), P.Stop{j, f, ws, s})(Wkq.To.cong(nr, Wk.Aim.stop{P.Stop{j, f, ws, s}}, I.Env.fs(ev), Tg.Plain(Hq.TagRun(nr, nf, b, us, st, ev, oks)), Hoc.run(nr, nf, b, us, I.St.nt(st, ev, oks), I.Env.fs(ev)),
        Equal.sym(Nt.Res, Hoc.run(nr, nf, b, us, I.St.nt(st, ev, oks), I.Env.fs(ev)), Tg.Plain(Hq.TagRun(nr, nf, b, us, st, ev, oks)), Tg.plain(nr, nf, b, us, I.St.nt(st, ev, oks), I.Env.fs(ev))), h1)))
    case Wk.Aim.last{_, _} _:
      {==}
    case Wk.Aim.trap{} _:
      {==}

# The gifts of the host
# ---------------------

def given.front(+room: U32, +nr: Ck.Rule, +ev: I.Env, +nf: Nat, +mc: I.Mch, +k0: Nat, +hk: Gc.Le(1n+k0, Wkq.Hop.most(I.Env.fs(ev), nf)), h: Gv.Given(Itq.Most(nf, Wkq.Hop.most(I.Env.fs(ev), nf), I.Env.fs(ev)), nr, room, I.Env.most(ev), I.Mch.cfg(mc))) -> Gv.Given(1n+k0, nr, room, I.Env.most(ev), I.Mch.cfg(mc)):
  +bd = {Wkq.Hop.most(I.Env.fs(ev), nf) : Nat}
  Gv.front(1n+k0, Itq.Most(nf, bd, I.Env.fs(ev)), nr, room, I.Env.most(ev), I.Mch.cfg(mc), K.le.trans(1n+k0, bd, Itq.Most(nf, bd, I.Env.fs(ev)), hk, K.le.add(bd, Nat.mul(nf, bd))), h)

def given.behind(+room: U32, +nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch, +oks1: Bs(), +k0: Nat, +m2: Mm.Buffers, +gs2: Gs(), +p: Nat, +how: Isq.How, +g: Nt.Fn, +vs: Ws(), +t: I.St, +fa: Facts(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t), +h: Gv.Given(Itq.Most(nf, Wkq.Hop.most(I.Env.fs(ev), nf), I.Env.fs(ev)), nr, room, I.Env.most(ev), I.Mch.cfg(mc))) ->
  Gv.Given(Itq.Most(p, Wkq.Hop.most(I.Env.fs(ev), p), I.Env.fs(ev)), nr, room, I.Env.most(ev), Behind(ev, mc, k0)):
  ((+en, +hk), (_, (_, ((+kp, +kh), (_, (+co, (+qu, _))))))) = fa
  +bd = {Wkq.Hop.most(I.Env.fs(ev), nf) : Nat}
  +n = {Itq.Most(p, Wkq.Hop.most(I.Env.fs(ev), p), I.Env.fs(ev)) : Nat}
  +c = {I.Mch.cfg(mc) : Md.Cfg}
  +d = {Behind(ev, mc, k0) : Md.Cfg}
  Gv.back(1n+k0, n, nr, room, I.Env.most(ev), c, d, qu, Fh.steps(k0, nr, c, I.Env.most(ev), kp, kh), Fh.succ(k0, c, I.Env.most(ev)), Itq.sound.comes(g, vs, ev, t, m2, gs2, d, co),
    Gv.front(Nat.add(1n+k0, n), Itq.Most(nf, bd, I.Env.fs(ev)), nr, room, I.Env.most(ev), c, (%K.add.succ(k0, n) : Gc.Le(_, Itq.Most(nf, bd, I.Env.fs(ev))); Itq.most.hop(k0, n, bd, nf, p, I.Env.fs(ev), en, hk, K.le.refl(n))), h))

# The hop and the answers behind it
# ---------------------------------

def aims(+a: Wk.Aim, +as0: Frs(), +ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch, +oks1: Bs(), +k0: Nat, +m2: Mm.Buffers, +gs2: Gs(), +p: Nat, +how: Isq.How, +g: Nt.Fn, +vs: Ws(), +t: I.St, +b2: Nt.Ins, +oks2: Bs(), +fa: Facts(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t), +fit: Wkq.Fit(nr, ev, m2), +ec: {Wkq.Code(nr, g, vs, I.Env.fs(ev)) == Some{b2} : Maybe<&2, Nt.Ins>}, +er: {Hq.TagRun(nr, nf, b, us, st, ev, List.append(&2, Bool, oks1, oks2)) == Wkq.Tail(how, p, g, vs, I.St.nt(t, ev, oks2)) : Nt.Res}, +co: H.Comes(g, vs, ev, H.Low(), t, m2, gs2, Behind(ev, mc, k0)),
  q: Fd.Asked(as0, a, P.Stop{nf, f0, us, I.St.nt(st, ev, List.append(&2, Bool, oks1, oks2))}, I.Env.fs(ev)), +h: Wkq.To(nr, a, Tg.Plain(Hq.TagRun(nr, nf, b, us, st, ev, List.append(&2, Bool, oks1, oks2))), I.Env.fs(ev)),
  +z: {(Bool.not(Mo.Asks.words(ak)) || Ad.Run.asked(ak, nr, nf, b, Ad.Aim.left(a), us, I.St.nt(st, ev, List.append(&2, Bool, oks1, oks2)), I.Env.fs(ev))) == True{} : Bool}, w: Does(ak, nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t), o: Frames(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t), go: Goes(ak, nr, ev, p, g, b2, vs, t, oks2, Behind(ev, mc, k0))) ->
  Hm.Runs(Itq.Most(nf, Wkq.Hop.most(I.Env.fs(ev), nf), I.Env.fs(ev)), as0, ak, nr, a, ev, nf, f0, b, us, st, List.append(&2, Bool, oks1, oks2), I.Mch.cfg(mc)):
  runs.on(as0, a, ak, nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t, b2, oks2, fa, fit, ec, er, w(oks2)(Ad.Aim.left(a))(z), after.of(a, as0, ak, nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t, b2, oks2, (m2, (gs2, (fit, co))), ec, q,
    Wkq.to.tail(nr, a, nf, b, us, st, ev, List.append(&2, Bool, oks1, oks2), how, p, g, vs, t, oks2, er, h),
    An.next(how, ak, nr, Ad.Aim.left(a), I.Env.fs(ev), nf, b, us, I.St.nt(st, ev, List.append(&2, Bool, oks1, oks2)), p, g, vs, I.St.nt(t, ev, oks2), b2, er, ec, z), o, go))

def comes.of(+nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch, +oks1: Bs(), +k0: Nat, +m2: Mm.Buffers, +gs2: Gs(), +p: Nat, +how: Isq.How, +g: Nt.Fn, +vs: Ws(), +t: I.St, fa: Facts(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t)) -> H.Comes(g, vs, ev, H.Low(), t, m2, gs2, Behind(ev, mc, k0)):
  (_, (_, (_, (_, (_, (co, _)))))) = fa
  co

def most.of(+nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch, +oks1: Bs(), +k0: Nat, +m2: Mm.Buffers, +gs2: Gs(), +p: Nat, +how: Isq.How, +g: Nt.Fn, +vs: Ws(), +t: I.St, fa: Facts(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t)) -> Gc.Le(1n+k0, Wkq.Hop.most(I.Env.fs(ev), nf)):
  ((_, hk), _) = fa
  hk

def left.of(+nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch, +oks1: Bs(), +k0: Nat, +m2: Mm.Buffers, +gs2: Gs(), +p: Nat, +how: Isq.How, +g: Nt.Fn, +vs: Ws(), +t: I.St, fa: Facts(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t)) -> {nf == 1n+p : Nat}:
  ((en, _), _) = fa
  en

def open.of(+nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch, +oks1: Bs(), +k0: Nat, +m2: Mm.Buffers, +gs2: Gs(), +p: Nat, +how: Isq.How, +g: Nt.Fn, +vs: Ws(), +t: I.St, fa: Facts(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t)) -> Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), I.Mch.gs(mc), oks1):
  (_, (_, (ho, _))) = fa
  ho

def grants.of(+nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch, +oks1: Bs(), +k0: Nat, +m2: Mm.Buffers, +gs2: Gs(), +p: Nat, +how: Isq.How, +g: Nt.Fn, +vs: Ws(), +t: I.St, fa: Facts(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t)) -> Gw.GrantsKept(I.Mch.gs(mc), gs2):
  (_, ((_, hg), _)) = fa
  hg

def same.of(+nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch, +oks1: Bs(), +k0: Nat, +m2: Mm.Buffers, +gs2: Gs(), +p: Nat, +how: Isq.How, +g: Nt.Fn, +vs: Ws(), +t: I.St, fa: Facts(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t)) -> Kq.Same3(I.Mch.m(mc), m2):
  (_, ((s3, _), _)) = fa
  s3

def each.one(+b2: Nt.Ins, +x: Nt.Ins, +m: Maybe<&2, Nt.Ins>, +e: {m == Some{b2} : Maybe<&2, Nt.Ins>}, h: {m == Some{x} : Maybe<&2, Nt.Ins>}) -> {b2 == x : Nt.Ins}:
  K.some.inj(Nt.Ins, b2, x, Equal.trans(Maybe<&2, Nt.Ins>, Some{b2}, m, Some{x}, Equal.sym(Maybe<&2, Nt.Ins>, m, Some{b2}, e), h))

def join(+ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch, +oks1: Bs(), +k0: Nat, +m2: Mm.Buffers, +gs2: Gs(), +p: Nat, +how: Isq.How, +g: Nt.Fn, +vs: Ws(), +t: I.St, +b2: Nt.Ins, +fa: Facts(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t), +fit: Wkq.Fit(nr, ev, m2), +ec: {Wkq.Code(nr, g, vs, I.Env.fs(ev)) == Some{b2} : Maybe<&2, Nt.Ins>}, er: Runs.to(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t), w: Does(ak, nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t), fr: Fairs(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t), o: Frames(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t),
  sub: Some.answers(Itq.Most(p, Wkq.Hop.most(I.Env.fs(ev), p), I.Env.fs(ev)), ak, nr, ev, p, g, b2, vs, t, I.Mch{Behind(ev, mc, k0), m2, gs2})) -> Some.answers(Itq.Most(nf, Wkq.Hop.most(I.Env.fs(ev), nf), I.Env.fs(ev)), ak, nr, ev, nf, f0, b, us, st, mc):
  (+oks2, ((+ho2, fr2), go)) = sub
  +er2 = er(oks2)
  (List.append(&2, Bool, oks1, oks2), ((I.open_all.app(I.Env.most(ev), I.Mch.gs(mc), gs2, oks1, oks2, grants.of(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t, fa), open.of(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t, fa), ho2),
    +room => +l => +gv => fr(oks2)(room)(l)(given.front(room, nr, ev, nf, mc, k0, most.of(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t, fa), gv))(+x => h =>
      (%each.one(b2, x, Wkq.Code(nr, g, vs, I.Env.fs(ev)), ec, h) : Cg.Fair(nr, U32.to_nat(room), p, _, vs, I.St.nt(t, ev, oks2), I.Env.fs(ev)); fr2(room)(l)(given.behind(room, nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t, fa, gv))))),
    +a => +as0 => q => +h => z => aims(a, as0, ak, nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t, b2, oks2, fa, fit, ec, er2, comes.of(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t, fa), q, h,
      here.words(Mo.Asks.words(ak), Ad.Here(Ad.Aim.left(a), nf), Ad.Run.asked(ak, nr, nf, b, Ad.Aim.left(a), us, I.St.nt(st, ev, List.append(&2, Bool, oks1, oks2)), I.Env.fs(ev)), here.not(a, nr, ev, nf, b, us, st, List.append(&2, Bool, oks1, oks2), h), z), w, o, go)))

# The induction
# -------------

# p steps of Native from the start of a function
def Below(+ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env, +p: Nat) -> Type:
  @+f0: Nt.Fn -> @+b: Nt.Ins -> @+us: Ws() -> @+st: I.St -> @+mc: I.Mch -> Wkq.Fit(nr, ev, I.Mch.m(mc)) -> {Wkq.Code(nr, f0, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>} -> H.Comes(f0, us, ev, H.Low(), st, I.Mch.m(mc), I.Mch.gs(mc), I.Mch.cfg(mc)) -> Some.answers(Itq.Most(p, Wkq.Hop.most(I.Env.fs(ev), p), I.Env.fs(ev)), ak, nr, ev, p, f0, b, us, st, mc)

def Later(+ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env, +nf: Nat) -> Type:
  @+p: Nat -> {nf == 1n+p : Nat} -> Below(ak, nr, ev, p)

# no function is there: the hop is the last one
def none(+ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch, +oks1: Bs(), +k0: Nat, +m2: Mm.Buffers, +gs2: Gs(), +p: Nat, +how: Isq.How, +g: Nt.Fn, +vs: Ws(), +t: I.St, +ec: {Wkq.Code(nr, g, vs, I.Env.fs(ev)) == None{} : Maybe<&2, Nt.Ins>}, +fa: Facts(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t), er: Runs.to(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t), fr: Fairs(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t)) -> Some.answers(Itq.Most(nf, Wkq.Hop.most(I.Env.fs(ev), nf), I.Env.fs(ev)), ak, nr, ev, nf, f0, b, us, st, mc):
  (List.append(&2, Bool, oks1, Nil{}), (((%Equal.sym(Bs(), List.append(&2, Bool, oks1, Nil{}), oks1, K.app.nil(Bool, oks1)) : Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), I.Mch.gs(mc), _); open.of(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t, fa)),
    +room => +l => +gv => fr(Nil{})(room)(l)(given.front(room, nr, ev, nf, mc, k0, most.of(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t, fa), gv))(+x => h =>
      K.none.some(Nt.Ins, Cg.Fair(nr, U32.to_nat(room), p, x, vs, I.St.nt(t, ev, Nil{}), I.Env.fs(ev)), x, Equal.trans(Maybe<&2, Nt.Ins>, None{}, Wkq.Code(nr, g, vs, I.Env.fs(ev)), Some{x}, Equal.sym(Maybe<&2, Nt.Ins>, Wkq.Code(nr, g, vs, I.Env.fs(ev)), None{}, ec), h)))),
    +a => +as0 => _ => h => _ => Wkq.tail.none(nr, a, p, g, vs, I.St.nt(t, ev, Nil{}), I.Env.fs(ev), ec, Hm.Runs(Itq.Most(nf, Wkq.Hop.most(I.Env.fs(ev), nf), I.Env.fs(ev)), as0, ak, nr, a, ev, nf, f0, b, us, st, List.append(&2, Bool, oks1, Nil{}), I.Mch.cfg(mc)),
      Wkq.to.tail(nr, a, nf, b, us, st, ev, List.append(&2, Bool, oks1, Nil{}), how, p, g, vs, t, Nil{}, er(Nil{}), h))))

def jump(co: Maybe<&2, Nt.Ins>, +ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch, +oks1: Bs(), +k0: Nat, +m2: Mm.Buffers, +gs2: Gs(), +p: Nat, +how: Isq.How, +g: Nt.Fn, +vs: Ws(), +t: I.St, +ec: {Wkq.Code(nr, g, vs, I.Env.fs(ev)) == co : Maybe<&2, Nt.Ins>}, +fit: Wkq.Fit(nr, ev, I.Mch.m(mc)), +fa: Facts(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t), er: Runs.to(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t), w: Does(ak, nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t), fr: Fairs(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t), o: Frames(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t), ih: Later(ak, nr, ev, nf)) ->
  Some.answers(Itq.Most(nf, Wkq.Hop.most(I.Env.fs(ev), nf), I.Env.fs(ev)), ak, nr, ev, nf, f0, b, us, st, mc):
  match co:
    case None{}:
      none(ak, nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t, ec, fa, er, fr)
    case Some{+b2}:
      +f2 = Wkq.fit.on(nr, ev, I.Mch.m(mc), m2, same.of(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t, fa), fit)
      join(ak, nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t, b2, fa, f2, ec, er, w, fr, o, ih(p)(left.of(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t, fa))(g)(b2)(vs)(t)(I.Mch{Behind(ev, mc, k0), m2, gs2})(f2)(ec)(comes.of(nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t, fa)))

def longer(+k: Nat, +k2: Nat, +as0: Frs(), +ak: Mo.Asks, +nr: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +oks: Bs(), +c: Md.Cfg, +l: Gc.Le(k, k2), h: Hm.Runs(k, as0, ak, nr, a, ev, nf, f0, b, us, st, oks, c)) -> Hm.Runs(k2, as0, ak, nr, a, ev, nf, f0, b, us, st, oks, c):
  (+n, (hn, x)) = h
  (n, (K.le.trans(n, k, k2, hn, l), x))

def last(+ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch, h: Some.answers(Wkq.Hop.most(I.Env.fs(ev), nf), ak, nr, ev, nf, f0, b, us, st, mc)) -> Some.answers(Itq.Most(nf, Wkq.Hop.most(I.Env.fs(ev), nf), I.Env.fs(ev)), ak, nr, ev, nf, f0, b, us, st, mc):
  (+oks, ((+ho, fr), go)) = h
  +bd = {Wkq.Hop.most(I.Env.fs(ev), nf) : Nat}
  +up = {K.le.add(bd, Nat.mul(nf, bd)) : Gc.Le(bd, Itq.Most(nf, bd, I.Env.fs(ev)))}
  (oks, ((ho, +room => l => gv => fr(room)(l)(Gv.front(bd, Itq.Most(nf, bd, I.Env.fs(ev)), nr, room, I.Env.most(ev), I.Mch.cfg(mc), up, gv))),
    +a => +as0 => q => t => z => longer(bd, Itq.Most(nf, bd, I.Env.fs(ev)), as0, ak, nr, a, ev, nf, f0, b, us, st, oks, I.Mch.cfg(mc), up, go(a)(as0)(q)(t)(z))))

def hop(+ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch, +fit: Wkq.Fit(nr, ev, I.Mch.m(mc)), h: Either<&1, &1, Some.answers(Wkq.Hop.most(I.Env.fs(ev), nf), ak, nr, ev, nf, f0, b, us, st, mc), Jump(ak, nr, ev, nf, f0, b, us, st, mc)>, ih: Later(ak, nr, ev, nf)) -> Some.answers(Itq.Most(nf, Wkq.Hop.most(I.Env.fs(ev), nf), I.Env.fs(ev)), ak, nr, ev, nf, f0, b, us, st, mc):
  match h:
    case Inl{e}:
      last(ak, nr, ev, nf, f0, b, us, st, mc, e)
    case Inr{Tuple{+oks1, Tuple{+k0, Tuple{+m2, Tuple{+gs2, Tuple{+p, Tuple{+how, Tuple{+g, Tuple{+vs, Tuple{+t, Tuple{+fa, Tuple{er, Tuple{w, Tuple{fr, o}}}}}}}}}}}}}}:
      jump(Wkq.Code(nr, g, vs, I.Env.fs(ev)), ak, nr, ev, nf, f0, b, us, st, mc, oks1, k0, m2, gs2, p, how, g, vs, t, {==}, fit, fa, er, w, fr, o, ih)

def all(nf: Nat, +ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env, hs: Copies(1n+nf, Hops(ak, nr, ev))) -> Below(ak, nr, ev, nf):
  match nf hs:
    case 0n Tuple{h, _}:
      +f0 => +b => +us => +st => +mc => +fit => +e => +co => hop(ak, nr, ev, 0n, f0, b, us, st, mc, fit, h(0n)(f0)(b)(us)(st)(mc)(fit)(e)(co), +p => en => K.zero.succ(Below(ak, nr, ev, p), p, en))
    case 1n+(+q) Tuple{h, r}:
      +f0 => +b => +us => +st => +mc => +fit => +e => +co => hop(ak, nr, ev, 1n+q, f0, b, us, st, mc, fit, h(1n+q)(f0)(b)(us)(st)(mc)(fit)(e)(co), +p => en => (%K.succ.inj(q, p, en) : Below(ak, nr, ev, _); all(q, ak, nr, ev, r)))

def copy(+ev: I.Env, +q: Ck.Rule, +helper: Bool, +count: Maybe<&2, Nat>, +ss: Mo.Vs(), +words: Bool, +h: {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, +m: Wy.Marked(q), +r: Iq.Runs(I.Env.fs(ev)), +ap: Hm.Apart(ev, ss), +he: {Mo.Then(helper, Bool.not(Md.Has.host(I.Env.most(ev)))) == True{} : Bool},
  +xs: Md.Bytes(), +qs: Md.Bytes(), c: Hop.law()) -> Hops(Mo.Asks{q, helper, count, ss, words}, q, Hm.Env.streams(ev, xs, qs)):
  c(ev)(q)(helper)(count)(ss)(words)(h)(m)(r)(ap)(he)(xs)(qs)

def copies(n: Nat, +ev: I.Env, +q: Ck.Rule, +helper: Bool, +count: Maybe<&2, Nat>, +ss: Mo.Vs(), +words: Bool, +h: {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, +m: Wy.Marked(q), +r: Iq.Runs(I.Env.fs(ev)), +ap: Hm.Apart(ev, ss), +he: {Mo.Then(helper, Bool.not(Md.Has.host(I.Env.most(ev)))) == True{} : Bool},
  +xs: Md.Bytes(), +qs: Md.Bytes(), cs: Copies(n, Hop.law())) -> Copies(n, Hops(Mo.Asks{q, helper, count, ss, words}, q, Hm.Env.streams(ev, xs, qs))):
  match n cs:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{c, r1}:
      (copy(ev, q, helper, count, ss, words, h, m, r, ap, he, xs, qs, c), copies(p, ev, q, helper, count, ss, words, h, m, r, ap, he, xs, qs, r1))

def answers(+ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: Ws(), +st: I.St, +mc: I.Mch, h: Some.answers(Itq.Most(nf, Wkq.Hop.most(I.Env.fs(ev), nf), I.Env.fs(ev)), ak, nr, ev, nf, f0, b, us, st, mc)) -> Sigma<&2, &1, Bs(), oks => Hm.Answers(ak, nr, ev, nf, f0, us, b, st, mc, oks)>:
  (+oks, ((+ho, fr), go)) = h
  (oks, (ho, (+room => l => gv => fr(room)(l)(Gv.given(Itq.Most(nf, Wkq.Hop.most(I.Env.fs(ev), nf), I.Env.fs(ev)), nr, room, I.Env.most(ev), I.Mch.cfg(mc), gv)), go)))

# LEMMA. Follows.law from Hop.law
def follows(hops: @+n: Nat -> Copies(n, Hop.law())) -> Hm.Follows.law():
  +ev => +q => +helper => +count => +ss => +words => +h => +m => +r => +ap => +he => +xs => +qs => +nf => +f0 => +us => +b => +st => +mc => +fit => +e => +co =>
    answers(Mo.Asks{q, helper, count, ss, words}, q, Hm.Env.streams(ev, xs, qs), nf, f0, b, us, st, mc, all(nf, Mo.Asks{q, helper, count, ss, words}, q, Hm.Env.streams(ev, xs, qs), copies(1n+nf, ev, q, helper, count, ss, words, h, m, r, ap, he, xs, qs, hops(1n+nf)))(f0)(b)(us)(st)(mc)(fit)(e)(co))
