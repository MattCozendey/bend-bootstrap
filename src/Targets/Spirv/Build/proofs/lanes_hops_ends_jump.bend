# A way ends at its last jump
# ===========================
#
# Path of ./lanes_hops_more.bend may go on behind its last jump, with steps inside the function that come back to its start. Here is the clause that a path to the start of a function ends with a jump (Ends), and LEMMA cut: each path to an aim has a front that does.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ruled_ins_hop.bend as Hr
import ../../Link/proofs/ruled_ins_step.bend as Isq
import ../../Link/proofs/ruled_ins_turns.bend as Itq
import ../../Link/proofs/ruled_ins_walk.bend as Wr
import ../../Machine/proofs/host/kept.bend as Kt
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/more.bend as Mo
import ../../Machine/proofs/host/sure.bend as Su
import ./lanes_framed.bend as Fd
import ./lanes_hops_less.bend as Le
import ./lanes_hops_more.bend as Hm
import ./lanes_now.bend as N
import ./lanes_pushes.bend as Pu

# the last of the n steps from c is a jump of Native
def Jumped(+ev: I.Env, +nr: Ck.Rule, +n: Nat, +c: Md.Cfg) -> Data:
  Hp.Ex(Nat, p => Hp.Ex(Isq.How, how => Hp.Ex(Nt.Fn, f => Gc.And({n == 1n+p : Nat}, Itq.Ins.at(how, nr, I.Env.at(ev, f), Mk.Steps(p, c, I.Env.most(ev)))))))

def Ends(a: Wk.Aim, +ev: I.Env, +nr: Ck.Rule, +n: Nat, +c: Md.Cfg) -> Data:
  match a:
    case Wk.Aim.stop{_}:
      Jumped(ev, nr, n, c)
    case _:
      Unit

# a front of n steps or less that ends so
def Front(+n: Nat, +ak: Mo.Asks, +nr: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg) -> Data:
  Hp.Ex(Nat, j => Gc.And(Gc.Le(j, n), Gc.And(Hm.Path(j, ak, nr, a, ev, nf, f0, b, us, st, oks, c), Ends(a, ev, nr, j, c))))

def jumped.up(+ev: I.Env, +nr: Ck.Rule, +n: Nat, +c: Md.Cfg, h: Jumped(ev, nr, n, Mk.Step(c, I.Env.most(ev)))) -> Jumped(ev, nr, 1n+n, c):
  (+p, (+how, (+f, (+e, +i)))) = h
  (1n+p, (how, (f, (Equal.cong(Nat, Nat, x => 1n+x, n, 1n+p, e), i))))

# a step inside the function in front
def inside(+n: Nat, +ak: Mo.Asks, +nr: Ck.Rule, +g: P.Stop, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg, +k: K.P2({Kt.Step.kept(Iq.Host(nr), c, I.Env.most(ev)) == True{} : Bool}, Hm.More.at(True{}, ak, c, I.Env.most(ev))),
  h: Gc.Alt({P.Stop{nf, f0, us, I.St.nt(st, ev, oks)} == g : P.Stop}, Front(n, ak, nr, Wk.Aim.stop{g}, ev, nf, f0, b, us, st, oks, Mk.Step(c, I.Env.most(ev))))) -> Gc.Alt({P.Stop{nf, f0, us, I.St.nt(st, ev, oks)} == g : P.Stop}, Front(1n+n, ak, nr, Wk.Aim.stop{g}, ev, nf, f0, b, us, st, oks, c)):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{+j, Tuple{+l, Tuple{+p, +e}}}}:
      Inr{(1n+j, (K.le.both(j, n, l), (Inl{(k, p)}, jumped.up(ev, nr, j, c, e))))}

# a jump in front
def jumps(+n: Nat, +ak: Mo.Asks, +nr: Ck.Rule, +g: P.Stop, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg, +p: Nat, +how: Isq.How, +x: Nt.Fn, +vs: List<&2, Nt.Wd>, +t: I.St, +oks2: List<&2, Bool>, +b2: Nt.Ins, +j: Itq.Jumps(nr, ev, nf, f0, b, us, st, oks, c, p, how, x, vs, t, oks2, b2), +mo: Hm.More.at(False{}, ak, c, I.Env.most(ev)),
  h: Gc.Alt({P.Stop{p, x, vs, I.St.nt(t, ev, oks2)} == g : P.Stop}, Front(n, ak, nr, Wk.Aim.stop{g}, ev, p, x, b2, vs, t, oks2, Mk.Step(c, I.Env.most(ev))))) -> Front(1n+n, ak, nr, Wk.Aim.stop{g}, ev, nf, f0, b, us, st, oks, c):
  match j h:
    case Tuple{+a, Tuple{Tuple{+i, +k}, Tuple{+s, +hc}}} Inl{+e}:
      (1n, (K.le.both(0n, n, K.le.of_zero(n)), (Inr{(p, (how, (x, (vs, (t, (oks2, (b2, (((a, ((i, k), (s, hc))), mo), (e, s)))))))))}, (0n, (how, (f0, ({==}, i)))))))
    case +j0 Inr{Tuple{+m, Tuple{+l, Tuple{+q, +e}}}}:
      (1n+m, (K.le.both(m, n, l), (Inr{(p, (how, (x, (vs, (t, (oks2, (b2, ((j0, mo), q))))))))}, jumped.up(ev, nr, m, c, e))))

# LEMMA: the path is at the stop from the start on, or a front of it ends with a jump
def cut(n: Nat, +ak: Mo.Asks, +nr: Ck.Rule, +g: P.Stop, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg, h: Hm.Path(n, ak, nr, Wk.Aim.stop{g}, ev, nf, f0, b, us, st, oks, c)) -> Gc.Alt({P.Stop{nf, f0, us, I.St.nt(st, ev, oks)} == g : P.Stop}, Front(n, ak, nr, Wk.Aim.stop{g}, ev, nf, f0, b, us, st, oks, c)):
  match n h:
    case 0n Tuple{+e, _}:
      Inl{e}
    case 1n+(+m) Inl{Tuple{+k, +h1}}:
      inside(m, ak, nr, g, ev, nf, f0, b, us, st, oks, c, k, cut(m, ak, nr, g, ev, nf, f0, b, us, st, oks, Mk.Step(c, I.Env.most(ev)), h1))
    case 1n+(+m) Inr{Tuple{+p, Tuple{+how, Tuple{+x, Tuple{+vs, Tuple{+t, Tuple{+oks2, Tuple{+b2, Tuple{Tuple{+j, +mo}, +h1}}}}}}}}}:
      Inr{jumps(m, ak, nr, g, ev, nf, f0, b, us, st, oks, c, p, how, x, vs, t, oks2, b2, j, mo, cut(m, ak, nr, g, ev, p, x, b2, vs, t, oks2, Mk.Step(c, I.Env.most(ev)), h1))}

def less.not(n: Nat) -> {Nat.is_le(1n+n, n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      less.not(p)

# a run that goes on at the stop has less steps left there
def far(+n: Nat, +ak: Mo.Asks, +nr: Ck.Rule, +g: P.Stop, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg, +go: Wr.To(nr, Wk.Aim.stop{g}, Hr.HopRun(nr, nf, b, us, st, ev, oks), I.Env.fs(ev)), h: Gc.Alt({P.Stop{nf, f0, us, I.St.nt(st, ev, oks)} == g : P.Stop}, Front(n, ak, nr, Wk.Aim.stop{g}, ev, nf, f0, b, us, st, oks, c))) -> Front(n, ak, nr, Wk.Aim.stop{g}, ev, nf, f0, b, us, st, oks, c):
  match h:
    case Inl{+e}:
      K.ff(Front(n, ak, nr, Wk.Aim.stop{g}, ev, nf, f0, b, us, st, oks, c), Equal.trans(Bool, False{}, Nat.is_le(1n+nf, nf), True{}, Equal.sym(Bool, Nat.is_le(1n+nf, nf), False{}, less.not(nf)),
        (%Equal.sym(P.Stop, P.Stop{nf, f0, us, I.St.nt(st, ev, oks)}, g, e) : Le.Lt(Le.Left(_), nf); Le.less(nr, nf, b, us, I.St.nt(st, ev, oks), I.Env.fs(ev), g)(go))))
    case Inr{f}:
      f

# LEMMA: where the run goes to the aim, a front of each path to it ends as it has to
def front(a: Wk.Aim, +n: Nat, +ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg, +go: Wr.To(nr, a, Hr.HopRun(nr, nf, b, us, st, ev, oks), I.Env.fs(ev)), h: Hm.Path(n, ak, nr, a, ev, nf, f0, b, us, st, oks, c)) -> Front(n, ak, nr, a, ev, nf, f0, b, us, st, oks, c):
  match a:
    case Wk.Aim.stop{+g}:
      far(n, ak, nr, g, ev, nf, f0, b, us, st, oks, c, go, cut(n, ak, nr, g, ev, nf, f0, b, us, st, oks, c, h))
    case Wk.Aim.last{_, _}:
      (n, (K.le.refl(n), (h, Unit{})))
    case Wk.Aim.trap{}:
      (n, (K.le.refl(n), (h, Unit{})))

# The forks of a front
# --------------------

def pushed.nil(as: List<&2, Nat>, +n: Lr.Nums) -> Fd.Pushed(as, n, Nil{}):
  match as:
    case Nil{}:
      Unit{}
    case Con{_, _}:
      Unit{}

def pushed(as: List<&2, Nat>, +n: Lr.Nums, +hs: N.Halfs(), +ts: N.Halfs(), h: Fd.Pushed(as, n, List.append(&2, N.Half, hs, ts))) -> Fd.Pushed(as, n, hs):
  match as hs h:
    case +as0 Nil{} _:
      pushed.nil(as0, n)
    case Nil{} Con{+x0, +hs1} h0:
      Empty.absurd(Fd.Pushed(Nil{}, n, Con{x0, hs1}), h0)
    case Con{+a, +rest} Con{+x, +hs0} Inl{Tuple{i, r}}:
      Inl{(i, pushed(rest, n, hs0, ts, r))}
    case Con{+a, +rest} Con{+x, +hs0} Inr{r}:
      Inr{pushed(rest, n, Con{x, hs0}, ts, r)}

def ordered(as: Maybe<&2, List<&2, Nat>>, +n: Lr.Nums, +hs: N.Halfs(), +ts: N.Halfs(), h: Fd.Ordered(as, n, List.append(&2, N.Half, hs, ts))) -> Fd.Ordered(as, n, hs):
  match as h:
    case None{} _:
      Unit{}
    case Some{+ls} o:
      pushed(ls, n, hs, ts, o)

def forks.add(j: Nat, +i: Nat, +c: Md.Cfg, +most: U32) -> {Pu.Forks(Nat.add(j, i), c, most) == List.append(&2, N.Half, Pu.Forks(j, c, most), Pu.Forks(i, Mk.Steps(j, c, most), most)) : N.Halfs()}:
  match j:
    case 0n:
      {==}
    case 1n+(+p):
      +one = {Bool.pick(N.Halfs(), Mk.Cfg.mark(c), Nil{}, Pu.Cfg.push(c, Su.Step(c, most))) : N.Halfs()}
      %Equal.sym(N.Halfs(), List.append(&2, N.Half, List.append(&2, N.Half, one, Pu.Forks(p, Mk.Step(c, most), most)), Pu.Forks(i, Mk.Steps(p, Mk.Step(c, most), most), most)), List.append(&2, N.Half, one, List.append(&2, N.Half, Pu.Forks(p, Mk.Step(c, most), most), Pu.Forks(i, Mk.Steps(p, Mk.Step(c, most), most), most))), K.app.assoc(N.Half, one, Pu.Forks(p, Mk.Step(c, most), most), Pu.Forks(i, Mk.Steps(p, Mk.Step(c, most), most), most))) : {List.append(&2, N.Half, one, Pu.Forks(Nat.add(p, i), Mk.Step(c, most), most)) == _ : N.Halfs()}
      Equal.cong(N.Halfs(), N.Halfs(), z => List.append(&2, N.Half, one, z), Pu.Forks(Nat.add(p, i), Mk.Step(c, most), most), List.append(&2, N.Half, Pu.Forks(p, Mk.Step(c, most), most), Pu.Forks(i, Mk.Steps(p, Mk.Step(c, most), most), most)), forks.add(p, i, Mk.Step(c, most), most))

# a path of k steps or less, its forks in order, that ends as it has to
def Ending(+k: Nat, +as0: Maybe<&2, List<&2, Nat>>, +ak: Mo.Asks, +nr: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg) -> Data:
  Hp.Ex(Nat, j => Gc.And(Gc.Le(j, k), Gc.And(Hm.Path(j, ak, nr, a, ev, nf, f0, b, us, st, oks, c), Gc.And(Fd.Ordered(as0, I.Env.n(ev), Pu.Forks(j, c, I.Env.most(ev))), Ends(a, ev, nr, j, c)))))

def shorter(+k: Nat, +n: Nat, +as0: Maybe<&2, List<&2, Nat>>, +ak: Mo.Asks, +nr: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg, +l: Gc.Le(n, k), +o: Fd.Ordered(as0, I.Env.n(ev), Pu.Forks(n, c, I.Env.most(ev))), h: Front(n, ak, nr, a, ev, nf, f0, b, us, st, oks, c)) -> Ending(k, as0, ak, nr, a, ev, nf, f0, b, us, st, oks, c):
  (+j, (+m, (p, e))) = h
  +i = {Nat.sub(n, j) : Nat}
  (j, (K.le.trans(j, n, k, m, l), (p, (ordered(as0, I.Env.n(ev), Pu.Forks(j, c, I.Env.most(ev)), Pu.Forks(i, Mk.Steps(j, c, I.Env.most(ev)), I.Env.most(ev)),
    (%forks.add(j, i, c, I.Env.most(ev)) : Fd.Ordered(as0, I.Env.n(ev), _); (%Equal.sym(Nat, Nat.add(j, i), n, K.le.sub(j, n, m)) : Fd.Ordered(as0, I.Env.n(ev), Pu.Forks(_, c, I.Env.most(ev))); o))), e))))

# LEMMA: the steps to the aim have a front that ends with the last jump, and its forks are in order too
def runs(+k: Nat, +as0: Maybe<&2, List<&2, Nat>>, +ak: Mo.Asks, +nr: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg, +go: Wr.To(nr, a, Hr.HopRun(nr, nf, b, us, st, ev, oks), I.Env.fs(ev)), h: Hm.Runs(k, as0, ak, nr, a, ev, nf, f0, b, us, st, oks, c)) -> Ending(k, as0, ak, nr, a, ev, nf, f0, b, us, st, oks, c):
  (+n, (+l, (p, +o))) = h
  shorter(k, n, as0, ak, nr, a, ev, nf, f0, b, us, st, oks, c, l, o, front(a, n, ak, nr, ev, nf, f0, b, us, st, oks, c, go, p))
