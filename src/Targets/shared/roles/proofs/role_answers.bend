# The state of a role does not know the answers of the host
# =========================================================
#
# In the laws of the roles each step gets new answers of the host to its requests for memory (paged.bend). FACTS main.any, work.any: what a role is between
# two steps (Main.before of steps.bend, Work.state of state.bend) stays with any other answers. It holds since a role has no memory limit (Lim.none):
# with one, the heap knows that the host grants each request.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/role.bend as Ro
import ../../../Pair/partner.bend as Pa
import ../../../Wasm/tuning.bend as Tune
import ./talk_held.bend as Th
import ./paged.bend as Pd
import ./state.bend as Sa
import ./steps.bend as Sp

def Oks() -> Data:
  List<&2, Bool>

def Here.with(h: Ss.Here, oks: Oks()) -> Ss.Here:
  match h:
    case Ss.Here{m, r, Hp.Eng{pages, max, _}, new, old}: Ss.Here{m, r, Hp.Eng{pages, max, oks}, new, old}

def state.with(h: Ss.Here, +oks: Oks()) -> {Pd.State.with(Ss.Here.state(h), oks) == Ss.Here.state(Here.with(h, oks)) : Nt.State}:
  match h:
    case Ss.Here{_, _, Hp.Eng{_, _, _}, _, _}: {==}

def Fix.lim(x: Ss.Fix) -> Gc.Lim:
  match x:
    case Ss.Fix{_, q, _, _, _}: q

def Role.lim(r: Sa.Role) -> Gc.Lim:
  match r:
    case Sa.Role{x, _, _, _, _, _}: Fix.lim(x)

def is_most(q: Gc.Lim) -> Bool:
  match q:
    case Gc.Lim.none{}: False{}
    case Gc.Lim.most{_, _}: True{}

# the role has no memory limit
def Open(+r: Sa.Role) -> Data:
  {is_most(Role.lim(r)) == False{} : Bool}

def with.of(+st: Nt.State, +h: Ss.Here, +oks: Oks(), e: {st == Ss.Here.state(h) : Nt.State}) -> {Pd.State.with(st, oks) == Ss.Here.state(Here.with(h, oks)) : Nt.State}:
  Equal.trans(Nt.State, Pd.State.with(st, oks), Pd.State.with(Ss.Here.state(h), oks), Ss.Here.state(Here.with(h, oks)),
    Equal.cong(Nt.State, Nt.State, z => Pd.State.with(z, oks), st, Ss.Here.state(h), e), state.with(h, oks))

# Main
# ----

def rests.any(r: Sa.Role, h: Ss.Here, +oks: Oks(), +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, o: Open(r), x: Sa.Main.rests(r, run, t, p, s, rs, h)) -> Sa.Main.rests(r, run, t, p, s, rs, Here.with(h, oks)):
  match r h o x:
    case Sa.Role{Ss.Fix{_, Gc.Lim.none{}, _, _, _}, _, _, _, _, _} Ss.Here{_, Gc.Regs{_, _, _, _, _, _, _, _}, Hp.Eng{_, _, _}, _, _} _ Tuple{a, Tuple{b, Tuple{c, Tuple{d, Tuple{e, Tuple{f, g}}}}}}:
      (a, (b, (c, (d, (e, (f, g))))))
    case Sa.Role{Ss.Fix{+y, Gc.Lim.most{+l, +n}, +mx, +st, +ps}, +gs, +b, +sl, +cs, +q} +h1 e _:
      K.ft(Sa.Main.rests(Sa.Role{Ss.Fix{y, Gc.Lim.most{l, n}, mx, st, ps}, gs, b, sl, cs, q}, run, t, p, s, rs, Here.with(h1, oks)), e)

def starts.any(+y: Rt.Layout, +max: Nat, +main: Bool, +run: Ro.Run, +t: Ro.Talk, +st: Nt.State, +oks: Oks(), x: Sa.Role.starts(y, max, main, run, t, st)) -> Sa.Role.starts(y, max, main, run, t, Pd.State.with(st, oks)):
  (a, x1) = x
  (+as, x3) = x1
  (e, x4) = x3
  (a, (oks, (Equal.cong(Nt.State, Nt.State, z => Pd.State.with(z, oks), st, Gc.Start.state(y, max, as), e), x4)))

# FACT
def main.any(~memory: Rt.Layout, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +st: Nt.State, +oks: Oks(), +o: Open(r), x: Sp.Main.before(~memory, r, run, t, p, s, rs, st)) ->
  Sp.Main.before(~memory, r, run, t, p, s, rs, Pd.State.with(st, oks)):
  match x:
    case Inl{Tuple{a, b}}: Inl{(starts.any(memory, Ss.Fix.max(Sa.Role.fix(r)), True{}, run, t, st, oks, a), b)}
    case Inr{Tuple{+h, Tuple{e, Tuple{ran, a}}}}: Inr{(Here.with(h, oks), (with.of(st, h, oks, e), (ran, rests.any(r, h, oks, run, t, p, s, rs, o, a))))}

# A helper
# --------

def work.rests.any(r: Sa.Role, h: Ss.Here, +oks: Oks(), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +js: List<&2, Th.Call>, +c: Sa.Stop, +qs: Th.Nexts(), o: Open(r), x: Sa.Work.rests(r, t, us, js, c, qs, h)) ->
  Sa.Work.rests(r, t, us, js, c, qs, Here.with(h, oks)):
  match r h js o x:
    case Sa.Role{Ss.Fix{_, Gc.Lim.none{}, _, _, _}, _, _, _, _, _} Ss.Here{_, Gc.Regs{_, _, _, _, _, _, _, _}, Hp.Eng{_, _, _}, _, _} Nil{} _ Tuple{a, Tuple{b, Tuple{c, d}}}: (a, (b, (c, d)))
    case Sa.Role{Ss.Fix{_, Gc.Lim.none{}, _, _, _}, _, _, _, _, _} Ss.Here{_, Gc.Regs{_, _, _, _, _, _, _, _}, Hp.Eng{_, _, _}, _, _} Con{_, _} _ Tuple{a, Tuple{b, Tuple{c, d}}}: (a, (b, (c, d)))
    case Sa.Role{Ss.Fix{+y, Gc.Lim.most{+l, +n}, +mx, +st, +ps}, +gs, +b, +sl, +cs, +q} +h1 +ks e _:
      K.ft(Sa.Work.rests(Sa.Role{Ss.Fix{y, Gc.Lim.most{l, n}, mx, st, ps}, gs, b, sl, cs, q}, t, us, ks, c, qs, Here.with(h1, oks)), e)

def is_at.any(+r: Sa.Role, +t: Ro.Talk, +st: Nt.State, +us: Ro.Table(Pa.Offer), +oks: Oks(), +o: Open(r), x: Sa.Work.is_at(r, t, st, us)) -> Sa.Work.is_at(r, t, Pd.State.with(st, oks), us):
  (+js, x1) = x
  (+c, x2) = x1
  (+qs, x3) = x2
  (+h, x4) = x3
  (e, a) = x4
  (js, (c, (qs, (Here.with(h, oks), (with.of(st, h, oks, e), work.rests.any(r, h, oks, t, us, js, c, qs, o, a))))))

def all.any(uss: List<&2, Ro.Table(Pa.Offer)>, +r: Sa.Role, +t: Ro.Talk, +st: Nt.State, +oks: Oks(), +o: Open(r), x: Sa.Work.all(uss, r, t, st)) -> Sa.Work.all(uss, r, t, Pd.State.with(st, oks)):
  match uss x:
    case Nil{} _: Unit{}
    case Con{+us, +rest} Tuple{Inl{w}, y}: (Inl{w}, all.any(rest, r, t, st, oks, o, y))
    case Con{+us, +rest} Tuple{Inr{a}, y}: (Inr{is_at.any(r, t, st, us, oks, o, a)}, all.any(rest, r, t, st, oks, o, y))

# FACT
def work.any(+y: Rt.Layout, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +st: Nt.State, +oks: Oks(), +o: Open(r), x: Sa.Work.state(y, r, run, t, st)) -> Sa.Work.state(y, r, run, t, Pd.State.with(st, oks)):
  match x:
    case Inl{a}: Inl{starts.any(y, Ss.Fix.max(Sa.Role.fix(r)), False{}, run, t, st, oks, a)}
    case Inr{Tuple{a, Tuple{b, c}}}: Inr{(a, (b, all.any(Sa.Works.likes(Sa.Talk.work(t)), r, t, st, oks, o, c)))}

# main.any in the memory of the targets, since a template that nothing uses is not checked
def main.any.here(+r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +st: Nt.State, +oks: Oks(), +o: Open(r), x: Sp.Main.before(~Tune.layout(), r, run, t, p, s, rs, st)) ->
  Sp.Main.before(~Tune.layout(), r, run, t, p, s, rs, Pd.State.with(st, oks)):
  main.any(~Tune.layout(), r, run, t, p, s, rs, st, oks, o, x)
