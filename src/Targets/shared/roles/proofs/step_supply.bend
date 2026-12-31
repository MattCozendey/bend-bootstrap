# roles: the laws that a step of a helper uses, from the one that is open
# =======================================================================
#
# A step uses each law many times, and a premise can be used once. Here each list of laws of helper_step.bend comes from a list of only the open one: Open. The
# other laws are proven, and are defs. Real: one number of steps for each stretch.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ./talk_held.bend as Th
import ./state.bend as Sa
import ./steps.bend as Sp
import ./work_chain.bend as Ch
import ./work_gives.bend as Gi
import ./work_notes.bend as No
import ./work_any.bend as Wy
import ./main_end_spec.bend as Me
import ./work_row_spec.bend as Ws
import ./go_law.bend as Go
import ./hook_law.bend as Hk
import ./next_law.bend as Nx
import ./fun_next.bend as Fu
import ./work_block.bend as Bl
import ./finish_right.bend as Fi
import ./enter_law.bend as El
import ./enter_helper.bend as Eh
import ./answer_law.bend as An
import ./collect_room.bend as Cr
import ./work_rest.bend as Re
import ./work_row_law.bend as Rl
import ./work_stuck.bend as Wst
import ./never_live.bend as Nl
import ./kinds_live.bend as Kl

# How many steps
# --------------

def Real(+r: Sa.Role) -> Nat:
  Nat.add(1n, Nat.add(Fu.Big(r), Nat.add(Hk.Most(r), Nat.add(Bl.Steps(r, 3n), Fi.Finish.count(r)))))

def Sum() -> L.E:
  L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{2n}, L.V{3n}}}}}

def in.a(+a: Nat, +b: Nat, +c: Nat, +d: Nat) -> Gc.Le(a, Nat.add(1n, Nat.add(a, Nat.add(b, Nat.add(c, d))))):
  L.lin([a, b, c, d], L.V{0n}, Sum(), [], Unit{}, {==})
def in.b(+a: Nat, +b: Nat, +c: Nat, +d: Nat) -> Gc.Le(b, Nat.add(1n, Nat.add(a, Nat.add(b, Nat.add(c, d))))):
  L.lin([a, b, c, d], L.V{1n}, Sum(), [], Unit{}, {==})
def in.c(+a: Nat, +b: Nat, +c: Nat, +d: Nat) -> Gc.Le(c, Nat.add(1n, Nat.add(a, Nat.add(b, Nat.add(c, d))))):
  L.lin([a, b, c, d], L.V{2n}, Sum(), [], Unit{}, {==})
def in.d(+a: Nat, +b: Nat, +c: Nat, +d: Nat) -> Gc.Le(d, Nat.add(1n, Nat.add(a, Nat.add(b, Nat.add(c, d))))):
  L.lin([a, b, c, d], L.V{3n}, Sum(), [], Unit{}, {==})

# What a target must have
# -----------------------

def Target(+memory: Rt.Layout) -> Data:
  Gc.And(Bl.Target(memory), Eh.Fits(memory))

def laid(+memory: Rt.Layout, h: Target(memory)) -> Cr.Laid(memory):
  match h:
    case Tuple{Tuple{a, _}, _}: a
def fits(+memory: Rt.Layout, h: Target(memory)) -> Hk.Fits(memory):
  match h:
    case Tuple{Tuple{_, a}, _}: a
def blocks(+memory: Rt.Layout, h: Target(memory)) -> Bl.Target(memory):
  match h:
    case Tuple{a, _}: a
def rows(+memory: Rt.Layout, h: Target(memory)) -> Eh.Fits(memory):
  match h:
    case Tuple{_, a}: a

# What is open
# ------------

# Turns.live of never_live.bend, as often as Never.law and Kinds.law use it
def Open(~limits: Cfg.Limits) -> Type:
  Nl.Turns.live(~limits, False{}) & Nl.Turns.live(~limits, True{}) & Nl.Turns.live(~limits, False{}) & Nl.Turns.live(~limits, True{})

def Opens(~limits: Cfg.Limits, n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+m: Open(~limits) & Opens(~limits, m)

def both(~limits: Cfg.Limits, h: Open(~limits)) -> Sp.Never.law(~limits) & Sp.Kinds.law(~limits):
  match h:
    case Tuple{a, Tuple{b, Tuple{c, d}}}: (Nl.never.law(~limits, a), Kl.kinds.law(~limits, b, c, d))

# The laws of the stretches with this number
# ------------------------------------------

def le.go(+r: Sa.Role) -> Gc.Le(1n, Real(r)): {==}
def le.next(+r: Sa.Role) -> Gc.Le(Fu.Big(r), Real(r)): in.a(Fu.Big(r), Hk.Most(r), Bl.Steps(r, 3n), Fi.Finish.count(r))
def le.hook(+r: Sa.Role) -> Gc.Le(Hk.Most(r), Real(r)): in.b(Fu.Big(r), Hk.Most(r), Bl.Steps(r, 3n), Fi.Finish.count(r))
def le.block(+r: Sa.Role) -> Gc.Le(Bl.Steps(r, 3n), Real(r)): in.c(Fu.Big(r), Hk.Most(r), Bl.Steps(r, 3n), Fi.Finish.count(r))
def le.finish(+r: Sa.Role) -> Gc.Le(Fi.Finish.count(r), Real(r)): in.d(Fu.Big(r), Hk.Most(r), Bl.Steps(r, 3n), Fi.Finish.count(r))

def next(~memory: Rt.Layout, ~limits: Cfg.Limits, +tg: Target(memory)) -> Sp.Next.law(~memory, ~limits, ~(r => Real(r))):
  +src => +max => +names => +r => +run => +of => +t => +us => +same => +ds => +vs => +qs => +h => +at0 => +n =>
    Nx.next(~memory, ~limits, laid(memory, tg), src, max, names, r, run, of, t, us, same, ds, vs, qs, h, n, at0, Real(r), le.next(r))

def reply(~memory: Rt.Layout, ~limits: Cfg.Limits, +tg: Target(memory)) -> Sp.Reply.law(~memory, ~limits, ~(r => Real(r))):
  +src => +max => +names => +r => +run => +of => +t => +us => +k => +o => +i => +v => +ds => +vs => +qs => +g => +ws => +h => +w => +n =>
    Hk.reply(~memory, ~limits, laid(memory, tg), fits(memory, tg), src, max, names, r, run, of, t, us, k, o, i, v, ds, vs, qs, g, ws, h, w, n, Real(r), le.hook(r))

def refuse(~memory: Rt.Layout, ~limits: Cfg.Limits, +tg: Target(memory)) -> Sp.Refuse.law(~memory, ~limits, ~(r => Real(r))):
  +src => +max => +names => +r => +run => +of => +t => +us => +k => +o => +ds => +vs => +qs => +g => +ws => +h => +w => +n =>
    Hk.refuse(~memory, ~limits, laid(memory, tg), fits(memory, tg), src, max, names, r, run, of, t, us, k, o, ds, vs, qs, g, ws, h, w, n, Real(r), le.hook(r))

def block(~memory: Rt.Layout, ~limits: Cfg.Limits, +tg: Target(memory)) -> Sp.Work.block.law(~memory, ~limits, ~(r => Real(r))):
  +src => +max => +names => +r => +run => +of => +t => +us => +k => +o => +i => +c => own => +ds => +vs => +qs => +g => +ws => +h => +w => +n =>
    Wy.wide(r, t, us, Sp.Runs.near(qs, i), Bl.Steps(r, 3n), Real(r), le.block(r), n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r)),
      Bl.block.law(~memory, ~limits, blocks(memory, tg))(src)(max)(names)(r)(run)(of)(t)(us)(k)(o)(i)(c)(own)(ds)(vs)(qs)(g)(ws)(h)(w)(n))

def more.wide(-A: Data, +b: Nat, +big: Nat, +le: Gc.Le(b, big), +n: Nat, +e: Nt.Res, h: Gc.Alt(Ss.Ends.more(b, n, e), A)) -> Gc.Alt(Ss.Ends.more(big, n, e), A):
  match h:
    case Inl{Tuple{w, +lt}}: Inl{(w, K.lt.le.lt(n, b, big, lt, le))}
    case Inr{a}: Inr{a}

def finish(~memory: Rt.Layout, ~limits: Cfg.Limits) -> Sp.Finish.law(~memory, ~limits, ~(r => Real(r))):
  +src => +max => +names => +r => +run => +of => +t => +us => +js => +c => +ds => +vs => +qs => +w => +h => +last => +n => +e => +ee =>
    more.wide(Gc.Alt(Sp.Gives.up(e), Sp.Work.tells(names, Rup.Source.program(~memory, src), r, t, us, ds, vs, h, e)), Fi.Finish.count(r), Real(r), le.finish(r), n, e,
      Fi.finish(~memory, ~limits, src, max, names, r, run, of, t, us, js, c, ds, vs, qs, w, h, last, n, e, ee))

def go(~memory: Rt.Layout, ~limits: Cfg.Limits) -> Sp.Go.law(~memory, ~limits, ~(r => Real(r))):
  +src => +max => +names => +r => +run => of => +t => +us => +js => +c => cell => +qs => +h => +k => w => +n => +e => st =>
    Go.go(~memory, ~limits, src, max, names, r, run, of, t, us, js, c, cell, qs, h, k, w, n, e, st, Real(r), le.go(r))

def stuck.wide(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +a: Sp.Near, +b: Nat, +big: Nat, +le: Gc.Le(b, big), +n: Nat, +e: Nt.Res,
  h: Gc.Alt(Sa.Works.wrong(r, us), Gc.Alt(Ss.Ends.more(b, n, e), Gc.Alt(Sp.Gives.up(e), Sp.Work.closes(r, t, us, a, b, n, e))))) -> Gc.Alt(Sa.Works.wrong(r, us), Gc.Alt(Ss.Ends.more(big, n, e), Gc.Alt(Sp.Gives.up(e), Sp.Work.closes(r, t, us, a, big, n, e)))):
  match h:
    case Inl{w}: Inl{w}
    case Inr{Inl{Tuple{w, +lt}}}: Inr{Inl{(w, K.lt.le.lt(n, b, big, lt, le))}}
    case Inr{Inr{Inl{w}}}: Inr{Inr{Inl{w}}}
    case Inr{Inr{Inr{Tuple{+js, Tuple{+c, Tuple{+ds, Tuple{+vs, Tuple{+qs, Tuple{+w, Tuple{+k, Tuple{+m, Tuple{+ee, Tuple{+fu, z}}}}}}}}}}}}}:
      Inr{Inr{Inr{(js, (c, (ds, (vs, (qs, (w, (k, (m, (ee, (Wy.fuel.wide(b, big, le, n, m, fu), z))))))))))}}}

def stuck(~memory: Rt.Layout, ~limits: Cfg.Limits, +tg: Target(memory)) -> Sp.Stuck.law(~memory, ~limits, ~(r => Real(r))):
  +src => +max => +names => +r => +run => +of => +t => +us => +k => +o => +i => +c => +ds => +vs => +qs => +g => +ws => +h => +w => +no => +n => +e => +eq =>
    stuck.wide(r, t, us, Sp.Runs.near(qs, i), Bl.Steps(r, 3n), Real(r), le.block(r), n, e,
      Wst.stuck.law(~memory, ~limits, blocks(memory, tg))(src)(max)(names)(r)(run)(of)(t)(us)(k)(o)(i)(c)(ds)(vs)(qs)(g)(ws)(h)(w)(no)(n)(e)(eq))

# The lists of laws
# -----------------

def many(~memory: Rt.Layout, ~limits: Cfg.Limits, +tg: Target(memory), n: Nat) -> Ch.Many(~memory, ~limits, ~(r => Real(r)), n):
  match n:
    case 0n: Unit{}
    case 1n+m:
      ((next(~memory, ~limits, tg), (reply(~memory, ~limits, tg), (refuse(~memory, ~limits, tg), (block(~memory, ~limits, tg), (finish(~memory, ~limits), stuck(~memory, ~limits, tg)))))), many(~memory, ~limits, tg, m))

def enter(~memory: Rt.Layout, ~limits: Cfg.Limits, +tg: Target(memory)) -> Sp.Work.enter.law(~memory, ~limits, ~(r => Eh.Steps(r))):
  Eh.enter(~memory, ~limits, El.alloc.any(), El.collect.any(), rows(memory, tg))

def laws.with(~memory: Rt.Layout, ~limits: Cfg.Limits, +tg: Target(memory), +q: Nat, a: Sp.Never.law(~limits) & Sp.Kinds.law(~limits), b: Sp.Never.law(~limits) & Sp.Kinds.law(~limits)) -> Gi.Laws(~memory, ~limits, ~(r => Real(r)), ~(r => Eh.Steps(r)), q):
  (nv, kd) = a
  (n2, k2) = b
  (nv, (kd, (n2, (k2, (enter(~memory, ~limits, tg), (many(~memory, ~limits, tg, 1n+q), (Re.law.of(~memory, ~limits), (go(~memory, ~limits), (Rl.row.is_right(), An.answer.law(~limits))))))))))

# FACT: the laws for q rounds
def laws(~memory: Rt.Layout, ~limits: Cfg.Limits, +tg: Target(memory), +q: Nat, h: Opens(~limits, 2n)) -> Gi.Laws(~memory, ~limits, ~(r => Real(r)), ~(r => Eh.Steps(r)), q):
  (a, (b, _)) = h
  laws.with(~memory, ~limits, tg, q, both(~limits, a), both(~limits, b))

# FACT: n times
def copies(~memory: Rt.Layout, ~limits: Cfg.Limits, +tg: Target(memory), n: Nat, +q: Nat, h: Opens(~limits, Nat.double(n))) -> No.Copies(~memory, ~limits, ~(r => Real(r)), ~(r => Eh.Steps(r)), n, q):
  match n h:
    case 0n _: Unit{}
    case 1n+m Tuple{a, Tuple{b, rest}}: (laws.with(~memory, ~limits, tg, q, both(~limits, a), both(~limits, b)), copies(~memory, ~limits, tg, m, q, rest))
