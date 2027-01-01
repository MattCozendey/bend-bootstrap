# Meet.law: the path of the model and the way of the lane go together
# ===================================================================
#
# LAW meet: Meet.law of ./lanes_hops_law.bend. Cut there says, for the n steps of the path, that the model follows the front of the way (Cuts), or that it
# follows the whole way and then goes on beside the lane (Goes.on). In the first case the acts of the model are the front of as; in the second they are as and
# then more, and the two Pars are one.

import Base
import ../../Shader/proofs/meaning.bend as Me
import ../../../shared/outcome.bend as Oc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/turns.bend as Tu
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/more.bend as Mo
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/ins_hop.bend as H
import ../../Link/proofs/ruled_ins_hop.bend as Rh
import ../../Link/proofs/ruled_ins_turns.bend as Itq
import ../../Machine/proofs/tail.bend as Tl
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Machine/proofs/host/kept.bend as Kt
import ../../Machine/proofs/host/sure.bend as Su
import ./lanes_hops_more.bend as Hm
import ../../Machine/proofs/may_memory.bend as Mz
import ../../Machine/proofs/together.bend as T0
import ../../Machine/impl.bend as Ma
import ./lanes_follow.bend as F
import ./lanes_follow_cut.bend as Cu
import ./lanes_hops.bend as Ho
import ./lanes_now.bend as N
import ./lanes_hops_law.bend as Hl
import ./lanes_hops_step.bend as Hq
import ./lanes_says.bend as Sy
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_ways.bend as Wy

# The front of the way
# --------------------

def cells.nil(n: Nat, +group: Bool, +two: Nat, +z: S.Cpu, +v: Mm.Buffers) -> Wy.Cells(n, Nil{}, group, two, z, v):
  match n:
    case 0n:
      Unit{}
    case 1n+_:
      Unit{}

# Cells says nothing of acts that are all among the first n
def cells.pre(bs: Tr.Acts(), +r: Tr.Acts(), +group: Bool, +two: Nat, +z: S.Cpu, +v: Mm.Buffers) -> Wy.Cells(List.length(&2, Tr.Act, List.append(&2, Tr.Act, bs, r)), bs, group, two, z, v):
  match bs:
    case Nil{}:
      cells.nil(List.length(&2, Tr.Act, r), group, two, z, v)
    case Con{_, +rest}:
      cells.pre(rest, r, group, two, z, v)

# the front of a way that the host served
def hosted.pre(bs: Tr.Acts(), +r: Tr.Acts(), +waits: Bool, +most: U32, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, h: F.Hosted(List.append(&2, Tr.Act, bs, r), waits, most, two, d, v)) -> F.Hosted(bs, waits, most, two, d, v):
  match bs h:
    case Nil{} _:
      Unit{}
    case Con{Tr.Act.host{+w}, +rest} Tuple{+b, Tuple{+x, +hr}}:
      (b, (x, hosted.pre(rest, r, b, most, two, d, w, hr)))
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+st, +hr}}}}:
      (d1, (u, (gs, (st, hosted.pre(rest, r, False{}, most, two, d1, u, hr)))))
    case Con{Tr.Act.bulk{+d1, +u}, +rest} Tuple{+x, +hr}:
      (x, hosted.pre(rest, r, False{}, most, two, d1, u, hr))

def sub.zero(n: Nat) -> {Nat.sub(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

# Late says of the first n acts only that they are steps
def late.pre(bs: Tr.Acts(), +r: Tr.Acts(), +waits: Bool, +most: U32, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, h: F.Hosted(List.append(&2, Tr.Act, bs, r), waits, most, two, d, v)) -> Hl.Late(bs, List.length(&2, Tr.Act, List.append(&2, Tr.Act, bs, r)), two, d, v):
  match bs h:
    case Nil{} _:
      Unit{}
    case Con{Tr.Act.host{+w}, +rest} Tuple{+b, Tuple{_, +hr}}:
      +l = List.length(&2, Tr.Act, List.append(&2, Tr.Act, rest, r))
      (Unit{}, (%Equal.sym(Nat, Nat.sub(l, 0n), l, sub.zero(l)) : Hl.Late(rest, _, two, d, w); late.pre(rest, r, b, most, two, d, w, hr)))
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+st, +hr}}}}:
      +l = List.length(&2, Tr.Act, List.append(&2, Tr.Act, rest, r))
      (d1, (u, (gs, (st, (%Equal.sym(Nat, Nat.sub(l, 0n), l, sub.zero(l)) : Hl.Late(rest, _, two, d1, u); late.pre(rest, r, False{}, most, two, d1, u, hr))))))
    case Con{Tr.Act.bulk{+d1, +u}, +rest} Tuple{_, +hr}:
      +l = List.length(&2, Tr.Act, List.append(&2, Tr.Act, rest, r))
      (%Equal.sym(Nat, Nat.sub(l, 0n), l, sub.zero(l)) : Hl.Late(rest, _, two, d1, u); late.pre(rest, r, False{}, most, two, d1, u, hr))

# the model follows the front of the way
def met.cuts(+ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +a: Wk.Aim, +x: Ho.Spot, +b: Nt.Ins, +n: Nat, +group: Bool, +c: Md.Cfg, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers,
  +ho: F.Hosted(as, False{}, I.Env.most(ev), Hq.Two(ev), d, v), +pa: Hl.Path(ev, q, ak, a, x, b, n, c), h: Cu.Cuts(n, c, Hq.Two(ev), I.Env.most(ev), as, d, v)) ->
    Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, d2 => Hp.Ex(Mm.Buffers, w => Hl.Met(ev, q, ak, a, x, b, n, bs, group, as, c, d, v, zh, vh, d2, w)))):
  (+ss, (+as2, (+last, (+d1, (+u, ((+ea, +es), (+so, +pr))))))) = h
  +bs = F.Lane.acts(ss)
  +ha = {(%Equal.sym(Tr.Acts(), List.append(&2, Tr.Act, bs, as2), as, ea) : F.Hosted(_, False{}, I.Env.most(ev), Hq.Two(ev), d, v); ho) : F.Hosted(List.append(&2, Tr.Act, bs, as2), False{}, I.Env.most(ev), Hq.Two(ev), d, v)}
  +ce = {(%ea : Wy.Cells(List.length(&2, Tr.Act, _), bs, group, Hq.Two(ev), zh, vh); cells.pre(bs, as2, group, Hq.Two(ev), zh, vh)) : Wy.Cells(List.length(&2, Tr.Act, as), bs, group, Hq.Two(ev), zh, vh)}
  +la = {(%ea : Hl.Late(bs, List.length(&2, Tr.Act, _), Hq.Two(ev), d, v); late.pre(bs, as2, False{}, I.Env.most(ev), Hq.Two(ev), d, v, ha)) : Hl.Late(bs, List.length(&2, Tr.Act, as), Hq.Two(ev), d, v)}
  (bs, (d1, (u, ((ss, (last, (({==}, es), (pa, ((so, pr), hosted.pre(bs, as2, False{}, I.Env.most(ev), Hq.Two(ev), d, v, ha)))))), ((as2, Inl{Equal.sym(Tr.Acts(), List.append(&2, Tr.Act, bs, as2), as, ea)}), (ce, la))))))

# Two parts of a way
# ------------------

def Ss() -> Data:
  List<&2, F.Side>

def acts.app(ss: Ss(), +ts: Ss()) -> {F.Lane.acts(List.append(&2, F.Side, ss, ts)) == List.append(&2, Tr.Act, F.Lane.acts(ss), F.Lane.acts(ts)) : Tr.Acts()}:
  match ss:
    case Nil{}:
      {==}
    case Con{F.Side.turn{}, +rest}:
      Equal.cong(Tr.Acts(), Tr.Acts(), z => Con{Tr.Act.turn{}, z}, F.Lane.acts(List.append(&2, F.Side, rest, ts)), List.append(&2, Tr.Act, F.Lane.acts(rest), F.Lane.acts(ts)), acts.app(rest, ts))
    case Con{F.Side.bulk{+d, +w}, +rest}:
      Equal.cong(Tr.Acts(), Tr.Acts(), z => Con{Tr.Act.bulk{d, w}, z}, F.Lane.acts(List.append(&2, F.Side, rest, ts)), List.append(&2, Tr.Act, F.Lane.acts(rest), F.Lane.acts(ts)), acts.app(rest, ts))
    case Con{F.Side.front{+d, +w}, +rest}:
      Equal.cong(Tr.Acts(), Tr.Acts(), z => Con{Tr.Act.bulk{d, w}, z}, F.Lane.acts(List.append(&2, F.Side, rest, ts)), List.append(&2, Tr.Act, F.Lane.acts(rest), F.Lane.acts(ts)), acts.app(rest, ts))
    case Con{F.Side.end{}, +rest}:
      acts.app(rest, ts)
    case Con{F.Side.ask{+w, _}, +rest}:
      Equal.cong(Tr.Acts(), Tr.Acts(), z => Con{Tr.Act.host{w}, z}, F.Lane.acts(List.append(&2, F.Side, rest, ts)), List.append(&2, Tr.Act, F.Lane.acts(rest), F.Lane.acts(ts)), acts.app(rest, ts))
    case Con{F.Side.rest{+w}, +rest}:
      Equal.cong(Tr.Acts(), Tr.Acts(), z => Con{Tr.Act.host{w}, z}, F.Lane.acts(List.append(&2, F.Side, rest, ts)), List.append(&2, Tr.Act, F.Lane.acts(rest), F.Lane.acts(ts)), acts.app(rest, ts))

def steps.app(ss: Ss(), +ts: Ss()) -> {F.Model.steps(List.append(&2, F.Side, ss, ts)) == Nat.add(F.Model.steps(ss), F.Model.steps(ts)) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{F.Side.rest{_}, +rest}:
      steps.app(rest, ts)
    case Con{F.Side.turn{}, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, F.Model.steps(List.append(&2, F.Side, rest, ts)), Nat.add(F.Model.steps(rest), F.Model.steps(ts)), steps.app(rest, ts))
    case Con{F.Side.bulk{_, _}, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, F.Model.steps(List.append(&2, F.Side, rest, ts)), Nat.add(F.Model.steps(rest), F.Model.steps(ts)), steps.app(rest, ts))
    case Con{F.Side.front{_, _}, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, F.Model.steps(List.append(&2, F.Side, rest, ts)), Nat.add(F.Model.steps(rest), F.Model.steps(ts)), steps.app(rest, ts))
    case Con{F.Side.end{}, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, F.Model.steps(List.append(&2, F.Side, rest, ts)), Nat.add(F.Model.steps(rest), F.Model.steps(ts)), steps.app(rest, ts))
    case Con{F.Side.ask{_, _}, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, F.Model.steps(List.append(&2, F.Side, rest, ts)), Nat.add(F.Model.steps(rest), F.Model.steps(ts)), steps.app(rest, ts))

# the two Pars are one: the second starts where the first ends
def par.app(ss: Ss(), +ts: Ss(), +two: Nat, +most: U32, +waits: Bool, +l1: Bool, +l2: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +cm: Md.Cfg, +dm: S.Cpu, +um: Mm.Buffers, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers,
  h: F.Par(ss, two, most, waits, l1, c, d, v, cm, dm, um), g: F.Par(ts, two, most, l1, l2, cm, dm, um, c2, d2, w)) -> F.Par(List.append(&2, F.Side, ss, ts), two, most, waits, l2, c, d, v, c2, d2, w):
  match ss h:
    case Nil{} Tuple{_, Tuple{+el, Tuple{+ec, Tuple{+ed, +ev}}}}:
      %el : F.Par(ts, two, most, _, l2, c, d, v, c2, d2, w)
      %ec : F.Par(ts, two, most, l1, l2, _, d, v, c2, d2, w)
      %ed : F.Par(ts, two, most, l1, l2, cm, _, v, c2, d2, w)
      %ev : F.Par(ts, two, most, l1, l2, cm, dm, _, c2, d2, w)
      g
    case Con{F.Side.turn{}, +rest} Tuple{+me, Tuple{+d1, Tuple{+u, Tuple{+x, +p}}}}:
      (me, (d1, (u, (x, par.app(rest, ts, two, most, False{}, l1, l2, Mk.Step(c, most), d1, u, cm, dm, um, c2, d2, w, p, g)))))
    case Con{F.Side.bulk{+d1, +u}, +rest} Tuple{+me, Tuple{+x, +p}}:
      (me, (x, par.app(rest, ts, two, most, False{}, l1, l2, Mk.Step(c, most), d1, u, cm, dm, um, c2, d2, w, p, g)))
    case Con{F.Side.front{+d1, +u}, +rest} Tuple{+me, Tuple{+x, +p}}:
      (me, (x, par.app(rest, ts, two, most, False{}, l1, l2, Mk.Step(c, most), d1, u, cm, dm, um, c2, d2, w, p, g)))
    case Con{F.Side.end{}, +rest} Tuple{+me, Tuple{+x, +p}}:
      (me, (x, par.app(rest, ts, two, most, waits, l1, l2, Mk.Step(c, most), d, v, cm, dm, um, c2, d2, w, p, g)))
    case Con{F.Side.ask{+u, _}, +rest} Tuple{+me, Tuple{+x, Tuple{+y, +p}}}:
      (me, (x, (y, par.app(rest, ts, two, most, True{}, l1, l2, Mk.Step(c, most), d, u, cm, dm, um, c2, d2, w, p, g))))
    case Con{F.Side.rest{+u}, +rest} Tuple{+me, Tuple{+x, Tuple{+y, +p}}}:
      (me, (x, (y, par.app(rest, ts, two, most, waits, l1, l2, c, d, u, cm, dm, um, c2, d2, w, p, g))))

# no side is a rest, so the last one is a step of the model
def solid.quiet(ts: Ss(), q: F.Quiet(ts)) -> Cu.Solid(ts):
  match ts q:
    case Nil{} _:
      Unit{}
    case Con{F.Side.rest{+u}, +r} q:
      Empty.absurd(Cu.Solid(Con{F.Side.rest{u}, r}), q)
    case Con{F.Side.ask{_, _}, +rest} Tuple{_, +q2}:
      solid.quiet(rest, q2)
    case Con{F.Side.turn{}, +rest} q:
      solid.quiet(rest, q)
    case Con{F.Side.bulk{_, _}, +rest} q:
      solid.quiet(rest, q)
    case Con{F.Side.front{_, _}, +rest} q:
      solid.quiet(rest, q)
    case Con{F.Side.end{}, +rest} q:
      solid.quiet(rest, q)

def solid.con(x: F.Side, +y: F.Side, +r: Ss(), s: Cu.Solid(Con{y, r})) -> Cu.Solid(Con{x, Con{y, r}}):
  match x:
    case F.Side.rest{_}:
      s
    case F.Side.turn{}:
      s
    case F.Side.bulk{_, _}:
      s
    case F.Side.front{_, _}:
      s
    case F.Side.end{}:
      s
    case F.Side.ask{_, _}:
      s

def solid.two(+x: F.Side, rest: Ss(), +t: F.Side, +tt: Ss(), s: Cu.Solid(List.append(&2, F.Side, rest, Con{t, tt}))) -> Cu.Solid(Con{x, List.append(&2, F.Side, rest, Con{t, tt})}):
  match rest:
    case Nil{}:
      solid.con(x, t, tt, s)
    case Con{+y, +r}:
      solid.con(x, y, List.append(&2, F.Side, r, Con{t, tt}), s)

def solid.app(ss: Ss(), +t: F.Side, +tt: Ss(), +s: Cu.Solid(Con{t, tt})) -> Cu.Solid(List.append(&2, F.Side, ss, Con{t, tt})):
  match ss:
    case Nil{}:
      s
    case Con{+x, +rest}:
      solid.two(x, rest, t, tt, solid.app(rest, t, tt, s))

# Cells behind the first acts: those of the next act
def cells.app(as: Tr.Acts(), +xs: Tr.Acts(), +group: Bool, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, h: Wy.Cells(0n, xs, group, two, z, v)) -> Wy.Cells(List.length(&2, Tr.Act, as), List.append(&2, Tr.Act, as, xs), group, two, z, v):
  match as:
    case Nil{}:
      h
    case Con{_, +rest}:
      cells.app(rest, xs, group, two, z, v, h)

def pc.same(z: S.Cpu) -> {F.Cpu.pc(z) == Sy.Cpu.pc(z) : U32}:
  match z:
    case S.Cpu{_, _, _, _, _}:
      {==}

def not.true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.sym(Bool, False{}, True{}, h)
    case False{}:
      {==}

def turn.cells(group: Bool, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, h: {(group && Mk.At(v, F.Cpu.pc(z))) == False{} : Bool}) -> Wy.Cells.at(Tr.Act.turn{}, group, two, z, v):
  match group:
    case True{}:
      %pc.same(z) : {Mk.At(v, _) == False{} : Bool}
      h
    case False{}:
      Unit{}

def bulk.cells(group: Bool, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, h: {(group || Bool.not(Mk.Whole(v, two))) == True{} : Bool}) -> Wy.Cells.at(Tr.Act.bulk{d, w}, group, two, z, v):
  match group:
    case True{}:
      Unit{}
    case False{}:
      not.true(Mk.Whole(v, two), h)

# the first act behind the way is as First says
def first.cells(ts: Ss(), +group: Bool, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, f: F.First(group, ts, two, z, v)) -> Wy.Cells(0n, F.Lane.acts(ts), group, two, z, v):
  match ts f:
    case Nil{} _:
      Unit{}
    case Con{F.Side.end{}, +rest} f:
      first.cells(rest, group, two, z, v, f)
    case Con{F.Side.turn{}, _} f:
      turn.cells(group, two, z, v, f)
    case Con{F.Side.bulk{+d, +w}, _} f:
      bulk.cells(group, two, z, v, d, w, f)
    case Con{F.Side.front{+d, +w}, _} f:
      bulk.cells(group, two, z, v, d, w, f)
    case Con{F.Side.ask{_, _}, _} _:
      Unit{}
    case Con{F.Side.rest{_}, _} _:
      Unit{}

# A turn that the model and the lane make together is a step of the lane
def turn.step(+two: Nat, +most: U32, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: F.Turn.both(two, most, c, d, v, d1, u)) -> Hp.Ex(N.Halfs(), gs => Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs)):
  (+us, (_, (_, (_, (+ws, (_, (_, ((+fr, +cp), ((_, +tu), _))))))))) = h
  (N.Turn.half(ws, u), (F.Full(us, most), (ws, (fr, (tu, (cp, {==}))))))

def late.turn(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +n: Nat, +xs: Tr.Acts(), s: Hp.Ex(N.Halfs(), gs => Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs)), h: Hl.Late(xs, Nat.sub(n, 1n), two, d1, u)) -> Hl.Late(Con{Tr.Act.turn{}, xs}, n, two, d, v):
  (+gs, st) = s
  (d1, (u, (gs, (st, h))))

# Late of a way that the model follows, with no rest and no answer of itself: each answer comes to a lane that asks
def late.par0(ss: Ss(), +two: Nat, +most: U32, +waits: Bool, +last: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers, p: F.Par(ss, two, most, waits, last, c, d, v, c2, d2, w), q: F.Quiet(ss)) -> Hl.Late(F.Lane.acts(ss), 0n, two, d, v):
  match ss p q:
    case Nil{} _ _:
      Unit{}
    case Con{F.Side.turn{}, +rest} Tuple{_, Tuple{+d1, Tuple{+u, Tuple{Tuple{Tuple{+tb, _}, _}, +p2}}}} q:
      late.turn(two, d, v, d1, u, 0n, F.Lane.acts(rest), turn.step(two, most, c, d, v, d1, u, tb), late.par0(rest, two, most, False{}, last, Mk.Step(c, most), d1, u, c2, d2, w, p2, q))
    case Con{F.Side.bulk{+d1, +u}, +rest} Tuple{_, Tuple{_, +p2}} q:
      late.par0(rest, two, most, False{}, last, Mk.Step(c, most), d1, u, c2, d2, w, p2, q)
    case Con{F.Side.front{+d1, +u}, +rest} Tuple{_, Tuple{_, +p2}} q:
      late.par0(rest, two, most, False{}, last, Mk.Step(c, most), d1, u, c2, d2, w, p2, q)
    case Con{F.Side.end{}, +rest} Tuple{_, Tuple{_, +p2}} q:
      late.par0(rest, two, most, waits, last, Mk.Step(c, most), d, v, c2, d2, w, p2, q)
    case Con{F.Side.ask{+u, _}, +rest} Tuple{_, Tuple{Tuple{_, +ct}, Tuple{_, +p2}}} Tuple{_, +q2}:
      (ct, late.par0(rest, two, most, True{}, last, Mk.Step(c, most), d, u, c2, d2, w, p2, q2))
    case Con{F.Side.rest{+u}, +r} _ q:
      Empty.absurd(Hl.Late(F.Lane.acts(Con{F.Side.rest{u}, r}), 0n, two, d, v), q)

def late.sub(+xs: Tr.Acts(), +l: Nat, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, h: Hl.Late(xs, l, two, d, v)) -> Hl.Late(xs, Nat.sub(l, 0n), two, d, v):
  %Equal.sym(Nat, Nat.sub(l, 0n), l, sub.zero(l)) : Hl.Late(xs, _, two, d, v)
  h

# Late of a way with a front ss and the rest ts behind it: the acts of the front are old
def late.par(ss: Ss(), +ts: Ss(), +two: Nat, +most: U32, +waits: Bool, +last: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers,
  p: F.Par(List.append(&2, F.Side, ss, ts), two, most, waits, last, c, d, v, c2, d2, w), +q: F.Quiet(ts)) -> Hl.Late(F.Lane.acts(List.append(&2, F.Side, ss, ts)), List.length(&2, Tr.Act, F.Lane.acts(ss)), two, d, v):
  match ss p:
    case Nil{} p:
      late.par0(ts, two, most, waits, last, c, d, v, c2, d2, w, p, q)
    case Con{F.Side.turn{}, +rest} Tuple{_, Tuple{+d1, Tuple{+u, Tuple{Tuple{Tuple{+tb, _}, _}, +p2}}}}:
      late.turn(two, d, v, d1, u, 1n+List.length(&2, Tr.Act, F.Lane.acts(rest)), F.Lane.acts(List.append(&2, F.Side, rest, ts)), turn.step(two, most, c, d, v, d1, u, tb),
        late.sub(F.Lane.acts(List.append(&2, F.Side, rest, ts)), List.length(&2, Tr.Act, F.Lane.acts(rest)), two, d1, u, late.par(rest, ts, two, most, False{}, last, Mk.Step(c, most), d1, u, c2, d2, w, p2, q)))
    case Con{F.Side.bulk{+d1, +u}, +rest} Tuple{_, Tuple{_, +p2}}:
      late.sub(F.Lane.acts(List.append(&2, F.Side, rest, ts)), List.length(&2, Tr.Act, F.Lane.acts(rest)), two, d1, u, late.par(rest, ts, two, most, False{}, last, Mk.Step(c, most), d1, u, c2, d2, w, p2, q))
    case Con{F.Side.front{+d1, +u}, +rest} Tuple{_, Tuple{_, +p2}}:
      late.sub(F.Lane.acts(List.append(&2, F.Side, rest, ts)), List.length(&2, Tr.Act, F.Lane.acts(rest)), two, d1, u, late.par(rest, ts, two, most, False{}, last, Mk.Step(c, most), d1, u, c2, d2, w, p2, q))
    case Con{F.Side.end{}, +rest} Tuple{_, Tuple{_, +p2}}:
      late.par(rest, ts, two, most, waits, last, Mk.Step(c, most), d, v, c2, d2, w, p2, q)
    case Con{F.Side.ask{+u, _}, +rest} Tuple{_, Tuple{_, Tuple{_, +p2}}}:
      (Unit{}, late.sub(F.Lane.acts(List.append(&2, F.Side, rest, ts)), List.length(&2, Tr.Act, F.Lane.acts(rest)), two, d, u, late.par(rest, ts, two, most, True{}, last, Mk.Step(c, most), d, u, c2, d2, w, p2, q)))
    case Con{F.Side.rest{+u}, +rest} Tuple{_, Tuple{_, Tuple{_, +p2}}}:
      (Unit{}, late.sub(F.Lane.acts(List.append(&2, F.Side, rest, ts)), List.length(&2, Tr.Act, F.Lane.acts(rest)), two, d, u, late.par(rest, ts, two, most, waits, last, c, d, u, c2, d2, w, p2, q)))

# The model goes on beside the lane
# ---------------------------------

# a way of the model of 1 + i steps has a side that is a step
def solid.goes(bs: Ss(), +ss: Ss(), +i: Nat, +e: {F.Model.steps(bs) == 1n+i : Nat}, +q: F.Quiet(bs)) -> Cu.Solid(List.append(&2, F.Side, ss, bs)):
  match bs:
    case Nil{}:
      K.zero.succ(Cu.Solid(List.append(&2, F.Side, ss, Nil{})), i, e)
    case Con{+t, +tt}:
      solid.app(ss, t, tt, solid.quiet(Con{t, tt}, q))

# before the n steps of the path the model neither ends nor says a request
def Shut(+k: Nat, +i: Nat, +c: Md.Cfg, +most: U32) -> Type:
  @+j: Nat -> Gc.Lt(j, 1n+i) -> Gc.Alt({F.Is.end(Mk.Steps(1n+Nat.add(k, j), c, most)) == True{} : Bool}, F.Over(Mk.Steps(Nat.add(k, j), c, most), 3)) -> Empty

def j.of(+j: Nat, +i: Nat, +k: Nat, +c: Md.Cfg, +most: U32, sh: Shut(k, i, c, most),
  h: Gc.Alt({j == 1n+i : Nat}, Gc.And(Gc.Lt(j, 1n+i), Gc.Alt({F.Is.end(Mk.Steps(1n+Nat.add(k, j), c, most)) == True{} : Bool}, F.Over(Mk.Steps(Nat.add(k, j), c, most), 3))))) -> {j == 1n+i : Nat}:
  match h:
    case Inl{+e}:
      e
    case Inr{Tuple{+lt, +o}}:
      Empty.absurd({j == 1n+i : Nat}, sh(j)(lt)(o))

def met.goes(+ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +a: Wk.Aim, +x: Ho.Spot, +b: Nt.Ins, +n: Nat, +group: Bool, +k: Nat, +i: Nat, +c: Md.Cfg, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers,
  +pa: Hl.Path(ev, q, ak, a, x, b, n, c), +en: {n == Nat.add(k, 1n+i) : Nat}, sh: Shut(k, i, c, I.Env.most(ev)), g: F.Goes.on(group, k, 1n+i, c, Hq.Two(ev), I.Env.most(ev), as, d, v, zh, vh)) ->
    Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, d2 => Hp.Ex(Mm.Buffers, w => Hl.Met(ev, q, ak, a, x, b, n, bs, group, as, c, d, v, zh, vh, d2, w)))):
  (+ss, (+last, ((+ea, +es), (+p1, (+bs, (+j, (+b2, (+d3, (+u, ((+ej, (+qb, +fb)), (+p2, (+ho2, +alt)))))))))))) = g
  +two = Hq.Two(ev)
  +most = I.Env.most(ev)
  +ji = {j.of(j, i, k, c, most, sh, alt) : {j == 1n+i : Nat}}
  +ekj = {Equal.trans(Nat, Nat.add(k, j), Nat.add(k, 1n+i), n, Equal.cong(Nat, Nat, z => Nat.add(k, z), j, 1n+i, ji), Equal.sym(Nat, n, Nat.add(k, 1n+i), en)) : {Nat.add(k, j) == n : Nat}}
  +pc = {par.app(ss, bs, two, most, False{}, last, b2, c, d, v, Mk.Steps(k, c, most), zh, vh, Mk.Steps(Nat.add(k, j), c, most), d3, u, p1, p2) : F.Par(List.append(&2, F.Side, ss, bs), two, most, False{}, b2, c, d, v, Mk.Steps(Nat.add(k, j), c, most), d3, u)}
  +pn = {(%ekj : F.Par(List.append(&2, F.Side, ss, bs), two, most, False{}, b2, c, d, v, Mk.Steps(_, c, most), d3, u); pc) : F.Par(List.append(&2, F.Side, ss, bs), two, most, False{}, b2, c, d, v, Mk.Steps(n, c, most), d3, u)}
  +sx = {(%Equal.sym(Nat, F.Model.steps(ss), k, es) : {Nat.add(_, F.Model.steps(bs)) == n : Nat}; (%Equal.sym(Nat, F.Model.steps(bs), j, ej) : {Nat.add(k, _) == n : Nat}; ekj)) : {Nat.add(F.Model.steps(ss), F.Model.steps(bs)) == n : Nat}}
  +stn = {Equal.trans(Nat, F.Model.steps(List.append(&2, F.Side, ss, bs)), Nat.add(F.Model.steps(ss), F.Model.steps(bs)), n, steps.app(ss, bs), sx) : {F.Model.steps(List.append(&2, F.Side, ss, bs)) == n : Nat}}
  +cs = F.Lane.acts(List.append(&2, F.Side, ss, bs))
  +aeq = {Equal.trans(Tr.Acts(), cs, List.append(&2, Tr.Act, F.Lane.acts(ss), F.Lane.acts(bs)), List.append(&2, Tr.Act, as, F.Lane.acts(bs)), acts.app(ss, bs), Equal.cong(Tr.Acts(), Tr.Acts(), z => List.append(&2, Tr.Act, z, F.Lane.acts(bs)), F.Lane.acts(ss), as, ea)) : {cs == List.append(&2, Tr.Act, as, F.Lane.acts(bs)) : Tr.Acts()}}
  +back = {Equal.sym(Tr.Acts(), cs, List.append(&2, Tr.Act, as, F.Lane.acts(bs)), aeq) : {List.append(&2, Tr.Act, as, F.Lane.acts(bs)) == cs : Tr.Acts()}}
  +hs = {(%back : F.Hosted(_, False{}, most, two, d, v); ho2) : F.Hosted(cs, False{}, most, two, d, v)}
  +so = {solid.goes(bs, ss, i, Equal.trans(Nat, F.Model.steps(bs), j, 1n+i, ej, ji), qb) : Cu.Solid(List.append(&2, F.Side, ss, bs))}
  +ce = {(%back : Wy.Cells(List.length(&2, Tr.Act, as), _, group, two, zh, vh); cells.app(as, F.Lane.acts(bs), group, two, zh, vh, first.cells(bs, group, two, zh, vh, fb))) : Wy.Cells(List.length(&2, Tr.Act, as), cs, group, two, zh, vh)}
  +la = {(%ea : Hl.Late(cs, List.length(&2, Tr.Act, _), two, d, v); late.par(ss, bs, two, most, False{}, b2, c, d, v, Mk.Steps(n, c, most), d3, u, pn, qb)) : Hl.Late(cs, List.length(&2, Tr.Act, as), two, d, v)}
  (cs, (d3, (u, ((List.append(&2, F.Side, ss, bs), (b2, (({==}, stn), (pa, ((so, pn), hs))))), ((F.Lane.acts(bs), Inr{aeq}), (ce, la))))))

# The law
# -------

# The model at the end of a path
# -------------------------------

def on.live(+c: Md.Cfg, +z: Tl.Kept, +b: Nat, +r: Md.Rest, h: Lv.Live(c, z, b, r)) -> {Tu.is_on(c) == True{} : Bool}:
  (+o, +e) = h
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Lv.Vars(z, o), Lv.Mem(z), b, r}, e) : {Tu.is_on(_) == True{} : Bool}
  {==}

def on.at(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), h: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) -> {Tu.is_on(c) == True{} : Bool}:
  (+up, (+left, (+b, (+ts, (lv, _))))) = h
  on.live(c, Tl.Kept{Bool.pick(U32, up, 1, 0), left, pc, fp, alt, sp, two, acc, m}, b, Md.Rest{ts, gs, xs, qs}, lv)

def on.comes(+f: Nt.Fn, +us: List<&2, Nt.Wd>, +ev: I.Env, +cl: H.Cal, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +c: Md.Cfg, h: H.Comes(f, us, ev, cl, st, m, gs, c)) -> {Tu.is_on(c) == True{} : Bool}:
  (+bank, (+at_f, (_, (_, at)))) = h
  on.at(c, m, U32.add(at_f, 1), U32.from_nat(Fr.Fp(1n+H.Cal.sp(cl), I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n+H.Cal.sp(cl), I.Env.top(ev), bank)), U32.from_nat(1n+H.Cal.sp(cl)), I.Env.two(ev), 4294967295, gs, I.Env.xs(ev), I.Env.qs(ev), at)

def on.before(+nr: Ck.Rule, +w: Nt.Wd, +ev: I.Env, +cl: H.Cal, +st: I.St, +m: Mm.Buffers, +gs: List<&2, Maybe<&2, Nat>>, +c: Md.Cfg, h: Rh.Before(nr, w, ev, cl, st, m, gs, c)) -> {Tu.is_on(c) == True{} : Bool}:
  (+bank, (_, (+pc, (_, (_, (_, (_, (_, (_, at))))))))) = h
  on.at(c, m, pc, U32.from_nat(Fr.Fp(1n+H.Cal.sp(cl), I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n+H.Cal.sp(cl), I.Env.top(ev), bank)), U32.from_nat(1n+H.Cal.sp(cl)), I.Env.two(ev), 4294967295, gs, I.Env.xs(ev), I.Env.qs(ev), at)

# where the path ends the model is on
def end.on(a: Wk.Aim, +nr: Ck.Rule, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg, h: Itq.End(nr, a, ev, nf, f0, b, us, st, oks, c)) -> {Tu.is_on(c) == True{} : Bool}:
  match a h:
    case Wk.Aim.stop{_} Tuple{_, Tuple{+m, Tuple{+gs, Tuple{_, +co}}}}:
      on.comes(f0, us, ev, H.Low(), st, m, gs, c, co)
    case Wk.Aim.last{+w, +s} Tuple{_, Tuple{+f, Tuple{+m, Tuple{+gs, +be}}}}:
      on.before(nr, w, I.Env.at(ev, f), H.Low(), Itq.St.of(s), m, gs, c, be)
    case Wk.Aim.trap{} Tuple{_, Tuple{_, Tuple{Tuple{+ws, Tuple{+m, Tuple{+b2, Tuple{+r, +e}}}}, _}}}:
      %Equal.sym(Md.Cfg, c, Md.Cfg.on{ws, m, b2, r}, e) : {Tu.is_on(_) == True{} : Bool}
      {==}

# before the n steps the model neither ends nor says a request
def Lives(+n: Nat, +c: Md.Cfg, +most: U32) -> Type:
  @+m: Nat -> Gc.Lt(m, n) -> Gc.Alt({F.Is.end(Mk.Steps(1n+m, c, most)) == True{} : Bool}, F.Over(Mk.Steps(m, c, most), 3)) -> Empty

# the model is on at the end of a path
def path.on(n: Nat, +ak: Mo.Asks, +nr: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg, h: Hm.Path(n, ak, nr, a, ev, nf, f0, b, us, st, oks, c)) -> {Tu.is_on(Mk.Steps(n, c, I.Env.most(ev))) == True{} : Bool}:
  match n h:
    case 0n h:
      end.on(a, nr, ev, nf, f0, b, us, st, oks, c, h)
    case 1n+(+m) Inl{Tuple{_, +h1}}:
      path.on(m, ak, nr, a, ev, nf, f0, b, us, st, oks, Mk.Step(c, I.Env.most(ev)), h1)
    case 1n+(+m) Inr{Tuple{+p, Tuple{_, Tuple{+g, Tuple{+vs, Tuple{+t, Tuple{+oks2, Tuple{+b2, Tuple{_, +h1}}}}}}}}}:
      path.on(m, ak, nr, a, ev, p, g, b2, vs, t, oks2, Mk.Step(c, I.Env.most(ev)), h1)

# an end stays an end
def steps.end(p: Nat, +o: Oc.Outcome, +most: U32) -> {Mk.Steps(p, Md.Cfg.end{o}, most) == Md.Cfg.end{o} : Md.Cfg}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      steps.end(q, o, most)

def end.not.of(c: Md.Cfg, +p: Nat, +most: U32, e: {F.Is.end(c) == True{} : Bool}, h: {Tu.is_on(Mk.Steps(p, c, most)) == True{} : Bool}) -> Empty:
  match c:
    case Md.Cfg.end{+o}:
      K.ff(Empty, (%steps.end(p, o, most) : {Tu.is_on(_) == True{} : Bool}; h))
    case Md.Cfg.on{_, _, _, _}:
      K.ff(Empty, e)
    case Md.Cfg.bad{}:
      K.ff(Empty, e)

# the model does not stop with a request where the path says No.request
def over.of.more(+inside: Bool, +ak: Mo.Asks, c: Md.Cfg, +most: U32, h: Hm.More.at(inside, ak, c, most), o: F.Over(c, 3)) -> Empty:
  match c h o:
    case Md.Cfg.on{+us, +m, _, _} Tuple{_, Tuple{_, +nq}} Tuple{+ov, +st}:
      K.ft(Empty, (%st : {Bool.and(True{}, Mo.Is(_, 3)) == False{} : Bool}; (%ov : {Bool.and(_, Mo.Is(Me.Read(m, 0, 0), 3)) == False{} : Bool}; nq)))
    case Md.Cfg.end{_} _ o:
      o
    case Md.Cfg.bad{} _ o:
      o

def lives.at(m: Nat, +p: Nat, +c: Md.Cfg, +most: U32, no3: F.Over(c, 3) -> Empty, +on: {Tu.is_on(Mk.Steps(p, Mk.Step(c, most), most)) == True{} : Bool}, li: Lives(p, Mk.Step(c, most), most),
  lt: Gc.Lt(m, 1n+p), o: Gc.Alt({F.Is.end(Mk.Steps(1n+m, c, most)) == True{} : Bool}, F.Over(Mk.Steps(m, c, most), 3))) -> Empty:
  match m o:
    case 0n Inl{+e}:
      end.not.of(Mk.Step(c, most), p, most, e, on)
    case 0n Inr{+ov}:
      no3(ov)
    case 1n+(+q) o:
      li(q)(lt)(o)

def lives.path(n: Nat, +ak: Mo.Asks, +nr: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg, h: Hm.Path(n, ak, nr, a, ev, nf, f0, b, us, st, oks, c)) -> Lives(n, c, I.Env.most(ev)):
  match n h:
    case 0n _:
      +m => lt => _ => K.lt.zero(Empty, m, lt)
    case 1n+(+p) Inl{Tuple{Tuple{_, +mo}, +h1}}:
      +m => lt => o => lives.at(m, p, c, I.Env.most(ev), ov => over.of.more(True{}, ak, c, I.Env.most(ev), mo, ov), path.on(p, ak, nr, a, ev, nf, f0, b, us, st, oks, Mk.Step(c, I.Env.most(ev)), h1), lives.path(p, ak, nr, a, ev, nf, f0, b, us, st, oks, Mk.Step(c, I.Env.most(ev)), h1), lt, o)
    case 1n+(+p) Inr{Tuple{+q, Tuple{_, Tuple{+g, Tuple{+vs, Tuple{+t, Tuple{+oks2, Tuple{+b2, Tuple{Tuple{_, +mo}, +h1}}}}}}}}}:
      +m => lt => o => lives.at(m, p, c, I.Env.most(ev), ov => over.of.more(False{}, ak, c, I.Env.most(ev), mo, ov), path.on(p, ak, nr, a, ev, q, g, b2, vs, t, oks2, Mk.Step(c, I.Env.most(ev)), h1), lives.path(p, ak, nr, a, ev, q, g, b2, vs, t, oks2, Mk.Step(c, I.Env.most(ev)), h1), lt, o)

def lt.left(k: Nat, +j: Nat, +b: Nat, h: Gc.Lt(j, b)) -> Gc.Lt(Nat.add(k, j), Nat.add(k, b)):
  match k:
    case 0n:
      h
    case 1n+(+p):
      lt.left(p, j, b, h)

def shut.of(+n: Nat, +k: Nat, +i: Nat, +c: Md.Cfg, +most: U32, +en: {n == Nat.add(k, 1n+i) : Nat}, li: Lives(n, c, most)) -> Shut(k, i, c, most):
  +j => lt => o => li(Nat.add(k, j))((%Equal.sym(Nat, n, Nat.add(k, 1n+i), en) : Gc.Lt(Nat.add(k, j), _); lt.left(k, j, 1n+i, lt)))(o)

def meet.arm(+ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +a: Wk.Aim, +x: Ho.Spot, +b: Nt.Ins, +n: Nat, +group: Bool, +k: Nat, +c: Md.Cfg, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers,
  +ho: F.Hosted(as, False{}, I.Env.most(ev), Hq.Two(ev), d, v), +pa: Hl.Path(ev, q, ak, a, x, b, n, c), li: Lives(n, c, I.Env.most(ev)),
  h: Gc.Alt(Cu.Cuts(n, c, Hq.Two(ev), I.Env.most(ev), as, d, v), Hp.Ex(Nat, i => Gc.And({n == Nat.add(k, 1n+i) : Nat}, F.Goes.on(group, k, 1n+i, c, Hq.Two(ev), I.Env.most(ev), as, d, v, zh, vh))))) ->
    Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, d2 => Hp.Ex(Mm.Buffers, w => Hl.Met(ev, q, ak, a, x, b, n, bs, group, as, c, d, v, zh, vh, d2, w)))):
  match h:
    case Inl{+cs}:
      met.cuts(ev, q, ak, a, x, b, n, group, c, as, d, v, zh, vh, ho, pa, cs)
    case Inr{Tuple{+i, Tuple{+en, +g}}}:
      met.goes(ev, q, ak, a, x, b, n, group, k, i, c, as, d, v, zh, vh, pa, en, shut.of(n, k, i, c, I.Env.most(ev), en, li), g)

# OPEN, of the path alone: its n steps are not bad for the rule of a hop, and before them the model neither ends nor says a request
# STATE OF IT: not bad: each step keeps the rule of the host (Inl, then Host implies Hop) or of a hop (Inr, Jumps has it), and Turn.if of a kept step is the step of the model. No end: an end stays an end
# (Su.Step), and End of ruled_ins_turns.bend needs a model that is on. A request (3) at the step m > 0: Host of more.bend (at least 4) says it of the turn before it, if that turn ends the dispatch.
# At m = 0 the path says nothing of c: the text needs Hq.Inv of the caller (reach of ./lanes_hops_law.bend has it), so Meet.law is to take it too
def Lives.law() -> Type:
  @+ev: I.Env -> @+q: Ck.Rule -> @+ak: Mo.Asks -> @+a: Wk.Aim -> @+x: Ho.Spot -> @+b: Nt.Ins -> @+n: Nat -> @+c: Md.Cfg -> Hl.Path(ev, q, ak, a, x, b, n, c) ->
    {Tu.is_bad(Qr.Steps(Iq.Hop(q), n, c, I.Env.most(ev))) == False{} : Bool} & Lives(n, c, I.Env.most(ev))

def meet.by(+ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +a: Wk.Aim, +x: Ho.Spot, +b: Nt.Ins, +n: Nat, +group: Bool, +k: Nat, +c: Md.Cfg, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers,
  +ho: F.Hosted(as, False{}, I.Env.most(ev), Hq.Two(ev), d, v), cut: Hl.Cut(ev, q, group, k, c, as, d, v, zh, vh), +pa: Hl.Path(ev, q, ak, a, x, b, n, c),
  lv: {Tu.is_bad(Qr.Steps(Iq.Hop(q), n, c, I.Env.most(ev))) == False{} : Bool} & Lives(n, c, I.Env.most(ev))) ->
    Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, d2 => Hp.Ex(Mm.Buffers, w => Hl.Met(ev, q, ak, a, x, b, n, bs, group, as, c, d, v, zh, vh, d2, w)))):
  (+nb, li) = lv
  meet.arm(ev, q, ak, a, x, b, n, group, k, c, as, d, v, zh, vh, ho, pa, li, cut(n)(nb))

# LAW: Meet.law of ./lanes_hops_law.bend
def meet(lives: Lives.law()) -> Hl.Meet.law():
  +ev => +q => +ak => +a => +x => +b => +n => +group => +k => +c => +as => +d => +v => +zh => +vh => +ho => cut => +pa =>
    meet.by(ev, q, ak, a, x, b, n, group, k, c, as, d, v, zh, vh, ho, cut, pa, lives(ev)(q)(ak)(a)(x)(b)(n)(c)(pa))

# The steps of the path are not bad
# ---------------------------------

def yes.and.mid(+a: Bool, +s: Bool, +m1: Bool, +m2: Bool, +o: Bool, +h: {(a && ((s && m1) && o)) == True{} : Bool}, mm: {m1 == True{} : Bool} -> {m2 == True{} : Bool}) -> {(a && ((s && m2) && o)) == True{} : Bool}:
  +r = K.and.r(a, (s && m1) && o, h)
  +sm = K.and.l(s && m1, o, r)
  K.and.i(a, (s && m2) && o, K.and.l(a, (s && m1) && o, h), K.and.i(s && m2, o, K.and.i(s, m2, K.and.l(s, m1, sm), mm(K.and.r(s, m1, sm))), K.and.r(s && m1, o, r)))

# the rule of a hop allows what the rule of the host does: they differ only in Hop.may, which the rule of a hop always allows
def mem.hop(+nr: Ck.Rule, +vs: List<&2, U32>, +u: Mm.Buffers, h: {Qr.Mem.may(Iq.Host(nr), vs, u) == True{} : Bool}) -> {Qr.Mem.may(Iq.Hop(nr), vs, u) == True{} : Bool}:
  K.and.i(Mz.Touches.may(nr, T0.Code.touches(Ma.Turn(), 0, 0, 0, vs, u)), Qr.Hop.may(Iq.Hop(nr), vs, u), K.and.l(Mz.Touches.may(nr, T0.Code.touches(Ma.Turn(), 0, 0, 0, vs, u)), Qr.Hop.may(Iq.Host(nr), vs, u), h), {==})

def vars.hop(+nr: Ck.Rule, +ch: Bool, +vs: List<&2, U32>, +u: Mm.Buffers, h: {Qr.Vars.may(Iq.Host(nr), ch, vs, u) == True{} : Bool}) -> {Qr.Vars.may(Iq.Hop(nr), ch, vs, u) == True{} : Bool}:
  yes.and.mid(Bool.not(Mk.Vars.mark(vs, u) && ch), Mk.Sure.of(u, Mk.Two.of(vs), Me.At(U32, vs, Ma.Pc(), 0)), Qr.Mem.may(Iq.Host(nr), vs, u), Qr.Mem.may(Iq.Hop(nr), vs, u), Qr.Owns(vs, u), h, g => mem.hop(nr, vs, u, g))

def run.pick(b: Bool, +asks: Bool, +m1: Bool, +m2: Bool, +cf: Bool, mm: {m1 == True{} : Bool} -> {m2 == True{} : Bool}, +h: {Bool.pick(Bool, b, asks, m1 && cf) == True{} : Bool}) -> {Bool.pick(Bool, b, asks, m2 && cf) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      K.and.i(m2, cf, mm(K.and.l(m1, cf, h)), K.and.r(m1, cf, h))

def rule.same(f: Maybe<&2, List<&2, U32>>, +nr: Ck.Rule, +n: U32) -> {Qr.Rule.has(Qr.Rule{f, nr, False{}}, n) == Qr.Rule.has(Qr.Rule{f, nr, True{}}, n) : Bool}:
  match f:
    case Some{_}:
      {==}
    case None{}:
      {==}

def low.same(x: Maybe<&2, U32>, +nr: Ck.Rule) -> {Qr.Low.has(Iq.Host(nr), x) == Qr.Low.has(Iq.Hop(nr), x) : Bool}:
  match x:
    case Some{+n}:
      rule.same(Iq.Forks(nr), nr, n)
    case None{}:
      {==}

def cfg.same(+nr: Ck.Rule, d: Md.Cfg) -> {Qr.Cfg.fine(Iq.Host(nr), d) == Qr.Cfg.fine(Iq.Hop(nr), d) : Bool}:
  match d:
    case Md.Cfg.on{+vs, +m, _, _}:
      Equal.cong(Bool, Bool, z => Bool.or(Bool.not(Qr.Is.fork(Me.Exp.eval(Qr.Forks(), 0, vs, m))), z), Qr.Low.has(Iq.Host(nr), Me.At(U32, vs, Ma.RL(), 0)), Qr.Low.has(Iq.Hop(nr), Me.At(U32, vs, Ma.RL(), 0)), low.same(Me.At(U32, vs, Ma.RL(), 0), nr))
    case Md.Cfg.end{_}:
      {==}
    case Md.Cfg.bad{}:
      {==}

def run.hop(run: Maybe<&2, U32>, +asks: Bool, +m1: Bool, +m2: Bool, +nr: Ck.Rule, +d: Md.Cfg, mm: {m1 == True{} : Bool} -> {m2 == True{} : Bool}, h: {Qr.Run.fine(run, asks, m1, Iq.Host(nr), d) == True{} : Bool}) -> {Qr.Run.fine(run, asks, m2, Iq.Hop(nr), d) == True{} : Bool}:
  match run:
    case None{}:
      {==}
    case Some{+x}:
      %cfg.same(nr, d) : {Bool.pick(Bool, U32.is_eq(x, 0), asks, m2 && _) == True{} : Bool}
      run.pick(U32.is_eq(x, 0), asks, m1, m2, Qr.Cfg.fine(Iq.Host(nr), d), mm, h)

def guard.hop(+nr: Ck.Rule, c: Md.Cfg, +d: Md.Cfg, +most: U32, h: {Qr.Guard(Iq.Host(nr), c, d, most) == True{} : Bool}) -> {Qr.Guard(Iq.Hop(nr), c, d, most) == True{} : Bool}:
  match c:
    case Md.Cfg.on{+vs, +m, _, +r}:
      run.hop(Me.At(U32, vs, 0, 0), Qr.Asks.fine(vs, m), Qr.Vars.may(Iq.Host(nr), Mk.Chosen(vs, m, r), Su.Full(Su.Short(vs, most), vs), Su.Turn.sees(Su.Full(Su.Short(vs, most), vs), m, r, most)),
        Qr.Vars.may(Iq.Hop(nr), Mk.Chosen(vs, m, r), Su.Full(Su.Short(vs, most), vs), Su.Turn.sees(Su.Full(Su.Short(vs, most), vs), m, r, most)), nr, d,
        g => vars.hop(nr, Mk.Chosen(vs, m, r), Su.Full(Su.Short(vs, most), vs), Su.Turn.sees(Su.Full(Su.Short(vs, most), vs), m, r, most), g), h)
    case Md.Cfg.end{_}:
      {==}
    case Md.Cfg.bad{}:
      {==}

def pick.mono(b: Bool, +x: Bool, +g1: Bool, +g2: Bool, mm: {g1 == True{} : Bool} -> {g2 == True{} : Bool}, h: {Bool.pick(Bool, b, x, g1) == True{} : Bool}) -> {Bool.pick(Bool, b, x, g2) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      mm(h)

def kept.hop(+nr: Ck.Rule, +c: Md.Cfg, +most: U32, h: {Kt.Step.kept(Iq.Host(nr), c, most) == True{} : Bool}) -> {Kt.Step.kept(Iq.Hop(nr), c, most) == True{} : Bool}:
  pick.mono(Mk.Cfg.mark(c), Mk.Mark.may(nr, c, Mk.Mark(c)), Qr.Guard(Iq.Host(nr), c, Su.Step(c, most), most), Qr.Guard(Iq.Hop(nr), c, Su.Step(c, most), most), g => guard.hop(nr, c, Su.Step(c, most), most, g), h)

def on.bad(c: Md.Cfg, h: {Tu.is_on(c) == True{} : Bool}) -> {Tu.is_bad(c) == False{} : Bool}:
  match c:
    case Md.Cfg.on{_, _, _, _}:
      {==}
    case Md.Cfg.end{+o}:
      K.ff({Tu.is_bad(Md.Cfg.end{o}) == False{} : Bool}, h)
    case Md.Cfg.bad{}:
      K.ff({Tu.is_bad(Md.Cfg.bad{}) == False{} : Bool}, h)

# a step that keeps the rule is the step of the model
def step.next(+nr: Ck.Rule, +p: Nat, +c: Md.Cfg, +most: U32, +k: {Kt.Step.kept(Iq.Hop(nr), c, most) == True{} : Bool}, r: {Tu.is_bad(Qr.Steps(Iq.Hop(nr), p, Mk.Step(c, most), most)) == False{} : Bool}) -> {Tu.is_bad(Qr.Steps(Iq.Hop(nr), 1n+p, c, most)) == False{} : Bool}:
  %Equal.sym(Md.Cfg, Qr.Step(Iq.Hop(nr), c, most), Su.Turn.if(Kt.Step.kept(Iq.Hop(nr), c, most), Mk.Step(c, most)), Kt.step.of(Iq.Hop(nr), c, most)) : {Tu.is_bad(Qr.Steps(Iq.Hop(nr), p, _, most)) == False{} : Bool}
  %Equal.sym(Bool, Kt.Step.kept(Iq.Hop(nr), c, most), True{}, k) : {Tu.is_bad(Qr.Steps(Iq.Hop(nr), p, Su.Turn.if(_, Mk.Step(c, most)), most)) == False{} : Bool}
  r

def bad.path(n: Nat, +ak: Mo.Asks, +nr: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg, h: Hm.Path(n, ak, nr, a, ev, nf, f0, b, us, st, oks, c)) -> {Tu.is_bad(Qr.Steps(Iq.Hop(nr), n, c, I.Env.most(ev))) == False{} : Bool}:
  match n h:
    case 0n h:
      on.bad(c, end.on(a, nr, ev, nf, f0, b, us, st, oks, c, h))
    case 1n+(+p) Inl{Tuple{Tuple{+kp, _}, +h1}}:
      step.next(nr, p, c, I.Env.most(ev), kept.hop(nr, c, I.Env.most(ev), kp), bad.path(p, ak, nr, a, ev, nf, f0, b, us, st, oks, Mk.Step(c, I.Env.most(ev)), h1))
    case 1n+(+p) Inr{Tuple{+q, Tuple{_, Tuple{+g, Tuple{+vs, Tuple{+t, Tuple{+oks2, Tuple{+b2, Tuple{Tuple{Tuple{_, Tuple{Tuple{_, +kh}, _}}, _}, +h1}}}}}}}}}:
      step.next(nr, p, c, I.Env.most(ev), kh, bad.path(p, ak, nr, a, ev, q, g, b2, vs, t, oks2, Mk.Step(c, I.Env.most(ev)), h1))

def lives.of(+ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +a: Wk.Aim, x: Ho.Spot, +b: Nt.Ins, +n: Nat, +c: Md.Cfg, +h: Hl.Path(ev, q, ak, a, x, b, n, c)) ->
  {Tu.is_bad(Qr.Steps(Iq.Hop(q), n, c, I.Env.most(ev))) == False{} : Bool} & Lives(n, c, I.Env.most(ev)):
  match x:
    case Ho.Spot{+nf, +f, +us, +st, +oks}:
      (bad.path(n, ak, q, a, ev, nf, f, b, us, st, oks, c, h), lives.path(n, ak, q, a, ev, nf, f, b, us, st, oks, c, h))

# LAW: Lives.law
def lives() -> Lives.law():
  +ev => +q => +ak => +a => +x => +b => +n => +c => +h => lives.of(ev, q, ak, a, x, b, n, c, h)

# LAW: Meet.law of ./lanes_hops_law.bend, with no premise
def meet.law() -> Hl.Meet.law():
  meet(lives())
