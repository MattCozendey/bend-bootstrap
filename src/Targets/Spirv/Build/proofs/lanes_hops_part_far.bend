# A way to the start of a function ends with a turn
# =================================================
#
# For Far.law of ./lanes_hops_law.bend. Its text has a gap: Path may go on behind the last jump, and then the last act may be no turn. Far.law here has one premise more, Ends of ./lanes_hops_ends_jump.bend, which each way can have (LEMMA front there).

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/ruled_ins_step.bend as Isq
import ../../Link/proofs/ruled_ins_turns.bend as Itq
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/more.bend as Mo
import ../../Model/shared/memory.bend as Mm
import ./lanes_follow.bend as F
import ./lanes_follow_cut.bend as Cu
import ./lanes_hops.bend as Ho
import ./lanes_hops_apart.bend as Ap
import ./lanes_hops_ends_jump.bend as Ej
import ./lanes_hops_law.bend as Hl
import ./lanes_hops_step.bend as Hq
import ./lanes_hops_walk.bend as Hw
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_ways.bend as Wy

def Far.law() -> Type:
  @+ev: I.Env -> @+q: Ck.Rule -> @+ak: Mo.Asks -> @+a: Wk.Aim -> @+x: Ho.Spot -> @+b: Nt.Ins -> @+n: Nat -> @+bs: Tr.Acts() -> @+c: Md.Cfg -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+d2: S.Cpu -> @+w: Mm.Buffers ->
    Hl.Joined(ev, q, ak, a, x, b, n, bs, c, d, v, d2, w) -> Hm.Ends(a, ev, q, n, c) -> Wy.Far(a, bs)

def zero.not(-G: Type, n: Nat, e: {0n == 1n+n : Nat}) -> G:
  K.ff(G, (%e : {Nat.is_eq(_, 0n) == True{} : Bool}; {==}))

def End(bs: Tr.Acts()) -> Data:
  {Tr.Ends.turn(bs) == True{} : Bool}

def end.up(bs: Tr.Acts(), h: End(bs)) -> End(Con{Tr.Act.turn{}, bs}):
  match bs:
    case Nil{}:
      K.ff(End(Con{Tr.Act.turn{}, Nil{}}), h)
    case Con{_, _}:
      h

# a last side that is a step of the model is a step
def some(ss: F.Sides(), s: F.Side, e: {F.Model.steps(Con{s, ss}) == 0n : Nat}, so: Cu.Solid(Con{s, ss})) -> Empty:
  match ss s:
    case +t F.Side.turn{}:
      zero.not(Empty, F.Model.steps(t), Equal.sym(Nat, 1n+F.Model.steps(t), 0n, e))
    case +t F.Side.bulk{_, _}:
      zero.not(Empty, F.Model.steps(t), Equal.sym(Nat, 1n+F.Model.steps(t), 0n, e))
    case +t F.Side.front{_, _}:
      zero.not(Empty, F.Model.steps(t), Equal.sym(Nat, 1n+F.Model.steps(t), 0n, e))
    case +t F.Side.end{}:
      zero.not(Empty, F.Model.steps(t), Equal.sym(Nat, 1n+F.Model.steps(t), 0n, e))
    case +t F.Side.ask{_, _}:
      zero.not(Empty, F.Model.steps(t), Equal.sym(Nat, 1n+F.Model.steps(t), 0n, e))
    case Nil{} F.Side.rest{_}:
      so
    case Con{+t, +u} F.Side.rest{_}:
      some(u, t, e, so)

def none(ss: F.Sides(), e: {F.Model.steps(ss) == 0n : Nat}, so: Cu.Solid(ss)) -> {ss == Nil{} : F.Sides()}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      Empty.absurd({Con{s, rest} == Nil{} : F.Sides()}, some(rest, s, e, so))

def solid.up(s: F.Side, ss: F.Sides(), +p: Nat, e: {F.Model.steps(ss) == 1n+p : Nat}, so: Cu.Solid(Con{s, ss})) -> Cu.Solid(ss):
  match s ss:
    case F.Side.turn{} +t:
      so
    case F.Side.bulk{_, _} +t:
      so
    case F.Side.front{_, _} +t:
      so
    case F.Side.end{} +t:
      so
    case F.Side.ask{_, _} +t:
      so
    case F.Side.rest{_} Nil{}:
      zero.not(Cu.Solid(Nil{}), p, e)
    case F.Side.rest{_} Con{_, _}:
      so

# LEMMA: the last step is a jump, so it is a turn
def last(ss: F.Sides(), +ev: I.Env, +nr: Ck.Rule, +how: Isq.How, +f: Nt.Fn, +waits: Bool, +la: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers, +p: Nat, +e: {F.Model.steps(ss) == 1n+p : Nat}, so: Cu.Solid(ss), par: F.Par(ss, Hq.Two(ev), I.Env.most(ev), waits, la, c, d, v, c2, d2, w),
  +i: Itq.Ins.at(how, nr, I.Env.at(ev, f), Mk.Steps(p, c, I.Env.most(ev))), ho: F.Hosted(F.Lane.acts(ss), waits, I.Env.most(ev), Hq.Two(ev), d, v)) -> End(F.Lane.acts(ss)):
  match ss p par ho:
    case Nil{} +p0 _ _:
      zero.not(End(Nil{}), p0, e)
    case Con{F.Side.turn{}, +rest} 0n _ _:
      %Equal.sym(F.Sides(), rest, Nil{}, none(rest, K.succ.inj(F.Model.steps(rest), 0n, e), so)) : End(Con{Tr.Act.turn{}, F.Lane.acts(_)})
      {==}
    case Con{F.Side.turn{}, +rest} 1n+(+j) Tuple{_, Tuple{+d1, Tuple{+u, Tuple{Tuple{Tuple{+t, _}, _}, +par1}}}} +ho1:
      end.up(F.Lane.acts(rest), last(rest, ev, nr, how, f, False{}, la, Mk.Step(c, I.Env.most(ev)), d1, u, c2, d2, w, j, K.succ.inj(F.Model.steps(rest), 1n+j, e), solid.up(F.Side.turn{}, rest, j, K.succ.inj(F.Model.steps(rest), 1n+j, e), so), par1, i, Hw.behind(F.Lane.acts(rest), waits, I.Env.most(ev), Hq.Two(ev), c, d, v, d1, u, t, ho1)))
    case Con{F.Side.bulk{+d1, +u}, +rest} 0n Tuple{+me, _} Tuple{+sy, _}:
      Empty.absurd(End(F.Lane.acts(Con{F.Side.bulk{d1, u}, rest})), Ap.at.start(how, nr, I.Env.at(ev, f), Hq.Two(ev), I.Env.most(ev), waits, d, v, d1, sy, c, i, me))
    case Con{F.Side.bulk{+d1, +u}, +rest} 1n+(+j) Tuple{_, Tuple{_, +par1}} Tuple{_, +ho1}:
      last(rest, ev, nr, how, f, False{}, la, Mk.Step(c, I.Env.most(ev)), d1, u, c2, d2, w, j, K.succ.inj(F.Model.steps(rest), 1n+j, e), solid.up(F.Side.bulk{d1, u}, rest, j, K.succ.inj(F.Model.steps(rest), 1n+j, e), so), par1, i, ho1)
    case Con{F.Side.front{+d1, +u}, +rest} 0n Tuple{+me, _} Tuple{+sy, _}:
      Empty.absurd(End(F.Lane.acts(Con{F.Side.front{d1, u}, rest})), Ap.at.start(how, nr, I.Env.at(ev, f), Hq.Two(ev), I.Env.most(ev), waits, d, v, d1, sy, c, i, me))
    case Con{F.Side.front{+d1, +u}, +rest} 1n+(+j) Tuple{_, Tuple{_, +par1}} Tuple{_, +ho1}:
      last(rest, ev, nr, how, f, False{}, la, Mk.Step(c, I.Env.most(ev)), d1, u, c2, d2, w, j, K.succ.inj(F.Model.steps(rest), 1n+j, e), solid.up(F.Side.front{d1, u}, rest, j, K.succ.inj(F.Model.steps(rest), 1n+j, e), so), par1, i, ho1)
    case Con{F.Side.end{}, +rest} 0n Tuple{_, Tuple{Tuple{+ov, _}, _}} _:
      Empty.absurd(End(F.Lane.acts(Con{F.Side.end{}, rest})), Ap.over(how, nr, I.Env.at(ev, f), c, 0, i, ov))
    case Con{F.Side.end{}, +rest} 1n+(+j) Tuple{_, Tuple{_, +par1}} +ho1:
      last(rest, ev, nr, how, f, waits, la, Mk.Step(c, I.Env.most(ev)), d, v, c2, d2, w, j, K.succ.inj(F.Model.steps(rest), 1n+j, e), solid.up(F.Side.end{}, rest, j, K.succ.inj(F.Model.steps(rest), 1n+j, e), so), par1, i, ho1)
    case Con{F.Side.ask{+u, +lots}, +rest} 0n Tuple{_, Tuple{Tuple{+ov, _}, _}} _:
      Empty.absurd(End(F.Lane.acts(Con{F.Side.ask{u, lots}, rest})), Ap.over(how, nr, I.Env.at(ev, f), c, 4, i, ov))
    case Con{F.Side.ask{+u, +lots}, +rest} 1n+(+j) Tuple{_, Tuple{Tuple{_, +v4}, Tuple{_, +par1}}} Tuple{+w1, Tuple{Tuple{+nx, _}, +ho1}}:
      last(rest, ev, nr, how, f, True{}, la, Mk.Step(c, I.Env.most(ev)), d, u, c2, d2, w, j, K.succ.inj(F.Model.steps(rest), 1n+j, e), solid.up(F.Side.ask{u, lots}, rest, j, K.succ.inj(F.Model.steps(rest), 1n+j, e), so), par1, i,
        (%Hw.waits.ask(w1, waits, v, u, v4, nx) : F.Hosted(F.Lane.acts(rest), _, I.Env.most(ev), Hq.Two(ev), d, u); ho1))
    case Con{F.Side.rest{+u}, +rest} +j Tuple{_, Tuple{+v0, Tuple{_, +par1}}} Tuple{+w1, Tuple{Tuple{+nx, _}, +ho1}}:
      +wr = {Hw.waits.rest(w1, waits, v, u, v0, nx) : Gc.And({waits == False{} : Bool}, {w1 == False{} : Bool})}
      last(rest, ev, nr, how, f, waits, la, c, d, u, c2, d2, w, j, e, solid.up(F.Side.rest{u}, rest, j, e, so), par1, i,
        (%Equal.trans(Bool, w1, False{}, waits, K.p2.snd({waits == False{} : Bool}, {w1 == False{} : Bool}, wr), Equal.sym(Bool, waits, False{}, K.p2.fst({waits == False{} : Bool}, {w1 == False{} : Bool}, wr))) : F.Hosted(F.Lane.acts(rest), _, I.Env.most(ev), Hq.Two(ev), d, u); ho1))

def long(bs: Tr.Acts(), h: End(bs)) -> Gc.Le(1n, List.length(&2, Tr.Act, bs)):
  match bs:
    case Nil{}:
      K.ff(Gc.Le(1n, 0n), h)
    case Con{_, +r}:
      K.le.both(0n, List.length(&2, Tr.Act, r), K.le.of_zero(List.length(&2, Tr.Act, r)))

def both(+bs: Tr.Acts(), +h: End(bs)) -> Gc.And(Gc.Le(1n, List.length(&2, Tr.Act, bs)), End(bs)):
  (long(bs, h), h)

def joined(+ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +a: Wk.Aim, +x: Ho.Spot, +b: Nt.Ins, +n: Nat, +bs: Tr.Acts(), +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, j: Hl.Joined(ev, q, ak, a, x, b, n, bs, c, d, v, d2, w), h: Hm.Jumped(ev, q, n, c)) -> End(bs):
  (+ss, (+la, ((+e1, +e2), (_, ((+so, +par), +ho))))) = j
  (+p, (+how, (+f, (+e3, +i)))) = h
  %e1 : End(_)
  last(ss, ev, q, how, f, False{}, la, c, d, v, Mk.Steps(n, c, I.Env.most(ev)), d2, w, p, Equal.trans(Nat, F.Model.steps(ss), n, 1n+p, e2, e3), so, par, i, (%Equal.sym(Tr.Acts(), F.Lane.acts(ss), bs, e1) : F.Hosted(_, False{}, I.Env.most(ev), Hq.Two(ev), d, v); ho))

def aimed(a: Wk.Aim, +ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +x: Ho.Spot, +b: Nt.Ins, +n: Nat, +bs: Tr.Acts(), +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, j: Hl.Joined(ev, q, ak, a, x, b, n, bs, c, d, v, d2, w), h: Hm.Ends(a, ev, q, n, c)) -> Wy.Far(a, bs):
  match a:
    case Wk.Aim.stop{+g}:
      both(bs, joined(ev, q, ak, Wk.Aim.stop{g}, x, b, n, bs, c, d, v, d2, w, j, h))
    case Wk.Aim.last{_, _}:
      Unit{}
    case Wk.Aim.trap{}:
      Unit{}

# LAW
def far() -> Far.law():
  +ev => +q => +ak => +a => +x => +b => +n => +bs => +c => +d => +v => +d2 => +w => j => h => aimed(a, ev, q, ak, x, b, n, bs, c, d, v, d2, w, j, h)
