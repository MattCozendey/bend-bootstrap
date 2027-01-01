# Said.law of ./lanes_hops_law.bend: what each step of the way says and touches
# ==============================================================================
#
# The walk is along the sides of both machines, with ./lanes_hops_says.bend at each step. An answer on the way comes to a lane that asks (Late), or the lane has made it already.

import Base
import ./lanes_hops_more.bend as Hm
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/run.bend as R
import ../../Machine/impl.bend as Ma
import ../../Shader/proofs/meaning.bend as Me
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/more.bend as Mo
import ../../Model/shared/memory.bend as Mm
import ./lanes_block.bend as Bl
import ./lanes_follow.bend as F
import ./lanes_follow_swells.bend as Sw
import ./lanes_hops.bend as Ho
import ./lanes_hops_law.bend as Hl
import ./lanes_hops_part_track.bend as Pt
import ./lanes_hops_says.bend as Ss
import ./lanes_hops_sides.bend as Sd
import ./lanes_hops_step.bend as Hq
import ./lanes_hops_walk.bend as Hw
import ./lanes_now.bend as N
import ./lanes_part_step.bend as Ps
import ./lanes_says.bend as Sy
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# LAW, open, STATE: no text says it. With Ready.at of ./lanes_hops_says.bend in More.at of ./lanes_hops_more.bend it is a part of each step of the path
def Ready.law() -> Type:
  @+n: Nat -> @+ev: I.Env -> @+q: Ck.Rule -> @+ak: Mo.Asks -> @+a: Wk.Aim -> @+x: Ho.Spot -> @+b: Nt.Ins -> @+c: Md.Cfg -> Hl.Path(ev, q, ak, a, x, b, n, c) -> Ss.All.ready(n, c, I.Env.most(ev))

# LAW: Ready.law. Ask.end of ../../Machine/proofs/host/more.bend says Asks.fine behind each turn, and More.at of ./lanes_hops_more.bend says Cells at each step
def ready.end(e: R.End(), +a: Mo.Asks, +vs: Tr.Vs(), +u: Mm.Buffers, h: {Mo.Ask.end(e, a, vs, u) == True{} : Bool}) -> {Ss.Fine.end(e) == True{} : Bool}:
  match e:
    case None{}:
      {==}
    case Some{Me.St{+ws, +m}}:
      K.and.r(Mo.Ask(a, vs, u, ws, T.Code.touches(Ma.Turn(), 0, 0, 0, vs, u)) && Mo.Made(ws, m), Qr.Asks.fine(ws, m), h)

def ready.at(+inside: Bool, +ak: Mo.Asks, c: Md.Cfg, +most: U32, h: Hm.More.at(inside, ak, c, most)) -> Ss.Ready.at(c, most):
  match c h:
    case Md.Cfg.on{_, _, _, _} Tuple{Inl{a}, Tuple{+ce, _}}:
      (Inl{a}, ce)
    case Md.Cfg.on{_, _, _, _} Tuple{Inr{Inl{a}}, Tuple{+ce, _}}:
      (Inr{Inl{a}}, ce)
    case Md.Cfg.on{+us, +m, +b, +r} Tuple{Inr{Inr{a}}, Tuple{+ce, _}}:
      (Inr{Inr{ready.end(R.Run(Ma.Turn(), 0, 0, F.Full(us, most), F.Sees(us, m, r, most)), ak, F.Full(us, most), F.Sees(us, m, r, most), Pt.more(inside, ak, F.Full(us, most), F.Sees(us, m, r, most), Pt.does(inside, ak, F.Full(us, most), F.Sees(us, m, r, most), most, a)))}}, ce)
    case Md.Cfg.bad{} _:
      Unit{}
    case Md.Cfg.end{_} _:
      Unit{}

def ready.path(n: Nat, +ak: Mo.Asks, +nr: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg, h: Hm.Path(n, ak, nr, a, ev, nf, f0, b, us, st, oks, c)) -> Ss.All.ready(n, c, I.Env.most(ev)):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+m) Inl{Tuple{Tuple{_, +mo}, +h1}}:
      (ready.at(True{}, ak, c, I.Env.most(ev), mo), ready.path(m, ak, nr, a, ev, nf, f0, b, us, st, oks, Mk.Step(c, I.Env.most(ev)), h1))
    case 1n+(+m) Inr{Tuple{+p, Tuple{_, Tuple{+g, Tuple{+vs, Tuple{+t, Tuple{+oks2, Tuple{+b2, Tuple{Tuple{_, +mo}, +h1}}}}}}}}}:
      (ready.at(False{}, ak, c, I.Env.most(ev), mo), ready.path(m, ak, nr, a, ev, p, g, b2, vs, t, oks2, Mk.Step(c, I.Env.most(ev)), h1))

def ready.spot(+n: Nat, +ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +a: Wk.Aim, x: Ho.Spot, +b: Nt.Ins, +c: Md.Cfg, h: Hl.Path(ev, q, ak, a, x, b, n, c)) -> Ss.All.ready(n, c, I.Env.most(ev)):
  match x:
    case Ho.Spot{+nf, +f, +us, +st, +oks}:
      ready.path(n, ak, q, a, ev, nf, f, b, us, st, oks, c, h)

def ready() -> Ready.law():
  +n => +ev => +q => +ak => +a => +x => +b => +c => h => ready.spot(n, ev, q, ak, a, x, b, c, h)

# What comes next
# ---------------

def turn.zero(+two: Nat, +most: U32, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, t: F.Turn.both(two, most, c, d, v, d1, u)) -> S.Control.is(v, 0, 0):
  (_, (_, (_, (_, (_, (_, (_, (_, ((_, ((z, _), _)), _))))))))) = t
  z

def next(ss: F.Sides(), +two: Nat, +most: U32, +waits: Bool, +la: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers, par: F.Par(ss, two, most, waits, la, c, d, v, c2, d2, w)) -> Ss.Next(Sy.Is.more(F.Lane.acts(ss)), v):
  match ss par:
    case Nil{} _:
      Inl{{==}}
    case Con{F.Side.turn{}, _} Tuple{_, Tuple{+d1, Tuple{+u, Tuple{Tuple{Tuple{+t, _}, _}, _}}}}:
      Inr{Inl{turn.zero(two, most, c, d, v, d1, u, t)}}
    case Con{F.Side.bulk{+d1, +u}, _} Tuple{_, Tuple{Tuple{+t, _}, _}}:
      Inr{Inl{Sd.bulk.zero(d, v, d1, u, two, Pt.bulk.step(two, most, c, d, v, d1, u, t))}}
    case Con{F.Side.front{+d1, +u}, _} Tuple{_, Tuple{Tuple{+t, _}, _}}:
      Inr{Inl{Sd.bulk.zero(d, v, d1, u, two, Pt.front.step(two, most, c, d, v, d1, u, t))}}
    case Con{F.Side.end{}, +rest} Tuple{_, Tuple{_, +par1}}:
      next(rest, two, most, waits, la, Mk.Step(c, most), d, v, c2, d2, w, par1)
    case Con{F.Side.ask{_, _}, _} Tuple{_, Tuple{Tuple{_, +h4}, _}}:
      Inr{Inr{h4}}
    case Con{F.Side.rest{_}, _} Tuple{_, Tuple{+h0, _}}:
      Inr{Inl{h0}}

# The answers of the host
# -----------------------

def late.moved(+as: Tr.Acts(), +n: Nat, +two: Nat, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +js: N.Halfs(), h: Hl.Late(as, n, two, d2, w), o: Tr.One(d1, u, gs, d2, w, js)) -> Hl.Late(as, n, two, d1, u):
  (+e, (+f, _)) = o
  %Equal.sym(S.Cpu, d1, d2, e) : Hl.Late(as, n, two, _, u)
  %Equal.sym(Mm.Buffers, u, w, f) : Hl.Late(as, n, two, d2, _)
  h

def late.by(+as: Tr.Acts(), +n: Nat, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, t: Hp.Ex(N.Halfs(), gs => Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs)), h: Hl.Late(Con{Tr.Act.turn{}, as}, n, two, d, v)) -> Hl.Late(as, Nat.sub(n, 1n), two, d1, u):
  (+gs, +s) = t
  (+d2, (+w, (+js, (+k, +r)))) = h
  late.moved(as, Nat.sub(n, 1n), two, d1, u, gs, d2, w, js, r, Tr.turn.one(two, d, v, d1, u, gs, d2, w, js, s, k))

# a lane that asks nothing gets memory on the steps that it has made only
def rested(old: Bool, +v: Mm.Buffers, +h0: S.Control.is(v, 0, 0), h: Bool.pick(Data, old, Unit, S.Control.is(v, 0, 4))) -> Bool.pick(Data, old, Unit, Sy.Asks(v)):
  match old:
    case True{}:
      Unit{}
    case False{}:
      Hw.four(Sy.Asks(v), v, h0, h)

def asked(old: Bool, +v: Mm.Buffers, +h4: S.Control.is(v, 0, 4)) -> Bool.pick(Data, old, Unit, Sy.Asks(v)):
  match old:
    case True{}:
      Unit{}
    case False{}:
      (4, (h4, {==}))

def served.five(+v: Mm.Buffers, +u: Mm.Buffers, +host: Bool, +most: U32, h: F.Puts(host, most, v, u)) -> S.Control.is(u, 5, 0):
  (_, (_, e)) = h
  e

def both(+waits: Bool, +b: Bool, h: Gc.And({waits == False{} : Bool}, {b == False{} : Bool})) -> {b == waits : Bool}:
  (+x, +y) = h
  Equal.trans(Bool, b, False{}, waits, y, Equal.sym(Bool, waits, False{}, x))

# The word 5 and the places behind a step
# ---------------------------------------

def said.five(+more: Bool, +waits: Bool, +q: Ck.Rule, +ps: Bl.Spots(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Ss.Said(more, waits, q, ps, two, d, v, d1, u)) -> S.Control.is(u, 5, 0):
  (_, (_, e)) = h
  e

def left.five(+ps: Bl.Spots(), +v: Mm.Buffers, +u: Mm.Buffers, h: Ss.Left(ps, v, u)) -> S.Control.is(u, 5, 0):
  (_, e) = h
  e

def left.places(+ps: Bl.Spots(), +v: Mm.Buffers, +u: Mm.Buffers, h: Ss.Left(ps, v, u)) -> Sy.Places.same(ps, v, u):
  (p, _) = h
  p

# One step more
# -------------

def on.turn(+as: Tr.Acts(), +old: Nat, +waits: Bool, +q: Ck.Rule, +ps: Bl.Spots(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, t: Hp.Ex(N.Halfs(), gs => Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs)), h: Ss.Said(Sy.Is.more(as), waits, q, ps, two, d, v, d1, u), r: Sy.Says(as, Nat.sub(old, 1n), False{}, q, ps, two, d1, u)) ->
  Sy.Says(Con{Tr.Act.turn{}, as}, old, waits, q, ps, two, d, v):
  (+gs, +s) = t
  (+a, (+p, _)) = h
  (d1, (u, (gs, (s, (a, (p, (False{}, ({==}, r))))))))

def on.cells(+as: Tr.Acts(), +old: Nat, +waits: Bool, +q: Ck.Rule, +ps: Bl.Spots(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +s: Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{}), +a: Sy.Step.cells(two, d, v), +p: Sy.Places.same(ps, v, u), r: Sy.Says(as, Nat.sub(old, 1n), False{}, q, ps, two, d1, u)) ->
  Sy.Says(Con{Tr.Act.bulk{d1, u}, as}, old, waits, q, ps, two, d, v):
  (d1, (u, (Nil{}, (s, (a, (p, (False{}, ({==}, r))))))))

# b: whether an answer waits behind it
def on.host(+as: Tr.Acts(), +old: Nat, +waits: Bool, +b: Bool, +q: Ck.Rule, +ps: Bl.Spots(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +pu: N.Break.puts(v, u, two), +a: Bool.pick(Data, Sy.Is.old(old), Unit, Sy.Asks(v)), +n: N.Break.next(waits, v, u, b), r: Sy.Says(as, Nat.sub(old, 1n), b, q, ps, two, d, u)) ->
  Sy.Says(Con{Tr.Act.host{u}, as}, old, waits, q, ps, two, d, v):
  (d, (u, (Nil{}, ((({==}, ({==}, {==})), pu), (a, (Ps.places(ps, v, u, Ps.longer(v, u, two, pu)), (b, (n, r))))))))

# The walk
# --------

def walk(ss: F.Sides(), +nr: Ck.Rule, +ps: Bl.Spots(), +old: Nat, +two: Nat, +most: U32, +waits: Bool, +la: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers, +f: Ss.Small(two), +o: Yes(Sy.Shut(ps, nr)), +v5: S.Control.is(v, 5, 0), ks: Pt.all(F.Model.steps(ss), nr, c, most), rs: Ss.All.ready(F.Model.steps(ss), c, most),
  lt: Hl.Late(F.Lane.acts(ss), old, two, d, v), ho: F.Hosted(F.Lane.acts(ss), waits, most, two, d, v), par: F.Par(ss, two, most, waits, la, c, d, v, c2, d2, w)) -> Sy.Says(F.Lane.acts(ss), old, waits, nr, ps, two, d, v):
  match ss ks rs lt ho par:
    case Nil{} _ _ _ _ _:
      Unit{}
    case Con{F.Side.turn{}, +rest} Tuple{+k, +ks1} Tuple{+rd, +rs1} +lt0 +ho0 Tuple{_, Tuple{+d1, Tuple{+u, Tuple{Tuple{Tuple{+t, +hd}, _}, +par1}}}}:
      +sa = {Ss.turn(nr, ps, Sy.Is.more(F.Lane.acts(rest)), two, most, waits, c, d, v, d1, u, f, v5, o, Sw.par.meets(rest, two, most, False{}, la, Mk.Step(c, most), d1, u, c2, d2, w, par1), rd, next(rest, two, most, False{}, la, Mk.Step(c, most), d1, u, c2, d2, w, par1), hd, k, t) : Ss.Said(Sy.Is.more(F.Lane.acts(rest)), waits, nr, ps, two, d, v, d1, u)}
      +ts = {Hw.turned(two, most, c, d, v, d1, u, t) : Hp.Ex(N.Halfs(), gs => Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs))}
      on.turn(F.Lane.acts(rest), old, waits, nr, ps, two, d, v, d1, u, ts, sa,
        walk(rest, nr, ps, Nat.sub(old, 1n), two, most, False{}, la, Mk.Step(c, most), d1, u, c2, d2, w, f, o, said.five(Sy.Is.more(F.Lane.acts(rest)), waits, nr, ps, two, d, v, d1, u, sa), ks1, rs1, late.by(F.Lane.acts(rest), old, two, d, v, d1, u, ts, lt0), Hw.behind(F.Lane.acts(rest), waits, most, two, c, d, v, d1, u, t, ho0), par1))
    case Con{F.Side.bulk{+d1, +u}, +rest} Tuple{+k, +ks1} Tuple{+rd, +rs1} +lt1 Tuple{+st, +ho1} Tuple{+m0, Tuple{Tuple{+t, _}, +par1}}:
      +le = {Ss.bulk(nr, ps, two, most, waits, c, d, v, d1, u, v5, o, m0, Sw.par.meets(rest, two, most, False{}, la, Mk.Step(c, most), d1, u, c2, d2, w, par1), k, t) : Ss.Left(ps, v, u)}
      on.cells(F.Lane.acts(rest), old, waits, nr, ps, two, d, v, d1, u, Pt.bulk.step(two, most, c, d, v, d1, u, t), Ss.cells(two, most, waits, c, d, v, d1, f, rd, m0, st), left.places(ps, v, u, le),
        walk(rest, nr, ps, Nat.sub(old, 1n), two, most, False{}, la, Mk.Step(c, most), d1, u, c2, d2, w, f, o, left.five(ps, v, u, le), ks1, rs1, lt1, ho1, par1))
    case Con{F.Side.front{+d1, +u}, +rest} Tuple{_, +ks1} Tuple{+rd, +rs1} +lt1 Tuple{+st, +ho1} Tuple{+m0, Tuple{Tuple{+t, _}, +par1}}:
      +le = {Ss.front(ps, two, most, c, d, v, d1, u, v5, t) : Ss.Left(ps, v, u)}
      on.cells(F.Lane.acts(rest), old, waits, nr, ps, two, d, v, d1, u, Pt.front.step(two, most, c, d, v, d1, u, t), Ss.cells(two, most, waits, c, d, v, d1, f, rd, m0, st), left.places(ps, v, u, le),
        walk(rest, nr, ps, Nat.sub(old, 1n), two, most, False{}, la, Mk.Step(c, most), d1, u, c2, d2, w, f, o, left.five(ps, v, u, le), ks1, rs1, lt1, ho1, par1))
    case Con{F.Side.end{}, +rest} Tuple{_, +ks1} Tuple{_, +rs1} +lt1 +ho1 Tuple{_, Tuple{_, +par1}}:
      walk(rest, nr, ps, old, two, most, waits, la, Mk.Step(c, most), d, v, c2, d2, w, f, o, v5, ks1, rs1, lt1, ho1, par1)
    case Con{F.Side.ask{+u, _}, +rest} Tuple{_, +ks1} Tuple{_, +rs1} Tuple{_, +lt1} Tuple{+b, Tuple{Tuple{+bn, +pt}, +ho1}} Tuple{_, Tuple{Tuple{_, +h4}, Tuple{Tuple{Tuple{+bp, _}, _}, +par1}}}:
      +e = {Hw.waits.ask(b, waits, v, u, h4, bn) : {b == True{} : Bool}}
      on.host(F.Lane.acts(rest), old, waits, True{}, nr, ps, two, d, v, u, bp, asked(Sy.Is.old(old), v, h4), (%e : N.Break.next(waits, v, u, _); bn),
        walk(rest, nr, ps, Nat.sub(old, 1n), two, most, True{}, la, Mk.Step(c, most), d, u, c2, d2, w, f, o, served.five(v, u, Md.Has.host(most), most, pt), ks1, rs1, lt1, (%e : F.Hosted(F.Lane.acts(rest), _, most, two, d, u); ho1), par1))
    case Con{F.Side.rest{+u}, +rest} +ks1 +rs1 Tuple{+lh, +lt1} Tuple{+b, Tuple{Tuple{+bn, +pt}, +ho1}} Tuple{_, Tuple{+h0, Tuple{+bp, +par1}}}:
      +e = {both(waits, b, Hw.waits.rest(b, waits, v, u, h0, bn)) : {b == waits : Bool}}
      on.host(F.Lane.acts(rest), old, waits, waits, nr, ps, two, d, v, u, bp, rested(Sy.Is.old(old), v, h0, lh), (%e : N.Break.next(waits, v, u, _); bn),
        walk(rest, nr, ps, Nat.sub(old, 1n), two, most, waits, la, c, d, u, c2, d2, w, f, o, served.five(v, u, Md.Has.host(most), most, pt), ks1, rs1, lt1, (%e : F.Hosted(F.Lane.acts(rest), _, most, two, d, u); ho1), par1))

def joined(+ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +a: Wk.Aim, +x: Ho.Spot, +b: Nt.Ins, +n: Nat, +bs: Tr.Acts(), +old: Nat, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +o: Yes(Sy.Shut(ps, q)), lt: Hl.Late(bs, old, Hq.Two(ev), d, v), j: Hl.Joined(ev, q, ak, a, x, b, n, bs, c, d, v, d2, w), ready: Ready.law(), i: Hq.Inv(ev, False{}, v, c)) -> Sy.Says(bs, old, False{}, q, ps, Hq.Two(ev), d, v):
  (+ss, (+la, ((+e1, +e2), (+pa, ((_, +par), +ho))))) = j
  (((_, +f), (+v5, _)), _) = i
  +e0 = {Equal.sym(Tr.Acts(), F.Lane.acts(ss), bs, e1) : {bs == F.Lane.acts(ss) : Tr.Acts()}}
  %e1 : Sy.Says(_, old, False{}, q, ps, Hq.Two(ev), d, v)
  walk(ss, q, ps, old, Hq.Two(ev), I.Env.most(ev), False{}, la, c, d, v, Mk.Steps(n, c, I.Env.most(ev)), d2, w, f, o, v5, (%Equal.sym(Nat, F.Model.steps(ss), n, e2) : Pt.all(_, q, c, I.Env.most(ev)); Pt.spot(ev, q, ak, a, x, b, n, c, pa)),
    (%Equal.sym(Nat, F.Model.steps(ss), n, e2) : Ss.All.ready(_, c, I.Env.most(ev)); ready(n)(ev)(q)(ak)(a)(x)(b)(c)(pa)), (%e0 : Hl.Late(_, old, Hq.Two(ev), d, v); lt), (%e0 : F.Hosted(_, False{}, I.Env.most(ev), Hq.Two(ev), d, v); ho), par)

# LAW
def said(ready: Ready.law()) -> Hl.Said.law():
  +ev => +q => +ak => +ps => +a => +x => +b => +n => +bs => +as => +c => +d => +v => +d2 => +w => +o => _ => lt => j => i => joined(ev, q, ak, ps, a, x, b, n, bs, List.length(&2, Tr.Act, as), c, d, v, d2, w, o, lt, j, ready, i)
