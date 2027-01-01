# The joined walk: the way of the lane is hop by hop that of Native
# ================================================================
#
# For Ways.hops.law of ./lanes_hops.bend. Two walks of the model go over the same steps:
#
#   Path   of ./lanes_hops_more.bend: each step is inside the function, or the jump to the next function of Native
#   Par    of ./lanes_follow.bend: each step is one of the lane, or a step at the end of a dispatch or with an answer
#
# LEMMA walk: where both start at the same machine, the acts of the lane are Hops, and it comes where the aim says. The steps are in ./lanes_hops_step.bend (the turn) and ./lanes_hops_sides.bend (the others); ./lanes_hops_apart.bend shows that a jump of Native is a turn of the lane.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hoc
import ../../../../Compiler/Native/proofs/tagged_hop.bend as Tg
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
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_follow.bend as F
import ./lanes_follow_swells.bend as Sw
import ./lanes_hops.bend as Ho
import ./lanes_hops_apart.bend as Ap
import ./lanes_hops_arrive.bend as Ha
import ./lanes_hops_begin.bend as Hb
import ./lanes_hops_ends.bend as He
import ./lanes_hops_fine.bend as Fi
import ./lanes_hops_more.bend as Hm
import ./lanes_hops_sides.bend as Sd
import ./lanes_hops_step.bend as Hq
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_ways.bend as Wy

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# What is shown
# -------------

def Goal(+as: Tr.Acts(), +a: Wk.Aim, +nr: Ck.Rule, +ak: Mo.Asks, +ev: I.Env, +x: Ho.Spot, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Data:
  Gc.And(Ho.Hops(as, a, nr, ak, ev, Hq.Two(ev), x, d, v), Wy.Meets(a, ev, Hq.Two(ev), d2, w))

# The end
# -------

# the run of the gotos ends as the run does
def bare(+nr: Ck.Rule, +a: Wk.Aim, +p: Nat, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +ev: I.Env, +oks: List<&2, Bool>, h: Wr.To(nr, a, Tg.Plain(Hr.TagRun(nr, p, b, us, st, ev, oks)), I.Env.fs(ev))) -> Wr.To(nr, a, Hr.HopRun(nr, p, b, us, st, ev, oks), I.Env.fs(ev)):
  Wr.To.cong(nr, a, I.Env.fs(ev), Tg.Plain(Hr.TagRun(nr, p, b, us, st, ev, oks)), Hr.HopRun(nr, p, b, us, st, ev, oks), Equal.sym(Nt.Res, Hr.HopRun(nr, p, b, us, st, ev, oks), Tg.Plain(Hr.TagRun(nr, p, b, us, st, ev, oks)), Tg.plain(nr, p, b, us, I.St.nt(st, ev, oks), I.Env.fs(ev))), h)

# where the run falls, the lane says the trap
def Falls.law() -> Type:
  @+ev: I.Env -> @+nr: Ck.Rule -> @+waits: Bool -> @+c: Md.Cfg -> @+d: S.Cpu -> @+v: Mm.Buffers -> F.Meets(Hq.Two(ev), I.Env.most(ev), waits, c, d, v) -> Hq.Inv(ev, waits, v, c) -> Itq.Falls(nr, ev, c) -> S.Control.is(v, 0, 6)

def last.at(+ev: I.Env, +w: Nt.Wd, s: Nt.State, +d: S.Cpu, +v: Mm.Buffers, h: Wy.Returns(ev, Itq.St.of(s), w, d, v)) -> Wy.Meets(Wk.Aim.last{w, s}, ev, Hq.Two(ev), d, v):
  match s:
    case Nt.State{_, _, _, _, _}:
      h

def stop.at(+ev: I.Env, +nf: Nat, +f0: Nt.Fn, +us: List<&2, Nt.Wd>, st: I.St, +oks: List<&2, Bool>, +d: S.Cpu, +v: Mm.Buffers, h: Wy.Begins(ev, st, f0, us, d, v)) -> Wy.Meets(Wk.Aim.stop{P.Stop{nf, f0, us, I.St.nt(st, ev, oks)}}, ev, Hq.Two(ev), d, v):
  match st:
    case I.St{_, _, _}:
      h

def done(a: Wk.Aim, +ev: I.Env, +nr: Ck.Rule, +ak: Mo.Asks, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +hm: {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, +waits: Bool, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers,
  +hc: {Wr.Code(nr, f0, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>}, h: Itq.End(nr, a, ev, nf, f0, b, us, st, oks, c), +me: F.Meets(Hq.Two(ev), I.Env.most(ev), waits, c, d, v), inv: Hq.Inv(ev, waits, v, c), falls: Falls.law()) -> Goal(Nil{}, a, nr, ak, ev, Ho.Spot{nf, f0, us, st, oks}, d, v, d, v):
  match a h inv:
    case Wk.Aim.stop{+g} Tuple{+e, +s} Tuple{+cl, Tuple{+kn, _}}:
      (e, (%e : Wy.Meets(Wk.Aim.stop{_}, ev, Hq.Two(ev), d, v);
        stop.at(ev, nf, f0, us, st, oks, d, v, Ha.arrives(ev, st, f0, us, nr, b, c, d, v, waits, ep, hm, hc, s, cl, me, kn))))
    case Wk.Aim.last{+w, +s} Tuple{+t, +l} Tuple{+cl, Tuple{+kn, _}}:
      ((b, (hc, bare(nr, Wk.Aim.last{w, s}, nf, b, us, st, ev, oks, t))), last.at(ev, w, s, d, v, He.returns(nr, ev, w, s, c, d, v, waits, ep, hm, l, cl, me, kn)))
    case Wk.Aim.trap{} Tuple{+t, +l} +i:
      ((b, (hc, bare(nr, Wk.Aim.trap{}, nf, b, us, st, ev, oks, t))), falls(ev)(nr)(waits)(c)(d)(v)(me)(i)(l))

# A turn
# ------

def moved(+as: Tr.Acts(), +most: U32, +two: Nat, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +js: N.Halfs(), h: F.Hosted(as, False{}, most, two, d2, w), o: Tr.One(d1, u, gs, d2, w, js)) -> F.Hosted(as, False{}, most, two, d1, u):
  (+e, (+f, _)) = o
  %Equal.sym(S.Cpu, d1, d2, e) : F.Hosted(as, False{}, most, two, _, u)
  %Equal.sym(Mm.Buffers, u, w, f) : F.Hosted(as, False{}, most, two, d2, _)
  h

def turned(+two: Nat, +most: U32, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, t: F.Turn.both(two, most, c, d, v, d1, u)) -> Hp.Ex(N.Halfs(), gs => Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs)):
  (+us, (_, (_, (_, (+ws, (_, (_, ((+f, +c1), ((_, +tv), _)))))))) ) = t
  (N.Turn.half(ws, u), (F.Full(us, most), (ws, (f, (tv, (c1, {==}))))))

def hosted.by(+as: Tr.Acts(), +most: U32, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, t: Hp.Ex(N.Halfs(), gs => Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs)), h: F.Hosted(Con{Tr.Act.turn{}, as}, False{}, most, two, d, v)) -> F.Hosted(as, False{}, most, two, d1, u):
  (+gs, +s) = t
  (+d2, (+w, (+js, (+k, +r)))) = h
  moved(as, most, two, d1, u, gs, d2, w, js, r, Tr.turn.one(two, d, v, d1, u, gs, d2, w, js, s, k))

# what the lane does behind a turn
def behind(+as: Tr.Acts(), +waits: Bool, +most: U32, +two: Nat, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +t: F.Turn.both(two, most, c, d, v, d1, u), h: F.Hosted(Con{Tr.Act.turn{}, as}, waits, most, two, d, v)) -> F.Hosted(as, False{}, most, two, d1, u):
  hosted.by(as, most, two, d, v, d1, u, turned(two, most, c, d, v, d1, u, t), h)

def bundle(+ev: I.Env, +waits: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +me: F.Meets(Hq.Two(ev), I.Env.most(ev), waits, c, d, v), +me1: F.Meets(Hq.Two(ev), I.Env.most(ev), False{}, Mk.Step(c, I.Env.most(ev)), d1, u), +hd: F.Heeds(waits, c), +sw: F.Swells(I.Env.most(ev), c, Mk.Step(c, I.Env.most(ev))),
  h: Hq.Inv(ev, waits, v, c)) -> Hq.Bundle(ev, waits, d, v, d1, u, c, Mk.Step(c, I.Env.most(ev))):
  (_, +ks) = h
  ((me, me1), ((hd, sw), ks))

# the turn inside the function
def in.of(+ev: I.Env, +nr: Ck.Rule, +ak: Mo.Asks, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +waits: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +t: F.Turn.both(Hq.Two(ev), I.Env.most(ev), c, d, v, d1, u), +bu: Hq.Bundle(ev, waits, d, v, d1, u, c, Mk.Step(c, I.Env.most(ev))),
  +k: Yes(Kt.Step.kept(Iq.Host(nr), c, I.Env.most(ev))), +mo: Hm.More.at(True{}, ak, c, I.Env.most(ev)), +me: F.Meets(Hq.Two(ev), I.Env.most(ev), waits, c, d, v), +ao: Yes(Ho.Alone(ak, Md.Has.host(I.Env.most(ev)))), h: Hq.Inv(ev, waits, v, c)) -> Gc.And(Ho.Inside(nr, ak, Hq.Two(ev), d, v, d1, u), Hq.Inv(ev, False{}, u, Mk.Step(c, I.Env.most(ev)))):
  (+cl, (_, +s)) = h
  Hq.turn.in(ev, nr, ak, waits, c, d, v, d1, u, mo, cl, me, ao, Hq.known(ev, ep, waits, Iq.Host(nr), c, d, v, d1, u, t, bu, s, cl, k))

# the turn that is the jump
def jump.of(+ev: I.Env, +nr: Ck.Rule, +ak: Mo.Asks, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +waits: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +how: Isq.How, +f0: Nt.Fn, +t: F.Turn.both(Hq.Two(ev), I.Env.most(ev), c, d, v, d1, u), +bu: Hq.Bundle(ev, waits, d, v, d1, u, c, Mk.Step(c, I.Env.most(ev))), +me: F.Meets(Hq.Two(ev), I.Env.most(ev), waits, c, d, v),
  +i: Itq.Ins.at(how, nr, I.Env.at(ev, f0), c), +k: Yes(Kt.Step.kept(Iq.Hop(nr), c, I.Env.most(ev))), +mo: Hm.More.at(False{}, ak, c, I.Env.most(ev)), +ao: Yes(Ho.Alone(ak, Md.Has.host(I.Env.most(ev)))), h: Hq.Inv(ev, waits, v, c)) -> Gc.And(Ho.Jump(how, nr, ak, I.Env.n(I.Env.at(ev, f0)), Hq.Two(ev), d, v, d1, u), Hq.Inv(ev, False{}, u, Mk.Step(c, I.Env.most(ev)))):
  (+cl, (_, +s)) = h
  Hq.turn.jump(ev, nr, ak, waits, c, d, v, d1, u, how, f0, s, cl, me, i, mo, ao, Hq.known(ev, ep, waits, Iq.Hop(nr), c, d, v, d1, u, t, bu, s, cl, k))

def begins(+ev: I.Env, +nr: Ck.Rule, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +hm: {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +g: Nt.Fn, +vs: List<&2, Nt.Wd>, +t: I.St, +b2: Nt.Ins, +hc: {Wr.Code(nr, g, vs, I.Env.fs(ev)) == Some{b2} : Maybe<&2, Nt.Ins>}, +s: Itq.At.start(nr, g, vs, ev, t, c), +me: F.Meets(Hq.Two(ev), I.Env.most(ev), False{}, c, d, v), h: Hq.Inv(ev, False{}, v, c)) -> Wy.Begins(ev, t, g, vs, d, v):
  (+cl, (+kn, _)) = h
  Ha.arrives(ev, t, g, vs, nr, b2, c, d, v, False{}, ep, hm, hc, s, cl, me, kn)

def gone(how: Isq.How, +p: Nat, +g: Nt.Fn, +vs: List<&2, Nt.Wd>, +t: I.St, +oks2: List<&2, Bool>, +ev: I.Env, +r: Nt.Res, +e: {r == Wr.Tail(how, p, g, vs, I.St.nt(t, ev, oks2)) : Nt.Res}, +f: Hr.Fits(how, g, vs)) -> Ho.Gone(how, Ho.Spot{p, g, vs, t, oks2}, ev, r):
  match how e f:
    case Isq.How.jump{+x, +some} e0 f0:
      (f0, e0)
    case Isq.How.goto{+x, +some} e0 f0:
      (f0, e0)

# The walk
# --------

def put.in(+as: Tr.Acts(), +a: Wk.Aim, +nr: Ck.Rule, +ak: Mo.Asks, +ev: I.Env, +x: Ho.Spot, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +i: Ho.Inside(nr, ak, Hq.Two(ev), d, v, d1, u), g: Goal(as, a, nr, ak, ev, x, d1, u, d2, w)) -> Goal(Con{Tr.Act.turn{}, as}, a, nr, ak, ev, x, d, v, d2, w):
  (+hs, +m) = g
  ((d1, (u, Inl{(i, hs)})), m)

def put.jump(+as: Tr.Acts(), +a: Wk.Aim, +nr: Ck.Rule, +ak: Mo.Asks, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +y: Ho.Spot, +how: Isq.How, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers,
  +hc: {Wr.Code(nr, f0, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>}, +go: Ho.Gone(how, y, ev, Hr.TagRun(nr, nf, b, us, st, ev, oks)), +j: Ho.Jump(how, nr, ak, I.Env.n(I.Env.at(ev, f0)), Hq.Two(ev), d, v, d1, u), +be: Ho.Spot.begins(y, ev, d1, u), g: Goal(as, a, nr, ak, ev, y, d1, u, d2, w)) ->
  Goal(Con{Tr.Act.turn{}, as}, a, nr, ak, ev, Ho.Spot{nf, f0, us, st, oks}, d, v, d2, w):
  (+hs, +m) = g
  ((d1, (u, Inr{(how, (y, (b, ((hc, go), ((j, be), hs)))))})), m)

def same(+a: Wk.Aim, +nr: Ck.Rule, +ak: Mo.Asks, +ev: I.Env, +x: Ho.Spot, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +e: {d2 == d : S.Cpu}, +f: {w == v : Mm.Buffers}, g: Goal(Nil{}, a, nr, ak, ev, x, d, v, d, v)) -> Goal(Nil{}, a, nr, ak, ev, x, d, v, d2, w):
  %Equal.sym(S.Cpu, d2, d, e) : Goal(Nil{}, a, nr, ak, ev, x, d, v, _, w)
  %Equal.sym(Mm.Buffers, w, v, f) : Goal(Nil{}, a, nr, ak, ev, x, d, v, d, _)
  g

def four(-G: Type, +v: Mm.Buffers, +h0: S.Control.is(v, 0, 0), h4: S.Control.is(v, 0, 4)) -> G:
  K.ff(G, (%K.some.inj(U32, 4, 0, Equal.trans(Maybe<&2, U32>, Some{4}, Me.Read(v, 0, 0), Some{0}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, 0), Some{4}, h4), h0)) : {U32.is_eq(_, 4) == True{} : Bool}; {==}))

# the host answers a request: the program reads it next
def waits.ask(+b: Bool, +waits: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +h4: S.Control.is(v, 0, 4), n: N.Break.next(waits, v, u, b)) -> {b == True{} : Bool}:
  match n:
    case Inl{Tuple{_, +e}}:
      e
    case Inr{Tuple{Tuple{+h0, _}, _}}:
      four({b == True{} : Bool}, v, h0, h4)

# the host gives pages: no answer waited, and none waits behind it
def waits.rest(+b: Bool, +waits: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +h0: S.Control.is(v, 0, 0), n: N.Break.next(waits, v, u, b)) -> Gc.And({waits == False{} : Bool}, {b == False{} : Bool}):
  match n:
    case Inl{Tuple{+h4, _}}:
      four(Gc.And({waits == False{} : Bool}, {b == False{} : Bool}), v, h0, h4)
    case Inr{Tuple{_, +e}}:
      e

# LEMMA
def walk(ss: F.Sides(), +a: Wk.Aim, +ev: I.Env, +nr: Ck.Rule, +ak: Mo.Asks, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +hm: {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, falls: Falls.law(), +ao: Yes(Ho.Alone(ak, Md.Has.host(I.Env.most(ev)))), +last: Bool, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers, +waits: Bool, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +hc: {Wr.Code(nr, f0, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>},
  hp: Hm.Path(F.Model.steps(ss), ak, nr, a, ev, nf, f0, b, us, st, oks, c), par: F.Par(ss, Hq.Two(ev), I.Env.most(ev), waits, last, c, d, v, c2, d2, w), ho: F.Hosted(F.Lane.acts(ss), waits, I.Env.most(ev), Hq.Two(ev), d, v), +inv: Hq.Inv(ev, waits, v, c)) -> Goal(F.Lane.acts(ss), a, nr, ak, ev, Ho.Spot{nf, f0, us, st, oks}, d, v, d2, w):
  match ss hp par ho:
    case Nil{} +h Tuple{+me, Tuple{_, Tuple{_, Tuple{+e, +f}}}} _:
      same(a, nr, ak, ev, Ho.Spot{nf, f0, us, st, oks}, d, v, d2, w, e, f, done(a, ev, nr, ak, ep, hm, waits, nf, f0, b, us, st, oks, c, d, v, hc, h, me, inv, falls))
    case Con{F.Side.turn{}, +rest} Inl{Tuple{Tuple{+k, +mo}, +hp1}} Tuple{+me, Tuple{+d1, Tuple{+u, Tuple{Tuple{Tuple{+t, +hd}, +sw}, +par1}}}} +ho1:
      +c1 = {Mk.Step(c, I.Env.most(ev)) : Md.Cfg}
      +me1 = {Sw.par.meets(rest, Hq.Two(ev), I.Env.most(ev), False{}, last, c1, d1, u, c2, d2, w, par1) : F.Meets(Hq.Two(ev), I.Env.most(ev), False{}, c1, d1, u)}
      +r = {in.of(ev, nr, ak, ep, waits, c, d, v, d1, u, t, bundle(ev, waits, c, d, v, d1, u, me, me1, hd, sw, inv), k, mo, me, ao, inv) : Gc.And(Ho.Inside(nr, ak, Hq.Two(ev), d, v, d1, u), Hq.Inv(ev, False{}, u, c1))}
      put.in(F.Lane.acts(rest), a, nr, ak, ev, Ho.Spot{nf, f0, us, st, oks}, d, v, d1, u, d2, w, K.p2.fst(Ho.Inside(nr, ak, Hq.Two(ev), d, v, d1, u), Hq.Inv(ev, False{}, u, c1), r),
        walk(rest, a, ev, nr, ak, ep, hm, falls, ao, last, c2, d2, w, False{}, nf, f0, b, us, st, oks, c1, d1, u, hc, hp1, par1, behind(F.Lane.acts(rest), waits, I.Env.most(ev), Hq.Two(ev), c, d, v, d1, u, t, ho1), K.p2.snd(Ho.Inside(nr, ak, Hq.Two(ev), d, v, d1, u), Hq.Inv(ev, False{}, u, c1), r)))
    case Con{F.Side.turn{}, +rest} Inr{Tuple{+p, Tuple{+how, Tuple{+g, Tuple{+vs, Tuple{+t2, Tuple{+oks2, Tuple{+b2, Tuple{Tuple{Tuple{Tuple{_, Tuple{+et, +fi}}, Tuple{Tuple{+i, +k}, Tuple{+si, +hc2}}}, +mo}, +hp1}}}}}}}}} Tuple{+me, Tuple{+d1, Tuple{+u, Tuple{Tuple{Tuple{+t, +hd}, +sw}, +par1}}}} +ho1:
      +c1 = {Mk.Step(c, I.Env.most(ev)) : Md.Cfg}
      +me1 = {Sw.par.meets(rest, Hq.Two(ev), I.Env.most(ev), False{}, last, c1, d1, u, c2, d2, w, par1) : F.Meets(Hq.Two(ev), I.Env.most(ev), False{}, c1, d1, u)}
      +r = {jump.of(ev, nr, ak, ep, waits, c, d, v, d1, u, how, f0, t, bundle(ev, waits, c, d, v, d1, u, me, me1, hd, sw, inv), me, i, k, mo, ao, inv) : Gc.And(Ho.Jump(how, nr, ak, I.Env.n(I.Env.at(ev, f0)), Hq.Two(ev), d, v, d1, u), Hq.Inv(ev, False{}, u, c1))}
      +inv1 = {K.p2.snd(Ho.Jump(how, nr, ak, I.Env.n(I.Env.at(ev, f0)), Hq.Two(ev), d, v, d1, u), Hq.Inv(ev, False{}, u, c1), r) : Hq.Inv(ev, False{}, u, c1)}
      put.jump(F.Lane.acts(rest), a, nr, ak, ev, nf, f0, b, us, st, oks, Ho.Spot{p, g, vs, t2, oks2}, how, d, v, d1, u, d2, w, hc, gone(how, p, g, vs, t2, oks2, ev, Hr.TagRun(nr, nf, b, us, st, ev, oks), et, fi),
        K.p2.fst(Ho.Jump(how, nr, ak, I.Env.n(I.Env.at(ev, f0)), Hq.Two(ev), d, v, d1, u), Hq.Inv(ev, False{}, u, c1), r), begins(ev, nr, ep, hm, c1, d1, u, g, vs, t2, b2, hc2, si, me1, inv1),
        walk(rest, a, ev, nr, ak, ep, hm, falls, ao, last, c2, d2, w, False{}, p, g, b2, vs, t2, oks2, c1, d1, u, hc2, hp1, par1, behind(F.Lane.acts(rest), waits, I.Env.most(ev), Hq.Two(ev), c, d, v, d1, u, t, ho1), inv1))
    case Con{F.Side.bulk{+d1, +u}, +rest} Inl{Tuple{Tuple{+k, _}, +hp1}} Tuple{+me, Tuple{Tuple{+t, +sw}, +par1}} Tuple{_, +ho1}:
      +c1 = {Mk.Step(c, I.Env.most(ev)) : Md.Cfg}
      walk(rest, a, ev, nr, ak, ep, hm, falls, ao, last, c2, d2, w, False{}, nf, f0, b, us, st, oks, c1, d1, u, hc, hp1, par1, ho1, Sd.bulk(ev, Iq.Host(nr), waits, c, d, v, d1, u, t, sw, Sw.par.meets(rest, Hq.Two(ev), I.Env.most(ev), False{}, last, c1, d1, u, c2, d2, w, par1), k, inv))
    case Con{F.Side.bulk{+d1, +u}, +rest} Inr{Tuple{+p, Tuple{+how, Tuple{+g, Tuple{+vs, Tuple{+t2, Tuple{+oks2, Tuple{+b2, Tuple{Tuple{Tuple{_, Tuple{Tuple{+i, _}, _}}, _}, _}}}}}}}}} Tuple{+me, _} Tuple{+sy, _}:
      Empty.absurd(Goal(F.Lane.acts(Con{F.Side.bulk{d1, u}, rest}), a, nr, ak, ev, Ho.Spot{nf, f0, us, st, oks}, d, v, d2, w), Ap.at.start(how, nr, I.Env.at(ev, f0), Hq.Two(ev), I.Env.most(ev), waits, d, v, d1, sy, c, i, me))
    case Con{F.Side.front{+d1, +u}, +rest} Inl{Tuple{_, +hp1}} Tuple{+me, Tuple{Tuple{+t, +sw}, +par1}} Tuple{_, +ho1}:
      +c1 = {Mk.Step(c, I.Env.most(ev)) : Md.Cfg}
      walk(rest, a, ev, nr, ak, ep, hm, falls, ao, last, c2, d2, w, False{}, nf, f0, b, us, st, oks, c1, d1, u, hc, hp1, par1, ho1, Sd.front(ev, waits, c, d, v, d1, u, t, sw, Sw.par.meets(rest, Hq.Two(ev), I.Env.most(ev), False{}, last, c1, d1, u, c2, d2, w, par1), inv))
    case Con{F.Side.front{+d1, +u}, +rest} Inr{Tuple{+p, Tuple{+how, Tuple{+g, Tuple{+vs, Tuple{+t2, Tuple{+oks2, Tuple{+b2, Tuple{Tuple{Tuple{_, Tuple{Tuple{+i, _}, _}}, _}, _}}}}}}}}} Tuple{+me, _} Tuple{+sy, _}:
      Empty.absurd(Goal(F.Lane.acts(Con{F.Side.front{d1, u}, rest}), a, nr, ak, ev, Ho.Spot{nf, f0, us, st, oks}, d, v, d2, w), Ap.at.start(how, nr, I.Env.at(ev, f0), Hq.Two(ev), I.Env.most(ev), waits, d, v, d1, sy, c, i, me))
    case Con{F.Side.end{}, +rest} Inl{Tuple{_, +hp1}} Tuple{+me, Tuple{Tuple{+ov, Tuple{+wf, +sw}}, +par1}} +ho1:
      +c1 = {Mk.Step(c, I.Env.most(ev)) : Md.Cfg}
      walk(rest, a, ev, nr, ak, ep, hm, falls, ao, last, c2, d2, w, waits, nf, f0, b, us, st, oks, c1, d, v, hc, hp1, par1, ho1, (%Equal.sym(Bool, waits, False{}, wf) : Hq.Inv(ev, _, v, c1); Sd.end(ev, waits, c, d, v, ov, me, sw, Sw.par.meets(rest, Hq.Two(ev), I.Env.most(ev), waits, last, c1, d, v, c2, d2, w, par1), inv)))
    case Con{F.Side.end{}, +rest} Inr{Tuple{+p, Tuple{+how, Tuple{+g, Tuple{+vs, Tuple{+t2, Tuple{+oks2, Tuple{+b2, Tuple{Tuple{Tuple{_, Tuple{Tuple{+i, _}, _}}, _}, _}}}}}}}}} Tuple{_, Tuple{Tuple{+ov, _}, _}} _:
      Empty.absurd(Goal(F.Lane.acts(Con{F.Side.end{}, rest}), a, nr, ak, ev, Ho.Spot{nf, f0, us, st, oks}, d, v, d2, w), Ap.over(how, nr, I.Env.at(ev, f0), c, 0, i, ov))
    case Con{F.Side.ask{+u, +lots}, +rest} Inl{Tuple{_, +hp1}} Tuple{+me, Tuple{Tuple{_, +v4}, Tuple{Tuple{Tuple{+bp, Tuple{_, +fe}}, +sw}, +par1}}} Tuple{+w1, Tuple{Tuple{+nx, +pu}, +ho1}}:
      +c1 = {Mk.Step(c, I.Env.most(ev)) : Md.Cfg}
      walk(rest, a, ev, nr, ak, ep, hm, falls, ao, last, c2, d2, w, True{}, nf, f0, b, us, st, oks, c1, d, u, hc, hp1, par1, (%waits.ask(w1, waits, v, u, v4, nx) : F.Hosted(F.Lane.acts(rest), _, I.Env.most(ev), Hq.Two(ev), d, u); ho1),
        Sd.ask(ev, waits, c, d, v, u, bp, pu, fe, sw, Sw.par.meets(rest, Hq.Two(ev), I.Env.most(ev), True{}, last, c1, d, u, c2, d2, w, par1), inv))
    case Con{F.Side.ask{+u, +lots}, +rest} Inr{Tuple{+p, Tuple{+how, Tuple{+g, Tuple{+vs, Tuple{+t2, Tuple{+oks2, Tuple{+b2, Tuple{Tuple{Tuple{_, Tuple{Tuple{+i, _}, _}}, _}, _}}}}}}}}} Tuple{_, Tuple{Tuple{+ov, _}, _}} _:
      Empty.absurd(Goal(F.Lane.acts(Con{F.Side.ask{u, lots}, rest}), a, nr, ak, ev, Ho.Spot{nf, f0, us, st, oks}, d, v, d2, w), Ap.over(how, nr, I.Env.at(ev, f0), c, 4, i, ov))
    case Con{F.Side.rest{+u}, +rest} +hp1 Tuple{_, Tuple{+v0, Tuple{+bp, +par1}}} Tuple{+w1, Tuple{Tuple{+nx, +pu}, +ho1}}:
      +wr = {waits.rest(w1, waits, v, u, v0, nx) : Gc.And({waits == False{} : Bool}, {w1 == False{} : Bool})}
      +wf = {K.p2.fst({waits == False{} : Bool}, {w1 == False{} : Bool}, wr) : {waits == False{} : Bool}}
      +par2 = {(%wf : F.Par(rest, Hq.Two(ev), I.Env.most(ev), _, last, c, d, u, c2, d2, w); par1) : F.Par(rest, Hq.Two(ev), I.Env.most(ev), False{}, last, c, d, u, c2, d2, w)}
      walk(rest, a, ev, nr, ak, ep, hm, falls, ao, last, c2, d2, w, False{}, nf, f0, b, us, st, oks, c, d, u, hc, hp1, par2, (%K.p2.snd({waits == False{} : Bool}, {w1 == False{} : Bool}, wr) : F.Hosted(F.Lane.acts(rest), _, I.Env.most(ev), Hq.Two(ev), d, u); ho1),
        Sd.rest(ev, c, d, v, u, v0, bp, pu, Sw.par.meets(rest, Hq.Two(ev), I.Env.most(ev), False{}, last, c, d, u, c2, d2, w, par2), (%wf : Hq.Inv(ev, _, v, c); inv)))
