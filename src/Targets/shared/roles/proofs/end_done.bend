# The last call of a turn of a main (done_ends.bend of Compiler/Select/proofs), up to the end of the list
# =======================================================================================================
#
# The copy for any list gs that has the functions of end_funs.bend. A script made it.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../Compiler/Select/proofs/sim_arm.bend as Sm
import ../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../../../../Compiler/Select/proofs/done_read.bend as Dr
import ../../../../Session/impl.bend as Sn
import ../../../../Compiler/Select/proofs/done_ask.bend as Da
import ../../../../Compiler/Select/proofs/done_parts.bend as Dp
import ../../../../Compiler/Select/proofs/done_later.bend as Dl
import ../../../../Compiler/Select/proofs/done_grow.bend as Dg
import ../../../../Compiler/Select/proofs/done_cases.bend as Dc
import ./closed.bend as Cl
import ./end_funs.bend as Fd
import ../../../../Compiler/Select/proofs/done_ends.bend as De
import ../../../../Compiler/Select/proofs/ctor_open.bend as Co
import ../../../../Compiler/Select/proofs/done_loop.bend as Do
import ./end_loop.bend as El
import ./end_open.bend as Op
import ./end_low.bend as Ew
import ./low_kept.bend as Lo
import ./main_end_spec.bend as Es
import ../main.bend as Ma
import ../message.bend as Me
import ../codec.bend as Cd
import ../../../../Compiler/Select/proofs/done_slot.bend as Dz
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K

# whether the constructor u in the local i has the name j and l fields
def exact.if(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +j: List<&2, Word(8n)>, +l: Nat, +i: Nat, +e: Nt.Ins, +f: Nt.Ins, +ls: List<&2, Nt.Wd>, +c: Ss.Here, +u: Fl.Val, +w: Nt.Wd, g: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}, +nn: {Sl.Tree.named(j) == Sl.Tree.none{} : Sl.Tree}, o: Co.Opened(c, u, w)) ->
  {Fd.Runs(gs, x, n, Rt.If.ctor(j, l, Rt.L(i), e, f), ls, c) == Fd.Runs(gs, x, n, Sr.Pick(Co.Is.exact(Fl.Val.view(u), j, l), e, f), ls, c) : Nt.Res}:
  Sr.run.if(n, Co.Is.exact(Fl.Val.view(u), j, l), Nt.Test.exact{j, l}, Rt.L(i), Sl.Exp.any(), e, f, ls, Ss.Here.state(c), gs, Rk.test.one(c, Nt.Test.exact{j, l}, Rt.L(i), ls, w, Co.Is.exact(Fl.Val.view(u), j, l), Rk.exp.loc(c, i, ls, w, g), Co.open.exact(u, c, w, j, l, nn, o)))

def out.run(+gs: Cl.Funs(), +p: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +c: Ss.Here, +live: Ss.Here.live(x, c), +a: Nat, +free: Dl.Here.free(x, c, a), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +w: Nt.Wd, +s: Nt.Wd, +ev: {Nt.State.exp(Ss.Here.state(c), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Fd.Runs(gs, x, 1n+p, De.Out.code(De.Layout.of(x), e, s), ls, c) == Fd.Fun(gs, x, p, Rt.Rt.output(), [w, Nt.Wd.adr{a}, Nt.Wd.num{0n}, s], c) : Nt.Res}:
  Sr.run.jump(p, Nt.Fn.rt{Rt.Rt.output()}, [e, Rt.Exp.free(De.Layout.of(x)), Rt.N(0n), Rt.W(s)], ls, Ss.Here.state(c), gs, [w, Nt.Wd.adr{a}, Nt.Wd.num{0n}, s], De.out.exps(x, fine, c, live, a, free, ls, e, w, s, ev))

# The code of a main
# ------------------

# what Rt.output of a main does at the end of the list, with the locals v, a, x, st and the list
def Ask.code(+b: Nat) -> Nt.Ins:
  +a = Rt.L(1n)
  +x = Rt.L(2n)
  Nt.Ins.let{Rt.Plus(Nt.Exp.op{Nt.Op.at{}, a, x}, Rt.N(1n)), Ma.Ins.ensure(Rt.L(5n), 8n, 6n,
    Me.Tell.put(Me.Last.ask(), Me.Entry.request(Ma.Exp.address(a), Ma.Exp.length(x)), Ma.Code.codec(b), Rt.L(5n), Rt.N(0n), 7n, x1 => _ => Ma.Ret.message(Rt.L(5n), x1)))}

def End.code(+b: Nat) -> Nt.Ins:
  Rt.Eq(Rt.L(3n), Rt.W(Nt.Status.more()), Ask.code(b), Dz.Nil.code())

# the functions gs have those of the end of a turn of a main
def Env(+gs: Cl.Funs(), +x: Ss.Fix, +b: Nat) -> Data:
  Gc.And(Fd.Same(x, gs), Gc.And(Gc.Le(127n, b), Gc.And(Es.Is.fun(gs, Rt.Rt.output(), Ma.Fun.output(b, De.Layout.of(x))), Es.Is.fun(gs, Ew.Write(b), Cd.Fun.field.write(Ma.Code.codec(b))))))

def env.same(+gs: Cl.Funs(), +x: Ss.Fix, +b: Nat, env: Env(gs, x, b)) -> Fd.Same(x, gs):
  (a, _) = env
  a

def env.found(+gs: Cl.Funs(), +x: Ss.Fix, +b: Nat, env: Env(gs, x, b)) -> El.Found(gs, End.code(b)):
  (_, (_, (e, _))) = env
  e

def env.low(+n: Nat, +gs: Cl.Funs(), +x: Ss.Fix, +b: Nat, env: Env(gs, x, b), +w: Nt.Wd, +a: Nat, +i: Nt.Wd, +st: Nt.Wd, +s: Nt.State, +lo: Nat, +m0: Lo.Ws(), +le: Gc.Le(Nat.add(lo, 24n), a), +h: Lo.Safe(lo, m0, s)) -> Lo.P(lo, m0, Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.output()}, [w, Nt.Wd.adr{a}, i, st], s, gs)):
  match env:
    case Tuple{+ag, Tuple{+lb, Tuple{+eo, +ew}}}:
      Ew.output(n, x, gs, ag, b, lb, De.Layout.of(x), eo, ew, w, a, i, st, s, lo, m0, le, h)

# How the run ends
# ----------------

# the run r of n steps is the end of the list bs with the status st, after the parts of v
def Arrive(+gs: Cl.Funs(), +hz: Ss.Here, +b: Nat, +x: Ss.Fix, +z: Maybe<&2, Gc.Tree>, +st: Nt.Wd, +v: Fl.Val, +n: Nat, +r: Nt.Res, +bs: List<&2, Word(8n)>) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(Ss.Here, k => Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.Wd, w4 => Hp.Ex(Nat, q => Gc.And(El.Reach(gs, End.code(b), hz, a, x, z, st, q, w, w4, k, r, bs), Gc.Le(n, Nat.add(1n+q, Ds.Val.size(v)))))))))

def Ended(+gs: Cl.Funs(), +lo: Nat, +m0: Lo.Ws(), +hz: Ss.Here, +b: Nat, +x: Ss.Fix, t: Fs.Turn, +v: Fl.Val, +n: Nat, +r: Nt.Res) -> Data:
  match t:
    case Fs.Turn.halt{+out}:
      Gc.And(Arrive(gs, hz, b, x, None{}, Nt.Status.ok(), v, n, r, out), Lo.P(lo, m0, r))
    case Fs.Turn.ask{+req, +k}:
      Gc.And(Arrive(gs, hz, b, x, Some{Re.Tree.of(k)}, Nt.Status.more(), v, n, r, req), Gc.And(Lo.P(lo, m0, r), Ss.T(Fl.Val.is_term(k) && Re.Val.is_good(k, Re.Place.value{}))))
    case Fs.Turn.none{}:
      Hp.Ex(Nt.State, s => {r == Nt.Res.ret{Nt.Status.none(), s} : Nt.Res})
    case _:
      Empty

# the run r of n steps ends the turn whose last value is v, or it takes more steps
def Goal(+gs: Cl.Funs(), +lo: Nat, +m0: Lo.Ws(), +hz: Ss.Here, +b: Nat, +x: Ss.Fix, +v: Fl.Val, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Ds.Done.steps(Ss.Fix.max(x), v), n, r), Gc.Alt(Ds.Ends.full(x, r), Ended(gs, lo, m0, hz, b, x, Fs.Val.turn(v), v, n, r)))

def goal.eq(+gs: Cl.Funs(), +lo: Nat, +m0: Lo.Ws(), +hz: Ss.Here, +b: Nat, -x: Ss.Fix, -v: Fl.Val, -n: Nat, -r: Nt.Res, -r2: Nt.Res, e: {r == r2 : Nt.Res}, g: Goal(gs, lo, m0, hz, b, x, v, n, r2)) -> Goal(gs, lo, m0, hz, b, x, v, n, r):
  %Equal.sym(Nt.Res, r, r2, e) : Goal(gs, lo, m0, hz, b, x, v, n, _)
  g

# u: the list that Rt.output takes, v itself or its request
def goal.up(+gs: Cl.Funs(), +lo: Nat, +m0: Lo.Ws(), +hz: Ss.Here, +b: Nat, +a: Nat, +x: Ss.Fix, +v: Fl.Val, +z: Maybe<&2, Gc.Tree>, +s: Nt.Wd, +u: Fl.Val, +n: Nat, +r: Nt.Res, le: Gc.Le(Ds.Val.size(u), Ds.Val.size(v)), g: El.Goal(gs, End.code(b), hz, a, x, z, s, Nil{}, u, n, r),
  ends: (El.Out(gs, End.code(b), hz, a, Ds.Val.size(u), n, x, z, s, Nil{}, Fs.Val.bytes(u), r) -> Ended(gs, lo, m0, hz, b, x, Fs.Val.turn(v), v, 1n+n, r))) -> Goal(gs, lo, m0, hz, b, x, v, 1n+n, r):
  match g:
    case Inl{Tuple{e, lt}}:
      Inl{(e, De.steps.next(Ds.Val.size(u), Ds.Val.size(v), n, Gc.Steps(Ss.Fix.max(x)), le, lt))}
    case Inr{Inl{f}}:
      Inr{Inl{f}}
    case Inr{Inr{o}}:
      Inr{Inr{ends(o)}}

# LEMMA: the call of Rt.output ends the turn, when what this function gives does
def out.goal(+gs: Cl.Funs(), +lo: Nat, +m0: Lo.Ws(), +hz: Ss.Here, +b: Nat, n: Nat, +x: Ss.Fix, +ag: Env(gs, x, b), +fine: Ss.Fix.fine(x), +v: Fl.Val, +z: Maybe<&2, Gc.Tree>, +u: Fl.Val, +good: Ss.T(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{})), +c: Ss.Here, +live: Ss.Here.live(x, c), +safe: Lo.Safe(lo, m0, Ss.Here.state(c)), +still: El.Still(hz, c), +a: Nat, +la: Gc.Le(Nat.add(lo, 24n), a), +frame: Dl.Frame(x, c, a, z), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +w: Nt.Wd, +s: Nt.Wd, +ev: {Nt.State.exp(Ss.Here.state(c), e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  +holds: Ss.Here.holds(c, Re.Tree.of(u), w), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(u))), +le: Gc.Le(Ds.Val.size(u), Ds.Val.size(v)),
  ends: (@+p: Nat -> @+r: Nt.Res -> Lo.P(lo, m0, r) -> El.Out(gs, End.code(b), hz, a, Ds.Val.size(u), p, x, z, s, Nil{}, Fs.Val.bytes(u), r) -> Ended(gs, lo, m0, hz, b, x, Fs.Val.turn(v), v, 1n+p, r))) ->
  Goal(gs, lo, m0, hz, b, x, v, n, Fd.Runs(gs, x, n, De.Out.code(De.Layout.of(x), e, s), ls, c)):
  match n:
    case 0n:
      Inl{({==}, De.steps.few(0n, Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), {==}))}
    case 1n+(+p):
      +r = Fd.Fun(gs, x, p, Rt.Rt.output(), [w, Nt.Wd.adr{a}, Nt.Wd.num{0n}, s], c)
      goal.eq(gs, lo, m0, hz, b, x, v, 1n+p, Fd.Runs(gs, x, 1n+p, De.Out.code(De.Layout.of(x), e, s), ls, c), r, out.run(gs, p, x, fine, c, live, a, Dl.frame.free(x, c, a, z, frame), ls, e, w, s, ev),
        goal.up(gs, lo, m0, hz, b, a, x, v, z, s, u, p, r, le, El.loop(gs, End.code(b), hz, env.found(gs, x, b, ag), p, x, env.same(gs, x, b, ag), fine, a, z, s)(c, u, w, Nil{}, good, holds, ((live, (frame, De.bytes.nil(c, a))), still), need), ends(p)(r)(env.low(p, gs, x, b, ag, w, a, Nt.Wd.num{0n}, s, Ss.Here.state(c), lo, m0, la, safe))))

def halt.ends(bs: Maybe<&2, List<&2, Word(8n)>>, +gs: Cl.Funs(), +lo: Nat, +m0: Lo.Ws(), +hz: Ss.Here, +b: Nat, +a: Nat, +x: Ss.Fix, +v: Fl.Val, +p: Nat, +r: Nt.Res, +low: Lo.P(lo, m0, r), +eb: {Fs.Val.bytes(v) == bs : Maybe<&2, List<&2, Word(8n)>>}, +ask: {Fs.Val.ask(Fs.Val.live(v)) == Fs.Turn.none{} : Fs.Turn}, o: El.Out(gs, End.code(b), hz, a, Ds.Val.size(v), p, x, None{}, Nt.Status.ok(), Nil{}, bs, r)) -> Ended(gs, lo, m0, hz, b, x, Fs.Val.turn(v), v, 1n+p, r):
  match bs o:
    case Some{+cs} Tuple{+k, Tuple{+w, Tuple{+w4, Tuple{+q, Tuple{rc, le}}}}}:
      %Equal.sym(Fs.Turn, Fs.Val.turn(v), Fs.Turn.halt{cs}, De.turn.some(v, cs, eb)) : Ended(gs, lo, m0, hz, b, x, _, v, 1n+p, r)
      ((a, (k, (w, (w4, (q, (rc, le)))))), low)
    case None{} Tuple{+s, er}:
      %Equal.sym(Fs.Turn, Fs.Val.turn(v), Fs.Turn.none{}, De.turn.none(v, Fs.Turn.none{}, eb, ask)) : Ended(gs, lo, m0, hz, b, x, _, v, 1n+p, r)
      (s, er)

def ask.ends(bs: Maybe<&2, List<&2, Word(8n)>>, +gs: Cl.Funs(), +lo: Nat, +m0: Lo.Ws(), +hz: Ss.Here, +b: Nat, +a0: Nat, +x: Ss.Fix, +v: Fl.Val, +a: Fl.Val, +c: Fl.Val, +good: Ss.T(Fl.Val.is_term(c) && Re.Val.is_good(c, Re.Place.value{})), +p: Nat, +r: Nt.Res, +low: Lo.P(lo, m0, r), +ls: Gc.Le(Ds.Val.size(a), Ds.Val.size(v)), +ea: {Fs.Val.bytes(a) == bs : Maybe<&2, List<&2, Word(8n)>>}, +eb: {Fs.Val.bytes(v) == None{} : Maybe<&2, List<&2, Word(8n)>>}, +ask: {Fs.Val.ask(Fs.Val.live(v)) == Fs.Ask.if(True{}, Fs.Val.bytes(a), c) : Fs.Turn},
  o: El.Out(gs, End.code(b), hz, a0, Ds.Val.size(a), p, x, Some{Re.Tree.of(c)}, Nt.Status.more(), Nil{}, bs, r)) -> Ended(gs, lo, m0, hz, b, x, Fs.Val.turn(v), v, 1n+p, r):
  match bs o:
    case Some{+cs} Tuple{+k, Tuple{+w, Tuple{+w4, Tuple{+q, Tuple{rc, le}}}}}:
      %Equal.sym(Fs.Turn, Fs.Val.turn(v), Fs.Turn.ask{cs, c}, De.turn.none(v, Fs.Turn.ask{cs, c}, eb, Equal.trans(Fs.Turn, Fs.Val.ask(Fs.Val.live(v)), Fs.Ask.if(True{}, Fs.Val.bytes(a), c), Fs.Turn.ask{cs, c}, ask, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Fs.Turn, m => Fs.Ask.if(True{}, m, c), Fs.Val.bytes(a), Some{cs}, ea)))) : Ended(gs, lo, m0, hz, b, x, _, v, 1n+p, r)
      ((a0, (k, (w, (w4, (q, (rc, K.le.trans(p, Nat.add(q, Ds.Val.size(a)), Nat.add(q, Ds.Val.size(v)), le, K.le.mono(q, Ds.Val.size(a), Ds.Val.size(v), ls)))))))), (low, good))
    case None{} Tuple{+s, er}:
      %Equal.sym(Fs.Turn, Fs.Val.turn(v), Fs.Turn.none{}, De.turn.none(v, Fs.Turn.none{}, eb, Equal.trans(Fs.Turn, Fs.Val.ask(Fs.Val.live(v)), Fs.Ask.if(True{}, Fs.Val.bytes(a), c), Fs.Turn.none{}, ask, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Fs.Turn, m => Fs.Ask.if(True{}, m, c), Fs.Val.bytes(a), None{}, ea)))) : Ended(gs, lo, m0, hz, b, x, _, v, 1n+p, r)
      (s, er)

def safe.keep(+c: Ss.Here, +lo: Nat, +m0: Lo.Ws(), +w: Nt.Wd, h: Lo.Safe(lo, m0, Ss.Here.state(c))) -> Lo.Safe(lo, m0, Ss.Here.state(De.Here.keep(c, w))):
  %De.keep.state(c, w) : Lo.Safe(lo, m0, _)
  Lo.set(lo, m0, Ss.Here.state(c), Nt.Reg.next(), w, Inr{{==}}, h)

def still.keep(c: Ss.Here, +hz: Ss.Here, +w: Nt.Wd, h: El.Still(hz, c)) -> El.Still(hz, De.Here.keep(c, w)):
  match c hz h:
    case Ss.Here{_, +r, _, _, _} Ss.Here{_, +r0, _, _, _} Tuple{a, e}:
      (a, Equal.trans(List<&2, Nt.Wd>, El.Regs.old(Hp.Regs.keep(r, w)), El.Regs.old(r), El.Regs.old(r0), El.old.keep(r, w), e))

# The steps
# ---------

def halt.goal(+gs: Cl.Funs(), +lo: Nat, +m0: Lo.Ws(), +hz: Ss.Here, +b: Nat, +x: Ss.Fix, +ag: Env(gs, x, b), +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +c: Ss.Here, +live: Ss.Here.live(x, c), +safe: Lo.Safe(lo, m0, Ss.Here.state(c)), +still: El.Still(hz, c), +a: Nat, +la: Gc.Le(Nat.add(lo, 24n), a), +frame: Dl.Frame(x, c, a, None{}), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +holds: Ss.Here.holds(c, Re.Tree.of(v), w), +ask: {Fs.Val.ask(Fs.Val.live(v)) == Fs.Turn.none{} : Fs.Turn}) -> Goal(gs, lo, m0, hz, b, x, v, n, Fd.Runs(gs, x, n, De.Out.code(De.Layout.of(x), Rt.L(0n), Nt.Status.ok()), [w, v0, u], c)):
  out.goal(gs, lo, m0, hz, b, n, x, ag, fine, v, None{}, v, good, c, live, safe, still, a, la, frame, [w, v0, u], Rt.L(0n), w, Nt.Status.ok(), Rk.exp.loc(c, 0n, [w, v0, u], w, {==}), holds, need, K.le.refl(Ds.Val.size(v)), +p => +r => +low => o => halt.ends(Fs.Val.bytes(v), gs, lo, m0, hz, b, a, x, v, p, r, low, {==}, ask, o))

# the two fields, and Reg.next
def ask.run(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +c: Ss.Here, +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, e3: {Nt.State.exp(Ss.Here.state(c), Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 0n}, [w, v0, u]) == Some{w3} : Maybe<&2, Nt.Wd>}, e4: {Nt.State.exp(Ss.Here.state(c), Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, [w, v0, u, w3]) == Some{w4} : Maybe<&2, Nt.Wd>}) ->
  {Fd.Runs(gs, x, n, De.Ask.code(De.Layout.of(x)), [w, v0, u], c) == Fd.Runs(gs, x, n, De.Out.code(De.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], De.Here.keep(c, w4)) : Nt.Res}:
  %De.keep.state(c, w4) : {Fd.Runs(gs, x, n, De.Ask.code(De.Layout.of(x)), [w, v0, u], c) == Nt.Ins.run(n, De.Out.code(De.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], _, gs) : Nt.Res}
  Equal.trans(Nt.Res, Fd.Runs(gs, x, n, De.Ask.code(De.Layout.of(x)), [w, v0, u], c), Fd.Runs(gs, x, n, Nt.Ins.let{Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), De.Out.code(De.Layout.of(x), Rt.L(3n), Nt.Status.more())}}, [w, v0, u, w3], c), Nt.Ins.run(n, De.Out.code(De.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Nt.State.set(Ss.Here.state(c), Nt.Reg.next(), w4), gs),
    Sr.run.let(n, Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 0n}, Nt.Ins.let{Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), De.Out.code(De.Layout.of(x), Rt.L(3n), Nt.Status.more())}}, [w, v0, u], Ss.Here.state(c), gs, w3, e3),
    Equal.trans(Nt.Res, Fd.Runs(gs, x, n, Nt.Ins.let{Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), De.Out.code(De.Layout.of(x), Rt.L(3n), Nt.Status.more())}}, [w, v0, u, w3], c), Fd.Runs(gs, x, n, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), De.Out.code(De.Layout.of(x), Rt.L(3n), Nt.Status.more())}, [w, v0, u, w3, w4], c), Nt.Ins.run(n, De.Out.code(De.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Nt.State.set(Ss.Here.state(c), Nt.Reg.next(), w4), gs),
      Sr.run.let(n, Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), De.Out.code(De.Layout.of(x), Rt.L(3n), Nt.Status.more())}, [w, v0, u, w3], Ss.Here.state(c), gs, w4, e4),
      Rk.run.set(n, Nt.Reg.next(), Rt.L(4n), De.Out.code(De.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Ss.Here.state(c), gs, w4, Rk.exp.loc(c, 4n, [w, v0, u, w3, w4], w4, {==}))))

# the request goes to Rt.output, with f1 in Reg.next
def ask.last(+gs: Cl.Funs(), +lo: Nat, +m0: Lo.Ws(), +hz: Ss.Here, +b: Nat, +x: Ss.Fix, +ag: Env(gs, x, b), +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +c: Ss.Here, +live: Ss.Here.live(x, c), +safe: Lo.Safe(lo, m0, Ss.Here.state(c)), +still: El.Still(hz, c), +a: Nat, +la: Gc.Le(Nat.add(lo, 24n), a), +frame: Dl.Frame(x, c, a, None{}), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +f0: Fl.Val, +f1: Fl.Val, +w3: Nt.Wd, +w4: Nt.Wd, h3: Ss.Here.holds(c, Re.Tree.of(f0), w3), h4: Ss.Here.holds(c, Re.Tree.of(f1), w4), p0: Dp.Field(f0, v), p1: Dp.Field(f1, v),
  t: Gc.And({Fs.Val.bytes(v) == None{} : Maybe<&2, List<&2, Word(8n)>>}, {Fs.Val.ask(Fs.Val.live(v)) == Fs.Ask.if(True{}, Fs.Val.bytes(f0), f1) : Fs.Turn})) -> Goal(gs, lo, m0, hz, b, x, v, n, Fd.Runs(gs, x, n, De.Out.code(De.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], De.Here.keep(c, w4))):
  match p0 p1 t:
    case Tuple{g0, Tuple{+s0, l0}} Tuple{+g1, _} Tuple{+eb, +ask}:
      out.goal(gs, lo, m0, hz, b, n, x, ag, fine, v, Some{Re.Tree.of(f1)}, f0, g0, De.Here.keep(c, w4), De.keep.live(x, c, w4, live), safe.keep(c, lo, m0, w4, safe), still.keep(c, hz, w4, still), a, la, De.keep.frame(x, c, a, w4, Re.Tree.of(f1), frame, h4), [w, v0, u, w3, w4], Rt.L(3n), w3, Nt.Status.more(), Rk.exp.loc(De.Here.keep(c, w4), 3n, [w, v0, u, w3, w4], w3, {==}), De.keep.holds(c, w4, Re.Tree.of(f0), w3, h3),
        Do.need.less(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(f0)), De.le.less(Gc.Tree.words(Re.Tree.of(f0)), Gc.Tree.words(Re.Tree.of(v)), l0), need), De.le.less(Ds.Val.size(f0), Ds.Val.size(v), s0),
        +p => +r => +low => o => ask.ends(Fs.Val.bytes(f0), gs, lo, m0, hz, b, a, x, v, f0, f1, g1, p, r, low, De.le.less(Ds.Val.size(f0), Ds.Val.size(v), s0), {==}, eb, ask, o))

def ask.second(+gs: Cl.Funs(), +lo: Nat, +m0: Lo.Ws(), +hz: Ss.Here, +b: Nat, +x: Ss.Fix, +ag: Env(gs, x, b), +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +c: Ss.Here, +live: Ss.Here.live(x, c), +safe: Lo.Safe(lo, m0, Ss.Here.state(c)), +still: El.Still(hz, c), +a: Nat, +la: Gc.Le(Nat.add(lo, 24n), a), +frame: Dl.Frame(x, c, a, None{}), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +k: List<&2, Word(8n)>, +f0: Fl.Val, +f1: Fl.Val, +ec: {Dr.Read(v) == Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}, +w3: Nt.Wd, e3: {Nt.State.exp(Ss.Here.state(c), Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 0n}, [w, v0, u]) == Some{w3} : Maybe<&2, Nt.Wd>}, h3: Ss.Here.holds(c, Re.Tree.of(f0), w3), p: Gc.And(Dp.Field(f0, v), Dp.Field(f1, v)), s: Sm.Field(c, [w, v0, u, w3], Rt.L(2n), Sn.Session.name.do(), 1n, f1)) -> Goal(gs, lo, m0, hz, b, x, v, n, Fd.Runs(gs, x, n, De.Ask.code(De.Layout.of(x)), [w, v0, u], c)):
  match p s:
    case Tuple{p0, p1} Tuple{+w4, Tuple{e4, h4}}:
      goal.eq(gs, lo, m0, hz, b, x, v, n, Fd.Runs(gs, x, n, De.Ask.code(De.Layout.of(x)), [w, v0, u], c), Fd.Runs(gs, x, n, De.Out.code(De.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], De.Here.keep(c, w4)), ask.run(gs, x, n, c, w, v0, u, w3, w4, e3, e4),
        ask.last(gs, lo, m0, hz, b, x, ag, fine, n, v, c, live, safe, still, a, la, frame, need, w, v0, u, f0, f1, w3, w4, h3, h4, p0, p1, De.ask.turn(v, good, k, f0, f1, ec, ek)))

def ask.first(+gs: Cl.Funs(), +lo: Nat, +m0: Lo.Ws(), +hz: Ss.Here, +b: Nat, +x: Ss.Fix, +ag: Env(gs, x, b), +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +c: Ss.Here, +live: Ss.Here.live(x, c), +safe: Lo.Safe(lo, m0, Ss.Here.state(c)), +still: El.Still(hz, c), +a: Nat, +la: Gc.Le(Nat.add(lo, 24n), a), +frame: Dl.Frame(x, c, a, None{}), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +opn: Co.Opened(c, Dr.Val.read(v), u), +k: List<&2, Word(8n)>, +f0: Fl.Val, +f1: Fl.Val, +ec: {Dr.Read(v) == Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}, +label: Ss.T(Nt.Label.is(Sv.View.label(Dr.Read(v)), Sn.Session.name.do())), +at1: {Fl.Val.at(Sm.View.fields(Dr.Read(v)), 1n) == Some{f1} : Maybe<&2, Fl.Val>}, s: Sm.Field(c, [w, v0, u], Rt.L(2n), Sn.Session.name.do(), 0n, f0)) -> Goal(gs, lo, m0, hz, b, x, v, n, Fd.Runs(gs, x, n, De.Ask.code(De.Layout.of(x)), [w, v0, u], c)):
  match s:
    case Tuple{+w3, Tuple{e3, h3}}:
      ask.second(gs, lo, m0, hz, b, x, ag, fine, n, v, good, c, live, safe, still, a, la, frame, need, w, v0, u, k, f0, f1, ec, ek, w3, e3, h3, Do.fields.at(v, K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), k, f0, f1, ec, De.do.known(k, ek)),
        Co.open.field(Dr.Val.read(v), 1n, x, fine, c, live, [w, v0, u, w3], Rt.L(2n), Sn.Session.name.do(), f1, u, Rk.exp.loc(c, 2n, [w, v0, u, w3], u, {==}), label, at1, {==}, opn))

# LEMMA: a request
def ask.goal(+gs: Cl.Funs(), +lo: Nat, +m0: Lo.Ws(), +hz: Ss.Here, +b: Nat, +x: Ss.Fix, +ag: Env(gs, x, b), +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +c: Ss.Here, +live: Ss.Here.live(x, c), +safe: Lo.Safe(lo, m0, Ss.Here.state(c)), +still: El.Still(hz, c), +a: Nat, +la: Gc.Le(Nat.add(lo, 24n), a), +frame: Dl.Frame(x, c, a, None{}), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +opn: Co.Opened(c, Dr.Val.read(v), u), +k: List<&2, Word(8n)>, +f0: Fl.Val, +f1: Fl.Val, +ec: {Dr.Read(v) == Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}) -> Goal(gs, lo, m0, hz, b, x, v, n, Fd.Runs(gs, x, n, De.Ask.code(De.Layout.of(x)), [w, v0, u], c)):
  +label = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : Ss.T(Nt.Label.is(Sv.View.label(_), Sn.Session.name.do())); ek) : Ss.T(Nt.Label.is(Sv.View.label(Dr.Read(v)), Sn.Session.name.do()))}
  +at0 = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Fl.Val.at(Sm.View.fields(_), 0n) == Some{f0} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.View.fields(Dr.Read(v)), 0n) == Some{f0} : Maybe<&2, Fl.Val>}}
  +at1 = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Fl.Val.at(Sm.View.fields(_), 1n) == Some{f1} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.View.fields(Dr.Read(v)), 1n) == Some{f1} : Maybe<&2, Fl.Val>}}
  ask.first(gs, lo, m0, hz, b, x, ag, fine, n, v, good, c, live, safe, still, a, la, frame, need, w, v0, u, opn, k, f0, f1, ec, ek, label, at1, Co.open.field(Dr.Val.read(v), 0n, x, fine, c, live, [w, v0, u], Rt.L(2n), Sn.Session.name.do(), f0, u, Rk.exp.loc(c, 2n, [w, v0, u], u, {==}), label, at0, {==}, opn))

def open.eq(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, -b: Bool, +v: Fl.Val, +c: Ss.Here, +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, opn: Co.Opened(c, Dr.Val.read(v), u), e: {Co.Is.exact(Dr.Read(v), Sn.Session.name.do(), 2n) == b : Bool}) ->
  {Fd.Runs(gs, x, n, De.Open.code(De.Layout.of(x)), [w, v0, u], c) == Fd.Runs(gs, x, n, Sr.Pick(b, De.Ask.code(De.Layout.of(x)), De.Out.code(De.Layout.of(x), Rt.L(0n), Nt.Status.ok())), [w, v0, u], c) : Nt.Res}:
  %e : {Fd.Runs(gs, x, n, De.Open.code(De.Layout.of(x)), [w, v0, u], c) == Fd.Runs(gs, x, n, Sr.Pick(_, De.Ask.code(De.Layout.of(x)), De.Out.code(De.Layout.of(x), Rt.L(0n), Nt.Status.ok())), [w, v0, u], c) : Nt.Res}
  exact.if(gs, x, n, Sn.Session.name.do(), 2n, 2n, De.Ask.code(De.Layout.of(x)), De.Out.code(De.Layout.of(x), Rt.L(0n), Nt.Status.ok()), [w, v0, u], c, Dr.Val.read(v), u, {==}, {==}, opn)

def case.goal(+gs: Cl.Funs(), +lo: Nat, +m0: Lo.Ws(), +hz: Ss.Here, +b: Nat, +x: Ss.Fix, +ag: Env(gs, x, b), +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +c: Ss.Here, +live: Ss.Here.live(x, c), +safe: Lo.Safe(lo, m0, Ss.Here.state(c)), +still: El.Still(hz, c), +a: Nat, +la: Gc.Le(Nat.add(lo, 24n), a), +frame: Dl.Frame(x, c, a, None{}), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +holds: Ss.Here.holds(c, Re.Tree.of(v), w), +opn: Co.Opened(c, Dr.Val.read(v), u), s: Dc.Ask.case(Dr.Read(v))) -> Goal(gs, lo, m0, hz, b, x, v, n, Fd.Runs(gs, x, n, De.Open.code(De.Layout.of(x)), [w, v0, u], c)):
  match s:
    case Inl{Tuple{+k, Tuple{+f0, Tuple{+f1, Tuple{+ec, ek1}}}}}:
      +ek = {ek1 : {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}}
      goal.eq(gs, lo, m0, hz, b, x, v, n, Fd.Runs(gs, x, n, De.Open.code(De.Layout.of(x)), [w, v0, u], c), Fd.Runs(gs, x, n, De.Ask.code(De.Layout.of(x)), [w, v0, u], c),
        open.eq(gs, x, n, True{}, v, c, w, v0, u, opn, (%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Co.Is.exact(_, Sn.Session.name.do(), 2n) == True{} : Bool}; Dc.two.exact(k, Sn.Session.name.do(), f0, f1, ek))), ask.goal(gs, lo, m0, hz, b, x, ag, fine, n, v, good, c, live, safe, still, a, la, frame, need, w, v0, u, opn, k, f0, f1, ec, ek))
    case Inr{Tuple{e1, e2}}:
      goal.eq(gs, lo, m0, hz, b, x, v, n, Fd.Runs(gs, x, n, De.Open.code(De.Layout.of(x)), [w, v0, u], c), Fd.Runs(gs, x, n, De.Out.code(De.Layout.of(x), Rt.L(0n), Nt.Status.ok()), [w, v0, u], c), open.eq(gs, x, n, False{}, v, c, w, v0, u, opn, e1),
        halt.goal(gs, lo, m0, hz, b, x, ag, fine, n, v, good, c, live, safe, still, a, la, frame, need, w, v0, u, holds, Equal.trans(Fs.Turn, Fs.Val.ask(Fs.Val.live(v)), Da.Ask.of(Dr.Read(v)), Fs.Turn.none{}, Da.ask.read(v, K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good)), e2)))

# the value is read as a constructor
def open.goal(+gs: Cl.Funs(), +lo: Nat, +m0: Lo.Ws(), +hz: Ss.Here, +b: Nat, +x: Ss.Fix, +ag: Env(gs, x, b), +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, +live: Ss.Here.live(x, h), +still: El.Still(hz, h), +a: Nat, +la: Gc.Le(Nat.add(lo, 24n), a), +frame: Dl.Frame(x, h, a, None{}), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +r: Nt.Res, g: Op.Goes(gs, lo, m0, x, h, a, 0n, n, De.Open.code(De.Layout.of(x)), [w, v0], Dr.Val.read(v), r)) -> Goal(gs, lo, m0, hz, b, x, v, n, r):
  match g:
    case Inl{Tuple{e, lt}}:
      Inl{(e, De.steps.few(n, Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), lt))}
    case Inr{Tuple{+m, Tuple{+u, Tuple{e, Tuple{+keeps, Tuple{opn, safe}}}}}}:
      +c = Ds.Here.with(h, m)
      +later = {Dl.later.same(h, m, a, 0n, keeps) : Dl.Later(h, c)}
      goal.eq(gs, lo, m0, hz, b, x, v, n, r, Fd.Runs(gs, x, n, De.Open.code(De.Layout.of(x)), [w, v0, u], c), e, case.goal(gs, lo, m0, hz, b, x, ag, fine, n, v, good, c, Dl.live.with(x, h, m, a, 0n, keeps, live), safe, El.still.with(hz, h, m, a, 0n, keeps, still), a, la, Dl.later.frame(x, h, c, a, None{}, later, frame), need, w, v0, u,
        Dl.later.holds(h, c, Re.Tree.of(v), w, later, holds), opn, Dc.ask.case(Dr.Read(v), Dc.read.good(v, K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good)))))

# LEMMA: the run of Rt.done
def done.goal(+gs: Cl.Funs(), +lo: Nat, +m0: Lo.Ws(), +hz: Ss.Here, +b: Nat, +x: Ss.Fix, +ag: Env(gs, x, b), +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, +live: Ss.Here.live(x, h), +safe: Lo.Safe(lo, m0, Ss.Here.state(h)), +still: El.Still(hz, h), +a: Nat, +la: Gc.Le(Nat.add(lo, 24n), a), +frame: Dl.Frame(x, h, a, None{}), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w)) -> Goal(gs, lo, m0, hz, b, x, v, n, Fd.Runs(gs, x, n, De.Done.code(De.Layout.of(x)), [w, v0], h)):
  open.goal(gs, lo, m0, hz, b, x, ag, fine, n, v, good, h, live, still, a, la, frame, need, w, v0, holds, Fd.Runs(gs, x, n, De.Done.code(De.Layout.of(x)), [w, v0], h),
    Op.open.run(gs, lo, m0, x, env.same(gs, x, b, ag), fine, h, live, safe, Dl.frame.spare(x, h, a, None{}, frame), v, K.and.l(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), w, holds, a, Dl.frame.past(x, h, a, None{}, frame), 0n, n, Rt.L(0n), De.Open.code(De.Layout.of(x)), [w, v0], Rk.exp.loc(h, 0n, [w, v0], w, {==})))
