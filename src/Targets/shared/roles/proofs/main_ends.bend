# How Rt.done ends a turn, in a main
# ==================================
#
# done_ends.bend for the functions gs of a main, up to the code q at the end of the output. LEMMA done.goal: with the bytes that Flow says there,
# and the words l as they were

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Program/impl.bend as Pg
import ../../../../Session/impl.bend as Sn
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_free.bend as Gf
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../Compiler/Select/proofs/sim_begin.bend as Sb
import ../../../../Compiler/Select/proofs/sim_take.bend as Tk
import ../../../../Compiler/Select/proofs/sim_arm.bend as Sm
import ../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../Compiler/Select/proofs/rt_fields.bend as Rf
import ../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../../../../Compiler/Select/proofs/done_read.bend as Dr
import ../../../../Compiler/Select/proofs/done_ask.bend as Da
import ../../../../Compiler/Select/proofs/done_parts.bend as Dp
import ../../../../Compiler/Select/proofs/done_later.bend as Dl
import ../../../../Compiler/Select/proofs/done_grow.bend as Dg
import ../../../../Compiler/Select/proofs/done_cases.bend as Dc
import ../../../../Compiler/Select/proofs/done_goal.bend as Dn
import ../../../../Compiler/Select/proofs/done_loop.bend as Do
import ../../../../Compiler/Select/proofs/ctor_open.bend as Co
import ../../../../Compiler/Select/proofs/byte.bend as Bt
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Select/proofs/done_ends.bend as Own
import ../../../../Compiler/Select/proofs/done_slot.bend as Dz
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ./closed.bend as Cl
import ./any/sim_spec.bend as Ss9
import ./main_run.bend as Mr
import ./main_loop.bend as Do2
import ./main_ctor.bend as Co2

def out.run(+gs: Cl.Funs(), +p: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +c: Ss.Here, +live: Ss.Here.live(x, c), +a: Nat, +free: Dl.Here.free(x, c, a), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +w: Nt.Wd, +s: Nt.Wd, +ev: {Nt.State.exp(Ss.Here.state(c), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Mr.Runs(gs, 1n+p, Own.Out.code(Own.Layout.of(x), e, s), ls, c) == Ss9.Helper.run(gs, x, p, Rt.Rt.output(), [w, Nt.Wd.adr{a}, Nt.Wd.num{0n}, s], c) : Nt.Res}:
  Sr.run.jump(p, Nt.Fn.rt{Rt.Rt.output()}, [e, Rt.Exp.free(Own.Layout.of(x)), Rt.N(0n), Rt.W(s)], ls, Ss.Here.state(c), gs, [w, Nt.Wd.adr{a}, Nt.Wd.num{0n}, s], Own.out.exps(x, fine, c, live, a, free, ls, e, w, s, ev))

# How the run ends
# ----------------

# How the run ends
# ----------------

# the run r of n steps gets to the code q with p steps left, at most s fewer. The bytes ds, at most t, are there from the address a on, in
# the heap k
def Reached(+gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +l: Mr.Lw, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +q: Nt.Ins, +ds: List<&2, Word(8n)>, +s: Nat, +t: Nat, +n: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(Ss.Here, k => Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.Wd, w4 => Hp.Ex(Nat, p => Gc.And({r == Mr.Runs(gs, p, q, Dz.Args(w, a, By.len(ds), st1, w4), k) : Nt.Res}, Gc.And(Gc.And(Gc.Le(p, n), Gc.And(Gc.Le(n, Nat.add(s, p)), Gc.Le(By.len(ds), t))), Gc.And(Dn.Ready(x, k, a, z, ds), Mr.Kept(h, k, l))))))))

# t: how Flow ends the turn
def Ended(+gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +l: Mr.Lw, +a: Nat, +q: Nt.Ins, o: Fs.Turn, +s: Nat, +t: Nat, +n: Nat, +r: Nt.Res) -> Data:
  match o:
    case Fs.Turn.halt{+out}:
      Reached(gs, x, h, l, a, None{}, Nt.Status.ok(), q, out, s, t, n, r)
    case Fs.Turn.ask{+req, +k}:
      Gc.And(Ss.T(Fl.Val.is_term(k) && Re.Val.is_good(k, Re.Place.value{})), Reached(gs, x, h, l, a, Some{Re.Tree.of(k)}, Nt.Status.more(), q, req, s, t, n, r))
    case Fs.Turn.none{}:
      Hp.Ex(Nt.State, s => {r == Nt.Res.ret{Nt.Status.none(), s} : Nt.Res})
    case _:
      Empty

# the run r of n steps ends the turn whose last value is v, or it takes more steps
def Goal(+gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +l: Mr.Lw, +a: Nat, +q: Nt.Ins, +v: Fl.Val, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Ds.Done.steps(Ss.Fix.max(x), v), n, r), Gc.Alt(Ds.Ends.full(x, r), Ended(gs, x, h, l, a, q, Fs.Val.turn(v), 1n+Ds.Val.size(v), Gc.Tree.words(Re.Tree.of(v)), n, r)))

def goal.eq(-gs: Cl.Funs(), -x: Ss.Fix, -h: Ss.Here, -l: Mr.Lw, -a: Nat, -q: Nt.Ins, -v: Fl.Val, -n: Nat, -r: Nt.Res, -r2: Nt.Res, e: {r == r2 : Nt.Res}, g: Goal(gs, x, h, l, a, q, v, n, r2)) -> Goal(gs, x, h, l, a, q, v, n, r):
  %Equal.sym(Nt.Res, r, r2, e) : Goal(gs, x, h, l, a, q, v, n, _)
  g

# from another heap
def reached.kept(+gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +i: Ss.Here, +l: Mr.Lw, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +q: Nt.Ins, +ds: List<&2, Word(8n)>, +s: Nat, +t: Nat, +n: Nat, +r: Nt.Res, +kept: Mr.Kept(h, i, l), e: Reached(gs, x, i, l, a, z, st1, q, ds, s, t, n, r)) -> Reached(gs, x, h, l, a, z, st1, q, ds, s, t, n, r):
  match e:
    case Tuple{+k, Tuple{+w, Tuple{+w4, Tuple{+p, Tuple{er, Tuple{steps, Tuple{ready, two}}}}}}}:
      (k, (w, (w4, (p, (er, (steps, (ready, Mr.kept.trans(h, i, k, l, kept, two))))))))

def ended.kept(o: Fs.Turn, +gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +i: Ss.Here, +l: Mr.Lw, +a: Nat, +q: Nt.Ins, +s: Nat, +t: Nat, +n: Nat, +r: Nt.Res, +kept: Mr.Kept(h, i, l), e: Ended(gs, x, i, l, a, q, o, s, t, n, r)) -> Ended(gs, x, h, l, a, q, o, s, t, n, r):
  match o e:
    case Fs.Turn.halt{+out} e0:
      reached.kept(gs, x, h, i, l, a, None{}, Nt.Status.ok(), q, out, s, t, n, r, kept, e0)
    case Fs.Turn.ask{+req, +k} Tuple{good, e0}:
      (good, reached.kept(gs, x, h, i, l, a, Some{Re.Tree.of(k)}, Nt.Status.more(), q, req, s, t, n, r, kept, e0))
    case Fs.Turn.none{} e0:
      e0
    case Fs.Turn.wrong{} e0:
      e0
    case Fs.Turn.more{} e0:
      e0

def goal.kept(+gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +i: Ss.Here, +l: Mr.Lw, +a: Nat, +q: Nt.Ins, +v: Fl.Val, +n: Nat, +r: Nt.Res, +kept: Mr.Kept(h, i, l), g: Goal(gs, x, i, l, a, q, v, n, r)) -> Goal(gs, x, h, l, a, q, v, n, r):
  match g:
    case Inl{more}:
      Inl{more}
    case Inr{Inl{full}}:
      Inr{Inl{full}}
    case Inr{Inr{e}}:
      Inr{Inr{ended.kept(Fs.Val.turn(v), gs, x, h, i, l, a, q, 1n+Ds.Val.size(v), Gc.Tree.words(Re.Tree.of(v)), n, r, kept, e)}}

# Rt.output with the list u, which is v or a part of it, after one step
def reached.up(+gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +l: Mr.Lw, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +q: Nt.Ins, +ds: List<&2, Word(8n)>, +s1: Nat, +s: Nat, +t1: Nat, +t: Nat, +n: Nat, +r: Nt.Res, +le: Gc.Le(s1, s), +tt: Gc.Le(t1, t), e: Do2.Reached(gs, x, h, l, a, z, st1, q, ds, s1, t1, n, r)) -> Reached(gs, x, h, l, a, z, st1, q, ds, 1n+s, t, 1n+n, r):
  match e:
    case Tuple{+k, Tuple{+w, Tuple{+w4, Tuple{+p, Tuple{er, Tuple{Tuple{+l1, Tuple{+l2, +l3}}, Tuple{ready, later}}}}}}}:
      (k, (w, (w4, (p, (er, ((K.le.trans(p, n, 1n+n, l1, L.le.up(1n, n)), (L.lin([n, p, s1, s], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{3n}}, L.V{1n}}, [L.F{L.V{0n}, L.P{L.V{2n}, L.V{1n}}}, L.F{L.V{2n}, L.V{3n}}], (l2, (le, Unit{})), {==}), K.le.trans(By.len(ds), t1, t, l3, tt))), (ready, Mr.kept.later(h, k, l, later))))))))

def goal.up(+gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +l: Mr.Lw, +a: Nat, +q: Nt.Ins, +v: Fl.Val, +z: Maybe<&2, Gc.Tree>, +s: Nt.Wd, +u: Fl.Val, +n: Nat, +r: Nt.Res, le: Gc.Le(Ds.Val.size(u), Ds.Val.size(v)), g: Do2.Goal(gs, x, h, l, a, z, s, q, Nil{}, u, n, r),
  ends: (Do2.Ends(gs, x, h, l, a, z, s, q, Nil{}, Fs.Val.bytes(u), Ds.Val.size(u), Gc.Tree.words(Re.Tree.of(u)), n, r) -> Ended(gs, x, h, l, a, q, Fs.Val.turn(v), 1n+Ds.Val.size(v), Gc.Tree.words(Re.Tree.of(v)), 1n+n, r))) -> Goal(gs, x, h, l, a, q, v, 1n+n, r):
  match g:
    case Inl{Tuple{e, lt}}:
      Inl{(e, Own.steps.next(Ds.Val.size(u), Ds.Val.size(v), n, Gc.Steps(Ss.Fix.max(x)), le, lt))}
    case Inr{Inl{f}}:
      Inr{Inl{f}}
    case Inr{Inr{o}}:
      Inr{Inr{ends(o)}}

# LEMMA: the call of Rt.output ends the turn, when what this function gives does
def out.goal(+gs: Cl.Funs(), n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +q: Nt.Ins, +l: Mr.Lw, +ag: Mr.Same.funs(gs, x), +fd: Do2.Found(gs, q), +v: Fl.Val, +z: Maybe<&2, Gc.Tree>, +u: Fl.Val, +good: Ss.T(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{})), +c: Ss.Here, +live: Ss.Here.live(x, c), +bl: Mr.Below(c, l), +a: Nat, +frame: Dl.Frame(x, c, a, z), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +w: Nt.Wd, +s: Nt.Wd, +ev: {Nt.State.exp(Ss.Here.state(c), e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  +holds: Ss.Here.holds(c, Re.Tree.of(u), w), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(u))), +le: Gc.Le(Ds.Val.size(u), Ds.Val.size(v)), ends: (@+r: Nt.Res -> @+p: Nat -> Do2.Ends(gs, x, c, l, a, z, s, q, Nil{}, Fs.Val.bytes(u), Ds.Val.size(u), Gc.Tree.words(Re.Tree.of(u)), p, r) -> Ended(gs, x, c, l, a, q, Fs.Val.turn(v), 1n+Ds.Val.size(v), Gc.Tree.words(Re.Tree.of(v)), 1n+p, r))) ->
  Goal(gs, x, c, l, a, q, v, n, Mr.Runs(gs, n, Own.Out.code(Own.Layout.of(x), e, s), ls, c)):
  match n:
    case 0n:
      Inl{({==}, Own.steps.few(0n, Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), {==}))}
    case 1n+(+p):
      +r = Ss9.Helper.run(gs, x, p, Rt.Rt.output(), [w, Nt.Wd.adr{a}, Nt.Wd.num{0n}, s], c)
      goal.eq(gs, x, c, l, a, q, v, 1n+p, Mr.Runs(gs, 1n+p, Own.Out.code(Own.Layout.of(x), e, s), ls, c), r, out.run(gs, p, x, fine, c, live, a, Dl.frame.free(x, c, a, z, frame), ls, e, w, s, ev),
        goal.up(gs, x, c, l, a, q, v, z, s, u, p, r, le, Do2.output(gs, p, x, fine, a, z, s, q, l, ag, fd, c, bl, u, w, good, holds, (live, (frame, Own.bytes.nil(c, a))), need), o => ends(r, p, o)))

# A value that is no request
# --------------------------

def halt.ends(bs: Maybe<&2, List<&2, Word(8n)>>, +gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +l: Mr.Lw, +a: Nat, +q: Nt.Ins, +v: Fl.Val, +p: Nat, +r: Nt.Res, eb: {Fs.Val.bytes(v) == bs : Maybe<&2, List<&2, Word(8n)>>}, ask: {Fs.Val.ask(Fs.Val.live(v)) == Fs.Turn.none{} : Fs.Turn}, o: Do2.Ends(gs, x, h, l, a, None{}, Nt.Status.ok(), q, Nil{}, bs, Ds.Val.size(v), Gc.Tree.words(Re.Tree.of(v)), p, r)) -> Ended(gs, x, h, l, a, q, Fs.Val.turn(v), 1n+Ds.Val.size(v), Gc.Tree.words(Re.Tree.of(v)), 1n+p, r):
  match bs:
    case Some{+cs}:
      %Equal.sym(Fs.Turn, Fs.Val.turn(v), Fs.Turn.halt{cs}, Own.turn.some(v, cs, eb)) : Ended(gs, x, h, l, a, q, _, 1n+Ds.Val.size(v), Gc.Tree.words(Re.Tree.of(v)), 1n+p, r)
      reached.up(gs, x, h, l, a, None{}, Nt.Status.ok(), q, cs, Ds.Val.size(v), Ds.Val.size(v), Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(v)), p, r, K.le.refl(Ds.Val.size(v)), K.le.refl(Gc.Tree.words(Re.Tree.of(v))), o)
    case None{}:
      %Equal.sym(Fs.Turn, Fs.Val.turn(v), Fs.Turn.none{}, Own.turn.none(v, Fs.Turn.none{}, eb, ask)) : Ended(gs, x, h, l, a, q, _, 1n+Ds.Val.size(v), Gc.Tree.words(Re.Tree.of(v)), 1n+p, r)
      o

# A request
# ---------

def ask.ends(bs: Maybe<&2, List<&2, Word(8n)>>, +gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +l: Mr.Lw, +a: Nat, +q: Nt.Ins, +v: Fl.Val, +u: Fl.Val, +b: Fl.Val, +good: Ss.T(Fl.Val.is_term(b) && Re.Val.is_good(b, Re.Place.value{})), +p: Nat, +r: Nt.Res, +le: Gc.Le(Ds.Val.size(u), Ds.Val.size(v)), +tt: Gc.Le(Gc.Tree.words(Re.Tree.of(u)), Gc.Tree.words(Re.Tree.of(v))), ea: {Fs.Val.bytes(u) == bs : Maybe<&2, List<&2, Word(8n)>>}, eb: {Fs.Val.bytes(v) == None{} : Maybe<&2, List<&2, Word(8n)>>}, ask: {Fs.Val.ask(Fs.Val.live(v)) == Fs.Ask.if(True{}, Fs.Val.bytes(u), b) : Fs.Turn},
  o: Do2.Ends(gs, x, h, l, a, Some{Re.Tree.of(b)}, Nt.Status.more(), q, Nil{}, bs, Ds.Val.size(u), Gc.Tree.words(Re.Tree.of(u)), p, r)) -> Ended(gs, x, h, l, a, q, Fs.Val.turn(v), 1n+Ds.Val.size(v), Gc.Tree.words(Re.Tree.of(v)), 1n+p, r):
  match bs:
    case Some{+cs}:
      %Equal.sym(Fs.Turn, Fs.Val.turn(v), Fs.Turn.ask{cs, b}, Own.turn.none(v, Fs.Turn.ask{cs, b}, eb, Equal.trans(Fs.Turn, Fs.Val.ask(Fs.Val.live(v)), Fs.Ask.if(True{}, Fs.Val.bytes(u), b), Fs.Turn.ask{cs, b}, ask, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Fs.Turn, m => Fs.Ask.if(True{}, m, b), Fs.Val.bytes(u), Some{cs}, ea)))) : Ended(gs, x, h, l, a, q, _, 1n+Ds.Val.size(v), Gc.Tree.words(Re.Tree.of(v)), 1n+p, r)
      (good, reached.up(gs, x, h, l, a, Some{Re.Tree.of(b)}, Nt.Status.more(), q, cs, Ds.Val.size(u), Ds.Val.size(v), Gc.Tree.words(Re.Tree.of(u)), Gc.Tree.words(Re.Tree.of(v)), p, r, le, tt, o))
    case None{}:
      %Equal.sym(Fs.Turn, Fs.Val.turn(v), Fs.Turn.none{}, Own.turn.none(v, Fs.Turn.none{}, eb, Equal.trans(Fs.Turn, Fs.Val.ask(Fs.Val.live(v)), Fs.Ask.if(True{}, Fs.Val.bytes(u), b), Fs.Turn.none{}, ask, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Fs.Turn, m => Fs.Ask.if(True{}, m, b), Fs.Val.bytes(u), None{}, ea)))) : Ended(gs, x, h, l, a, q, _, 1n+Ds.Val.size(v), Gc.Tree.words(Re.Tree.of(v)), 1n+p, r)
      o

# another word in Reg.next
def keep.kept(c: Ss.Here, -w: Nt.Wd, +l: Mr.Lw) -> Mr.Kept(c, Own.Here.keep(c, w), l):
  match c l:
    case Ss.Here{+m, _, _, +new, +old} Mr.Lw{_, _}:
      (Ah.keeps.refl(m, new, old), {==})

def keep.below(c: Ss.Here, -w: Nt.Wd, l: Mr.Lw, b: Mr.Below(c, l)) -> Mr.Below(Own.Here.keep(c, w), l):
  match c l:
    case Ss.Here{_, Gc.Regs{_, _, _, _, _, _, _, _}, _, _, _} Mr.Lw{_, _}:
      b

# the value goes to Rt.output
def halt.goal(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +q: Nt.Ins, +l: Mr.Lw, +ag: Mr.Same.funs(gs, x), +fd: Do2.Found(gs, q), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +c: Ss.Here, +live: Ss.Here.live(x, c), +bl: Mr.Below(c, l), +a: Nat, +frame: Dl.Frame(x, c, a, None{}), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +holds: Ss.Here.holds(c, Re.Tree.of(v), w), +ask: {Fs.Val.ask(Fs.Val.live(v)) == Fs.Turn.none{} : Fs.Turn}) -> Goal(gs, x, c, l, a, q, v, n, Mr.Runs(gs, n, Own.Out.code(Own.Layout.of(x), Rt.L(0n), Nt.Status.ok()), [w, v0, u], c)):
  out.goal(gs, n, x, fine, q, l, ag, fd, v, None{}, v, good, c, live, bl, a, frame, [w, v0, u], Rt.L(0n), w, Nt.Status.ok(), Rk.exp.loc(c, 0n, [w, v0, u], w, {==}), holds, need, K.le.refl(Ds.Val.size(v)), +r => +p => o => halt.ends(Fs.Val.bytes(v), gs, x, c, l, a, q, v, p, r, {==}, ask, o))

# A request
# ---------

# the two fields, and Reg.next
def ask.run(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +c: Ss.Here, +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, e3: {Nt.State.exp(Ss.Here.state(c), Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 0n}, [w, v0, u]) == Some{w3} : Maybe<&2, Nt.Wd>}, e4: {Nt.State.exp(Ss.Here.state(c), Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, [w, v0, u, w3]) == Some{w4} : Maybe<&2, Nt.Wd>}) ->
  {Mr.Runs(gs, n, Own.Ask.code(Own.Layout.of(x)), [w, v0, u], c) == Mr.Runs(gs, n, Own.Out.code(Own.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Own.Here.keep(c, w4)) : Nt.Res}:
  %Own.keep.state(c, w4) : {Mr.Runs(gs, n, Own.Ask.code(Own.Layout.of(x)), [w, v0, u], c) == Nt.Ins.run(n, Own.Out.code(Own.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], _, gs) : Nt.Res}
  Equal.trans(Nt.Res, Mr.Runs(gs, n, Own.Ask.code(Own.Layout.of(x)), [w, v0, u], c), Mr.Runs(gs, n, Nt.Ins.let{Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), Own.Out.code(Own.Layout.of(x), Rt.L(3n), Nt.Status.more())}}, [w, v0, u, w3], c), Nt.Ins.run(n, Own.Out.code(Own.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Nt.State.set(Ss.Here.state(c), Nt.Reg.next(), w4), gs),
    Sr.run.let(n, Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 0n}, Nt.Ins.let{Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), Own.Out.code(Own.Layout.of(x), Rt.L(3n), Nt.Status.more())}}, [w, v0, u], Ss.Here.state(c), gs, w3, e3),
    Equal.trans(Nt.Res, Mr.Runs(gs, n, Nt.Ins.let{Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), Own.Out.code(Own.Layout.of(x), Rt.L(3n), Nt.Status.more())}}, [w, v0, u, w3], c), Mr.Runs(gs, n, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), Own.Out.code(Own.Layout.of(x), Rt.L(3n), Nt.Status.more())}, [w, v0, u, w3, w4], c), Nt.Ins.run(n, Own.Out.code(Own.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Nt.State.set(Ss.Here.state(c), Nt.Reg.next(), w4), gs),
      Sr.run.let(n, Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), Own.Out.code(Own.Layout.of(x), Rt.L(3n), Nt.Status.more())}, [w, v0, u, w3], Ss.Here.state(c), gs, w4, e4),
      Rk.run.set(n, Nt.Reg.next(), Rt.L(4n), Own.Out.code(Own.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Ss.Here.state(c), gs, w4, Rk.exp.loc(c, 4n, [w, v0, u, w3, w4], w4, {==}))))

# the request goes to Rt.output, with f1 in Reg.next
def ask.last(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +q: Nt.Ins, +l: Mr.Lw, +ag: Mr.Same.funs(gs, x), +fd: Do2.Found(gs, q), +n: Nat, +v: Fl.Val, +c: Ss.Here, +live: Ss.Here.live(x, c), +bl: Mr.Below(c, l), +a: Nat, +frame: Dl.Frame(x, c, a, None{}), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +f0: Fl.Val, +f1: Fl.Val, +w3: Nt.Wd, +w4: Nt.Wd, h3: Ss.Here.holds(c, Re.Tree.of(f0), w3), h4: Ss.Here.holds(c, Re.Tree.of(f1), w4), p0: Dp.Field(f0, v), p1: Dp.Field(f1, v),
  t: Gc.And({Fs.Val.bytes(v) == None{} : Maybe<&2, List<&2, Word(8n)>>}, {Fs.Val.ask(Fs.Val.live(v)) == Fs.Ask.if(True{}, Fs.Val.bytes(f0), f1) : Fs.Turn})) -> Goal(gs, x, c, l, a, q, v, n, Mr.Runs(gs, n, Own.Out.code(Own.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Own.Here.keep(c, w4))):
  match p0 p1 t:
    case Tuple{g0, Tuple{+s0, +l0}} Tuple{g1, _} Tuple{eb, ask}:
      goal.kept(gs, x, c, Own.Here.keep(c, w4), l, a, q, v, n, Mr.Runs(gs, n, Own.Out.code(Own.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Own.Here.keep(c, w4)), keep.kept(c, w4, l),
      out.goal(gs, n, x, fine, q, l, ag, fd, v, Some{Re.Tree.of(f1)}, f0, g0, Own.Here.keep(c, w4), Own.keep.live(x, c, w4, live), keep.below(c, w4, l, bl), a, Own.keep.frame(x, c, a, w4, Re.Tree.of(f1), frame, h4), [w, v0, u, w3, w4], Rt.L(3n), w3, Nt.Status.more(), Rk.exp.loc(Own.Here.keep(c, w4), 3n, [w, v0, u, w3, w4], w3, {==}), Own.keep.holds(c, w4, Re.Tree.of(f0), w3, h3),
        Do.need.less(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(f0)), Own.le.less(Gc.Tree.words(Re.Tree.of(f0)), Gc.Tree.words(Re.Tree.of(v)), l0), need), Own.le.less(Ds.Val.size(f0), Ds.Val.size(v), s0),
        +r => +p => o => ask.ends(Fs.Val.bytes(f0), gs, x, Own.Here.keep(c, w4), l, a, q, v, f0, f1, g1, p, r, Own.le.less(Ds.Val.size(f0), Ds.Val.size(v), s0), Own.le.less(Gc.Tree.words(Re.Tree.of(f0)), Gc.Tree.words(Re.Tree.of(v)), l0), {==}, eb, ask, o)))

def ask.second(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +q: Nt.Ins, +l: Mr.Lw, +ag: Mr.Same.funs(gs, x), +fd: Do2.Found(gs, q), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +c: Ss.Here, +live: Ss.Here.live(x, c), +bl: Mr.Below(c, l), +a: Nat, +frame: Dl.Frame(x, c, a, None{}), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +k: List<&2, Word(8n)>, +f0: Fl.Val, +f1: Fl.Val, +ec: {Dr.Read(v) == Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}, +w3: Nt.Wd, e3: {Nt.State.exp(Ss.Here.state(c), Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 0n}, [w, v0, u]) == Some{w3} : Maybe<&2, Nt.Wd>}, h3: Ss.Here.holds(c, Re.Tree.of(f0), w3), p: Gc.And(Dp.Field(f0, v), Dp.Field(f1, v)), s: Sm.Field(c, [w, v0, u, w3], Rt.L(2n), Sn.Session.name.do(), 1n, f1)) -> Goal(gs, x, c, l, a, q, v, n, Mr.Runs(gs, n, Own.Ask.code(Own.Layout.of(x)), [w, v0, u], c)):
  match p s:
    case Tuple{p0, p1} Tuple{+w4, Tuple{e4, h4}}:
      goal.eq(gs, x, c, l, a, q, v, n, Mr.Runs(gs, n, Own.Ask.code(Own.Layout.of(x)), [w, v0, u], c), Mr.Runs(gs, n, Own.Out.code(Own.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Own.Here.keep(c, w4)), ask.run(gs, x, n, c, w, v0, u, w3, w4, e3, e4),
        ask.last(gs, x, fine, q, l, ag, fd, n, v, c, live, bl, a, frame, need, w, v0, u, f0, f1, w3, w4, h3, h4, p0, p1, Own.ask.turn(v, good, k, f0, f1, ec, ek)))

def ask.first(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +q: Nt.Ins, +l: Mr.Lw, +ag: Mr.Same.funs(gs, x), +fd: Do2.Found(gs, q), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +c: Ss.Here, +live: Ss.Here.live(x, c), +bl: Mr.Below(c, l), +a: Nat, +frame: Dl.Frame(x, c, a, None{}), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +opn: Co.Opened(c, Dr.Val.read(v), u), +k: List<&2, Word(8n)>, +f0: Fl.Val, +f1: Fl.Val, +ec: {Dr.Read(v) == Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}, +label: Ss.T(Nt.Label.is(Sv.View.label(Dr.Read(v)), Sn.Session.name.do())), +at1: {Fl.Val.at(Sm.View.fields(Dr.Read(v)), 1n) == Some{f1} : Maybe<&2, Fl.Val>}, s: Sm.Field(c, [w, v0, u], Rt.L(2n), Sn.Session.name.do(), 0n, f0)) -> Goal(gs, x, c, l, a, q, v, n, Mr.Runs(gs, n, Own.Ask.code(Own.Layout.of(x)), [w, v0, u], c)):
  match s:
    case Tuple{+w3, Tuple{e3, h3}}:
      ask.second(gs, x, fine, q, l, ag, fd, n, v, good, c, live, bl, a, frame, need, w, v0, u, k, f0, f1, ec, ek, w3, e3, h3, Do.fields.at(v, K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), k, f0, f1, ec, Own.do.known(k, ek)),
        Co.open.field(Dr.Val.read(v), 1n, x, fine, c, live, [w, v0, u, w3], Rt.L(2n), Sn.Session.name.do(), f1, u, Rk.exp.loc(c, 2n, [w, v0, u, w3], u, {==}), label, at1, {==}, opn))

# LEMMA: a request
def ask.goal(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +q: Nt.Ins, +l: Mr.Lw, +ag: Mr.Same.funs(gs, x), +fd: Do2.Found(gs, q), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +c: Ss.Here, +live: Ss.Here.live(x, c), +bl: Mr.Below(c, l), +a: Nat, +frame: Dl.Frame(x, c, a, None{}), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +opn: Co.Opened(c, Dr.Val.read(v), u), +k: List<&2, Word(8n)>, +f0: Fl.Val, +f1: Fl.Val, +ec: {Dr.Read(v) == Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}) -> Goal(gs, x, c, l, a, q, v, n, Mr.Runs(gs, n, Own.Ask.code(Own.Layout.of(x)), [w, v0, u], c)):
  +label = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : Ss.T(Nt.Label.is(Sv.View.label(_), Sn.Session.name.do())); ek) : Ss.T(Nt.Label.is(Sv.View.label(Dr.Read(v)), Sn.Session.name.do()))}
  +at0 = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Fl.Val.at(Sm.View.fields(_), 0n) == Some{f0} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.View.fields(Dr.Read(v)), 0n) == Some{f0} : Maybe<&2, Fl.Val>}}
  +at1 = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Fl.Val.at(Sm.View.fields(_), 1n) == Some{f1} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.View.fields(Dr.Read(v)), 1n) == Some{f1} : Maybe<&2, Fl.Val>}}
  ask.first(gs, x, fine, q, l, ag, fd, n, v, good, c, live, bl, a, frame, need, w, v0, u, opn, k, f0, f1, ec, ek, label, at1, Co.open.field(Dr.Val.read(v), 0n, x, fine, c, live, [w, v0, u], Rt.L(2n), Sn.Session.name.do(), f0, u, Rk.exp.loc(c, 2n, [w, v0, u], u, {==}), label, at0, {==}, opn))

# Both cases
# ----------

def exact.if(+gs: Cl.Funs(), +n: Nat, +j: List<&2, Word(8n)>, +l: Nat, +i: Nat, +e: Nt.Ins, +f: Nt.Ins, +ls: List<&2, Nt.Wd>, +c: Ss.Here, +u: Fl.Val, +w: Nt.Wd, g: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}, +nn: {Sl.Tree.named(j) == Sl.Tree.none{} : Sl.Tree}, o: Co.Opened(c, u, w)) ->
  {Mr.Runs(gs, n, Rt.If.ctor(j, l, Rt.L(i), e, f), ls, c) == Mr.Runs(gs, n, Sr.Pick(Co.Is.exact(Fl.Val.view(u), j, l), e, f), ls, c) : Nt.Res}:
  Sr.run.if(n, Co.Is.exact(Fl.Val.view(u), j, l), Nt.Test.exact{j, l}, Rt.L(i), Sl.Exp.any(), e, f, ls, Ss.Here.state(c), gs, Rk.test.one(c, Nt.Test.exact{j, l}, Rt.L(i), ls, w, Co.Is.exact(Fl.Val.view(u), j, l), Rk.exp.loc(c, i, ls, w, g), Co.open.exact(u, c, w, j, l, nn, o)))

def open.eq(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, -b: Bool, +v: Fl.Val, +c: Ss.Here, +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, opn: Co.Opened(c, Dr.Val.read(v), u), e: {Co.Is.exact(Dr.Read(v), Sn.Session.name.do(), 2n) == b : Bool}) ->
  {Mr.Runs(gs, n, Own.Open.code(Own.Layout.of(x)), [w, v0, u], c) == Mr.Runs(gs, n, Sr.Pick(b, Own.Ask.code(Own.Layout.of(x)), Own.Out.code(Own.Layout.of(x), Rt.L(0n), Nt.Status.ok())), [w, v0, u], c) : Nt.Res}:
  %e : {Mr.Runs(gs, n, Own.Open.code(Own.Layout.of(x)), [w, v0, u], c) == Mr.Runs(gs, n, Sr.Pick(_, Own.Ask.code(Own.Layout.of(x)), Own.Out.code(Own.Layout.of(x), Rt.L(0n), Nt.Status.ok())), [w, v0, u], c) : Nt.Res}
  exact.if(gs, n, Sn.Session.name.do(), 2n, 2n, Own.Ask.code(Own.Layout.of(x)), Own.Out.code(Own.Layout.of(x), Rt.L(0n), Nt.Status.ok()), [w, v0, u], c, Dr.Val.read(v), u, {==}, {==}, opn)

def case.goal(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +q: Nt.Ins, +l: Mr.Lw, +ag: Mr.Same.funs(gs, x), +fd: Do2.Found(gs, q), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +c: Ss.Here, +live: Ss.Here.live(x, c), +bl: Mr.Below(c, l), +a: Nat, +frame: Dl.Frame(x, c, a, None{}), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +holds: Ss.Here.holds(c, Re.Tree.of(v), w), +opn: Co.Opened(c, Dr.Val.read(v), u), s: Dc.Ask.case(Dr.Read(v))) -> Goal(gs, x, c, l, a, q, v, n, Mr.Runs(gs, n, Own.Open.code(Own.Layout.of(x)), [w, v0, u], c)):
  match s:
    case Inl{Tuple{+k, Tuple{+f0, Tuple{+f1, Tuple{+ec, ek1}}}}}:
      +ek = {ek1 : {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}}
      goal.eq(gs, x, c, l, a, q, v, n, Mr.Runs(gs, n, Own.Open.code(Own.Layout.of(x)), [w, v0, u], c), Mr.Runs(gs, n, Own.Ask.code(Own.Layout.of(x)), [w, v0, u], c),
        open.eq(gs, x, n, True{}, v, c, w, v0, u, opn, (%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Co.Is.exact(_, Sn.Session.name.do(), 2n) == True{} : Bool}; Dc.two.exact(k, Sn.Session.name.do(), f0, f1, ek))), ask.goal(gs, x, fine, q, l, ag, fd, n, v, good, c, live, bl, a, frame, need, w, v0, u, opn, k, f0, f1, ec, ek))
    case Inr{Tuple{e1, e2}}:
      goal.eq(gs, x, c, l, a, q, v, n, Mr.Runs(gs, n, Own.Open.code(Own.Layout.of(x)), [w, v0, u], c), Mr.Runs(gs, n, Own.Out.code(Own.Layout.of(x), Rt.L(0n), Nt.Status.ok()), [w, v0, u], c), open.eq(gs, x, n, False{}, v, c, w, v0, u, opn, e1),
        halt.goal(gs, x, fine, q, l, ag, fd, n, v, good, c, live, bl, a, frame, need, w, v0, u, holds, Equal.trans(Fs.Turn, Fs.Val.ask(Fs.Val.live(v)), Da.Ask.of(Dr.Read(v)), Fs.Turn.none{}, Da.ask.read(v, K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good)), e2)))

# the value is read as a constructor
def open.goal(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +q: Nt.Ins, +l: Mr.Lw, +ag: Mr.Same.funs(gs, x), +fd: Do2.Found(gs, q), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, +live: Ss.Here.live(x, h), +bl: Mr.Below(h, l), +a: Nat, +frame: Dl.Frame(x, h, a, None{}), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +r: Nt.Res, g: Co2.Goes(gs, x, h, a, 0n, l, n, Own.Open.code(Own.Layout.of(x)), [w, v0], Dr.Val.read(v), r)) -> Goal(gs, x, h, l, a, q, v, n, r):
  match g:
    case Inl{Tuple{e, lt}}:
      Inl{(e, Own.steps.few(n, Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), lt))}
    case Inr{Tuple{+m, Tuple{+u, Tuple{e, Tuple{+both, opn}}}}}:
      +keeps = L.fst(Ds.Here.keeps(h, m, a, 0n), Mr.Stay(h, Ds.Here.with(h, m), l), both)
      +c = Ds.Here.with(h, m)
      +later = {Dl.later.same(h, m, a, 0n, keeps) : Dl.Later(h, c)}
      goal.eq(gs, x, h, l, a, q, v, n, r, Mr.Runs(gs, n, Own.Open.code(Own.Layout.of(x)), [w, v0, u], c), e, goal.kept(gs, x, h, c, l, a, q, v, n, Mr.Runs(gs, n, Own.Open.code(Own.Layout.of(x)), [w, v0, u], c), Mr.kept.later(h, c, l, Mr.later.with(h, m, a, 0n, l, both)),
        case.goal(gs, x, fine, q, l, ag, fd, n, v, good, c, Dl.live.with(x, h, m, a, 0n, keeps, live), Mr.below.later(h, c, l, later, bl), a, Dl.later.frame(x, h, c, a, None{}, later, frame), need, w, v0, u,
        Dl.later.holds(h, c, Re.Tree.of(v), w, later, holds), opn, Dc.ask.case(Dr.Read(v), Dc.read.good(v, K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good))))))

# LEMMA: the run of Rt.done
def done.goal(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +q: Nt.Ins, +l: Mr.Lw, +ag: Mr.Same.funs(gs, x), +fd: Do2.Found(gs, q), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, +live: Ss.Here.live(x, h), +bl: Mr.Below(h, l), +a: Nat, +frame: Dl.Frame(x, h, a, None{}), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w)) -> Goal(gs, x, h, l, a, q, v, n, Mr.Runs(gs, n, Own.Done.code(Own.Layout.of(x)), [w, v0], h)):
  open.goal(gs, x, fine, q, l, ag, fd, n, v, good, h, live, bl, a, frame, need, w, v0, holds, Mr.Runs(gs, n, Own.Done.code(Own.Layout.of(x)), [w, v0], h),
    Co2.open.run(gs, x, fine, h, live, Dl.frame.spare(x, h, a, None{}, frame), v, K.and.l(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), w, holds, a, 0n, Ds.past.apart(h, a, 0n, Dl.frame.past(x, h, a, None{}, frame)), l, bl, ag, n, Rt.L(0n), Own.Open.code(Own.Layout.of(x)), [w, v0], Rk.exp.loc(h, 0n, [w, v0], w, {==})))
