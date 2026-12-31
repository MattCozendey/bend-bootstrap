# selection: the last call of a turn
# ==================================
#
# Rt.done ends the turn as Flow does (law ends, done_spec.bend). It reads its value as a
# constructor. For Do{req, k} it puts k in Reg.next and calls Rt.output with req. Any other value
# goes to Rt.output itself, which ends the turn (law output, done_goal.bend).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_free.bend as Gf
import ../../Runtime/proofs/gc_write.bend as Wr
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_begin.bend as Sb
import ./sim_take.bend as Tk
import ./sim_arm.bend as Sm
import ./sim_val.bend as Sv
import ./rt_kit.bend as Rk
import ./rt_fields.bend as Rf
import ./done_spec.bend as Ds
import ./done_read.bend as Dr
import ./done_ask.bend as Da
import ./done_parts.bend as Dp
import ./done_later.bend as Dl
import ./done_grow.bend as Dg
import ./done_cases.bend as Dc
import ./done_goal.bend as Dn
import ./done_loop.bend as Do
import ./ctor_open.bend as Co
import ./byte.bend as Bt
import ../../../Shared/proofs/nums.bend as Nu

# The code
# --------

def Layout.of(x: Ss.Fix) -> Rt.Layout:
  match x:
    case Ss.Fix{y, _, _, _, _}:
      y

# call Rt.output with the word of e, and the status s for the end of the turn
def Out.code(+y: Rt.Layout, +e: Nt.Exp, +s: Nt.Wd) -> Nt.Ins:
  Rt.Go(Rt.Rt.output(), [e, Rt.Exp.free(y), Rt.N(0n), Rt.W(s)])

# the local 2 is Do{req, k}
def Ask.code(+y: Rt.Layout) -> Nt.Ins:
  Nt.Ins.let{Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 0n}, Nt.Ins.let{Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), Out.code(y, Rt.L(3n), Nt.Status.more())}}}

def Open.code(+y: Rt.Layout) -> Nt.Ins:
  Rt.If.ctor(Sn.Session.name.do(), 2n, Rt.L(2n), Ask.code(y), Out.code(y, Rt.L(0n), Nt.Status.ok()))

def Done.code(+y: Rt.Layout) -> Nt.Ins:
  Rt.Ctor(Rt.L(0n), Open.code(y))

def done.found(x: Ss.Fix) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Sl.Rt.done()}) == Some{Nt.Fun{Nt.Fn.rt{Sl.Rt.done()}, 2n, Done.code(Layout.of(x))}} : Maybe<&2, Nt.Fun>}:
  match x:
    case Ss.Fix{_, _, _, _, _}:
      {==}

# Where the bytes go
# ------------------

def Free.at(x: Ss.Fix, h: Ss.Here) -> Nat:
  match x h:
    case Ss.Fix{+y, _, _, _, _} Ss.Here{_, +r, _, _, _}:
      Hp.Regs.free(y, r)

# in the nursery hp is below the old space, and the bytes go past this space
def nursery.sum(+room: Nat, +hp: Nat, +lim: Nat, +spare: Nat, +old: Nat, +top: Nat, +b: Gc.Le(room, spare), +c: Gc.Le(hp, lim), +e: Gc.Le(Nat.add(spare, lim), old), +t: Gc.Le(old, top)) -> Gc.Le(Nat.add(room, hp), top):
  L.lin([room, hp, lim, spare, old, top], L.P{L.V{0n}, L.V{1n}}, L.V{5n}, [L.F{L.V{0n}, L.V{3n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.P{L.V{3n}, L.V{2n}}, L.V{4n}}, L.F{L.V{4n}, L.V{5n}}], (b, (c, (e, (t, Unit{})))), {==})

def lim.old(+y: Rt.Layout, +fine: Gc.Layout.fine(y)) -> Gc.Le(Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y)), Rt.Layout.old(y)):
  (_, (_, (n, _))) = fine
  L.le.eq(Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y)), Rt.Layout.old(y), K.le.sub(Rt.Layout.spare(y), Rt.Layout.old(y), K.le.trans(Rt.Layout.spare(y), Rt.Layout.nursery(y), Rt.Layout.old(y), n, L.le.up(Rt.Layout.start(y), Rt.Layout.nursery(y)))))

def free.le(+y: Rt.Layout, r: Gc.Regs, -small: Bool, +a: Nat, e: {Hp.Regs.is_small(y, r) == small : Bool}, h: Gc.Le(a, Bool.pick(Nat, small, Gf.Regs.top(r), Nat.add(Rt.Layout.spare(y), Gc.Regs.hp(r))))) -> Gc.Le(a, Hp.Regs.free(y, r)):
  %Equal.sym(Nat, Hp.Regs.free(y, r), Bool.pick(Nat, small, Gf.Regs.top(r), Nat.add(Rt.Layout.spare(y), Gc.Regs.hp(r))), Gf.free.of(y, r, small, e)) : Gc.Le(a, _)
  h

def spare.room(+y: Rt.Layout, fine: Gc.Layout.fine(y)) -> Gc.Le(Fl.Split.room(), Rt.Layout.spare(y)):
  (_, (s, _)) = fine
  s

def spare.here(+y: Rt.Layout, +fine: Gc.Layout.fine(y), r: Gc.Regs, room: Gc.Regs.room(r, 0n)) -> Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r)):
  match r:
    case Gc.Regs{+hp, +lim, _, _, _, _, _, _}:
      L.le.both(Fl.Split.room(), Rt.Layout.spare(y), hp, lim, spare.room(y, fine), room)

def past.free(+y: Rt.Layout, +fine: Gc.Layout.fine(y), r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Gc.Regs.fit(y, r, new, old), +room: Gc.Regs.room(r, 0n)) -> Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.free(y, r)):
  match r fit:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inl{in}:
      (el, (_, (_, (fo, _)))) = in
      +rs = {Gc.Regs{hp, lim, from, to, top, full, end, next} : Gc.Regs}
      free.le(y, rs, True{}, Nat.add(Fl.Split.room(), hp), Wr.small.yes(y, rs, new, old, in),
        nursery.sum(Fl.Split.room(), hp, lim, Rt.Layout.spare(y), Rt.Layout.old(y), top, spare.room(y, fine), room, (%Equal.sym(Nat, lim, Rt.Layout.lim(y), el) : Gc.Le(Nat.add(Rt.Layout.spare(y), _), Rt.Layout.old(y)); lim.old(y, fine)), Wr.old.le(from, to, old, Rt.Layout.old(y), top, fo)))
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inr{in}:
      +rs = {Gc.Regs{hp, lim, from, to, top, full, end, next} : Gc.Regs}
      free.le(y, rs, False{}, Nat.add(Fl.Split.room(), hp), Wr.small.no(y, fine, rs, new, old, in), L.le.both(Fl.Split.room(), Rt.Layout.spare(y), hp, hp, spare.room(y, fine), K.le.refl(hp)))

# LEMMA: what Rt.output asks for is so at the end of a turn, but for Reg.next
def frame(x: Ss.Fix, fine: Ss.Fix.fine(x), h: Ss.Here, tight: Ss.Here.tight(x, h)) -> Dl.Frame(x, h, Free.at(x, h), None{}):
  match x fine h tight:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Tuple{+live, +room}:
      (spare.here(y, layout, r, room), (past.free(y, layout, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live)), room), ({==}, Unit{})))

# Reg.next
# --------

# c with the word w in Reg.next
def Here.keep(c: Ss.Here, w: Nt.Wd) -> Ss.Here:
  match c:
    case Ss.Here{m, r, g, new, old}:
      Ss.Here{m, Hp.Regs.keep(r, w), g, new, old}

def keep.state(c: Ss.Here, +w: Nt.Wd) -> {Nt.State.set(Ss.Here.state(c), Nt.Reg.next(), w) == Ss.Here.state(Here.keep(c, w)) : Nt.State}:
  match c:
    case Ss.Here{+m, +r, +g, _, _}:
      Hp.set.next(m, r, g, w)

def keep.live(x: Ss.Fix, c: Ss.Here, +w: Nt.Wd, +live: Ss.Here.live(x, c)) -> Ss.Here.live(x, Here.keep(c, w)):
  match x c:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old}:
      Sh.live.in(y, q, max, st, ps, m, Hp.Regs.keep(r, w), g, new, old, Hp.next(y, q, max, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live), w), Sh.live.flats(y, q, max, st, ps, m, r, g, new, old, live))

def keep.holds(c: Ss.Here, -w: Nt.Wd, +z: Gc.Tree, +u: Nt.Wd, h: Ss.Here.holds(c, z, u)) -> Ss.Here.holds(Here.keep(c, w), z, u):
  match c:
    case Ss.Here{_, _, _, _, _}:
      h

def keep.frame(x: Ss.Fix, c: Ss.Here, +a: Nat, +w: Nt.Wd, +t: Gc.Tree, f: Dl.Frame(x, c, a, None{}), h: Ss.Here.holds(c, t, w)) -> Dl.Frame(x, Here.keep(c, w), a, Some{t}):
  match x c f:
    case Ss.Fix{+y, _, _, _, _} Ss.Here{+m, Gc.Regs{_, _, _, _, _, _, _, _}, _, +new, +old} Tuple{s, Tuple{p, Tuple{e, _}}}:
      (s, (p, (e, h)))

# The call of Rt.output
# ---------------------

def free.exp(x: Ss.Fix, fine: Ss.Fix.fine(x), c: Ss.Here, live: Ss.Here.live(x, c), +a: Nat, +ls: List<&2, Nt.Wd>, e: Dl.Here.free(x, c, a)) -> {Nt.State.exp(Ss.Here.state(c), Rt.Exp.free(Layout.of(x)), ls) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}:
  match x fine c:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      %e : {Nt.State.exp(Hp.State.of(m, r, g), Rt.Exp.free(y), ls) == Some{Nt.Wd.adr{_}} : Maybe<&2, Nt.Wd>}
      Hp.free(y, layout, q, max, m, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live), ls)

def out.exps(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +c: Ss.Here, +live: Ss.Here.live(x, c), +a: Nat, +free: Dl.Here.free(x, c, a), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +w: Nt.Wd, +s: Nt.Wd, +ev: {Nt.State.exp(Ss.Here.state(c), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exps(Ss.Here.state(c), [e, Rt.Exp.free(Layout.of(x)), Rt.N(0n), Rt.W(s)], ls) == Some{[w, Nt.Wd.adr{a}, Nt.Wd.num{0n}, s]} : Maybe<&2, List<&2, Nt.Wd>>}:
  Rk.exps.con(c, e, [Rt.Exp.free(Layout.of(x)), Rt.N(0n), Rt.W(s)], ls, w, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, s], ev,
    Rk.exps.con(c, Rt.Exp.free(Layout.of(x)), [Rt.N(0n), Rt.W(s)], ls, Nt.Wd.adr{a}, [Nt.Wd.num{0n}, s], free.exp(x, fine, c, live, a, ls, free),
      Rk.exps.two(c, Rt.N(0n), Rt.W(s), ls, Nt.Wd.num{0n}, s, Rk.exp.imm(c, Nt.Wd.num{0n}, ls), Rk.exp.imm(c, s, ls))))

def out.run(+p: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +c: Ss.Here, +live: Ss.Here.live(x, c), +a: Nat, +free: Dl.Here.free(x, c, a), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +w: Nt.Wd, +s: Nt.Wd, +ev: {Nt.State.exp(Ss.Here.state(c), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Rf.Runs(x, 1n+p, Out.code(Layout.of(x), e, s), ls, c) == Ss.Helper.run(x, p, Rt.Rt.output(), [w, Nt.Wd.adr{a}, Nt.Wd.num{0n}, s], c) : Nt.Res}:
  Sr.run.jump(p, Nt.Fn.rt{Rt.Rt.output()}, [e, Rt.Exp.free(Layout.of(x)), Rt.N(0n), Rt.W(s)], ls, Ss.Here.state(c), Ss.Fix.fs(x), [w, Nt.Wd.adr{a}, Nt.Wd.num{0n}, s], out.exps(x, fine, c, live, a, free, ls, e, w, s, ev))

# How the run ends
# ----------------

def le.less(+a: Nat, +b: Nat, h: Gc.Le(1n+a, b)) -> Gc.Le(a, b):
  K.le.trans(a, 1n+a, b, L.le.up(1n, a), h)

# the run r of n steps ends the turn whose last value is v, or it takes more steps
def Goal(+x: Ss.Fix, +v: Fl.Val, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Ds.Done.steps(Ss.Fix.max(x), v), n, r), Gc.Alt(Ds.Ends.full(x, r), Ds.Ended(x, Fs.Val.turn(v), r)))

def goal.eq(-x: Ss.Fix, -v: Fl.Val, -n: Nat, -r: Nt.Res, -r2: Nt.Res, e: {r == r2 : Nt.Res}, g: Goal(x, v, n, r2)) -> Goal(x, v, n, r):
  %Equal.sym(Nt.Res, r, r2, e) : Goal(x, v, n, _)
  g

# n steps after the first one. a, b: the parts of the output and of v, s: the steps of a grow
def steps.next(+a: Nat, +b: Nat, +n: Nat, +s: Nat, le: Gc.Le(a, b), lt: Gc.Lt(n, Nat.add(a, Nat.add(Nu.n255(), s)))) -> Gc.Lt(1n+n, Nat.add(b, Nat.add(Nu.n256(), s))):
  K.le.lt(1n+n, Nat.add(b, Nat.add(Nu.n256(), s)), L.lin([a, b, n, s], L.P{L.C{2n}, L.V{2n}}, L.P{L.V{1n}, L.P{L.C{Nu.n256()}, L.V{3n}}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{2n}}, L.P{L.V{0n}, L.P{L.C{Nu.n255()}, L.V{3n}}}}],
    (le, (K.lt.le(n, Nat.add(a, Nat.add(Nu.n255(), s)), lt), Unit{})), {==}))

def steps.few(+n: Nat, +b: Nat, +s: Nat, lt: Gc.Lt(n, 1n+s)) -> Gc.Lt(n, Nat.add(b, Nat.add(Nu.n256(), s))):
  K.le.lt(n, Nat.add(b, Nat.add(Nu.n256(), s)), L.lin([n, b, s], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.C{Nu.n256()}, L.V{2n}}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{2n}}}], (K.lt.le(n, 1n+s, lt), Unit{}), {==}))

# u: the list that Rt.output takes, v itself or its request
def goal.up(+x: Ss.Fix, +v: Fl.Val, +z: Maybe<&2, Gc.Tree>, +s: Nt.Wd, +u: Fl.Val, +n: Nat, +r: Nt.Res, le: Gc.Le(Ds.Val.size(u), Ds.Val.size(v)), g: Dn.Goal(x, z, s, Nil{}, u, n, r), ends: (Dn.Out(x, z, s, Nil{}, Fs.Val.bytes(u), r) -> Ds.Ended(x, Fs.Val.turn(v), r))) -> Goal(x, v, 1n+n, r):
  match g:
    case Inl{Tuple{e, lt}}:
      Inl{(e, steps.next(Ds.Val.size(u), Ds.Val.size(v), n, Gc.Steps(Ss.Fix.max(x)), le, lt))}
    case Inr{Inl{f}}:
      Inr{Inl{f}}
    case Inr{Inr{o}}:
      Inr{Inr{ends(o)}}

def bytes.nil(c: Ss.Here, -a: Nat) -> Dl.Here.bytes(c, a, Nil{}):
  match c:
    case Ss.Here{_, _, _, _, _}:
      ({==}, Unit{})

# LEMMA: the call of Rt.output ends the turn, when what this function gives does
def out.goal(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +v: Fl.Val, +z: Maybe<&2, Gc.Tree>, +u: Fl.Val, +good: Ss.T(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{})), +c: Ss.Here, +live: Ss.Here.live(x, c), +a: Nat, +frame: Dl.Frame(x, c, a, z), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +w: Nt.Wd, +s: Nt.Wd, +ev: {Nt.State.exp(Ss.Here.state(c), e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  +holds: Ss.Here.holds(c, Re.Tree.of(u), w), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(u))), +le: Gc.Le(Ds.Val.size(u), Ds.Val.size(v)), ends: (@+r: Nt.Res -> Dn.Out(x, z, s, Nil{}, Fs.Val.bytes(u), r) -> Ds.Ended(x, Fs.Val.turn(v), r))) ->
  Goal(x, v, n, Rf.Runs(x, n, Out.code(Layout.of(x), e, s), ls, c)):
  match n:
    case 0n:
      Inl{({==}, steps.few(0n, Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), {==}))}
    case 1n+(+p):
      +r = Ss.Helper.run(x, p, Rt.Rt.output(), [w, Nt.Wd.adr{a}, Nt.Wd.num{0n}, s], c)
      goal.eq(x, v, 1n+p, Rf.Runs(x, 1n+p, Out.code(Layout.of(x), e, s), ls, c), r, out.run(p, x, fine, c, live, a, Dl.frame.free(x, c, a, z, frame), ls, e, w, s, ev),
        goal.up(x, v, z, s, u, p, r, le, Dn.output(x, fine, a, z, s, c, (live, (frame, bytes.nil(c, a))), u, good, w, holds, need, p), ends(r)))

# A value that is no request
# --------------------------

def turn.some(+v: Fl.Val, +cs: List<&2, Word(8n)>, e: {Fs.Val.bytes(v) == Some{cs} : Maybe<&2, List<&2, Word(8n)>>}) -> {Fs.Val.turn(v) == Fs.Turn.halt{cs} : Fs.Turn}:
  Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Fs.Turn, b => Fs.Val.turn.of(b, v), Fs.Val.bytes(v), Some{cs}, e)

def turn.none(+v: Fl.Val, +t: Fs.Turn, e: {Fs.Val.bytes(v) == None{} : Maybe<&2, List<&2, Word(8n)>>}, ask: {Fs.Val.ask(Fs.Val.live(v)) == t : Fs.Turn}) -> {Fs.Val.turn(v) == t : Fs.Turn}:
  Equal.trans(Fs.Turn, Fs.Val.turn(v), Fs.Val.ask(Fs.Val.live(v)), t, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Fs.Turn, b => Fs.Val.turn.of(b, v), Fs.Val.bytes(v), None{}, e), ask)

def halt.ends(bs: Maybe<&2, List<&2, Word(8n)>>, +x: Ss.Fix, +v: Fl.Val, +r: Nt.Res, eb: {Fs.Val.bytes(v) == bs : Maybe<&2, List<&2, Word(8n)>>}, ask: {Fs.Val.ask(Fs.Val.live(v)) == Fs.Turn.none{} : Fs.Turn}, o: Dn.Out(x, None{}, Nt.Status.ok(), Nil{}, bs, r)) -> Ds.Ended(x, Fs.Val.turn(v), r):
  match bs o:
    case Some{+cs} Tuple{+k, Tuple{er, Tuple{rd, _}}}:
      %Equal.sym(Fs.Turn, Fs.Val.turn(v), Fs.Turn.halt{cs}, turn.some(v, cs, eb)) : Ds.Ended(x, _, r)
      (Ss.Here.state(k), (er, rd))
    case None{} Tuple{+s, er}:
      %Equal.sym(Fs.Turn, Fs.Val.turn(v), Fs.Turn.none{}, turn.none(v, Fs.Turn.none{}, eb, ask)) : Ds.Ended(x, _, r)
      (s, er)

def halt.goal(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +c: Ss.Here, +live: Ss.Here.live(x, c), +a: Nat, +frame: Dl.Frame(x, c, a, None{}), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +holds: Ss.Here.holds(c, Re.Tree.of(v), w), +ask: {Fs.Val.ask(Fs.Val.live(v)) == Fs.Turn.none{} : Fs.Turn}) -> Goal(x, v, n, Rf.Runs(x, n, Out.code(Layout.of(x), Rt.L(0n), Nt.Status.ok()), [w, v0, u], c)):
  out.goal(n, x, fine, v, None{}, v, good, c, live, a, frame, [w, v0, u], Rt.L(0n), w, Nt.Status.ok(), Rk.exp.loc(c, 0n, [w, v0, u], w, {==}), holds, need, K.le.refl(Ds.Val.size(v)), +r => o => halt.ends(Fs.Val.bytes(v), x, v, r, {==}, ask, o))

# A request
# ---------

def ask.ends(bs: Maybe<&2, List<&2, Word(8n)>>, +x: Ss.Fix, +v: Fl.Val, +a: Fl.Val, +b: Fl.Val, +good: Ss.T(Fl.Val.is_term(b) && Re.Val.is_good(b, Re.Place.value{})), +r: Nt.Res, ea: {Fs.Val.bytes(a) == bs : Maybe<&2, List<&2, Word(8n)>>}, eb: {Fs.Val.bytes(v) == None{} : Maybe<&2, List<&2, Word(8n)>>}, ask: {Fs.Val.ask(Fs.Val.live(v)) == Fs.Ask.if(True{}, Fs.Val.bytes(a), b) : Fs.Turn},
  o: Dn.Out(x, Some{Re.Tree.of(b)}, Nt.Status.more(), Nil{}, bs, r)) -> Ds.Ended(x, Fs.Val.turn(v), r):
  match bs o:
    case Some{+cs} Tuple{+k, Tuple{er, Tuple{rd, Tuple{lv, nx}}}}:
      %Equal.sym(Fs.Turn, Fs.Val.turn(v), Fs.Turn.ask{cs, b}, turn.none(v, Fs.Turn.ask{cs, b}, eb, Equal.trans(Fs.Turn, Fs.Val.ask(Fs.Val.live(v)), Fs.Ask.if(True{}, Fs.Val.bytes(a), b), Fs.Turn.ask{cs, b}, ask, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Fs.Turn, m => Fs.Ask.if(True{}, m, b), Fs.Val.bytes(a), Some{cs}, ea)))) : Ds.Ended(x, _, r)
      (k, (er, (rd, (lv, (nx, good)))))
    case None{} Tuple{+s, er}:
      %Equal.sym(Fs.Turn, Fs.Val.turn(v), Fs.Turn.none{}, turn.none(v, Fs.Turn.none{}, eb, Equal.trans(Fs.Turn, Fs.Val.ask(Fs.Val.live(v)), Fs.Ask.if(True{}, Fs.Val.bytes(a), b), Fs.Turn.none{}, ask, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Fs.Turn, m => Fs.Ask.if(True{}, m, b), Fs.Val.bytes(a), None{}, ea)))) : Ds.Ended(x, _, r)
      (s, er)

# the two fields, and Reg.next
def ask.run(+x: Ss.Fix, +n: Nat, +c: Ss.Here, +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, e3: {Nt.State.exp(Ss.Here.state(c), Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 0n}, [w, v0, u]) == Some{w3} : Maybe<&2, Nt.Wd>}, e4: {Nt.State.exp(Ss.Here.state(c), Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, [w, v0, u, w3]) == Some{w4} : Maybe<&2, Nt.Wd>}) ->
  {Rf.Runs(x, n, Ask.code(Layout.of(x)), [w, v0, u], c) == Rf.Runs(x, n, Out.code(Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Here.keep(c, w4)) : Nt.Res}:
  %keep.state(c, w4) : {Rf.Runs(x, n, Ask.code(Layout.of(x)), [w, v0, u], c) == Nt.Ins.run(n, Out.code(Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], _, Ss.Fix.fs(x)) : Nt.Res}
  Equal.trans(Nt.Res, Rf.Runs(x, n, Ask.code(Layout.of(x)), [w, v0, u], c), Rf.Runs(x, n, Nt.Ins.let{Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), Out.code(Layout.of(x), Rt.L(3n), Nt.Status.more())}}, [w, v0, u, w3], c), Nt.Ins.run(n, Out.code(Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Nt.State.set(Ss.Here.state(c), Nt.Reg.next(), w4), Ss.Fix.fs(x)),
    Sr.run.let(n, Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 0n}, Nt.Ins.let{Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), Out.code(Layout.of(x), Rt.L(3n), Nt.Status.more())}}, [w, v0, u], Ss.Here.state(c), Ss.Fix.fs(x), w3, e3),
    Equal.trans(Nt.Res, Rf.Runs(x, n, Nt.Ins.let{Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), Out.code(Layout.of(x), Rt.L(3n), Nt.Status.more())}}, [w, v0, u, w3], c), Rf.Runs(x, n, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), Out.code(Layout.of(x), Rt.L(3n), Nt.Status.more())}, [w, v0, u, w3, w4], c), Nt.Ins.run(n, Out.code(Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Nt.State.set(Ss.Here.state(c), Nt.Reg.next(), w4), Ss.Fix.fs(x)),
      Sr.run.let(n, Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), Out.code(Layout.of(x), Rt.L(3n), Nt.Status.more())}, [w, v0, u, w3], Ss.Here.state(c), Ss.Fix.fs(x), w4, e4),
      Rk.run.set(n, Nt.Reg.next(), Rt.L(4n), Out.code(Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Ss.Here.state(c), Ss.Fix.fs(x), w4, Rk.exp.loc(c, 4n, [w, v0, u, w3, w4], w4, {==}))))

def do.known(+k: List<&2, Word(8n)>, +ek: {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}) -> {Dp.Is.known(k) == True{} : Bool}:
  %Equal.sym(Bool, Sd.Name.is_eq(k, Sn.Session.name.do()), True{}, ek) : {Bool.or(Sd.Name.is_eq(k, Pg.Program.name.con()), _) == True{} : Bool}
  K.or.t(Sd.Name.is_eq(k, Pg.Program.name.con()))

# what Flow reads: no list, and the request f0 with the function f1
def ask.turn(+v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +k: List<&2, Word(8n)>, +f0: Fl.Val, +f1: Fl.Val, +ec: {Dr.Read(v) == Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}) -> Gc.And({Fs.Val.bytes(v) == None{} : Maybe<&2, List<&2, Word(8n)>>}, {Fs.Val.ask(Fs.Val.live(v)) == Fs.Ask.if(True{}, Fs.Val.bytes(f0), f1) : Fs.Turn}):
  (Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Dr.List.of(Dr.Read(v)), None{}, Dr.bytes.read(v), (%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Dr.List.of(_) == None{} : Maybe<&2, List<&2, Word(8n)>>}; Dc.do.bytes(k, f0, f1, ek))),
    Equal.trans(Fs.Turn, Fs.Val.ask(Fs.Val.live(v)), Da.Ask.of(Dr.Read(v)), Fs.Ask.if(True{}, Fs.Val.bytes(f0), f1), Da.ask.read(v, K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good)), (%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Da.Ask.of(_) == Fs.Ask.if(True{}, Fs.Val.bytes(f0), f1) : Fs.Turn}; Dc.do.ask(k, f0, f1, ek))))

# the request goes to Rt.output, with f1 in Reg.next
def ask.last(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +c: Ss.Here, +live: Ss.Here.live(x, c), +a: Nat, +frame: Dl.Frame(x, c, a, None{}), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +f0: Fl.Val, +f1: Fl.Val, +w3: Nt.Wd, +w4: Nt.Wd, h3: Ss.Here.holds(c, Re.Tree.of(f0), w3), h4: Ss.Here.holds(c, Re.Tree.of(f1), w4), p0: Dp.Field(f0, v), p1: Dp.Field(f1, v),
  t: Gc.And({Fs.Val.bytes(v) == None{} : Maybe<&2, List<&2, Word(8n)>>}, {Fs.Val.ask(Fs.Val.live(v)) == Fs.Ask.if(True{}, Fs.Val.bytes(f0), f1) : Fs.Turn})) -> Goal(x, v, n, Rf.Runs(x, n, Out.code(Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Here.keep(c, w4))):
  match p0 p1 t:
    case Tuple{g0, Tuple{s0, l0}} Tuple{g1, _} Tuple{eb, ask}:
      out.goal(n, x, fine, v, Some{Re.Tree.of(f1)}, f0, g0, Here.keep(c, w4), keep.live(x, c, w4, live), a, keep.frame(x, c, a, w4, Re.Tree.of(f1), frame, h4), [w, v0, u, w3, w4], Rt.L(3n), w3, Nt.Status.more(), Rk.exp.loc(Here.keep(c, w4), 3n, [w, v0, u, w3, w4], w3, {==}), keep.holds(c, w4, Re.Tree.of(f0), w3, h3),
        Do.need.less(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(f0)), le.less(Gc.Tree.words(Re.Tree.of(f0)), Gc.Tree.words(Re.Tree.of(v)), l0), need), le.less(Ds.Val.size(f0), Ds.Val.size(v), s0),
        +r => o => ask.ends(Fs.Val.bytes(f0), x, v, f0, f1, g1, r, {==}, eb, ask, o))

def ask.second(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +c: Ss.Here, +live: Ss.Here.live(x, c), +a: Nat, +frame: Dl.Frame(x, c, a, None{}), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +k: List<&2, Word(8n)>, +f0: Fl.Val, +f1: Fl.Val, +ec: {Dr.Read(v) == Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}, +w3: Nt.Wd, e3: {Nt.State.exp(Ss.Here.state(c), Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 0n}, [w, v0, u]) == Some{w3} : Maybe<&2, Nt.Wd>}, h3: Ss.Here.holds(c, Re.Tree.of(f0), w3), p: Gc.And(Dp.Field(f0, v), Dp.Field(f1, v)), s: Sm.Field(c, [w, v0, u, w3], Rt.L(2n), Sn.Session.name.do(), 1n, f1)) -> Goal(x, v, n, Rf.Runs(x, n, Ask.code(Layout.of(x)), [w, v0, u], c)):
  match p s:
    case Tuple{p0, p1} Tuple{+w4, Tuple{e4, h4}}:
      goal.eq(x, v, n, Rf.Runs(x, n, Ask.code(Layout.of(x)), [w, v0, u], c), Rf.Runs(x, n, Out.code(Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Here.keep(c, w4)), ask.run(x, n, c, w, v0, u, w3, w4, e3, e4),
        ask.last(x, fine, n, v, c, live, a, frame, need, w, v0, u, f0, f1, w3, w4, h3, h4, p0, p1, ask.turn(v, good, k, f0, f1, ec, ek)))

def ask.first(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +c: Ss.Here, +live: Ss.Here.live(x, c), +a: Nat, +frame: Dl.Frame(x, c, a, None{}), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +opn: Co.Opened(c, Dr.Val.read(v), u), +k: List<&2, Word(8n)>, +f0: Fl.Val, +f1: Fl.Val, +ec: {Dr.Read(v) == Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}, +label: Ss.T(Nt.Label.is(Sv.View.label(Dr.Read(v)), Sn.Session.name.do())), +at1: {Fl.Val.at(Sm.View.fields(Dr.Read(v)), 1n) == Some{f1} : Maybe<&2, Fl.Val>}, s: Sm.Field(c, [w, v0, u], Rt.L(2n), Sn.Session.name.do(), 0n, f0)) -> Goal(x, v, n, Rf.Runs(x, n, Ask.code(Layout.of(x)), [w, v0, u], c)):
  match s:
    case Tuple{+w3, Tuple{e3, h3}}:
      ask.second(x, fine, n, v, good, c, live, a, frame, need, w, v0, u, k, f0, f1, ec, ek, w3, e3, h3, Do.fields.at(v, K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), k, f0, f1, ec, do.known(k, ek)),
        Co.open.field(Dr.Val.read(v), 1n, x, fine, c, live, [w, v0, u, w3], Rt.L(2n), Sn.Session.name.do(), f1, u, Rk.exp.loc(c, 2n, [w, v0, u, w3], u, {==}), label, at1, {==}, opn))

# LEMMA: a request
def ask.goal(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +c: Ss.Here, +live: Ss.Here.live(x, c), +a: Nat, +frame: Dl.Frame(x, c, a, None{}), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +opn: Co.Opened(c, Dr.Val.read(v), u), +k: List<&2, Word(8n)>, +f0: Fl.Val, +f1: Fl.Val, +ec: {Dr.Read(v) == Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}) -> Goal(x, v, n, Rf.Runs(x, n, Ask.code(Layout.of(x)), [w, v0, u], c)):
  +label = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : Ss.T(Nt.Label.is(Sv.View.label(_), Sn.Session.name.do())); ek) : Ss.T(Nt.Label.is(Sv.View.label(Dr.Read(v)), Sn.Session.name.do()))}
  +at0 = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Fl.Val.at(Sm.View.fields(_), 0n) == Some{f0} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.View.fields(Dr.Read(v)), 0n) == Some{f0} : Maybe<&2, Fl.Val>}}
  +at1 = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Fl.Val.at(Sm.View.fields(_), 1n) == Some{f1} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.View.fields(Dr.Read(v)), 1n) == Some{f1} : Maybe<&2, Fl.Val>}}
  ask.first(x, fine, n, v, good, c, live, a, frame, need, w, v0, u, opn, k, f0, f1, ec, ek, label, at1, Co.open.field(Dr.Val.read(v), 0n, x, fine, c, live, [w, v0, u], Rt.L(2n), Sn.Session.name.do(), f0, u, Rk.exp.loc(c, 2n, [w, v0, u], u, {==}), label, at0, {==}, opn))

# Both cases
# ----------

def open.eq(+x: Ss.Fix, +n: Nat, -b: Bool, +v: Fl.Val, +c: Ss.Here, +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, opn: Co.Opened(c, Dr.Val.read(v), u), e: {Co.Is.exact(Dr.Read(v), Sn.Session.name.do(), 2n) == b : Bool}) ->
  {Rf.Runs(x, n, Open.code(Layout.of(x)), [w, v0, u], c) == Rf.Runs(x, n, Sr.Pick(b, Ask.code(Layout.of(x)), Out.code(Layout.of(x), Rt.L(0n), Nt.Status.ok())), [w, v0, u], c) : Nt.Res}:
  %e : {Rf.Runs(x, n, Open.code(Layout.of(x)), [w, v0, u], c) == Rf.Runs(x, n, Sr.Pick(_, Ask.code(Layout.of(x)), Out.code(Layout.of(x), Rt.L(0n), Nt.Status.ok())), [w, v0, u], c) : Nt.Res}
  Bt.exact.if(x, n, Sn.Session.name.do(), 2n, 2n, Ask.code(Layout.of(x)), Out.code(Layout.of(x), Rt.L(0n), Nt.Status.ok()), [w, v0, u], c, Dr.Val.read(v), u, {==}, {==}, opn)

def case.goal(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +c: Ss.Here, +live: Ss.Here.live(x, c), +a: Nat, +frame: Dl.Frame(x, c, a, None{}), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +holds: Ss.Here.holds(c, Re.Tree.of(v), w), +opn: Co.Opened(c, Dr.Val.read(v), u), s: Dc.Ask.case(Dr.Read(v))) -> Goal(x, v, n, Rf.Runs(x, n, Open.code(Layout.of(x)), [w, v0, u], c)):
  match s:
    case Inl{Tuple{+k, Tuple{+f0, Tuple{+f1, Tuple{+ec, ek1}}}}}:
      +ek = {ek1 : {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}}
      goal.eq(x, v, n, Rf.Runs(x, n, Open.code(Layout.of(x)), [w, v0, u], c), Rf.Runs(x, n, Ask.code(Layout.of(x)), [w, v0, u], c),
        open.eq(x, n, True{}, v, c, w, v0, u, opn, (%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Co.Is.exact(_, Sn.Session.name.do(), 2n) == True{} : Bool}; Dc.two.exact(k, Sn.Session.name.do(), f0, f1, ek))), ask.goal(x, fine, n, v, good, c, live, a, frame, need, w, v0, u, opn, k, f0, f1, ec, ek))
    case Inr{Tuple{e1, e2}}:
      goal.eq(x, v, n, Rf.Runs(x, n, Open.code(Layout.of(x)), [w, v0, u], c), Rf.Runs(x, n, Out.code(Layout.of(x), Rt.L(0n), Nt.Status.ok()), [w, v0, u], c), open.eq(x, n, False{}, v, c, w, v0, u, opn, e1),
        halt.goal(x, fine, n, v, good, c, live, a, frame, need, w, v0, u, holds, Equal.trans(Fs.Turn, Fs.Val.ask(Fs.Val.live(v)), Da.Ask.of(Dr.Read(v)), Fs.Turn.none{}, Da.ask.read(v, K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good)), e2)))

# the value is read as a constructor
def open.goal(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, +live: Ss.Here.live(x, h), +a: Nat, +frame: Dl.Frame(x, h, a, None{}), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +r: Nt.Res, g: Co.Goes(x, h, a, 0n, n, Open.code(Layout.of(x)), [w, v0], Dr.Val.read(v), r)) -> Goal(x, v, n, r):
  match g:
    case Inl{Tuple{e, lt}}:
      Inl{(e, steps.few(n, Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), lt))}
    case Inr{Tuple{+m, Tuple{+u, Tuple{e, Tuple{+keeps, opn}}}}}:
      +c = Ds.Here.with(h, m)
      +later = {Dl.later.same(h, m, a, 0n, keeps) : Dl.Later(h, c)}
      goal.eq(x, v, n, r, Rf.Runs(x, n, Open.code(Layout.of(x)), [w, v0, u], c), e, case.goal(x, fine, n, v, good, c, Dl.live.with(x, h, m, a, 0n, keeps, live), a, Dl.later.frame(x, h, c, a, None{}, later, frame), need, w, v0, u,
        Dl.later.holds(h, c, Re.Tree.of(v), w, later, holds), opn, Dc.ask.case(Dr.Read(v), Dc.read.good(v, K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good)))))

# LEMMA: the run of Rt.done
def done.goal(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, +live: Ss.Here.live(x, h), +a: Nat, +frame: Dl.Frame(x, h, a, None{}), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w)) -> Goal(x, v, n, Rf.Runs(x, n, Done.code(Layout.of(x)), [w, v0], h)):
  open.goal(x, fine, n, v, good, h, live, a, frame, need, w, v0, holds, Rf.Runs(x, n, Done.code(Layout.of(x)), [w, v0], h),
    Co.open.run(x, fine, h, live, Dl.frame.spare(x, h, a, None{}, frame), v, K.and.l(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), w, holds, a, 0n, Ds.past.apart(h, a, 0n, Dl.frame.past(x, h, a, None{}, frame)), n, Rt.L(0n), Open.code(Layout.of(x)), [w, v0], Rk.exp.loc(h, 0n, [w, v0], w, {==})))

def need.of(x: Ss.Fix, +v: Fl.Val, asks: Ss.Call.asks(x, Ss.Call.done{v})) -> Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))):
  match x asks:
    case Ss.Fix{_, Gc.Lim.none{}, _, _, _} _:
      Unit{}
    case Ss.Fix{_, Gc.Lim.most{+l, _}, _, _, _} Tuple{le, _}:
      +rest = Gc.Tree.words(Gc.Tree.con{Re.Frames.tree(Nil{}), Gc.Tree.nil{}})
      K.le.trans(Gc.Tree.words(Re.Tree.of(v)), Nat.add(Gc.Tree.words(Re.Tree.of(v)), rest), l, K.le.add(Gc.Tree.words(Re.Tree.of(v)), rest), le)

# with the two words of the call
def call.goal(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, tight: Ss.Here.tight(x, h), +w: Nt.Wd, +v0: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v))), +frame: Dl.Frame(x, h, Free.at(x, h), None{}), +o: Ss.Go, +names: {Ss.Go.fn(o) == Some{Nt.Fn.rt{Sl.Rt.done()}} : Maybe<&2, Nt.Fn>}, +n: Nat) ->
  Goal(x, v, n, Ss.Go.run(n, o, [w, v0], Ss.Here.state(h), Ss.Fix.fs(x))):
  (live, _) = tight
  goal.eq(x, v, n, Ss.Go.run(n, o, [w, v0], Ss.Here.state(h), Ss.Fix.fs(x)), Rf.Runs(x, n, Done.code(Layout.of(x)), [w, v0], h),
    Equal.trans(Nt.Res, Ss.Go.run(n, o, [w, v0], Ss.Here.state(h), Ss.Fix.fs(x)), Gc.Fn.run(n, Nt.Fn.rt{Sl.Rt.done()}, [w, v0], Ss.Here.state(h), Ss.Fix.fs(x)), Rf.Runs(x, n, Done.code(Layout.of(x)), [w, v0], h),
      Sb.go.run.of(o, n, Nt.Fn.rt{Sl.Rt.done()}, names, 2n, Done.code(Layout.of(x)), [w, v0], Ss.Here.state(h), Ss.Fix.fs(x), done.found(x), {==}), Rk.fn.run(n, Nt.Fn.rt{Sl.Rt.done()}, 2n, Done.code(Layout.of(x)), [w, v0], Ss.Here.state(h), Ss.Fix.fs(x), done.found(x), {==})),
    done.goal(x, fine, n, v, good, h, live, Free.at(x, h), frame, need, w, v0, holds))

# LAW: Rt.done ends the turn as Flow does
def Ds.ends(x, fine, v, good, h, live, ws, holds, asks, o, names, n):
  Tk.two(h, Re.Tree.of(v), Re.Frames.tree(Nil{}), ws, ws => Goal(x, v, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Ss.Fix.fs(x))), holds, +w => +v0 => hw => _ => call.goal(x, fine, v, good, h, live, w, v0, hw, need.of(x, v, asks), frame(x, fine, h, live), o, names, n))
