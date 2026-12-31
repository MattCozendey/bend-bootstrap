# All stretches of a helper with one number of steps
# ==================================================
#
# Each law of a stretch (steps.bend) is proven with a number of steps of its own. The step of a helper (helper_step.bend) takes one number for all. LEMMA next.up: what a
# stretch comes to in b steps it comes to in c, when c is not less. So All, the sum of the numbers, is right for each. FACT source: all laws of the stretches with All, as
# often as asked, from Turns.live of never_live.bend, which gives Never.law and Kinds.law.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../../Wasm/tuning.bend as Tune
import ./main_end_spec.bend as Me
import ../worker.bend as Wo
import ./state.bend as Sa
import ./steps.bend as Sp
import ./talk_held.bend as Th
import ./work_chain.bend as Ch
import ./work_gives.bend as Gi
import ./work_notes.bend as No
import ./go_spec.bend as Gs
import ./enter_helper.bend as Eh
import ./enter_law.bend as El
import ./fun_next.bend as Fu
import ./next_law.bend as Nl
import ./never_live.bend as Nl2
import ./kinds_live.bend as Kd
import ./hook_law.bend as Hk
import ./work_block.bend as Wk
import ./work_stuck.bend as Wu
import ./finish_right.bend as Fi
import ./go_law.bend as Gl
import ./work_rest.bend as Re
import ./work_row_law.bend as Rl
import ./answer_law.bend as An

# More steps
# ----------

def fuel.up(+b: Nat, +c: Nat, +n: Nat, +m: Nat, +le: Gc.Le(b, c), h: Sp.Fuel(b, n, m)) -> Sp.Fuel(c, n, m):
  match h:
    case Tuple{+lt, +l}:
      (lt, K.le.trans(n, Nat.add(b, m), Nat.add(c, m), l, L.lin([b, c, m], L.P{L.V{0n}, L.V{2n}}, L.P{L.V{1n}, L.V{2n}}, [L.F{L.V{0n}, L.V{1n}}], (le, Unit{}), {==})))

def more.up(+b: Nat, +c: Nat, +n: Nat, +e: Nt.Res, +le: Gc.Le(b, c), h: Ss.Ends.more(b, n, e)) -> Ss.Ends.more(c, n, e):
  match h:
    case Tuple{+e1, +lt}: (e1, K.lt.le.lt(n, b, c, lt, le))

def goes.up(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +a: Sp.Near, +b: Nat, +c: Nat, +n: Nat, +e: Nt.Res, +le: Gc.Le(b, c), h: Sp.Work.goes(r, t, us, a, b, n, e)) -> Sp.Work.goes(r, t, us, a, c, n, e):
  match h:
    case Tuple{+x0, Tuple{+x1, Tuple{+x2, Tuple{+x3, Tuple{+x4, Tuple{+x5, Tuple{+x6, Tuple{+x7, Tuple{+x8, Tuple{+x9, Tuple{+x10, Tuple{+e1, Tuple{+fu, Tuple{+ls, +st}}}}}}}}}}}}}}: (x0, (x1, (x2, (x3, (x4, (x5, (x6, (x7, (x8, (x9, (x10, (e1, (fuel.up(b, c, n, x10, le, fu), (ls, st))))))))))))))

def refused.up(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +a: Sp.Near, +b: Nat, +c: Nat, +n: Nat, +e: Nt.Res, +le: Gc.Le(b, c), h: Sp.Work.refused(r, t, us, a, b, n, e)) -> Sp.Work.refused(r, t, us, a, c, n, e):
  match h:
    case Tuple{+x0, Tuple{+x1, Tuple{+x2, Tuple{+x3, Tuple{+x4, Tuple{+x5, Tuple{+x6, Tuple{+x7, Tuple{+x8, Tuple{+e1, Tuple{+fu, Tuple{+ls, +st}}}}}}}}}}}}: (x0, (x1, (x2, (x3, (x4, (x5, (x6, (x7, (x8, (e1, (fuel.up(b, c, n, x8, le, fu), (ls, st))))))))))))

def idles.up(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +a: Sp.Near, +b: Nat, +c: Nat, +n: Nat, +e: Nt.Res, +le: Gc.Le(b, c), h: Sp.Work.idles(r, t, us, a, b, n, e)) -> Sp.Work.idles(r, t, us, a, c, n, e):
  match h:
    case Tuple{+x0, Tuple{+x1, Tuple{+x2, Tuple{+x3, Tuple{+x4, Tuple{+e1, Tuple{+fu, Tuple{+ls, +st}}}}}}}}: (x0, (x1, (x2, (x3, (x4, (e1, (fuel.up(b, c, n, x4, le, fu), (ls, st))))))))

def closes.up(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +a: Sp.Near, +b: Nat, +c: Nat, +n: Nat, +e: Nt.Res, +le: Gc.Le(b, c), h: Sp.Work.closes(r, t, us, a, b, n, e)) -> Sp.Work.closes(r, t, us, a, c, n, e):
  match h:
    case Tuple{+x0, Tuple{+x1, Tuple{+x2, Tuple{+x3, Tuple{+x4, Tuple{+x5, Tuple{+x6, Tuple{+x7, Tuple{+e1, Tuple{+fu, Tuple{+ls, +st}}}}}}}}}}}: (x0, (x1, (x2, (x3, (x4, (x5, (x6, (x7, (e1, (fuel.up(b, c, n, x7, le, fu), (ls, st)))))))))))

# LEMMA
def next.up(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +a: Sp.Near, +b: Nat, +c: Nat, +n: Nat, +e: Nt.Res, +le: Gc.Le(b, c), h: Sp.Work.next(r, t, us, a, b, n, e)) -> Sp.Work.next(r, t, us, a, c, n, e):
  match h:
    case Inl{x}: Inl{x}
    case Inr{Inl{x}}: Inr{Inl{more.up(b, c, n, e, le, x)}}
    case Inr{Inr{Inl{x}}}: Inr{Inr{Inl{x}}}
    case Inr{Inr{Inr{Inl{x}}}}: Inr{Inr{Inr{Inl{goes.up(r, t, us, a, b, c, n, e, le, x)}}}}
    case Inr{Inr{Inr{Inr{Inl{x}}}}}: Inr{Inr{Inr{Inr{Inl{refused.up(r, t, us, a, b, c, n, e, le, x)}}}}}
    case Inr{Inr{Inr{Inr{Inr{Inl{x}}}}}}: Inr{Inr{Inr{Inr{Inr{Inl{idles.up(r, t, us, a, b, c, n, e, le, x)}}}}}}
    case Inr{Inr{Inr{Inr{Inr{Inr{x}}}}}}: Inr{Inr{Inr{Inr{Inr{Inr{closes.up(r, t, us, a, b, c, n, e, le, x)}}}}}}

def stuck.up(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +a: Sp.Near, +b: Nat, +c: Nat, +n: Nat, +e: Nt.Res, +le: Gc.Le(b, c), h: Gc.Alt(Sa.Works.wrong(r, us), Gc.Alt(Ss.Ends.more(b, n, e), Gc.Alt(Sp.Gives.up(e), Sp.Work.closes(r, t, us, a, b, n, e))))) ->
  Gc.Alt(Sa.Works.wrong(r, us), Gc.Alt(Ss.Ends.more(c, n, e), Gc.Alt(Sp.Gives.up(e), Sp.Work.closes(r, t, us, a, c, n, e)))):
  match h:
    case Inl{x}: Inl{x}
    case Inr{Inl{x}}: Inr{Inl{more.up(b, c, n, e, le, x)}}
    case Inr{Inr{Inl{x}}}: Inr{Inr{Inl{x}}}
    case Inr{Inr{Inr{x}}}: Inr{Inr{Inr{closes.up(r, t, us, a, b, c, n, e, le, x)}}}

def ends.up(-g: Data, +b: Nat, +c: Nat, +n: Nat, +e: Nt.Res, +le: Gc.Le(b, c), h: Gc.Alt(Ss.Ends.more(b, n, e), g)) -> Gc.Alt(Ss.Ends.more(c, n, e), g):
  match h:
    case Inl{x}: Inl{more.up(b, c, n, e, le, x)}
    case Inr{x}: Inr{x}

# The number
# ----------

def One(+r: Sa.Role) -> Nat:
  Fu.Big(r)

def Two(+r: Sa.Role) -> Nat:
  Hk.Most(r)

def Three(+r: Sa.Role) -> Nat:
  Wk.Steps(r, 3n)

def Four(+r: Sa.Role) -> Nat:
  Fi.Finish.count(r)

# HOW MANY STEPS ARE ENOUGH for a stretch of the helper r. The last 1 is that of Go.law
def All(+r: Sa.Role) -> Nat:
  Nat.add(One(r), Nat.add(Two(r), Nat.add(Three(r), Nat.add(Four(r), 1n))))

# and for the start of a step
def Enter(+r: Sa.Role) -> Nat -> Nat:
  Eh.Steps(r)

def one.le(+r: Sa.Role) -> Gc.Le(One(r), All(r)):
  K.le.add(One(r), Nat.add(Two(r), Nat.add(Three(r), Nat.add(Four(r), 1n))))

def two.le(+r: Sa.Role) -> Gc.Le(Two(r), All(r)):
  K.le.trans(Two(r), Nat.add(Two(r), Nat.add(Three(r), Nat.add(Four(r), 1n))), All(r), K.le.add(Two(r), Nat.add(Three(r), Nat.add(Four(r), 1n))), K.le.right(One(r), Nat.add(Two(r), Nat.add(Three(r), Nat.add(Four(r), 1n)))))

def past.two(+r: Sa.Role) -> Gc.Le(Nat.add(Three(r), Nat.add(Four(r), 1n)), All(r)):
  K.le.trans(Nat.add(Three(r), Nat.add(Four(r), 1n)), Nat.add(Two(r), Nat.add(Three(r), Nat.add(Four(r), 1n))), All(r), K.le.right(Two(r), Nat.add(Three(r), Nat.add(Four(r), 1n))), K.le.right(One(r), Nat.add(Two(r), Nat.add(Three(r), Nat.add(Four(r), 1n)))))

def three.le(+r: Sa.Role) -> Gc.Le(Three(r), All(r)):
  K.le.trans(Three(r), Nat.add(Three(r), Nat.add(Four(r), 1n)), All(r), K.le.add(Three(r), Nat.add(Four(r), 1n)), past.two(r))

def past.three(+r: Sa.Role) -> Gc.Le(Nat.add(Four(r), 1n), All(r)):
  K.le.trans(Nat.add(Four(r), 1n), Nat.add(Three(r), Nat.add(Four(r), 1n)), All(r), K.le.right(Three(r), Nat.add(Four(r), 1n)), past.two(r))

def four.le(+r: Sa.Role) -> Gc.Le(Four(r), All(r)):
  K.le.trans(Four(r), Nat.add(Four(r), 1n), All(r), K.le.add(Four(r), 1n), past.three(r))

def go.le(+r: Sa.Role) -> Gc.Le(1n, All(r)):
  K.le.trans(1n, Nat.add(Four(r), 1n), All(r), K.le.right(Four(r), 1n), past.three(r))

# The laws with this number
# -------------------------

def next() -> Sp.Next.law(~Tune.layout(), ~Tune.limits(), ~All):
  +src => +max => +names => +r => +run => of => +t => +us => same => +ds => +vs => +qs => +h => idle => +n =>
    next.up(r, t, us, Sp.Idle.near(qs), One(r), All(r), n, Sp.Role.call(r, u => Wo.Code.next(u), n, Nil{}, h), one.le(r), Nl.wasm()(src)(max)(names)(r)(run)(of)(t)(us)(same)(ds)(vs)(qs)(h)(idle)(n))

def reply() -> Sp.Reply.law(~Tune.layout(), ~Tune.limits(), ~All):
  +src => +max => +names => +r => +run => of => +t => +us => +k => +o => +i => +v => +ds => +vs => +qs => +g => +ws => +h => x => +n =>
    next.up(r, t, us, Sp.Runs.near(qs, i), Two(r), All(r), n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r)), two.le(r), Hk.reply.wasm()(src)(max)(names)(r)(run)(of)(t)(us)(k)(o)(i)(v)(ds)(vs)(qs)(g)(ws)(h)(x)(n))

def refuse() -> Sp.Refuse.law(~Tune.layout(), ~Tune.limits(), ~All):
  +src => +max => +names => +r => +run => of => +t => +us => +k => +o => +ds => +vs => +qs => +g => +ws => +h => x => +n =>
    next.up(r, t, us, Sp.Runs.near(qs, 0n), Two(r), All(r), n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r)), two.le(r), Hk.refuse.wasm()(src)(max)(names)(r)(run)(of)(t)(us)(k)(o)(ds)(vs)(qs)(g)(ws)(h)(x)(n))

def block() -> Sp.Work.block.law(~Tune.layout(), ~Tune.limits(), ~All):
  +src => +max => +names => +r => +run => of => +t => +us => +k => +o => +i => +c => own => +ds => +vs => +qs => +g => +ws => +h => x => +n =>
    next.up(r, t, us, Sp.Runs.near(qs, i), Three(r), All(r), n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r)), three.le(r), Wk.wasm()(src)(max)(names)(r)(run)(of)(t)(us)(k)(o)(i)(c)(own)(ds)(vs)(qs)(g)(ws)(h)(x)(n))

def stuck() -> Sp.Stuck.law(~Tune.layout(), ~Tune.limits(), ~All):
  +src => +max => +names => +r => +run => of => +t => +us => +k => +o => +i => +c => +ds => +vs => +qs => +g => +ws => +h => x => no => +n => +e => same =>
    stuck.up(r, t, us, Sp.Runs.near(qs, i), Three(r), All(r), n, e, three.le(r), Wu.wasm()(src)(max)(names)(r)(run)(of)(t)(us)(k)(o)(i)(c)(ds)(vs)(qs)(g)(ws)(h)(x)(no)(n)(e)(same))

def go() -> Gs.Go.law(~Tune.layout(), ~Tune.limits(), ~All):
  +src => +max => +names => +r => +run => of => +t => +us => +js => +c => cell => +qs => +h => +k => x => +n => +e => st =>
    next.up(r, t, us, Sp.Near{1n+List.length(&2, Th.Next, qs), 0n, 0n}, 1n, All(r), n, e, go.le(r), Gl.wasm()(src)(max)(names)(r)(run)(of)(t)(us)(js)(c)(cell)(qs)(h)(k)(x)(n)(e)(st))

def finish() -> Sp.Finish.law(~Tune.layout(), ~Tune.limits(), ~All):
  +src => +max => +names => +r => +run => of => +t => +us => +js => +c => +ds => +vs => +qs => +w => +h => x => +n => +e => same =>
    ends.up(Gc.Alt(Sp.Gives.up(e), Sp.Work.tells(names, Rup.Source.program(~Tune.layout(), src), r, t, us, ds, vs, h, e)), Four(r), All(r), n, e, four.le(r), Fi.wasm()(src)(max)(names)(r)(run)(of)(t)(us)(js)(c)(ds)(vs)(qs)(w)(h)(x)(n)(e)(same))

def many(n: Nat) -> Ch.Many(~Tune.layout(), ~Tune.limits(), ~All, n):
  match n:
    case 0n: Unit{}
    case 1n+m: ((next(), (reply(), (refuse(), (block(), (finish(), stuck()))))), many(m))

# As often as asked
# -----------------

# what is left of the source program (never_live.bend), with the kinds of the values and without
def Alive() -> Type:
  @+kd: Bool -> Nl2.Turns.live(~Tune.limits(), kd)

# Never.law and Kinds.law, once
def Source.facts() -> Type:
  Sp.Never.law(~Tune.limits()) & Sp.Kinds.law(~Tune.limits())

def source.facts(h: Alive() & Alive() & Alive() & Alive()) -> Source.facts():
  (a, (b, (c, d))) = h
  (Nl2.wasm.never.law(a(False{})), Kd.wasm.kinds(b(True{}), c(False{}), d(True{})))

# n times as much as the laws of the stretches take once
def Facts(n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+m: (Alive() & Alive() & Alive() & Alive()) & (Alive() & Alive() & Alive() & Alive()) & Facts(m)

def laws(+q: Nat, x: Source.facts(), y: Source.facts()) -> Gi.Laws(~Tune.layout(), ~Tune.limits(), ~All, ~Enter, q):
  (a, b) = x
  (c, d) = y
  (a, (b, (c, (d, (El.wasm(), (many(1n+q), (Re.wasm(), (go(), (Rl.row.is_right(), An.wasm())))))))))

def copies(n: Nat, +q: Nat, h: Facts(n)) -> No.Copies(~Tune.layout(), ~Tune.limits(), ~All, ~Enter, n, q):
  match n h:
    case 0n _: Unit{}
    case 1n+m Tuple{a, Tuple{b, h1}}: (laws(q, source.facts(a), source.facts(b)), copies(m, q, h1))

# FACT
def source(facts: @+n: Nat -> Facts(n)) -> @+q: Nat -> @+n: Nat -> No.Copies(~Tune.layout(), ~Tune.limits(), ~All, ~Enter, n, q):
  +q => +n => copies(n, q, facts(n))
