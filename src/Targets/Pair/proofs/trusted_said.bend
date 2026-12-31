# What the program of the coordinator says
# ========================================
#
# For Lean (src/Joining/Pair.lean), which has the runs of src/coordinator.bend as a program, and not its text. Live.said reads the words of that program
# from its main (../live.bend). LEMMA reads: they are the words of the steps, for up to 4,294,967,295 inputs. Says is the one equation that Lean has to give for
# a run of the pair: on the inputs that the module answered, its session says what main says. LEMMAS same and quiet: then ship_right.bend has what it asks for.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Session/impl.bend as Sn
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../Wasm/Model/impl.bend as W
import ../../Wasm/spec.bend as Ws
import ../../Wasm/Build/impl.bend as Bui
import ../Model/host.bend as Hs
import ../steps.bend as St
import ../talk.bend as Tk
import ../live.bend as Lv
import ../low.bend as Lo
import ../top.bend as Tp
import ../control.bend as Ct
import ../../shared/reach.bend as Rc
import ../Model/follows.bend as F
import ../Model/module.bend as Mo
import ../Model/shipped.bend as Sh
import ../Model/target.bend as Tg
import ../instances.bend as I
import ../right.bend as R
import ./right_facts.bend as Rf
import ./right_top.bend as To
import ./ship_right.bend as S
import ./coord_same.bend as C

def Bs() -> Data:
  List<&2, T.Bytes()>

def Said() -> Data:
  List<&2, F.Said>

# The words of the program
# ------------------------

# what the turn l says, and then the program to the inputs as. After an empty request the next turn is the result
def Live.said(as: Bs(), l: Lv.Live) -> Said():
  match as l:
    case Nil{} Lv.Do{q, _}: [F.Said.asks{q}]
    case Con{b, _} Lv.Do{Nil{}, k}: [F.Said.asks{Nil{}}, F.Said.ends{Oc.Outcome.halt{Nil{}, k(b)}}]
    case Con{b, rest} Lv.Do{Con{+x, +xs}, k}: Con{F.Said.asks{Con{x, xs}}, Live.said(rest, k(b))}

def Main.said(as: Bs()) -> Said():
  match as:
    case Nil{}: Nil{}
    case Con{a, rest}: Live.said(rest, Lv.run(a))

# The words of the module v
# -------------------------

# of its session on the inputs as, when that gives a trace. When it gives none, those of main: a session on inputs that the module answered always gives one
def Session.said(o: Oc.Outcome, +as: Bs()) -> Said():
  match o:
    case Oc.Outcome.halt{qs, bs}: Sh.words(Oc.Outcome.halt{qs, bs})
    case Oc.Outcome.yield{qs}: Sh.words(Oc.Outcome.yield{qs})
    case _: Main.said(as)

def Module.said(+g: Nat, +v: T.Bytes(), +e: W.Wasm.Engine, as: Bs()) -> Said():
  match as:
    case Nil{}: Nil{}
    case Con{+x, +xs}: Session.said(W.Wasm.run_session(g, v, x, xs, e), Con{x, xs})

def Says(+g: Nat, +v: T.Bytes(), +e: W.Wasm.Engine, +as: Bs()) -> Data:
  {Main.said(as) == Module.said(g, v, e, as) : Said()}

# whether the coordinator takes so many inputs
def are_few(as: Bs()) -> Bool:
  Nat.is_le(Rf.Len(as), C.Turns())

def Few(+as: Bs()) -> Data:
  {are_few(as) == True{} : Bool}

# The words of main are those of the steps
# ----------------------------------------

def Talk(n: Nat, p: Hs.Pulse<St.State>) -> Lv.Live:
  Tk.talk(~Lv.Live, ~(q => k => Lv.Do{q, k}), ~St.State, ~St.step, n, p)

def Same(+as: Bs(), +n: Nat, +p: Hs.Pulse<St.State>) -> Data:
  {Sh.steps.one(p, t => Sh.steps.from(as, t)) == Live.said(as, Talk(n, p)) : Said()}

def reads.at(as: Bs(), n: Nat, +p: Hs.Pulse<St.State>, h: C.Turn(p), +few: {Nat.is_le(1n+Rf.Len(as), n) == True{} : Bool}) -> Same(as, n, p):
  match as n h:
    case +as 0n _: K.ff(Same(as, 0n, p), few)
    case Nil{} 1n++m Inl{Tuple{+t, Tuple{+x, Tuple{+xs, e}}}}: %Equal.sym(Hs.Pulse<St.State>, p, Hs.Pulse.reply{St.State.runs{t}, Con{x, xs}}, e) : Same(Nil{}, 1n+m, _); {==}
    case Con{+b, +rest} 1n++m Inl{Tuple{+t, Tuple{+x, Tuple{+xs, e}}}}:
      %Equal.sym(Hs.Pulse<St.State>, p, Hs.Pulse.reply{St.State.runs{t}, Con{x, xs}}, e) : Same(Con{b, rest}, 1n+m, _)
      Equal.cong(Said(), Said(), z => Con{F.Said.asks{Con{x, xs}}, z}, Sh.steps.one(St.step(St.State.runs{t}, b), u => Sh.steps.from(rest, u)), Live.said(rest, Talk(m, St.step(St.State.runs{t}, b))),
        reads.at(rest, m, St.step(St.State.runs{t}, b), C.turn(t, b), few))
    case Nil{} 1n++m Inr{Tuple{+bs, e}}: %Equal.sym(Hs.Pulse<St.State>, p, Hs.Pulse.reply{St.State.ends{bs}, Nil{}}, e) : Same(Nil{}, 1n+m, _); {==}
    case Con{+b, +rest} 1n++m Inr{Tuple{+bs, e}}: %Equal.sym(Hs.Pulse<St.State>, p, Hs.Pulse.reply{St.State.ends{bs}, Nil{}}, e) : Same(Con{b, rest}, 1n+m, _); {==}

# LEMMA
def reads(+a: T.Bytes(), +as: Bs(), +few: Few(Con{a, as})) -> {Sh.steps(Con{a, as}) == Main.said(Con{a, as}) : Said()}:
  reads.at(as, C.Turns(), St.step(St.start(), a), C.turn(Lo.Low.start(~Tp.Top, Tp.Top.start(St.cap(), St.slots()), Ct.Links.pair(Rc.Links{Rc.Reach.never{}, Rc.Reach.never{}})), a), few)

# What ship_right.bend asks for
# -----------------------------

def trace.said(o: Oc.Outcome, +as: Bs(), h: {Sh.is_trace(o) == True{} : Bool}) -> {Session.said(o, as) == Sh.words(o) : Said()}:
  match o:
    case Oc.Outcome.halt{_, _}: {==}
    case Oc.Outcome.yield{_}: {==}
    case Oc.Outcome.out_of_memory{}: K.ff({Main.said(as) == Nil{} : Said()}, h)
    case Oc.Outcome.out_of_stack{}: K.ff({Main.said(as) == Nil{} : Said()}, h)
    case Oc.Outcome.refused{}: K.ff({Main.said(as) == Nil{} : Said()}, h)
    case Oc.Outcome.no_result{}: K.ff({Main.said(as) == Nil{} : Said()}, h)
    case Oc.Outcome.unsupported{}: K.ff({Main.said(as) == Nil{} : Said()}, h)
    case Oc.Outcome.trap{}: K.ff({Main.said(as) == Nil{} : Said()}, h)
    case Oc.Outcome.not_done{}: K.ff({Main.said(as) == Nil{} : Said()}, h)

def same.of(+g: Nat, +v: T.Bytes(), +e: W.Wasm.Engine, +x: T.Bytes(), +xs: Bs(), +few: Few(Con{x, xs}), says: Says(g, v, e, Con{x, xs}), h: {Sh.is_trace(W.Wasm.run_session(g, v, x, xs, e)) == True{} : Bool}) ->
  {Sh.steps(Con{x, xs}) == Sh.words(W.Wasm.run_session(g, v, x, xs, e)) : Said()}:
  Equal.trans(Said(), Sh.steps(Con{x, xs}), Main.said(Con{x, xs}), Sh.words(W.Wasm.run_session(g, v, x, xs, e)), reads(x, xs, few),
    Equal.trans(Said(), Main.said(Con{x, xs}), Session.said(W.Wasm.run_session(g, v, x, xs, e), Con{x, xs}), Sh.words(W.Wasm.run_session(g, v, x, xs, e)), says, trace.said(W.Wasm.run_session(g, v, x, xs, e), Con{x, xs}, h)))

# LEMMA
def same(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +f: Nat, +g: Nat, +v: T.Bytes(), +e: W.Wasm.Engine, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: R.Driver<H>,
  +few: Few(Tg.answered(f, Mo.Module.new{g, v, e}, w, i, rs, S.Drive(~H, ~machine, f, a, b, d))), says: Says(g, v, e, Tg.answered(f, Mo.Module.new{g, v, e}, w, i, rs, S.Drive(~H, ~machine, f, a, b, d)))) ->
  S.Same(~H, ~machine, f, g, v, e, w, a, b, i, rs, d):
  +x => +xs => +hears =>
    +D = {S.Drive(~H, ~machine, f, a, b, d) : Tg.Driver}
    same.of(g, v, e, x, xs, (%hears : Few(_); few), (%hears : Says(g, v, e, _); says), Sh.answers_are_a_trace(Tg.rounds(f), g, v, e, Tg.plan(f, w, i, rs, D), Tg.Driver.seen(D), x, xs, hears))

# Enough fuel for one run
# -----------------------

# what the book p gives for the inputs as
def Book.gives(+p: T.Bytes(), as: Bs(), ns: List<&2, Nat>) -> Maybe<&2, Sn.Session.Trace>:
  match as:
    case Nil{}: None{}
    case Con{a, rest}: Sn.Session.gives(p, a, rest, ns)

# the inputs that the steps hear in a run of the pair, when nothing stops them
def Heard(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +f: Nat, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: R.Driver<H>) -> Bs():
  +D = {S.Drive(~H, ~machine, f, a, b, d) : Tg.Driver}
  Sh.heard(Tg.rounds(f), Tg.plan(f, w, i, rs, D), Tg.Driver.seen(D))

def is_none(m: Maybe<&2, Sn.Session.Trace>) -> Bool:
  match m:
    case None{}: True{}
    case Some{_}: False{}

def quiet.at(as: Bs(), +m: Nat, +p: T.Bytes(), +f: Nat, +w: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: Tg.Driver, +z: Word(64n), +ns: List<&2, Nat>, +tr: Sn.Session.Trace,
  +hears: {Sh.heard(Tg.rounds(f), Tg.plan(f, w, i, rs, d), Tg.Driver.seen(d)) == as : Bs()}, +gives: {Book.gives(p, as, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> C.Quiet(f, To.Module(m, p), w, i, rs, d, z):
  match as:
    case Nil{}: K.ff(C.Quiet(f, To.Module(m, p), w, i, rs, d, z), Equal.cong(Maybe<&2, Sn.Session.Trace>, Bool, q => is_none(q), Some{tr}, None{}, Equal.sym(Maybe<&2, Sn.Session.Trace>, None{}, Some{tr}, gives)))
    case Con{+x, +xs}: C.quiet.fuel(f, To.Module(m, p), w, i, rs, d, z, x, xs, tr, hears, To.failure(m, p)(x)(xs)(ns)(tr)(z)(gives))

# LEMMA: when the book p gives a trace for the inputs of the steps in this run, there is a fuel with which its module does not stop for want of it
def quiet(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +m: Nat, +p: T.Bytes(), +f: Nat, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: R.Driver<H>, +z: Word(64n), +ns: List<&2, Nat>, +tr: Sn.Session.Trace,
  +gives: {Book.gives(p, Heard(~H, ~machine, f, w, a, b, i, rs, d), ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> C.Quiet(f, To.Module(m, p), w, i, rs, S.Drive(~H, ~machine, f, a, b, d), z):
  quiet.at(Heard(~H, ~machine, f, w, a, b, i, rs, d), m, p, f, w, i, rs, S.Drive(~H, ~machine, f, a, b, d), z, ns, tr, {==}, gives)
