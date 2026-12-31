# Proofs of the laws of shipped.bend
import Base
import ../../../Wasm/Model/impl.bend as W
import ../../../shared/target.bend as T
import ../../../shared/outcome.bend as Oc
import ../../instances.bend as I
import ../../steps.bend as St
import ../raw.bend as Raw
import ../host.bend as H
import ../follows.bend as F
import ../module.bend as Mo
import ../shipped.bend as Sh
import ./follows.bend as Fo
import ../../../../Shared/proofs/kit.bend as K
import ./module.bend as Mp

# the steps say what F.talk gives of them
def one.is(as: List<&2, T.Bytes()>, t: H.Pulse<St.State()>, more: @+s: St.State() -> {Sh.steps.from(as, s) == F.talk(~St.State(), ~St.step, as, s) : List<&2, F.Said>}) ->
  {Sh.steps.one(t, s => Sh.steps.from(as, s)) == F.said(~St.State(), t, s => F.talk(~St.State(), ~St.step, as, s)) : List<&2, F.Said>}:
  match t:
    case H.Pulse.reply{+s, +q}:
      Equal.cong(List<&2, F.Said>, List<&2, F.Said>, ss => Con{F.Said.asks{q}, ss}, Sh.steps.from(as, s), F.talk(~St.State(), ~St.step, as, s), more(s))
    case H.Pulse.end{s, o}: {==}

def from.is(as: List<&2, T.Bytes()>, +s: St.State()) -> {Sh.steps.from(as, s) == F.talk(~St.State(), ~St.step, as, s) : List<&2, F.Said>}:
  match as:
    case Nil{}: {==}
    case Con{+a, +rest}: one.is(rest, St.step(s, a), t => from.is(rest, t))

# when the steps say to the inputs that m answers what m says to them
def stopped(+g: Nat, +m: Mo.Module, +p: Raw.Raw.Plan<I.X>, +vs: List<&2, Raw.Raw.Seen>,
  +e: {F.talk(~St.State(), ~St.step, Sh.answered(g, m, p, vs), St.start()) == Sh.says(Sh.answered(g, m, p, vs), m) : List<&2, F.Said>}) ->
  {Sh.run(g, m, p, vs) == Sh.run.stopped(g, Sh.count(g, m, p, vs), Sh.stop(g, m, p, vs), p, vs) : Oc.Outcome}:
  Equal.sym(Oc.Outcome, Sh.run.stopped(g, Sh.count(g, m, p, vs), Sh.stop(g, m, p, vs), p, vs), Sh.run(g, m, p, vs),
    Fo.session.same(~I.X, ~Sh.drive, ~I.read, ~I.restore, ~F.Cut<St.State()>, ~(k => x => F.Cut.next(~St.State(), ~St.step, k, x)), ~Mo.Module, ~Mo.Module.next, g,
      F.Cut{Sh.count(g, m, p, vs), Sh.stop(g, m, p, vs), St.start()}, m, p, vs,
      Fo.cut.same(~St.State(), ~St.step, ~Mo.Module, ~Mo.Module.next, Sh.heard(g, m, p, vs), St.start(), m, e)))

def Sh.shipped_is_silent(g, m, p, vs, hears):
  stopped(g, m, p, vs,
    %Equal.sym(List<&2, T.Bytes()>, Sh.answered(g, m, p, vs), Nil{}, hears) : {F.talk(~St.State(), ~St.step, _, St.start()) == Sh.says(_, m) : List<&2, F.Said>}
    {==})

def Sh.answers_are_a_trace(g, f, w, e, p, vs, i, rs, hears):
    %Mp.session_is_talk(f, w, i, rs, e) : {Sh.is_trace(_) == True{} : Bool}
    %hears : {Sh.is_trace(Mp.trace(Sh.says(_, Mo.Module.new{f, w, e}))) == True{} : Bool}
    Mp.before(Sh.heard(g, Mo.Module.new{f, w, e}, p, vs), Mo.Module.new{f, w, e})

def Sh.shipped_is_stopped(g, f, w, e, p, vs, i, rs, hears, same):
  stopped(g, Mo.Module.new{f, w, e}, p, vs,
    %Equal.sym(List<&2, T.Bytes()>, Sh.answered(g, Mo.Module.new{f, w, e}, p, vs), Con{i, rs}, hears) : {F.talk(~St.State(), ~St.step, _, St.start()) == Sh.says(_, Mo.Module.new{f, w, e}) : List<&2, F.Said>}
    K.trans3(List<&2, F.Said>, F.talk(~St.State(), ~St.step, Con{i, rs}, St.start()), Sh.steps(Con{i, rs}), Sh.words(W.Wasm.run_session(f, w, i, rs, e)), Sh.says(Con{i, rs}, Mo.Module.new{f, w, e}),
      Equal.sym(List<&2, F.Said>, Sh.steps(Con{i, rs}), F.talk(~St.State(), ~St.step, Con{i, rs}, St.start()), from.is(Con{i, rs}, St.start())), same,
      Equal.sym(List<&2, F.Said>, Sh.says(Con{i, rs}, Mo.Module.new{f, w, e}), Sh.words(W.Wasm.run_session(f, w, i, rs, e)),
        Mp.session.words(f, w, i, rs, e, Sh.answers_are_a_trace(g, f, w, e, p, vs, i, rs, hears)))))

def Sh.a_step_asks_or_ends(s, a):
  match s:
    case False{}: Inl{(True{}, (Raw.Raw.write([9n]), {==}))}
    case True{}: Inr{(True{}, (Raw.Raw.write(St.last(Raw.Raw.read(a))), {==}))}
