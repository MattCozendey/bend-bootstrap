# Proofs of the laws of shipped.bend
import Base
import ../../../Wasm/Model/impl.bend as W
import ../../../shared/target.bend as T
import ../../../shared/outcome.bend as Oc
import ../../instances.bend as I
import ../../steps.bend as St
import ../../low.bend as Lo
import ../../top.bend as To
import ../raw.bend as Raw
import ../host.bend as H
import ../follows.bend as F
import ../module.bend as Mo
import ../shipped.bend as Sh
import ./follows.bend as Fo
import ../../../../Shared/proofs/kit.bend as K
import ./module.bend as Mp

# the steps say what F.talk gives of them
def one.is(as: List<&2, T.Bytes()>, t: H.Pulse<St.State>, more: @+s: St.State -> {Sh.steps.from(as, s) == F.talk(~St.State, ~St.step, as, s) : List<&2, F.Said>}) ->
  {Sh.steps.one(t, s => Sh.steps.from(as, s)) == F.said(~St.State, t, s => F.talk(~St.State, ~St.step, as, s)) : List<&2, F.Said>}:
  match t:
    case H.Pulse.reply{+s, +q}:
      Equal.cong(List<&2, F.Said>, List<&2, F.Said>, ss => Con{F.Said.asks{q}, ss}, Sh.steps.from(as, s), F.talk(~St.State, ~St.step, as, s), more(s))
    case H.Pulse.end{s, o}: {==}

def from.is(as: List<&2, T.Bytes()>, +s: St.State) -> {Sh.steps.from(as, s) == F.talk(~St.State, ~St.step, as, s) : List<&2, F.Said>}:
  match as:
    case Nil{}: {==}
    case Con{+a, +rest}: one.is(rest, St.step(s, a), t => from.is(rest, t))

# when the steps say to the inputs that m answers what m says to them
def stopped(+g: Nat, +m: Mo.Module, +p: Raw.Raw.Plan<I.X>, +vs: List<&2, Raw.Raw.Seen>,
  +e: {F.talk(~St.State, ~St.step, Sh.answered(g, m, p, vs), St.start()) == Sh.says(Sh.answered(g, m, p, vs), m) : List<&2, F.Said>}) ->
  {Sh.run(g, m, p, vs) == Sh.run.stopped(g, Sh.count(g, m, p, vs), Sh.stop(g, m, p, vs), p, vs) : Oc.Outcome}:
  Equal.sym(Oc.Outcome, Sh.run.stopped(g, Sh.count(g, m, p, vs), Sh.stop(g, m, p, vs), p, vs), Sh.run(g, m, p, vs),
    Fo.session.stopped(~I.X, ~Sh.drive, ~I.read, ~I.restore, ~St.State, ~St.step, ~Mo.Module, ~Mo.Module.next, g,
      Sh.count(g, m, p, vs), Sh.stop(g, m, p, vs), St.start(), m, p, vs,
      Fo.cut.same(~St.State, ~St.step, ~Mo.Module, ~Mo.Module.next, Sh.heard(g, p, vs), St.start(), m, e)))

def Sh.shipped_is_silent(g, m, p, vs, hears):
  stopped(g, m, p, vs,
    %Equal.sym(List<&2, T.Bytes()>, Sh.answered(g, m, p, vs), Nil{}, hears) : {F.talk(~St.State, ~St.step, _, St.start()) == Sh.says(_, m) : List<&2, F.Said>}
    {==})

def Sh.answers_are_a_trace(g, f, w, e, p, vs, i, rs, hears):
    %Mp.session_is_talk(f, w, i, rs, e) : {Sh.is_trace(_) == True{} : Bool}
    %hears : {Sh.is_trace(Mp.trace(Sh.says(_, Mo.Module.new{f, w, e}))) == True{} : Bool}
    Mp.before(Sh.heard(g, p, vs), Mo.Module.new{f, w, e})

def Sh.shipped_is_stopped(g, f, w, e, p, vs, i, rs, hears, same):
  stopped(g, Mo.Module.new{f, w, e}, p, vs,
    %Equal.sym(List<&2, T.Bytes()>, Sh.answered(g, Mo.Module.new{f, w, e}, p, vs), Con{i, rs}, hears) : {F.talk(~St.State, ~St.step, _, St.start()) == Sh.says(_, Mo.Module.new{f, w, e}) : List<&2, F.Said>}
    K.trans3(List<&2, F.Said>, F.talk(~St.State, ~St.step, Con{i, rs}, St.start()), Sh.steps(Con{i, rs}), Sh.words(W.Wasm.run_session(f, w, i, rs, e)), Sh.says(Con{i, rs}, Mo.Module.new{f, w, e}),
      Equal.sym(List<&2, F.Said>, Sh.steps(Con{i, rs}), F.talk(~St.State, ~St.step, Con{i, rs}, St.start()), from.is(Con{i, rs}, St.start())), same,
      Equal.sym(List<&2, F.Said>, Sh.says(Con{i, rs}, Mo.Module.new{f, w, e}), Sh.words(W.Wasm.run_session(f, w, i, rs, e)),
        Mp.session.words(f, w, i, rs, e, Sh.answers_are_a_trace(g, f, w, e, p, vs, i, rs, hears)))))

# a session that comes to its end does not stop by its fuel
def done.cons(+q: T.Bytes(), o: Oc.Outcome, e: {Sh.is_done(W.Wasm.session.cons(q, o)) == True{} : Bool}) -> {Sh.is_done(o) == True{} : Bool}:
  match o:
    case Oc.Outcome.halt{_, _}: {==}
    case Oc.Outcome.yield{_}: {==}
    case Oc.Outcome.out_of_memory{}: {==}
    case Oc.Outcome.out_of_stack{}: {==}
    case Oc.Outcome.refused{}: {==}
    case Oc.Outcome.no_result{}: {==}
    case Oc.Outcome.unsupported{}: {==}
    case Oc.Outcome.trap{}: {==}
    case Oc.Outcome.not_done{}: e

def last.done(ss: List<&2, F.Said>, e: {Sh.is_done(Mp.trace(ss)) == True{} : Bool}) -> {Sh.is_done(F.Cut.last(ss)) == True{} : Bool}:
  match ss:
    case Nil{}: {==}
    case Con{F.Said.asks{+q}, +rest}: last.done(rest, done.cons(q, Mp.trace(rest), e))
    case Con{F.Said.ends{Oc.Outcome.halt{_, _}}, _}: {==}
    case Con{F.Said.ends{Oc.Outcome.yield{_}}, _}: {==}
    case Con{F.Said.ends{Oc.Outcome.out_of_memory{}}, _}: {==}
    case Con{F.Said.ends{Oc.Outcome.out_of_stack{}}, _}: {==}
    case Con{F.Said.ends{Oc.Outcome.refused{}}, _}: {==}
    case Con{F.Said.ends{Oc.Outcome.no_result{}}, _}: {==}
    case Con{F.Said.ends{Oc.Outcome.unsupported{}}, _}: {==}
    case Con{F.Said.ends{Oc.Outcome.trap{}}, _}: {==}
    case Con{F.Said.ends{Oc.Outcome.not_done{}}, _}: e

def Sh.enough_fuel_does_not_stop(g, f, w, e, p, vs, i, rs, hears, done):
  last.done(Sh.says(Sh.heard(g, p, vs), Mo.Module.new{f, w, e}),
    %Equal.sym(List<&2, T.Bytes()>, Sh.heard(g, p, vs), Con{i, rs}, hears) : {Sh.is_done(Mp.trace(Sh.says(_, Mo.Module.new{f, w, e}))) == True{} : Bool}
    %Equal.sym(Oc.Outcome, Mp.trace(Sh.says(Con{i, rs}, Mo.Module.new{f, w, e})), W.Wasm.run_session(f, w, i, rs, e), Mp.session_is_talk(f, w, i, rs, e)) : {Sh.is_done(_) == True{} : Bool}
    done)

# a step of the coordinator
def Says(p: H.Pulse<St.State>) -> Type:
  Either<Sigma<St.State, t => Sigma<T.Bytes(), q => {p == H.Pulse.reply{t, q} : H.Pulse<St.State>}>>,
    Sigma<St.State, t => Sigma<T.Bytes(), bs => {p == H.Pulse.end{t, Oc.Outcome.halt{Nil{}, bs}} : H.Pulse<St.State>}>>>

def told.none() -> Says(H.Pulse.reply{St.State.ends{Nil{}}, Nil{}}):
  Inl{(St.State.ends{Nil{}}, (Nil{}, {==}))}

def told(p: H.Pulse<Lo.Low<To.Top>>) -> Says(St.told(p)):
  match p:
    case H.Pulse.reply{+s, Con{+x, +xs}}: Inl{(St.State.runs{s}, (Con{x, xs}, {==}))}
    case H.Pulse.reply{+s, Nil{}}: Inl{(St.State.runs{s}, (St.nothing(), {==}))}
    case H.Pulse.end{_, Oc.Outcome.halt{_, +bs}}: Inl{(St.State.ends{bs}, (Nil{}, {==}))}
    case H.Pulse.end{_, Oc.Outcome.yield{_}}: told.none()
    case H.Pulse.end{_, Oc.Outcome.out_of_memory{}}: told.none()
    case H.Pulse.end{_, Oc.Outcome.out_of_stack{}}: told.none()
    case H.Pulse.end{_, Oc.Outcome.refused{}}: told.none()
    case H.Pulse.end{_, Oc.Outcome.no_result{}}: told.none()
    case H.Pulse.end{_, Oc.Outcome.unsupported{}}: told.none()
    case H.Pulse.end{_, Oc.Outcome.trap{}}: told.none()
    case H.Pulse.end{_, Oc.Outcome.not_done{}}: told.none()

def Sh.a_step_asks_or_ends(s, a):
  match s:
    case St.State.runs{+t}: told(Lo.Low.step(~To.Top, ~To.Top.next, t, a))
    case St.State.ends{+bs}: Inr{(St.State.ends{Nil{}}, (bs, {==}))}
