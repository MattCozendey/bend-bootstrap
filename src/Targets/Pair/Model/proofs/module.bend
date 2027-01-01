# What a module says to the inputs of a run, one turn after the other, is its session in the model of WASM
import Base
import ../../../Wasm/Model/impl.bend as W
import ../../../shared/target.bend as T
import ../../../shared/outcome.bend as Oc
import ../host.bend as H
import ../follows.bend as F
import ../module.bend as Mo
import ./follows.bend as Fo
import ../shipped.bend as Sh
import ../../../../Shared/proofs/kit.bend as K

# the session that these words make
def trace(ss: List<&2, F.Said>) -> Oc.Outcome:
  match ss:
    case Nil{}: Oc.Outcome.yield{Nil{}}
    case Con{F.Said.asks{q}, rest}: W.Wasm.session.cons(q, trace(rest))
    case Con{F.Said.ends{o}, _}: o

def talk(rs: List<&2, T.Bytes()>, m: Mo.Module) -> List<&2, F.Said>:
  F.talk(~Mo.Module, ~Mo.Module.next, rs, m)

def turn(+rs: List<&2, T.Bytes()>, t: W.Wasm.Turn) ->
  {trace(F.said(~Mo.Module, Mo.Module.said(t), m => F.talk(~Mo.Module, ~Mo.Module.next, rs, m))) == W.Wasm.run_session.turn(rs, t) : Oc.Outcome}:
  match rs t:
    case Nil{} W.Wasm.Turn.effect{q, x, left}: {==}
    case Con{+r, +more} W.Wasm.Turn.effect{+q, +x, +left}:
      Equal.cong(Oc.Outcome, Oc.Outcome, o => W.Wasm.session.cons(q, o),
        trace(F.said(~Mo.Module, Mo.Module.said(W.Wasm.turn(left, x, r)), m => F.talk(~Mo.Module, ~Mo.Module.next, more, m))),
        W.Wasm.run_session.turn(more, W.Wasm.turn(left, x, r)), turn(more, W.Wasm.turn(left, x, r)))
    case Nil{} W.Wasm.Turn.halt{out}: {==}
    case Nil{} W.Wasm.Turn.out_of_memory{}: {==}
    case Nil{} W.Wasm.Turn.out_of_stack{}: {==}
    case Nil{} W.Wasm.Turn.no_result{}: {==}
    case Nil{} W.Wasm.Turn.unsupported{}: {==}
    case Nil{} W.Wasm.Turn.trap{}: {==}
    case Nil{} W.Wasm.Turn.not_done{}: {==}
    case Con{_, _} W.Wasm.Turn.halt{out}: {==}
    case Con{_, _} W.Wasm.Turn.out_of_memory{}: {==}
    case Con{_, _} W.Wasm.Turn.out_of_stack{}: {==}
    case Con{_, _} W.Wasm.Turn.no_result{}: {==}
    case Con{_, _} W.Wasm.Turn.unsupported{}: {==}
    case Con{_, _} W.Wasm.Turn.trap{}: {==}
    case Con{_, _} W.Wasm.Turn.not_done{}: {==}

def entered(ok: Bool, +f: Nat, +x: W.Wasm.Instance, +i: T.Bytes(), +rs: List<&2, T.Bytes()>) ->
  {trace(F.said(~Mo.Module, Mo.Module.enter(ok, f, x, i), m => F.talk(~Mo.Module, ~Mo.Module.next, rs, m))) == W.Wasm.run_session.instance(ok, f, x, i, rs) : Oc.Outcome}:
  match ok:
    case True{}: turn(rs, W.Wasm.turn(f, x, i))
    case False{}: {==}

def made(+f: Nat, m: W.Wasm.Made, +i: T.Bytes(), +rs: List<&2, T.Bytes()>) ->
  {trace(F.said(~Mo.Module, Mo.Module.made(f, m, i), k => F.talk(~Mo.Module, ~Mo.Module.next, rs, k))) == W.Wasm.run_session.made(f, m, i, rs) : Oc.Outcome}:
  match m:
    case W.Wasm.Made.instance{+x, +used}: entered(W.Wasm.run.is_host(x), Nat.sub(f, used), x, i, rs)
    case W.Wasm.Made.unsupported{}: {==}
    case W.Wasm.Made.refused{}: {==}
    case W.Wasm.Made.out_of_memory{}: {==}
    case W.Wasm.Made.trap{}: {==}
    case W.Wasm.Made.exception{}: {==}
    case W.Wasm.Made.out_of_stack{}: {==}
    case W.Wasm.Made.not_done{}: {==}

# THE LEMMA, for each module, engine, fuel, input and list of responses
def session_is_talk(+f: Nat, +w: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +e: W.Wasm.Engine) ->
  {trace(talk(Con{i, rs}, Mo.Module.new{f, w, e})) == W.Wasm.run_session(f, w, i, rs, e) : Oc.Outcome}:
  made(f, W.Wasm.instantiate(f, w, e), i, rs)

# A session that is a trace has these words
# -----------------------------------------

def cons.words(+q: T.Bytes(), o: Oc.Outcome, e: {Sh.is_trace(W.Wasm.session.cons(q, o)) == True{} : Bool}) -> {Con{F.Said.asks{q}, Sh.words(o)} == Sh.words(W.Wasm.session.cons(q, o)) : List<&2, F.Said>}:
  match o:
    case Oc.Outcome.halt{qs, bs}: {==}
    case Oc.Outcome.yield{qs}: {==}
    case Oc.Outcome.out_of_memory{}: K.ff({Con{F.Said.asks{q}, Nil{}} == Nil{} : List<&2, F.Said>}, e)
    case Oc.Outcome.out_of_stack{}: K.ff({Con{F.Said.asks{q}, Nil{}} == Nil{} : List<&2, F.Said>}, e)
    case Oc.Outcome.refused{}: K.ff({Con{F.Said.asks{q}, Nil{}} == Nil{} : List<&2, F.Said>}, e)
    case Oc.Outcome.no_result{}: K.ff({Con{F.Said.asks{q}, Nil{}} == Nil{} : List<&2, F.Said>}, e)
    case Oc.Outcome.unsupported{}: K.ff({Con{F.Said.asks{q}, Nil{}} == Nil{} : List<&2, F.Said>}, e)
    case Oc.Outcome.trap{}: K.ff({Con{F.Said.asks{q}, Nil{}} == Nil{} : List<&2, F.Said>}, e)
    case Oc.Outcome.not_done{}: K.ff({Con{F.Said.asks{q}, Nil{}} == Nil{} : List<&2, F.Said>}, e)

def cons.trace(+q: T.Bytes(), o: Oc.Outcome, e: {Sh.is_trace(W.Wasm.session.cons(q, o)) == True{} : Bool}) -> {Sh.is_trace(o) == True{} : Bool}:
  match o:
    case Oc.Outcome.halt{qs, bs}: e
    case Oc.Outcome.yield{qs}: e
    case Oc.Outcome.out_of_memory{}: e
    case Oc.Outcome.out_of_stack{}: e
    case Oc.Outcome.refused{}: e
    case Oc.Outcome.no_result{}: e
    case Oc.Outcome.unsupported{}: e
    case Oc.Outcome.trap{}: e
    case Oc.Outcome.not_done{}: e

def turn.words(+rs: List<&2, T.Bytes()>, t: W.Wasm.Turn, +e: {Sh.is_trace(W.Wasm.run_session.turn(rs, t)) == True{} : Bool}) ->
  {F.said(~Mo.Module, Mo.Module.said(t), m => F.talk(~Mo.Module, ~Mo.Module.next, rs, m)) == Sh.words(W.Wasm.run_session.turn(rs, t)) : List<&2, F.Said>}:
  match rs t:
    case Nil{} W.Wasm.Turn.effect{q, x, left}: {==}
    case Con{+r, +more} W.Wasm.Turn.effect{+q, +x, +left}:
      Equal.trans(List<&2, F.Said>, Con{F.Said.asks{q}, F.said(~Mo.Module, Mo.Module.said(W.Wasm.turn(left, x, r)), m => F.talk(~Mo.Module, ~Mo.Module.next, more, m))},
        Con{F.Said.asks{q}, Sh.words(W.Wasm.run_session.turn(more, W.Wasm.turn(left, x, r)))}, Sh.words(W.Wasm.session.cons(q, W.Wasm.run_session.turn(more, W.Wasm.turn(left, x, r)))),
        Equal.cong(List<&2, F.Said>, List<&2, F.Said>, ss => Con{F.Said.asks{q}, ss}, F.said(~Mo.Module, Mo.Module.said(W.Wasm.turn(left, x, r)), m => F.talk(~Mo.Module, ~Mo.Module.next, more, m)),
          Sh.words(W.Wasm.run_session.turn(more, W.Wasm.turn(left, x, r))),
          turn.words(more, W.Wasm.turn(left, x, r), cons.trace(q, W.Wasm.run_session.turn(more, W.Wasm.turn(left, x, r)), e))),
        cons.words(q, W.Wasm.run_session.turn(more, W.Wasm.turn(left, x, r)), e))
    case Nil{} W.Wasm.Turn.halt{+out}: {==}
    case Nil{} W.Wasm.Turn.out_of_memory{}: K.ff({F.said(~Mo.Module, Mo.Module.said(W.Wasm.Turn.out_of_memory{}), m => F.talk(~Mo.Module, ~Mo.Module.next, Nil{}, m)) == Sh.words(W.Wasm.run_session.turn(Nil{}, W.Wasm.Turn.out_of_memory{})) : List<&2, F.Said>}, e)
    case Nil{} W.Wasm.Turn.out_of_stack{}: K.ff({F.said(~Mo.Module, Mo.Module.said(W.Wasm.Turn.out_of_stack{}), m => F.talk(~Mo.Module, ~Mo.Module.next, Nil{}, m)) == Sh.words(W.Wasm.run_session.turn(Nil{}, W.Wasm.Turn.out_of_stack{})) : List<&2, F.Said>}, e)
    case Nil{} W.Wasm.Turn.no_result{}: K.ff({F.said(~Mo.Module, Mo.Module.said(W.Wasm.Turn.no_result{}), m => F.talk(~Mo.Module, ~Mo.Module.next, Nil{}, m)) == Sh.words(W.Wasm.run_session.turn(Nil{}, W.Wasm.Turn.no_result{})) : List<&2, F.Said>}, e)
    case Nil{} W.Wasm.Turn.unsupported{}: K.ff({F.said(~Mo.Module, Mo.Module.said(W.Wasm.Turn.unsupported{}), m => F.talk(~Mo.Module, ~Mo.Module.next, Nil{}, m)) == Sh.words(W.Wasm.run_session.turn(Nil{}, W.Wasm.Turn.unsupported{})) : List<&2, F.Said>}, e)
    case Nil{} W.Wasm.Turn.trap{}: K.ff({F.said(~Mo.Module, Mo.Module.said(W.Wasm.Turn.trap{}), m => F.talk(~Mo.Module, ~Mo.Module.next, Nil{}, m)) == Sh.words(W.Wasm.run_session.turn(Nil{}, W.Wasm.Turn.trap{})) : List<&2, F.Said>}, e)
    case Nil{} W.Wasm.Turn.not_done{}: K.ff({F.said(~Mo.Module, Mo.Module.said(W.Wasm.Turn.not_done{}), m => F.talk(~Mo.Module, ~Mo.Module.next, Nil{}, m)) == Sh.words(W.Wasm.run_session.turn(Nil{}, W.Wasm.Turn.not_done{})) : List<&2, F.Said>}, e)
    case Con{+r, +more} W.Wasm.Turn.halt{+out}: {==}
    case Con{+r, +more} W.Wasm.Turn.out_of_memory{}: K.ff({F.said(~Mo.Module, Mo.Module.said(W.Wasm.Turn.out_of_memory{}), m => F.talk(~Mo.Module, ~Mo.Module.next, Con{r, more}, m)) == Sh.words(W.Wasm.run_session.turn(Con{r, more}, W.Wasm.Turn.out_of_memory{})) : List<&2, F.Said>}, e)
    case Con{+r, +more} W.Wasm.Turn.out_of_stack{}: K.ff({F.said(~Mo.Module, Mo.Module.said(W.Wasm.Turn.out_of_stack{}), m => F.talk(~Mo.Module, ~Mo.Module.next, Con{r, more}, m)) == Sh.words(W.Wasm.run_session.turn(Con{r, more}, W.Wasm.Turn.out_of_stack{})) : List<&2, F.Said>}, e)
    case Con{+r, +more} W.Wasm.Turn.no_result{}: K.ff({F.said(~Mo.Module, Mo.Module.said(W.Wasm.Turn.no_result{}), m => F.talk(~Mo.Module, ~Mo.Module.next, Con{r, more}, m)) == Sh.words(W.Wasm.run_session.turn(Con{r, more}, W.Wasm.Turn.no_result{})) : List<&2, F.Said>}, e)
    case Con{+r, +more} W.Wasm.Turn.unsupported{}: K.ff({F.said(~Mo.Module, Mo.Module.said(W.Wasm.Turn.unsupported{}), m => F.talk(~Mo.Module, ~Mo.Module.next, Con{r, more}, m)) == Sh.words(W.Wasm.run_session.turn(Con{r, more}, W.Wasm.Turn.unsupported{})) : List<&2, F.Said>}, e)
    case Con{+r, +more} W.Wasm.Turn.trap{}: K.ff({F.said(~Mo.Module, Mo.Module.said(W.Wasm.Turn.trap{}), m => F.talk(~Mo.Module, ~Mo.Module.next, Con{r, more}, m)) == Sh.words(W.Wasm.run_session.turn(Con{r, more}, W.Wasm.Turn.trap{})) : List<&2, F.Said>}, e)
    case Con{+r, +more} W.Wasm.Turn.not_done{}: K.ff({F.said(~Mo.Module, Mo.Module.said(W.Wasm.Turn.not_done{}), m => F.talk(~Mo.Module, ~Mo.Module.next, Con{r, more}, m)) == Sh.words(W.Wasm.run_session.turn(Con{r, more}, W.Wasm.Turn.not_done{})) : List<&2, F.Said>}, e)

def entered.words(ok: Bool, +f: Nat, +x: W.Wasm.Instance, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +e: {Sh.is_trace(W.Wasm.run_session.instance(ok, f, x, i, rs)) == True{} : Bool}) ->
  {F.said(~Mo.Module, Mo.Module.enter(ok, f, x, i), m => F.talk(~Mo.Module, ~Mo.Module.next, rs, m)) == Sh.words(W.Wasm.run_session.instance(ok, f, x, i, rs)) : List<&2, F.Said>}:
  match ok:
    case True{}: turn.words(rs, W.Wasm.turn(f, x, i), e)
    case False{}: K.ff({[F.Said.ends{Oc.Outcome.unsupported{}}] == Nil{} : List<&2, F.Said>}, e)

def made.words(+f: Nat, m: W.Wasm.Made, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +e: {Sh.is_trace(W.Wasm.run_session.made(f, m, i, rs)) == True{} : Bool}) ->
  {F.said(~Mo.Module, Mo.Module.made(f, m, i), k => F.talk(~Mo.Module, ~Mo.Module.next, rs, k)) == Sh.words(W.Wasm.run_session.made(f, m, i, rs)) : List<&2, F.Said>}:
  match m:
    case W.Wasm.Made.instance{+x, +used}: entered.words(W.Wasm.run.is_host(x), Nat.sub(f, used), x, i, rs, e)
    case W.Wasm.Made.unsupported{}: K.ff({[F.Said.ends{Oc.Outcome.unsupported{}}] == Nil{} : List<&2, F.Said>}, e)
    case W.Wasm.Made.refused{}: K.ff({[F.Said.ends{Oc.Outcome.refused{}}] == Nil{} : List<&2, F.Said>}, e)
    case W.Wasm.Made.out_of_memory{}: K.ff({[F.Said.ends{Oc.Outcome.out_of_memory{}}] == Nil{} : List<&2, F.Said>}, e)
    case W.Wasm.Made.trap{}: K.ff({[F.Said.ends{Oc.Outcome.trap{}}] == Nil{} : List<&2, F.Said>}, e)
    case W.Wasm.Made.exception{}: K.ff({[F.Said.ends{Oc.Outcome.trap{}}] == Nil{} : List<&2, F.Said>}, e)
    case W.Wasm.Made.out_of_stack{}: K.ff({[F.Said.ends{Oc.Outcome.out_of_stack{}}] == Nil{} : List<&2, F.Said>}, e)
    case W.Wasm.Made.not_done{}: K.ff({[F.Said.ends{Oc.Outcome.not_done{}}] == Nil{} : List<&2, F.Said>}, e)

def session.words(+f: Nat, +w: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +e: W.Wasm.Engine, +t: {Sh.is_trace(W.Wasm.run_session(f, w, i, rs, e)) == True{} : Bool}) ->
  {Sh.says(Con{i, rs}, Mo.Module.new{f, w, e}) == Sh.words(W.Wasm.run_session(f, w, i, rs, e)) : List<&2, F.Said>}:
  made.words(f, W.Wasm.instantiate(f, w, e), i, rs, t)

# What a coordinator says before it stops is a trace
# --------------------------------------------------

def trace.cons(+q: T.Bytes(), o: Oc.Outcome, e: {Sh.is_trace(o) == True{} : Bool}) -> {Sh.is_trace(W.Wasm.session.cons(q, o)) == True{} : Bool}:
  match o:
    case Oc.Outcome.halt{qs, bs}: e
    case Oc.Outcome.yield{qs}: e
    case Oc.Outcome.out_of_memory{}: e
    case Oc.Outcome.out_of_stack{}: e
    case Oc.Outcome.refused{}: e
    case Oc.Outcome.no_result{}: e
    case Oc.Outcome.unsupported{}: e
    case Oc.Outcome.trap{}: e
    case Oc.Outcome.not_done{}: e

def before.input(+rest: List<&2, T.Bytes()>, u: H.Pulse<Mo.Module>, more: @+m: Mo.Module -> {Sh.is_trace(trace(F.talk(~Mo.Module, ~Mo.Module.next, List.take(&2, T.Bytes(), rest, F.Cut.count(F.talk(~Mo.Module, ~Mo.Module.next, rest, m))), m))) == True{} : Bool}) ->
  {Sh.is_trace(trace(Fo.few(~Mo.Module, ~Mo.Module.next, F.Cut.count(F.said(~Mo.Module, u, k => F.talk(~Mo.Module, ~Mo.Module.next, rest, k))), rest, u))) == True{} : Bool}:
  match u:
    case H.Pulse.reply{+m, +q}: trace.cons(q, trace(F.talk(~Mo.Module, ~Mo.Module.next, List.take(&2, T.Bytes(), rest, F.Cut.count(F.talk(~Mo.Module, ~Mo.Module.next, rest, m))), m)), more(m))
    case H.Pulse.end{m, Oc.Outcome.halt{qs, bs}}: {==}
    case H.Pulse.end{m, Oc.Outcome.yield{qs}}: {==}
    case H.Pulse.end{m, Oc.Outcome.out_of_memory{}}: {==}
    case H.Pulse.end{m, Oc.Outcome.out_of_stack{}}: {==}
    case H.Pulse.end{m, Oc.Outcome.refused{}}: {==}
    case H.Pulse.end{m, Oc.Outcome.no_result{}}: {==}
    case H.Pulse.end{m, Oc.Outcome.unsupported{}}: {==}
    case H.Pulse.end{m, Oc.Outcome.trap{}}: {==}
    case H.Pulse.end{m, Oc.Outcome.not_done{}}: {==}

def before(as: List<&2, T.Bytes()>, +m: Mo.Module) -> {Sh.is_trace(trace(F.talk(~Mo.Module, ~Mo.Module.next, List.take(&2, T.Bytes(), as, F.Cut.count(F.talk(~Mo.Module, ~Mo.Module.next, as, m))), m))) == True{} : Bool}:
  match as:
    case Nil{}: {==}
    case Con{+a, +rest}:
      %Equal.sym(List<&2, F.Said>, F.talk(~Mo.Module, ~Mo.Module.next, List.take(&2, T.Bytes(), Con{a, rest}, F.Cut.count(F.said(~Mo.Module, Mo.Module.next(m, a), k => F.talk(~Mo.Module, ~Mo.Module.next, rest, k)))), m), Fo.few(~Mo.Module, ~Mo.Module.next, F.Cut.count(F.said(~Mo.Module, Mo.Module.next(m, a), k => F.talk(~Mo.Module, ~Mo.Module.next, rest, k))), rest, Mo.Module.next(m, a)),
        Fo.few.is(~Mo.Module, ~Mo.Module.next, F.Cut.count(F.said(~Mo.Module, Mo.Module.next(m, a), k => F.talk(~Mo.Module, ~Mo.Module.next, rest, k))), a, rest, m)) : {Sh.is_trace(trace(_)) == True{} : Bool}
      before.input(rest, Mo.Module.next(m, a), k => before(rest, k))
