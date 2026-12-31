# What a module says to the inputs of a run, one turn after the other, is its session in the model of WASM
import Base
import ../../../Wasm/Model/impl.bend as W
import ../../../shared/target.bend as T
import ../../../shared/outcome.bend as Oc
import ../host.bend as H
import ../follows.bend as F
import ../module.bend as Mo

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
