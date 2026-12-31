# A replay with the requests so far is the session of the same program on all responses
import Base
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../Wasm/Model/impl.bend as W
import ../../Wasm/Model/host.bend as Wh
import ../../Spirv/Model/impl.bend as S
import ../../Spirv/Model/host.bend as Sh

# a session with less responses gave o, and it is right about the requests qs: a trace is just these requests with no result
def Fits(o: Oc.Outcome, qs: List<&2, T.Bytes()>) -> Type:
  match o:
    case Oc.Outcome.halt{_, _}: Empty
    case Oc.Outcome.yield{ps}: {ps == qs : List<&2, T.Bytes()>}
    case _: Unit

# qs are the first requests of the program: with the first k responses it stops at the request k + 1 of them, or at a limit
def Sent(run: Nat -> List<&2, T.Bytes()> -> Oc.Outcome, +rs: List<&2, T.Bytes()>, +qs: List<&2, T.Bytes()>) -> Type:
  @+g: Nat -> @+k: Nat -> {Nat.is_lt(k, List.length(&2, T.Bytes(), qs)) == True{} : Bool} ->
    Fits(run(g)(List.take(&2, T.Bytes(), rs, k)), List.take(&2, T.Bytes(), qs, 1n+k))

# WASM, for any module w, any engine d and any fuel f. Each request of qs has a response
def Wasm.restore_is_run() -> Type:
  @+f: Nat -> @+w: T.Bytes() -> @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> -> @+d: W.Wasm.Engine -> @+qs: List<&2, T.Bytes()> ->
    {Nat.is_le(List.length(&2, T.Bytes(), qs), List.length(&2, T.Bytes(), rs)) == True{} : Bool} ->
    Sent(g => xs => W.Wasm.run_session(g, w, i, xs, d), rs, qs) ->
    {Wh.Wasm.restore(f, w, i, rs, d, qs) == W.Wasm.run_session(f, w, i, rs, d) : Oc.Outcome}

# SPIR-V, for any module w, any driver d and any fuel f
def Spirv.restore_is_run() -> Type:
  @+f: Nat -> @+w: T.Bytes() -> @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> -> @+d: S.Spirv.Driver -> @+qs: List<&2, T.Bytes()> ->
    {Nat.is_le(List.length(&2, T.Bytes(), qs), List.length(&2, T.Bytes(), rs)) == True{} : Bool} ->
    Sent(g => xs => S.Spirv.run(g, w, i, xs, d), rs, qs) ->
    {Sh.Spirv.restore(f, w, i, rs, d, qs) == S.Spirv.run(f, w, i, rs, d) : Oc.Outcome}
