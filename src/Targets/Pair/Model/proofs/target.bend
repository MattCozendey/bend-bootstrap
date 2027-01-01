# Proof of the law of target.bend
import Base
import ../../../../Shared/tree.bend as Tr
import ../../../Wasm/Model/impl.bend as W
import ../../../Wasm/Model/host.bend as Wh
import ../../../shared/target.bend as T
import ../../../shared/outcome.bend as Oc
import ../../instances.bend as I
import ../../steps.bend as St
import ../raw.bend as Raw
import ../follows.bend as F
import ../module.bend as Mo
import ../shipped.bend as Sh
import ../target.bend as Tg
import ./follows.bend as Fo
import ./shipped.bend as Shp

# the run with the module is the run with the steps that stop where it does
def stopped(as: List<&2, T.Bytes()>, +g: Nat, +f: Nat, +v: T.Bytes(), +e: W.Wasm.Engine, +p: Raw.Raw.Plan<I.X>, +vs: List<&2, Raw.Raw.Seen>, +hears: {Sh.answered(g, Mo.Module.new{f, v, e}, p, vs) == as : List<&2, T.Bytes()>},
  same: @+a: T.Bytes() -> @+rest: List<&2, T.Bytes()> -> {Sh.answered(g, Mo.Module.new{f, v, e}, p, vs) == Con{a, rest} : List<&2, T.Bytes()>} -> {Sh.steps(Con{a, rest}) == Sh.words(W.Wasm.run_session(f, v, a, rest, e)) : List<&2, F.Said>}) ->
  {Sh.run(g, Mo.Module.new{f, v, e}, p, vs) == Sh.run.stopped(g, Sh.count(g, Mo.Module.new{f, v, e}, p, vs), Sh.stop(g, Mo.Module.new{f, v, e}, p, vs), p, vs) : Oc.Outcome}:
  match as:
    case Nil{}: Sh.shipped_is_silent(g, Mo.Module.new{f, v, e}, p, vs, hears)
    case Con{+a, +rest}: Sh.shipped_is_stopped(g, f, v, e, p, vs, a, rest, hears, same(a, rest, hears))

def alike(-o: Oc.Outcome, -s: Oc.Outcome, -a: Oc.Outcome, -b: Oc.Outcome, +q: {s == a : Oc.Outcome}, h: Fo.Alike(o, a, b)) ->
  Either<{s == b : Oc.Outcome}, Pair({s == Oc.Outcome.not_done{} : Oc.Outcome}, {o == Oc.Outcome.not_done{} : Oc.Outcome})>:
  %Equal.sym(Oc.Outcome, s, a, q) : Either<{_ == b : Oc.Outcome}, Pair({_ == Oc.Outcome.not_done{} : Oc.Outcome}, {o == Oc.Outcome.not_done{} : Oc.Outcome})>
  h

def Tg.the_pair_that_ships_is_a_pair(f, w, i, rs, d, g, v, e, same):
  match d:
    case Tg.Driver{+u, +roles, +vs, +n}:
      +p = {Raw.Raw.Plan{roles, I.X.wasm{f, Wh.Wasm.Resident.new{w, u}}, i, rs} : Raw.Raw.Plan<I.X>}
      +m = {Mo.Module.new{g, v, e} : Mo.Module}
      alike(Sh.stop(2n+f, m, p, vs), Sh.run(2n+f, m, p, vs), Sh.run.stopped(2n+f, Sh.count(2n+f, m, p, vs), Sh.stop(2n+f, m, p, vs), p, vs), Sh.run.stopped(2n+f, Sh.count(2n+f, m, p, vs), Oc.Outcome.out_of_memory{}, p, vs),
        stopped(Sh.answered(2n+f, m, p, vs), 2n+f, g, v, e, p, vs, {==}, same),
        Fo.session.alike(~I.X, ~Sh.drive, ~I.read, ~I.restore, ~St.State, ~St.step, 2n+f, Sh.count(2n+f, m, p, vs), Sh.stop(2n+f, m, p, vs), St.start(), p, vs, Fo.last.is_no_halt(Sh.says(Sh.heard(2n+f, p, vs), m))))
