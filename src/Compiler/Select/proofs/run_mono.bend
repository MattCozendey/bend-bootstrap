# selection: enough steps for each engine
# =======================================
#
# The bounds of run_answers.bend grow with the pages that the engine may give. No engine gives
# more than 2^16, so one bound serves all.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_num.bend as Nm
import ./sim_spec.bend as Ss
import ./done_spec.bend as Ds
import ./run_goes.bend as Rg
import ./run_input.bend as Ri
import ./run_turn.bend as Tu
import ./run_answers.bend as An
import ../../../Shared/proofs/nums.bend as Nu

def double.le(+a: Nat, +b: Nat, +h: Gc.Le(a, b)) -> Gc.Le(Nat.double(a), Nat.double(b)):
  %Equal.sym(Nat, Nat.double(a), Nat.add(a, a), Nm.double.add(a)) : Gc.Le(_, Nat.double(b))
  %Equal.sym(Nat, Nat.double(b), Nat.add(b, b), Nm.double.add(b)) : Gc.Le(Nat.add(a, a), _)
  L.le.both(a, b, a, b, h, h)

def steps.of(+a: Nat, +b: Nat, +w: Nat, h: Gc.Le(a, b)) -> Gc.Le(Nat.add(Nu.n64(), Nat.double(Nat.double(Nat.mul(a, w)))), Nat.add(Nu.n64(), Nat.double(Nat.double(Nat.mul(b, w))))):
  K.le.mono(Nu.n64(), Nat.double(Nat.double(Nat.mul(a, w))), Nat.double(Nat.double(Nat.mul(b, w))), double.le(Nat.double(Nat.mul(a, w)), Nat.double(Nat.mul(b, w)), double.le(Nat.mul(a, w), Nat.mul(b, w), L.le.mul(a, b, w, h))))

def steps(+a: Nat, +b: Nat, h: Gc.Le(a, b)) -> Gc.Le(Gc.Steps(a), Gc.Steps(b)):
  steps.of(a, b, Nt.Page.words(), h)

# the last round
def last(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +top: Nat, +h: Gc.Le(max, top), e: Fl.Step) -> Gc.Le(Rg.Last(Ss.Fix{y, q, max, st, ps}, e), Rg.Last(Ss.Fix{y, q, top, st, ps}, e)):
  match e:
    case Fl.Step.done{+v}:
      L.lin([Gc.Steps(max), Gc.Steps(top), Ds.Val.size(v)], L.P{L.P{L.C{3n}, L.V{0n}}, L.P{L.V{2n}, L.P{L.C{Nu.n256()}, L.V{0n}}}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.P{L.V{2n}, L.P{L.C{Nu.n256()}, L.V{1n}}}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}], (steps(max, top, h), (steps(max, top, h), Unit{})), {==})
    case Fl.Step.next{_}:
      K.le.mono(3n, Gc.Steps(max), Gc.Steps(top), steps(max, top, h))
    case Fl.Step.stuck{}:
      K.le.mono(3n, Gc.Steps(max), Gc.Steps(top), steps(max, top, h))
    case Fl.Step.wrong{}:
      K.le.mono(3n, Gc.Steps(max), Gc.Steps(top), steps(max, top, h))

# a turn
def turn(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +top: Nat, +h: Gc.Le(max, top), +i: List<&2, Word(8n)>, +m: Nat, +e: Fl.Step) -> Gc.Le(Tu.Bound(Ss.Fix{y, q, max, st, ps}, i, m, e), Tu.Bound(Ss.Fix{y, q, top, st, ps}, i, m, e)):
  L.lin([List.length(&2, Word(8n), i), Gc.Steps(max), Gc.Steps(top), m, Rg.Last(Ss.Fix{y, q, max, st, ps}, e), Rg.Last(Ss.Fix{y, q, top, st, ps}, e)],
    L.P{L.P{L.P{L.C{2n}, L.V{0n}}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.P{L.P{L.C{2n}, L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}}, L.P{L.P{L.C{2n}, L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}}, L.P{L.C{2n}, L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}}}}, L.V{4n}}}}, L.P{L.P{L.P{L.C{2n}, L.V{0n}}, L.P{L.C{1n}, L.V{2n}}}, L.P{L.C{1n}, L.P{L.P{L.P{L.C{2n}, L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}}, L.P{L.P{L.C{2n}, L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}}, L.P{L.C{2n}, L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}}}}, L.V{5n}}}}, [L.F{L.V{1n}, L.V{2n}}, L.F{L.V{4n}, L.V{5n}}], (steps(max, top, h), (last(y, q, max, st, ps, top, h, e), Unit{})), {==})

def turn.bound(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +top: Nat, +h: Gc.Le(max, top), +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +m: Nat) -> Gc.Le(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, m), An.Turn.bound(Ss.Fix{y, q, top, st, ps}, f, i, m)):
  turn(y, q, max, st, ps, top, h, i, m, Fl.State.run(m, Ss.Fix.bs(Ss.Fix{y, q, top, st, ps}), Fl.Step.next{Fs.Turn.start(f, i)}))

# a session
def turns(rs: List<&2, List<&2, Word(8n)>>, t: Fs.Turn, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +top: Nat, +h: Gc.Le(max, top), +m: Nat) -> Gc.Le(An.Turns.bound(rs, t, Ss.Fix{y, q, max, st, ps}, m), An.Turns.bound(rs, t, Ss.Fix{y, q, top, st, ps}, m)):
  match rs t:
    case Nil{} Fs.Turn.halt{_}:
      {==}
    case Nil{} Fs.Turn.ask{_, _}:
      {==}
    case Nil{} Fs.Turn.none{}:
      {==}
    case Nil{} Fs.Turn.wrong{}:
      {==}
    case Nil{} Fs.Turn.more{}:
      {==}
    case Con{_, _} Fs.Turn.halt{_}:
      {==}
    case Con{+r, +rest} Fs.Turn.ask{_, +k}:
      L.le.both(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, Some{k}, r, m), An.Turn.bound(Ss.Fix{y, q, top, st, ps}, Some{k}, r, m), An.Turns.bound(rest, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, q, top, st, ps}), Some{k}, r), Ss.Fix{y, q, max, st, ps}, m), An.Turns.bound(rest, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, q, top, st, ps}), Some{k}, r), Ss.Fix{y, q, top, st, ps}, m),
        turn.bound(y, q, max, st, ps, top, h, Some{k}, r, m), turns(rest, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, q, top, st, ps}), Some{k}, r), y, q, max, st, ps, top, h, m))
    case Con{_, _} Fs.Turn.none{}:
      {==}
    case Con{_, _} Fs.Turn.wrong{}:
      {==}
    case Con{_, _} Fs.Turn.more{}:
      {==}

# LAW: the steps for a whole run
def bound(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +top: Nat, +h: Gc.Le(max, top), +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +m: Nat) ->
  Gc.Le(Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, m), An.Turns.bound(rs, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), f, i), Ss.Fix{y, q, max, st, ps}, m)), Nat.add(An.Turn.bound(Ss.Fix{y, q, top, st, ps}, f, i, m), An.Turns.bound(rs, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, q, top, st, ps}), f, i), Ss.Fix{y, q, top, st, ps}, m))):
  L.le.both(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, m), An.Turn.bound(Ss.Fix{y, q, top, st, ps}, f, i, m), An.Turns.bound(rs, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, q, top, st, ps}), f, i), Ss.Fix{y, q, max, st, ps}, m), An.Turns.bound(rs, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, q, top, st, ps}), f, i), Ss.Fix{y, q, top, st, ps}, m),
    turn.bound(y, q, max, st, ps, top, h, f, i, m), turns(rs, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, q, top, st, ps}), f, i), y, q, max, st, ps, top, h, m))
