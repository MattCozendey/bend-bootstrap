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
import ../../../Shared/proofs/lin.bend as L
import ../../Runtime/proofs/gc_num.bend as Nm
import ./sim_spec.bend as Ss
import ./done_spec.bend as Ds
import ./run_goes.bend as Rg
import ./run_input.bend as Ri
import ./run_turn.bend as Tu
import ./run_answers.bend as An

def double.le(+a: Nat, +b: Nat, +h: Gc.Le(a, b)) -> Gc.Le(Nat.double(a), Nat.double(b)):
  %Equal.sym(Nat, Nat.double(a), Nat.add(a, a), Nm.double.add(a)) : Gc.Le(_, Nat.double(b))
  %Equal.sym(Nat, Nat.double(b), Nat.add(b, b), Nm.double.add(b)) : Gc.Le(Nat.add(a, a), _)
  L.le.sum(a, b, a, b, h, h)

def steps(+a: Nat, +b: Nat, h: Gc.Le(a, b)) -> Gc.Le(Gc.Steps(a), Gc.Steps(b)):
  K.le.mono(64n, Nat.double(Nat.double(Nat.mul(a, Nt.Page.words()))), Nat.double(Nat.double(Nat.mul(b, Nt.Page.words()))), double.le(Nat.double(Nat.mul(a, Nt.Page.words())), Nat.double(Nat.mul(b, Nt.Page.words())), double.le(Nat.mul(a, Nt.Page.words()), Nat.mul(b, Nt.Page.words()), L.le.mul(a, b, Nt.Page.words(), h))))

def turn.bound(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +top: Nat, +h: Gc.Le(max, top), +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +m: Nat) -> Gc.Le(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, m), An.Turn.bound(Ss.Fix{y, q, top, st, ps}, f, i, m)):
  L.le([List.length(&2, Word(8n), i), Gc.Steps(max), Gc.Steps(top), m, Rg.Last(Ss.Fix{y, q, max, st, ps}, Fl.State.run(m, Ss.Fix.bs(Ss.Fix{y, q, top, st, ps}), Fl.Step.next{Fs.Turn.start(f, i)})), Rg.Last(Ss.Fix{y, q, top, st, ps}, Fl.State.run(m, Ss.Fix.bs(Ss.Fix{y, q, top, st, ps}), Fl.Step.next{Fs.Turn.start(f, i)}))], [L.F{L.V{1n}, L.V{2n}}, L.F{L.V{4n}, L.V{5n}}], L.P{L.P{L.P{L.C{2n}, L.V{0n}}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.P{L.P{L.C{2n}, L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}}, L.P{L.P{L.C{2n}, L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}}, L.P{L.C{2n}, L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}}}}, L.V{4n}}}}, L.P{L.P{L.P{L.C{2n}, L.V{0n}}, L.P{L.C{1n}, L.V{2n}}}, L.P{L.C{1n}, L.P{L.P{L.P{L.C{2n}, L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}}, L.P{L.P{L.C{2n}, L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}}, L.P{L.C{2n}, L.P{L.V{3n}, L.P{L.V{3n}, L.V{3n}}}}}}, L.V{5n}}}}, (steps(max, top, h), ({\{Fl.Step.done: +v => L.le([Gc.Steps(max), Gc.Steps(top), Ds.Val.size(v)], [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}], L.P{L.P{L.C{3n}, L.V{0n}}, L.P{L.V{2n}, L.P{L.C{256n}, L.V{0n}}}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.P{L.V{2n}, L.P{L.C{256n}, L.V{1n}}}}, (steps(max, top, h), (steps(max, top, h), {==}))); \{Fl.Step.next: _ => K.le.mono(3n, Gc.Steps(max), Gc.Steps(top), steps(max, top, h)); \{Fl.Step.stuck: K.le.mono(3n, Gc.Steps(max), Gc.Steps(top), steps(max, top, h)); \{Fl.Step.wrong: K.le.mono(3n, Gc.Steps(max), Gc.Steps(top), steps(max, top, h)); \{}}}}} : @e2: Fl.Step -> Gc.Le(Rg.Last(Ss.Fix{y, q, max, st, ps}, e2), Rg.Last(Ss.Fix{y, q, top, st, ps}, e2))}(Fl.State.run(m, Ss.Fix.bs(Ss.Fix{y, q, top, st, ps}), Fl.Step.next{Fs.Turn.start(f, i)})), {==})))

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
      L.le.sum(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, Some{k}, r, m), An.Turn.bound(Ss.Fix{y, q, top, st, ps}, Some{k}, r, m), An.Turns.bound(rest, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, q, top, st, ps}), Some{k}, r), Ss.Fix{y, q, max, st, ps}, m), An.Turns.bound(rest, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, q, top, st, ps}), Some{k}, r), Ss.Fix{y, q, top, st, ps}, m),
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
  L.le.sum(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, m), An.Turn.bound(Ss.Fix{y, q, top, st, ps}, f, i, m), An.Turns.bound(rs, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, q, top, st, ps}), f, i), Ss.Fix{y, q, max, st, ps}, m), An.Turns.bound(rs, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, q, top, st, ps}), f, i), Ss.Fix{y, q, top, st, ps}, m),
    turn.bound(y, q, max, st, ps, top, h, f, i, m), turns(rs, Fs.Flow.turn(m, Ss.Fix.bs(Ss.Fix{y, q, top, st, ps}), f, i), y, q, max, st, ps, top, h, m))
