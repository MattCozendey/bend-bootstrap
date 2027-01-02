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
import ./sim_spec.bend as Ss
import ./done_spec.bend as Ds
import ./run_goes.bend as Rg
import ./run_input.bend as Ri
import ./run_turn.bend as Tu
import ./run_answers.bend as An
import ../../../Shared/proofs/numop.bend as Q

def double.le(+a: Nat, +b: Nat, +h: Gc.Le(a, b)) -> Gc.Le(Nat.double(a), Nat.double(b)):
  %Equal.sym(Nat, Nat.double(a), Nat.add(a, a), Q.twice(a)) : Gc.Le(_, Nat.double(b))
  %Equal.sym(Nat, Nat.double(b), Nat.add(b, b), Q.twice(b)) : Gc.Le(Nat.add(a, a), _)
  L.le.sum(a, b, a, b, h, h)

def turn.bound(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +top: Nat, +h: Gc.Le(max, top), +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +m: Nat) -> Gc.Le(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, f, i, m), An.Turn.bound(Ss.Fix{y, q, top, st, ps}, f, i, m)):
  +t3 = K.le.mono(64n, Nat.double(Nat.double(Nat.mul(max, Nt.Page.words()))), Nat.double(Nat.double(Nat.mul(top, Nt.Page.words()))), double.le(Nat.double(Nat.mul(max, Nt.Page.words())), Nat.double(Nat.mul(top, Nt.Page.words())), double.le(Nat.mul(max, Nt.Page.words()), Nat.mul(top, Nt.Page.words()), L.le.mul(max, top, Nt.Page.words(), h))))
  +t2 = K.le.mono(3n, Gc.Steps(max), Gc.Steps(top), t3)
  +t1 = Fl.State.run(m, Ss.bs.Fix2(y, q, top, st, ps), Fl.Step.next{Fs.Turn.start(f, i)})
  L.le([List.length(&2, Word(8n), i), Gc.Steps(max), Gc.Steps(top), m, Rg.Last(Ss.Fix{y, q, max, st, ps}, t1), Rg.Last(Ss.Fix{y, q, top, st, ps}, t1)], [L.F{L.V{1n}, L.V{2n}}, L.F{L.V{4n}, L.V{5n}}], L.P{L.p.P10(), L.P{L.C{1n}, L.P{L.P{L.p.C15(), L.P{L.p.C15(), L.p.C15()}}, L.V{4n}}}}, L.P{L.P{L.P{L.C{2n}, L.V{0n}}, L.P{L.C{1n}, L.V{2n}}}, L.P{L.C{1n}, L.P{L.P{L.p.C15(), L.P{L.p.C15(), L.p.C15()}}, L.V{5n}}}}, (t3, ({\{Fl.Step.done: v => L.le([Gc.Steps(max), Gc.Steps(top), Ds.Val.size(v)], [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}], L.P{L.P{L.C{3n}, L.V{0n}}, L.P{L.V{2n}, L.P{L.C{256n}, L.V{0n}}}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.P{L.V{2n}, L.P{L.C{256n}, L.V{1n}}}}, (t3, (t3, {==}))); \{Fl.Step.next: _ => t2; \{Fl.Step.stuck: t2; \{Fl.Step.wrong: t2; \{}}}}} : @e2: Fl.Step -> Gc.Le(Rg.Last(Ss.Fix{y, q, max, st, ps}, e2), Rg.Last(Ss.Fix{y, q, top, st, ps}, e2))}(t1), {==})))

# a session
def turns(rs: List<&2, List<&2, Word(8n)>>, t: Fs.Turn, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +top: Nat, +h: Gc.Le(max, top), +m: Nat) -> Gc.Le(An.Turns.bound(rs, t, Ss.Fix{y, q, max, st, ps}, m), An.Turns.bound(rs, t, Ss.Fix{y, q, top, st, ps}, m)):
  match rs t:
    case _ Fs.Turn.halt{_}:
      {==}
    case Nil{} Fs.Turn.ask{_, _}:
      {==}
    case _ Fs.Turn.none{}:
      {==}
    case _ Fs.Turn.wrong{}:
      {==}
    case _ Fs.Turn.more{}:
      {==}
    case Con{+r, +rest} Fs.Turn.ask{_, +k}:
      +t1 = Fs.Flow.turn(m, Ss.bs.Fix2(y, q, top, st, ps), Some{k}, r)
      L.le.sum(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, Some{k}, r, m), An.Turn.bound(Ss.Fix{y, q, top, st, ps}, Some{k}, r, m), An.Turns.bound(rest, t1, Ss.Fix{y, q, max, st, ps}, m), An.Turns.bound(rest, t1, Ss.Fix{y, q, top, st, ps}, m),
        turn.bound(y, q, max, st, ps, top, h, Some{k}, r, m), turns(rest, t1, y, q, max, st, ps, top, h, m))
