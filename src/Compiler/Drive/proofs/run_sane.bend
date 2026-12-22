# Drive: a turn of a session is sane
# ==================================
#
# The run of K that a block runs beside is a turn of a session (N.Real). So it is never
# wrong, and it takes each value for what it is.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/impl.bend as Nv
import ../../Naive/turns.bend as Nu
import ../../Naive/proofs/sessions.bend as Ns
import ../../Code/proofs/turns.bend as Kt
import ./den.bend as D
import ./rel.bend as R
import ./act_spec.bend as A
import ./run.bend as N
import ./run_spec.bend as S

def fine.of(r: Cd.Step, no: @e: {r == Cd.Step.wrong{} : Cd.Step} -> Empty) -> {R.Step.is_wrong(r) == False{} : Bool}:
  match r:
    case Cd.Step.next{_}:
      {==}
    case Cd.Step.done{_}:
      {==}
    case Cd.Step.stuck{}:
      {==}
    case Cd.Step.wrong{}:
      Empty.absurd({R.Step.is_wrong(Cd.Step.wrong{}) == False{} : Bool}, no({==}))

def takes.of(r: Cd.Step, -kd: List<&2, Cd.Def>, yes: @+s: Cd.State -> @e: {r == Cd.Step.next{s} : Cd.Step} -> {Ks.State.is_fine(kd, s) == True{} : Bool}) -> A.Takes(r, kd):
  match r:
    case Cd.Step.next{+t}:
      yes(t, {==})
    case Cd.Step.done{_}:
      Unit{}
    case Cd.Step.stuck{}:
      Unit{}
    case Cd.Step.wrong{}:
      Unit{}

# where a turn is after n steps
def Turn.at(+ds: List<&2, Bk.Def>, k: Maybe<&2, Cd.Val>, i: List<&2, Word(8n)>, n: Nat) -> Cd.Step:
  Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(k, ds, i))

def turn.fine(+ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Cd.Val>, w: Nu.Waits(js, k, ds), +i: List<&2, Word(8n)>, +n: Nat) ->
  {R.Step.is_wrong(Turn.at(ds, k, i, n)) == False{} : Bool}:
  fine.of(Turn.at(ds, k, i, n), h => Nu.turn.never_wrong(ds, js, k, w, i, n, h))

def turn.takes(+ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Cd.Val>, w: Nu.Waits(js, k, ds), +i: List<&2, Word(8n)>, +n: Nat) ->
  A.Takes(Turn.at(ds, k, i, n), Nv.Book.code(ds)):
  takes.of(Turn.at(ds, k, i, n), Nv.Book.code(ds), +s => h => Nu.turn.fine(ds, js, k, w, i, n, s, h))

def S.run.sane(x, r, n):
  match x:
    case R.Cx{+E, +s0, +w0, +nb, +kf, +pl}:
      (+js, +k, +i, +w, +e, _) = r
      +ds = D.Env.book(E)
      %Equal.sym(Cd.Step, s0, Nu.Turn.start(k, ds, i), e) : A.Sane(R.Cx{E, _, w0, nb, kf, pl}, n)
      (turn.fine(ds, js, k, w, i, n), turn.fine(ds, js, k, w, i, 1n+n), turn.takes(ds, js, k, w, i, n))
