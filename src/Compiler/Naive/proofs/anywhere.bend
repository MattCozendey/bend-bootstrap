# Naive: the machine is never wrong, from any state that has a meaning
# =====================================================================
#
# never_wrong of turn.bend goes from the start of a turn, where Eval is at the same place. A helper that runs a call beside is where no run of the program needs to come: a call
# before it may never end. But the machine has a rule for each state Cf that is Ok, also where Eval does not get to (als). So nothing is asked of the way to the state: any value
# may go to frames that have a meaning. Kinds (../../Code/proofs/kinds.bend) do not give this: handover/kinds_case.bend.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./ghost.bend as Gh
import ./state.bend as S
import ./fwd.bend as Fw
import ./turn.bend as Tn

def never.if(a: Bool, +ds: List<&2, Bk.Def>, -t: Bk.Term, h: Fw.So(a, ds, Nil{}, t, Cd.Step.wrong{})) -> Empty:
  match a:
    case True{}:
      Tn.wrong.of(ds, t, h)
    case False{}:
      h

# LEMMA: no run is wrong from the state of s
def never(+ds: List<&2, Bk.Def>, +s: S.Cf, +ok: S.Ok(s, ds), +n: Nat, +r: {Cd.State.run(n, Nv.Book.code(ds), S.kst(ds, s, Nil{})) == Cd.Step.wrong{} : Cd.Step}) -> Empty:
  never.if(S.als(s), ds, S.tms(s), Fw.sound(n, ds, Nil{}, Cd.Step.wrong{}, {==}, s, ok, r))

# LEMMA: no run is wrong after any value g goes to the frames fs
def value(+ds: List<&2, Bk.Def>, +g: Gh.G, +fs: List<&2, S.Fr>, +full: {Gh.full(g) == True{} : Bool}, +wf: Gh.wf(g, ds), +ok: S.FsOk(fs, ds), +n: Nat,
  +r: {Cd.State.run(n, Nv.Book.code(ds), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, Nil{}))) == Cd.Step.wrong{} : Cd.Step}) -> Empty:
  never(ds, S.Cf.ret{g, fs}, (full, wf, ok), n, r)
