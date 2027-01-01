# Naive: a turn of a session is a run from a right state
# ======================================================
#
# So each frame that waits in it can go on with types (way.bend).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ../spec.bend as Sp
import ../turns.bend as Nu
import ./calm.bend as Ca
import ./state.bend as S
import ./kept.bend as Kp
import ./turn.bend as Tn
import ./sessions.bend as Se
import ./way.bend as W

def same(+ds: List<&2, Bk.Def>, -s: Cd.Step, -t: Bk.Term, h: Tn.Same(ds, Nil{}, s, t)) -> W.Nx<ds, s>:
  (+c, (+ok, (_, (e, _)))) = h
  (%e : W.Nx<ds, _>; W.cf.nx(c, ds, ok))

# the call of main comes after two steps
def first(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, -t: Bk.Term, h: Tn.Same(ds, Nil{}, Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i)), t)) -> W.Nx<ds, Sp.Book.begin(ds, i)>:
  (+c, (+ok, (_, (+e, _)))) = h
  +u = Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i))
  W.Nx.goes{W.Wy.cf{c}, ok, (%Equal.sym(Cd.Step, S.kst(ds, c, Nil{}), u, e) : {Kp.is_stuck(_) == False{} : Bool}; {==}), (1n, ({==}, Equal.sym(Cd.Step, S.kst(ds, c, Nil{}), u, e)))}

def start(+ds: List<&2, Bk.Def>, k: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, h: Se.Fnd(ds, k)) -> W.Nx<ds, Nu.Turn.start(k, ds, i)>:
  match k:
    case None{}:
      first(ds, i, Pg.Program.start(i), Tn.first(ds, i))
    case Some{+f}:
      (+tf, +ho) = h
      same(ds, Nu.Turn.start(Some{f}, ds, i), Sn.Session.resume(tf, i), Se.next.same(ds, f, tf, i, ho))

# FACT
def turn(+ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Cd.Val>, w: Nu.Waits(js, k, ds), +i: List<&2, Word(8n)>) -> W.Nx<ds, Nu.Turn.start(k, ds, i)>:
  start(ds, k, i, Se.waits.fnd(js, ds, k, w))
