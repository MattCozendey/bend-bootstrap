# Drive: a turn of a session is sane
# ==================================
#
# The run of K that a block runs beside is a turn of a session (N.Real). So it is never
# wrong, and it takes each value for what it is.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Code/proofs/whole.bend as W
import ../../Code/proofs/book.bend as Bo
import ../../Code/proofs/fine.bend as Fi
import ../../Code/proofs/turns.bend as Kt
import ../../Code/proofs/whole_kinds.bend as Wk
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ../../Naive/turns.bend as Nu
import ../../Naive/proofs/sessions.bend as Ns
import ../../Build/proofs/whole.bend as Bw
import ./den.bend as D
import ./rel.bend as R
import ./act_spec.bend as A
import ./run.bend as N
import ./run_spec.bend as S
import ./whole_turn.bend as Wt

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

def wrong.whole(s: Cd.Step) -> {R.Step.is_wrong(W.Step.whole(s)) == R.Step.is_wrong(s) : Bool}:
  match s:
    case Cd.Step.next{_}:
      {==}
    case Cd.Step.done{_}:
      {==}
    case Cd.Step.stuck{}:
      {==}
    case Cd.Step.wrong{}:
      {==}

def start.plain(k: Maybe<&2, Cd.Val>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>) ->
  {N.Turn.start.if(False{}, k, ds, i) == Nu.Turn.start(k, ds, i) : Cd.Step}:
  match k:
    case None{}:
      {==}
    case Some{+f}:
      %Equal.sym(List<&2, Cd.Def>, Bw.Defs.code(ds, False{}, Nv.Sigs.of(ds)), Nv.Book.code(ds), Bw.code.plain(ds, Nv.Sigs.of(ds))) : {Cd.Step.app(_, False{}, f, Sp.Val.of(Pg.Program.bytes(i)), Nil{}) == Cd.Step.app(Nv.Book.code(ds), False{}, f, Sp.Val.of(Pg.Program.bytes(i)), Nil{}) : Cd.Step}
      {==}

def start.whole(k: Maybe<&2, Cd.Val>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>) ->
  {N.Turn.start.if(True{}, k, ds, i) == Wt.Turn.start(Wt.Val.may(k), ds, i) : Cd.Step}:
  match k:
    case None{}:
      {==}
    case Some{+f}:
      %Equal.sym(List<&2, Cd.Def>, Bw.Defs.code(ds, True{}, Nv.Sigs.of(ds)), W.Defs.whole(Nv.Book.code(ds)), Bw.code.whole(ds, Nv.Sigs.of(ds))) : {Cd.Step.app(_, False{}, W.Val.all(f), Sp.Val.of(Pg.Program.bytes(i)), Nil{}) == Cd.Step.app(W.Defs.whole(Nv.Book.code(ds)), False{}, W.Val.all(f), Sp.Val.of(Pg.Program.bytes(i)), Nil{}) : Cd.Step}
      {==}

# where a turn is after n steps
def Turn.at(+ds: List<&2, Bk.Def>, k: Maybe<&2, Cd.Val>, i: List<&2, Word(8n)>, n: Nat) -> Cd.Step:
  Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(k, ds, i))

def turn.fine(+ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Cd.Val>, w: Nu.Waits(js, k, ds), +i: List<&2, Word(8n)>, +n: Nat) ->
  {R.Step.is_wrong(Turn.at(ds, k, i, n)) == False{} : Bool}:
  fine.of(Turn.at(ds, k, i, n), h => Nu.turn.never_wrong(ds, js, k, w, i, n, h))

def turn.takes(+ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Cd.Val>, w: Nu.Waits(js, k, ds), +i: List<&2, Word(8n)>, +n: Nat) ->
  A.Takes(Turn.at(ds, k, i, n), Nv.Book.code(ds)):
  takes.of(Turn.at(ds, k, i, n), Nv.Book.code(ds), +s => h => Nu.turn.fine(ds, js, k, w, i, n, s, h))

def whole.fine(+ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Cd.Val>, +w: Nu.Waits(js, k, ds), +i: List<&2, Word(8n)>, +n: Nat) ->
  {R.Step.is_wrong(Cd.State.run(n, W.Defs.whole(Nv.Book.code(ds)), Wt.Turn.start(Wt.Val.may(k), ds, i))) == False{} : Bool}:
  +wp = Kt.turn.wp(ds, k, i, Kt.waits.wk(js, ds, k, w))
  %Equal.sym(Cd.Step, Cd.State.run(n, W.Defs.whole(Nv.Book.code(ds)), Wt.Turn.start(Wt.Val.may(k), ds, i)), W.Step.whole(Turn.at(ds, k, i, n)), Wt.turn.whole(n, ds, k, i, wp)) : {R.Step.is_wrong(_) == False{} : Bool}
  %Equal.sym(Bool, R.Step.is_wrong(W.Step.whole(Turn.at(ds, k, i, n))), R.Step.is_wrong(Turn.at(ds, k, i, n)), wrong.whole(Turn.at(ds, k, i, n))) : {_ == False{} : Bool}
  turn.fine(ds, js, k, w, i, n)

def whole.takes(+ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Cd.Val>, +w: Nu.Waits(js, k, ds), +i: List<&2, Word(8n)>, +n: Nat) ->
  A.Takes(Cd.State.run(n, W.Defs.whole(Nv.Book.code(ds)), Wt.Turn.start(Wt.Val.may(k), ds, i)), W.Defs.whole(Nv.Book.code(ds))):
  +kd = Nv.Book.code(ds)
  +wp = Kt.turn.wp(ds, k, i, Kt.waits.wk(js, ds, k, w))
  %Equal.sym(Cd.Step, Wt.Turn.start(Wt.Val.may(k), ds, i), W.Step.whole(Nu.Turn.start(k, ds, i)), Wt.start.whole(k, ds, i)) :
    A.Takes(Cd.State.run(n, W.Defs.whole(kd), _), W.Defs.whole(kd))
  takes.of(Cd.State.run(n, W.Defs.whole(kd), W.Step.whole(Nu.Turn.start(k, ds, i))), W.Defs.whole(kd),
    +s => h => Fi.run.fine(n, W.Defs.whole(kd), W.Step.whole(Nu.Turn.start(k, ds, i)), s, Wk.dfs.whole(kd, Bo.book.k(ds)), Wk.wp.whole(Nu.Turn.start(k, ds, i), kd, wp), h))

def sane.if(fd: Bool, +ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Cd.Val>, +w: Nu.Waits(js, k, ds), +i: List<&2, Word(8n)>, +n: Nat) ->
  R.P3({R.Step.is_wrong(Cd.State.run(n, Bw.Defs.code(ds, fd, Nv.Sigs.of(ds)), N.Turn.start.if(fd, k, ds, i))) == False{} : Bool},
    {R.Step.is_wrong(Cd.State.run(1n+n, Bw.Defs.code(ds, fd, Nv.Sigs.of(ds)), N.Turn.start.if(fd, k, ds, i))) == False{} : Bool},
    A.Takes(Cd.State.run(n, Bw.Defs.code(ds, fd, Nv.Sigs.of(ds)), N.Turn.start.if(fd, k, ds, i)), Bw.Defs.code(ds, fd, Nv.Sigs.of(ds)))):
  match fd:
    case False{}:
      %Equal.sym(List<&2, Cd.Def>, Bw.Defs.code(ds, False{}, Nv.Sigs.of(ds)), Nv.Book.code(ds), Bw.code.plain(ds, Nv.Sigs.of(ds))) :
        R.P3({R.Step.is_wrong(Cd.State.run(n, _, N.Turn.start.if(False{}, k, ds, i))) == False{} : Bool},
          {R.Step.is_wrong(Cd.State.run(1n+n, _, N.Turn.start.if(False{}, k, ds, i))) == False{} : Bool},
          A.Takes(Cd.State.run(n, _, N.Turn.start.if(False{}, k, ds, i)), _))
      %Equal.sym(Cd.Step, N.Turn.start.if(False{}, k, ds, i), Nu.Turn.start(k, ds, i), start.plain(k, ds, i)) :
        R.P3({R.Step.is_wrong(Cd.State.run(n, Nv.Book.code(ds), _)) == False{} : Bool},
          {R.Step.is_wrong(Cd.State.run(1n+n, Nv.Book.code(ds), _)) == False{} : Bool},
          A.Takes(Cd.State.run(n, Nv.Book.code(ds), _), Nv.Book.code(ds)))
      (turn.fine(ds, js, k, w, i, n), turn.fine(ds, js, k, w, i, 1n+n), turn.takes(ds, js, k, w, i, n))
    case True{}:
      %Equal.sym(List<&2, Cd.Def>, Bw.Defs.code(ds, True{}, Nv.Sigs.of(ds)), W.Defs.whole(Nv.Book.code(ds)), Bw.code.whole(ds, Nv.Sigs.of(ds))) :
        R.P3({R.Step.is_wrong(Cd.State.run(n, _, N.Turn.start.if(True{}, k, ds, i))) == False{} : Bool},
          {R.Step.is_wrong(Cd.State.run(1n+n, _, N.Turn.start.if(True{}, k, ds, i))) == False{} : Bool},
          A.Takes(Cd.State.run(n, _, N.Turn.start.if(True{}, k, ds, i)), _))
      %Equal.sym(Cd.Step, N.Turn.start.if(True{}, k, ds, i), Wt.Turn.start(Wt.Val.may(k), ds, i), start.whole(k, ds, i)) :
        R.P3({R.Step.is_wrong(Cd.State.run(n, W.Defs.whole(Nv.Book.code(ds)), _)) == False{} : Bool},
          {R.Step.is_wrong(Cd.State.run(1n+n, W.Defs.whole(Nv.Book.code(ds)), _)) == False{} : Bool},
          A.Takes(Cd.State.run(n, W.Defs.whole(Nv.Book.code(ds)), _), W.Defs.whole(Nv.Book.code(ds))))
      (whole.fine(ds, js, k, w, i, n), whole.fine(ds, js, k, w, i, 1n+n), whole.takes(ds, js, k, w, i, n))

def S.run.sane(x, r, n):
  match x:
    case R.Cx{+E, +s0, +w0, +nb, +kf, +pl}:
      (+js, +k, +i, +w, +e, _) = r
      +ds = D.Env.book(E)
      %Equal.sym(Cd.Step, s0, N.Turn.start(k, ds, i), e) : A.Sane(R.Cx{E, _, w0, nb, kf, pl}, n)
      sane.if(Bw.Book.found(ds), ds, js, k, w, i, n)
