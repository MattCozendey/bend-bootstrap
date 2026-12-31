# Drive: a run of K that starts with types is sane
# =================================================
#
# The run of K that a block runs beside starts with types (N.Real). So it is never wrong, it takes each
# value for what it is, and each frame gets what it waits for.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Code/proofs/whole.bend as W
import ../../Code/proofs/book.bend as Bo
import ../../Code/proofs/fine.bend as Fi
import ../../Code/proofs/run.bend as Rc
import ../../Code/proofs/kinds.bend as Ki
import ../../Code/proofs/whole_kinds.bend as Wk
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/way.bend as Way
import ../../Build/proofs/whole.bend as Bw
import ./den.bend as D
import ./rel.bend as R
import ./act_spec.bend as A
import ./waits.bend as Wa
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

def takes.of(r: Cd.Step, +kd: List<&2, Cd.Def>, w: Ki.Wp(r, kd)) -> A.Takes(r, kd):
  match r:
    case Cd.Step.next{+t}:
      +h = {w : Ki.Ws(t, kd)}
      (Fi.ws.fine(kd, t, h), Wa.takes.of(t, kd, h))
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

# n steps after the step s
def At(+ds: List<&2, Bk.Def>, s: Cd.Step, n: Nat) -> Cd.Step:
  Cd.State.run(n, Nv.Book.code(ds), s)

def plain.fine(+ds: List<&2, Bk.Def>, +s: Cd.Step, +w: N.Typed(ds, s), +n: Nat) -> {R.Step.is_wrong(At(ds, s, n)) == False{} : Bool}:
  (a, _) = w
  fine.of(At(ds, s, n), h => Way.never(n, ds, s, a, h))

def plain.takes(+ds: List<&2, Bk.Def>, +s: Cd.Step, +w: N.Typed(ds, s), +n: Nat) -> A.Takes(At(ds, s, n), Nv.Book.code(ds)):
  (_, b) = w
  takes.of(At(ds, s, n), Nv.Book.code(ds), Rc.run.wp(n, Nv.Book.code(ds), s, Bo.book.k(ds), b))

# the run of the whole code is the whole of the run
def whole.at(+ds: List<&2, Bk.Def>, +s: Cd.Step, +w: N.Typed(ds, s), +n: Nat) -> {Cd.State.run(n, W.Defs.whole(Nv.Book.code(ds)), W.Step.whole(s)) == W.Step.whole(At(ds, s, n)) : Cd.Step}:
  (_, b) = w
  Bw.run.go(n, Nv.Book.code(ds), s, Bo.book.k(ds), b)

def whole.fine(+ds: List<&2, Bk.Def>, +s: Cd.Step, +w: N.Typed(ds, s), +n: Nat) -> {R.Step.is_wrong(Cd.State.run(n, W.Defs.whole(Nv.Book.code(ds)), W.Step.whole(s))) == False{} : Bool}:
  %Equal.sym(Cd.Step, Cd.State.run(n, W.Defs.whole(Nv.Book.code(ds)), W.Step.whole(s)), W.Step.whole(At(ds, s, n)), whole.at(ds, s, w, n)) : {R.Step.is_wrong(_) == False{} : Bool}
  %Equal.sym(Bool, R.Step.is_wrong(W.Step.whole(At(ds, s, n))), R.Step.is_wrong(At(ds, s, n)), wrong.whole(At(ds, s, n))) : {_ == False{} : Bool}
  plain.fine(ds, s, w, n)

def whole.takes(+ds: List<&2, Bk.Def>, +s: Cd.Step, +w: N.Typed(ds, s), +n: Nat) -> A.Takes(Cd.State.run(n, W.Defs.whole(Nv.Book.code(ds)), W.Step.whole(s)), W.Defs.whole(Nv.Book.code(ds))):
  (_, b) = w
  +kd = Nv.Book.code(ds)
  takes.of(Cd.State.run(n, W.Defs.whole(kd), W.Step.whole(s)), W.Defs.whole(kd), Rc.run.wp(n, W.Defs.whole(kd), W.Step.whole(s), Wk.dfs.whole(kd, Bo.book.k(ds)), Wk.wp.whole(s, kd, b)))

def sane.if(fd: Bool, +ds: List<&2, Bk.Def>, +s: Cd.Step, +w: N.Typed(ds, s), +n: Nat) ->
  R.P3({R.Step.is_wrong(Cd.State.run(n, Bw.Defs.code(ds, fd, Nv.Sigs.of(ds)), N.Step.with(fd, s))) == False{} : Bool},
    {R.Step.is_wrong(Cd.State.run(1n+n, Bw.Defs.code(ds, fd, Nv.Sigs.of(ds)), N.Step.with(fd, s))) == False{} : Bool},
    A.Takes(Cd.State.run(n, Bw.Defs.code(ds, fd, Nv.Sigs.of(ds)), N.Step.with(fd, s)), Bw.Defs.code(ds, fd, Nv.Sigs.of(ds)))):
  match fd:
    case False{}:
      %Equal.sym(List<&2, Cd.Def>, Bw.Defs.code(ds, False{}, Nv.Sigs.of(ds)), Nv.Book.code(ds), Bw.code.plain(ds, Nv.Sigs.of(ds))) :
        R.P3({R.Step.is_wrong(Cd.State.run(n, _, s)) == False{} : Bool}, {R.Step.is_wrong(Cd.State.run(1n+n, _, s)) == False{} : Bool}, A.Takes(Cd.State.run(n, _, s), _))
      (plain.fine(ds, s, w, n), (plain.fine(ds, s, w, 1n+n), plain.takes(ds, s, w, n)))
    case True{}:
      %Equal.sym(List<&2, Cd.Def>, Bw.Defs.code(ds, True{}, Nv.Sigs.of(ds)), W.Defs.whole(Nv.Book.code(ds)), Bw.code.whole(ds, Nv.Sigs.of(ds))) :
        R.P3({R.Step.is_wrong(Cd.State.run(n, _, W.Step.whole(s))) == False{} : Bool}, {R.Step.is_wrong(Cd.State.run(1n+n, _, W.Step.whole(s))) == False{} : Bool}, A.Takes(Cd.State.run(n, _, W.Step.whole(s)), _))
      (whole.fine(ds, s, w, n), (whole.fine(ds, s, w, 1n+n), whole.takes(ds, s, w, n)))

def S.run.sane(x, r, n):
  match x:
    case R.Cx{+E, +s0, +w0, +nb, +kf, +pl}:
      (+s, (+w, e)) = r
      +ds = D.Env.book(E)
      %Equal.sym(Cd.Step, s0, N.Step.with(Bw.Book.found(ds), s), e) : A.Sane(R.Cx{E, _, w0, nb, kf, pl}, n)
      sane.if(Bw.Book.found(ds), ds, s, w, n)
