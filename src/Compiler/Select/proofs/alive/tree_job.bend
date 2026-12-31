# tree_job.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ../tree_job.bend as Me9
import ./sim_spec.bend as SsQ
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../sim_spec.bend as Ss
import ../rel.bend as Re
import ../walk_val.bend as W
import ../tree_up.bend as Tup
import ../tree_kit.bend as Tk
import ../../../../Shared/proofs/num.bend as N
import ./tree_spec.bend as TsQ
import ../../../Flow/impl.bend as Fl
import ../../../Native/impl.bend as Nt
import ./tree_run.bend as TuQ
import ../tree_run.bend as Tu
import ../rt_kit.bend as Rk
import ../../../Runtime/impl.bend as Rt
import ./rt_kit.bend as RkQ
import ./tree_kit.bend as TkQ
import ./tree_up.bend as TupQ

def Ok(+x: Ss.Fix, +j: Me9.Job) -> Data:
  Gc.And(SsQ.Here.live(x, Me9.J.h(j)), Gc.And(Ss.Here.holds(Me9.J.h(j), Re.Tree.of(Me9.J.v(j)), Me9.J.w(j)), Gc.And(Ss.Here.holds(Me9.J.h(j), Re.Tree.of(Me9.J.y(j)), Me9.J.u(j)), Gc.And(Ss.Here.holds(Me9.J.h(j), Tup.Path.tree(Me9.J.ps(j)), Me9.J.p(j)),
    Gc.And(Tk.Fine(Me9.J.v(j)), Gc.And(Tk.Fine(Me9.J.y(j)), Gc.And(Tup.Path.fine(Me9.J.ps(j)), Gc.And({N.fits(Me9.J.e(j), Me9.J.n(j)) == True{} : Bool}, Gc.And(W.Fits(Me9.J.n(j)), Gc.And(W.Fits(Me9.J.i(j)),
      Gc.And(Me9.Steps(Me9.J.e(j), Tup.Path.len(Me9.J.ps(j)), Me9.J.q(j)), Gc.And(Me9.Big(x, Me9.J.e(j), Me9.J.q(j)), Ss.Here.room(Me9.J.h(j), Me9.J.room(j))))))))))))))

def ok.live(+x: Ss.Fix, +j: Me9.Job, ok: Ok(x, j)) -> SsQ.Here.live(x, Me9.J.h(j)):
  (a, _) = ok
  a

def ok.v(+x: Ss.Fix, +j: Me9.Job, ok: Ok(x, j)) -> Ss.Here.holds(Me9.J.h(j), Re.Tree.of(Me9.J.v(j)), Me9.J.w(j)):
  (_, (a, _)) = ok
  a

def ok.y(+x: Ss.Fix, +j: Me9.Job, ok: Ok(x, j)) -> Ss.Here.holds(Me9.J.h(j), Re.Tree.of(Me9.J.y(j)), Me9.J.u(j)):
  (_, (_, (a, _))) = ok
  a

def ok.p(+x: Ss.Fix, +j: Me9.Job, ok: Ok(x, j)) -> Ss.Here.holds(Me9.J.h(j), Tup.Path.tree(Me9.J.ps(j)), Me9.J.p(j)):
  (_, (_, (_, (a, _)))) = ok
  a

def ok.fv(+x: Ss.Fix, +j: Me9.Job, ok: Ok(x, j)) -> Tk.Fine(Me9.J.v(j)):
  (_, (_, (_, (_, (a, _))))) = ok
  a

def ok.fy(+x: Ss.Fix, +j: Me9.Job, ok: Ok(x, j)) -> Tk.Fine(Me9.J.y(j)):
  (_, (_, (_, (_, (_, (a, _)))))) = ok
  a

def ok.fp(+x: Ss.Fix, +j: Me9.Job, ok: Ok(x, j)) -> Tup.Path.fine(Me9.J.ps(j)):
  (_, (_, (_, (_, (_, (_, (a, _))))))) = ok
  a

def ok.fe(+x: Ss.Fix, +j: Me9.Job, ok: Ok(x, j)) -> {N.fits(Me9.J.e(j), Me9.J.n(j)) == True{} : Bool}:
  (_, (_, (_, (_, (_, (_, (_, (a, _)))))))) = ok
  a

def ok.fn(+x: Ss.Fix, +j: Me9.Job, ok: Ok(x, j)) -> W.Fits(Me9.J.n(j)):
  (_, (_, (_, (_, (_, (_, (_, (_, (a, _))))))))) = ok
  a

def ok.fi(+x: Ss.Fix, +j: Me9.Job, ok: Ok(x, j)) -> W.Fits(Me9.J.i(j)):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (a, _)))))))))) = ok
  a

def ok.steps(+x: Ss.Fix, +j: Me9.Job, ok: Ok(x, j)) -> Me9.Steps(Me9.J.e(j), Tup.Path.len(Me9.J.ps(j)), Me9.J.q(j)):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (a, _))))))))))) = ok
  a

def ok.big(+x: Ss.Fix, +j: Me9.Job, ok: Ok(x, j)) -> Me9.Big(x, Me9.J.e(j), Me9.J.q(j)):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (a, _)))))))))))) = ok
  a

def ok.room(+x: Ss.Fix, +j: Me9.Job, ok: Ok(x, j)) -> Ss.Here.room(Me9.J.h(j), Me9.J.room(j)):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, a)))))))))))) = ok
  a

def Gives(+x: Ss.Fix, +j: Me9.Job, +o: Maybe<&2, Fl.Val>, +r: Nt.Res) -> Data:
  TsQ.Finds(x, Me9.J.room(j), Me9.J.h(j), Tup.Plug.maybe(Me9.J.ps(j), o), r)

def Want(+x: Ss.Fix, +j: Me9.Job, +r: Nt.Res) -> Data:
  Gives(x, j, Me9.J.write(j), r)

def gives.is(+x: Ss.Fix, +j: Me9.Job, +o: Maybe<&2, Fl.Val>, +r: Nt.Res, +e: {Me9.J.write(j) == o : Maybe<&2, Fl.Val>}, g: Gives(x, j, o, r)) -> Want(x, j, r):
  %Equal.sym(Maybe<&2, Fl.Val>, Me9.J.write(j), o, e) : Gives(x, j, _, r)
  g

def none(+x: Ss.Fix, +j: Me9.Job, +ok: Ok(x, j), +n: Nat, +ls: List<&2, Nt.Wd>, +e: {Me9.J.write(j) == None{} : Maybe<&2, Fl.Val>}) -> Want(x, j, Tk.Run(x, n, Tu.None.code(), ls, Me9.J.h(j))):
  gives.is(x, j, None{}, Tk.Run(x, n, Tu.None.code(), ls, Me9.J.h(j)), e, TuQ.none.run(x, n, Me9.J.room(j), ls, Me9.J.h(j), ok.live(x, j, ok), None{}, {==}))

def finds.after(+x: Ss.Fix, +a: Nat, +b: Nat, +c: Nat, +h: Ss.Here, +k: Ss.Here, o: Maybe<&2, Fl.Val>, +r: Nt.Res, +one: Ss.Here.after(a, h, k), +le: Gc.Le(Nat.add(a, b), c), g: TsQ.Finds(x, b, k, o, r)) -> TsQ.Finds(x, c, h, o, r):
  match o g:
    case Some{+v} Tuple{tg, Tuple{+w, Tuple{+m, Tuple{e, Tuple{live, Tuple{two, holds}}}}}}:
      (tg, (w, (m, (e, (live, (Me9.after.le(Nat.add(a, b), c, h, m, le, Rk.after.join(a, b, h, k, m, one, two)), holds))))))
    case None{} Tuple{+m, Tuple{e, Tuple{live, two}}}:
      (m, (e, (live, Me9.after.le(Nat.add(a, b), c, h, m, le, Rk.after.join(a, b, h, k, m, one, two)))))

def Go(+x: Ss.Fix, +j: Me9.Job) -> Data:
  Want(x, j, Ss.Helper.run(x, Me9.J.q(j), Rt.Rt.tree.down(), Me9.Args(j), Me9.J.h(j)))

law down:
  for +x: Ss.Fix
  for +fine: SsQ.Fix.fine(x)
  for +j: Me9.Job
  for +ok: Ok(x, j)
  Go(x, j)
