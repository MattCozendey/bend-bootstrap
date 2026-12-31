# tree_job.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ../tree_job.bend as Me9
import ./sim_spec.bend as SsQ
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/num.bend as N
import ../rel.bend as Re
import ../sim_spec.bend as Ss
import ../tree_kit.bend as Tk
import ../tree_up.bend as Tup
import ../walk_val.bend as W
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./tree_spec.bend as TsQ
import ../../../Flow/impl.bend as Fl
import ../../../Native/impl.bend as Nt
import ./tree_kit.bend as TkQ
import ./tree_run.bend as TuQ
import ../tree_run.bend as Tu
import ../../../Runtime/proofs/gc_lin.bend as L
import ./rt_kit.bend as RkQ
import ../../../Runtime/impl.bend as Rt
import ./tree_up.bend as TupQ

def Ok(+own9: Ow.Own, +x: Ss.Fix, +j: Me9.Job) -> Data:
  Gc.And(SsQ.Here.live(own9, x, Me9.J.h(j)), Gc.And(SsQ.Here.holds(own9, Me9.J.h(j), Re.Tree.of(Me9.J.v(j)), Me9.J.w(j)), Gc.And(SsQ.Here.holds(own9, Me9.J.h(j), Re.Tree.of(Me9.J.y(j)), Me9.J.u(j)), Gc.And(SsQ.Here.holds(own9, Me9.J.h(j), Tup.Path.tree(Me9.J.ps(j)), Me9.J.p(j)),
    Gc.And(Tk.Fine(Me9.J.v(j)), Gc.And(Tk.Fine(Me9.J.y(j)), Gc.And(Tup.Path.fine(Me9.J.ps(j)), Gc.And({N.fits(Me9.J.e(j), Me9.J.n(j)) == True{} : Bool}, Gc.And(W.Fits(Me9.J.n(j)), Gc.And(W.Fits(Me9.J.i(j)),
      Gc.And(Me9.Steps(Me9.J.e(j), Tup.Path.len(Me9.J.ps(j)), Me9.J.q(j)), Gc.And(Me9.Big(x, Me9.J.e(j), Me9.J.q(j)), Ss.Here.room(Me9.J.h(j), Me9.J.room(j))))))))))))))

def ok.live(+own9: Ow.Own, +x: Ss.Fix, +j: Me9.Job, ok: Ok(own9, x, j)) -> SsQ.Here.live(own9, x, Me9.J.h(j)):
  (a, _) = ok
  a

def ok.v(+own9: Ow.Own, +x: Ss.Fix, +j: Me9.Job, ok: Ok(own9, x, j)) -> SsQ.Here.holds(own9, Me9.J.h(j), Re.Tree.of(Me9.J.v(j)), Me9.J.w(j)):
  (_, (a, _)) = ok
  a

def ok.y(+own9: Ow.Own, +x: Ss.Fix, +j: Me9.Job, ok: Ok(own9, x, j)) -> SsQ.Here.holds(own9, Me9.J.h(j), Re.Tree.of(Me9.J.y(j)), Me9.J.u(j)):
  (_, (_, (a, _))) = ok
  a

def ok.p(+own9: Ow.Own, +x: Ss.Fix, +j: Me9.Job, ok: Ok(own9, x, j)) -> SsQ.Here.holds(own9, Me9.J.h(j), Tup.Path.tree(Me9.J.ps(j)), Me9.J.p(j)):
  (_, (_, (_, (a, _)))) = ok
  a

def ok.fv(+own9: Ow.Own, +x: Ss.Fix, +j: Me9.Job, ok: Ok(own9, x, j)) -> Tk.Fine(Me9.J.v(j)):
  (_, (_, (_, (_, (a, _))))) = ok
  a

def ok.fy(+own9: Ow.Own, +x: Ss.Fix, +j: Me9.Job, ok: Ok(own9, x, j)) -> Tk.Fine(Me9.J.y(j)):
  (_, (_, (_, (_, (_, (a, _)))))) = ok
  a

def ok.fp(+own9: Ow.Own, +x: Ss.Fix, +j: Me9.Job, ok: Ok(own9, x, j)) -> Tup.Path.fine(Me9.J.ps(j)):
  (_, (_, (_, (_, (_, (_, (a, _))))))) = ok
  a

def ok.fe(+own9: Ow.Own, +x: Ss.Fix, +j: Me9.Job, ok: Ok(own9, x, j)) -> {N.fits(Me9.J.e(j), Me9.J.n(j)) == True{} : Bool}:
  (_, (_, (_, (_, (_, (_, (_, (a, _)))))))) = ok
  a

def ok.fn(+own9: Ow.Own, +x: Ss.Fix, +j: Me9.Job, ok: Ok(own9, x, j)) -> W.Fits(Me9.J.n(j)):
  (_, (_, (_, (_, (_, (_, (_, (_, (a, _))))))))) = ok
  a

def ok.fi(+own9: Ow.Own, +x: Ss.Fix, +j: Me9.Job, ok: Ok(own9, x, j)) -> W.Fits(Me9.J.i(j)):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (a, _)))))))))) = ok
  a

def ok.steps(+own9: Ow.Own, +x: Ss.Fix, +j: Me9.Job, ok: Ok(own9, x, j)) -> Me9.Steps(Me9.J.e(j), Tup.Path.len(Me9.J.ps(j)), Me9.J.q(j)):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (a, _))))))))))) = ok
  a

def ok.big(+own9: Ow.Own, +x: Ss.Fix, +j: Me9.Job, ok: Ok(own9, x, j)) -> Me9.Big(x, Me9.J.e(j), Me9.J.q(j)):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (a, _)))))))))))) = ok
  a

def ok.room(+own9: Ow.Own, +x: Ss.Fix, +j: Me9.Job, ok: Ok(own9, x, j)) -> Ss.Here.room(Me9.J.h(j), Me9.J.room(j)):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, a)))))))))))) = ok
  a

def Gives(+own9: Ow.Own, +x: Ss.Fix, +j: Me9.Job, +o: Maybe<&2, Fl.Val>, +r: Nt.Res) -> Data:
  TsQ.Finds(own9, x, Me9.J.room(j), Me9.J.h(j), Tup.Plug.maybe(Me9.J.ps(j), o), r)

def Want(+own9: Ow.Own, +x: Ss.Fix, +j: Me9.Job, +r: Nt.Res) -> Data:
  Gives(own9, x, j, Me9.J.write(j), r)

def gives.is(+own9: Ow.Own, +x: Ss.Fix, +j: Me9.Job, +o: Maybe<&2, Fl.Val>, +r: Nt.Res, +e: {Me9.J.write(j) == o : Maybe<&2, Fl.Val>}, g: Gives(own9, x, j, o, r)) -> Want(own9, x, j, r):
  %Equal.sym(Maybe<&2, Fl.Val>, Me9.J.write(j), o, e) : Gives(own9, x, j, _, r)
  g

def none(+own9: Ow.Own, +x: Ss.Fix, +j: Me9.Job, +ok: Ok(own9, x, j), +n: Nat, +ls: List<&2, Nt.Wd>, +e: {Me9.J.write(j) == None{} : Maybe<&2, Fl.Val>}) -> Want(own9, x, j, TkQ.Run(own9, x, n, Tu.None.code(), ls, Me9.J.h(j))):
  gives.is(own9, x, j, None{}, TkQ.Run(own9, x, n, Tu.None.code(), ls, Me9.J.h(j)), e, TuQ.none.run(own9, x, n, Me9.J.room(j), ls, Me9.J.h(j), ok.live(own9, x, j, ok), None{}, {==}))

def after.le(+own9: Ow.Own, +a: Nat, +b: Nat, h: Ss.Here, k: Ss.Here, +le: Gc.Le(a, b), one: SsQ.Here.after(own9, a, h, k)) -> SsQ.Here.after(own9, b, h, k):
  match h k one:
    case Ss.Here{_, +r, _, _, _} Ss.Here{_, _, _, _, _} Tuple{keeps, Tuple{e, Tuple{+c, Tuple{s, +l}}}}:
      (keeps, (e, (c, (s, L.lin([a, b, Gc.Regs.hp(r), c], L.V{3n}, L.P{L.V{1n}, L.V{2n}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{3n}, L.P{L.V{0n}, L.V{2n}}}], (le, (l, Unit{})), {==})))))

def finds.after(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +b: Nat, +c: Nat, +h: Ss.Here, +k: Ss.Here, o: Maybe<&2, Fl.Val>, +r: Nt.Res, +one: SsQ.Here.after(own9, a, h, k), +le: Gc.Le(Nat.add(a, b), c), g: TsQ.Finds(own9, x, b, k, o, r)) -> TsQ.Finds(own9, x, c, h, o, r):
  match o g:
    case Some{+v} Tuple{tg, Tuple{+w, Tuple{+m, Tuple{e, Tuple{live, Tuple{two, holds}}}}}}:
      (tg, (w, (m, (e, (live, (after.le(own9, Nat.add(a, b), c, h, m, le, RkQ.after.join(own9, a, b, h, k, m, one, two)), holds))))))
    case None{} Tuple{+m, Tuple{e, Tuple{live, two}}}:
      (m, (e, (live, after.le(own9, Nat.add(a, b), c, h, m, le, RkQ.after.join(own9, a, b, h, k, m, one, two)))))

def Go(+own9: Ow.Own, +x: Ss.Fix, +j: Me9.Job) -> Data:
  Want(own9, x, j, SsQ.Helper.run(own9, x, Me9.J.q(j), Rt.Rt.tree.down(), Me9.Args(j), Me9.J.h(j)))

law down:
  for +own9: Ow.Own
  for +x: Ss.Fix
  for +fine: SsQ.Fix.fine(own9, x)
  for +j: Me9.Job
  for +ok: Ok(own9, x, j)
  Go(own9, x, j)
