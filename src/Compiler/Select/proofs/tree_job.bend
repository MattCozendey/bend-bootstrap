# selection: what Rt.tree.down gets, and what it gives
# ===================================================
#
# It goes down to the part of an array that gets the new element, with a path of cells, and
# Rt.tree.up goes back with the path (tree_up.bend). The proof is in tree_down.bend.

import Base
import ../../../Shared/proofs/num.bend as N
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/arr_copy.bend as Ac
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./rt_kit.bend as Rk
import ./walk_val.bend as W
import ./tree_spec.bend as Ts
import ./tree_num.bend as Tn
import ./tree_kit.bend as Tk
import ./tree_run.bend as Tu
import ./tree_up.bend as Tup

# What the function gets
# ----------------------

# the array v of n elements in w gets y, in u, in place of the element i. It is the part of a larger array
# at the end of the path ps, in p. n is less than the power e of two; q: the steps; h: the heap
type Job is Data:
  Job{v: Fl.Val, w: Nt.Wd, n: Nat, i: Nat, y: Fl.Val, u: Nt.Wd, ps: List<&2, Tup.Step>, p: Nt.Wd, e: Nat, q: Nat, h: Ss.Here}

def J.v(j: Job) -> Fl.Val:
  match j:
    case Job{v, _, _, _, _, _, _, _, _, _, _}:
      v

def J.w(j: Job) -> Nt.Wd:
  match j:
    case Job{_, w, _, _, _, _, _, _, _, _, _}:
      w

def J.n(j: Job) -> Nat:
  match j:
    case Job{_, _, n, _, _, _, _, _, _, _, _}:
      n

def J.i(j: Job) -> Nat:
  match j:
    case Job{_, _, _, i, _, _, _, _, _, _, _}:
      i

def J.y(j: Job) -> Fl.Val:
  match j:
    case Job{_, _, _, _, y, _, _, _, _, _, _}:
      y

def J.u(j: Job) -> Nt.Wd:
  match j:
    case Job{_, _, _, _, _, u, _, _, _, _, _}:
      u

def J.ps(j: Job) -> List<&2, Tup.Step>:
  match j:
    case Job{_, _, _, _, _, _, ps, _, _, _, _}:
      ps

def J.p(j: Job) -> Nt.Wd:
  match j:
    case Job{_, _, _, _, _, _, _, p, _, _, _}:
      p

def J.e(j: Job) -> Nat:
  match j:
    case Job{_, _, _, _, _, _, _, _, e, _, _}:
      e

def J.q(j: Job) -> Nat:
  match j:
    case Job{_, _, _, _, _, _, _, _, _, q, _}:
      q

def J.h(j: Job) -> Ss.Here:
  match j:
    case Job{_, _, _, _, _, _, _, _, _, _, h}:
      h

# the same in the heap k
def J.at(+j: Job, +k: Ss.Here) -> Job:
  Job{J.v(j), J.w(j), J.n(j), J.i(j), J.y(j), J.u(j), J.ps(j), J.p(j), J.e(j), J.q(j), k}

def Args(+j: Job) -> List<&2, Nt.Wd>:
  [J.w(j), Tn.Wn(J.n(j)), Tn.Wn(J.i(j)), J.u(j), J.p(j)]

# the words that the function may need
def Room(+e: Nat, +r: Nat) -> Nat:
  Nat.add(5n, Nat.add(Nat.add(Nat.add(e, e), Nat.add(e, e)), r))

def J.room(+j: Job) -> Nat:
  Room(J.e(j), Tup.Path.room(J.ps(j)))

def Steps(+e: Nat, +l: Nat, +q: Nat) -> Data:
  Gc.Le(Nat.add(Nat.add(e, e), l), 1n+q)

def Big(+x: Ss.Fix, +e: Nat, +q: Nat) -> Data:
  Gc.Le(Nat.add(e, 2n+Ac.Steps(Ss.Fix.max(x))), q)

def Ok(+x: Ss.Fix, +j: Job) -> Data:
  Gc.And(Ss.Here.live(x, J.h(j)), Gc.And(Ss.Here.holds(J.h(j), Re.Tree.of(J.v(j)), J.w(j)), Gc.And(Ss.Here.holds(J.h(j), Re.Tree.of(J.y(j)), J.u(j)), Gc.And(Ss.Here.holds(J.h(j), Tup.Path.tree(J.ps(j)), J.p(j)),
    Gc.And(Tk.Fine(J.v(j)), Gc.And(Tk.Fine(J.y(j)), Gc.And(Tup.Path.fine(J.ps(j)), Gc.And({N.fits(J.e(j), J.n(j)) == True{} : Bool}, Gc.And(W.Fits(J.n(j)), Gc.And(W.Fits(J.i(j)),
      Gc.And(Steps(J.e(j), Tup.Path.len(J.ps(j)), J.q(j)), Gc.And(Big(x, J.e(j), J.q(j)), Ss.Here.room(J.h(j), J.room(j))))))))))))))

def ok.live(+x: Ss.Fix, +j: Job, ok: Ok(x, j)) -> Ss.Here.live(x, J.h(j)):
  (a, _) = ok
  a

def ok.v(+x: Ss.Fix, +j: Job, ok: Ok(x, j)) -> Ss.Here.holds(J.h(j), Re.Tree.of(J.v(j)), J.w(j)):
  (_, (a, _)) = ok
  a

def ok.y(+x: Ss.Fix, +j: Job, ok: Ok(x, j)) -> Ss.Here.holds(J.h(j), Re.Tree.of(J.y(j)), J.u(j)):
  (_, (_, (a, _))) = ok
  a

def ok.p(+x: Ss.Fix, +j: Job, ok: Ok(x, j)) -> Ss.Here.holds(J.h(j), Tup.Path.tree(J.ps(j)), J.p(j)):
  (_, (_, (_, (a, _)))) = ok
  a

def ok.fv(+x: Ss.Fix, +j: Job, ok: Ok(x, j)) -> Tk.Fine(J.v(j)):
  (_, (_, (_, (_, (a, _))))) = ok
  a

def ok.fy(+x: Ss.Fix, +j: Job, ok: Ok(x, j)) -> Tk.Fine(J.y(j)):
  (_, (_, (_, (_, (_, (a, _)))))) = ok
  a

def ok.fp(+x: Ss.Fix, +j: Job, ok: Ok(x, j)) -> Tup.Path.fine(J.ps(j)):
  (_, (_, (_, (_, (_, (_, (a, _))))))) = ok
  a

def ok.fe(+x: Ss.Fix, +j: Job, ok: Ok(x, j)) -> {N.fits(J.e(j), J.n(j)) == True{} : Bool}:
  (_, (_, (_, (_, (_, (_, (_, (a, _)))))))) = ok
  a

def ok.fn(+x: Ss.Fix, +j: Job, ok: Ok(x, j)) -> W.Fits(J.n(j)):
  (_, (_, (_, (_, (_, (_, (_, (_, (a, _))))))))) = ok
  a

def ok.fi(+x: Ss.Fix, +j: Job, ok: Ok(x, j)) -> W.Fits(J.i(j)):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (a, _)))))))))) = ok
  a

def ok.steps(+x: Ss.Fix, +j: Job, ok: Ok(x, j)) -> Steps(J.e(j), Tup.Path.len(J.ps(j)), J.q(j)):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (a, _))))))))))) = ok
  a

def ok.big(+x: Ss.Fix, +j: Job, ok: Ok(x, j)) -> Big(x, J.e(j), J.q(j)):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (a, _)))))))))))) = ok
  a

def ok.room(+x: Ss.Fix, +j: Job, ok: Ok(x, j)) -> Ss.Here.room(J.h(j), J.room(j)):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, a)))))))))))) = ok
  a

# What it gives
# -------------

def J.write(+j: Job) -> Maybe<&2, Fl.Val>:
  Fl.Val.write(J.v(j), J.n(j), J.i(j), J.y(j))

# r gives the larger array, with o in place of its part
def Gives(+x: Ss.Fix, +j: Job, +o: Maybe<&2, Fl.Val>, +r: Nt.Res) -> Data:
  Ts.Finds(x, J.room(j), J.h(j), Tup.Plug.maybe(J.ps(j), o), r)

def Want(+x: Ss.Fix, +j: Job, +r: Nt.Res) -> Data:
  Gives(x, j, J.write(j), r)

def gives.is(+x: Ss.Fix, +j: Job, +o: Maybe<&2, Fl.Val>, +r: Nt.Res, +e: {J.write(j) == o : Maybe<&2, Fl.Val>}, g: Gives(x, j, o, r)) -> Want(x, j, r):
  %Equal.sym(Maybe<&2, Fl.Val>, J.write(j), o, e) : Gives(x, j, _, r)
  g

def none(+x: Ss.Fix, +j: Job, +ok: Ok(x, j), +n: Nat, +ls: List<&2, Nt.Wd>, +e: {J.write(j) == None{} : Maybe<&2, Fl.Val>}) -> Want(x, j, Tk.Run(x, n, Tu.None.code(), ls, J.h(j))):
  gives.is(x, j, None{}, Tk.Run(x, n, Tu.None.code(), ls, J.h(j)), e, Tu.none.run(x, n, J.room(j), ls, J.h(j), ok.live(x, j, ok), None{}, {==}))

# Room
# ----

def regs.le(r: Gc.Regs, +a: Nat, +b: Nat, +le: Gc.Le(a, b), room: Gc.Regs.room(r, b)) -> Gc.Regs.room(r, a):
  match r:
    case Gc.Regs{+hp, +lim, _, _, _, _, _, _}:
      L.lin([a, b, hp, lim], L.P{L.V{0n}, L.V{2n}}, L.V{3n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}], (le, (room, Unit{})), {==})

def room.le(h: Ss.Here, +a: Nat, +b: Nat, +le: Gc.Le(a, b), room: Ss.Here.room(h, b)) -> Ss.Here.room(h, a):
  match h:
    case Ss.Here{_, +r, _, _, _}:
      regs.le(r, a, b, le, room)

def after.le(+a: Nat, +b: Nat, h: Ss.Here, k: Ss.Here, +le: Gc.Le(a, b), one: Ss.Here.after(a, h, k)) -> Ss.Here.after(b, h, k):
  match h k one:
    case Ss.Here{_, +r, _, _, _} Ss.Here{_, _, _, _, _} Tuple{keeps, Tuple{e, Tuple{+c, Tuple{s, +l}}}}:
      (keeps, (e, (c, (s, L.lin([a, b, Gc.Regs.hp(r), c], L.V{3n}, L.P{L.V{1n}, L.V{2n}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{3n}, L.P{L.V{0n}, L.V{2n}}}], (le, (l, Unit{})), {==})))))

# what is found after a words more
def finds.after(+x: Ss.Fix, +a: Nat, +b: Nat, +c: Nat, +h: Ss.Here, +k: Ss.Here, o: Maybe<&2, Fl.Val>, +r: Nt.Res, +one: Ss.Here.after(a, h, k), +le: Gc.Le(Nat.add(a, b), c), g: Ts.Finds(x, b, k, o, r)) -> Ts.Finds(x, c, h, o, r):
  match o g:
    case Some{+v} Tuple{tg, Tuple{+w, Tuple{+m, Tuple{e, Tuple{live, Tuple{two, holds}}}}}}:
      (tg, (w, (m, (e, (live, (after.le(Nat.add(a, b), c, h, m, le, Rk.after.join(a, b, h, k, m, one, two)), holds))))))
    case None{} Tuple{+m, Tuple{e, Tuple{live, two}}}:
      (m, (e, (live, after.le(Nat.add(a, b), c, h, m, le, Rk.after.join(a, b, h, k, m, one, two)))))

# The function
# ------------

def Go(+x: Ss.Fix, +j: Job) -> Data:
  Want(x, j, Ss.Helper.run(x, J.q(j), Rt.Rt.tree.down(), Args(j), J.h(j)))

def plug.nil(o: Maybe<&2, Fl.Val>) -> {Tup.Plug.maybe(Nil{}, o) == o : Maybe<&2, Fl.Val>}:
  match o:
    case Some{_}:
      {==}
    case None{}:
      {==}

# LAW: the function gives the larger array, with the new element; or none, when there is no such element
law down:
  for +x: Ss.Fix
  for +fine: Ss.Fix.fine(x)
  for +j: Job
  for +ok: Ok(x, j)
  Go(x, j)
