# The board of each lane
# ======================
#
# The task of the lane l is one of the list, and all that the state says of the lanes from 1 on is in N.Lanes.now. So the board of ./lanes_end_shown.bend is one of the state for each lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/report_text.bend as Y
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boards.bend as Bo
import ./lanes_end_lead.bend as Le
import ./lanes_end_ids.bend as Id
import ./lanes_end_offers.bend as Of
import ./lanes_end_shown.bend as Sh

# The task of a lane
# ------------------

def Fine(+z: Sh.Sees, +xs: Le.Ids()) -> Data:
  Gc.And(Sh.Gives(z, xs), {Sh.Is.free(z) == False{} : Bool})

def Roots(ts: Sh.Tasks()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{+u, rest}:
      Gc.And(Sh.Rooted(u), Roots(rest))

def roots.help(ts: Sh.Tasks(), h: S.Tasks.help(ts)) -> Roots(ts):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{S.Task{Some{_}, S.Hand.parks{}, _, _}, rest} h:
      Empty.absurd(Gc.And(Unit, Roots(rest)), h)
    case Con{S.Task{Some{_}, S.Hand.runs{_}, _, _}, rest} h:
      (Unit{}, roots.help(rest, h))
    case Con{S.Task{Some{_}, S.Hand.leaves{_}, _, _}, rest} h:
      (Unit{}, roots.help(rest, h))
    case Con{S.Task{Some{_}, S.Hand.left{}, _, _}, rest} h:
      (Unit{}, roots.help(rest, h))
    case Con{S.Task{None{}, +x, +p, +es}, +rest} h:
      Empty.absurd(Roots(Con{S.Task{None{}, x, p, es}, rest}), h)

def roots(ts: Sh.Tasks(), h: S.Tasks.lead(ts), r: S.Tasks.help(S.Tasks.rest(ts))) -> Roots(ts):
  match ts h r:
    case Nil{} h _:
      Empty.absurd(Unit, h)
    case Con{S.Task{None{}, S.Hand.runs{_}, _, _}, rest} h r:
      (h, roots.help(rest, r))
    case Con{S.Task{None{}, S.Hand.parks{}, _, _}, rest} _ r:
      (Unit{}, roots.help(rest, r))
    case Con{S.Task{None{}, S.Hand.leaves{_}, _, _}, rest} h _:
      Empty.absurd(Gc.And(Unit, Roots(rest)), h)
    case Con{S.Task{None{}, S.Hand.left{}, _, _}, rest} h _:
      Empty.absurd(Gc.And(Unit, Roots(rest)), h)
    case Con{S.Task{Some{_}, _, _, _}, rest} h _:
      Empty.absurd(Gc.And(Unit, Roots(rest)), h)

def not.due(-G: Type, +l: Nat, h: Gc.Le(1n+l, l)) -> G:
  K.ff(G, Equal.trans(Bool, False{}, Nat.is_le(1n+l, l), True{}, Equal.sym(Bool, Nat.is_le(1n+l, l), False{}, Nt.succ.not(l)), h))

# the lane l runs it
def runs(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, own: Maybe<&2, S.Own>, pt: S.Point, +es: Le.Es(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +z: Sh.Sees, +so: Id.Notes.some(N.Cells.notes(cs)), see: Sh.All.see(l, N.Prog.two(g), yb, z), ro: Sh.Rooted(S.Task{own, S.Hand.runs{l}, pt, es}), h: N.Task.now(N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb, S.Task{own, S.Hand.runs{l}, pt, es})) -> Fine(z, S.Entries.open(es)):
  match own pt ro h:
    case +own S.Point.call{+c} ro Inl{a}:
      Sh.runs.at(g, e, l, own, c, es, said, cs, yb, z, so, see, ro, a)
    case _ S.Point.waits{_, _, _, _} _ Inl{a}:
      Empty.absurd(Fine(z, S.Entries.open(es)), a)
    case None{} _ _ Inr{Inl{a}}:
      Empty.absurd(Fine(z, S.Entries.open(es)), a)
    case Some{S.Own{_, _, _}} _ _ Inr{Inl{Tuple{Tuple{Tuple{a, _}, _}, _}}}:
      not.due(Fine(z, S.Entries.open(es)), l, a)
    case _ _ _ Inr{Inr{Inl{a}}}:
      Empty.absurd(Fine(z, S.Entries.open(es)), a)
    case _ _ _ Inr{Inr{Inr{Inl{a}}}}:
      Empty.absurd(Fine(z, S.Entries.open(es)), a)
    case _ _ _ Inr{Inr{Inr{Inr{Inl{Tuple{a, _}}}}}}:
      Empty.absurd(Fine(z, S.Entries.open(es)), a)
    case None{} _ _ Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(Fine(z, S.Entries.open(es)), a)
    case Some{_} _ _ Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(Fine(z, S.Entries.open(es)), a)

# the lane l said that it leaves it
def leaves(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, own: Maybe<&2, S.Own>, +pt: S.Point, +es: Le.Es(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +z: Sh.Sees, see: Sh.All.see(l, N.Prog.two(g), yb, z), h: N.Task.now(N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb, S.Task{own, S.Hand.leaves{l}, pt, es})) -> Fine(z, Nil{}):
  match own h:
    case _ Inl{a}:
      Empty.absurd(Fine(z, Nil{}), a)
    case None{} Inr{Inl{a}}:
      Empty.absurd(Fine(z, Nil{}), a)
    case Some{S.Own{_, _, _}} Inr{Inl{a}}:
      Empty.absurd(Fine(z, Nil{}), a)
    case +own Inr{Inr{Inl{a}}}:
      Sh.leaves.at(g, r, e, l, own, pt, es, said, cs, yb, z, see, a)
    case +own Inr{Inr{Inr{Inl{a}}}}:
      Sh.leaves.at(g, N.Other(r), e, l, own, pt, es, said, cs, yb, z, see, a)
    case _ Inr{Inr{Inr{Inr{Inl{Tuple{a, _}}}}}}:
      Empty.absurd(Fine(z, Nil{}), a)
    case None{} Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(Fine(z, Nil{}), a)
    case Some{_} Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(Fine(z, Nil{}), a)

# One of the list
# ---------------

def fine.app(+z: Sh.Sees, +xs: Le.Ids(), +ys: Le.Ids(), h: Fine(z, xs)) -> Fine(z, List.append(&2, Nat, xs, ys)):
  match h:
    case (a, b):
      (Sh.gives.app(z, xs, ys, a), b)

def runs.if(b: Bool, +k: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +own: Maybe<&2, S.Own>, +pt: S.Point, +es: Le.Es(), +rest: Sh.Tasks(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +z: Sh.Sees, +so: Id.Notes.some(N.Cells.notes(cs)), see: Sh.All.see(l, N.Prog.two(g), yb, z), +eb: {Nat.is_eq(l, k) == b : Bool}, ro: Sh.Rooted(S.Task{own, S.Hand.runs{k}, pt, es}), a: N.Task.now(N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb, S.Task{own, S.Hand.runs{k}, pt, es}),
  h: {b || S.Nats.has(S.Tasks.lanes(rest), l) == True{} : Bool}, next: {S.Nats.has(S.Tasks.lanes(rest), l) == True{} : Bool} -> Sh.All.see(l, N.Prog.two(g), yb, z) -> Fine(z, S.Tasks.offers(rest, l))) -> Fine(z, List.append(&2, Nat, Bool.pick(Le.Ids(), Nat.is_eq(k, l), S.Entries.open(es), Nil{}), S.Tasks.offers(rest, l))):
  match b:
    case True{}:
      +e1 = {K.eq.nat(l, k, eb) : {l == k : Nat}}
      %e1 : Fine(z, List.append(&2, Nat, Bool.pick(Le.Ids(), Nat.is_eq(_, l), S.Entries.open(es), Nil{}), S.Tasks.offers(rest, l)))
      %Equal.sym(Bool, Nat.is_eq(l, l), True{}, K.eq.refl(l)) : Fine(z, List.append(&2, Nat, Bool.pick(Le.Ids(), _, S.Entries.open(es), Nil{}), S.Tasks.offers(rest, l)))
      fine.app(z, S.Entries.open(es), S.Tasks.offers(rest, l), runs(g, q, s, r, e, w, l, own, pt, es, said, cs, yb, z, so, see, (%Equal.sym(Nat, l, k, e1) : Sh.Rooted(S.Task{own, S.Hand.runs{_}, pt, es}); ro), (%Equal.sym(Nat, l, k, e1) : N.Task.now(N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb, S.Task{own, S.Hand.runs{_}, pt, es}); a)))
    case False{}:
      %Equal.sym(Le.Ids(), Bool.pick(Le.Ids(), Nat.is_eq(k, l), S.Entries.open(es), Nil{}), Nil{}, Bo.offers.runs(k, l, es, eb)) : Fine(z, List.append(&2, Nat, _, S.Tasks.offers(rest, l)))
      next(h)(see)

def leaves.if(b: Bool, +k: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +own: Maybe<&2, S.Own>, +pt: S.Point, +es: Le.Es(), +rest: Sh.Tasks(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +z: Sh.Sees, see: Sh.All.see(l, N.Prog.two(g), yb, z), +eb: {Nat.is_eq(l, k) == b : Bool}, a: N.Task.now(N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb, S.Task{own, S.Hand.leaves{k}, pt, es}),
  h: {b || S.Nats.has(S.Tasks.lanes(rest), l) == True{} : Bool}, next: {S.Nats.has(S.Tasks.lanes(rest), l) == True{} : Bool} -> Sh.All.see(l, N.Prog.two(g), yb, z) -> Fine(z, S.Tasks.offers(rest, l))) -> Fine(z, S.Tasks.offers(rest, l)):
  match b:
    case True{}:
      fine.app(z, Nil{}, S.Tasks.offers(rest, l), leaves(g, q, s, r, e, w, l, own, pt, es, said, cs, yb, z, see, (%Equal.sym(Nat, l, k, K.eq.nat(l, k, eb)) : N.Task.now(N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb, S.Task{own, S.Hand.leaves{_}, pt, es}); a)))
    case False{}:
      next(h)(see)

# THE LANE l HAS ONE OF THE TASKS
def tasks(ts: Sh.Tasks(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +z: Sh.Sees, +so: Id.Notes.some(N.Cells.notes(cs)), see: Sh.All.see(l, N.Prog.two(g), yb, z), ro: Roots(ts), a: N.Tasks.now(ts, N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb), h: {S.Nats.has(S.Tasks.lanes(ts), l) == True{} : Bool}) -> Fine(z, S.Tasks.offers(ts, l)):
  match ts ro a h:
    case Nil{} _ _ h:
      K.ff(Fine(z, Nil{}), h)
    case Con{S.Task{+own, S.Hand.runs{+k}, +pt, +es}, +rest} Tuple{ro, rs} Tuple{a, more} h:
      runs.if(Nat.is_eq(l, k), k, g, q, s, r, e, w, l, own, pt, es, rest, said, cs, yb, z, so, see, {==}, ro, a, h, h => see => tasks(rest, g, q, s, r, e, w, l, said, cs, yb, z, so, see, rs, more, h))
    case Con{S.Task{+own, S.Hand.leaves{+k}, +pt, +es}, +rest} Tuple{_, rs} Tuple{a, more} h:
      leaves.if(Nat.is_eq(l, k), k, g, q, s, r, e, w, l, own, pt, es, rest, said, cs, yb, z, see, {==}, a, h, h => see => tasks(rest, g, q, s, r, e, w, l, said, cs, yb, z, so, see, rs, more, h))
    case Con{S.Task{_, S.Hand.parks{}, _, _}, rest} Tuple{_, rs} Tuple{_, more} h:
      tasks(rest, g, q, s, r, e, w, l, said, cs, yb, z, so, see, rs, more, h)
    case Con{S.Task{_, S.Hand.left{}, _, _}, rest} Tuple{_, rs} Tuple{_, more} h:
      tasks(rest, g, q, s, r, e, w, l, said, cs, yb, z, so, see, rs, more, h)

# A lane without a task
# ---------------------

def lead.tells(+z: Sh.Sees, +ts: Sh.Tasks(), +l: Nat, h: Fine(z, S.Tasks.offers(ts, l))) -> Sh.Tells(z, ts, l):
  match h:
    case (a, b):
      (a, Inl{b})

# nobody has a task on it, and it offers nothing
def rest.tells(+z: Sh.Sees, +ts: Sh.Tasks(), +l: Nat, +v: Mm.Buffers, +two: Nat, +n: {S.Nats.has(S.Tasks.lanes(ts), l) == False{} : Bool}, h: Sh.Has(v, two, z), no: N.Offers.none(two, v)) -> Sh.Tells(z, ts, l):
  (Sh.gives.none(z, v, two, S.Tasks.offers(ts, l), h, no), Inr{(%Equal.sym(Bool, S.Nats.has(S.Tasks.lanes(ts), l), False{}, n) : {Bool.not(_) == True{} : Bool}; {==})})

# a free lane, and one that is gone
def free.none(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +notes: Id.Spots(), +owns: Le.Ids(), +wants: Le.Ids(), +said: Le.Ids(), h: N.Lane.free(two, v, bs, notes, owns, wants, said)) -> N.Offers.none(two, v):
  match h:
    case Inl{Tuple{_, Tuple{+a, +b}}}:
      Sh.none.of(0n, v, two, {==}, a, b)
    case Inr{Tuple{_, Tuple{+no, _}}}:
      no
