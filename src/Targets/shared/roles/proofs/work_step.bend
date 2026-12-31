# One call of a helper, from its words to the next call
# =====================================================
#
# FACT step: the call c gets its room (work_enter.bend), its code runs (Turn of work_turn.bend, which is the premise body), and this is an end of a stretch,
# or the helper is at a call that does the same and is nearer to a block.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ./frames_over.bend as Fo
import ./job_next.bend as Jn
import ./main_end_spec.bend as Me
import ./run_keeps.bend as Rk
import ./state.bend as Sa
import ./steps.bend as St
import ./talk_held.bend as Th
import ./work_enter.bend as We
import ./work_few.bend as Wf
import ./work_round.bend as Wd
import ./work_turn.bend as Wt

# More steps
# ----------

def b.up(+b: Nat, +c: Nat) -> Gc.Le(c, Nat.add(b, c)):
  K.le.right(b, c)

def least.more(+b: Nat, +c: Nat, +n: Nat, g: Gc.Lt(n, c)) -> Gc.Lt(n, Nat.add(b, c)):
  K.lt.le.lt(n, c, Nat.add(b, c), g, b.up(b, c))

def fuel.more(+b: Nat, +c: Nat, +n: Nat, +l: Nat, f: St.Fuel(c, n, l)) -> St.Fuel(Nat.add(b, c), n, l):
  (x, y) = f
  (x, K.le.trans(n, Nat.add(c, l), Nat.add(Nat.add(b, c), l), y, (%Equal.sym(Nat, Nat.add(Nat.add(b, c), l), Nat.add(b, Nat.add(c, l)), K.add.assoc(b, c, l)) : Gc.Le(Nat.add(c, l), _); K.le.right(b, Nat.add(c, l)))))

# what a helper comes to with a bound c, it comes to with a larger one
def wider(+r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +a: St.Near, +b: Nat, +c: Nat, +n: Nat, +e: Nt.Res, h: St.Work.next(r, t, us, a, c, n, e)) -> St.Work.next(r, t, us, a, Nat.add(b, c), n, e):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{Inl{Tuple{q, +l}}}:
      Inr{Inl{(q, least.more(b, c, n, l))}}
    case Inr{Inr{Inl{w}}}:
      Inr{Inr{Inl{w}}}
    case Inr{Inr{Inr{Inl{Tuple{+k, Tuple{+o, Tuple{+i, Tuple{+d, Tuple{+ds, Tuple{+vs, Tuple{+qs, Tuple{+g, Tuple{+ws, Tuple{+h2, Tuple{+l, Tuple{q, Tuple{+fu, w}}}}}}}}}}}}}}}}}:
      Inr{Inr{Inr{Inl{(k, (o, (i, (d, (ds, (vs, (qs, (g, (ws, (h2, (l, (q, (fuel.more(b, c, n, l, fu), w)))))))))))))}}}}
    case Inr{Inr{Inr{Inr{Inl{Tuple{+k, Tuple{+o, Tuple{+ds, Tuple{+vs, Tuple{+qs, Tuple{+g, Tuple{+ws, Tuple{+h2, Tuple{+l, Tuple{q, Tuple{+fu, w}}}}}}}}}}}}}}}}:
      Inr{Inr{Inr{Inr{Inl{(k, (o, (ds, (vs, (qs, (g, (ws, (h2, (l, (q, (fuel.more(b, c, n, l, fu), w)))))))))))}}}}}
    case Inr{Inr{Inr{Inr{Inr{Inl{Tuple{+ds, Tuple{+vs, Tuple{+qs, Tuple{+h2, Tuple{+l, Tuple{q, Tuple{+fu, w}}}}}}}}}}}}}:
      Inr{Inr{Inr{Inr{Inr{Inl{(ds, (vs, (qs, (h2, (l, (q, (fuel.more(b, c, n, l, fu), w)))))))}}}}}}
    case Inr{Inr{Inr{Inr{Inr{Inr{Tuple{+rn, Tuple{+s, Tuple{+ds, Tuple{+vs, Tuple{+qs, Tuple{+w0, Tuple{+h2, Tuple{+l, Tuple{q, Tuple{+fu, w}}}}}}}}}}}}}}}}:
      Inr{Inr{Inr{Inr{Inr{Inr{(rn, (s, (ds, (vs, (qs, (w0, (h2, (l, (q, (fuel.more(b, c, n, l, fu), w))))))))))}}}}}}

def lifted(+r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +a: St.Near, +b: Nat, +c: Nat, +n: Nat, +e: Nt.Res, h: St.Work.next(r, t, us, a, b, n, e)) -> St.Work.next(r, t, us, a, Nat.add(b, c), n, e):
  %K.add.comm(c, b) : St.Work.next(r, t, us, a, _, n, e)
  wider(r, t, us, a, c, b, n, e, h)

# The two parts of a call
# -----------------------

def Turned.more(+r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +b: Nat, +d: Nat, +n: Nat, +m: Nat, +e: Nt.Res, +l: We.Left(b, n, m), h: Wt.Turned(r, t, us, k, o, i, c, ds, vs, qs, d, m, e)) ->
  Wt.Turned(r, t, us, k, o, i, c, ds, vs, qs, Nat.add(b, d), n, e):
  match l h:
    case Inl{q} Inl{w}:
      Inl{wider(r, t, us, St.Runs.near(qs, i), b, d, n, e, (%Equal.sym(Nat, n, m, q) : St.Work.next(r, t, us, St.Runs.near(qs, i), d, _, e); w))}
    case Inr{f} Inl{w}:
      Inl{Wd.later(r, t, us, St.Runs.near(qs, i), b, d, n, m, e, f, w)}
    case Inl{q} Inr{Tuple{+c2, Tuple{+p, Tuple{lt, Tuple{ov, Tuple{fu, a}}}}}}:
      Inr{(c2, (p, (lt, (ov, (fuel.more(b, d, n, p, (%Equal.sym(Nat, n, m, q) : St.Fuel(d, _, p); fu)), a)))))}
    case Inr{f} Inr{Tuple{+c2, Tuple{+p, Tuple{lt, Tuple{ov, Tuple{fu, a}}}}}}:
      Inr{(c2, (p, (lt, (ov, (Wd.fuel.on(b, d, n, m, p, f, fu), a)))))}

def Heap(r: Sa.Role, +c: Ss.Call, +ws: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  match r:
    case Sa.Role{+x, _, _, _, _, _}:
      Gc.And(Ss.Here.live(x, h), Gc.And(Ss.Here.all(h, Ss.Call.trees(c), ws), Ss.T(Ss.Call.is_good(c))))

# what the code c0 of the call c does with its room. k0: the words from 24 to the first cell; b: a bound of the steps
def Runs(+r: Sa.Role, +k0: Nat, +c: Ss.Call, +m0: Nat, +c0: Nt.Ins, +b: Nat) -> Type:
  @+ws: List<&2, Nt.Wd> -> @+h: Ss.Here -> @+n: Nat -> Heap(r, c, ws, h) -> Ss.Here.room(h, m0) -> Wt.Turn(r, k0, h, b, n, c, Nt.Ins.run(n, c0, ws, Ss.Here.state(h), Me.Role.funs(r)))

def heap.of(r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here, w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h)) -> Heap(r, c, ws, h):
  match r:
    case Sa.Role{_, _, _, _, _, _}:
      (_, (_, (_, ((_, ((live, _), (all, good))), _)))) = w
      (live, (all, good))

# FACT
def step(+r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +k0: Nat, +cv: Rk.Covers(k0, Rk.Role.slots(r)), +F: Fo.Ready(Wd.Role.bs(r)), +own: Fo.Own.call(c),
  +m0: Nat, +c0: Nt.Ins, +b: Nat, +d: Nat, +n: Nat, +e: Nt.Res, body: Runs(r, k0, c, m0, c0, d), h: We.Enters(r, t, us, k, o, i, c, ds, vs, qs, m0, c0, b, n, e)) -> Wt.Turned(r, t, us, k, o, i, c, ds, vs, qs, Nat.add(b, d), n, e):
  match h:
    case Inl{w}:
      Inl{lifted(r, t, us, St.Runs.near(qs, i), b, d, n, e, w)}
    case Inr{Tuple{+g, Tuple{+ws, Tuple{+h2, Tuple{+m, Tuple{+q, Tuple{+l, Tuple{+ro, +w}}}}}}}}:
      Turned.more(r, t, us, k, o, i, c, ds, vs, qs, b, d, n, m, e, l, Wt.turn(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h2, k0, cv, w, F, own, d, m, e,
        (%Equal.sym(Nt.Res, e, Nt.Ins.run(m, c0, ws, Ss.Here.state(h2), Me.Role.funs(r)), q) : Wt.Turn(r, k0, h2, d, m, c, _); body(ws)(h2)(m)(heap.of(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h2, w))(ro))))
