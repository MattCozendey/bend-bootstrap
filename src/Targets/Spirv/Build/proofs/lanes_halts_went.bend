# A turn that comes to a call, and stops there, is progress
# =========================================================
#
# The last step of such a turn is more than the place (Goes of ./lanes_went.bend). The stop changes the place alone, so the step holds to the words behind the stop too.
#
#   LEMMA stop   the count to all words z that it reads as it reads w (Alike)

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_went.bend as We
import ./lanes_halts_gap.bend as Ga

def Alike(+two: Nat, +b: S.All, +w: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Gc.And({We.Before(two, b, w) == We.Before(two, b, z) : We.Nats()}, {We.Lost(b, w) == We.Lost(b, z) : We.Nats()})

def or.true(k: Bool) -> {Bool.or(k, True{}) == True{} : Bool}:
  match k:
    case True{}:
      {==}
    case False{}:
      {==}

def add.con(+k: Bool, +t: N.Turn, +a: S.All, +r: Nat, +bs: Mm.Buffers, +c: S.All, +i: Nat, +v: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, +st: We.Step(k, t, a, r, bs, c, i, v), h: We.Moved(True{}, t, c, i, v, b, q, u)) -> We.Moved(True{}, t, a, r, bs, b, q, u):
  (+ks, (+e, +ch)) = h
  (Con{k, ks}, ((%Equal.sym(Bool, We.Any(ks), True{}, e) : {Bool.or(k, _) == True{} : Bool}; or.true(k)), (c, (i, (v, (st, ch))))))

# one step more behind some steps
def add(ks: List<&2, Bool>, +t: N.Turn, +a: S.All, +r: Nat, +bs: Mm.Buffers, +c: S.All, +i: Nat, +v: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, h: We.Chain(ks, t, a, r, bs, c, i, v), +st: We.Step(True{}, t, c, i, v, b, q, u)) -> We.Moved(True{}, t, a, r, bs, b, q, u):
  match ks h:
    case Nil{} Tuple{+e1, Tuple{+e2, +e3}}:
      %Equal.sym(S.All, a, c, e1) : We.Moved(True{}, t, _, r, bs, b, q, u)
      %Equal.sym(Nat, r, i, e2) : We.Moved(True{}, t, c, _, bs, b, q, u)
      %Equal.sym(Mm.Buffers, bs, v, e3) : We.Moved(True{}, t, c, i, _, b, q, u)
      ([True{}], ({==}, (b, (q, (u, (st, ({==}, ({==}, {==}))))))))
    case Con{+k, +rest} Tuple{+c1, Tuple{+i1, Tuple{+v1, Tuple{+s1, +ch}}}}:
      add.con(k, t, a, r, bs, c1, i1, v1, b, q, u, s1, add(rest, t, c1, i1, v1, c, i, v, b, q, u, ch, st))

# the last step, to the words z
def last(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +wd: Nat, +n: Nat, +c: S.All, +i: Nat, +v: Mm.Buffers, +b: S.All, +w: Mm.Buffers, +q: Nat, +z: Mm.Buffers, +e1: {We.Before(N.Prog.two(g), b, w) == We.Before(N.Prog.two(g), b, z) : We.Nats()}, +e2: {We.Lost(b, w) == We.Lost(b, z) : We.Nats()},
  +ro: We.Root.went(N.All.tasks(c), N.All.tasks(b), N.Prog.blocks(g), We.Had(c, We.Lost(c, v)), We.Had(b, We.Lost(b, w)), n),
  +jo: Gc.And(S.All.once(b), We.Jobs.went(S.Tasks.rest(N.All.tasks(b)), N.Prog.blocks(g), S.Tasks.rest(N.All.tasks(c)), We.Free(c, We.Lost(c, v)), We.Had(c, We.Lost(c, v)), We.Had(b, We.Lost(b, w)))),
  +ab: We.Above(N.Prog.two(g), n, c, v, b, w)) -> We.Step(True{}, N.Turn{g, x, s, r0, e, wd}, c, i, v, b, q, z):
  Inr{(n, ((%e2 : We.Root.went(N.All.tasks(c), N.All.tasks(b), N.Prog.blocks(g), We.Had(c, We.Lost(c, v)), We.Had(b, _), n); ro),
    ((%e2 : Gc.And(S.All.once(b), We.Jobs.went(S.Tasks.rest(N.All.tasks(b)), N.Prog.blocks(g), S.Tasks.rest(N.All.tasks(c)), We.Free(c, We.Lost(c, v)), We.Had(c, We.Lost(c, v)), We.Had(b, _))); jo),
      Ga.next(N.Prog.blocks(g), N.Prog.two(g), n, c, i, v, b, q, w, z, e1, ab))))}

# LEMMA
def stop(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +wd: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +w: Mm.Buffers, +q: Nat, +z: Mm.Buffers, al: Alike(N.Prog.two(g), b, w, z), h: We.Goes(N.Turn{g, x, s, r0, e, wd}, a, r, bs, b, w)) -> We.Went(N.Turn{g, x, s, r0, e, wd}, 0n, a, r, bs, b, q, z):
  (+e1, +e2) = al
  (+ks, (+c, (+i, (+v, (+ch, (+n, (+ro, (+jo, +ab)))))))) = h
  add(ks, N.Turn{g, x, s, r0, e, wd}, a, r, bs, c, i, v, b, q, z, ch, last(g, x, s, r0, e, wd, n, c, i, v, b, w, q, z, e1, e2, ro, jo, ab))
