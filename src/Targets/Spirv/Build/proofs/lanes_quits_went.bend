import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_went.bend as We
import ./lanes_all.bend as Al
import ./lanes_all_lists.bend as Ls
import ./lanes_given_up.bend as Gu
import ./lanes_lost.bend as Lo
import ./lanes_quits_state.bend as Q

# A lane gives its work back: what the lanes did
# ==============================================
#
# u and v: the buffers before and after it. LEMMA went: for the first lane it is progress, as a job fell; for another lane it is a step in which all else stays. Seen: when the first lane has gone back to the checkpoint, the offers
# are nothing any more, and nothing happened.

def Bef(+t: S.Task, +xs: Q.Tasks(), +w: S.Task, +ys: Q.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>) -> S.All:
  Lo.Bef(t, xs, w, ys, ss, ck)

def Aft(+t: S.Task, +xs: Q.Tasks(), +ys: Q.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>) -> S.All:
  Lo.Aft(t, xs, ys, ss, ck)

# what the lane left in the memory, and what it did not write
def Left(+two: Nat, +id: Nat, +ids: Q.Nats(), +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And({We.Is.lost(v, id) == True{} : Bool}, Lo.Marked(ids, u, v)), Gc.And(Lo.Quiet(two, u, v), Lo.Link.same(two, u, v, G.At.ground())))

def other(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +b: U32, +e: U32, +w: Nat, +j: Nat, +t: S.Task, +xs: Q.Tasks(), +ys: Q.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: List<&2, S.Entry>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +u: Mm.Buffers, +v: Mm.Buffers,
  on: S.All.once(Aft(t, xs, ys, ss, ck)), h: Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, v)) -> We.Went(N.Turn{g, q, s, b, e, w}, 1n+j, Bef(t, xs, Q.Work(id, o, fs, 1n+j, p, es), ys, ss, ck), r, u, Aft(t, xs, ys, ss, ck), r, v):
  match h:
    case Tuple{Tuple{lo, ma}, Tuple{+qu, _}}:
      We.one(False{}, N.Turn{g, q, s, b, e, w}, Bef(t, xs, Q.Work(id, o, fs, 1n+j, p, es), ys, ss, ck), r, u, Aft(t, xs, ys, ss, ck), r, v, Lo.step.other(g, q, s, b, e, w, t, xs, ys, id, o, fs, S.Hand.runs{1n+j}, p, es, ss, ck, u, v, r, lo, ma, on,
        Lo.other.went(N.Prog.two(g), t, xs, Q.Work(id, o, fs, 1n+j, p, es), ys, ss, ck, u, v, r, {==}, qu)))

def first(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +b: U32, +e: U32, +w: Nat, +t: S.Task, +xs: Q.Tasks(), +ys: Q.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: List<&2, S.Entry>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +u: Mm.Buffers, +v: Mm.Buffers,
  oa: S.All.once(Bef(t, xs, Q.Work(id, o, fs, 0n, p, es), ys, ss, ck)), on: S.All.once(Aft(t, xs, ys, ss, ck)), h: Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, v)) -> We.Went(N.Turn{g, q, s, b, e, w}, 0n, Bef(t, xs, Q.Work(id, o, fs, 0n, p, es), ys, ss, ck), r, u, Aft(t, xs, ys, ss, ck), r, v):
  match h:
    case Tuple{Tuple{+lo, ma}, Tuple{+qu, _}}:
      We.one(True{}, N.Turn{g, q, s, b, e, w}, Bef(t, xs, Q.Work(id, o, fs, 0n, p, es), ys, ss, ck), r, u, Aft(t, xs, ys, ss, ck), r, v, Lo.step.first(g, q, s, b, e, w, t, xs, ys, id, o, fs, S.Hand.runs{0n}, p, es, ss, ck, u, v, r, r, lo, ma, Q.once.owns(Bef(t, xs, Q.Work(id, o, fs, 0n, p, es), ys, ss, ck), oa), on,
        Lo.before.same(N.Prog.two(g), t, xs, Q.Work(id, o, fs, 0n, p, es), ys, ss, ck, u, v, qu), Lo.place.same(N.Prog.two(g), t, xs, Q.Work(id, o, fs, 0n, p, es), ys, ss, ck, u, v, qu)))

# The program alone
# -----------------

def Top(+c: Ss.Call) -> S.Task:
  S.Task{None{}, S.Hand.runs{0n}, S.Point.call{c}, Nil{}}

def alone(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +b: U32, +e: U32, +w: Nat, +j: Nat, +c: Ss.Call, +r: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +qu: Lo.Quiet(N.Prog.two(g), u, v)) -> We.Went(N.Turn{g, q, s, b, e, w}, 1n+j, N.Alone(c, None{}), r, u, N.Alone(c, None{}), r, v):
  +x = {S.Task{None{}, S.Hand.left{}, S.Point.call{c}, Nil{}} : S.Task}
  We.one(False{}, N.Turn{g, q, s, b, e, w}, N.Alone(c, None{}), r, u, N.Alone(c, None{}), r, v,
    (Lo.root(Top(c), Nil{}, Nil{}, N.Prog.blocks(g), Nil{}, Nil{}, Unit{}), (((({==}, (Unit{}, ({==}, ({==}, {==})))), Unit{}), Lo.other.went(N.Prog.two(g), Top(c), Nil{}, x, Nil{}, Nil{}, None{}, u, v, r, {==}, qu)))))

# As the number sees it
# ---------------------

def First.has(l: Nat, C: Data) -> Data:
  match l:
    case 0n:
      C
    case 1n+_:
      Unit

def quiet.of(+two: Nat, +id: Nat, +ids: Q.Nats(), +u: Mm.Buffers, +v: Mm.Buffers, h: Left(two, id, ids, u, v)) -> Lo.Quiet(two, u, v):
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def ground.of(+two: Nat, +id: Nat, +ids: Q.Nats(), +u: Mm.Buffers, +v: Mm.Buffers, h: Left(two, id, ids, u, v)) -> Lo.Link.same(two, u, v, G.At.ground()):
  match h:
    case Tuple{_, Tuple{_, a}}:
      a

def Sees(+x: Bool, +a: S.All) -> S.All:
  Bool.pick(S.All, x, S.All.back(a), a)

def went.if(x: Bool, ck: Maybe<&2, Ss.Call>, l: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +b: U32, +e: U32, +w: Nat, +t: S.Task, +xs: Q.Tasks(), +ys: Q.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: List<&2, S.Entry>, +ss: List<&2, S.Said>, +r: Nat, +u: Mm.Buffers, +v: Mm.Buffers,
  oa: S.All.once(Bef(t, xs, Q.Work(id, o, fs, l, p, es), ys, ss, ck)), on: S.All.once(Aft(t, xs, ys, ss, ck)), gr: First.has(l, {x == False{} : Bool}), +h: Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, v)) ->
    We.Went(N.Turn{g, q, s, b, e, w}, l, Sees(x, Bef(t, xs, Q.Work(id, o, fs, l, p, es), ys, ss, ck)), r, u, Sees(x, Aft(t, xs, ys, ss, ck)), r, v):
  match x ck l oa on gr:
    case False{} +ck 0n +oa +on _:
      first(g, q, s, b, e, w, t, xs, ys, id, o, fs, p, es, ss, ck, r, u, v, oa, on, h)
    case False{} +ck 1n++j _ on _:
      other(g, q, s, b, e, w, j, t, xs, ys, id, o, fs, p, es, ss, ck, r, u, v, on, h)
    case True{} None{} 1n++j _ on _:
      other(g, q, s, b, e, w, j, t, xs, ys, id, o, fs, p, es, ss, None{}, r, u, v, on, h)
    case True{} Some{+c} 1n++j _ _ _:
      alone(g, q, s, b, e, w, j, c, r, u, v, quiet.of(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, v, h))
    case True{} +ck 0n _ _ e0:
      K.ft(We.Went(N.Turn{g, q, s, b, e, w}, 0n, Sees(True{}, Bef(t, xs, Q.Work(id, o, fs, 0n, p, es), ys, ss, ck)), r, u, Sees(True{}, Aft(t, xs, ys, ss, ck)), r, v), e0)

# LEMMA
def went(+l: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +b: U32, +e: U32, +w: Nat, +t: S.Task, +xs: Q.Tasks(), +ys: Q.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: List<&2, S.Entry>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +u: Mm.Buffers, +v: Mm.Buffers,
  oa: S.All.once(Bef(t, xs, Q.Work(id, o, fs, l, p, es), ys, ss, ck)), on: S.All.once(Aft(t, xs, ys, ss, ck)), gr: First.has(l, {We.At.is(N.Prog.two(g), u, G.At.ground(), 0) == False{} : Bool}), +h: Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, v)) ->
    We.Went(N.Turn{g, q, s, b, e, w}, l, We.Seen(N.Prog.two(g), Bef(t, xs, Q.Work(id, o, fs, l, p, es), ys, ss, ck), u), r, u, We.Seen(N.Prog.two(g), Aft(t, xs, ys, ss, ck), v), r, v):
  +two = {N.Prog.two(g) : Nat}
  %Lo.at.same(two, u, v, G.At.ground(), ground.of(two, id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, v, h)) :
    We.Went(N.Turn{g, q, s, b, e, w}, l, We.Seen(two, Bef(t, xs, Q.Work(id, o, fs, l, p, es), ys, ss, ck), u), r, u, Sees(Nat.is_eq(_, U32.to_nat(0)), Aft(t, xs, ys, ss, ck)), r, v)
  went.if(We.At.is(two, u, G.At.ground(), 0), ck, l, g, q, s, b, e, w, t, xs, ys, id, o, fs, p, es, ss, r, u, v, oa, on, gr, h)

# and after what the lane did before it in this dispatch
def then(l: Nat, +t: N.Turn, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, +c: S.All, +i: Nat, +v: Mm.Buffers, h: L.Went.now(False{}, t, l, a, r, bs, b, q, u), k: We.Went(t, l, b, q, u, c, i, v)) -> We.Went(t, l, a, r, bs, c, i, v):
  match l h k:
    case 0n Inl{x} k:
      We.first.then(0n, t, a, r, bs, b, q, u, c, i, v, x, k)
    case 0n Inr{x} k:
      We.then.first(0n, t, a, r, bs, b, q, u, c, i, v, x, k)
    case 1n++j Inl{x} k:
      We.other.then(j, t, a, r, bs, b, q, u, c, i, v, x, k)
    case 1n++j Inr{x} k:
      We.other.then(j, t, a, r, bs, b, q, u, c, i, v, x, k)
