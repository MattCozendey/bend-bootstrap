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
import ./lanes_went.bend as W
import ./lanes_boots.bend as Bo
import ./lanes_give.bend as Gv
import ./lanes_went_still.bend as Sl
import ./lanes_went_give.bend as Go
import ./lanes_next_call.bend as Nx
import ./lanes_lane.bend as La

# A lane that rests made no progress
# ==================================
#
# From Since of ./lanes_lane.bend, the clauses of After.open there on the sizes and on what the lane did, for a lane that gives the offers of its results and then changes no word that counts. u: before its pass, w: after its save.

def once.back(a: S.All, h: S.All.once(a)) -> S.All.once(S.All.back(a)):
  match a h:
    case S.All{_, _, Some{_}} _:
      ({==}, (Unit{}, ({==}, ({==}, {==}))))
    case S.All{_, _, None{}} h:
      h

def once.pick(q: Bool, +a: S.All, +h: S.All.once(a)) -> S.All.once(Bool.pick(S.All, q, S.All.back(a), a)):
  match q:
    case True{}:
      once.back(a, h)
    case False{}:
      h

def once(+two: Nat, +a: S.All, +bs: Mm.Buffers, +h: S.All.once(a)) -> S.All.once(W.Seen(two, a, bs)):
  once.pick(W.At.is(two, bs, G.At.ground(), 0), a, h)

# offers are given, and the first lane went back or not
def gave.back(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, +l: Nat, a: S.All, +r: Nat, +bs: Mm.Buffers, +k: Nat, +n: Nat, +o: S.All.once(a)) -> W.Went(N.Turn{g, x, s, r0, e, w}, 1n+l, S.All.back(a), r, bs, S.All.back(Gv.All.give(k, n, a)), r, bs):
  match a o:
    case S.All{_, _, Some{+c}} _:
      W.none(l, N.Turn{g, x, s, r0, e, w}, S.All{[S.Task{None{}, S.Hand.runs{0n}, S.Point.call{c}, Nil{}}], Nil{}, None{}}, r, bs)
    case S.All{+ts, +ss, None{}} +o:
      Go.gave(g, x, s, r0, e, w, l, S.All{ts, ss, None{}}, r, bs, k, n, o)

def gave.pick(q: Bool, +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, +l: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +k: Nat, +n: Nat, +o: S.All.once(a)) ->
  W.Went(N.Turn{g, x, s, r0, e, w}, 1n+l, Bool.pick(S.All, q, S.All.back(a), a), r, bs, Bool.pick(S.All, q, S.All.back(Gv.All.give(k, n, a)), Gv.All.give(k, n, a)), r, bs):
  match q:
    case True{}:
      gave.back(g, x, s, r0, e, w, l, a, r, bs, k, n, o)
    case False{}:
      Go.gave(g, x, s, r0, e, w, l, a, r, bs, k, n, o)

def give.once(a: S.All, +k: Nat, +n: Nat, h: S.All.once(a)) -> S.All.once(Gv.All.give(k, n, a)):
  match a h:
    case S.All{+ts, +ss, +ck} h:
      Gv.once(ts, ss, ck, k, n, h)

def went.at(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w0: Nat, +l: Nat, +a0: S.All, +r: Nat, +bs: Mm.Buffers, +a: S.All, +b: S.All, +u: Mm.Buffers, +w: Mm.Buffers, +o: S.All.once(b), +h: Sl.Same(N.Prog.two(g), u, w), +sh: Sl.Keeps(N.Prog.two(g), u, w, G.At.short()),
  k: W.Went(N.Turn{g, x, s, r0, e, w0}, 1n+l, a0, r, bs, W.Seen(N.Prog.two(g), a, u), r, u), m: W.Went(N.Turn{g, x, s, r0, e, w0}, 1n+l, W.Seen(N.Prog.two(g), a, u), r, u, W.Seen(N.Prog.two(g), b, u), r, u)) -> W.Went(N.Turn{g, x, s, r0, e, w0}, 1n+l, a0, r, bs, W.Seen(N.Prog.two(g), b, w), r, w):
  +t = {N.Turn{g, x, s, r0, e, w0} : N.Turn}
  +two = {N.Prog.two(g) : Nat}
  +ob = {once(two, b, u, o) : S.All.once(W.Seen(two, b, u))}
  %Sl.seen(two, b, u, w, h) : W.Went(t, 1n+l, a0, r, bs, _, r, w)
  W.other.then(l, t, a0, r, bs, W.Seen(two, b, u), r, u, W.Seen(two, b, u), r, w, W.other.then(l, t, a0, r, bs, W.Seen(two, a, u), r, u, W.Seen(two, b, u), r, u, k, m), Sl.quiet(g, x, s, r0, e, w0, l, W.Seen(two, b, u), r, u, w, ob, h, sh))

# FACT. b: the offers of the results are given. No turn of the first lane
def went(t: N.Turn, +l: Nat, +a0: S.All, +r: Nat, +bs: Mm.Buffers, +a: S.All, +k: Nat, +n: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +o: S.All.once(a), +h: Sl.Same(N.Turn.two(t), u, w), +sh: Sl.Keeps(N.Turn.two(t), u, w, G.At.short()), s: W.Went(t, 1n+l, a0, r, bs, W.Seen(N.Turn.two(t), a, u), r, u)) ->
  W.Went(t, 1n+l, a0, r, bs, W.Seen(N.Turn.two(t), Gv.All.give(k, n, a), w), r, w):
  match t h sh s:
    case N.Turn{+g, +x, +st, +r0, +e, +w0} +h +sh s:
      went.at(g, x, st, r0, e, w0, l, a0, r, bs, a, Gv.All.give(k, n, a), u, w, give.once(a, k, n, o), h, sh, s, gave.pick(W.At.is(N.Prog.two(g), u, G.At.ground(), 0), g, x, st, r0, e, w0, l, a, r, u, k, n, o))

# moved or not, a lane that made no progress stands as the text asks. l: the lane
def now(moved: Bool, l: Nat, +t: N.Turn, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, +m: {Bool.and(moved, Nat.is_eq(l, 0n)) == False{} : Bool}, h: W.Went(t, 1n+l, a, r, bs, b, q, u)) -> La.Went.now(moved, t, l, a, r, bs, b, q, u):
  match moved l:
    case False{} _:
      Inr{h}
    case True{} 0n:
      K.ft(W.Went(t, 0n, a, r, bs, b, q, u), m)
    case True{} 1n+_:
      h

def pick(q: Bool) -> {Bool.and(q, False{}) == False{} : Bool}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

# FACT, for the lane of h, a helper. No buffer gets longer or shorter from u to w
def since(+moved: Bool, +h: La.Here, +k: Nat, +n: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +m: {Nat.is_eq(La.Here.l(h), 0n) == False{} : Bool}, +o: S.All.once(La.Here.a(h)), +s: Sl.Same(N.Turn.two(La.Here.t(h)), u, w), +sh: Sl.Keeps(N.Turn.two(La.Here.t(h)), u, w, G.At.short()), +sz: Bo.Sizes(u, w), i: La.Since(h, u)) ->
  Gc.And(Bo.Sizes(La.Here.bs(h), w), La.Went.now(moved, La.Here.t(h), La.Here.l(h), W.Seen(La.Here.two(h), La.Here.a(h), La.Here.now(h)), W.Left(La.Here.most(h), La.Here.j(h)), La.Here.now(h), W.Seen(La.Here.two(h), Gv.All.give(k, n, La.Here.a(h)), w), W.Left(La.Here.most(h), La.Here.j(h)), w)):
  match h m o s sh i:
    case La.Here{+t, _, 0n, _, +most, +a, +j, +bs} m _ _ _ _:
      K.ft(Gc.And(Bo.Sizes(bs, w), La.Went.now(moved, t, 0n, W.Seen(N.Turn.two(t), a, N.Now(0n, N.Turn.two(t), bs)), W.Left(most, j), N.Now(0n, N.Turn.two(t), bs), W.Seen(N.Turn.two(t), Gv.All.give(k, n, a), w), W.Left(most, j), w)), m)
    case La.Here{N.Turn{+g, +x, +st, +r0, +e, +w0}, _, 1n+(+l), _, +most, +a, +j, +bs} _ +o +s +sh Tuple{+z, we}:
      +t = {N.Turn{g, x, st, r0, e, w0} : N.Turn}
      (Nx.sizes(bs, u, w, z, sz), now(moved, 1n+l, t, W.Seen(N.Prog.two(g), a, bs), W.Left(most, j), bs, W.Seen(N.Prog.two(g), Gv.All.give(k, n, a), w), W.Left(most, j), w, pick(moved), went(t, 1n+l, W.Seen(N.Prog.two(g), a, bs), W.Left(most, j), bs, a, k, n, u, w, o, s, sh, we)))
