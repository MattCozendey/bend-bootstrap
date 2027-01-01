# The open state after a lane let its task go
# ===========================================
#
# LEMMA opens: as opens of ./lanes_waits_open.bend, for a lane that wrote words of records and links of its own, and after which its task is in no hand (T.All of ./lanes_turned.bend).

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_after_at.bend as At
import ./lanes_boots.bend as Bo
import ./lanes_give.bend as Gv
import ./lanes_gives_host.bend as Ho
import ./lanes_gives_went.bend as Gw
import ./lanes_lane.bend as La
import ./lanes_main.bend as M
import ./lanes_next_call.bend as Nx
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rests_went.bend as Wn
import ./lanes_state.bend as S
import ./lanes_stay_ways.bend as Wy
import ./lanes_turned.bend as T
import ./lanes_waits_open.bend as O
import ./lanes_went.bend as We
import ./lanes_went_still.bend as Sl

def Xs() -> Data:
  List<&2, U32>

def B(+k: Nat, +n: Nat, +a: S.All) -> S.All:
  T.All(1n+k, Gv.All.give(1n+k, n, a))

# What the lane did
# -----------------

def Left(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +b: S.All, +w: Mm.Buffers) -> Data:
  Gc.And(Bo.Sizes(us, w), La.Went.now(True{}, O.T(g, q, s, c, e, wd), 1n+k, We.Seen(N.Prog.two(g), a, us), We.Left(most, j), us, We.Seen(N.Prog.two(g), b, w), We.Left(most, j), w))

def refl(+two: Nat, +u: Mm.Buffers) -> Sl.Same(two, u, u):
  (({==}, ({==}, {==})), (({==}, ({==}, {==})), ({==}, ({==}, {==}))))

def since(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +n: Nat, +cs: Mm.Buffers, +on: S.All.once(a), +si: La.Since(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), cs)) -> Left(g, q, s, c, e, wd, k, most, a, j, us, Gv.All.give(1n+k, n, a), cs):
  Wn.since(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), 1n+k, n, cs, cs, {==}, on, refl(N.Prog.two(g), cs), {==}, ({==}, ({==}, ({==}, {==}))), si)

def went(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +rs: Re.Recs(), +ls: List<&2, U32>, +cl: S.Cells, b: S.All, +cs: Mm.Buffers, +w: Mm.Buffers, +kp: Ho.Kp(g, k, rs, ls, cl, cs, w), +on: S.All.once(b), +lo: Gw.Losts(S.Tasks.wants(N.All.tasks(b)), cs, w), h: Left(g, q, s, c, e, wd, k, most, a, j, us, b, cs)) -> Left(g, q, s, c, e, wd, k, most, a, j, us, T.All(1n+k, b), w):
  match b on lo h:
    case S.All{Nil{}, +ss, +ck} on _ _:
      Empty.absurd(Left(g, q, s, c, e, wd, k, most, a, j, us, T.All(1n+k, S.All{Nil{}, ss, ck}), w), K.p2.fst(Empty, Gc.And(S.Tasks.help(Nil{}), Gc.And(S.Yes(S.Nats.once(S.Tasks.lanes(Nil{}))), Gc.And(S.Yes(S.Nats.once(List.append(&2, Nat, S.Tasks.owns(Nil{}), S.Said.ids(ss)))), S.Yes(S.Nats.once(S.Tasks.wants(Nil{})))))), on))
    case S.All{Con{+t0, +xs}, +ss, +ck} +on +lo Tuple{+z, we}:
      +two = N.Prog.two(g)
      +r = {We.Left(most, j) : Nat}
      (Nx.sizes(us, cs, w, z, Ho.sizes(g, k, rs, ls, cl, cs, w, kp)),
        We.other.then(k, O.T(g, q, s, c, e, wd), We.Seen(two, a, us), r, us, We.Seen(two, S.All{Con{t0, xs}, ss, ck}, cs), r, cs, We.Seen(two, S.All{T.Tasks(1n+k, Con{t0, xs}), ss, ck}, w), r, w, we,
          Gw.went(g, q, s, Me.Bit(c), e, wd, k, k, t0, xs, ss, ck, r, cs, w, on, Ho.quiet(g, k, rs, ls, cl, cs, w, kp), Ho.ground(g, k, rs, ls, cl, cs, w, kp), lo)))

# The question of the host
# ------------------------

def over(+a: S.All, +l: Nat, h: N.Is.over(a)) -> N.Is.over(T.All(l, a)):
  match h:
    case Tuple{+v, +e}:
      (v, (%Equal.sym(S.All, a, N.Alone(Ss.Call.done{v}, None{}), e) : {T.All(l, _) == N.Alone(Ss.Call.done{v}, None{}) : S.All}; {==}))

def asks(-p: Data, +two: Nat, +a: S.All, +l: Nat, +w: Mm.Buffers, h: N.Asks.fit(p, two, a, w)) -> N.Asks.fit(p, two, T.All(l, a), w):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{Tuple{x, m}}:
      Inr{(over(a, l, x), m)}

# The state after it
# ------------------

def give.once(a: S.All, +k: Nat, +n: Nat, h: S.All.once(a)) -> S.All.once(Gv.All.give(k, n, a)):
  match a h:
    case S.All{+ts, +ss, +ck} h:
      Gv.once(ts, ss, ck, k, n, h)

def join(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +b: S.All, +w: Mm.Buffers, +cl: S.Cells, +cs: Mm.Buffers, +c2: At.Cells(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, b, j, w), m: N.Means(O.T(g, q, s, c, e, wd), b), fa: La.Open.far(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, b, w), fi: M.Fits(d, N.Prog.two(g), wd, w), nr: We.Near(most, j), l: Left(g, q, s, c, e, wd, k, most, a, j, us, b, w)) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w):
  match l:
    case Tuple{sz, we}:
      (b, (j, (m, ((fa, (fi, (sz, ((nr, Unit{}), we)))), c2))))

# LEMMA. n: how many of its offers are given. rs, ls: what it wrote
def opens(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +rs: Re.Recs(), +ls: List<&2, U32>, +cl: S.Cells, +n: Nat, +w: Mm.Buffers, +kp: Ho.Kp(g, k, rs, ls, cl, cs, w), +on: S.All.once(a), +lo: Gw.Losts(S.Tasks.wants(N.All.tasks(Gv.All.give(1n+k, n, a))), cs, w),
  +ep: N.Lane.link(w, N.Prog.two(g), 1n+k, G.At.epoch(), e), +ds: S.Cells, +st: O.Kinds(g, q, s, c, e, wd, k, w0, B(k, n, a), j, w, ds), +mc: Wy.Moved(Some{cl}, Some{ds}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), cs), m: N.Means(O.T(g, q, s, c, e, wd), a), h: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs)) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w):
  match h:
    case Tuple{Tuple{_, +h0}, Tuple{+fi, Tuple{+tw, Tuple{_, Tuple{_, Tuple{+nr, Tuple{+si, Tuple{+ld, Tuple{+qs, +ak}}}}}}}}}:
      +two = N.Prog.two(g)
      +t = {O.T(g, q, s, c, e, wd) : N.Turn}
      +a1 = {Gv.All.give(1n+k, n, a) : S.All}
      join(g, q, s, c, e, wd, d, k, w0, most, a, j, us, B(k, n, a), w, cl, cs, (Some{ds}, ((st, mc), At.leaves(a, cl, 1n+k, n))), T.means(t, a1, 1n+k, Gv.means(t, a, 1n+k, n, m)),
        ((O.kinds(g, q, s, c, e, wd, k, w0, B(k, n, a), j, w, ds, st), (Ho.question(g, k, rs, ls, cl, cs, w, kp, qs), asks(N.Stuck(g, s), two, a1, 1n+k, w, O.asks(N.Stuck(g, s), two, a, k, n, w, Ho.asks(N.Stuck(g, s), a, g, k, rs, ls, cl, cs, w, kp, ak))))), (ep, (h0, Ho.loaded(g, q, s, Me.Bit(c), e, wd, k, rs, ls, cl, cs, w, kp, ld)))),
        Ho.fits(d, g, wd, k, rs, ls, cl, cs, w, kp, O.fits.cs(d, two, wd, bs, cs, tw, fi)), nr, went(g, q, s, c, e, wd, k, most, a, j, us, rs, ls, cl, a1, cs, w, kp, give.once(a, 1n+k, n, on), lo, since(g, q, s, c, e, wd, d, k, w0, most, a, j, us, n, cs, on, si)))
