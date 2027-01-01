# The state "off" behind a jump of the lane 1 + j
# ===============================================
#
# For each jump after which the lane has the same entries. LEMMA off: Off.law of ./lanes_rest_off.bend and the lens of ./lanes_joins_off.bend as one step.
#
#   Jump      what the lane did, for the cells of the state: it wrote its slice and its places in the memory only, and has the space s2 now
#   Bound     what the turn of all lanes gives

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_apart.bend as Ap
import ./lanes_all.bend as Tl
import ./lanes_first_step.bend as Fz
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_real.bend as Rr
import ./lanes_rest_told_only.bend as To
import ./lanes_rest_off.bend as Of
import ./lanes_room_rest.bend as Rr2
import ./lanes_fewer_state.bend as Fs
import ./lanes_next_call.bend as Nc
import ./lanes_helper_far.bend as Hf
import ./lanes_lane_call.bend as Lc
import ./lanes_joins_step.bend as Js
import ./lanes_joins_lane.bend as Jl
import ./lanes_joins_lens.bend as Jn
import ./lanes_joins_off.bend as Jo

def Tasks() -> Data:
  List<&2, S.Task>

def Lanes() -> Data:
  List<&2, S.Lane>

def Jump(+g: N.Prog, +q: Ss.Fix, +ps: H.Spots(), +l: Nat, +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Jl.Stays(g, l, ps, S.Cells{m, shown, notes, ss}, u, w), Ap.Of(ss, l, s)), Gc.And(Js.Shift(g, q, l, ck, s, s2), Gc.And(S.Cells.fine(N.Prog.layout(g), Js.Now(m, shown, notes, ss, l, s2)), Re.Ends.right(l, g, Js.Now(m, shown, notes, ss, l, s2), w))))

def Bound(+g: N.Prog, +r: U32, +wd: Nat, +l: Nat, +w0: Nat, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.Le(wd, 64n), Gc.Le(w0, 64n)), Gc.And(S.Yes(U32.is_lt(r, 2)), Gc.And(Gc.Le(1n+l, 64n), Gc.And(Re.Room(N.Prog.two(g)), Re.Memory.fits(u)))))

# the parts of Bound
def bound.w(+g: N.Prog, +r: U32, +wd: Nat, +l: Nat, +w0: Nat, +u: Mm.Buffers, h: Bound(g, r, wd, l, w0, u)) -> Gc.Le(wd, 64n):
  ((a, _), _) = h
  a

def bound.r(+g: N.Prog, +r: U32, +wd: Nat, +l: Nat, +w0: Nat, +u: Mm.Buffers, h: Bound(g, r, wd, l, w0, u)) -> S.Yes(U32.is_lt(r, 2)):
  (_, (a, _)) = h
  a

def bound.l(+g: N.Prog, +r: U32, +wd: Nat, +l: Nat, +w0: Nat, +u: Mm.Buffers, h: Bound(g, r, wd, l, w0, u)) -> Gc.Le(1n+l, 64n):
  (_, (_, (a, _))) = h
  a

def bound.o(+g: N.Prog, +r: U32, +wd: Nat, +l: Nat, +w0: Nat, +u: Mm.Buffers, h: Bound(g, r, wd, l, w0, u)) -> Re.Room(N.Prog.two(g)):
  (_, (_, (_, (a, _)))) = h
  a

def slice(+g: N.Prog, +q: Ss.Fix, +ps: H.Spots(), +l: Nat, +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, h: Jump(g, q, ps, l, ck, m, shown, notes, ss, s, s2, u, w)) -> Jn.Slice(g, ps, l, S.Cells{m, shown, notes, ss}, ss, s, s2, u, w):
  match h:
    case Tuple{Tuple{a, b}, Tuple{Tuple{c, Tuple{_, d}}, _}}:
      (a, (b, (c, d)))

def over(+g: N.Prog, +l: Nat, +u: Mm.Buffers, +w: Mm.Buffers) -> Re.Echo.over(g, l, Nil{}, Nil{}, u, w):
  Inl{({==}, ({==}, {==}))}

def noted(+t: N.Turn, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, h: Fs.Records.but(t, l, a, cs, bs)) -> N.Noted(N.Numbers(a), N.Cells.notes(cs)):
  match h:
    case Tuple{_, Tuple{Tuple{_, n}, _}}:
      n

def cells(+g: N.Prog, +cs: S.Cells, +bs: Mm.Buffers, h: Fs.Cells.but(g, cs, bs)) -> Gc.And(S.Cells.fine(N.Prog.layout(g), cs), Gc.And(N.Cells.real(N.Prog.layout(g), bs, cs), Gc.And(N.Spaces.order(N.Cells.lanes(cs), N.Prog.layout(g)), N.Spaces.few(N.Cells.lanes(cs))))):
  match h:
    case Tuple{Tuple{f, Tuple{r, _}}, Tuple{o, w}}:
      (f, (r, (o, w)))

# a lane from 1 on has no part in the checkpoint
def shift(+g: N.Prog, +q: Ss.Fix, +j: Nat, +ck: Maybe<&2, Ss.Call>, +c0: Ss.Call, +s: S.Space, +s2: S.Space, h: Js.Shift(g, q, 1n+j, ck, s, s2)) -> Js.Shift(g, q, 1n+j, Some{c0}, s, s2):
  match h:
    case Tuple{a, Tuple{Inl{b}, c}}:
      (a, (Inl{b}, c))
    case Tuple{a, Tuple{Inr{Tuple{b, _}}, c}}:
      (a, (Inr{(b, Inl{{==}})}, c))

# what the state says of the cells
def Known(+g: N.Prog, +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  Gc.And(S.Cells.fine(N.Prog.layout(g), cs), Gc.And(N.Cells.real(N.Prog.layout(g), bs, cs), Gc.And(N.Spaces.order(N.Cells.lanes(cs), N.Prog.layout(g)), N.Spaces.few(N.Cells.lanes(cs)))))

def known(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +a: S.All, +us: Tasks(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, h: N.Others.now.far(i, N.Turn{g, q, s, r, e, w}, o, a, us, cs, bs, p, k, c)) -> Known(g, cs, bs):
  match h:
    case Tuple{Tuple{Tuple{f, Tuple{re, _}}, Tuple{Tuple{od, fw}, _}}, _}:
      (f, (re, (od, fw)))

def whole.size(+u: Mm.Buffers, +w: Mm.Buffers, +e: {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}, h: Hf.Whole(u)) -> Hf.Whole(w):
  match h:
    case Tuple{+q, Tuple{a, +b}}:
      (q, (a, Equal.trans(Maybe<&2, U32>, W.Size(w, 1), W.Size(u, 1), Some{U32.mul(q, 16384)}, e, b)))

# the cells after the jump are in the memory
def real(+g: N.Prog, +q: Ss.Fix, +ps: H.Spots(), +r: U32, +wd: Nat, +l: Nat, +w0: Nat, +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers,
  bd: Bound(g, r, wd, l, w0, u), +wh: Hf.Whole(u), jp: Jump(g, q, ps, l, ck, m, shown, notes, ss, s, s2, u, w), y: Known(g, S.Cells{m, shown, notes, ss}, u)) -> Hf.Held(N.Prog.layout(g), w, Js.Now(m, shown, notes, ss, l, s2)):
  match bd jp y:
    case Tuple{_, Tuple{_, Tuple{+hl, Tuple{+ro, +mf}}}} Tuple{Tuple{Tuple{_, +kp}, +of}, Tuple{+sh, Tuple{+f2, +en}}} Tuple{+f, Tuple{+re, Tuple{+od, +fw}}}:
      (Rr.real.step(g, l, Nil{}, Nil{}, Nil{}, S.Cells{m, shown, notes, ss}, Js.Now(m, shown, notes, ss, l, s2), u, w, Js.step(g, Nil{}, m, shown, notes, ss, l, s, s2, u, w, hl, ro, of, Js.shift.same(g, q, l, ck, s, s2, sh), kp, Unit{}, en, mf, f, f2, od, fw), re),
        whole.size(u, w, Rr.size.keeps(Re.Zones(g, l, S.Cells{m, shown, notes, ss}, Nil{}, Nil{}, Nil{}), u, w, 1, kp, {==}), wh))

def rest.of(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +ps: H.Spots(), +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +ck: Maybe<&2, Ss.Call>, +c0: Ss.Call, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +a: S.All, +p: U32, +k: U32, +c: U32,
  bd: Bound(g, r, wd, 1n+j, w0, u), jp: Jump(g, q, ps, 1n+j, ck, m, shown, notes, ss, s, s2, u, w), on: S.All.once(a), y: Gc.And(S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), Gc.And(N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, ss}), Gc.And(N.Spaces.order(ss, N.Prog.layout(g)), N.Spaces.few(ss)))), +no: N.Noted(N.Numbers(a), notes),
  h: Fs.But.off(nr, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, a, S.Cells{m, shown, notes, ss}, u, p, k, c)) -> Fs.But.off(nr, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, a, Js.Now(m, shown, notes, ss, 1n+j, s2), w, p, k, c):
  match bd jp y:
    case Tuple{Tuple{+hw, +h0}, Tuple{+hr, Tuple{+hl, Tuple{+ro, +mf}}}} Tuple{Tuple{Tuple{_, +kp}, +of}, Tuple{+sh, Tuple{+f2, +en}}} Tuple{+f, Tuple{+re, Tuple{+od, +fw}}}:
      +cs = {S.Cells{m, shown, notes, ss} : S.Cells}
      +c2 = {Js.Now(m, shown, notes, ss, 1n+j, s2) : S.Cells}
      +sz = {Rr.size.keeps(Re.Zones(g, 1n+j, cs, Nil{}, Nil{}, Nil{}), u, w, 1, kp, {==}) : {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}}
      Of.off()(nr)(g)(q)(s0)(r)(e0)(wd)(j)(Nil{})(Nil{})(Nil{})(cs)(c2)(u)(w)(a)(w0)(p)(k)(c)(hw)(h0)(hr)(Js.step(g, Nil{}, m, shown, notes, ss, 1n+j, s, s2, u, w, hl, ro, of, Js.shift.same(g, q, 1n+j, ck, s, s2, sh), kp, Unit{}, en, mf, f, f2, od, fw))(Unit{})(over(g, 1n+j, u, w))((Unit{}, ((Unit{}, Unit{}), (Unit{}, (Unit{}, Unit{})))))(Rr2.ids(a, cs, no))(Rr2.ids(a, c2, no))(To.new(g, Nil{}, cs, u, w, sz, re, Unit{}, Fz.fits.of(u, w, sz, mf)))(
        (Some{c0}, Js.grows.lane(1n+j, g, q, m, shown, notes, ss, s, s2, Some{c0}, of, shift(g, q, j, ck, c0, s, s2, sh), (c0, {==}))))(Js.alone(1n+j, g, r, m, shown, notes, ss, s2, u))(Inl{{==}})(on)(h)

def rest(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +ps: H.Spots(), +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +ck: Maybe<&2, Ss.Call>, +c0: Ss.Call, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +a: S.All, +p: U32, +k: U32, +c: U32,
  bd: Bound(g, r, wd, 1n+j, w0, u), jp: Jump(g, q, ps, 1n+j, ck, m, shown, notes, ss, s, s2, u, w), on: S.All.once(a), h: Fs.But.off(nr, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, a, S.Cells{m, shown, notes, ss}, u, p, k, c)) -> Fs.But.off(nr, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, a, Js.Now(m, shown, notes, ss, 1n+j, s2), w, p, k, c):
  match h:
    case Tuple{+x1, Tuple{x2, Tuple{+x3, x4}}}:
      +cs = {S.Cells{m, shown, notes, ss} : S.Cells}
      rest.of(nr, g, q, ps, s0, r, e0, wd, j, w0, ck, c0, m, shown, notes, ss, s, s2, u, w, a, p, k, c, bd, jp, on, cells(g, cs, u, x1), noted(N.Turn{g, q, s0, r, e0, wd}, 1n+j, a, cs, u, x3), (x1, (x2, (x3, x4))))

# LEMMA
def off(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +ps: H.Spots(), +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +t0: S.Task, +xs: Tasks(), +ys: Tasks(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>,
  +bd: Bound(g, r, wd, 1n+j, w0, u), +jp: Jump(g, q, ps, 1n+j, ck, m, shown, notes, ss, s, s2, u, w), +on: S.All.once(Nc.With(Con{t0, xs}, Nc.Runs(1n+j, own, c, es), ys, sd, ck)), +ow: N.Task.goes.far(None{}, g, e0, S.Said.ids(sd), Js.Now(m, shown, notes, ss, 1n+j, s2), w, Nc.Runs(1n+j, own, e, es)),
  h: Lc.Off.with(i, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, Nc.With(Con{t0, xs}, Nc.Runs(1n+j, own, c, es), ys, sd, ck), u, S.Cells{m, shown, notes, ss})) -> Lc.Off.with(i, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, Nc.With(Con{t0, xs}, Nc.Runs(1n+j, own, e, es), ys, sd, ck), w, Js.Now(m, shown, notes, ss, 1n+j, s2)):
  +a = {Nc.With(Con{t0, xs}, Nc.Runs(1n+j, own, c, es), ys, sd, ck) : S.All}
  Jo.off(i, g, ps, q, s0, r, e0, wd, j, w0, m, shown, notes, ss, s, s2, u, w, t0, Tl.Tasks.at(xs, Nc.Runs(1n+j, own, c, es), ys), xs, ys, sd, ck, own, e, es, bound.w(g, r, wd, 1n+j, w0, u, bd), bound.r(g, r, wd, 1n+j, w0, u, bd), bound.l(g, r, wd, 1n+j, w0, u, bd), bound.o(g, r, wd, 1n+j, w0, u, bd),
    slice(g, q, ps, 1n+j, ck, m, shown, notes, ss, s, s2, u, w, jp), Jo.same(t0, xs, ys, sd, ck, j, own, c, e, es, on), ow, h, +p => +k => +cl => b => rest(i, g, q, ps, s0, r, e0, wd, j, w0, ck, c, m, shown, notes, ss, s, s2, u, w, a, p, k, cl, bd, jp, on, b))
