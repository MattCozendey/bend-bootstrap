# Nothing else comes in the turn
# ==============================
#
# The kind of a turn says that after the operation no lane is to stop and none is to show its calls (Quiet of ./lanes_kinds.bend), for the states of the slice. LEMMA quiet: so it is on the view, for the run of
# ./lanes_pops_turn.bend and ./lanes_joins_turn.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/ks.bend as Ks
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_lane.bend as L
import ./lanes_kinds.bend as Kd
import ./lanes_before.bend as Bf
import ./lanes_turn_last.bend as Tl
import ./lanes_asks_plain.bend as As
import ./lanes_last_jump.bend as Lj
import ./lanes_on_view.bend as V
import ./lanes_joins.bend as Jo
import ./lanes_pops.bend as Po
import ./lanes_return_run.bend as Rr
import ./lanes_pops_turn.bend as Pt
import ./lanes_beside.bend as Bs

def To() -> Ma.Op:
  Ma.Op.goto_one{}

def Got(+e: Sh.Exp, +ps: List<&2, U32>, +u: Mm.Buffers) -> Data:
  {Me.Exp.eval(e, 0, ps, u) == Some{0} : Maybe<&2, U32>}

def Both(+ps: List<&2, U32>, +u: Mm.Buffers) -> Data:
  Gc.And(Got(G.Due(), ps, u), Got(G.Soon(), ps, u))

# the runs of the turn on the view, up to the operation
# -----------------------------------------------------

def Runs(+vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +ys: List<&2, U32>, +ds: List<&2, U32>, +u: Mm.Buffers, +ps: List<&2, U32>) -> Data:
  Gc.And(J.Runs(Ks.Turn.head(), vs, v, xs, v), Gc.And(J.Runs(G.Group.op(To()), xs, v, ys, v), Gc.And(J.Runs(L.Before.code(), ys, v, ds, u), J.Runs(L.Op.code(), ds, u, ps, u))))

def before(+ys: List<&2, U32>, +v: Mm.Buffers, +ds: List<&2, U32>, +u: Mm.Buffers, sp: S.Vars.has(Lj.Start(ys), Ma.Sp(), 1), bef: J.Runs(G.Before(), Lj.Start(ys), v, ds, u)) -> J.Runs(L.Before.code(), ys, v, ds, u):
  Lj.when.yes(G.Safe(), G.Before(), Ma.End(), Lj.Start(ys), v, 1, ds, u, R.bin(Sh.Bin.eq{}, G.V(Ma.Sp()), G.K(1), Lj.Start(ys), v, 1, 1, 1, sp, {==}, {==}), {==}, bef)

def unchanged(+ds: List<&2, U32>, +u: Mm.Buffers, ht: S.Vars.has(ds, G.Taken(), 0), hf: S.Vars.has(ds, G.Fail(), 0)) -> R.Is(Ma.Eq(G.Changed(), G.K(0)), ds, u, 1):
  R.bin(Sh.Bin.eq{}, G.Changed(), G.K(0), ds, u, 0, 0, 1, R.bin(Sh.Bin.or{}, G.V(G.Taken()), G.V(G.Fail()), ds, u, 0, 0, 0, ht, hf, {==}), {==}, {==})

def op(+ds: List<&2, U32>, +u: Mm.Buffers, +ps: List<&2, U32>, ht: S.Vars.has(ds, G.Taken(), 0), hf: S.Vars.has(ds, G.Fail(), 0), hc: S.Vars.has(ds, Ma.Code(), J.Goto()), h: J.Runs(Ma.Op.code(To()), ds, u, ps, u)) -> J.Runs(L.Op.code(), ds, u, ps, u):
  +works = {Sh.Code.if{G.Op.is(To()), Ma.Op.code(To()), Sh.Code.if{Bf.One(), Ma.Op.code(Ma.Op.jump_one{}), Ma.Op.code(Ma.Op.jump_two{}), Ma.End()}, Ma.End()} : Sh.Code}
  Lj.when.yes(Ma.Eq(G.Changed(), G.K(0)), works, Ma.End(), ds, u, 1, ps, u, unchanged(ds, u, ht, hf), {==},
    Lj.when.yes(G.Op.is(To()), Ma.Op.code(To()), Sh.Code.if{Bf.One(), Ma.Op.code(Ma.Op.jump_one{}), Ma.Op.code(Ma.Op.jump_two{}), Ma.End()}, ds, u, 1, ps, u, R.bin(Sh.Bin.eq{}, G.V(Ma.Code()), G.K(J.Goto()), ds, u, J.Goto(), J.Goto(), 1, hc, {==}, {==}), {==}, h))

# The same on the slice
# ---------------------

def Asks(+n: U32, +z: Me.St) -> Data:
  Gc.And({Kd.Due(n, z) == False{} : Bool}, {Kd.Soon(n, z) == False{} : Bool})

# the state after the operation, from the one after Before
def Op.of(+n: U32, +b: Me.St) -> Me.St:
  L.From(L.Does(L.Op.code(), n, b), b)

def at.end(+n: U32, +ps: List<&2, U32>, +u: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +l: Tl.Long(Me.St{ps, bs}), +hw: S.Vars.has(ps, G.Vars(), w), +hg: S.Vars.has(ps, G.Goes(), 1), +ht: S.Vars.has(ps, G.Taken(), 0), +hf: S.Vars.has(ps, G.Fail(), 0), s: V.Sees(ps, u, bs, start, size), q: Asks(n, Me.St{ps, bs})) -> Both(ps, u):
  match q:
    case Tuple{a, b}:
      +on = {V.said(Tl.On(), n, ps, u, bs, start, size, 1, l, {==}, s, R.bin(Sh.Bin.and{}, Ma.Ne(G.V(G.Goes()), G.K(0)), Ma.Eq(G.Changed(), G.K(0)), ps, u, 1, 1, 1, R.bin(Sh.Bin.ne{}, G.V(G.Goes()), G.K(0), ps, u, 1, 0, 1, hg, {==}, {==}), unchanged(ps, u, ht, hf), {==})) : {L.Is(Tl.On(), n, Me.St{ps, bs}) == True{} : Bool}}
      (As.due(n, Me.St{ps, bs}, u, w, l, hw, on, a), As.soon(n, Me.St{ps, bs}, u, w, l, hw, on, b))

def after.op(+n: U32, +ds: List<&2, U32>, +ps: List<&2, U32>, +u: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +l: {List.length(&2, U32, ps) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +hw: S.Vars.has(ps, G.Vars(), w), +hg: S.Vars.has(ps, G.Goes(), 1), +ht: S.Vars.has(ps, G.Taken(), 0), +hf: S.Vars.has(ps, G.Fail(), 0),
  q: Asks(n, Op.of(n, Me.St{ds, bs})), e: V.Ended(L.Op.code(), n, ds, bs, ps, u, start, size)) -> Both(ps, u):
  match e:
    case Tuple{+cs, Tuple{+a, +s}}:
      at.end(n, ps, u, cs, start, size, w, l, hw, hg, ht, hf, s, (%V.from(L.Op.code(), n, Me.St{ds, bs}, Me.St{ps, cs}, Me.St{ds, bs}, a) : Asks(n, _); q))

def after.before(+n: U32, +ys: List<&2, U32>, +ds: List<&2, U32>, +ps: List<&2, U32>, +u: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +l: {List.length(&2, U32, ps) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +hw: S.Vars.has(ps, G.Vars(), w), +hg: S.Vars.has(ps, G.Goes(), 1), +ht: S.Vars.has(ps, G.Taken(), 0), +hf: S.Vars.has(ps, G.Fail(), 0),
  run: J.Runs(L.Op.code(), ds, u, ps, u), q: Asks(n, Op.of(n, Kd.Before(n, Me.St{ys, bs}))), e: V.Ended(L.Before.code(), n, ys, bs, ds, u, start, size)) -> Both(ps, u):
  match e:
    case Tuple{+cs, Tuple{+a, +s}}:
      after.op(n, ds, ps, u, cs, start, size, w, l, hw, hg, ht, hf, (%V.from(L.Before.code(), n, Me.St{ys, bs}, Me.St{ds, cs}, Me.St{ys, bs}, a) : Asks(n, Op.of(n, _)); q), V.does(L.Op.code(), n, ds, u, cs, ps, u, start, size, {==}, s, run))

def after.mark(+n: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +v: Mm.Buffers, +ds: List<&2, U32>, +ps: List<&2, U32>, +u: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +l: {List.length(&2, U32, ps) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +hw: S.Vars.has(ps, G.Vars(), w), +hg: S.Vars.has(ps, G.Goes(), 1), +ht: S.Vars.has(ps, G.Taken(), 0), +hf: S.Vars.has(ps, G.Fail(), 0),
  r1: J.Runs(L.Before.code(), ys, v, ds, u), run: J.Runs(L.Op.code(), ds, u, ps, u), q: Asks(n, Op.of(n, Kd.Before(n, Kd.Op(To(), n, Me.St{xs, bs})))), e: V.Ended(G.Group.op(To()), n, xs, bs, ys, v, start, size)) -> Both(ps, u):
  match e:
    case Tuple{+cs, Tuple{+a, +s}}:
      after.before(n, ys, ds, ps, u, cs, start, size, w, l, hw, hg, ht, hf, run, (%V.from(G.Group.op(To()), n, Me.St{xs, bs}, Me.St{ys, cs}, Me.St{xs, bs}, a) : Asks(n, Op.of(n, Kd.Before(n, _))); q), V.does(L.Before.code(), n, ys, v, cs, ds, u, start, size, {==}, s, r1))

def after.head(+n: U32, +vs: List<&2, U32>, +xs: List<&2, U32>, +ys: List<&2, U32>, +v: Mm.Buffers, +ds: List<&2, U32>, +ps: List<&2, U32>, +u: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +l: {List.length(&2, U32, ps) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +hw: S.Vars.has(ps, G.Vars(), w), +hg: S.Vars.has(ps, G.Goes(), 1), +ht: S.Vars.has(ps, G.Taken(), 0), +hf: S.Vars.has(ps, G.Fail(), 0),
  r0: J.Runs(G.Group.op(To()), xs, v, ys, v), r1: J.Runs(L.Before.code(), ys, v, ds, u), run: J.Runs(L.Op.code(), ds, u, ps, u), q: Asks(n, Op.of(n, Kd.Before(n, Kd.Op(To(), n, Kd.Fetched(n, Me.St{vs, bs}))))), e: V.Ended(L.Fetch.code(), n, vs, bs, xs, v, start, size)) -> Both(ps, u):
  match e:
    case Tuple{+cs, Tuple{+a, +s}}:
      after.mark(n, xs, ys, v, ds, ps, u, cs, start, size, w, l, hw, hg, ht, hf, r1, run, (%V.from(L.Fetch.code(), n, Me.St{vs, bs}, Me.St{xs, cs}, Me.St{vs, bs}, a) : Asks(n, Op.of(n, Kd.Before(n, Kd.Op(To(), n, _)))); q), V.does(G.Group.op(To()), n, xs, v, cs, ys, v, start, size, {==}, s, r0))

# what the kind says, with y: after the mark
def Said(+n: U32, +y: Me.St) -> Data:
  Kd.Quiet(n, Kd.Keys(n, y), Kd.Before(n, y), Kd.Done(n, y))

# LEMMA
def quiet(+n: U32, +vs: List<&2, U32>, +xs: List<&2, U32>, +ys: List<&2, U32>, +v: Mm.Buffers, +ds: List<&2, U32>, +ps: List<&2, U32>, +u: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +l: {List.length(&2, U32, ps) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +hw: S.Vars.has(ps, G.Vars(), w), +hg: S.Vars.has(ps, G.Goes(), 1), +ht: S.Vars.has(ps, G.Taken(), 0), +hf: S.Vars.has(ps, G.Fail(), 0),
  s: V.Sees(vs, v, bs, start, size), r: Runs(vs, v, xs, ys, ds, u, ps), q: Said(n, Kd.Op(To(), n, Kd.Fetched(n, Me.St{vs, bs})))) -> Both(ps, u):
  match r q:
    case Tuple{r0, Tuple{r1, Tuple{r2, r3}}} Tuple{a, Tuple{b, _}}:
      after.head(n, vs, xs, ys, v, ds, ps, u, bs, start, size, w, l, hw, hg, ht, hf, r1, r2, r3, (a, b), V.does(L.Fetch.code(), n, vs, v, bs, xs, v, start, size, {==}, s, r0))

# In the turn
# -----------

# all that Before and Back set, for each kind of turn that gives a value to a frame
def Set.vars() -> List<&2, U32>:
  List.append(&2, U32, Jo.Known(), [G.Ent(), G.Again(), G.Join()])

def with(+n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +q: U32, +k: U32, +p: U32, +e: U32, +alt: U32, +fp: U32, +g: U32, +ds: List<&2, U32>, +u: Mm.Buffers,
  +l: Pt.Long(vs), +hw: S.Vars.has(vs, G.Vars(), w), hd: Pt.Reads(vs, v, xs, xl, p, e, alt, fp, g), re: Jo.Returns(xs, v, xl, xh, yl, yh, q, k), +mk: J.Runs(G.Group.op(To()), xs, v, Pt.On(xs, g), v), +s: V.Sees(vs, v, bs, start, size), +said: Said(n, Kd.Op(To(), n, Kd.Fetched(n, Me.St{vs, bs}))),
  +jd: J.Sets(Pt.On(xs, g), ds, Set.vars()), +go: S.Vars.has(ds, G.Goes(), 1), +tk: S.Vars.has(ds, G.Taken(), 0), +bef: J.Runs(G.Before(), Lj.Start(Pt.On(xs, g)), v, ds, u), +rd: {Me.Read(u, 3, xl) == Me.Read(v, 3, xl) : Maybe<&2, U32>}) -> Both(Le.Puts(Rr.New(xl, yl, yh, e, alt, fp), ds), u):
  match hd re:
    case Tuple{Tuple{+head, +jx}, Tuple{_, Tuple{+rp, Tuple{+x1, Tuple{+x2, Tuple{+x3, +x4}}}}}} Tuple{Tuple{+a1, Tuple{+a2, Tuple{_, Tuple{+a4, +a5}}}}, Tuple{Tuple{_, Tuple{_, Tuple{+sp, +fl}}}, _}}:
      +y0 = {Pt.On(xs, g) : List<&2, U32>}
      +rv = {T.room(vs, l) : Le.Room(vs)}
      +lx = {Jo.long.sets(vs, xs, Pt.Head.vars(), l, jx) : Pt.Long(xs)}
      +rx = {T.room(xs, lx) : Le.Room(xs)}
      +ly = {Jo.long.sets(xs, y0, [G.Goes()], lx, Pt.on(xs, g)) : Pt.Long(y0)}
      +ry = {T.room(y0, ly) : Le.Room(y0)}
      +ld = {Jo.long.sets(y0, ds, Set.vars(), ly, jd) : Pt.Long(ds)}
      +rd2 = {T.room(ds, ld) : Le.Room(ds)}
      +js = {List.append(&2, U32, [G.Goes()], Set.vars()) : List<&2, U32>}
      +j = {T.sets.then(xs, y0, ds, [G.Goes()], Set.vars(), Pt.on(xs, g), jd) : J.Sets(xs, ds, js)}
      +asks = {(T.sets.stay(xs, ds, js, Ma.XL(), xl, rx, {==}, j, a2), (T.sets.stay(xs, ds, js, Ma.YL(), yl, rx, {==}, j, a4), (T.sets.stay(xs, ds, js, Ma.YHi(), yh, rx, {==}, j, a5), (T.sets.stay(xs, ds, js, Ma.PD(), p, rx, {==}, j, x1), (T.sets.stay(xs, ds, js, Ma.PE(), e, rx, {==}, j, x2), (T.sets.stay(xs, ds, js, Ma.Alt(), alt, rx, {==}, j, x3), (T.sets.stay(xs, ds, js, Ma.Fp(), fp, rx, {==}, j, x4), Unit{}))))))) : Rr.Asks(ds, xl, yl, yh, p, e, alt, fp)}
      +nw = {Rr.New(xl, yl, yh, e, alt, fp) : Le.Sets()}
      +ps = {Le.Puts(nw, ds) : List<&2, U32>}
      +jn = {(nw, ({==}, ({==}, {==}))) : J.Sets(ds, ps, Po.Goto.vars())}
      +self = {Le.selfs(Rr.Us(xl, yl, yh, p, e, alt, fp), ds, asks) : {Le.Puts(Rr.Us(xl, yl, yh, p, e, alt, fp), ds) == ds : List<&2, U32>}}
      +run = {(%self : J.Runs(Ma.Op.code(Ma.Op.goto_one{}), _, u, Le.Puts(nw, _), u); Rr.run(ds, u, xl, yl, yh, p, e, alt, fp, rd2, Equal.trans(Maybe<&2, U32>, Me.Read(u, 3, xl), Me.Read(v, 3, xl), Some{p}, rd, rp))) : J.Runs(Ma.Op.code(Ma.Op.goto_one{}), ds, u, ps, u)}
      +fd = {T.sets.stay(xs, ds, js, G.Fail(), 0, rx, {==}, j, fl) : S.Vars.has(ds, G.Fail(), 0)}
      +sy = {T.sets.stay(xs, y0, [G.Goes()], Ma.Sp(), 1, rx, {==}, Pt.on(xs, g), sp) : S.Vars.has(y0, Ma.Sp(), 1)}
      quiet(n, vs, xs, y0, v, ds, ps, u, bs, start, size, w, Jo.long.sets(ds, ps, Po.Goto.vars(), ld, jn), T.sets.stay(ds, ps, Po.Goto.vars(), G.Vars(), w, rd2, {==}, jn, T.sets.stay(xs, ds, js, G.Vars(), w, rx, {==}, j, T.sets.stay(vs, xs, Pt.Head.vars(), G.Vars(), w, rv, {==}, jx, hw))),
        T.sets.stay(ds, ps, Po.Goto.vars(), G.Goes(), 1, rd2, {==}, jn, go), T.sets.stay(ds, ps, Po.Goto.vars(), G.Taken(), 0, rd2, {==}, jn, tk), T.sets.stay(ds, ps, Po.Goto.vars(), G.Fail(), 0, rd2, {==}, jn, fd), s,
        (head, (mk, (before(y0, v, ds, u, T.sets.stay(y0, Lj.Start(y0), Jo.Begun(), Ma.Sp(), 1, ry, {==}, Jo.start(y0), sy), bef), op(ds, u, ps, tk, fd, T.sets.stay(xs, ds, js, Ma.Code(), J.Goto(), rx, {==}, j, a1), run)))), said)

# LEMMA
def turn(+n: U32, +js: List<&2, U32>, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +q: U32, +k: U32, +p: U32, +e: U32, +alt: U32, +fp: U32, +g: U32, +in: Le.Yes(Le.Among(js, Set.vars())),
  +l: Pt.Long(vs), +hw: S.Vars.has(vs, G.Vars(), w), +hd: Pt.Reads(vs, v, xs, xl, p, e, alt, fp, g), +re: Jo.Returns(xs, v, xl, xh, yl, yh, q, k), +mk: J.Runs(G.Group.op(To()), xs, v, Pt.On(xs, g), v), +s: V.Sees(vs, v, bs, start, size), +said: Said(n, Kd.Op(To(), n, Kd.Fetched(n, Me.St{vs, bs})))) -> Pt.Quiet(js, Pt.On(xs, g), v, xl, yl, yh, e, alt, fp):
  +ds => +u => +j0 => +go => +tk => +bef => +rd => with(n, vs, v, xs, bs, start, size, w, xl, xh, yl, yh, q, k, p, e, alt, fp, g, ds, u, l, hw, hd, re, mk, s, said, Bs.sets.wide(Pt.On(xs, g), ds, js, Set.vars(), in, j0), go, tk, bef, rd)
