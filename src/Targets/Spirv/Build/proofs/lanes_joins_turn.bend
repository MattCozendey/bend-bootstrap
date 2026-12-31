# The whole turn of the kind joins
# ================================
#
# As ./lanes_pops_turn.bend, for a value that comes to the frame of an offer that another lane has. LEMMA turn: the lane tracks the same task, and is in the frame of its last entry, on the way to the call beside. It writes no
# word of the cells.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../../shared/word.bend as Wo
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_now.bend as Nw
import ./lanes_jumps.bend as J
import ./lanes_jumps_proof.bend as Jp
import ./lanes_steps.bend as T
import ./lanes_last_jump.bend as Lj
import ./lanes_turn_marked.bend as Tm
import ./lanes_control.bend as Co
import ./lanes_joins.bend as Jo
import ./lanes_pops.bend as Po
import ./lanes_return_run.bend as Rr
import ./lanes_turn_end.bend as Te
import ./lanes_given.bend as Gi
import ./lanes_beside.bend as Bs

import ./lanes_note_run.bend as Nr
import ./lanes_pops_turn.bend as Pt

# the operation, and the end of Jumps
def Done.vars() -> List<&2, U32>:
  List.append(&2, U32, Po.Goto.vars(), [G.Goes()])

def zero(+ps: List<&2, U32>) -> J.Sets(ps, Me.With(U32, ps, G.Goes(), 0, 0), [G.Goes()]):
  ([Le.Known{G.Goes(), 0}], ({==}, ({==}, {==})))

def none(+v: Mm.Buffers) -> J.Writes(v, v, Nil{}, Nil{}):
  (Nil{}, ({==}, (Unit{}, Unit{})))

# after the operation no lane is to stop and none is to show its calls. ds: any variables after Before
def Quiet(+ys: List<&2, U32>, +v: Mm.Buffers, +xl: U32, +yl: U32, +yh: U32, +e: U32, +alt: U32, +fp: U32) -> Type:
  @+ds: List<&2, U32> -> J.Sets(ys, ds, Jo.Joined.vars()) -> S.Vars.has(ds, G.Join(), 1) -> Gc.And(R.Is(G.Due(), Le.Puts(Rr.New(xl, yl, yh, e, alt, fp), ds), v, 0), R.Is(G.Soon(), Le.Puts(Rr.New(xl, yl, yh, e, alt, fp), ds), v, 0))

def join.is(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +ds: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, +s: S.Space, t: J.Tracks(own, es, ns, False{}, True{}, ds, v, n, ms, two, cs, s)) -> S.Vars.has(ds, G.Join(), 1):
  match cs t:
    case S.Cells{_, _, _, _} Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, h}}}}, _}}:
      h

def goes(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +q: U32, +p: U32, +e: U32, +alt: U32, +fp: U32, +k: U32, +g: U32, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space,
  +l: Pt.Long(vs), +hd: Pt.Reads(vs, v, xs, xl, p, e, alt, fp, g), +mark: Gt.Runs(G.Group.op(Ma.Op.goto_one{}), J.Goto(), J.Goto(), xs, v, Pt.On(xs, g), v), +re: Jo.Returns(xs, v, xl, xh, yl, yh, q, k), +again: S.Vars.has(vs, G.Again(), 0), +sl: Pt.Slot(v, two, alt, e), +h8: Gc.Le(J.Offered(own, es), 8n), quiet: Quiet(Pt.On(xs, g), v, xl, yl, yh, e, alt, fp),
  h: Jo.Joined(own, es, ns, Pt.On(xs, g), v, n, ms, two, cs, s)) -> Pt.Closed(own, es, ns, True{}, vs, v, Nil{}, xl, e, alt, fp, n, ms, two, cs, s):
  match hd re h:
    case Tuple{Tuple{+head, +jx}, Tuple{Tuple{+hm, +gn}, Tuple{+rd, Tuple{+x1, Tuple{+x2, Tuple{+x3, +x4}}}}}} Tuple{Tuple{+a1, Tuple{+a2, Tuple{_, Tuple{+a4, +a5}}}}, Tuple{Tuple{_, Tuple{+b2, _}}, _}} Tuple{+ds, Tuple{+jd, Tuple{+go, Tuple{_, Tuple{_, Tuple{+t, next}}}}}}:
      +y0 = {Pt.On(xs, g) : List<&2, U32>}
      +rv = {T.room(vs, l) : Le.Room(vs)}
      +lx = {Jo.long.sets(vs, xs, Pt.Head.vars(), l, jx) : Pt.Long(xs)}
      +rx = {T.room(xs, lx) : Le.Room(xs)}
      +ly = {Jo.long.sets(xs, y0, [G.Goes()], lx, Pt.on(xs, g)) : Pt.Long(y0)}
      +ry = {T.room(y0, ly) : Le.Room(y0)}
      +ld = {Jo.long.sets(y0, ds, Jo.Joined.vars(), ly, jd) : Pt.Long(ds)}
      +rd2 = {T.room(ds, ld) : Le.Room(ds)}
      +js = {List.append(&2, U32, [G.Goes()], Jo.Joined.vars()) : List<&2, U32>}
      +j = {T.sets.then(xs, y0, ds, [G.Goes()], Jo.Joined.vars(), Pt.on(xs, g), jd) : J.Sets(xs, ds, js)}
      +asks = {(T.sets.stay(xs, ds, js, Ma.XL(), xl, rx, {==}, j, a2), (T.sets.stay(xs, ds, js, Ma.YL(), yl, rx, {==}, j, a4), (T.sets.stay(xs, ds, js, Ma.YHi(), yh, rx, {==}, j, a5), (T.sets.stay(xs, ds, js, Ma.PD(), p, rx, {==}, j, x1), (T.sets.stay(xs, ds, js, Ma.PE(), e, rx, {==}, j, x2), (T.sets.stay(xs, ds, js, Ma.Alt(), alt, rx, {==}, j, x3), (T.sets.stay(xs, ds, js, Ma.Fp(), fp, rx, {==}, j, x4), Unit{}))))))) : Rr.Asks(ds, xl, yl, yh, p, e, alt, fp)}
      +nw = {Rr.New(xl, yl, yh, e, alt, fp) : Le.Sets()}
      +ps = {Le.Puts(nw, ds) : List<&2, U32>}
      +jn = {(nw, ({==}, ({==}, {==}))) : J.Sets(ds, ps, Po.Goto.vars())}
      +lp = {Jo.long.sets(ds, ps, Po.Goto.vars(), ld, jn) : Pt.Long(ps)}
      +zs = {Me.With(U32, ps, G.Goes(), 0, 0) : List<&2, U32>}
      +je = {T.sets.then(ds, ps, zs, Po.Goto.vars(), [G.Goes()], jn, zero(ps)) : J.Sets(ds, zs, Done.vars())}
      +jz = {T.sets.then(y0, ds, zs, Jo.Joined.vars(), Done.vars(), jd, je) : J.Sets(y0, zs, List.append(&2, U32, Jo.Joined.vars(), Done.vars()))}
      +ay = {T.sets.stay(vs, y0, Pt.Begin.vars(), G.Again(), 0, rv, {==}, T.sets.then(vs, xs, y0, Pt.Head.vars(), [G.Goes()], jx, Pt.on(xs, g)), again) : S.Vars.has(y0, G.Again(), 0)}
      +mv = {Rr.goes(ds, v, xl, yl, yh, p, e, alt, fp, rd2, asks, rd, go, quiet(ds)(jd)(join.is(own, es, ns, ds, v, n, ms, two, cs, s, t))) : Po.Goes(ds, v, ps)}
      +run = {Lj.pair(G.Jumps(), G.Top.late(), y0, v, zs, v, zs, v, next(ps)(v)(K.p2.snd(J.Sets(ds, ps, Po.Goto.vars()), Jo.Moves(ds, v, ps, v), mv)), Nr.late.no(zs, v, T.sets.stay(y0, zs, List.append(&2, U32, Jo.Joined.vars(), Done.vars()), G.Again(), 0, ry, {==}, jz, ay))) : J.Runs(G.Seq(G.Jumps(), G.Top.late()), y0, v, zs, v)}
      Pt.close(own, es, ns, True{}, vs, v, xs, ps, xl, yl, yh, p, e, alt, fp, k, g, n, ms, two, cs, s, zs, v, Nil{}, l, hd, mark, a1, T.sets.stay(xs, y0, [G.Goes()], Ma.Left(), k, rx, {==}, Pt.on(xs, g), b2), ay, Pt.ne(g, gn), sl, lp,
        (Le.knows(nw, ds, Ma.Many.var(), 1, rd2, {==}, {==}), (Le.knows(nw, ds, Ma.PD(), e, rd2, {==}, {==}), (Le.knows(nw, ds, Ma.Fp(), alt, rd2, {==}, {==}), (Le.knows(nw, ds, Ma.Alt(), fp, rd2, {==}, {==}), (Le.knows(nw, ds, Ma.To(), alt, rd2, {==}, {==}), (Le.knows(nw, ds, Ma.Next(), U32.add(xl, 1), rd2, {==}, {==}), (Le.knows(nw, ds, Ma.RH(), yh, rd2, {==}, {==}), (Le.knows(nw, ds, Ma.RL(), yl, rd2, {==}, {==}), Unit{})))))))), h8, run,
        Jo.tracks(own, es, ns, False{}, True{}, ds, zs, Done.vars(), v, n, ms, two, cs, s, rd2, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))), je, t), Bs.sets.wide(y0, zs, List.append(&2, U32, Jo.Joined.vars(), Done.vars()), Pt.Middle.vars(), {==}, jz), Bs.sets.wide(ps, zs, [G.Goes()], Po.Behind.vars(), {==}, zero(ps)), none(v))

# LEMMA
def turn(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +f: Fl.Frame, +fs: S.Frames(), +xl: U32, +xh: U32, +yl: U32, +yh: U32, +q: U32, +p: U32, +e: U32, +alt: U32, +fp: U32, +k: U32, +g: U32, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space,
  +l: Pt.Long(vs), +t: J.Tracks(own, es, ns, False{}, False{}, vs, v, n, ms, two, cs, s), +a: J.Last.is(vs, 1, yl), +again: S.Vars.has(vs, G.Again(), 0), +h8: Gc.Le(J.Offered(own, es), 8n), +hd: Pt.Reads(vs, v, xs, xl, p, e, alt, fp, g), +re: Jo.Returns(xs, v, xl, xh, yl, yh, q, k), +sl: Pt.Slot(v, two, alt, e), quiet: Quiet(Pt.On(xs, g), v, xl, yl, yh, e, alt, fp)) ->
  Pt.Closed(own, es, ns, True{}, vs, v, Nil{}, xl, e, alt, fp, n, ms, two, cs, s):
  +jx = {K.p2.snd(J.Runs(Ks.Turn.head(), vs, v, xs, v), J.Sets(vs, xs, Pt.Head.vars()), Pt.head.of(vs, v, xs, xl, p, e, alt, fp, g, hd)) : J.Sets(vs, xs, Pt.Head.vars())}
  +rv = {T.room(vs, l) : Le.Room(vs)}
  +lx = {Jo.long.sets(vs, xs, Pt.Head.vars(), l, jx) : Pt.Long(xs)}
  +rx = {T.room(xs, lx) : Le.Room(xs)}
  +y0 = {Pt.On(xs, g) : List<&2, U32>}
  +jy = {T.sets.then(vs, xs, y0, Pt.Head.vars(), [G.Goes()], jx, Pt.on(xs, g)) : J.Sets(vs, y0, Pt.Begin.vars())}
  goes(own, es, ns, vs, v, xs, xl, xh, yl, yh, q, p, e, alt, fp, k, g, n, ms, two, cs, s, l, hd, Pt.mark(vs, v, xs, xl, xh, yl, yh, q, k, p, e, alt, fp, g, rx, hd, re), re, again, sl, h8, quiet,
    Jo.joins(own, es, ns, y0, v, n, ms, two, cs, s, f, fs, xl, xh, yl, yh, q, k, Jo.long.sets(vs, y0, Pt.Begin.vars(), l, jy), Jo.tracks(own, es, ns, False{}, False{}, vs, y0, Pt.Begin.vars(), v, n, ms, two, cs, s, rv, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))), jy, t),
      (T.sets.stay(vs, y0, Pt.Begin.vars(), G.Phase(), 1, rv, {==}, jy, K.p2.fst(S.Vars.has(vs, G.Phase(), 1), S.Vars.has(vs, G.Watch(), yl), a)), T.sets.stay(vs, y0, Pt.Begin.vars(), G.Watch(), yl, rv, {==}, jy, K.p2.snd(S.Vars.has(vs, G.Phase(), 1), S.Vars.has(vs, G.Watch(), yl), a))), Pt.returns(xs, v, g, xl, xh, yl, yh, q, k, rx, re)))
