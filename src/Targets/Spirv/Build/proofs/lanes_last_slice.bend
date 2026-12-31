# The last jump on the slice of its lane
# ======================================
#
# LEMMA pass: when the kind of the turn is last (L.Deed.of of ./lanes_lane.bend), the lane does the turn of ./lanes_last_turn.bend in one pass on its slice, and what it sees of the slice then is the end of that turn.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Link/proofs/rel.bend as Lr
import ./lanes_words.bend as Lw
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_lane.bend as L
import ./lanes_kinds.bend as Kd
import ./lanes_joins.bend as Jo
import ./lanes_last_jump.bend as Lj
import ./lanes_on_view.bend as V
import ./lanes_value_deed.bend as Vd
import ./lanes_pops_turn.bend as Pt
import ./lanes_pops_quiet.bend as Qu
import ./lanes_bottom.bend as Bo
import ./lanes_goto.bend as Go
import ./lanes_last_run.bend as La
import ./lanes_last_turn.bend as Lt
import ./lanes_last_met.bend as Lm

def Has(+vs: List<&2, U32>, +i: U32, +a: U32) -> Data:
  S.Vars.has(vs, i, a)

# Nothing else comes in the turn
# ------------------------------

# ys: with the mark. ds: after Before, ps: after the operation
def quiet.at(+n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +g: U32, +ds: List<&2, U32>, +u: Mm.Buffers, +ps: List<&2, U32>, +l: Pt.Long(vs), +hw: Has(vs, G.Vars(), w), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +jx: J.Sets(vs, xs, Pt.Head.vars()),
  +mk: J.Runs(G.Group.op(Vd.To()), xs, v, Pt.On(xs, g), v), +hc: Has(xs, Ma.Code(), J.Goto()), +sp: Has(xs, Ma.Sp(), 1), +fl: Has(xs, G.Fail(), 0), s: V.Sees(vs, v, bs, start, size), said: Qu.Said(n, Kd.Op(Vd.To(), n, Kd.Fetched(n, Me.St{vs, bs}))),
  +jd: J.Sets(Lj.Start(Pt.On(xs, g)), ds, Bo.Bottom.vars()), +jp: J.Sets(ds, ps, Go.Goto.vars()), +bef: J.Runs(G.Before(), Lj.Start(Pt.On(xs, g)), v, ds, u), +op: J.Runs(Ma.Op.code(Vd.To()), ds, u, ps, u), +go: Has(ps, G.Goes(), 1)) -> Qu.Both(ps, u):
  +y0 = {Pt.On(xs, g) : List<&2, U32>}
  +y1 = {Lj.Start(y0) : List<&2, U32>}
  +rv = {T.room(vs, l) : Le.Room(vs)}
  +lx = {Jo.long.sets(vs, xs, Pt.Head.vars(), l, jx) : Pt.Long(xs)}
  +rx = {T.room(xs, lx) : Le.Room(xs)}
  +ly = {Jo.long.sets(xs, y0, [G.Goes()], lx, Pt.on(xs, g)) : Pt.Long(y0)}
  +ry = {T.room(y0, ly) : Le.Room(y0)}
  +l1 = {La.slen(y0, ly) : Pt.Long(y1)}
  +r1 = {T.room(y1, l1) : Le.Room(y1)}
  +ld = {Jo.long.sets(y1, ds, Bo.Bottom.vars(), l1, jd) : Pt.Long(ds)}
  +rd = {T.room(ds, ld) : Le.Room(ds)}
  +hv = Bo.Bottom.vars()
  +ov = Go.Goto.vars()
  +go1 = {[G.Goes()] : List<&2, U32>}
  +sy = {T.sets.stay(xs, y0, go1, Ma.Sp(), 1, rx, {==}, Pt.on(xs, g), sp) : Has(y0, Ma.Sp(), 1)}
  +wy = {T.sets.stay(xs, y0, go1, G.Vars(), w, rx, {==}, Pt.on(xs, g), T.sets.stay(vs, xs, Pt.Head.vars(), G.Vars(), w, rv, {==}, jx, hw)) : Has(y0, G.Vars(), w)}
  +fy = {T.sets.stay(xs, y0, go1, G.Fail(), 0, rx, {==}, Pt.on(xs, g), fl) : Has(y0, G.Fail(), 0)}
  +cy = {T.sets.stay(xs, y0, go1, Ma.Code(), J.Goto(), rx, {==}, Pt.on(xs, g), hc) : Has(y0, Ma.Code(), J.Goto())}
  +td = {T.sets.stay(y1, ds, hv, G.Taken(), 0, r1, {==}, jd, La.start.taken(y0, ry)) : Has(ds, G.Taken(), 0)}
  +fd = {T.sets.stay(y1, ds, hv, G.Fail(), 0, r1, {==}, jd, La.start(y0, G.Fail(), 0, {==}, {==}, fy)) : Has(ds, G.Fail(), 0)}
  +cd = {T.sets.stay(y1, ds, hv, Ma.Code(), J.Goto(), r1, {==}, jd, La.start(y0, Ma.Code(), J.Goto(), {==}, {==}, cy)) : Has(ds, Ma.Code(), J.Goto())}
  +wd = {T.sets.stay(y1, ds, hv, G.Vars(), w, r1, {==}, jd, La.start(y0, G.Vars(), w, {==}, {==}, wy)) : Has(ds, G.Vars(), w)}
  Qu.quiet(n, vs, xs, y0, v, ds, ps, u, bs, start, size, w, Jo.long.sets(ds, ps, ov, ld, jp), T.sets.stay(ds, ps, ov, G.Vars(), w, rd, {==}, jp, wd), go, T.sets.stay(ds, ps, ov, G.Taken(), 0, rd, {==}, jp, td), T.sets.stay(ds, ps, ov, G.Fail(), 0, rd, {==}, jp, fd), s,
    (head, (mk, (Qu.before(y0, v, ds, u, T.sets.stay(y0, y1, Jo.Begun(), Ma.Sp(), 1, ry, {==}, Jo.start(y0), sy), bef), Qu.op(ds, u, ps, td, fd, cd, op)))), said)

def quiet(+n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +g: U32, +l: Pt.Long(vs), +hw: Has(vs, G.Vars(), w), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +jx: J.Sets(vs, xs, Pt.Head.vars()),
  +mk: J.Runs(G.Group.op(Vd.To()), xs, v, Pt.On(xs, g), v), +hc: Has(xs, Ma.Code(), J.Goto()), +sp: Has(xs, Ma.Sp(), 1), +fl: Has(xs, G.Fail(), 0), +s: V.Sees(vs, v, bs, start, size), +said: Qu.Said(n, Kd.Op(Vd.To(), n, Kd.Fetched(n, Me.St{vs, bs})))) -> La.Quiet(Pt.On(xs, g), v):
  +ds => +u => +ps => jd => jp => bef => op => go => quiet.at(n, vs, v, xs, bs, start, size, w, g, ds, u, ps, l, hw, head, jx, mk, hc, sp, fl, s, said, jd, jp, bef, op, go)

# The pass
# --------

# what the lane sees of its slice and its variables before the turn. xs: after the head of the turn; p: the words that the function takes; m: the mode, q: the late value, k: the turns left
def Before(+vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +two: Nat, +w: U32, +p: U32, +e: U32, +alt: U32, +fp: U32, +m: U32, +q: U32, +k: U32) -> Data:
  Gc.And(Gc.And(J.Runs(Ks.Turn.head(), vs, v, xs, v), J.Sets(vs, xs, Pt.Head.vars())),
    Gc.And(Gc.And({Me.Read(v, 3, T.D(xs, Ma.XL())) == Some{p} : Maybe<&2, U32>}, Gc.And(Has(xs, Ma.PD(), p), Gc.And(Has(xs, Ma.PE(), e), Gc.And(Has(xs, Ma.Alt(), alt), Has(xs, Ma.Fp(), fp))))),
      Gc.And(Gc.And(Has(vs, G.Vars(), w), Gc.And(Has(vs, G.Fail(), 0), Gc.And(Has(vs, G.Again(), 0), Has(vs, G.Stage(), 0)))),
        Gc.And(Gc.And(Has(vs, G.Late.var(), q), Gc.And(Has(vs, Ma.Left(), k), Gc.And({J.Jump.learns(q, k) == False{} : Bool}, {U32.and(q, 1) == 0 : U32}))),
          Gc.And(Gc.And(Has(vs, G.Mode(), m), S.Link.is(v, two, G.At.mode(), m)), Gc.And(S.Link.is(v, two, G.At.ground(), 0), Pt.Slot(v, two, alt, e)))))))

# one pass, and the end of it on the slice
def Passed(+n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +xl: U32, +m: U32, +e: U32, +alt: U32, +fp: U32, +nn: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, w => V.Ended(G.Group.pass(), n, vs, bs, ws, w, start, size) & Lt.Alone(ws, w, nn, ms, two, cs, s) & J.Sets(vs, ws, Lt.All.vars()) & J.Writes(v, w, Lt.Written(two, alt, e), Nil{}) &
    Gc.And(Gc.And(Has(ws, G.Mode(), Bo.Moved(m)), S.Link.is(w, two, G.At.mode(), Bo.Moved(m))), Gc.And(Has(ws, Ma.Pc(), U32.add(xl, 1)), Gc.And(Has(ws, Ma.Fp(), alt), Has(ws, Ma.Alt(), fp))))>>

def passed(+n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +xl: U32, +m: U32, +e: U32, +alt: U32, +fp: U32, +nn: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +st: Has(vs, G.Stage(), 0), +se: V.Sees(vs, v, bs, start, size), h: Lt.Ended(vs, v, xl, m, e, alt, fp, nn, ms, two, cs, s)) ->
  Passed(n, vs, v, bs, start, size, xl, m, e, alt, fp, nn, ms, two, cs, s):
  (+ws, h1) = h
  (+w, h2) = h1
  (run, h3) = h2
  (ws, (w, (V.does(G.Group.pass(), n, vs, v, bs, ws, w, start, size, Gt.pass.local(), se, Gt.skip(Ma.V(G.Stage()), Gt.Group.boards(), G.Group.turn(), 0, 0, vs, v, ws, w, st, run)), h3)))

def quiet.re(+n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +q: U32, +k: U32, +g: U32, +l: Pt.Long(vs), +hw: Has(vs, G.Vars(), w), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +jx: J.Sets(vs, xs, Pt.Head.vars()), +mk: J.Runs(G.Group.op(Vd.To()), xs, v, Pt.On(xs, g), v),
  +s: V.Sees(vs, v, bs, start, size), +said: Qu.Said(n, Kd.Op(Vd.To(), n, Kd.Fetched(n, Me.St{vs, bs}))), re: Lt.Returns(xs, T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YHi()), q, k)) -> La.Quiet(Pt.On(xs, g), v):
  match re:
    case Tuple{Tuple{+hc, _}, Tuple{Tuple{_, Tuple{_, Tuple{+sp, +fl}}}, _}}:
      quiet(n, vs, v, xs, bs, start, size, w, g, l, hw, head, jx, mk, hc, sp, fl, s, said)

def of.met(+n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +p: U32, +e: U32, +alt: U32, +fp: U32, +m: U32, +q: U32, +k: U32, +nn: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space,
  +l: Pt.Long(vs), +tr: Lt.Alone(vs, v, nn, ms, two, cs, s), +se: V.Sees(vs, v, bs, start, size), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +jx: J.Sets(vs, xs, Pt.Head.vars()), +rd: {Me.Read(v, 3, T.D(xs, Ma.XL())) == Some{p} : Maybe<&2, U32>}, +hx: Gc.And(Has(xs, Ma.PD(), p), Gc.And(Has(xs, Ma.PE(), e), Gc.And(Has(xs, Ma.Alt(), alt), Has(xs, Ma.Fp(), fp)))),
  +hw: Has(vs, G.Vars(), w), +ag: Has(vs, G.Again(), 0), +st: Has(vs, G.Stage(), 0), +hm: Has(vs, G.Mode(), m), +lm: S.Link.is(v, two, G.At.mode(), m), +gr: S.Link.is(v, two, G.At.ground(), 0), +sl: Pt.Slot(v, two, alt, e), h: Lm.Met(n, vs, v, xs, bs, q, k)) -> Passed(n, vs, v, bs, start, size, T.D(xs, Ma.XL()), m, e, alt, fp, nn, ms, two, cs, s):
  match h:
    case Tuple{Tuple{+re, +bw}, Tuple{Tuple{+g, Tuple{+hg, +mk}}, +sd}}:
      passed(n, vs, v, bs, start, size, T.D(xs, Ma.XL()), m, e, alt, fp, nn, ms, two, cs, s, st, se, Lt.turn(vs, v, xs, T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YHi()), p, m, q, e, alt, fp, k, g, nn, ms, two, cs, s, l, tr, ((head, jx), (hg, (rd, hx))), re, hm, ag, (bw, (gr, (lm, rd))), sl,
        quiet.re(n, vs, v, xs, bs, start, size, w, q, k, g, l, hw, head, jx, mk, se, sd, re)))

# LEMMA. cs, s: the cells and the space of now, for a lane with no entry
def pass(+n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +p: U32, +e: U32, +alt: U32, +fp: U32, +m: U32, +q: U32, +k: U32, +nn: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space,
  +l: Pt.Long(vs), +tr: Lt.Alone(vs, v, nn, ms, two, cs, s), +se: V.Sees(vs, v, bs, start, size), b: Before(vs, v, xs, two, w, p, e, alt, fp, m, q, k), +d: {L.Deed.of(n, Me.St{vs, bs}) == L.Deed.last{} : L.Deed}) -> Passed(n, vs, v, bs, start, size, T.D(xs, Ma.XL()), m, e, alt, fp, nn, ms, two, cs, s):
  match b:
    case Tuple{Tuple{+head, +jx}, Tuple{Tuple{+rd, +hx}, Tuple{Tuple{+hw, Tuple{+fl, Tuple{+ag, +st}}}, Tuple{Tuple{+la, Tuple{+le, Tuple{+nl, +ev}}}, Tuple{Tuple{+hm, +lm}, Tuple{+gr, +sl}}}}}}:
      of.met(n, vs, v, xs, bs, start, size, w, p, e, alt, fp, m, q, k, nn, ms, two, cs, s, l, tr, se, head, jx, rd, hx, hw, ag, st, hm, lm, gr, sl, Lm.met(n, vs, v, xs, bs, start, size, w, q, k, l, hw, fl, la, le, nl, ev, se, head, jx, d))
