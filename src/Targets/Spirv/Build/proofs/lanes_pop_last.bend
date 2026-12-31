# A lane forgets its last entry: Pop, then Top
# ============================================
#
# As lanes_popped.bend, for Pop of ../../Machine/group.bend by itself: it does not matter how the lane came to it, nor in which phase the entry is. Back comes to it when a value goes to the frame of an entry, and Beside
# when the lane that has the work says that there will be no value (lanes_beside_none.bend). The proofs are those of lanes_popped.bend; what does not speak of the code is taken from there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/exp.bend as Ex
import ../../Code/impl.bend as Cd
import ../../tuning.bend as Tune
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_watch.bend as Wa
import ./lanes_frame.bend as Fr
import ./lanes_pop.bend as Po
import ./lanes_told.bend as Td
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_note_run.bend as Nr
import ./lanes_top.bend as Tp
import ./lanes_now.bend as Nw
import ../../Link/proofs/ins_step.bend as In
import ../../Link/proofs/grow.bend as Gw
import ./lanes_topped.bend as Td2
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_note_law.bend as Nl
import ./lanes_atop.bend as At
import ../../Link/proofs/frames.bend as Pg
import ../../Machine/impl.bend as Ma
import ./lanes_popped.bend as Pd

# The run of Pop
# --------------

def quiet.run(+vs: List<&2, U32>, +v: Mm.Buffers, +c: Nat, +hp: S.Vars.has(vs, G.Phase(), 0), he: S.Vars.has(vs, G.Ent(), Gr.U(1n+c))) -> {Me.Code.run(G.Pop(), 0, 0, 0, vs, v) == Po.Popped(vs, Gr.U(c), v) : R.End()}:
  %At.one.less(c) : {Me.Code.run(G.Pop(), 0, 0, 0, vs, v) == Po.Popped(vs, _, v) : R.End()}
  Po.pop.quiet(vs, v, Gr.U(1n+c), he, hp)

def told.run(+q: Bool, +o: Bool, +id: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +c: Nat, +x: U32, +hp: S.Vars.has(vs, G.Phase(), x), +n0: {U32.is_ne(x, 0) == True{} : Bool}, he: S.Vars.has(vs, G.Ent(), Gr.U(1n+c)),
  hd: {Me.Code.run(G.Drop(Po.Index()), 0, 0, 0, vs, v) == Some{Me.St{vs, St.After(Td.Cs(q, o, id), v)}} : R.End()}) -> {Me.Code.run(G.Pop(), 0, 0, 0, vs, v) == Po.Popped(vs, Gr.U(c), St.After(Td.Cs(q, o, id), v)) : R.End()}:
  %At.one.less(c) : {Me.Code.run(G.Pop(), 0, 0, 0, vs, v) == Po.Popped(vs, _, St.After(Td.Cs(q, o, id), v)) : R.End()}
  Po.pop(vs, v, St.After(Td.Cs(q, o, id), v), Gr.U(1n+c), x, he, hp, n0, hd)

# then Top runs, with one entry less
def then(+vs: List<&2, U32>, +v: Mm.Buffers, +u: Mm.Buffers, +c: U32, ha: S.Vars.has(Le.Puts(Po.Less(c), vs), G.Again(), 0), hb: {Me.Code.run(G.Pop(), 0, 0, 0, vs, v) == Po.Popped(vs, c, u) : R.End()}) ->
  {Me.Code.run(G.Seq(G.Pop(), G.Top.late()), 0, 0, 0, vs, v) == Me.Code.run(G.Top(), 0, 0, 0, Le.Puts(Po.Less(c), vs), u) : R.End()}:
  +xs = {Me.With(U32, Le.Puts(Po.Less(c), vs), G.Again(), 0, 1) : List<&2, U32>}
  Equal.trans(R.End(), Me.Code.run(G.Seq(G.Pop(), G.Top.late()), 0, 0, 0, vs, v), Me.Code.run(G.Top.late(), 0, 0, 0, xs, u), Me.Code.run(G.Top(), 0, 0, 0, Le.Puts(Po.Less(c), vs), u),
    Le.seq(G.Pop(), G.Top.late(), 0, vs, v, xs, u, hb), Nr.late(Le.Puts(Po.Less(c), vs), u, ha))

# The last offer goes
# -------------------

def Goal(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +k: Nat, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay) -> Type:
  J.Room(own, es, xs) -> S.Vars.has(vs, G.Ent(), Gr.U(J.Count(own, es, xs))) -> J.Counted(own, es, J.Count(own, es, xs), k, vs) -> J.Last(J.Count(own, es, xs), k, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}) -> S.Own.at(own, v, two) -> S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))) ->
  S.Watched.at(Nl.Watched(own, es, xs), m, y, shown, Nl.Spot(b, 0n)) -> J.Kept(es, notes, v) -> J.Pops(G.Seq(G.Pop(), G.Top.late()), own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o))

def finish.of(+q: Bool, +o: Bool, +id: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +as: List<&2, S.Entry>, +ys: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay,
  +pp: J.Popped(es, xs, as, ys), +nd: Pd.Named(q, o, id, es), +t1: St.There(Td.Cs(q, o, id), v), +run: {Me.Code.run(G.Seq(G.Pop(), G.Top.late()), 0, 0, 0, vs, v) == Me.Code.run(G.Top(), 0, 0, 0, Le.Puts(Po.Less(Gr.U(J.Count(own, as, ys))), vs), St.After(Td.Cs(q, o, id), v)) : R.End()},
  +t2: St.There(At.Cs(Le.Puts(Po.Less(Gr.U(J.Count(own, as, ys))), vs), b, J.Count(own, as, ys)), St.After(Td.Cs(q, o, id), v)),
  h: At.Tops(own, as, ys, Le.Puts(Po.Less(Gr.U(J.Count(own, as, ys))), vs), St.After(Td.Cs(q, o, id), v), n, ms, two, Td.Mem(q, o, id, m), shown, notes, ss, start, lim, b, old, r, y)) ->
  J.Pops(G.Seq(G.Pop(), G.Top.late()), own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  (+us, (+top, (+ok, (+so, (+tr, +now))))) = h
  +c = J.Count(own, as, ys)
  +zs = {Po.Less(Gr.U(c)) : Le.Sets()}
  +v2 = {Le.Puts(zs, vs) : List<&2, U32>}
  +v1 = St.After(Td.Cs(q, o, id), v)
  +m1 = {Td.Mem(q, o, id, m) : H.Mem()}
  +ws = {Le.Puts(us, v2) : List<&2, U32>}
  +u = St.After(At.Cs(v2, b, c), v1)
  +a = {Gc.Spot{Nat.sub(Nl.Spot(b, 0n), 1n), 960n} : Gc.Spot}
  (ws, (u, (as, (ys, (At.Mem(v2, m1, b, c), (Equal.trans(R.End(), Me.Code.run(G.Seq(G.Pop(), G.Top.late()), 0, 0, 0, vs, v), Me.Code.run(G.Top(), 0, 0, 0, v2, v1), Some{Me.St{ws, u}}, run, top), (pp, (tr, (now,
    (A.wrote.trans(m, m1, At.Mem(v2, m1, b, c), Con{a, J.Told.spots(es)}, Pd.told.wrote(q, o, id, m, a, es, nd), At.wrote(m1, v2, b, c, J.Told.spots(es))),
      (T.sets.then(vs, v2, ws, [G.Ent()], J.Top.vars(), (zs, ({==}, ({==}, {==}))), (us, ({==}, (ok, so)))),
        T.writes.then(v, v1, u, Nil{}, J.Dropped(es, Td.Bank(o)), Nil{}, [U32.sub(Ls.At(Nl.Spot(b, 0n)), 2), Ls.At(Nl.Spot(b, 958n))], (Td.Cs(q, o, id), ({==}, (t1, Pd.told.writes(q, o, id, es, nd)))), At.writes(v1, v2, b, c, t2)))))))))))))

def finish(+q: Bool, +o: Bool, +id: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +as: List<&2, S.Entry>, +ys: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +k: Nat, +k1: Nat, +c0: Nat, +x0: Nat,
  +room: Le.Room(vs), +hc: Gc.Le(1n+J.Count(own, as, ys), 25n), +hk: At.Went(J.Count(own, as, ys), k, k1), +sp: J.Split(own, as, k1), +lo: Gc.Le(J.Offered(own, as), J.Count(own, as, ys)), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b),
  +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hf: S.Vars.has(vs, G.Fc(), Gr.U(k)), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0),
  +hown: S.Own.at(own, v, two), +hoff: S.Offers.at(as, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))), +hwa: S.Watched.at(Nl.Watched(own, as, ys), m, y, shown, Nl.Spot(b, 0n)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n),
  +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +wh: Pd.Where(q, id, notes, p), +nd: Pd.Named(q, o, id, es), +pp: J.Popped(es, xs, as, ys),
  +back: {Me.Code.run(G.Pop(), 0, 0, 0, vs, v) == Po.Popped(vs, Gr.U(J.Count(own, as, ys)), St.After(Td.Cs(q, o, id), v)) : R.End()}, fw: At.Fewer(J.Offered(own, as), J.Count(own, as, ys), T.D(vs, G.Ripe()))) ->
  J.Pops(G.Seq(G.Pop(), G.Top.late()), own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  (+x1, (+rx, +ri)) = fw
  +c = J.Count(own, as, ys)
  +s = {S.Space{start, lim, Nat.add(960n, b), old, r, y} : S.Space}
  +c1 = {Td.Cs(q, o, id) : St.Stores()}
  +t1 = {Pd.there(q, o, id, v, p, notes, fq, pg, wh) : St.There(c1, v)}
  +v1 = St.After(c1, v)
  +m1 = {Td.Mem(q, o, id, m) : H.Mem()}
  +zs = {Po.Less(Gr.U(c)) : Le.Sets()}
  +v2 = {Le.Puts(zs, vs) : List<&2, U32>}
  +e = Wa.same0(c1, v, t1, Pd.none0(q, o, id))
  +pg1 = Td.pages(c1, v, p, t1, pg)
  +r2 = Le.room.puts(zs, vs, room)
  +hsp1 = Wa.space0(n, v, v1, e, s, hsp)
  +hown1 = Wa.own0(own, v, v1, e, two, hown)
  +hoff1 = Wa.offers0(as, v, v1, e, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))), hoff)
  +hr1 = {Le.knows(zs, vs, G.Rel(), Gr.U(Sl.Slice.links(two)), room, {==}, hr) : S.Vars.has(v2, G.Rel(), Gr.U(Sl.Slice.links(two)))}
  +he1 = {Le.knows(zs, vs, G.Ent(), Gr.U(c), room, {==}, {==}) : S.Vars.has(v2, G.Ent(), Gr.U(c))}
  +hwa1 = Pd.watched(q, o, id, Nl.Watched(own, as, ys), m, shown, notes, ss, lane, start, lim, b, old, r, y, p, of, fine, wh, (%Equal.sym(Nat, List.length(&2, S.Frames(), Nl.Watched(own, as, ys)), c, Nl.watched.len(own, as, ys)) : Gc.Le(1n+_, 960n); K.le.trans(1n+c, 25n, 960n, hc, {==})), hwa)
  finish.of(q, o, id, own, es, xs, as, ys, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, pp, nd, t1,
    Equal.trans(R.End(), Me.Code.run(G.Seq(G.Pop(), G.Top.late()), 0, 0, 0, vs, v), Me.Code.run(G.Top(), 0, 0, 0, v2, v1), Me.Code.run(G.Top(), 0, 0, 0, v2, v1), then(vs, v, v1, Gr.U(c), Le.knows(zs, vs, G.Again(), 0, room, {==}, ha), back), {==}),
    At.slots(v1, v2, b, c, p, fq, pg1, le),
    At.tops.of(own, as, ys, v2, v1, n, ms, two, m1, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, k1, x1, r2, hc, fine, of, fq, pg1, le, hb, hr1, Le.knows(zs, vs, G.On(), 1, room, {==}, ho), he1, Le.knows(zs, vs, G.Join(), 0, room, {==}, hj), sp, (%Equal.sym(U32, T.D(v2, G.Ripe()), T.D(vs, G.Ripe()), At.def.same(zs, vs, G.Ripe(), room, {==}, {==})) : {Tp.Min(Gr.U(c), _) == Gr.U(x1) : U32}; rx), ri, hown1, hoff1, hwa1, hsp1,
      Pd.words(q, o, id, m, n, ms, v, p, notes, fq, pg, wh, hwo),
      Equal.trans(Nt.Wd, Nt.Mem.get(m1, b), Nt.Mem.get(m, b), Nt.Wd.num{c0}, Pd.same(q, o, id, m, shown, notes, ss, lane, start, lim, b, old, r, y, p, of, fine, wh, 0n, {==}), e0),
      Equal.trans(Nt.Wd, Nt.Mem.get(m1, Td2.Late(b)), Nt.Mem.get(m, Td2.Late(b)), Nt.Wd.num{x0}, Pd.same(q, o, id, m, shown, notes, ss, lane, start, lim, b, old, r, y, p, of, fine, wh, 959n, {==}), f0),
      At.top(c, k, k1, v2, v1, n, two, start, lim, b, old, r, y, p, r2, hc, hk, fq, pg1, le, he1, Le.knows(zs, vs, G.Fc(), Gr.U(k), room, {==}, hf), hr1, hsp1, At.ends(c, own, as, k1, v1, two, At.split.le(own, as, k1, sp), lo, hown1, hoff1))))

def offer.of(+q: Bool, +id: Nat, +own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +e: S.Entry, +k: Nat, +k1: Nat, +hk: At.Went(J.Count(own, as, Nil{}), k, k1), +sp: J.Split(own, as, k1), +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +hp: S.Vars.has(vs, G.Phase(), x), +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +hc: Gc.Le(1n+J.Count(own, as, Nil{}), 24n), +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+J.Count(own, as, Nil{}))), +hf: S.Vars.has(vs, G.Fc(), Gr.U(k)), +hown: S.Own.at(own, v, two), +hoff: S.Offers.at(as, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))),
  +hwa: S.Watched.at(Nl.Watched(own, as, Nil{}), m, y, shown, Nl.Spot(b, 0n)), +fw: At.Fewer(J.Offered(own, as), J.Count(own, as, Nil{}), T.D(vs, G.Ripe())),
  +wh: Pd.Where(q, id, notes, p), +nd: Pd.Named(q, o, id, List.append(&2, S.Entry, as, [e])), +back: {Me.Code.run(G.Pop(), 0, 0, 0, vs, v) == Po.Popped(vs, Gr.U(J.Count(own, as, Nil{})), St.After(Td.Cs(q, o, id), v)) : R.End()}) -> J.Pops(G.Seq(G.Pop(), G.Top.late()), own, List.append(&2, S.Entry, as, [e]), Nil{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  finish(q, o, id, own, List.append(&2, S.Entry, as, [e]), Nil{}, as, Nil{}, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, k, k1, c0, x0, room, K.le.trans(1n+J.Count(own, as, Nil{}), 24n, 25n, hc, {==}), hk, sp, K.le.add(J.Offered(own, as), 0n),
    fine, of, fq, pg, le, hb, hr, ho, hf, hj, ha, hown, hoff, hwa, hsp, hwo, e0, f0, wh, nd, Inr{(({==}, {==}), (e, {==}))}, back, fw)

def offer.told(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, e: S.Entry, +k: Nat, +k1: Nat, +hk: At.Went(J.Count(own, as, Nil{}), k, k1), +sp: J.Split(own, as, k1), +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +hp: S.Vars.has(vs, G.Phase(), x), +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +hc: Gc.Le(1n+J.Count(own, as, Nil{}), 24n), +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+J.Count(own, as, Nil{}))), +hf: S.Vars.has(vs, G.Fc(), Gr.U(k)), +hown: S.Own.at(own, v, two), +hoff: S.Offers.at(as, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))),
  +hwa: S.Watched.at(Nl.Watched(own, as, Nil{}), m, y, shown, Nl.Spot(b, 0n)), +fw: At.Fewer(J.Offered(own, as), J.Count(own, as, Nil{}), T.D(vs, G.Ripe())),
  +n0: {U32.is_ne(x, 0) == True{} : Bool}, +l64: S.Link.is(v, two, Pd.At64(J.Count(own, as, Nil{})), S.Bytes(Pd.Rec(e))), +l65: S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(J.Count(own, as, Nil{})))), x), kp: J.Kept.one(e, notes, v)) -> J.Pops(G.Seq(G.Pop(), G.Top.late()), own, List.append(&2, S.Entry, as, [e]), Nil{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  match e l64 kp:
    case S.Entry.closed{+f, +fs} +g _:
      +c = J.Count(own, as, Nil{})
      offer.of(False{}, 0n, own, as, S.Entry.closed{f, fs}, k, k1, hk, sp, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, hp, hbk, hsp, hwo, e0, f0, hc, he, hf, hown, hoff, hwa, fw, Unit{}, Unit{},
        told.run(False{}, o, 0n, vs, v, c, x, hp, n0, he, Pd.drop.run(False{}, o, 0n, vs, v, two, c, x, room, he, hr, hbk, g, l65, Wa.and.no(U32.is_ne(x, 3)), T.place(0n, {==}), Unit{})))
    case S.Entry{+id, +of1, +ph, +fs} +g Tuple{+has, +re}:
      +c = J.Count(own, as, Nil{})
      +q = Pd.Tells(vs, c, id, x)
      +lo = {Pd.reach(v, id, p, fq, pg, re) : Td.Long(id, p)}
      +wh = {Pd.stands(q, id, notes, p, (has, lo)) : Pd.Where(q, id, notes, p)}
      offer.of(q, id, own, as, S.Entry{id, of1, ph, fs}, k, k1, hk, sp, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, hp, hbk, hsp, hwo, e0, f0, hc, he, hf, hown, hoff, hwa, fw, wh, Pd.named(q, o, id, List.append(&2, S.Entry, as, [S.Entry{id, of1, ph, fs}]), (Pd.dropped.last(as, id, of1, ph, fs, Td.Bank(o)), Pd.told.last(as, id, of1, ph, fs, o))),
        told.run(q, o, id, vs, v, c, x, hp, n0, he, Pd.drop.run(q, o, id, vs, v, two, c, x, room, he, hr, hbk, g, l65, {==}, T.place(id, Pd.fits(id, p, fq, lo)), Pd.there(q, o, id, v, p, notes, fq, pg, wh))))

def offer.if(q: Bool, +own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +e: S.Entry, +k: Nat, +k1: Nat, +hk: At.Went(J.Count(own, as, Nil{}), k, k1), +sp: J.Split(own, as, k1), +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +hp: S.Vars.has(vs, G.Phase(), x), +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +hc: Gc.Le(1n+J.Count(own, as, Nil{}), 24n), +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+J.Count(own, as, Nil{}))), +hf: S.Vars.has(vs, G.Fc(), Gr.U(k)), +hown: S.Own.at(own, v, two), +hoff: S.Offers.at(as, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))),
  +hwa: S.Watched.at(Nl.Watched(own, as, Nil{}), m, y, shown, Nl.Spot(b, 0n)), +fw: At.Fewer(J.Offered(own, as), J.Count(own, as, Nil{}), T.D(vs, G.Ripe())),
  +n0: {U32.is_ne(x, 0) == q : Bool}, +l64: S.Link.is(v, two, Pd.At64(J.Count(own, as, Nil{})), S.Bytes(Pd.Rec(e))), +l65: S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(J.Count(own, as, Nil{})))), x), kp: J.Kept.one(e, notes, v)) -> J.Pops(G.Seq(G.Pop(), G.Top.late()), own, List.append(&2, S.Entry, as, [e]), Nil{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  match q:
    case True{}:
      offer.told(own, as, e, k, k1, hk, sp, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, hp, hbk, hsp, hwo, e0, f0, hc, he, hf, hown, hoff, hwa, fw, n0, l64, l65, kp)
    case False{}:
      offer.of(False{}, 0n, own, as, e, k, k1, hk, sp, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, hp, hbk, hsp, hwo, e0, f0, hc, he, hf, hown, hoff, hwa, fw, Unit{}, Unit{}, quiet.run(vs, v, J.Count(own, as, Nil{}), (%Q.eq.of(x, 0, Pd.not.no(U32.is_eq(x, 0), n0)) : S.Vars.has(vs, G.Phase(), _); hp), he))

def offer.way(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +e: S.Entry, +k: Nat, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +hp: S.Vars.has(vs, G.Phase(), x), +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +hc: Gc.Le(1n+J.Count(own, as, Nil{}), 24n), +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+J.Count(own, as, Nil{}))), +hf: S.Vars.has(vs, G.Fc(), Gr.U(k)), +hown: S.Own.at(own, v, two), +hoff: S.Offers.at(as, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))),
  +hwa: S.Watched.at(Nl.Watched(own, as, Nil{}), m, y, shown, Nl.Spot(b, 0n)), +fw: At.Fewer(J.Offered(own, as), J.Count(own, as, Nil{}), T.D(vs, G.Ripe())),
  +la: J.Last(1n+J.Count(own, as, Nil{}), k, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +l64: S.Link.is(v, two, Pd.At64(J.Count(own, as, Nil{})), S.Bytes(Pd.Rec(e))), kp: J.Kept.one(e, notes, v), +ci: {J.Count(own, as, Nil{}) == J.Offered(own, as) : Nat}, h: Pd.Splits(own, as, k)) -> J.Pops(G.Seq(G.Pop(), G.Top.late()), own, List.append(&2, S.Entry, as, [e]), Nil{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  match h:
    case Inl{+sp}:
      +c = J.Count(own, as, Nil{})
      +lk = {(%Equal.sym(Nat, c, J.Offered(own, as), ci) : Gc.Le(k, _); At.split.le(own, as, k, sp)) : Gc.Le(k, c)}
      offer.of(False{}, 0n, own, as, e, k, k, Inl{({==}, lk)}, sp, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, hp, hbk, hsp, hwo, e0, f0, hc, he, hf, hown, hoff, hwa, fw, Unit{}, Unit{}, quiet.run(vs, v, c, Pd.last.quiet(c, k, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}, lk, la), he))
    case Inr{Tuple{+g, +sp}}:
      +c = J.Count(own, as, Nil{})
      +gk = {(%Equal.sym(Nat, c, J.Offered(own, as), ci) : {k == 1n+_ : Nat}; g) : {k == 1n+c : Nat}}
      offer.if(U32.is_ne(x, 0), own, as, e, k, c, Inr{(gk, {==})}, (%Equal.sym(Nat, c, J.Offered(own, as), ci) : J.Split(own, as, _); sp), o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, hp, hbk, hsp, hwo, e0, f0, hc, he, hf, hown, hoff, hwa, fw, {==}, l64,
        Pd.last.phase(c, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}, x, hp, (%gk : J.Last(1n+c, _, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}); la)), kp)

def offer.split(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +e: S.Entry, +k: Nat, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +hp: S.Vars.has(vs, G.Phase(), x), +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +hc: Gc.Le(1n+J.Count(own, as, Nil{}), 24n), +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+J.Count(own, as, Nil{}))), +hf: S.Vars.has(vs, G.Fc(), Gr.U(k)), +hown: S.Own.at(own, v, two), +hoff: S.Offers.at(as, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))),
  +hwa: S.Watched.at(Nl.Watched(own, as, Nil{}), m, y, shown, Nl.Spot(b, 0n)), +fw: At.Fewer(J.Offered(own, as), J.Count(own, as, Nil{}), T.D(vs, G.Ripe())),
  +la: J.Last(1n+J.Count(own, as, Nil{}), k, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +l64: S.Link.is(v, two, Pd.At64(J.Offered(own, as)), S.Bytes(Pd.Rec(e))), kp: J.Kept.one(e, notes, v), h: Pd.Splits(own, as, k)) -> J.Pops(G.Seq(G.Pop(), G.Top.late()), own, List.append(&2, S.Entry, as, [e]), Nil{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  +c = J.Count(own, as, Nil{})
  +ci = {K.add.zero(J.Offered(own, as)) : {c == J.Offered(own, as) : Nat}}
  offer.way(own, as, e, k, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, hp, hbk, hsp, hwo, e0, f0, hc, he, hf, hown, hoff, hwa, fw, la, (%Equal.sym(Nat, c, J.Offered(own, as), ci) : S.Link.is(v, two, Pd.At64(_), S.Bytes(Pd.Rec(e))); l64), kp, ci, h)

def offer.at(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +e: S.Entry, +k: Nat, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +hp: S.Vars.has(vs, G.Phase(), x), +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +hc: Gc.Le(1n+J.Count(own, as, Nil{}), 24n), +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+J.Count(own, as, Nil{}))), +hown: S.Own.at(own, v, two),
  +hwa: S.Watched.at(Nl.Watched(own, as, Nil{}), m, y, shown, Nl.Spot(b, 0n)), +la: J.Last(1n+J.Count(own, as, Nil{}), k, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}), kp: J.Kept.one(e, notes, v), ct: J.Counted(own, List.append(&2, S.Entry, as, [e]), 1n+J.Count(own, as, Nil{}), k, vs), h: Gc.And(S.Offers.at(as, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))), S.Link.is(v, two, Pd.At64(J.Offered(own, as)), S.Bytes(Pd.Rec(e))))) -> J.Pops(G.Seq(G.Pop(), G.Top.late()), own, List.append(&2, S.Entry, as, [e]), Nil{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  (+sp, (+hf, (+x1, (+hx, +ri)))) = ct
  (+hoff, +l64) = h
  +c = J.Count(own, as, Nil{})
  +ek = {(%Equal.sym(Nat, c, J.Offered(own, as), K.add.zero(J.Offered(own, as))) : {J.Offered(own, List.append(&2, S.Entry, as, [e])) == 1n+_ : Nat}; Pd.offered.snoc(own, as, e)) : {J.Offered(own, List.append(&2, S.Entry, as, [e])) == 1n+c : Nat}}
  +fw = {(%K.add.zero(J.Offered(own, as)) : At.Fewer(_, c, T.D(vs, G.Ripe())); At.ripe.offer(c, x1, T.D(vs, G.Ripe()), K.le.trans(1n+c, 24n, 25n, hc, {==}), At.held.is(vs, G.Ripe(), Gr.U(x1), hx), (%ek : J.Ripe.is(_, 1n+c, x1); ri))) : At.Fewer(J.Offered(own, as), c, T.D(vs, G.Ripe()))}
  offer.split(own, as, e, k, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, hp, hbk, hsp, hwo, e0, f0, hc, he, hf, hown, hoff, hwa, fw, la, l64, kp, Pd.splits(own, as, e, k, sp))

def offer(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +e: S.Entry, +k: Nat, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +hp: S.Vars.has(vs, G.Phase(), x), +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}) -> Goal(own, List.append(&2, S.Entry, as, [e]), Nil{}, k, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y):
  +c = J.Count(own, as, Nil{})
  +oa = J.Offered(own, List.append(&2, S.Entry, as, [e]))
  +ek = {(%Equal.sym(Nat, c, J.Offered(own, as), K.add.zero(J.Offered(own, as))) : {oa == 1n+_ : Nat}; Pd.offered.snoc(own, as, e)) : {oa == 1n+c : Nat}}
  +ec = {Equal.trans(Nat, J.Count(own, List.append(&2, S.Entry, as, [e]), Nil{}), oa, 1n+c, K.add.zero(oa), ek) : {J.Count(own, List.append(&2, S.Entry, as, [e]), Nil{}) == 1n+c : Nat}}
  +rm => +he => ct => la => +hown => hoff => hwa => kp =>
    offer.at(own, as, e, k, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, hp, hbk, hsp, hwo, e0, f0, (%ec : Gc.Le(_, 24n); Wa.fst(Gc.Le(J.Count(own, List.append(&2, S.Entry, as, [e]), Nil{}), 24n), Gc.Le(oa, 8n), rm)), (%ec : S.Vars.has(vs, G.Ent(), Gr.U(_)); he), hown,
      Pd.fewer(Nl.Watched(own, as, Nil{}), S.Entry.watch(e), m, y, shown, Nl.Spot(b, 0n), (%Pd.watched.snoc(own, as, e) : S.Watched.at(_, m, y, shown, Nl.Spot(b, 0n)); hwa)),
      (%ec : J.Last(_, k, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}); la), Pd.kept.last(as, e, notes, v, kp), (%ec : J.Counted(own, List.append(&2, S.Entry, as, [e]), _, k, vs); ct), Pd.last.offer(as, e, v, two, S.Own.count(own), hoff))
