# What a lane reads whose own work nobody needs any more
# ======================================================
#
# LEMMA reads: Reads.law of ./lanes_ended_case.bend. The boards say how many of its offers others take, and the pass marks them.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Nf
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/state.bend as Ls3
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_boards.bend as Bs
import ./lanes_counted.bend as Cn
import ./lanes_decide_left.bend as Dl
import ./lanes_ended_case.bend as Ec
import ./lanes_ended_found.bend as Fo
import ./lanes_ended_gives.bend as Eg
import ./lanes_ended_marks.bend as Ma2
import ./lanes_ended_now.bend as Nw
import ./lanes_ended_pass.bend as Ep
import ./lanes_ended_took.bend as Et
import ./lanes_ended_way.bend as Wy
import ./lanes_ended_writes.bend as Ew
import ./lanes_ghost.bend as Gh
import ./lanes_kept_same.bend as Ks
import ./lanes_lane_sets.bend as Ls2
import ./lanes_lane_vars.bend as Lv
import ./lanes_left_boards.bend as Lbo
import ./lanes_left_case.bend as Ca
import ./lanes_left_facts.bend as Fa
import ./lanes_left_found.bend as Lf
import ./lanes_left_given.bend as Gv2
import ./lanes_left_join.bend as Lj
import ./lanes_left_moves.bend as Lm
import ./lanes_left_outcome.bend as Oc
import ./lanes_left_reads.bend as Ld
import ./lanes_left_shared.bend as Sh
import ./lanes_links.bend as Ln
import ./lanes_lists.bend as Ls4
import ./lanes_main.bend as M
import ./lanes_marks_shown.bend as Mk
import ./lanes_note_areas.bend as Nr
import ./lanes_now.bend as N
import ./lanes_quits_done.bend as Qd
import ./lanes_quits_state.bend as Q
import ./lanes_quits_task.bend as Qt
import ./lanes_ready_save.bend as Sv
import ./lanes_rest.bend as Re
import ./lanes_rest.bend as Re2
import ./lanes_room_task.bend as Rt
import ./lanes_state.bend as S
import ./lanes_steps.bend as Ns
import ./lanes_takes_on.bend as Tk
import ./lanes_told_entries.bend as Te
import ./lanes_waits_done.bend as Wd
import ./lanes_waits_open.bend as O
import ./lanes_waits_turn.bend as Tu
import ./lanes_works_board.bend as Wb
import ./lanes_works_marks.bend as Wm

def Xs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Ts() -> Data:
  Re2.Tasks()

def Es() -> Data:
  List<&2, S.Entry>

# The boards
# ----------

def Fair(+x: U32) -> Data:
  Gc.And(Gc.Le(As.Open(x), 4n), {As.Free(x) && Bool.not(Nat.is_eq(As.Open(x), 0n)) == False{} : Bool})

def there(+x: U32, +e: U32, +ts: Ts(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +h: Lbo.At(bs, two, b, e, l, x), g: Bs.Lane(l, e, ts, bs, two, b)) -> Fair(x):
  match g:
    case Tuple{+y, Tuple{+a, +s}}:
      %Lbo.at.one(bs, two, b, e, l, y, x, a, h) : Fair(_)
      (Wb.few(y, e, ts, bs, two, l, b, s), Wb.taken(y, e, ts, bs, two, l, b, s))

def fair.if(q: Bool, +xs: Xs(), +l: Nat, +w0: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +ts: Ts(), +eq: {Nat.is_lt(l, List.length(&2, U32, xs)) == q : Bool}, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +le: Gc.Le(List.length(&2, U32, xs), w0), +bo: N.Boards.now(w0, bs, two, Me.Bit(b), e, ts), +sh: Bt.Shown(xs, 0n, bs, two, b, e)) -> Fair(Gr.Nth(l, xs)):
  match q:
    case True{}:
      +lt = {K.lt.le(l, List.length(&2, U32, xs), eq) : Gc.Le(1n+l, List.length(&2, U32, xs))}
      there(Gr.Nth(l, xs), e, ts, bs, two, l, b, (%K.add.zero(l) : Lbo.At(bs, two, b, e, _, Gr.Nth(l, xs)); Lbo.nth(xs, l, 0n, bs, two, b, e, sh, lt)), Bs.lane(l, e, ts, bs, two, b, f, Bs.at(w0, l, bs, two, Me.Bit(b), e, ts, bo, K.le.trans(1n+l, List.length(&2, U32, xs), w0, lt, le))))
    case False{}:
      %Equal.sym(U32, Gr.Nth(l, xs), 0, Lbo.past(xs, l, eq)) : Fair(_)
      ({==}, {==})

def fair(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +ts: Ts(), +cs: Mm.Buffers, +xv: Xs(), sm: Sw.Small(N.Prog.two(g)), +le: Gc.Le(List.length(&2, U32, xv), w0), +sh: Bt.Shown(xv, 0n, cs, N.Prog.two(g), Bool.not(c), e), h: N.Read.now(N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, w0, ts, cs)) -> Fair(Gr.Nth(1n+k, xv)):
  match sm h:
    case Tuple{+f, _} Tuple{_, Tuple{_, Tuple{+ts0, Tuple{+bo, _}}}}:
      +b1 = {(%Eg.turn(c) : N.Boards.now(w0, cs, N.Prog.two(g), _, e, ts0); bo) : N.Boards.now(w0, cs, N.Prog.two(g), Me.Bit(Bool.not(c)), e, ts0)}
      fair.if(Nat.is_lt(1n+k, List.length(&2, U32, xv)), xv, 1n+k, w0, cs, N.Prog.two(g), Bool.not(c), e, ts0, {==}, f, le, b1, sh)

# The entries
# -----------

def fewer(c: Nat, +m: Nat, +s: Nat, +v: Mm.Buffers, +two: Nat, +ns: List<&2, Gc.Spot>, h: N.Entries.noted(Nat.add(c, m), s, v, two, ns)) -> N.Entries.noted(c, s, v, two, ns):
  match c h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{a, r}:
      (a, fewer(p, m, 1n+s, v, two, ns, r))

def noted(+es: Es(), +ds: Es(), +os: Es(), +v: Mm.Buffers, +two: Nat, +cl: S.Cells, +e: {es == Mk.On(ds, os) : Es()}, +h65: S.Link.is(v, two, 65, 3), +of: S.Offers.at(es, v, two, Gr.U(66n)), +re: S.Records.at(es, cl)) -> N.Entries.noted(1n+Mk.Len(ds), 0n, v, two, N.Cells.notes(cl)):
  +a = {Te.offers(es, 1n, 0n, v, two, cl, of, re, Unit{}) : N.Entries.noted(Nat.add(Mk.Len(es), 0n), 1n, v, two, N.Cells.notes(cl))}
  +b = {(%K.add.zero(Mk.Len(es)) : N.Entries.noted(_, 1n, v, two, N.Cells.notes(cl)); a) : N.Entries.noted(Mk.Len(es), 1n, v, two, N.Cells.notes(cl))}
  +c = {(%e : N.Entries.noted(Mk.Len(_), 1n, v, two, N.Cells.notes(cl)); b) : N.Entries.noted(Mk.Len(Mk.On(ds, os)), 1n, v, two, N.Cells.notes(cl))}
  (Inr{Inl{h65}}, fewer(Mk.Len(ds), Mk.Len(os), 1n, v, two, N.Cells.notes(cl), (%Mk.len.on(ds, os) : N.Entries.noted(_, 1n, v, two, N.Cells.notes(cl)); c)))

def room.for(+n: Nat, +ds: Es(), +os: Es(), +es: Es(), +e: {es == Mk.On(ds, os) : Es()}, +od: {S.Entries.open(ds) == Nil{} : List<&2, Nat>}, +h: Gc.Le(1n+Mk.Len(es), 8n), +le: Gc.Le(n, List.length(&2, Nat, S.Entries.open(es)))) -> Gc.Le(Nat.add(n, 1n+Mk.Len(ds)), 8n):
  +a = {(%e : Gc.Le(1n+Mk.Len(_), 8n); h) : Gc.Le(1n+Mk.Len(Mk.On(ds, os)), 8n)}
  +b = {(%Mk.len.on(ds, os) : Gc.Le(1n+_, 8n); a) : Gc.Le(1n+Nat.add(Mk.Len(ds), Mk.Len(os)), 8n)}
  +f = {Mk.few(n, ds, os, od, (%e : Gc.Le(n, List.length(&2, Nat, S.Entries.open(_))); le)) : Gc.Le(n, Mk.Len(os))}
  Li.le([n, Mk.Len(ds), Mk.Len(os)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.k{8n}}, Li.Two{Li.E.v{0n}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{8n}, (b, (f, Unit{})), {==})

# What the pass finds
# -------------------

def near(+two: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +i: U32, +x: U32, +tw: Sv.Twin(cs, bs), h: S.Link.is(cs, two, i, x)) -> S.Link.is(bs, two, i, x):
  Nw.kept(cs, bs, 0, U32.add(Gr.U(Sl.Slice.links(two)), i), x, tw, h)

def sets(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +fc: Nat, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +hb: S.Link.is(bs, two, U32.add(G.At.pieces(), Me.Bit(b)), p), +vb: S.View.of(bs, 1n+k, two, v), +h44: S.Link.is(v, two, 44, Gr.U(fc)), d: Fa.Decided(k, two, tn, b, vs, bs)) -> L.Has.all(Dl.Sets(two, 1n+k, tn, b, p, U32.to_nat(Tk.Val(v, two, 20)), Tk.Val(v, two, 21), Tk.Val(v, two, 22), Tk.Val(v, two, G.At.ready()), Gr.U(fc), Tk.Val(v, two, 45)), vs):
  match d:
    case Tuple{Tuple{+en, Tuple{+sl, +sm}}, Tuple{Tuple{+st, Tuple{+ru, +bk}}, Tuple{Tuple{+z, _}, Tuple{Tuple{+c2, +c4}, Tuple{+hf, Tuple{+hw, +hl}}}}}}:
      +r = Le.room(vs, en)
      +fi = Ln.fine(two, sm)
      +wh = Lv.placed(1n+k, vs, bs, two, tn, sl, r, c2, c4, hf)
      +pv = Ln.told(G.At.pieces(), vs, bs, two, Ln.Halves(two), Ln.Start(1n+k, two), Gr.U(1n+k), b, p, Ln.halves(two), fi, r, Fa.told(k, two, tn, b, vs, bk, wh), hb)
      Ls2.sets(k, two, tn, b, p, U32.to_nat(Tk.Val(v, two, 20)), Tk.Val(v, two, 21), Tk.Val(v, two, 22), Tk.Val(v, two, G.At.ready()), Gr.U(fc), Tk.Val(v, two, 45), vs, bs, sl, r, fi, c2, c4, pv, st, ru, bk, z, hf, hw, hl,
        ((%Equal.sym(U32, U32.from_nat(U32.to_nat(Tk.Val(v, two, 20))), Tk.Val(v, two, 20), Nf.from.to(Tk.Val(v, two, 20))) : V.Holds(1n, 20, _, Y.Areas(two), Ls2.At(1n+k, two), bs); Tk.read(bs, two, 1n+k, v, 20n, 20, sm, vb, {==}, {==}, {==})), (Tk.read(bs, two, 1n+k, v, 21n, 21, sm, vb, {==}, {==}, {==}), (Tk.read(bs, two, 1n+k, v, 22n, 22, sm, vb, {==}, {==}, {==}), (Tk.read(bs, two, 1n+k, v, 103n, G.At.ready(), sm, vb, {==}, {==}, {==}),
          (Tk.at(bs, two, 1n+k, v, 44n, 44, Gr.U(fc), sm, vb, {==}, h44, {==}), (Tk.read(bs, two, 1n+k, v, 45n, 45, sm, vb, {==}, {==}, {==}), Unit{})))))))

def near.note(+m1: Mm.Buffers, +bs: Mm.Buffers, +i: U32, +x: U32, h: Sc.Shared.same(m1, bs), +a: {Me.Read(bs, 1, i) == Some{x} : Mu()}) -> {Me.Read(m1, 1, i) == Some{x} : Mu()}:
  match h:
    case Tuple{+e, _}:
      Equal.trans(Mu(), Me.Read(m1, 1, i), Me.Read(bs, 1, i), Some{x}, Gh.same(bs, m1, 1, i, e), a)

def all(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +f: U32, +w: U32, +id: Nat, +x: U32, +bw: U32, +e: U32, +xs: Xs(), +fc: Nat, +gv: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +m1: Mm.Buffers, +v: Mm.Buffers, +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(two), +tw: Sv.Twin(cs, bs), +dc: Fa.Decided(k, two, tn, b, vs, bs), +sy: Wy.Says(Gr.U(1n+k), Me.St{vs, bs}), +hv: Bt.Vars.has(vs, G.Vars(), Ns.D(vs, G.Vars())), +h8: Gc.Le(Nat.add(gv, fc), 8n), +mk: {Bt.Marked(gv, fc, bs, two, 1n+k) == Some{m1} : Maybe<&2, Mm.Buffers>}, +fs: Fa.First(two, b, cs, p, f, w), +bo: Wm.Board(two, 1n+k, b, bw, e, xs, fc, gv, vs, bs, m1), +vw: S.View.of(cs, 1n+k, two, v), +h44: S.Link.is(v, two, 44, Gr.U(fc)), +h17: S.Link.is(v, two, 17, 1), +ho: S.Link.is(v, two, 102, S.Bytes(id)), +hx: S.Note.is(cs, id, U32.add(9, Me.Bit(b)), x), +fo: A.Area.fits(A.Area{False{}, id, 12}), +u: Mm.Buffers, +vu: S.View.of(m1, 1n+k, two, u), +sa: U32, +hs: {Me.Read(u, 0, G.Reg.start()) == Some{sa} : Mu()}, t0: Te.Told(v, two, cs, b, Gr.U(fc), 0n), t1: Te.Told(v, two, cs, b, Gr.U(fc), 1n), t2: Te.Told(v, two, cs, b, Gr.U(fc), 2n), t3: Te.Told(v, two, cs, b, Gr.U(fc), 3n), t4: Te.Told(v, two, cs, b, Gr.U(fc), 4n), t5: Te.Told(v, two, cs, b, Gr.U(fc), 5n), t6: Te.Told(v, two, cs, b, Gr.U(fc), 6n), t7: Te.Told(v, two, cs, b, Gr.U(fc), 7n)) -> Fo.Some.end(two, 1n+k, tn, b, p, fc, gv, vs, bs, m1):
  match dc fs t0 t1 t2 t3 t4 t5 t6 t7:
    case Tuple{Tuple{+en, Tuple{+sl, +sm}}, Tuple{Tuple{+st, Tuple{+ru, +bk}}, Tuple{+z, Tuple{Tuple{+c2, +c4}, Tuple{+ft, +more}}}}} Tuple{+hp, Tuple{+hf, +hw}} Tuple{+v0, +a0} Tuple{+v1, +a1} Tuple{+v2, +a2} Tuple{+v3, +a3} Tuple{+v4, +a4} Tuple{+v5, +a5} Tuple{+v6, +a6} Tuple{+v7, +a7}:
      +d1 = {((en, (sl, sm)), ((st, (ru, bk)), (z, ((c2, c4), (ft, more))))) : Fa.Decided(k, two, tn, b, vs, bs)}
      +l = {1n+k : Nat}
      +r = Le.room(vs, en)
      +wh = Lv.placed(1n+k, vs, bs, two, tn, sl, r, c2, c4, ft)
      +kb = {Ks.flip(cs, bs, K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw)) : Ks.Same(bs, cs)}
      +vb = {Sv.view(1n+k, two, cs, bs, v, tw, vw) : S.View.of(bs, 1n+k, two, v)}
      +hpb = {near(two, cs, bs, U32.add(G.At.pieces(), Me.Bit(b)), p, tw, hp) : S.Link.is(bs, two, U32.add(G.At.pieces(), Me.Bit(b)), p)}
      +hfb = {near(two, cs, bs, U32.add(G.At.free.said(), Me.Bit(b)), f, tw, hf) : S.Link.is(bs, two, U32.add(G.At.free.said(), Me.Bit(b)), f)}
      +hwb = {near(two, cs, bs, U32.add(G.At.width(), Me.Bit(b)), w, tw, hw) : S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w)}
      +hxb = {Nw.kept(cs, bs, 1, U32.add(Ls3.At(id), U32.add(9, Me.Bit(b))), x, tw, hx) : S.Note.is(bs, id, U32.add(9, Me.Bit(b)), x)}
      +hxm = {near.note(m1, bs, U32.add(Ls3.At(id), U32.add(9, Me.Bit(b))), x, K.p2.snd({W.Size(m1, 0) == W.Size(bs, 0) : Mu()}, Sc.Shared.same(m1, bs), Ew.marks.bufs(gv, fc, two, 1n+k, bs, m1, mk)), hxb) : S.Note.is(m1, id, U32.add(9, Me.Bit(b)), x)}
      +fi = Fo.fine(two, id, sm, fo)
      +nx = {Wy.unneeded(Gr.U(1n+k), vs, bs, x, r, Fo.mine(k, two, tn, id, b, x, vs, bs, v, r, sm, fi, bk, wh, vb, ho, hxb), sy) : {U32.is_ne(x, 0) == True{} : Bool}}
      +u17 = {Fo.link(gv, fc, two, k, cs, bs, m1, 17n, 1, sm, {==}, {==}, Nw.far(gv, fc, 17n, {==}), h8, mk, tw, v, vw, h17, u, vu) : S.Link.is(u, two, 17, 1)}
      +u102 = {Fo.link(gv, fc, two, k, cs, bs, m1, 102n, S.Bytes(id), sm, {==}, {==}, Et.high(gv, fc, h8), h8, mk, tw, v, vw, ho, u, vu) : S.Link.is(u, two, 102, S.Bytes(id))}
      Fo.passes(two, 1n+k, tn, b, p, U32.to_nat(Tk.Val(v, two, 20)), Tk.Val(v, two, 21), Tk.Val(v, two, 22), Tk.Val(v, two, G.At.ready()), fc, Tk.Val(v, two, 45), f, Tk.Val(v, two, 64), Tk.Val(v, two, 65), Tk.Val(v, two, 66), Tk.Val(v, two, 67), Tk.Val(v, two, 68), Tk.Val(v, two, 69), Tk.Val(v, two, 70), Tk.Val(v, two, 71), Tk.Val(v, two, 72), Tk.Val(v, two, 73), Tk.Val(v, two, 74), Tk.Val(v, two, 75), Tk.Val(v, two, 76), Tk.Val(v, two, 77), Tk.Val(v, two, 78), Tk.Val(v, two, 79), v0, v1, v2, v3, v4, v5, v6, v7, w, x, id, bw, e, xs, sa, gv, m1, vs, bs, hv,
        ((en, (sl, Ld.not.first(k, sl))), (sets(k, two, tn, b, p, fc, vs, bs, v, hpb, vb, h44, d1), ((Ln.fine(two, sm), fi), ((Fa.said(two, b, bs, G.At.pieces(), p, hpb), (Fa.said(two, b, bs, G.At.free.said(), f, hfb), (Lf.links(two, 1n+k, bs, v, sm, vb), (Lm.told(b, Gr.U(fc), 0n, Tk.Val(v, two, 64), Tk.Val(v, two, 65), v0, bs, cs, kb, a0), (Lm.told(b, Gr.U(fc), 1n, Tk.Val(v, two, 66), Tk.Val(v, two, 67), v1, bs, cs, kb, a1), (Lm.told(b, Gr.U(fc), 2n, Tk.Val(v, two, 68), Tk.Val(v, two, 69), v2, bs, cs, kb, a2), (Lm.told(b, Gr.U(fc), 3n, Tk.Val(v, two, 70), Tk.Val(v, two, 71), v3, bs, cs, kb, a3), (Lm.told(b, Gr.U(fc), 4n, Tk.Val(v, two, 72), Tk.Val(v, two, 73), v4, bs, cs, kb, a4), (Lm.told(b, Gr.U(fc), 5n, Tk.Val(v, two, 74), Tk.Val(v, two, 75), v5, bs, cs, kb, a5), (Lm.told(b, Gr.U(fc), 6n, Tk.Val(v, two, 76), Tk.Val(v, two, 77), v6, bs, cs, kb, a6), Lm.told(b, Gr.U(fc), 7n, Tk.Val(v, two, 78), Tk.Val(v, two, 79), v7, bs, cs, kb, a7))))))))))), (bo,
          (Fo.width(b, gv, fc, two, k, bs, m1, w, hl, ro, h8, mk, hwb), (nx, (Fo.words(two, 1n+k, id, b, x, m1, u, sm, vu, u17, u102, hxm), Lf.start(two, 1n+k, m1, u, sa, sm, vu, hs))))))))))

def small.of(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +vs: Xs(), +bs: Mm.Buffers, d: Fa.Decided(k, two, tn, b, vs, bs)) -> Sw.Small(two):
  match d:
    case Tuple{Tuple{_, Tuple{_, +sm}}, _}:
      sm

def with.start(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +f: U32, +w: U32, +id: Nat, +x: U32, +bw: U32, +e: U32, +xs: Xs(), +j: Nat, +gv: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +m1: Mm.Buffers, +v: Mm.Buffers, +ly: Rl.Layout, +cl: S.Cells, +re: N.Cells.real(ly, cs, cl), +wh: M.Whole(cs, 1), +no: N.Entries.noted(1n+j, 0n, v, two, N.Cells.notes(cl)), +h1: Gc.Le(1n+j, 8n), +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(two), +tw: Sv.Twin(cs, bs), +dc: Fa.Decided(k, two, tn, b, vs, bs), +sy: Wy.Says(Gr.U(1n+k), Me.St{vs, bs}), +hv: Bt.Vars.has(vs, G.Vars(), Ns.D(vs, G.Vars())), +h8: Gc.Le(Nat.add(gv, 1n+j), 8n), +mk: {Bt.Marked(gv, 1n+j, bs, two, 1n+k) == Some{m1} : Maybe<&2, Mm.Buffers>}, +fs: Fa.First(two, b, cs, p, f, w), +bo: Wm.Board(two, 1n+k, b, bw, e, xs, 1n+j, gv, vs, bs, m1), +vw: S.View.of(cs, 1n+k, two, v), +h44: S.Link.is(v, two, 44, Gr.U(1n+j)), +h17: S.Link.is(v, two, 17, 1), +ho: S.Link.is(v, two, 102, S.Bytes(id)), +hx: S.Note.is(cs, id, U32.add(9, Me.Bit(b)), x), +fo: A.Area.fits(A.Area{False{}, id, 12}), +u: Mm.Buffers, +vu: S.View.of(m1, 1n+k, two, u), h: Fa.First.word(u)) -> Fo.Some.end(two, 1n+k, tn, b, p, 1n+j, gv, vs, bs, m1):
  match h:
    case Tuple{+sa, +hs}:
      all(k, two, tn, b, p, f, w, id, x, bw, e, xs, 1n+j, gv, vs, bs, cs, m1, v, hl, ro, tw, dc, sy, hv, h8, mk, fs, bo, vw, h44, h17, ho, hx, fo, u, vu, sa, hs, Te.told(ly, cl, v, two, cs, b, 1n+j, 0n, re, wh, no, Lf.small(j, h1), {==}), Te.told(ly, cl, v, two, cs, b, 1n+j, 1n, re, wh, no, Lf.small(j, h1), {==}), Te.told(ly, cl, v, two, cs, b, 1n+j, 2n, re, wh, no, Lf.small(j, h1), {==}), Te.told(ly, cl, v, two, cs, b, 1n+j, 3n, re, wh, no, Lf.small(j, h1), {==}), Te.told(ly, cl, v, two, cs, b, 1n+j, 4n, re, wh, no, Lf.small(j, h1), {==}), Te.told(ly, cl, v, two, cs, b, 1n+j, 5n, re, wh, no, Lf.small(j, h1), {==}), Te.told(ly, cl, v, two, cs, b, 1n+j, 6n, re, wh, no, Lf.small(j, h1), {==}), Te.told(ly, cl, v, two, cs, b, 1n+j, 7n, re, wh, no, Lf.small(j, h1), {==}))

def with.view(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +f: U32, +w: U32, +id: Nat, +x: U32, +bw: U32, +e: U32, +xs: Xs(), +j: Nat, +gv: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +m1: Mm.Buffers, +v: Mm.Buffers, +ly: Rl.Layout, +cl: S.Cells, +re: N.Cells.real(ly, cs, cl), +wh: M.Whole(cs, 1), +no: N.Entries.noted(1n+j, 0n, v, two, N.Cells.notes(cl)), +h1: Gc.Le(1n+j, 8n), +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(two), +tw: Sv.Twin(cs, bs), +dc: Fa.Decided(k, two, tn, b, vs, bs), +sy: Wy.Says(Gr.U(1n+k), Me.St{vs, bs}), +hv: Bt.Vars.has(vs, G.Vars(), Ns.D(vs, G.Vars())), +h8: Gc.Le(Nat.add(gv, 1n+j), 8n), +mk: {Bt.Marked(gv, 1n+j, bs, two, 1n+k) == Some{m1} : Maybe<&2, Mm.Buffers>}, +fs: Fa.First(two, b, cs, p, f, w), +bo: Wm.Board(two, 1n+k, b, bw, e, xs, 1n+j, gv, vs, bs, m1), +vw: S.View.of(cs, 1n+k, two, v), +h44: S.Link.is(v, two, 44, Gr.U(1n+j)), +h17: S.Link.is(v, two, 17, 1), +ho: S.Link.is(v, two, 102, S.Bytes(id)), +hx: S.Note.is(cs, id, U32.add(9, Me.Bit(b)), x), +fo: A.Area.fits(A.Area{False{}, id, 12}), h: Hp.Ex(Mm.Buffers, u => S.View.of(m1, 1n+k, two, u))) -> Fo.Some.end(two, 1n+k, tn, b, p, 1n+j, gv, vs, bs, m1):
  match h:
    case Tuple{+u, +vu}:
      with.start(k, two, tn, b, p, f, w, id, x, bw, e, xs, j, gv, vs, bs, cs, m1, v, ly, cl, re, wh, no, h1, hl, ro, tw, dc, sy, hv, h8, mk, fs, bo, vw, h44, h17, ho, hx, fo, u, vu, Fa.word(two, 1n+k, m1, u, small.of(k, two, tn, b, vs, bs, dc), vu))

# The state opened
# ----------------

def pack(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +xv: Xs(), +p: U32, +fc: Nat, +v: Mm.Buffers, +m1: Mm.Buffers, +xb: Cn.Boards(xv, g, Me.Bit(c), e, wd, w0, cs), +hp: S.Link.is(cs, N.Prog.two(g), U32.add(G.At.pieces(), Me.Bit(Bool.not(c))), p), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +h44: S.Link.is(v, N.Prog.two(g), 44, Gr.U(fc)), +h8: Gc.Le(Nat.add(As.Gives(xv, 1n+k), fc), 8n), +mk: {Bt.Marked(As.Gives(xv, 1n+k), fc, bs, N.Prog.two(g), 1n+k) == Some{m1} : Maybe<&2, Mm.Buffers>}, h: Fo.Some.end(N.Prog.two(g), 1n+k, tn, Bool.not(c), p, fc, As.Gives(xv, 1n+k), vs, bs, m1)) -> Ec.Some.read(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn):
  match h:
    case Tuple{+rv, Tuple{+ys, Tuple{+go, +va}}}:
      (xv, (p, (fc, (ys, (Ep.Five(N.Prog.two(g), 1n+k, m1), ((xb, hp), (((v, (vw, h44)), Nw.swap(As.Gives(xv, 1n+k), fc, 8n, h8)), (m1, (rv, ((go, mk), ({==}, va)))))))))))

def board(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +xv: Xs(), +bw: U32, +fc: Nat, +m1: Mm.Buffers, +hl: Gc.Le(2n+k, 64n), +n64: Gc.Le(w0, 64n), +tw: Sv.Twin(cs, bs), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +sy: Wy.Says(Gr.U(1n+k), Me.St{vs, bs}), +rn: N.Read.now(N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, w0, N.All.tasks(a), cs), +sb: Bt.Slot.is(bs, N.Prog.two(g), 1n+k, Bt.Place(Bool.not(c), 0n), bw), +mk: {Bt.Marked(As.Gives(xv, 1n+k), fc, bs, N.Prog.two(g), 1n+k) == Some{m1} : Maybe<&2, Mm.Buffers>}, +rd: Wm.Read(k, N.Prog.two(g), Bool.not(c), e, Nat.min(wd, w0), vs, bs), d: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), xb: Cn.Boards(xv, g, Me.Bit(c), e, wd, w0, cs)) -> Wm.Board(N.Prog.two(g), 1n+k, Bool.not(c), bw, e, xv, fc, As.Gives(xv, 1n+k), vs, bs, m1):
  match d xb:
    case Tuple{Tuple{+en, Tuple{+sl, +sm}}, Tuple{Tuple{_, Tuple{_, +bk}}, Tuple{_, Tuple{Tuple{+c2, +c4}, Tuple{+ft, _}}}}} Tuple{+sh, +ln}:
      +two = N.Prog.two(g)
      +r = Le.room(vs, en)
      +s1 = {(%Eg.bit(c) : Bt.Shown(xv, 0n, cs, two, _, e); sh) : Bt.Shown(xv, 0n, cs, two, Bool.not(c), e)}
      +le = {(%Equal.sym(Nat, Ls4.Len(xv), Nat.min(wd, w0), ln) : Gc.Le(_, w0); Eg.min.r(wd, w0)) : Gc.Le(List.length(&2, U32, xv), w0)}
      +fa = {fair(g, q, s, c, e, wd, k, w0, N.All.tasks(a), cs, xv, sm, le, s1, rn) : Fair(Gr.Nth(1n+k, xv))}
      +kb = {Ks.flip(cs, bs, K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw)) : Ks.Same(bs, cs)}
      Ma2.board(k, two, tn, Bool.not(c), bw, e, xv, fc, vs, bs, m1, sl, r, Lv.placed(1n+k, vs, bs, two, tn, sl, r, c2, c4, ft), bk, sb, Sh.epoch(k, two, e, bs, sm, ep), K.le.trans(List.length(&2, U32, xv), w0, 64n, le, n64), hl, sy, Lm.shown(xv, 0n, two, Bool.not(c), e, bs, cs, kb, s1), mk,
        K.p2.fst(Gc.Le(As.Open(Gr.Nth(1n+k, xv)), 4n), {As.Free(Gr.Nth(1n+k, xv)) && Bool.not(Nat.is_eq(As.Open(Gr.Nth(1n+k, xv)), 0n)) == False{} : Bool}, fa), K.p2.snd(Gc.Le(As.Open(Gr.Nth(1n+k, xv)), 4n), {As.Free(Gr.Nth(1n+k, xv)) && Bool.not(Nat.is_eq(As.Open(Gr.Nth(1n+k, xv)), 0n)) == False{} : Bool}, fa), (%Equal.sym(Nat, Ls4.Len(xv), Nat.min(wd, w0), ln) : Wm.Read(k, two, Bool.not(c), e, _, vs, bs); rd))

def Opened(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +xv: Xs(), +id: Nat, +es: Es(), +v: Mm.Buffers, +ds: Es(), +os: Es()) -> Data:
  Gc.And(Gc.And(S.View.of(cs, 1n+k, N.Prog.two(g), v), Gc.And({es == Mk.On(ds, os) : Es()}, {S.Entries.open(ds) == Nil{} : List<&2, Nat>})), Gc.And(Gc.And(S.Link.is(v, N.Prog.two(g), 17, 1), Gc.And(S.Link.is(v, N.Prog.two(g), 65, 3), S.Link.is(v, N.Prog.two(g), 102, S.Bytes(id)))), Gc.And(Gc.And(S.Link.is(v, N.Prog.two(g), 44, Gr.U(1n+Mk.Len(ds))), Gc.Le(1n+Mk.Len(es), 8n)), Gc.And(S.Offers.at(es, v, N.Prog.two(g), Gr.U(66n)), S.Records.at(es, cl)))))

def at.most(+ds: Es(), +os: Es(), +es: Es(), +e: {es == Mk.On(ds, os) : Es()}, +h: Gc.Le(1n+Mk.Len(es), 8n)) -> Gc.Le(1n+Mk.Len(ds), 8n):
  +a = {(%e : Gc.Le(1n+Mk.Len(_), 8n); h) : Gc.Le(1n+Mk.Len(Mk.On(ds, os)), 8n)}
  +b = {(%Mk.len.on(ds, os) : Gc.Le(1n+_, 8n); a) : Gc.Le(1n+Nat.add(Mk.Len(ds), Mk.Len(os)), 8n)}
  K.le.trans(1n+Mk.Len(ds), 1n+Nat.add(Mk.Len(ds), Mk.Len(os)), 8n, K.le.add(Mk.Len(ds), Mk.Len(os)), b)

def marked(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +xv: Xs(), +p: U32, +f: U32, +w: U32, +x: U32, +bw: U32, +id: Nat, +es: Es(), +v: Mm.Buffers, +ds: Es(), +os: Es(), ca: Ec.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn), +xb: Cn.Boards(xv, g, Me.Bit(c), e, wd, w0, cs), +fs: Fa.First(N.Prog.two(g), Bool.not(c), cs, p, f, w), +sb: Bt.Slot.is(bs, N.Prog.two(g), 1n+k, Bt.Place(Bool.not(c), 0n), bw), +to: Qd.Told(N.Prog.layout(g), cl, id, es, cs), +hx: S.Note.is(cs, id, U32.add(9, Me.Bit(Bool.not(c))), x), +op: Opened(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, xv, id, es, v, ds, os), +hr: Gc.Le(Nat.add(As.Gives(xv, 1n+k), 1n+Mk.Len(ds)), 8n), h: Wb.Marked(As.Gives(xv, 1n+k), 1n+Mk.Len(ds), bs, N.Prog.two(g), 1n+k)) -> Ec.Some.read(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn):
  match ca fs to op h:
    case Tuple{Tuple{Tuple{+ro, Tuple{+hl, Tuple{+tw, Tuple{+ep, +kn}}}}, Tuple{Tuple{Tuple{_, +n64}, _}, Tuple{Tuple{+sm, Tuple{Tuple{+wh, _}, _}}, +mo}}}, Tuple{+dc, Tuple{+sy, +rd}}} Tuple{+hp, Tuple{+hf, +hw}} Tuple{+re, Tuple{+so, _}} Tuple{Tuple{+vw, Tuple{+ee, _}}, Tuple{Tuple{+h17, Tuple{+h65, +ho}}, Tuple{Tuple{+h44, +h8}, Tuple{+of, +rc}}}} Tuple{+m1, +mk}:
      pack(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, xv, p, 1n+Mk.Len(ds), v, m1, xb, hp, vw, h44, hr, mk,
        with.view(k, N.Prog.two(g), tn, Bool.not(c), p, f, w, id, x, bw, e, xv, Mk.Len(ds), As.Gives(xv, 1n+k), vs, bs, cs, m1, v, N.Prog.layout(g), cl, re, wh, noted(es, ds, os, v, N.Prog.two(g), cl, ee, h65, of, rc), at.most(ds, os, es, ee, h8), hl, ro, tw, dc, sy, Wd.vars(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, kn), hr, mk, (hp, (hf, hw)),
          board(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, xv, bw, 1n+Mk.Len(ds), m1, hl, n64, tw, ep, sy, Eg.reads(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, mo), sb, mk, rd, dc, xb), vw, h44, h17, ho, hx, Nr.fits(N.Prog.layout(g), cl, cs, id, re, wh, so),
          Fo.view(As.Gives(xv, 1n+k), 1n+Mk.Len(ds), N.Prog.two(g), k, cs, bs, m1, sm, mk, tw, v, vw)))

def firsts(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +ks: Ks.Same(cs, bs), ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), +rn: N.Read.now(N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, w0, N.All.tasks(a), cs)) -> Sh.Firsts(N.Prog.two(g), Bool.not(c), cs):
  match ho:
    case Tuple{_, Tuple{+fit, _}}:
      Sh.firsts(g, c, e, wd, w0, bs, cs, ks, Gv2.given(d, N.Prog.two(g), wd, bs, fit), Lj.firsts(g, q, s, c, e, wd, k, w0, N.All.tasks(a), cs, rn))

def word(+g: N.Prog, +cl: S.Cells, +cs: Mm.Buffers, +id: Nat, +es: Es(), +b: Bool, +wh: M.Whole(cs, 1), h: Qd.Told(N.Prog.layout(g), cl, id, es, cs)) -> Hp.Ex(U32, x => S.Note.is(cs, id, U32.add(9, Me.Bit(b)), x)):
  match h:
    case Tuple{+re, Tuple{+so, _}}:
      Oc.word(cs, cl, N.Prog.layout(g), id, b, so, re, wh)

def reads.with(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +xv: Xs(), +id: Nat, +es: Es(), +v: Mm.Buffers, +ds: Es(), +os: Es(), +ca: Ec.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn), +xb: Cn.Boards(xv, g, Me.Bit(c), e, wd, w0, cs), +to: Qd.Told(N.Prog.layout(g), cl, id, es, cs), +op: Opened(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, xv, id, es, v, ds, os), +hr: Gc.Le(Nat.add(As.Gives(xv, 1n+k), 1n+Mk.Len(ds)), 8n), +mk: Wb.Marked(As.Gives(xv, 1n+k), 1n+Mk.Len(ds), bs, N.Prog.two(g), 1n+k), sb: Hp.Ex(U32, x => Bt.Slot.is(bs, N.Prog.two(g), 1n+k, Bt.Place(Bool.not(c), 0n), x)), fs: Sh.Firsts(N.Prog.two(g), Bool.not(c), cs), hx: Hp.Ex(U32, x => S.Note.is(cs, id, U32.add(9, Me.Bit(Bool.not(c))), x))) -> Ec.Some.read(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn):
  match sb fs hx:
    case Tuple{+bw, +sl} Tuple{+p, Tuple{+f, Tuple{+w, +h}}} Tuple{+x, +nx}:
      marked(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, xv, p, f, w, x, bw, id, es, v, ds, os, ca, xb, h, sl, to, nx, op, hr, mk)

def opened(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +xv: Xs(), +v: Mm.Buffers, ca: Ec.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn), +et: {N.All.tasks(a) == Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys) : Ts()}, +xb: Cn.Boards(xv, g, Me.Bit(c), e, wd, w0, cs), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +h17: S.Link.is(v, N.Prog.two(g), 17, 1), +oa: S.Own.at(Some{S.Own{id, o, fs}}, v, N.Prog.two(g)), +of: S.Offers.at(es, v, N.Prog.two(g), Gr.U(66n)), +rc: S.Records.at(es, cl), co: N.Entries.count(v, N.Prog.two(g), 1n, es)) -> Ec.Some.read(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn):
  match ca oa co:
    case Tuple{Tuple{Tuple{+ro, Tuple{+hl, Tuple{+tw, +kn}}}, Tuple{+ho, Tuple{Tuple{+sm, Tuple{Tuple{+wh, +w6}, +wk}}, +mo}}}, Tuple{+dc, +sy}} Tuple{+a0, Tuple{+a1, +a2}} Tuple{+ds, Tuple{+os, Tuple{+ee, Tuple{+od, Tuple{_, Tuple{+h8, Tuple{+h44, _}}}}}}}:
      +vb = {Sv.view(1n+k, N.Prog.two(g), cs, bs, v, tw, vw) : S.View.of(bs, 1n+k, N.Prog.two(g), v)}
      +to = {Et.told.as(g, k, a, cl, cs, t, xs, ys, id, o, fs, cx, es, Et.has.of(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, mo), et) : Qd.Told(N.Prog.layout(g), cl, id, es, cs)}
      +hr = {room.for(As.Gives(xv, 1n+k), ds, os, es, ee, od, h8, K.p2.fst(Gc.Le(As.Gives(xv, 1n+k), List.length(&2, Nat, S.Entries.open(es))), Wb.Rows(As.Gives(xv, 1n+k), v, N.Prog.two(g), Bool.not(c)), Eg.takes.at(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, id, o, fs, cx, es, xv, ho, mo, sm, et, xb, v, vw))) : Gc.Le(Nat.add(As.Gives(xv, 1n+k), 1n+Mk.Len(ds)), 8n)}
      +mo1 = {((ro, (hl, (tw, kn))), (ho, ((sm, ((wh, w6), wk)), mo))) : Ec.Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl)}
      reads.with(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, xv, id, es, v, ds, os, (mo1, (dc, sy)), xb, to, ((vw, (ee, od)), ((h17, (a1, a2)), ((h44, h8), (of, rc)))), hr, Wb.marks(As.Gives(xv, 1n+k), 1n+Mk.Len(ds), bs, N.Prog.two(g), 1n+k, sm, hr, (v, vb)), Sh.place(k, N.Prog.two(g), Bool.not(c), bs, v, sm, vb),
        firsts(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), ho, Eg.reads(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, mo)), word(g, cl, cs, id, es, Bool.not(c), wh, to))

def task(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +xv: Xs(), +ca: Ec.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn), +et: {N.All.tasks(a) == Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys) : Ts()}, +xb: Cn.Boards(xv, g, Me.Bit(c), e, wd, w0, cs), h: N.Task.goes.far(Ca.Ix(b, j), g, e, S.Said.ids(N.All.said(a)), cl, cs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es))) -> Ec.Some.read(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn):
  match h:
    case Tuple{+rc, Tuple{+v, Tuple{+vw, Tuple{_, Tuple{Tuple{+h17, Tuple{+ec, _}}, Tuple{+sp, Tuple{_, +al}}}}}}}:
      +ow = {S.Own{id, o, fs} : S.Own}
      +gb = {Rt.far(Ca.Ix(b, j), g, 1n+k, ow, cx, es, cl, sp, v, al) : N.Lane.goes.far(Ca.Ix(b, j), g, 1n+k, Some{ow}, cx, es, cl, sp, v)}
      opened(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, t, xs, ys, id, o, fs, cx, es, xv, v, ca, et, xb, vw, h17, Et.finds(N.Prog.two(g), id, o, fs, es, v, Qt.finds(Ca.Ix(b, j), g, 1n+k, ow, cx, es, cl, sp, v, ec, gb)), K.p2.snd(N.Entries.count(v, N.Prog.two(g), 1n, es), S.Offers.at(es, v, N.Prog.two(g), Gr.U(66n)), Et.entries(Ca.Ix(b, j), g, 1n+k, ow, cx, es, cl, sp, v, gb)), rc,
        K.p2.fst(N.Entries.count(v, N.Prog.two(g), 1n, es), S.Offers.at(es, v, N.Prog.two(g), Gr.U(66n)), Et.entries(Ca.Ix(b, j), g, 1n+k, ow, cx, es, cl, sp, v, gb)))

def bit.two(c: Bool) -> S.Yes(U32.is_lt(Me.Bit(c), 2)):
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def boards(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, ca: Ec.Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl)) -> Hp.Ex(Xs(), xv => Cn.Boards(xv, g, Me.Bit(c), e, wd, w0, cs)):
  match ca:
    case Tuple{_, Tuple{_, Tuple{Tuple{+sm, _}, +mo}}}:
      Tu.words(g, q, s, Me.Bit(c), e, wd, w0, 1n+k, N.All.tasks(a), cs, sm, bit.two(c), Eg.reads(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, mo))

def reads.on(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +ca: Ec.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn), mi: Ec.Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, id, o, fs, cx, es), h: Hp.Ex(Xs(), xv => Cn.Boards(xv, g, Me.Bit(c), e, wd, w0, cs))) -> Ec.Some.read(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn):
  match mi h:
    case Tuple{+et, +go} Tuple{+xv, +xb}:
      task(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, t, xs, ys, id, o, fs, cx, es, xv, ca, et, xb, go)

def pre.of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, ca: Ec.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn)) -> Ec.Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl):
  match ca:
    case Tuple{+p, _}:
      p

# LEMMA
def reads() -> Ec.Reads.law():
  +g => +q => +s => +c => +e => +wd => +d => +k => +w0 => +most => +a => +j => +us => +vs => +bs => +cs => +b => +cl => +tn => +t => +xs => +ys => +id => +o => +fs => +cx => +es => +ca => mi => reads.on(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, t, xs, ys, id, o, fs, cx, es, ca, mi, boards(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, pre.of(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, ca)))
