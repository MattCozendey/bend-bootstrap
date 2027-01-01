# The first lane away waits for a record: its pass
# ================================================
#
# From the state (Leaves of ./lanes_away_task.bend, in any of the two banks) to the landing. Such a lane offers nothing and takes nothing, so the first half of Work.start only reads.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/assign.bend as Aq
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/leave_end_text.bend as Y
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/work_away_pass.bend as Wp
import ../../Machine/proofs/work_start.bend as Ws
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_begin.bend as Ab
import ./lanes_away_busy.bend as Bu
import ./lanes_away_deal.bend as Ad
import ./lanes_away_deal.bend as Ae
import ./lanes_away_done.bend as Dn
import ./lanes_away_front.bend as Af
import ./lanes_away_goes.bend as Ag
import ./lanes_away_kept.bend as Ak
import ./lanes_away_known.bend as Kw0
import ./lanes_away_leave_end.bend as Ld
import ./lanes_away_leave_seen.bend as Lv
import ./lanes_away_left_lands.bend as Ll
import ./lanes_away_left_ran.bend as Lr2
import ./lanes_away_left_records.bend as Rs
import ./lanes_away_look.bend as Al
import ./lanes_away_marks.bend as Mr
import ./lanes_away_middle.bend as Am
import ./lanes_away_needs.bend as Ne
import ./lanes_away_none.bend as No
import ./lanes_away_onward.bend as On
import ./lanes_away_opened.bend as Ao
import ./lanes_away_reads.bend as Rd
import ./lanes_away_room.bend as Rm
import ./lanes_away_same.bend as Sa
import ./lanes_away_saves.bend as Sv
import ./lanes_away_split.bend as As
import ./lanes_away_state.bend as Ap
import ./lanes_away_task.bend as At
import ./lanes_away_wants.bend as Wn
import ./lanes_away_went.bend as An
import ./lanes_away_words.bend as Aw
import ./lanes_away_worked.bend as Wv
import ./lanes_boards.bend as Bs
import ./lanes_first_words.bend as Fw
import ./lanes_home_kept.bend as Hk
import ./lanes_idle_lane.bend as Il
import ./lanes_lane_sets.bend as Ls
import ./lanes_left_found.bend as Lf0
import ./lanes_left_reads.bend as Lrd
import ./lanes_left_records.bend as Re
import ./lanes_left_state.bend as Lst
import ./lanes_left_watch.bend as Wa
import ./lanes_main.bend as M
import ./lanes_make_places.bend as Mp
import ./lanes_noted_left.bend as Nd
import ./lanes_now.bend as N
import ./lanes_owner_start.bend as Lo
import ./lanes_owner_writes.bend as Lw
import ./lanes_state.bend as S
import ./lanes_works_board.bend as Wb

def Xs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def Ts() -> Data:
  List<&2, S.Task>

# The place of the last entry is none that the pass writes
# --------------------------------------------------------

def Out(+j: Nat, +two: Nat) -> Data:
  Gc.And({Fw.Misses(Aw.Pl(), Fw.Spot.link{Gr.U(Nat.add(64n, Nat.double(j)))}) == True{} : Bool}, Gc.And({Fw.Misses(Lw.Marks.places(), Fw.Spot.link{Gr.U(Nat.add(64n, Nat.double(j)))}) == True{} : Bool}, {A.Has(Ak.Rs(two), 1n, Gr.U(Nat.add(64n, Nat.double(j)))) == True{} : Bool}))

def out(j: Nat, +two: Nat, h: Gc.Le(1n+j, 8n)) -> Out(j, two):
  match j h:
    case 0n _:
      ({==}, ({==}, {==}))
    case 1n+(0n) _:
      ({==}, ({==}, {==}))
    case 1n+(1n+(0n)) _:
      ({==}, ({==}, {==}))
    case 1n+(1n+(1n+(0n))) _:
      ({==}, ({==}, {==}))
    case 1n+(1n+(1n+(1n+(0n)))) _:
      ({==}, ({==}, {==}))
    case 1n+(1n+(1n+(1n+(1n+(0n))))) _:
      ({==}, ({==}, {==}))
    case 1n+(1n+(1n+(1n+(1n+(1n+(0n)))))) _:
      ({==}, ({==}, {==}))
    case 1n+(1n+(1n+(1n+(1n+(1n+(1n+(0n))))))) _:
      ({==}, ({==}, {==}))
    case 1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(+m)))))))) h:
      K.ff(Out(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(m)))))))), two), h)

def free.many(j: Nat, +two: Nat, +c1: Bool, +c2: Bool, +c3: Bool, +c4: Bool, +lv: U32, +x: U32, h: Gc.Le(1n+j, 8n)) -> Ak.Free(Lo.End.many{c1, c2, c3, c4, lv, x}, two, Gr.U(Nat.add(64n, Nat.double(j)))):
  match j h:
    case 0n _:
      {==}
    case 1n+(0n) _:
      {==}
    case 1n+(1n+(0n)) _:
      {==}
    case 1n+(1n+(1n+(0n))) _:
      {==}
    case 1n+(1n+(1n+(1n+(0n)))) _:
      {==}
    case 1n+(1n+(1n+(1n+(1n+(0n))))) _:
      {==}
    case 1n+(1n+(1n+(1n+(1n+(1n+(0n)))))) _:
      {==}
    case 1n+(1n+(1n+(1n+(1n+(1n+(1n+(0n))))))) _:
      {==}
    case 1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(+m)))))))) h:
      K.ff(Ak.Free(Lo.End.many{c1, c2, c3, c4, lv, x}, two, Gr.U(Nat.add(64n, Nat.double(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(m)))))))))))), h)

def free(e: Lo.End, +j: Nat, +two: Nat, +h8: Gc.Le(1n+j, 8n), h: {Am.Many(e) == True{} : Bool}) -> Ak.Free(e, two, Gr.U(Nat.add(64n, Nat.double(j)))):
  match e h:
    case Lo.End.many{+c1, +c2, +c3, +c4, +lv, +x} _:
      free.many(j, two, c1, c2, c3, c4, lv, x, h8)
    case Lo.End.plain{} h:
      K.ff(Ak.Free(Lo.End.plain{}, two, Gr.U(Nat.add(64n, Nat.double(j)))), h)
    case Lo.End.asked{+how, +cl} h:
      K.ff(Ak.Free(Lo.End.asked{how, cl}, two, Gr.U(Nat.add(64n, Nat.double(j)))), h)

# What the state says of the lane
# -------------------------------

# pg: the pages of the memory. j: the entries before the last one
def Lane(+two: Nat, +b: Bool, +us: Mm.Buffers, +pg: Nat, +j: Nat, +own: Nat, +id: Nat) -> Data:
  Gc.And(Gc.And(Gc.And(S.Link.is(us, two, 17, 4), S.Link.is(us, two, Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id))), Gc.And(S.Link.is(us, two, 20, Gr.U(1n+j)), Gc.And(S.Link.is(us, two, 44, Gr.U(1n+j)), S.Link.is(us, two, G.At.own(), S.Bytes(own))))),
    Gc.And(Gc.And(Lrd.Flags(us, id, b), Lv.Seens(two, us, b, Gr.U(1n+j))), Gc.And(Gc.Le(1n+j, 8n), Gc.And({Nat.is_eq(own, id) == False{} : Bool}, Rm.Found(us, pg)))))

def regs(+n: Lr.Nums, s: S.Space, +v: Mm.Buffers, h: Wa.Regs(n, v, s)) -> Rm.Two.words(v, s):
  match s h:
    case S.Space{+start, _, +base, _, _, _} Tuple{+a, +b}:
      (Mp.low(n, start, v, 20n, a), Mp.low(n, base, v, 27n, b))

def small(+n: Nat, +h: Gc.Le(n, 8n)) -> Se.Small(n):
  Il.small(n, K.le.trans(1n+n, 9n, 64n, h, {==}))

def lane.of(+g: N.Prog, +b: Bool, +cs: S.Cells, +us: Mm.Buffers, +v: Mm.Buffers, +own: Maybe<&2, S.Own>, +id: Nat, +j: Nat, +pg: Nat, +sm: Sw.Small(N.Prog.two(g)), +wh: M.Whole(us, 1), +sz: Nd.Sized(us, pg), +re: N.Cells.real(N.Prog.layout(g), us, cs), +vw: S.View.of(us, 0n, N.Prog.two(g), v), +lf: Lf0.Left(us, v, N.Prog.two(g), N.Cells.notes(cs), j, id), l: Lf0.Left(us, v, N.Prog.two(g), N.Cells.notes(cs), j, id), h: Lst.Mine(g, own, 0n, id, cs, v)) ->
    Hp.Ex(Nat, i => Hp.Ex(S.Offer, o => Hp.Ex(S.Frames(), fs => Gc.And({own == Some{S.Own{i, o, fs}} : Maybe<&2, S.Own>}, Lane(N.Prog.two(g), b, us, pg, j, i, id))))):
  match l h:
    case Tuple{Tuple{+h8, +a17}, Tuple{Tuple{+a20, +a44}, Tuple{+al, Tuple{_, Tuple{+en, _}}}}} Tuple{+i, Tuple{+o, Tuple{+fs, Tuple{+s, Tuple{+eo, Tuple{+ao, Tuple{+ne, Tuple{+sp, +rg}}}}}}}}:
      +two = N.Prog.two(g)
      (i, (o, (fs, (eo, (((Aw.seen(two, us, v, 17n, 17, 4, sm, vw, {==}, a17), Aw.seen(two, us, v, Nat.add(64n, Nat.double(j)), Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id), sm, vw, {==}, al)), (Aw.seen(two, us, v, 20n, 20, Gr.U(1n+j), sm, vw, {==}, a20), (Aw.seen(two, us, v, 44n, 44, Gr.U(1n+j), sm, vw, {==}, a44), Aw.seen(two, us, v, 102n, 102, S.Bytes(i), sm, vw, {==}, ao)))),
        ((Lrd.flags(two, us, v, N.Cells.notes(cs), j, id, b, lf), Lv.seens(N.Prog.layout(g), cs, v, two, us, b, 1n+j, sm, vw, re, wh, en, small(1n+j, h8))), (h8, (ne, (s, (Rm.words.out(two, us, v, s, sm, vw, regs(N.Prog.nums(g), s, v, rg)), Wa.placed(N.Prog.layout(g), cs, us, 0n, s, pg, sz, re, sp)))))))))))

# What the boards give it
# -----------------------

def none.less(+xs: Xs(), +ts: Ts(), +ts0: Ts(), +e1: {S.Tasks.offers(ts0, 0n) == S.Tasks.offers(ts, 0n) : List<&2, Nat>}, +e2: {S.Tasks.offers(ts, 0n) == Nil{} : List<&2, Nat>}, +h: Gc.Le(Aq.Gives(xs, 0n), List.length(&2, Nat, S.Tasks.offers(ts0, 0n)))) -> Gc.Le(Aq.Gives(xs, 0n), 0n):
  (%Equal.trans(List<&2, Nat>, S.Tasks.offers(ts0, 0n), S.Tasks.offers(ts, 0n), Nil{}, e1, e2) : Gc.Le(Aq.Gives(xs, 0n), List.length(&2, Nat, _)); h)

def less(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +xs: Xs(), +us: Mm.Buffers, +ts: Ts(), +sm: Sw.Small(N.Prog.two(g)), +h1: Gc.Le(1n, w), +le: Gc.Le(List.length(&2, U32, xs), w0), +eb: {N.Other(r) == Me.Bit(Ao.Reads(r)) : U32}, +sh: N.Shows(xs, us, N.Prog.two(g), N.Other(r), e), +no: {S.Tasks.offers(ts, 0n) == Nil{} : List<&2, Nat>}, h: N.Read.now(N.Turn{g, q, s, r, e, w}, 0n, w0, ts, us)) -> Gc.Le(Aq.Gives(xs, 0n), 0n):
  match h:
    case Tuple{_, Tuple{_, Tuple{+ts0, Tuple{+bo, +sa}}}}:
      +b = Ao.Reads(r)
      none.less(xs, ts, ts0, Ad.same(w, ts0, ts, h1, sa), no, Wb.less(xs, e, ts0, us, N.Prog.two(g), 0n, b, Wb.seen(xs, 0n, w0, us, N.Prog.two(g), b, e, ts0, sm, le, (%eb : N.Boards.now(w0, us, N.Prog.two(g), _, e, ts0); bo), sh)))

def Deals(+xs: Xs(), +pk: U32) -> Data:
  Gc.And(Gc.And(Gc.Le(List.length(&2, U32, xs), 64n), Ag.NoGoes(xs, pk)), Gc.And(Bs.Few(Gr.Nth(0n, xs)), Gc.Le(Aq.Gives(xs, 0n), 0n)))

def deals.of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +us: Mm.Buffers, +pk: U32, +xs: Xs(), +cl: S.Cells, +sm: Sw.Small(N.Prog.two(g)), +h1: Gc.Le(1n, w), +hw: Gc.Le(w, 64n), +lg: Hk.Long(N.Prog.two(g), bs), +eb: {N.Other(r) == Me.Bit(Ao.Reads(r)) : U32}, +wr: Aw.Wrote(N.Prog.two(g), bs, us), +sh: N.Shows(xs, bs, N.Prog.two(g), N.Other(r), e), +ln: {List.length(&2, U32, xs) == Nat.min(w, w0) : Nat},
    +no: {S.Tasks.offers(N.All.tasks(a), 0n) == Nil{} : List<&2, Nat>}, +l17: S.Link.is(us, N.Prog.two(g), 17, 4), +rn: N.Read.now(N.Turn{g, q, s, r, e, w}, 0n, w0, N.All.tasks(a), us), +dl: N.Deal.now(N.Turn{g, q, s, r, e, w}, 0n, w0, N.All.tasks(a), cl, us)) -> Deals(xs, pk):
  +two = N.Prog.two(g)
  +ls = {Ae.len(xs, w, w0, ln, hw) : Gc.And(Gc.Le(List.length(&2, U32, xs), 64n), Gc.Le(List.length(&2, U32, xs), w0))}
  +l6 = {K.p2.fst(Gc.Le(List.length(&2, U32, xs), 64n), Gc.Le(List.length(&2, U32, xs), w0), ls) : Gc.Le(List.length(&2, U32, xs), 64n)}
  +lw = {K.p2.snd(Gc.Le(List.length(&2, U32, xs), 64n), Gc.Le(List.length(&2, U32, xs), w0), ls) : Gc.Le(List.length(&2, U32, xs), w0)}
  +su = {Ae.shown(xs, two, r, e, bs, us, sm, Af.fit(two, bs, lg), wr, l6, sh) : N.Shows(xs, us, two, N.Other(r), e)}
  ((l6, Ag.not(g, q, s, r, e, w, cl, us, sm, N.All.tasks(a), xs, pk, Inr{(4, (l17, {==}))}, Ae.taker(g, q, s, r, e, w, w0, xs, cl, us, N.All.tasks(a), h1, ln, su, dl))),
    (Ae.few(g, q, s, r, e, w, w0, xs, us, N.All.tasks(a), 0n, sm, lw, eb, su, rn), less(g, q, s, r, e, w, w0, xs, us, N.All.tasks(a), sm, h1, lw, eb, su, no, rn)))

def deals(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +pk: U32, +xs: Xs(), +own: Maybe<&2, S.Own>, +pt: S.Point, +es: Es(), +sm: Sw.Small(N.Prog.two(g)), +h1: Gc.Le(1n, w), +hw: Gc.Le(w, 64n), +eb: {N.Other(r) == Me.Bit(Ao.Reads(r)) : U32}, +wr: Aw.Wrote(N.Prog.two(g), bs, us), +ti: N.Task.in(N.All.tasks(a), Lv.Mine(own, pt, es)), +l17: S.Link.is(us, N.Prog.two(g), 17, 4),
    b: Kw0.Before(N.Prog.two(g), w, w0, r, e, vs, bs, xs), p: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us)) -> Deals(xs, pk):
  match b p:
    case Tuple{Tuple{Tuple{+lg, _}, _}, Tuple{_, Tuple{+sh, Tuple{+ln, _}}}} Tuple{+cs, Tuple{+p0, Tuple{+k0, Tuple{+d0, Tuple{+x0, Tuple{_, Tuple{Tuple{+ot, _}, Tuple{Tuple{+rn, Tuple{+dl, _}}, _}}}}}}}}:
      deals.of(g, q, s, r, e, w, w0, a, bs, us, pk, xs, cs, sm, h1, hw, lg, eb, wr, sh, ln, Lv.offers(N.All.tasks(a), own, pt, es, Bu.once.of(i, g, q, s, r, e, w, a, cs, us, k0, d0, x0, ot), ti), l17, rn, dl)

# Up to the end of the first half
# -------------------------------

def fits(+c: Nat, +n: Nat, +h8: Gc.Le(n, 8n), +h: Gc.Le(c, 0n)) -> Gc.Le(Nat.add(c, n), 8n):
  %Equal.sym(Nat, c, 0n, K.le.zero(c, h)) : Gc.Le(Nat.add(_, n), 8n)
  h8

def Halved(+two: Nat, +r: U32, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +pk: U32, +cl: U32, +gr: U32, +xs: Xs(), +m: Nat, +f: Nat) -> Data:
  Gc.And(Gc.Le(Nat.add(Aq.Gives(xs, 0n), f), 8n), Hp.Ex(U32, rv => Bu.Halves(two, Ao.Reads(r), pk, cl, m, f, gr, rv, vs, bs, xs, e)))

def halved(+two: Nat, +w: Nat, +w0: Nat, +tn: U32, +r: U32, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +pk: U32, +cl: U32, +gr: U32, +xs: Xs(), +m: Nat, +f: Nat, +rd: U32, +sm: Sw.Small(two), +lg: Hk.Long(two, bs), +hw: Gc.Le(w, 64n), +h8: Gc.Le(f, 8n), +mi: Ao.Mine(two, w, tn, Ao.Reads(r), pk, cl, gr, vs, bs), +va: L.Has.all(Ab.Vars(m, f, rd), vs), +bf: Kw0.Before(two, w, w0, r, e, vs, bs, xs), d: Deals(xs, pk), se: Lv.Seens(two, bs, Ao.Reads(r), Gr.U(f))) -> Halved(two, r, e, vs, bs, pk, cl, gr, xs, m, f):
  match d se:
    case Tuple{Tuple{+l6, +ng}, Tuple{+fw, +lz}} Tuple{+sn, +sq}:
      +rv = {D.Readies(8n, 0n, sn, Gr.U(f), rd) : U32}
      +hg = {fits(Aq.Gives(xs, 0n), f, h8, lz) : Gc.Le(Nat.add(Aq.Gives(xs, 0n), f), 8n)}
      (hg, (rv, Bu.halves(two, Ao.Reads(r), pk, cl, m, f, gr, rv, vs, bs, xs, e, sm, lg, l6, hg, ng, fw, An.went(two, w, w0, tn, r, e, pk, cl, gr, m, f, rd, vs, bs, xs, sn, hw, mi, va, sq, bf))))

def seens(+two: Nat, +w: Nat, +us: Mm.Buffers, +bs: Mm.Buffers, +b: Bool, +f: Nat, +sm: Sw.Small(two), +wr: Aw.Wrote(two, bs, us), h: Lv.Seens(two, us, b, Gr.U(f))) -> Lv.Seens(two, bs, b, Gr.U(f)):
  match h:
    case Tuple{+sn, +sq}:
      (sn, Rd.seens(8n, 0n, sn, two, bs, us, b, Gr.U(f), sm, {==}, wr, sq))

# Through it
# ----------

# the words of the lane in the memory bs of the pass
def Words(+two: Nat, +b: Bool, +bs: Mm.Buffers, +pg: Nat, +j: Nat, +own: Nat, +id: Nat, +gr: U32) -> Data:
  Gc.And(Gc.And(S.Link.is(bs, two, 17, 4), S.Link.is(bs, two, Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id))), Gc.And(Gc.And(S.Link.is(bs, two, G.At.own(), S.Bytes(own)), On.Solid(two, pg, bs)), Gc.And(S.Link.is(bs, two, G.At.ground(), gr), Wn.Has(bs, gr))))

def record(+two: Nat, +b: Bool, +en: Lo.End, +kk: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, +id: Nat, +z: U32, +y: U32, +lf: Bool, +t: U32, +sm: Sw.Small(two), +n: Ak.Near(en, kk, two, bs, cs), +wm: Mr.Wrote(two, cs, ds), h: Ld.Record(bs, id, b, z, y, lf, t)) -> Ld.Record(ds, id, b, z, y, lf, t):
  match h:
    case Tuple{Tuple{+a, +c}, Tuple{+d, +f}}:
      ((Mr.note(two, cs, ds, id, U32.add(2, Me.Bit(b)), z, wm, Ak.note(en, kk, two, id, U32.add(2, Me.Bit(b)), z, bs, cs, sm, n, a)), Mr.note(two, cs, ds, id, U32.add(2, Me.Bit(Bool.not(b))), y, wm, Ak.note(en, kk, two, id, U32.add(2, Me.Bit(Bool.not(b))), y, bs, cs, sm, n, c))), (Mr.note(two, cs, ds, id, U32.add(6, Me.Bit(b)), Me.Bit(lf), wm, Ak.note(en, kk, two, id, U32.add(6, Me.Bit(b)), Me.Bit(lf), bs, cs, sm, n, d)), Mr.note(two, cs, ds, id, U32.add(6, Me.Bit(Bool.not(b))), t, wm, Ak.note(en, kk, two, id, U32.add(6, Me.Bit(Bool.not(b))), t, bs, cs, sm, n, f))))

def over.to(+two: Nat, +b: Bool, +pk: U32, +cl: U32, +m: Nat, +f: Nat, +gr: U32, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +ep: U32, +wn: U32, +en: Lo.End, +kk: Nat, +cs: Mm.Buffers, +q: Bool, +fr: U32, +ws: Xs(), +ds: Mm.Buffers, +us: Xs(), +pg: Nat, +j: Nat, +own: Nat, +id: Nat, +rec: Nat, +x: U32, +idle: U32, +solo: U32, +u: U32, +sa: U32, +h: Y.Heard, +y: U32, +lf: Bool, +t: U32, +fc: U32, +sm: Sw.Small(two), +h8: Gc.Le(1n+j, 8n), +em: {U32.from_nat(m) == U32.from_nat(1n+j) : U32}, +pz: {U32.is_ne(pk, 0) == True{} : Bool}, +ru: Bt.Vars.has(vs, Ma.Run(), 1), +fo: Dn.Front(vs, bs, ws, cs), +e0: Wp.Seconds(0, ws, cs, us, ds), +hf: Bt.Vars.has(us, G.Fc(), fc), +rd: Am.Ready(two, b, pk, m, 0, gr, rv, q, fr, Pt.Piece.of(cl), us),
    +l17: S.Link.is(ds, two, 17, 4), +le: S.Link.is(ds, two, Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id)), +rc: Ld.Record(ds, id, b, Y.Heard.word(h), y, lf, t), +h0: Lr2.Stood(two, b, pk, own, rec, x, idle, solo, u, sa, gr, ds), +so: On.Solid(two, pg, ds), ap: Rs.Apart(two, own, id, rec), wi: Hp.Ex(U32, wd => S.Link.is(ds, two, U32.add(G.At.width(), Me.Bit(b)), wd))) -> Dn.Lands(two, vs, bs):
  match ap wi:
    case Tuple{Tuple{+ft, _}, Tuple{+ki, Tuple{+f1, +f2}}} Tuple{+wd, +lw}:
      Ll.lands(h, two, b, pk, own, rec, x, idle, solo, u, sa, gr, m, gr, rv, q, fr, Pt.Piece.of(cl), id, j, vs, bs, ws, cs, us, ds, 1n+j, pg, fc, wd, y, lf, t, sm, fo, ru, e0, pz, Ld.one(j), K.le.trans(1n+j, 8n, 24n, h8, {==}), em, hf, so, ft, ki, rd, h8, f1, f2, h0,
        Ld.asks(two, id, b, pk, m, gr, rv, q, fr, Pt.Piece.of(cl), us, ds, j, h, wd, y, lf, t, h8, em, l17, le, rc, lw, rd))

def long(+two: Nat, +pg: Nat, +bs: Mm.Buffers, h: On.Solid(two, pg, bs)) -> Hk.Long(two, bs):
  match h:
    case Tuple{_, Tuple{_, +l}}:
      l

def over(+two: Nat, +b: Bool, +pk: U32, +cl: U32, +m: Nat, +f: Nat, +gr: U32, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +ep: U32, +wn: U32, +en: Lo.End, +kk: Nat, +cs: Mm.Buffers, +q: Bool, +fr: U32, +ws: Xs(), +ds: Mm.Buffers, +pg: Nat, +j: Nat, +own: Nat, +id: Nat, +rec: Nat, +x: U32, +idle: U32, +solo: U32, +u: U32, +sa: U32, +h: Y.Heard, +y: U32, +lf: Bool, +t: U32, +sm: Sw.Small(two), +h8: Gc.Le(1n+j, 8n), +hg: Gc.Le(Nat.add(Aq.Gives(xs, 0n), f), 8n), +em: {U32.from_nat(m) == U32.from_nat(1n+j) : U32}, +pz: {U32.is_ne(pk, 0) == True{} : Bool}, +ru: Bt.Vars.has(vs, Ma.Run(), 1), +rg: {Me.Read(bs, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +nu: S.Note.is(bs, own, U32.add(9, Me.Bit(b)), u), +lk: Al.Look(two, bs, b, rec, x, idle, solo, pk), +rc: Ld.Record(bs, id, b, Y.Heard.word(h), y, lf, t), +ap: Rs.Apart(two, own, id, rec), +ou: Out(j, two), wo: Words(two, b, bs, pg, j, own, id, gr),
    +hh: Bu.Half(two, b, pk, cl, m, f, gr, rv, vs, bs, xs, ep, wn, en, kk, cs, q, fr, ws, ds), hl: Bu.Half(two, b, pk, cl, m, f, gr, rv, vs, bs, xs, ep, wn, en, kk, cs, q, fr, ws, ds)) -> Dn.Lands(two, vs, bs):
  match ou wo hl:
    case Tuple{_, Tuple{+o2, +o3}} Tuple{Tuple{+l17, +le}, Tuple{Tuple{+lo, +so}, Tuple{+lg, +ha}}} Tuple{+front, Tuple{+mk, Tuple{+us, Tuple{+run, Tuple{+hf, Tuple{_, +rd}}}}}}:
      +n = {Bu.near(two, b, pk, Pt.Piece.of(cl), m, f, gr, rv, vs, bs, xs, ep, wn, en, kk, cs, q, fr, ws, front) : Ak.Near(en, kk, two, bs, cs)}
      +mn = {Wv.many(two, b, pk, Pt.Piece.of(cl), m, f, gr, rv, vs, bs, xs, ep, wn, en, kk, cs, q, fr, ws, front) : {Am.Many(en) == True{} : Bool}}
      +fs = {Ak.frees(en, two, mn) : Ak.Frees(en, two)}
      +f2 = {K.p2.fst(Gc.And(Ak.Free(en, two, 17), Ak.Free(en, two, 102)), Gc.And(Gc.And(Ak.Free(en, two, 119), Ak.Free(en, two, 120)), Gc.And(Ak.Free(en, two, 121), Ak.Free(en, two, 122))), fs) : Gc.And(Ak.Free(en, two, 17), Ak.Free(en, two, 102))}
      +wm = {Mr.wrote(Aq.Gives(xs, 0n), f, two, cs, ds, hg, mk) : Mr.Wrote(two, cs, ds)}
      +sa2 = {Sa.then(bs, cs, ds, Sa.near(en, kk, two, bs, cs, sm, n), Sa.marks(two, cs, ds, sm, wm)) : Sa.Same(bs, ds)}
      +sd = {On.solid(two, pg, bs, ds, sa2, so) : On.Solid(two, pg, ds)}
      over.to(two, b, pk, cl, m, f, gr, rv, vs, bs, xs, ep, wn, en, kk, cs, q, fr, ws, ds, us, pg, j, own, id, rec, x, idle, solo, u, sa, h, y, lf, t, Gr.U(Nat.add(f, Aq.Gives(xs, 0n))), sm, h8, em, pz, ru, Dn.came(two, vs, bs, b, pk, cl, m, f, gr, rv, xs, ep, wn, en, kk, cs, q, fr, ws, ds, hh), Ws.goes.of(ws, cs, us, ds, 0, run), hf, rd,
        Mr.link(two, cs, ds, 17, 4, sm, {==}, wm, Ak.link(en, kk, two, 17n, 17, 4, bs, cs, sm, {==}, {==}, K.p2.fst(Ak.Free(en, two, 17), Ak.Free(en, two, 102), f2), n, l17)),
        Mr.link(two, cs, ds, Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id), sm, o2, wm, Ak.link(en, kk, two, Nat.add(64n, Nat.double(j)), Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id), bs, cs, sm, {==}, o3, free(en, j, two, h8, mn), n, le)),
        record(two, b, en, kk, bs, cs, ds, id, Y.Heard.word(h), y, lf, t, sm, n, wm, rc),
        ((Mr.look(two, b, rec, x, idle, solo, pk, cs, ds, sm, wm, Ak.look(en, kk, two, b, rec, x, idle, solo, pk, bs, cs, sm, n, fs, lk)), Wv.rich(two, gr, en, kk, bs, cs, ds, sm, mn, n, wm, lg, ha)), ((Mr.link(two, cs, ds, G.At.own(), S.Bytes(own), sm, {==}, wm, Ak.link(en, kk, two, 102n, G.At.own(), S.Bytes(own), bs, cs, sm, {==}, {==}, K.p2.snd(Ak.Free(en, two, 17), Ak.Free(en, two, 102), f2), n, lo)), Mr.note(two, cs, ds, own, U32.add(9, Me.Bit(b)), u, wm, Ak.note(en, kk, two, own, U32.add(9, Me.Bit(b)), u, bs, cs, sm, n, nu))), Mr.reg(two, cs, ds, sa, sm, wm, Ak.reg(en, kk, two, sa, bs, cs, sm, n, rg)))),
        sd, ap, Ld.wide(b, two, ds, long(two, pg, ds, sd)))

# All together
# ------------

def some.half(+two: Nat, +b: Bool, +pk: U32, +cl: U32, +m: Nat, +f: Nat, +gr: U32, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +ep: U32, +pg: Nat, +j: Nat, +own: Nat, +id: Nat, +sm: Sw.Small(two), +h8: Gc.Le(1n+j, 8n), +hg: Gc.Le(Nat.add(Aq.Gives(xs, 0n), f), 8n), +em: {U32.from_nat(m) == U32.from_nat(1n+j) : U32}, +pz: {U32.is_ne(pk, 0) == True{} : Bool}, +ru: Bt.Vars.has(vs, Ma.Run(), 1), +wo: Words(two, b, bs, pg, j, own, id, gr),
    st: Hp.Ex(U32, sa => {Me.Read(bs, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}), re: Mr.Record(bs, b, own), rs: Rs.Reads(two, b, pk, own, id, bs), h: Bu.Halves(two, b, pk, cl, m, f, gr, rv, vs, bs, xs, ep)) -> Dn.Lands(two, vs, bs):
  match st re rs h:
    case Tuple{+sa, +rg} Tuple{_, Tuple{+u, +nu}} Tuple{+rec, Tuple{Tuple{+ap, Tuple{+x, Tuple{+idle, Tuple{+solo, +lk}}}}, Tuple{+hd, Tuple{+y, Tuple{+lf, Tuple{+t, +rc}}}}}} Tuple{+wn, Tuple{+en, Tuple{+kk, Tuple{+cs, Tuple{+q, Tuple{+fr, Tuple{+ws, Tuple{+ds, +hh}}}}}}}}:
      over(two, b, pk, cl, m, f, gr, rv, vs, bs, xs, ep, wn, en, kk, cs, q, fr, ws, ds, pg, j, own, id, rec, x, idle, solo, u, sa, hd, y, lf, t, sm, h8, hg, em, pz, ru, rg, nu, lk, rc, ap, out(j, two, h8), wo, hh, hh)

def halves(+two: Nat, +r: U32, +pk: U32, +cl: U32, +m: Nat, +f: Nat, +gr: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +ep: U32, +pg: Nat, +j: Nat, +own: Nat, +id: Nat, +sm: Sw.Small(two), +h8: Gc.Le(1n+j, 8n), +em: {U32.from_nat(m) == U32.from_nat(1n+j) : U32}, +pz: {U32.is_ne(pk, 0) == True{} : Bool}, +ru: Bt.Vars.has(vs, Ma.Run(), 1), +wo: Words(two, Ao.Reads(r), bs, pg, j, own, id, gr),
    +st: Hp.Ex(U32, sa => {Me.Read(bs, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}), +re: Mr.Record(bs, Ao.Reads(r), own), +rs: Rs.Reads(two, Ao.Reads(r), pk, own, id, bs), h: Halved(two, r, ep, vs, bs, pk, cl, gr, xs, m, f)) -> Dn.Lands(two, vs, bs):
  match h:
    case Tuple{+hg, Tuple{+rv, +hh}}:
      some.half(two, Ao.Reads(r), pk, cl, m, f, gr, rv, vs, bs, xs, ep, pg, j, own, id, sm, h8, hg, em, pz, ru, wo, st, re, rs, hh)

def found.in(+two: Nat, +pg: Nat, +bs: Mm.Buffers, h: On.Solid(two, pg, bs)) -> Rm.Found(bs, pg):
  Dn.found.of(two, pg, bs, h)

def paged(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +tn: U32, +pk: U32, +cl: U32, +gr: U32, +xs: Xs(), +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +qn: Nc.Beside, +fs: S.Frames(), +es: Es(), +pg: Nat, +j: Nat, +o1: S.Offer, +f1: S.Frames(), +i1: Nat, +h1: Gc.Le(1n, w), +mi: Ao.Mine(N.Prog.two(g), w, tn, Ao.Reads(r), pk, cl, gr, vs, bs), +eb: {N.Other(r) == Me.Bit(Ao.Reads(r)) : U32}, +wr: Aw.Wrote(N.Prog.two(g), bs, us), +pa: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us),
    +ti: N.Task.in(N.All.tasks(a), S.Task{own, S.Hand.leaves{0n}, S.Point.waits{id, o, qn, fs}, es}), +eo: {own == Some{S.Own{i1, o1, f1}} : Maybe<&2, S.Own>}, +lv: L.Has.all(Ls.Loads(m, jo, se, rd, fc, rp), vs), +sv: Sv.Same(N.Prog.two(g), us, U32.from_nat(m), jo, se, rd, fc, rp), +bf: Kw0.Before(N.Prog.two(g), w, w0, r, e, vs, bs, xs), +lo: Hk.Long(N.Prog.two(g), bs), +sz: Nd.Sized(bs, pg), hd: No.Had(N.Prog.two(g), w, bs, pk), b: As.Base.of(N.Prog.two(g), w, gr, vs, bs), h: Lane(N.Prog.two(g), Ao.Reads(r), us, pg, j, i1, id)) -> Dn.Lands(N.Prog.two(g), vs, bs):
  match hd b h:
    case Tuple{+gv, Tuple{+pz, +lp}} Tuple{_, Tuple{+ru, +lg}} Tuple{Tuple{Tuple{+l17, +le}, Tuple{+l20, Tuple{+l44, +lw}}}, Tuple{Tuple{+fl, +sn}, Tuple{+h8, Tuple{+ne, +fd}}}}:
      +two = N.Prog.two(g)
      +bk = Ao.Reads(r)
      +sm = {Ab.small(two, w, bs, gv) : Sw.Small(two)}
      +hw = {No.wides(two, w, bs, gv) : Gc.Le(w, 64n)}
      +sa = {Sa.wrote(two, bs, us, sm, wr) : Sa.Same(us, bs)}
      +so = {(Sa.found(pg, us, bs, sa, fd), (sz, lo)) : On.Solid(two, pg, bs)}
      +ow = {Re.owns(N.All.tasks(a), i1, o1, f1, S.Hand.leaves{0n}, S.Point.waits{id, o, qn, fs}, es, (%eo : N.Task.in(N.All.tasks(a), S.Task{_, S.Hand.leaves{0n}, S.Point.waits{id, o, qn, fs}, es}); ti)) : {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), i1) == True{} : Bool}}
      +em = {On.same(two, us, m, 1n+j, Dn.count(two, us, U32.from_nat(m), jo, se, rd, fc, rp, sv), l20) : {U32.from_nat(m) == U32.from_nat(1n+j) : U32}}
      +z = {Bu.count(two, us, U32.from_nat(m), jo, se, rd, fc, rp, Gr.U(1n+j), l44, sv) : {fc == Gr.U(1n+j) : U32}}
      halves(two, r, pk, cl, m, 1n+j, gr, vs, bs, xs, e, pg, j, i1, id, sm, h8, em, pz, ru,
        ((Aw.link(two, bs, us, 17, 4, sm, {==}, wr, l17), Aw.link(two, bs, us, Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id), sm, K.p2.fst({Fw.Misses(Aw.Pl(), Fw.Spot.link{Gr.U(Nat.add(64n, Nat.double(j)))}) == True{} : Bool}, Gc.And({Fw.Misses(Lw.Marks.places(), Fw.Spot.link{Gr.U(Nat.add(64n, Nat.double(j)))}) == True{} : Bool}, {A.Has(Ak.Rs(two), 1n, Gr.U(Nat.add(64n, Nat.double(j)))) == True{} : Bool}), out(j, two, h8)), wr, le)), ((Aw.link(two, bs, us, G.At.own(), S.Bytes(i1), sm, {==}, wr, lw), so), (lg, As.has(i, g, q, s, r, e, w, w0, a, bs, us, gr, sm, wr, lg, pa)))),
        Dn.start(bs, pg, found.in(two, pg, bs, so)), Ne.record(i, g, q, s, r, e, w, w0, a, us, bs, bk, i1, gv, wr, ow, pa),
        Rs.reads(i, g, q, s, r, e, w, w0, a, us, bs, pk, i1, own, id, o, qn, fs, es, gv, sm, wr, lp, ow, ne, fl, ti, pa),
        halved(two, w, w0, tn, r, e, vs, bs, pk, cl, gr, xs, m, 1n+j, rd, sm, lo, hw, h8, mi, Bu.vars(m, 1n+j, jo, se, rd, fc, rp, vs, z, lv), bf,
          deals(i, g, q, s, r, e, w, w0, a, vs, bs, us, pk, xs, own, S.Point.waits{id, o, qn, fs}, es, sm, h1, hw, eb, wr, ti, l17, bf, pa), seens(two, w, us, bs, bk, 1n+j, sm, wr, sn)))
