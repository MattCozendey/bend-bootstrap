# The first lane away at the work of an offer: how its pass runs up to the end of its work
# ========================================================================================
#
# From what the lane has (lanes_away_known.bend), when the state says that it works for an offer (Works of ./lanes_away_task.bend): the words of its slice (LEMMA has of ./lanes_away_own.bend), the offers that it gives (./lanes_away_gives.bend),
# and the first half of Work.start. Cases 8, 9 and 10 of handover/away/table.txt begin with it.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/proofs/assign.bend as Aq
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_begin.bend as Ab
import ./lanes_away_deal.bend as Ae
import ./lanes_away_few_open.bend as Fo
import ./lanes_away_first.bend as As
import ./lanes_away_front.bend as Af
import ./lanes_away_gives.bend as Gi
import ./lanes_away_goes.bend as Ag
import ./lanes_away_half.bend as Ah
import ./lanes_away_kept.bend as Kp
import ./lanes_away_known.bend as Ak
import ./lanes_away_look.bend as Al
import ./lanes_away_none.bend as No
import ./lanes_away_opened.bend as Ao
import ./lanes_away_own.bend as Ow
import ./lanes_away_reads.bend as Re
import ./lanes_away_state.bend as Ap
import ./lanes_away_task.bend as At
import ./lanes_away_went.bend as An
import ./lanes_away_words.bend as Aw
import ./lanes_boards.bend as Bs
import ./lanes_counted_proof.bend as Cp
import ./lanes_home_kept.bend as Hk
import ./lanes_idle_lane.bend as Il
import ./lanes_owner_start.bend as Lo
import ./lanes_lane_sets.bend as Ls
import ./lanes_away_saves.bend as Sv
import ./lanes_marks_shown.bend as Mk
import ./lanes_left_case.bend as Lc
import ./lanes_left_given.bend as Lg
import ./lanes_now.bend as N
import ./lanes_seen_entries.bend as Sn
import ./lanes_state.bend as S
import ./lanes_waits_rds.bend as Rd
import ./lanes_away_marks.bend as Am

def Xs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# The first half of the work
# --------------------------

# f: the offers before, n: those of this pass. ds: the memory with their marks
def Half(+two: Nat, +b: Bool, +pk: U32, +cl: U32, +k: Nat, +f: Nat, +ea: U32, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +ep: U32, +w: U32, +e: Lo.End, +kk: Nat, +cs: Mm.Buffers, +q: Bool, +fr: U32, +ws: Xs(), +ds: Mm.Buffers) -> Data:
  Gc.And(Af.Front(two, b, pk, Pt.Piece.of(cl), k, f, ea, rv, vs, bs, xs, ep, w, e, kk, cs, q, fr, ws), Gc.And({Bt.Marked(Aq.Gives(xs, 0n), f, cs, two, 0n) == Some{ds} : Maybe<&2, Mm.Buffers>}, Ah.Second(ws, cs, ds, Gr.U(Nat.add(f, Aq.Gives(xs, 0n))), two, b, pk, k, 0, ea, rv, q, fr, Pt.Piece.of(cl))))

def Halves(+two: Nat, +b: Bool, +pk: U32, +cl: U32, +k: Nat, +f: Nat, +ea: U32, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +ep: U32) -> Data:
  Hp.Ex(U32, w => Hp.Ex(Lo.End, e => Hp.Ex(Nat, kk => Hp.Ex(Mm.Buffers, cs => Hp.Ex(Bool, q => Hp.Ex(U32, fr => Hp.Ex(Xs(), ws => Hp.Ex(Mm.Buffers, ds => Half(two, b, pk, cl, k, f, ea, rv, vs, bs, xs, ep, w, e, kk, cs, q, fr, ws, ds)))))))))

def marked(+xs: Xs(), +f: Nat, +cs: Mm.Buffers, +two: Nat, +ds: Mm.Buffers, +pk: U32, h: As.Gives(xs, 0n, f, cs, two, ds, pk)) -> {Bt.Marked(Aq.Gives(xs, 0n), f, cs, two, 0n) == Some{ds} : Maybe<&2, Mm.Buffers>}:
  match h:
    case Tuple{_, Tuple{_, +m}}:
      m

def halves.to(+two: Nat, +b: Bool, +pk: U32, +cl: U32, +k: Nat, +f: Nat, +ea: U32, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +ep: U32, +w: U32, +e: Lo.End, +kk: Nat, +cs: Mm.Buffers, +q: Bool, +fr: U32, +ws: Xs(), +n64: Gc.Le(List.length(&2, U32, xs), 64n), +fo: Af.Front(two, b, pk, Pt.Piece.of(cl), k, f, ea, rv, vs, bs, xs, ep, w, e, kk, cs, q, fr, ws),
    h: Af.Front(two, b, pk, Pt.Piece.of(cl), k, f, ea, rv, vs, bs, xs, ep, w, e, kk, cs, q, fr, ws), m: Gi.Made(xs, f, cs, two, pk)) -> Halves(two, b, pk, cl, k, f, ea, rv, vs, bs, xs, ep):
  match h m:
    case Tuple{_, Tuple{Tuple{+rd, Tuple{+eh, +hf}}, Tuple{Tuple{+br, +sh}, Tuple{+se, +sw}}}} Tuple{+ds, +gv}:
      (w, (e, (kk, (cs, (q, (fr, (ws, (ds, (fo, (marked(xs, f, cs, two, ds, pk, gv), Ah.half(ws, cs, ds, xs, f, w, ep, two, b, pk, k, 0, ea, rv, q, fr, Pt.Piece.of(cl), eh, gv, n64, se, sw, br, sh, hf, rd)))))))))))

def near(+two: Nat, +b: Bool, +pk: U32, +pc: U32, +k: Nat, +f: Nat, +ea: U32, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +ep: U32, +w: U32, +e: Lo.End, +kk: Nat, +cs: Mm.Buffers, +q: Bool, +fr: U32, +ws: Xs(), h: Af.Front(two, b, pk, pc, k, f, ea, rv, vs, bs, xs, ep, w, e, kk, cs, q, fr, ws)) -> Kp.Near(e, kk, two, bs, cs):
  match h:
    case Tuple{Tuple{_, Tuple{_, +n}}, _}:
      n

# LEMMA
def halves(+two: Nat, +b: Bool, +pk: U32, +cl: U32, +k: Nat, +f: Nat, +ea: U32, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +ep: U32, +sm: Sw.Small(two), +lg: Hk.Long(two, bs), +n64: Gc.Le(List.length(&2, U32, xs), 64n), +h8: Gc.Le(Nat.add(Aq.Gives(xs, 0n), f), 8n), +g: Ag.NoGoes(xs, pk), +fw: Bs.Few(Gr.Nth(0n, xs)), h: An.Fronts(two, b, pk, cl, k, f, ea, rv, vs, bs, xs, ep)) -> Halves(two, b, pk, cl, k, f, ea, rv, vs, bs, xs, ep):
  match h:
    case Tuple{+w, Tuple{+e, Tuple{+kk, Tuple{+cs, Tuple{+q, Tuple{+fr, Tuple{+ws, +fo}}}}}}}:
      halves.to(two, b, pk, cl, k, f, ea, rv, vs, bs, xs, ep, w, e, kk, cs, q, fr, ws, n64, fo, fo,
        Gi.gives(xs, f, cs, two, pk, sm, h8, g, fw, Gi.view(e, kk, two, bs, cs, sm, near(two, b, pk, Pt.Piece.of(cl), k, f, ea, rv, vs, bs, xs, ep, w, e, kk, cs, q, fr, ws, fo), lg)))

# What the lane has
# -----------------

def once(a: S.All, h: S.All.once(a)) -> S.Yes(S.Nats.once(S.Tasks.lanes(N.All.tasks(a)))):
  match a h:
    case S.All{+ts, +ss, _} Tuple{_, Tuple{_, Tuple{+o, _}}}:
      o

def once.of(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +cl: S.Cells, +us: Mm.Buffers, +p: U32, +k: U32, +d: U32, h: N.Others.now.far(i, N.Turn{g, q, s, r, e, w}, 0n, a, N.All.tasks(a), cl, us, p, k, d)) -> S.Yes(S.Nats.once(S.Tasks.lanes(N.All.tasks(a)))):
  match h:
    case Tuple{Tuple{_, Tuple{_, +o}}, _}:
      once(a, o)

def notes(+a: S.All, +g: N.Prog, +cs: S.Cells, +us: Mm.Buffers, h: Rd.State(a, g, cs, us)) -> Cp.Notes(a, cs, N.Prog.layout(g), us):
  match h:
    case Tuple{+n, _}:
      n

def quiet(+a: S.All, +g: N.Prog, +cs: S.Cells, +us: Mm.Buffers, h: Rd.State(a, g, cs, us)) -> N.Records.quiet(S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a)), us):
  match h:
    case Tuple{_, +q}:
      q

# the word 44 is the number of the offers
def count(+two: Nat, +us: Mm.Buffers, +m: U32, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +f: U32, +l: S.Link.is(us, two, 44, f), h: Sv.Same(two, us, m, jo, se, rd, fc, rp)) -> {fc == f : U32}:
  match h:
    case Tuple{_, Tuple{_, Tuple{+a, _}}}:
      No.one(two, us, 44, fc, f, a, l)

def vars(+m: Nat, +f: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +vs: Xs(), +z: {fc == Gr.U(f) : U32}, h: L.Has.all(Ls.Loads(m, jo, se, rd, fc, rp), vs)) -> L.Has.all(Ab.Vars(m, f, rd), vs):
  match h:
    case Tuple{+a, Tuple{_, Tuple{_, Tuple{+d, Tuple{+e, _}}}}}:
      (a, ((%z : Bt.Vars.has(vs, G.Fc(), _); e), (d, Unit{})))

# The pass, up to the end of its work
# -----------------------------------

# id: the offer of its work
def Busies(+two: Nat, +r: U32, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +a: S.All, +pk: U32, +cl: U32, +gr: U32, +xs: Xs(), +m: Nat) -> Data:
  Hp.Ex(Nat, id => Hp.Ex(Nat, f => Hp.Ex(U32, rv => Gc.And(Gc.And({S.Nats.has(S.Tasks.owns(N.All.tasks(a)), id) == True{} : Bool}, Ow.Six(two, us, id)), Gc.And(Gc.Le(Nat.add(Aq.Gives(xs, 0n), f), 8n), Halves(two, Ao.Reads(r), pk, cl, m, f, gr, rv, vs, bs, xs, e))))))

# what the boards give: how long they are, that the lane gives few, and that it takes none
def Deals(+xs: Xs(), +pk: U32, +es: Es()) -> Data:
  Gc.And(Gc.And(Gc.Le(List.length(&2, U32, xs), 64n), Ag.NoGoes(xs, pk)), Gc.And(Bs.Few(Gr.Nth(0n, xs)), Gc.Le(Aq.Gives(xs, 0n), List.length(&2, Nat, S.Entries.open(es)))))

def works(+two: Nat, +us: Mm.Buffers, +id: Nat, h: Ow.Six(two, us, id)) -> Ag.Has(two, us):
  match h:
    case Tuple{Tuple{+l, _}, _}:
      (1, (l, {==}))

def deals(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +us: Mm.Buffers, +pk: U32, +xs: Xs(), +cl: S.Cells, +o: S.Own, +p: S.Point, +es: Es(), +sm: Sw.Small(N.Prog.two(g)), +h1: Gc.Le(1n, w), +hw: Gc.Le(w, 64n), +lg: Hk.Long(N.Prog.two(g), bs), +eb: {N.Other(r) == Me.Bit(Ao.Reads(r)) : U32}, +wr: Aw.Wrote(N.Prog.two(g), bs, us), +sh: N.Shows(xs, bs, N.Prog.two(g), N.Other(r), e), +ln: {List.length(&2, U32, xs) == Nat.min(w, w0) : Nat},
    +on: S.Yes(S.Nats.once(S.Tasks.lanes(N.All.tasks(a)))), +i: N.Task.in(N.All.tasks(a), Fo.Mine(Some{o}, p, es)), +si: Ow.Six(N.Prog.two(g), us, Ow.Id(o)), +rn: N.Read.now(N.Turn{g, q, s, r, e, w}, 0n, w0, N.All.tasks(a), us), +dl: N.Deal.now(N.Turn{g, q, s, r, e, w}, 0n, w0, N.All.tasks(a), cl, us)) -> Deals(xs, pk, es):
  +two = N.Prog.two(g)
  +ls = {Ae.len(xs, w, w0, ln, hw) : Gc.And(Gc.Le(List.length(&2, U32, xs), 64n), Gc.Le(List.length(&2, U32, xs), w0))}
  +l6 = {K.p2.fst(Gc.Le(List.length(&2, U32, xs), 64n), Gc.Le(List.length(&2, U32, xs), w0), ls) : Gc.Le(List.length(&2, U32, xs), 64n)}
  +lw = {K.p2.snd(Gc.Le(List.length(&2, U32, xs), 64n), Gc.Le(List.length(&2, U32, xs), w0), ls) : Gc.Le(List.length(&2, U32, xs), w0)}
  +su = {Ae.shown(xs, two, r, e, bs, us, sm, Af.fit(two, bs, lg), wr, l6, sh) : N.Shows(xs, us, two, N.Other(r), e)}
  ((l6, Ag.not(g, q, s, r, e, w, cl, us, sm, N.All.tasks(a), xs, pk, Inr{works(two, us, Ow.Id(o), si)}, Ae.taker(g, q, s, r, e, w, w0, xs, cl, us, N.All.tasks(a), h1, ln, su, dl))),
    (Ae.few(g, q, s, r, e, w, w0, xs, us, N.All.tasks(a), 0n, sm, lw, eb, su, rn), Gi.less(g, q, s, r, e, w, w0, xs, us, N.All.tasks(a), Some{o}, p, es, sm, h1, lw, eb, su, on, i, rn)))

# the entries as the lane reads them, in the memory of the pass
def seens(+es: Es(), +f: Nat, +id: Nat, +two: Nat, +w: Nat, +bs: Mm.Buffers, +us: Mm.Buffers, +b: Bool, +e: U32, +said: List<&2, Nat>, +sm: Sw.Small(two), +gv: Lg.Given(two, w, bs), +wr: Aw.Wrote(two, bs, us), +h8: Gc.Le(f, 8n), +hf: Gc.Le(f, Nat.add(List.length(&2, S.Entry, es), 1n)), +kn: Sn.Knowns(es, us, said), +hs: Mk.Held(es, 1n, us, two, 0n), +si: Ow.Six(two, us, id)) -> Ow.Seen(es, Gr.U(f), bs, two, b, said):
  Re.reads(es, Gr.U(f), two, bs, us, b, said, sm, wr, Ow.seens(es, f, id, two, us, b, said, Il.small(f, K.le.trans(1n+f, 9n, 64n, h8, {==})), hf, kn, hs, si, Re.theres(8n, 0n, two, bs, us, sm, {==}, wr, Ab.theres(two, w, bs, gv))))

def busy.on(+two: Nat, +w: Nat, +w0: Nat, +tn: U32, +r: U32, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +a: S.All, +pk: U32, +cl: U32, +gr: U32, +xs: Xs(), +m: Nat, +f: Nat, +rd: U32, +id: Nat, +es: Es(), +said: List<&2, Nat>, +sm: Sw.Small(two), +lg: Hk.Long(two, bs), +hw: Gc.Le(w, 64n), +mi: Ao.Mine(two, w, tn, Ao.Reads(r), pk, cl, gr, vs, bs), +en: L.Has.all(Ab.Vars(m, f, rd), vs), +bf: Ak.Before(two, w, w0, r, e, vs, bs, xs), +ow: {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), id) == True{} : Bool}, +si: Ow.Six(two, us, id),
    +h8: Gc.Le(Nat.add(Aq.Gives(xs, 0n), f), 8n), d: Deals(xs, pk, es), se: Ow.Seen(es, Gr.U(f), bs, two, Ao.Reads(r), said)) -> Busies(two, r, e, vs, bs, us, a, pk, cl, gr, xs, m):
  match d se:
    case Tuple{Tuple{+l6, +ng}, Tuple{+fw, _}} Tuple{+sn, Tuple{+sq, _}}:
      +rv = {D.Readies(8n, 0n, sn, Gr.U(f), rd) : U32}
      (id, (f, (rv, ((ow, si), (h8, halves(two, Ao.Reads(r), pk, cl, m, f, gr, rv, vs, bs, xs, e, sm, lg, l6, h8, ng, fw, An.went(two, w, w0, tn, r, e, pk, cl, gr, m, f, rd, vs, bs, xs, sn, hw, mi, en, sq, bf)))))))

def busy.fits(+two: Nat, +w: Nat, +w0: Nat, +tn: U32, +r: U32, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +v: Mm.Buffers, +a: S.All, +pk: U32, +cl: U32, +gr: U32, +xs: Xs(), +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +id: Nat, +es: Es(), +said: List<&2, Nat>, +sm: Sw.Small(two), +lg: Hk.Long(two, bs), +hw: Gc.Le(w, 64n), +gv: Lg.Given(two, w, bs), +mi: Ao.Mine(two, w, tn, Ao.Reads(r), pk, cl, gr, vs, bs), +lo: L.Has.all(Ls.Loads(m, jo, se, rd, fc, rp), vs), +sa: Sv.Same(two, us, U32.from_nat(m), jo, se, rd, fc, rp), +bf: Ak.Before(two, w, w0, r, e, vs, bs, xs),
    +wr: Aw.Wrote(two, bs, us), +ow: {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), id) == True{} : Bool}, +si: Ow.Six(two, us, id), +vw: S.View.of(us, 0n, two, v), +kn: Sn.Knowns(es, us, said), +hs: Mk.Held(es, 1n, us, two, 0n), +d: Deals(xs, pk, es), h: Fo.Fits(v, two, 1n, Aq.Gives(xs, 0n), es)) -> Busies(two, r, e, vs, bs, us, a, pk, cl, gr, xs, m):
  match h:
    case Tuple{+f, Tuple{+l, Tuple{+h8, +hf}}}:
      +f8 = {K.le.trans(f, Nat.add(Aq.Gives(xs, 0n), f), 8n, K.le.right(Aq.Gives(xs, 0n), f), h8) : Gc.Le(f, 8n)}
      +z = {count(two, us, U32.from_nat(m), jo, se, rd, fc, rp, Gr.U(f), Aw.seen(two, us, v, 44n, 44, Gr.U(f), sm, vw, {==}, l), sa) : {fc == Gr.U(f) : U32}}
      busy.on(two, w, w0, tn, r, e, vs, bs, us, a, pk, cl, gr, xs, m, f, rd, id, es, said, sm, lg, hw, mi, vars(m, f, jo, se, rd, fc, rp, vs, z, lo), bf, ow, si, h8, d, seens(es, f, id, two, w, bs, us, Ao.Reads(r), e, said, sm, gv, wr, f8, hf, kn, hs, si))

def least(+xs: Xs(), +pk: U32, +es: Es(), h: Deals(xs, pk, es)) -> Gc.Le(Aq.Gives(xs, 0n), List.length(&2, Nat, S.Entries.open(es))):
  match h:
    case Tuple{_, Tuple{_, +l}}:
      l

def busy.go(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +tn: U32, +pk: U32, +cl: U32, +gr: U32, +xs: Xs(), +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +o: S.Own, +c: Ss.Call, +es: Es(), +h1: Gc.Le(1n, w), +mi: Ao.Mine(N.Prog.two(g), w, tn, Ao.Reads(r), pk, cl, gr, vs, bs), +eb: {N.Other(r) == Me.Bit(Ao.Reads(r)) : U32}, +wr: Aw.Wrote(N.Prog.two(g), bs, us), +gv: Lg.Given(N.Prog.two(g), w, bs),
    +lo: L.Has.all(Ls.Loads(m, jo, se, rd, fc, rp), vs), +sa: Sv.Same(N.Prog.two(g), us, U32.from_nat(m), jo, se, rd, fc, rp), +bf: Ak.Before(N.Prog.two(g), w, w0, r, e, vs, bs, xs), +ti: N.Task.in(N.All.tasks(a), Fo.Mine(Some{o}, S.Point.call{c}, es)), +ow: {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), Ow.Id(o)) == True{} : Bool}, b: Ak.Before(N.Prog.two(g), w, w0, r, e, vs, bs, xs), p: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us), h: Ow.Words(N.Prog.two(g), us, e, o, es, S.Said.ids(N.All.said(a)))) -> Busies(N.Prog.two(g), r, e, vs, bs, us, a, pk, cl, gr, xs, m):
  match b p h:
    case Tuple{Tuple{Tuple{+lg, _}, _}, Tuple{_, Tuple{+sh, Tuple{+ln, _}}}} Tuple{+cs, Tuple{+p0, Tuple{+k0, Tuple{+d0, Tuple{+x0, Tuple{_, Tuple{Tuple{+ot, _}, Tuple{Tuple{+rn, Tuple{+dl, _}}, _}}}}}}}} Tuple{+si, Tuple{Tuple{+hs, _}, Tuple{+v, Tuple{+vw, Tuple{+ec, _}}}}}:
      +two = N.Prog.two(g)
      +sm = {Ab.small(two, w, bs, gv) : Sw.Small(two)}
      +hw = {No.wides(two, w, bs, gv) : Gc.Le(w, 64n)}
      +ds = {deals(g, q, s, r, e, w, w0, a, bs, us, pk, xs, cs, o, S.Point.call{c}, es, sm, h1, hw, lg, eb, wr, sh, ln, once.of(i, g, q, s, r, e, w, a, cs, us, k0, d0, x0, ot), ti, si, rn, dl) : Deals(xs, pk, es)}
      +st = {Lc.state(i, g, q, s, r, e, w, 0n, a, N.All.tasks(a), cs, us, k0, d0, x0, Al.size(us, bs, two, w, wr, gv), ot) : Rd.State(a, g, cs, us)}
      busy.fits(two, w, w0, tn, r, e, vs, bs, us, v, a, pk, cl, gr, xs, m, jo, se, rd, fc, rp, Ow.Id(o), es, S.Said.ids(N.All.said(a)), sm, lg, hw, gv, mi, lo, sa, bf, wr, ow, si, vw,
        Sn.knowns(es, a, cs, N.Prog.layout(g), us, S.Said.ids(N.All.said(a)), notes(a, g, cs, us, st), quiet(a, g, cs, us, st), Rd.wants(N.All.tasks(a), Some{o}, S.Hand.runs{0n}, S.Point.call{c}, es, ti)), hs, ds, Fo.fits(v, two, 1n, Aq.Gives(xs, 0n), es, least(xs, pk, es, ds), ec))

def own.in(+a: S.All, o: S.Own, +p: S.Point, +es: Es(), h: N.Task.in(N.All.tasks(a), Fo.Mine(Some{o}, p, es))) -> {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), Ow.Id(o)) == True{} : Bool}:
  match o h:
    case S.Own{+id, +of, +fs} h:
      Am.owns(N.All.tasks(a), id, of, fs, S.Hand.runs{0n}, p, es, h)

def busy.task(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +tn: U32, +pk: U32, +cl: U32, +gr: U32, +xs: Xs(), +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +cs: S.Cells, +z: S.Task, +h1: Gc.Le(1n, w), +mi: Ao.Mine(N.Prog.two(g), w, tn, Ao.Reads(r), pk, cl, gr, vs, bs), +eb: {N.Other(r) == Me.Bit(Ao.Reads(r)) : U32}, +wr: Aw.Wrote(N.Prog.two(g), bs, us), +pa: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us), +gv: Lg.Given(N.Prog.two(g), w, bs),
    +ti: N.Task.in(N.All.tasks(a), z), t: Ow.Has(i, g, e, S.Said.ids(N.All.said(a)), cs, us, z), h: Ak.Words(N.Prog.two(g), w, w0, r, e, vs, bs, us, xs, m, jo, se, rd, fc, rp)) -> Busies(N.Prog.two(g), r, e, vs, bs, us, a, pk, cl, gr, xs, m):
  match t h:
    case Tuple{+o, Tuple{+c, Tuple{+es, Tuple{+ez, +ws}}}} Tuple{Tuple{Tuple{+lo, _}, +sa}, +bf}:
      +tj = {(%ez : N.Task.in(N.All.tasks(a), _); ti) : N.Task.in(N.All.tasks(a), Fo.Mine(Some{o}, S.Point.call{c}, es))}
      busy.go(i, g, q, s, r, e, w, w0, a, vs, bs, us, tn, pk, cl, gr, xs, m, jo, se, rd, fc, rp, o, c, es, h1, mi, eb, wr, gv, lo, sa, bf, tj, own.in(a, o, S.Point.call{c}, es, tj), bf, pa, ws)

# LEMMA
def busy(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +tn: U32, +pk: U32, +cl: U32, +gr: U32, +xs: Xs(), +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +cs: S.Cells, +z: S.Task, +h1: Gc.Le(1n, w), +mi: Ao.Mine(N.Prog.two(g), w, tn, Ao.Reads(r), pk, cl, gr, vs, bs), +eb: {N.Other(r) == Me.Bit(Ao.Reads(r)) : U32}, +wr: Aw.Wrote(N.Prog.two(g), bs, us), +pa: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us), +gv: Lg.Given(N.Prog.two(g), w, bs),
    +ti: N.Task.in(N.All.tasks(a), z), +t: At.Works(i, g, e, S.Said.ids(N.All.said(a)), cs, us, z), +h: Ak.Words(N.Prog.two(g), w, w0, r, e, vs, bs, us, xs, m, jo, se, rd, fc, rp)) -> Busies(N.Prog.two(g), r, e, vs, bs, us, a, pk, cl, gr, xs, m):
  busy.task(i, g, q, s, r, e, w, w0, a, vs, bs, us, tn, pk, cl, gr, xs, m, jo, se, rd, fc, rp, cs, z, h1, mi, eb, wr, pa, gv, ti, Ow.has(i, g, e, S.Said.ids(N.All.said(a)), cs, us, z, Ab.small(N.Prog.two(g), w, bs, gv), t), h)
