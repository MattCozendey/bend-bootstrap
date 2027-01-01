# The two records of the first lane at work: its own, and the one that its program waits for
# ==========================================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_opened.bend as Ao
import ./lanes_away_state.bend as Ap
import ./lanes_away_words.bend as Aw
import ./lanes_bridge.bend as Br
import ./lanes_left_given.bend as Lg
import ./lanes_main.bend as M
import ./lanes_note_areas.bend as Nr
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_table.bend as Tb
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Machine/proofs/work_away.bend as Wa
import ../../Machine/proofs/work_away_record.bend as Ar
import ./lanes_away_look.bend as Al
import ./lanes_away_marks.bend as Mr
import ./lanes_links.bend as Ln

def Kin(+two: Nat, +own: Nat, +rec: Nat) -> Data:
  Ar.Kin(Ln.Halves(two), own, rec)

# the areas of the links, and two records that are apart
def four(+two: Nat, +own: Nat, +rec: Nat, h: A.Areas.fine(Ln.Areas(Ln.Halves(two))), +fo: A.Area.fits(Nr.Rec(own)), +fr: A.Area.fits(Nr.Rec(rec)), +ap: {A.Area.apart(Nr.Rec(own), Nr.Rec(rec)) == True{} : Bool}) -> A.Areas.fine(Wa.Four(Ln.Halves(two), own, rec)):
  match h:
    case Tuple{+a, Tuple{Tuple{+c, _}, Tuple{+d, _}}}:
      (a, ((c, ({==}, ({==}, Unit{}))), (d, (({==}, ({==}, Unit{})), (fo, ((ap, Unit{}), (fr, (Unit{}, Unit{}))))))))

def kin.if(q: Bool, +y: Rt.Layout, +cl: S.Cells, +two: Nat, +own: Nat, +rec: Nat, +e: {Nat.is_eq(own, rec) == q : Bool}, +sm: Sw.Small(two), +h: S.Cells.fine(y, cl), +g: Gc.Spots.has(N.Cells.notes(cl), own, S.Record.words()), +i: Gc.Spots.has(N.Cells.notes(cl), rec, S.Record.words()), +fo: A.Area.fits(Nr.Rec(own)), +fr: A.Area.fits(Nr.Rec(rec))) -> Kin(two, own, rec):
  match q e:
    case True{} +e:
      Inr{K.eq.nat(own, rec, e)}
    case False{} +e:
      Inl{four(two, own, rec, Ln.fine(two, sm), fo, fr, Nr.apart(y, cl, own, rec, e, h, g, i))}

# THE LOOK, and the own record
def Needs(+two: Nat, +bs: Mm.Buffers, +b: Bool, +own: Nat, +pk: U32) -> Data:
  Hp.Ex(Nat, id => Hp.Ex(U32, x => Hp.Ex(U32, idle => Hp.Ex(U32, solo => Gc.And(Kin(two, own, id), Al.Look(two, bs, b, id, x, idle, solo, pk))))))

def put(+two: Nat, +bs: Mm.Buffers, +b: Bool, +own: Nat, +pk: U32, +id: Nat, +ki: Kin(two, own, id), +lw: S.Link.is(bs, two, G.At.wait(), S.Bytes(id)), +lp: S.Link.is(bs, two, G.At.park(), pk), +f: A.Area.fits(Nr.Rec(id)), n: Al.Says(bs, id, b), i: Lg.Known(two, bs, G.At.idle()), s: Lg.Known(two, bs, G.At.solo())) -> Needs(two, bs, b, own, pk):
  match n i s:
    case Tuple{+x, +nx} Tuple{+idle, +li} Tuple{+solo, +ls}:
      (id, (x, (idle, (solo, (ki, ((f, nx), ((lw, li), (ls, lp))))))))

def own.spot(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +cl: S.Cells, +us: Mm.Buffers, +p: U32, +k: U32, +d: U32, +id: Nat, +ow: {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), id) == True{} : Bool}, ot: N.Others.now.far(i, N.Turn{g, q, s, r, e, w}, 0n, a, N.All.tasks(a), cl, us, p, k, d)) -> Gc.And(S.Cells.fine(N.Prog.layout(g), cl), Gc.Spots.has(N.Cells.notes(cl), id, S.Record.words())):
  match ot:
    case Tuple{Tuple{Tuple{+cf, _}, _}, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{_, +no}, _}, _}}}}:
      (cf, Nr.noted(N.Numbers(a), N.Cells.notes(cl), id, no, Tb.has.left(S.Tasks.owns(N.All.tasks(a)), List.append(&2, Nat, S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a))), id, ow)))

def from(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +cl: S.Cells, +us: Mm.Buffers, +bs: Mm.Buffers, +p: U32, +k: U32, +d: U32, +pk: U32, +own: Nat, +id: Nat, +gv: Lg.Given(N.Prog.two(g), w, bs), +sm: Sw.Small(N.Prog.two(g)), +wr: Aw.Wrote(N.Prog.two(g), bs, us), +r2: S.Yes(U32.is_lt(r, 2)), +lp: S.Link.is(bs, N.Prog.two(g), G.At.park(), pk), +wa: {S.Nats.has(S.Tasks.wants(N.All.tasks(a)), id) == True{} : Bool}, +lw: S.Link.is(us, N.Prog.two(g), G.At.wait(), S.Bytes(id)), +ot: N.Others.now.far(i, N.Turn{g, q, s, r, e, w}, 0n, a, N.All.tasks(a), cl, us, p, k, d),
    h: Gc.And(Gc.Spots.has(N.Cells.notes(cl), id, S.Record.words()), N.Cells.real(N.Prog.layout(g), us, cl)), o: Gc.And(S.Cells.fine(N.Prog.layout(g), cl), Gc.Spots.has(N.Cells.notes(cl), own, S.Record.words()))) -> Needs(N.Prog.two(g), bs, Ao.Reads(r), own, pk):
  match h o:
    case Tuple{+sp, +re} Tuple{+cf, +so}:
      +two = N.Prog.two(g)
      +wh = {Al.size(us, bs, two, w, wr, gv) : M.Whole(us, 1)}
      +fr = {Nr.fits(N.Prog.layout(g), cl, us, id, re, wh, sp) : A.Area.fits(Nr.Rec(id))}
      +fo = {Nr.fits(N.Prog.layout(g), cl, us, own, re, wh, so) : A.Area.fits(Nr.Rec(own))}
      put(two, bs, Ao.Reads(r), own, pk, id, kin.if(Nat.is_eq(own, id), N.Prog.layout(g), cl, two, own, id, {==}, sm, cf, so, sp, fo, fr), Aw.link(two, bs, us, G.At.wait(), S.Bytes(id), sm, {==}, wr, lw), lp, fr,
        Al.moved(us, bs, two, id, Ao.Reads(r), wr, Al.says(i, g, q, s, r, U32.is_eq(r, 1), Equal.sym(U32, Me.Bit(U32.is_eq(r, 1)), r, Br.bit.of(r, r2)), e, w, a, N.All.tasks(a), cl, us, p, k, d, id, wh, sp, wa, ot)),
        Lg.link(two, w, bs, 121n, G.At.idle(), {==}, {==}, gv), Lg.link(two, w, bs, 122n, G.At.solo(), {==}, {==}, gv))

def wanted(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +cl: S.Cells, +us: Mm.Buffers, +bs: Mm.Buffers, +p: U32, +k: U32, +d: U32, +pk: U32, +own: Nat, +gv: Lg.Given(N.Prog.two(g), w, bs), +sm: Sw.Small(N.Prog.two(g)), +wr: Aw.Wrote(N.Prog.two(g), bs, us), +r2: S.Yes(U32.is_lt(r, 2)), +lp: S.Link.is(bs, N.Prog.two(g), G.At.park(), pk), +ow: {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), own) == True{} : Bool}, +ot: N.Others.now.far(i, N.Turn{g, q, s, r, e, w}, 0n, a, N.All.tasks(a), cl, us, p, k, d), h: Al.Waits(N.All.tasks(a), us, N.Prog.two(g))) -> Needs(N.Prog.two(g), bs, Ao.Reads(r), own, pk):
  match h:
    case (+id, (+wa, +lw)):
      from(i, g, q, s, r, e, w, a, cl, us, bs, p, k, d, pk, own, id, gv, sm, wr, r2, lp, wa, lw, ot, Al.spot(i, g, q, s, r, e, w, a, N.All.tasks(a), cl, us, p, k, d, id, wa, ot), own.spot(i, g, q, s, r, e, w, a, cl, us, p, k, d, own, ow, ot))

# LEMMA. own: an offer that a task owns
def needs(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +us: Mm.Buffers, +bs: Mm.Buffers, +pk: U32, +own: Nat, +gv: Lg.Given(N.Prog.two(g), w, bs), +sm: Sw.Small(N.Prog.two(g)), +wr: Aw.Wrote(N.Prog.two(g), bs, us), +lp: S.Link.is(bs, N.Prog.two(g), G.At.park(), pk), +ow: {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), own) == True{} : Bool}, h: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us)) -> Needs(N.Prog.two(g), bs, Ao.Reads(r), own, pk):
  match h:
    case (+cl, (+m, (+p, (+k, (+d, (+hd, (Tuple{+ot, _}, (_, Tuple{+r2, _})))))))):
      wanted(i, g, q, s, r, e, w, a, cl, us, bs, p, k, d, pk, own, gv, sm, wr, r2, lp, ow, ot, Al.waits(g, S.Said.ids(N.All.said(a)), cl, us, sm, N.All.tasks(a), m, hd))

# LEMMA. Its own record, which the word y of its bank is in
def record(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +us: Mm.Buffers, +bs: Mm.Buffers, +b: Bool, +own: Nat, +gv: Lg.Given(N.Prog.two(g), w, bs), +wr: Aw.Wrote(N.Prog.two(g), bs, us), +ow: {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), own) == True{} : Bool}, h: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us)) -> Mr.Record(bs, b, own):
  match h:
    case (+cl, (_, (+p, (+k, (+d, (_, (Tuple{+ot, _}, _))))))):
      Mr.record(i, g, q, s, r, e, w, a, cl, us, bs, p, k, d, b, own, gv, wr, ow, ot)
