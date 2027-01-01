# Where the pass of the first lane away lands when it is at the work of an offer (cases 8, 9 and 10)
# ==================================================================================================
#
# From Task of ./lanes_away_split.bend: Turned (Turns of ./lanes_away_law.bend, of the first lane), or Lands of ./lanes_away_over.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/assign.bend as Aq
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_begin.bend as Ab
import ./lanes_away_busy.bend as Bu
import ./lanes_away_counts.bend as Ac
import ./lanes_away_homes.bend as Ho
import ./lanes_away_known.bend as Ak
import ./lanes_away_kept.bend as Kp
import ./lanes_away_look.bend as Al
import ./lanes_away_marks.bend as Mr
import ./lanes_away_middle.bend as Am
import ./lanes_away_needs.bend as Ne
import ./lanes_away_none.bend as An
import ./lanes_away_onward.bend as On
import ./lanes_away_opened.bend as Ao
import ./lanes_away_over.bend as Av
import ./lanes_away_own.bend as Ow
import ./lanes_away_room.bend as Ar
import ./lanes_away_same.bend as Sa
import ./lanes_away_saves.bend as Sv
import ./lanes_away_split.bend as As
import ./lanes_away_state.bend as Ap
import ./lanes_away_task.bend as At
import ./lanes_away_turns.bend as Au
import ./lanes_away_wants.bend as Wn
import ./lanes_away_words.bend as Aw
import ./lanes_away_worked.bend as Wo
import ./lanes_home_kept.bend as Hk
import ./lanes_lane.bend as La
import ./lanes_left_given.bend as Lg
import ./lanes_main.bend as M
import ./lanes_note_areas.bend as Nr
import ./lanes_noted_left.bend as Nd
import ./lanes_now.bend as N
import ./lanes_room.bend as Ro2
import ./lanes_owner_start.bend as Lo
import ./lanes_room_rest.bend as Rr2
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

# The landing
# -----------

def Turned(+two: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(Xs(), ys => Hp.Ex(Mm.Buffers, es => Gc.And(Gc.And(Gc.And({Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs) == Some{Me.St{ys, es}} : End()}, Bt.Vars.has(vs, Ma.Run(), 1)), L.Has.all(Au.Rows(), ys)), Gc.And(Gc.And(Gc.Alt(Bt.Vars.has(ys, G.Late.var(), 0), Bt.Vars.has(ys, G.Late.var(), 1)), La.Wants(0n, two, Me.St{ys, es})),
    Gc.And({T.Code(G.Top(), 0, ys, es) == Some{Me.St{ys, es}} : End()}, Gc.And(L.Room(ys), Ag.Still(G.Group.slice(La.Phase.code()), 0, ys, es)))))))

def Lands(+two: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Gc.Alt(Turned(two, vs, bs), Av.Lands(two, vs, bs))

# v0, b0: what there is at Work.start
def Front(+vs: Xs(), +bs: Mm.Buffers, +v0: Xs(), +b0: Mm.Buffers) -> Data:
  {Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs) == T.Code(Dt.Rest(), 0, v0, b0) : End()}

def turned(+two: Nat, +vs: Xs(), +bs: Mm.Buffers, +v0: Xs(), +b0: Mm.Buffers, +fr: Front(vs, bs, v0, b0), +ru: Bt.Vars.has(vs, Ma.Run(), 1), h: Au.Lives(v0, b0, two)) -> Lands(two, vs, bs):
  match h:
    case Tuple{+ys, Tuple{+es, Tuple{Tuple{+run, +rs}, more}}}:
      Inl{(ys, (es, (((Equal.trans(End(), Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs), T.Code(Dt.Rest(), 0, v0, b0), Some{Me.St{ys, es}}, fr, run), ru), rs), more)))}

def homed(+two: Nat, +vs: Xs(), +bs: Mm.Buffers, +v0: Xs(), +b0: Mm.Buffers, +fr: Front(vs, bs, v0, b0), +ru: Bt.Vars.has(vs, Ma.Run(), 1), h: Ho.Comes(v0, b0, two)) -> Lands(two, vs, bs):
  match h:
    case Tuple{+ys, Tuple{+es, Tuple{+run, more}}}:
      Inr{Inr{(ys, (es, ((Equal.trans(End(), Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs), T.Code(Dt.Rest(), 0, v0, b0), Some{Me.St{ys, es}}, fr, run), ru), more)))}}

def failed(+two: Nat, +vs: Xs(), +bs: Mm.Buffers, +v0: Xs(), +b0: Mm.Buffers, +fr: Front(vs, bs, v0, b0), +ru: Bt.Vars.has(vs, Ma.Run(), 1), h: Wo.Fails(v0, b0)) -> Lands(two, vs, bs):
  match h:
    case Tuple{+ys, Tuple{+es, Tuple{+run, +rn}}}:
      Inr{Inl{(ru, (ys, (es, (Equal.trans(End(), Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs), T.Code(Dt.Rest(), 0, v0, b0), Some{Me.St{ys, es}}, fr, run), rn))))}}

# The second half
# ---------------

def ends.aged(+two: Nat, +b: Bool, +pk: U32, +w: Bool, +own: Nat, +m: Nat, +g: Nat, +n: Nat, +p: Nat, +ea: U32, +rv: U32, +fr: U32, +pc: U32, +fc: U32, +vs: Xs(), +bs: Mm.Buffers, +v0: Xs(), +b0: Mm.Buffers, +us: Xs(), +ds: Mm.Buffers, +sm: Sw.Small(two), +h1: Gc.Le(1n, n), +h24: Gc.Le(n, 24n), +em: {U32.from_nat(m) == U32.from_nat(n) : U32}, +fo: Front(vs, bs, v0, b0), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +hf: Bt.Vars.has(us, G.Fc(), fc), +so: On.Solid(two, p, ds), +rd: Am.Aged(two, b, pk, m, g, 0, ea, rv, w, fr, pc, us),
    h: Wo.Ends(v0, b0, us, ds, two, b, pk, w, own)) -> Lands(two, vs, bs):
  match h:
    case Inl{x}:
      failed(two, vs, bs, v0, b0, fo, ru, x)
    case Inr{Inl{x}}:
      homed(two, vs, bs, v0, b0, fo, ru, x)
    case Inr{Inr{+x}}:
      turned(two, vs, bs, v0, b0, fo, ru, On.onward(v0, b0, us, ds, two, b, pk, w, own, m, g, n, p, ea, rv, fr, pc, fc, sm, h1, h24, em, hf, so, x, rd))

def ends(+two: Nat, +b: Bool, +pk: U32, +w: Bool, +own: Nat, +m: Nat, +n: Nat, +p: Nat, +ea: U32, +rv: U32, +fr: U32, +pc: U32, +fc: U32, +vs: Xs(), +bs: Mm.Buffers, +v0: Xs(), +b0: Mm.Buffers, +us: Xs(), +ds: Mm.Buffers, +sm: Sw.Small(two), +h1: Gc.Le(1n, n), +h24: Gc.Le(n, 24n), +em: {U32.from_nat(m) == U32.from_nat(n) : U32}, +fo: Front(vs, bs, v0, b0), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +hf: Bt.Vars.has(us, G.Fc(), fc), +so: On.Solid(two, p, ds), +rd: Am.Ready(two, b, pk, m, 0, ea, rv, w, fr, pc, us),
    h: Wo.Ends(v0, b0, us, ds, two, b, pk, w, own)) -> Lands(two, vs, bs):
  ends.aged(two, b, pk, w, own, m, m, n, p, ea, rv, fr, pc, fc, vs, bs, v0, b0, us, ds, sm, h1, h24, em, fo, ru, hf, so, rd, h)

def came(+two: Nat, +vs: Xs(), +bs: Mm.Buffers, +b: Bool, +pk: U32, +cl: U32, +k: Nat, +f: Nat, +ea: U32, +rv: U32, +xs: Xs(), +ep: U32, +w: U32, +e: Lo.End, +kk: Nat, +cs: Mm.Buffers, +q: Bool, +fr: U32, +ws: Xs(), +ds: Mm.Buffers, h: Bu.Half(two, b, pk, cl, k, f, ea, rv, vs, bs, xs, ep, w, e, kk, cs, q, fr, ws, ds)) -> Front(vs, bs, ws, cs):
  match h:
    case Tuple{+fo, _}:
      K.p2.fst(Front(vs, bs, ws, cs), Gc.And({Am.Many(e) == True{} : Bool}, Kp.Near(e, kk, two, bs, cs)), Av.came(two, b, pk, Pt.Piece.of(cl), k, f, ea, rv, vs, bs, xs, ep, w, e, kk, cs, q, fr, ws, fo))

def worked(+two: Nat, +b: Bool, +pk: U32, +cl: U32, +m: Nat, +n: Nat, +p: Nat, +ea: U32, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +ep: U32, +own: Nat, +sm: Sw.Small(two), +h1: Gc.Le(1n, n), +h24: Gc.Le(n, 24n), +em: {U32.from_nat(m) == U32.from_nat(n) : U32}, +ru: Bt.Vars.has(vs, Ma.Run(), 1), +so: On.Solid(two, p, bs), h: Wo.Worked(two, b, pk, cl, m, ea, rv, vs, bs, xs, ep, own)) -> Lands(two, vs, bs):
  match h:
    case Tuple{+f, Tuple{+w, Tuple{+e, Tuple{+kk, Tuple{+cs, Tuple{+q, Tuple{+fr, Tuple{+ws, Tuple{+ds, Tuple{+hh, Tuple{+us, Tuple{Tuple{+hf, Tuple{_, +rd}}, Tuple{+sa, +en}}}}}}}}}}}}}:
      ends(two, b, pk, q, own, m, n, p, ea, rv, fr, Pt.Piece.of(cl), Gr.U(Nat.add(f, Aq.Gives(xs, 0n))), vs, bs, ws, cs, us, ds, sm, h1, h24, em, came(two, vs, bs, b, pk, cl, m, f, ea, rv, xs, ep, w, e, kk, cs, q, fr, ws, ds, hh), ru, hf, On.solid(two, p, bs, ds, sa, so), rd, en)

# The state
# ---------

# the start of its room, as the word 40 has it
def start(+bs: Mm.Buffers, +p: Nat, h: Ar.Found(bs, p)) -> Hp.Ex(U32, sa => {Me.Read(bs, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}):
  match h:
    case Tuple{S.Space{+start, _, _, _, _, _}, Tuple{Tuple{+r, _}, _}}:
      (S.Bytes(start), r)

def halves(+two: Nat, +b: Bool, +pk: U32, +cl: U32, +m: Nat, +f: Nat, +n: Nat, +p: Nat, +ea: U32, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +ep: U32, +own: Nat, +sm: Sw.Small(two), +h8: Gc.Le(Nat.add(Aq.Gives(xs, 0n), f), 8n), +h1: Gc.Le(1n, n), +h24: Gc.Le(n, 24n), +em: {U32.from_nat(m) == U32.from_nat(n) : U32}, +ru: Bt.Vars.has(vs, Ma.Run(), 1), +so: On.Solid(two, p, bs), +pz: {U32.is_ne(pk, 0) == True{} : Bool}, +l17: S.Link.is(bs, two, 17, 1), +lo: S.Link.is(bs, two, G.At.own(), S.Bytes(own)), +lg: S.Link.is(bs, two, G.At.ground(), ea), +ha: Wn.Has(bs, ea),
    st: Hp.Ex(U32, sa => {Me.Read(bs, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}), re: Mr.Record(bs, b, own), ne: Ne.Needs(two, bs, b, own, pk), h: Bu.Halves(two, b, pk, cl, m, f, ea, rv, vs, bs, xs, ep)) -> Lands(two, vs, bs):
  match st re ne h:
    case Tuple{+sa, +rg} Tuple{+fo, Tuple{+y, +ny}} Tuple{+id, Tuple{+x, Tuple{+idle, Tuple{+solo, Tuple{+ki, +lk}}}}} Tuple{+w, Tuple{+e, Tuple{+kk, Tuple{+cs, Tuple{+q, Tuple{+fr, Tuple{+ws, Tuple{+ds, +hh}}}}}}}}:
      worked(two, b, pk, cl, m, n, p, ea, rv, vs, bs, xs, ep, own, sm, h1, h24, em, ru, so, Wo.over(two, b, pk, cl, m, f, ea, rv, vs, bs, xs, ep, w, e, kk, cs, q, fr, ws, ds, own, id, x, idle, solo, y, sa, ea, sm, h8, pz, l17, lo, fo, ny, rg, ki, lk, lg, ha, hh, hh))

def found.of(+two: Nat, +p: Nat, +bs: Mm.Buffers, h: On.Solid(two, p, bs)) -> Ar.Found(bs, p):
  (f, _) = h
  f

# own: the offer of its work
def six(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +pk: U32, +cl: U32, +gr: U32, +xs: Xs(), +m: Nat, +n: Nat, +p: Nat, +own: Nat, +f: Nat, +rv: U32, +gv: Lg.Given(N.Prog.two(g), w, bs), +pz: {U32.is_ne(pk, 0) == True{} : Bool}, +lp: S.Link.is(bs, N.Prog.two(g), G.At.park(), pk), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +lg: S.Link.is(bs, N.Prog.two(g), G.At.ground(), gr), +wr: Aw.Wrote(N.Prog.two(g), bs, us), +pa: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us),
    +h1: Gc.Le(1n, n), +h24: Gc.Le(n, 24n), +em: {U32.from_nat(m) == U32.from_nat(n) : U32}, +so: On.Solid(N.Prog.two(g), p, bs), +ow: {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), own) == True{} : Bool}, +h8: Gc.Le(Nat.add(Aq.Gives(xs, 0n), f), 8n), +hh: Bu.Halves(N.Prog.two(g), Ao.Reads(r), pk, cl, m, f, gr, rv, vs, bs, xs, e), h: Ow.Six(N.Prog.two(g), us, own)) -> Lands(N.Prog.two(g), vs, bs):
  match h:
    case Tuple{Tuple{+l17, _}, Tuple{_, Tuple{_, +lo}}}:
      +two = N.Prog.two(g)
      +b = Ao.Reads(r)
      +sm = {Ab.small(two, w, bs, gv) : Sw.Small(two)}
      halves(two, b, pk, cl, m, f, n, p, gr, rv, vs, bs, xs, e, own, sm, h8, h1, h24, em, ru, so, pz, Aw.link(two, bs, us, 17, 1, sm, {==}, wr, l17), Aw.link(two, bs, us, G.At.own(), S.Bytes(own), sm, {==}, wr, lo), lg, As.has(i, g, q, s, r, e, w, w0, a, bs, us, gr, sm, wr, lg, pa), start(bs, p, found.of(two, p, bs, so)),
        Ne.record(i, g, q, s, r, e, w, w0, a, us, bs, b, own, gv, wr, ow, pa), Ne.needs(i, g, q, s, r, e, w, w0, a, us, bs, pk, own, gv, sm, wr, lp, ow, pa), hh)

def busies(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +pk: U32, +cl: U32, +gr: U32, +xs: Xs(), +m: Nat, +n: Nat, +p: Nat, +gv: Lg.Given(N.Prog.two(g), w, bs), +pz: {U32.is_ne(pk, 0) == True{} : Bool}, +lp: S.Link.is(bs, N.Prog.two(g), G.At.park(), pk), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +lg: S.Link.is(bs, N.Prog.two(g), G.At.ground(), gr), +wr: Aw.Wrote(N.Prog.two(g), bs, us), +pa: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us),
    +h1: Gc.Le(1n, n), +h24: Gc.Le(n, 24n), +em: {U32.from_nat(m) == U32.from_nat(n) : U32}, +so: On.Solid(N.Prog.two(g), p, bs), h: Bu.Busies(N.Prog.two(g), r, e, vs, bs, us, a, pk, cl, gr, xs, m)) -> Lands(N.Prog.two(g), vs, bs):
  match h:
    case Tuple{+own, Tuple{+f, Tuple{+rv, Tuple{Tuple{+ow, +si}, Tuple{+h8, +hh}}}}}:
      six(i, g, q, s, r, e, w, w0, a, vs, bs, us, pk, cl, gr, xs, m, n, p, own, f, rv, gv, pz, lp, ru, lg, wr, pa, h1, h24, em, so, ow, h8, hh, si)

# The memory, and the entries
# ---------------------------

def whole(+two: Nat, +w: Nat, +bs: Mm.Buffers, h: Lg.Given(two, w, bs)) -> Hp.Ex(Nat, q => Nd.Sized(bs, q)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+wh, _}}}}}:
      Nd.pages(bs, wh)

def long(+two: Nat, +w: Nat, +w0: Nat, +r: U32, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), h: Ak.Before(two, w, w0, r, e, vs, bs, xs)) -> Hk.Long(two, bs):
  match h:
    case Tuple{Tuple{Tuple{+l, _}, _}, _}:
      l

def count(+two: Nat, +us: Mm.Buffers, +m: U32, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, h: Sv.Same(two, us, m, jo, se, rd, fc, rp)) -> S.Link.is(us, two, 20, m):
  match h:
    case Tuple{Tuple{+l, _}, _}:
      l

def solid(room: Ro2.Room.law(), +i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +e: U32, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +us: Mm.Buffers, +z: S.Task, +p: Nat, +sm: Sw.Small(N.Prog.two(g)), +wr: Aw.Wrote(N.Prog.two(g), bs, us), +lo: Hk.Long(N.Prog.two(g), bs), +sz: Nd.Sized(bs, p), +t: At.Works(i, g, e, S.Said.ids(N.All.said(a)), cs, us, z), ha: As.Cells.has(g, q, a, cs, us)) -> On.Solid(N.Prog.two(g), p, bs):
  match ha:
    case Tuple{+m, +st}:
      +sa = {Sa.wrote(N.Prog.two(g), bs, us, sm, wr) : Sa.Same(us, bs)}
      (Sa.found(p, us, bs, sa, Ar.found(room, i, g, q, e, S.Said.ids(N.All.said(a)), a, cs, us, m, z, p, sm, Sa.sized(p, bs, us, Sa.sym(us, bs, sa), sz), st, t)), (sz, lo))

def one(n: Nat) -> Gc.Le(1n, 1n+n):
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def full(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +pk: U32, +cl: U32, +gr: U32, +xs: Xs(), +m: Nat, +p: Nat, +gv: Lg.Given(N.Prog.two(g), w, bs), +pz: {U32.is_ne(pk, 0) == True{} : Bool}, +lp: S.Link.is(bs, N.Prog.two(g), G.At.park(), pk), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +lg: S.Link.is(bs, N.Prog.two(g), G.At.ground(), gr), +wr: Aw.Wrote(N.Prog.two(g), bs, us), +pa: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us),
    +l20: S.Link.is(us, N.Prog.two(g), 20, U32.from_nat(m)), +so: On.Solid(N.Prog.two(g), p, bs), +hb: Bu.Busies(N.Prog.two(g), r, e, vs, bs, us, a, pk, cl, gr, xs, m), h: Ac.Full(N.Prog.two(g), us)) -> Lands(N.Prog.two(g), vs, bs):
  match h:
    case Tuple{+n, Tuple{+l, +h24}}:
      busies(i, g, q, s, r, e, w, w0, a, vs, bs, us, pk, cl, gr, xs, m, 1n+n, p, gv, pz, lp, ru, lg, wr, pa, one(n), h24, On.same(N.Prog.two(g), us, m, 1n+n, l20, l), so, hb)

def paged(room: Ro2.Room.law(), +i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +tn: U32, +pk: U32, +cl: U32, +gr: U32, +xs: Xs(), +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: U32, +rp: U32, +cs: S.Cells, +z: S.Task, +h1: Gc.Le(1n, w), +mi: Ao.Mine(N.Prog.two(g), w, tn, Ao.Reads(r), pk, cl, gr, vs, bs), +eb: {N.Other(r) == Me.Bit(Ao.Reads(r)) : U32}, +wr: Aw.Wrote(N.Prog.two(g), bs, us), +pa: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us),
    +ti: N.Task.in(N.All.tasks(a), z), +t: At.Works(i, g, e, S.Said.ids(N.All.said(a)), cs, us, z), +ha: As.Cells.has(g, q, a, cs, us), +wo: Ak.Words(N.Prog.two(g), w, w0, r, e, vs, bs, us, xs, m, jo, se, rd, fc, rp), +l20: S.Link.is(us, N.Prog.two(g), 20, U32.from_nat(m)), +lo: Hk.Long(N.Prog.two(g), bs), hd: An.Had(N.Prog.two(g), w, bs, pk), b: As.Base.of(N.Prog.two(g), w, gr, vs, bs), h: Hp.Ex(Nat, p => Nd.Sized(bs, p))) -> Lands(N.Prog.two(g), vs, bs):
  match hd b h:
    case Tuple{+gv, Tuple{+pz, +lp}} Tuple{_, Tuple{+ru, +lg}} Tuple{+p, +sz}:
      +sm = {Ab.small(N.Prog.two(g), w, bs, gv) : Sw.Small(N.Prog.two(g))}
      full(i, g, q, s, r, e, w, w0, a, vs, bs, us, pk, cl, gr, xs, m, p, gv, pz, lp, ru, lg, wr, pa, l20, solid(room, i, g, q, e, a, cs, bs, us, z, p, sm, wr, lo, sz, t, ha), Bu.busy(i, g, q, s, r, e, w, w0, a, vs, bs, us, tn, pk, cl, gr, xs, m, jo, se, rd, fc, rp, cs, z, h1, mi, eb, wr, pa, gv, ti, t, wo),
        Ac.full(i, g, e, S.Said.ids(N.All.said(a)), cs, us, z, sm, t))

# LEMMA. z: the task of the first lane, which is at the work of an offer
def done(room: Ro2.Room.law(), +i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +vs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers, +tn: U32, +pk: U32, +cl: U32, +gr: U32, +cs: S.Cells, +z: S.Task, +h1: Gc.Le(1n, w), +mi: Ao.Mine(N.Prog.two(g), w, tn, Ao.Reads(r), pk, cl, gr, vs, bs), +eb: {N.Other(r) == Me.Bit(Ao.Reads(r)) : U32}, +wr: Aw.Wrote(N.Prog.two(g), bs, us), +pa: Ap.Parked(i, N.Turn{g, q, s, r, e, w}, w0, a, us),
    +ti: N.Task.in(N.All.tasks(a), z), +t: At.Works(i, g, e, S.Said.ids(N.All.said(a)), cs, us, z), +ha: As.Cells.has(g, q, a, cs, us), h: Ak.Known(N.Turn{g, q, s, r, e, w}, w0, vs, bs, us)) -> Lands(N.Prog.two(g), vs, bs):
  match h:
    case Tuple{+xs, Tuple{+m, Tuple{+jo, Tuple{+se, Tuple{+rd, Tuple{+fc, Tuple{+rp, Tuple{Tuple{+go, +sa}, +be}}}}}}}}:
      +two = N.Prog.two(g)
      +b = {As.base.of(two, w, tn, Ao.Reads(r), pk, cl, gr, vs, bs, mi) : As.Base.of(two, w, gr, vs, bs)}
      paged(room, i, g, q, s, r, e, w, w0, a, vs, bs, us, tn, pk, cl, gr, xs, m, jo, se, rd, fc, rp, cs, z, h1, mi, eb, wr, pa, ti, t, ha, ((go, sa), be), count(two, us, U32.from_nat(m), jo, se, rd, fc, rp, sa), long(two, w, w0, r, e, vs, bs, xs, be),
        An.had(two, w, tn, Ao.Reads(r), pk, cl, gr, vs, bs, mi), b, whole(two, w, bs, K.p2.fst(Lg.Given(two, w, bs), Gc.And(Bt.Vars.has(vs, Ma.Run(), 1), S.Link.is(bs, two, G.At.ground(), gr)), b)))
