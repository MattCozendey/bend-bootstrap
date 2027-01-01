# The slot of a lane that gave its offer back
# ===========================================
#
# Slot of ./lanes_quits_state.bend behind the save: the lane says that it is lost, it has no work and no entry, and its space has the room of a lane without a task.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_holds.bend as H
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_apart.bend as Ap
import ./lanes_fail_writes.bend as Fw
import ./lanes_failed.bend as Fd
import ./lanes_fresh_code.bend as Fc
import ./lanes_goes_runs.bend as Gr2
import ./lanes_joins_lane.bend as Jl
import ./lanes_jumps.bend as J
import ./lanes_links.bend as Ln
import ./lanes_pieces.bend as P
import ./lanes_quits_room.bend as Qo
import ./lanes_quits_slice.bend as Qi
import ./lanes_quits_wide.bend as Wi
import ./lanes_quits_thin.bend as Qh
import ./lanes_quits_state.bend as Q
import ./lanes_quits_words.bend as Qw
import ./lanes_quits_zones.bend as Qz
import ./lanes_reads.bend as Rd
import ./lanes_rest.bend as Re
import ./lanes_rest_word.bend as Wo
import ./lanes_room.bend as Ro2
import ./lanes_room_state.bend as Rs
import ./lanes_saved.bend as Sa
import ./lanes_saves_writes.bend as Sw2
import ./lanes_say.bend as Sy
import ./lanes_shows_task.bend as Sh
import ./lanes_start_saved.bend as Ns2

def Es() -> Data:
  List<&2, S.Entry>

# What the lane says
# ------------------

def says(+v: Mm.Buffers, +y: Mm.Buffers, +two: Nat, +id: Nat, +es: Es(), +b: U32, h: Sw2.Left(Sw2.Calm(two), v, y, two, id, es, b)) -> Q.Says(y, two, id, b):
  match h:
    case Tuple{Tuple{Tuple{a, Tuple{c, d}}, Tuple{Tuple{e, f}, _}}, _}:
      ((a, c), (d, (e, f)))

def writes(+v: Mm.Buffers, +y: Mm.Buffers, +two: Nat, +id: Nat, +es: Es(), +b: U32, h: Sw2.Left(Sw2.Calm(two), v, y, two, id, es, b)) -> J.Writes(v, y, Sw2.Words(Sw2.Calm(two), two), Sw2.Notes(es, b, id)):
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def link.first(+y: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +i: U32, +x: U32, +h: {Nat.is_lt(U32.to_nat(i), 128n) == True{} : Bool}, +vw: S.View.of(w, 0n, two, y), e: S.Link.is(y, two, i, x)) -> S.Link.is(w, two, i, x):
  Equal.trans(Maybe<&2, U32>, S.Link(w, two, i), S.Link(y, two, i), Some{x}, Equal.sym(Maybe<&2, U32>, S.Link(y, two, i), S.Link(w, two, i), Gr2.seen(y, w, two, i, h, vw)), e)

# the first lane says it to all
def says.first(+y: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +id: Nat, +b: U32, +vw: S.View.of(w, 0n, two, y), h: Q.Says(y, two, id, b)) -> Q.Says(w, two, id, b):
  match h:
    case Tuple{Tuple{a, c}, Tuple{d, Tuple{e, f}}}:
      ((link.first(y, w, two, G.At.echo(), Sy.Back(id, b), {==}, vw, a), link.first(y, w, two, U32.inc(G.At.echo()), 3, {==}, vw, c)), (link.first(y, w, two, 17, 0, {==}, vw, d), (link.first(y, w, two, 44, 0, {==}, vw, e), link.first(y, w, two, 45, 0, {==}, vw, f))))

# two views of one slice have the same links
def link.other(+l: Nat, +two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +i: U32, +hi: Gc.Le(1n+U32.to_nat(i), 128n), +a: S.View.of(u, l, two, v), +b: S.View.of(u, l, two, x)) -> {S.Link(v, two, i) == S.Link(x, two, i) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, S.Link(v, two, i), Me.Read(u, 0, Wo.Raw(l, two, i)), S.Link(x, two, i), Wo.seen(l, two, i, v, u, hi, Qw.words(l, two, v, u, a)), Equal.sym(Maybe<&2, U32>, S.Link(x, two, i), Me.Read(u, 0, Wo.Raw(l, two, i)), Wo.seen(l, two, i, x, u, hi, Qw.words(l, two, x, u, b))))

# The piece of the lane
# ---------------------

def grown.last(s: S.Space, +e: Nat, +nx: Nt.Wd) -> {N.Space.last(Ro2.Grown(s, e, nx)) == e : Nat}:
  match s:
    case S.Space{_, _, _, _, Gc.Regs{_, _, _, _, _, _, _, _}, _}:
      {==}

def kept(+j: Nat, +s: S.Space, +e: Nat, +nx: Nt.Wd, en: Ro2.Ends(1n+j, s, e)) -> Jl.Kept(s, Ro2.Grown(s, e, nx)):
  (Rs.grown.same(s, e, nx), Equal.trans(Nat, N.Space.last(Ro2.Grown(s, e, nx)), e, N.Space.last(s), grown.last(s, e, nx), Rs.end.same(j, s, e, en)))

def piece(+g: N.Prog, +n0: U32, +j: Nat, +rs: Re.Recs(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +e: Nat, +nx: Nt.Wd, +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +y: Mm.Buffers, +p: U32, +k: U32, +c: U32, +busy: Bool,
  +sp: Ap.Of(ss, 1n+j, s), +kp: Jl.Kept(s, Ro2.Grown(s, e, nx)), +vw: Qi.Views(1n+j, N.Prog.two(g), ks, u, w, v, y), +ro: N.Room.rests(N.Prog.nums(g), Ro2.Now(rs, S.Cells{m, shown, notes, ss}, 1n+j, s, e, nx), y, Ro2.Grown(s, e, nx)), h: N.Piece.now(g, n0, j, S.Cells{m, shown, notes, ss}, u, v, p, k, c, busy)) ->
  N.Piece.now(g, n0, j, Ro2.Now(rs, S.Cells{m, shown, notes, ss}, 1n+j, s, e, nx), w, y, p, k, c, False{}):
  match h:
    case Inl{Tuple{Tuple{a, lk}, Tuple{+t, Tuple{+d, Tuple{f, Tuple{Tuple{o, o1}, _}}}}}}:
      +q = {Jl.some.eq(s, t, S.Spaces.of(ss, 1n+j), sp, d) : {t == s : S.Space}}
      +s2 = Ro2.Grown(s, e, nx)
      +y0 = N.Prog.layout(g)
      Inl{((Qi.links(1n+j, N.Prog.two(g), ks, u, w, v, y, G.At.made(), U32.inc(n0), {==}, {==}, {==}, vw, a), lk), (s2, (Ns2.put.of(ss, 1n+j, s2, K.eq.refl(1n+j)),
        ((%Equal.sym(H.Spots(), S.Space.spans(y0, s2), S.Space.spans(y0, s), Jl.spans(y0, s, s2, kp)) : N.Piece.has(N.Piece.spot(j, p, c), _, N.Space.last(s2)); (%Equal.sym(Nat, N.Space.last(s2), N.Space.last(s), Jl.kept.last(s, s2, kp)) : N.Piece.has(N.Piece.spot(j, p, c), S.Space.spans(y0, s), _); (%q : N.Piece.has(N.Piece.spot(j, p, c), S.Space.spans(y0, _), N.Space.last(_)); f))),
          (((%Equal.sym(Nat, N.Space.old(s2), N.Space.old(s), Jl.olds(s, s2, Jl.kept.same(s, s2, kp))) : S.Control.is(y, G.Reg.old(), S.Bytes(_)); (%q : S.Control.is(y, G.Reg.old(), S.Bytes(N.Space.old(_))); Qi.zero(1n+j, N.Prog.two(g), ks, u, w, v, y, 42n, (Inr{{==}}, {==}), S.Bytes(N.Space.old(t)), vw, o))),
            (%Equal.sym(Nat, N.Space.old(s2), N.Space.old(s), Jl.olds(s, s2, Jl.kept.same(s, s2, kp))) : Gc.Le(1n+_, N.Space.last(s2)); (%Equal.sym(Nat, N.Space.last(s2), N.Space.last(s), Jl.kept.last(s, s2, kp)) : Gc.Le(1n+N.Space.old(s), _); (%q : Gc.Le(1n+N.Space.old(_), N.Space.last(_)); o1)))), Inr{ro})))))}
    case Inr{Tuple{_, Tuple{z, _}}}:
      Jl.none.not(N.Piece.now(g, n0, j, Ro2.Now(rs, S.Cells{m, shown, notes, ss}, 1n+j, s, e, nx), w, y, p, k, c, False{}), s, S.Spaces.of(ss, 1n+j), sp, z)

# The slot
# --------

# what the pass and the save left
def Laid(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.Le(S.Watch.words(), Rt.Layout.start(N.Prog.layout(g))), Gc.And(Gc.Le(1n+l, 64n), Re.Room(N.Prog.two(g)))), Gc.And(Ap.Of(ss, l, s), Gc.And(S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), Gc.And(N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, ss}),
    Gc.And(Re.Recs.now(rs, S.Cells{m, shown, notes, ss}, u, w), Ro2.Counts(N.Prog.nums(g), w, s))))))

# the room of the lane, from Moved of ./lanes_room.bend: vu is what it saw before the pass
def Had(+g: N.Prog, +s: S.Space, +e: Nat, +nx: Nt.Wd, +vu: Mm.Buffers) -> Data:
  Gc.And(N.Space.idle(N.Prog.nums(g), vu, Ro2.Grown(s, e, nx)), Ro2.Counts(N.Prog.nums(g), vu, s))

# LEMMA
def first(+g: N.Prog, +ps: Wi.Ps(), +rs: Re.Recs(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +e: Nat, +nx: Nt.Wd, +n0: U32, +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +w: Mm.Buffers, +vu: Mm.Buffers, +v: Mm.Buffers, +y: Mm.Buffers, +p: U32, +k: U32, +c: U32,
  +a: S.View.of(u, 0n, N.Prog.two(g), vu), +vy: S.View.of(w, 0n, N.Prog.two(g), y), +th: Qi.Keeps(0n, N.Prog.two(g), Qh.Ls(ps, Sw2.Notes(es, b, id)), u, w), +lf: Sw2.Left(Sw2.Calm(N.Prog.two(g)), v, y, N.Prog.two(g), id, es, b), ha: Had(g, s, e, nx, vu), st: Laid(g, 0n, rs, m, shown, notes, ss, s, u, w)) ->
  Q.Slot(0n, g, n0, b, id, Ro2.Now(rs, S.Cells{m, shown, notes, ss}, 0n, s, e, nx), w, p, k, c):
  match ha st:
    case Tuple{+ii, _} Tuple{Tuple{+ws, Tuple{+hl, +ro}}, Tuple{+of, Tuple{+fi, Tuple{+re, Tuple{+r, +co}}}}}:
      +two = N.Prog.two(g)
      (says.first(y, w, two, id, b, vy, says(v, y, two, id, es, b, lf)), (Ro2.Grown(s, e, nx), (Ro2.there(rs, S.Cells{m, shown, notes, ss}, 0n, s, e, nx),
        Qo.rests.first(g, rs, m, shown, notes, ss, s, Qh.Ls(ps, Sw2.Notes(es, b, id)), u, w, vu, y, ws, of, fi, re, r, a, vy, ((hl, ro), (th, (a, vy))), e, nx, ii, co))))

def other.of(+g: N.Prog, +ps: Wi.Ps(), +j: Nat, +rs: Re.Recs(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +e: Nat, +nx: Nt.Wd, +t: N.Turn, +o: Nat, +n0: U32, +id: Nat, +es: Es(), +b: U32, +ts: List<&2, S.Task>, +sd: List<&2, Nat>, +u: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers, +vu: Mm.Buffers, +vo: Mm.Buffers, +v: Mm.Buffers, +y: Mm.Buffers, +p: U32, +k: U32, +c: U32,
  +en: Ro2.Ends(1n+j, s, e), +sm: Sw.Small(N.Prog.two(g)), +a: S.View.of(u, 1n+j, N.Prog.two(g), vu), +ao: S.View.of(u, 1n+j, N.Prog.two(g), vo), +vd: S.View.of(ds, 1n+j, N.Prog.two(g), v), +vy: S.View.of(w, 1n+j, N.Prog.two(g), y), +th: Qi.Keeps(1n+j, N.Prog.two(g), Qh.Ls(ps, Sw2.Notes(es, b, id)), u, w), +lf: Sw2.Left(Sw2.Calm(N.Prog.two(g)), v, y, N.Prog.two(g), id, es, b),
  +bt: Fw.Bits(Fw.Spot(Ln.Start(1n+j, N.Prog.two(g)), Fd.Rl(N.Prog.two(g))), u, ds), +ep: S.Link.is(vu, N.Prog.two(g), G.At.epoch(), n0), ha: Had(g, s, e, nx, vu), st: Laid(g, 1n+j, rs, m, shown, notes, ss, s, u, w), +sr: N.Status.right(vo), +bl: Rd.Blank(g, vo),
  al: Gc.Alt(Gc.And(Hp.Ex(U32, x => Gc.And(S.Link.is(vo, N.Prog.two(g), G.At.epoch(), x), S.Yes(U32.is_lt(x, n0)))), Gc.And(N.Made.before(vo, N.Prog.two(g), n0), N.Piece.free(j, S.Cells{m, shown, notes, ss}, p, k, c))),
    Gc.And(S.Link.is(vo, N.Prog.two(g), G.At.epoch(), n0), N.Lane.has(t, g, n0, o, ts, sd, S.Cells{m, shown, notes, ss}, u, vo, p, k, c, j)))) ->
  Q.Slot(1n+j, g, n0, b, id, Ro2.Now(rs, S.Cells{m, shown, notes, ss}, 1n+j, s, e, nx), w, p, k, c):
  match ha st al:
    case Tuple{+ii, _} Tuple{Tuple{+ws, Tuple{+hl, +ro}}, Tuple{+of, Tuple{+fi, Tuple{+re, Tuple{+r, +co}}}}} Inr{Tuple{+eo, Tuple{+fu, Tuple{_, Tuple{_, +pc}}}}}:
      +two = N.Prog.two(g)
      +kn = {Sw2.Notes(es, b, id) : List<&2, U32>}
      +ks = {Qh.Ls(ps, kn) : List<&2, U32>}
      +vs = {((hl, ro), (th, (ao, vy))) : Qi.Views(1n+j, two, ks, u, w, vo, y)}
      +rr = {Qo.rests(g, 1n+j, rs, m, shown, notes, ss, s, ks, u, w, vu, y, ws, of, fi, re, r, a, vy, ((hl, ro), (th, (a, vy))), e, nx, ii, co) : N.Room.rests(N.Prog.nums(g), Ro2.Now(rs, S.Cells{m, shown, notes, ss}, 1n+j, s, e, nx), y, Ro2.Grown(s, e, nx))}
      (y, ((vy, (Qi.status(1n+j, two, ks, u, w, vo, y, vs, sr), Qi.blank(1n+j, two, ks, u, w, vo, y, N.Prog.nums(g), Nt.Wd.raw{Nil{}}, vs, bl))), (Qi.links(1n+j, two, ks, u, w, vo, y, G.At.epoch(), n0, {==}, {==}, {==}, vs, eo),
        (Qi.full(1n+j, two, u, vo, ds, v, y, kn, sm, ao, vd, writes(v, y, two, id, es, b, lf), bt, fu), (says(v, y, two, id, es, b, lf),
          piece(g, n0, j, rs, m, shown, notes, ss, s, e, nx, ks, u, w, vo, y, p, k, c, S.Nats.has(S.Tasks.lanes(ts), 1n+j), of, kept(j, s, e, nx, en), vs, rr, pc))))))
    case _ _ Inl{Tuple{Tuple{+x, Tuple{+lx, lt}}, _}}:
      +two = N.Prog.two(g)
      +q = {K.some.inj(U32, x, n0, K.trans3(Maybe<&2, U32>, Some{x}, S.Link(vo, two, G.At.epoch()), S.Link(vu, two, G.At.epoch()), Some{n0}, Equal.sym(Maybe<&2, U32>, S.Link(vo, two, G.At.epoch()), Some{x}, lx), link.other(1n+j, two, u, vo, vu, G.At.epoch(), {==}, ao, a), ep)) : {x == n0 : U32}}
      Sh.lt.no(Q.Slot(1n+j, g, n0, b, id, Ro2.Now(rs, S.Cells{m, shown, notes, ss}, 1n+j, s, e, nx), w, p, k, c), n0, (%q : S.Yes(U32.is_lt(_, n0)); lt))

# LEMMA
def other(+g: N.Prog, +ps: Wi.Ps(), +j: Nat, +rs: Re.Recs(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +e: Nat, +nx: Nt.Wd, +t: N.Turn, +o: Nat, +n0: U32, +id: Nat, +es: Es(), +b: U32, +ts: List<&2, S.Task>, +sd: List<&2, Nat>, +u: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers, +vu: Mm.Buffers, +v: Mm.Buffers, +y: Mm.Buffers, +p: U32, +k: U32, +c: U32,
  +en: Ro2.Ends(1n+j, s, e), +sm: Sw.Small(N.Prog.two(g)), +a: S.View.of(u, 1n+j, N.Prog.two(g), vu), +vd: S.View.of(ds, 1n+j, N.Prog.two(g), v), +vy: S.View.of(w, 1n+j, N.Prog.two(g), y), +th: Qi.Keeps(1n+j, N.Prog.two(g), Qh.Ls(ps, Sw2.Notes(es, b, id)), u, w), +lf: Sw2.Left(Sw2.Calm(N.Prog.two(g)), v, y, N.Prog.two(g), id, es, b),
  +bt: Fw.Bits(Fw.Spot(Ln.Start(1n+j, N.Prog.two(g)), Fd.Rl(N.Prog.two(g))), u, ds), +ep: S.Link.is(vu, N.Prog.two(g), G.At.epoch(), n0), ha: Had(g, s, e, nx, vu), st: Laid(g, 1n+j, rs, m, shown, notes, ss, s, u, w), h: Rd.One(j, t, g, n0, o, ts, sd, S.Cells{m, shown, notes, ss}, u, p, k, c)) ->
  Q.Slot(1n+j, g, n0, b, id, Ro2.Now(rs, S.Cells{m, shown, notes, ss}, 1n+j, s, e, nx), w, p, k, c):
  match h:
    case Tuple{+vo, Tuple{Tuple{+ao, Tuple{+sr, +bl}}, al}}:
      other.of(g, ps, j, rs, m, shown, notes, ss, s, e, nx, t, o, n0, id, es, b, ts, sd, u, ds, w, vu, vo, v, y, p, k, c, en, sm, a, ao, vd, vy, th, lf, bt, ep, ha, st, sr, bl, al)
