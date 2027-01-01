# What a pass leaves alone, when the lane writes the base or the number of the pieces
# ==================================================================================
#
# The laws of ./lanes_rest_join.bend, ./lanes_joins_step.bend and ./lanes_decide_rests.bend with the links of ./lanes_free_links.bend. Each def is that of the file with the same name, as Join.rest for rest of ./lanes_rest_join.bend. Only the clauses on pieces differ: the mode is none.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/zones.bend as Zo
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_apart.bend as Ap
import ./lanes_boots_act.bend as Ac
import ./lanes_decide_rests.bend as X14
import ./lanes_first_step.bend as Fs
import ./lanes_free_links.bend as Fl9
import ./lanes_ground.bend as E
import ./lanes_ground_turn.bend as Tu
import ./lanes_holds.bend as H
import ./lanes_joins_step.bend as X13
import ./lanes_lane.bend as L
import ./lanes_now.bend as N
import ./lanes_pieces.bend as P
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as X
import ./lanes_rest_alone.bend as Al
import ./lanes_rest_boards.bend as Bo
import ./lanes_rest_cells.bend as Ce
import ./lanes_rest_cells_told.bend as Td
import ./lanes_rest_due.bend as Du
import ./lanes_rest_first.bend as X3
import ./lanes_rest_heard.bend as X4
import ./lanes_rest_held.bend as He
import ./lanes_rest_idle.bend as X8
import ./lanes_rest_join.bend as X5
import ./lanes_rest_kinds.bend as Ki
import ./lanes_rest_lines.bend as Li
import ./lanes_rest_memory.bend as X6
import ./lanes_rest_parks.bend as X9
import ./lanes_rest_pieces.bend as Pi
import ./lanes_rest_real.bend as Rl
import ./lanes_rest_root.bend as Ro
import ./lanes_rest_task.bend as Ta
import ./lanes_rest_tasks.bend as X7
import ./lanes_rest_tasks_law.bend as X11
import ./lanes_rest_view.bend as V
import ./lanes_rest_waits.bend as Wa
import ./lanes_rest_walk.bend as X10
import ./lanes_rest_word.bend as X2
import ./lanes_room_state.bend as X12
import ./lanes_saved.bend as Sa
import ./lanes_saved_memory.bend as Sm
import ./lanes_saved_places.bend as Pl
import ./lanes_sole_rest.bend as Lr2
import ./lanes_state.bend as S
import ./lanes_used.bend as Us

def All.Rest.law() -> Type:
  @+nr: Maybe<&2, N.Far> -> @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers ->
    @+a: S.All -> @+w0: Nat -> @+m: U32 -> @+p: U32 -> @+k: U32 -> @+c: U32 -> Gc.Le(wd, 64n) -> Gc.Le(w0, 64n) -> S.Yes(U32.is_lt(r, 2)) ->
      Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Fl9.Links.miss(ls) -> {m == G.Mode.none() : U32} -> Re.Back.fine(l, g, rs, gone, cs, u) -> Re.Echo.right(g, l, ls, S.Tasks.owns(N.All.tasks(a)), u, w) -> X.Recs.right(rs, l, a, u, N.Turn{g, q, s, r, e, wd}, w) -> X.Ids.noted(a, cs) -> X.Ids.noted(a, cs2) -> X.Told.new(g, rs, cs, cs2, w) -> Ro.Grows(l, g, q, gone, cs, cs2, N.All.check(a)) -> Ro.Alone.right(l, g, r, gone, cs, cs2, u) -> Ro.Check.right(l, g, q, cs2, w, m, N.All.check(a)) ->
        L.Body.far(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c) -> X.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs, u, m, p, k, c) ->
          Gc.And(X.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs2, w, m, p, k, c), X.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs2, w, m, p, k, c))

def All.Buts.law() -> Type:
  @+nr: Maybe<&2, N.Far> -> @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers ->
    @+a: S.All -> @+w0: Nat -> @+m: U32 -> @+p: U32 -> @+k: U32 -> @+c: U32 -> Gc.Le(wd, 64n) -> Gc.Le(w0, 64n) -> S.Yes(U32.is_lt(r, 2)) ->
      Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Fl9.Links.miss(ls) -> {m == G.Mode.none() : U32} -> Re.Back.fine(l, g, rs, gone, cs, u) -> Re.Echo.right(g, l, ls, S.Tasks.owns(N.All.tasks(a)), u, w) -> X.Recs.right(rs, l, a, u, N.Turn{g, q, s, r, e, wd}, w) -> X.Ids.noted(a, cs) -> X.Ids.noted(a, cs2) -> X.Told.new(g, rs, cs, cs2, w) -> Ro.Grows(l, g, q, gone, cs, cs2, N.All.check(a)) -> Ro.Alone.right(l, g, r, gone, cs, cs2, u) -> Ro.Check.right(l, g, q, cs2, w, m, N.All.check(a)) ->
        X.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c) -> X.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs, u, m, p, k, c) ->
          Gc.And(X.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs2, w, m, p, k, c), X.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs2, w, m, p, k, c))

def Root.Read.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Fl9.Links.miss(ls) ->
    @+q: Ss.Fix -> @+ck: Maybe<&2, Ss.Call> -> @+r: U32 -> S.Yes(U32.is_lt(r, 2)) -> Ro.Grows(l, g, q, gone, cs, cs2, ck) -> Ro.Alone.right(l, g, r, gone, cs, cs2, u) ->
      @+p: U32 -> @+k: U32 -> @+c: U32 -> N.Read.pieces(u, N.Prog.two(g), N.Other(r), p, k, c, cs) -> N.Read.pieces(w, N.Prog.two(g), N.Other(r), p, k, c, cs2)

def Word.told.good(+i: U32, h: X2.Yes(Re.Told.has(Fl9.Told.links(), i))) -> X2.Yes(X2.Good(X2.Rel(), i)):
  X2.good.of(Fl9.Told.links(), X2.Rel(), i, {==}, h)

def Word.told.low(+i: U32, h: X2.Yes(Re.Told.has(Fl9.Told.links(), i))) -> Gc.Le(1n+U32.to_nat(i), 128n):
  X2.good.low(i, Word.told.good(i, h))

def Word.links.same(ls: X2.Links(), +a: Nat, +two: Nat, +i: U32, +j: U32, +e: {U32.to_nat(j) == Nat.add(Nat.add(a, Sl.Slice.links(two)), U32.to_nat(i)) : Nat}, +h: X2.Yes(Re.Told.has(Fl9.Told.links(), i)), m: Fl9.Links.miss(ls)) -> X2.No(Zo.Zones.have(Re.Link.zones(ls, a, two), X2.At0(j))):
  match ls m:
    case Nil{} _:
      {==}
    case Con{+x, +rest} Tuple{+g, r}:
      +c = Nat.add(a, Sl.Slice.links(two))
      Sm.or.no(Zo.Zone.has(Sa.One.word(Nat.add(c, U32.to_nat(x))), X2.At0(j)), Zo.Zones.have(Re.Link.zones(rest, a, two), X2.At0(j)), X2.has.move(True{}, 0, U32.to_nat(x), 1n, c, i, j, e, X2.one.no(U32.to_nat(x), U32.to_nat(i), q => X2.differ(x, i, Fl9.Told.links(), h, g, q))), Word.links.same(rest, a, two, i, j, e, h, r))

def Word.told.rel(+i: U32, h: X2.Yes(Re.Told.has(Fl9.Told.links(), i))) -> X2.No(Zo.Zones.have(X2.Rel(), X2.At0(i))):
  X2.good.rel(i, Word.told.good(i, h))

def Word.control.same(+a: Nat, +two: Nat, +i: U32, +j: U32, +e: {U32.to_nat(j) == Nat.add(Nat.add(a, Sl.Slice.links(two)), U32.to_nat(i)) : Nat}, +h: X2.Yes(Re.Told.has(Fl9.Told.links(), i))) -> X2.No(Zo.Zones.have(Sa.Control(a, two), X2.At0(j))):
  +c = Nat.add(a, Sl.Slice.links(two))
  +z = {[Zo.Zone{True{}, 0, Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n)}] : Zo.Zones()}
  X2.app(z, X2.Moved(X2.Rel(), c), X2.At0(j), V.out(z, j, 0n, c, (Inr{(K.le.of_zero(Nat.add(a, 6n)), X2.low.end(a, two))}, Unit{}), Inr{(%Equal.sym(Nat, U32.to_nat(j), Nat.add(c, U32.to_nat(i)), e) : Gc.Le(c, _); K.le.add(c, U32.to_nat(i)))}), X2.moved(X2.Rel(), c, i, j, e, Word.told.rel(i, h)))

def Word.same(+g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +ls: X2.Links(), +gone: Re.Spots(), +i: U32, +j: U32, +t: X2.Yes(Re.Told.has(Fl9.Told.links(), i)), +m: Fl9.Links.miss(ls), +e: {U32.to_nat(j) == Nat.add(Nat.add(Nat.mul(l, Sl.Slice.size(N.Prog.two(g))), Sl.Slice.links(N.Prog.two(g))), U32.to_nat(i)) : Nat}) -> X2.No(Tt.Writes(Re.Zones(g, l, cs, rs, ls, gone), 0, j)):
  +two = N.Prog.two(g)
  +a = Nat.mul(l, Sl.Slice.size(two))
  +last = Sa.Spots(Re.Own.all(N.Cells.lanes(cs), l, N.Prog.layout(g)))
  +z5 = List.append(&2, Zo.Zone, Sa.Spots(gone), last)
  +z4 = List.append(&2, Zo.Zone, Sa.Arrays(l), z5)
  +z3 = List.append(&2, Zo.Zone, Re.Rec.zones(rs), z4)
  X2.app(Sa.Control(a, two), List.append(&2, Zo.Zone, Re.Link.zones(ls, a, two), z3), X2.At0(j), Word.control.same(a, two, i, j, e, t), X2.app(Re.Link.zones(ls, a, two), z3, X2.At0(j), Word.links.same(ls, a, two, i, j, e, t, m), X2.app(Re.Rec.zones(rs), z4, X2.At0(j), X2.recs.no(rs, j),
    X2.app(Sa.Arrays(l), z5, X2.At0(j), X2.arrays.no(l, j), X2.app(Sa.Spots(gone), last, X2.At0(j), X2.spots.no(gone, j), X2.spots.no(Re.Own.all(N.Cells.lanes(cs), l, N.Prog.layout(g)), j))))))

def Word.read.if(q: Bool, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: X2.Links(), +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Nat, +i: U32, +e: {Nat.is_eq(k, l) == q : Bool}, +t: X2.Yes(Re.Told.has(Fl9.Told.links(), i)), +miss: Fl9.Links.miss(ls), +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +hk: Gc.Le(1n+k, 64n),
  h: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w)) -> Sp.Same(u, w, 0, X2.Raw(k, N.Prog.two(g), i)):
  match q:
    case False{}:
      +two = N.Prog.two(g)
      +p = Nat.add(Sl.Slice.links(two), U32.to_nat(i))
      +hp = Sl.link.word(two, U32.to_nat(i), Word.told.low(i, t))
      V.word(g, l, rs, ls, gone, cs, u, w, k, p, fine, room, hk, e, hp, h)
    case True{}:
      +two = N.Prog.two(g)
      +p = Nat.add(Sl.Slice.links(two), U32.to_nat(i))
      +hp = Sl.link.word(two, U32.to_nat(i), Word.told.low(i, t))
      +kl = K.eq.nat(k, l, e)
      +a = Nat.mul(k, Sl.Slice.size(two))
      +j = X2.Raw(k, two, i)
      Pl.keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w, 0, j, Word.same(g, l, cs, rs, ls, gone, i, j, t, miss, (%kl : {U32.to_nat(j) == Nat.add(Nat.add(Nat.mul(_, Sl.Slice.size(two)), Sl.Slice.links(two)), U32.to_nat(i)) : Nat};
        Equal.trans(Nat, U32.to_nat(j), Nat.add(a, p), Nat.add(Nat.add(a, Sl.Slice.links(two)), U32.to_nat(i)), V.here(k, two, p, V.places.fit(k, two, p, hk, hp, V.fits(two, room))), Equal.sym(Nat, Nat.add(Nat.add(a, Sl.Slice.links(two)), U32.to_nat(i)), Nat.add(a, p), K.add.assoc(a, Sl.Slice.links(two), U32.to_nat(i)))))), h, {==})

def Word.read(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: X2.Links(), +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +miss: Fl9.Links.miss(ls), +k: Nat, +i: U32, +hk: Gc.Le(1n+k, 64n), +t: X2.Yes(Re.Told.has(Fl9.Told.links(), i))) -> Sp.Same(u, w, 0, X2.Raw(k, N.Prog.two(g), i)):
  match st:
    case Tuple{Tuple{_, room}, Tuple{keep, Tuple{_, Tuple{_, Tuple{fine, _}}}}}:
      Word.read.if(Nat.is_eq(k, l), g, l, rs, ls, gone, cs, u, w, k, i, {==}, t, miss, fine, room, hk, keep)

def Word.first(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: X2.Links(), +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +miss: Fl9.Links.miss(ls), +i: U32, +x: U32, +t: X2.Yes(Re.Told.has(Fl9.Told.links(), i)), h: S.Link.is(u, N.Prog.two(g), i, x)) -> S.Link.is(w, N.Prog.two(g), i, x):
  +two = N.Prog.two(g)
  +j = U32.add(Gr.U(Sl.Slice.links(two)), i)
  +e = {Equal.trans(U32, X2.Raw(0n, two, i), Gr.U(Nat.add(Sl.Slice.links(two), U32.to_nat(i))), j, Gr.zero.l(Gr.U(Nat.add(Sl.Slice.links(two), U32.to_nat(i)))), Equal.sym(U32, j, Gr.U(Nat.add(Sl.Slice.links(two), U32.to_nat(i))), X2.link.nat(two, i))) : {X2.Raw(0n, two, i) == j : U32}}
  Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, j), Me.Read(u, 0, j), Some{x}, V.same.read(u, w, 0, j, (%e : Sp.Same(u, w, 0, _); Word.read(g, l, rs, ls, gone, cs, cs2, u, w, st, miss, 0n, i, {==}, t))), h)

def First.read.at(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Fl9.Links.miss(ls), +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +r: U32, +told: S.Yes(Re.Told.has(Fl9.Told.links(), U32.add(G.At.pieces(), N.Other(r)))), +gr: Ro.Grows(l, g, q, gone, cs, cs2, ck), +ar: Ro.Alone.right(l, g, r, gone, cs, cs2, u), +p: U32, +k: U32, +c: U32, h: N.Read.pieces(u, N.Prog.two(g), N.Other(r), p, k, c, cs)) -> N.Read.pieces(w, N.Prog.two(g), N.Other(r), p, k, c, cs2):
  match h:
    case Inl{Tuple{a, b}}:
      Inl{(Word.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, U32.add(G.At.pieces(), N.Other(r)), N.Pieces.word(G.Mode.many(), p, k, c), told, a), b)}
    case Inr{Tuple{+a, o}}:
      Inr{(Word.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, U32.add(G.At.pieces(), N.Other(r)), 0, told, a), Al.alone(l, g, q, gone, cs, cs2, ck, X3.step.less(g, l, rs, ls, gone, cs, cs2, u, w, st), Al.fits.read(l, g, r, gone, cs, cs2, u, a, ar), gr, o))}

def First.read.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Fl9.Links.miss(ls), +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +r: U32, +hr: S.Yes(U32.is_lt(r, 2)), +gr: Ro.Grows(l, g, q, gone, cs, cs2, ck), +ar: Ro.Alone.right(l, g, r, gone, cs, cs2, u), +p: U32, +k: U32, +c: U32, h: N.Read.pieces(u, N.Prog.two(g), N.Other(r), p, k, c, cs)) -> N.Read.pieces(w, N.Prog.two(g), N.Other(r), p, k, c, cs2):
  +told = {Ac.bit(r, q => S.Yes(Re.Told.has(Fl9.Told.links(), U32.add(G.At.pieces(), N.Other(q)))), hr, {==}, {==}) : S.Yes(Re.Told.has(Fl9.Told.links(), U32.add(G.At.pieces(), N.Other(r))))}
  First.read.at(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, q, ck, r, told, gr, ar, p, k, c, h)

def First.read() -> Root.Read.law():
  +g => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +mi => +q => +ck => +r => +hr => +gr => +ar => +p => +k => +c => h => First.read.of(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, q, ck, r, hr, gr, ar, p, k, c, h)

def Root.Word.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Fl9.Links.miss(ls) ->
    @+i: U32 -> @+x: U32 -> S.Yes(Re.Told.has(Fl9.Told.links(), i)) -> S.Link.is(u, N.Prog.two(g), i, x) -> S.Link.is(w, N.Prog.two(g), i, x)

def First.word() -> Root.Word.law():
  +g => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +mi => +i => +x => +t => h => Word.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, i, x, t, h)

def Heard.word(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Fl9.Links.miss(ls), +i: U32, +t: S.Yes(Re.Told.has(Fl9.Told.links(), i))) -> Us.Goes(N.Prog.two(g), u, w, i):
  +x => h => First.word()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(i)(x)(t)(h)

def Heard.of(l: Nat, +g: N.Prog, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +wd: Nat, +m: U32, +p: U32, +k: U32, +c: U32, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Fl9.Links.miss(ls), +x: Gc.And(Re.Cells.step(N.Prog.layout(g), l, rs, gone, cs, cs2), Re.Gone.right(l, g, gone, cs, u)), h: L.Heard.now(l, u, N.Prog.two(g), wd, cs, m, p, k, c)) ->
  L.Heard.now(l, w, N.Prog.two(g), wd, cs2, m, p, k, c):
  match l st x h:
    case 0n +st Tuple{+ce, +go} Tuple{a, b}:
      (X4.first(g, rs, cs, cs2, u, w, m, p, k, c, (%X4.none(g, gone, cs, u, go) : Re.Cells.step(N.Prog.layout(g), 0n, rs, _, cs, cs2); ce), Heard.word(g, 0n, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.used(), {==}), Heard.word(g, 0n, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.away.now(), {==}), a),
        Us.away.same(N.Prog.two(g), wd, u, w, P.Lanes.less(N.Cells.lanes(cs), 0n), P.Lanes.less(N.Cells.lanes(cs2), 0n), Pi.step.lanes(N.Prog.layout(g), 0n, rs, gone, cs, cs2, ce), Heard.word(g, 0n, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.away.now(), {==}), b))
    case 1n++i +st Tuple{+ce, _} Tuple{_, b}:
      (Unit{}, Us.away.same(N.Prog.two(g), wd, u, w, P.Lanes.less(N.Cells.lanes(cs), 1n+i), P.Lanes.less(N.Cells.lanes(cs2), 1n+i), Pi.step.lanes(N.Prog.layout(g), 1n+i, rs, gone, cs, cs2, ce), Heard.word(g, 1n+i, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.away.now(), {==}), b))

def Heard.heard(+l: Nat, +g: N.Prog, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +wd: Nat, +m: U32, +p: U32, +k: U32, +c: U32, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Fl9.Links.miss(ls), h: L.Heard.now(l, u, N.Prog.two(g), wd, cs, m, p, k, c)) -> L.Heard.now(l, w, N.Prog.two(g), wd, cs2, m, p, k, c):
  Heard.of(l, g, rs, ls, gone, cs, cs2, u, w, wd, m, p, k, c, st, mi, X4.cells(g, l, rs, ls, gone, cs, cs2, u, w, st), h)

def Join.reads(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +a: S.All, +m: U32, +p: U32, +k: U32, +c: U32, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Fl9.Links.miss(ls), +mb: Re.Links.boards(ls), +gr: Ro.Grows(l, g, q, gone, cs, cs2, N.All.check(a)), +ar: Ro.Alone.right(l, g, r, gone, cs, cs2, u), +re: N.Cells.real(N.Prog.layout(g), u, cs), +pi: N.Pieces.are(u, N.Prog.two(g), m, p, k, c, cs), +cl: N.Class.now(u, N.Prog.two(g)), +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), rr: X.Recs.right(rs, l, a, u, N.Turn{g, q, s, r, e, wd}, w), h: X.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs, u, m, p, k, c)) -> X.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs2, w, m, p, k, c):
  match rr h:
    case Tuple{ha, _} Tuple{Tuple{r1, Tuple{r2, Tuple{rh, +rp}}}, Tuple{r3, r4}}:
      +ts = N.All.tasks(a)
      ((Bo.read()(g)(q)(s)(r)(e)(wd)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(1n+l)(w0)(ts)(K.le.refl(1n+l))(h0)(hr)(r1), (Du.deal()(g)(q)(s)(r)(e)(wd)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(1n+l)(w0)(ts)(K.le.refl(1n+l))(h0)(hw)(hr)(X5.harmless.left(rs, S.Tasks.owns(Re.Tasks.but(ts, l)), S.Tasks.wants(Re.Tasks.but(ts, l)), u, ha))(re)(m)(p)(k)(c)(pi)(cl)(rp)(r2), (Heard.heard(l, g, rs, ls, gone, cs, cs2, u, w, wd, m, p, k, c, st, mi, rh), First.read()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(q)(N.All.check(a))(r)(hr)(gr)(ar)(p)(k)(c)(rp)))),
        (X5.said.first(l, N.Firsts(u, N.Prog.two(g), r, e, wd, m, p, k, c), N.Firsts(w, N.Prog.two(g), r, e, wd, m, p, k, c), r3, f => Bo.firsts()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(r)(e)(wd)(m)(p)(k)(c)(hr)(f)), Bo.banks()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(r)(l)(wd)(r4)))

def Join.link(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Fl9.Links.miss(ls), +i: U32, +x: U32, +t: S.Yes(Re.Told.has(Fl9.Told.links(), i)), h: S.Link.is(u, N.Prog.two(g), i, x)) -> S.Link.is(w, N.Prog.two(g), i, x):
  First.word()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(i)(x)(t)(h)

def First.asked(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Fl9.Links.miss(ls), +m: U32, nn: {m == G.Mode.none() : U32}, h: N.Asked.now(u, N.Prog.two(g), m)) -> N.Asked.now(w, N.Prog.two(g), m):
  Inl{(%Equal.sym(U32, m, G.Mode.none(), nn) : {U32.is_eq(_, G.Mode.asked()) == False{} : Bool}; {==})}

def Root.Root.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Fl9.Links.miss(ls) ->
    N.Root.now(u, N.Prog.two(g)) -> N.Root.now(w, N.Prog.two(g))

def First.root.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Fl9.Links.miss(ls), h: N.Root.now(u, N.Prog.two(g))) -> N.Root.now(w, N.Prog.two(g)):
  match h:
    case Tuple{Tuple{+x, Tuple{a, b}}, Tuple{Tuple{+c, Tuple{d, e}}, Tuple{lx, us}}}:
      ((x, (Word.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.asks(), x, {==}, a), b)), ((c, (Word.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.class(), c, {==}, d), e)), (Us.less(N.Prog.two(g), u, w, +z => z0 => Word.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.less(), z, {==}, z0), lx), Us.used(N.Prog.two(g), u, w, +z => z0 => Word.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.mode(), z, {==}, z0), +z => z0 => Word.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.used(), z, {==}, z0), +z => z0 => Word.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.away.now(), z, {==}, z0), us))))

def First.root() -> Root.Root.law():
  +g => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +mi => h => First.root.of(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, h)

def Join.boards.miss(ls: List<&2, U32>, h: Re.Links.apart(ls, Fl9.Told.links())) -> Re.Links.apart(ls, Re.Bank.links()):
  match ls h:
    case Nil{} _:
      Unit{}
    case Con{+i, rest} Tuple{n, r}:
      (X5.has.sub(Re.Bank.links(), Fl9.Told.links(), i, {==}, n), Join.boards.miss(rest, r))

def Root.Idle.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Fl9.Links.miss(ls) ->
    N.Cells.real(N.Prog.layout(g), u, cs) -> @+ts: Re.Tasks() -> {Nat.is_eq(l, 0n) == False{} : Bool} -> N.Root.idle(g, ts, cs, u) -> N.Root.idle(g, ts, cs2, w)

def First.idle() -> Root.Idle.law():
  +g => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +mi => +re => +ts => +o => h => X3.idle.of(g, l, rs, ls, gone, cs, cs2, u, w, st, ts, o, He.known(g, l, rs, ls, gone, cs, cs2, u, w, st, re), h)

def Join.idle(l: Nat, +g: N.Prog, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Fl9.Links.miss(ls), +re: N.Cells.real(N.Prog.layout(g), u, cs), +r: U32, +ts: Re.Tasks(), h: X.Not.first(l, Gc.And(N.Root.idle(g, ts, cs, u), N.Echo.first(1n, u, N.Prog.two(g), r)))) -> X.Not.first(l, Gc.And(N.Root.idle(g, ts, cs2, w), N.Echo.first(1n, w, N.Prog.two(g), r))):
  match l st h:
    case 0n _ _:
      Unit{}
    case 1n++i +st Tuple{h, a}:
      (First.idle()(g)(1n+i)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(re)(ts)({==})(h), X3.echo(1n, g, 1n+i, rs, ls, gone, cs, cs2, u, w, st, {==}, r, a))

def Root.Memory.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Fl9.Links.miss(ls) ->
    @+q: Ss.Fix -> @+m: U32 -> @+ck: Maybe<&2, Ss.Call> -> N.Cells.real(N.Prog.layout(g), u, cs) -> Ro.Grows(l, g, q, gone, cs, cs2, ck) -> Ro.Check.right(l, g, q, cs2, w, m, ck) -> N.Memory.now(g, q, cs, u, m, ck) -> N.Memory.now(g, q, cs2, w, m, ck)

def Memory.room.link(ss: List<&2, S.Lane>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Fl9.Links.miss(ls), +c: Ss.Call, +b: Nat, h: N.Root.room(Some{c}, ss, N.Prog.layout(g), N.Prog.two(g), u, b)) -> N.Root.room(Some{c}, ss, N.Prog.layout(g), N.Prog.two(g), w, b):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{S.Lane{_, S.Space{_, _, _, _, _, _}}, _} Tuple{+x, Tuple{k, r}}:
      (x, (Word.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.class(), x, {==}, k), r))

def Memory.rests.link(ss: List<&2, S.Lane>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Fl9.Links.miss(ls), +mo: U32, +ck: Maybe<&2, Ss.Call>, +b: Nat, h: N.Root.rests(ss, N.Prog.layout(g), N.Prog.two(g), u, mo, ck, b)) -> N.Root.rests(ss, N.Prog.layout(g), N.Prog.two(g), w, mo, ck, b):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{S.Lane{_, _}, _} Inl{e}:
      Inl{e}
    case Con{S.Lane{_, _}, _} Inr{Tuple{+c, Tuple{k, r}}}:
      Inr{(c, (Word.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.class(), c, {==}, k), r))}

def Memory.same(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Fl9.Links.miss(ls), +i: U32, +x: U32, +t: S.Yes(Re.Told.has(Fl9.Told.links(), i)), +h: S.Link.is(u, N.Prog.two(g), i, x)) -> {S.Link(w, N.Prog.two(g), i) == S.Link(u, N.Prog.two(g), i) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, S.Link(w, N.Prog.two(g), i), Some{x}, S.Link(u, N.Prog.two(g), i), Word.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, i, x, t, h), Equal.sym(Maybe<&2, U32>, S.Link(u, N.Prog.two(g), i), Some{x}, h))

def Memory.Tolds(js: List<&2, U32>) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      Gc.And(S.Yes(Re.Told.has(Fl9.Told.links(), i)), Memory.Tolds(rest))

def Memory.sames(js: List<&2, U32>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Fl9.Links.miss(ls), t: Memory.Tolds(js), h: X6.Somes(js, u, N.Prog.two(g))) -> E.Links.same(js, u, w, N.Prog.two(g)):
  match js t h:
    case Nil{} _ _:
      Unit{}
    case Con{+i, rest} Tuple{+a, t1} Tuple{Tuple{+x, +e}, r}:
      (Memory.same(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, i, x, a, e), Memory.sames(rest, g, l, rs, ls, gone, cs, cs2, u, w, st, mi, t1, r))

def Memory.moved(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w), +mi: Fl9.Links.miss(ls), +re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, ns, ss}), +ne: {Nat.is_eq(l, 0n) == False{} : Bool}, +q: Ss.Fix, +mo: U32, ck: Maybe<&2, Ss.Call>, h: N.Check.now(g, q, S.Cells{m, shown, ns, ss}, u, mo, ck)) -> N.Check.now(g, q, S.Cells{m, shown, ns, ss}, w, mo, ck):
  match ck h:
    case None{} Tuple{+b, Tuple{+a, Tuple{k, Tuple{Tuple{+n, Tuple{hl, hh}}, Tuple{la, Tuple{rs1, Tuple{_, to}}}}}}}:
      (b, (Tu.none.at(g, q, S.Cells{m, shown, ns, ss}, S.Cells{m, shown, ns, ss}, u, w, b, Memory.same(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, G.At.ground(), 0, {==}, X6.none.link(g, q, S.Cells{m, shown, ns, ss}, u, b, a)), a), (k, ((n, (Word.first(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, G.At.hole(), S.Bytes(n), {==}, hl), hh)),
        (Word.first(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, G.At.last(), 0, {==}, la), (Memory.rests.link(ss, g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, mo, None{}, b, rs1), (Unit{}, Tu.spares.told(g, m, shown, ns, ss, m, shown, ns, ss, u, w, mo, b, Tu.spares.refl(None{}, N.Prog.layout(g), m), to))))))))
    case Some{+c} Tuple{+b, Tuple{a, Tuple{+k, Tuple{Tuple{+n, Tuple{hl, hh}}, Tuple{la, Tuple{rs1, Tuple{rm, to}}}}}}}:
      +hd = E.held(g, q, m, shown, ns, ss, u, c, b, a)
      +li = {Memory.sames(E.Marks(), g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))), X6.held.somes(g, q, m, u, c, b, hd)) : E.Links.same(E.Marks(), u, w, N.Prog.two(g))}
      (b, (E.check(g, q, m, shown, ns, ss, w, c, b, E.stays(g, q, m, m, u, w, c, b, Nil{}, li, X6.ends.up(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, ne), Unit{}, Unit{}, (Nil{}, ({==}, Unit{})), hd)),
        (k, ((n, (Word.first(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, G.At.hole(), S.Bytes(n), {==}, hl), hh)), (Word.first(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, G.At.last(), 0, {==}, la), (Memory.rests.link(ss, g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, mo, Some{c}, b, rs1), (Memory.room.link(ss, g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, c, b, rm),
          Tu.told.go(g, c, m, shown, ns, ss, m, shown, ns, ss, u, w, mo, b, to, Tu.link.top(u, w, N.Prog.two(g), li), X6.region.of(g, l, rs, ls, gone, m, shown, ns, ss, cs2, u, w, c, b, mo, X6.step.last(g, l, rs, ls, gone, m, shown, ns, ss, cs2, u, w, st), Tu.held.old(g, q, m, u, c, b, hd), Inl{He.zero(l, ne)}, He.known(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, re), k), {==}))))))))

def Memory.move(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Fl9.Links.miss(ls), +re: N.Cells.real(N.Prog.layout(g), u, cs), +ne: {Nat.is_eq(l, 0n) == False{} : Bool}, +q: Ss.Fix, +mo: U32, +ck: Maybe<&2, Ss.Call>, h: N.Check.now(g, q, cs, u, mo, ck)) -> N.Check.now(g, q, cs, w, mo, ck):
  match cs st re h:
    case S.Cells{+m, +shown, +ns, +ss} +st +re h:
      Memory.moved(g, l, rs, ls, gone, m, shown, ns, ss, cs2, u, w, st, mi, re, ne, q, mo, ck, h)

def Memory.check(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Fl9.Links.miss(ls), +re: N.Cells.real(N.Prog.layout(g), u, cs), +q: Ss.Fix, +mo: U32, +ck: Maybe<&2, Ss.Call>, +ne: {Nat.is_eq(l, 0n) == False{} : Bool}, h: X6.Others(l, g, gone, cs, cs2, ck), +now: N.Check.now(g, q, cs, u, mo, ck)) -> N.Check.now(g, q, cs2, w, mo, ck):
  match h:
    case Tuple{Tuple{+c, +e}, Tuple{c1, Tuple{c2, fu}}}:
      %Equal.sym(Maybe<&2, Ss.Call>, ck, Some{c}, e) : N.Check.now(g, q, cs2, w, mo, _)
      X6.grow(g, l, rs, ls, gone, cs, cs2, u, w, st, q, mo, c, ne, c1, c2, fu, (%e : N.Check.now(g, q, cs, w, mo, _); Memory.move(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, re, ne, q, mo, ck, now)))

def Memory.memory.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Fl9.Links.miss(ls), +re: N.Cells.real(N.Prog.layout(g), u, cs), +q: Ss.Fix, +mo: U32, +ck: Maybe<&2, Ss.Call>, gr: Ro.Grows(l, g, q, gone, cs, cs2, ck), ri: Ro.Check.right(l, g, q, cs2, w, mo, ck), h: N.Memory.now(g, q, cs, u, mo, ck)) -> N.Memory.now(g, q, cs2, w, mo, ck):
  match gr h:
    case Inl{+e} Tuple{+now, pl}:
      (X6.by.lane(l, g, q, cs2, w, mo, ck, ri, +ne => (%e : N.Check.now(g, q, _, w, mo, ck); Memory.move(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, re, ne, q, mo, ck, now))),
        (%e : Gc.And(N.Spaces.pages(N.Cells.lanes(_), N.Prog.layout(g)), N.Root.limits(N.Cells.lanes(_), N.Prog.layout(g), q, ck)); pl))
    case Inr{Tuple{pl, +o}} Tuple{+now, _}:
      (X6.by.lane(l, g, q, cs2, w, mo, ck, ri, +ne => Memory.check(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, re, q, mo, ck, ne, X6.others(l, g, q, gone, cs, cs2, ck, ne, o), now)), pl)

def Memory.memory() -> Root.Memory.law():
  +g => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +mi => +q => +mo => +ck => +re => gr => ri => h => Memory.memory.of(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, re, q, mo, ck, gr, ri, h)

def Root.Pieces.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Fl9.Links.miss(ls) ->
    @+q: Ss.Fix -> @+ck: Maybe<&2, Ss.Call> -> @+r: U32 -> Ro.Grows(l, g, q, gone, cs, cs2, ck) -> Ro.Alone.right(l, g, r, gone, cs, cs2, u) -> Re.Back.fine(l, g, rs, gone, cs, u) ->
      @+m: U32 -> @+p: U32 -> @+k: U32 -> @+c: U32 -> S.Link.is(u, N.Prog.two(g), G.At.mode(), m) -> {m == G.Mode.none() : U32} -> N.Pieces.are(u, N.Prog.two(g), m, p, k, c, cs) -> N.Pieces.are(w, N.Prog.two(g), m, p, k, c, cs2)

def First.pieces.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Fl9.Links.miss(ls), +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +r: U32, +gr: Ro.Grows(l, g, q, gone, cs, cs2, ck), +ar: Ro.Alone.right(l, g, r, gone, cs, cs2, u), +bf: Re.Back.fine(l, g, rs, gone, cs, u), +m: U32, +p: U32, +k: U32, +c: U32, +lm: S.Link.is(u, N.Prog.two(g), G.At.mode(), m), nn: {m == G.Mode.none() : U32}, h: N.Pieces.are(u, N.Prog.two(g), m, p, k, c, cs)) -> N.Pieces.are(w, N.Prog.two(g), m, p, k, c, cs2):
  match h:
    case Inl{Tuple{a, _}}:
      Empty.absurd(N.Pieces.are(w, N.Prog.two(g), m, p, k, c, cs2), K.ft(Empty, Equal.trans(Bool, True{}, U32.is_eq(m, G.Mode.many()), False{}, (%Equal.sym(U32, m, G.Mode.many(), a) : {True{} == U32.is_eq(_, G.Mode.many()) : Bool}; {==}), (%Equal.sym(U32, m, G.Mode.none(), nn) : {U32.is_eq(_, G.Mode.many()) == False{} : Bool}; {==}))))
    case Inr{Tuple{+a, Tuple{b, o}}}:
      Inr{(a, (b, Al.alone(l, g, q, gone, cs, cs2, ck, X3.step.less(g, l, rs, ls, gone, cs, cs2, u, w, st), Al.fits.mode(l, g, r, rs, gone, cs, cs2, u, m, a, lm, bf, ar), gr, o)))}

def First.pieces() -> Root.Pieces.law():
  +g => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +mi => +q => +ck => +r => +gr => +ar => +bf => +m => +p => +k => +c => +lm => nn => h => First.pieces.of(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, q, ck, r, gr, ar, bf, m, p, k, c, lm, nn, h)

def Tasks.Extra(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +b: U32) -> Data:
  Gc.And(Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), Gc.And(Fl9.Links.miss(ls), X7.Dealt(g, b, cs, u)))

def Idle.pieces.told(+b: U32, h: Wa.Bank(b)) -> S.Yes(Re.Told.has(Fl9.Told.links(), U32.add(G.At.pieces(), b))):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, b, 0, e) : S.Yes(Re.Told.has(Fl9.Told.links(), U32.add(G.At.pieces(), _)))
      {==}
    case Inr{+e}:
      %Equal.sym(U32, b, 1, e) : S.Yes(Re.Told.has(Fl9.Told.links(), U32.add(G.At.pieces(), _)))
      {==}

def Idle.piece(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, i: Nat, +b: U32, +bk: Wa.Bank(b), +ne: X8.No(Nat.is_eq(l, i)), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +ex: Tasks.Extra(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, b), g0: N.Due.piece(i, N.Prog.layout(g), N.Prog.two(g), b, S.Cells{m, shown, ns, ss}, u)) -> N.Due.piece(i, N.Prog.layout(g), N.Prog.two(g), b, S.Cells{k, shown2, ns2, ss2}, w):
  match i ne ex g0:
    case 0n _ _ _:
      Unit{}
    case 1n++j +ne Tuple{+st, Tuple{+mi, +de}} Tuple{+p, Tuple{+q, Tuple{+c, Tuple{+a1, Tuple{Tuple{+a2, Tuple{+a3, +a4}}, Tuple{+a5, Inl{a6}}}}}}}:
      +hp = K.le.trans(U32.to_nat(p), Nat.add(N.Spare.pages(c), Nat.add(Nat.mul(U32.to_nat(q), N.Piece.pages(c)), U32.to_nat(p))), U32.to_nat(65535), K.le.trans(U32.to_nat(p), Nat.add(Nat.mul(U32.to_nat(q), N.Piece.pages(c)), U32.to_nat(p)), Nat.add(N.Spare.pages(c), Nat.add(Nat.mul(U32.to_nat(q), N.Piece.pages(c)), U32.to_nat(p))), K.le.right(Nat.mul(U32.to_nat(q), N.Piece.pages(c)), U32.to_nat(p)), K.le.right(N.Spare.pages(c), Nat.add(Nat.mul(U32.to_nat(q), N.Piece.pages(c)), U32.to_nat(p)))), a5)
      (p, (q, (c, (Word.first(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, st, mi, U32.add(G.At.pieces(), b), N.Pieces.word(G.Mode.many(), p, q, c), Idle.pieces.told(b, bk), a1), ((a2, (a3, a4)), (a5, Inl{X8.note(ns, ns2, l, g, gone, S.Cells{m, shown, ns, ss}, u, j, p, c, ne, X8.class.lt(c, a4), X8.placed(g, u, S.Cells{m, shown, ns, ss}, b, j, p, q, c, a1, a2, hp, a3, a4, de), X8.gone.of(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, st), X8.had.of(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, Ta.world(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, h)), a6)}))))))
    case 1n++j +ne Tuple{+st, Tuple{+mi, _}} Tuple{+p, Tuple{+q, Tuple{+c, Tuple{a1, Tuple{a2, Tuple{a5, Inr{Tuple{+t, Tuple{+ei, a6}}}}}}}}}:
      (p, (q, (c, (Word.first(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, st, mi, U32.add(G.At.pieces(), b), N.Pieces.word(G.Mode.many(), p, q, c), Idle.pieces.told(b, bk), a1), (a2, (a5, Inr{(t, (He.fst(Ap.Of(ss2, 1n+j, t), Gc.Le(2n+j, 64n), Ta.place(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, 1n+j, t, ne, ei, h)), a6))}))))))

def Idle.waits(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +n: Lr.Nums, +b: U32, +bk: Wa.Bank(b), +e: U32, +i: Nat, +hi: Gc.Le(1n+i, 64n), +ne: X8.No(Nat.is_eq(l, i)), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +ex: Tasks.Extra(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, b), g0: N.Lane.waits(n, N.Prog.layout(g), N.Prog.two(g), b, e, i, S.Cells{m, shown, ns, ss}, u)) -> N.Lane.waits(n, N.Prog.layout(g), N.Prog.two(g), b, e, i, S.Cells{k, shown2, ns2, ss2}, w):
  match g0:
    case Tuple{Tuple{+v, Tuple{+y, a}}, Tuple{c, d}}:
      (X8.still(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, hi, ne, h, v, Ta.view(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, v, ne, hi, h, y), a), (X8.room(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, n, e, i, hi, ne, h, c), Idle.piece(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, b, bk, ne, h, ex, d)))

def Parks.width.told(+b: U32, h: Wa.Bank(b)) -> S.Yes(Re.Told.has(Fl9.Told.links(), U32.add(G.At.width(), b))):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, b, 0, e) : S.Yes(Re.Told.has(Fl9.Told.links(), U32.add(G.At.width(), _)))
      {==}
    case Inr{+e}:
      %Equal.sym(U32, b, 1, e) : S.Yes(Re.Told.has(Fl9.Told.links(), U32.add(G.At.width(), _)))
      {==}

def Parks.wide(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +xs: List<&2, U32>, +b: U32, +wd: Nat, +bk: Wa.Bank(b), ex: Tasks.Extra(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, b), h: X9.Wide(xs, u, N.Prog.two(g), b, wd)) -> X9.Wide(xs, w, N.Prog.two(g), b, wd):
  match ex h:
    case Tuple{+st, Tuple{+mi, _}} Tuple{a, Tuple{+x, Tuple{c, d}}}:
      (a, (x, (Word.first(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, st, mi, U32.add(G.At.width(), b), x, Parks.width.told(b, bk), c), d)))

def Parks.due(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(rs, ids, u), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +id: Nat, +f: S.Offer, +fs: S.Frames(), +i: Nat, +p: S.Point, +es: X9.Es(), +hw: Gc.Le(wd, 64n), +bk: Wa.Bank(N.Other(r)), +ne: X9.No(Nat.is_eq(l, i)), +ex: Tasks.Extra(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, N.Other(r)), +iz: S.Yes(S.Nats.has(ids, id)), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), a: N.Task.due(N.Turn{g, q, s, r, e, wd}, o, S.Cells{m, shown, ns, ss}, u, S.Task{Some{S.Own{id, f, fs}}, S.Hand.runs{i}, p, es})) ->
  N.Task.due(N.Turn{g, q, s, r, e, wd}, o, S.Cells{k, shown2, ns2, ss2}, w, S.Task{Some{S.Own{id, f, fs}}, S.Hand.runs{i}, p, es}):
  match a:
    case Tuple{Tuple{+a1, wt}, Tuple{a2, Tuple{a3, Tuple{+xs, Tuple{+j, Tuple{+n, Tuple{+b1, Tuple{b2, Tuple{+b3, Tuple{+b4, b5}}}}}}}}}}:
      +hx = K.le.trans(List.length(&2, U32, xs), wd, 64n, X9.wide.few(xs, u, N.Prog.two(g), N.Other(r), wd, b3), hw)
      ((a1, Idle.waits(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, N.Prog.nums(g), N.Other(r), bk, e, i, X9.among(o, i, wd, hw, a1), ne, h, ex, wt)), (a2, (Ta.record(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, id, S.Offer.frame(f), fs, h, iz, a3), (xs, (j, (n, (b1, X9.boards(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, xs, i, j, n, U32.is_eq(N.Other(r), 1), e, S.Bytes(id), wd, N.Other(r), hx, b1, Ta.world(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, h), b2, Parks.wide(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, xs, N.Other(r), wd, bk, ex, b3), b4, b5))))))))

def Walk.due(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(rs, ids, u), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, own: Maybe<&2, S.Own>, hd: S.Hand, +p: S.Point, +es: X10.Es(), +hw: Gc.Le(wd, 64n), +bk: Wa.Bank(r), +ex: Tasks.Extra(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, N.Other(r)), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), f: X10.Fit(own, hd, p, es, l, ids), a: N.Task.due(N.Turn{g, q, s, r, e, wd}, o, S.Cells{m, shown, ns, ss}, u, S.Task{own, hd, p, es})) -> N.Task.due(N.Turn{g, q, s, r, e, wd}, o, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, hd, p, es}):
  match own hd f a:
    case Some{S.Own{+id, +fr, +fs}} S.Hand.runs{+i} Tuple{f1, Tuple{f2, _}} a:
      Parks.due(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, q, s, r, e, wd, o, id, fr, fs, i, p, es, hw, Wa.other(r, bk), X10.alone(Nat.is_eq(l, i), f1), ex, f2, h, a)
    case None{} _ _ no:
      match no:
    case Some{S.Own{_, _, _}} S.Hand.parks{} _ no:
      match no:
    case Some{S.Own{_, _, _}} S.Hand.leaves{_} _ no:
      match no:
    case Some{S.Own{_, _, _}} S.Hand.left{} _ no:
      match no:

def Walk.now(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(rs, ids, u), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +said: Re.Nats(), +own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: X10.Es(), +hw: Gc.Le(wd, 64n), +bk: Wa.Bank(r), +way: Ki.Ways(own, l, g, rs, gone, ss, u), +ex: Tasks.Extra(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, N.Other(r)), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +f: X10.Fit(own, hd, p, es, l, ids),
  a: N.Task.now.far(nr, N.Turn{g, q, s, r, e, wd}, o, said, S.Cells{m, shown, ns, ss}, u, S.Task{own, hd, p, es})) -> N.Task.now.far(nr, N.Turn{g, q, s, r, e, wd}, o, said, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, hd, p, es}):
  match a:
    case Inl{a}:
      Inl{X10.goes(nr, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, e, said, own, hd, p, es, way, h, f, a)}
    case Inr{Inl{a}}:
      Inr{Inl{Walk.due(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, q, s, r, e, wd, o, own, hd, p, es, hw, bk, ex, h, f, a)}}
    case Inr{Inr{Inl{a}}}:
      Inr{Inr{Inl{X10.leaves(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, r, bk, e, said, own, hd, p, es, h, f, a)}}}
    case Inr{Inr{Inr{Inl{a}}}}:
      Inr{Inr{Inr{Inl{X10.leaves(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, N.Other(r), Wa.other(r, bk), e, said, own, hd, p, es, h, f, a)}}}}
    case Inr{Inr{Inr{Inr{Inl{Tuple{a, b}}}}}}:
      Inr{Inr{Inr{Inr{Inl{(X10.left(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, r, bk, own, hd, p, es, h, f, a), X10.left(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, N.Other(r), Wa.other(r, bk), own, hd, p, es, h, f, b))}}}}}
    case Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Inr{Inr{Inr{Inr{Inr{X10.parks(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, said, own, hd, p, es, h, f, a)}}}}}

def Walk.walk(+nr: Maybe<&2, N.Far>, ts: Re.Tasks(), +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(rs, ids, u), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +said: Re.Nats(), +hw: Gc.Le(wd, 64n), +bk: Wa.Bank(r), +way: X10.Ways(ts, l, g, rs, gone, ss, u), +ex: Tasks.Extra(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, N.Other(r)), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), f: X10.Fits(ts, l, ids), a: N.Tasks.now.far(nr, ts, N.Turn{g, q, s, r, e, wd}, o, said, S.Cells{m, shown, ns, ss}, u)) ->
  N.Tasks.now.far(nr, ts, N.Turn{g, q, s, r, e, wd}, o, said, S.Cells{k, shown2, ns2, ss2}, w):
  match ts way f a:
    case Nil{} _ _ _:
      Unit{}
    case Con{S.Task{+own, +hd, +p, +es}, +rest} +way Tuple{f, fr} Tuple{a, ar}:
      (Walk.now(nr, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, q, s, r, e, wd, o, said, own, hd, p, es, hw, bk, X10.way.head(own, hd, p, es, rest, l, g, rs, gone, ss, u, way), ex, h, f, a), Walk.walk(nr, rest, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, q, s, r, e, wd, o, said, hw, bk, X10.way.tail(own, hd, p, es, rest, l, g, rs, gone, ss, u, way), ex, h, fr, ar))

def Kinds.of(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), cs: S.Cells, cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +us: Re.Tasks(), +o: Nat, +said: Re.Nats(), +hw: Gc.Le(wd, 64n), +bk: Wa.Bank(r),
  +way: Gc.Alt(Re.Back.fine(l, g, rs, gone, cs, u), X10.Owned(Re.Tasks.but(us, l))), +mi: Fl9.Links.miss(ls), +de: X7.Dealt(g, N.Other(r), cs, u), +re: N.Cells.real(N.Prog.layout(g), u, cs), +hs: Re.Recs.harmless(rs, List.append(&2, Nat, S.Tasks.owns(Re.Tasks.but(us, l)), S.Tasks.wants(Re.Tasks.but(us, l))), u), a: N.Tasks.now.far(nr, Re.Tasks.but(us, l), N.Turn{g, q, s, r, e, wd}, o, said, cs, u)) ->
  N.Tasks.now.far(nr, Re.Tasks.but(us, l), N.Turn{g, q, s, r, e, wd}, o, said, cs2, w):
  match cs cs2 st way re de a:
    case S.Cells{+m, +shown, +ns, +ss} S.Cells{+k, +shown2, +ns2, +ss2} +st +way +re +de a:
      +ts = Re.Tasks.but(us, l)
      +ids = List.append(&2, Nat, S.Tasks.owns(ts), S.Tasks.wants(ts))
      Walk.walk(nr, ts, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, q, s, r, e, wd, o, said, hw, bk, way, (st, (mi, de)), X10.setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, st, re), X11.fits(us, l, X10.in.left(S.Tasks.owns(ts), S.Tasks.wants(ts), ids, X10.in.all(ids))), a)

def Tasks.Tasks.law() -> Type:
  @+nr: Maybe<&2, N.Far> -> @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) ->
    @+us: Re.Tasks() -> @+o: Nat -> @+said: Re.Nats() -> Gc.Le(1n+l, o) -> Gc.Le(wd, 64n) -> S.Yes(U32.is_lt(r, 2)) -> Re.Back.fine(l, g, rs, gone, cs, u) -> N.Spaces.order(N.Cells.lanes(cs), N.Prog.layout(g)) -> N.Cells.real(N.Prog.layout(g), u, cs) ->
      Re.Recs.harmless(rs, List.append(&2, Nat, S.Tasks.owns(Re.Tasks.but(us, l)), S.Tasks.wants(Re.Tasks.but(us, l))), u) -> Fl9.Links.miss(ls) -> X7.Dealt(g, N.Other(r), cs, u) ->
        N.Tasks.now.far(nr, Re.Tasks.but(us, l), N.Turn{g, q, s, r, e, wd}, o, said, cs, u) -> N.Tasks.now.far(nr, Re.Tasks.but(us, l), N.Turn{g, q, s, r, e, wd}, o, said, cs2, w)

def Kinds.tasks() -> Tasks.Tasks.law():
  +nr => +g => +q => +s => +r => +e => +wd => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +us => +o => +said => ho => +hw => hr => +way => ho2 => +re => +hs => +mi => +de => a =>
    Kinds.of(nr, g, q, s, r, e, wd, l, rs, ls, gone, cs, cs2, u, w, st, us, o, said, hw, Ac.bit(r, b => Wa.Bank(b), hr, Inl{{==}}, Inr{{==}}), Inl{way}, mi, de, re, hs, a)

def Join.tasks(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +a: S.All, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ba: Re.Back.fine(l, g, rs, gone, cs, u), +over: Re.Echo.over(g, l, ls, u), +re: N.Cells.real(N.Prog.layout(g), u, cs), rr: X.Recs.right(rs, l, a, u, N.Turn{g, q, s, r, e, wd}, w), od: N.Spaces.order(N.Cells.lanes(cs), N.Prog.layout(g)), +mi: Fl9.Links.miss(ls), +de: X7.Dealt(g, N.Other(r), cs, u),
  h: N.Tasks.now.far(nr, Re.Tasks.but(N.All.tasks(a), l), N.Turn{g, q, s, r, e, wd}, 1n+l, S.Said.ids(N.All.said(a)), cs, u)) -> N.Tasks.now.far(nr, Re.Tasks.but(N.All.tasks(a), l), N.Turn{g, q, s, r, e, wd}, 1n+l, S.Said.ids(N.All.said(a)), cs2, w):
  match rr:
    case Tuple{ha, _}:
      Kinds.tasks()(nr)(g)(q)(s)(r)(e)(wd)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(N.All.tasks(a))(1n+l)(S.Said.ids(N.All.said(a)))(K.le.refl(1n+l))(hw)(hr)(ba)(od)(re)(ha)(mi)(de)(h)

def Join.others(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +a: S.All, +m: U32, +p: U32, +k: U32, +c: U32, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ba: Re.Back.fine(l, g, rs, gone, cs, u), +over: Re.Echo.right(g, l, ls, S.Tasks.owns(N.All.tasks(a)), u, w), +rr: X.Recs.right(rs, l, a, u, N.Turn{g, q, s, r, e, wd}, w), +n1: X.Ids.noted(a, cs), +n2: X.Ids.noted(a, cs2), +tn: X.Told.new(g, rs, cs, cs2, w),
  +pi: N.Pieces.are(u, N.Prog.two(g), m, p, k, c, cs), +cl: N.Class.now(u, N.Prog.two(g)), +mi: Fl9.Links.miss(ls), +mb: Re.Links.boards(ls), +rp: N.Read.pieces(u, N.Prog.two(g), N.Other(r), p, k, c, cs), l1: Ce.Real.law(), l2: Ce.Told.law(), h: X.Others.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, N.All.tasks(a), cs, u, p, k, c)) -> X.Others.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, N.All.tasks(a), cs2, w, p, k, c):
  match h:
    case Tuple{Tuple{Tuple{_, Tuple{+re, to}}, Tuple{Tuple{od, _}, on}}, Tuple{tk, Tuple{sa, Tuple{rc, Tuple{+ec, +la}}}}}:
      +ov2 = Re.right.over(g, l, ls, S.Tasks.owns(N.All.tasks(a)), u, w, over)
      X5.others.of(nr, g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, p, k, c, X5.after(g, l, rs, ls, gone, cs, cs2, u, w, st), l1(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(re), X5.told(g, l, rs, ls, gone, cs, cs2, u, w, st, re, l2, tn, to), on, Join.tasks(nr, g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, st, hw, hr, ba, ov2, re, rr, od, mi, (m, (p, (k, (c, (rp, pi))))), tk), X5.records(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, st, hw, hr, mb, ov2, re, rr, n1, n2, so => Lr2.state(N.Turn{g, q, s, r, e, wd}, 1n+l, g, l, rs, ls, gone, cs, cs2, u, w, e, a, p, k, c, st, re, n1, over, ec, la, so), sa, rc),
        X5.echo(l, g, q, s, r, e, wd, rs, ls, gone, cs, cs2, u, w, st, N.All.tasks(a), S.Said.ids(N.All.said(a)), hw, hr, mb, re, X5.works(rs, l, a, u, N.Turn{g, q, s, r, e, wd}, w, rr), ec), X5.lanes(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, m, p, k, c, st, hw, hr, mb, ov2, re, rr, pi, cl, la))

def Join.body(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +a: S.All, +m: U32, +p: U32, +k: U32, +c: U32, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Fl9.Links.miss(ls), +nn: {m == G.Mode.none() : U32}, +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ba: Re.Back.fine(l, g, rs, gone, cs, u), +over: Re.Echo.right(g, l, ls, S.Tasks.owns(N.All.tasks(a)), u, w), +rr: X.Recs.right(rs, l, a, u, N.Turn{g, q, s, r, e, wd}, w), +n1: X.Ids.noted(a, cs), +n2: X.Ids.noted(a, cs2), +tn: X.Told.new(g, rs, cs, cs2, w),
  +gr: Ro.Grows(l, g, q, gone, cs, cs2, N.All.check(a)), +ar: Ro.Alone.right(l, g, r, gone, cs, cs2, u), +rp: N.Read.pieces(u, N.Prog.two(g), N.Other(r), p, k, c, cs), ck: Ro.Check.right(l, g, q, cs2, w, m, N.All.check(a)), l1: Ce.Real.law(), l2: Ce.Told.law(), h: X.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c)) -> X.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs2, w, m, p, k, c):
  match h:
    case Tuple{+o, Tuple{Tuple{Tuple{b1, bl}, b2}, Tuple{Tuple{b3, Tuple{b4, Tuple{bn, ba2}}}, Tuple{b5, Tuple{Tuple{Tuple{b6, +b7}, b8}, Tuple{+b9, Tuple{+pi, b10}}}}}}}:
      +two = N.Prog.two(g)
      +ts = N.All.tasks(a)
      +mb = {Join.boards.miss(ls, mi) : Re.Links.boards(ls)}
      +cl = X5.class(u, two, b7)
      +re = X5.real.of(nr, g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, p, k, c, o)
      +l64 = K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), X5.number(g, l, rs, ls, gone, cs, cs2, u, w, st))
      (Join.others(nr, g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, m, p, k, c, st, hw, hr, ba, over, rr, n1, n2, tn, pi, cl, mi, mb, rp, l1, l2, o), (((Bo.boards()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(l)(r)(e)(ts)(l64)(hr)(b1), Li.lines.before(g, l, rs, ls, gone, cs, u, w, r, e, l64, Li.pre(g, l, rs, ls, gone, cs, cs2, u, w, st), bl)), Bo.pages()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(Nat.sub(l, 1n))(r)(e)(p)(k)(c)(m)(pi)(cl)(X5.pred(l))(hr)(b2)),
        ((Bo.mode()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(r)(e)(ts)(l)(m)(l64)(hr)(b3), (b4, (X5.new(l, g, rs, ls, gone, cs, cs2, u, w, st, m, bn), First.asked(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, m, nn, ba2)))), (Memory.memory()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(q)(m)(N.All.check(a))(re)(gr)(ck)(b5),
          (((Join.link(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.epoch(), e, {==}, b6), First.root()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(b7)), Join.idle(l, g, rs, ls, gone, cs, cs2, u, w, st, mi, re, r, ts, b8)), (Join.link(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.mode(), m, {==}, b9), (First.pieces()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(q)(N.All.check(a))(r)(gr)(ar)(ba)(m)(p)(k)(c)(b9)(nn)(pi), b10)))))))

def Join.both(+nr: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +a: S.All, +m: U32, +p: U32, +k: U32, +c: U32, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Fl9.Links.miss(ls), +nn: {m == G.Mode.none() : U32}, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ba: Re.Back.fine(l, g, rs, gone, cs, u), +over: Re.Echo.right(g, l, ls, S.Tasks.owns(N.All.tasks(a)), u, w), +rr: X.Recs.right(rs, l, a, u, N.Turn{g, q, s, r, e, wd}, w), +n1: X.Ids.noted(a, cs), +n2: X.Ids.noted(a, cs2), +tn: X.Told.new(g, rs, cs, cs2, w),
  +gr: Ro.Grows(l, g, q, gone, cs, cs2, N.All.check(a)), +ar: Ro.Alone.right(l, g, r, gone, cs, cs2, u), ck: Ro.Check.right(l, g, q, cs2, w, m, N.All.check(a)), +hb: X.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c), +hd: X.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs, u, m, p, k, c), x: Gc.And(N.Cells.real(N.Prog.layout(g), u, cs), Gc.And(N.Pieces.are(u, N.Prog.two(g), m, p, k, c, cs), N.Class.now(u, N.Prog.two(g))))) ->
    Gc.And(X.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs2, w, m, p, k, c), X.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs2, w, m, p, k, c)):
  match x:
    case Tuple{+re, Tuple{+pi, +cl}}:
      (Join.body(nr, g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, m, p, k, c, st, mi, nn, hw, hr, ba, over, rr, n1, n2, tn, gr, ar, X5.read.in(g, l, q, s, r, e, wd, w0, a, cs, u, m, p, k, c, hd), ck, Rl.real(), Td.told(), hb), Join.reads(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, w0, a, m, p, k, c, st, mi, Join.boards.miss(ls, mi), gr, ar, re, pi, cl, hw, h0, hr, rr, hd))

def Join.rest.but() -> All.Buts.law():
  +nr => +g => +q => +s => +r => +e => +wd => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +a => +w0 => +m => +p => +k => +c => +hw => +h0 => +hr => +st => +mi => +nn => +ba => +over => +rr => +n1 => +n2 => +tn => +gr => +ar => ck => +hb => +hd =>
    Join.both(nr, g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, w0, a, m, p, k, c, st, mi, nn, hw, h0, hr, ba, over, rr, n1, n2, tn, gr, ar, ck, hb, hd, X5.mode.in(nr, g, l, q, s, r, e, wd, a, cs, u, m, p, k, c, hb))

def Join.rest() -> All.Rest.law():
  +nr => +g => +q => +s => +r => +e => +wd => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +a => +w0 => +m => +p => +k => +c => +hw => +h0 => +hr => +st => +mi => +nn => +ba => +over => +rr => +n1 => +n2 => +tn => +gr => +ar => ck => hb => +hd =>
    Join.rest.but()(nr)(g)(q)(s)(r)(e)(wd)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(a)(w0)(m)(p)(k)(c)(hw)(h0)(hr)(st)(mi)(nn)(ba)(over)(rr)(n1)(n2)(tn)(gr)(ar)(ck)(X5.forget(nr, g, q, s, r, e, wd, l, a, cs, u, m, p, k, c, hb))(hd)

def Room.moved(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: X12.Lanes(), +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, Nil{}, S.Cells{m, shown, ns, ss}, cs2, u, w), +mi: Fl9.Links.miss(ls), +re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, ns, ss}), up: E.Ends.up(u, w), +lo: Gc.Le(1n, Rt.Layout.old(N.Prog.layout(g))), +q: Ss.Fix, +mo: U32, +c: Ss.Call, h: N.Check.now(g, q, S.Cells{m, shown, ns, ss}, u, mo, Some{c})) -> N.Check.now(g, q, S.Cells{m, shown, ns, ss}, w, mo, Some{c}):
  match h:
    case Tuple{+b, Tuple{a, Tuple{+k, Tuple{Tuple{+n, Tuple{hl, hh}}, Tuple{la, Tuple{rs1, Tuple{rm, to}}}}}}}:
      +cs = {S.Cells{m, shown, ns, ss} : S.Cells}
      +hd = E.held(g, q, m, shown, ns, ss, u, c, b, a)
      +li = {Memory.sames(E.Marks(), g, l, rs, ls, Nil{}, cs, cs2, u, w, st, mi, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))), X6.held.somes(g, q, m, u, c, b, hd)) : E.Links.same(E.Marks(), u, w, N.Prog.two(g))}
      (b, (E.check(g, q, m, shown, ns, ss, w, c, b, E.stays(g, q, m, m, u, w, c, b, Nil{}, li, up, Unit{}, Unit{}, (Nil{}, ({==}, Unit{})), hd)),
        (k, ((n, (Word.first(g, l, rs, ls, Nil{}, cs, cs2, u, w, st, mi, G.At.hole(), S.Bytes(n), {==}, hl), hh)), (Word.first(g, l, rs, ls, Nil{}, cs, cs2, u, w, st, mi, G.At.last(), 0, {==}, la), (Memory.rests.link(ss, g, l, rs, ls, Nil{}, cs, cs2, u, w, st, mi, mo, Some{c}, b, rs1), (Memory.room.link(ss, g, l, rs, ls, Nil{}, cs, cs2, u, w, st, mi, c, b, rm),
          Tu.told.go(g, c, m, shown, ns, ss, m, shown, ns, ss, u, w, mo, b, to, Tu.link.top(u, w, N.Prog.two(g), li), X6.region.of(g, l, rs, ls, Nil{}, m, shown, ns, ss, cs2, u, w, c, b, mo, X6.step.last(g, l, rs, ls, Nil{}, m, shown, ns, ss, cs2, u, w, st), Tu.held.old(g, q, m, u, c, b, hd), Inr{lo}, He.known(g, l, rs, ls, Nil{}, cs, cs2, u, w, st, re), k), {==}))))))))

def Step.moved(+g: N.Prog, +l: Nat, +ls: List<&2, U32>, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: X13.Lanes(), +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, Nil{}, ls, Nil{}, S.Cells{m, shown, ns, ss}, cs2, u, w), +mi: Fl9.Links.miss(ls), +re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, ns, ss}), up: E.Ends.up(u, w), +lo: Gc.Le(1n, Rt.Layout.old(N.Prog.layout(g))), +q: Ss.Fix, +mo: U32, ck: Maybe<&2, Ss.Call>,
  h: N.Check.now(g, q, S.Cells{m, shown, ns, ss}, u, mo, ck)) -> N.Check.now(g, q, S.Cells{m, shown, ns, ss}, w, mo, ck):
  match ck h:
    case None{} Tuple{+b, Tuple{+a, Tuple{k, Tuple{Tuple{+n, Tuple{hl, hh}}, Tuple{la, Tuple{rs1, Tuple{_, to}}}}}}}:
      +cs = {S.Cells{m, shown, ns, ss} : S.Cells}
      (b, (Tu.none.at(g, q, cs, cs, u, w, b, Memory.same(g, l, Nil{}, ls, Nil{}, cs, cs2, u, w, st, mi, G.At.ground(), 0, {==}, X6.none.link(g, q, cs, u, b, a)), a), (k, ((n, (Word.first(g, l, Nil{}, ls, Nil{}, cs, cs2, u, w, st, mi, G.At.hole(), S.Bytes(n), {==}, hl), hh)),
        (Word.first(g, l, Nil{}, ls, Nil{}, cs, cs2, u, w, st, mi, G.At.last(), 0, {==}, la), (Memory.rests.link(ss, g, l, Nil{}, ls, Nil{}, cs, cs2, u, w, st, mi, mo, None{}, b, rs1), (Unit{}, Tu.spares.told(g, m, shown, ns, ss, m, shown, ns, ss, u, w, mo, b, Tu.spares.refl(None{}, N.Prog.layout(g), m), to))))))))
    case Some{+c} h:
      Room.moved(g, l, Nil{}, ls, m, shown, ns, ss, cs2, u, w, st, mi, re, up, lo, q, mo, c, h)

def Decide.Wrote(+g: N.Prog, +l: Nat, +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.Le(1n+l, 64n), Re.Room(N.Prog.two(g))), Gc.And(Sa.Keeps(Re.Zones(g, l, cs, Nil{}, ls, Nil{}), u, w), Gc.And(Re.Links.fine(ls), Gc.And(Fl9.Links.miss(ls), Gc.And(Re.Echo.still(ls), Re.Memory.fits(u))))))

def Decide.step(+g: N.Prog, +l: Nat, +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, c: X14.Cells(g, cs, u), k: Decide.Wrote(g, l, ls, cs, u, w)) -> Re.Step(g, l, Nil{}, ls, Nil{}, cs, cs, u, w):
  match c k:
    case Tuple{f, Tuple{re, Tuple{o, fw}}} Tuple{a, Tuple{+k, Tuple{lf, Tuple{_, Tuple{_, mf}}}}}:
      +sz = {Rl.size.keeps(Re.Zones(g, l, cs, Nil{}, ls, Nil{}), u, w, 1, k, {==}) : {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}}
      (a, (k, (X14.cells(N.Prog.layout(g), l, cs, f, o, fw), ((Inl{{==}}, Unit{}), (lf, (X14.ends(l, g, cs, u, w, sz, re), Fs.fits.of(u, w, sz, mf)))))))
