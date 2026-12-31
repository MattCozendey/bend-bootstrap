# The checkpoint, the pages and the limits after a turn
# =====================================================
#
# Memory.law of ./lanes_rest_root.bend. First the buffers change and the cells stay (moved): all words of the checkpoint are links that the turn does not write. Then the cells change and the buffers stay (turned), with the lemmas
# of ./lanes_rest_past.bend: only for another lane than the first, as the owner of a turn of the first lane says the clause again.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_now.bend as N
import ./lanes_ground.bend as E
import ./lanes_ground_turn.bend as Tu
import ./lanes_rest.bend as Re
import ./lanes_rest_root.bend as Ro
import ./lanes_rest_word.bend as Wo
import ./lanes_rest_past.bend as Pa

# The words of the first lane
# ---------------------------

# each of them has some word
def Somes(js: List<&2, U32>, +v: Mm.Buffers, +two: Nat) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      Gc.And(Hp.Ex(U32, x => S.Link.is(v, two, i, x)), Somes(rest, v, two))

def Tolds(js: List<&2, U32>) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      Gc.And(S.Yes(Re.Told.has(Re.Told.links(), i)), Tolds(rest))

def same(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +i: U32, +x: U32, +t: S.Yes(Re.Told.has(Re.Told.links(), i)), +h: S.Link.is(u, N.Prog.two(g), i, x)) -> {S.Link(w, N.Prog.two(g), i) == S.Link(u, N.Prog.two(g), i) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, S.Link(w, N.Prog.two(g), i), Some{x}, S.Link(u, N.Prog.two(g), i), Wo.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, i, x, t, h), Equal.sym(Maybe<&2, U32>, S.Link(u, N.Prog.two(g), i), Some{x}, h))

def sames(js: List<&2, U32>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), t: Tolds(js), h: Somes(js, u, N.Prog.two(g))) -> E.Links.same(js, u, w, N.Prog.two(g)):
  match js t h:
    case Nil{} _ _:
      Unit{}
    case Con{+i, rest} Tuple{+a, t1} Tuple{Tuple{+x, +e}, r}:
      (same(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, i, x, a, e), sames(rest, g, l, rs, ls, gone, cs, cs2, u, w, st, mi, t1, r))

def held.somes(g: N.Prog, +q: Ss.Fix, +m: H.Mem(), +v: Mm.Buffers, +c: Ss.Call, +b: Nat, h: E.Held(g, q, m, v, c, b)) -> Somes(E.Marks(), v, N.Prog.two(g)):
  match g h:
    case N.Prog{_, _, _, _, +two, _} Tuple{Ss.Here{_, Gc.Regs{_, _, +from, +to, +top, +full, _, _}, _, _, _}, Tuple{+a, Tuple{+fw, Tuple{_, Tuple{Tuple{Tuple{t0, _}, Tuple{t1, Tuple{t2, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{t3, Tuple{t4, Tuple{t5, Tuple{t6, _}}}}}}}}}}}}}}}}, _}}}}}:
      ((S.Bytes(b), t0), ((S.Bytes(a), t1), ((fw, t2), ((S.Bytes(Gc.Wd.place(from)), t3), ((S.Bytes(Gc.Wd.place(to)), t4), ((S.Bytes(top), t5), ((S.Bytes(full), t6), Unit{})))))))

def none.link(g: N.Prog, +q: Ss.Fix, cs: S.Cells, +v: Mm.Buffers, +b: Nat, h: N.Check.at(g, q, cs, v, None{}, b)) -> S.Link.is(v, N.Prog.two(g), G.At.ground(), 0):
  match g cs h:
    case N.Prog{_, _, _, _, _, _} S.Cells{_, _, _, _} h:
      h

def rests.link(ss: List<&2, S.Lane>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +mo: U32, +ck: Maybe<&2, Ss.Call>, +b: Nat, h: N.Root.rests(ss, N.Prog.layout(g), N.Prog.two(g), u, mo, ck, b)) -> N.Root.rests(ss, N.Prog.layout(g), N.Prog.two(g), w, mo, ck, b):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{S.Lane{_, _}, _} Inl{e}:
      Inl{e}
    case Con{S.Lane{_, _}, _} Inr{Tuple{+c, Tuple{k, r}}}:
      Inr{(c, (Wo.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.class(), c, {==}, k), r))}

def room.link(ss: List<&2, S.Lane>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +c: Ss.Call, +b: Nat, h: N.Root.room(Some{c}, ss, N.Prog.layout(g), N.Prog.two(g), u, b)) -> N.Root.room(Some{c}, ss, N.Prog.layout(g), N.Prog.two(g), w, b):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{S.Lane{_, S.Space{_, _, _, _, _, _}}, _} Tuple{+x, Tuple{k, r}}:
      (x, (Wo.first(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.class(), x, {==}, k), r))

# LEMMA: the clause on the checkpoint, for the cells before the turn and the buffers after it
def moved(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w), +mi: Re.Links.miss(ls), +q: Ss.Fix, +mo: U32, ck: Maybe<&2, Ss.Call>, h: N.Check.now(g, q, S.Cells{m, shown, ns, ss}, u, mo, ck)) -> N.Check.now(g, q, S.Cells{m, shown, ns, ss}, w, mo, ck):
  match ck h:
    case None{} Tuple{+b, Tuple{+a, Tuple{k, Tuple{Tuple{+n, Tuple{hl, hh}}, Tuple{la, Tuple{re, _}}}}}}:
      (b, (Tu.none.at(g, q, S.Cells{m, shown, ns, ss}, S.Cells{m, shown, ns, ss}, u, w, b, same(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, G.At.ground(), 0, {==}, none.link(g, q, S.Cells{m, shown, ns, ss}, u, b, a)), a), (k, ((n, (Wo.first(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, G.At.hole(), S.Bytes(n), {==}, hl), hh)),
        (Wo.first(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, G.At.last(), 0, {==}, la), (rests.link(ss, g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, mo, None{}, b, re), Unit{}))))))
    case Some{+c} Tuple{+b, Tuple{a, Tuple{k, Tuple{Tuple{+n, Tuple{hl, hh}}, Tuple{la, Tuple{re, rm}}}}}}:
      +hd = E.held(g, q, m, shown, ns, ss, u, c, b, a)
      (b, (E.check(g, q, m, shown, ns, ss, w, c, b, E.stays(g, q, m, m, u, w, c, b, Nil{}, sames(E.Marks(), g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))), held.somes(g, q, m, u, c, b, hd)), Unit{}, Unit{}, (Nil{}, ({==}, Unit{})), hd)),
        (k, ((n, (Wo.first(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, G.At.hole(), S.Bytes(n), {==}, hl), hh)), (Wo.first(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, G.At.last(), 0, {==}, la), (rests.link(ss, g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, mo, Some{c}, b, re), room.link(ss, g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, c, b, rm)))))))

def move(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +q: Ss.Fix, +mo: U32, +ck: Maybe<&2, Ss.Call>, h: N.Check.now(g, q, cs, u, mo, ck)) -> N.Check.now(g, q, cs, w, mo, ck):
  match cs st h:
    case S.Cells{+m, +shown, +ns, +ss} +st h:
      moved(g, l, rs, ls, gone, m, shown, ns, ss, cs2, u, w, st, mi, q, mo, ck, h)

# The cells
# ---------

def notes.past(+y: Rt.Layout, +c: Ss.Call, +b: Nat, +mo: U32, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, h: N.Check.kept(y, Some{c}, b, mo, S.Cells{m, shown, ns, ss})) -> N.Notes.past(ns, b):
  (_, (_, (_, (_, p)))) = h
  p

# LEMMA: the clause, for the buffers after the turn and the cells after it
def turned(+g: N.Prog, +q: Ss.Fix, +l: Nat, +m: H.Mem(), +m2: H.Mem(), +shown: H.Spots(), +js: H.Spots(), +ns: H.Spots(), +ns2: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +rs: Re.Recs(), +gone: H.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +c: Ss.Call, +mo: U32,
  +f: Tu.Fine(N.Prog.layout(g), shown, ns, ss), +r: Re.Recs.now(rs, S.Cells{m, shown, ns, ss}, u, w), +hg: Re.All.had(gone, ns), +h2: Re.Notes.step(ns, ns2, Re.New.places(ss, l, N.Prog.layout(g), gone)), +e: {P.Lanes.less(ss, l) == P.Lanes.less(ss2, l) : List<&2, S.Lane>}, +nw: Re.Shown.new(js, Re.New.places(ss, l, N.Prog.layout(g), gone)),
  +c1: P.Cover(Re.Own.spans(ss2, l, N.Prog.layout(g)), Ap.app(Re.Own.spans(ss, l, N.Prog.layout(g)), gone)), +c2: P.Cover(Re.Own.room(ss2, l, N.Prog.layout(g)), Re.New.places(ss, l, N.Prog.layout(g), gone)), +fu: Ro.Some.words(gone),
  +wr: S.Wrote(m, m2, Pa.Writes(N.Prog.layout(g), l, ss, rs, gone)), +hh: {Pa.Head(ss) == Pa.Head(ss2) : Maybe<&2, S.Space>}, h: N.Check.now(g, q, S.Cells{m, shown, ns, ss}, w, mo, Some{c})) -> N.Check.now(g, q, S.Cells{m2, Ap.app(js, shown), ns2, ss2}, w, mo, Some{c}):
  match h:
    case Tuple{+b, Tuple{a, Tuple{+k, Tuple{Tuple{+n, ho}, Tuple{la, Tuple{re, rm}}}}}}:
      +y = N.Prog.layout(g)
      +two = N.Prog.two(g)
      +hd = E.held(g, q, m, shown, ns, ss, w, c, b, a)
      +z = Pa.kept(g, q, l, m, m2, shown, js, ns, ns2, ss, ss2, rs, gone, u, w, c, b, mo, f, r, hg, h2, e, nw, c1, c2, wr, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))), Tu.held.old(g, q, m, w, c, b, hd), k, hd)
      (b, (E.check(g, q, m2, Ap.app(js, shown), ns2, ss2, w, c, b, L.snd(N.Check.kept(y, Some{c}, b, mo, S.Cells{m2, Ap.app(js, shown), ns2, ss2}), E.Held(g, q, m2, w, c, b), z)), (L.fst(N.Check.kept(y, Some{c}, b, mo, S.Cells{m2, Ap.app(js, shown), ns2, ss2}), E.Held(g, q, m2, w, c, b), z), ((n, Pa.hole(w, two, y, l, b, n, mo, shown, js, ns, ns2, ss, ss2, gone, notes.past(y, c, b, mo, m, shown, ns, ss, k), fu, hg, h2, e, nw, c2, ho)),
        (la, (Pa.rests(ss, ss2, y, two, w, mo, Some{c}, b, hh, re), Pa.room(ss, ss2, c, y, two, w, b, hh, rm)))))))

def last(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, h: S.Cells.fine(y, S.Cells{m, shown, ns, ss})) -> S.Cells.last(y, shown, ns, ss):
  (_, (l, _)) = h
  l

# LEMMA: another lane than the first keeps the clause
def grown(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +m2: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers,
  st: Re.Step(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{m2, shown2, ns2, ss2}, u, w), +q: Ss.Fix, +mo: U32, +c: Ss.Call, +ne: {Nat.is_eq(l, 0n) == False{} : Bool},
  +c1: P.Cover(Re.Own.spans(ss2, l, N.Prog.layout(g)), Ap.app(Re.Own.spans(ss, l, N.Prog.layout(g)), gone)), +c2: P.Cover(Re.Own.room(ss2, l, N.Prog.layout(g)), Re.New.places(ss, l, N.Prog.layout(g), gone)), +fu: Ro.Some.words(gone),
  h: N.Check.now(g, q, S.Cells{m, shown, ns, ss}, w, mo, Some{c})) -> N.Check.now(g, q, S.Cells{m2, shown2, ns2, ss2}, w, mo, Some{c}):
  match st:
    case Tuple{_, Tuple{_, Tuple{Tuple{Tuple{+f1, Tuple{_, Tuple{la2, _}}}, Tuple{Tuple{Tuple{+js, Tuple{ej, nw}}, +e}, Tuple{Tuple{Tuple{h2, _}, Tuple{hg, _}}, Tuple{_, wr}}}}, Tuple{Tuple{_, r}, _}}}}:
      +y = N.Prog.layout(g)
      %Equal.sym(H.Spots(), shown2, Ap.app(js, shown), ej) : N.Check.now(g, q, S.Cells{m2, _, ns2, ss2}, w, mo, Some{c})
      turned(g, q, l, m, m2, shown, js, ns, ns2, ss, ss2, rs, gone, u, w, c, mo, Tu.fine.of(y, m, shown, ns, ss, f1), r, hg, h2, e, nw, c1, c2, fu, wr, Pa.head(ss, ss2, l, y, shown, ns, shown2, ns2, ne, e, last(y, m, shown, ns, ss, f1), la2), h)

def grow(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), cs: S.Cells, cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +q: Ss.Fix, +mo: U32, +c: Ss.Call, +ne: {Nat.is_eq(l, 0n) == False{} : Bool},
  c1: P.Cover(Re.Own.spans(N.Cells.lanes(cs2), l, N.Prog.layout(g)), Ap.app(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)), gone)), c2: P.Cover(Re.Own.room(N.Cells.lanes(cs2), l, N.Prog.layout(g)), Re.New.places(N.Cells.lanes(cs), l, N.Prog.layout(g), gone)), fu: Ro.Some.words(gone),
  h: N.Check.now(g, q, cs, w, mo, Some{c})) -> N.Check.now(g, q, cs2, w, mo, Some{c}):
  match cs cs2 st c1 c2 h:
    case S.Cells{+m, +shown, +ns, +ss} S.Cells{+m2, +shown2, +ns2, +ss2} st c1 c2 h:
      grown(g, l, rs, ls, gone, m, shown, ns, ss, m2, shown2, ns2, ss2, u, w, st, q, mo, c, ne, c1, c2, fu, h)

# The law
# -------

# what Grows says of another lane than the first
def Others(+l: Nat, +g: N.Prog, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +ck: Maybe<&2, Ss.Call>) -> Data:
  Gc.And(Hp.Ex(Ss.Call, c => {ck == Some{c} : Maybe<&2, Ss.Call>}), Gc.And(P.Cover(Re.Own.spans(N.Cells.lanes(cs2), l, N.Prog.layout(g)), Ap.app(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)), gone)),
    Gc.And(P.Cover(Re.Own.room(N.Cells.lanes(cs2), l, N.Prog.layout(g)), Re.New.places(N.Cells.lanes(cs), l, N.Prog.layout(g), gone)), Ro.Some.words(gone))))

def others(l: Nat, +g: N.Prog, +q: Ss.Fix, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +ck: Maybe<&2, Ss.Call>, ne: {Nat.is_eq(l, 0n) == False{} : Bool}, h: Ro.Grows.lane(l, g, q, gone, cs, cs2, ck)) -> Others(l, g, gone, cs, cs2, ck):
  match l ne h:
    case 0n ne _:
      K.ft(Others(0n, g, gone, cs, cs2, ck), ne)
    case 1n++i _ h:
      h

def by.lane(l: Nat, +g: N.Prog, +q: Ss.Fix, +cs2: S.Cells, +w: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, h: Ro.Check.right(l, g, q, cs2, w, mo, ck), k: @+ne: {Nat.is_eq(l, 0n) == False{} : Bool} -> N.Check.now(g, q, cs2, w, mo, ck)) -> N.Check.now(g, q, cs2, w, mo, ck):
  match l h k:
    case 0n h _:
      h
    case 1n++i _ k:
      k({==})

def check(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +q: Ss.Fix, +mo: U32, +ck: Maybe<&2, Ss.Call>, +ne: {Nat.is_eq(l, 0n) == False{} : Bool}, h: Others(l, g, gone, cs, cs2, ck), +now: N.Check.now(g, q, cs, u, mo, ck)) -> N.Check.now(g, q, cs2, w, mo, ck):
  match h:
    case Tuple{Tuple{+c, +e}, Tuple{c1, Tuple{c2, fu}}}:
      %Equal.sym(Maybe<&2, Ss.Call>, ck, Some{c}, e) : N.Check.now(g, q, cs2, w, mo, _)
      grow(g, l, rs, ls, gone, cs, cs2, u, w, st, q, mo, c, ne, c1, c2, fu, (%e : N.Check.now(g, q, cs, w, mo, _); move(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, q, mo, ck, now)))

def memory.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +q: Ss.Fix, +mo: U32, +ck: Maybe<&2, Ss.Call>, gr: Ro.Grows(l, g, q, gone, cs, cs2, ck), ri: Ro.Check.right(l, g, q, cs2, w, mo, ck), h: N.Memory.now(g, q, cs, u, mo, ck)) -> N.Memory.now(g, q, cs2, w, mo, ck):
  match gr h:
    case Inl{+e} Tuple{now, pl}:
      %e : N.Memory.now(g, q, _, w, mo, ck)
      (move(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, q, mo, ck, now), pl)
    case Inr{Tuple{pl, +o}} Tuple{+now, _}:
      (by.lane(l, g, q, cs2, w, mo, ck, ri, +ne => check(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, q, mo, ck, ne, others(l, g, q, gone, cs, cs2, ck, ne, o), now)), pl)

# LAW: Memory.law
def memory() -> Ro.Memory.law():
  +g => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +mi => +q => +mo => +ck => _ => gr => ri => h => memory.of(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, q, mo, ck, gr, ri, h)
