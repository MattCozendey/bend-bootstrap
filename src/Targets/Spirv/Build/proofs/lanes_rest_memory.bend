# The checkpoint, the pages and the limits after a turn
# =====================================================
#
# Memory.law of ./lanes_rest_root.bend. First the buffers change and the cells stay (moved): all words of the checkpoint are links that the turn does not write. Then the cells change and the buffers stay (turned), with the lemmas
# of ./lanes_rest_past.bend: only for another lane than the first, as the owner of a turn of the first lane says the clause again.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/passes_count.bend as Pc
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_now.bend as N
import ./lanes_ground.bend as E
import ./lanes_ground_turn.bend as Tu
import ./lanes_rest.bend as Re
import ./lanes_rest_ahead.bend as Wh
import ./lanes_rest_root.bend as Ro
import ./lanes_rest_word.bend as Wo
import ./lanes_rest_past.bend as Pa
import ./lanes_rest_first.bend as Fi
import ./lanes_rest_seen.bend as Sn
import ./lanes_rest_held.bend as He
import ./lanes_rest_clear.bend as Cl
import ./lanes_rest_places.bend as Pl
import ./lanes_saved_memory.bend as Me2
import ./lanes_clean_code.bend as Cc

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

# The words of the checkpoint in the buffer
# ----------------------------------------

# the end of the memory of the first lane
def ends.up(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +ne: {Nat.is_eq(l, 0n) == False{} : Bool}) -> E.Ends.up(u, w):
  +e => a => i => (e, (Fi.adr(u, w, 14n, e, Fi.low(g, l, rs, ls, gone, cs, cs2, u, w, st, ne, 28n, {==}), Fi.low(g, l, rs, ls, gone, cs, cs2, u, w, st, ne, 29n, {==}), a), (i, K.le.refl(e))))

def both.refl(n: Nat, +v: Mm.Buffers, +b: U32, +i: Nat) -> S.Words.both(n, v, b, i, v, b, i):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      ({==}, both.refl(p, v, b, i))

# the word b is not behind the start of a lane, and this is in the memory
def fits.start(+y: Rt.Layout, ss: List<&2, S.Lane>, +shown: H.Spots(), +ns: H.Spots(), +b: Nat, l: S.Cells.last(y, shown, ns, ss), p: N.Spaces.past(ss, b), f: Me2.Fit(S.Spaces.spans(ss, y))) -> Pc.Fits(Nat.double(b)):
  match ss l p f:
    case Nil{} l _ _:
      match l:
    case Con{S.Lane{_, S.Space{+start, +lim, _, _, _, _}}, _} _ Tuple{Tuple{+a, _}, _} Tuple{_, Tuple{f, _}}:
      +n = Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start)
      Nm.fits.le(Nu.n32(), Nat.double(b), Nat.add(Nat.double(start), Nat.double(n)), Li.le([b, start, n], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.d{Li.E.v{0n}}, Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.d{Li.E.v{2n}}}, (a, (a, Unit{})), {==}), f)

def cells.last(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, h: S.Cells.fine(y, S.Cells{m, shown, ns, ss})) -> S.Cells.last(y, shown, ns, ss):
  (_, (l, _)) = h
  l

def step.last(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, st: Re.Step(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w)) -> S.Cells.last(N.Prog.layout(g), shown, ns, ss):
  match cs2 st:
    case S.Cells{_, _, _, _} Tuple{_, Tuple{_, Tuple{Tuple{Tuple{f, _}, _}, _}}}:
      cells.last(N.Prog.layout(g), m, shown, ns, ss, f)

def spans.fit(+g: N.Prog, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, h: Sn.Parts(g, S.Cells{m, shown, ns, ss})) -> Me2.Fit(S.Spaces.spans(ss, N.Prog.layout(g))):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, f}}}}}}:
      f

def first.past(ss: List<&2, S.Lane>, +b: Nat, +z: Wh.Led(ss), p: N.Spaces.past(ss, b)) -> Gc.Le(b, Wh.Old(ss)):
  match ss z p:
    case Nil{} z _:
      match z:
    case Con{S.Lane{_, S.Space{_, _, _, _, _, _}}, _} _ Tuple{Tuple{_, a}, _}:
      a

# the checkpoint is above the word 0 and before the old space
def whole.of(+l: Nat, +ss: List<&2, S.Lane>, +y: Rt.Layout, +shown: H.Spots(), +ns: H.Spots(), +b: Nat, +old: Gc.Le(Rt.Layout.old(y), b), +la: S.Cells.last(y, shown, ns, ss), p: N.Spaces.past(ss, b), sd: Gc.Alt(Wh.No(Nat.is_eq(0n, l)), Gc.Le(1n, Rt.Layout.old(y)))) -> Hp.Spots.apart(Wh.Of(ss, l), Rt.Layout.old(y), E.Below(y, b)):
  match sd:
    case Inl{x}:
      Wh.none(l, ss, Rt.Layout.old(y), E.Below(y, b), x)
    case Inr{+x}:
      +z = Wh.led(y, shown, ns, ss, la)
      Wh.one(l, ss, Rt.Layout.old(y), E.Below(y, b), z, x, K.le.trans(Nat.add(E.Below(y, b), Rt.Layout.old(y)), b, Wh.Old(ss), E.span.le(Rt.Layout.old(y), b, old), first.past(ss, b, z, p)))

def region.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +c: Ss.Call, +b: Nat, +mo: U32, +la: S.Cells.last(N.Prog.layout(g), shown, ns, ss), +old: Gc.Le(Rt.Layout.old(N.Prog.layout(g)), b), +sd: Gc.Alt(Wh.No(Nat.is_eq(0n, l)), Gc.Le(1n, Rt.Layout.old(N.Prog.layout(g)))),
  kn: Gc.And(Sn.Known(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w), Sn.Parts(g, S.Cells{m, shown, ns, ss})), h: N.Check.kept(N.Prog.layout(g), Some{c}, b, mo, S.Cells{m, shown, ns, ss})) ->
    S.Words.both(Nat.double(E.Below(N.Prog.layout(g), b)), u, 1, Nat.double(Rt.Layout.old(N.Prog.layout(g))), w, 1, Nat.double(Rt.Layout.old(N.Prog.layout(g)))):
  match kn h:
    case Tuple{+k, +pa} Tuple{Tuple{+p, +cr}, _}:
      +y = N.Prog.layout(g)
      +x = Rt.Layout.old(y)
      +j = E.Below(y, b)
      +sp = S.Spaces.spans(ss, y)
      +cc = Ap.apart.app(ns, sp, x, j, cr)
      Sn.both(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, x, j,
        Nm.fits.le(Nu.n32(), Nat.add(Nat.double(x), Nat.double(j)), Nat.double(b), Li.le([x, j, b], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.v{2n}}], Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.d{Li.E.v{1n}}}, Li.E.d{Li.E.v{2n}}, (E.span.le(x, b, old), (E.span.le(x, b, old), Unit{})), {==}),
          fits.start(y, ss, shown, ns, b, la, p, spans.fit(g, m, shown, ns, ss, pa))), k,
        Sn.clear(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, x, j, k, Wh.join(ss, l, y, x, j, Cl.own(ss, l, y, x, j, L.snd(Hp.Spots.apart(ns, x, j), Hp.Spots.apart(sp, x, j), cc)), whole.of(l, ss, y, shown, ns, b, old, la, p, sd)), L.fst(Hp.Spots.apart(ns, x, j), Hp.Spots.apart(sp, x, j), cc)))

# LEMMA: the clause on the checkpoint, for the cells before the turn and the buffers after it
def moved(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w), +mi: Re.Links.miss(ls), +re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, ns, ss}), +ne: {Nat.is_eq(l, 0n) == False{} : Bool}, +q: Ss.Fix, +mo: U32, ck: Maybe<&2, Ss.Call>, h: N.Check.now(g, q, S.Cells{m, shown, ns, ss}, u, mo, ck)) -> N.Check.now(g, q, S.Cells{m, shown, ns, ss}, w, mo, ck):
  match ck h:
    case None{} Tuple{+b, Tuple{+a, Tuple{k, Tuple{Tuple{+n, Tuple{hl, hh}}, Tuple{la, Tuple{rs1, Tuple{_, to}}}}}}}:
      (b, (Tu.none.at(g, q, S.Cells{m, shown, ns, ss}, S.Cells{m, shown, ns, ss}, u, w, b, same(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, G.At.ground(), 0, {==}, none.link(g, q, S.Cells{m, shown, ns, ss}, u, b, a)), a), (k, ((n, (Wo.first(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, G.At.hole(), S.Bytes(n), {==}, hl), hh)),
        (Wo.first(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, G.At.last(), 0, {==}, la), (rests.link(ss, g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, mo, None{}, b, rs1), (Unit{}, Tu.spares.told(g, m, shown, ns, ss, m, shown, ns, ss, u, w, mo, b, Tu.spares.refl(None{}, N.Prog.layout(g), m), to))))))))
    case Some{+c} Tuple{+b, Tuple{a, Tuple{+k, Tuple{Tuple{+n, Tuple{hl, hh}}, Tuple{la, Tuple{rs1, Tuple{rm, to}}}}}}}:
      +hd = E.held(g, q, m, shown, ns, ss, u, c, b, a)
      +li = {sames(E.Marks(), g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))), held.somes(g, q, m, u, c, b, hd)) : E.Links.same(E.Marks(), u, w, N.Prog.two(g))}
      (b, (E.check(g, q, m, shown, ns, ss, w, c, b, E.stays(g, q, m, m, u, w, c, b, Nil{}, li, ends.up(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, ne), Unit{}, Unit{}, (Nil{}, ({==}, Unit{})), hd)),
        (k, ((n, (Wo.first(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, G.At.hole(), S.Bytes(n), {==}, hl), hh)), (Wo.first(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, G.At.last(), 0, {==}, la), (rests.link(ss, g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, mo, Some{c}, b, rs1), (room.link(ss, g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, mi, c, b, rm),
          Tu.told.go(g, c, m, shown, ns, ss, m, shown, ns, ss, u, w, mo, b, to, Tu.link.top(u, w, N.Prog.two(g), li), region.of(g, l, rs, ls, gone, m, shown, ns, ss, cs2, u, w, c, b, mo, step.last(g, l, rs, ls, gone, m, shown, ns, ss, cs2, u, w, st), Tu.held.old(g, q, m, u, c, b, hd), Inl{He.zero(l, ne)}, He.known(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, cs2, u, w, st, re), k), {==}))))))))

def move(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +re: N.Cells.real(N.Prog.layout(g), u, cs), +ne: {Nat.is_eq(l, 0n) == False{} : Bool}, +q: Ss.Fix, +mo: U32, +ck: Maybe<&2, Ss.Call>, h: N.Check.now(g, q, cs, u, mo, ck)) -> N.Check.now(g, q, cs, w, mo, ck):
  match cs st re h:
    case S.Cells{+m, +shown, +ns, +ss} +st +re h:
      moved(g, l, rs, ls, gone, m, shown, ns, ss, cs2, u, w, st, mi, re, ne, q, mo, ck, h)

# The cells
# ---------

def notes.past(+y: Rt.Layout, +c: Ss.Call, +b: Nat, +mo: U32, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, h: N.Check.kept(y, Some{c}, b, mo, S.Cells{m, shown, ns, ss})) -> N.Notes.past(ns, b):
  (_, (_, (_, (_, p)))) = h
  Tu.others.notes(y, b, m, shown, ns, ss, p)

# the turn writes no word of the checkpoint
def words.same(+y: Rt.Layout, +l: Nat, +m: H.Mem(), +m2: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +rs: Re.Recs(), +gone: H.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +c: Ss.Call, +b: Nat, +mo: U32, +r: Re.Recs.now(rs, S.Cells{m, shown, ns, ss}, u, w), +hg: Re.All.had(gone, ns), wr: S.Wrote(m, m2, Pa.Writes(y, l, ss, rs, gone)),
  h: N.Check.kept(y, Some{c}, b, mo, S.Cells{m, shown, ns, ss})) -> {Hp.Mem.words(E.Below(y, b), m2, Rt.Layout.old(y)) == Hp.Mem.words(E.Below(y, b), m, Rt.Layout.old(y)) : List<&2, Nt.Wd>}:
  match h:
    case Tuple{Tuple{_, +cr}, _}:
      +x = Rt.Layout.old(y)
      +j = E.Below(y, b)
      +sp = S.Spaces.spans(ss, y)
      +cc = Ap.apart.app(ns, sp, x, j, cr)
      Pl.wrote.words(m, m2, Pa.Writes(y, l, ss, rs, gone), x, j, Pa.writes(y, l, m, shown, ns, ss, rs, gone, u, w, x, j, r, hg, L.fst(Hp.Spots.apart(ns, x, j), Hp.Spots.apart(sp, x, j), cc), L.snd(Hp.Spots.apart(ns, x, j), Hp.Spots.apart(sp, x, j), cc)), wr)

# LEMMA: the clause, for the buffers after the turn and the cells after it
def turned(+g: N.Prog, +q: Ss.Fix, +l: Nat, +m: H.Mem(), +m2: H.Mem(), +shown: H.Spots(), +js: H.Spots(), +ns: H.Spots(), +ns2: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +rs: Re.Recs(), +gone: H.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +c: Ss.Call, +mo: U32,
  +f: Tu.Fine(N.Prog.layout(g), shown, ns, ss), +r: Re.Recs.now(rs, S.Cells{m, shown, ns, ss}, u, w), +hg: Re.All.had(gone, ns), +h2: Re.Notes.step(ns, ns2, Re.New.places(ss, l, N.Prog.layout(g), gone)), +e: {P.Lanes.less(ss, l) == P.Lanes.less(ss2, l) : List<&2, S.Lane>}, +nw: Re.Shown.new(js, Re.New.places(ss, l, N.Prog.layout(g), gone)),
  +c1: P.Cover(Re.Own.spans(ss2, l, N.Prog.layout(g)), Ap.app(Re.Own.spans(ss, l, N.Prog.layout(g)), gone)), +c2: P.Cover(Re.Own.room(ss2, l, N.Prog.layout(g)), Re.New.places(ss, l, N.Prog.layout(g), gone)), +fu: Ro.Some.words(gone),
  +wr: S.Wrote(m, m2, Pa.Writes(N.Prog.layout(g), l, ss, rs, gone)), +hh: {Pa.Head(ss) == Pa.Head(ss2) : Maybe<&2, S.Space>}, +ne: {Nat.is_eq(l, 0n) == False{} : Bool}, +z1: Pa.Led(ss), +z2: Pa.Led(ss2), h: N.Check.now(g, q, S.Cells{m, shown, ns, ss}, w, mo, Some{c})) -> N.Check.now(g, q, S.Cells{m2, Ap.app(js, shown), ns2, ss2}, w, mo, Some{c}):
  match h:
    case Tuple{+b, Tuple{a, Tuple{+k, Tuple{Tuple{+n, ho}, Tuple{la, Tuple{re, Tuple{rm, to}}}}}}}:
      +y = N.Prog.layout(g)
      +two = N.Prog.two(g)
      +hd = E.held(g, q, m, shown, ns, ss, w, c, b, a)
      +z = Pa.kept(g, q, l, m, m2, shown, js, ns, ns2, ss, ss2, rs, gone, u, w, c, b, mo, f, r, hg, h2, e, nw, c1, c2, wr, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))), Tu.held.old(g, q, m, w, c, b, hd), ne, z1, z2, k, hd)
      (b, (E.check(g, q, m2, Ap.app(js, shown), ns2, ss2, w, c, b, L.snd(N.Check.kept(y, Some{c}, b, mo, S.Cells{m2, Ap.app(js, shown), ns2, ss2}), E.Held(g, q, m2, w, c, b), z)), (L.fst(N.Check.kept(y, Some{c}, b, mo, S.Cells{m2, Ap.app(js, shown), ns2, ss2}), E.Held(g, q, m2, w, c, b), z), ((n, Pa.hole(w, two, y, l, b, n, mo, shown, js, ns, ns2, ss, ss2, gone, notes.past(y, c, b, mo, m, shown, ns, ss, k), fu, hg, h2, e, nw, c2, ho)),
        (la, (Pa.rests(ss, ss2, y, two, w, mo, Some{c}, b, hh, re), (Pa.room(ss, ss2, c, y, two, w, b, hh, rm),
          Tu.told.go(g, c, m, shown, ns, ss, m2, Ap.app(js, shown), ns2, ss2, w, w, mo, b, to, {==}, both.refl(Nat.double(E.Below(y, b)), w, 1, Nat.double(Rt.Layout.old(y))), words.same(y, l, m, m2, shown, ns, ss, rs, gone, u, w, c, b, mo, r, hg, wr, k)))))))))

def last(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, h: S.Cells.fine(y, S.Cells{m, shown, ns, ss})) -> S.Cells.last(y, shown, ns, ss):
  (_, (l, _)) = h
  l

# LEMMA: another lane than the first keeps the clause
def grown(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +m2: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers,
  st: Re.Step(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{m2, shown2, ns2, ss2}, u, w), +q: Ss.Fix, +mo: U32, +c: Ss.Call, +ne: {Nat.is_eq(l, 0n) == False{} : Bool},
  +c1: P.Cover(Re.Own.spans(ss2, l, N.Prog.layout(g)), Ap.app(Re.Own.spans(ss, l, N.Prog.layout(g)), gone)), +c2: P.Cover(Re.Own.room(ss2, l, N.Prog.layout(g)), Re.New.places(ss, l, N.Prog.layout(g), gone)), +fu: Ro.Some.words(gone),
  h: N.Check.now(g, q, S.Cells{m, shown, ns, ss}, w, mo, Some{c})) -> N.Check.now(g, q, S.Cells{m2, shown2, ns2, ss2}, w, mo, Some{c}):
  match st:
    case Tuple{_, Tuple{_, Tuple{Tuple{Tuple{+f1, Tuple{_, Tuple{+la2, _}}}, Tuple{Tuple{Tuple{+js, Tuple{ej, nw}}, +e}, Tuple{Tuple{Tuple{h2, _}, Tuple{hg, _}}, Tuple{_, wr}}}}, Tuple{Tuple{_, r}, _}}}}:
      +y = N.Prog.layout(g)
      %Equal.sym(H.Spots(), shown2, Ap.app(js, shown), ej) : N.Check.now(g, q, S.Cells{m2, _, ns2, ss2}, w, mo, Some{c})
      turned(g, q, l, m, m2, shown, js, ns, ns2, ss, ss2, rs, gone, u, w, c, mo, Tu.fine.of(y, m, shown, ns, ss, f1), r, hg, h2, e, nw, c1, c2, fu, wr, Pa.head(ss, ss2, l, y, shown, ns, shown2, ns2, ne, e, last(y, m, shown, ns, ss, f1), la2), ne, Pa.led(y, shown, ns, ss, last(y, m, shown, ns, ss, f1)), Pa.led(y, shown2, ns2, ss2, la2), h)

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

def check(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +re: N.Cells.real(N.Prog.layout(g), u, cs), +q: Ss.Fix, +mo: U32, +ck: Maybe<&2, Ss.Call>, +ne: {Nat.is_eq(l, 0n) == False{} : Bool}, h: Others(l, g, gone, cs, cs2, ck), +now: N.Check.now(g, q, cs, u, mo, ck)) -> N.Check.now(g, q, cs2, w, mo, ck):
  match h:
    case Tuple{Tuple{+c, +e}, Tuple{c1, Tuple{c2, fu}}}:
      %Equal.sym(Maybe<&2, Ss.Call>, ck, Some{c}, e) : N.Check.now(g, q, cs2, w, mo, _)
      grow(g, l, rs, ls, gone, cs, cs2, u, w, st, q, mo, c, ne, c1, c2, fu, (%e : N.Check.now(g, q, cs, w, mo, _); move(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, re, ne, q, mo, ck, now)))

def memory.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +re: N.Cells.real(N.Prog.layout(g), u, cs), +q: Ss.Fix, +mo: U32, +ck: Maybe<&2, Ss.Call>, gr: Ro.Grows(l, g, q, gone, cs, cs2, ck), ri: Ro.Check.right(l, g, q, cs2, w, mo, ck), h: N.Memory.now(g, q, cs, u, mo, ck)) -> N.Memory.now(g, q, cs2, w, mo, ck):
  match gr h:
    case Inl{+e} Tuple{+now, pl}:
      (by.lane(l, g, q, cs2, w, mo, ck, ri, +ne => (%e : N.Check.now(g, q, _, w, mo, ck); move(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, re, ne, q, mo, ck, now))),
        (%e : Gc.And(N.Spaces.pages(N.Cells.lanes(_), N.Prog.layout(g)), N.Root.limits(N.Cells.lanes(_), N.Prog.layout(g), q, ck)); pl))
    case Inr{Tuple{pl, +o}} Tuple{+now, _}:
      (by.lane(l, g, q, cs2, w, mo, ck, ri, +ne => check(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, re, q, mo, ck, ne, others(l, g, q, gone, cs, cs2, ck, ne, o), now)), pl)

# LAW: Memory.law
def memory() -> Ro.Memory.law():
  +g => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +mi => +q => +mo => +ck => +re => gr => ri => h => memory.of(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, re, q, mo, ck, gr, ri, h)
