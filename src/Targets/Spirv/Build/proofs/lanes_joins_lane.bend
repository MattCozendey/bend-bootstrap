import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/zones.bend as Zo
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_pieces.bend as P
import ./lanes_fresh_code.bend as Fc
import ./lanes_clean_code.bend as Cc
import ./lanes_saved_places.bend as Pl
import ./lanes_saved.bend as Sa
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_view.bend as V
import ./lanes_rest_word.bend as Wo
import ./lanes_fewer.bend as Fw
import ./lanes_rest_others.bend as Ro
import ./lanes_echo_half.bend as Eh
import ./lanes_rest_slots.bend as Sx
import ./lanes_goes.bend as Go
import ./lanes_start_saved.bend as Ns2
import ./lanes_next_call.bend as Nx
import ./lanes_joins_keeps.bend as Jk
import ./lanes_joins_count.bend as Jc
import ./lanes_joins_slice.bend as Js
import ./lanes_joins_alike.bend as Ja

# The clauses of the lane itself after a turn that writes one value
# =================================================================
#
# Slot.own of ./lanes_rest_all.bend: for the first lane its words that the state names, for another lane its clause among the lanes (Re.Own.lane).

def Ns() -> Data:
  List<&2, Nat>

def Ts() -> Data:
  List<&2, S.Task>

def Spots() -> Data:
  List<&2, Gc.Spot>

# What the lane kept: all but its slice and its places ps in the memory
def Stays(+g: N.Prog, +l: Nat, +ps: Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Js.Keeps(l, N.Prog.two(g), ps, u, w), Sa.Keeps(Re.Zones(g, l, cs, Nil{}, Nil{}, Nil{}), u, w))

# What it still has to say
# ------------------------

def buf(+g: N.Prog, +ps: Spots(), +l: Nat, +cs: S.Cells, +ds: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), k: Stays(g, l, ps, cs, u, w)) -> Ro.Buf(g, l, Nil{}, Nil{}, Nil{}, cs, ds, u, w):
  (_, b) = k
  (b, (ro, (Unit{}, Unit{})))

def echo(+g: N.Prog, +ps: Spots(), +l: Nat, +cs: S.Cells, +ds: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +he: Eh.Held(g, u, cs), +ro: Re.Room(N.Prog.two(g)), +k: Stays(g, l, ps, cs, u, w), +ts: Ts(), +said: Ns(), +two: Nat, +v: Mm.Buffers, +x: Mm.Buffers,
  +e4: {S.Link(x, two, G.At.echo()) == S.Link(v, two, G.At.echo()) : Maybe<&2, U32>}, +e5: {S.Link(x, two, U32.inc(G.At.echo())) == S.Link(v, two, U32.inc(G.At.echo())) : Maybe<&2, U32>}, h: N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, two, v, u, N.Cells.notes(cs), ts, said)) -> N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, two, x, w, N.Cells.notes(cs), ts, said):
  match h:
    case Inl{a}:
      Inl{Equal.trans(Maybe<&2, U32>, S.Link(x, two, G.At.echo()), S.Link(v, two, G.At.echo()), Some{0}, e4, a)}
    case Inr{Tuple{+id, Tuple{+i, Tuple{+y, Tuple{a, Tuple{b, Tuple{c, Tuple{+n, Tuple{d, z}}}}}}}}}:
      Inr{(id, (i, (y, (Equal.trans(Maybe<&2, U32>, S.Link(x, two, G.At.echo()), S.Link(v, two, G.At.echo()), Some{U32.add(S.Bytes(id), U32.shln(i, 2n))}, e4, a), (Equal.trans(Maybe<&2, U32>, S.Link(x, two, U32.inc(G.At.echo())), S.Link(v, two, U32.inc(G.At.echo())), Some{y}, e5, b), (Eh.quiet(g, l, Nil{}, cs, u, w, id, i, y, Ro.buf.keeps(g, l, Nil{}, Nil{}, Nil{}, cs, ds, u, w, buf(g, ps, l, cs, ds, u, w, ro, k)), he, n, c), (n, (d,
        Ro.last(g, l, Nil{}, Nil{}, Nil{}, cs, ds, u, w, q, s, r, e, wd, o, ho, hw, hr, id, buf(g, ps, l, cs, ds, u, w, ro, k), ts, Gc.And({y == 3 : U32}, S.Yes(Bool.not(S.Nats.has(said, id)))), Gc.And({y == 2 : U32}, Gc.Alt(S.Yes(S.Nats.has(said, id)), S.Yes(Bool.not(S.Nats.has(S.Tasks.wants(ts), id))))), z)))))))))}

# The first lane
# --------------

# LEMMA: a word of the first lane that the turn does not write
def first(+g: N.Prog, +ps: Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +i: U32, +hi: Gc.Le(1n+U32.to_nat(i), 128n), +n: Js.No(Zo.Zones.have(Wo.Rel(), Js.At0(i))), +ro: Re.Room(N.Prog.two(g)), k: Stays(g, 0n, ps, cs, u, w)) -> {S.Link(w, N.Prog.two(g), i) == S.Link(u, N.Prog.two(g), i) : Maybe<&2, U32>}:
  (a, _) = k
  +two = N.Prog.two(g)
  +j = {U32.add(Gr.U(Sl.Slice.links(two)), i) : U32}
  V.same.read(u, w, 0, j, Pl.keeps(Js.Zones(0n, two, ps), u, w, 0, j, Js.zones.no(0n, two, ps, j, Js.high.no(0n, two, i, j, Jc.place(two, i, hi, ro), n)), a, {==}))

def echo.first(+g: N.Prog, +u: Mm.Buffers, +w: Mm.Buffers, +r: U32, +e4: {S.Link(w, N.Prog.two(g), G.At.echo()) == S.Link(u, N.Prog.two(g), G.At.echo()) : Maybe<&2, U32>}, h: N.Echo.first(1n, u, N.Prog.two(g), r)) -> N.Echo.first(1n, w, N.Prog.two(g), r):
  match h:
    case Inl{a}:
      Inl{Equal.trans(Maybe<&2, U32>, S.Link(w, N.Prog.two(g), G.At.echo()), S.Link(u, N.Prog.two(g), G.At.echo()), Some{0}, e4, a)}
    case Inr{Tuple{+id, a}}:
      Inr{(id, Equal.trans(Maybe<&2, U32>, S.Link(w, N.Prog.two(g), G.At.echo()), S.Link(u, N.Prog.two(g), G.At.echo()), Some{U32.add(S.Bytes(id), U32.shln(U32.add(2, Bool.pick(U32, Nat.is_eq(1n, 0n), r, N.Other(r))), 2n))}, e4, a))}

def not.new(+w: Mm.Buffers, +two: Nat, +m: U32, h: {m == G.Mode.many() : U32}) -> N.New.now(w, two, m):
  %Equal.sym(U32, m, G.Mode.many(), h) : N.New.now(w, two, _)
  Inl{{==}}

# LEMMA. ts, us: the tasks before and after
def root(+g: N.Prog, +ps: Spots(), +cs: S.Cells, +ds: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +he: Eh.Held(g, u, cs), +ro: Re.Room(N.Prog.two(g)), +k: Stays(g, 0n, ps, cs, u, w), +a: S.All, +b: S.All, +m: U32, +p: U32, +n: U32, +c: U32, nw: N.New.now(w, N.Prog.two(g), m), +nt: {N.Cells.notes(ds) == N.Cells.notes(cs) : Spots()}, +sa: {N.All.said(a) == N.All.said(b) : List<&2, S.Said>},
  +sm: Fw.Few(N.All.tasks(a), N.All.tasks(b)), +bu: S.Yes(S.Nats.has(S.Tasks.lanes(N.All.tasks(b)), 0n)), h: N.Echo.now(N.Turn{g, q, s, r, e, wd}, 1n, N.Prog.two(g), u, u, N.Cells.notes(cs), N.All.tasks(a), S.Said.ids(N.All.said(a))), f: N.Echo.first(1n, u, N.Prog.two(g), r)) ->
  Al.Slot.own(0n, N.Turn{g, q, s, r, e, wd}, g, e, b, ds, w, r, m, p, n, c):
  +two = N.Prog.two(g)
  +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
  +e4 = {first(g, ps, cs, u, w, G.At.echo(), {==}, {==}, ro, k) : {S.Link(w, two, G.At.echo()) == S.Link(u, two, G.At.echo()) : Maybe<&2, U32>}}
  +e5 = {first(g, ps, cs, u, w, U32.inc(G.At.echo()), {==}, {==}, ro, k) : {S.Link(w, two, U32.inc(G.At.echo())) == S.Link(u, two, U32.inc(G.At.echo())) : Maybe<&2, U32>}}
  (((%Equal.sym(Spots(), N.Cells.notes(ds), N.Cells.notes(cs), nt) : N.Echo.now(t, 1n, two, w, w, _, N.All.tasks(b), S.Said.ids(N.All.said(b))); (%sa : N.Echo.now(t, 1n, two, w, w, N.Cells.notes(cs), N.All.tasks(b), S.Said.ids(_));
    Fw.echo(t, 1n, two, w, w, N.Cells.notes(cs), N.All.tasks(a), N.All.tasks(b), S.Said.ids(N.All.said(a)), sm, echo(g, ps, 0n, cs, ds, u, w, q, s, r, e, wd, 1n, {==}, hw, hr, he, ro, k, N.All.tasks(a), S.Said.ids(N.All.said(a)), two, u, w, e4, e5, h)))), Inl{bu}), (nw, echo.first(g, u, w, r, e4, f)))

# Another lane
# ------------

# WHAT IT KEEPS OF ITS MEMORY: s before the turn, s2 after it
def Kept(+s: S.Space, +s2: S.Space) -> Data:
  Gc.And(Go.Same(s, s2), {N.Space.last(s2) == N.Space.last(s) : Nat})

def spans(+y: Rt.Layout, s: S.Space, s2: S.Space, h: Kept(s, s2)) -> {S.Space.spans(y, s2) == S.Space.spans(y, s) : Spots()}:
  match s s2 h:
    case S.Space{+start, +lim, +base, +old, +r, _} S.Space{+start2, +lim2, +base2, +old2, +r2, _} Tuple{Tuple{+a, Tuple{+b, Tuple{+c, +d}}}, +e}:
      %Equal.sym(Nat, start2, start, a) : {[Gc.Spot{Nat.sub(base2, S.Watch.words()), S.Watch.words()}, Gc.Spot{_, Nat.sub(Nat.add(Rt.Layout.spare(y), lim2), _)}, Gc.Spot{old2, Nat.sub(Gc.Regs.end(r2), old2)}] == S.Space.spans(y, S.Space{start, lim, base, old, r, S.Lay{Nil{}, Nil{}}}) : Spots()}
      %Equal.sym(Nat, lim2, lim, b) : {[Gc.Spot{Nat.sub(base2, S.Watch.words()), S.Watch.words()}, Gc.Spot{start, Nat.sub(Nat.add(Rt.Layout.spare(y), _), start)}, Gc.Spot{old2, Nat.sub(Gc.Regs.end(r2), old2)}] == S.Space.spans(y, S.Space{start, lim, base, old, r, S.Lay{Nil{}, Nil{}}}) : Spots()}
      %Equal.sym(Nat, base2, base, c) : {[Gc.Spot{Nat.sub(_, S.Watch.words()), S.Watch.words()}, Gc.Spot{start, Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start)}, Gc.Spot{old2, Nat.sub(Gc.Regs.end(r2), old2)}] == S.Space.spans(y, S.Space{start, lim, base, old, r, S.Lay{Nil{}, Nil{}}}) : Spots()}
      %Equal.sym(Nat, old2, old, d) : {[Gc.Spot{Nat.sub(base, S.Watch.words()), S.Watch.words()}, Gc.Spot{start, Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start)}, Gc.Spot{_, Nat.sub(Gc.Regs.end(r2), _)}] == S.Space.spans(y, S.Space{start, lim, base, old, r, S.Lay{Nil{}, Nil{}}}) : Spots()}
      %Equal.sym(Nat, Gc.Regs.end(r2), Gc.Regs.end(r), e) : {[Gc.Spot{Nat.sub(base, S.Watch.words()), S.Watch.words()}, Gc.Spot{start, Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start)}, Gc.Spot{old, Nat.sub(_, old)}] == S.Space.spans(y, S.Space{start, lim, base, old, r, S.Lay{Nil{}, Nil{}}}) : Spots()}
      {==}

def olds(s: S.Space, s2: S.Space, h: Go.Same(s, s2)) -> {N.Space.old(s2) == N.Space.old(s) : Nat}:
  match s s2 h:
    case S.Space{_, _, _, _, _, _} S.Space{_, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, d}}}:
      d

def kept.same(+s: S.Space, +s2: S.Space, h: Kept(s, s2)) -> Go.Same(s, s2):
  (a, _) = h
  a

def kept.last(+s: S.Space, +s2: S.Space, h: Kept(s, s2)) -> {N.Space.last(s2) == N.Space.last(s) : Nat}:
  (_, a) = h
  a

# THE CELLS AFTER THE TURN are Ns2.Now: the memory of now and another space for the lane

def some.eq(+s: S.Space, +t: S.Space, +m: Maybe<&2, S.Space>, a: {m == Some{s} : Maybe<&2, S.Space>}, b: {m == Some{t} : Maybe<&2, S.Space>}) -> {t == s : S.Space}:
  K.some.inj(S.Space, t, s, Equal.trans(Maybe<&2, S.Space>, Some{t}, m, Some{s}, Equal.sym(Maybe<&2, S.Space>, m, Some{t}, b), a))

def none.not(-X: Type, +s: S.Space, +m: Maybe<&2, S.Space>, a: {m == Some{s} : Maybe<&2, S.Space>}, b: {m == None{} : Maybe<&2, S.Space>}) -> X:
  K.none.some(S.Space, X, s, Equal.trans(Maybe<&2, S.Space>, None{}, m, Some{s}, Equal.sym(Maybe<&2, S.Space>, m, None{}, b), a))

# the piece of the lane 1 + i, which has a task
def piece(+g: N.Prog, +ps: Spots(), +e: U32, +i: Nat, cs: S.Cells, +mm: List<&2, Nt.Wd>, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +p: U32, +k: U32, +c: U32, +b1: Bool, +b2: Bool, +b: S.Yes(b2), +s: S.Space, +s2: S.Space, +sp: {S.Spaces.of(N.Cells.lanes(cs), 1n+i) == Some{s} : Maybe<&2, S.Space>}, +kp: Kept(s, s2), +vw: Js.Views(1n+i, N.Prog.two(g), ps, u, w, v, x), h: N.Piece.now(g, e, i, cs, u, v, p, k, c, b1)) ->
  N.Piece.now(g, e, i, Ns2.Now(1n+i, cs, mm, s2), w, x, p, k, c, b2):
  match cs h:
    case S.Cells{+m, +shown, +notes, +ss} Inl{Tuple{Tuple{a, l}, Tuple{+t, Tuple{+d, Tuple{f, Tuple{Tuple{o, o1}, _}}}}}}:
      +q = {some.eq(s, t, S.Spaces.of(ss, 1n+i), sp, d) : {t == s : S.Space}}
      Inl{((Js.links(1n+i, N.Prog.two(g), ps, u, w, v, x, G.At.made(), U32.inc(e), {==}, {==}, vw, a), l), (s2, (Ns2.put.of(ss, 1n+i, s2, K.eq.refl(1n+i)),
        ((%Equal.sym(Spots(), S.Space.spans(N.Prog.layout(g), s2), S.Space.spans(N.Prog.layout(g), s), spans(N.Prog.layout(g), s, s2, kp)) : N.Piece.has(N.Piece.spot(i, p, c), _, N.Space.last(s2)); (%Equal.sym(Nat, N.Space.last(s2), N.Space.last(s), kept.last(s, s2, kp)) : N.Piece.has(N.Piece.spot(i, p, c), S.Space.spans(N.Prog.layout(g), s), _); (%q : N.Piece.has(N.Piece.spot(i, p, c), S.Space.spans(N.Prog.layout(g), _), N.Space.last(_)); f))),
          (((%Equal.sym(Nat, N.Space.old(s2), N.Space.old(s), olds(s, s2, kept.same(s, s2, kp))) : S.Control.is(x, G.Reg.old(), S.Bytes(_)); (%q : S.Control.is(x, G.Reg.old(), S.Bytes(N.Space.old(_))); Js.zero(1n+i, N.Prog.two(g), ps, u, w, v, x, 42n, (Inr{{==}}, {==}), S.Bytes(N.Space.old(t)), vw, o))),
            (%Equal.sym(Nat, N.Space.old(s2), N.Space.old(s), olds(s, s2, kept.same(s, s2, kp))) : Gc.Le(1n+_, N.Space.last(s2)); (%Equal.sym(Nat, N.Space.last(s2), N.Space.last(s), kept.last(s, s2, kp)) : Gc.Le(1n+N.Space.old(s), _); (%q : Gc.Le(1n+N.Space.old(_), N.Space.last(_)); o1)))), Inl{b})))))}
    case S.Cells{+m, +shown, +notes, +ss} Inr{Tuple{_, Tuple{z, _}}}:
      none.not(N.Piece.now(g, e, i, S.Cells{mm, shown, notes, P.Lanes.put(ss, 1n+i, s2)}, w, x, p, k, c, b2), s, S.Spaces.of(ss, 1n+i), sp, z)

def notes.now(+l: Nat, cs: S.Cells, +mm: List<&2, Nt.Wd>, +s: S.Space) -> {N.Cells.notes(Ns2.Now(l, cs, mm, s)) == N.Cells.notes(cs) : Spots()}:
  match cs:
    case S.Cells{_, _, _, _}:
      {==}

def free.not(-X: Type, +i: Nat, cs: S.Cells, +p: U32, +k: U32, +c: U32, +s: S.Space, +sp: {S.Spaces.of(N.Cells.lanes(cs), 1n+i) == Some{s} : Maybe<&2, S.Space>}, h: N.Piece.free(i, cs, p, k, c)) -> X:
  match cs h:
    case S.Cells{_, _, _, +ss} Tuple{z, _}:
      none.not(X, s, S.Spaces.of(ss, 1n+i), sp, z)

def stays.thin(+g: N.Prog, +ps: Spots(), +l: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, k: Stays(g, l, ps, cs, u, w)) -> Js.Keeps(l, N.Prog.two(g), ps, u, w):
  (a, _) = k
  a

# LEMMA. x, mm: what the lane sees, and the memory, after the turn
def lane(+g: N.Prog, +ps: Spots(), +i: Nat, +cs: S.Cells, +mm: List<&2, Nt.Wd>, +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +st: Fl.Step, +r: U32, +e: U32, +wd: Nat, +hl: Gc.Le(2n+i, 64n), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +he: Eh.Held(g, u, cs), +ro: Re.Room(N.Prog.two(g)), +k: Stays(g, 1n+i, ps, cs, u, w), +a: S.All, +b: S.All, +m: U32, +p: U32, +n: U32, +c: U32, +sa: {N.All.said(a) == N.All.said(b) : List<&2, S.Said>},
  +sm: Fw.Few(N.All.tasks(a), N.All.tasks(b)), +bu: S.Yes(S.Nats.has(S.Tasks.lanes(N.All.tasks(b)), 1n+i)), +sp: {S.Spaces.of(N.Cells.lanes(cs), 1n+i) == Some{s} : Maybe<&2, S.Space>}, +kp: Kept(s, s2), +x: Mm.Buffers, +y: S.View.of(w, 1n+i, N.Prog.two(g), x), h: Re.Own.lane(N.Turn{g, q, st, r, e, wd}, g, e, 2n+i, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs, u, p, n, c, i)) ->
  Al.Slot.own(1n+i, N.Turn{g, q, st, r, e, wd}, g, e, b, Ns2.Now(1n+i, cs, mm, s2), w, r, m, p, n, c):
  match h:
    case Tuple{_, Tuple{_, Inl{Tuple{_, Tuple{_, f}}}}}:
      free.not(Al.Slot.own(1n+i, N.Turn{g, q, st, r, e, wd}, g, e, b, Ns2.Now(1n+i, cs, mm, s2), w, r, m, p, n, c), i, cs, p, n, c, s, sp, f)
    case Tuple{+v, Tuple{Tuple{+vo, Tuple{sr, bl}}, Inr{Tuple{ep, Tuple{fr, Tuple{ec, Tuple{_, pc}}}}}}}:
      +two = N.Prog.two(g)
      +t = {N.Turn{g, q, st, r, e, wd} : N.Turn}
      +vw = {((hl, ro), (stays.thin(g, ps, 1n+i, cs, u, w, k), (vo, y))) : Js.Views(1n+i, two, ps, u, w, v, x)}
      (x, ((y, (Js.status(1n+i, two, ps, u, w, v, x, vw, sr), Js.blank(1n+i, two, ps, u, w, v, x, N.Prog.nums(g), Nt.Wd.raw{Nil{}}, vw, bl))), Inr{(Js.links(1n+i, two, ps, u, w, v, x, G.At.epoch(), e, {==}, {==}, vw, ep), (Js.full(1n+i, two, ps, u, w, v, x, vw, fr),
        ((%Equal.sym(Spots(), N.Cells.notes(Ns2.Now(1n+i, cs, mm, s2)), N.Cells.notes(cs), notes.now(1n+i, cs, mm, s2)) : N.Echo.now(t, 2n+i, two, x, w, _, N.All.tasks(b), S.Said.ids(N.All.said(b))); (%sa : N.Echo.now(t, 2n+i, two, x, w, N.Cells.notes(cs), N.All.tasks(b), S.Said.ids(_));
          Fw.echo(t, 2n+i, two, x, w, N.Cells.notes(cs), N.All.tasks(a), N.All.tasks(b), S.Said.ids(N.All.said(a)), sm, echo(g, ps, 1n+i, cs, Ns2.Now(1n+i, cs, mm, s2), u, w, q, st, r, e, wd, 2n+i, K.le.refl(2n+i), hw, hr, he, ro, k, N.All.tasks(a), S.Said.ids(N.All.said(a)), two, v, x,
            Js.link(1n+i, two, ps, u, w, v, x, G.At.echo(), {==}, {==}, vw), Js.link(1n+i, two, ps, u, w, v, x, U32.inc(G.At.echo()), {==}, {==}, vw), ec)))),
        (Inl{bu}, piece(g, ps, e, i, cs, mm, u, w, v, x, p, n, c, S.Nats.has(S.Tasks.lanes(N.All.tasks(a)), 1n+i), S.Nats.has(S.Tasks.lanes(N.All.tasks(b)), 1n+i), bu, s, s2, sp, kp, vw, pc)))))}))
